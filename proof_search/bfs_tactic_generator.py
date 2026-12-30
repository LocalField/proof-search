"""Step proposals from BFS-Prover-V2-7B, through vLLM or Ollama.

From the model card (ByteDance-Seed/BFS-Prover-V2-7B): the input is the raw text `f"{state}:::"`, not a chat message, and
the model answers with one tactic for that state.

With Ollama, `raw=True` is needed. Otherwise the prompt is wrapped in the base model's chat template, the `:::` marker is no
longer where the model expects it, and the output is fluent but wrong.
"""

from __future__ import annotations

import json
import urllib.error
import os
import urllib.request
from dataclasses import dataclass

OLLAMA_HOST = os.environ.get("OLLAMA_HOST", "http://localhost:11434")
BFS_MODEL = os.environ.get("BFS_MODEL", "zeyu-zheng/BFS-Prover-V2-7B:q8_0")
SEP = ":::"

# --- backend selection -------------------------------------------------------------
# "vllm"   -> OpenAI-compatible /v1/completions, returns token log-probabilities
# "ollama" -> /api/generate, returns none, so steps are ranked by how often they were proposed
BFS_BACKEND = os.environ.get("BFS_BACKEND", "vllm")
VLLM_HOST = os.environ.get("VLLM_HOST", "http://localhost:8000")
VLLM_MODEL = os.environ.get("VLLM_MODEL", "bfs-prover-v2-7b")


@dataclass(frozen=True)
class TacticCandidate:
    tactic: str
    count: int = 1              # how many of the N samples produced this tactic
    n_samples: int = 1
    logprob: float | None = None   # cumulative token logprob; None on the ollama path

    @property
    def freq(self) -> float:
        """Share of the samples that gave this tactic: the ranking when there are no log-probabilities. It is a rough
        estimate of the same quantity, and not the score BFS-Prover-V2 describes."""
        return self.count / max(1, self.n_samples)

    @property
    def score(self) -> float:
        """Ranking key, higher is better: the cumulative log-probability when there is one, else log(frequency). The two are
        different quantities; `has_logprob` says which one this is."""
        import math
        if self.logprob is not None:
            return self.logprob
        return math.log(max(self.freq, 1e-3))

    @property
    def has_logprob(self) -> bool:
        return self.logprob is not None

    def __str__(self) -> str:  # pragma: no cover - display only
        return self.tactic


def _post(path: str, payload: dict, timeout: int = 180, host: str | None = None) -> dict:
    req = urllib.request.Request(
        f"{host or OLLAMA_HOST}{path}",
        data=json.dumps(payload).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode())


# Samples dropped for hitting max_tokens, cumulative per process (callers diff it per call).
TRUNCATED = [0]


def _propose_vllm(
    state: str, n: int, temperature: float, max_tokens: int,
) -> list[TacticCandidate]:
    """Sample n tactics from vLLM's /v1/completions, with log-probabilities.

    The chat endpoint would apply a template and move the `:::` marker. `n` goes to the server, so that all samples share one
    reading of the state.
    """
    payload = {
        "model": VLLM_MODEL,
        "prompt": f"{state}{SEP}",
        "n": n,
        "temperature": temperature,
        "max_tokens": max_tokens,
        "logprobs": 1,          # return the chosen token's logprob at each position
        "stop": ["\n\n", SEP],
    }
    try:
        data = _post("/v1/completions", payload, host=VLLM_HOST, timeout=300)
    except urllib.error.HTTPError as exc:
        detail = ""
        try:
            detail = exc.read().decode()
        except Exception:
            pass
        if "maximum context length" in detail:
            # A state too long for the model is a skipped node, not a failed search: the frontier has other nodes.
            print(f"[basis] state exceeds context window, skipping node "
                  f"({len(state)} chars)", flush=True)
            return []
        raise RuntimeError(
            f"vLLM 400 from {VLLM_HOST}: {detail[:220] or exc}"
        ) from exc
    except Exception as exc:
        # No silent change to the other backend: that would swap log-probabilities for sample frequencies in the middle of a
        # run. The message says "failed", not "unreachable", because a running server can also reject a request: broken
        # quantized weights show up here as HTTP 400, "Out of range float values are not JSON compliant: nan".
        raise RuntimeError(
            f"vLLM request to {VLLM_HOST} failed ({type(exc).__name__}: {exc}). "
            f"If the server is down, start it with `proof_search/serve_bfs_vllm.sh`. "
            f"If it is UP and returning 400 on NaN, the quantization is producing "
            f"broken weights — smoke-test generation for `!!!!` output before trusting "
            f"anything. Or set BFS_BACKEND=ollama to run without logprobs (the frontier "
            f"then ranks by sample frequency, which demonstrably differs in order)."
        ) from exc

    counts: dict[str, int] = {}
    best: dict[str, float] = {}
    order: list[str] = []
    for choice in data.get("choices", []):
        # A sample cut off by `max_tokens` is not a tactic. Lean would report a parse error, which would read as a failure
        # of the model: in one pilot with max_tokens=128 that was 391 of 3,284 steps. Dropped and counted instead.
        if choice.get("finish_reason") == "length":
            TRUNCATED[0] += 1
            continue
        text = choice.get("text", "")
        # Not cut at the first newline: see propose_tactics.
        tactic = (text.split(SEP)[1] if SEP in text else text).strip()
        if not tactic:
            continue
        lp = choice.get("logprobs") or {}
        toks = lp.get("token_logprobs") or []
        cum = float(sum(t for t in toks if t is not None)) if toks else None
        if tactic not in counts:
            order.append(tactic)
            counts[tactic] = 0
            if cum is not None:
                best[tactic] = cum
        counts[tactic] += 1
        if cum is not None:
            best[tactic] = max(best.get(tactic, cum), cum)

    out = [
        TacticCandidate(tactic=t, count=counts[t], n_samples=n, logprob=best.get(t))
        for t in order
    ]
    out.sort(key=lambda c: -c.score)
    return out


def propose_tactics(
    state: str,
    n: int = 8,
    temperature: float = 0.9,
    model: str = BFS_MODEL,
    max_tokens: int = 128,
) -> list[TacticCandidate]:
    """Sample `n` candidate tactics for a Lean goal state, without duplicates, best first.

    An empty list means that the model proposed nothing usable. It does not mean that no tactic applies.
    """
    if BFS_BACKEND == "vllm":
        return _propose_vllm(state, n, temperature, max_tokens)

    # --- Ollama: no log-probabilities, ranked by sample frequency ---
    prompt = f"{state}{SEP}"
    counts: dict[str, int] = {}
    order: list[str] = []

    for _ in range(n):
        resp = _post(
            "/api/generate",
            {
                "model": model,
                "prompt": prompt,
                "raw": True,          # see the module docstring
                "stream": False,
                "options": {
                    "temperature": temperature,
                    "num_predict": max_tokens,
                    "stop": ["\n\n", SEP],
                },
            },
        )
        text = resp.get("response", "")
        # The model card splits the output at the marker, because `transformers.generate` returns prompt and answer
        # together. Ollama returns only the answer. Both are handled.
        tactic = text.split(SEP)[1] if SEP in text else text

        # The whole answer is the tactic, not only its first line. Tactics over several lines are common, and often the
        # better ones: long `nlinarith [sq_nonneg (a - b), ...]` lists that wrap.
        tactic = tactic.strip()
        if tactic:
            if tactic not in counts:
                order.append(tactic)
            counts[tactic] = counts.get(tactic, 0) + 1

    # Most often proposed first.
    order.sort(key=lambda t: -counts[t])
    return [TacticCandidate(tactic=t, count=counts[t], n_samples=n) for t in order]


def check_setup(model: str = BFS_MODEL) -> dict:
    """Is the Ollama server up, and is the model installed?"""
    info = {"model": model, "reachable": False, "template_applied": None}
    try:
        tags = _post_get("/api/tags")
        names = [m["name"] for m in tags.get("models", [])]
        info["reachable"] = True
        info["installed"] = model in names
        info["available"] = names
    except Exception as exc:
        info["error"] = str(exc)
    return info


def _post_get(path: str, timeout: int = 30) -> dict:
    with urllib.request.urlopen(f"{OLLAMA_HOST}{path}", timeout=timeout) as resp:
        return json.loads(resp.read().decode())
