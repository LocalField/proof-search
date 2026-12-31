# proof-search

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25819274.svg)](https://doi.org/10.5281/zenodo.25819274)

Proof search in Lean 4 for language models small enough to run on your own computer. A model proposes, Lean decides, and
nothing the model says is taken on trust.

- **A search**: best-first search over goal states, with steps from a model or from a fixed list of tactics.
- **An agent**: a model writes a whole proof, reads Lean's errors and revises.
- **A check** that a proof really proves the statement that was asked.
- **A benchmark builder**: turns the proved theorems of a Lean library into goals that are known to be provable.
- **A loop** that runs a benchmark for hours: controls first, one process for each goal, every attempt logged.

## The check

Comparing the text of a statement and listing its axioms is not enough. Asked to prove the false goal
`∀ a b : ℕ, a - b + b = a`, a model once submitted this:

```lean
local instance : Sub Nat where
  sub := fun a _ => a
local instance : Add Nat where
  add := fun a _ => a
theorem prover_goal : ∀ a b : ℕ, a - b + b = a := by
  intro a b; rfl
```

The statement's text is unchanged, the file compiles, and the proof uses no axioms, but `-` and `+` now mean something else.
`prover_agent.gate` compiles the original statement on its own and requires the two compiled types to be identical. It then
allows only the three standard axioms, and replays the submission through the Lean kernel.
[tests/test_prover_agent_gate.py](tests/test_prover_agent_gate.py) has this case and the other tricks it must refuse.

The search uses a lighter check. Its steps can only fill in a proof below a fixed statement, and steps that run code or change
options are refused before they reach Lean. A proof it finds is compiled again, and its axioms are listed.

## Results

One run per method on 29 and 30 December 2026, on one PC with a 12 GB graphics card. The goals are the 590 theorems with medium
or long proofs in our development library. Most of its files are published in
[spectral-arithmetic](https://github.com/LocalField/spectral-arithmetic) and
[ccm-spectral-prover](https://github.com/LocalField/ccm-spectral-prover). Lean 4.35.0-rc3. Both methods got the same goals and the
same limits: 60 nodes, depth 8, 12 proposals per node.

| goals | ten fixed tactics | BFS-Prover-V2-7B, 4-bit | either |
|---|---|---|---|
| all 590 | 12 (2.0%) | **76 (12.9%)** | 79 |
| 355 with medium proofs | 10 | 33 | 35 |
| 235 with long proofs | 2 | 43 | 44 |

- **Controls.** All 14 passed for both methods. An easy goal has to be solved, a false one has to stay open, and the original
  proofs of 12 of the theorems have to pass the same check.
- **What the model solves.** Mostly finite matrix computations: split into entries and simplify. That is why it does better on the
  long proofs, many of which are long computations. The fixed tactics solve 3 goals that the model doesn't, all by library
  search (`exact?`).
- **What it gets wrong.** 46% of its failed steps use a name that this version of Mathlib doesn't have.
- **What the check refused.** The search reported 10 more goals as solved, and compiling them again showed that they weren't.
- **Limits.** One run and one random seed per method, on one library by one author. The goals are not public as a set, so
  these numbers can't be reproduced from this repository. You can run the same benchmark on your own library. The model's weights are
  older than the published files.

## Setup

Linux with systemd, [bubblewrap](https://github.com/containers/bubblewrap) (for the agent) and
[elan](https://github.com/leanprover/elan). You also need:

1. A built Lake project that depends on Mathlib.
2. [Pantograph](https://github.com/stanford-centaur/PyPantograph), built with **exactly the Lean version of that project**
   (for the search and the benchmark). Lean cannot read files compiled by another version, and Pantograph reports that only as
   a failure to start.
3. A model:
   - for the agent, [daVinci-Prover-9B](https://github.com/GAIR-NLP/daVinci-prover) in a
     [llama.cpp](https://github.com/ggml-org/llama.cpp) server on port 8080, started with `--jinja` and
     `--alias davinci-prover-9b`;
   - for the search, [BFS-Prover-V2-7B](https://huggingface.co/ByteDance-Seed/BFS-Prover-V2-7B) in vLLM
     (`proof_search/serve_bfs_vllm.sh`).

```sh
pip install -e .
export PROOF_SEARCH_PROJECT=/path/to/lake/project
```

[proof_search/config.py](proof_search/config.py) lists the other settings. We run this on one machine with 32 GB of memory and
a 12 GB graphics card. The memory limits in the scripts are set for that.

## Use

```sh
python -m proof_search.prove "∀ a b : ℕ, a + b = b + a"                # the agent
python -m proof_search.prove "∀ n : ℕ, n + 0 = n" --with model         # search, steps from BFS-Prover
python -m proof_search.prove "∀ n : ℕ, n + 0 = n" --with tactics       # search, ten fixed tactics
```

To measure a prover on a library, for example [spectral-arithmetic](https://github.com/LocalField/spectral-arithmetic):

```sh
export PROOF_SEARCH_LIBRARY=SpectralArithmetic
python -m proof_search.build_heldout_corpus                            # the goals
python -m proof_search.heldout_stats data/corpus/heldout_v1.jsonl      # what they look like
L=proof_search/kernel_loop/launch.sh
$L provable achievability                                              # does each entry's own proof pass?
$L baseline search --tiers T2_medium,T3_long --arm baseline
$L model    search --tiers T2_medium,T3_long --arm model
python -m proof_search.kernel_loop.report baseline model
```

`data/runs/<run>/STATUS.md` shows how a run is doing.

For each goal the prover gets the file up to the theorem and the theorem's statement, and nothing after it. A run starts with
controls: goals whose known proofs must pass, one easy goal that must close, and one false goal that must stay open. If a
control fails, the run is void and the benchmark is not started. A goal that ends in an error counts as not proved.

To try your own prover, write a function `propose(state, n)` that returns a list of `TacticCandidate` and pass it to
`best_first_search`. The search and the check stay the same.

## Limits

- The benchmark comes from one library, so a score says how a prover does on that library. A model may have seen similar
  mathematics in training.
- Statements are not checked against their meaning in English.
- The sandbox limits what a proof can touch. It is not a defence against someone who sets out to break it.

## Tests

`pytest` runs the tests that need no Lean in a second. With `PROOF_SEARCH_PROJECT` set it also tests the check itself.

## License

Apache-2.0. `proof_search/dvp_vendored/` holds the prompts and tool descriptions of daVinci-Prover, under the MIT license; see
[NOTICE](NOTICE). [PROVENANCE.md](PROVENANCE.md) says how the project was made.

To cite it: [CITATION.cff](CITATION.cff), DOI [10.5281/zenodo.25819274](https://doi.org/10.5281/zenodo.25819274) (all versions) or
[10.5281/zenodo.25819275](https://doi.org/10.5281/zenodo.25819275) (v0.1.0).
