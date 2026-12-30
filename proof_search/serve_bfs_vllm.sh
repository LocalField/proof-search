#!/usr/bin/env bash
# Serve BFS-Prover-V2-7B with vLLM. The search ranks states by token log-probability, which Ollama does not return.
#   MODEL_DIR=path/to/BFS-Prover-V2-7B proof_search/serve_bfs_vllm.sh
# The defaults were chosen on one 12 GB card (RTX 5070) with vLLM 0.19.1.
set -euo pipefail
: "${MODEL_DIR:?set this to the folder of the BFS-Prover-V2-7B weights}"
PORT="${PORT:-8000}"
# At 2048 tokens some goal states did not fit, and the request was refused.
MAX_LEN="${MAX_LEN:-4096}"
# The full weights do not fit on 12 GB, so they are shrunk to 4 bits. fp8 gave broken weights on this card: the output was only
# `!!!!`, and requests for log-probabilities failed. `kernel_loop/vllm_smoke.py` tests for that.
QUANT="${QUANT:-bitsandbytes}"
# A share of the whole card, but it has to be free when the server starts.
GPU_FRAC="${GPU_FRAC:-0.85}"
# Triton compiles a small file at the start with the first `gcc` it finds. One from conda does not find the system's Python
# headers.
export CC="${CC:-/usr/bin/gcc}" CPATH="${CPATH:-/usr/include}"

exec "${PYTHON:-python3}" -m vllm.entrypoints.openai.api_server \
  --model "$MODEL_DIR" --served-model-name bfs-prover-v2-7b --quantization "$QUANT" --max-model-len "$MAX_LEN" \
  --gpu-memory-utilization "$GPU_FRAC" --port "$PORT" --no-enable-log-requests
