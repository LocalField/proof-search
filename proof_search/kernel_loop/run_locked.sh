#!/usr/bin/env bash
# Runs under the lock, called by launch.sh. For `--arm model` it starts the vLLM server as a systemd unit, waits for it,
# tests it, runs the driver, and stops the unit. Stopping the unit ends all of vLLM's processes.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PY="${PYTHON:-python3}"
id="$1"; shift
dir="$PROOF_SEARCH_DATA/runs/$id"
arm=baseline; prev=""
for a in "$@"; do [ "$prev" = "--arm" ] && arm="$a"; prev="$a"; done
echo "[run] $(date -Is) arm=$arm"
export PYTHONPATH="$ROOT${PYTHONPATH:+:$PYTHONPATH}" PROOF_SEARCH_PROJECT PROOF_SEARCH_DATA

# The server and the driver each have a limit, and share one that leaves room for the rest of the machine. Over it, only
# processes of this run are killed.
SLICE=proofsearch.slice
systemctl --user start "$SLICE" \
  && systemctl --user set-property --runtime "$SLICE" MemoryMax="${JOINT_MEMORY:-20G}" MemorySwapMax=0 \
  || { echo "[run] could not set the joint memory limit"; exit 6; }

stop_vllm() {
  systemctl --user stop proof-search-vllm 2>/dev/null
  systemctl --user reset-failed proof-search-vllm 2>/dev/null
  echo "[run] vLLM stopped"
}

if [ "$arm" = model ]; then
  stop_vllm
  trap stop_vllm EXIT
  systemd-run --user --unit=proof-search-vllm --slice="$SLICE" --collect -q -p MemoryMax="${SERVER_MEMORY:-12G}" \
    -p MemorySwapMax=0 --setenv=PATH="$PATH" --setenv=HOME="$HOME" --setenv=PYTHON="$PY" \
    --setenv=MODEL_DIR="${MODEL_DIR:-$PWD/models/BFS-Prover-V2-7B}" \
    bash -c "exec '$ROOT/proof_search/serve_bfs_vllm.sh' > '$dir/vllm.log' 2>&1"
  ready=0
  for _ in $(seq 1 180); do
    if curl -sf http://localhost:8000/v1/models >/dev/null 2>&1; then ready=1; break; fi
    systemctl --user is-active --quiet proof-search-vllm || { echo "[run] vLLM died while starting"; break; }
    sleep 5
  done
  [ "$ready" = 1 ] || { echo "[run] vLLM is not ready; end of vllm.log:"; tail -20 "$dir/vllm.log"; exit 4; }
  BFS_BACKEND=vllm "$PY" -m proof_search.kernel_loop.vllm_smoke || exit 5
fi

systemd-run --user --scope --slice="$SLICE" -q -p MemoryMax="${PROOF_SEARCH_MEMORY:-14G}" -p MemorySwapMax=0 \
  env KL_UNDER_LOCK=1 BFS_BACKEND=vllm "$PY" -u -m proof_search.kernel_loop.driver "$@" --run-id "$id"
rc=$?
echo "[run] joint peak memory: $(systemctl --user show "$SLICE" -p MemoryPeak --value) bytes"
exit $rc
