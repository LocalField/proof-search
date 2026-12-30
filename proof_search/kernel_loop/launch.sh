#!/usr/bin/env bash
# Start a run, one at a time.
#   launch.sh <run-id> <achievability | controls | search> [driver arguments...]
# For `--arm model` it also starts and stops the vLLM server (see run_locked.sh). The exit code goes into driver.log and
# events.jsonl. Both are written outside the memory limit, so a run that was killed for memory still says so.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
: "${PROOF_SEARCH_PROJECT:?set this to a built Lake project that depends on Mathlib}"
export PROOF_SEARCH_DATA="${PROOF_SEARCH_DATA:-$PWD/data}"
lock="${PROOF_SEARCH_LOCK:-$PROOF_SEARCH_DATA/lock}"
id="$1"; shift
dir="$PROOF_SEARCH_DATA/runs/$id"
mkdir -p "$dir" "$(dirname "$lock")"
log="$dir/driver.log"
echo "LAUNCH $(date -Is) id=$id args: $*" >> "$log"
flock -w "${LOCK_WAIT:-1800}" "$lock" "$ROOT/proof_search/kernel_loop/run_locked.sh" "$id" "$@" >> "$log" 2>&1
rc=$?
echo "EXIT $rc $(date -Is)" >> "$log"
printf '{"ts": "%s", "level": "END", "kind": "process_exit", "rc": %d}\n' "$(date -Is)" "$rc" >> "$dir/events.jsonl"
exit $rc
