"""Where things are. Everything can be set through the environment."""
import os
from pathlib import Path

# A built Lake project that depends on Mathlib. Its `lean-toolchain` must be the one Pantograph was built with.
PROJECT = Path(os.environ.get("PROOF_SEARCH_PROJECT", ".")).resolve()
# The library inside it that a benchmark is made from, e.g. "SpectralArithmetic".
LIBRARY = os.environ.get("PROOF_SEARCH_LIBRARY", "")
# Benchmarks and runs are written here.
DATA = Path(os.environ.get("PROOF_SEARCH_DATA", "data")).resolve()
CORPUS = DATA / "corpus"
RUNS = DATA / "runs"
# One heavy job at a time: runs and proofs wait for this file.
LOCK = Path(os.environ.get("PROOF_SEARCH_LOCK", DATA / "lock")).resolve()
# Memory limit for one Lean check, and for a run's driver.
MEMORY = os.environ.get("PROOF_SEARCH_MEMORY", "14G")
