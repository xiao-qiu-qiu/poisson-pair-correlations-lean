# Independent Verification Guide — Joint Additive Energy & Metric Poisson Pair Correlations (`PPC`)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip the binary-free cross-platform kernel bundle `PoissonPairCorrelations-4.36.0-kernel.zip` (73.7 MB, SHA-256 `592012a0a2fd6b652f132135832b289dd2d5e0c5914e16a18653d17ed08ef064`).
3. Run:

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 1111dbad0cdee5b3ff876950ddc4d36c7268ea1ccc0042ca8f2aa016d61b5b14` (`poisson-pair-correlations.jsonl`, 474,168,347 bytes, 49,945 theorem records)
- All 11 `PPC.*` targets verified (`joint_positive`, `joint_poisson`, `sharp_endpoint`, `slow_diverges`, `log_above`, `log_below`, `log_transition`, `scalar_positive`, `scalar_poisson`, `scalar_threshold_lt`, `scalar_6292`)
- `Axioms Classical.choice, Quot.sound, propext` · `Lean default kernel accepts the solution`
