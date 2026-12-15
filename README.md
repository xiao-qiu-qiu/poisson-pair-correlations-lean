# A Sharp Logarithmic Exponent for Joint Additive Energy and Metric Poissonian Pair Correlation (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (8 pages)](paper/poisson_pair_correlations_paper.pdf) · [中文译本 PDF (2 pages)](paper/poisson_pair_correlations_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and self-contained manuscript establishing:
1. **Sharp high-dimensional joint-energy threshold ($d \ge 2$)**: joint additive energy $E_N = O(N^3 / (\log N)^C)$ is sufficient for metric Poissonian pair correlation for every **$C > 1$** (for arbitrary coordinatewise-injective integer sequences, with anisotropic scaling, offsets, and deterministic point phases), while **$C = 1$ fails** via an explicit counterexample;
2. **Exact near-diagonal phase transition at $A = 2$**: for $(n\alpha, (n + \lfloor(\log n)^A\rfloor)\beta)$, metric Poissonian pair correlation holds a.e. iff $A > 2$, and square-window counts diverge to $+\infty$ for all $A \le 2$;
3. **One-dimensional restricted tenth-moment bound**: $C > 5e\log(5)/3 - 1 \approx 6.2915$ (`PPC.scalar_6292`).

---

## Main Results (11 Exported Theorems in `PPC`)

All eleven declarations reside in [`lean/src/PCPoisson.lean`](lean/src/PCPoisson.lean):
- **High-dimensional sharp threshold**: `PPC.joint_positive`, `PPC.joint_poisson`, `PPC.sharp_endpoint`
- **Near-diagonal $A = 2$ transition & slow perturbations**: `PPC.log_transition`, `PPC.log_above`, `PPC.log_below`, `PPC.slow_diverges`
- **1D restricted tenth moment**: `PPC.scalar_positive`, `PPC.scalar_poisson`, `PPC.scalar_threshold_lt`, `PPC.scalar_6292`

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `PoissonPairCorrelations-4.36.0-kernel.zip` (73.7 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with your own official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 1111dbad0cdee5b3ff876950ddc4d36c7268ea1ccc0042ca8f2aa016d61b5b14` (`poisson-pair-correlations.jsonl`, 474,168,347 bytes, 49,945 theorem records)
- All 11 `PPC.*` targets present; axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 79 pure-Mathlib modules, zero `sorry`, zero custom axioms.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The core mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
