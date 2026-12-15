# 联合加性能量的锐对数指数与度量 Poisson 配对相关（Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与致谢)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#验证摘要与致谢)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (8 页)](paper/poisson_pair_correlations_paper.pdf) · [中文译本 PDF (2 页)](paper/poisson_pair_correlations_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含**纯基于 Mathlib** 的无条件 **Lean 4.36.0** 形式化证明与中英文论文，给出高维（$d\ge 2$）联合加性能量界 $E_N=O(N^3/(\log N)^C)$ 的**锐阈值**（$C>1$ 充分、$C=1$ 有反例）、近对角序列 $(n\alpha,(n+\lfloor(\log n)^A\rfloor)\beta)$ 在 **$A=2$ 处的精确相变**，以及一维标量情形下的受限十阶矩界 **$C > 5e\log(5)/3 - 1 \approx 6.2915$**。

---

## 核心定理（11 条 `PPC` 导出定理）

- 高维锐阈值：`PPC.joint_positive`、`PPC.joint_poisson`、`PPC.sharp_endpoint`
- 近对角 $A=2$ 相变：`PPC.log_transition`、`PPC.log_above`、`PPC.log_below`、`PPC.slow_diverges`
- 一维标量界：`PPC.scalar_positive`、`PPC.scalar_poisson`、`PPC.scalar_threshold_lt`、`PPC.scalar_6292`

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `PoissonPairCorrelations-4.36.0-kernel.zip`（73.7 MB），解压后运行：

```bash
python -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

成功标志：导出 SHA-256 `1111dbad0cdee5b3ff876950ddc4d36c7268ea1ccc0042ca8f2aa016d61b5b14`（49,945 条定理），公理严格为 `{Classical.choice, Quot.sound, propext}`，`Lean default kernel accepts the solution`（退出码 `0`）。

---

## 验证摘要与致谢

- **源码规模**：79 个纯 Mathlib 模块，零 `sorry`、零自定义公理。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**，纯基于 Mathlib。**Gemini 4 Neon**（Antigravity）协助完成了审计、跨平台无二进制复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。
