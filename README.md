# Affine Subspace Statistics over General Finite Fields $\mathbb{F}_q^n$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Identifier:** `ARR-2026-65ZC55MT378338BH`  
**Live Paper:** `https://airr.science/papers/ARR-2026-65ZC55MT378338BH/`

## Overview

This repository contains the manuscript (`paper.tex`, `paper.pdf`), Computer Modern figure generator (`generate_figures.py`), zero-dependency constructive Lean 4.31.0 formalization (`Lean4/`), and dual AST-audited zero-float stdlib Python verifiers (`verify_zero_float.py`, `verify_independent.py`) for:

> **Lluis Eriksson**, *Affine Subspace Statistics over General Finite Fields $\mathbb{F}_q^n$: Dual Bose–Burton Obstructions, Quadratic-Order $q$-Adic Bounds, Exact Ternary Line Statistics, and Refutation of the Poisson $1/e$ Law* (2026).

### Main Results

1. **Theorem 1 (Universal $q$-Adic Dichotomy & Global Refutation of the Poisson $1/e$ Law for $q \ge 3$):**
   $\lambda^*_q(d, s) = 1 \iff s \in \{0, q^d\}$, and for every prime power $q \ge 3$ and every $d \ge 1$,
   $$\lambda^*_q(d, 1) \ge c_q(d, 0) = \prod_{i=1}^d (1 - q^{-i}) > \frac{q - 2}{q - 1} \ge \frac{1}{2} > \frac{4}{9} \ge (1 - q^{-d})^{q^d - 1} \to \frac{1}{e},$$
   strictly refuting the binary Poisson optimality law across all $q \ge 3$ and giving $\lim_{q \to \infty} \inf_{d \ge 1} \lambda^*_q(d, 1) = 1$.

2. **Theorem 2 (7-Line Dual Bose–Burton Hyperplane Badness Theorem & Universal Coprime Ceiling):**
   Every $S \subseteq \mathbb{F}_q^{d+m}$ with $|S| = q^m s$ ($s = j \cdot q^k$, $q \nmid j$) has at least $q \cdot \frac{q^{d-k} - 1}{q - 1}$ off-target affine hyperplanes. Immediately yields exact affine-plane line statistics $\lambda^*_q(2, 1, s) = \frac{q}{q+1}$ for all $q \ge 2, 1 \le s \le q - 1$, and the universal coprime ceiling $\lambda^*_q(d, s) \le 1 - \frac{q^d - 1}{q^{d+1} - 1} \to 1 - \frac{1}{q}$.

3. **Theorem 3 (Exact Finite-Dimension Ternary Line Statistics & Quantitative Hyperplane Stability):**
   For every $n \ge 2$, $\lambda^*_3(n, 1, 1) = \lambda^*_3(n, 1, 2) = \frac{2 \cdot 3^{n-1}}{3^n - 1} \to \frac{2}{3}$, uniquely attained by affine hyperplanes (and their complements), with explicit quadratic stability $\ge \frac{3^n}{3^n - 1} \cdot \frac{3}{2}(\alpha - \frac{1}{3})^2$ on $[\frac{1}{3}, \frac{2}{3}]$ and $\ge \frac{3^n}{3^n - 1}(\frac{2}{3} - 6\alpha(1-\alpha)^2) \ge \frac{2}{9}$ on $[\frac{2}{3}, 1]$.

4. **Theorem 4 (Sharp $q$-Ary Weighted Bonferroni–Fourier Kernel & Universal $O_q(q^{-2k})$ Bounds):**
   Proves the sharp pointwise kernel constant $\gamma_q = 1 - \frac{q - 1}{q^2} = \frac{q^2 - q + 1}{q^2}$ for all $q \ge 2$ and lifts it via a $q$-adic multi-scale hierarchy to explicit finite dimension $n = d + m^*(q, k)$, $m^*(q, k) = q^k - \lfloor \frac{q^3 + q - 1}{(q - 1)^2} \rfloor$, pinning the asymptotic gap $\lambda^*_q(d, j \cdot q^k) - c_q(d, k)$ to at most $\frac{q^3 - 2q + 1}{2q(q - 1)^2(q + 1)} q^{-2k} + \frac{q^{-m^*(q, k) - k}}{q - 1} + O_q(q^{-3k})$.

5. **Theorem 5 (Closed-Form Dimension-$(d+2)$ Bound & Pure-Rational $m = 10$ Concavity Certificates):**
   Exact dimension-$(d+2)$ bound for $k = 1$ beating dimension $d + 1$ for all $q \ge 2, d \ge 2$, plus $172$-segment pure-rational concavity certificates for $(q, k) \in \{(3, 1), (3, 2), (4, 1), (5, 1), (7, 1)\}$.

## Reproducibility

```bash
# 1. Dual AST-audited zero-float stdlib Python verifiers
python3 verify_zero_float.py
python3 verify_independent.py

# 2. Constructive Lean 4.31.0 build & axiom audit (43 theorems, 0 sorry, 0 warnings, 0 Classical.choice)
cd Lean4 && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
