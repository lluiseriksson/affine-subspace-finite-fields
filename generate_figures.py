#!/usr/bin/env python3
"""
generate_figures.py — Publication-grade Computer Modern 3-panel figure for:
  Lluis Eriksson,
  "Affine Subspace Statistics over General Finite Fields F_q^n:
   Dual Bose-Burton Obstructions, Quadratic-Order q-Adic Bounds,
   Exact Ternary Line Statistics, and Refutation of the Poisson 1/e Law"
  (ARR-2026-65ZC55MT378338BH, 2026).
"""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
})


def c_q_inf(q: int, k: int) -> float:
    prod = 1.0
    for i in range(k + 1, 80):
        prod *= (1.0 - q ** (-i))
    return prod


def main() -> None:
    os.makedirs("figures", exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(13.2, 4.15), dpi=300)
    plt.subplots_adjust(left=0.055, right=0.985, bottom=0.145, top=0.885, wspace=0.27)

    # =========================================================================
    # Panel (a): Phase transition q = 2 vs q >= 3 & Refutation of Poisson 1/e
    # =========================================================================
    ax = axes[0]
    qs = [2, 3, 4, 5, 7, 8, 9, 11, 13]
    ub_coprime = [1.0 - 1.0 / q for q in qs]
    lb_linear = [c_q_inf(q, 0) for q in qs]
    pois_lim = 1.0 / math.e

    ax.fill_between(qs, lb_linear, ub_coprime, color="#2b6cb0", alpha=0.14,
                    label=r"$\lambda^*_q(\infty, s)$ band ($q \nmid s$)")
    ax.plot(qs, ub_coprime, "o-", color="#1a365d", markersize=4.8,
            label=r"Thm. 2 UB: $1 - 1/q$")
    ax.plot(qs, lb_linear, "s-", color="#0d9488", markersize=4.6,
            label=r"Thm. 1 LB: $c_q(\infty, 0)$")
    ax.axhline(pois_lim, color="#b91c1c", linestyle="--", linewidth=1.4,
               label=r"Poisson limit $1/e \approx 0.3679$")
    ax.scatter([2], [pois_lim], color="#b91c1c", marker="*", s=85, zorder=6)

    # Highlight phase transition at q = 2 vs q >= 3
    ax.axvline(2.5, color="#64748b", linestyle=":", linewidth=1.1)
    ax.annotate(
        "Poisson beats\nlinear ONLY\nat $q = 2$",
        xy=(2.05, 0.365), xytext=(3.5, 0.21),
        fontsize=7.6, color="#991b1b",
        arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.22", fc="#fef2f2", ec="#fca5a5", lw=0.6),
    )
    ax.annotate(
        r"$c_q(\infty,0) > \frac{1}{2} > \frac{4}{9}$" + "\n" + r"for all $q \geq 3$",
        xy=(3.0, lb_linear[1]), xytext=(5.3, 0.50),
        fontsize=7.7, color="#0f766e",
        arrowprops=dict(arrowstyle="->", color="#0f766e", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.22", fc="#f0fdfa", ec="#5eead4", lw=0.6),
    )

    ax.set_xlim(1.5, 13.6)
    ax.set_ylim(0.14, 1.01)
    ax.set_xticks([2, 3, 5, 7, 9, 11, 13])
    ax.set_xlabel(r"Field order $q$ (prime power)")
    ax.set_ylabel(r"Asymptotic coprime statistic ($k = 0$)")
    ax.set_title(r"(a) Phase Transition at $q = 2$ vs. $q \geq 3$")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92)

    # =========================================================================
    # Panel (b): Exact Ternary Line Statistics lambda*_3(n, 1, 1) & Stability
    # =========================================================================
    ax = axes[1]
    alphas = np.linspace(0.0, 1.0, 601)
    u_curve = np.zeros_like(alphas)
    for i, a in enumerate(alphas):
        if a <= 1.0 / 3.0:
            u_curve[i] = 3.0 * a * (1.0 - a)
        elif a <= 2.0 / 3.0:
            u_curve[i] = (
                3.0 * a - 6.0 * a * a + 3.0 * a**3
                + 3.0 * a * (1.0 - a) * math.sqrt(a * a - a + 1.0 / 3.0)
            )
        else:
            u_curve[i] = 6.0 * a * (1.0 - a) * (1.0 - a)

    # Compute normalized values ((N-1)/N)*lambda*_3(2, 1, 1, A) for ALL 512 subsets of F_3^2
    pts = [(x, y) for x in range(3) for y in range(3)]
    lines = []
    for a_c, b_c in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        for c_val in range(3):
            lines.append([i for i, (x, y) in enumerate(pts) if (a_c * x + b_c * y) % 3 == c_val])
    uniq_pts = set()
    for mask in range(1 << 9):
        p = mask.bit_count()
        g1 = sum(1 for ln in lines if sum((mask >> i) & 1 for i in ln) == 1)
        uniq_pts.add((p / 9.0, (8.0 / 9.0) * (g1 / 12.0)))
    xs_f3 = [t[0] for t in sorted(uniq_pts)]
    ys_f3 = [t[1] for t in sorted(uniq_pts)]

    ax.axhline(2.0 / 3.0, color="#64748b", linestyle="--", linewidth=1.1,
               label=r"Exact ceiling $2/3$")
    ax.fill_between(alphas, u_curve, 2.0 / 3.0, where=(u_curve <= 2.0 / 3.0),
                    color="#f59e0b", alpha=0.14, label=r"Stability defect $\geq \frac{3}{2}(\alpha-\frac{1}{3})^2$")
    ax.plot(alphas, u_curve, color="#1e40af", linewidth=1.8,
            label=r"Thm. 3 Fourier envelope $U(\alpha)$")
    ax.scatter(xs_f3, ys_f3, color="#334155", s=16, alpha=0.72, zorder=4,
               label=r"All $512$ subsets of $\mathbb{F}_3^2$ (scaled)")
    ax.scatter([1.0 / 3.0], [2.0 / 3.0], color="#d97706", edgecolor="#78350f",
               marker="*", s=115, zorder=6, label=r"Affine hyperplane ($\alpha = 1/3$)")

    ax.axvline(1.0 / 3.0, color="#d97706", linestyle=":", linewidth=0.9, alpha=0.7)
    ax.axvline(2.0 / 3.0, color="#94a3b8", linestyle=":", linewidth=0.9, alpha=0.7)

    ax.set_xlim(-0.02, 1.02)
    ax.set_ylim(-0.02, 0.84)
    ax.set_xticks([0.0, 1.0 / 3.0, 0.5, 2.0 / 3.0, 1.0])
    ax.set_xticklabels([r"$0$", r"$1/3$", r"$1/2$", r"$2/3$", r"$1$"])
    ax.set_xlabel(r"Subset density $\alpha = |A|/3^n$")
    ax.set_ylabel(r"Normalized line density $\frac{3^n-1}{3^n}\lambda^*_3(n,1,1,A)$")
    ax.set_title(r"(b) Exact Ternary Line Statistics ($\mathbb{F}_3^n$)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.0)

    # =========================================================================
    # Panel (c): Quadratic-Order O_q(q^{-2k}) Gap Collapse across q in {2,3,4,5,7}
    # =========================================================================
    ax = axes[2]
    colors = {2: "#64748b", 3: "#1d4ed8", 4: "#0d9488", 5: "#d97706", 7: "#9333ea"}
    markers = {2: "o", 3: "s", 4: "^", 5: "D", 7: "v"}

    # Certified Theorem 5(b) + Theorem 4 gaps for k = 1, 2, 3, 4
    cert_ub = {
        (3, 1): 3463.0 / 4000.0,
        (3, 2): 474023.0 / 500000.0,
        (4, 1): 927953.0 / 1000000.0,
        (5, 1): 955251.0 / 1000000.0,
        (7, 1): 244483.0 / 250000.0,
    }
    for q in [2, 3, 4, 5, 7]:
        ks = [1, 2, 3, 4] if q <= 5 else [1, 2, 3]
        qk_vals = []
        gaps = []
        C_q = (q * q - q + 1.0) / (2.0 * q * (q - 1.0) ** 2)
        shift = (q**3 + q - 1) // ((q - 1) ** 2)
        for k in ks:
            lb = c_q_inf(q, k)
            if (q, k) in cert_ub:
                ub = cert_ub[(q, k)]
            elif q == 2 and k == 1:
                ub = 68407.0 / 100000.0
            elif q == 2 and k == 2:
                ub = 79833.0 / 100000.0
            elif q == 2 and k == 3:
                ub = 44341.0 / 50000.0
            else:
                m_star = q**k - shift
                alpha = (1.0 / (q - 1.0)) * (q ** (-k))
                ub = 1.0 - (1.0 - q ** (-m_star)) * alpha + C_q * (q ** (-2 * k))
            gap = ub - lb
            qk_vals.append(q**k)
            gaps.append(gap)
        ax.loglog(qk_vals, gaps, marker=markers[q], color=colors[q], markersize=5.0,
                  label=rf"$\mathbb{{F}}_{{{q}}}$ (Thms. 4 & 5)")

    # Reference O(N^{-2}) slope line
    x_ref = np.array([4.0, 200.0])
    ax.loglog(x_ref, 0.35 * (x_ref ** (-2.0)), "--", color="#111827", linewidth=1.1,
              label=r"Exact $O(q^{-2k})$ slope")

    ax.set_xlim(1.7, 900.0)
    ax.set_ylim(2e-8, 3e-1)
    ax.set_xlabel(r"Valuation scale $q^k$")
    ax.set_ylabel(r"Asymptotic gap $\mathrm{UB}(q,k) - c_q(\infty,k)$")
    ax.set_title(r"(c) Quadratic-Order $O_q(q^{-2k})$ Gap Collapse")
    ax.grid(True, which="both", linestyle=":", alpha=0.4)
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    fig.savefig("figures/fig_fq_affine.pdf", bbox_inches="tight")
    fig.savefig("figures/fig_fq_affine.png", dpi=260, bbox_inches="tight")
    print("Generated figures/fig_fq_affine.pdf and figures/fig_fq_affine.png successfully.")


if __name__ == "__main__":
    main()
