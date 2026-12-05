#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-3SDH8JSK73925RXK v2."""
from __future__ import annotations

import hashlib
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def exact_lambda(y: np.ndarray) -> np.ndarray:
    s = np.sin(np.sqrt(3.0) * y) / np.sqrt(3.0)
    z = s * s
    A = 512.0 * z ** 4 - 256.0 * z ** 3 + 64.0 * z ** 2
    return (A - 3.0) * (A - 1.0) / 3.0


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "lines.linewidth": 1.7,
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.8), constrained_layout=True)

    # Panel A: Tetrahedral OS positivity window
    ax = axes[0, 0]
    y = np.linspace(0.0, 0.50, 500)
    lam = exact_lambda(y)
    S = 4.0 * math.sqrt(3.0)
    y_univ_max = math.pi / (8.0 * S)
    y_u = np.linspace(0.0, y_univ_max, 200)
    cos_lb = np.cos(4.0 * y_u * S)
    y0 = 0.455698535295322

    ax.plot(y, lam, color="#1f4e79", label=r"exact $\lambda(y)$")
    ax.plot(y_u, cos_lb, "--", color="#c0392b", label=r"universal $\cos(4yS)$")
    ax.axhline(0.0, color="black", linewidth=0.8, alpha=0.6)
    ax.axvline(y0, color="#2e7d32", linestyle=":", linewidth=1.3, label=r"$y_0 \approx 0.455699$")
    ax.scatter([y0], [0.0], color="#2e7d32", s=28, zorder=5)
    ax.set_xlabel(r"physical pulse $y$")
    ax.set_ylabel(r"transfer eigenvalue")
    ax.set_title(r"(a) Tetrahedral OS positivity window")
    ax.set_xlim(0.0, 0.50)
    ax.set_ylim(-0.22, 1.08)
    ax.legend(loc="lower left", frameon=True)

    # Panel B: OS mass convergence
    ax = axes[0, 1]
    y_m = np.geomspace(0.01, 0.20, 300)
    lam_m = exact_lambda(y_m)
    m_y = -np.log(lam_m) / (4.0 * y_m ** 4)
    m_ser = (64.0 / 3.0) - 128.0 * y_m ** 2 + (46528.0 / 45.0) * y_m ** 4
    ax.semilogx(y_m, m_y, color="#1f4e79", label=r"exact $m_y$")
    ax.semilogx(y_m, m_ser, "--", color="#d35400", label=r"series through $y^4$")
    ax.axhline(64.0 / 3.0, color="#2e7d32", linestyle=":", linewidth=1.3, label=r"frame gap $64/3$")
    ax.set_xlabel(r"physical pulse $y$")
    ax.set_ylabel(r"OS mass $m_y$")
    ax.set_title(r"(b) Physical mass-gap convergence")
    ax.set_ylim(16.0, 22.0)
    ax.legend(loc="lower left", frameon=True)

    # Panel C: Finite nuclear index decay
    ax = axes[1, 0]
    ns = np.arange(0, 81)
    for yv, col in [(0.12, "#1f4e79"), (0.20, "#d35400"), (0.30, "#2e7d32")]:
        lv = float(exact_lambda(np.array([yv]))[0])
        nu = 3.0 * (lv ** ns)
        ax.semilogy(ns, nu, color=col, label=rf"$y = {yv:.2f}$ ($\lambda = {lv:.4f}$)")
    ax.set_xlabel(r"transfer steps $n$")
    ax.set_ylabel(r"finite nuclear index $\nu_y(n)$")
    ax.set_title(r"(c) Exponential decay of $\nu_y(n) = 3\lambda(y)^n$")
    ax.set_ylim(1e-16, 10.0)
    ax.legend(loc="lower left", frameon=True)

    # Panel D: Degree-one Hausdorff localizer U_1^theta (FIXED axis label!)
    ax = axes[1, 1]
    b = [45 / 88, 1377 / 7744, 42849 / 681472, 1351809 / 59969536]
    cs = np.linspace(2.4, 4.6, 300)
    lmin = []
    for c_val in cs:
        th = 2.0 / (c_val + 2.0)
        U1 = np.array([[th * b[0] - b[1], th * b[1] - b[2]],
                       [th * b[1] - b[2], th * b[2] - b[3]]])
        lmin.append(float(np.linalg.eigvalsh(U1).min()))
    ax.plot(cs, lmin, color="#1f4e79", label=r"$\lambda_{\min}(U_1^\theta)$")
    ax.axhline(0.0, color="black", linewidth=0.8, alpha=0.6)
    ax.axvline(10.0 / 3.0, color="#2e7d32", linestyle=":", linewidth=1.3, label=r"true gap $10/3$")
    # Mark refuted claim c = 4
    th4 = 1.0 / 3.0
    U1_4 = np.array([[th4 * b[0] - b[1], th4 * b[1] - b[2]],
                     [th4 * b[1] - b[2], th4 * b[2] - b[3]]])
    lmin4 = float(np.linalg.eigvalsh(U1_4).min())
    ax.scatter([10.0 / 3.0, 4.0], [0.0, lmin4], color=["#2e7d32", "#c0392b"], s=32, zorder=5)
    ax.annotate(r"refuted $c=4$", xy=(4.0, lmin4), xytext=(3.65, lmin4 - 0.0045),
                arrowprops={"arrowstyle": "->", "color": "#c0392b", "lw": 1.0},
                color="#c0392b", fontsize=8.5)
    ax.set_xlabel(r"claimed frame gap $c$")
    ax.set_ylabel(r"$\lambda_{\min}(U_1^\theta)$")
    ax.set_title(r"(d) Exact degree-1 Hausdorff localizer")
    ax.legend(loc="lower left", frameon=True)

    out_pdf = Path(__file__).resolve().parents[1] / "figures" / "fig1_tetrahedral_and_hausdorff.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    digest = hashlib.sha256(out_pdf.read_bytes()).hexdigest()
    print(f"FIGURE 1 GENERATED! sha256={digest}")


if __name__ == "__main__":
    main()
