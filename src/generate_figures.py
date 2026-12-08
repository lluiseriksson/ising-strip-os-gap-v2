"""Generate publication-grade vector PDF figures for ARR-2026-3NE8S0F70089P8PF (v2)."""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
CERT_PATH = ROOT / "data" / "verification_certificates.json"


def main() -> None:
    certs = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
    })

    # --- Figure 1: Birkhoff Tensorial Wall vs Uniform Dobrushin Ceiling & Complex Decay ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    beta_q = math.log(11.0 / 10.0)
    Ls = np.arange(0, 31)
    kappa = np.tanh(beta_q * (Ls + 1))
    alg_lb = 1.0 - 1.0 / (1.0 + 0.1 * (Ls + 1))
    r_star = float(certs["suite4_exact_strip_spectra"]["r_star_decimal"])
    dob_sum = float(certs["suite4_exact_strip_spectra"]["dobrushin_sum_decimal"])

    spec_L = [row["L"] for row in certs["suite4_exact_strip_spectra"]["spectra"]]
    spec_rho = [float(row["rho_L_hi_decimal"]) for row in certs["suite4_exact_strip_spectra"]["spectra"]]

    ax1.plot(Ls, kappa, color="#b91c1c", lw=2.2, label=r"Birkhoff wall $\kappa_L = \tanh(|\beta|(L+1))$")
    ax1.plot(Ls, alg_lb, color="#ea580c", lw=1.4, ls="--", label=r"Algebraic lower bound $1 - (1 + \frac{1}{10}(L+1))^{-1}$")
    ax1.axhline(dob_sum, color="#64748b", lw=1.5, ls=":", label=rf"Dobrushin sum $\alpha_{{\mathrm{{eff}}}} \approx {dob_sum:.3f}$")
    ax1.axhline(r_star, color="#1d4ed8", lw=2.0, ls="-.", label=rf"Uniform sharp rate $r_* \approx {r_star:.4f}$")
    ax1.scatter(spec_L, spec_rho, color="#047857", s=48, zorder=5, label=r"Exact $\lambda_2(L)/\lambda_1(L)$ ($L=0,1,2,3$)")
    ax1.set_xlabel(r"Spatial strip index $L$ (width $L+1$)")
    ax1.set_ylabel(r"Contraction factor")
    ax1.set_title(r"(a) Tensorial Wall vs. Volume-Uniform Gap ($e^\beta=\frac{11}{10}, e^{\gamma/2}=\frac{21}{20}$)")
    ax1.set_xlim(-0.5, 30.5)
    ax1.set_ylim(0.0, 1.05)
    ax1.legend(loc="center right", framealpha=0.92)

    # Panel (b): Connected correlation decay vs n
    ns = np.arange(0, 11)
    tb = 21.0 / 221.0
    kap10 = math.tanh(beta_q * 11)
    kap20 = math.tanh(beta_q * 21)
    ax2.semilogy(ns, (kap20 ** ns), color="#b91c1c", lw=1.8, ls="--", label=rf"Birkhoff envelope $\kappa_{{20}}^n$ ($\kappa_{{20}}={kap20:.3f}$)")
    ax2.semilogy(ns, (kap10 ** ns), color="#ea580c", lw=1.6, ls=":", label=rf"Birkhoff envelope $\kappa_{{10}}^n$ ($\kappa_{{10}}={kap10:.3f}$)")
    ax2.semilogy(ns, (r_star ** ns), color="#1d4ed8", lw=2.2, label=r"Uniform Dobrushin envelope $r_*^n$ (all $L \geq 0$)")
    ax2.semilogy(ns, (tb ** ns), color="#047857", lw=1.8, ls="-.", label=r"Uncoupled ($\gamma=0$) exact decay $(\tanh\beta)^n$")
    ax2.set_xlabel(r"Temporal separation $n$")
    ax2.set_ylabel(r"Normalized connected correlation envelope")
    ax2.set_title(r"(b) Uniform Exponential Decay vs. Failing Birkhoff Bounds")
    ax2.set_xlim(0, 10)
    ax2.set_ylim(1e-11, 2.0)
    ax2.legend(loc="lower left", framealpha=0.92)

    fig.savefig(FIG_DIR / "fig1_birkhoff_wall_vs_dobrushin.pdf")
    plt.close(fig)

    # --- Figure 2: Dobrushin Window vs Onsager Curve & Walsh-Hadamard Spectrum Dichotomy ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    betas = np.linspace(0.0, 0.56, 400)
    dob_gamma = np.arctanh(np.clip(0.5 - np.tanh(betas), 0.0, 0.9999))
    mask_dob = np.tanh(betas) <= 0.5

    b_ons = np.linspace(0.05, 0.85, 400)
    g_ons = 0.5 * np.arcsinh(1.0 / np.sinh(2.0 * b_ons))

    ax1.fill_between(betas[mask_dob], 0.0, dob_gamma[mask_dob], color="#dbeafe", alpha=0.85,
                     label=r"Dobrushin window $2\tanh|\beta|+2\tanh|\gamma|<1$")
    ax1.plot(betas[mask_dob], dob_gamma[mask_dob], color="#1d4ed8", lw=2.0)
    ax1.plot(b_ons, g_ons, color="#b91c1c", lw=2.0, ls="--", label=r"2D Onsager critical curve $\sinh(2\beta)\sinh(2\gamma)=1$")

    # Mark certified points
    pts = [
        (0.1, 0.1, r"v1 witness ($\frac{1}{10},\frac{1}{10}$)"),
        (math.log(11.0 / 10.0), 2.0 * math.log(21.0 / 20.0), r"Exact $\mathbb{Q}$-matrix"),
        (0.05, 0.2, None),
        (0.2, 0.05, None),
        (0.2, 0.2, r"($\frac{1}{5},\frac{1}{5}$)"),
    ]
    for bx, gx, lbl in pts:
        ax1.scatter([bx], [gx], color="#047857", s=42, zorder=5)
        if lbl:
            dx = 0.015 if bx < 0.15 else 0.015
            dy = 0.025 if "Exact" not in lbl else -0.045
            ax1.annotate(lbl, (bx, gx), xytext=(bx + dx, gx + dy), fontsize=8.0,
                         arrowprops=dict(arrowstyle="-", lw=0.7, color="#334155"))

    ax1.set_xlabel(r"Temporal coupling $|\beta|$")
    ax1.set_ylabel(r"Spatial coupling $|\gamma|$")
    ax1.set_title(r"(a) Certified Dobrushin Regime vs. 2D Critical Boundary")
    ax1.set_xlim(0.0, 0.72)
    ax1.set_ylim(0.0, 0.72)
    ax1.legend(loc="upper right", framealpha=0.92)

    # Panel (b): Exact Walsh-Hadamard normalized eigenvalues (tanh beta)^|A| for L=3 (|A| in {0,1,2,3,4})
    ks = np.arange(0, 5)
    t_val = 21.0 / 221.0
    ev_pos = np.array([(t_val ** k) for k in ks])
    ev_neg = np.array([((-t_val) ** k) for k in ks])
    width = 0.34
    ax2.bar(ks - width / 2, ev_pos, width=width, color="#1d4ed8", alpha=0.88,
            label=r"$\beta > 0$ ($\tanh\beta = +\frac{21}{221}$): all $\mu_A > 0$")
    ax2.bar(ks + width / 2, ev_neg, width=width, color="#dc2626", alpha=0.88,
            label=r"$\beta < 0$ ($\tanh\beta = -\frac{21}{221}$): odd $|A|$ negative")
    ax2.axhline(0.0, color="#0f172a", lw=1.0)
    ax2.set_xticks(ks)
    ax2.set_xticklabels([f"|A|={k}\n(mult {math.comb(4, k)})" for k in ks])
    ax2.set_ylabel(r"Normalized eigenvalue $(\tanh\beta)^{|A|}$")
    ax2.set_title(r"(b) Walsh-Hadamard Spectrum of $K_{\beta,3}$ ($\beta \geq 0$ Dichotomy)")
    ax2.set_ylim(-0.16, 1.08)
    ax2.legend(loc="upper right", framealpha=0.92)

    fig.savefig(FIG_DIR / "fig2_dobrushin_phase_and_walsh_spectrum.pdf")
    plt.close(fig)
    print("Generated both vector PDF figures cleanly.")


if __name__ == "__main__":
    main()
