"""Pytest suite for ARR-2026-3NE8S0F70089P8PF (v2) — 100% zero-float exact verification."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_01_ast_zero_float_audit() -> None:
    res = ast_zero_float_audit.run_audit(ROOT)
    assert res["passed"], f"AST zero-float audit failed: {res['violations']}"
    assert res["violation_count"] == 0


def test_02_walsh_hadamard_and_beta_dichotomy() -> None:
    res = exact_verify.suite1_walsh_hadamard_and_dichotomy()
    assert len(res["levels"]) == 4
    for row in res["levels"]:
        assert row["ratio_gamma0"] == "21/221"


def test_03_full_strip_os_collapse_quotient_and_intertwining() -> None:
    res = exact_verify.suite2_full_strip_os_collapse_and_intertwining()
    assert len(res["cases"]) == 3
    assert res["cases"][0]["ker_collapse_dim"] == 2
    assert res["cases"][1]["ker_collapse_dim"] == 6
    assert res["cases"][2]["ker_collapse_dim"] == 12


def test_04_birkhoff_tensorial_wall_and_congruence_invariance() -> None:
    res = exact_verify.suite3_birkhoff_tensorial_wall()
    assert res["exhaustive_quadruples"][2]["quadruples_checked"] == 4096
    # At L=29 (width 30), kappa_29 > 0.99
    last = res["wall_table"][-1]
    assert last["L"] == 29
    assert last["kappa_L_decimal"].startswith("0.99")


def test_05_exact_strip_spectra_below_dobrushin_ceiling() -> None:
    res = exact_verify.suite4_exact_strip_eigenvalues_vs_dobrushin()
    assert len(res["spectra"]) == 4
    for row in res["spectra"]:
        assert row["certified_rho_lt_r_star"] is True
        assert row["certified_strictly_positive"] is True


def test_06_maximal_abelian_commutant_and_complex_decay() -> None:
    res = exact_verify.suite5_commutant_and_complex_decay()
    assert all(c["maximal_abelian"] for c in res["commutant_checks"])
    assert len(res["L0_complex_decay"]) == 5


def test_07_multipoint_dobrushin_certificates_and_json_export() -> None:
    rep = exact_verify.run_all()
    certs = rep["suite6_dobrushin_certificates"]["certificates"]
    assert len(certs) == 6
    out = ROOT / "data" / "verification_certificates.json"
    assert out.is_file() and out.stat().st_size > 1000
