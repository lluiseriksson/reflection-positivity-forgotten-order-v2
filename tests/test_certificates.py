"""Pytest suite (pytest -W error) for ARR-2026-3SDH8JSK73925RXK v2:
  1. AST zero-float gate on src/verify_zero_float.py
  2. Exact symbolic verification of all theorems and rational certificates
  3. Deterministic numerical + Wishart-Loewner audit consistency
  4. Zero viXra references across all repository source files
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402
import numerical_audit as na  # noqa: E402


def test_ast_zero_float_gate() -> None:
    """Strictly forbid float literals, float() casts, .evalf(), numpy, and scipy in verify_zero_float.py."""
    src_path = ROOT / "src" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id in {"float", "numpy", "np", "scipy"}:
            raise AssertionError(f"Forbidden float/numeric identifier at line {node.lineno}: {node.id}")
        if isinstance(node, ast.Attribute) and node.attr in {"evalf", "n", "N"}:
            raise AssertionError(f"Forbidden floating evaluation method at line {node.lineno}: .{node.attr}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if any(bad in alias.name for bad in ("numpy", "scipy", "mpmath", "math")):
                    raise AssertionError(f"Forbidden numeric import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if any(bad in node.module for bad in ("numpy", "scipy", "mpmath", "math")):
                raise AssertionError(f"Forbidden numeric import at line {node.lineno}: {node.module}")


def test_exact_uniform_cross_term() -> None:
    res = vzf.verify_uniform_cross_term_cancellation()
    assert res["cov_same_first"] == "1/3"
    assert res["cov_chain"] == "-1/3"
    assert res["uniform_prefactor"] == "-1/24"
    assert res["sixth_order_eps_coeff"] == "64/45"


def test_exact_tetrahedral() -> None:
    res = vzf.verify_tetrahedral_exact()
    assert res["all_24_orders_verified"] is True
    assert res["anti_automorphism_verified"] is True
    assert res["z0_exact_bracket"] == ["4199/25000", "16797/100000"]
    assert res["A_at_one_third"] == "320/81"
    assert res["y0_exact_bracket"] == ["45569/100000", "4557/10000"]
    assert res["y1_exact_bracket"] == ["7217/10000", "72171/100000"]


def test_exact_four_kick_rational_certificate() -> None:
    res = vzf.verify_four_kick_rational_certificate()
    assert res["U1_theta_3_8_det"] == "0"
    assert res["witness_value"] == "-1/64"
    assert res["nonnormal_counterexample_verified"] is True
    assert res["invisible_counterexample_verified"] is True


def test_numerical_audit_bounds() -> None:
    tet = na.run_tetrahedral_pulse_sweep()
    assert tet["max_operator_error"] < 1e-13
    assert 1.95 < tet["mass_convergence_loglog_slope"] < 2.05
    assert 0.45569 < tet["y0_numeric"] < 0.45570

    rand = na.run_random_balanced_loop_campaign(seed=20261205, n_trials=32)
    assert rand["max_self_adjoint_error"] < 1e-14
    assert rand["min_cosine_bound_margin"] > -1e-14
    assert rand["min_site_gram_eigenvalue"] > -1e-13
    assert rand["min_link_gram_eigenvalue"] > -1e-13
    assert rand["max_sixth_order_remainder_ratio"] <= 1.0 + 1e-12

    wl = na.run_wishart_loewner_audit(seed=20261205, n_mc=100)
    assert wl["K_rank"] == 2  # strictly singular 4x4 covariance
    assert wl["empirical_coverage_half_step_singular_K"] >= 0.90
    assert wl["empirical_coverage_integer_step_T2_singular_K"] >= 0.90


def test_zero_vixra_mentions_in_code() -> None:
    for ext in ("*.lean", "*.py", "*.tex", "*.bib", "*.md"):
        for path in ROOT.rglob(ext):
            if path.name == "test_certificates.py":
                continue
            txt = path.read_text(encoding="utf-8", errors="ignore").lower()
            assert "vixra" not in txt, f"Found forbidden vixra mention in {path}"
