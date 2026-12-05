# Reflection Positivity and Exact Gap Certificates from Forgotten Quantum Order (v2)

[![AIRR Record](https://img.shields.io/badge/AIRR-ARR--2026--3SDH8JSK73925RXK-blue)](https://airr.science/papers/ARR-2026-3SDH8JSK73925RXK/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Standalone zero-Mathlib **Lean 4.36.0** formalization, AST-audited zero-float **SymPy** verifier, deterministic numerical/Wishart-Loewner audit, and LaTeX source for:

> **Lluis Eriksson**, *Reflection Positivity and Exact Gap Certificates from Forgotten Quantum Order* (Version 2, 5 December 2026), AIRR Record [`ARR-2026-3SDH8JSK73925RXK`](https://airr.science/papers/ARR-2026-3SDH8JSK73925RXK/).

## Verification Summary

| Layer | File(s) | Scope | Status |
| :--- | :--- | :--- | :--- |
| **Lean 4.36.0** (zero-Mathlib) | `lean/ReflectionPositivityCore.lean`, `lean/TetrahedralCertificate.lean`, `lean/HausdorffCertificates.lean`, `lean/AuditAxioms.lean` | 31 exported theorems (`0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`) | Verified (`-DwarningAsError=true`) |
| **Zero-float SymPy** | `src/verify_zero_float.py` | AST-audited zero-float exact verification of Prop. 4.1, all 24 tetrahedral orders, anti-automorphism, series, rational root bracket, rational localizers, and counterexamples | Verified (`pytest -W error`) |
| **Numerical & Wishart Audit** | `src/numerical_audit.py` | 48-pulse tetrahedral sweep, 128 random balanced loops, 400-trial singular-K Wishart-Loewner Monte Carlo (half-step & integer-step T^2) | Verified |
| **Figures & Paper** | `src/generate_figures.py`, `paper.tex`, `references.bib` | Vector PDF Figure 1 + canonical AIRR v2 manuscript | Verified |

## Quick Reproduction

```bash
cd lean
lean -DwarningAsError=true -o ReflectionPositivityCore.olean ReflectionPositivityCore.lean
lean -DwarningAsError=true -o TetrahedralCertificate.olean TetrahedralCertificate.lean
lean -DwarningAsError=true -o HausdorffCertificates.olean HausdorffCertificates.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

python3 src/verify_zero_float.py
python3 src/numerical_audit.py
python3 src/generate_figures.py
pytest -W error -v tests/test_certificates.py
```

## Author & Contact

Lluis Eriksson — Independent Researcher, Östersund, Sweden (`editor@airr.science`).
