# Verification Ledger — ARR-2026-3SDH8JSK73925RXK (v2)

- **Manuscript:** *Reflection Positivity and Exact Gap Certificates from Forgotten Quantum Order* (Version 2)
- **Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)
- **Canonical AIRR URL:** https://airr.science/papers/ARR-2026-3SDH8JSK73925RXK/
- **Repository:** https://github.com/lluiseriksson/reflection-positivity-forgotten-order-v2 (tag `v1.0.0`)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Audit
- Compiler: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, Release)`
- Flags: `lean -DwarningAsError=true`
- Exported theorems audited in `lean/AuditAxioms.lean`: **31**
- `sorryAx`: **0** | `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`): **0** | Custom axioms: **0** | Warnings: **0**

## 2. AST-Audited Zero-Float SymPy Audit
- Script: `src/verify_zero_float.py`
- AST gate (`tests/test_certificates.py::test_ast_zero_float_gate`): PASSED (0 float literals, 0 `float()`, 0 `.evalf()`, 0 `numpy`/`scipy`/`math` imports)
- Output `data/exact_certificates.json` SHA-256: `3a5eede06375677ab251f6f66f0633ccf1524284258189befea2b10f25181411`

## 3. Deterministic Numerical & Wishart-Loewner Audit
- Script: `src/numerical_audit.py` (seed `20261205`)
- Output `data/numerical_audit.json` SHA-256: `32712db4a48d15b0acabd9e613e2b95999051e19ee683d033c8898e3858c0049`
- Figure 1 (`figures/fig1_tetrahedral_and_hausdorff.pdf`) SHA-256: `acd836746ebe9dc6fca3df4b9dfc1534014539da59c098772973aa7270551fc9`

## 4. Test Suite
- `pytest -W error -v tests/test_certificates.py`: **6/6 PASSED**
