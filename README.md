# The Reconstructed Theory Has One Mass: Self-Contained Strip Osterwalder-Schrader Reconstruction, Maximal Abelian Bulk Dissipation, Birkhoff-Hilbert Tensorial Obstruction, and Uniform Dobrushin Transfer Gap for Finite Anisotropic Ising Strips

- **AIRR.SCIENCE Record:** https://airr.science/papers/ARR-2026-3NE8S0F70089P8PF/ (Version 2)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Release Tag:** `v1.0.0`
- **Lean Formalization:** Standalone zero-Mathlib Lean 4.36.0 (`lean/IsingStripCore.lean`, `lean/IsingStripOS.lean`, `lean/AuditAxioms.lean` — 35 audited theorems, `-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`)
- **Exact Python/SymPy Suite:** AST-audited 100% zero-float rational/Sturm-interval suite (`src/exact_verify.py`, `src/ast_zero_float_audit.py`, 7/7 `pytest -W error`)

## Reproduce Verification

```bash
cd lean
lean -DwarningAsError=true -o IsingStripCore.olean IsingStripCore.lean
LEAN_PATH=. lean -DwarningAsError=true -o IsingStripOS.olean IsingStripOS.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
pytest -W error -v tests/test_ising_strip.py
```
