import IsingStripOS

/-!
# Axiom Audit for `IsingStrip` (ARR-2026-3NE8S0F70089P8PF v2)

Prints `#print axioms` for all 35 substantive theorems across `IsingStripCore.lean`
and `IsingStripOS.lean`. CI verifies zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero `Lean.trustCompiler`.
-/

-- Section 1: Walsh-Hadamard Character Factorization & Sharp K_beta Positivity Dichotomy (7 theorems)
#print axioms IsingStrip.walshChar_sq
#print axioms IsingStrip.prodBondKernel_symm
#print axioms IsingStrip.prodBondKernel_pos
#print axioms IsingStrip.prodBondKernel_walsh_expansion
#print axioms IsingStrip.prodBondKernel_quad_nonneg
#print axioms IsingStrip.prodBondKernel_neg_witness_exact
#print axioms IsingStrip.prodBondKernel_neg_witness_lt_zero

-- Section 2: Full-Strip Half-Path Collapse, Site/Bond RP, Quotient, & Intertwining (12 theorems)
#print axioms IsingStrip.siteReflPairing_eq_siteForm_collapse
#print axioms IsingStrip.siteReflPairing_self_nonneg
#print axioms IsingStrip.siteReflPairing_null_iff_collapse_zero
#print axioms IsingStrip.collapse_sectionMap_right_inv
#print axioms IsingStrip.sectionMap_injective
#print axioms IsingStrip.bondReflPairing_eq_bondForm_collapse
#print axioms IsingStrip.bondReflPairing_gram_nonneg
#print axioms IsingStrip.transferOp_forced_unique
#print axioms IsingStrip.qDress_isometry
#print axioms IsingStrip.qDress_intertwines_transferOp
#print axioms IsingStrip.qDress_intertwines_transferOp_pow
#print axioms IsingStrip.os_multistep_measure_pairing

-- Section 3: Exact Birkhoff-Hilbert Projective-Diameter Tensorial Wall (6 theorems)
#print axioms IsingStrip.crossRatio_diag_congruence_inv
#print axioms IsingStrip.spin_cross_term_bound
#print axioms IsingStrip.spin_sum_cross_bound
#print axioms IsingStrip.antipodal_cross_attains_max
#print axioms IsingStrip.birkhoffCoeff_one_sub_bound
#print axioms IsingStrip.birkhoff_tensorial_wall_nogo

-- Section 4: Maximal Abelian Commutant, Bulk Dissipation, Real & Complex Decay (6 theorems)
#print axioms IsingStrip.commutant_diag_eq_diag
#print axioms IsingStrip.vacuum_bulk_invariance
#print axioms IsingStrip.projected_pow_identity
#print axioms IsingStrip.offdiag_connected_decay_all_n
#print axioms IsingStrip.real_connected_decay_all_n
#print axioms IsingStrip.complex_connected_decay_all_n

-- Section 5: Ordered-Field Dobrushin Contraction & Rational Non-Vacuity Certificates (4 theorems)
#print axioms IsingStrip.dobrushin_single_site_tanh_contraction
#print axioms IsingStrip.dobrushin_rate_le_alpha
#print axioms IsingStrip.nonvacuity_witness_tenth
#print axioms IsingStrip.nonvacuity_exact_rational_matrix_benchmark
