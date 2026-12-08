import IsingStripCore

/-!
# IsingStripOS: Strip OS Reconstruction, Birkhoff-Hilbert Tensorial Wall,
# Maximal Abelian Commutant, Bulk Dissipation, and Dobrushin Certificates

Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-3NE8S0F70089P8PF (v2).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-3NE8S0F70089P8PF (v2)
License: MIT
-/

namespace IsingStrip

open Lean.Grind

/-! ## Section 1: Full-Strip Half-Path Collapse, Site/Bond RP, Quotient, & Intertwining -/

section StripOSField

variable {F : Type} [Field F]

/-- Boundary-collapse map summing half-path observable `H` against half-strip Gibbs weight `wh`. -/
def collapse {p m : Nat} (wh : Fin p → Fin m → F) (H : Fin p → Fin m → F) : Vec F m :=
  fun σ => finSum p (fun x => H x σ * wh x σ)

/-- Full-strip site-reflected Gibbs pairing across the central time slice `t = N`. -/
def siteReflPairing {p m : Nat} (wh : Fin p → Fin m → F) (w : Vec F m)
    (H1 H2 : Fin p → Fin m → F) : F :=
  finSum p (fun x => finSum p (fun y => finSum m (fun σ =>
    H1 x σ * H2 y σ * wh x σ * w σ * wh y σ)))

/-- Full-strip bond-reflected Gibbs pairing across the central temporal bond `(N, N+1)`. -/
def bondReflPairing {p m : Nat} (wh : Fin p → Fin m → F) (w : Vec F m) (K : Mat F m)
    (H1 H2 : Fin p → Fin m → F) : F :=
  finSum p (fun x => finSum p (fun y => finSum m (fun σ => finSum m (fun τ =>
    H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ))))

/-- Boundary site inner product `<u, v>_site = sum_σ w(σ) u(σ) v(σ)`. -/
def siteForm {m : Nat} (w : Vec F m) (u v : Vec F m) : F :=
  finSum m (fun σ => w σ * u σ * v σ)

/-- Boundary bond bilinear form `<u, v>_bond = sum_{σ,τ} w(σ) u(σ) K(σ,τ) w(τ) v(τ)`. -/
def bondForm {m : Nat} (w : Vec F m) (K : Mat F m) (u v : Vec F m) : F :=
  finSum m (fun σ => finSum m (fun τ => w σ * u σ * K σ τ * (w τ * v τ)))

/-- Constructive right-inverse section `E_{x0} : F^m -> F^{p x m}` anchored at reference past path `x0`. -/
def sectionMap {p m : Nat} (wh : Fin p → Fin m → F) (x0 : Fin p) (u : Vec F m) :
    Fin p → Fin m → F :=
  fun x σ => if x = x0 then u σ / wh x0 σ else 0

/-- OS-forced transfer operator `T_OS = K D_w` acting on boundary vectors. -/
def osTransferOp {m : Nat} (w : Vec F m) (K : Mat F m) : Mat F m :=
  fun σ τ => K σ τ * w τ

/-- Positive diagonal dressing `(Q_L u)(σ) = sw(σ) u(σ)` where `w(σ) = sw(σ)^2`. -/
def qDress {m : Nat} (sw : Vec F m) (u : Vec F m) : Vec F m :=
  fun σ => sw σ * u σ

/-- Symmetrised transfer kernel `S_L(σ,τ) = sw(σ) K(σ,τ) sw(τ)`. -/
def symTransfer {m : Nat} (sw : Vec F m) (K : Mat F m) : Mat F m :=
  fun σ τ => sw σ * K σ τ * sw τ

/-- Theorem 8: Exact factorization of the full-strip site-reflected Gibbs sum through `collapse`. -/
theorem siteReflPairing_eq_siteForm_collapse {p m : Nat}
    (wh : Fin p → Fin m → F) (w : Vec F m) (H1 H2 : Fin p → Fin m → F) :
    siteReflPairing wh w H1 H2 = siteForm w (collapse wh H1) (collapse wh H2) := by
  unfold siteReflPairing siteForm collapse
  have h1 : finSum p (fun x => finSum p (fun y => finSum m (fun σ =>
      H1 x σ * H2 y σ * wh x σ * w σ * wh y σ))) =
      finSum p (fun x => finSum m (fun σ => finSum p (fun y =>
      H1 x σ * H2 y σ * wh x σ * w σ * wh y σ))) := by
    apply finSum_congr; intro x; exact finSum_swap _
  rw [h1, finSum_swap]
  apply finSum_congr; intro σ
  have h2 : finSum p (fun x => finSum p (fun y => H1 x σ * H2 y σ * wh x σ * w σ * wh y σ)) =
      finSum p (fun x => (w σ * (H1 x σ * wh x σ)) * finSum p (fun y => H2 y σ * wh y σ)) := by
    apply finSum_congr; intro x
    rw [← finSum_mul_left]
    apply finSum_congr; intro y; grind
  rw [h2, finSum_mul_right, finSum_mul_left]

/-- Theorem 11: Constructive right-inverse section `collapse (sectionMap x0 u) = u`. -/
theorem collapse_sectionMap_right_inv {p m : Nat}
    {wh : Fin p → Fin m → F} (x0 : Fin p) (hwh : ∀ σ, wh x0 σ ≠ 0) (u : Vec F m) :
    collapse wh (sectionMap wh x0 u) = u := by
  funext σ; unfold collapse sectionMap
  have hite : finSum p (fun x => (if x = x0 then u σ / wh x0 σ else 0) * wh x σ) =
      finSum p (fun x => if x = x0 then (u σ / wh x0 σ) * wh x σ else 0) := by
    apply finSum_congr; intro x; split <;> grind
  rw [hite, finSum_ite_eq x0 (fun x => (u σ / wh x0 σ) * wh x σ)]
  have hdiv : u σ / wh x0 σ = u σ * (wh x0 σ)⁻¹ := Field.div_eq_mul_inv _ _
  have hinv : (wh x0 σ)⁻¹ * wh x0 σ = 1 := by
    have := Field.mul_inv_cancel (hwh σ); grind
  grind

/-- Theorem 12: Injectivity of the constructive section `sectionMap`. -/
theorem sectionMap_injective {p m : Nat}
    {wh : Fin p → Fin m → F} (x0 : Fin p) (hwh : ∀ σ, wh x0 σ ≠ 0) {u v : Vec F m}
    (h : sectionMap wh x0 u = sectionMap wh x0 v) : u = v := by
  have hc := congrArg (collapse wh) h
  rw [collapse_sectionMap_right_inv x0 hwh u, collapse_sectionMap_right_inv x0 hwh v] at hc
  exact hc

/-- Theorem 13: Exact factorization of the full-strip bond-reflected Gibbs sum through `collapse`. -/
theorem bondReflPairing_eq_bondForm_collapse {p m : Nat}
    (wh : Fin p → Fin m → F) (w : Vec F m) (K : Mat F m)
    (H1 H2 : Fin p → Fin m → F) :
    bondReflPairing wh w K H1 H2 = bondForm w K (collapse wh H1) (collapse wh H2) := by
  unfold bondReflPairing bondForm collapse
  have h1 : finSum p (fun x => finSum p (fun y => finSum m (fun σ => finSum m (fun τ =>
      H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ)))) =
      finSum p (fun x => finSum m (fun σ => finSum p (fun y => finSum m (fun τ =>
      H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ)))) := by
    apply finSum_congr; intro x; exact finSum_swap _
  rw [h1, finSum_swap]
  apply finSum_congr; intro σ
  have h2 : finSum p (fun x => finSum p (fun y => finSum m (fun τ =>
      H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ))) =
      finSum p (fun x => finSum m (fun τ => finSum p (fun y =>
      H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ))) := by
    apply finSum_congr; intro x; exact finSum_swap _
  rw [h2, finSum_swap]
  apply finSum_congr; intro τ
  have h3 : finSum p (fun x => finSum p (fun y =>
      H1 x σ * H2 y τ * wh x σ * w σ * K σ τ * w τ * wh y τ)) =
      finSum p (fun x => (w σ * (H1 x σ * wh x σ) * K σ τ) *
        (w τ * finSum p (fun y => H2 y τ * wh y τ))) := by
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro y; grind
  rw [h3, finSum_mul_right]
  have h4 : finSum p (fun x => w σ * (H1 x σ * wh x σ) * K σ τ) =
      w σ * finSum p (fun x => H1 x σ * wh x σ) * K σ τ := by
    rw [finSum_mul_right, finSum_mul_left]
  rw [h4]

/-- Theorem 15: Uniqueness of the OS-forced transfer operator `T_OS = K D_w`. -/
theorem transferOp_forced_unique {m : Nat} {w : Vec F m} (hw : ∀ σ, w σ ≠ 0)
    (K T : Mat F m) :
    (∀ u v : Vec F m, siteForm w u (matVec T v) = bondForm w K u v) ↔
    T = osTransferOp w K := by
  constructor
  · intro h
    funext σ τ
    let eσ : Vec F m := fun i => if i = σ then 1 else 0
    let eτ : Vec F m := fun j => if j = τ then 1 else 0
    have heval := h eσ eτ
    unfold siteForm bondForm matVec at heval
    have hL : finSum m (fun i => w i * eσ i * finSum m (fun j => T i j * eτ j)) =
        w σ * T σ τ := by
      have hsub : finSum m (fun i => w i * eσ i * finSum m (fun j => T i j * eτ j)) =
          finSum m (fun i => if i = σ then w i * finSum m (fun j => T i j * eτ j) else 0) := by
        apply finSum_congr; intro i; simp only [eσ]; split <;> grind
      rw [hsub, finSum_ite_eq σ]
      have hin : finSum m (fun j => T σ j * eτ j) = T σ τ := by
        have hs : finSum m (fun j => T σ j * eτ j) =
            finSum m (fun j => if j = τ then T σ j else 0) := by
          apply finSum_congr; intro j; simp only [eτ]; split <;> grind
        rw [hs, finSum_ite_eq τ]
      rw [hin]
    have hR : finSum m (fun i => finSum m (fun j => w i * eσ i * K i j * (w j * eτ j))) =
        w σ * (K σ τ * w τ) := by
      have hsub : finSum m (fun i => finSum m (fun j => w i * eσ i * K i j * (w j * eτ j))) =
          finSum m (fun i => if i = σ then finSum m (fun j => w i * K i j * (w j * eτ j)) else 0) := by
        apply finSum_congr; intro i; simp only [eσ]
        by_cases hi : i = σ
        · simp only [hi, ↓reduceIte]; apply finSum_congr; intro j; grind
        · simp only [hi, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F)) (fun j => by grind), finSum_zero]
      rw [hsub, finSum_ite_eq σ]
      have hin : finSum m (fun j => w σ * K σ j * (w j * eτ j)) = w σ * (K σ τ * w τ) := by
        have hs : finSum m (fun j => w σ * K σ j * (w j * eτ j)) =
            finSum m (fun j => if j = τ then w σ * (K σ j * w j) else 0) := by
          apply finSum_congr; intro j; simp only [eτ]; split <;> grind
        rw [hs, finSum_ite_eq τ]
      rw [hin]
    rw [hL, hR] at heval
    have hwσ := hw σ
    unfold osTransferOp
    have hinv : (w σ)⁻¹ * w σ = 1 := by have := Field.mul_inv_cancel hwσ; grind
    have hmul : (w σ)⁻¹ * (w σ * T σ τ) = (w σ)⁻¹ * (w σ * (K σ τ * w τ)) := by rw [heval]
    grind
  · intro hT u v
    subst hT
    unfold siteForm bondForm matVec osTransferOp
    apply finSum_congr; intro σ
    rw [← finSum_mul_left]
    apply finSum_congr; intro τ; grind

/-- Theorem 16: `Q_L = D_{sqrt(w)}` is an isometry from `(F^m, siteForm)` to Euclidean `dot`. -/
theorem qDress_isometry {m : Nat} (sw : Vec F m) (u v : Vec F m) :
    dot (qDress sw u) (qDress sw v) = siteForm (fun σ => sw σ * sw σ) u v := by
  unfold dot qDress siteForm
  apply finSum_congr; intro σ; grind

/-- Theorem 17: Exact intertwining `Q_L (T_OS v) = S_L (Q_L v)`. -/
theorem qDress_intertwines_transferOp {m : Nat} (sw : Vec F m) (K : Mat F m) (v : Vec F m) :
    qDress sw (matVec (osTransferOp (fun σ => sw σ * sw σ) K) v) =
    matVec (symTransfer sw K) (qDress sw v) := by
  funext σ; unfold qDress matVec osTransferOp symTransfer
  rw [← finSum_mul_left]
  apply finSum_congr; intro τ; grind

/-- Theorem 18: Iterated intertwining `Q_L (T_OS^n v) = S_L^n (Q_L v)` for all `n : Nat`. -/
theorem qDress_intertwines_transferOp_pow {m : Nat} (sw : Vec F m) (K : Mat F m)
    (n : Nat) (v : Vec F m) :
    qDress sw (matVec (matPow (osTransferOp (fun σ => sw σ * sw σ) K) n) v) =
    matVec (matPow (symTransfer sw K) n) (qDress sw v) := by
  induction n with
  | zero => simp [matPow, matVec_id]
  | succ k ih =>
    rw [matVec_pow_succ, matVec_pow_succ, qDress_intertwines_transferOp, ih]

/-- Theorem 19: Multi-step OS measure pairing `<u, T_OS^n v>_site = <Q_L u, S_L^n Q_L v>_Eucl`. -/
theorem os_multistep_measure_pairing {m : Nat} (sw : Vec F m) (K : Mat F m)
    (n : Nat) (u v : Vec F m) :
    siteForm (fun σ => sw σ * sw σ) u (matVec (matPow (osTransferOp (fun σ => sw σ * sw σ) K) n) v) =
    dot (qDress sw u) (matVec (matPow (symTransfer sw K) n) (qDress sw v)) := by
  rw [← qDress_isometry, qDress_intertwines_transferOp_pow]

end StripOSField

section StripOSOrdered

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Theorem 9: Full-strip site reflection positivity holds for ALL couplings whenever `w >= 0`. -/
theorem siteReflPairing_self_nonneg {p m : Nat}
    (wh : Fin p → Fin m → F) {w : Vec F m} (hw : ∀ σ, (0 : F) ≤ w σ)
    (H : Fin p → Fin m → F) :
    (0 : F) ≤ siteReflPairing wh w H H := by
  rw [siteReflPairing_eq_siteForm_collapse]
  unfold siteForm
  apply finSum_nonneg; intro σ
  have hsq := f_sq_nonneg (collapse wh H σ)
  have hmul := f_mul_nonneg (hw σ) hsq
  grind

/-- Theorem 10: Exact OS null-space identification: `<H, H>_site^OS = 0 <-> collapse H = 0`. -/
theorem siteReflPairing_null_iff_collapse_zero {p m : Nat}
    (wh : Fin p → Fin m → F) {w : Vec F m} (hw : ∀ σ, (0 : F) < w σ)
    (H : Fin p → Fin m → F) :
    siteReflPairing wh w H H = 0 ↔ collapse wh H = fun _ => 0 := by
  rw [siteReflPairing_eq_siteForm_collapse]
  unfold siteForm
  have hnn : ∀ σ : Fin m, (0 : F) ≤ w σ * collapse wh H σ * collapse wh H σ := by
    intro σ
    have hsq := f_sq_nonneg (collapse wh H σ)
    have hwnn : (0 : F) ≤ w σ := by have := hw σ; grind
    have hmul := f_mul_nonneg hwnn hsq
    grind
  rw [finSum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro hall; funext σ
    have hσ := hall σ
    have hwne : w σ ≠ 0 := by have := hw σ; grind
    have h1 : w σ * (collapse wh H σ * collapse wh H σ) = 0 := by grind
    have hwinv : (w σ)⁻¹ * w σ = 1 := by have := Field.mul_inv_cancel hwne; grind
    have hsq0 : collapse wh H σ * collapse wh H σ = 0 := by
      have := congrArg (fun z => (w σ)⁻¹ * z) h1; grind
    grind
  · intro hzero σ; rw [hzero]; grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 14: Multi-observable full-strip reflected Gibbs Gram positivity (`os_ising_measure_gram_nonneg`). -/
theorem bondReflPairing_gram_nonneg {r p m : Nat}
    (wh : Fin p → Fin m → F) (w : Vec F m) {K : Mat F m}
    (hKpsd : ∀ u : Vec F m, (0 : F) ≤ finSum m (fun σ => finSum m (fun τ => u σ * K σ τ * u τ)))
    (c : Fin r → F) (H : Fin r → Fin p → Fin m → F) :
    (0 : F) ≤ finSum r (fun i => finSum r (fun j => c i * c j * bondReflPairing wh w K (H i) (H j))) := by
  let u : Vec F m := fun σ => finSum r (fun i => c i * (w σ * collapse wh (H i) σ))
  have hid : finSum r (fun i => finSum r (fun j => c i * c j * bondReflPairing wh w K (H i) (H j))) =
      finSum m (fun σ => finSum m (fun τ => u σ * K σ τ * u τ)) := by
    have h1 : finSum r (fun i => finSum r (fun j => c i * c j * bondReflPairing wh w K (H i) (H j))) =
        finSum r (fun i => finSum r (fun j => finSum m (fun σ => finSum m (fun τ =>
          (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ)))))) := by
      apply finSum_congr; intro i; apply finSum_congr; intro j
      rw [bondReflPairing_eq_bondForm_collapse]
      unfold bondForm
      rw [← finSum_mul_left]
      apply finSum_congr; intro σ
      rw [← finSum_mul_left]
      apply finSum_congr; intro τ; grind
    rw [h1]
    have h2 : finSum r (fun i => finSum r (fun j => finSum m (fun σ => finSum m (fun τ =>
        (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ)))))) =
        finSum r (fun i => finSum m (fun σ => finSum r (fun j => finSum m (fun τ =>
        (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ)))))) := by
      apply finSum_congr; intro i; exact finSum_swap _
    rw [h2, finSum_swap]
    apply finSum_congr; intro σ
    have h3 : finSum r (fun i => finSum r (fun j => finSum m (fun τ =>
        (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ))))) =
        finSum r (fun i => finSum m (fun τ => finSum r (fun j =>
        (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ))))) := by
      apply finSum_congr; intro i; exact finSum_swap _
    rw [h3, finSum_swap]
    apply finSum_congr; intro τ
    have h4 : finSum r (fun i => finSum r (fun j =>
        (c i * (w σ * collapse wh (H i) σ)) * K σ τ * (c j * (w τ * collapse wh (H j) τ)))) =
        finSum r (fun i => (c i * (w σ * collapse wh (H i) σ)) * K σ τ * u τ) := by
      apply finSum_congr; intro i; exact finSum_mul_left _ _
    rw [h4, finSum_mul_right, finSum_mul_right]
  rw [hid]
  exact hKpsd u

end StripOSOrdered

/-! ## Section 2: Exact Birkhoff-Hilbert Projective-Diameter Tensorial Wall -/

section BirkhoffField

variable {F : Type} [Field F]

def crossRatio {m : Nat} (K : Mat F m) (i i' j j' : Fin m) : F :=
  (K i j * K i' j') / (K i j' * K i' j)

def birkhoffCoeff (E : F) : F := (E - 1) / (E + 1)

/-- Theorem 20: Exact diagonal-congruence invariance of cross-ratios for ANY nonzero scalings `a, b`. -/
theorem crossRatio_diag_congruence_inv {m : Nat} (K : Mat F m) (a b : Vec F m)
    (i i' j j' : Fin m)
    (ha : a i ≠ 0) (ha' : a i' ≠ 0) (hb : b j ≠ 0) (hb' : b j' ≠ 0)
    (hK1 : K i j' ≠ 0) (hK2 : K i' j ≠ 0) :
    crossRatio (fun r c => a r * K r c * b c) i i' j j' = crossRatio K i i' j j' := by
  unfold crossRatio
  let c : F := a i * a i' * b j * b j'
  have hc : c ≠ 0 := by grind
  have hdenK : K i j' * K i' j ≠ 0 := by grind
  have hnum : (a i * K i j * b j) * (a i' * K i' j' * b j') = c * (K i j * K i' j') := by grind
  have hden : (a i * K i j' * b j') * (a i' * K i' j * b j) = c * (K i j' * K i' j) := by grind
  rw [hnum, hden]
  have hdenC : c * (K i j' * K i' j) ≠ 0 := by grind
  have h1 : (c * (K i j * K i' j')) / (c * (K i j' * K i' j)) =
      (c * (K i j * K i' j')) * (c * (K i j' * K i' j))⁻¹ := Field.div_eq_mul_inv _ _
  have h2 : (K i j * K i' j') / (K i j' * K i' j) =
      (K i j * K i' j') * (K i j' * K i' j)⁻¹ := Field.div_eq_mul_inv _ _
  have h3 : (c * (K i j' * K i' j)) * ((K i j' * K i' j)⁻¹ * c⁻¹) = 1 := by
    have hci : c * c⁻¹ = 1 := Field.mul_inv_cancel hc
    have hki : (K i j' * K i' j) * (K i j' * K i' j)⁻¹ = 1 := Field.mul_inv_cancel hdenK
    grind
  have h4 : (c * (K i j' * K i' j))⁻¹ = (K i j' * K i' j)⁻¹ * c⁻¹ := by
    have hl := Field.mul_inv_cancel hdenC
    have := congrArg (fun z => z * ((K i j' * K i' j)⁻¹ * c⁻¹)) hl
    grind
  have hci : c * c⁻¹ = 1 := Field.mul_inv_cancel hc
  grind

/-- Theorem 23: Explicit antipodal quadruple attains the exact maximum `4k` for every width `k`. -/
theorem antipodal_cross_attains_max (k : Nat) :
    finSum (F := F) k (fun _ => (spin true - spin false) * (spin true - spin false)) =
    4 * nc k := by
  induction k with
  | zero => simp [finSum, nc]; grind
  | succ r ih =>
    simp only [finSum, nc]
    rw [ih]
    simp [spin]
    grind

end BirkhoffField

section BirkhoffOrdered

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Theorem 21: Sharp per-site spin cross-difference bound `|(s1 - s2)(t1 - t2)| <= 4`. -/
theorem spin_cross_term_bound (s1 s2 t1 t2 : Bool) :
    fabs ((spin (F := F) s1 - spin s2) * (spin t1 - spin t2)) ≤ 4 := by
  have h01 := f_zero_lt_one (F := F)
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
    simp [spin] <;> unfold fabs <;> split <;> grind

/-- Theorem 22: Sharp spatial-sum cross-difference bound `|sum_{j=0}^{k-1} (σ_j - σ'_j)(τ_j - τ'_j)| <= 4k`. -/
theorem spin_sum_cross_bound (k : Nat) (σ σ' τ τ' : Fin k → Bool) :
    fabs (finSum (F := F) k (fun j => (spin (σ j) - spin (σ' j)) * (spin (τ j) - spin (τ' j)))) ≤
    4 * nc k := by
  have h1 := fabs_finSum_le (F := F) (fun j : Fin k => (spin (σ j) - spin (σ' j)) * (spin (τ j) - spin (τ' j)))
  have h2 : finSum (F := F) k (fun j => fabs ((spin (σ j) - spin (σ' j)) * (spin (τ j) - spin (τ' j)))) ≤
      finSum k (fun _ : Fin k => (4 : F)) :=
    finSum_le_finSum (fun j => spin_cross_term_bound (σ j) (σ' j) (τ j) (τ' j))
  have hconst : ∀ (n : Nat) (c : F), finSum n (fun _ : Fin n => c) = c * nc n := by
    intro n c
    induction n with
    | zero => simp [finSum, nc]; grind
    | succ r ih => simp [finSum, nc, ih]; grind
  rw [hconst k 4] at h2
  grind

/-- Theorem 24: Exact algebraic residual bound for Birkhoff contraction. -/
theorem birkhoffCoeff_one_sub_bound {x E : F} (hx : (0 : F) ≤ x) (hE : 1 + 2 * x ≤ E) :
    1 - birkhoffCoeff E ≤ 1 / (1 + x) := by
  have h01 := f_zero_lt_one (F := F)
  have h1x : (0 : F) < 1 + x := by grind
  have h2 : (0 : F) < 2 * (1 + x) := by grind
  have hEp1 : 2 * (1 + x) ≤ E + 1 := by grind
  have hEp1_ne : E + 1 ≠ 0 := by grind
  have hid : 1 - birkhoffCoeff E = 2 / (E + 1) := by
    unfold birkhoffCoeff
    have h1 : (E - 1) / (E + 1) = (E - 1) * (E + 1)⁻¹ := Field.div_eq_mul_inv _ _
    have h2' : (2 : F) / (E + 1) = 2 * (E + 1)⁻¹ := Field.div_eq_mul_inv _ _
    have hinv : (E + 1) * (E + 1)⁻¹ = 1 := Field.mul_inv_cancel hEp1_ne
    grind
  rw [hid]
  have hdiv := f_div_le_div_left (a := (2 : F)) (by grind) h2 hEp1
  have hsimp : (2 : F) / (2 * (1 + x)) = 1 / (1 + x) := by
    have h2ne : (2 : F) ≠ 0 := by grind
    have h1xne : 1 + x ≠ 0 := by grind
    have hprodne : 2 * (1 + x) ≠ 0 := by grind
    have ha : (2 : F) / (2 * (1 + x)) = 2 * (2 * (1 + x))⁻¹ := Field.div_eq_mul_inv _ _
    have hb : (1 : F) / (1 + x) = 1 * (1 + x)⁻¹ := Field.div_eq_mul_inv _ _
    have hc : (2 * (1 + x)) * ((1 + x)⁻¹ * 2⁻¹) = 1 := by
      have h2i := Field.mul_inv_cancel h2ne
      have h1i := Field.mul_inv_cancel h1xne
      grind
    have hinv_eq : (2 * (1 + x))⁻¹ = (1 + x)⁻¹ * 2⁻¹ := by
      have hl := Field.mul_inv_cancel hprodne
      have := congrArg (fun z => z * ((1 + x)⁻¹ * 2⁻¹)) hl
      grind
    have h2i := Field.mul_inv_cancel h2ne
    grind
  rw [← hsimp]
  exact hdiv

/-- Theorem 25: Algebraic No-Go Theorem for Standard-Cone Birkhoff Contraction. -/
theorem birkhoff_tensorial_wall_nogo {b c E : F} (k : Nat)
    (hb : (0 : F) < b) (_hc1 : c < 1)
    (hL : c < nc k * b * (1 - c))
    (hE : 1 + 2 * (nc k * b) ≤ E) :
    c < birkhoffCoeff E := by
  have hx : (0 : F) ≤ nc k * b := f_mul_nonneg (nc_nonneg k) (by grind)
  have hres := birkhoffCoeff_one_sub_bound hx hE
  have h1x : (0 : F) < 1 + nc k * b := by
    have h01 := f_zero_lt_one (F := F); grind
  have hlt : 1 / (1 + nc k * b) < 1 - c := by
    have hinv := f_inv_pos h1x
    have hd : (0 : F) < ((1 - c) * (1 + nc k * b) - 1) * (1 + nc k * b)⁻¹ :=
      f_mul_pos (by grind) hinv
    have hcancel : (1 + nc k * b) * (1 + nc k * b)⁻¹ = 1 :=
      Field.mul_inv_cancel (by grind)
    have hexp : ((1 - c) * (1 + nc k * b) - 1) * (1 + nc k * b)⁻¹ =
        (1 - c) - (1 + nc k * b)⁻¹ := by grind
    have hdiv : (1 : F) / (1 + nc k * b) = 1 * (1 + nc k * b)⁻¹ := Field.div_eq_mul_inv _ _
    grind
  grind

end BirkhoffOrdered

/-! ## Section 3: Maximal Abelian Commutant, Bulk Dissipation, & Real/Complex Decay -/

section CommutantField

variable {F : Type} [Field F]

def diagMat {m : Nat} (f : Vec F m) : Mat F m :=
  fun i j => if i = j then f i else 0

/-- Theorem 26: Maximal Abelian Commutant (`A_L' = A_L`). -/
theorem commutant_diag_eq_diag {m : Nat} (A : Mat F m) :
    (∀ f : Vec F m, matMul A (diagMat f) = matMul (diagMat f) A) ↔
    (∀ i j : Fin m, i ≠ j → A i j = 0) := by
  constructor
  · intro hcomm i j hij
    let ej : Vec F m := fun k => if k = j then 1 else 0
    have hM := congrFun (congrFun (hcomm ej) i) j
    unfold matMul diagMat at hM
    have hL : finSum m (fun k => A i k * (if k = j then ej k else 0)) = A i j := by
      have hs : finSum m (fun k => A i k * (if k = j then ej k else 0)) =
          finSum m (fun k => if k = j then A i k else 0) := by
        apply finSum_congr; intro k; simp only [ej]; split <;> grind
      rw [hs, finSum_ite_eq j]
    have hR : finSum m (fun k => (if i = k then ej i else 0) * A k j) = 0 := by
      have hs : finSum m (fun k => (if i = k then ej i else 0) * A k j) =
          finSum m (fun _ => (0 : F)) := by
        apply finSum_congr; intro k; simp only [ej, hij, ↓reduceIte]; split <;> grind
      rw [hs, finSum_zero]
    rw [hL, hR] at hM
    exact hM
  · intro hdiag f
    funext i j; unfold matMul diagMat
    have hL : finSum m (fun k => A i k * (if k = j then f k else 0)) = A i j * f j := by
      have hs : finSum m (fun k => A i k * (if k = j then f k else 0)) =
          finSum m (fun k => if k = j then A i k * f k else 0) := by
        apply finSum_congr; intro k; split <;> grind
      rw [hs, finSum_ite_eq j]
    have hR : finSum m (fun k => (if i = k then f i else 0) * A k j) = f i * A i j := by
      have hs : finSum m (fun k => (if i = k then f i else 0) * A k j) =
          finSum m (fun k => if k = i then f i * A k j else 0) := by
        apply finSum_congr; intro k
        by_cases hik : k = i
        · subst hik; simp
        · have hik' : i ≠ k := fun h => hik h.symm
          simp [hik, hik']; grind
      rw [hs, finSum_ite_eq i]
    rw [hL, hR]
    by_cases hij : i = j
    · subst hij; grind
    · rw [hdiag i j hij]; grind

/-- Symmetric unit-vacuum transfer pair `(T, Ω)`. -/
structure VacuumTransfer (F : Type) [Field F] (m : Nat) where
  T : Mat F m
  Ω : Vec F m
  symm : ∀ i j, T i j = T j i
  unit : dot Ω Ω = 1
  fixed : matVec T Ω = Ω

def orthProj {m : Nat} (Ω v : Vec F m) : Vec F m :=
  vsub v (vsmul (dot Ω v) Ω)

def projectedOp {m : Nat} (T : Mat F m) (Ω : Vec F m) : Mat F m :=
  fun i j => T i j - Ω i * Ω j

/-- Theorem 27: Vacuum/bulk orthogonal invariance: `T` preserves the bulk sector `Ω^perp`. -/
theorem vacuum_bulk_invariance {m : Nat} (vt : VacuumTransfer F m) {v : Vec F m}
    (hv : dot vt.Ω v = 0) : dot vt.Ω (matVec vt.T v) = 0 := by
  rw [dot_matVec_symm vt.symm, vt.fixed, hv]

theorem projectedOp_apply {m : Nat} (vt : VacuumTransfer F m) (v : Vec F m) :
    matVec (projectedOp vt.T vt.Ω) v = vsub (matVec vt.T v) (vsmul (dot vt.Ω v) vt.Ω) := by
  funext i; unfold matVec projectedOp vsub vsmul dot
  have h1 : finSum m (fun j => (vt.T i j - vt.Ω i * vt.Ω j) * v j) =
      finSum m (fun j => vt.T i j * v j - vt.Ω i * (vt.Ω j * v j)) := by
    apply finSum_congr; intro j; grind
  rw [h1, finSum_sub, finSum_mul_left]
  grind

theorem projectedOp_on_orth {m : Nat} (vt : VacuumTransfer F m) {v : Vec F m}
    (hv : dot vt.Ω v = 0) :
    matVec (projectedOp vt.T vt.Ω) v = matVec vt.T v := by
  rw [projectedOp_apply, hv]
  funext i; unfold vsub vsmul; grind

/-- Theorem 28: Projected power intertwining `T^n v - <Ω, v> Ω = (T - P_Ω)^n (v - <Ω, v> Ω)`. -/
theorem projected_pow_identity {m : Nat} (vt : VacuumTransfer F m) (v : Vec F m) :
    ∀ n : Nat,
    vsub (matVec (matPow vt.T n) v) (vsmul (dot vt.Ω v) vt.Ω) =
    matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)
  | 0 => by simp [matPow, matVec_id, orthProj]
  | n + 1 => by
    have ih := projected_pow_identity vt v n
    rw [matVec_pow_succ, matVec_pow_succ]
    have horth_n : dot vt.Ω (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) = 0 := by
      rw [← ih, dot_sub_right, dot_smul_right, vt.unit]
      have hfix : ∀ k : Nat, dot vt.Ω (matVec (matPow vt.T k) v) = dot vt.Ω v := by
        intro k
        induction k with
        | zero => simp [matPow, matVec_id]
        | succ r ihr => rw [matVec_pow_succ, dot_matVec_symm vt.symm, vt.fixed, ihr]
      rw [hfix n]; grind
    rw [projectedOp_on_orth vt horth_n, ← ih]
    rw [matVec_sub, matVec_smul, vt.fixed]

end CommutantField

section BulkDecayOrdered

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem projected_pow_normSq_le {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
        r * r * dot w w)
    (w : Vec F m) :
    ∀ n : Nat,
    dot (matVec (matPow (projectedOp vt.T vt.Ω) n) w) (matVec (matPow (projectedOp vt.T vt.Ω) n) w) ≤
    fpow (r * r) n * dot w w
  | 0 => by simp [matPow, matVec_id, fpow]; grind
  | n + 1 => by
    rw [matVec_pow_succ]
    have hstep := hgap (matVec (matPow (projectedOp vt.T vt.Ω) n) w)
    have ih := projected_pow_normSq_le vt hr hgap w n
    have hr2 : (0 : F) ≤ r * r := f_mul_nonneg hr hr
    have hmul := f_mul_le_mul_left hr2 ih
    simp only [fpow]
    grind

/-- Theorem 29: Uniform bulk dissipation & off-diagonal connected correlation decay for ALL `n : Nat`. -/
theorem offdiag_connected_decay_all_n {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
        r * r * dot w w)
    (u v : Vec F m) (n : Nat) :
    (dot u (matVec (matPow vt.T n) v) - dot u vt.Ω * dot vt.Ω v) *
    (dot u (matVec (matPow vt.T n) v) - dot u vt.Ω * dot vt.Ω v) ≤
    fpow (r * r) n * dot u u * dot v v := by
  have hid : dot u (matVec (matPow vt.T n) v) - dot u vt.Ω * dot vt.Ω v =
      dot u (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) := by
    rw [← projected_pow_identity vt v n, dot_sub_right, dot_smul_right]
    grind
  rw [hid]
  have hcs := finSum_cauchy_schwarz u (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v))
  have hnorm := projected_pow_normSq_le vt hr hgap (orthProj vt.Ω v) n
  have hpyth : dot (orthProj vt.Ω v) (orthProj vt.Ω v) ≤ dot v v := by
    unfold orthProj
    rw [pythagoras_orth_decomp vt.unit]
    have hsq := f_sq_nonneg (dot vt.Ω v)
    grind
  have hr2n : (0 : F) ≤ fpow (r * r) n := fpow_nonneg (f_mul_nonneg hr hr) n
  have h1 : fpow (r * r) n * dot (orthProj vt.Ω v) (orthProj vt.Ω v) ≤ fpow (r * r) n * dot v v :=
    f_mul_le_mul_left hr2n hpyth
  have h2 : dot (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v))
      (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) ≤ fpow (r * r) n * dot v v := by
    grind
  have h3 : dot u u * dot (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v))
      (matVec (matPow (projectedOp vt.T vt.Ω) n) (orthProj vt.Ω v)) ≤
      dot u u * (fpow (r * r) n * dot v v) :=
    f_mul_le_mul_left (dot_nonneg u) h2
  grind

/-- Theorem 30: Uniform diagonal real connected correlation decay for ALL `n : Nat`. -/
theorem real_connected_decay_all_n {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
        r * r * dot w w)
    (v : Vec F m) (n : Nat) :
    fabs (dot v (matVec (matPow vt.T n) v) - dot vt.Ω v * dot vt.Ω v) ≤
    dot v v * fpow r n := by
  have hsq := offdiag_connected_decay_all_n vt hr hgap v v n
  rw [dot_comm v vt.Ω] at hsq
  have hfpow : fpow (r * r) n = fpow r n * fpow r n := (fpow_mul_distrib r r n).symm
  rw [hfpow] at hsq
  have hbound_nn : (0 : F) ≤ dot v v * fpow r n := f_mul_nonneg (dot_nonneg v) (fpow_nonneg hr n)
  apply fabs_le_of_sq_le hbound_nn
  grind

/-- Theorem 31: Factor-2-free complex boundary-vector connected correlation decay for ALL `n : Nat`. -/
theorem complex_connected_decay_all_n {m : Nat} (vt : VacuumTransfer F m) {r : F} (hr : (0 : F) ≤ r)
    (hgap : ∀ w : Vec F m, dot (matVec (projectedOp vt.T vt.Ω) w) (matVec (projectedOp vt.T vt.Ω) w) ≤
        r * r * dot w w)
    (u w : Vec F m) (n : Nat) :
    fabs ((dot u (matVec (matPow vt.T n) u) + dot w (matVec (matPow vt.T n) w)) -
          (dot vt.Ω u * dot vt.Ω u + dot vt.Ω w * dot vt.Ω w)) ≤
    (dot u u + dot w w) * fpow r n := by
  have hu := real_connected_decay_all_n vt hr hgap u n
  have hw := real_connected_decay_all_n vt hr hgap w n
  have hsplit : (dot u (matVec (matPow vt.T n) u) + dot w (matVec (matPow vt.T n) w)) -
      (dot vt.Ω u * dot vt.Ω u + dot vt.Ω w * dot vt.Ω w) =
      (dot u (matVec (matPow vt.T n) u) - dot vt.Ω u * dot vt.Ω u) +
      (dot w (matVec (matPow vt.T n) w) - dot vt.Ω w * dot vt.Ω w) := by grind
  rw [hsplit]
  have htri := fabs_add_le
    (dot u (matVec (matPow vt.T n) u) - dot vt.Ω u * dot vt.Ω u)
    (dot w (matVec (matPow vt.T n) w) - dot vt.Ω w * dot vt.Ω w)
  grind

end BulkDecayOrdered

/-! ## Section 4: Ordered-Field Dobrushin Single-Site Contraction & Rational Non-Vacuity -/

section DobrushinCertificates

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Theorem 32: Exact algebraic heart of the single-site Dobrushin interdependence bound. -/
theorem dobrushin_single_site_tanh_contraction {a b : F}
    (ha : fabs a ≤ 1) (hb : fabs b < 1) :
    fabs ((a + b) / (1 + a * b) - (a - b) / (1 - a * b)) / 2 ≤ fabs b := by
  have h01 := f_zero_lt_one (F := F)
  have hab_lt : fabs (a * b) < 1 := by
    rw [fabs_mul]
    have hb_nn := fabs_nonneg b
    have hmul : fabs a * fabs b ≤ 1 * fabs b := f_mul_le_mul_right hb_nn ha
    grind
  have hab_bounds : -1 < a * b ∧ a * b < 1 := by
    unfold fabs at hab_lt; split at hab_lt <;> grind
  have hp : (0 : F) < 1 + a * b := by grind
  have hm : (0 : F) < 1 - a * b := by grind
  have hp_ne : 1 + a * b ≠ 0 := by grind
  have hm_ne : 1 - a * b ≠ 0 := by grind
  have hden_pos : (0 : F) < 1 - a * a * (b * b) := by
    have hprod := f_mul_pos hp hm; grind
  have hden_ne : 1 - a * a * (b * b) ≠ 0 := by grind
  have hid : (a + b) / (1 + a * b) - (a - b) / (1 - a * b) =
      2 * b * (1 - a * a) / (1 - a * a * (b * b)) := by
    have h1 : (a + b) / (1 + a * b) = (a + b) * (1 + a * b)⁻¹ := Field.div_eq_mul_inv _ _
    have h2 : (a - b) / (1 - a * b) = (a - b) * (1 - a * b)⁻¹ := Field.div_eq_mul_inv _ _
    have h3 : 2 * b * (1 - a * a) / (1 - a * a * (b * b)) =
        (2 * b * (1 - a * a)) * (1 - a * a * (b * b))⁻¹ := Field.div_eq_mul_inv _ _
    have h5 : (1 + a * b)⁻¹ * (1 - a * b)⁻¹ = (1 - a * a * (b * b))⁻¹ := by
      have hl := Field.mul_inv_cancel hden_ne
      have hp1 := Field.mul_inv_cancel hp_ne
      have hm1 := Field.mul_inv_cancel hm_ne
      have hprod : (1 - a * a * (b * b)) * ((1 + a * b)⁻¹ * (1 - a * b)⁻¹) = 1 := by grind
      have := congrArg (fun z => z * ((1 + a * b)⁻¹ * (1 - a * b)⁻¹)) hl
      grind
    have hp1 := Field.mul_inv_cancel hp_ne
    have hm1 := Field.mul_inv_cancel hm_ne
    grind
  rw [hid]
  have ha2_le : a * a ≤ 1 := by
    rw [← fabs_sq a]
    have := f_mul_le_mul_of_nonneg (fabs_nonneg a) (fabs_nonneg a) ha ha
    grind
  have h1a2_nn : (0 : F) ≤ 1 - a * a := by grind
  have hb2_le : b * b ≤ 1 := by
    rw [← fabs_sq b]
    have hble1 : fabs b ≤ 1 := by grind
    have := f_mul_le_mul_of_nonneg (fabs_nonneg b) (fabs_nonneg b) hble1 hble1
    grind
  have hnum_le_den : 1 - a * a ≤ 1 - a * a * (b * b) := by
    have ha2_nn := f_sq_nonneg a
    have hmul : a * a * (b * b) ≤ a * a * 1 := f_mul_le_mul_left ha2_nn hb2_le
    grind
  have h2ne : (2 : F) ≠ 0 := by grind
  have hdiv_abs : fabs (2 * b * (1 - a * a) / (1 - a * a * (b * b))) =
      2 * fabs b * (1 - a * a) / (1 - a * a * (b * b)) := by
    have hdiv : 2 * b * (1 - a * a) / (1 - a * a * (b * b)) =
        (2 * b * (1 - a * a)) * (1 - a * a * (b * b))⁻¹ := Field.div_eq_mul_inv _ _
    have hinv_nn : (0 : F) ≤ (1 - a * a * (b * b))⁻¹ := by have := f_inv_pos hden_pos; grind
    rw [hdiv, fabs_mul, fabs_mul, fabs_mul]
    rw [fabs_eq_self (x := (2 : F)) (by grind)]
    rw [fabs_eq_self (x := 1 - a * a) h1a2_nn]
    rw [fabs_eq_self (x := (1 - a * a * (b * b))⁻¹) hinv_nn]
    have hdiv2 : 2 * fabs b * (1 - a * a) / (1 - a * a * (b * b)) =
        (2 * fabs b * (1 - a * a)) * (1 - a * a * (b * b))⁻¹ := Field.div_eq_mul_inv _ _
    rw [hdiv2]
  rw [hdiv_abs]
  have hcancel2 : (2 * fabs b * (1 - a * a) / (1 - a * a * (b * b))) / 2 =
      fabs b * ((1 - a * a) / (1 - a * a * (b * b))) := by
    have h1 := Field.div_eq_mul_inv (2 * fabs b * (1 - a * a)) (1 - a * a * (b * b))
    have h2 := Field.div_eq_mul_inv (2 * fabs b * (1 - a * a) / (1 - a * a * (b * b))) 2
    have h3 := Field.div_eq_mul_inv (1 - a * a) (1 - a * a * (b * b))
    have h2i := Field.mul_inv_cancel h2ne
    grind
  rw [hcancel2]
  have hratio_le : (1 - a * a) / (1 - a * a * (b * b)) ≤ 1 := by
    have hdiv := f_div_le_div_right hden_pos hnum_le_den
    have hone : (1 - a * a * (b * b)) / (1 - a * a * (b * b)) = 1 := by
      rw [Field.div_eq_mul_inv, Field.mul_inv_cancel hden_ne]
    rw [hone] at hdiv; exact hdiv
  have hmul := f_mul_le_mul_left (fabs_nonneg b) hratio_le
  grind

/-- Theorem 33: Sharp Dobrushin strip contraction rate `r_* = 2 tb / (1 - 2 tg) <= alpha < 1`. -/
theorem dobrushin_rate_le_alpha {tb tg alpha : F}
    (htb : (0 : F) ≤ tb) (htg : (0 : F) ≤ tg)
    (hwin : 2 * tb + 2 * tg ≤ alpha) (ha1 : alpha < 1) :
    (0 : F) < 1 - 2 * tg ∧
    (0 : F) ≤ (2 * tb) / (1 - 2 * tg) ∧
    (2 * tb) / (1 - 2 * tg) ≤ alpha := by
  have hden : (0 : F) < 1 - 2 * tg := by grind
  have hnn : (0 : F) ≤ (2 * tb) / (1 - 2 * tg) := f_div_nonneg (by grind) hden
  have hnum : 2 * tb ≤ alpha * (1 - 2 * tg) := by
    have h1 : (0 : F) ≤ (1 - alpha) * (2 * tg) := f_mul_nonneg (by grind) (by grind)
    grind
  have hle : (2 * tb) / (1 - 2 * tg) ≤ alpha := by
    have hd := f_div_le_div_right hden hnum
    have hne : 1 - 2 * tg ≠ 0 := by grind
    have hcancel : alpha * (1 - 2 * tg) / (1 - 2 * tg) = alpha := by
      rw [Field.div_eq_mul_inv]
      have hinv := Field.mul_inv_cancel hne
      grind
    rw [hcancel] at hd; exact hd
  exact ⟨hden, hnn, hle⟩

/-- Theorem 34: Rational non-vacuity certificate at the v1 benchmark `beta = gamma = 1/10`. -/
theorem nonvacuity_witness_tenth {tb tg : F}
    (htb0 : (0 : F) ≤ tb) (htb1 : tb ≤ 1 / 10)
    (htg0 : (0 : F) ≤ tg) (htg1 : tg ≤ 1 / 10) :
    (0 : F) ≤ 2 * tb + 2 * tg ∧
    2 * tb + 2 * tg ≤ 2 / 5 ∧
    (0 : F) ≤ (2 * tb) / (1 - 2 * tg) ∧
    (2 * tb) / (1 - 2 * tg) ≤ 1 / 4 := by
  have h01 := f_zero_lt_one (F := F)
  have h5 : (0 : F) < 5 := by grind
  have h4 : (0 : F) < 4 := by grind
  have h10ne : (10 : F) ≠ 0 := by grind
  have h5ne : (5 : F) ≠ 0 := by grind
  have h4ne : (4 : F) ≠ 0 := by grind
  have hinv5 : (5 : F)⁻¹ = 2 * (10 : F)⁻¹ := by
    have hi10 := Field.mul_inv_cancel h10ne
    have hi5 := Field.mul_inv_cancel h5ne
    have := congrArg (fun z => z * (5 : F)⁻¹) hi10
    grind
  have hsum : 2 * tb + 2 * tg ≤ 2 / 5 := by
    have h1 := Field.div_eq_mul_inv (1 : F) 10
    have h2 := Field.div_eq_mul_inv (2 : F) 5
    grind
  have hden_ge : (4 : F) / 5 ≤ 1 - 2 * tg := by
    have h1 := Field.div_eq_mul_inv (1 : F) 10
    have h2 := Field.div_eq_mul_inv (4 : F) 5
    have hi5 := Field.mul_inv_cancel h5ne
    grind
  have hden_pos : (0 : F) < 1 - 2 * tg := by
    have h45 : (0 : F) < (4 : F) / 5 := f_div_pos (by grind) h5
    grind
  have hnum_le : 2 * tb ≤ (1 / 4) * (1 - 2 * tg) := by
    have h2tb : 2 * tb ≤ (1 : F) / 5 := by
      have h1 := Field.div_eq_mul_inv (1 : F) 10
      have h2 := Field.div_eq_mul_inv (1 : F) 5
      grind
    have hrhs : (1 / 4 : F) * (4 / 5) = 1 / 5 := by
      have h1 := Field.div_eq_mul_inv (1 : F) 4
      have h2 := Field.div_eq_mul_inv (4 : F) 5
      have h3 := Field.div_eq_mul_inv (1 : F) 5
      have hi4 := Field.mul_inv_cancel h4ne
      grind
    have h14 : (0 : F) ≤ (1 : F) / 4 := f_div_nonneg (by grind) h4
    have hstep := f_mul_le_mul_left h14 hden_ge
    grind
  have hrate : (2 * tb) / (1 - 2 * tg) ≤ 1 / 4 := by
    have hd := f_div_le_div_right hden_pos hnum_le
    have hne : 1 - 2 * tg ≠ 0 := by grind
    have hcancel : (1 / 4 : F) * (1 - 2 * tg) / (1 - 2 * tg) = 1 / 4 := by
      rw [Field.div_eq_mul_inv]
      have hinv := Field.mul_inv_cancel hne
      grind
    rw [hcancel] at hd; exact hd
  have hsum_nn : (0 : F) ≤ 2 * tb + 2 * tg := by grind
  have hrate_nn : (0 : F) ≤ (2 * tb) / (1 - 2 * tg) := f_div_nonneg (by grind) hden_pos
  exact ⟨hsum_nn, hsum, hrate_nn, hrate⟩

/-- Theorem 35: Exact Q-matrix rational benchmark `(e^beta = 11/10, e^(gamma/2) = 21/20)`. -/
theorem nonvacuity_exact_rational_matrix_benchmark :
    (0 : F) < (21 : F) / 221 ∧ (21 : F) / 221 ≤ 1 / 10 ∧
    (0 : F) < (34481 : F) / 354481 ∧ (34481 : F) / 354481 ≤ 1 / 10 ∧
    (2 * ((21 : F) / 221)) / (1 - 2 * ((34481 : F) / 354481)) ≤ 1 / 4 := by
  have h01 := f_zero_lt_one (F := F)
  have h221 : (0 : F) < 221 := by grind
  have h354481 : (0 : F) < 354481 := by grind
  have h10 : (0 : F) < 10 := by grind
  have htb0 : (0 : F) < (21 : F) / 221 := f_div_pos (by grind) h221
  have htg0 : (0 : F) < (34481 : F) / 354481 := f_div_pos (by grind) h354481
  have htb1 : (21 : F) / 221 ≤ 1 / 10 := by
    have hmul : (21 : F) * 10 ≤ 1 * 221 := by grind
    have h1 := f_div_le_div_right (f_mul_pos h221 h10) hmul
    have h221ne : (221 : F) ≠ 0 := by grind
    have h10ne : (10 : F) ≠ 0 := by grind
    have hpne : (221 : F) * 10 ≠ 0 := by grind
    have hinv : ((221 : F) * 10)⁻¹ = (10 : F)⁻¹ * (221 : F)⁻¹ := by
      have hi10 := Field.mul_inv_cancel h10ne
      have hi221 := Field.mul_inv_cancel h221ne
      have hip := Field.mul_inv_cancel hpne
      have hpr : ((221 : F) * 10) * ((10 : F)⁻¹ * (221 : F)⁻¹) = 1 := by grind
      have := congrArg (fun z => z * ((10 : F)⁻¹ * (221 : F)⁻¹)) hip
      grind
    have ha : (21 : F) * 10 / (221 * 10) = 21 / 221 := by
      have hi10 := Field.mul_inv_cancel h10ne
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, hinv]; grind
    have hb : (1 : F) * 221 / (221 * 10) = 1 / 10 := by
      have hi221 := Field.mul_inv_cancel h221ne
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, hinv]; grind
    rw [ha, hb] at h1; exact h1
  have htg1 : (34481 : F) / 354481 ≤ 1 / 10 := by
    have hmul : (34481 : F) * 10 ≤ 1 * 354481 := by grind
    have h1 := f_div_le_div_right (f_mul_pos h354481 h10) hmul
    have hAne : (354481 : F) ≠ 0 := by grind
    have h10ne : (10 : F) ≠ 0 := by grind
    have hpne : (354481 : F) * 10 ≠ 0 := by grind
    have hinv : ((354481 : F) * 10)⁻¹ = (10 : F)⁻¹ * (354481 : F)⁻¹ := by
      have hi10 := Field.mul_inv_cancel h10ne
      have hiA := Field.mul_inv_cancel hAne
      have hip := Field.mul_inv_cancel hpne
      have hpr : ((354481 : F) * 10) * ((10 : F)⁻¹ * (354481 : F)⁻¹) = 1 := by grind
      have := congrArg (fun z => z * ((10 : F)⁻¹ * (354481 : F)⁻¹)) hip
      grind
    have ha : (34481 : F) * 10 / (354481 * 10) = 34481 / 354481 := by
      have hi10 := Field.mul_inv_cancel h10ne
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, hinv]; grind
    have hb : (1 : F) * 354481 / (354481 * 10) = 1 / 10 := by
      have hiA := Field.mul_inv_cancel hAne
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, hinv]; grind
    rw [ha, hb] at h1; exact h1
  have hmain := nonvacuity_witness_tenth (F := F) (by grind) htb1 (by grind) htg1
  exact ⟨htb0, htb1, htg0, htg1, hmain.2.2.2⟩

end DobrushinCertificates

end IsingStrip
