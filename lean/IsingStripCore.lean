import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# IsingStripCore: Standalone Zero-Mathlib Lean 4.36.0 Foundation

Self-contained algebraic core for ARR-2026-3NE8S0F70089P8PF (v2):
1. Ordered-field arithmetic, absolute value, powers, and finite sums over `Fin m`.
2. Binary spin configurations `Fin k -> Bool`, inductive configuration sums `cfgSum`,
   Walsh-Hadamard characters `walshChar`, and the product bond kernel `prodBondKernel`.
3. Exact inductive Walsh-Hadamard expansion of `prodBondKernel` for all spatial widths `k`,
   character positivity (`c >= 0, s >= 0 => K >= 0`), and the explicit all-L negative
   eigenstate witness (`c > 0, s < 0 => <u_-, K u_-> = 4^(L+1) * c^L * s < 0`).
4. Euclidean finite-dimensional vector/matrix algebra (`dot`, `matVec`, `matMul`, `matPow`),
   Cauchy-Schwarz, and Pythagoras.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-3NE8S0F70089P8PF (v2)
License: MIT
-/

namespace IsingStrip

open Lean.Grind

/-! ## Section 1: Pure-Field Powers, Nat-Embedding, and Ordered-Field Arithmetic -/

section FieldHelpers

variable {F : Type} [Field F]

def fpow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => a * fpow a n

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m * fpow a n := by
  induction m with
  | zero => simp [fpow]; grind
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h]
    simp [fpow, ih]
    grind

theorem fpow_mul_sq (a : F) (n : Nat) : fpow a n * fpow a n = fpow a (2 * n) := by
  have h : 2 * n = n + n := by omega
  rw [h, fpow_add]

theorem fpow_mul_distrib (a b : F) : ∀ n : Nat, fpow a n * fpow b n = fpow (a * b) n
  | 0 => by simp [fpow]; grind
  | n + 1 => by simp [fpow]; rw [← fpow_mul_distrib a b n]; grind

def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

end FieldHelpers

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem f_mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT F] in
theorem f_mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedRing.mul_pos ha hb

theorem f_mul_le_mul_left {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ b - a := by grind
  have h2 : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  grind

theorem f_mul_le_mul_right {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h := f_mul_le_mul_left hc hab
  grind

theorem f_mul_le_mul_of_nonneg {a b c d : F} (ha : (0 : F) ≤ a) (hc : (0 : F) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := f_mul_le_mul_right hc hab
  have hb : (0 : F) ≤ b := by grind
  have h2 : b * c ≤ b * d := f_mul_le_mul_left hb hcd
  grind

theorem f_sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  by_cases h : (0 : F) ≤ a
  · exact f_mul_nonneg h h
  · have hneg : (0 : F) ≤ -a := by grind
    have hsq := f_mul_nonneg hneg hneg
    grind

theorem f_zero_lt_one : (0 : F) < (1 : F) := by
  have h10 : (0 : F) ≠ (1 : F) := Field.zero_ne_one
  have hsq := f_sq_nonneg (1 : F)
  grind

theorem f_inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  by_cases h : (0 : F) < a⁻¹
  · exact h
  · have hneg : (0 : F) ≤ -a⁻¹ := by grind
    have h1 : (0 : F) ≤ a * (-a⁻¹) := f_mul_nonneg (by grind) hneg
    have hne : a ≠ 0 := by grind
    have hmul : a * a⁻¹ = 1 := Field.mul_inv_cancel hne
    have h01 : (0 : F) < (1 : F) := f_zero_lt_one
    grind

theorem f_div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have hbi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hmul : (0 : F) < a * b⁻¹ := f_mul_pos ha hbi
  have hd : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  grind

theorem f_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have hbi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hmul : (0 : F) ≤ a * b⁻¹ := f_mul_nonneg ha (by grind)
  have hd : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  grind

theorem f_div_le_div_right {a b c : F} (hc : (0 : F) < c) (hab : a ≤ b) : a / c ≤ b / c := by
  have hci : (0 : F) < c⁻¹ := f_inv_pos hc
  have hmul : a * c⁻¹ ≤ b * c⁻¹ := f_mul_le_mul_right (by grind) hab
  have h1 : a / c = a * c⁻¹ := Field.div_eq_mul_inv a c
  have h2 : b / c = b * c⁻¹ := Field.div_eq_mul_inv b c
  grind

theorem f_div_le_div_left {a b c : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : (0 : F) < c := by grind
  have hcb : (0 : F) < b * c := f_mul_pos hb hc
  have hdiff : (0 : F) ≤ (c - b) / (b * c) := f_div_nonneg (by grind) hcb
  have hne_b : b ≠ 0 := by grind
  have hne_c : c ≠ 0 := by grind
  have hne_bc : b * c ≠ 0 := by grind
  have hid : (c - b) / (b * c) = b⁻¹ - c⁻¹ := by
    have h1 : (c - b) / (b * c) = (c - b) * (b * c)⁻¹ := Field.div_eq_mul_inv (c - b) (b * c)
    have h2 : (b⁻¹ - c⁻¹) * (b * c) = c - b := by
      have hb1 : b⁻¹ * b = 1 := by
        have := Field.mul_inv_cancel hne_b; grind
      have hc1 : c⁻¹ * c = 1 := by
        have := Field.mul_inv_cancel hne_c; grind
      grind
    have h3 : (b⁻¹ - c⁻¹) * (b * c) * (b * c)⁻¹ = (c - b) * (b * c)⁻¹ := by grind
    have h4 : (b * c) * (b * c)⁻¹ = 1 := Field.mul_inv_cancel hne_bc
    grind
  have hinv : c⁻¹ ≤ b⁻¹ := by grind
  have hmul : a * c⁻¹ ≤ a * b⁻¹ := f_mul_le_mul_left ha hinv
  have h1 : a / c = a * c⁻¹ := Field.div_eq_mul_inv a c
  have h2 : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  grind

noncomputable def fabs {F : Type} [Field F] [LE F] (x : F) : F :=
  letI : Decidable ((0 : F) ≤ x) := Classical.propDecidable _
  if (0 : F) ≤ x then x else -x

theorem fabs_nonneg (x : F) : (0 : F) ≤ fabs x := by
  unfold fabs; split <;> grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fabs_eq_self {x : F} (hx : (0 : F) ≤ x) : fabs x = x := by
  unfold fabs; split <;> grind

theorem fabs_eq_neg {x : F} (hx : x ≤ (0 : F)) : fabs x = -x := by
  unfold fabs; split <;> grind

theorem fabs_neg (x : F) : fabs (-x) = fabs x := by
  unfold fabs; split <;> split <;> grind

theorem fabs_le_iff {x b : F} : fabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold fabs; split <;> grind

theorem fabs_add_le (x y : F) : fabs (x + y) ≤ fabs x + fabs y := by
  unfold fabs; split <;> split <;> split <;> grind

theorem fabs_mul (x y : F) : fabs (x * y) = fabs x * fabs y := by
  by_cases hx : (0 : F) ≤ x
  · by_cases hy : (0 : F) ≤ y
    · have hxy : (0 : F) ≤ x * y := f_mul_nonneg hx hy
      rw [fabs_eq_self hxy, fabs_eq_self hx, fabs_eq_self hy]
    · have hny : (0 : F) ≤ -y := by grind
      have hxy : (0 : F) ≤ -(x * y) := by
        have := f_mul_nonneg hx hny; grind
      rw [fabs_eq_neg (by grind : x * y ≤ 0), fabs_eq_self hx, fabs_eq_neg (by grind : y ≤ 0)]
      grind
  · by_cases hy : (0 : F) ≤ y
    · have hnx : (0 : F) ≤ -x := by grind
      have hxy : (0 : F) ≤ -(x * y) := by
        have := f_mul_nonneg hnx hy; grind
      rw [fabs_eq_neg (by grind : x * y ≤ 0), fabs_eq_neg (by grind : x ≤ 0), fabs_eq_self hy]
      grind
    · have hnx : (0 : F) ≤ -x := by grind
      have hny : (0 : F) ≤ -y := by grind
      have hxy : (0 : F) ≤ x * y := by
        have := f_mul_nonneg hnx hny; grind
      rw [fabs_eq_self hxy, fabs_eq_neg (by grind : x ≤ 0), fabs_eq_neg (by grind : y ≤ 0)]
      grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fabs_sq (x : F) : fabs x * fabs x = x * x := by
  unfold fabs; split <;> grind

theorem fabs_le_of_sq_le {x b : F} (hb : (0 : F) ≤ b) (hsq : x * x ≤ b * b) :
    fabs x ≤ b := by
  by_cases h : fabs x ≤ b
  · exact h
  · have hlt : b < fabs x := by grind
    have h2 : (0 : F) < fabs x - b := by grind
    have hprod : (0 : F) < (fabs x - b) * (fabs x + b) := by
      have hsum : (0 : F) < fabs x + b := by
        have := fabs_nonneg x; grind
      exact f_mul_pos h2 hsum
    have hfsq : fabs x * fabs x = x * x := fabs_sq x
    grind

theorem fpow_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ n : Nat, (0 : F) ≤ fpow a n
  | 0 => by
      have h := f_zero_lt_one (F := F); simp [fpow]; grind
  | n + 1 => by
      simp [fpow]; exact f_mul_nonneg ha (fpow_nonneg ha n)

theorem fpow_pos {a : F} (ha : (0 : F) < a) : ∀ n : Nat, (0 : F) < fpow a n
  | 0 => by simp [fpow]; exact f_zero_lt_one
  | n + 1 => by simp [fpow]; exact f_mul_pos ha (fpow_pos ha n)

theorem nc_nonneg : ∀ n : Nat, (0 : F) ≤ nc n
  | 0 => by simp [nc]
  | n + 1 => by
    have h1 := nc_nonneg n
    have h01 := f_zero_lt_one (F := F)
    simp [nc]; grind

theorem nc_pos {n : Nat} (hn : 0 < n) : (0 : F) < nc n := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 := nc_nonneg (F := F) k
    have h01 := f_zero_lt_one (F := F)
    simp [nc]; grind

end OrderedFieldCore

/-! ## Section 2: Finite Sums over `Fin m` and Euclidean Matrix Algebra -/

section FinAlgField

variable {F : Type} [Field F]

abbrev Vec (F : Type) (m : Nat) := Fin m → F
abbrev Mat (F : Type) (m : Nat) := Fin m → Fin m → F

def finSum : (m : Nat) → (Fin m → F) → F
  | 0, _ => 0
  | m + 1, f => finSum m (fun i => f i.castSucc) + f (Fin.last m)

theorem finSum_zero (m : Nat) : finSum m (fun _ : Fin m => (0 : F)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [finSum, ih]; grind

theorem finSum_congr {m : Nat} {f g : Fin m → F} (h : ∀ i, f i = g i) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {m : Nat} (f g : Fin m → F) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_sub {m : Nat} (f g : Fin m → F) :
    finSum m (fun i => f i - g i) = finSum m f - finSum m g := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_mul_left {m : Nat} (c : F) (f : Fin m → F) :
    finSum m (fun i => c * f i) = c * finSum m f := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_mul_right {m : Nat} (f : Fin m → F) (c : F) :
    finSum m (fun i => f i * c) = finSum m f * c := by
  induction m with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_ite_eq {m : Nat} (j : Fin m) (g : Fin m → F) :
    finSum m (fun i => if i = j then g i else 0) = g j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last k
    · subst hj
      have hcast : finSum k (fun i : Fin k => if i.castSucc = Fin.last k then g i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
      rw [hcast]; simp; grind
    · have hjne : j.val ≠ k := fun h => hj (Fin.ext h)
      have hjlt : j.val < k := by have := j.isLt; omega
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have hlast_ne : Fin.last k ≠ j := fun h => hj h.symm
      have hcast : finSum k (fun i : Fin k => if i.castSucc = j then g i.castSucc else 0) =
          finSum k (fun i : Fin k => if i = j' then g i.castSucc else 0) := by
        apply finSum_congr; intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h; have hv : i.castSucc.val = j.val := congrArg Fin.val h; exact Fin.ext hv
          · intro h; rw [h, hj_eq]
        by_cases hi : i = j'
        · subst hi; simp [hj_eq]
        · have h2 : i.castSucc ≠ j := fun h => hi (hiff.mp h); simp [hi, h2]
      rw [hcast, ih j' (fun i => g i.castSucc), hj_eq]
      simp [hlast_ne]; grind

def dot {m : Nat} (u v : Vec F m) : F :=
  finSum m (fun i => u i * v i)

def matVec {m : Nat} (M : Mat F m) (v : Vec F m) : Vec F m :=
  fun i => finSum m (fun j => M i j * v j)

def matMul {m : Nat} (A B : Mat F m) : Mat F m :=
  fun i j => finSum m (fun k => A i k * B k j)

def matId (m : Nat) : Mat F m :=
  fun i j => if i = j then 1 else 0

def matPow {m : Nat} (M : Mat F m) : Nat → Mat F m
  | 0 => matId m
  | n + 1 => matMul M (matPow M n)

def vsmul {m : Nat} (c : F) (v : Vec F m) : Vec F m := fun i => c * v i
def vadd {m : Nat} (u v : Vec F m) : Vec F m := fun i => u i + v i
def vsub {m : Nat} (u v : Vec F m) : Vec F m := fun i => u i - v i

theorem dot_comm {m : Nat} (u v : Vec F m) : dot u v = dot v u := by
  unfold dot; apply finSum_congr; intro i; grind

theorem dot_add_left {m : Nat} (u v w : Vec F m) :
    dot (vadd u v) w = dot u w + dot v w := by
  unfold dot vadd
  rw [← finSum_add]
  apply finSum_congr; intro i; grind

theorem dot_add_right {m : Nat} (u v w : Vec F m) :
    dot u (vadd v w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_sub_right {m : Nat} (u v w : Vec F m) :
    dot u (vsub v w) = dot u v - dot u w := by
  unfold dot vsub
  rw [← finSum_sub]
  apply finSum_congr; intro i; grind

theorem dot_smul_left {m : Nat} (c : F) (u v : Vec F m) :
    dot (vsmul c u) v = c * dot u v := by
  unfold dot vsmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; grind

theorem dot_smul_right {m : Nat} (c : F) (u v : Vec F m) :
    dot u (vsmul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem matVec_id {m : Nat} (v : Vec F m) : matVec (matId (F := F) m) v = v := by
  funext i; unfold matVec matId
  have h := finSum_ite_eq (F := F) i (fun j => v j)
  rw [← h]
  apply finSum_congr; intro j
  by_cases hij : i = j
  · subst hij; simp; grind
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]; grind

theorem matVec_mul {m : Nat} (A B : Mat F m) (v : Vec F m) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; unfold matVec matMul
  have h1 : finSum m (fun j => finSum m (fun k => A i k * B k j) * v j) =
      finSum m (fun j => finSum m (fun k => A i k * B k j * v j)) := by
    apply finSum_congr; intro j; rw [← finSum_mul_right]
  rw [h1, finSum_swap]
  apply finSum_congr; intro k
  rw [← finSum_mul_left]
  apply finSum_congr; intro j; grind

theorem matVec_pow_succ {m : Nat} (M : Mat F m) (n : Nat) (v : Vec F m) :
    matVec (matPow M (n + 1)) v = matVec M (matVec (matPow M n) v) := by
  show matVec (matMul M (matPow M n)) v = matVec M (matVec (matPow M n) v)
  exact matVec_mul M (matPow M n) v

theorem matVec_add {m : Nat} (M : Mat F m) (u v : Vec F m) :
    matVec M (vadd u v) = vadd (matVec M u) (matVec M v) := by
  funext i; unfold matVec vadd
  rw [← finSum_add]; apply finSum_congr; intro j; grind

theorem matVec_sub {m : Nat} (M : Mat F m) (u v : Vec F m) :
    matVec M (vsub u v) = vsub (matVec M u) (matVec M v) := by
  funext i; unfold matVec vsub
  rw [← finSum_sub]; apply finSum_congr; intro j; grind

theorem matVec_smul {m : Nat} (M : Mat F m) (c : F) (v : Vec F m) :
    matVec M (vsmul c v) = vsmul c (matVec M v) := by
  funext i; unfold matVec vsmul
  rw [← finSum_mul_left]; apply finSum_congr; intro j; grind

theorem dot_matVec_symm {m : Nat} {M : Mat F m} (hM : ∀ i j, M i j = M j i)
    (u v : Vec F m) :
    dot u (matVec M v) = dot (matVec M u) v := by
  unfold dot matVec
  have h1 : finSum m (fun i => u i * finSum m (fun j => M i j * v j)) =
      finSum m (fun i => finSum m (fun j => u i * (M i j * v j))) := by
    apply finSum_congr; intro i; rw [← finSum_mul_left]
  have h2 : finSum m (fun j => finSum m (fun i => M j i * u i) * v j) =
      finSum m (fun j => finSum m (fun i => (M j i * u i) * v j)) := by
    apply finSum_congr; intro j; rw [← finSum_mul_right]
  rw [h1, h2, finSum_swap]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  rw [hM i j]; grind

theorem pythagoras_orth_decomp {m : Nat} {Ω v : Vec F m} (hΩ : dot Ω Ω = 1) :
    dot (vsub v (vsmul (dot Ω v) Ω)) (vsub v (vsmul (dot Ω v) Ω)) =
    dot v v - dot Ω v * dot Ω v := by
  have h1 : dot (vsub v (vsmul (dot Ω v) Ω)) (vsub v (vsmul (dot Ω v) Ω)) =
      dot (vsub v (vsmul (dot Ω v) Ω)) v - dot (vsub v (vsmul (dot Ω v) Ω)) (vsmul (dot Ω v) Ω) :=
    dot_sub_right _ _ _
  have h2 : dot (vsub v (vsmul (dot Ω v) Ω)) v = dot v v - dot Ω v * dot Ω v := by
    rw [dot_comm, dot_sub_right, dot_smul_right, dot_comm v Ω]
  have h3 : dot (vsub v (vsmul (dot Ω v) Ω)) (vsmul (dot Ω v) Ω) = 0 := by
    rw [dot_smul_right, dot_comm (vsub v (vsmul (dot Ω v) Ω)) Ω, dot_sub_right, dot_smul_right, hΩ]
    grind
  rw [h1, h2, h3]; grind

end FinAlgField

section FinAlgOrdered

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem finSum_nonneg {m : Nat} {f : Fin m → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum m f := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    grind

theorem finSum_le_finSum {m : Nat} {f g : Fin m → F} (h : ∀ i, f i ≤ g i) :
    finSum m f ≤ finSum m g := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    grind

theorem fabs_finSum_le {m : Nat} (f : Fin m → F) :
    fabs (finSum m f) ≤ finSum m (fun i => fabs (f i)) := by
  induction m with
  | zero =>
    simp [finSum, fabs]
  | succ k ih =>
    simp only [finSum]
    have h1 := fabs_add_le (finSum k (fun i => f i.castSucc)) (f (Fin.last k))
    have h2 := ih (fun i => f i.castSucc)
    grind

theorem finSum_eq_zero_iff_of_nonneg {m : Nat} {f : Fin m → F}
    (hnn : ∀ i, (0 : F) ≤ f i) :
    finSum m f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum
    induction m with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      simp only [finSum] at hsum
      have h1 : (0 : F) ≤ finSum k (fun i => f i.castSucc) := finSum_nonneg (fun i => hnn i.castSucc)
      have h2 : (0 : F) ≤ f (Fin.last k) := hnn (Fin.last k)
      have hlast : f (Fin.last k) = 0 := by grind
      have hprev : finSum k (fun i => f i.castSucc) = 0 := by grind
      have hall := ih (fun i => hnn i.castSucc) hprev
      intro i
      by_cases hi : i = Fin.last k
      · rw [hi]; exact hlast
      · have hine : i.val ≠ k := fun h => hi (Fin.ext h)
        have hilt : i.val < k := by have := i.isLt; omega
        have heq : (⟨i.val, hilt⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [← heq]
        exact hall ⟨i.val, hilt⟩
  · intro hzero
    rw [finSum_congr hzero, finSum_zero]

theorem dot_nonneg {m : Nat} (u : Vec F m) : (0 : F) ≤ dot u u :=
  finSum_nonneg (fun i => f_sq_nonneg (u i))

theorem finSum_cauchy_schwarz {m : Nat} (u v : Vec F m) :
    dot u v * dot u v ≤ dot u u * dot v v := by
  have h01 := f_zero_lt_one (F := F)
  have h2 : (1 + 1 : F) ≠ 0 := by grind
  have hterm : ∀ i j : Fin m,
      (u i * v j - u j * v i) * (u i * v j - u j * v i) =
      (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) - (1 + 1) * ((u i * v i) * (u j * v j)) := by
    intro i j; grind
  have hsum1 : finSum m (fun i => finSum m (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      finSum m (fun i => finSum m (fun j => (u i * u i) * (v j * v j))) +
      finSum m (fun i => finSum m (fun j => (u j * u j) * (v i * v i))) -
      finSum m (fun i => finSum m (fun j => (1 + 1) * ((u i * v i) * (u j * v j)))) := by
    have hstep : finSum m (fun i => finSum m (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
        finSum m (fun i =>
          finSum m (fun j => (u i * u i) * (v j * v j)) +
          finSum m (fun j => (u j * u j) * (v i * v i)) -
          finSum m (fun j => (1 + 1) * ((u i * v i) * (u j * v j)))) := by
      apply finSum_congr; intro i
      rw [← finSum_add, ← finSum_sub]
      apply finSum_congr; intro j; exact hterm i j
    rw [hstep, finSum_sub, finSum_add]
  have ha : finSum m (fun i => finSum m (fun j => (u i * u i) * (v j * v j))) = dot u u * dot v v := by
    have h : finSum m (fun i => finSum m (fun j => (u i * u i) * (v j * v j))) =
        finSum m (fun i => (u i * u i) * dot v v) := by
      apply finSum_congr; intro i; exact finSum_mul_left (u i * u i) (fun j => v j * v j)
    rw [h, finSum_mul_right]; rfl
  have hb : finSum m (fun i => finSum m (fun j => (u j * u j) * (v i * v i))) = dot u u * dot v v := by
    rw [finSum_swap]
    have h : finSum m (fun j => finSum m (fun i => (u j * u j) * (v i * v i))) =
        finSum m (fun j => (u j * u j) * dot v v) := by
      apply finSum_congr; intro j; exact finSum_mul_left (u j * u j) (fun i => v i * v i)
    rw [h, finSum_mul_right]; rfl
  have hc : finSum m (fun i => finSum m (fun j => (1 + 1) * ((u i * v i) * (u j * v j)))) =
      (1 + 1) * (dot u v * dot u v) := by
    have h : finSum m (fun i => finSum m (fun j => (1 + 1) * ((u i * v i) * (u j * v j)))) =
        finSum m (fun i => (1 + 1) * ((u i * v i) * dot u v)) := by
      apply finSum_congr; intro i
      rw [finSum_mul_left, finSum_mul_left]; rfl
    rw [h, finSum_mul_left, finSum_mul_right]; rfl
  have hexp : finSum m (fun i => finSum m (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      (1 + 1) * (dot u u * dot v v - dot u v * dot u v) := by
    rw [hsum1, ha, hb, hc]; grind
  have hnn : (0 : F) ≤ finSum m (fun i => finSum m (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => f_sq_nonneg _))
  have h2pos : (0 : F) < (1 + 1 : F) := by grind
  have hq : (0 : F) ≤ ((1 + 1) * (dot u u * dot v v - dot u v * dot u v)) / (1 + 1) := by
    rw [← hexp]; exact f_div_nonneg hnn h2pos
  have hdiv : ((1 + 1) * (dot u u * dot v v - dot u v * dot u v)) / (1 + 1) =
      ((1 + 1) * (dot u u * dot v v - dot u v * dot u v)) * (1 + 1)⁻¹ :=
    Field.div_eq_mul_inv _ _
  have hinv : (1 + 1 : F) * (1 + 1 : F)⁻¹ = 1 := Field.mul_inv_cancel h2
  grind

end FinAlgOrdered

/-! ## Section 3: Binary Spin Slices, Walsh-Hadamard Expansion, and Exact K_beta Dichotomy -/

section WalshField

variable {F : Type} [Field F]

def spin (b : Bool) : F := if b then 1 else -1

theorem spin_sq (b : Bool) : spin (F := F) b * spin b = 1 := by
  cases b <;> simp [spin] <;> grind

def consCfg {k : Nat} (b : Bool) (σ : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨j + 1, hj⟩ => σ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def tailCfg {k : Nat} (σ : Fin (k + 1) → Bool) : Fin k → Bool :=
  fun i => σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem tailCfg_consCfg {k : Nat} (b : Bool) (σ : Fin k → Bool) :
    tailCfg (consCfg b σ) = σ := by
  funext i; rfl

def cfgSum : (k : Nat) → ((Fin k → Bool) → F) → F
  | 0, f => f Fin.elim0
  | k + 1, f =>
      cfgSum k (fun σ => f (consCfg false σ)) +
      cfgSum k (fun σ => f (consCfg true σ))

theorem cfgSum_congr {k : Nat} {f g : (Fin k → Bool) → F} (h : ∀ σ, f σ = g σ) :
    cfgSum k f = cfgSum k g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [cfgSum]
    rw [ih (fun σ => h (consCfg false σ)), ih (fun σ => h (consCfg true σ))]

theorem cfgSum_zero (k : Nat) : cfgSum k (fun _ : Fin k → Bool => (0 : F)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cfgSum, ih]; grind

theorem cfgSum_add {k : Nat} (f g : (Fin k → Bool) → F) :
    cfgSum k (fun σ => f σ + g σ) = cfgSum k f + cfgSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cfgSum]
    rw [ih (fun σ => f (consCfg false σ)) (fun σ => g (consCfg false σ))]
    rw [ih (fun σ => f (consCfg true σ)) (fun σ => g (consCfg true σ))]
    grind

theorem cfgSum_mul_left {k : Nat} (c : F) (f : (Fin k → Bool) → F) :
    cfgSum k (fun σ => c * f σ) = c * cfgSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cfgSum]
    rw [ih (fun σ => f (consCfg false σ)), ih (fun σ => f (consCfg true σ))]
    grind

theorem cfgSum_mul_right {k : Nat} (f : (Fin k → Bool) → F) (c : F) :
    cfgSum k (fun σ => f σ * c) = cfgSum k f * c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cfgSum]
    rw [ih (fun σ => f (consCfg false σ)), ih (fun σ => f (consCfg true σ))]
    grind

theorem cfgSum_swap {k n : Nat} (f : (Fin k → Bool) → (Fin n → Bool) → F) :
    cfgSum k (fun σ => cfgSum n (fun τ => f σ τ)) =
    cfgSum n (fun τ => cfgSum k (fun σ => f σ τ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cfgSum]
    rw [ih (fun σ τ => f (consCfg false σ) τ), ih (fun σ τ => f (consCfg true σ) τ)]
    rw [← cfgSum_add]

def walshChar : (k : Nat) → (Fin k → Bool) → (Fin k → Bool) → F
  | 0, _, _ => 1
  | k + 1, A, σ =>
      (if A ⟨0, Nat.zero_lt_succ k⟩ then spin (σ ⟨0, Nat.zero_lt_succ k⟩) else 1) *
      walshChar k (tailCfg A) (tailCfg σ)

def walshWeight (c s : F) : (k : Nat) → (Fin k → Bool) → F
  | 0, _ => 1
  | k + 1, A =>
      (if A ⟨0, Nat.zero_lt_succ k⟩ then s else c) * walshWeight c s k (tailCfg A)

def prodBondKernel (c s : F) : (k : Nat) → (Fin k → Bool) → (Fin k → Bool) → F
  | 0, _, _ => 1
  | k + 1, σ, τ =>
      (c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin (τ ⟨0, Nat.zero_lt_succ k⟩)) *
      prodBondKernel c s k (tailCfg σ) (tailCfg τ)

/-- Theorem 1 (Core): Every Walsh-Hadamard character squares to 1 pointwise. -/
theorem walshChar_sq : ∀ (k : Nat) (A σ : Fin k → Bool),
    walshChar (F := F) k A σ * walshChar k A σ = 1
  | 0, _, _ => by simp [walshChar]; grind
  | k + 1, A, σ => by
    simp only [walshChar]
    have ih := walshChar_sq k (tailCfg A) (tailCfg σ)
    by_cases hA : A ⟨0, Nat.zero_lt_succ k⟩ = true
    · simp only [hA, ↓reduceIte]
      have hsp := spin_sq (F := F) (σ ⟨0, Nat.zero_lt_succ k⟩)
      grind
    · simp only [hA]
      grind

/-- Theorem 2 (Core): `prodBondKernel` is symmetric for every spatial width `k`. -/
theorem prodBondKernel_symm (c s : F) : ∀ (k : Nat) (σ τ : Fin k → Bool),
    prodBondKernel c s k σ τ = prodBondKernel c s k τ σ
  | 0, _, _ => rfl
  | k + 1, σ, τ => by
    simp only [prodBondKernel]
    rw [prodBondKernel_symm c s k (tailCfg σ) (tailCfg τ)]
    grind

/-- Theorem 4 (Core): Exact inductive Walsh-Hadamard spectral expansion of `prodBondKernel`
for ALL spatial widths `k >= 0`:
`prodBondKernel c s k σ τ = sum_{A} walshWeight c s k A * walshChar k A σ * walshChar k A τ`. -/
theorem prodBondKernel_walsh_expansion (c s : F) :
    ∀ (k : Nat) (σ τ : Fin k → Bool),
    prodBondKernel c s k σ τ =
    cfgSum k (fun A => walshWeight c s k A * walshChar k A σ * walshChar k A τ)
  | 0, σ, τ => by
    simp [prodBondKernel, cfgSum, walshWeight, walshChar]; grind
  | k + 1, σ, τ => by
    simp only [prodBondKernel, cfgSum]
    have hF : cfgSum k (fun A => walshWeight c s (k + 1) (consCfg false A) *
        walshChar (k + 1) (consCfg false A) σ * walshChar (k + 1) (consCfg false A) τ) =
        c * cfgSum k (fun A => walshWeight c s k A * walshChar k A (tailCfg σ) * walshChar k A (tailCfg τ)) := by
      rw [← cfgSum_mul_left]
      apply cfgSum_congr; intro A
      simp [walshWeight, walshChar, consCfg, tailCfg_consCfg]
      grind
    have hT : cfgSum k (fun A => walshWeight c s (k + 1) (consCfg true A) *
        walshChar (k + 1) (consCfg true A) σ * walshChar (k + 1) (consCfg true A) τ) =
        (s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin (τ ⟨0, Nat.zero_lt_succ k⟩)) *
        cfgSum k (fun A => walshWeight c s k A * walshChar k A (tailCfg σ) * walshChar k A (tailCfg τ)) := by
      rw [← cfgSum_mul_left]
      apply cfgSum_congr; intro A
      simp [walshWeight, walshChar, consCfg, tailCfg_consCfg]
      grind
    rw [hF, hT, prodBondKernel_walsh_expansion c s k (tailCfg σ) (tailCfg τ)]
    grind

theorem cfgSum_prodBondKernel_const_row (c s : F) :
    ∀ (k : Nat) (σ : Fin k → Bool),
    cfgSum k (fun τ => prodBondKernel c s k σ τ) = fpow ((1 + 1) * c) k
  | 0, _ => by simp [cfgSum, prodBondKernel, fpow]
  | k + 1, σ => by
    simp only [cfgSum, prodBondKernel, consCfg, tailCfg_consCfg]
    have hF : cfgSum k (fun τ => (c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin false) *
        prodBondKernel c s k (tailCfg σ) τ) =
        (c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin false) * fpow ((1 + 1) * c) k := by
      rw [cfgSum_mul_left, cfgSum_prodBondKernel_const_row c s k (tailCfg σ)]
    have hT : cfgSum k (fun τ => (c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin true) *
        prodBondKernel c s k (tailCfg σ) τ) =
        (c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin true) * fpow ((1 + 1) * c) k := by
      rw [cfgSum_mul_left, cfgSum_prodBondKernel_const_row c s k (tailCfg σ)]
    rw [hF, hT]
    simp [spin, fpow]
    grind

/-- Theorem 6 (Core): Exact all-L negative eigenstate identity and sharp beta < 0 obstruction.
For EVERY spatial extent `L >= 0`, the single-spin witness `u_-(σ) = spin(σ_0)` evaluates to
`4^(L+1) * c^L * s`. -/
theorem prodBondKernel_neg_witness_exact (c s : F) (L : Nat) :
    cfgSum (L + 1) (fun σ => cfgSum (L + 1) (fun τ =>
      spin (σ ⟨0, Nat.zero_lt_succ L⟩) * prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩))) =
    (1 + 1) * (1 + 1) * s * fpow (((1 + 1) * (1 + 1)) * c) L := by
  have hinner : ∀ σ : Fin (L + 1) → Bool,
      cfgSum (L + 1) (fun τ => prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩)) =
      (1 + 1) * s * spin (σ ⟨0, Nat.zero_lt_succ L⟩) * fpow ((1 + 1) * c) L := by
    intro σ
    simp only [cfgSum, prodBondKernel, consCfg, tailCfg_consCfg]
    have hF : cfgSum L (fun τ => (c + s * spin (σ ⟨0, Nat.zero_lt_succ L⟩) * spin false) *
        prodBondKernel c s L (tailCfg σ) τ * spin false) =
        (c + s * spin (σ ⟨0, Nat.zero_lt_succ L⟩) * spin false) * spin false * fpow ((1 + 1) * c) L := by
      rw [cfgSum_mul_right, cfgSum_mul_left, cfgSum_prodBondKernel_const_row c s L (tailCfg σ)]
      grind
    have hT : cfgSum L (fun τ => (c + s * spin (σ ⟨0, Nat.zero_lt_succ L⟩) * spin true) *
        prodBondKernel c s L (tailCfg σ) τ * spin true) =
        (c + s * spin (σ ⟨0, Nat.zero_lt_succ L⟩) * spin true) * spin true * fpow ((1 + 1) * c) L := by
      rw [cfgSum_mul_right, cfgSum_mul_left, cfgSum_prodBondKernel_const_row c s L (tailCfg σ)]
      grind
    rw [hF, hT]
    simp [spin]
    grind
  have houter : cfgSum (L + 1) (fun σ => cfgSum (L + 1) (fun τ =>
      spin (σ ⟨0, Nat.zero_lt_succ L⟩) * prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩))) =
      cfgSum (L + 1) (fun _ => (1 + 1) * s * fpow ((1 + 1) * c) L) := by
    apply cfgSum_congr; intro σ
    have h1 : cfgSum (L + 1) (fun τ =>
        spin (σ ⟨0, Nat.zero_lt_succ L⟩) * prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩)) =
        spin (σ ⟨0, Nat.zero_lt_succ L⟩) *
        cfgSum (L + 1) (fun τ => prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩)) := by
      rw [← cfgSum_mul_left]
      apply cfgSum_congr; intro τ; grind
    rw [h1, hinner σ]
    have hsq := spin_sq (F := F) (σ ⟨0, Nat.zero_lt_succ L⟩)
    grind
  rw [houter]
  have hconst : ∀ (k : Nat) (x : F), cfgSum (F := F) k (fun _ => x) = fpow (1 + 1) k * x := by
    intro k x
    induction k with
    | zero => simp [cfgSum, fpow]; grind
    | succ k ih => simp [cfgSum, fpow, ih]; grind
  rw [hconst (L + 1)]
  simp only [fpow]
  have h4 := fpow_mul_distrib (F := F) (1 + 1) ((1 + 1) * c) L
  have hassoc : ((1 + 1 : F) * ((1 + 1) * c)) = ((1 + 1) * (1 + 1)) * c := by grind
  rw [hassoc] at h4
  grind

end WalshField

section WalshOrdered

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem cfgSum_nonneg {k : Nat} {f : (Fin k → Bool) → F} (h : ∀ σ, (0 : F) ≤ f σ) :
    (0 : F) ≤ cfgSum k f := by
  induction k with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [cfgSum]
    have h1 := ih (fun σ => h (consCfg false σ))
    have h2 := ih (fun σ => h (consCfg true σ))
    grind

/-- Theorem 3 (Core): `prodBondKernel` is strictly positive whenever `|s| < c`. -/
theorem prodBondKernel_pos {c s : F} (hcs : fabs s < c) :
    ∀ (k : Nat) (σ τ : Fin k → Bool), (0 : F) < prodBondKernel c s k σ τ
  | 0, _, _ => by simp [prodBondKernel]; exact f_zero_lt_one
  | k + 1, σ, τ => by
    simp only [prodBondKernel]
    have ih := prodBondKernel_pos hcs k (tailCfg σ) (tailCfg τ)
    have hfac : (0 : F) < c + s * spin (σ ⟨0, Nat.zero_lt_succ k⟩) * spin (τ ⟨0, Nat.zero_lt_succ k⟩) := by
      have hab : -c < s ∧ s < c := by
        unfold fabs at hcs; split at hcs <;> grind
      cases σ ⟨0, Nat.zero_lt_succ k⟩ <;> cases τ ⟨0, Nat.zero_lt_succ k⟩ <;> simp [spin] <;> grind
    exact f_mul_pos hfac ih

theorem walshWeight_nonneg {c s : F} (hc : (0 : F) ≤ c) (hs : (0 : F) ≤ s) :
    ∀ (k : Nat) (A : Fin k → Bool), (0 : F) ≤ walshWeight c s k A
  | 0, _ => by
    have h01 := f_zero_lt_one (F := F); simp [walshWeight]; grind
  | k + 1, A => by
    simp only [walshWeight]
    have ih := walshWeight_nonneg hc hs k (tailCfg A)
    split
    · exact f_mul_nonneg hs ih
    · exact f_mul_nonneg hc ih

/-- Theorem 5 (Core): Exact bond-kernel quadratic positivity for ALL spatial widths `k`
when `c >= 0` and `s >= 0` (i.e. `beta >= 0`), proved directly from Walsh-Hadamard factorization. -/
theorem prodBondKernel_quad_nonneg {c s : F} (hc : (0 : F) ≤ c) (hs : (0 : F) ≤ s)
    (k : Nat) (u : (Fin k → Bool) → F) :
    (0 : F) ≤ cfgSum k (fun σ => cfgSum k (fun τ => u σ * prodBondKernel c s k σ τ * u τ)) := by
  have hexp : cfgSum k (fun σ => cfgSum k (fun τ => u σ * prodBondKernel c s k σ τ * u τ)) =
      cfgSum k (fun A => walshWeight c s k A *
        (cfgSum k (fun σ => u σ * walshChar k A σ)) *
        (cfgSum k (fun σ => u σ * walshChar k A σ))) := by
    have h1 : cfgSum k (fun σ => cfgSum k (fun τ => u σ * prodBondKernel c s k σ τ * u τ)) =
        cfgSum k (fun σ => cfgSum k (fun τ =>
          cfgSum k (fun A => walshWeight c s k A * (u σ * walshChar k A σ) * (u τ * walshChar k A τ)))) := by
      apply cfgSum_congr; intro σ
      apply cfgSum_congr; intro τ
      rw [prodBondKernel_walsh_expansion c s k σ τ, ← cfgSum_mul_left, ← cfgSum_mul_right]
      apply cfgSum_congr; intro A; grind
    rw [h1]
    have h2 : cfgSum k (fun σ => cfgSum k (fun τ =>
          cfgSum k (fun A => walshWeight c s k A * (u σ * walshChar k A σ) * (u τ * walshChar k A τ)))) =
        cfgSum k (fun σ => cfgSum k (fun A =>
          cfgSum k (fun τ => walshWeight c s k A * (u σ * walshChar k A σ) * (u τ * walshChar k A τ)))) := by
      apply cfgSum_congr; intro σ; exact cfgSum_swap _
    rw [h2, cfgSum_swap]
    apply cfgSum_congr; intro A
    have h3 : cfgSum k (fun σ => cfgSum k (fun τ =>
        walshWeight c s k A * (u σ * walshChar k A σ) * (u τ * walshChar k A τ))) =
        cfgSum k (fun σ => (walshWeight c s k A * (u σ * walshChar k A σ)) *
          cfgSum k (fun τ => u τ * walshChar k A τ)) := by
      apply cfgSum_congr; intro σ; exact cfgSum_mul_left _ _
    rw [h3, cfgSum_mul_right, cfgSum_mul_left]
  rw [hexp]
  apply cfgSum_nonneg; intro A
  have hw := walshWeight_nonneg hc hs k A
  have hsq := f_sq_nonneg (cfgSum k (fun σ => u σ * walshChar k A σ))
  have hmul := f_mul_nonneg hw hsq
  grind

/-- Theorem 7 (Core): Strict negativity of the single-spin witness for all `L >= 0` when `c > 0, s < 0`. -/
theorem prodBondKernel_neg_witness_lt_zero {c s : F} (hc : (0 : F) < c) (hs : s < (0 : F)) (L : Nat) :
    cfgSum (L + 1) (fun σ => cfgSum (L + 1) (fun τ =>
      spin (σ ⟨0, Nat.zero_lt_succ L⟩) * prodBondKernel c s (L + 1) σ τ * spin (τ ⟨0, Nat.zero_lt_succ L⟩))) < 0 := by
  rw [prodBondKernel_neg_witness_exact c s L]
  have h01 := f_zero_lt_one (F := F)
  have h4pos : (0 : F) < (1 + 1) * (1 + 1) := by grind
  have h4cpos : (0 : F) < ((1 + 1) * (1 + 1)) * c := f_mul_pos h4pos hc
  have hpowpos : (0 : F) < fpow (((1 + 1) * (1 + 1)) * c) L := fpow_pos h4cpos L
  have hpos : (0 : F) < ((1 + 1) * (1 + 1)) * fpow (((1 + 1) * (1 + 1)) * c) L := f_mul_pos h4pos hpowpos
  have hneg : (0 : F) < (-s) * (((1 + 1) * (1 + 1)) * fpow (((1 + 1) * (1 + 1)) * c) L) :=
    f_mul_pos (by grind) hpos
  grind

end WalshOrdered

end IsingStrip
