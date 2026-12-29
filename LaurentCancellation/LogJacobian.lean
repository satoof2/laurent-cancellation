module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Signed Jacobians of projective coordinates and logarithmic fibre coordinates

`u r` stands for `x_r / x_a`, so `u a = 1`, and `g = u b` is the ratio `x_b / x_a`.
The coordinates of chart `b` are `u r / u b`. Fibre coordinates change by
`y' i = g ^ e i * y i ^ σ i` with integral `e i` and `σ i`. All comparisons are first
proved for the differentials themselves, with values in an arbitrary `K`-module, and then
for the determinants of an arbitrary family of derivations.
-/
@[expose] public section
noncomputable section
namespace LaurentCancellation
open Matrix

variable {K : Type*} [Field K] {κ : ℕ}

section Base

/-- The matrix expressing `d (u r / u b)`, `r ≠ b`, through `d (u s)`, `s ≠ a`. -/
def baseTransition (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K) : Matrix (Fin κ) (Fin κ) K :=
  of fun i l => (if b.succAbove i = a.succAbove l then (u b)⁻¹ else 0) -
    (if b = a.succAbove l then u (b.succAbove i) * (u b)⁻¹ ^ 2 else 0)

/-- `baseTransition` with the row `b` and the column `a` restored; the new column is `u / u b`. -/
private def bordered (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K) :
    Matrix (Fin (κ + 1)) (Fin (κ + 1)) K :=
  of fun r s => if s = a then u r * (u b)⁻¹ else
    (if r = s then (u b)⁻¹ else 0) - (if b = s then u r * (u b)⁻¹ ^ 2 else 0)

private theorem det_scaled (a : Fin (κ + 1)) (u : Fin (κ + 1) → K) (h : K) (ha : u a = 1) :
    (of fun r s => if s = a then u r * h else if r = s then h else 0 :
      Matrix (Fin (κ + 1)) (Fin (κ + 1)) K).det = h ^ (κ + 1) := by
  have e : (of fun r s => if s = a then u r * h else if r = s then h else 0 :
      Matrix (Fin (κ + 1)) (Fin (κ + 1)) K) =
      h • (1 : Matrix (Fin (κ + 1)) (Fin (κ + 1)) K).updateCol a u := by
    ext r s
    by_cases hs : s = a
    · subst hs; simp [mul_comm]
    · simp [hs, Matrix.one_apply]
  rw [e, det_smul, Fintype.card_fin, ← cramer_apply, cramer_one]
  simp [ha]

private theorem det_bordered (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K) (ha : u a = 1) :
    (bordered a b u).det = (u b)⁻¹ ^ (κ + 1) := by
  rw [← det_scaled a u (u b)⁻¹ ha]
  by_cases hab : b = a
  · congr 1
    ext r s
    by_cases hs : s = a
    · simp [bordered, hs]
    · simp [bordered, hs, hab, Ne.symm hs]
  · rw [← det_updateCol_add_smul_self _ hab (u b)⁻¹]
    congr 1
    ext r s
    by_cases hs : s = a
    · subst hs; simp [bordered, Ne.symm hab]
    · by_cases hb : s = b
      · subst hb; simp [bordered, hs]; ring
      · simp [bordered, hs, hb, Ne.symm hb]

/-- The signed cofactor calculation. It includes `a = b` and `κ = 0`. -/
theorem det_baseTransition (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K)
    (ha : u a = 1) (hb : u b ≠ 0) :
    (baseTransition a b u).det = (-1) ^ (a + b : ℕ) * (u b)⁻¹ ^ (κ + 1) := by
  have h := det_succ_row (bordered a b u) b
  rw [det_bordered a b u ha, Finset.sum_eq_single a] at h
  · have e : (bordered a b u).submatrix b.succAbove a.succAbove = baseTransition a b u := by
      ext i l
      simp [bordered, baseTransition, Fin.succAbove_ne]
    have hv : bordered a b u b a = 1 := by simp [bordered, hb]
    rw [e, hv, mul_one] at h
    rw [h, ← mul_assoc, ← pow_add, add_comm (b : ℕ) a, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · intro s _ hs
    have hz : bordered a b u b s = 0 := by
      by_cases hbs : b = s
      · subst hbs; simp [bordered, hs]; field_simp; simp
      · simp [bordered, hs, hbs]
    simp [hz]
  · simp

end Base

section Differentials
variable {k M : Type*} [CommRing k] [Algebra k K] [AddCommGroup M] [Module K M] [Module k M]

/-- The logarithmic differential `d x / x`; it is zero at `x = 0`. -/
def logDifferential (D : Derivation k K M) (x : K) : M := x⁻¹ • D x

@[simp] theorem logDifferential_one (D : Derivation k K M) : logDifferential D 1 = 0 := by
  simp [logDifferential]

theorem logDifferential_mul (D : Derivation k K M) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDifferential D (x * y) = logDifferential D x + logDifferential D y := by
  simp only [logDifferential, D.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

/-- Valid for every integer, including zero and negative exponents, and also at `x = 0`. -/
theorem logDifferential_zpow (D : Derivation k K M) (x : K) (n : ℤ) :
    logDifferential D (x ^ n) = (n : K) • logDifferential D x := by
  by_cases hx : x = 0
  · by_cases hn : n = 0
    · simp [hn]
    · simp [logDifferential, hx, zero_zpow n hn]
  · rw [logDifferential, logDifferential, D.leibniz_zpow, ← Int.cast_smul_eq_zsmul K,
      smul_smul, smul_smul, smul_smul]
    congr 1
    rw [zpow_sub_one₀ hx]
    field_simp

theorem logDifferential_inv (D : Derivation k K M) (x : K) :
    logDifferential D x⁻¹ = -logDifferential D x := by
  simpa using logDifferential_zpow D x (-1)

/-- The base differentials in chart `b` are obtained from those in chart `a`. -/
theorem base_differential (D : Derivation k K M) (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K)
    (ha : u a = 1) (i : Fin κ) :
    D (u (b.succAbove i) / u b) =
      ∑ l, baseTransition a b u i l • D (u (a.succAbove l)) := by
  have hD : D (u a) = 0 := by simp [ha]
  have pick (r : Fin (κ + 1)) (c : K) :
      ∑ l, (if r = a.succAbove l then c else 0) • D (u (a.succAbove l)) = c • D (u r) := by
    have h := Fin.sum_univ_succAbove (fun s => (if r = s then c else 0) • D (u s)) a
    rw [hD, smul_zero, zero_add] at h
    rw [← h]
    simp [ite_smul]
  simp only [baseTransition, of_apply, sub_smul, Finset.sum_sub_distrib, pick]
  rw [D.leibniz_div, smul_sub, smul_smul, smul_smul]
  by_cases hb : u b = 0
  · simp [hb]
  · congr 2 <;> field_simp

/-- The differential of the base ratio through the coordinates of chart `a`.
For `a = b` both sides vanish. -/
theorem ratio_logDifferential (D : Derivation k K M) (a b : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (ha : u a = 1) :
    logDifferential D (u b) =
      ∑ l, (if b = a.succAbove l then (u b)⁻¹ else 0) • D (u (a.succAbove l)) := by
  have h := Fin.sum_univ_succAbove (fun s => (if b = s then (u b)⁻¹ else 0) • D (u s)) a
  rw [show D (u a) = 0 by simp [ha], smul_zero, zero_add] at h
  rw [← h]
  simp [ite_smul, logDifferential]

variable {J : Type*}

/-- Base differentials, omitting the coordinate `a`, followed by logarithmic fibre differentials. -/
def logFrame (D : Derivation k K M) (a : Fin (κ + 1)) (u : Fin (κ + 1) → K) (y : J → K) :
    Fin κ ⊕ J → M :=
  Sum.elim (fun i => D (u (a.succAbove i))) (fun i => logDifferential D (y i))

/-- The transition matrix of `logFrame`. The lower-left block does not affect its determinant. -/
def logTransition [DecidableEq J] (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K) (e σ : J → ℤ) :
    Matrix (Fin κ ⊕ J) (Fin κ ⊕ J) K :=
  fromBlocks (baseTransition a b u) 0
    (of fun i l => (e i : K) * if b = a.succAbove l then (u b)⁻¹ else 0)
    (diagonal fun i => (σ i : K))

theorem det_logTransition [Fintype J] [DecidableEq J] (a b : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (e σ : J → ℤ) (ha : u a = 1) (hb : u b ≠ 0) :
    (logTransition a b u e σ).det =
      (-1) ^ (a + b : ℕ) * (u b)⁻¹ ^ (κ + 1) * ∏ i, (σ i : K) := by
  rw [logTransition, det_fromBlocks_zero₁₂, det_baseTransition a b u ha hb, det_diagonal]

/-- Simultaneous change of the base chart, the fibre frames and the fibre ends. -/
theorem logFrame_transition [Fintype J] [DecidableEq J] (D : Derivation k K M)
    (a b : Fin (κ + 1)) (u : Fin (κ + 1) → K) (y : J → K) (e σ : J → ℤ)
    (ha : u a = 1) (hb : u b ≠ 0) (hy : ∀ i, y i ≠ 0) (i : Fin κ ⊕ J) :
    logFrame D b (fun r => u r / u b) (fun i => u b ^ e i * y i ^ σ i) i =
      ∑ j, logTransition a b u e σ i j • logFrame D a u y j := by
  rw [Fintype.sum_sum_type]
  rcases i with i | i
  · simp [logFrame, logTransition, base_differential D a b u ha]
  · simp only [logFrame, logTransition, Sum.elim_inr, Sum.elim_inl, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, of_apply, mul_smul, ← Finset.smul_sum]
    rw [← ratio_logDifferential D a b u ha,
      logDifferential_mul D (zpow_ne_zero _ hb) (zpow_ne_zero _ (hy i)),
      logDifferential_zpow, logDifferential_zpow]
    simp [diagonal_apply, ite_smul]

end Differentials

section Determinants
variable {k J : Type*} [CommRing k] [Algebra k K] [Fintype J] [DecidableEq J]

/-- Rows are `d u_r`, `r ≠ a`, and `d y_i / y_i`; columns are the given derivations. -/
def logJacobian (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (y : J → K) : Matrix (Fin κ ⊕ J) (Fin κ ⊕ J) K :=
  of fun i j => logFrame (D j) a u y i

/-- Rows are the ordinary differentials `d u_r`, `r ≠ a`, and `d y_i`. -/
def chartJacobian (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (y : J → K) : Matrix (Fin κ ⊕ J) (Fin κ ⊕ J) K :=
  of fun i j => D j (Sum.elim (fun i => u (a.succAbove i)) y i)

theorem det_chartJacobian (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (y : J → K) (hy : ∀ i, y i ≠ 0) :
    (chartJacobian D a u y).det = (∏ i, y i) * (logJacobian D a u y).det := by
  have h := det_mul_column (Sum.elim (fun _ : Fin κ => (1 : K)) y) (logJacobian D a u y)
  rw [Fintype.prod_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul] at h
  rw [← h]
  congr 1
  ext i j
  rcases i with i | i
  · simp [chartJacobian, logJacobian, logFrame]
  · simp [chartJacobian, logJacobian, logFrame, logDifferential, hy i]

omit [Fintype J] in
/-- Dual coordinate derivations have ordinary Jacobian one. -/
theorem chartJacobian_eq_one (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (y : J → K)
    (hD : ∀ i j, D j (Sum.elim (fun i => u (a.succAbove i)) y i) = if i = j then 1 else 0) :
    chartJacobian D a u y = 1 := by
  ext i j
  simp [chartJacobian, hD, Matrix.one_apply]

theorem det_logJacobian_transition (D : Fin κ ⊕ J → Derivation k K K) (a b : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (y : J → K) (e σ : J → ℤ)
    (ha : u a = 1) (hb : u b ≠ 0) (hy : ∀ i, y i ≠ 0) :
    (logJacobian D b (fun r => u r / u b) (fun i => u b ^ e i * y i ^ σ i)).det =
      (-1) ^ (a + b : ℕ) * (u b)⁻¹ ^ (κ + 1) * (∏ i, (σ i : K)) *
        (logJacobian D a u y).det := by
  rw [← det_logTransition a b u e σ ha hb, ← det_mul]
  congr 1
  ext i j
  simp [logJacobian, Matrix.mul_apply, logFrame_transition (D j) a b u y e σ ha hb hy]

/-- The signed base ratio, for arbitrary derivations. This is the case without fibre rows. -/
theorem signed_base_jacobian (D : Fin κ → Derivation k K K) (a b : Fin (κ + 1))
    (u : Fin (κ + 1) → K) (ha : u a = 1) (hb : u b ≠ 0) :
    (-1) ^ (b : ℕ) * (of fun i j => D j (u (b.succAbove i) / u b) : Matrix _ _ K).det =
      (u b)⁻¹ ^ (κ + 1) *
        ((-1) ^ (a : ℕ) * (of fun i j => D j (u (a.succAbove i)) : Matrix _ _ K).det) := by
  have e : (of fun i j => D j (u (b.succAbove i) / u b) : Matrix _ _ K) =
      baseTransition a b u * of fun i j => D j (u (a.succAbove i)) := by
    ext i j
    simp [Matrix.mul_apply, base_differential (D j) a b u ha]
  rw [e, det_mul, det_baseTransition a b u ha hb, pow_add]
  have hs : ((-1 : K) ^ (b : ℕ)) * (-1) ^ (b : ℕ) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  linear_combination ((-1) ^ (a : ℕ) * (u b)⁻¹ ^ (κ + 1) *
    (of fun i j => D j (u (a.succAbove i)) : Matrix _ _ K).det) * hs

end Determinants

section Sides
variable {k J : Type*} [CommRing k] [Algebra k K] [Fintype J] [DecidableEq J]

/-- The exponent of a fibre coordinate at the zero end (`false`) or the infinite end (`true`). -/
def endSign (s : Bool) : ℤ := if s then -1 else 1

@[simp] theorem endSign_false : endSign false = 1 := rfl
@[simp] theorem endSign_true : endSign true = -1 := rfl

theorem endSign_mul_self (s : Bool) : endSign s * endSign s = 1 := by cases s <;> rfl

/-- The orientation of a chart, `(-1) ^ (a + #{i | ε i = true})`. -/
def chartSign (a : Fin (κ + 1)) (ε : J → Bool) : K :=
  (-1) ^ (a : ℕ) * ∏ i, (endSign (ε i) : K)

omit [DecidableEq J] in
theorem chartSign_eq (a : Fin (κ + 1)) (ε : J → Bool) :
    (chartSign a ε : K) = (-1) ^ ((a : ℕ) + (Finset.univ.filter fun i => ε i = true).card) := by
  rw [chartSign, pow_add, ← Finset.prod_const, Finset.prod_filter]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by cases ε i <;> simp

omit [DecidableEq J] in
theorem chartSign_mul_self (a : Fin (κ + 1)) (ε : J → Bool) :
    (chartSign a ε : K) * chartSign a ε = 1 := by
  rw [chartSign_eq, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- The coefficient of the oriented logarithmic form with base equation `f`, evaluated on `D`.
The denominator is the full boundary equation `f * ∏ i, y i`. -/
def logFormCoeff (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1)) (ε : J → Bool)
    (u : Fin (κ + 1) → K) (y : J → K) (f : K) : K :=
  chartSign a ε / (f * ∏ i, y i) * (chartJacobian D a u y).det

theorem logFormCoeff_eq (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1)) (ε : J → Bool)
    (u : Fin (κ + 1) → K) (y : J → K) (f : K) (hy : ∀ i, y i ≠ 0) :
    logFormCoeff D a ε u y f = chartSign a ε / f * (logJacobian D a u y).det := by
  have hp : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hy i
  rw [logFormCoeff, det_chartJacobian D a u y hy, ← mul_assoc]
  congr 1
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hp]

/-- Coordinates at arbitrary ends after changing the base frame, written in the old
coordinates. The exponent `c i` may be negative or zero. -/
theorem end_transition (g z : K) (c : ℤ) (s t : Bool) :
    (g ^ (-c) * z) ^ endSign t =
      g ^ (-(endSign t * c)) * (z ^ endSign s) ^ (endSign s * endSign t) := by
  rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc, endSign_mul_self, one_mul]
  congr 2
  ring

/-- The oriented logarithmic forms differ by `g ^ (ℓ - (κ + 1))`. Base charts and all fibre
ends change simultaneously; `D` is arbitrary, and `a = b`, empty `J` and any integral
weights `c` are included. -/
theorem logFormCoeff_transition (D : Fin κ ⊕ J → Derivation k K K) (a b : Fin (κ + 1))
    (ε δ : J → Bool) (u : Fin (κ + 1) → K) (z : J → K) (c : J → ℤ) (f : K) (ℓ : ℕ)
    (ha : u a = 1) (hb : u b ≠ 0) (hz : ∀ i, z i ≠ 0) :
    logFormCoeff D b δ (fun r => u r / u b) (fun i => (u b ^ (-c i) * z i) ^ endSign (δ i))
        (f / u b ^ ℓ) =
      u b ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) *
        logFormCoeff D a ε u (fun i => z i ^ endSign (ε i)) f := by
  have hy (i : J) : z i ^ endSign (ε i) ≠ 0 := zpow_ne_zero _ (hz i)
  have hy' (i : J) : (u b ^ (-c i) * z i) ^ endSign (δ i) ≠ 0 :=
    zpow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hb) (hz i))
  rw [logFormCoeff_eq D b δ _ _ _ hy', logFormCoeff_eq D a ε _ _ _ hy]
  simp_rw [fun i => end_transition (u b) (z i) (c i) (ε i) (δ i)]
  rw [det_logJacobian_transition D a b u _ _ _ ha hb hy, zpow_sub₀ hb, zpow_natCast,
    zpow_natCast]
  have hs : ((-1 : K) ^ (b : ℕ)) * (-1) ^ (b : ℕ) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have hd : (∏ i, (endSign (δ i) : K)) * ∏ i, (endSign (δ i) : K) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [← Int.cast_mul, endSign_mul_self, Int.cast_one]
  simp only [chartSign, Int.cast_mul, Finset.prod_mul_distrib, pow_add, div_eq_mul_inv,
    mul_inv, inv_inv, inv_pow]
  linear_combination ((-1) ^ (a : ℕ) * (∏ i, (endSign (ε i) : K)) * f⁻¹ * u b ^ ℓ *
    ((u b ^ κ)⁻¹ * (u b ^ 1)⁻¹) *
    (logJacobian D a u fun i => z i ^ endSign (ε i)).det) *
    ((∏ i, (endSign (δ i) : K)) * (∏ i, (endSign (δ i) : K)) * hs + hd)

/-- The same transition with a natural exponent when `κ + 1 ≤ ℓ`. -/
theorem logFormCoeff_transition_nat (D : Fin κ ⊕ J → Derivation k K K) (a b : Fin (κ + 1))
    (ε δ : J → Bool) (u : Fin (κ + 1) → K) (z : J → K) (c : J → ℤ) (f : K) (ℓ : ℕ)
    (hℓ : κ + 1 ≤ ℓ) (ha : u a = 1) (hb : u b ≠ 0) (hz : ∀ i, z i ≠ 0) :
    logFormCoeff D b δ (fun r => u r / u b) (fun i => (u b ^ (-c i) * z i) ^ endSign (δ i))
        (f / u b ^ ℓ) =
      u b ^ (ℓ - (κ + 1)) * logFormCoeff D a ε u (fun i => z i ^ endSign (ε i)) f := by
  rw [logFormCoeff_transition D a b ε δ u z c f ℓ ha hb hz, ← Nat.cast_sub hℓ, zpow_natCast]

/-- In coordinates dual to `D`, the form is the orientation divided by the boundary equation. -/
theorem logFormCoeff_of_dual (D : Fin κ ⊕ J → Derivation k K K) (a : Fin (κ + 1))
    (ε : J → Bool) (u : Fin (κ + 1) → K) (y : J → K) (f : K)
    (hD : ∀ i j, D j (Sum.elim (fun i => u (a.succAbove i)) y i) = if i = j then 1 else 0) :
    logFormCoeff D a ε u y f = chartSign a ε / (f * ∏ i, y i) := by
  rw [logFormCoeff, chartJacobian_eq_one D a u y hD, det_one, mul_one]

end Sides
end LaurentCancellation
