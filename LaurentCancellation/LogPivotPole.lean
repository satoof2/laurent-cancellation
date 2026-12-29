module

public import LaurentCancellation.ChartValuation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Replacing a base differential by the logarithmic differential of the base equation

The rows of a square matrix are the differentials of base coordinates `u` and the logarithmic
differentials of fibre coordinates `y`, evaluated on derivations `D j` of the function field. An
equivalence `e : ι ≃ B ⊕ J` separates the two kinds of rows, so `ι = Fin N` is allowed and the
numbers of base and fibre rows need not agree with those of the source.

For a base equation `f` with `df = ∑ pᵢ duᵢ` and `pₖ` a unit, row `k` is replaced by `df / f`. The
determinant is multiplied by `pₖ / f`, so `q det M / f` equals `(q / pₖ) det M'` and has at most a
simple pole. If `f` and all `y` are units there is no pole. No determinant is assumed nonzero.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open ChartValuation

section Field
variable {k K ι B J : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Base rows are differentials, fibre rows logarithmic differentials. Columns are derivations. -/
def pivotMatrix (e : ι ≃ B ⊕ J) (D : ι → Derivation k K K) (u : B → K) (y : J → K) :
    Matrix ι ι K :=
  Matrix.of fun i j => Sum.elim (fun b => D j (u b)) (fun r => D j (y r) / y r) (e i)

variable (e : ι ≃ B ⊕ J) (D : ι → Derivation k K K) (u : B → K) (y : J → K)

@[simp] theorem pivotMatrix_base (b : B) (j : ι) :
    pivotMatrix e D u y (e.symm (.inl b)) j = D j (u b) := by
  simp [pivotMatrix]

@[simp] theorem pivotMatrix_fibre (r : J) (j : ι) :
    pivotMatrix e D u y (e.symm (.inr r)) j = D j (y r) / y r := by
  simp [pivotMatrix]

variable [Fintype ι] [DecidableEq ι]

/-- The fibre part of the boundary denominator is absorbed by the logarithmic rows. -/
theorem det_pivotMatrix [Fintype J] (hy : ∀ r, y r ≠ 0) :
    (Matrix.of fun i j => D j (Sum.elim u y (e i))).det =
      (∏ r, y r) * (pivotMatrix e D u y).det := by
  classical
  have := Finite.of_equiv ι e
  have : Finite B := Finite.of_injective (Sum.inl : B → B ⊕ J) Sum.inl_injective
  let := Fintype.ofFinite B
  let w : ι → K := fun i => Sum.elim (fun _ => 1) y (e i)
  have hw : ∏ i, w i = ∏ r, y r := by
    rw [Equiv.prod_comp e (Sum.elim (fun _ => 1) y), Fintype.prod_sum_type]
    simp
  rw [← hw, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply, pivotMatrix, w]
  rcases e i with b | r
  · simp
  · exact (mul_div_cancel₀ _ (hy r)).symm

/-- The coefficient with the full boundary denominator, in terms of the logarithmic rows. -/
theorem pivot_coeff_eq [Fintype J] (hy : ∀ r, y r ≠ 0) (q f : K) :
    q / (f * ∏ r, y r) * (Matrix.of fun i j => D j (Sum.elim u y (e i))).det =
      q * (pivotMatrix e D u y).det / f := by
  have hp : ∏ r, y r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hy r
  rw [det_pivotMatrix e D u y hy, ← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hp,
    div_mul_eq_mul_div]

/-- Replacing the base row `b` by the logarithmic differential of `f`. -/
theorem det_pivot_row [Fintype B] (f : K) (p : B → K)
    (hf : ∀ j, D j f = ∑ i, p i * D j (u i)) (b : B) :
    ((pivotMatrix e D u y).updateRow (e.symm (.inl b)) fun j => D j f / f).det =
      p b / f * (pivotMatrix e D u y).det := by
  classical
  have := Finite.of_equiv ι e
  have : Finite J := Finite.of_injective (Sum.inr : J → B ⊕ J) Sum.inr_injective
  let := Fintype.ofFinite J
  let c : ι → K := fun i => Sum.elim (fun b => p b / f) (fun _ => 0) (e i)
  have hr : (fun j => D j f / f) = ∑ i, c i • pivotMatrix e D u y i := by
    ext j
    rw [Finset.sum_apply, ← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sum_type, hf, Finset.sum_div]
    simp [c, div_mul_eq_mul_div]
  rw [hr, Matrix.det_updateRow_sum]
  simp [c]

end Field

section Local
variable {A R K ι B J : Type*} [CommRing A] [CommRing R] [Algebra A R] [Field K]
    [Algebra A K] [Algebra R K] [IsScalarTower A R K] [Algebra ℂ K]
    [Fintype ι] [DecidableEq ι] {t : A} {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime R P]
local notation "φ" => algebraMap R K

/-- At an interior prime the coefficient is regular. -/
theorem regularAt_pivot_interior (hp : P = Ideal.span {t})
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j a, D j (algebraMap A K a) ∈ Set.range (algebraMap A K))
    (e : ι ≃ B ⊕ J) (u : B → R) (y : J → R) (f q : R)
    (hf : IsUnit f) (hy : ∀ r, IsUnit (y r)) :
    RegularAt t (φ q * (pivotMatrix e D (fun b => φ (u b)) fun r => φ (y r)).det / φ f) := by
  apply regularAt_of_local (R := R) hp
  have hu (x : Rˣ) : (φ x)⁻¹ = φ (↑x⁻¹ : R) := (map_units_inv φ x).symm
  have hM (i j : ι) :
      pivotMatrix e D (fun b => φ (u b)) (fun r => φ (y r)) i j ∈ Set.range φ := by
    change Sum.elim _ _ (e i) ∈ _
    rcases e i with b | r
    · exact derivative_local P.primeCompl (D j) (hD j) (u b)
    · obtain ⟨v,hv⟩ := derivative_local P.primeCompl (D j) (hD j) (y r)
      obtain ⟨x,hx⟩ := hy r
      refine ⟨v * ↑x⁻¹,?_⟩
      rw [map_mul, hv, ← hu, hx]
      exact (div_eq_mul_inv _ _).symm
  choose m hm using hM
  have hd : (pivotMatrix e D (fun b => φ (u b)) fun r => φ (y r)).det =
      φ (Matrix.of m).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (hm i j).symm
  obtain ⟨x,rfl⟩ := hf
  exact ⟨q * (Matrix.of m).det * ↑x⁻¹, by rw [map_mul, map_mul, hd, ← hu, div_eq_mul_inv]⟩

variable [IsDomain A] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [IsFractionRing R K]

/-- The coefficient has at most a simple pole when the base equation is a unit or can replace
one of the base coordinates. -/
theorem regularAt_pivot [Fintype B] (ht : Prime t) (hp : P = Ideal.span {t})
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j a, D j (algebraMap A K a) ∈ Set.range (algebraMap A K))
    (e : ι ≃ B ⊕ J) (u : B → R) (y : J → R) (hy : ∀ r, y r ≠ 0) (f q : R) (hf : f ≠ 0)
    (h : IsUnit f ∨ ∃ p : B → R, (∀ j, D j (φ f) = ∑ i, φ (p i) * D j (φ (u i))) ∧
      ∃ b, IsUnit (p b)) :
    RegularAt t (algebraMap A K t *
      (φ q * (pivotMatrix e D (fun b => φ (u b)) fun r => φ (y r)).det / φ f)) := by
  let M := pivotMatrix e D (fun b => φ (u b)) fun r => φ (y r)
  have rows (i : ι) : (∀ j, M i j ∈ Set.range φ) ∨
      ∃ x : R, x ≠ 0 ∧ ∀ j, M i j = D j (φ x) / φ x := by
    obtain ⟨x,rfl⟩ := e.symm.surjective i
    rcases x with b | r
    · refine Or.inl fun j => ?_
      have hj : M (e.symm (.inl b)) j = D j (φ (u b)) := pivotMatrix_base _ _ _ _ _ _
      exact hj ▸ derivative_local P.primeCompl (D j) (hD j) (u b)
    · exact Or.inr ⟨y r,hy r,fun j => pivotMatrix_fibre _ _ _ _ _ _⟩
  rcases h with h | ⟨p,hdf,b,hb⟩
  · obtain ⟨x,rfl⟩ := h
    have h := regularAt_dlog ht hp D hD M rows 1 (q * ↑x⁻¹)
    rw [pow_one, pow_one, map_mul, map_units_inv] at h
    convert h using 2
    rw [div_eq_mul_inv, mul_right_comm]
  · obtain ⟨x,hx⟩ := hb
    let M' := M.updateRow (e.symm (.inl b)) fun j => D j (φ f) / φ f
    have rows' (i : ι) : (∀ j, M' i j ∈ Set.range φ) ∨
        ∃ x : R, x ≠ 0 ∧ ∀ j, M' i j = D j (φ x) / φ x := by
      by_cases hi : i = e.symm (.inl b)
      · subst hi
        exact Or.inr ⟨f,hf,fun j => by simp only [M', Matrix.updateRow_self]⟩
      · simpa only [M', Matrix.updateRow_ne hi] using rows i
    have h := regularAt_dlog ht hp D hD M' rows' 1 (q * ↑x⁻¹)
    have hn : φ (p b) ≠ 0 := by
      rw [← hx]
      exact (x.isUnit.map φ).ne_zero
    have hd : M'.det = φ (p b) / φ f * M.det :=
      det_pivot_row e D _ _ (φ f) (fun i => φ (p i)) hdf b
    rw [pow_one, pow_one, map_mul, map_units_inv, hx, hd] at h
    convert h using 2
    change φ q * M.det / φ f = _
    field_simp

end Local

section Chain
open MvPolynomial

/-- The chain rule for a derivation along an evaluation of polynomials. -/
theorem derivation_polynomial {k K σ : Type*} [CommRing k] [CommRing K] [Algebra k K] [Fintype σ]
    (D : Derivation k K K) (θ : MvPolynomial σ k →ₐ[k] K) (p : MvPolynomial σ k) :
    D (θ p) = ∑ i, θ (pderiv i p) * D (θ (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← algebraMap_eq, θ.commutes, D.map_algebraMap]
    simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, map_add, add_mul,
      Finset.sum_add_distrib, pderiv_X, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne' hj]
    · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

variable {κ ℓ : ℕ} {J : Type} {R K : Type*} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K]
    [Algebra R K] [IsScalarTower ℂ R K]
local notation "φ" => algebraMap R K

/-- The base equation involves only base coordinates, also after a map to a local ring. -/
theorem derivation_boundaryBase (D : Derivation ℂ K K) (a : Fin (κ + 1))
    (F : MvPolynomial (Fin (κ + 1)) ℂ) (ψ : TargetRing a J →ₐ[ℂ] R) :
    D (φ (ψ (boundaryBase a F J))) =
      ∑ i : {i : Fin (κ + 1) // i ≠ a},
        φ (ψ (pderiv (.inl i) (boundaryBase a F J))) * D (φ (ψ (X (.inl i)))) := by
  let θ : MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ →ₐ[ℂ] K :=
    ((IsScalarTower.toAlgHom ℂ R K).comp ψ).comp (rename Sum.inl)
  have h := derivation_polynomial D θ (dehomogPoly a F)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [boundaryBase, pderiv_rename Sum.inl_injective]
  simp only [θ, AlgHom.comp_apply, rename_X]
  rfl

end Chain

section Target
open MvPolynomial
variable {κ ℓ : ℕ} {J : Type} {A R K ι : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Field K] [Algebra A K] [Algebra R K] [IsScalarTower A R K]
    [Algebra ℂ R] [Algebra ℂ K]
    [Fintype ι] [DecidableEq ι] {t : A} {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime R P]
    (a : Fin (κ + 1)) (F : MvPolynomial (Fin (κ + 1)) ℂ)
local notation "φ" => algebraMap R K

/-- The pole estimate for a target chart of the smooth hypersurface. The index `e` can be the
common numbering of the target variables. -/
theorem regularAt_target_pivot [IsDomain A] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsFractionRing R K] [IsScalarTower ℂ R K]
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ)
    (ht : Prime t) (hp : P = Ideal.span {t}) (D : ι → Derivation ℂ K K)
    (hD : ∀ j x, D j (algebraMap A K x) ∈ Set.range (algebraMap A K))
    (e : ι ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J) (ψ : TargetRing a J →ₐ[ℂ] R)
    (hb : ψ (boundaryBase a F J) ≠ 0) (hy : ∀ r : J, ψ (X (.inr r)) ≠ 0) (q : R) :
    RegularAt t (algebraMap A K t * (φ q *
      (pivotMatrix e D (fun i => φ (ψ (X (.inl i)))) fun r => φ (ψ (X (.inr r)))).det /
        φ (ψ (boundaryBase a F J)))) := by
  have h : IsUnit (ψ (boundaryBase a F J)) ∨
      ∃ p : {i : Fin (κ + 1) // i ≠ a} → R,
        (∀ j, D j (φ (ψ (boundaryBase a F J))) = ∑ i, φ (p i) * D j (φ (ψ (X (.inl i))))) ∧
        ∃ b, IsUnit (p b) := by
    have hd (j : ι) := derivation_boundaryBase (R := R) (D j) a F ψ
    rcases target_pivot a F hS hF hℓ ψ with h | ⟨b,hb⟩
    · exact Or.inl h
    · refine Or.inr ⟨fun i => ψ (pderiv (.inl i) (boundaryBase a F J)), ?_, ?_⟩
      · exact hd
      · exact ⟨b,hb⟩
  generalize ψ (boundaryBase a F J) = f at h hb ⊢
  exact regularAt_pivot ht hp D hD e (fun i => ψ (X (.inl i))) (fun r => ψ (X (.inr r)))
    hy f q hb h

/-- If the whole boundary equation of the target is a unit, the coefficient is regular. -/
theorem regularAt_target_interior [Fintype J] (hp : P = Ideal.span {t})
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j x, D j (algebraMap A K x) ∈ Set.range (algebraMap A K))
    (e : ι ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J) (ψ : TargetRing a J →ₐ[ℂ] R)
    (h : IsUnit (ψ (boundaryBase a F J * ∏ r : J, X (.inr r)))) (q : R) :
    RegularAt t (φ q *
      (pivotMatrix e D (fun i => φ (ψ (X (.inl i)))) fun r => φ (ψ (X (.inr r)))).det /
        φ (ψ (boundaryBase a F J))) := by
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_iff] at h
  exact regularAt_pivot_interior hp D hD e (fun i => ψ (X (.inl i))) (fun r => ψ (X (.inr r)))
    _ q h.1 fun r => h.2 r (Finset.mem_univ r)

omit [CommRing A] [Algebra A R] [Algebra A K] [IsScalarTower A R K] in
/-- The Jacobian of all target variables over the full boundary equation. -/
theorem target_coeff_eq [Fintype J] (D : ι → Derivation ℂ K K)
    (e : ι ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J) (ψ : TargetRing a J →ₐ[ℂ] R)
    (hy : ∀ r : J, φ (ψ (X (.inr r))) ≠ 0) (q : K) :
    q / φ (ψ (boundaryBase a F J * ∏ r : J, X (.inr r))) *
        (Matrix.of fun i j => D j (φ (ψ (X (e i))))).det =
      q * (pivotMatrix e D (fun i => φ (ψ (X (.inl i)))) fun r => φ (ψ (X (.inr r)))).det /
        φ (ψ (boundaryBase a F J)) := by
  rw [← pivot_coeff_eq e D _ _ hy, map_mul, map_mul, map_prod, map_prod]
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  rcases e i with b | r <;> rfl

/-- The pole estimate with the full boundary equation of the target as denominator. -/
theorem regularAt_target_frame [Fintype J] [IsDomain A] [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [IsFractionRing R K] [IsScalarTower ℂ R K]
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ)
    (ht : Prime t) (hp : P = Ideal.span {t}) (D : ι → Derivation ℂ K K)
    (hD : ∀ j x, D j (algebraMap A K x) ∈ Set.range (algebraMap A K))
    (e : ι ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J) (ψ : TargetRing a J →ₐ[ℂ] R)
    (hb : ψ (boundaryBase a F J) ≠ 0) (hy : ∀ r : J, ψ (X (.inr r)) ≠ 0) (q : R) :
    RegularAt t (algebraMap A K t *
      (φ q / φ (ψ (boundaryBase a F J * ∏ r : J, X (.inr r))) *
        (Matrix.of fun i j => D j (φ (ψ (X (e i))))).det)) := by
  rw [target_coeff_eq a F D e ψ fun r =>
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hy r)]
  exact regularAt_target_pivot a F hS hF hℓ ht hp D hD e ψ hb hy q

/-- Regularity at an interior prime with the full boundary equation as denominator. -/
theorem regularAt_target_frame_interior [Fintype J] (hp : P = Ideal.span {t})
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j x, D j (algebraMap A K x) ∈ Set.range (algebraMap A K))
    (e : ι ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J) (ψ : TargetRing a J →ₐ[ℂ] R)
    (h : IsUnit (ψ (boundaryBase a F J * ∏ r : J, X (.inr r)))) (q : R) :
    RegularAt t (φ q / φ (ψ (boundaryBase a F J * ∏ r : J, X (.inr r))) *
      (Matrix.of fun i j => D j (φ (ψ (X (e i))))).det) := by
  have hy (r : J) : φ (ψ (X (.inr r))) ≠ 0 := by
    have h' := h
    rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_iff] at h'
    exact ((h'.2 r (Finset.mem_univ r)).map φ).ne_zero
  rw [target_coeff_eq a F D e ψ hy]
  exact regularAt_target_interior a F hp D hD e ψ h q

end Target
end LaurentCancellation
