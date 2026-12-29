module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A Jacobian degree bound for polynomial maps preserving a hypersurface

Let `F` be a prime form of degree `ℓ` in `n < ℓ` variables over a field, whose gradient vanishes
only at the origin over every extension field. If a polynomial map `Y` satisfies
`F(Y) = c F ^ q` with `c ≠ 0` and `q > 0`, has nonzero Jacobian determinant, and does not have all
its components divisible by `F`, then `Y` has degree one and `q = 1`.

The nonvanishing of the Jacobian and the indivisibility are hypotheses here. Without the latter
`Y = F • X` is a counterexample. No assumption on the characteristic is needed: it enters only
through the nonvanishing of the Jacobian. No statement about line bundles is used.
-/

@[expose] public section

universe u v

namespace LaurentCancellation

open MvPolynomial Matrix

section CommRing

variable {σ : Type v} {k : Type u} [CommRing k]

/-- The Jacobian matrix of a polynomial map, with rows indexed by its components. -/
noncomputable def jacobianMatrix (Y : σ → MvPolynomial σ k) : Matrix σ σ (MvPolynomial σ k) :=
  Matrix.of fun i j ↦ pderiv j (Y i)

@[simp]
theorem jacobianMatrix_apply (Y : σ → MvPolynomial σ k) (i j : σ) :
    jacobianMatrix Y i j = pderiv j (Y i) := rfl

/-- The gradient of `F` evaluated at a polynomial map. -/
noncomputable def gradientAt (F : MvPolynomial σ k) (Y : σ → MvPolynomial σ k) :
    σ → MvPolynomial σ k :=
  fun i ↦ aeval Y (pderiv i F)

/-- The largest total degree of a component of a polynomial map. -/
noncomputable def mapDegree [Fintype σ] (Y : σ → MvPolynomial σ k) : ℕ :=
  Finset.univ.sup fun i ↦ (Y i).totalDegree

theorem totalDegree_le_mapDegree [Fintype σ] (Y : σ → MvPolynomial σ k) (i : σ) :
    (Y i).totalDegree ≤ mapDegree Y :=
  Finset.le_sup (f := fun i ↦ (Y i).totalDegree) (Finset.mem_univ i)

/-! ### The chain rule and the adjugate identity -/

/-- The chain rule for substitution of polynomials. -/
theorem pderiv_aeval [Fintype σ] (F : MvPolynomial σ k) (Y : σ → MvPolynomial σ k) (j : σ) :
    pderiv j (aeval Y F) = ∑ i, aeval Y (pderiv i F) * pderiv j (Y i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
      simp

theorem gradientAt_vecMul_jacobianMatrix [Fintype σ] (F : MvPolynomial σ k)
    (Y : σ → MvPolynomial σ k) :
    gradientAt F Y ᵥ* jacobianMatrix Y = fun j ↦ pderiv j (aeval Y F) := by
  ext1 j
  rw [pderiv_aeval]
  rfl

/-- If `F(Y) = c F ^ q`, the gradient of `F` at `Y` times the Jacobian determinant is divisible by
`F ^ (q - 1)`, with explicit cofactor. -/
theorem gradientAt_mul_det [Fintype σ] [DecidableEq σ] {F : MvPolynomial σ k}
    {Y : σ → MvPolynomial σ k} {c : k} {q : ℕ} (h : aeval Y F = C c * F ^ q) (j : σ) :
    gradientAt F Y j * (jacobianMatrix Y).det =
      F ^ (q - 1) * (C (c * q) * ∑ i, pderiv i F * (jacobianMatrix Y).adjugate i j) := by
  have key : gradientAt F Y ᵥ* (jacobianMatrix Y * (jacobianMatrix Y).adjugate) =
      (fun j ↦ pderiv j (aeval Y F)) ᵥ* (jacobianMatrix Y).adjugate := by
    rw [← Matrix.vecMul_vecMul, gradientAt_vecMul_jacobianMatrix]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one, h] at key
  have := congrFun key j
  rw [Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm, this]
  simp only [Matrix.vecMul, dotProduct, pderiv_C_mul, pderiv_pow, Finset.mul_sum, C_mul,
    map_natCast]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Degrees -/

theorem totalDegree_pderiv_le (p : MvPolynomial σ k) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have h : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h' := le_totalDegree (mem_support_iff.mpr h)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at h'
  omega

/-- A determinant has degree at most the sum of degree bounds for its rows. -/
theorem totalDegree_det_le [Fintype σ] [DecidableEq σ] {A : Matrix σ σ (MvPolynomial σ k)}
    {b : σ → ℕ} (h : ∀ i j, (A i j).totalDegree ≤ b i) : A.det.totalDegree ≤ ∑ i, b i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun s _ ↦ ?_
  have h₁ : (∏ i, Aᵀ (s i) i).totalDegree ≤ ∑ i, b i :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ h i (s i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rwa [hs, one_smul]
  · rwa [hs, Units.neg_smul, one_smul, totalDegree_neg]

theorem totalDegree_adjugate_jacobianMatrix_le [Fintype σ] [DecidableEq σ]
    (Y : σ → MvPolynomial σ k) (i j : σ) :
    ((jacobianMatrix Y).adjugate i j).totalDegree ≤
      (Fintype.card σ - 1) * (mapDegree Y - 1) := by
  rw [Matrix.adjugate_apply]
  refine (totalDegree_det_le (b := fun a ↦ if a = j then 0 else mapDegree Y - 1)
    fun a a' ↦ ?_).trans ?_
  · by_cases ha : a = j
    · subst ha
      rw [Matrix.updateRow_self, ite_eq_left rfl]
      by_cases hi : a' = i
      · subst hi; simp
      · simp [hi]
    · rw [Matrix.updateRow_ne ha, ite_eq_right ha, jacobianMatrix_apply]
      exact (totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (totalDegree_le_mapDegree Y a) 1)
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ite_eq_left rfl, add_zero,
      Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, smul_eq_mul]

/-! ### Top homogeneous components -/

/-- Products of components in the largest possible degrees are components of the product. -/
theorem homogeneousComponent_mul_of_totalDegree_le {p q : MvPolynomial σ k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  classical
  have hz : ∀ {r : MvPolynomial σ k} {e : ℕ} {m : σ →₀ ℕ}, r.totalDegree ≤ e →
      e < m.degree → r.coeff m = 0 := fun hr hm ↦
    coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hr hm)
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x.1.degree + x.2.degree = a + b := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    rcases lt_trichotomy x.1.degree a with h | h | h
    · rw [hz hq (by omega), ite_eq_right h.ne, mul_zero, zero_mul]
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [hz hp h, ite_eq_right h.ne', zero_mul, zero_mul]
  · refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    have hx' : x.1.degree + x.2.degree = d.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h : x.1.degree = a
    · rw [ite_eq_right (show ¬ x.2.degree = b by omega), mul_zero]
    · rw [ite_eq_right h, zero_mul]

theorem homogeneousComponent_pow_of_totalDegree_le {p : MvPolynomial σ k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) :
    homogeneousComponent (m * a) (p ^ m) = homogeneousComponent a p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, homogeneousComponent_mul_of_totalDegree_le
      ((totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)) hp, ih]

theorem homogeneousComponent_prod_of_totalDegree_le {ι : Type*} (s : Finset ι)
    {p : ι → MvPolynomial σ k} {a : ι → ℕ} (hp : ∀ i, (p i).totalDegree ≤ a i) :
    homogeneousComponent (∑ i ∈ s, a i) (∏ i ∈ s, p i) =
      ∏ i ∈ s, homogeneousComponent (a i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      homogeneousComponent_mul_of_totalDegree_le (hp i)
        ((totalDegree_finsetProd s p).trans (Finset.sum_le_sum fun i _ ↦ hp i)), ih]

/-- Substitution into a form of degree `m` has degree at most `m` times the degree of the map. -/
theorem totalDegree_aeval_le [Fintype σ] {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m)
    (Y : σ → MvPolynomial σ k) : (aeval Y P).totalDegree ≤ m * mapDegree Y := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  have hd' : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum]
    exact not_not.mp (mt hP.coeff_eq_zero (mem_support_iff.mp hd))
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, ← hd', Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_le_mapDegree Y i)))

/-- The part of degree `m * mapDegree Y` of `P(Y)`, for a form `P` of degree `m`, is `P` evaluated
at the parts of degree `mapDegree Y` of the components of `Y`. -/
theorem homogeneousComponent_aeval [Fintype σ] {P : MvPolynomial σ k} {m : ℕ}
    (hP : P.IsHomogeneous m) (Y : σ → MvPolynomial σ k) :
    homogeneousComponent (m * mapDegree Y) (aeval Y P) =
      aeval (fun i ↦ homogeneousComponent (mapDegree Y) (Y i)) P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum]
    exact not_not.mp (mt hP.coeff_eq_zero (mem_support_iff.mp hd))
  rw [algebraMap_eq, homogeneousComponent_C_mul, ← hd', Finset.sum_mul,
    homogeneousComponent_prod_of_totalDegree_le (a := fun i ↦ d i * mapDegree Y) _ fun i ↦
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_le_mapDegree Y i))]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦
    homogeneousComponent_pow_of_totalDegree_le (totalDegree_le_mapDegree Y i) _

/-- A map which is not zero has a nonzero part in its top degree. -/
theorem exists_homogeneousComponent_mapDegree_ne_zero [Fintype σ] {Y : σ → MvPolynomial σ k}
    (hY : Y ≠ 0) : ∃ i, homogeneousComponent (mapDegree Y) (Y i) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hY
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
    fun i ↦ (Y i).totalDegree
  change mapDegree Y = _ at hi
  by_cases h0 : mapDegree Y = 0
  · refine ⟨i₀, ?_⟩
    have := totalDegree_le_mapDegree Y i₀
    rw [h0, homogeneousComponent_eq_self
      ((totalDegree_zero_iff_isHomogeneous _).mp (by omega))]
    exact hi₀
  · have hne : Y i ≠ 0 := fun h ↦ h0 (by rw [hi, h, totalDegree_zero])
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_eq_sup (Y i).support
      (support_nonempty.mpr hne) fun s ↦ s.sum fun _ e ↦ e
    refine ⟨i, fun h ↦ mem_support_iff.mp hd ?_⟩
    have h' : (homogeneousComponent (mapDegree Y) (Y i)).coeff d = 0 := by rw [h]; rfl
    rwa [coeff_homogeneousComponent, ite_eq_left] at h'
    rw [hi]
    exact hd'.symm

end CommRing

/-! ### The gradient condition over fields and domains -/

section Field

variable {σ : Type v} {k : Type u} [Field k]

/-- The common zeros of the partial derivatives of `F` over any extension field consist at most of
the origin. The universe is the one of `MvPolynomial σ k` and its residue fields. -/
def GradientZeroOnlyAtOrigin (F : MvPolynomial σ k) : Prop :=
  ∀ (K : Type (max u v)) [Field K] [Algebra k K] (x : σ → K),
    (∀ i, aeval x (pderiv i F) = 0) → x = 0

/-- The gradient condition passes to points with values in a domain. -/
theorem GradientZeroOnlyAtOrigin.exists_ne_zero {F : MvPolynomial σ k}
    (hF : GradientZeroOnlyAtOrigin F) {A : Type (max u v)} [CommRing A] [IsDomain A] [Algebra k A]
    {x : σ → A} (hx : x ≠ 0) : ∃ i, aeval x (pderiv i F) ≠ 0 := by
  by_contra! h
  refine hx (funext fun i ↦ IsFractionRing.injective A (FractionRing A) ?_)
  have := congrFun (hF (FractionRing A) (fun i ↦ algebraMap A (FractionRing A) (x i))
    fun i ↦ by
      have := comp_aeval_apply (f := x) (IsScalarTower.toAlgHom k A (FractionRing A)) (pderiv i F)
      rw [h, map_zero] at this
      exact this.symm) i
  simpa using this

/-- If `F` is prime and does not divide every component of `Y`, it does not divide every component
of its gradient at `Y`. -/
theorem exists_not_dvd_gradientAt {F : MvPolynomial σ k} {Y : σ → MvPolynomial σ k}
    (hF : Prime F) (hgrad : GradientZeroOnlyAtOrigin F) (hY : ¬ ∀ i, F ∣ Y i) :
    ∃ i, ¬ F ∣ gradientAt F Y i := by
  have : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF
  have hx : (fun i ↦ Ideal.Quotient.mkₐ k (Ideal.span {F}) (Y i)) ≠ 0 := fun h ↦ hY fun i ↦
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h i))
  obtain ⟨i, hi⟩ := hgrad.exists_ne_zero hx
  refine ⟨i, fun h ↦ hi ?_⟩
  have h' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  rw [← h']
  exact (comp_aeval_apply (f := Y) (Ideal.Quotient.mkₐ k (Ideal.span {F})) _).symm

/-- If `F` has degree `ℓ`, some component of its gradient at `Y ≠ 0` has the expected degree. -/
theorem exists_le_totalDegree_gradientAt [Fintype σ] {F : MvPolynomial σ k} {ℓ : ℕ}
    {Y : σ → MvPolynomial σ k} (hℓ : F.IsHomogeneous ℓ) (hgrad : GradientZeroOnlyAtOrigin F)
    (hY : Y ≠ 0) :
    ∃ j, gradientAt F Y j ≠ 0 ∧ (ℓ - 1) * mapDegree Y ≤ (gradientAt F Y j).totalDegree := by
  obtain ⟨i, hi⟩ := exists_homogeneousComponent_mapDegree_ne_zero hY
  obtain ⟨j, hj⟩ := hgrad.exists_ne_zero
    (x := fun i ↦ homogeneousComponent (mapDegree Y) (Y i)) fun h ↦ hi (congrFun h i)
  rw [← homogeneousComponent_aeval hℓ.pderiv] at hj
  exact ⟨j, fun h ↦ hj (by rw [show aeval Y (pderiv j F) = 0 from h, map_zero]),
    not_lt.mp (mt (homogeneousComponent_eq_zero _ _) hj)⟩

/-! ### The degree bound -/

variable [Fintype σ] [DecidableEq σ] {F : MvPolynomial σ k} {Y : σ → MvPolynomial σ k} {c : k}
  {ℓ q : ℕ}

/-- The Jacobian determinant is divisible by `F ^ (q - 1)`. -/
theorem pow_dvd_det_jacobianMatrix (hF : Prime F) (hgrad : GradientZeroOnlyAtOrigin F)
    (hY : ¬ ∀ i, F ∣ Y i) (h : aeval Y F = C c * F ^ q) :
    F ^ (q - 1) ∣ (jacobianMatrix Y).det := by
  obtain ⟨i, hi⟩ := exists_not_dvd_gradientAt hF hgrad hY
  exact hF.pow_dvd_of_dvd_mul_left _ hi ⟨_, gradientAt_mul_det h i⟩

/-- The degree inequality obtained by comparing both sides of the adjugate identity. Written
without subtraction of the two sides, it says `(ℓ - n) (D - 1) ≤ 0`. -/
theorem degree_inequality (hF : Prime F) (hℓ : F.IsHomogeneous ℓ)
    (hgrad : GradientZeroOnlyAtOrigin F) (hY : ¬ ∀ i, F ∣ Y i) (h : aeval Y F = C c * F ^ q)
    (hJ : (jacobianMatrix Y).det ≠ 0) :
    (ℓ - 1) * mapDegree Y ≤ (ℓ - 1) + (Fintype.card σ - 1) * (mapDegree Y - 1) := by
  have hY0 : Y ≠ 0 := fun h0 ↦ hY fun i ↦ by rw [h0]; exact dvd_zero F
  obtain ⟨j, hj, hdeg⟩ := exists_le_totalDegree_gradientAt hℓ hgrad hY0
  obtain ⟨J', hJ'⟩ := pow_dvd_det_jacobianMatrix hF hgrad hY h
  have hpow : F ^ (q - 1) ≠ 0 := pow_ne_zero _ hF.ne_zero
  have key := gradientAt_mul_det h j
  rw [hJ', mul_left_comm] at key
  have key' := mul_left_cancel₀ hpow key
  have hJ0 : J' ≠ 0 := fun h0 ↦ hJ (by rw [hJ', h0, mul_zero])
  have hle : (C (c * q) * ∑ i, pderiv i F * (jacobianMatrix Y).adjugate i j).totalDegree ≤
      (ℓ - 1) + (Fintype.card σ - 1) * (mapDegree Y - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans
      (add_le_add hℓ.pderiv.totalDegree_le (totalDegree_adjugate_jacobianMatrix_le Y i j))
  rw [← key', totalDegree_mul_of_isDomain hj hJ0] at hle
  omega

/-- Let `F` be a prime form of degree `ℓ` greater than the number of variables, whose gradient
vanishes only at the origin over every extension field. If `F(Y) = c F ^ q` with `c ≠ 0`, `q > 0`,
the Jacobian of `Y` is nonzero and `F` does not divide all components of `Y`, then `Y` has degree
one and `q = 1`. -/
theorem mapDegree_eq_one_and_exponent_eq_one (hF : Prime F) (hℓ : F.IsHomogeneous ℓ)
    (hn : Fintype.card σ < ℓ) (hgrad : GradientZeroOnlyAtOrigin F) (hY : ¬ ∀ i, F ∣ Y i)
    (hc : c ≠ 0) (hq : 0 < q) (h : aeval Y F = C c * F ^ q)
    (hJ : (jacobianMatrix Y).det ≠ 0) : mapDegree Y = 1 ∧ q = 1 := by
  have hineq := degree_inequality hF hℓ hgrad hY h hJ
  have hdeg : ℓ * q ≤ ℓ * mapDegree Y := by
    have := totalDegree_aeval_le hℓ Y
    rwa [h, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) (pow_ne_zero _ hF.ne_zero),
      totalDegree_C, zero_add, (hℓ.pow q).totalDegree (pow_ne_zero _ hF.ne_zero)] at this
  have hqD : q ≤ mapDegree Y := Nat.le_of_mul_le_mul_left hdeg (by omega)
  obtain ⟨i, -⟩ := not_forall.mp hY
  have hcard : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨d, hd⟩ : ∃ d, mapDegree Y = d + 1 := ⟨mapDegree Y - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel, Nat.mul_add, mul_one, add_comm] at hineq
  have hd0 : d = 0 := by
    by_contra hd0
    have := Nat.mul_lt_mul_of_pos_right (show Fintype.card σ - 1 < ℓ - 1 by omega)
      (Nat.pos_of_ne_zero hd0)
    omega
  omega

end Field

end LaurentCancellation
