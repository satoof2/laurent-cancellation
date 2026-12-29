module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Linear recovery from the second Veronese identity -/
@[expose] public section
noncomputable section
namespace LaurentCancellation.VeroneseLinear
open MvPolynomial

variable {σ k : Type*} {d : ℕ}

/-- If multiplying by each pure power clears a fraction, its denominator is a unit
provided the coordinates have no common prime divisor. -/
theorem clear_scalar {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K] [Algebra A K] [IsFractionRing A K] (c : K) (B : σ → A)
    (hB : ∀ p : A, Prime p → (∀ i, p ∣ B i) → False)
    (h : ∀ i, c * algebraMap A K (B i ^ d) ∈ Set.range (algebraMap A K)) :
    c ∈ Set.range (algebraMap A K) := by
  apply IsFractionRing.isInteger_of_isUnit_den
  by_contra hn
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A c).property)
  have hpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  apply hB p hpr
  intro i
  obtain ⟨z,hz⟩ := h i
  apply hpr.dvd_of_dvd_pow (n := d)
  refine hd.trans ((IsFractionRing.num_den_reduced A c).symm.dvd_of_dvd_mul_right ?_)
  refine ⟨z, IsFractionRing.injective A K ?_⟩
  rw [map_mul, map_mul, hz,
    ← (IsFractionRing.num_mul_den_eq_num_iff_eq (A := A) (x := c) (y := c)).mpr rfl]
  ring


variable [Fintype σ] [DecidableEq σ]

/-- Degree d multi-indices, including the pure powers. -/
abbrev Index (σ : Type*) [Fintype σ] (d : ℕ) := {α : σ → ℕ // ∑ i, α i = d}

def pureIndex (d : ℕ) (i : σ) : Index σ d :=
  ⟨fun j => if j = i then d else 0, by simp⟩

def mixedIndex (hd : 0 < d) (o i : σ) : Index σ d :=
  ⟨fun j => (if j = o then d - 1 else 0) + (if j = i then 1 else 0),
    by rw [Finset.sum_add_distrib]; simp; omega⟩

theorem mixed_injective (hd : 0 < d) (o : σ) : Function.Injective (mixedIndex hd o) := by
  intro i j h
  by_contra hij
  have e := congrFun (congrArg Subtype.val h) i
  simp [mixedIndex, hij] at e

@[simp] theorem mixed_self (hd : 0 < d) (o : σ) :
    mixedIndex hd o o = pureIndex d o := by
  apply Subtype.ext
  funext j
  by_cases h : j = o
  · simp [mixedIndex, pureIndex, h]; omega
  · simp [mixedIndex, pureIndex, h]

section Factor
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

omit [DecidableEq σ] in
private theorem primitive (R : σ → A) (o : σ) (ho : R o ≠ 0) :
    ∃ (g : A) (B : σ → A), (∀ i, R i = g * B i) ∧
      ∀ p : A, Prime p → (∀ i, p ∣ B i) → False := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let g := Finset.univ.gcd R
  have h (i : σ) : ∃ b, R i = g * b := Finset.gcd_dvd (Finset.mem_univ i)
  choose B hB using h
  have hg : g ≠ 0 := left_ne_zero_of_mul (by rw [← hB]; exact ho : g * B o ≠ 0)
  refine ⟨g,B,hB,fun p hp h => ?_⟩
  have hd : g * p ∣ g := Finset.dvd_gcd fun i _ => by
    rw [hB i]; exact mul_dvd_mul_left g (h i)
  obtain ⟨a,ha⟩ := hd
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨a,mul_left_cancel₀ hg (by rw [mul_one, ← mul_assoc]; exact ha)⟩)

/-- Ordinary gcd extraction followed by denominator removal. -/
theorem factor_family (G : Index σ d → A) (R : σ → A) (o : σ) (ho : R o ≠ 0)
    (h : ∀ α, G α * R o ^ (d - 1) = ∏ i, R i ^ α.val i) :
    ∃ (g c : A) (B : σ → A), (∀ i, R i = g * B i) ∧
      ∀ α, G α = c * ∏ i, B i ^ α.val i := by
  obtain ⟨g,B,hB,hprim⟩ := primitive R o ho
  let φ := algebraMap A (FractionRing A)
  let q := φ (g ^ d) / φ (R o ^ (d-1))
  have hn : φ (R o ^ (d-1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr (pow_ne_zero _ ho)
  have he (α : Index σ d) : φ (G α) = q * φ (∏ i, B i ^ α.val i) := by
    unfold q
    rw [div_mul_eq_mul_div, eq_div_iff hn, ← map_mul, h]
    simp_rw [hB, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, α.property, map_mul]
  have hq (i : σ) : q * φ (B i ^ d) ∈ Set.range φ := by
    refine ⟨G (pureIndex d i), ?_⟩
    rw [he, Finset.prod_eq_single i]
    · simp [pureIndex]
    · intro j _ hj; simp [pureIndex, hj]
    · simp
  obtain ⟨c,hc⟩ := clear_scalar q B hprim hq
  refine ⟨g,c,B,hB,fun α => IsFractionRing.injective A (FractionRing A) ?_⟩
  change φ (G α) = φ _
  rw [he, map_mul, show φ c = q from hc]
end Factor

variable [Field k]
local notation "S" => MvPolynomial σ k

omit [Fintype σ] [DecidableEq σ] in
private theorem degree_pow {P : S} (hp : P ≠ 0) (n : ℕ) :
    (P ^ n).totalDegree = n * P.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

omit [Fintype σ] [DecidableEq σ] in
/-- Degree and evaluation at the origin rule out nonlinear terms and translation. -/
theorem linear_of_power (hd : 0 < d) {P : S} {c : k}
    (hn : C c * P ^ d ≠ 0) (hh : (C c * P ^ d).IsHomogeneous d) :
    P.IsHomogeneous 1 := by
  have hc := left_ne_zero_of_mul hn
  have hp : P ≠ 0 := by
    intro e
    exact hn (by rw [e, zero_pow hd.ne', mul_zero])
  have ht := hh.totalDegree hn
  rw [totalDegree_mul_of_isDomain hc (pow_ne_zero _ hp), totalDegree_C, zero_add,
    degree_pow hp] at ht
  have ht1 : P.totalDegree = 1 := Nat.eq_of_mul_eq_mul_left hd (ht.trans (Nat.mul_one d).symm)
  have hz : constantCoeff (C c * P ^ d) = 0 := by
    rw [constantCoeff_eq]
    by_contra h
    have h0 := hh h
    rw [map_zero] at h0
    exact hd.ne h0
  rw [map_mul, constantCoeff_C, map_pow] at hz
  have h0 : P.coeff 0 = 0 := by
    rw [← constantCoeff_eq]
    by_contra h
    exact mul_ne_zero (show c ≠ 0 from fun he => hc (by rw [he,map_zero])) (pow_ne_zero d h) hz
  intro m hm
  have hpos : m.degree ≠ 0 := fun h => hm (by rw [(Finsupp.degree_eq_zero_iff m).mp h,h0])
  have hle : m.degree ≤ P.totalDegree := le_of_not_gt fun h =>
    hm (coeff_eq_zero_of_totalDegree_lt (by rwa [← Finsupp.degree_apply]))
  rw [ht1] at hle
  rw [Finsupp.degree_eq_weight_one] at hpos hle
  exact Nat.le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hpos)

abbrev FormBasis (σ k : Type*) [Fintype σ] [Field k] (d : ℕ) :=
  Module.Basis (Index σ d) k (homogeneousSubmodule σ k d)

omit [DecidableEq σ] in
theorem common_factor_unit [Nontrivial σ] (G : FormBasis σ k d) (P : S)
    (h : ∀ α, P ∣ (G α).val) : IsUnit P := by
  have hall (Q : homogeneousSubmodule σ k d) : P ∣ Q.val := by
    have hm : Q ∈ Submodule.span k (Set.range G) := by rw [G.span_eq]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | zero => exact dvd_zero P
    | add _ _ _ _ hx hy => exact dvd_add hx hy
    | smul c Q _ hQ =>
      change P ∣ c • Q.val
      rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hQ _
  obtain ⟨i,j,hij⟩ := exists_pair_ne σ
  have hr : IsRelPrime (X i : S) (X j) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (mt X_dvd_X.mp hij)
  exact (hr.pow (m := d) (n := d)) (hall ⟨_,isHomogeneous_X_pow i d⟩)
    (hall ⟨_,isHomogeneous_X_pow j d⟩)

/-- The i-th row of the matrix gives the i-th linear form. -/
def rowForm (M : Matrix σ σ k) (i : σ) : S := ∑ j, C (M i j) * X j

omit [DecidableEq σ] in
private theorem rowForm_exists {P : S} (hp : P.IsHomogeneous 1) :
    ∃ v : σ → k, ∑ j, v j • (X j : S) = P := by
  apply (Submodule.mem_span_range_iff_exists_fun k).mp
  rw [← homogeneousSubmodule_one_eq_span_X]
  exact hp

theorem matrix_of_linear_forms (B : σ → S) (hb : ∀ i, (B i).IsHomogeneous 1)
    (hli : LinearIndependent k B) :
    ∃ M : Matrix σ σ k, IsUnit M ∧ ∀ i, rowForm M i = B i := by
  choose v hv using fun i => rowForm_exists (hb i)
  let M := Matrix.of v
  refine ⟨M, Matrix.linearIndependent_row_iff_isUnit.mp ?_, ?_⟩
  · apply LinearIndependent.of_comp (Fintype.linearCombination k (X : σ → S))
    have he : Fintype.linearCombination k (X : σ → S) ∘ M.row = B := by
      funext i
      rw [Function.comp_apply, Fintype.linearCombination_apply]
      exact hv i
    rw [he]
    exact hli
  · intro i
    simpa only [rowForm, M, Matrix.of_apply, smul_eq_C_mul] using hv i

/-- The second identity alone, with the distinguished coordinate o. -/
def SecondIdentity (hd : 0 < d) (o : σ) (G : FormBasis σ k d) : Prop :=
  ∀ α, (G α).val * (G (pureIndex d o)).val ^ (d-1) =
    ∏ i, (G (mixedIndex hd o i)).val ^ α.val i

/-- Recovery for any positive degree, including degree one. -/
theorem recover [Nontrivial σ] (hd : 0 < d) (o : σ) (G : FormBasis σ k d)
    (h : SecondIdentity hd o G) :
    ∃ (M : Matrix σ σ k) (c : k), IsUnit M ∧ c ≠ 0 ∧
      ∀ α, (G α).val = C c * ∏ i, rowForm M i ^ α.val i := by
  let R := fun i => (G (mixedIndex hd o i)).val
  have hn (α) : (G α).val ≠ 0 := fun e => G.ne_zero α (Subtype.ext e)
  have hr : R o ≠ 0 := hn _
  obtain ⟨g,P,B,hB,hG⟩ := factor_family (fun α => (G α).val) R o hr (by
    intro α
    simp only [R,mixed_self]
    exact h α)
  have hp : IsUnit P := common_factor_unit G P fun α => ⟨_, hG α⟩
  obtain ⟨c,hc,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hp
  have hlin (i : σ) : (B i).IsHomogeneous 1 := by
    have hi : (G (pureIndex d i)).val = C c * B i ^ d := by
      rw [hG, Finset.prod_eq_single i]
      · simp [pureIndex]
      · intro j _ hj; simp [pureIndex,hj]
      · simp
    apply linear_of_power (c := c) hd
    · rw [← hi]; exact hn _
    · rw [← hi]; exact (G _).property
  have hli : LinearIndependent k R := by
    exact (G.linearIndependent.comp _ (mixed_injective hd o)).map'
      (homogeneousSubmodule σ k d).subtype (Submodule.ker_subtype _)
  have hbi : LinearIndependent k B := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft k g)
    have he : LinearMap.mulLeft k g ∘ B = R := funext fun i => (hB i).symm
    rw [he]
    exact hli
  obtain ⟨M,hM,hrow⟩ := matrix_of_linear_forms B hlin hbi
  exact ⟨M,c,hM,hc.ne_zero,fun α => by simp only [hrow]; exact hG α⟩


/-- A bundled invertible matrix and scalar for projectivization. -/
theorem recover_units [Nontrivial σ] (hd : 0 < d) (o : σ) (G : FormBasis σ k d)
    (h : SecondIdentity hd o G) :
    ∃ (M : (Matrix σ σ k)ˣ) (c : kˣ),
      ∀ α, (G α).val = C c.val * ∏ i, rowForm M.val i ^ α.val i := by
  obtain ⟨M,c,hM,hc,he⟩ := recover hd o G h
  exact ⟨hM.unit,Units.mk0 c hc,he⟩

/-- In degree one the second identity holds for every basis. -/
theorem secondIdentity_one (o : σ) (G : FormBasis σ k 1) :
    SecondIdentity Nat.one_pos o G := by
  intro α
  have hsum := α.property
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ j, α.val j ≠ 0 by rw [hsum]; decide)
  have hrest : ∑ j ∈ Finset.univ.erase i, α.val j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    omega
  have hz (j : σ) (hji : j ≠ i) : α.val j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest _
      (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
  have hone : α.val i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest] at hsum
    omega
  have he : α = mixedIndex Nat.one_pos o i := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j; simp [mixedIndex,hone]
    · simp [mixedIndex,hj,hz j hj]
  rw [Finset.prod_eq_single i]
  · rw [hone,pow_one,he]; simp
  · intro j _ hj; rw [hz j hj,pow_zero]
  · simp

end LaurentCancellation.VeroneseLinear
