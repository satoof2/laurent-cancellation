module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# An ideal class of order five

The ring `D = ℤ[α]`, `α ^ 2 = α - 12`, is the ring of integers of `K = ℚ(√-47)`. The ideal
`I = (2, α)` satisfies `I ^ 5 = (4 + α)`, its conjugate `J = (2, 1 - α)` satisfies `I * J = (2)`,
and no element of `D` has norm `2`. So the class of `I` has order five and conjugation inverts it.
-/

@[expose] public section

namespace LaurentCancellation

open QuadraticAlgebra
open scoped nonZeroDivisors

/-- The order `ℤ[α]` with `α ^ 2 = α - 12`. -/
abbrev QuadOrder : Type := QuadraticAlgebra ℤ (-12) 1

/-- The field `ℚ(√-47)`, with the basis `1, α` of `QuadOrder`. -/
abbrev QuadField : Type := QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

theorem quadDiscr_int : discr (-12 : ℤ) 1 = -47 := by norm_num [discr_def]

theorem quadDiscr_rat : discr ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ) = -47 := by norm_num [discr_def]

instance quadDiscr_int_not_isSquare : Fact (¬ IsSquare (discr (-12 : ℤ) 1)) :=
  ⟨fun h ↦ by have := h.nonneg; rw [quadDiscr_int] at this; norm_num at this⟩

instance quadDiscr_rat_not_isSquare :
    Fact (¬ IsSquare (discr ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ))) :=
  ⟨fun h ↦ by have := h.nonneg; rw [quadDiscr_rat] at this; norm_num at this⟩

/-! ### The ring of integers -/

/-- `-47` is a fundamental discriminant. -/
theorem quadDiscr_isFundamental : Int.IsFundamentalDiscr (discr (-12 : ℤ) 1) := by
  rw [quadDiscr_int]
  refine ⟨Or.inr (by norm_num), fun x hx ↦ by omega, fun p hp _ h ↦ ?_⟩
  have h47 : p ^ 2 ∣ 47 := by
    have : ((p ^ 2 : ℕ) : ℤ) ∣ ((47 : ℕ) : ℤ) := by
      push_cast; exact (dvd_neg.mpr h).trans (by simp)
    exact_mod_cast this
  have hsq : Squarefree 47 := (show Nat.Prime 47 by norm_num).prime.squarefree
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p (by rwa [← sq])))

/-- `QuadOrder` is the ring of integers of `QuadField`. -/
instance quadOrder_isIntegralClosure : IsIntegralClosure QuadOrder ℤ QuadField :=
  QuadraticAlgebra.Int.isIntegralClosure_iff.mpr quadDiscr_isFundamental

/-- The generator `α = (1 + √-47) / 2`. -/
def quadAlpha : QuadOrder := ⟨0, 1⟩

theorem quadAlpha_sq : quadAlpha ^ 2 = quadAlpha - 12 := by
  rw [sq]; ext <;> simp [quadAlpha]

theorem star_quadAlpha : star quadAlpha = 1 - quadAlpha := by
  ext <;> simp [quadAlpha]

/-- `2 * α - 1` is a square root of `-47`. -/
theorem quadAlpha_sqrt : (2 * quadAlpha - 1) ^ 2 = -47 := by
  linear_combination 4 * quadAlpha_sq

/-! ### The ideals -/

/-- The ideal `I = (2, α)`. -/
def quadIdeal : Ideal QuadOrder := Ideal.span {2, quadAlpha}

/-- The ideal `J = (2, 1 - α)`. -/
def quadIdealConj : Ideal QuadOrder := Ideal.span {2, 1 - quadAlpha}

/-- The generator `b = 4 + α` of `I ^ 5`. -/
def quadB : QuadOrder := 4 + quadAlpha

theorem quadB_norm : norm quadB = 32 := by
  simp [norm_def, quadB, quadAlpha]

theorem quadB_ne_zero : quadB ≠ 0 := by
  intro h
  simpa [h] using quadB_norm

/-- `J` is the image of `I` under conjugation. -/
theorem quadIdeal_map_star :
    quadIdeal.map (starRingEnd QuadOrder) = quadIdealConj := by
  rw [quadIdeal, quadIdealConj, Ideal.map_span, Set.image_pair, starRingEnd_apply,
    starRingEnd_apply, star_quadAlpha, star_ofNat]

theorem quadIdeal_mul_conj : quadIdeal * quadIdealConj = Ideal.span {2} := by
  rw [quadIdeal, quadIdealConj, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    · exact ⟨2, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨quadAlpha, mul_comm _ _⟩
    · exact ⟨6, by linear_combination -quadAlpha_sq⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : 2 * (1 - quadAlpha) ∈ Ideal.span {2 * 2, 2 * (1 - quadAlpha), quadAlpha * 2,
        quadAlpha * (1 - quadAlpha)} := Ideal.subset_span (by simp)
    have h2 : quadAlpha * 2 ∈ Ideal.span {2 * 2, 2 * (1 - quadAlpha), quadAlpha * 2,
        quadAlpha * (1 - quadAlpha)} := Ideal.subset_span (by simp)
    convert add_mem h1 h2 using 1
    ring

theorem quadIdeal_sq : quadIdeal ^ 2 = Ideal.span {4, quadAlpha} := by
  rw [sq, quadIdeal, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_pair]
    · exact ⟨1, 0, by ring⟩
    · exact ⟨0, 2, by ring⟩
    · exact ⟨0, 2, by ring⟩
    · exact ⟨0, quadAlpha, by ring⟩
  · have h4 : (4 : QuadOrder) ∈ Ideal.span {2 * 2, 2 * quadAlpha, quadAlpha * 2,
        quadAlpha * quadAlpha} := Ideal.subset_span (by left; norm_num)
    have ha : quadAlpha * quadAlpha ∈ Ideal.span {2 * 2, 2 * quadAlpha, quadAlpha * 2,
        quadAlpha * quadAlpha} := Ideal.subset_span (by simp)
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact h4
    · rw [SetLike.mem_coe]
      convert add_mem ha (Ideal.mul_mem_left _ 3 h4) using 1
      linear_combination -quadAlpha_sq

theorem quadIdeal_pow_four : quadIdeal ^ 4 = Ideal.span {16, quadB} := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, quadIdeal_sq, sq, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_pair]
    · exact ⟨1, 0, by ring⟩
    · exact ⟨-1, 4, by rw [quadB]; ring⟩
    · exact ⟨-1, 4, by rw [quadB]; ring⟩
    · exact ⟨-1, 1, by rw [quadB]; linear_combination -quadAlpha_sq⟩
  · have h16 : (16 : QuadOrder) ∈ Ideal.span {4 * 4, 4 * quadAlpha, quadAlpha * 4,
        quadAlpha * quadAlpha} := Ideal.subset_span (by left; norm_num)
    have ha : quadAlpha * quadAlpha ∈ Ideal.span {4 * 4, 4 * quadAlpha, quadAlpha * 4,
        quadAlpha * quadAlpha} := Ideal.subset_span (by simp)
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact h16
    · rw [SetLike.mem_coe]
      convert add_mem ha h16 using 1
      rw [quadB]
      linear_combination -quadAlpha_sq

/-- `I ^ 5 = (4 + α)`. -/
theorem quadIdeal_pow_five : quadIdeal ^ 5 = Ideal.span {quadB} := by
  rw [pow_succ, quadIdeal_pow_four, quadIdeal, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    · exact ⟨5 - quadAlpha, by rw [quadB]; linear_combination quadAlpha_sq⟩
    · exact ⟨6 + 2 * quadAlpha, by rw [quadB]; linear_combination -2 * quadAlpha_sq⟩
    · exact ⟨2, rfl⟩
    · exact ⟨quadAlpha, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h (x : QuadOrder) (hx : x ∈ ({16 * 2, 16 * quadAlpha, quadB * 2, quadB * quadAlpha} :
        Set QuadOrder)) := Ideal.subset_span (α := QuadOrder) hx
    convert sub_mem (sub_mem (Ideal.mul_mem_left _ 3 (h (quadB * 2) (by simp)))
      (h (quadB * quadAlpha) (by simp))) (h (16 * 2) (by simp)) using 1
    rw [quadB]
    linear_combination quadAlpha_sq

/-! ### `I` is not principal -/

/-- The norm form `x ^ 2 + x * y + 12 * y ^ 2` does not take the values `2` and `-2`. -/
theorem quadNorm_sq_ne_four (z : QuadOrder) : norm z ^ 2 ≠ 4 := by
  intro h
  have h4 : 4 * norm z = (2 * z.re + z.im) ^ 2 + 47 * z.im ^ 2 := by rw [norm_def]; ring
  have h2 : norm z = 2 := by
    have : (norm z - 2) * (norm z + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · omega
    · nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have him : z.im = 0 := by
    by_contra hne
    have : 1 ≤ z.im ^ 2 := by have := sq_pos_of_ne_zero hne; omega
    nlinarith [sq_nonneg (2 * z.re + z.im)]
  have hre : z.re ^ 2 = 2 := by rw [h2, him] at h4; linarith
  have : z.re < 2 := by nlinarith
  have : -2 < z.re := by nlinarith
  interval_cases z.re <;> omega

theorem quadIdeal_not_isPrincipal : ¬ quadIdeal.IsPrincipal := by
  rintro ⟨z, hz⟩
  rw [Ideal.submodule_span_eq] at hz
  have hmul : Ideal.span {z * star z} = Ideal.span {(2 : QuadOrder)} := by
    rw [← quadIdeal_mul_conj, ← quadIdeal_map_star, hz, Ideal.map_span, Set.image_singleton,
      starRingEnd_apply, Ideal.span_singleton_mul_span_singleton]
  have h2 : norm (2 : QuadOrder) = 4 := by exact_mod_cast norm_natCast (R := ℤ) 2
  have hN : norm (z * star z) = norm z ^ 2 := by rw [map_mul, norm_star, sq]
  apply quadNorm_sq_ne_four z
  apply Int.dvd_antisymm (sq_nonneg _) (by norm_num)
  · rw [← hN, ← h2]
    exact map_dvd norm (Ideal.span_singleton_le_span_singleton.mp hmul.ge)
  · rw [← hN, ← h2]
    exact map_dvd norm (Ideal.span_singleton_le_span_singleton.mp hmul.le)

/-! ### The class -/

theorem quadIdeal_mul_conj_half :
    (quadIdeal : FractionalIdeal QuadOrder⁰ QuadField) *
      (quadIdealConj * FractionalIdeal.spanSingleton QuadOrder⁰ (2 : QuadField)⁻¹) = 1 := by
  rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, quadIdeal_mul_conj,
    FractionalIdeal.coeIdeal_span_singleton, ← map_mul,
    map_ofNat, mul_inv_cancel₀ two_ne_zero, map_one]

/-- `I` as an invertible fractional ideal, with inverse `J / 2`. -/
noncomputable def quadUnit : (FractionalIdeal QuadOrder⁰ QuadField)ˣ :=
  Units.mkOfMulEqOne _ _ quadIdeal_mul_conj_half

/-- `J` as an invertible fractional ideal, with inverse `I / 2`. -/
noncomputable def quadUnitConj : (FractionalIdeal QuadOrder⁰ QuadField)ˣ :=
  Units.mkOfMulEqOne quadIdealConj
    (quadIdeal * FractionalIdeal.spanSingleton QuadOrder⁰ (2 : QuadField)⁻¹)
    (by rw [mul_left_comm]; exact quadIdeal_mul_conj_half)

@[simp]
theorem coe_quadUnit : (quadUnit : FractionalIdeal QuadOrder⁰ QuadField) = quadIdeal := rfl

@[simp]
theorem coe_quadUnitConj :
    (quadUnitConj : FractionalIdeal QuadOrder⁰ QuadField) = quadIdealConj := rfl

/-- `U ^ 5 = (b)` as fractional ideals. -/
theorem quadUnit_pow_five :
    ((quadUnit ^ 5 : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField) =
      FractionalIdeal.spanSingleton QuadOrder⁰ (algebraMap QuadOrder QuadField quadB) := by
  rw [Units.val_pow_eq_pow_val, coe_quadUnit, ← FractionalIdeal.coeIdeal_pow, quadIdeal_pow_five,
    FractionalIdeal.coeIdeal_span_singleton]

theorem quadB_algebraMap_ne_zero : algebraMap QuadOrder QuadField quadB ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero quadB_ne_zero)

/-- `U ^ 5` is the principal unit of `b`, an equality of units usable with integer powers. -/
theorem quadUnit_pow_five_eq :
    quadUnit ^ 5 = toPrincipalIdeal QuadOrder QuadField (Units.mk0 _ quadB_algebraMap_ne_zero) :=
  (toPrincipalIdeal_eq_iff.mpr quadUnit_pow_five.symm).symm

theorem quadUnit_mul_conj :
    quadUnit * quadUnitConj =
      toPrincipalIdeal QuadOrder QuadField (Units.mk0 2 two_ne_zero) := by
  refine (toPrincipalIdeal_eq_iff.mpr ?_).symm
  rw [Units.val_mul, coe_quadUnit, coe_quadUnitConj, ← FractionalIdeal.coeIdeal_mul,
    quadIdeal_mul_conj, FractionalIdeal.coeIdeal_span_singleton, map_ofNat, Units.val_mk0]

theorem quadClass_principal (x : QuadFieldˣ) :
    ClassGroup.mk QuadField (toPrincipalIdeal QuadOrder QuadField x) = 1 := by
  rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
  exact ⟨_, rfl⟩

theorem quadClass_ne_one : ClassGroup.mk QuadField quadUnit ≠ 1 := by
  rw [Ne, ClassGroup.mk_eq_one_iff, coe_quadUnit, FractionalIdeal.coeToSubmodule_coeIdeal,
    IsLocalization.coeSubmodule_isPrincipal QuadField le_rfl]
  exact quadIdeal_not_isPrincipal

/-- The class of the conjugate ideal is the inverse class. -/
theorem quadClass_conj :
    ClassGroup.mk QuadField quadUnitConj = (ClassGroup.mk QuadField quadUnit)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← map_mul, quadUnit_mul_conj, quadClass_principal]

/-- The class of `(2, α)` has order five. -/
theorem orderOf_quadClass : orderOf (ClassGroup.mk QuadField quadUnit) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine orderOf_eq_prime ?_ quadClass_ne_one
  rw [← map_pow, quadUnit_pow_five_eq, quadClass_principal]

end LaurentCancellation
