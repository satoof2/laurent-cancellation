module

public import LaurentCancellation.ExtensionExample
public import LaurentCancellation.OrderExample
import Mathlib.Tactic.LinearCombination

/-!
# Two coefficient rings that are not isomorphic

Let `D = ℤ[α]`, `α ^ 2 = α - 12`, with fraction field `K`, and let `U` be the fractional ideal
`(2, α)`, whose class has order five. The rings `⨁ i, U ^ (2 * i) T ^ i` and `⨁ i, U ^ i T ^ i` are
not isomorphic as rings. An isomorphism extends to `K[T;T⁻¹]`, where it is given by an
automorphism `σ` of `K` and `T ↦ c T ^ ε` with `ε = ±1`. The automorphism `σ` is the identity or the
conjugation, which inverts the class of `U`. In degree one `c * σ (U ^ 2) = U ^ ε`, so the square
of the class or its inverse is the class or its inverse, which contradicts order five.
-/

@[expose] public section

namespace LaurentCancellation

open QuadraticAlgebra
open scoped nonZeroDivisors

/-! ### Classes of proportional ideals -/

/-- If `c * W = W'` for some `c ≠ 0`, the classes of `W` and `W'` agree. -/
theorem classGroup_mk_eq_of_mul_mem_iff {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {W W' : (FractionalIdeal D⁰ K)ˣ} {c : K} (hc : c ≠ 0)
    (h : ∀ a : K, c * a ∈ (W' : FractionalIdeal D⁰ K) ↔ a ∈ (W : FractionalIdeal D⁰ K)) :
    ClassGroup.mk K W = ClassGroup.mk K W' := by
  have e : toPrincipalIdeal D K (Units.mk0 c hc) * W = W' := by
    refine Units.ext (FractionalIdeal.ext fun b => ?_)
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0,
      mem_spanSingleton_mul_iff_inv_mul_mem hc, ← h, mul_inv_cancel_left₀ hc]
  have h1 : ClassGroup.mk K (toPrincipalIdeal D K (Units.mk0 c hc)) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal,
      FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨_, rfl⟩
  rw [← e, map_mul, h1, one_mul]

/-! ### Automorphisms of the quadratic field -/

/-- Conjugation of `ℚ(√-47)` restricts to that of `ℤ[α]`. -/
theorem star_algebraMap_quad (x : QuadOrder) :
    star (algebraMap QuadOrder QuadField x) = algebraMap QuadOrder QuadField (star x) := by
  ext <;> simp

/-- A ring endomorphism of `ℚ(√-47)` is the identity or the conjugation. -/
theorem quadField_hom_eq (σ : QuadField →+* QuadField) :
    (∀ z, σ z = z) ∨ ∀ z, σ z = star z := by
  let w : QuadField := ω
  have hα : w = algebraMap QuadOrder QuadField quadAlpha := by ext <;> simp [w, quadAlpha]
  have hw : w * w = w - 12 := by
    rw [hα, ← map_mul, ← sq, quadAlpha_sq, map_sub, map_ofNat]
  have hstar : star w = 1 - w := by
    rw [hα, star_algebraMap_quad, star_quadAlpha, map_sub, map_one]
  have hz (z : QuadField) : z = algebraMap ℚ QuadField z.re + algebraMap ℚ QuadField z.im * w := by
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
    exact (re_smul_add_im_smul z).symm
  have hq (q : ℚ) : star (algebraMap ℚ QuadField q) = algebraMap ℚ QuadField q :=
    RingHom.map_rat_algebraMap (starRingEnd QuadField) q
  have hσ (z : QuadField) :
      σ z = algebraMap ℚ QuadField z.re + algebraMap ℚ QuadField z.im * σ w := by
    conv_lhs => rw [hz z]
    rw [map_add, map_mul, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
  have hroot : σ w * σ w = σ w - 12 := by rw [← map_mul, hw, map_sub, map_ofNat]
  have hprod : (σ w - w) * (σ w - (1 - w)) = 0 := by linear_combination hroot - hw
  rcases mul_eq_zero.mp hprod with h | h
  · exact .inl fun z => by rw [hσ, sub_eq_zero.mp h, ← hz]
  · refine .inr fun z => ?_
    conv_rhs => rw [hz z]
    rw [hσ, sub_eq_zero.mp h, ← hstar, star_add, star_mul', hq, hq]

/-! ### Conjugation of the ideals -/

theorem quadIdealConj_map_star : quadIdealConj.map (starRingEnd QuadOrder) = quadIdeal := by
  rw [← quadIdeal_map_star, Ideal.map_map]
  convert Ideal.map_id quadIdeal
  exact RingHom.ext fun x => star_star x

/-- Conjugation maps the powers of `U` to those of the conjugate ideal. -/
theorem star_mem_quadUnitConj_pow_iff (n : ℕ) (z : QuadField) :
    star z ∈ ((quadUnitConj ^ n : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField) ↔
    z ∈ ((quadUnit ^ n : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField) := by
  have key {I J : Ideal QuadOrder} (h : I.map (starRingEnd QuadOrder) = J) {y : QuadField}
      (hy : y ∈ ((I ^ n : Ideal QuadOrder) : FractionalIdeal QuadOrder⁰ QuadField)) :
      star y ∈ ((J ^ n : Ideal QuadOrder) : FractionalIdeal QuadOrder⁰ QuadField) := by
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨star x, ?_, (star_algebraMap_quad x).symm⟩
    rw [← h, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_quadUnit, coe_quadUnitConj,
    ← FractionalIdeal.coeIdeal_pow, ← FractionalIdeal.coeIdeal_pow]
  exact ⟨fun h => star_star z ▸ key quadIdealConj_map_star h, key quadIdeal_map_star⟩

/-! ### The obstruction -/

/-- The square of the class of `U` and its inverse differ from the class and its inverse. -/
theorem quadClass_zpow_ne {m ε : ℤ} (hm : m = 2 ∨ m = -2) (hε : ε = 1 ∨ ε = -1) :
    ClassGroup.mk QuadField quadUnit ^ m ≠ ClassGroup.mk QuadField quadUnit ^ ε := by
  intro h
  have := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr h
  rw [orderOf_quadClass] at this
  omega

/-- The rings `⨁ i, U ^ (2 * i) T ^ i` and `⨁ i, U ^ i T ^ i` are not isomorphic. -/
theorem isEmpty_coeffSubring_two_equiv_one :
    IsEmpty (coeffSubring quadUnit 2 ≃+* coeffSubring quadUnit 1) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨σ, c, ε, hc, hε, -, H⟩ := exists_coeffSubring_formula φ
  have H₁ (a : QuadField) :
      c * σ a ∈ ((quadUnit ^ ε : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
        FractionalIdeal QuadOrder⁰ QuadField) ↔
      a ∈ ((quadUnit ^ 2 : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
        FractionalIdeal QuadOrder⁰ QuadField) := by
    have := H 1 a
    rwa [zpow_one, mul_one, mul_one, one_mul, zpow_ofNat] at this
  rcases quadField_hom_eq (σ : QuadField →+* QuadField) with h | h
  · have hcl := classGroup_mk_eq_of_mul_mem_iff (W := quadUnit ^ 2) (W' := quadUnit ^ ε) hc
      fun a => by rw [← H₁, show σ a = a from h a]
    rw [map_pow, map_zpow, ← zpow_natCast] at hcl
    exact quadClass_zpow_ne (.inl rfl) hε hcl
  · have hcl := classGroup_mk_eq_of_mul_mem_iff (W := quadUnitConj ^ 2) (W' := quadUnit ^ ε) hc
      fun a => by
        have hs := H₁ (star a)
        rw [show σ (star a) = star (star a) from h _, star_star] at hs
        rw [hs, ← star_mem_quadUnitConj_pow_iff, star_star]
    rw [map_pow, map_zpow, quadClass_conj, ← zpow_natCast, inv_zpow'] at hcl
    exact quadClass_zpow_ne (.inr rfl) hε hcl

end LaurentCancellation
