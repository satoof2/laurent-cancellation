module

public import LaurentCancellation.CylinderExample
public import LaurentCancellation.OrderExample
import Mathlib.Tactic.Ring

/-!
# The isomorphism `A₂[x, x⁻¹] ≃+* A₁[x, x⁻¹]`

Let `U = (2, α)` be the ideal of `ℚ(√-47)` with `U ^ 5 = (b)`, and let `A_e` be the ring of
Laurent polynomials in `t` with coefficient at `t ^ i` in `U ^ (e * i)`. The substitution
`t ↦ t ^ 2 x`, `x ↦ b t ^ 5 x ^ 2` of `K[t, t⁻¹][x, x⁻¹]` restricts to an isomorphism of
`A₂[x, x⁻¹]` onto `A₁[x, x⁻¹]`. The coefficient `1` of `t` need not lie in `U ^ e`, so the
substitution is stated in the ambient ring, and the isomorphism by its values on monomials.
-/

@[expose] public section

namespace LaurentCancellation

open scoped LaurentPolynomial nonZeroDivisors

/-- The automorphism `(i, j) ↦ (2 i + 5 j, i + 2 j)` of `ℤ × ℤ`. -/
def stableExponent : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun p := (2 * p.1 + 5 * p.2, p.1 + 2 * p.2)
  invFun p := (-2 * p.1 + 5 * p.2, p.1 - 2 * p.2)
  left_inv p := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv p := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)

theorem stableExponent_apply (i j : ℤ) : stableExponent (i, j) = (2 * i + 5 * j, i + 2 * j) := rfl

theorem stableExponent_symm_apply (u v : ℤ) :
    stableExponent.symm (u, v) = (-2 * u + 5 * v, u - 2 * v) := rfl

/-- The generator `b` of `U ^ 5` as a unit of the field. -/
noncomputable def quadBUnit : QuadFieldˣ := Units.mk0 (algebraMap QuadOrder QuadField quadB)
  quadB_algebraMap_ne_zero

theorem coe_quadBUnit : (quadBUnit : QuadField) = algebraMap QuadOrder QuadField quadB := rfl

/-- The weight `(i, j) ↦ b ^ j`. -/
noncomputable def stableWeight : Multiplicative (ℤ × ℤ) →* QuadFieldˣ where
  toFun p := quadBUnit ^ p.toAdd.2
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

theorem stableWeight_ofAdd (i j : ℤ) : stableWeight (.ofAdd (i, j)) = quadBUnit ^ j := rfl

/-- `(b ^ j) U ^ (2 i) = U ^ (2 i + 5 j)`. -/
theorem stableWeight_mul_zpow (p : ℤ × ℤ) :
    toPrincipalIdeal QuadOrder QuadField (stableWeight (.ofAdd p)) * quadUnit ^ (2 * p.1) =
      quadUnit ^ (1 * (stableExponent p).1) := by
  obtain ⟨i, j⟩ := p
  rw [stableWeight_ofAdd, stableExponent_apply, map_zpow, quadBUnit, ← quadUnit_pow_five_eq,
    ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-! ### The substitution in the ambient ring -/

/-- The automorphism `t ↦ t ^ 2 x`, `x ↦ b t ^ 5 x ^ 2` of `K[t, t⁻¹][x, x⁻¹]`. -/
noncomputable def stableAmbient : QuadField[T;T⁻¹][T;T⁻¹] ≃+* QuadField[T;T⁻¹][T;T⁻¹] :=
  iteratedWeightEquiv stableExponent stableWeight

/-- The monomial `a t ^ i x ^ j` goes to `b ^ j a t ^ (2 i + 5 j) x ^ (i + 2 j)`. -/
theorem stableAmbient_single (i j : ℤ) (a : QuadField) :
    stableAmbient (.single j (.single i a)) = .single (i + 2 * j)
      (.single (2 * i + 5 * j) (algebraMap QuadOrder QuadField quadB ^ j * a)) := by
  rw [stableAmbient, iteratedWeightEquiv_single, stableWeight_ofAdd, stableExponent_apply,
    Units.val_zpow_eq_zpow_val, coe_quadBUnit]

/-- The monomial `a t ^ u x ^ v` comes from `b ^ (-(u - 2 v)) a t ^ (-2 u + 5 v) x ^ (u - 2 v)`. -/
theorem stableAmbient_symm_single (u v : ℤ) (a : QuadField) :
    stableAmbient.symm (.single v (.single u a)) = .single (u - 2 * v)
      (.single (-2 * u + 5 * v) (algebraMap QuadOrder QuadField quadB ^ (-(u - 2 * v)) * a)) := by
  rw [RingEquiv.symm_apply_eq, stableAmbient_single, ← mul_assoc,
    ← zpow_add₀ quadB_algebraMap_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  congr 2 <;> ring

/-- `t ↦ t ^ 2 x`. -/
theorem stableAmbient_t : stableAmbient (LaurentPolynomial.C (LaurentPolynomial.T 1)) =
    LaurentPolynomial.C (LaurentPolynomial.T 2) * LaurentPolynomial.T 1 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C]
  exact (stableAmbient_single 1 0 1).trans (by simp)

/-- `x ↦ b t ^ 5 x ^ 2`. -/
theorem stableAmbient_x : stableAmbient (LaurentPolynomial.T 1) =
    LaurentPolynomial.C (LaurentPolynomial.C (algebraMap QuadOrder QuadField quadB) *
      LaurentPolynomial.T 5) * LaurentPolynomial.T 2 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  exact (stableAmbient_single 0 1 1).trans (by simp)

/-- The substitution carries the image of `A₂[x, x⁻¹]` onto that of `A₁[x, x⁻¹]`. -/
theorem stableAmbient_mem_range_iff (F : QuadField[T;T⁻¹][T;T⁻¹]) :
    stableAmbient F ∈ (cylinderInclusion quadUnit 1).range ↔
      F ∈ (cylinderInclusion quadUnit 2).range :=
  iteratedWeightEquiv_mem_range_iff stableWeight_mul_zpow F

/-! ### The isomorphism -/

/-- The isomorphism `A₂[x, x⁻¹] ≃+* A₁[x, x⁻¹]`. -/
noncomputable def stableEquiv :
    (coeffSubring quadUnit 2)[T;T⁻¹] ≃+* (coeffSubring quadUnit 1)[T;T⁻¹] :=
  cylinderEquiv stableExponent stableWeight stableWeight_mul_zpow

/-- `stableEquiv` is the restriction of the substitution. -/
theorem cylinderInclusion_stableEquiv (F : (coeffSubring quadUnit 2)[T;T⁻¹]) :
    cylinderInclusion quadUnit 1 (stableEquiv F) =
      stableAmbient (cylinderInclusion quadUnit 2 F) :=
  cylinderInclusion_cylinderEquiv stableWeight_mul_zpow F

theorem cylinderInclusion_stableEquiv_symm (F : (coeffSubring quadUnit 1)[T;T⁻¹]) :
    cylinderInclusion quadUnit 2 (stableEquiv.symm F) =
      stableAmbient.symm (cylinderInclusion quadUnit 1 F) :=
  cylinderInclusion_cylinderEquiv_symm stableWeight_mul_zpow F

/-- Multiplication by `b ^ j` carries `U ^ (2 i)` into `U ^ (2 i + 5 j)`. -/
theorem quadB_zpow_mul_mem {i j : ℤ} {a : QuadField}
    (ha : a ∈ ((quadUnit ^ (2 * i) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField)) :
    algebraMap QuadOrder QuadField quadB ^ j * a ∈
      ((quadUnit ^ (1 * (2 * i + 5 * j)) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
        FractionalIdeal QuadOrder⁰ QuadField) := by
  have := (weight_mul_mem_iff (stableWeight_mul_zpow (i, j)) a).mpr ha
  rwa [stableWeight_ofAdd, Units.val_zpow_eq_zpow_val, coe_quadBUnit] at this

/-- Multiplication by `b ^ (-(u - 2 v))` carries `U ^ u` into `U ^ (2 (-2 u + 5 v))`. -/
theorem quadB_zpow_neg_mul_mem {u v : ℤ} {a : QuadField}
    (ha : a ∈ ((quadUnit ^ (1 * u) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField)) :
    algebraMap QuadOrder QuadField quadB ^ (-(u - 2 * v)) * a ∈
      ((quadUnit ^ (2 * (-2 * u + 5 * v)) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
        FractionalIdeal QuadOrder⁰ QuadField) := by
  have := inverse_weight_mul_mem stableWeight_mul_zpow (p := (u, v)) ha
  rwa [stableExponent_symm_apply, stableWeight_ofAdd, Units.val_zpow_eq_zpow_val, coe_quadBUnit,
    ← zpow_neg] at this

/-- The image of `a t ^ i x ^ j` is `b ^ j a t ^ (2 i + 5 j) x ^ (i + 2 j)`. -/
theorem stableEquiv_single (i j : ℤ) (a : QuadField)
    (ha : a ∈ ((quadUnit ^ (2 * i) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField)) :
    stableEquiv (.single j ⟨.single i a, single_mem_coeffSubring.mpr ha⟩) =
      .single (i + 2 * j) ⟨.single (2 * i + 5 * j) (algebraMap QuadOrder QuadField quadB ^ j * a),
        single_mem_coeffSubring.mpr (quadB_zpow_mul_mem ha)⟩ := by
  apply cylinderInclusion_injective
  rw [cylinderInclusion_stableEquiv, cylinderInclusion_single, cylinderInclusion_single,
    stableAmbient_single]

/-- The preimage of `a t ^ u x ^ v` is `b ^ (-(u - 2 v)) a t ^ (-2 u + 5 v) x ^ (u - 2 v)`. -/
theorem stableEquiv_symm_single (u v : ℤ) (a : QuadField)
    (ha : a ∈ ((quadUnit ^ (1 * u) : (FractionalIdeal QuadOrder⁰ QuadField)ˣ) :
      FractionalIdeal QuadOrder⁰ QuadField)) :
    stableEquiv.symm (.single v ⟨.single u a, single_mem_coeffSubring.mpr ha⟩) =
      .single (u - 2 * v) ⟨.single (-2 * u + 5 * v)
        (algebraMap QuadOrder QuadField quadB ^ (-(u - 2 * v)) * a),
        single_mem_coeffSubring.mpr (quadB_zpow_neg_mul_mem ha)⟩ := by
  apply cylinderInclusion_injective
  rw [cylinderInclusion_stableEquiv_symm, cylinderInclusion_single, cylinderInclusion_single,
    stableAmbient_symm_single]

end LaurentCancellation
