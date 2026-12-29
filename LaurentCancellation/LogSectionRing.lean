module

public import LaurentCancellation.LogFrame
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The ring of sections of all tensor powers

Let `L` be a sheaf of modules on a complex scheme and `R = ⨁ j, Γ(L ^⊗ j, ⊤)`, over all natural
numbers `j`. The product of `R` is the bilinear extension of `powMul`, and its unit is the section
`1` of the structure sheaf in degree zero. These operations use only `L`.

The input is a family of `ℂ`-linear injections `e j` of `Γ(L ^⊗ j, ⊤)` into the forms of degree
`j * d` in a polynomial ring, with `0 < d`, respecting units and products. The sum `Φ` of the maps
`e j` is injective, since distinct summands have distinct degrees. The ring axioms of `R` follow
from those of the polynomial ring, and `Φ` is an injective homomorphism of `ℂ`-algebras. The
additive group and the scalar action are those of the direct sum.

The ring and algebra structures depend on the family `e` through proofs only. They are reducible
definitions, to be introduced by `letI`, and not instances.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open scoped DirectSum

attribute [local instance] sectionsAlgebra sectionsModule

section SectionRing

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {L : X.Modules}

variable (L) in
/-- The direct sum of the global sections of all tensor powers. -/
abbrev SectionSum : Type := ⨁ j : ℕ, Γ(sheafPow L j, ⊤)

namespace SectionSum

variable (L) in
/-- A section of the `j`-th tensor power as an element of the direct sum. -/
abbrev single (j : ℕ) : Γ(sheafPow L j, ⊤) →ₗ[ℂ] SectionSum L :=
  DirectSum.lof ℂ ℕ (fun j => Γ(sheafPow L j, ⊤)) j

/-- The product of sections as a bilinear map over the complex numbers. -/
def powMulLinear (i j : ℕ) :
    Γ(sheafPow L i, ⊤) →ₗ[ℂ] Γ(sheafPow L j, ⊤) →ₗ[ℂ] Γ(sheafPow L (i + j), ⊤) :=
  LinearMap.mk₂ ℂ powMul add_powMul (fun r s t => smul_powMul (algebraMap ℂ Γ(X, ⊤) r) s t)
    powMul_add fun r s t => powMul_smul (algebraMap ℂ Γ(X, ⊤) r) s t

variable (L) in
/-- The bilinear extension of the products of sections to the direct sum. -/
def mulLinear : SectionSum L →ₗ[ℂ] SectionSum L →ₗ[ℂ] SectionSum L :=
  DirectSum.toModule ℂ ℕ _ fun i => LinearMap.flip <| DirectSum.toModule ℂ ℕ _ fun j =>
    LinearMap.flip ((powMulLinear i j).compr₂ (single L (i + j)))

theorem mulLinear_single {i j : ℕ} (s : Γ(sheafPow L i, ⊤)) (t : Γ(sheafPow L j, ⊤)) :
    mulLinear L (single L i s) (single L j t) = single L (i + j) (powMul s t) := by
  rw [mulLinear, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

end SectionSum

open SectionSum

variable {σ : Type*} {d : ℕ}

/-- The input from the comparison with forms: linear injections of the sections of each tensor
power into the forms of degree `j * d`, for a positive `d`, respecting units and products. -/
structure IsSectionEmbedding (d : ℕ)
    (e : ∀ j, Γ(sheafPow L j, ⊤) →ₗ[ℂ] MvPolynomial σ ℂ) : Prop where
  pos : 0 < d
  injective : ∀ j, Function.Injective (e j)
  mem : ∀ j s, e j s ∈ homogeneousSubmodule σ ℂ (j * d)
  one : e 0 (structureSection 1) = 1
  mul : ∀ i j (s : Γ(sheafPow L i, ⊤)) (t : Γ(sheafPow L j, ⊤)),
    e (i + j) (powMul s t) = e i s * e j t

/-- The sum of a family of linear maps from the sections of the tensor powers. -/
def sectionSumMap (e : ∀ j, Γ(sheafPow L j, ⊤) →ₗ[ℂ] MvPolynomial σ ℂ) :
    SectionSum L →ₗ[ℂ] MvPolynomial σ ℂ :=
  DirectSum.toModule ℂ ℕ _ e

theorem sectionSumMap_single (e : ∀ j, Γ(sheafPow L j, ⊤) →ₗ[ℂ] MvPolynomial σ ℂ)
    (j : ℕ) (s : Γ(sheafPow L j, ⊤)) : sectionSumMap e (single L j s) = e j s := by
  rw [sectionSumMap, DirectSum.toModule_lof]

namespace IsSectionEmbedding

variable {e : ∀ j, Γ(sheafPow L j, ⊤) →ₗ[ℂ] MvPolynomial σ ℂ} (he : IsSectionEmbedding d e)
include he

/-- The component of degree `j * d` of the image is the image of the `j`-th summand. -/
theorem homogeneousComponent_map (x : SectionSum L) (j : ℕ) :
    homogeneousComponent (j * d) (sectionSumMap e x) = e j (x j) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply, map_zero]
  | of i s =>
    refine (congrArg _ (sectionSumMap_single e i s)).trans ?_
    rw [homogeneousComponent_of_mem (he.mem i s)]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, DirectSum.of_eq_same]
    · rw [ite_eq_right fun h' => h (Nat.eq_of_mul_eq_mul_right he.pos h'),
        DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add]

theorem map_injective : Function.Injective (sectionSumMap e) := fun x y h =>
  DFinsupp.ext fun j => he.injective j (by
    rw [← he.homogeneousComponent_map, ← he.homogeneousComponent_map, h])

theorem map_mulLinear (x y : SectionSum L) :
    sectionSumMap e (mulLinear L x y) = sectionSumMap e x * sectionSumMap e y := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, zero_mul]
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, add_mul]
  | of i s =>
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, mul_add]
    | of j t =>
      change sectionSumMap e (mulLinear L (single L i s) (single L j t)) =
        sectionSumMap e (single L i s) * sectionSumMap e (single L j t)
      rw [mulLinear_single, sectionSumMap_single, sectionSumMap_single, sectionSumMap_single,
        he.mul]

theorem map_one : sectionSumMap e (single L 0 (structureSection 1)) = 1 :=
  (sectionSumMap_single e 0 _).trans he.one

/-- The commutative ring of sections of all tensor powers, on the additive group of the direct
sum. -/
@[reducible] def commRing : CommRing (SectionSum L) where
  __ := (inferInstance : AddCommGroup (SectionSum L))
  one := single L 0 (structureSection 1)
  mul x y := mulLinear L x y
  left_distrib x y z := map_add (mulLinear L x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulLinear L) x y z
  zero_mul x := LinearMap.map_zero₂ (mulLinear L) x
  mul_zero x := _root_.map_zero (mulLinear L x)
  mul_assoc x y z := he.map_injective (by
    change sectionSumMap e (mulLinear L (mulLinear L x y) z) =
      sectionSumMap e (mulLinear L x (mulLinear L y z))
    simp only [he.map_mulLinear, mul_assoc])
  one_mul x := he.map_injective (by
    change sectionSumMap e (mulLinear L (single L 0 (structureSection 1)) x) = _
    rw [he.map_mulLinear, he.map_one, one_mul])
  mul_one x := he.map_injective (by
    change sectionSumMap e (mulLinear L x (single L 0 (structureSection 1))) = _
    rw [he.map_mulLinear, he.map_one, mul_one])
  mul_comm x y := he.map_injective (by
    change sectionSumMap e (mulLinear L x y) = sectionSumMap e (mulLinear L y x)
    rw [he.map_mulLinear, he.map_mulLinear, mul_comm])

/-- The algebra structure whose scalar action is that of the direct sum. -/
@[reducible] def algebra : letI := he.commRing; Algebra ℂ (SectionSum L) :=
  letI := he.commRing
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mulLinear L) r x y)
    fun r x y => (mulLinear L x).map_smul r y

/-- The additive group of the ring is that of the direct sum. -/
theorem toAddCommGroup_eq : he.commRing.toRing.toAddCommGroup =
    (inferInstance : AddCommGroup (SectionSum L)) := rfl

/-- The module structure underlying the algebra is that of the direct sum. -/
theorem toModule_eq :
    @Algebra.toModule ℂ (SectionSum L) _ he.commRing.toCommSemiring.toSemiring he.algebra =
      (inferInstance : Module ℂ (SectionSum L)) := rfl

theorem smul_eq (r : ℂ) (x : SectionSum L) :
    (@Algebra.toSMul ℂ (SectionSum L) _ he.commRing.toCommSemiring.toSemiring
      he.algebra).smul r x = r • x := rfl

theorem one_eq : (letI := he.commRing; (1 : SectionSum L)) =
    single L 0 (structureSection 1) := rfl

theorem mul_eq (x y : SectionSum L) : (letI := he.commRing; x * y) = mulLinear L x y := rfl

/-- The product of two homogeneous elements is the product of sections. -/
theorem single_mul_single {i j : ℕ} (s : Γ(sheafPow L i, ⊤)) (t : Γ(sheafPow L j, ⊤)) :
    (letI := he.commRing; single L i s * single L j t) = single L (i + j) (powMul s t) :=
  mulLinear_single s t

/-- Complex constants are the constant functions in degree zero. -/
theorem algebraMap_eq (r : ℂ) :
    (letI := he.commRing; letI := he.algebra; algebraMap ℂ (SectionSum L) r) =
      single L 0 (structureSection (algebraMap ℂ Γ(X, ⊤) r)) := by
  refine ((single L 0).map_smul r (structureSection 1)).symm.trans (congrArg _ ?_)
  exact (smul_structureSection _ 1).trans (congrArg structureSection (mul_one _))

/-- The homomorphism from the ring of sections to the polynomial ring. -/
def algHom : letI := he.commRing; letI := he.algebra; SectionSum L →ₐ[ℂ] MvPolynomial σ ℂ :=
  letI := he.commRing
  letI := he.algebra
  AlgHom.ofLinearMap (sectionSumMap e) he.map_one he.map_mulLinear

theorem algHom_apply (x : SectionSum L) :
    (letI := he.commRing; letI := he.algebra; he.algHom x) = sectionSumMap e x := rfl

theorem algHom_single (j : ℕ) (s : Γ(sheafPow L j, ⊤)) :
    (letI := he.commRing; letI := he.algebra; he.algHom (single L j s)) = e j s :=
  sectionSumMap_single e j s

theorem algHom_injective :
    letI := he.commRing; letI := he.algebra; Function.Injective he.algHom :=
  he.map_injective

/-- The image of the sections of one tensor power lies in the image algebra. -/
theorem range_le (j : ℕ) : letI := he.commRing; letI := he.algebra
    LinearMap.range (e j) ≤ Subalgebra.toSubmodule he.algHom.range := by
  rintro _ ⟨s, rfl⟩
  exact ⟨single L j s, he.algHom_single j s⟩

/-- The image of the sections of `L ^⊗ 1` lies in the image algebra. -/
theorem range_one_le : letI := he.commRing; letI := he.algebra
    LinearMap.range (e 1) ≤ Subalgebra.toSubmodule he.algHom.range :=
  he.range_le 1

/-- If every form of degree `d` comes from a section of `L ^⊗ 1`, all of them lie in the image
algebra. -/
theorem mem_range_of_mem (h : homogeneousSubmodule σ ℂ d ≤ LinearMap.range (e 1))
    {p : MvPolynomial σ ℂ} (hp : p ∈ homogeneousSubmodule σ ℂ d) :
    letI := he.commRing; letI := he.algebra; p ∈ he.algHom.range :=
  he.range_one_le (h hp)

end IsSectionEmbedding

/-- The input in terms of the exact images of the maps `e j`. -/
theorem IsSectionEmbedding.of_range {e : ∀ j, Γ(sheafPow L j, ⊤) →ₗ[ℂ] MvPolynomial σ ℂ}
    (hd : 0 < d) (hinj : ∀ j, Function.Injective (e j))
    (hrange : ∀ j, LinearMap.range (e j) = homogeneousSubmodule σ ℂ (j * d))
    (hone : e 0 (structureSection 1) = 1)
    (hmul : ∀ i j (s : Γ(sheafPow L i, ⊤)) (t : Γ(sheafPow L j, ⊤)),
      e (i + j) (powMul s t) = e i s * e j t) : IsSectionEmbedding d e :=
  ⟨hd, hinj, fun j s => hrange j ▸ LinearMap.mem_range_self (e j) s, hone, hmul⟩

end SectionRing

section LogCanonical

variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  {hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ} {d : ℕ}

open SectionSum

attribute [local instance] compactOver

/-- The logarithmic canonical case: the sections of all powers of `ω(E)` on the compact product
form a `ℂ`-algebra with an injection into the polynomial ring extending the given maps, with the
product of sections as product. -/
theorem exists_logSectionRing
    {e : ∀ j, Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤) →ₗ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ}
    (he : IsSectionEmbedding d e) :
    ∃ (_ : CommRing (SectionSum (logCanonicalSheaf c hF)))
      (_ : Algebra ℂ (SectionSum (logCanonicalSheaf c hF)))
      (Φ : SectionSum (logCanonicalSheaf c hF) →ₐ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ),
      Function.Injective Φ ∧ (∀ x, Φ x = sectionSumMap e x) ∧
      (∀ j s, Φ (single _ j s) = e j s) ∧
      1 = single (logCanonicalSheaf c hF) 0 (structureSection 1) ∧
      ∀ i j s t, single (logCanonicalSheaf c hF) i s * single _ j t =
        single _ (i + j) (powMul s t) :=
  ⟨he.commRing, he.algebra, he.algHom, he.algHom_injective, he.algHom_apply, he.algHom_single,
    he.one_eq, fun _ _ => he.single_mul_single⟩

end LogCanonical

end LaurentCancellation
