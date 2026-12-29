module

public import LaurentCancellation.BundleProducts
public import LaurentCancellation.ProjectiveAction

/-! # Restriction of a projective square to the open base

The projection of a fibre product of punctured line bundles on `D₊(F)` is surjective, because it has
a section over every member of the standard cover. This includes the empty product.

Let `f` be an isomorphism between the total spaces of two such products, and suppose that the
projections to projective space intertwine `f` with the action of an invertible matrix `g`. Then
`g` preserves `D₊(F)`, and the square commutes with the restriction of `g` to `D₊(F)`. Surjectivity
of the first projection gives `g D₊(F) ⊆ D₊(F)`; surjectivity of the second one and the inverse of
`f` give the other inclusion. It is not assumed that `f` is a morphism over `Spec ℂ`, since this
follows from the square.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

/-- A bundle which is locally a power of the torus has a surjective projection. -/
theorem Trivialization.surjective {U : Scheme.{u}} {𝒰 : Scheme.OpenCover.{v} U} {P : Over U}
    {I : Type} [Fintype I] (e : Trivialization 𝒰 P I) : Function.Surjective P.hom := by
  intro y
  obtain ⟨a, z, rfl⟩ := 𝒰.exists_eq y
  refine ⟨localPoint (e a) (𝟙 _) 1 z, ?_⟩
  rw [← Scheme.Hom.comp_apply, localPoint_hom, Category.id_comp]

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-- The projection of a product of punctured line bundles to `D₊(F)` is surjective. The index type
may be empty. -/
theorem bundleProduct_surjective {J : Type} [Fintype J] (c : J → ℤ) :
    Function.Surjective (bundleProduct hF c).hom :=
  Trivialization.surjective (bundleChart hF c)

section Square
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)

/-- A matrix which is compatible with an isomorphism of the total spaces preserves `D₊(F)`. -/
theorem preimage_frameBase_of_square (g : GL (Fin (κ + 1)) ℂ)
    (h : f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι =
      (bundleProduct hF c₁).hom ≫ (frameBase F).ι ≫ projHom g) :
    projHom g ⁻¹ᵁ frameBase F = frameBase F := by
  have h' : f.inv ≫ (bundleProduct hF c₁).hom ≫ (frameBase F).ι =
      (bundleProduct hF c₂).hom ≫ (frameBase F).ι ≫ projHom g⁻¹ := by
    have hg : projHom g ≫ projHom g⁻¹ = 𝟙 _ := (projAut g).hom_inv_id
    rw [Iso.inv_comp_eq, ← Category.assoc (bundleProduct hF c₂).hom, ← Category.assoc f.hom, h,
      Category.assoc, Category.assoc, hg, Category.comp_id]
  refine projHom_preimage_eq_of_le (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨v, hv⟩ := bundleProduct_surjective hF c₁ ⟨y, hy⟩
    have k := congrArg (fun m => m v) h
    simp only [Scheme.Hom.comp_apply] at k
    rw [hv] at k
    change projHom g y ∈ frameBase F
    exact k ▸ ((bundleProduct hF c₂).hom (f.hom v)).2
  · obtain ⟨v, hv⟩ := bundleProduct_surjective hF c₂ ⟨y, hy⟩
    have k := congrArg (fun m => m v) h'
    simp only [Scheme.Hom.comp_apply] at k
    rw [hv] at k
    change projHom g⁻¹ y ∈ frameBase F
    exact k ▸ ((bundleProduct hF c₁).hom (f.inv v)).2

/-- A square with the projections to projective space and the action of a matrix restricts to a
square over `D₊(F)`. -/
theorem logRestrict_of_square : ∀ g : GL (Fin (κ + 1)) ℂ,
    f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι =
      (bundleProduct hF c₁).hom ≫ (frameBase F).ι ≫ projHom g →
    ∃ hU : projHom g ⁻¹ᵁ frameBase F = frameBase F,
      f.hom ≫ (bundleProduct hF c₂).hom =
        (bundleProduct hF c₁).hom ≫ (projRestrict g hU).hom := by
  intro g h
  refine ⟨preimage_frameBase_of_square hF f g h, ?_⟩
  rw [← cancel_mono (frameBase F).ι, Category.assoc, Category.assoc, projRestrict_hom_ι]
  exact h

end Square
end LaurentCancellation
