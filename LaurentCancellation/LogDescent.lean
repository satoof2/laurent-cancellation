module

public import LaurentCancellation.LogRecovery
public import LaurentCancellation.LogProjectiveSquare
public import LaurentCancellation.LogOpenDescent

/-! # Descent of an isomorphism of total spaces to projective space

Let `U = D₊(F)` be the complement in `ℙ^κ_ℂ` of a smooth hypersurface of degree `ℓ`, where `2 ≤ κ`
and `κ + 1 < ℓ`. Every isomorphism over `Spec ℂ` between the total spaces of two finite products of
punctured line bundles on `U` lies over the automorphism of `U` given by an invertible matrix whose
action on `ℙ^κ_ℂ` preserves `U`. The products may have different numbers of factors, trivial
factors, or no factors, and the isomorphism is not assumed to be compatible with the projections.

The matrix is recovered from the first logarithmic system. The resulting equality of rational
coordinates gives a square over `ℙ^κ_ℂ`, which restricts to `U` by surjectivity of the projections.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F)
variable (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ)
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
include hF hS hκ hℓ

/-- Descent for products of the punctured bundles of `𝒪(c j)`. -/
theorem exists_bundleDescent {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
    (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
    (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF) :
    ∃ (g : GL (Fin (κ + 1)) ℂ) (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F),
      f.hom ≫ (bundleProduct hF c₂).hom =
        (bundleProduct hF c₁).hom ≫ (projRestrict g hU).hom := by
  have : IsIntegral (bundleProduct hF c₁).left := bundleProduct_integral_of_smooth hF hS
  have : IsIntegral (bundleProduct hF c₂).left := bundleProduct_integral_of_smooth hF hS
  obtain ⟨g, hg⟩ := exists_logRows hF f hf hS hκ hℓ
  exact ⟨g, logRestrict_of_square hF f g (logSquare_of_rows f hf g hg)⟩

/-- Descent for schemes over `U` with given identifications with the interiors of two compact
products. The identifications may be those used to compute the logarithmic Kodaira dimension. -/
theorem exists_interiorDescent {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ} {V₁ V₂ : Over (frameBase F).toScheme}
    (e₁ : V₁ ≅ atlasInteriorOver c₁ hF) (e₂ : V₂ ≅ atlasInteriorOver c₂ hF)
    (t : V₁.left ≅ V₂.left)
    (ht : t.hom ≫ V₂.hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ =
      V₁.hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ) :
    ∃ (g : GL (Fin (κ + 1)) ℂ) (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F),
      t.hom ≫ V₂.hom = V₁.hom ≫ (projRestrict g hU).hom := by
  obtain ⟨g, hU, h⟩ := exists_bundleDescent hF hS hκ hℓ (interiorConjugate hF e₁ e₂ t)
    (interiorConjugate_complex hF e₁ e₂ t ht)
  exact ⟨g, hU, (interiorConjugate_square_iff hF e₁ e₂ t _).mp h⟩

/-- An isomorphism over `Spec ℂ` between the total spaces of two finite products of arbitrary
punctured line bundles on the complement `U` of a smooth hypersurface of degree at least `κ + 2`
lies over an automorphism of `ℙ^κ_ℂ` which preserves `U`. -/
theorem exists_logDescent (L₁ : J₁ → (frameBase F).toScheme.Modules)
    (hL₁ : ∀ j, IsLineSheaf (L₁ j)) (L₂ : J₂ → (frameBase F).toScheme.Modules)
    (hL₂ : ∀ j, IsLineSheaf (L₂ j))
    (t : (puncturedLineProduct L₁ hL₁).left ≅ (puncturedLineProduct L₂ hL₂).left)
    (ht : t.hom ≫ (puncturedLineProduct L₂ hL₂).hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ =
      (puncturedLineProduct L₁ hL₁).hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ) :
    ∃ (g : GL (Fin (κ + 1)) ℂ) (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F),
      t.hom ≫ (puncturedLineProduct L₂ hL₂).hom =
        (puncturedLineProduct L₁ hL₁).hom ≫ (projRestrict g hU).hom := by
  obtain ⟨_, e₁, _⟩ := exists_compactification_logKodairaDimension hF hS hℓ L₁ hL₁
  obtain ⟨_, e₂, _⟩ := exists_compactification_logKodairaDimension hF hS hℓ L₂ hL₂
  exact exists_interiorDescent hF hS hκ hℓ e₁ e₂ t ht

end LaurentCancellation
