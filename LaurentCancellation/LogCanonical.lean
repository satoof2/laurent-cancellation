module

public import LaurentCancellation.LogDescent

/-! # Logarithmic Kodaira dimension and descent for products of punctured line bundles

Let `U = D₊(F)` be the complement in `ℙ^κ_ℂ` of a smooth hypersurface of degree `ℓ`, where `2 ≤ κ`
and `κ + 1 < ℓ`, and let `V` be a finite fibre product over `U` of punctured line bundles. Trivial
bundles and the empty product are allowed.

* `V` has a smooth proper compactification with normal crossings boundary whose logarithmic
  canonical ring has transcendence degree `κ + 1`, so its logarithmic Kodaira dimension is `κ`.
* An isomorphism over `Spec ℂ` between two such total spaces lies over an automorphism of `ℙ^κ_ℂ`
  which preserves `U`. The restricted automorphism preserves every `𝒪(c)` on `U`.

The two parts together are `logCanonical_descent`. The logarithmic Kodaira dimension is that of the
constructed compactification; its independence of the compactification is not proved here.

For the empty product, every automorphism of `U` over `Spec ℂ` is the restriction of an
automorphism of `ℙ^κ_ℂ`, and hence preserves `𝒪(1)`.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra compactOver sectionsAlgebra sectionsModule

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

/-- The structure morphism of `D₊(F)`, through either model of projective space. -/
theorem baseToWhole_toSpecComplex (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    baseToWhole F ≫ wholeBaseToSpecComplex κ = (frameBase F).ι ≫ projToSpecComplex κ := by
  rw [wholeBaseToSpecComplex, wholeBaseIso_hom, baseToWhole, Scheme.homOfLE_ι_assoc]

variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F)
variable (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ)

/-- The projection of the empty product is an isomorphism. -/
theorem bundleProduct_isIso_of_isEmpty {J : Type} [Fintype J] [IsEmpty J] (c : J → ℤ) :
    IsIso (bundleProduct hF c).hom := by
  have h : IsTerminal (bundleProduct hF c) :=
    IsTerminal.ofUniqueHom (fun _ => Pi.lift fun j => isEmptyElim j)
      fun _ _ => Pi.hom_ext _ _ fun j => isEmptyElim j
  have e : (h.uniqueUpToIso Over.mkIdTerminal).hom.left = (bundleProduct hF c).hom :=
    (Category.comp_id _).symm.trans (Over.w (h.uniqueUpToIso Over.mkIdTerminal).hom)
  rw [← e]
  exact ((Over.forget _).mapIso (h.uniqueUpToIso Over.mkIdTerminal)).isIso_hom

include hS hκ hℓ

/-- An isomorphism over `Spec ℂ` between the total spaces of two finite products of punctured line
bundles on `U` lies over an automorphism `a` of `ℙ^κ_ℂ` which preserves `U`. The restriction `α` of
`a` to `U` preserves every `𝒪(c)`. -/
theorem exists_projectiveAutomorphism {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (L₁ : J₁ → (frameBase F).toScheme.Modules) (hL₁ : ∀ j, IsLineSheaf (L₁ j))
    (L₂ : J₂ → (frameBase F).toScheme.Modules) (hL₂ : ∀ j, IsLineSheaf (L₂ j))
    (t : (puncturedLineProduct L₁ hL₁).left ≅ (puncturedLineProduct L₂ hL₂).left)
    (ht : t.hom ≫ (puncturedLineProduct L₂ hL₂).hom ≫ (frameBase F).ι ≫ projToSpecComplex κ =
      (puncturedLineProduct L₁ hL₁).hom ≫ (frameBase F).ι ≫ projToSpecComplex κ) :
    ∃ (a : projSpace κ ≅ projSpace κ) (α : (frameBase F).toScheme ≅ (frameBase F).toScheme),
      a.hom ≫ projToSpecComplex κ = projToSpecComplex κ ∧
      a.hom ⁻¹ᵁ frameBase F = frameBase F ∧
      α.hom ≫ (frameBase F).ι = (frameBase F).ι ≫ a.hom ∧
      t.hom ≫ (puncturedLineProduct L₂ hL₂).hom = (puncturedLineProduct L₁ hL₁).hom ≫ α.hom ∧
      ∀ c : ℤ, Nonempty ((Over.pullback α.hom).obj (twistLine hF c) ≅ twistLine hF c) := by
  rw [← baseToWhole_toSpecComplex] at ht
  obtain ⟨g, hU, h⟩ := exists_logDescent hF hS hκ hℓ L₁ hL₁ L₂ hL₂ t ht
  exact ⟨projAut g, projRestrict g hU, projHom_toSpecComplex g, hU, projRestrict_hom_ι g hU, h,
    fun c => ⟨twistPullbackIso g hF hU c⟩⟩

/-- Every automorphism of `U` over `Spec ℂ` is the restriction of an automorphism of `ℙ^κ_ℂ`, and
preserves every `𝒪(c)`. -/
theorem exists_projectiveAutomorphism_of_base
    (α : (frameBase F).toScheme ≅ (frameBase F).toScheme)
    (hα : α.hom ≫ (frameBase F).ι ≫ projToSpecComplex κ =
      (frameBase F).ι ≫ projToSpecComplex κ) :
    ∃ a : projSpace κ ≅ projSpace κ,
      a.hom ≫ projToSpecComplex κ = projToSpecComplex κ ∧
      a.hom ⁻¹ᵁ frameBase F = frameBase F ∧
      α.hom ≫ (frameBase F).ι = (frameBase F).ι ≫ a.hom ∧
      ∀ c : ℤ, Nonempty ((Over.pullback α.hom).obj (twistLine hF c) ≅ twistLine hF c) := by
  let c₀ : Empty → ℤ := fun j => j.elim
  have : IsIso (bundleProduct hF c₀).hom := bundleProduct_isIso_of_isEmpty hF c₀
  let p : (bundleProduct hF c₀).left ≅ (frameBase F).toScheme := asIso (bundleProduct hF c₀).hom
  have hp : (bundleProduct hF c₀).hom = p.hom := rfl
  let f := p ≪≫ α ≪≫ p.symm
  have hfp : f.hom ≫ (bundleProduct hF c₀).hom = p.hom ≫ α.hom := by simp [f, hp]
  obtain ⟨g, hU, h⟩ := exists_bundleDescent hF hS hκ hℓ f (by
    rw [bundleToSpecComplex_eq, ← Category.assoc, hfp, Category.assoc, hα]
    rfl)
  have e : α = projRestrict g hU := Iso.ext ((cancel_epi p.hom).mp (hfp.symm.trans h))
  subst e
  exact ⟨projAut g, projHom_toSpecComplex g, hU, projRestrict_hom_ι g hU,
    fun c => ⟨twistPullbackIso g hF hU c⟩⟩

/-- Let `U` be the complement of a smooth hypersurface of degree at least `κ + 2` in `ℙ^κ_ℂ`, with
`2 ≤ κ`. Every finite product of punctured line bundles on `U` has a smooth proper compactification
with normal crossings boundary and logarithmic Kodaira dimension `κ`. Every isomorphism over
`Spec ℂ` between two such products lies over an automorphism of `ℙ^κ_ℂ` which preserves `U`. -/
theorem logCanonical_descent :
    (∀ (J : Type) [Fintype J] (L : J → (frameBase F).toScheme.Modules)
      (hL : ∀ j, IsLineSheaf (L j)),
      ∃ (c : J → ℤ) (e : puncturedLineProduct L hL ≅ atlasInteriorOver c hF),
        IsProper ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
        Smooth ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
        HasCompactSNCCharts J F (atlasInterior c hF) ∧
        Dense (atlasInterior c hF : Set (compactProduct κ c).left) ∧
        IsOpenImmersion (e.hom.left ≫ (atlasInterior c hF).ι) ∧
        logKodairaDimension c hF hS hℓ = κ) ∧
    ∀ (J₁ J₂ : Type) [Fintype J₁] [Fintype J₂]
      (L₁ : J₁ → (frameBase F).toScheme.Modules) (hL₁ : ∀ j, IsLineSheaf (L₁ j))
      (L₂ : J₂ → (frameBase F).toScheme.Modules) (hL₂ : ∀ j, IsLineSheaf (L₂ j))
      (t : (puncturedLineProduct L₁ hL₁).left ≅ (puncturedLineProduct L₂ hL₂).left),
      t.hom ≫ (puncturedLineProduct L₂ hL₂).hom ≫ (frameBase F).ι ≫ projToSpecComplex κ =
        (puncturedLineProduct L₁ hL₁).hom ≫ (frameBase F).ι ≫ projToSpecComplex κ →
      ∃ (a : projSpace κ ≅ projSpace κ) (α : (frameBase F).toScheme ≅ (frameBase F).toScheme),
        a.hom ≫ projToSpecComplex κ = projToSpecComplex κ ∧
        a.hom ⁻¹ᵁ frameBase F = frameBase F ∧
        α.hom ≫ (frameBase F).ι = (frameBase F).ι ≫ a.hom ∧
        t.hom ≫ (puncturedLineProduct L₂ hL₂).hom =
          (puncturedLineProduct L₁ hL₁).hom ≫ α.hom := by
  refine ⟨fun J _ L hL => ?_, fun J₁ J₂ _ _ L₁ hL₁ L₂ hL₂ t ht => ?_⟩
  · obtain ⟨c, e, ⟨h₁, h₂, h₃, h₄, h₅, _⟩, _, hd⟩ :=
      exists_compactification_logKodairaDimension hF hS hℓ L hL
    exact ⟨c, e, h₁, h₂, h₃, h₄, h₅, hd⟩
  · obtain ⟨a, α, h₁, h₂, h₃, h₄, _⟩ :=
      exists_projectiveAutomorphism hF hS hκ hℓ L₁ hL₁ L₂ hL₂ t ht
    exact ⟨a, α, h₁, h₂, h₃, h₄⟩

end LaurentCancellation
