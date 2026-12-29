module

public import LaurentCancellation.LogInvariance
public import LaurentCancellation.ProjectiveAction

/-! # From coordinates of the generic point to an equality of morphisms

Let `f` be an isomorphism over `Spec ℂ` between the total spaces of two finite products of
punctured line bundles on `D₊(F)`. If the coordinates of the generic point after `f` are, up to a
common nonzero factor, the linear forms given by the rows of `g` in the coordinates before `f`,
then the two projections to `ℙ^κ_ℂ` satisfy `π₂ ∘ f = g ∘ π₁`.

The image under `g` of the generic point is lifted to some standard chart, and compared there with
the generic point after `f` by the coordinate functions and the constants. The equality extends to
the total space because the generic point is dominant and `ℙ^κ_ℂ` is separated over `Spec ℂ`. That
`g` preserves `D₊(F)` is neither assumed nor proved.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ}
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

/-! ### Points of the standard charts -/

section Chart

@[reassoc]
theorem atlasBase_wholeBaseIso (a : Fin (κ + 1)) :
    atlasBase a ≫ (wholeBaseIso κ).hom = (V a).ι := by
  rw [wholeBaseIso_hom, Scheme.homOfLE_ι]

/-- Constants at a point over `Spec ℂ` with values in a complex algebra. -/
theorem constHom_of_complex {K : CommRingCat.{0}} [Algebra ℂ K] {a : Fin (κ + 1)}
    (p : Spec K ⟶ (V a).toScheme)
    (hp : p ≫ (V a).ι ≫ projToSpecComplex κ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) (r : ℂ) :
    constHom p r = (Scheme.ΓSpecIso K).inv.hom (algebraMap ℂ K r) := by
  change p.appTop.hom (standardConst a r) = _
  rw [standardConst_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hp,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The moved column consists of the values of the linear forms of the rows. -/
theorem movedCol_of_values {K : CommRingCat.{0}} [Algebra ℂ K] {a : Fin (κ + 1)}
    (g : GL (Fin (κ + 1)) ℂ) (p : Spec K ⟶ (V a).toScheme) (u : Fin (κ + 1) → K)
    (hc : ∀ r, constHom p r = (Scheme.ΓSpecIso K).inv.hom (algebraMap ℂ K r))
    (hu : ∀ i, pointCol (wholeHom κ) p i = (Scheme.ΓSpecIso K).inv.hom (u i))
    (i : Fin (κ + 1)) :
    movedCol g (wholeHom κ) p i =
      (Scheme.ΓSpecIso K).inv.hom (aeval u (VeroneseLinear.rowForm g.val i)) := by
  simp only [movedCol, Matrix.mulVec, dotProduct, Matrix.map_apply, VeroneseLinear.rowForm,
    map_sum, map_mul, aeval_C, aeval_X, hc, hu]

/-- A point of projective space with values in a local ring lies in a standard chart. -/
theorem exists_standardChart_lift {K : CommRingCat.{0}} [IsLocalRing K]
    (p : Spec K ⟶ projSpace κ) :
    ∃ (b : Fin (κ + 1)) (q : Spec K ⟶ (V b).toScheme), q ≫ (V b).ι = p := by
  have h : p (IsLocalRing.closedPoint K) ∈ ⨆ b, V b := by
    rw [frameOpen_iSup, wholeBase]
    trivial
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨b, exists_local_factor p (V b).ι (by rw [(V b).range_ι]; exact hb)⟩

end Chart

/-! ### The generic point of the source -/

section Source
variable {J : Type} [Fintype J] (c : J → ℤ) {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
variable [IsIntegral (bundleProduct hF c).left]

theorem logInteriorChart_refl (a : Fin (κ + 1)) (ε : J → Bool) (p : LogChartRing a J) :
    logInteriorChart (Iso.refl (bundleProduct hF c).left) (Category.id_comp _) a ε p =
      logChartEmbedding c a ε p := by
  have h := logInteriorEquiv_unique (Iso.refl (bundleProduct hF c).left) (Category.id_comp _)
    (RingHom.id (LogField κ c)) (by
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.refl_hom, Category.comp_id])
  exact (RingHom.congr_fun h (logChartEmbedding c a ε p)).symm

/-- The generic point is dominant. -/
instance interiorPoint_isDominant : IsDominant (interiorPoint c hF) := by
  refine ⟨?_⟩
  have h : genericPoint (bundleProduct hF c).left ∈ Set.range (interiorPoint c hF) :=
    ⟨IsLocalRing.closedPoint (LogField κ c), interiorPoint_apply hF c _⟩
  exact (dense_iff_closure_eq.mpr (genericPoint_closure _)).mono (Set.singleton_subset_iff.mpr h)

end Source

/-! ### The square -/

section Square
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable {hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- The projection of `f` at the generic point, in the standard chart `b`, with its coordinates. -/
theorem exists_logChart_point (b : Fin (κ + 1)) (δ : J₂ → Bool) :
    ∃ p : Spec (LogField κ c₁) ⟶ (V b).toScheme,
      p ≫ (V b).ι =
        interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι ∧
      ∀ i, pointCol (wholeHom κ) p i = (Scheme.ΓSpecIso (LogField κ c₁)).inv.hom
        (logInteriorChart f hf b δ (logBaseVar b J₂ i)) := by
  obtain ⟨p, hp⟩ := exists_logInteriorChart_point f hf b
  refine ⟨p, ?_, logInteriorChart_coord f hf b δ p hp⟩
  have h := congrArg (· ≫ (wholeBaseIso κ).hom) hp
  simpa only [Category.assoc, atlasBase_wholeBaseIso, baseToWhole_comp_wholeBaseIso] using h

omit [IsIntegral (bundleProduct hF c₂).left] in
include hf in
/-- The structure morphism at the generic point after `f`. -/
theorem interiorPoint_projection_complex :
    interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι ≫
        projToSpecComplex κ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (LogField κ c₁))) := by
  rw [← bundleToSpecComplex_eq, hf, interiorPoint_complex]

/-- Proportionality of the coordinates in a chart `a` of the source and a chart `o` of the target
gives the square at the generic point. -/
theorem logSquare_generic (a o : Fin (κ + 1)) (ε : J₁ → Bool) (δ : J₂ → Bool)
    (g : GL (Fin (κ + 1)) ℂ)
    (hg : ∀ i, aeval (fun j => logChartEmbedding c₁ a ε (logBaseVar a J₁ j))
        (VeroneseLinear.rowForm g.val i) =
      aeval (fun j => logChartEmbedding c₁ a ε (logBaseVar a J₁ j))
        (VeroneseLinear.rowForm g.val o) * logInteriorChart f hf o δ (logBaseVar o J₂ i)) :
    interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι =
      interiorPoint c₁ hF ≫ (bundleProduct hF c₁).hom ≫ (frameBase F).ι ≫ projHom g := by
  set u : Fin (κ + 1) → LogField κ c₁ := fun j => logChartEmbedding c₁ a ε (logBaseVar a J₁ j)
  obtain ⟨ψ, hψ, hu⟩ := exists_logChart_point (Iso.refl (bundleProduct hF c₁).left)
    (Category.id_comp _) a ε
  rw [Iso.refl_hom, Category.id_comp] at hψ
  have hu' (i : Fin (κ + 1)) : pointCol (wholeHom κ) ψ i =
      (Scheme.ΓSpecIso (LogField κ c₁)).inv.hom (u i) := by
    rw [hu, logInteriorChart_refl]
  have hc := constHom_of_complex ψ (by
    rw [reassoc_of% hψ, ← bundleToSpecComplex_eq, interiorPoint_complex])
  obtain ⟨b, ψ', hψ'⟩ := exists_standardChart_lift (K := LogField κ c₁)
    ((ψ ≫ (V a).ι) ≫ projHom g)
  have m : Moved g ψ ψ' := hψ'.symm
  obtain ⟨p, hp, hv⟩ := exists_logChart_point f hf b δ
  have hc' := constHom_of_complex p (by
    rw [reassoc_of% hp, interiorPoint_projection_complex f hf])
  have hb (i : Fin (κ + 1)) : aeval u (VeroneseLinear.rowForm g.val i) =
      aeval u (VeroneseLinear.rowForm g.val b) *
        logInteriorChart f hf b δ (logBaseVar b J₂ i) := by
    rw [hg i, hg b, logInteriorChart_ratio f hf o b δ δ i, mul_assoc]
  have hw := movedCol_of_values g ψ u hc hu'
  have key : ψ' = p := by
    apply standardChart_hom_ext
    · intro r
      change constHom ψ' r = constHom p r
      rw [m.constHom_eq (wholeHom κ) (wholeHom κ), hc, hc']
    · intro i
      change pointCol (wholeHom κ) ψ' i = pointCol (wholeHom κ) p i
      apply (m.isUnit_movedCol (wholeHom κ) (wholeHom κ)).mul_left_cancel
      rw [← m.movedCol_apply (wholeHom κ) (wholeHom κ) i, hv, hw, hw, ← map_mul, ← hb]
  rw [← hp, ← key, hψ', hψ]
  simp only [Category.assoc]

/-- The square on the total space, from coordinates in arbitrary charts. -/
theorem logSquare_of_charts (a o : Fin (κ + 1)) (ε : J₁ → Bool) (δ : J₂ → Bool)
    (g : GL (Fin (κ + 1)) ℂ)
    (hg : ∀ i, aeval (fun j => logChartEmbedding c₁ a ε (logBaseVar a J₁ j))
        (VeroneseLinear.rowForm g.val i) =
      aeval (fun j => logChartEmbedding c₁ a ε (logBaseVar a J₁ j))
        (VeroneseLinear.rowForm g.val o) * logInteriorChart f hf o δ (logBaseVar o J₂ i)) :
    f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι =
      (bundleProduct hF c₁).hom ≫ (frameBase F).ι ≫ projHom g := by
  refine ext_of_isDominant_of_isSeparated (projToSpecComplex κ) ?_ (interiorPoint c₁ hF)
    (logSquare_generic f hf a o ε δ g hg)
  simp only [Category.assoc, projHom_toSpecComplex]
  rw [← bundleToSpecComplex_eq, ← bundleToSpecComplex_eq, hf]

/-- If the coordinates of the generic point after `f` are proportional to the linear forms of the
rows of `g`, then `f` lies over the action of `g` on projective space. -/
theorem logSquare_of_rows (g : GL (Fin (κ + 1)) ℂ)
    (hg : aeval (fun j => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ j))
        (VeroneseLinear.rowForm g.val 0) ≠ 0 ∧
      ∀ i, aeval (fun j => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ j))
          (VeroneseLinear.rowForm g.val i) =
        aeval (fun j => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ j))
          (VeroneseLinear.rowForm g.val 0) *
            logInteriorChart f hf 0 (fun _ => false) (logBaseVar 0 J₂ i)) :
    f.hom ≫ (bundleProduct hF c₂).hom ≫ (frameBase F).ι =
      (bundleProduct hF c₁).hom ≫ (frameBase F).ι ≫ projHom g :=
  logSquare_of_charts f hf 0 0 _ _ g hg.2

end Square
end LaurentCancellation
