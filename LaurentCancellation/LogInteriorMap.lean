module

public import LaurentCancellation.LogOverlap

/-! # The action of an interior isomorphism on function fields and local rings

Let `f` be an isomorphism over `Spec ℂ` between the total spaces of two finite products of
punctured line bundles on the same `D₊(F)`. The interior inclusions identify the function fields
of the total spaces with the common fields of the compact products, hence `f` gives an isomorphism
`σ : K₂ ≃ₐ[ℂ] K₁` of these fields. No extension of `f` to the compact products is assumed.

A local ring under `K₁` whose spectrum maps to the interior of a chart of the first model is sent
by `f` into one chart of the second model, because the only open subset containing the closed point
is the whole spectrum. The boundary equation of the second model is a unit there. This applies to
the localization of a chart ring at every prime element which does not divide its boundary
equation.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ}
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

/-! ### The generic point of the interior and the complex structure -/

section Point
variable {J : Type} [Fintype J] (c : J → ℤ) {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-- The structure morphism of the total space of a product of punctured bundles. -/
def bundleToSpecComplex : (bundleProduct hF c).left ⟶ Spec (.of ℂ) :=
  (bundleProduct hF c).hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ

/-- The structure morphism in terms of the inclusion of `D₊(F)` in projective space. -/
theorem bundleToSpecComplex_eq :
    bundleToSpecComplex c hF =
      (bundleProduct hF c).hom ≫ (frameBase F).ι ≫ projToSpecComplex κ := by
  rw [bundleToSpecComplex, wholeBaseToSpecComplex, wholeBaseIso_hom, baseToWhole,
    Scheme.homOfLE_ι_assoc]

theorem atlasInteriorMap_complex :
    atlasInteriorMap c hF ≫ (compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ =
      bundleToSpecComplex c hF :=
  atlasInteriorMap_base_assoc c hF _

/-- Complex constants in the common field come from the structure morphism. -/
theorem logField_complex :
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (LogField κ c))) =
      (compactProduct κ c).left.fromSpecStalk (genericPoint (compactProduct κ c).left) ≫
        (compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ := by
  rw [← logChartEmbedding_spec c 0 fun _ => false, Category.assoc, compactSpecChart_complex,
    ← Spec.map_comp]
  rfl

variable [IsIntegral (bundleProduct hF c).left]

/-- The generic point of the total space, with values in the common field. -/
def interiorPoint : Spec (LogField κ c) ⟶ (bundleProduct hF c).left :=
  Spec.map (interiorFieldIso c hF).inv ≫
    (bundleProduct hF c).left.fromSpecStalk (genericPoint (bundleProduct hF c).left)

@[reassoc]
theorem interiorPoint_map :
    interiorPoint c hF ≫ atlasInteriorMap c hF =
      (compactProduct κ c).left.fromSpecStalk (genericPoint (compactProduct κ c).left) := by
  rw [interiorPoint, Category.assoc, ← interiorFieldIso_spec, ← Spec.map_comp_assoc,
    Iso.hom_inv_id, Spec.map_id, Category.id_comp]

instance interiorPoint_mono : Mono (interiorPoint c hF) := by
  have : Mono (interiorPoint c hF ≫ atlasInteriorMap c hF) := by
    rw [interiorPoint_map]
    infer_instance
  exact mono_of_mono _ (atlasInteriorMap c hF)

theorem interiorPoint_complex :
    interiorPoint c hF ≫ bundleToSpecComplex c hF =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (LogField κ c))) := by
  rw [← atlasInteriorMap_complex, interiorPoint_map_assoc, logField_complex]

end Point

/-! ### The isomorphism of the common fields -/

section Equiv
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable {hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)

/-- Pullback of rational functions along `f`, in the common fields. -/
def logInteriorFieldIso : LogField κ c₂ ≅ LogField κ c₁ :=
  interiorFieldIso c₂ hF ≪≫ functionFieldIso f.hom ≪≫ (interiorFieldIso c₁ hF).symm

@[reassoc]
theorem logInteriorFieldIso_spec :
    Spec.map (logInteriorFieldIso f).hom ≫ interiorPoint c₂ hF =
      interiorPoint c₁ hF ≫ f.hom := by
  rw [logInteriorFieldIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Spec.map_comp,
    Spec.map_comp, interiorPoint, interiorPoint, Category.assoc, Category.assoc, Category.assoc,
    ← Spec.map_comp_assoc (interiorFieldIso c₂ hF).inv, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp, functionFieldIso_fromSpecStalk]

variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)
include hf

theorem logInteriorFieldIso_algebraMap (r : ℂ) :
    (logInteriorFieldIso f).hom (algebraMap ℂ (LogField κ c₂) r) =
      algebraMap ℂ (LogField κ c₁) r := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap ℂ (LogField κ c₂)) ≫
      (logInteriorFieldIso f).hom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (LogField κ c₁))) := by
    rw [Spec.map_comp, ← interiorPoint_complex c₂ hF, logInteriorFieldIso_spec_assoc, hf,
      interiorPoint_complex]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

/-- The isomorphism of common fields induced by an isomorphism of the total spaces over `ℂ`. -/
def logInteriorEquiv : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁ :=
  AlgEquiv.ofRingEquiv (f := (logInteriorFieldIso f).commRingCatIsoToRingEquiv)
    (logInteriorFieldIso_algebraMap f hf)

theorem logInteriorEquiv_apply (x : LogField κ c₂) :
    logInteriorEquiv f hf x = (logInteriorFieldIso f).hom x := rfl

/-- The field isomorphism is `f` on generic points. -/
@[reassoc]
theorem logInteriorEquiv_spec :
    Spec.map (CommRingCat.ofHom (logInteriorEquiv f hf : LogField κ c₂ →+* LogField κ c₁)) ≫
        interiorPoint c₂ hF = interiorPoint c₁ hF ≫ f.hom :=
  logInteriorFieldIso_spec f

/-- The same square after the inclusion in the second compact product. -/
theorem logInteriorEquiv_generic :
    Spec.map (CommRingCat.ofHom (logInteriorEquiv f hf : LogField κ c₂ →+* LogField κ c₁)) ≫
        (compactProduct κ c₂).left.fromSpecStalk (genericPoint (compactProduct κ c₂).left) =
      interiorPoint c₁ hF ≫ f.hom ≫ atlasInteriorMap c₂ hF := by
  rw [← interiorPoint_map c₂ hF, logInteriorEquiv_spec_assoc]

/-- The generic square determines the field homomorphism. -/
theorem logInteriorEquiv_unique (φ : LogField κ c₂ →+* LogField κ c₁)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ interiorPoint c₂ hF = interiorPoint c₁ hF ≫ f.hom) :
    φ = logInteriorEquiv f hf := by
  rw [← logInteriorEquiv_spec f hf, cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

omit hf [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left] in
/-- The inverse of an isomorphism over `Spec ℂ` is over `Spec ℂ`. -/
theorem bundleIso_symm_complex
    (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF) :
    f.symm.hom ≫ bundleToSpecComplex c₁ hF = bundleToSpecComplex c₂ hF := by
  rw [← hf, Iso.symm_hom, Iso.inv_hom_id_assoc]

/-- The inverse isomorphism of total spaces gives the inverse field isomorphism. -/
theorem logInteriorEquiv_symm :
    logInteriorEquiv f.symm (bundleIso_symm_complex f hf) = (logInteriorEquiv f hf).symm := by
  have h : ((logInteriorEquiv f hf).symm : LogField κ c₁ →+* LogField κ c₂) =
      logInteriorEquiv f.symm (bundleIso_symm_complex f hf) := by
    apply logInteriorEquiv_unique
    rw [Iso.symm_hom, Iso.eq_comp_inv, Category.assoc, ← logInteriorEquiv_spec f hf,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    have he : ((logInteriorEquiv f hf).symm : LogField κ c₁ →+* LogField κ c₂).comp
        (logInteriorEquiv f hf : LogField κ c₂ →+* LogField κ c₁) = RingHom.id _ :=
      RingHom.ext (logInteriorEquiv f hf).symm_apply_apply
    rw [he, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  exact AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm

/-! ### Chart coordinates of the image -/

/-- The chart coordinates of the generic point of the second model, pulled back along `f`. -/
def logInteriorChart (b : Fin (κ + 1)) (δ : J₂ → Bool) :
    LogChartRing b J₂ →ₐ[ℂ] LogField κ c₁ :=
  (logInteriorEquiv f hf : LogField κ c₂ →ₐ[ℂ] LogField κ c₁).comp (logChartAlgHom c₂ b δ)

theorem logInteriorChart_apply (b : Fin (κ + 1)) (δ : J₂ → Bool) (p : LogChartRing b J₂) :
    logInteriorChart f hf b δ p = logInteriorEquiv f hf (logChartEmbedding c₂ b δ p) := rfl

theorem logInteriorChart_spec (b : Fin (κ + 1)) (δ : J₂ → Bool) :
    Spec.map (CommRingCat.ofHom (logInteriorChart f hf b δ).toRingHom) ≫
        compactSpecChart b c₂ δ =
      interiorPoint c₁ hF ≫ f.hom ≫ atlasInteriorMap c₂ hF := by
  rw [← logInteriorEquiv_generic f hf, ← logChartEmbedding_spec c₂ b δ, ← Spec.map_comp_assoc]
  rfl

theorem logInteriorChart_agree (a b : Fin (κ + 1)) (ε δ : J₂ → Bool) :
    ChartAgree c₂ a ε b δ (logInteriorChart f hf a ε).toRingHom
      (logInteriorChart f hf b δ).toRingHom :=
  (logChartEmbedding_agree c₂ a ε b δ).comp
    (logInteriorEquiv f hf : LogField κ c₂ →+* LogField κ c₁)

/-- The coordinates in two base charts are proportional. -/
theorem logInteriorChart_ratio (a b : Fin (κ + 1)) (ε δ : J₂ → Bool) (i : Fin (κ + 1)) :
    logInteriorChart f hf a ε (logBaseVar a J₂ i) =
      logInteriorChart f hf a ε (logBaseVar a J₂ b) *
        logInteriorChart f hf b δ (logBaseVar b J₂ i) := by
  have h := logInteriorChart_agree f hf a b ε δ
  have hb := h.base i
  rw [h.unit_val] at hb
  exact hb

/-- The base coordinates describe the projection of `f` in the standard chart `b`. -/
theorem logInteriorChart_base (b : Fin (κ + 1)) (δ : J₂ → Bool) :
    Spec.map (CommRingCat.ofHom ((logInteriorChart f hf b δ).toRingHom.comp
        (rename (R := ℂ) (Sum.inl : {i : Fin (κ + 1) // i ≠ b} → _ ⊕ J₂)).toRingHom)) ≫
          (standardChartIso b).inv ≫ atlasBase b =
      interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ baseToWhole F := by
  have h := congrArg (· ≫ (compactProduct κ c₂).hom) (logInteriorChart_spec f hf b δ)
  simp only [Category.assoc, atlasInteriorMap_base] at h
  rw [← h, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← logChartIso_inv_base]
  change _ = _ ≫ ((logChartIso b J₂).inv ≫ compactAtlasChart c₂ b δ) ≫ _
  simp only [Category.assoc, compactAtlasChart_base, Iso.hom_inv_id_assoc]

/-- The functions `x i / x b` at the point `π₂ ∘ f` are the images of the base coordinates. -/
theorem logInteriorChart_coord (b : Fin (κ + 1)) (δ : J₂ → Bool)
    (p : Spec (LogField κ c₁) ⟶ (V b).toScheme)
    (hp : p ≫ atlasBase b =
      interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ baseToWhole F)
    (i : Fin (κ + 1)) :
    p.appTop (standardChartCoord b i) =
      (Scheme.ΓSpecIso (LogField κ c₁)).inv
        (logInteriorChart f hf b δ (logBaseVar b J₂ i)) := by
  let x := Spec.map (CommRingCat.ofHom (logInteriorChart f hf b δ).toRingHom)
  have hx : p = (x ≫ (logChartIso b J₂).inv) ≫
      (AffineSpace J₂ (V b).toScheme ↘ (V b).toScheme) := by
    rw [← cancel_mono (atlasBase b), hp, ← logInteriorChart_base f hf b δ, CommRingCat.ofHom_comp,
      Spec.map_comp, Category.assoc, ← logChartIso_inv_base]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [hx, ← chartPoint_base]
  change x.appTop ((Scheme.ΓSpecIso _).inv _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The point `π₂ ∘ f` lies in every standard chart of projective space. -/
theorem exists_logInteriorChart_point (b : Fin (κ + 1)) :
    ∃ p : Spec (LogField κ c₁) ⟶ (V b).toScheme, p ≫ atlasBase b =
      interiorPoint c₁ hF ≫ f.hom ≫ (bundleProduct hF c₂).hom ≫ baseToWhole F :=
  ⟨_, (Category.assoc _ _ _).trans (logInteriorChart_base f hf b fun _ => false)⟩

end Equiv

/-! ### Lifts to local rings -/

section Lift
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}

/-- The chart `(b, δ)` of the second model has coordinates in `R`, compatibly with `σ`. -/
def LogLift (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁) {R : Type} [CommRing R] [Algebra ℂ R]
    [Algebra R (LogField κ c₁)] (b : Fin (κ + 1)) (δ : J₂ → Bool)
    (ψ : LogChartRing b J₂ →ₐ[ℂ] R) : Prop :=
  ∀ p, algebraMap R (LogField κ c₁) (ψ p) = σ (logChartEmbedding c₂ b δ p)

/-- A morphism from the spectrum of a local ring factors through an open immersion containing the
image of the closed point. -/
theorem exists_local_factor {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
    (g : Spec (.of R) ⟶ Y) (j : X ⟶ Y) [IsOpenImmersion j]
    (h : g (IsLocalRing.closedPoint R) ∈ Set.range j) : ∃ k : Spec (.of R) ⟶ X, k ≫ j = g := by
  have hr : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      j.opensRange.isOpen h
  exact ⟨IsOpenImmersion.lift j g hr, IsOpenImmersion.lift_fac _ _ _⟩

variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable {hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ}

/-- A local point of a chart is interior exactly when the boundary equation is a unit. -/
theorem closedPoint_mem_interior_iff {J : Type} [Fintype J] (c : J → ℤ) (a : Fin (κ + 1))
    (ε : J → Bool) {R : Type} [CommRing R] [IsLocalRing R] (φ : LogChartRing a J →+* R) :
    (Spec.map (CommRingCat.ofHom φ) ≫ compactSpecChart a c ε) (IsLocalRing.closedPoint R) ∈
        atlasInterior c hF ↔ IsUnit (φ (compactEquation a J F)) := by
  have h : (Spec.map (CommRingCat.ofHom φ) ≫ compactSpecChart a c ε)
      (IsLocalRing.closedPoint R) ∈ atlasInterior c hF ↔
      compactEquation a J F ∉ (PrimeSpectrum.comap φ (IsLocalRing.closedPoint R)).asIdeal :=
    iff_of_eq (congrArg (fun W : (Spec (.of (LogChartRing a J))).Opens =>
      PrimeSpectrum.comap φ (IsLocalRing.closedPoint R) ∈ W) (compactSpecChart_interior a c hF ε))
  rw [h]
  change ¬ φ (compactEquation a J F) ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- A local ring over the interior of a chart of the first model lifts to the second model. -/
theorem exists_logLift_of_isUnit (a : Fin (κ + 1)) (ε : J₁ → Bool)
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] [Algebra R (LogField κ c₁)]
    (φ : LogChartRing a J₁ →ₐ[ℂ] R)
    (hφ : ∀ p, algebraMap R (LogField κ c₁) (φ p) = logChartEmbedding c₁ a ε p)
    (hB : IsUnit (φ (compactEquation a J₁ F))) :
    ∃ (b : Fin (κ + 1)) (δ : J₂ → Bool) (ψ : LogChartRing b J₂ →ₐ[ℂ] R),
      LogLift (logInteriorEquiv f hf) b δ ψ ∧ IsUnit (ψ (compactEquation b J₂ F)) := by
  let x := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ compactSpecChart a c₁ ε
  obtain ⟨y, hy⟩ := exists_local_factor x (atlasInteriorMap c₁ hF)
    ((closedPoint_mem_interior_iff (hF := hF) c₁ a ε φ.toRingHom).mpr hB)
  let z := y ≫ f.hom ≫ atlasInteriorMap c₂ hF
  obtain ⟨b, δ, hb⟩ := compactSpecChart_cover c₂ (z (IsLocalRing.closedPoint R))
  obtain ⟨w, hw⟩ := exists_local_factor z (compactSpecChart b c₂ δ) hb
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective w
  have hC (r : ℂ) : ψ.hom (C r) = algebraMap ℂ R r := by
    have h : Spec.map (CommRingCat.ofHom C ≫ ψ) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [Spec.map_comp, ← compactSpecChart_complex b c₂ δ, reassoc_of% hw]
      change (y ≫ f.hom ≫ atlasInteriorMap c₂ hF) ≫ _ = _
      rw [Category.assoc, Category.assoc, atlasInteriorMap_complex, hf,
        ← atlasInteriorMap_complex, reassoc_of% hy]
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, compactSpecChart_complex, ← Spec.map_comp]
      congr 1
      ext r
      exact φ.commutes r
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r
  let g := CommRingCat.ofHom (algebraMap R (LogField κ c₁))
  have hg : Spec.map g ≫ y = interiorPoint c₁ hF := by
    rw [← cancel_mono (atlasInteriorMap c₁ hF), Category.assoc, hy, interiorPoint_map,
      ← logChartEmbedding_spec c₁ a ε, ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext hφ)
  refine ⟨b, δ, { ψ.hom with commutes' := hC }, ?_, ?_⟩
  · have h : Spec.map (ψ ≫ g) =
        Spec.map (CommRingCat.ofHom (logInteriorChart f hf b δ).toRingHom) := by
      rw [← cancel_mono (compactSpecChart b c₂ δ), logInteriorChart_spec, Spec.map_comp,
        Category.assoc, hw, reassoc_of% hg]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h))
  · apply (closedPoint_mem_interior_iff (hF := hF) c₂ b δ ψ.hom).mp
    change (Spec.map ψ ≫ compactSpecChart b c₂ δ) _ ∈ _
    rw [hw]
    exact ⟨(y ≫ f.hom) (IsLocalRing.closedPoint R), rfl⟩

/-- The lift at an interior prime, for any model `R` of the localization. -/
theorem exists_logLift_at_prime (a : Fin (κ + 1)) (ε : J₁ → Bool) {t : LogChartRing a J₁}
    (hB : ¬ t ∣ compactEquation a J₁ F) {P : Ideal (LogChartRing a J₁)} [P.IsPrime]
    (hP : P = Ideal.span {t}) (R : Type) [CommRing R] [Algebra (LogChartRing a J₁) R]
    [IsLocalization.AtPrime R P] [Algebra ℂ R] [IsScalarTower ℂ (LogChartRing a J₁) R]
    [Algebra R (LogField κ c₁)]
    (hR : ∀ p, algebraMap R (LogField κ c₁) (algebraMap (LogChartRing a J₁) R p) =
      logChartEmbedding c₁ a ε p) :
    ∃ (b : Fin (κ + 1)) (δ : J₂ → Bool) (ψ : LogChartRing b J₂ →ₐ[ℂ] R),
      LogLift (logInteriorEquiv f hf) b δ ψ ∧ IsUnit (ψ (compactEquation b J₂ F)) := by
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  exact exists_logLift_of_isUnit f hf a ε (IsScalarTower.toAlgHom ℂ (LogChartRing a J₁) R) hR
    (IsLocalization.map_units R (⟨compactEquation a J₁ F, fun h =>
      hB (Ideal.mem_span_singleton.mp (hP.le h))⟩ : P.primeCompl))

end Lift

/-! ### The standard localizations -/

section Localization
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₂ : J₂ → ℤ}
variable (c₁ : J₁ → ℤ) (a : Fin (κ + 1)) (ε : J₁ → Bool)
variable (P : Ideal (LogChartRing a J₁)) [P.IsPrime]

/-- The localization of a chart ring at a prime, inside the common field. -/
def logLocalEmbedding : Localization.AtPrime P →+* LogField κ c₁ :=
  IsLocalization.lift (M := P.primeCompl) (g := logChartEmbedding c₁ a ε) fun s =>
    ((map_ne_zero_iff _ (logChartEmbedding_injective c₁ a ε)).mpr fun h : s.val = 0 =>
      s.property (h.symm ▸ P.zero_mem : s.val ∈ P)).isUnit

@[simp] theorem logLocalEmbedding_algebraMap (p : LogChartRing a J₁) :
    logLocalEmbedding c₁ a ε P (algebraMap _ _ p) = logChartEmbedding c₁ a ε p :=
  IsLocalization.lift_eq _ _

/-- The common field is the field of fractions of the localization. -/
theorem logLocalEmbedding_isFractionRing :
    letI := (logLocalEmbedding c₁ a ε P).toAlgebra
    IsFractionRing (Localization.AtPrime P) (LogField κ c₁) := by
  let := (logChartEmbedding c₁ a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c₁ a ε
  let := (logLocalEmbedding c₁ a ε P).toAlgebra
  have : IsScalarTower (LogChartRing a J₁) (Localization.AtPrime P) (LogField κ c₁) :=
    IsScalarTower.of_algebraMap_eq fun p => (logLocalEmbedding_algebraMap c₁ a ε P p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
    (Localization.AtPrime P) (LogField κ c₁)

variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable {hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ}
variable {c₁}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- At every prime element off the boundary, one chart of the second model has coordinates in the
localization, and its boundary equation is a unit. -/
theorem exists_logLift_localization {t : LogChartRing a J₁}
    (hB : ¬ t ∣ compactEquation a J₁ F) [(Ideal.span {t}).IsPrime] :
    letI := (logLocalEmbedding c₁ a ε (Ideal.span {t})).toAlgebra
    ∃ (b : Fin (κ + 1)) (δ : J₂ → Bool)
      (ψ : LogChartRing b J₂ →ₐ[ℂ] Localization.AtPrime (Ideal.span {t})),
      LogLift (logInteriorEquiv f hf) b δ ψ ∧ IsUnit (ψ (compactEquation b J₂ F)) := by
  let := (logLocalEmbedding c₁ a ε (Ideal.span {t})).toAlgebra
  exact exists_logLift_at_prime f hf a ε hB rfl _ (logLocalEmbedding_algebraMap c₁ a ε _)

end Localization
end LaurentCancellation
