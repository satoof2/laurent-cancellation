module

public import LaurentCancellation.LogChartPullback

/-! # Invariance of the first logarithmic system

An isomorphism `f` over `Spec ℂ` between the total spaces of two products of punctured line bundles
on `D₊(F)` identifies the global sections of the first powers of the two logarithmic canonical
sheaves. The identification `P` is determined by the transport of rational top forms along the
isomorphism `σ` of the common fields.

In logarithmic frames of two charts the coefficients satisfy `h₁(P s) = λ σ(h₂(s))`, where `λ ≠ 0`
does not depend on `s`. Hence `h₁(P s) σ(h₂(t)) = h₁(P t) σ(h₂(s))`. The second equation contains no
rational factor, and it holds as an equation of regular functions on every nonempty open subset of
the first total space which `f` maps between the two charts.

An isomorphism between products of arbitrary punctured line bundles is conjugated to the case
above by the isomorphisms with the interiors of the compact products. These are over `D₊(F)`, so an
equation with the projections holds for the given isomorphism exactly when it holds for its
conjugate.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra compactOver sectionsAlgebra sectionsModule

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)

/-! ### Rational forms of the first system -/

section Rational
variable {J : Type} [Fintype J] {c : J → ℤ} {a : Fin (κ + 1)} {ε : J → Bool}

variable (c) in
/-- The rational top form of a section of the first tensor power. -/
def firstRational : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤) →ₗ[ℂ] RationalLine κ c :=
  ((PiTensorProduct.subsingletonEquiv (R := LogField κ c) (0 : Fin 1)).restrictScalars
    ℂ).toLinearMap ∘ₗ logRational c hF hS hℓ 1 ⊤

theorem firstRational_apply (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    firstRational hF hS hℓ c s =
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c hF hS hℓ 1 ⊤ s) := rfl

theorem firstRational_injective : Function.Injective (firstRational hF hS hℓ c) :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective.comp (logRational_injective hF hS hℓ 1)

theorem mem_range_firstRational (t : RationalLine κ c) :
    t ∈ LinearMap.range (firstRational hF hS hℓ c) ↔
      t ∈ Set.range (lineRational c hF hS hℓ ⊤) :=
  (mem_range_lineRational_iff_one hF hS hℓ t).symm

/-- The coefficient of the rational form in the logarithmic frame of a chart. -/
theorem lineCoeff_firstRational (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    lineCoeff (logBasis c a ε hF hS hℓ) (firstRational hF hS hℓ c s) =
      logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ 1 s) := by
  rw [firstRational_apply, logRational_one_eq hF hS hℓ a ε, ← logBasis_apply hF hS hℓ default,
    map_smul, lineCoeff_frame, smul_eq_mul, mul_one]

include hS in
/-- The total space of a product of punctured bundles off a smooth hypersurface is integral. -/
theorem bundleProduct_integral_of_smooth : IsIntegral (bundleProduct hF c).left := by
  refine bundleProduct_integral c hF ?_
  rintro rfl
  exact one_ne_zero (congrFun (hS (fun _ => 1) (map_zero _) fun j => by simp) 0)

end Rational

/-! ### The isomorphism of the first systems -/

section Pullback
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

theorem map_range_firstRational :
    (LinearMap.range (firstRational hF hS hℓ c₂)).map
        (lineTransport (logInteriorEquiv f hf) : RationalLine κ c₂ →ₗ[ℂ] RationalLine κ c₁) =
      LinearMap.range (firstRational hF hS hℓ c₁) := by
  ext t
  rw [Submodule.mem_map_equiv, mem_range_firstRational, mem_range_firstRational,
    ← lineTransport_mem_range_iff hF hS hℓ f hf, LinearEquiv.apply_symm_apply]

/-- The pullback of sections of the first logarithmic system along an isomorphism of the
interiors. -/
def firstPullback : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤) ≃ₗ[ℂ]
    Γ(sheafPow (logCanonicalSheaf c₁ hF) 1, ⊤) :=
  (LinearEquiv.ofInjective _ (firstRational_injective hF hS hℓ)).trans
    (((lineTransport (logInteriorEquiv f hf)).ofSubmodules _ _
      (map_range_firstRational hF hS hℓ f hf)).trans
        (LinearEquiv.ofInjective _ (firstRational_injective hF hS hℓ)).symm)

/-- The pullback is the transport of rational top forms. -/
theorem firstRational_pullback (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    firstRational hF hS hℓ c₁ (firstPullback hF hS hℓ f hf s) =
      lineTransport (logInteriorEquiv f hf) (firstRational hF hS hℓ c₂ s) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _
    (firstRational_injective (c := c₁) hF hS hℓ)).apply_symm_apply _)

/-- The rational forms determine the pullback. -/
theorem eq_firstPullback {s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)}
    {s' : Γ(sheafPow (logCanonicalSheaf c₁ hF) 1, ⊤)}
    (h : firstRational hF hS hℓ c₁ s' =
      lineTransport (logInteriorEquiv f hf) (firstRational hF hS hℓ c₂ s)) :
    s' = firstPullback hF hS hℓ f hf s :=
  firstRational_injective hF hS hℓ (h.trans (firstRational_pullback hF hS hℓ f hf s).symm)

/-- The inverse of the pullback is the pullback along the inverse. -/
theorem firstPullback_symm : (firstPullback hF hS hℓ f hf).symm =
    firstPullback hF hS hℓ f.symm (bundleIso_symm_complex f hf) := by
  ext s : 1
  apply eq_firstPullback
  rw [logInteriorEquiv_symm f hf, ← lineTransport_symm, LinearEquiv.eq_symm_apply,
    ← firstRational_pullback, LinearEquiv.apply_symm_apply]

/-! ### The common factor -/

variable (a : Fin (κ + 1)) (ε : J₁ → Bool) (b : Fin (κ + 1)) (δ : J₂ → Bool)

/-- The coefficient of the image of the frame of the chart `(b, δ)` in the frame of `(a, ε)`. -/
def firstFactor : LogField κ c₁ :=
  lineCoeff (logBasis c₁ a ε hF hS hℓ)
    (lineTransport (logInteriorEquiv f hf) (logBasis c₂ b δ hF hS hℓ default))

theorem firstFactor_ne_zero : firstFactor hF hS hℓ f hf a ε b δ ≠ 0 :=
  lineCoeff_transport_ne_zero _ _ _

/-- The coefficients of all sections are multiplied by the same nonzero rational function. -/
theorem embedding_firstPullback (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    logChartEmbedding c₁ a ε (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf s)) =
      firstFactor hF hS hℓ f hf a ε b δ *
        logInteriorEquiv f hf (logChartEmbedding c₂ b δ (logCoeff c₂ b δ hF hS hℓ 1 s)) := by
  rw [← lineCoeff_firstRational hF hS hℓ, firstRational_pullback, ← lineCoeff_firstRational hF hS hℓ]
  exact lineCoeff_transport _ _ _ _

/-- The ratio of two coefficients is preserved. No coefficient is assumed nonzero. -/
theorem firstPullback_ratio (s t : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    logChartEmbedding c₁ a ε (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf s)) *
        logInteriorEquiv f hf (logChartEmbedding c₂ b δ (logCoeff c₂ b δ hF hS hℓ 1 t)) =
      logChartEmbedding c₁ a ε (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf t)) *
        logInteriorEquiv f hf (logChartEmbedding c₂ b δ (logCoeff c₂ b δ hF hS hℓ 1 s)) := by
  rw [embedding_firstPullback hF hS hℓ f hf a ε b δ, embedding_firstPullback hF hS hℓ f hf a ε b δ]
  exact mul_right_comm _ _ _

end Pullback

/-! ### Regular functions on the interior -/

section Regular

/-- On an integral scheme a function is determined by its value at the generic point. -/
theorem eq_of_generic_value {Z T : Scheme.{0}} [IsIntegral T] (z : Z ⟶ T) (x : Z)
    (hx : z x = genericPoint T) {r s : Γ(T, ⊤)} (h : z.appTop r = z.appTop s) : r = s := by
  rw [← sub_eq_zero, ← basicOpen_eq_bot_iff]
  by_contra hn
  obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hn
  have hg : z x ∈ T.basicOpen (r - s) :=
    hx ▸ (genericPoint_specializes y).mem_open (T.basicOpen (r - s)).isOpen hy
  have hz : x ∈ z ⁻¹ᵁ T.basicOpen (r - s) := hg
  rw [Scheme.preimage_basicOpen_top, map_sub, h, sub_self, Scheme.basicOpen_zero] at hz
  exact hz

variable {J : Type} [Fintype J] (c : J → ℤ)

omit [Fintype J] in
/-- Coordinates are pulled back with the point. -/
theorem chartPoint_comp {Z T : Scheme.{0}} {a : Fin (κ + 1)} (z : Z ⟶ T)
    (p : T ⟶ Spec (.of (LogChartRing a J))) (r : LogChartRing a J) :
    chartPoint (z ≫ p) r = z.appTop (chartPoint p r) := by
  rw [chartPoint, Scheme.Hom.comp_appTop]
  rfl

omit [Fintype J] in
/-- Coordinates of a point with values in a ring. -/
theorem chartPoint_specMap {a : Fin (κ + 1)} {S : Type} [CommRing S] (φ : LogChartRing a J →+* S)
    (p : LogChartRing a J) : chartPoint (Spec.map (CommRingCat.ofHom φ)) p =
      (Scheme.ΓSpecIso (.of S)).inv (φ p) := by
  change (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso _).inv p) = _
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The point of the common field maps to the generic point of the interior. -/
theorem interiorPoint_apply [IsIntegral (bundleProduct hF c).left] (x : Spec (LogField κ c)) :
    interiorPoint c hF x = genericPoint (bundleProduct hF c).left := by
  have h : interiorPoint c hF x ∈ Set.range ((bundleProduct hF c).left.fromSpecStalk
      (genericPoint (bundleProduct hF c).left)) := ⟨Spec.map (interiorFieldIso c hF).inv x, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

end Regular

section Open
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- On an open subset of the first total space lying in the chart `(a, ε)`, with image in the chart
`(b, δ)`, the coefficients of the sections satisfy the ratio equation as regular functions. The
morphisms `p` and `q` are the coordinates of the two charts. The empty set is allowed. -/
theorem firstPullback_ratio_open {a : Fin (κ + 1)} {ε : J₁ → Bool} {b : Fin (κ + 1)}
    {δ : J₂ → Bool} (W : (bundleProduct hF c₁).left.Opens)
    (p : W.toScheme ⟶ Spec (.of (LogChartRing a J₁)))
    (hp : p ≫ compactSpecChart a c₁ ε = W.ι ≫ atlasInteriorMap c₁ hF)
    (q : W.toScheme ⟶ Spec (.of (LogChartRing b J₂)))
    (hq : q ≫ compactSpecChart b c₂ δ = W.ι ≫ f.hom ≫ atlasInteriorMap c₂ hF)
    (s t : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    chartPoint p (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf s)) *
        chartPoint q (logCoeff c₂ b δ hF hS hℓ 1 t) =
      chartPoint p (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf t)) *
        chartPoint q (logCoeff c₂ b δ hF hS hℓ 1 s) := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty W.toScheme := hW
    exact Subsingleton.elim _ _
  have hg : genericPoint (bundleProduct hF c₁).left ∈ W :=
    (genericPoint_specializes hW.some.1).mem_open W.isOpen hW.some.2
  have hr : Set.range (interiorPoint c₁ hF) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [W.range_ι, interiorPoint_apply]
    exact hg
  let z := IsOpenImmersion.lift W.ι (interiorPoint c₁ hF) hr
  have hz : z ≫ W.ι = interiorPoint c₁ hF := IsOpenImmersion.lift_fac _ _ _
  have : Nonempty W.toScheme := hW
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (LogField κ c₁)) := inferInstance
  have hx : z x = genericPoint W.toScheme := by
    apply W.ι.isOpenEmbedding.injective
    refine Eq.trans ?_ (genericPoint_eq_of_isOpenImmersion W.ι).symm
    refine Eq.trans ?_ (interiorPoint_apply hF c₁ x)
    rw [← hz]
    rfl
  have hzp : z ≫ p = Spec.map (CommRingCat.ofHom (logChartEmbedding c₁ a ε)) := by
    rw [← cancel_mono (compactSpecChart a c₁ ε), logChartEmbedding_spec, Category.assoc, hp,
      reassoc_of% hz, interiorPoint_map]
  have hzq : z ≫ q = Spec.map (CommRingCat.ofHom (logInteriorChart f hf b δ).toRingHom) := by
    rw [← cancel_mono (compactSpecChart b c₂ δ), logInteriorChart_spec, Category.assoc, hq,
      reassoc_of% hz]
  have ep (r : LogChartRing a J₁) : z.appTop (chartPoint p r) =
      (Scheme.ΓSpecIso (.of (LogField κ c₁))).inv (logChartEmbedding c₁ a ε r) := by
    rw [← chartPoint_specMap, ← hzp, chartPoint_comp]
  have eq (r : LogChartRing b J₂) : z.appTop (chartPoint q r) =
      (Scheme.ΓSpecIso (.of (LogField κ c₁))).inv
        (logInteriorEquiv f hf (logChartEmbedding c₂ b δ r)) := by
    refine Eq.trans ?_ (chartPoint_specMap (logInteriorChart f hf b δ).toRingHom r)
    rw [← hzq, chartPoint_comp]
  apply eq_of_generic_value z x hx
  rw [map_mul, map_mul, ep, ep, eq, eq, ← map_mul, ← map_mul,
    firstPullback_ratio hF hS hℓ f hf a ε b δ s t]

/-- Every point of the first total space has a neighbourhood on which the coefficients in one chart
of each model satisfy the ratio equation as regular functions. -/
theorem exists_firstPullback_ratio_nhds (x : (bundleProduct hF c₁).left) :
    ∃ (a : Fin (κ + 1)) (ε : J₁ → Bool) (b : Fin (κ + 1)) (δ : J₂ → Bool)
      (W : (bundleProduct hF c₁).left.Opens) (p : W.toScheme ⟶ Spec (.of (LogChartRing a J₁)))
      (q : W.toScheme ⟶ Spec (.of (LogChartRing b J₂))), x ∈ W ∧
      p ≫ compactSpecChart a c₁ ε = W.ι ≫ atlasInteriorMap c₁ hF ∧
      q ≫ compactSpecChart b c₂ δ = W.ι ≫ f.hom ≫ atlasInteriorMap c₂ hF ∧
      ∀ s t : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤),
        chartPoint p (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf s)) *
            chartPoint q (logCoeff c₂ b δ hF hS hℓ 1 t) =
          chartPoint p (logCoeff c₁ a ε hF hS hℓ 1 (firstPullback hF hS hℓ f hf t)) *
            chartPoint q (logCoeff c₂ b δ hF hS hℓ 1 s) := by
  obtain ⟨a, ε, ha⟩ := compactSpecChart_cover c₁ (atlasInteriorMap c₁ hF x)
  obtain ⟨b, δ, hb⟩ := compactSpecChart_cover c₂ ((f.hom ≫ atlasInteriorMap c₂ hF) x)
  let W := atlasInteriorMap c₁ hF ⁻¹ᵁ (compactSpecChart a c₁ ε).opensRange ⊓
    (f.hom ≫ atlasInteriorMap c₂ hF) ⁻¹ᵁ (compactSpecChart b c₂ δ).opensRange
  have h₁ : Set.range (W.ι ≫ atlasInteriorMap c₁ hF) ⊆ Set.range (compactSpecChart a c₁ ε) := by
    rintro _ ⟨y, rfl⟩
    exact y.2.1
  have h₂ : Set.range (W.ι ≫ f.hom ≫ atlasInteriorMap c₂ hF) ⊆
      Set.range (compactSpecChart b c₂ δ) := by
    rintro _ ⟨y, rfl⟩
    exact y.2.2
  have hp := IsOpenImmersion.lift_fac (compactSpecChart a c₁ ε) _ h₁
  have hq := IsOpenImmersion.lift_fac (compactSpecChart b c₂ δ) _ h₂
  exact ⟨a, ε, b, δ, W, _, _, ⟨ha, hb⟩, hp, hq,
    firstPullback_ratio_open hF hS hℓ f hf W _ hp _ hq⟩

end Open

/-! ### Arbitrary punctured line bundles -/

section Conjugate
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable {V₁ V₂ : Over (frameBase F).toScheme}

/-- An isomorphism of total spaces, read in the interiors of two compact products. -/
def interiorConjugate (e₁ : V₁ ≅ atlasInteriorOver c₁ hF) (e₂ : V₂ ≅ atlasInteriorOver c₂ hF)
    (g : V₁.left ≅ V₂.left) : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left :=
  (Over.forget _).mapIso (atlasInteriorOverIso c₁ hF ≪≫ e₁.symm) ≪≫ g ≪≫
    (Over.forget _).mapIso (e₂ ≪≫ (atlasInteriorOverIso c₂ hF).symm)

variable (e₁ : V₁ ≅ atlasInteriorOver c₁ hF) (e₂ : V₂ ≅ atlasInteriorOver c₂ hF)
variable (g : V₁.left ≅ V₂.left)

/-- The comparison of the first total space with its model. -/
theorem interiorConjugate_hom : (interiorConjugate hF e₁ e₂ g).hom =
    (atlasInteriorOverIso c₁ hF ≪≫ e₁.symm).hom.left ≫ g.hom ≫
      (e₂ ≪≫ (atlasInteriorOverIso c₂ hF).symm).hom.left := rfl

/-- The projection of the conjugate isomorphism is the projection of the given one. -/
theorem interiorConjugate_proj : (interiorConjugate hF e₁ e₂ g).hom ≫ (bundleProduct hF c₂).hom =
    (atlasInteriorOverIso c₁ hF ≪≫ e₁.symm).hom.left ≫ g.hom ≫ V₂.hom := by
  rw [interiorConjugate_hom, Category.assoc, Category.assoc, Over.w]

/-- An isomorphism over `Spec ℂ` has a conjugate over `Spec ℂ`. -/
theorem interiorConjugate_complex
    (hg : g.hom ≫ V₂.hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ =
      V₁.hom ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ) :
    (interiorConjugate hF e₁ e₂ g).hom ≫ bundleToSpecComplex c₂ hF =
      bundleToSpecComplex c₁ hF := by
  have h := congrArg (· ≫ baseToWhole F ≫ wholeBaseToSpecComplex κ)
    (interiorConjugate_proj hF e₁ e₂ g)
  simp only [Category.assoc] at h
  rw [bundleToSpecComplex, h, hg, Over.w_assoc, bundleToSpecComplex]

/-- An endomorphism of the base is compatible with the given isomorphism exactly when it is
compatible with the conjugate. -/
theorem interiorConjugate_square_iff (α : (frameBase F).toScheme ⟶ (frameBase F).toScheme) :
    (interiorConjugate hF e₁ e₂ g).hom ≫ (bundleProduct hF c₂).hom =
        (bundleProduct hF c₁).hom ≫ α ↔ g.hom ≫ V₂.hom = V₁.hom ≫ α := by
  let i := atlasInteriorOverIso c₁ hF ≪≫ e₁.symm
  have : IsIso i.hom.left := ((Over.forget _).mapIso i).isIso_hom
  rw [interiorConjugate_proj, ← Over.w i.hom, Category.assoc]
  exact cancel_epi i.hom.left

end Conjugate
end LaurentCancellation
