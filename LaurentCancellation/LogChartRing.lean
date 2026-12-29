module

public import LaurentCancellation.Compact
public import LaurentCancellation.LogCoefficients

/-! # Polynomial rings of the standard charts

The chart `(a, ε)` of `compactProduct κ c` has source `AffineSpace J (frameOpen 1 a)`. We identify
it over `ℂ` with the spectrum of the polynomial ring on the base coordinates `x i / x a`, `i ≠ a`,
and the fibre coordinates `y j`, and give the images of the generators in both directions. The
boundary equation is nonzero for every nonzero form, without smoothness, and the interior is its
basic open subset. The variables are finally numbered by `Fin (κ + card J)`, base coordinates
first, with one order on `J` shared by all charts.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} (a : Fin (κ + 1)) (J : Type)
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)
local notation "I" => {i : Fin (κ + 1) // i ≠ a}

/-- The coordinate ring of a standard chart, base variables on the left. -/
abbrev LogChartRing := MvPolynomial (I ⊕ J) ℂ

/-! ### The exchange of the two groups of variables -/

section Rings
variable {J}

@[simp] theorem compactRingEquiv_C (r : ℂ) :
    compactRingEquiv a J (C r) = C (C r) := by
  rw [← RingEquiv.eq_symm_apply, compactRingEquiv_base, rename_C]

@[simp] theorem compactRingEquiv_X_inl (i : I) :
    compactRingEquiv a J (X (Sum.inl i)) = C (X i) := by
  rw [← RingEquiv.eq_symm_apply, compactRingEquiv_base, rename_X]

@[simp] theorem compactRingEquiv_X_inr (j : J) :
    compactRingEquiv a J (X (Sum.inr j)) = X j := by
  rw [← RingEquiv.eq_symm_apply, compactRingEquiv_fiber]

end Rings

/-! ### The chart isomorphism and its generators -/

/-- The source of a compact chart is the spectrum of its polynomial ring. -/
def logChartIso : AffineSpace J (V a).toScheme ≅ Spec (.of (LogChartRing a J)) :=
  (compactSpecIso a J).symm

/-- A polynomial as a global function on the chart. -/
def logChartFunction : LogChartRing a J →+* Γ(AffineSpace J (V a).toScheme, ⊤) :=
  (logChartIso a J).hom.appTop.hom.comp (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv.hom

/-- The base coordinate `x i / x a` as a function on the chart. -/
def logBaseCoord (i : Fin (κ + 1)) : Γ(AffineSpace J (V a).toScheme, ⊤) :=
  (AffineSpace J (V a).toScheme ↘ (V a).toScheme).appTop (standardChartCoord a i)

/-- A complex constant as a function on the chart. -/
def logConst (r : ℂ) : Γ(AffineSpace J (V a).toScheme, ⊤) :=
  (AffineSpace J (V a).toScheme ↘ (V a).toScheme).appTop
    (fractionHom (W := V a) (t := frameDen 1 a) le_rfl (constAway (frameDen 1 a) r))

theorem logChartIso_hom_inv_appTop (s : Γ(AffineSpace J (V a).toScheme, ⊤)) :
    (logChartIso a J).hom.appTop ((logChartIso a J).inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rfl

/-- Evaluation of `logChartFunction` from a formula for the inverse pullback. -/
theorem logChartFunction_eq_iff (p : LogChartRing a J)
    (s : Γ(AffineSpace J (V a).toScheme, ⊤)) :
    logChartFunction a J p = s ↔
      (logChartIso a J).inv.appTop s = (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv p := by
  constructor
  · rintro rfl
    change (logChartIso a J).inv.appTop ((logChartIso a J).hom.appTop _) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    rfl
  · intro h
    change (logChartIso a J).hom.appTop _ = s
    rw [← h, logChartIso_hom_inv_appTop]

theorem logChartFunction_bijective : Function.Bijective (logChartFunction a J) := by
  constructor
  · intro p q h
    have hp := (logChartFunction_eq_iff a J p _).mp h
    rw [(logChartFunction_eq_iff a J q _).mp rfl] at hp
    exact ((ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv).1 hp).symm
  · intro s
    obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv).2 ((logChartIso a J).inv.appTop s)
    exact ⟨p, (logChartFunction_eq_iff a J p s).mpr hp.symm⟩

/-- Global functions on the chart are exactly the polynomials. -/
def logChartSections : LogChartRing a J ≃+* Γ(AffineSpace J (V a).toScheme, ⊤) :=
  RingEquiv.ofBijective (logChartFunction a J) (logChartFunction_bijective a J)

@[simp] theorem logChartSections_apply (p : LogChartRing a J) :
    logChartSections a J p = logChartFunction a J p := rfl

/-- Polynomials in the base variables are pulled back from the base chart. -/
theorem logChartFunction_base (p : MvPolynomial I ℂ) :
    logChartFunction a J (rename Sum.inl p) =
      (AffineSpace J (V a).toScheme ↘ (V a).toScheme).appTop
        ((standardChartIso a).hom.appTop ((Scheme.ΓSpecIso _).inv p)) :=
  (logChartFunction_eq_iff a J _ _).mpr (compactSpecIso_base a p)

@[simp] theorem logChartFunction_C (r : ℂ) :
    logChartFunction a J (C r) = logConst a J r := by
  rw [← rename_C (Sum.inl : I → I ⊕ J), logChartFunction_base]
  exact congrArg _ (standardChartIso_hom_appTop_C a r)

@[simp] theorem logChartFunction_X_inl (i : I) :
    logChartFunction a J (X (Sum.inl i)) = logBaseCoord a J i.val := by
  rw [← rename_X (Sum.inl : I → I ⊕ J), logChartFunction_base]
  exact congrArg _ (standardChartIso_hom_appTop_X a i)

variable {J} in
@[simp] theorem logChartFunction_X_inr (j : J) :
    logChartFunction a J (X (Sum.inr j)) = AffineSpace.coord (V a).toScheme j :=
  (logChartFunction_eq_iff a J _ _).mpr (compactSpecIso_coord a j)

@[simp] theorem logBaseCoord_self : logBaseCoord a J a = 1 := by
  rw [logBaseCoord, standardChartCoord_self, map_one]

/-- Pullback of constants to the spectrum. -/
theorem logChartIso_inv_const (r : ℂ) :
    (logChartIso a J).inv.appTop (logConst a J r) =
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv (C r) :=
  (logChartFunction_eq_iff a J _ _).mp (logChartFunction_C a J r)

/-- Pullback of base coordinates to the spectrum. -/
theorem logChartIso_inv_baseCoord (i : I) :
    (logChartIso a J).inv.appTop (logBaseCoord a J i.val) =
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv (X (Sum.inl i)) :=
  (logChartFunction_eq_iff a J _ _).mp (logChartFunction_X_inl a J i)

variable {J} in
/-- Pullback of fibre coordinates to the spectrum. -/
theorem logChartIso_inv_coord (j : J) :
    (logChartIso a J).inv.appTop (AffineSpace.coord (V a).toScheme j) =
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv (X (Sum.inr j)) :=
  compactSpecIso_coord a j

/-! ### Structure morphisms -/

/-- The projection to the base chart is the inclusion of the base variables. -/
@[reassoc]
theorem logChartIso_inv_base :
    (logChartIso a J).inv ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme) ≫
        (standardChartIso a).hom =
      Spec.map (CommRingCat.ofHom (rename (R := ℂ) (Sum.inl : I → I ⊕ J)).toRingHom) := by
  change (Spec.map (compactRingEquiv a J).symm.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso J (.of (MvPolynomial I ℂ))).inv ≫
    AffineSpace.map J (standardChartIso a).inv) ≫
      (AffineSpace J (V a).toScheme ↘ (V a).toScheme) ≫ (standardChartIso a).hom = _
  simp only [Category.assoc, AffineSpace.map_over_assoc, Iso.inv_hom_id,
    Category.comp_id, AffineSpace.SpecIso_inv_over]
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun p => compactRingEquiv_base a p)

/-- The structure morphism to `Spec ℂ` on the base chart. -/
theorem atlasBase_complex :
    atlasBase a ≫ wholeBaseToSpecComplex κ =
      (standardChartIso a).hom ≫ Spec.map (CommRingCat.ofHom C) := by
  rw [wholeBaseToSpecComplex, wholeBaseIso_hom, atlasBase, ← Category.assoc,
    Scheme.homOfLE_ι, ← standardChart_over]

section Compact
variable {J} [Fintype J] (c : J → ℤ) (ε : J → Bool)

/-- The chart isomorphism respects the complex structure of the compact product. -/
theorem logChartIso_complex :
    (logChartIso a J).hom ≫ Spec.map (CommRingCat.ofHom C) =
      compactAtlasChart c a ε ≫ (compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ := by
  rw [compactAtlasChart_base_assoc, atlasBase_complex, ← Iso.eq_inv_comp,
    logChartIso_inv_base_assoc, ← Spec.map_comp]
  congr 1
  ext r : 2
  exact (rename_C _ r).symm

theorem compactSpecChart_complex :
    compactSpecChart a c ε ≫ (compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ =
      Spec.map (CommRingCat.ofHom C) := by
  change ((logChartIso a J).inv ≫ compactAtlasChart c a ε) ≫ _ = _
  rw [Category.assoc, ← logChartIso_complex, Iso.inv_hom_id_assoc]

theorem logChartIso_hom_compactSpecChart :
    (logChartIso a J).hom ≫ compactSpecChart a c ε = compactAtlasChart c a ε :=
  (logChartIso a J).hom_inv_id_assoc _

end Compact

/-! ### The boundary equation -/

/-- Dehomogenization does not kill a nonzero form. -/
theorem dehomogPoly_ne_zero {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ)
    (h : F ≠ 0) : dehomogPoly a F ≠ 0 := by
  intro hz
  apply h
  apply IsFractionRing.injective (MvPolynomial (Fin (κ + 1)) ℂ)
    (FractionRing (MvPolynomial (Fin (κ + 1)) ℂ))
  rw [← LogCoefficients.recover a hF, hz, map_zero, mul_zero, map_zero]

theorem boundaryBase_ne_zero {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ)
    (h : F ≠ 0) : boundaryBase a F J ≠ 0 :=
  (map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr (dehomogPoly_ne_zero a hF h)

variable [Fintype J]

/-- The boundary equation is nonzero for every nonzero form, including constants. -/
theorem logBoundary_ne_zero {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ)
    (h : F ≠ 0) : compactEquation a J F ≠ 0 :=
  mul_ne_zero (boundaryBase_ne_zero a J hF h) (Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)

theorem compactEquation_empty [IsEmpty J] (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    compactEquation a J F = boundaryBase a F J := by
  rw [compactEquation, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

variable {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-- The polynomial boundary equation is the equation of the atlas. -/
theorem logChartFunction_equation :
    logChartFunction a J (compactEquation a J F) = atlasEquation a hF :=
  (logChartFunction_eq_iff a J _ _).mpr (compactSpecIso_equation a hF)

theorem logChartIso_inv_equation :
    (logChartIso a J).inv.appTop (atlasEquation a hF) =
      (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv (compactEquation a J F) :=
  compactSpecIso_equation a hF

theorem atlasEquation_ne_zero (h : F ≠ 0) : atlasEquation (J := J) a hF ≠ 0 := by
  rw [← logChartFunction_equation]
  exact (map_ne_zero_iff _ (logChartFunction_bijective a J).1).mpr (logBoundary_ne_zero a J hF h)

variable {J} (c : J → ℤ) (ε : J → Bool)

/-- In polynomial coordinates the interior is the locus where the boundary equation is a unit. -/
theorem logChart_interior :
    (logChartIso a J).inv ⁻¹ᵁ (compactAtlasChart c a ε ⁻¹ᵁ atlasInterior c hF) =
      PrimeSpectrum.basicOpen (compactEquation a J F) :=
  compactSpecChart_interior a c hF ε

/-- A prime is interior exactly when neither the base equation nor a fibre variable vanishes. -/
theorem logChart_mem_interior (p : PrimeSpectrum (LogChartRing a J)) :
    compactSpecChart a c ε p ∈ atlasInterior c hF ↔
      boundaryBase a F J ∉ p.asIdeal ∧ ∀ j : J, X (Sum.inr j) ∉ p.asIdeal := by
  have h : compactSpecChart a c ε p ∈ atlasInterior c hF ↔
      compactEquation a J F ∉ p.asIdeal :=
    iff_of_eq (congrArg (fun W : (Spec (.of (LogChartRing a J))).Opens => p ∈ W)
      (compactSpecChart_interior a c hF ε))
  rw [h, compactEquation, p.isPrime.mul_mem_iff_mem_or_mem, p.isPrime.prod_mem_iff]
  simp

/-- The generic point of every chart lies in the interior. -/
theorem logChart_generic_mem (h : F ≠ 0) :
    compactSpecChart a c ε (⟨⊥, inferInstance⟩ : PrimeSpectrum (LogChartRing a J)) ∈
      atlasInterior c hF := by
  rw [logChart_mem_interior]
  exact ⟨boundaryBase_ne_zero a J hF h, fun j => X_ne_zero _⟩

/-! ### A common numbering of the variables -/

variable (J) in
/-- One order on the fibre directions, used in every chart. -/
def logFibreOrder : J ≃ Fin (Fintype.card J) := Fintype.equivFin J

variable (J) in
/-- Base variables in increasing order, followed by the fibre variables. -/
def logChartIndex : Fin (κ + Fintype.card J) ≃ I ⊕ J :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (finSuccAboveEquiv a) (logFibreOrder J).symm)

@[simp] theorem logChartIndex_base (i : Fin κ) :
    logChartIndex a J (Fin.castAdd _ i) = Sum.inl ⟨a.succAbove i, a.succAbove_ne i⟩ := by
  simp [logChartIndex, finSuccAboveEquiv_apply]

@[simp] theorem logChartIndex_fibre (k : Fin (Fintype.card J)) :
    logChartIndex a J (Fin.natAdd κ k) = Sum.inr ((logFibreOrder J).symm k) := by
  simp [logChartIndex]

@[simp] theorem logChartIndex_symm_base (i : Fin κ) :
    (logChartIndex a J).symm (Sum.inl ⟨a.succAbove i, a.succAbove_ne i⟩) = Fin.castAdd _ i := by
  rw [Equiv.symm_apply_eq, logChartIndex_base]

@[simp] theorem logChartIndex_symm_fibre (j : J) :
    (logChartIndex a J).symm (Sum.inr j) = Fin.natAdd κ (logFibreOrder J j) := by
  rw [Equiv.symm_apply_eq, logChartIndex_fibre, Equiv.symm_apply_apply]

variable (J) in
/-- The chart ring with its variables numbered. -/
def logCoordinateEquiv :
    MvPolynomial (Fin (κ + Fintype.card J)) ℂ ≃ₐ[ℂ] LogChartRing a J :=
  renameEquiv ℂ (logChartIndex a J)

@[simp] theorem logCoordinateEquiv_X (k : Fin (κ + Fintype.card J)) :
    logCoordinateEquiv a J (X k) = X (logChartIndex a J k) :=
  rename_X _ _

@[simp] theorem logCoordinateEquiv_symm_X (i : I ⊕ J) :
    (logCoordinateEquiv a J).symm (X i) = X ((logChartIndex a J).symm i) :=
  rename_X _ _

end LaurentCancellation
