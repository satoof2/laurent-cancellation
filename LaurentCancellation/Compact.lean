module

public import LaurentCancellation.CompactAtlas
public import LaurentCancellation.BoundaryCharts
public import LaurentCancellation.LineExtension

/-! # Smooth proper compactifications of products of punctured lines -/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial IsLocalRing
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} (a : Fin (κ + 1))
local notation "G" => homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)
local notation "I" => {i : Fin (κ + 1) // i ≠ a}

theorem standardChart_over :
    (standardChartIso a).hom ≫ Spec.map (CommRingCat.ofHom C) =
      (V a).ι ≫ projToSpecComplex κ := by
  let e := Proj.basicOpenIsoSpec G (frameDen 1 a)
    (frameDen_mem (one_mem_homogeneousSubmodule κ) _) (Nat.succ_pos 0)
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (e.hom ≫ Spec.map (standardChartRingEquiv a).symm.toCommRingCatIso.hom) ≫
    Spec.map (CommRingCat.ofHom C) = _
  rw [Category.assoc, e.inv_hom_id_assoc, projToSpecComplex, ← Category.assoc]
  erw [← Category.assoc]
  change _ = (Proj.awayι G (frameDen 1 a)
    (frameDen_mem (one_mem_homogeneousSubmodule κ) _) (Nat.succ_pos 0) ≫ Proj.toSpecZero G) ≫
    Spec.map (degreeZeroRingEquiv κ).symm.toCommRingCatIso.hom
  rw [Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext z : 2
  exact standardChartRingEquiv_symm_C a z

theorem standardChart_smooth : Smooth (atlasBase a ≫ wholeBaseToSpecComplex κ) := by
  rw [wholeBaseToSpecComplex, wholeBaseIso_hom, atlasBase, ← Category.assoc,
    Scheme.homOfLE_ι, ← standardChart_over, ← AffineSpace.SpecIso_inv_over (n := I) (.of ℂ)]
  infer_instance

variable {J : Type} [Fintype J] (c : J → ℤ)
instance compactProduct_smooth :
    Smooth ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) := by
  have : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0}) (compactAtlasCover κ c)).mpr ?_
  rintro ⟨a, ε⟩
  change Smooth (compactAtlasChart c a ε ≫ _)
  rw [compactAtlasChart_base_assoc]
  have := standardChart_smooth a
  infer_instance

variable (J) in
def compactRingEquiv : MvPolynomial (I ⊕ J) ℂ ≃+* MvPolynomial J (MvPolynomial I ℂ) :=
  (renameEquiv ℂ (Equiv.sumComm I J)).toRingEquiv.trans (sumRingEquiv ℂ J I)

variable (J) in
def compactSpecIso : Spec (.of (MvPolynomial (I ⊕ J) ℂ)) ≅ AffineSpace J (V a).toScheme :=
  Scheme.Spec.mapIso (compactRingEquiv a J).symm.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso J (.of (MvPolynomial I ℂ))).symm ≪≫
    (AffineSpace.functor.obj (Opposite.op J)).mapIso (standardChartIso a).symm

section Rings
omit [Fintype J]

theorem compactRingEquiv_base (p : MvPolynomial I ℂ) :
    (compactRingEquiv a J).symm (C p) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [compactRingEquiv, renameEquiv, sumRingEquiv_symm_C_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [compactRingEquiv, renameEquiv, sumRingEquiv_symm_C_X]

theorem compactRingEquiv_fiber (j : J) :
    (compactRingEquiv a J).symm (X j) = X (Sum.inr j) := by
  simp [compactRingEquiv, renameEquiv, sumRingEquiv_symm_X]


private theorem spec_pull {R S : CommRingCat.{0}} (f : R ⟶ S) (p : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv p) = (Scheme.ΓSpecIso S).inv (f p) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem compactSpecIso_coord (j : J) :
    (compactSpecIso a J).hom.appTop (AffineSpace.coord _ j) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ J) ℂ))).inv (X (Sum.inr j)) := by
  change (Spec.map (compactRingEquiv a J).symm.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso J (.of (MvPolynomial I ℂ))).inv ≫
    AffineSpace.map J (standardChartIso a).inv).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, AffineSpace.map_appTop_coord, AffineSpace.SpecIso_inv_appTop_coord,
    spec_pull]
  exact congrArg (fun p => (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ J) ℂ))).inv p)
    (compactRingEquiv_fiber a j)

theorem compactSpecIso_base (p : MvPolynomial I ℂ) :
    (compactSpecIso a J).hom.appTop ((AffineSpace J (V a).toScheme ↘ (V a).toScheme).appTop
      ((standardChartIso a).hom.appTop ((Scheme.ΓSpecIso _).inv p))) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ J) ℂ))).inv (rename Sum.inl p) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  rw [Category.assoc]
  change ((Spec.map (compactRingEquiv a J).symm.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso J (.of (MvPolynomial I ℂ))).inv ≫
    AffineSpace.map J (standardChartIso a).inv) ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme) ≫ (standardChartIso a).hom).appTop _ = _
  simp only [Category.assoc, AffineSpace.map_over_assoc, Iso.inv_hom_id,
    Category.comp_id, AffineSpace.SpecIso_inv_over, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]
  erw [spec_pull, spec_pull]
  exact congrArg (fun q => (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ J) ℂ))).inv q)
    (compactRingEquiv_base a p)

end Rings
variable {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

variable (J) in
def compactEquation (F : MvPolynomial (Fin (κ + 1)) ℂ) :=
  boundaryBase a F J * ∏ j : J, X (Sum.inr j)

theorem compactSpecIso_equation :
    (compactSpecIso a J).hom.appTop (atlasEquation a hF) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ J) ℂ))).inv (compactEquation a J F) := by
  rw [atlasEquation, map_mul, map_prod, compactEquation, map_mul, map_prod]
  congr 1
  · have he : (standardChartIso a).hom.appTop
        ((Scheme.ΓSpecIso _).inv (dehomogPoly a F)) = standardChartEqSec hF a :=
      standardChartIso_hom_appTop_dehomogPoly hF a
    rw [← he]
    exact compactSpecIso_base a _
  · exact Finset.prod_congr rfl fun j _ => compactSpecIso_coord a j


variable (ε : J → Bool)

def compactSpecChart :
    Spec (.of (MvPolynomial (I ⊕ J) ℂ)) ⟶ (compactProduct κ c).left :=
  (compactSpecIso a J).hom ≫ compactAtlasChart c a ε

instance compactSpecChart_open : IsOpenImmersion (compactSpecChart a c ε) := by
  unfold compactSpecChart
  infer_instance

theorem compactSpecChart_interior :
    compactSpecChart a c ε ⁻¹ᵁ atlasInterior c hF =
      PrimeSpectrum.basicOpen (compactEquation a J F) := by
  rw [compactSpecChart, Scheme.Hom.comp_preimage, compactAtlas_preimage,
    Scheme.preimage_basicOpen_top, compactSpecIso_equation]
  exact basicOpen_eq_of_affine (R := .of (MvPolynomial (I ⊕ J) ℂ)) _

theorem compactSpecChart_cover (x : (compactProduct κ c).left) :
    ∃ (a : Fin (κ + 1)) (ε : J → Bool), x ∈ Set.range (compactSpecChart a c ε) := by
  obtain ⟨⟨a, ε⟩, p, hp⟩ := (compactAtlasCover κ c).exists_eq x
  change Fin (κ + 1) at a
  change AffineSpace J (V a).toScheme at p
  refine ⟨a, ε, (compactSpecIso a J).inv p, ?_⟩
  rw [compactSpecChart, ← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  exact hp

open scoped Classical in
/-- At any prime the equation is squarefree in a subset of regular parameters. -/
def CompactParameters (F : MvPolynomial (Fin (κ + 1)) ℂ)
    (Q : Ideal (MvPolynomial (I ⊕ J) ℂ)) [Q.IsPrime] : Prop :=
  let A := Localization.AtPrime Q
  LinearIndependent (ResidueField A) (fun i =>
    toCotangentSpace A (chartBoundaryGerm a F Q i)) ∧
  (∃ (T : Type) (_ : Fintype T) (v : T → maximalIdeal A),
    Set.range (chartBoundaryGerm a F Q) ⊆ Set.range v ∧
    Submodule.span A (Set.range v) = ⊤ ∧
    (Fintype.card T : WithBot ℕ∞) = ringKrullDim A) ∧
  ∃ u : Aˣ, algebraMap _ A (compactEquation a J F) =
    (∏ i : VanishingBranch a F Q, (chartBoundaryGerm a F Q i).val) * ↑u

variable (J) in
/-- A polynomial open chart at each point, with the specified interior and SNC equations. -/
def HasCompactSNCCharts (F : MvPolynomial (Fin (κ + 1)) ℂ) {Y : Scheme.{0}} (W : Y.Opens) : Prop :=
  ∀ x : Y, ∃ (a : Fin (κ + 1)) (e : Spec (.of (MvPolynomial ({i : Fin (κ + 1) // i ≠ a} ⊕ J) ℂ)) ⟶ Y),
    IsOpenImmersion e ∧ x ∈ Set.range e ∧
    e ⁻¹ᵁ W = PrimeSpectrum.basicOpen (compactEquation a J F) ∧
    ∀ (Q : Ideal (MvPolynomial ({i : Fin (κ + 1) // i ≠ a} ⊕ J) ℂ)) [Q.IsPrime], CompactParameters a F Q

theorem compactProduct_snc (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    HasCompactSNCCharts J F (atlasInterior c hF) := by
  intro x
  obtain ⟨a, ε, hx⟩ := compactSpecChart_cover c x
  refine ⟨a, compactSpecChart a c ε, inferInstance, hx, compactSpecChart_interior a c hF ε, ?_⟩
  intro Q hQ
  exact ⟨chartBoundary_independent a F Q hS hF hℓ, chartBoundary_parameters a F Q hS hF hℓ,
    chartBoundary_factorization a F Q⟩

theorem compactEquation_ne_zero (hS : IsSmoothForm F) (h : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) :
    compactEquation a J F ≠ 0 := by
  apply mul_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => X_ne_zero _)
  intro hz
  obtain ⟨r, hr⟩ := boundaryBase_pivot a F hS h hℓ
    (⊥ : Ideal (MvPolynomial (I ⊕ J) ℂ)) (by rw [hz]; exact zero_mem _)
  exact hr (by rw [hz, map_zero]; exact zero_mem _)

theorem atlasInterior_dense (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    Dense (atlasInterior c hF : Set (compactProduct κ c).left) := by
  intro x
  obtain ⟨a, ε, p, rfl⟩ := compactSpecChart_cover c x
  have hd : Dense (PrimeSpectrum.basicOpen (compactEquation a J F) : 
      Set (PrimeSpectrum (MvPolynomial ({i : Fin (κ + 1) // i ≠ a} ⊕ J) ℂ))) := by
    apply (PrimeSpectrum.basicOpen _).isOpen.dense
    exact ⟨⟨⊥, inferInstance⟩, compactEquation_ne_zero (J := J) a hS hF hℓ⟩
  refine closure_mono ?_ (image_closure_subset_closure_image
    (compactSpecChart a c ε).continuous ⟨p, hd p, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  change q ∈ compactSpecChart a c ε ⁻¹ᵁ atlasInterior c hF
  rwa [compactSpecChart_interior]

/-- A single compact pair for the original bundles, including the empty family. -/
theorem exists_smoothProperCompactification (hS : IsSmoothForm F) (hℓ : 0 < ℓ)
    (L : J → (frameBase F).toScheme.Modules) (hL : ∀ j, IsLineSheaf (L j)) :
    ∃ (c : J → ℤ) (e : puncturedLineProduct L hL ≅ atlasInteriorOver c hF),
      IsProper ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
      Smooth ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
      HasCompactSNCCharts J F (atlasInterior c hF) ∧
      Dense (atlasInterior c hF : Set (compactProduct κ c).left) ∧
      IsOpenImmersion (e.hom.left ≫ (atlasInterior c hF).ι) ∧
      (e.hom.left ≫ (atlasInterior c hF).ι) ≫ (compactProduct κ c).hom =
        (puncturedLineProduct L hL).hom ≫ baseToWhole F := by
  have hne : F ≠ 0 := by
    intro h
    subst F
    exact one_ne_zero (congrFun (hS (fun _ => 1) (map_zero _) fun j => by simp) 0)
  obtain ⟨d, ⟨φ⟩⟩ := exists_puncturedLineProduct_iso hF hne L hL
  let e := φ ≪≫ atlasInteriorOverIso d hF
  refine ⟨d, e, compactProduct_absolute κ d, compactProduct_smooth d,
    compactProduct_snc d hF hS hℓ, atlasInterior_dense d hF hS hℓ, ?_, ?_⟩
  · let i : (puncturedLineProduct L hL).left ≅ (atlasInterior d hF).toScheme :=
      (Over.forget _).mapIso e
    change IsOpenImmersion (i.hom ≫ (atlasInterior d hF).ι)
    infer_instance
  · exact (Category.assoc _ _ _).trans ((congrArg (e.hom.left ≫ ·)
      (atlasInteriorOver_proj d hF).symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ baseToWhole F) (Over.w e.hom))))

end LaurentCancellation
