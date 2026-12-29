module

public import LaurentCancellation.CompactFactor
public import LaurentCancellation.ProperFamilyProduct

/-! # The compactification of a finite product of punctured twists -/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial

variable {J : Type} [Fintype J]

section Product

variable {U B : Scheme.{0}} (P : J → Over U) (Q : J → Over B)
    (f : U ⟶ B) (m : ∀ j, (P j).left ⟶ (Q j).left)
    (hm : ∀ j, m j ≫ (Q j).hom = (P j).hom ≫ f)

theorem relativeProduct_ext {T : Scheme.{0}} {x y : T ⟶ (∏ᶜ P).left}
    (hb : x ≫ (∏ᶜ P).hom = y ≫ (∏ᶜ P).hom)
    (h : ∀ j, x ≫ (Pi.π P j).left = y ≫ (Pi.π P j).left) : x = y := by
  let X := Over.mk (x ≫ (∏ᶜ P).hom)
  have he : (Over.homMk x rfl : X ⟶ ∏ᶜ P) = Over.homMk y hb.symm := by
    apply Pi.hom_ext
    intro j
    exact Over.OverMorphism.ext (h j)
  exact congrArg (fun a : X ⟶ ∏ᶜ P => a.left) he

def relativeProductMapOver : Over.mk ((∏ᶜ P).hom ≫ f) ⟶ ∏ᶜ Q :=
  Pi.lift fun j => Over.homMk ((Pi.π P j).left ≫ m j)
    (by rw [Category.assoc, hm, ← Category.assoc, Over.w]; rfl)

def relativeProductMap : (∏ᶜ P).left ⟶ (∏ᶜ Q).left :=
  (relativeProductMapOver P Q f m hm).left

@[reassoc]
theorem relativeProductMap_base :
    relativeProductMap P Q f m hm ≫ (∏ᶜ Q).hom = (∏ᶜ P).hom ≫ f :=
  Over.w (relativeProductMapOver P Q f m hm)

@[reassoc]
theorem relativeProductMap_π (j : J) :
    relativeProductMap P Q f m hm ≫ (Pi.π Q j).left = (Pi.π P j).left ≫ m j := by
  change (relativeProductMapOver P Q f m hm ≫ Pi.π Q j).left = _
  rw [relativeProductMapOver, Pi.lift_comp_π]
  rfl

variable [IsOpenImmersion f] [∀ j, IsOpenImmersion (m j)]

instance relativeProductMap_mono : Mono (relativeProductMap P Q f m hm) where
  right_cancellation x y h := by
    apply relativeProduct_ext P
    · rw [← cancel_mono f, Category.assoc, Category.assoc, ← relativeProductMap_base P Q f m hm,
        ← Category.assoc, h, Category.assoc]
    · intro j
      rw [← cancel_mono (m j), Category.assoc, Category.assoc, ← relativeProductMap_π P Q f m hm,
        ← Category.assoc, h, Category.assoc]

def relativeProductOpen : (∏ᶜ Q).left.Opens :=
  ((∏ᶜ Q).hom ⁻¹ᵁ f.opensRange) ⊓ familyProductOpen Q (fun j => (m j).opensRange)

theorem mem_relativeProductOpen (x : (∏ᶜ Q).left) :
    x ∈ relativeProductOpen P Q f m ↔ (∏ᶜ Q).hom x ∈ Set.range f ∧
      ∀ j, (Pi.π Q j).left x ∈ Set.range (m j) :=
  and_congr Iff.rfl (mem_familyProductOpen Q _ x)

theorem relativeProductMap_mem (x : (∏ᶜ P).left) :
    relativeProductMap P Q f m hm x ∈ relativeProductOpen P Q f m := by
  rw [mem_relativeProductOpen]
  constructor
  · exact ⟨_, congrArg (fun k : (∏ᶜ P).left ⟶ B => k x) (relativeProductMap_base P Q f m hm).symm⟩
  · intro j
    exact ⟨_, congrArg (fun k : (∏ᶜ P).left ⟶ (Q j).left => k x)
      (relativeProductMap_π P Q f m hm j).symm⟩

theorem relativeProductMap_lift {T : Scheme.{0}} (x : T ⟶ (∏ᶜ Q).left)
    (hx : ∀ p, x p ∈ relativeProductOpen P Q f m) :
    ∃ y : T ⟶ (∏ᶜ P).left, y ≫ relativeProductMap P Q f m hm = x := by
  have hx' := fun p => (mem_relativeProductOpen P Q f m _).mp (hx p)
  have hb : Set.range (x ≫ (∏ᶜ Q).hom) ⊆ Set.range f := by
    rintro _ ⟨p, rfl⟩
    exact (hx' p).1
  let b := IsOpenImmersion.lift f (x ≫ (∏ᶜ Q).hom) hb
  have hb' : b ≫ f = x ≫ (∏ᶜ Q).hom := IsOpenImmersion.lift_fac _ _ _
  have hj (j : J) : Set.range (x ≫ (Pi.π Q j).left) ⊆ Set.range (m j) := by
    rintro _ ⟨p, rfl⟩
    exact (hx' p).2 j
  let z (j : J) := IsOpenImmersion.lift (m j) (x ≫ (Pi.π Q j).left) (hj j)
  have hz (j : J) : z j ≫ m j = x ≫ (Pi.π Q j).left := IsOpenImmersion.lift_fac _ _ _
  let y : Over.mk b ⟶ ∏ᶜ P := Pi.lift fun j => Over.homMk (z j) (by
    change z j ≫ (P j).hom = b
    rw [← cancel_mono f, Category.assoc, ← hm, ← Category.assoc, hz,
      Category.assoc, Over.w, hb'])
  refine ⟨y.left, relativeProduct_ext Q ?_ ?_⟩
  · rw [Category.assoc, relativeProductMap_base, ← Category.assoc, Over.w]
    exact hb'
  · intro j
    rw [Category.assoc, relativeProductMap_π, ← Category.assoc, ← Over.comp_left]
    unfold y
    rw [Pi.lift_comp_π]
    exact hz j

theorem relativeProductMap_range :
    Set.range (relativeProductMap P Q f m hm) = (relativeProductOpen P Q f m : Set _) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (relativeProductMap_mem P Q f m hm)) ?_
  obtain ⟨y, hy⟩ := relativeProductMap_lift P Q f m hm
    (relativeProductOpen P Q f m).ι (fun p => p.property)
  rw [← (relativeProductOpen P Q f m).range_ι, ← hy]
  rintro _ ⟨p, rfl⟩
  exact ⟨y p, rfl⟩

instance relativeProductMap_open : IsOpenImmersion (relativeProductMap P Q f m hm) := by
  let W := relativeProductOpen P Q f m
  let k := relativeProductMap P Q f m hm
  have h : Set.range k ⊆ Set.range W.ι := by
    rw [W.range_ι]
    exact (relativeProductMap_range P Q f m hm).le
  let l := IsOpenImmersion.lift W.ι k h
  have hl : l ≫ W.ι = k := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨y, hy⟩ := relativeProductMap_lift P Q f m hm W.ι (fun p => p.property)
  change y ≫ k = W.ι at hy
  have : IsIso l := ⟨⟨y, by rw [← cancel_mono k, Category.assoc, hy, hl, Category.id_comp],
    by rw [← cancel_mono W.ι, Category.assoc, hl, hy, Category.id_comp]⟩⟩
  change IsOpenImmersion k
  rw [← hl]
  infer_instance

end Product

section AffineProduct

variable (J : Type) [Fintype J] (S : Scheme.{0})

abbrev affineFamily := fun _ : J => Over.mk (affineLineProj S)

def affineFamilyMap : Over.mk (AffineSpace J S ↘ S) ⟶ ∏ᶜ affineFamily J S :=
  Pi.lift fun j => Over.homMk (affineLineLift (AffineSpace J S ↘ S) (AffineSpace.coord S j))
    (affineLineLift_proj _ _)

@[reassoc]
theorem affineFamilyMap_π (j : J) :
    (affineFamilyMap J S).left ≫ (Pi.π (affineFamily J S) j).left =
      affineLineLift (AffineSpace J S ↘ S) (AffineSpace.coord S j) := by
  rw [← Over.comp_left, affineFamilyMap, Pi.lift_comp_π]
  rfl

def affineFamilyInv : (∏ᶜ affineFamily J S).left ⟶ AffineSpace J S :=
  AffineSpace.homOfVector (∏ᶜ affineFamily J S).hom fun j =>
    (Pi.π (affineFamily J S) j).left.appTop (affineLineCoord S)

@[reassoc]
theorem affineFamilyInv_base :
    affineFamilyInv J S ≫ (AffineSpace J S ↘ S) = (∏ᶜ affineFamily J S).hom :=
  AffineSpace.homOfVector_over _ _

theorem affineFamilyInv_coord (j : J) :
    (affineFamilyInv J S).appTop (AffineSpace.coord S j) =
      (Pi.π (affineFamily J S) j).left.appTop (affineLineCoord S) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

def affineFamilyIso : AffineSpace J S ≅ (∏ᶜ affineFamily J S).left where
  hom := (affineFamilyMap J S).left
  inv := affineFamilyInv J S
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, affineFamilyInv_base, Over.w, Category.id_comp]
      rfl
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineFamilyInv_coord,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, affineFamilyMap_π,
        affineLineLift_coord]
      simp
  inv_hom_id := by
    apply relativeProduct_ext
    · rw [Category.assoc, Over.w, Category.id_comp]
      exact affineFamilyInv_base J S
    · intro j
      rw [Category.assoc, affineFamilyMap_π, Category.id_comp]
      apply affineLine_hom_ext
      · rw [Category.assoc, affineLineLift_proj, affineFamilyInv_base]
        exact (Over.w _).symm
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLineLift_coord,
          affineFamilyInv_coord]

end AffineProduct


attribute [local instance] MvPolynomial.gradedAlgebra
variable {κ ℓ : ℕ}
local notation "R" => MvPolynomial (Fin (κ + 1)) ℂ
local notation "V" => frameOpen (1 : R)
variable (κ) (c : J → ℤ)

abbrev compactFamily := fun j => compactFactor κ (c j)
abbrev compactProduct := ∏ᶜ compactFamily κ c
abbrev compactProj (j : J) : compactProduct κ c ⟶ compactFactor κ (c j) :=
  Pi.π (compactFamily κ c) j

instance compactProduct_proper : IsProper (compactProduct κ c).hom :=
  properFamilyProduct (compactFamily κ c) fun j => compactFactor_proper (c j)

instance compactProduct_absolute : IsProper ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) :=
  by infer_instance

variable {κ} (a : Fin (κ + 1)) (ε : J → Bool)
abbrev atlasBase := (projSpace κ).homOfLE (frameOpen_le (1 : R) a)

def compactProductLocal :
    (Over.pullback (atlasBase a)).obj (compactProduct κ c) ≅
      ∏ᶜ fun _ : J => Over.mk (RelativeP1.proj (compactBaseMap (V a))) :=
  PreservesProduct.iso (Over.pullback (atlasBase a)) (compactFamily κ c) ≪≫
    Pi.mapIso fun j => Over.isoMk (compactChart_pullback (c j) a).isoPullback.symm
      (compactChart_pullback (c j) a).isoPullback_inv_snd

def compactAtlasChart : AffineSpace J (V a).toScheme ⟶ (compactProduct κ c).left :=
  (affineFamilyIso J (V a).toScheme).hom ≫
    relativeProductMap (affineFamily J (V a).toScheme) (compactFamily κ c) (atlasBase a)
      (fun j => compactSide (c j) a (ε j)) (fun j => compactSide_proj (c j) a (ε j))

instance compactAtlasChart_open : IsOpenImmersion (compactAtlasChart c a ε) := by
  unfold compactAtlasChart
  infer_instance

omit [Fintype J] in
theorem compactAtlas_affine : IsAffine (AffineSpace J (V a).toScheme) := by
  have : IsAffine (V a).toScheme := frameOpen_isAffineOpen (wholeHom κ) a
  infer_instance

@[reassoc]
theorem compactAtlasChart_base :
    compactAtlasChart c a ε ≫ (compactProduct κ c).hom =
      (AffineSpace J (V a).toScheme ↘ (V a).toScheme) ≫ (atlasBase a) := by
  rw [compactAtlasChart, Category.assoc, relativeProductMap_base, ← Category.assoc]
  exact congrArg (· ≫ (atlasBase a)) (Over.w (affineFamilyMap J (V a).toScheme))

@[reassoc]
theorem compactAtlasChart_proj (j : J) :
    compactAtlasChart c a ε ≫ (compactProj κ c j).left =
      affineLineLift (AffineSpace J (V a).toScheme ↘ (V a).toScheme)
        (AffineSpace.coord _ j) ≫ compactSide (c j) a (ε j) := by
  rw [compactAtlasChart, Category.assoc, compactProj, relativeProductMap_π]
  exact affineFamilyMap_π_assoc _ _ _ _


variable (κ) in
def compactAtlasCover : (compactProduct κ c).left.OpenCover where
  I₀ := Fin (κ + 1) × (J → Bool)
  X i := AffineSpace J (V i.1).toScheme
  f i := compactAtlasChart c i.1 i.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨a, u, hu⟩ := (frameCover (1 : R)).exists_eq ((compactProduct κ c).hom x)
    change Fin (κ + 1) at a
    have h (j : J) : ∃ i, (compactProj κ c j).left x ∈ Set.range (compactSide (c j) a i) := by
      obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback (compactChart_pullback (c j) a)
        ((compactProj κ c j).left x) u (by rw [← Scheme.Hom.comp_apply, Over.w]; exact hu.symm)
      obtain ⟨i, z, rfl⟩ := RelativeP1.exists_chart _ p
      exact ⟨i, z, hp⟩
    choose ε hε using h
    let e := affineFamilyIso J (V a).toScheme
    have hx := (mem_relativeProductOpen (affineFamily J (V a).toScheme) (compactFamily κ c)
      (atlasBase a) (fun j => compactSide (c j) a (ε j)) x).mpr ⟨⟨u, hu⟩, hε⟩
    obtain ⟨p, hp⟩ := (relativeProductMap_range (affineFamily J (V a).toScheme)
      (compactFamily κ c) (atlasBase a) (fun j => compactSide (c j) a (ε j))
      (fun j => compactSide_proj (c j) a (ε j))).symm.le hx
    refine ⟨(a, ε), e.inv p, ?_⟩
    change compactAtlasChart c a ε (e.inv p) = x
    unfold compactAtlasChart
    dsimp only [e]
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
    exact hp

variable {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

instance baseToWhole_open (F : R) : IsOpenImmersion (baseToWhole F) := by
  unfold baseToWhole
  infer_instance

def atlasInteriorMap : (bundleProduct hF c).left ⟶ (compactProduct κ c).left :=
  relativeProductMap (fun j => puncturedTwist hF (c j)) (compactFamily κ c) (baseToWhole F)
    (fun j => compactInteriorMap (c j) hF) (fun j => compactInteriorMap_proj (c j) hF)

instance atlasInteriorMap_open : IsOpenImmersion (atlasInteriorMap c hF) := by
  exact relativeProductMap_open (fun j => puncturedTwist hF (c j)) (compactFamily κ c) (baseToWhole F)
    (fun j => compactInteriorMap (c j) hF) (fun j => compactInteriorMap_proj (c j) hF)

@[reassoc]
theorem atlasInteriorMap_base :
    atlasInteriorMap c hF ≫ (compactProduct κ c).hom = (bundleProduct hF c).hom ≫ baseToWhole F :=
  relativeProductMap_base _ _ _ _ _

@[reassoc]
theorem atlasInteriorMap_proj (j : J) :
    atlasInteriorMap c hF ≫ (compactProj κ c j).left =
      (bundleProj hF c j).left ≫ compactInteriorMap (c j) hF :=
  relativeProductMap_π (fun j => puncturedTwist hF (c j)) (compactFamily κ c)
    (baseToWhole F) (fun j => compactInteriorMap (c j) hF)
    (fun j => compactInteriorMap_proj (c j) hF) j

def atlasInterior := (atlasInteriorMap c hF).opensRange

theorem atlasInterior_mem (x : (compactProduct κ c).left) :
    x ∈ atlasInterior c hF ↔ (compactProduct κ c).hom x ∈ Set.range (baseToWhole F) ∧
      ∀ j, (compactProj κ c j).left x ∈ compactInteriorOpen (c j) hF := by
  change x ∈ Set.range (atlasInteriorMap c hF) ↔ _
  have hr := relativeProductMap_range (fun j => puncturedTwist hF (c j)) (compactFamily κ c)
    (baseToWhole F) (fun j => compactInteriorMap (c j) hF) (fun j => compactInteriorMap_proj (c j) hF)
  exact (Set.ext_iff.mp hr x).trans (mem_relativeProductOpen _ _ _ _ _)

theorem atlasInterior_iff (x : (compactProduct κ c).left) :
    x ∈ atlasInterior c hF ↔ (compactProduct κ c).hom x ∈ Set.range (baseToWhole F) ∧
      ∀ j i, (compactProj κ c j).left x ∉ Set.range (compactEndpoint κ (c j) i) := by
  rw [atlasInterior_mem]
  refine and_congr_right fun hx => forall_congr' fun j => ?_
  rw [compactInterior_iff, ← Scheme.Hom.comp_apply, Over.w]
  exact and_iff_right hx

theorem atlasInterior_empty [IsEmpty J] (x : (compactProduct κ c).left) :
    x ∈ atlasInterior c hF ↔ (compactProduct κ c).hom x ∈ Set.range (baseToWhole F) := by
  rw [atlasInterior_iff]
  exact and_iff_left (fun j => isEmptyElim j)

def atlasInteriorIso :
    (bundleProduct hF c).left ≅ (atlasInterior c hF).toScheme :=
  IsOpenImmersion.isoOfRangeEq (atlasInteriorMap c hF) (atlasInterior c hF).ι
    (atlasInterior c hF).range_ι.symm

@[reassoc]
theorem atlasInteriorIso_ι :
    (atlasInteriorIso c hF).hom ≫ (atlasInterior c hF).ι = atlasInteriorMap c hF :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def atlasInteriorOver : Over (frameBase F).toScheme :=
  Over.mk ((atlasInteriorIso c hF).inv ≫ (bundleProduct hF c).hom)

def atlasInteriorOverIso : bundleProduct hF c ≅ atlasInteriorOver c hF :=
  Over.isoMk (atlasInteriorIso c hF) (by
    change _ ≫ (atlasInteriorIso c hF).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc])

@[reassoc]
theorem atlasInteriorOver_proj :
    (atlasInteriorOver c hF).hom ≫ baseToWhole F =
      (atlasInterior c hF).ι ≫ (compactProduct κ c).hom := by
  change ((atlasInteriorIso c hF).inv ≫ _) ≫ _ = _
  rw [Category.assoc, ← atlasInteriorMap_base, ← atlasInteriorIso_ι, Category.assoc,
    Iso.inv_hom_id_assoc]

private theorem mem_basic_prod (S : Scheme.{0}) (p : S) (y : J → Γ(S, ⊤)) :
    p ∈ S.basicOpen (∏ j, y j) ↔ ∀ j, p ∈ S.basicOpen (y j) := by
  classical
  suffices ∀ s : Finset J, p ∈ S.basicOpen (∏ j ∈ s, y j) ↔
      ∀ j ∈ s, p ∈ S.basicOpen (y j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Scheme.basicOpen_mul, Finset.forall_mem_insert, ← ih]
    rfl

def atlasEquation : Γ(AffineSpace J (V a).toScheme, ⊤) :=
  (AffineSpace J (V a).toScheme ↘ (V a).toScheme).appTop (standardChartEqSec hF a) *
    ∏ j : J, AffineSpace.coord (V a).toScheme j

theorem atlasBase_mem (u : (V a).toScheme) :
    atlasBase a u ∈ Set.range (baseToWhole F) ↔
      u ∈ (V a).toScheme.basicOpen (standardChartEqSec hF a) := by
  rw [← standardChart_preimage_frameBase hF a]
  change _ ↔ u.val ∈ frameBase F
  have hu : (atlasBase a u).val = u.val := (projSpace κ).homOfLE_apply _ _
  constructor
  · rintro ⟨x, hx⟩
    rw [← hu, ← hx]
    exact ((projSpace κ).homOfLE_apply (baseIntoWhole F) x).symm ▸ x.property
  · intro h
    exact ⟨⟨u.val, h⟩, Subtype.ext (((projSpace κ).homOfLE_apply (baseIntoWhole F) _).trans hu.symm)⟩

theorem compactAtlas_preimage :
    compactAtlasChart c a ε ⁻¹ᵁ atlasInterior c hF =
      (AffineSpace J (V a).toScheme).basicOpen (atlasEquation (J := J) a hF) := by
  let S := (V a).toScheme
  let X := AffineSpace J S
  let b := (AffineSpace J S ↘ S)
  let y := fun j : J => AffineSpace.coord S j
  rw [atlasEquation, Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top]
  ext p
  change compactAtlasChart c a ε p ∈ atlasInterior c hF ↔
    b p ∈ S.basicOpen (standardChartEqSec hF a) ∧ p ∈ X.basicOpen (∏ j, y j)
  rw [atlasInterior_mem, ← Scheme.Hom.comp_apply, compactAtlasChart_base,
    Scheme.Hom.comp_apply, atlasBase_mem, mem_basic_prod]
  refine and_congr_right fun hb => forall_congr' fun j => ?_
  rw [← Scheme.Hom.comp_apply, compactAtlasChart_proj]
  change p ∈ affineLineLift b (y j) ⁻¹ᵁ (compactSide (c j) a (ε j) ⁻¹ᵁ
    (compactInteriorMap (c j) hF).opensRange) ↔ _
  rw [compactSide_preimage, Scheme.preimage_basicOpen_top, compactSideEquation, map_mul,
    affineLineLift_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    affineLineLift_proj, Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top]
  exact and_iff_right hb


section Transition
variable {T : Scheme.{0}} {a b : Fin (κ + 1)}

theorem compactAtlas_side_iff (δ : J → Bool) (x y : T ⟶ AffineSpace J (V a).toScheme)
    (hp : x ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme) =
      y ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme)) :
    x ≫ compactAtlasChart c a ε = y ≫ compactAtlasChart c a δ ↔
      ∀ j, if ε j = δ j then x.appTop (AffineSpace.coord _ j) = y.appTop (AffineSpace.coord _ j)
        else x.appTop (AffineSpace.coord _ j) * y.appTop (AffineSpace.coord _ j) = 1 := by
  have he : x ≫ compactAtlasChart c a ε = y ≫ compactAtlasChart c a δ ↔
      ∀ j, (x ≫ compactAtlasChart c a ε) ≫ (compactProj κ c j).left =
        (y ≫ compactAtlasChart c a δ) ≫ (compactProj κ c j).left := by
    refine ⟨fun h j => by rw [h], relativeProduct_ext (compactFamily κ c) ?_⟩
    rw [Category.assoc, Category.assoc, compactAtlasChart_base, compactAtlasChart_base,
      ← Category.assoc, hp, Category.assoc]
  rw [he]
  refine forall_congr' fun j => ?_
  rw [Category.assoc, Category.assoc, compactAtlasChart_proj, compactAtlasChart_proj,
    ← Category.assoc, ← Category.assoc, comp_affineLineLift, comp_affineLineLift, hp]
  split
  next h =>
    rw [h, cancel_mono]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    simpa only [affineLineLift_coord] using
      congrArg (fun f : T ⟶ affineLine (V a).toScheme => f.appTop (affineLineCoord _)) e
  next h =>
    have hd : δ j = !(ε j) := by revert h; cases ε j <;> cases δ j <;> decide
    rw [hd, compactSide_opposite_iff _ _ (by rw [affineLineLift_proj, affineLineLift_proj]),
      affineLineLift_coord, affineLineLift_coord]

open RelativeP1 in
theorem compactAtlas_transport (x : T ⟶ AffineSpace J (V b).toScheme)
    (t : T ⟶ (V a ⊓ V b).toScheme)
    (hx : x ≫ (AffineSpace J (V b).toScheme ↘ (V b).toScheme) =
      t ≫ (projSpace κ).homOfLE inf_le_right) :
    AffineSpace.homOfVector (t ≫ (projSpace κ).homOfLE inf_le_left)
      (fun j => unitsMap t (weight (ε j) ((frameCocycle (wholeHom κ)).unit a b ^ c j)) *
        x.appTop (AffineSpace.coord _ j)) ≫ compactAtlasChart c a ε =
      x ≫ compactAtlasChart c b ε := by
  apply relativeProduct_ext (compactFamily κ c)
  · rw [Category.assoc, Category.assoc, compactAtlasChart_base, compactAtlasChart_base,
      ← Category.assoc, AffineSpace.homOfVector_over, ← Category.assoc x, hx,
      Category.assoc, Category.assoc]
    simp [atlasBase]
  · intro j
    rw [Category.assoc, Category.assoc, compactAtlasChart_proj, compactAtlasChart_proj,
      ← Category.assoc, ← Category.assoc, comp_affineLineLift, comp_affineLineLift,
      AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord]
    have h := compactSide_transport (c j) (ε j)
      (affineLineLift (x ≫ (AffineSpace J (V b).toScheme ↘ (V b).toScheme))
        (x.appTop (AffineSpace.coord _ j))) t (by rw [affineLineLift_proj, hx])
    rw [affineLineLift_coord] at h
    exact h

end Transition
end LaurentCancellation
