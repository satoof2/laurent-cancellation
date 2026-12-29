module

public import LaurentCancellation.RelativeProjectiveLine

/-! # A compactified twist over the whole projective base -/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial RelativeP1

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ}
local notation "R" => MvPolynomial (Fin (κ + 1)) ℂ
local notation "V" => frameOpen (1 : R)
local notation "g" => frameCocycle (wholeHom κ)

def compactBaseMap (W : (projSpace κ).Opens) : W.toScheme ⟶ RelativeP1.base :=
  W.ι ≫ projToSpecComplex κ

theorem compactBaseMap_res {W W' : (projSpace κ).Opens} (h : W ≤ W') :
    (projSpace κ).homOfLE h ≫ compactBaseMap W' = compactBaseMap W := by
  rw [compactBaseMap, compactBaseMap, Scheme.homOfLE_ι_assoc]

variable (κ) (c : ℤ)

/-- From frame a to frame b the forward multiplier is g_ba^c. -/
def compactDiagram : FrameIndex V ⥤ Scheme.{0} where
  obj i := space (compactBaseMap i.W)
  map {i j} h := scale (compactBaseMap i.W) (compactBaseMap j.W) ((projSpace κ).homOfLE (FrameIndex.le_of_hom h))
    ((g).on ((FrameIndex.le_of_hom h).trans j.le) i.le ^ c)
  map_id i := by
    rw [UnitCocycle.on_self, one_zpow, Scheme.homOfLE_rfl, scale_id]
  map_comp {i j k} h h' := by
    rw [scale_comp, map_zpow, UnitCocycle.on_res, ← mul_zpow, UnitCocycle.on_mul,
      Scheme.homOfLE_homOfLE]

def compactRelativeData : (frameRefinement (frameOpen_iSup (1 : R))).RelativeGluingData where
  functor := compactDiagram κ c
  natTrans :=
    { app i := proj (compactBaseMap (FrameIndex.W i))
      naturality _ _ h := scale_proj ((projSpace κ).homOfLE (FrameIndex.le_of_hom h)) _ _ _ }
  equifibered _ _ h := scale_pullback _ (compactBaseMap_res (FrameIndex.le_of_hom h)) _

def compactFactor : Over (frameBase (1 : R)).toScheme := Over.mk (compactRelativeData κ c).toBase

variable {κ}

def compactPiece (i : FrameIndex V) :
    space (compactBaseMap i.W) ⟶ (compactFactor κ c).left :=
  colimit.ι (compactRelativeData κ c).functor i

theorem compactPiece_pullback (i : FrameIndex V) :
    IsPullback (compactPiece c i) (proj (compactBaseMap i.W)) (compactFactor κ c).hom
      ((projSpace κ).homOfLE (FrameIndex.le_base (frameOpen_iSup (1 : R)) i)) :=
  ((compactRelativeData κ c).isPullback_natTrans_ι_toBase i).flip

@[reassoc]
theorem compactPiece_res {i j : FrameIndex V} (h : i.W ≤ j.W) :
    scale (compactBaseMap i.W) (compactBaseMap j.W) ((projSpace κ).homOfLE h) ((g).on (h.trans j.le) i.le ^ c) ≫
      compactPiece c j = compactPiece c i :=
  colimit.w (compactRelativeData κ c).functor (homOfLE (X := FrameIndex V) h)

def compactChart (a : Fin (κ + 1)) :
    space (compactBaseMap (V a)) ⟶ (compactFactor κ c).left :=
  compactPiece c (FrameIndex.ofFrame V a)

theorem compactChart_pullback (a : Fin (κ + 1)) :
    IsPullback (compactChart c a) (proj (compactBaseMap (V a))) (compactFactor κ c).hom
      ((projSpace κ).homOfLE (frameOpen_le (1 : R) a)) :=
  compactPiece_pullback c (FrameIndex.ofFrame V a)

instance (a : Fin (κ + 1)) : IsOpenImmersion (compactChart c a) :=
  MorphismProperty.of_isPullback (compactChart_pullback c a).flip inferInstance

instance compactFactor_proper : IsProper (compactFactor κ c).hom := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper)
    (frameCover (1 : R))).mpr fun a => ?_
  change IsProper (pullback.snd (compactFactor κ c).hom
    ((projSpace κ).homOfLE (frameOpen_le (1 : R) a)))
  rw [← (compactChart_pullback c a).isoPullback_inv_snd]
  infer_instance

def compactSide (a : Fin (κ + 1)) (i : Bool) :
    affineLine (V a).toScheme ⟶ (compactFactor κ c).left :=
  RelativeP1.chart (compactBaseMap (V a)) i ≫ compactChart c a

instance (a : Fin (κ + 1)) (i : Bool) : IsOpenImmersion (compactSide c a i) := by
  unfold compactSide
  infer_instance

@[reassoc]
theorem compactSide_proj (a : Fin (κ + 1)) (i : Bool) :
    compactSide c a i ≫ (compactFactor κ c).hom =
      affineLineProj _ ≫ (projSpace κ).homOfLE (frameOpen_le (1 : R) a) := by
  rw [compactSide, Category.assoc, (compactChart_pullback c a).w, RelativeP1.chart_proj_assoc]

theorem compactSide_res {W : (projSpace κ).Opens} {a b : Fin (κ + 1)}
    (ha : W ≤ V a) (hb : W ≤ V b) (i : Bool) :
    twistMap ((projSpace κ).homOfLE hb) (weight i ((g).on hb ha ^ c)) ≫ compactSide c b i =
      RelativeP1.chart (compactBaseMap W) i ≫ compactPiece c ⟨W, a, ha⟩ := by
  rw [compactSide, compactChart, ← chart_scale_assoc]
  rw [compactPiece_res c (i := ⟨W, a, ha⟩) (j := FrameIndex.ofFrame V b) hb]

variable {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

def fullIndex (i : FrameIndex (frameOpen F)) : FrameIndex (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)) :=
  ⟨i.W, i.a, i.le.trans (intoFull i.a)⟩

def finitePiece (i : FrameIndex (frameOpen F)) :
    affineLine i.W.toScheme ⟶ (compactFactor κ c).left :=
  RelativeP1.chart (compactBaseMap i.W) false ≫ compactPiece c (fullIndex i)

theorem finitePiece_res {i j : FrameIndex (frameOpen F)} (u : i.W ≤ j.W) :
    twistMap ((projSpace κ).homOfLE u) ((frameCocycle hF).on (u.trans j.le) i.le ^ c) ≫
      finitePiece c j = finitePiece c i := by
  rw [← frameCocycle_restrict_on, finitePiece, finitePiece]
  refine (chart_scale_assoc (compactBaseMap i.W) (compactBaseMap j.W) ((projSpace κ).homOfLE u)
    ((g).on (u.trans (fullIndex j).le) (fullIndex i).le ^ c)
    false (compactPiece c (fullIndex j))).symm.trans ?_
  exact congrArg (RelativeP1.chart (compactBaseMap i.W) false ≫ ·)
    (compactPiece_res c (i := fullIndex i) (j := fullIndex j) u)

/-- The finite side of the compactification over the original open base. -/
def compactFiniteCocone : Cocone (lineDiagram (frameCocycle hF) c) where
  pt := (compactFactor κ c).left
  ι :=
    { app i := finitePiece c i
      naturality i j h := (finitePiece_res c hF (i := i) (j := j)
        (FrameIndex.le_of_hom h)).trans (Category.comp_id _).symm }

def compactFiniteMap : (twistLine hF c).left ⟶ (compactFactor κ c).left :=
  colimit.desc (lineRelativeData (frameCocycle hF) c (frameOpen_iSup F)).functor (compactFiniteCocone c hF)

@[reassoc]
theorem twistChart_compactFiniteMap (a : Fin (κ + 1)) :
    twistChart hF c a ≫ compactFiniteMap c hF =
      twistMap (chartToFull F a) 1 ≫ compactSide c a false := by
  have h := colimit.ι_desc
    (F := (lineRelativeData (frameCocycle hF) c (frameOpen_iSup F)).functor)
    (compactFiniteCocone c hF) (FrameIndex.ofFrame (frameOpen F) a)
  refine h.trans ?_
  have hr := compactSide_res c (intoFull (F := F) a) (intoFull a) false
  rw [UnitCocycle.on_self, one_zpow, show weight false (1 : Γ((frameOpen F a).toScheme, ⊤)ˣ) = 1
    from rfl] at hr
  exact hr.symm

theorem compactFiniteMap_proj :
    compactFiniteMap c hF ≫ (compactFactor κ c).hom = (twistLine hF c).hom ≫ baseToWhole F := by
  apply (lineCover (frameCocycle hF) c (frameOpen_iSup F)).hom_ext
  intro a
  change Fin (κ + 1) at a
  change twistChart hF c a ≫ _ = twistChart hF c a ≫ _
  rw [twistChart_compactFiniteMap_assoc, compactSide_proj, twistMap_proj_assoc,
    ← Category.assoc (twistChart hF c a), (twistChart_isPullback hF c a).w]
  exact (congrArg (affineLineProj (frameOpen F a).toScheme ≫ ·)
    (chartToFull_comp_cover F a)).trans (Category.assoc _ _ _).symm

instance chartToFull_open (a : Fin (κ + 1)) : IsOpenImmersion (chartToFull F a) := by
  unfold chartToFull
  infer_instance

instance finiteTwist_open (a : Fin (κ + 1)) : IsOpenImmersion (twistMap (chartToFull F a) 1) :=
  MorphismProperty.of_isPullback (twistMap_isPullback _ _).flip inferInstance

theorem compactFiniteMap_injective : Function.Injective (compactFiniteMap c hF) := by
  intro x y h
  have hbase : (twistLine hF c).hom x = (twistLine hF c).hom y := by
    have hi : IsOpenImmersion (baseToWhole F) := by unfold baseToWhole; infer_instance
    apply (baseToWhole F).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← compactFiniteMap_proj,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  obtain ⟨a, u, hu⟩ := (frameCover F).exists_eq ((twistLine hF c).hom x)
  change Fin (κ + 1) at a
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback
    (twistChart_isPullback hF c a) x u hu.symm
  obtain ⟨q, hq, _⟩ := Scheme.exists_preimage_of_isPullback
    (twistChart_isPullback hF c a) y u (hbase.symm.trans hu.symm)
  rw [← hp, ← hq, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    twistChart_compactFiniteMap] at h
  have he := (twistMap (chartToFull F a) 1 ≫ compactSide c a false).isOpenEmbedding.injective h
  exact hp.symm.trans ((congrArg (twistChart hF c a) he).trans hq)

instance compactFiniteMap_open : IsOpenImmersion (compactFiniteMap c hF) := by
  refine IsOpenImmersion.of_openCover_source _
    (lineCover (frameCocycle hF) c (frameOpen_iSup F)) (compactFiniteMap_injective c hF) ?_
  intro a
  change Fin (κ + 1) at a
  change IsOpenImmersion (twistChart hF c a ≫ compactFiniteMap c hF)
  rw [twistChart_compactFiniteMap]
  infer_instance

/-- The punctured twist as an open subscheme of the compactified factor. -/
def compactInteriorMap : (puncturedTwist hF c).left ⟶ (compactFactor κ c).left :=
  (puncturedTwistι hF c).left ≫ compactFiniteMap c hF

instance compactInteriorMap_open : IsOpenImmersion (compactInteriorMap c hF) := by
  unfold compactInteriorMap
  infer_instance

@[reassoc]
theorem compactInteriorMap_proj :
    compactInteriorMap c hF ≫ (compactFactor κ c).hom =
      (puncturedTwist hF c).hom ≫ baseToWhole F := by
  rw [compactInteriorMap, Category.assoc, compactFiniteMap_proj, ← Category.assoc, Over.w]

theorem frameOpen_point_lift (F : R) (a : Fin (κ + 1))
    (x : (frameBase F).toScheme) (y : (V a).toScheme)
    (h : baseToWhole F x = ((projSpace κ).homOfLE (frameOpen_le (1 : R) a)) y) :
    ∃ u : (frameOpen F a).toScheme, ((projSpace κ).homOfLE (frameOpen_le F a)) u = x := by
  have hxy : x.val = y.val :=
    ((projSpace κ).homOfLE_apply (baseIntoWhole F) x).symm.trans
      ((congrArg Subtype.val h).trans ((projSpace κ).homOfLE_apply (frameOpen_le (1 : R) a) y))
  have hx : x.val ∈ frameOpen F a := by
    rw [frameOpen_eq]
    exact ⟨x.property, hxy.symm ▸ (show y.val ∈ Proj.basicOpen
      (homogeneousSubmodule (Fin (κ + 1)) ℂ) (X a) from (fullChart a) ▸ y.property)⟩
  exact ⟨⟨x.val, hx⟩, Subtype.ext ((projSpace κ).homOfLE_apply (frameOpen_le F a) _)⟩

/-- Above a fixed standard base chart, a point in the finite image has a
representative in the matching source chart. -/
theorem compactFiniteMap_local (a : Fin (κ + 1)) (x : (twistLine hF c).left)
    (p : space (compactBaseMap (V a))) (h : compactFiniteMap c hF x = compactChart c a p) :
    ∃ z : affineLine (frameOpen F a).toScheme, twistChart hF c a z = x ∧
      RelativeP1.chart (compactBaseMap (V a)) false (twistMap (chartToFull F a) 1 z) = p := by
  have hb := congrArg (compactFactor κ c).hom h
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, compactFiniteMap_proj,
    (compactChart_pullback c a).w, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hb
  obtain ⟨u, hu⟩ := frameOpen_point_lift F a _ _ hb
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (twistChart_isPullback hF c a) x u hu.symm
  refine ⟨z, hz, (compactChart c a).isOpenEmbedding.injective ?_⟩
  rw [← hz, ← Scheme.Hom.comp_apply, twistChart_compactFiniteMap] at h
  exact h

theorem finiteTwist_preimage (a : Fin (κ + 1)) :
    twistMap (chartToFull F a) 1 ⁻¹ᵁ puncturedLineOpen (V a).toScheme =
      puncturedLineOpen (frameOpen F a).toScheme := by
  rw [puncturedLineOpen, Scheme.preimage_basicOpen_top, twistMap, affineLineLift_coord,
    map_one, Units.val_one, one_mul]
  rfl

theorem compactChart_mem_interior (a : Fin (κ + 1)) (p : space (compactBaseMap (V a))) :
    compactChart c a p ∈ Set.range (compactInteriorMap c hF) ↔
      ∃ z : affineLine (V a).toScheme, RelativeP1.chart (compactBaseMap (V a)) false z = p ∧
        affineLineProj _ z ∈ Set.range (chartToFull F a) ∧ z ∈ puncturedLineOpen (V a).toScheme := by
  have hz : ∀ z : affineLine (frameOpen F a).toScheme,
      twistChart hF c a z ∈ Set.range (puncturedTwistι hF c).left ↔
      twistMap (chartToFull F a) 1 z ∈ puncturedLineOpen (V a).toScheme := by
    intro z
    rw [puncturedTwistι_range]
    change z ∈ ((twistAtlas hF c).chart a ⁻¹ᵁ (twistAtlas hF c).puncturedOpen) ↔
      z ∈ (twistMap (chartToFull F a) 1 ⁻¹ᵁ puncturedLineOpen (V a).toScheme)
    exact iff_of_eq (congrArg (fun U : (affineLine (frameOpen F a).toScheme).Opens => z ∈ U)
      (((twistAtlas hF c).chart_preimage_puncturedOpen a).trans
        (finiteTwist_preimage (F := F) a).symm))
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, he, hp⟩ := compactFiniteMap_local c hF a ((puncturedTwistι hF c).left x) p hx
    refine ⟨_, hp, ⟨affineLineProj _ z, ?_⟩, (hz z).mp ⟨x, he.symm⟩⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, twistMap_proj]
  · rintro ⟨z, rfl, ⟨u, hu⟩, hz'⟩
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (twistMap_isPullback (chartToFull F a) 1) z u hu.symm
    obtain ⟨x, hx⟩ := (hz w).mpr (hw.symm ▸ hz')
    refine ⟨x, ?_⟩
    change compactFiniteMap c hF ((puncturedTwistι hF c).left x) = _
    rw [hx, ← Scheme.Hom.comp_apply, twistChart_compactFiniteMap, Scheme.Hom.comp_apply, hw]
    rfl

theorem relativeChart_mem_opposite {W : Scheme.{0}} (b : W ⟶ RelativeP1.base) (i : Bool)
    (z : affineLine W) :
    RelativeP1.chart b i z ∈ Set.range (RelativeP1.chart b (!i)) ↔ z ∈ puncturedLineOpen W := by
  rw [RelativeP1.range_chart, ← RelativeP1.overlap_open b i]
  rfl

/-- The image over a base chart is exactly the locus over U between the two endpoints. -/
theorem compactChart_mem_both (a : Fin (κ + 1)) (p : space (compactBaseMap (V a))) :
    compactChart c a p ∈ Set.range (compactInteriorMap c hF) ↔
      proj (compactBaseMap (V a)) p ∈ Set.range (chartToFull F a) ∧
        ∀ i, p ∈ Set.range (RelativeP1.chart (compactBaseMap (V a)) i) := by
  rw [compactChart_mem_interior]
  constructor
  · rintro ⟨z, rfl, hz, hu⟩
    rw [← Scheme.Hom.comp_apply, RelativeP1.chart_proj]
    refine ⟨hz, ?_⟩
    rintro (_ | _)
    · exact ⟨z, rfl⟩
    · exact (relativeChart_mem_opposite _ false z).mpr hu
  · rintro ⟨hp, hi⟩
    obtain ⟨z, rfl⟩ := hi false
    rw [← Scheme.Hom.comp_apply, RelativeP1.chart_proj] at hp
    exact ⟨z, rfl, hp, (relativeChart_mem_opposite _ false z).mp (hi true)⟩

def compactSideEquation (a : Fin (κ + 1)) : Γ(affineLine (V a).toScheme, ⊤) :=
  (affineLineProj (V a).toScheme).appTop (standardChartEqSec hF a) *
    affineLineCoord (V a).toScheme

/-- On either side the interior is the principal open D(fₐ y). -/
theorem compactSide_preimage (a : Fin (κ + 1)) (i : Bool) :
    compactSide c a i ⁻¹ᵁ (compactInteriorMap c hF).opensRange =
      (affineLine (V a).toScheme).basicOpen (compactSideEquation hF a) := by
  rw [compactSideEquation, Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top]
  ext z
  change compactChart c a (RelativeP1.chart (compactBaseMap (V a)) i z) ∈
    Set.range (compactInteriorMap c hF) ↔
      affineLineProj _ z ∈ (V a).toScheme.basicOpen (standardChartEqSec hF a) ∧
        z ∈ puncturedLineOpen (V a).toScheme
  rw [compactChart_mem_both, ← Scheme.Hom.comp_apply, RelativeP1.chart_proj]
  have hr : Set.range (chartToFull F a) =
      ((V a).toScheme.basicOpen (standardChartEqSec hF a) : Set _) :=
    range_homOfLE_frameOpen_eq_basicOpen hF a
  rw [hr]
  refine and_congr Iff.rfl ⟨fun h => (relativeChart_mem_opposite _ i z).mp (h (!i)), ?_⟩
  intro hz j
  by_cases hji : j = i
  · subst j
    exact ⟨z, rfl⟩
  · have hj : j = !i := by cases i <;> cases j <;> simp_all
    rw [hj]
    exact (relativeChart_mem_opposite _ i z).mpr hz

def compactInteriorOpen : (compactFactor κ c).left.Opens := (compactInteriorMap c hF).opensRange

def compactInteriorIso :
    (puncturedTwist hF c).left ≅ (compactInteriorOpen c hF).toScheme :=
  IsOpenImmersion.isoOfRangeEq (compactInteriorMap c hF) (compactInteriorOpen c hF).ι
    (compactInteriorOpen c hF).range_ι.symm

@[reassoc]
theorem compactInteriorIso_ι :
    (compactInteriorIso c hF).hom ≫ (compactInteriorOpen c hF).ι = compactInteriorMap c hF :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def compactInteriorOver : Over (frameBase F).toScheme :=
  Over.mk ((compactInteriorIso c hF).inv ≫ (puncturedTwist hF c).hom)

def compactInteriorOverIso : puncturedTwist hF c ≅ compactInteriorOver c hF :=
  Over.isoMk (compactInteriorIso c hF) (by
    change _ ≫ (compactInteriorIso c hF).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc])

@[reassoc]
theorem compactInteriorOver_proj :
    (compactInteriorOver c hF).hom ≫ baseToWhole F =
      (compactInteriorOpen c hF).ι ≫ (compactFactor κ c).hom := by
  change ((compactInteriorIso c hF).inv ≫ _) ≫ _ = _
  rw [Category.assoc, ← compactInteriorMap_proj, ← compactInteriorIso_ι, Category.assoc,
    Iso.inv_hom_id_assoc]

section Coordinates

variable {T : Scheme.{0}} {a b : Fin (κ + 1)}

/-- Change the chart of the base without changing the side of the projective line. -/
theorem compactSide_transport (i : Bool) (x : T ⟶ affineLine (V b).toScheme)
    (t : T ⟶ (V a ⊓ V b).toScheme)
    (hx : x ≫ affineLineProj _ = t ≫ (projSpace κ).homOfLE inf_le_right) :
    affineLineLift (t ≫ (projSpace κ).homOfLE inf_le_left)
      (unitsMap t (weight i ((g).unit a b ^ c)) * x.appTop (affineLineCoord _)) ≫
        compactSide c a i = x ≫ compactSide c b i := by
  let p := affineLineLift t (x.appTop (affineLineCoord _))
  have h : p ≫ twistMap ((projSpace κ).homOfLE inf_le_right)
      (weight i ((g).on inf_le_right inf_le_right ^ c)) = x := by
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, hx, ← Category.assoc]
      exact congrArg (· ≫ _) (affineLineLift_proj _ _)
    · rw [comp_twistMap_coord, UnitCocycle.on_self, one_zpow,
        show weight i (1 : Γ((V a ⊓ V b).toScheme, ⊤)ˣ) = 1 by simp [weight],
        map_one, Units.val_one, one_mul]
      exact affineLineLift_coord _ _
  have he : (g).on (inf_le_left : V a ⊓ V b ≤ V a) inf_le_right = (g).unit a b := by
    rw [UnitCocycle.on, Scheme.homOfLE_rfl, unitsMap_id]
  have h' : p ≫ twistMap ((projSpace κ).homOfLE inf_le_left)
      (weight i ((g).on inf_le_left inf_le_right ^ c)) =
      affineLineLift (t ≫ (projSpace κ).homOfLE inf_le_left)
        (unitsMap t (weight i ((g).unit a b ^ c)) * x.appTop (affineLineCoord _)) := by
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, affineLineLift_proj, ← Category.assoc]
      exact congrArg (· ≫ _) (affineLineLift_proj _ _)
    · unfold p
      rw [comp_twistMap_coord, affineLineLift_proj, affineLineLift_coord, affineLineLift_coord, he]
  rw [← h', Category.assoc, compactSide_res, ← compactSide_res c inf_le_right inf_le_right,
    ← Category.assoc, h]

theorem compactSide_opposite_iff (i : Bool) {x y : T ⟶ affineLine (V a).toScheme}
    (hp : x ≫ affineLineProj _ = y ≫ affineLineProj _) :
    x ≫ compactSide c a i = y ≫ compactSide c a (!i) ↔
      x.appTop (affineLineCoord _) * y.appTop (affineLineCoord _) = 1 := by
  rw [compactSide, compactSide, ← Category.assoc, ← Category.assoc, cancel_mono]
  exact ⟨RelativeP1.overlap_mul _ i, RelativeP1.overlap_eq _ i hp⟩

/-- The original torus coordinate is the finite chart coordinate. -/
theorem compactInteriorMap_finite (a : Fin (κ + 1)) (m : T ⟶ (puncturedTwist hF c).left)
    (t : T ⟶ (frameOpen F a).toScheme)
    (h : m ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a) :
    m ≫ compactInteriorMap c hF =
      affineLineLift (t ≫ chartToFull F a) (puncturedTwistCoord hF c a m t h).val ≫
        compactSide c a false := by
  let A := twistAtlas hF c
  have hz : affineLineLift t (puncturedTwistCoord hF c a m t h).val ≫ twistChart hF c a =
      m ≫ (puncturedTwistι hF c).left := by
    exact (congrArg (A.linePoint a t) (A.puncturedCoord_val a m t h)).trans
      (A.linePoint_lineCoord _ _ _ _)
  rw [compactInteriorMap, ← Category.assoc, ← hz, Category.assoc,
    twistChart_compactFiniteMap, ← Category.assoc]
  congr 1
  apply affineLine_hom_ext
  · rw [Category.assoc, twistMap_proj, affineLineLift_proj_assoc, affineLineLift_proj]
  · rw [comp_twistMap_coord, map_one, Units.val_one, one_mul, affineLineLift_coord,
      affineLineLift_coord]

theorem compactInteriorMap_side (a : Fin (κ + 1)) (i : Bool)
    (m : T ⟶ (puncturedTwist hF c).left) (t : T ⟶ (frameOpen F a).toScheme)
    (h : m ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a) :
    m ≫ compactInteriorMap c hF =
      affineLineLift (t ≫ chartToFull F a) (weight i (puncturedTwistCoord hF c a m t h)).val ≫
        compactSide c a i := by
  cases i
  · exact compactInteriorMap_finite c hF a m t h
  · rw [compactInteriorMap_finite c hF a m t h]
    apply (compactSide_opposite_iff c false (by rw [affineLineLift_proj, affineLineLift_proj])).mpr
    rw [affineLineLift_coord, affineLineLift_coord]
    exact Units.mul_inv _

end Coordinates

section Ends

variable (κ)

theorem compactChart_exists (x : (compactFactor κ c).left) :
    ∃ (a : Fin (κ + 1)) (p : space (compactBaseMap (V a))), compactChart c a p = x := by
  obtain ⟨a, u, hu⟩ := (frameCover (1 : R)).exists_eq ((compactFactor κ c).hom x)
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback (compactChart_pullback c a) x u hu.symm
  exact ⟨a, p, hp⟩

def compactSideCover : (compactFactor κ c).left.OpenCover where
  I₀ := Fin (κ + 1) × Bool
  X ai := affineLine (V ai.1).toScheme
  f ai := compactSide c ai.1 ai.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨a, p, rfl⟩ := compactChart_exists κ c x
    obtain ⟨i, z, rfl⟩ := RelativeP1.exists_chart _ p
    exact ⟨(a, i), z, rfl⟩

variable {κ}

theorem compactEndpoint_res {W : (projSpace κ).Opens} {a b : Fin (κ + 1)}
    (ha : W ≤ V a) (hb : W ≤ V b) (i : Bool) :
    (projSpace κ).homOfLE hb ≫ endpoint (compactBaseMap (V b)) i ≫ compactChart c b =
      endpoint (compactBaseMap W) i ≫ compactPiece c ⟨W, a, ha⟩ := by
  rw [← compactPiece_res c (i := ⟨W, a, ha⟩) (j := FrameIndex.ofFrame V b) hb,
    endpoint_scale_assoc]
  rfl

theorem compactEndpoint_compatible (i : Bool) (a b : Fin (κ + 1)) :
    pullback.fst ((frameCover (1 : R)).f a) ((frameCover (1 : R)).f b) ≫
      endpoint (compactBaseMap (V a)) i ≫ compactChart c a =
    pullback.snd ((frameCover (1 : R)).f a) ((frameCover (1 : R)).f b) ≫
      endpoint (compactBaseMap (V b)) i ≫ compactChart c b := by
  let H := framePair_isPullback (1 : R) a b
  exact (H.isoPullback_inv_fst_assoc _).symm.trans
    ((congrArg (H.isoPullback.inv ≫ ·)
      ((compactEndpoint_res c (inf_le_left : V a ⊓ V b ≤ V a) inf_le_left i).trans
        (compactEndpoint_res c inf_le_left inf_le_right i).symm)).trans
          (H.isoPullback_inv_snd_assoc _))

variable (κ) in
/-- The two global sections, with false denoting zero and true denoting infinity. -/
def compactEndpoint (i : Bool) : (frameBase (1 : R)).toScheme ⟶ (compactFactor κ c).left :=
  (frameCover (1 : R)).glueMorphisms
    (fun a => endpoint (compactBaseMap (V a)) i ≫ compactChart c a)
    (compactEndpoint_compatible c i)

@[reassoc]
theorem compactEndpoint_chart (a : Fin (κ + 1)) (i : Bool) :
    (frameCover (1 : R)).f a ≫ compactEndpoint κ c i =
      endpoint (compactBaseMap (V a)) i ≫ compactChart c a :=
  (frameCover (1 : R)).ι_glueMorphisms _ _ a

@[reassoc]
theorem compactEndpoint_proj (i : Bool) :
    compactEndpoint κ c i ≫ (compactFactor κ c).hom = 𝟙 _ := by
  apply (frameCover (1 : R)).hom_ext
  intro a
  rw [← Category.assoc, compactEndpoint_chart c a, Category.comp_id]
  change Fin (κ + 1) at a
  change (endpoint (compactBaseMap (V a)) i ≫ compactChart c a) ≫
    (compactFactor κ c).hom = (projSpace κ).homOfLE (frameOpen_le (1 : R) a)
  rw [Category.assoc,
    (compactChart_pullback c a).w, ← Category.assoc, endpoint_proj, Category.id_comp]

theorem relativeEndpoint_compl {W : Scheme.{0}} (b : W ⟶ RelativeP1.base)
    (p : space b) (i : Bool) :
    p ∉ Set.range (endpoint b i) ↔ p ∈ Set.range (RelativeP1.chart b (!i)) := by
  constructor
  · intro hn
    obtain ⟨j, z, rfl⟩ := RelativeP1.exists_chart b p
    by_cases h : j = i
    · subst j
      apply (relativeChart_mem_opposite b i z).mpr
      by_contra hz
      have hm : z ∈ Set.range (zeroLine W) := by rw [zeroLine_range]; exact hz
      obtain ⟨x, rfl⟩ := hm
      exact hn ⟨x, rfl⟩
    · have hj : j = !i := by cases i <;> cases j <;> simp_all
      subst j
      exact ⟨z, rfl⟩
  · rintro hp ⟨x, rfl⟩
    have hm := (relativeChart_mem_opposite b i (zeroLine W x)).mp hp
    have hz : zeroLine W x ∈ Set.range (zeroLine W) := ⟨x, rfl⟩
    rw [zeroLine_range] at hz
    exact hz hm

theorem compactChart_mem_endpoint (a : Fin (κ + 1)) (i : Bool)
    (p : space (compactBaseMap (V a))) :
    compactChart c a p ∈ Set.range (compactEndpoint κ c i) ↔
      p ∈ Set.range (endpoint (compactBaseMap (V a)) i) := by
  have h (x : (V a).toScheme) :
      compactEndpoint κ c i (((projSpace κ).homOfLE (frameOpen_le (1 : R) a)) x) =
        compactChart c a (endpoint (compactBaseMap (V a)) i x) :=
    congrArg (fun f : (V a).toScheme ⟶ (compactFactor κ c).left => f x)
      (compactEndpoint_chart c a i)
  constructor
  · rintro ⟨u, hu⟩
    have hb : ((projSpace κ).homOfLE (frameOpen_le (1 : R) a))
        (proj (compactBaseMap (V a)) p) = u := by
      rw [← Scheme.Hom.comp_apply, ← (compactChart_pullback c a).w, Scheme.Hom.comp_apply,
        ← hu, ← Scheme.Hom.comp_apply, compactEndpoint_proj]
      rfl
    refine ⟨proj (compactBaseMap (V a)) p, (compactChart c a).isOpenEmbedding.injective ?_⟩
    exact (h _).symm.trans ((congrArg (compactEndpoint κ c i) hb).trans hu)
  · rintro ⟨x, rfl⟩
    exact ⟨_, h x⟩

/-- Intrinsic description of the interior as the restriction to U minus both sections. -/
theorem compactInterior_iff (x : (compactFactor κ c).left) :
    x ∈ compactInteriorOpen c hF ↔
      (compactFactor κ c).hom x ∈ Set.range (baseToWhole F) ∧
        ∀ i, x ∉ Set.range (compactEndpoint κ c i) := by
  obtain ⟨a, p, rfl⟩ := compactChart_exists κ c x
  change compactChart c a p ∈ Set.range (compactInteriorMap c hF) ↔ _
  rw [compactChart_mem_both, ← Scheme.Hom.comp_apply, (compactChart_pullback c a).w,
    Scheme.Hom.comp_apply]
  apply and_congr
  · generalize proj (compactBaseMap (V a)) p = y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(frameCover F).f a u, congrArg
        (fun f : (frameOpen F a).toScheme ⟶ (frameBase (1 : R)).toScheme => f u)
          (chartToFull_comp_cover F a).symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu⟩ := frameOpen_point_lift F a x y hx
      refine ⟨u, ((projSpace κ).homOfLE (frameOpen_le (1 : R) a)).isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : (frameOpen F a).toScheme ⟶ (frameBase (1 : R)).toScheme => f u)
        (chartToFull_comp_cover F a)).trans ((congrArg (baseToWhole F) hu).trans hx)
  · simp only [compactChart_mem_endpoint, relativeEndpoint_compl]
    exact ⟨fun h i => h (!i), fun h i => by simpa using h (!i)⟩

theorem compactEndpoints_disjoint :
    Disjoint (Set.range (compactEndpoint κ c false)) (Set.range (compactEndpoint κ c true)) := by
  apply Set.disjoint_left.mpr
  intro x h₀ h₁
  obtain ⟨a, p, rfl⟩ := compactChart_exists κ c x
  rw [compactChart_mem_endpoint] at h₀ h₁
  obtain ⟨u, rfl⟩ := h₀
  exact (relativeEndpoint_compl _ _ true).mpr ⟨zeroLine _ u, rfl⟩ h₁

theorem compactSide_isAffine (a : Fin (κ + 1)) :
    IsAffine (affineLine (V a).toScheme) := by
  have : IsAffine (V a).toScheme := frameOpen_isAffineOpen (wholeHom κ) a
  unfold affineLine
  infer_instance

end Ends

end LaurentCancellation
