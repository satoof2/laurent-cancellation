module

public import LaurentCancellation.ProjFrames
public import LaurentCancellation.PuncturedLine
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Gluing affine lines along a cocycle of units

Let `V a` be open subsets of a scheme `P` with union `U`, and let `g a b` be units on the
overlaps with `g a b * g b c = g a c`. For every integer `c` the affine lines over the `V a` glue
to a scheme over `U`, with `z a = g a b ^ c * z b` on the overlaps. The coordinates are arbitrary
global functions; the value zero is allowed. The last part applies this to the units `x b / x a` on
the open subset `D₊(F)` of projective space.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

/-! ### Affine lines and twisted maps -/

section Line

variable {T X Y Z : Scheme.{u}}

theorem appTop_comp_apply (f : T ⟶ X) (g : X ⟶ Y) (z : Γ(Y, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The map of affine lines over `f` that multiplies the coordinate by the unit `r`. -/
def twistMap (f : X ⟶ Y) (r : Γ(X, ⊤)ˣ) : affineLine X ⟶ affineLine Y :=
  affineLineLift (affineLineProj X ≫ f) (unitsMap (affineLineProj X) r * affineLineCoord X)

@[reassoc (attr := simp)]
theorem twistMap_proj (f : X ⟶ Y) (r : Γ(X, ⊤)ˣ) :
    twistMap f r ≫ affineLineProj Y = affineLineProj X ≫ f := affineLineLift_proj _ _

theorem comp_twistMap_coord (m : T ⟶ affineLine X) (f : X ⟶ Y) (r : Γ(X, ⊤)ˣ) :
    (m ≫ twistMap f r).appTop (affineLineCoord Y) =
      unitsMap (m ≫ affineLineProj X) r * m.appTop (affineLineCoord X) := by
  rw [appTop_comp_apply, twistMap, affineLineLift_coord, map_mul, unitsMap_comp]
  rfl

theorem twistMap_id (X : Scheme.{u}) : twistMap (𝟙 X) 1 = 𝟙 (affineLine X) := by
  apply affineLine_hom_ext
  · rw [twistMap_proj, Category.comp_id, Category.id_comp]
  · rw [twistMap, affineLineLift_coord, map_one, Units.val_one, one_mul]
    simp

@[reassoc]
theorem twistMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : Γ(X, ⊤)ˣ) (s : Γ(Y, ⊤)ˣ) :
    twistMap f r ≫ twistMap g s = twistMap (f ≫ g) (unitsMap f s * r) := by
  apply affineLine_hom_ext
  · rw [Category.assoc, twistMap_proj, twistMap_proj, twistMap_proj_assoc]
  · rw [comp_twistMap_coord, twistMap_proj, twistMap, affineLineLift_coord, twistMap,
      affineLineLift_coord, map_mul, Units.val_mul, unitsMap_comp, mul_assoc]

/-- Twisted maps are base changes of the projection. -/
theorem twistMap_isPullback (f : X ⟶ Y) (r : Γ(X, ⊤)ˣ) :
    IsPullback (twistMap f r) (affineLineProj X) (affineLineProj Y) f := by
  have h₁ : twistMap (𝟙 X) r ≫ twistMap (𝟙 X) r⁻¹ = 𝟙 _ := by
    rw [twistMap_comp, Category.comp_id, unitsMap_id, inv_mul_cancel, twistMap_id]
  have h₂ : twistMap (𝟙 X) r⁻¹ ≫ twistMap (𝟙 X) r = 𝟙 _ := by
    rw [twistMap_comp, Category.comp_id, unitsMap_id, mul_inv_cancel, twistMap_id]
  have : IsIso (twistMap (𝟙 X) r) := ⟨_, h₁, h₂⟩
  have e : AffineSpace.map PUnit f = twistMap f 1 := by
    apply affineLine_hom_ext
    · rw [twistMap_proj]
      exact AffineSpace.map_over f
    · rw [twistMap, affineLineLift_coord, map_one, Units.val_one, one_mul]
      exact AffineSpace.map_appTop_coord f _
  have h := (IsPullback.of_horiz_isIso ⟨twistMap_proj (𝟙 X) r⟩).paste_horiz
    (AffineSpace.isPullback_map (n := PUnit) f)
  rwa [e, twistMap_comp, Category.id_comp, map_one, one_mul] at h

theorem lift_isoPullback_inv {W : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hp : IsPullback fst snd f g) {p : T ⟶ X} {q : T ⟶ Y} (h : p ≫ f = q ≫ g) :
    pullback.lift p q h ≫ hp.isoPullback.inv = hp.lift p q h := by
  apply hp.hom_ext <;> simp

end Line

/-! ### Cocycles of units -/

/-- Units on the overlaps of a family of open subsets, multiplicative on triple overlaps. -/
structure UnitCocycle {P : Scheme.{u}} {I : Type u} (V : I → P.Opens) where
  unit : ∀ a b, Γ((V a ⊓ V b).toScheme, ⊤)ˣ
  cocycle : ∀ a b c,
    unitsMap (P.homOfLE (inf_le_left : V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)) (unit a b) *
      unitsMap (P.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)) (unit b c) =
    unitsMap (P.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)) (unit a c)

namespace UnitCocycle

variable {P : Scheme.{u}} {I : Type u} {V : I → P.Opens} (g : UnitCocycle V)

/-- The unit `g a b` on an open subset of `V a ⊓ V b`. -/
def on {W : P.Opens} {a b : I} (ha : W ≤ V a) (hb : W ≤ V b) : Γ(W.toScheme, ⊤)ˣ :=
  unitsMap (P.homOfLE (le_inf ha hb)) (g.unit a b)

theorem on_res {W W' : P.Opens} (h : W ≤ W') {a b : I} (ha : W' ≤ V a) (hb : W' ≤ V b) :
    unitsMap (P.homOfLE h) (g.on ha hb) = g.on (h.trans ha) (h.trans hb) := by
  unfold on
  rw [← unitsMap_comp, Scheme.homOfLE_homOfLE]

theorem on_mul {W : P.Opens} {a b c : I} (ha : W ≤ V a) (hb : W ≤ V b) (hc : W ≤ V c) :
    g.on ha hb * g.on hb hc = g.on ha hc := by
  have h := congrArg (unitsMap (P.homOfLE (le_inf (le_inf ha hb) hc))) (g.cocycle a b c)
  simpa only [on, map_mul, ← unitsMap_comp, Scheme.homOfLE_homOfLE] using h

@[simp] theorem on_self {W : P.Opens} {a : I} (ha ha' : W ≤ V a) : g.on ha ha' = 1 :=
  mul_eq_left.mp (g.on_mul ha ha ha)

theorem on_inv {W : P.Opens} {a b : I} (ha : W ≤ V a) (hb : W ≤ V b) :
    (g.on ha hb)⁻¹ = g.on hb ha :=
  inv_eq_of_mul_eq_one_right (by rw [on_mul, on_self])

end UnitCocycle

/-! ### The directed refinement -/

/-- An open subset together with a member of the family containing it. -/
structure FrameIndex {P : Scheme.{u}} {I : Type u} (V : I → P.Opens) where
  W : P.Opens
  a : I
  le : W ≤ V a

section Refinement

variable {P : Scheme.{u}} {I : Type u} {V : I → P.Opens}

/-- The order is inclusion of the open subsets; the chosen members are ignored. -/
instance : Preorder (FrameIndex V) := Preorder.lift FrameIndex.W

/-- The index of a member of the family. -/
abbrev FrameIndex.ofFrame (V : I → P.Opens) (a : I) : FrameIndex V := ⟨V a, a, le_rfl⟩

variable {U : P.Opens} (hU : (⨆ a, V a) = U)

include hU in
theorem FrameIndex.le_base (i : FrameIndex V) : i.W ≤ U :=
  i.le.trans ((le_iSup V i.a).trans_eq hU)

/-- The cover of `U` by all open subsets contained in some `V a`. -/
def frameRefinement : U.toScheme.OpenCover where
  I₀ := FrameIndex V
  X i := i.W.toScheme
  f i := P.homOfLE (FrameIndex.le_base hU i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_, inferInstance⟩
    have hy : y.val ∈ ⨆ a, V a := hU.symm ▸ y.property
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    exact ⟨FrameIndex.ofFrame V a, ⟨y.val, ha⟩, Subtype.ext (by simp)⟩

instance : Category (frameRefinement hU).I₀ := inferInstanceAs (Category (FrameIndex V))

instance : Quiver.IsThin (frameRefinement hU).I₀ := inferInstanceAs (Quiver.IsThin (FrameIndex V))

instance : Small.{u} (frameRefinement hU).I₀ := inferInstanceAs (Small.{u} (FrameIndex V))

theorem FrameIndex.le_of_hom {i j : FrameIndex V} (h : i ⟶ j) : i.W ≤ j.W := leOfHom h

/-- Every point of an overlap comes from the intersection with the frame of the first member. -/
theorem frameRefinement_directed {i j : FrameIndex V}
    (x : (pullback (P.homOfLE (FrameIndex.le_base hU i)) (P.homOfLE (FrameIndex.le_base hU j)) :
      Scheme.{u})) :
    ∃ (k : FrameIndex V) (hi : k ⟶ i) (hj : k ⟶ j) (y : k.W.toScheme),
      pullback.lift (P.homOfLE (FrameIndex.le_of_hom hi)) (P.homOfLE (FrameIndex.le_of_hom hj))
        ((P.homOfLE_homOfLE _ _).trans (P.homOfLE_homOfLE _ _).symm) y = x := by
  have hp := isPullback_opens_inf_le (FrameIndex.le_base hU i) (FrameIndex.le_base hU j)
  refine ⟨⟨i.W ⊓ j.W, i.a, inf_le_left.trans i.le⟩, homOfLE (inf_le_left : i.W ⊓ j.W ≤ i.W),
    homOfLE (inf_le_right : i.W ⊓ j.W ≤ j.W), hp.isoPullback.inv x, ?_⟩
  have e : pullback.lift (P.homOfLE (inf_le_left : i.W ⊓ j.W ≤ i.W))
      (P.homOfLE (inf_le_right : i.W ⊓ j.W ≤ j.W)) hp.w = hp.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  refine (congrArg (fun f => f (hp.isoPullback.inv x)) e).trans ?_
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

instance : (frameRefinement hU).LocallyDirected where
  trans h := P.homOfLE (FrameIndex.le_of_hom h)
  trans_id _ := P.homOfLE_rfl _
  trans_comp _ _ := (P.homOfLE_homOfLE _ _).symm
  w {_ j} h := P.homOfLE_homOfLE (FrameIndex.le_of_hom h) (FrameIndex.le_base hU j)
  directed x := frameRefinement_directed hU x
  property_trans h := inferInstanceAs (IsOpenImmersion (P.homOfLE (FrameIndex.le_of_hom h)))

end Refinement

/-! ### The glued line -/

section Glue

variable {P : Scheme.{u}} {I : Type u} {V : I → P.Opens} (g : UnitCocycle V) (c : ℤ)

/-- The affine lines over the refinement, with coordinate changes `z b = g b a ^ c * z a`. -/
def lineDiagram : FrameIndex V ⥤ Scheme.{u} where
  obj i := affineLine i.W.toScheme
  map {i j} h := twistMap (P.homOfLE (FrameIndex.le_of_hom h))
    (g.on ((FrameIndex.le_of_hom h).trans j.le) i.le ^ c)
  map_id i := by
    rw [UnitCocycle.on_self, one_zpow, P.homOfLE_rfl, twistMap_id]
  map_comp {i j k} h h' := by
    rw [twistMap_comp, map_zpow, UnitCocycle.on_res, ← mul_zpow, UnitCocycle.on_mul,
      P.homOfLE_homOfLE]

variable {U : P.Opens} (hU : (⨆ a, V a) = U)

/-- The relative gluing datum of the twisted line. -/
def lineRelativeData : (frameRefinement hU).RelativeGluingData where
  functor := lineDiagram g c
  natTrans :=
    { app i := affineLineProj (FrameIndex.W i).toScheme
      naturality _ _ h := twistMap_proj (P.homOfLE (FrameIndex.le_of_hom h)) _ }
  equifibered _ _ _ := twistMap_isPullback _ _

/-- The total space of the twisted line. -/
def lineTotal : Scheme.{u} := (lineRelativeData g c hU).glued

/-- The projection of the twisted line to the base. -/
def lineProj : lineTotal g c hU ⟶ U.toScheme := (lineRelativeData g c hU).toBase

/-- The inclusion of the line over an open subset with a chosen frame. -/
def linePiece (i : FrameIndex V) : affineLine i.W.toScheme ⟶ lineTotal g c hU :=
  colimit.ι (lineRelativeData g c hU).functor i

theorem linePiece_isPullback (i : FrameIndex V) :
    IsPullback (linePiece g c hU i) (affineLineProj i.W.toScheme) (lineProj g c hU)
      (P.homOfLE (FrameIndex.le_base hU i)) :=
  ((lineRelativeData g c hU).isPullback_natTrans_ι_toBase i).flip

@[reassoc]
theorem lineDiagram_piece {i j : FrameIndex V} (h : i.W ≤ j.W) :
    twistMap (P.homOfLE h) (g.on (h.trans j.le) i.le ^ c) ≫ linePiece g c hU j =
      linePiece g c hU i :=
  colimit.w (lineRelativeData g c hU).functor (homOfLE (X := FrameIndex V) h)

/-- The chart of the twisted line over `V a`. -/
def lineChart (a : I) : affineLine (V a).toScheme ⟶ lineTotal g c hU :=
  linePiece g c hU (FrameIndex.ofFrame V a)

/-- Over an open subset with frame `a`, the chart of the frame `d` is the piece of the frame `a`
after the change of coordinates `z d = g d a ^ c * z a`. -/
@[reassoc]
theorem twistMap_lineChart {W : P.Opens} {a d : I} (hd : W ≤ V d) (ha : W ≤ V a) :
    twistMap (P.homOfLE hd) (g.on hd ha ^ c) ≫ lineChart g c hU d =
      linePiece g c hU ⟨W, a, ha⟩ :=
  lineDiagram_piece g c hU (i := ⟨W, a, ha⟩) (j := FrameIndex.ofFrame V d) hd

include hU in
theorem frame_le_base (a : I) : V a ≤ U := (le_iSup V a).trans_eq hU

/-- The cover of `U` by the members of the family. -/
@[simps! I₀ X f]
def frameFamilyCover : U.toScheme.OpenCover where
  I₀ := I
  X a := (V a).toScheme
  f a := P.homOfLE (frame_le_base hU a)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_, inferInstance⟩
    have hy : y.val ∈ ⨆ a, V a := hU.symm ▸ y.property
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    exact ⟨a, ⟨y.val, ha⟩, Subtype.ext (by simp)⟩

/-- The unit `g a b` on the fibre product of two members of the cover. -/
def overlapUnit (a b : I) :
    Γ(pullback ((frameFamilyCover hU).f a) ((frameFamilyCover hU).f b), ⊤)ˣ :=
  unitsMap (isPullback_opens_inf_le (frame_le_base hU a) (frame_le_base hU b)).isoPullback.inv
    (g.unit a b)

/-- The chart is the full preimage of `V a`. -/
theorem lineChart_isPullback (a : I) :
    IsPullback (lineChart g c hU a) (affineLineProj (V a).toScheme) (lineProj g c hU)
      (P.homOfLE (frame_le_base hU a)) :=
  linePiece_isPullback g c hU (FrameIndex.ofFrame V a)

@[reassoc]
theorem lineChart_proj (a : I) : lineChart g c hU a ≫ lineProj g c hU =
    affineLineProj (V a).toScheme ≫ P.homOfLE (frame_le_base hU a) :=
  (lineChart_isPullback g c hU a).w

instance (a : I) : IsOpenImmersion (lineChart g c hU a) :=
  MorphismProperty.of_isPullback (lineChart_isPullback g c hU a).flip inferInstance

/-- The charts over the `V a` cover the twisted line. -/
@[simps! I₀ X f]
def lineCover : (lineTotal g c hU).OpenCover where
  I₀ := I
  X a := affineLine (V a).toScheme
  f := lineChart g c hU
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_, inferInstance⟩
    have hy : (lineProj g c hU y).val ∈ ⨆ a, V a := hU.symm ▸ (lineProj g c hU y).property
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback (lineChart_isPullback g c hU a) y
      ⟨(lineProj g c hU y).val, ha⟩ (Subtype.ext (by simp))
    exact ⟨a, x, hx⟩

/-! ### Overlaps -/

variable {g c hU} {T : Scheme.{u}} {a b : I}

/-- Two points of the charts over a common point of the overlap agree in the twisted line exactly
if their coordinates satisfy `z a = g a b ^ c * z b`. -/
theorem lineChart_eq_iff {m : T ⟶ affineLine (V a).toScheme} {n : T ⟶ affineLine (V b).toScheme}
    {t : T ⟶ (V a ⊓ V b).toScheme}
    (hm : m ≫ affineLineProj _ = t ≫ P.homOfLE inf_le_left)
    (hn : n ≫ affineLineProj _ = t ≫ P.homOfLE inf_le_right) :
    m ≫ lineChart g c hU a = n ≫ lineChart g c hU b ↔
      m.appTop (affineLineCoord _) =
        (unitsMap t (g.unit a b) ^ c : Γ(T, ⊤)ˣ) * n.appTop (affineLineCoord _) := by
  let p : T ⟶ affineLine (V a ⊓ V b).toScheme := affineLineLift t (m.appTop (affineLineCoord _))
  have ha : p ≫ twistMap (P.homOfLE inf_le_left) (g.on inf_le_left inf_le_left ^ c) = m := by
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, affineLineLift_proj_assoc, hm]
    · rw [comp_twistMap_coord, UnitCocycle.on_self, one_zpow, map_one, Units.val_one, one_mul,
        affineLineLift_coord]
  have hg : g.on (inf_le_right : V a ⊓ V b ≤ V b) inf_le_left = (g.unit a b)⁻¹ := by
    rw [← UnitCocycle.on_inv, UnitCocycle.on, P.homOfLE_rfl, unitsMap_id]
  have hb : (p ≫ twistMap (P.homOfLE inf_le_right) (g.on inf_le_right inf_le_left ^ c)).appTop
      (affineLineCoord _) =
        ((unitsMap t (g.unit a b) ^ c)⁻¹ : Γ(T, ⊤)ˣ) * m.appTop (affineLineCoord _) := by
    rw [comp_twistMap_coord, affineLineLift_proj, affineLineLift_coord, hg, map_zpow, map_inv,
      inv_zpow]
  have key : m ≫ lineChart g c hU a =
      (p ≫ twistMap (P.homOfLE inf_le_right) (g.on inf_le_right inf_le_left ^ c)) ≫
        lineChart g c hU b := by
    rw [← ha, Category.assoc, Category.assoc, twistMap_lineChart, twistMap_lineChart]
  rw [key, cancel_mono, ← Units.inv_mul_eq_iff_eq_mul, ← hb]
  refine ⟨fun h => by rw [h], fun h => affineLine_hom_ext ?_ h⟩
  rw [Category.assoc, twistMap_proj, affineLineLift_proj_assoc, hn]

/-- The coordinate change on the overlap of two charts, as an equality of functions. -/
theorem lineChart_change_iff {m : T ⟶ affineLine (V a).toScheme}
    {n : T ⟶ affineLine (V b).toScheme}
    (h : (m ≫ affineLineProj _) ≫ (frameFamilyCover hU).f a =
      (n ≫ affineLineProj _) ≫ (frameFamilyCover hU).f b) :
    m ≫ lineChart g c hU a = n ≫ lineChart g c hU b ↔
      m.appTop (affineLineCoord _) =
        (unitsMap (pullback.lift _ _ h) (overlapUnit g hU a b ^ c) : Γ(T, ⊤)) *
          n.appTop (affineLineCoord _) := by
  have hp := isPullback_opens_inf_le (frame_le_base hU a) (frame_le_base hU b)
  have key : unitsMap (pullback.lift _ _ h) (overlapUnit g hU a b ^ c) =
      unitsMap (hp.lift _ _ h) (g.unit a b) ^ c :=
    (map_zpow _ _ _).trans (congrArg (· ^ c) ((unitsMap_comp _ _ _).symm.trans
      (congrArg (unitsMap · (g.unit a b)) (lift_isoPullback_inv hp h))))
  exact (lineChart_eq_iff (hp.lift_fst _ _ h).symm (hp.lift_snd _ _ h).symm).trans
    (Eq.to_iff (congrArg (fun r : Γ(T, ⊤)ˣ => m.appTop (affineLineCoord _) =
      (r : Γ(T, ⊤)) * n.appTop (affineLineCoord _)) key.symm))

/-- Points of two charts with the same image lie over a point of the overlap. -/
theorem exists_overlap_of_lineChart_eq {m : T ⟶ affineLine (V a).toScheme}
    {n : T ⟶ affineLine (V b).toScheme} (h : m ≫ lineChart g c hU a = n ≫ lineChart g c hU b) :
    ∃ t : T ⟶ (V a ⊓ V b).toScheme, m ≫ affineLineProj _ = t ≫ P.homOfLE inf_le_left ∧
      n ≫ affineLineProj _ = t ≫ P.homOfLE inf_le_right := by
  have hp := isPullback_opens_inf_le (frame_le_base hU a) (frame_le_base hU b)
  have e : (m ≫ affineLineProj _) ≫ P.homOfLE (frame_le_base hU a) =
      (n ≫ affineLineProj _) ≫ P.homOfLE (frame_le_base hU b) := by
    rw [Category.assoc, ← lineChart_proj g c hU, reassoc_of% h, lineChart_proj, Category.assoc]
  exact ⟨hp.lift _ _ e, (hp.lift_fst _ _ e).symm, (hp.lift_snd _ _ e).symm⟩

end Glue

/-! ### The twisted line over a basic open subset of projective space -/

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

/-- The units `g a b = x b / x a` on the overlaps of the open subsets `D₊(F * x a)`. -/
def frameCocycle (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) :
    UnitCocycle (frameOpen F) where
  unit _ _ := frameTop _ (frameGOn hF inf_le_left inf_le_right)
  cocycle _ _ _ := by
    simp only [unitsMap, ← frameTop_secRes, secRes_frameGOn, ← map_mul, frame_cocycle_on]

theorem frameCocycle_on (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    {W : (projSpace κ).Opens} {a b : Fin (κ + 1)} (ha : W ≤ frameOpen F a)
    (hb : W ≤ frameOpen F b) :
    (frameCocycle hF).on ha hb = frameTop W (frameGOn hF ha hb) := by
  simp only [UnitCocycle.on, frameCocycle, unitsMap, ← frameTop_secRes, secRes_frameGOn]

theorem frameFamilyCover_frameOpen (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    frameFamilyCover (frameOpen_iSup F) = frameCover F := rfl

/-- The line over `D₊(F)` with coordinate changes `z a = (x b / x a) ^ c * z b`. -/
def twistLine (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (c : ℤ) :
    Over (frameBase F).toScheme :=
  Over.mk (lineProj (frameCocycle hF) c (frameOpen_iSup F))

/-- The chart of the twisted line over `D₊(F * x a)`. -/
def twistChart (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (c : ℤ)
    (a : Fin (κ + 1)) : affineLine (frameOpen F a).toScheme ⟶ (twistLine hF c).left :=
  lineChart (frameCocycle hF) c (frameOpen_iSup F) a

theorem twistChart_isPullback (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (c : ℤ) (a : Fin (κ + 1)) :
    IsPullback (twistChart hF c a) (affineLineProj (frameOpen F a).toScheme) (twistLine hF c).hom
      ((frameCover F).f a) :=
  lineChart_isPullback (frameCocycle hF) c (frameOpen_iSup F) a

/-- The unit `x b / x a` on the fibre product of two members of the cover. -/
def frameOverlapUnit (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (a b : Fin (κ + 1)) : Γ(pullback ((frameCover F).f a) ((frameCover F).f b), ⊤)ˣ :=
  unitsMap (framePair_isPullback F a b).isoPullback.inv
    (frameTop _ (frameGOn hF inf_le_left inf_le_right))

/-- Points of two charts agree exactly if their coordinates satisfy
`z a = (x b / x a) ^ c * z b`. -/
theorem twistChart_change_iff (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (c : ℤ) (a b : Fin (κ + 1)) {T : Scheme.{0}} {m : T ⟶ affineLine (frameOpen F a).toScheme}
    {n : T ⟶ affineLine (frameOpen F b).toScheme}
    (h : (m ≫ affineLineProj _) ≫ (frameCover F).f a =
      (n ≫ affineLineProj _) ≫ (frameCover F).f b) :
    m ≫ twistChart hF c a = n ≫ twistChart hF c b ↔
      m.appTop (affineLineCoord _) =
        (unitsMap (pullback.lift _ _ h) (frameOverlapUnit hF a b ^ c) : Γ(T, ⊤)) *
          n.appTop (affineLineCoord _) :=
  lineChart_change_iff (g := frameCocycle hF) (hU := frameOpen_iSup F) h

end Projective

end LaurentCancellation
