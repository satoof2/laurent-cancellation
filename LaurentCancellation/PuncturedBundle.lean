module

public import LaurentCancellation.LineGluing
public import LaurentCancellation.TwistFrames
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The complement of the zero section of a line bundle

A `LineAtlas` on `L` over `U` presents `L` over the members of an open cover as affine lines whose
coordinates satisfy `z a = g a b * z b` on overlaps, for given units `g a b`. Such an `L`
represents the families of functions with this transition rule. The complement of its zero section
is open, and over every member of the cover it is the split torus with the same transition units.

The last part applies this to the lines `twistLine hF c` over the open subset `D₊(F)` of projective
space. They represent the sections of `𝒪(c)` defined by the standard frames.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

theorem unitsMap_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (v : Γ(Y, ⊤)ˣ) :
    unitsMap f v = unitsMap f' v := by rw [h]

theorem comp_affineLineLift {S V W : Scheme.{u}} (k : W ⟶ V) (f : V ⟶ S) (z : Γ(V, ⊤)) :
    k ≫ affineLineLift f z = affineLineLift (k ≫ f) (k.appTop z) := by
  apply affineLine_hom_ext
  · rw [Category.assoc, affineLineLift_proj, affineLineLift_proj]
  · rw [affineLineLift_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      affineLineLift_coord]

variable {U : Scheme.{u}}

/-- Charts of a line bundle `L` over the members of an open cover, with transition units `g`. -/
structure LineAtlas (𝒰 : Scheme.OpenCover.{v} U) (L : Over U)
    (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ) where
  /-- The affine line over a member of the cover. -/
  chart : ∀ a, affineLine (𝒰.X a) ⟶ L.left
  /-- Every chart is the full inverse image of a member of the cover. -/
  isPullback : ∀ a, IsPullback (chart a) (affineLineProj (𝒰.X a)) L.hom (𝒰.f a)
  /-- Two coordinates of one point differ by the transition unit. -/
  change : ∀ (a b) {W : Scheme.{u}} (p : W ⟶ affineLine (𝒰.X a)) (q : W ⟶ affineLine (𝒰.X b))
    (h : (p ≫ affineLineProj _) ≫ 𝒰.f a = (q ≫ affineLineProj _) ≫ 𝒰.f b),
    p ≫ chart a = q ≫ chart b →
      p.appTop (affineLineCoord _) =
        (unitsMap (pullback.lift _ _ h) (g a b) : Γ(W, ⊤)) * q.appTop (affineLineCoord _)

namespace LineAtlas

variable {𝒰 : Scheme.OpenCover.{v} U} {L : Over U}
  {g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ} (A : LineAtlas 𝒰 L g)

/-! ### Coordinates of points -/

section Coordinates

variable {W W' : Scheme.{u}}

/-- The coordinate in the frame `a` of a point of `L` lying over `t : W ⟶ 𝒰.X a`. -/
def lineCoord (a : 𝒰.I₀) (m : W ⟶ L.left) (t : W ⟶ 𝒰.X a) (h : m ≫ L.hom = t ≫ 𝒰.f a) :
    Γ(W, ⊤) := ((A.isPullback a).lift m t h).appTop (affineLineCoord _)

/-- The point over `t : W ⟶ 𝒰.X a` with a given coordinate. -/
def linePoint (a : 𝒰.I₀) (t : W ⟶ 𝒰.X a) (z : Γ(W, ⊤)) : W ⟶ L.left :=
  affineLineLift t z ≫ A.chart a

theorem linePoint_hom (a : 𝒰.I₀) (t : W ⟶ 𝒰.X a) (z : Γ(W, ⊤)) :
    A.linePoint a t z ≫ L.hom = t ≫ 𝒰.f a := by
  rw [linePoint, Category.assoc, (A.isPullback a).w, affineLineLift_proj_assoc]

theorem comp_linePoint (a : 𝒰.I₀) (k : W' ⟶ W) (t : W ⟶ 𝒰.X a) (z : Γ(W, ⊤)) :
    k ≫ A.linePoint a t z = A.linePoint a (k ≫ t) (k.appTop z) := by
  rw [linePoint, ← Category.assoc, comp_affineLineLift, linePoint]

theorem lineCoord_congr (a : 𝒰.I₀) {m m' : W ⟶ L.left} {t t' : W ⟶ 𝒰.X a} (hm : m = m')
    (ht : t = t') (h : m ≫ L.hom = t ≫ 𝒰.f a) (h' : m' ≫ L.hom = t' ≫ 𝒰.f a) :
    A.lineCoord a m t h = A.lineCoord a m' t' h' := by
  subst hm ht
  rfl

theorem lift_eq (a : 𝒰.I₀) (m : W ⟶ L.left) (t : W ⟶ 𝒰.X a) (h : m ≫ L.hom = t ≫ 𝒰.f a) :
    (A.isPullback a).lift m t h = affineLineLift t (A.lineCoord a m t h) := by
  apply affineLine_hom_ext
  · rw [IsPullback.lift_snd, affineLineLift_proj]
  · rw [affineLineLift_coord, lineCoord]

@[simp] theorem linePoint_lineCoord (a : 𝒰.I₀) (m : W ⟶ L.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ L.hom = t ≫ 𝒰.f a) : A.linePoint a t (A.lineCoord a m t h) = m := by
  rw [linePoint, ← lift_eq, IsPullback.lift_fst]

@[simp] theorem lineCoord_linePoint (a : 𝒰.I₀) (t : W ⟶ 𝒰.X a) (z : Γ(W, ⊤))
    (h : A.linePoint a t z ≫ L.hom = t ≫ 𝒰.f a) :
    A.lineCoord a (A.linePoint a t z) t h = z := by
  have e : (A.isPullback a).lift (A.linePoint a t z) t h = affineLineLift t z := by
    apply (A.isPullback a).hom_ext
    · rw [IsPullback.lift_fst, linePoint]
    · rw [IsPullback.lift_snd, affineLineLift_proj]
  rw [lineCoord, e, affineLineLift_coord]

theorem lineCoord_injective (a : 𝒰.I₀) {m n : W ⟶ L.left} {t : W ⟶ 𝒰.X a}
    {hm : m ≫ L.hom = t ≫ 𝒰.f a} {hn : n ≫ L.hom = t ≫ 𝒰.f a}
    (h : A.lineCoord a m t hm = A.lineCoord a n t hn) : m = n := by
  rw [← A.linePoint_lineCoord a m t hm, h, linePoint_lineCoord]

theorem lineCoord_comp (a : 𝒰.I₀) (k : W' ⟶ W) (m : W ⟶ L.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ L.hom = t ≫ 𝒰.f a) (h' : (k ≫ m) ≫ L.hom = (k ≫ t) ≫ 𝒰.f a) :
    A.lineCoord a (k ≫ m) (k ≫ t) h' = k.appTop (A.lineCoord a m t h) := by
  have e : k ≫ m = A.linePoint a (k ≫ t) (k.appTop (A.lineCoord a m t h)) := by
    rw [← comp_linePoint, linePoint_lineCoord]
  exact (A.lineCoord_congr a e rfl h' (A.linePoint_hom _ _ _)).trans
    (A.lineCoord_linePoint _ _ _ _)

/-- The change of coordinates `z a = g a b * z b`. -/
theorem lineCoord_change (a b : 𝒰.I₀) (m : W ⟶ L.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (hs : m ≫ L.hom = s ≫ 𝒰.f a) (ht : m ≫ L.hom = t ≫ 𝒰.f b) :
    A.lineCoord a m s hs =
      (unitsMap (pullback.lift s t (hs.symm.trans ht)) (g a b) : Γ(W, ⊤)) *
        A.lineCoord b m t ht := by
  have e₁ := (A.isPullback a).lift_snd m s hs
  have e₂ := (A.isPullback b).lift_snd m t ht
  have h := A.change a b ((A.isPullback a).lift m s hs) ((A.isPullback b).lift m t ht)
    (by rw [e₁, e₂, ← hs, ht]) (by rw [IsPullback.lift_fst, IsPullback.lift_fst])
  refine h.trans ?_
  congr 2
  apply unitsMap_congr
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst, e₁]
  · rw [pullback.lift_snd, pullback.lift_snd, e₂]

/-- Coordinates related by the transition unit describe the same point. -/
theorem linePoint_eq (a b : 𝒰.I₀) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (h : s ≫ 𝒰.f a = t ≫ 𝒰.f b) {x y : Γ(W, ⊤)}
    (e : x = (unitsMap (pullback.lift s t h) (g a b) : Γ(W, ⊤)) * y) :
    A.linePoint a s x = A.linePoint b t y := by
  have ht := A.linePoint_hom b t y
  apply A.lineCoord_injective a (t := s) (hm := A.linePoint_hom a s x) (hn := by rw [ht, h])
  rw [lineCoord_linePoint, A.lineCoord_change a b _ s t (by rw [ht, h]) ht, lineCoord_linePoint, e]

end Coordinates

/-! ### Morphisms to the line bundle -/

section Sections

/-- Families of functions on the pullback of the cover to `T` that satisfy `z a = g a b * z b` on
overlaps. -/
def Sections (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ) (T : Over U) : Type _ :=
  {z : ∀ a, Γ(pullback T.hom (𝒰.f a), ⊤) //
    ∀ (a b) {W : Scheme.{u}} (k : W ⟶ T.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
      (hs : k ≫ T.hom = s ≫ 𝒰.f a) (ht : k ≫ T.hom = t ≫ 𝒰.f b),
      (pullback.lift k s hs).appTop (z a) =
        (unitsMap (pullback.lift s t (hs.symm.trans ht)) (g a b) : Γ(W, ⊤)) *
          (pullback.lift k t ht).appTop (z b)}

theorem piece_hom {T : Over U} (m : T ⟶ L) (a : 𝒰.I₀) :
    (pullback.fst T.hom (𝒰.f a) ≫ m.left) ≫ L.hom = pullback.snd T.hom (𝒰.f a) ≫ 𝒰.f a := by
  rw [Category.assoc, Over.w, pullback.condition]

/-- The coordinates of a morphism to `L` on the pieces of the source. -/
def toSections {T : Over U} (m : T ⟶ L) : Sections g T :=
  ⟨fun a => A.lineCoord a (pullback.fst T.hom (𝒰.f a) ≫ m.left) (pullback.snd _ _)
    (piece_hom m a), by
    intro a b W k s t hs ht
    have key : ∀ (c : 𝒰.I₀) (r : W ⟶ 𝒰.X c) (hr : k ≫ T.hom = r ≫ 𝒰.f c),
        (pullback.lift k r hr).appTop (A.lineCoord c (pullback.fst T.hom (𝒰.f c) ≫ m.left)
          (pullback.snd _ _) (piece_hom m c)) =
        A.lineCoord c (k ≫ m.left) r (by rw [Category.assoc, Over.w, hr]) := by
      intro c r hr
      rw [← A.lineCoord_comp c _ _ _ _ (by rw [Category.assoc, piece_hom, Category.assoc])]
      exact A.lineCoord_congr c (by rw [← Category.assoc, pullback.lift_fst])
        (pullback.lift_snd _ _ _) _ _
    rw [key a s hs, key b t ht]
    exact A.lineCoord_change a b _ s t _ _⟩

variable {T : Over U}

/-- The local morphism with coordinate `z a`. -/
def piece (z : Sections g T) (a : 𝒰.I₀) : pullback T.hom (𝒰.f a) ⟶ L.left :=
  A.linePoint a (pullback.snd _ _) (z.1 a)

theorem piece_overlap (z : Sections g T) (a b : 𝒰.I₀) :
    pullback.fst (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b)) ≫ A.piece z a =
      pullback.snd (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b)) ≫ A.piece z b := by
  let p := pullback.fst (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b))
  let q := pullback.snd (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b))
  have hpq : p ≫ pullback.fst _ _ = q ≫ pullback.fst _ _ := pullback.condition
  have hs : (p ≫ pullback.fst _ _) ≫ T.hom = (p ≫ pullback.snd _ _) ≫ 𝒰.f a := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have ht : (p ≫ pullback.fst _ _) ≫ T.hom = (q ≫ pullback.snd _ _) ≫ 𝒰.f b := by
    rw [hpq, Category.assoc, pullback.condition, Category.assoc]
  have h := z.2 a b (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _) (q ≫ pullback.snd _ _) hs ht
  have hp : pullback.lift (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _) hs = p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  have hq : pullback.lift (p ≫ pullback.fst _ _) (q ≫ pullback.snd _ _) ht = q := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hpq]
    · rw [pullback.lift_snd]
  rw [hp, hq] at h
  exact (A.comp_linePoint a p _ _).trans
    ((A.linePoint_eq a b _ _ (hs.symm.trans ht) h).trans (A.comp_linePoint b q _ _).symm)

/-- The underlying morphism glued from local coordinates. -/
def ofSectionsLeft (z : Sections g T) : T.left ⟶ L.left :=
  Scheme.Cover.glueMorphisms (𝒰.pullback₁ T.hom) (A.piece z) (fun a b => A.piece_overlap z a b)

theorem fst_ofSectionsLeft (z : Sections g T) (a : 𝒰.I₀) :
    pullback.fst T.hom (𝒰.f a) ≫ A.ofSectionsLeft z = A.piece z a :=
  Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ T.hom) (A.piece z)
    (fun a b => A.piece_overlap z a b) a

/-- The morphism to `L` with given local coordinates. -/
def ofSections (z : Sections g T) : T ⟶ L :=
  Over.homMk (A.ofSectionsLeft z) (by
    have key : ∀ a : 𝒰.I₀, pullback.fst T.hom (𝒰.f a) ≫ A.ofSectionsLeft z ≫ L.hom =
        pullback.fst T.hom (𝒰.f a) ≫ T.hom := fun a => by
      rw [← Category.assoc, fst_ofSectionsLeft, piece, linePoint_hom, pullback.condition]
    exact Scheme.Cover.hom_ext (𝒰.pullback₁ T.hom) _ _ key)

/-- The line bundle represents the families of functions with the given transition rule. -/
def lineHomEquiv (T : Over U) : (T ⟶ L) ≃ Sections g T where
  toFun := A.toSections
  invFun := A.ofSections
  left_inv m := by
    apply Over.OverMorphism.ext
    have key : ∀ a : 𝒰.I₀, pullback.fst T.hom (𝒰.f a) ≫ A.ofSectionsLeft (A.toSections m) =
        pullback.fst T.hom (𝒰.f a) ≫ m.left := fun a => by
      rw [fst_ofSectionsLeft]
      exact A.linePoint_lineCoord _ _ _ _
    exact Scheme.Cover.hom_ext (𝒰.pullback₁ T.hom) _ _ key
  right_inv z := by
    apply Subtype.ext
    funext a
    exact (A.lineCoord_congr a (A.fst_ofSectionsLeft z a) rfl _ (A.linePoint_hom _ _ _)).trans
      (A.lineCoord_linePoint _ _ _ _)

/-- Precomposition restricts the local coordinates. -/
theorem lineHomEquiv_comp {T' : Over U} (k : T' ⟶ T) (m : T ⟶ L) (a : 𝒰.I₀) :
    (A.lineHomEquiv T' (k ≫ m)).1 a =
      (pullback.lift (pullback.fst T'.hom (𝒰.f a) ≫ k.left) (pullback.snd _ _)
        (by rw [Category.assoc, Over.w, pullback.condition])).appTop
        ((A.lineHomEquiv T m).1 a) := by
  refine Eq.trans ?_ (A.lineCoord_comp a _ _ _ (piece_hom m a)
    (by rw [Category.assoc, piece_hom, Category.assoc]))
  apply A.lineCoord_congr a
  · rw [← Category.assoc, pullback.lift_fst, Category.assoc, Over.comp_left]
  · rw [pullback.lift_snd]

end Sections

/-! ### The zero section -/

/-- The zero section, glued from the local coordinate zero. -/
def lineZero : U ⟶ L.left :=
  𝒰.glueMorphisms (fun a => A.linePoint a (𝟙 _) 0) (fun a b => by
    rw [comp_linePoint, comp_linePoint]
    apply A.linePoint_eq a b _ _
      (by rw [Category.comp_id, Category.comp_id, pullback.condition])
    rw [map_zero, map_zero, mul_zero])

theorem f_lineZero (a : 𝒰.I₀) : 𝒰.f a ≫ A.lineZero = zeroLine (𝒰.X a) ≫ A.chart a :=
  𝒰.ι_glueMorphisms _ _ a

theorem lineZero_apply (a : 𝒰.I₀) (x : 𝒰.X a) :
    A.lineZero (𝒰.f a x) = A.chart a (zeroLine (𝒰.X a) x) := by
  rw [← Scheme.Hom.comp_apply, f_lineZero, Scheme.Hom.comp_apply]

@[reassoc (attr := simp)]
theorem lineZero_hom : A.lineZero ≫ L.hom = 𝟙 U := by
  refine 𝒰.hom_ext _ _ fun a => ?_
  rw [← Category.assoc, f_lineZero, Category.assoc, (A.isPullback a).w, zeroLine_proj_assoc,
    Category.comp_id]

/-- The coordinate of the zero section vanishes in every frame. -/
theorem lineCoord_lineZero (a : 𝒰.I₀) {W : Scheme.{u}} (t : W ⟶ 𝒰.X a)
    (h : ((t ≫ 𝒰.f a) ≫ A.lineZero) ≫ L.hom = t ≫ 𝒰.f a) :
    A.lineCoord a ((t ≫ 𝒰.f a) ≫ A.lineZero) t h = 0 := by
  have e : (t ≫ 𝒰.f a) ≫ A.lineZero = A.linePoint a t 0 := by
    rw [Category.assoc, f_lineZero]
    refine (A.comp_linePoint a t (𝟙 _) 0).trans ?_
    rw [Category.comp_id, map_zero]
  exact (A.lineCoord_congr a e rfl h (A.linePoint_hom _ _ _)).trans (A.lineCoord_linePoint _ _ _ _)

/-- The zero section as a morphism over `U`. -/
def zeroHom : Over.mk (𝟙 U) ⟶ L := Over.homMk A.lineZero A.lineZero_hom

theorem lineHomEquiv_zeroHom (a : 𝒰.I₀) : (A.lineHomEquiv _ A.zeroHom).1 a = 0 := by
  have hc : pullback.fst (Over.mk (𝟙 U)).hom (𝒰.f a) = pullback.snd _ _ ≫ 𝒰.f a :=
    (Category.comp_id _).symm.trans pullback.condition
  exact (A.lineCoord_congr a (congrArg (· ≫ A.lineZero) hc) rfl _
    (by rw [Category.assoc, lineZero_hom, Category.comp_id])).trans (A.lineCoord_lineZero a _ _)

instance chart_isOpenImmersion (a : 𝒰.I₀) : IsOpenImmersion (A.chart a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (A.isPullback a).flip inferInstance

/-- Every point of `L` lies in a chart. -/
theorem exists_chart (y : L.left) : ∃ (a : 𝒰.I₀) (x : affineLine (𝒰.X a)), A.chart a x = y := by
  obtain ⟨a, u, hu⟩ := 𝒰.exists_eq (L.hom y)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y u hu.symm
  refine ⟨a, (A.isPullback a).isoPullback.inv w, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]

/-- In a chart the global zero section is the zero section of the affine line. -/
theorem chart_mem_range_lineZero (a : 𝒰.I₀) (x : affineLine (𝒰.X a)) :
    A.chart a x ∈ Set.range A.lineZero ↔ x ∈ Set.range (zeroLine (𝒰.X a)) := by
  constructor
  · rintro ⟨u, hu⟩
    have hb : 𝒰.f a (affineLineProj _ x) = u := by
      rw [← Scheme.Hom.comp_apply, ← (A.isPullback a).w, Scheme.Hom.comp_apply, ← hu,
        ← Scheme.Hom.comp_apply, lineZero_hom]
      rfl
    refine ⟨affineLineProj _ x, (A.chart a).isOpenEmbedding.injective ?_⟩
    rw [← lineZero_apply, hb, hu]
  · rintro ⟨s, rfl⟩
    exact ⟨𝒰.f a s, A.lineZero_apply a s⟩

/-! ### The complement of the zero section -/

/-- The complement of the zero section. -/
def puncturedOpen : L.left.Opens where
  carrier := (Set.range A.lineZero)ᶜ
  is_open' := by
    have e : (Set.range A.lineZero)ᶜ =
        ⋃ a, A.chart a '' (puncturedLineOpen (𝒰.X a) : Set (affineLine (𝒰.X a))) := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · intro hy
        obtain ⟨a, x, rfl⟩ := A.exists_chart y
        refine ⟨a, x, ?_, rfl⟩
        by_contra hx
        apply hy
        rw [chart_mem_range_lineZero, zeroLine_range]
        exact hx
      · rintro ⟨a, x, hx, rfl⟩ hy
        rw [chart_mem_range_lineZero, zeroLine_range] at hy
        exact hy hx
    rw [e]
    exact isOpen_iUnion fun a =>
      (A.chart a).isOpenEmbedding.isOpenMap _ (puncturedLineOpen (𝒰.X a)).isOpen

@[simp] theorem coe_puncturedOpen :
    (A.puncturedOpen : Set L.left) = (Set.range A.lineZero)ᶜ := rfl

/-- In every chart the complement of the zero section is the punctured line. -/
theorem chart_preimage_puncturedOpen (a : 𝒰.I₀) :
    A.chart a ⁻¹ᵁ A.puncturedOpen = puncturedLineOpen (𝒰.X a) := by
  ext x
  change ¬ A.chart a x ∈ Set.range A.lineZero ↔ x ∈ (puncturedLineOpen (𝒰.X a) : Set (affineLine (𝒰.X a)))
  rw [chart_mem_range_lineZero, zeroLine_range]
  exact not_not

/-- The complement of the zero section as a scheme over `U`. -/
def punctured : Over U := Over.mk (A.puncturedOpen.ι ≫ L.hom)

/-- The inclusion of the complement of the zero section. -/
def puncturedι : A.punctured ⟶ L := Over.homMk A.puncturedOpen.ι rfl

instance : IsOpenImmersion A.puncturedι.left :=
  inferInstanceAs (IsOpenImmersion A.puncturedOpen.ι)

/-- The inclusion of the punctured line over a member of the cover. -/
def puncturedPiece (a : 𝒰.I₀) : (puncturedLine (𝒰.X a)).left ⟶ A.punctured.left :=
  ((affineLine (𝒰.X a)).isoOfEq (A.chart_preimage_puncturedOpen a)).inv ≫
    A.chart a ∣_ A.puncturedOpen

@[reassoc]
theorem puncturedPiece_ι (a : 𝒰.I₀) :
    A.puncturedPiece a ≫ A.puncturedι.left = puncturedLineι (𝒰.X a) ≫ A.chart a := by
  change (_ ≫ A.chart a ∣_ A.puncturedOpen) ≫ A.puncturedOpen.ι =
    (puncturedLineOpen _).ι ≫ A.chart a
  rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]

/-- The punctured line over a member of the cover is the full inverse image of that member. -/
theorem puncturedPiece_isPullback (a : 𝒰.I₀) :
    IsPullback (A.puncturedPiece a) (puncturedLine (𝒰.X a)).hom A.punctured.hom (𝒰.f a) := by
  refine ((isPullback_morphismRestrict (A.chart a) A.puncturedOpen).paste_vert
    (A.isPullback a)).of_iso
      ((affineLine (𝒰.X a)).isoOfEq (A.chart_preimage_puncturedOpen a))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  · refine (Category.comp_id _).trans ?_
    change _ = _ ≫ (puncturedLineOpen _).ι ≫ affineLineProj _
    rw [Scheme.isoOfEq_hom_ι_assoc]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-! ### Torus coordinates -/

/-- Over a member of the cover the complement of the zero section is the punctured line. -/
def puncturedPullbackIso (a : 𝒰.I₀) :
    (Over.pullback (𝒰.f a)).obj A.punctured ≅ puncturedLine (𝒰.X a) :=
  Over.isoMk (A.puncturedPiece_isPullback a).isoPullback.symm
    (A.puncturedPiece_isPullback a).isoPullback_inv_snd

/-- Over a member of the cover the complement of the zero section is the split torus. -/
def puncturedChart (a : 𝒰.I₀) :
    (Over.pullback (𝒰.f a)).obj A.punctured ≅ torus (𝒰.X a) :=
  A.puncturedPullbackIso a ≪≫ puncturedLineIso (𝒰.X a)

section PuncturedCoord

variable {W W' : Scheme.{u}}

/-- The torus coordinate in the frame `a` of a point of the complement of the zero section. -/
def puncturedCoord (a : 𝒰.I₀) (m : W ⟶ A.punctured.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ A.punctured.hom = t ≫ 𝒰.f a) : Γ(W, ⊤)ˣ :=
  torusEquiv (Over.mk t)
    ((Over.homMk (pullback.lift m t h) (pullback.lift_snd _ _ _) :
      Over.mk t ⟶ (Over.pullback (𝒰.f a)).obj A.punctured) ≫ (A.puncturedChart a).hom)

theorem comp_puncturedι_hom (a : 𝒰.I₀) (m : W ⟶ A.punctured.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ A.punctured.hom = t ≫ 𝒰.f a) :
    (m ≫ A.puncturedι.left) ≫ L.hom = t ≫ 𝒰.f a := by
  rw [Category.assoc, Over.w, h]

/-- The torus coordinate is the linear coordinate of the point of `L`. -/
theorem puncturedCoord_val (a : 𝒰.I₀) (m : W ⟶ A.punctured.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ A.punctured.hom = t ≫ 𝒰.f a) :
    (A.puncturedCoord a m t h : Γ(W, ⊤)) =
      A.lineCoord a (m ≫ A.puncturedι.left) t (A.comp_puncturedι_hom a m t h) := by
  let n : Over.mk t ⟶ puncturedLine (𝒰.X a) :=
    (Over.homMk (pullback.lift m t h) (pullback.lift_snd _ _ _) :
      Over.mk t ⟶ (Over.pullback (𝒰.f a)).obj A.punctured) ≫ (A.puncturedPullbackIso a).hom
  have hn : n.left ≫ A.puncturedPiece a = m := by
    change (pullback.lift m t h ≫ (A.puncturedPiece_isPullback a).isoPullback.inv) ≫ _ = m
    rw [Category.assoc, IsPullback.isoPullback_inv_fst, pullback.lift_fst]
  have e : n.left ≫ puncturedLineι (𝒰.X a) = (A.isPullback a).lift (m ≫ A.puncturedι.left) t
      (A.comp_puncturedι_hom a m t h) := by
    apply (A.isPullback a).hom_ext
    · rw [Category.assoc, ← puncturedPiece_ι, ← Category.assoc, hn, IsPullback.lift_fst]
    · rw [Category.assoc, puncturedLineι_proj, Over.w, IsPullback.lift_snd]
      rfl
  refine Eq.trans ?_ ((torusEquiv_puncturedLineIso_val n).trans ?_)
  · rw [puncturedCoord, puncturedChart, Iso.trans_hom, ← Category.assoc]
  · rw [e]
    rfl

theorem puncturedCoord_comp (a : 𝒰.I₀) (k : W' ⟶ W) (m : W ⟶ A.punctured.left) (t : W ⟶ 𝒰.X a)
    (h : m ≫ A.punctured.hom = t ≫ 𝒰.f a)
    (h' : (k ≫ m) ≫ A.punctured.hom = (k ≫ t) ≫ 𝒰.f a) :
    A.puncturedCoord a (k ≫ m) (k ≫ t) h' = unitsMap k (A.puncturedCoord a m t h) := by
  ext1
  have hm := A.comp_puncturedι_hom a m t h
  have hk : (k ≫ m ≫ A.puncturedι.left) ≫ L.hom = (k ≫ t) ≫ 𝒰.f a := by
    rw [Category.assoc, hm, Category.assoc]
  rw [puncturedCoord_val]
  refine (A.lineCoord_congr a (Category.assoc _ _ _) rfl _ hk).trans
    ((A.lineCoord_comp a k _ t hm hk).trans ?_)
  rw [← puncturedCoord_val]
  rfl

/-- The torus coordinates of a point satisfy `z a = g a b * z b`. -/
theorem puncturedChart_change (a b : 𝒰.I₀) (m : W ⟶ A.punctured.left) (s : W ⟶ 𝒰.X a)
    (t : W ⟶ 𝒰.X b) (hs : m ≫ A.punctured.hom = s ≫ 𝒰.f a)
    (ht : m ≫ A.punctured.hom = t ≫ 𝒰.f b) :
    A.puncturedCoord a m s hs =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (g a b) * A.puncturedCoord b m t ht := by
  ext1
  rw [Units.val_mul, puncturedCoord_val, puncturedCoord_val]
  exact A.lineCoord_change a b _ s t _ _

end PuncturedCoord

end LineAtlas

/-! ### The twisted lines over a basic open subset of projective space -/

theorem RankOneFrame.eq_zero_of_coef {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (e : RankOneFrame R M) {m : M} (h : e.coef m = 0) : m = 0 := by
  rw [← e.coef_smul_gen m, h, zero_smul]

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (c : ℤ)

/-- The transition units of the glued lines and of the standard frames agree. -/
theorem unitsMap_frameOverlapUnit {W : Scheme.{0}} {a b : Fin (κ + 1)}
    {s : W ⟶ (frameOpen F a).toScheme} {t : W ⟶ (frameOpen F b).toScheme}
    (h : s ≫ (frameCover F).f a = t ≫ (frameCover F).f b) :
    unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b) = Overlap.unit hF h := by
  rw [frameOverlapUnit, ← unitsMap_comp]
  exact unitsMap_congr (lift_isoPullback_inv (framePair_isPullback F a b) h) _

/-- The charts of the twisted line, with transition units `(x b / x a) ^ c`. -/
def twistAtlas :
    LineAtlas (frameCover F) (twistLine hF c) (fun a b => frameOverlapUnit hF a b ^ c) where
  chart := twistChart hF c
  isPullback := twistChart_isPullback hF c
  change a b _ _ _ h := (twistChart_change_iff hF c a b h).mp

theorem unitsMap_frameOverlapUnit_zpow {W : Scheme.{0}} {a b : Fin (κ + 1)}
    {s : W ⟶ (frameOpen F a).toScheme} {t : W ⟶ (frameOpen F b).toScheme} (h : Overlap s t) :
    unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b ^ c) = h.unit hF ^ c :=
  (map_zpow _ _ _).trans (congrArg (· ^ c) (unitsMap_frameOverlapUnit hF h))

variable {hF c} in
/-- The transition rule for two morphisms to the parts of `T` which agree in `T`. -/
theorem sections_compat {T : Over (frameBase F).toScheme}
    (z : LineAtlas.Sections (𝒰 := frameCover F) (fun a b => frameOverlapUnit hF a b ^ c) T)
    {a b : Fin (κ + 1)} {W : Scheme.{0}} {m : W ⟶ piece T a} {n : W ⟶ piece T b}
    (h : m ≫ pullback.fst _ _ = n ≫ pullback.fst _ _)
    (h' : Overlap (m ≫ pieceHom T a) (n ≫ pieceHom T b)) :
    m.appTop.hom (z.1 a) = ((h'.unit hF ^ c : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) * n.appTop.hom (z.1 b) := by
  have hs : (m ≫ pullback.fst _ _) ≫ T.hom =
      (m ≫ pieceHom T a) ≫ (projSpace κ).homOfLE (frameOpen_le F a) := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have ht : (m ≫ pullback.fst _ _) ≫ T.hom =
      (n ≫ pieceHom T b) ≫ (projSpace κ).homOfLE (frameOpen_le F b) := by
    rw [h, Category.assoc, pullback.condition, Category.assoc]
  have h₁ : pullback.lift _ _ hs = m := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  have h₂ : pullback.lift _ _ ht = n := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, h]
    · rw [pullback.lift_snd]
  have key : (pullback.lift _ _ hs).appTop.hom (z.1 a) =
      (unitsMap (pullback.lift _ _ h') (frameOverlapUnit hF a b ^ c) : Γ(W, ⊤)) *
        (pullback.lift _ _ ht).appTop.hom (z.1 b) := z.2 a b _ _ _ hs ht
  rwa [h₁, h₂, unitsMap_frameOverlapUnit_zpow] at key

variable {hF c} in
/-- The transition rule of a coefficient family in the form used for morphisms to a line. -/
theorem coords_compat {T : Over (frameBase F).toScheme} (z : TwistCoords T hF c)
    {a b : Fin (κ + 1)} {W : Scheme.{0}} (k : W ⟶ T.left) (s : W ⟶ (frameOpen F a).toScheme)
    (t : W ⟶ (frameOpen F b).toScheme)
    (hs : k ≫ T.hom = s ≫ (projSpace κ).homOfLE (frameOpen_le F a))
    (ht : k ≫ T.hom = t ≫ (projSpace κ).homOfLE (frameOpen_le F b)) (h : Overlap s t) :
    (pullback.lift k s hs).appTop.hom (z.coord a) =
      (unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b ^ c) : Γ(W, ⊤)) *
        (pullback.lift k t ht).appTop.hom (z.coord b) := by
  have h₁ : pullback.lift k s hs ≫ pieceHom T a = s := pullback.lift_snd _ _ _
  have h₂ : pullback.lift k t ht ≫ pieceHom T b = t := pullback.lift_snd _ _ _
  have h' : Overlap (pullback.lift k s hs ≫ pieceHom T a)
      (pullback.lift k t ht ≫ pieceHom T b) := by rwa [h₁, h₂]
  have hu : h'.unit hF = h.unit hF := by
    ext1
    rw [Overlap.unit_eq, Overlap.unit_eq, h₁]
  rw [unitsMap_frameOverlapUnit_zpow, ← hu]
  exact z.compat_on ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) h'

/-- The coordinates of morphisms to the twisted line are the coefficient families of `𝒪(c)`. -/
def twistCoordsEquiv (T : Over (frameBase F).toScheme) :
    LineAtlas.Sections (𝒰 := frameCover F) (fun a b => frameOverlapUnit hF a b ^ c) T ≃
      TwistCoords T hF c where
  toFun z := ⟨z.1, fun a b => sections_compat z pullback.condition (inter_overlap T a b)⟩
  invFun z := ⟨z.coord, fun _ _ _ k s t hs ht => coords_compat z k s t hs ht (hs.symm.trans ht)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The twisted line represents the sections of `𝒪(c)`. -/
def twistHomEquiv (T : Over (frameBase F).toScheme) :
    (T ⟶ twistLine hF c) ≃ TwistSections T hF c :=
  ((twistAtlas hF c).lineHomEquiv T).trans
    ((twistCoordsEquiv hF c T).trans (twistSectionsEquiv hF c).symm)

variable {T T' : Over (frameBase F).toScheme}

/-- The coefficient of a section in the frame `x a ^ c` is the linear coordinate of the
corresponding morphism. -/
theorem twistHomEquiv_coef (m : T ⟶ twistLine hF c) (a : Fin (κ + 1)) :
    (twistFrame hF c (pieceHom T a)).coef ((twistHomEquiv hF c T m).sec a) =
      ((twistAtlas hF c).lineHomEquiv T m).1 a :=
  RankOneFrame.coef_smul (twistFrame hF c (pieceHom T a)) (((twistAtlas hF c).lineHomEquiv T m).1 a)

/-- Precomposition corresponds to pullback of sections. -/
theorem twistHomEquiv_comp (k : T' ⟶ T) (m : T ⟶ twistLine hF c) :
    twistHomEquiv hF c T' (k ≫ m) = (twistHomEquiv hF c T m).map k := by
  apply (twistSectionsEquiv hF c).injective
  rw [twistSectionsEquiv_map]
  apply TwistCoords.ext
  funext a
  refine (twistHomEquiv_coef hF c (k ≫ m) a).trans
    (((twistAtlas hF c).lineHomEquiv_comp k m a).trans ?_)
  exact congrArg (pieceMap k a).appTop.hom (twistHomEquiv_coef hF c m a).symm

/-- The zero section of the twisted line is the section `0` of `𝒪(c)`. -/
theorem twistHomEquiv_zeroHom (a : Fin (κ + 1)) :
    (twistHomEquiv hF c _ (twistAtlas hF c).zeroHom).sec a = 0 :=
  RankOneFrame.eq_zero_of_coef _ ((twistHomEquiv_coef hF c (twistAtlas hF c).zeroHom a).trans
    ((twistAtlas hF c).lineHomEquiv_zeroHom a))

/-- The complement of the zero section of `𝒪(c)` over `D₊(F)`. -/
def puncturedTwist : Over (frameBase F).toScheme := (twistAtlas hF c).punctured

/-- The inclusion of the complement of the zero section. -/
def puncturedTwistι : puncturedTwist hF c ⟶ twistLine hF c := (twistAtlas hF c).puncturedι

instance : IsOpenImmersion (puncturedTwistι hF c).left :=
  inferInstanceAs (IsOpenImmersion (twistAtlas hF c).puncturedι.left)

theorem puncturedTwistι_range : Set.range (puncturedTwistι hF c).left =
    (Set.range (twistAtlas hF c).zeroHom.left)ᶜ :=
  (twistAtlas hF c).puncturedOpen.range_ι

/-- Over `D₊(F * x a)` the complement of the zero section is the split torus. -/
def puncturedTwistChart (a : Fin (κ + 1)) :
    (Over.pullback ((frameCover F).f a)).obj (puncturedTwist hF c) ≅
      torus ((frameCover F).X a) :=
  (twistAtlas hF c).puncturedChart a

section Coord

variable {W : Scheme.{0}}

/-- The torus coordinate in the frame `x a ^ c` of a point of the complement of the zero
section. -/
def puncturedTwistCoord (a : Fin (κ + 1)) (m : W ⟶ (puncturedTwist hF c).left)
    (t : W ⟶ (frameCover F).X a)
    (h : m ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a) : Γ(W, ⊤)ˣ :=
  torusEquiv (Over.mk t)
    ((Over.homMk (pullback.lift m t h) (pullback.lift_snd _ _ _) :
      Over.mk t ⟶ (Over.pullback ((frameCover F).f a)).obj (puncturedTwist hF c)) ≫
        (puncturedTwistChart hF c a).hom)

/-- The torus coordinates of a point satisfy `z a = (x b / x a) ^ c * z b`. -/
theorem puncturedTwistChart_change (a b : Fin (κ + 1)) (m : W ⟶ (puncturedTwist hF c).left)
    (s : W ⟶ (frameCover F).X a) (t : W ⟶ (frameCover F).X b)
    (hs : m ≫ (puncturedTwist hF c).hom = s ≫ (frameCover F).f a)
    (ht : m ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f b) :
    puncturedTwistCoord hF c a m s hs =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (frameOverlapUnit hF a b ^ c) *
        puncturedTwistCoord hF c b m t ht :=
  (twistAtlas hF c).puncturedChart_change a b m s t hs ht

/-- The torus coordinate of a point is its linear coordinate in the twisted line. -/
theorem puncturedTwistCoord_val (a : Fin (κ + 1)) (m : W ⟶ (puncturedTwist hF c).left)
    (t : W ⟶ (frameCover F).X a)
    (h : m ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a) :
    (puncturedTwistCoord hF c a m t h : Γ(W, ⊤)) =
      (twistAtlas hF c).lineCoord a (m ≫ (puncturedTwistι hF c).left) t
        ((twistAtlas hF c).comp_puncturedι_hom a m t h) :=
  (twistAtlas hF c).puncturedCoord_val a m t h

end Coord

end Projective

end LaurentCancellation
