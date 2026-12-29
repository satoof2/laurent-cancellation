module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Gluing along the level sets of a locally constant function

The level sets of a locally constant function on a scheme form a cover by pairwise disjoint open
subschemes. Arbitrary morphisms on the levels glue to a unique morphism, and the result commutes
with precomposition. The index type is the whole codomain: it may be infinite, and levels may
be empty.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

variable {X X' Y Y' S : Scheme.{u}} {I : Type v} {h : X → I} {h' : X' → I}

/-- The open subscheme on which a locally constant function takes the value `i`. -/
def levelOpen (hh : IsLocallyConstant h) (i : I) : X.Opens :=
  ⟨{x | h x = i}, (hh.isClopen_fiber i).isOpen⟩

@[simp] theorem mem_levelOpen (hh : IsLocallyConstant h) {i : I} {x : X} :
    x ∈ levelOpen hh i ↔ h x = i := Iff.rfl

theorem level_ι_apply (hh : IsLocallyConstant h) (i : I) (x : (levelOpen hh i).toScheme) :
    h ((levelOpen hh i).ι x) = i := x.property

theorem level_isOpenCover (hh : IsLocallyConstant h) : IsOpenCover (levelOpen hh) :=
  top_unique fun x _ => Opens.mem_iSup.mpr ⟨h x, rfl⟩

/-- The cover by all levels, including the empty ones. -/
def levelCover (hh : IsLocallyConstant h) : X.OpenCover :=
  X.openCoverOfIsOpenCover (levelOpen hh) (level_isOpenCover hh)

theorem levelOverlap_isEmpty (hh : IsLocallyConstant h) {i j : I} (hne : i ≠ j) :
    IsEmpty (pullback (levelOpen hh i).ι (levelOpen hh j).ι : Scheme.{u}) := by
  refine ⟨fun p => hne ?_⟩
  have e := congrArg (fun f : pullback (levelOpen hh i).ι (levelOpen hh j).ι ⟶ X => h (f p))
    pullback.condition
  simpa only [Scheme.Hom.comp_apply, level_ι_apply] using e

theorem levelCompatible (hh : IsLocallyConstant h) (t : ∀ i, (levelOpen hh i).toScheme ⟶ Y)
    (i j : I) : pullback.fst (levelOpen hh i).ι (levelOpen hh j).ι ≫ t i =
      pullback.snd (levelOpen hh i).ι (levelOpen hh j).ι ≫ t j := by
  by_cases e : i = j
  · subst e
    rw [(cancel_mono (levelOpen hh i).ι).mp pullback.condition]
  · have := levelOverlap_isEmpty hh e
    exact isInitialOfIsEmpty.hom_ext _ _

/-- The morphism glued from arbitrary morphisms on the levels. -/
def levelGlue (hh : IsLocallyConstant h) (t : ∀ i, (levelOpen hh i).toScheme ⟶ Y) : X ⟶ Y :=
  (levelCover hh).glueMorphisms t (levelCompatible hh t)

@[reassoc (attr := simp)]
theorem ι_levelGlue (hh : IsLocallyConstant h) (t : ∀ i, (levelOpen hh i).toScheme ⟶ Y) (i : I) :
    (levelOpen hh i).ι ≫ levelGlue hh t = t i :=
  (levelCover hh).ι_glueMorphisms t (levelCompatible hh t) i

/-- Morphisms agreeing on every level are equal. -/
theorem level_hom_ext (hh : IsLocallyConstant h) {f g : X ⟶ Y}
    (e : ∀ i, (levelOpen hh i).ι ≫ f = (levelOpen hh i).ι ≫ g) : f = g :=
  (levelCover hh).hom_ext f g e

theorem levelGlue_unique (hh : IsLocallyConstant h) {t : ∀ i, (levelOpen hh i).toScheme ⟶ Y}
    {f : X ⟶ Y} (e : ∀ i, (levelOpen hh i).ι ≫ f = t i) : f = levelGlue hh t :=
  level_hom_ext hh fun i => (e i).trans (ι_levelGlue hh t i).symm

/-- The glued morphism lies over a base as soon as every piece does. -/
theorem levelGlue_over (hh : IsLocallyConstant h) {t : ∀ i, (levelOpen hh i).toScheme ⟶ Y}
    {p : X ⟶ S} {q : Y ⟶ S} (e : ∀ i, t i ≫ q = (levelOpen hh i).ι ≫ p) :
    levelGlue hh t ≫ q = p :=
  level_hom_ext hh fun i => by rw [ι_levelGlue_assoc, e]

/-! ### Precomposition -/

section Precomp

variable (hh : IsLocallyConstant h) (hh' : IsLocallyConstant h') (k : X' ⟶ X)
  (E : ∀ x, h' x = h (k x))
include E

theorem levelOpen_preimage (i : I) : levelOpen hh' i = k ⁻¹ᵁ levelOpen hh i := by
  ext x
  change h' x = i ↔ h (k x) = i
  rw [E]

/-- The restriction of `k` to the level `i`. -/
def levelMap (i : I) : (levelOpen hh' i).toScheme ⟶ (levelOpen hh i).toScheme :=
  k.resLE (levelOpen hh i) (levelOpen hh' i) (levelOpen_preimage hh hh' k E i).le

@[reassoc (attr := simp)]
theorem levelMap_ι (i : I) :
    levelMap hh hh' k E i ≫ (levelOpen hh i).ι = (levelOpen hh' i).ι ≫ k :=
  k.resLE_comp_ι _

/-- Gluing commutes with precomposition. -/
theorem levelGlue_precomp (t : ∀ i, (levelOpen hh i).toScheme ⟶ Y) :
    k ≫ levelGlue hh t = levelGlue hh' fun i => levelMap hh hh' k E i ≫ t i :=
  levelGlue_unique hh' fun i => by rw [← levelMap_ι_assoc hh hh' k E, ι_levelGlue]

/-- Comparison of glued morphisms with different targets, checked on every level. -/
theorem levelGlue_compare (l : Y' ⟶ Y) {t : ∀ i, (levelOpen hh i).toScheme ⟶ Y}
    {t' : ∀ i, (levelOpen hh' i).toScheme ⟶ Y'}
    (e : ∀ i, t' i ≫ l = levelMap hh hh' k E i ≫ t i) :
    levelGlue hh' t' ≫ l = k ≫ levelGlue hh t := by
  rw [levelGlue_precomp hh hh' k E]
  exact levelGlue_unique hh' fun i => by rw [ι_levelGlue_assoc, e]

end Precomp

end LaurentCancellation
