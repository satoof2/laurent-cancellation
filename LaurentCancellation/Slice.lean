module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial

/-!
# Slices of isomorphisms preserving the last projection

Let `σ : I ⟶ T` be a section from a terminal object. An isomorphism `D ⨯ T ≅ Y ⨯ T` over `T`
restricts to an isomorphism `D ≅ Y` of the fibers over `σ`, compatibly with functors preserving
the two products. No object is assumed to be nonempty.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace LaurentCancellation

universe v u v' u'

variable {C : Type u} [Category.{v} C] {I T : C}

section Slice

variable (hI : IsTerminal I) (σ : I ⟶ T)

/-- The graph `X ⟶ X ⨯ T` of the constant morphism with value `σ`. -/
def sliceSection (X : C) [HasBinaryProduct X T] : X ⟶ X ⨯ T :=
  prod.lift (𝟙 X) (hI.from X ≫ σ)

@[reassoc (attr := simp)]
theorem sliceSection_fst (X : C) [HasBinaryProduct X T] :
    sliceSection hI σ X ≫ prod.fst = 𝟙 X := prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem sliceSection_snd (X : C) [HasBinaryProduct X T] :
    sliceSection hI σ X ≫ prod.snd = hI.from X ≫ σ := prod.lift_snd _ _

/-- `X` is the fiber of the last projection `X ⨯ T ⟶ T` over `σ`. -/
theorem sliceSection_isPullback (X : C) [HasBinaryProduct X T] :
    IsPullback (sliceSection hI σ X) (hI.from X) prod.snd σ := by
  refine ⟨⟨sliceSection_snd hI σ X⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ prod.fst)
    (fun s => ?_) (fun s => hI.hom_ext _ _) (fun s m h _ => ?_)⟩⟩
  · apply prod.hom_ext
    · simp
    · simp only [Category.assoc, sliceSection_snd]
      rw [s.condition, ← Category.assoc, ← Category.assoc]
      congr 1
      exact hI.hom_ext _ _
  · rw [← h]
    simp

include hI in
/-- A product presentation `A : W ≅ X ⨯ T` identifies every fiber over `σ` of its last
coordinate with `X`, by the first coordinate. -/
theorem fiber_fst_isIso {W X P : C} [HasBinaryProduct X T] (A : W ≅ X ⨯ T)
    {ι : P ⟶ W} {p : P ⟶ I} (h : IsPullback ι p (A.hom ≫ prod.snd) σ) :
    IsIso (ι ≫ A.hom ≫ prod.fst) := by
  have h' : IsPullback (ι ≫ A.hom) p prod.snd σ :=
    h.of_iso (Iso.refl _) A (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have key : ι ≫ A.hom ≫ prod.fst =
      (h'.isoIsPullback _ _ (sliceSection_isPullback hI σ X)).hom := by
    have w := h'.isoIsPullback_hom_fst _ _ (sliceSection_isPullback hI σ X)
    rw [← Category.assoc]
    refine (congrArg (· ≫ prod.fst) w).symm.trans ?_
    simp only [Category.assoc, sliceSection_fst, Category.comp_id]
  rw [key]
  infer_instance

variable {D Y : C} [HasBinaryProduct D T] [HasBinaryProduct Y T]

theorem slice_inv_snd (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) :
    e.inv ≫ prod.snd = prod.snd := by
  rw [Iso.inv_comp_eq, h]

/-- A morphism over `T` commutes with the graphs of the constant morphism `σ`. -/
@[reassoc]
theorem sliceSection_comp (f : D ⨯ T ⟶ Y ⨯ T) (h : f ≫ prod.snd = prod.snd) :
    (sliceSection hI σ D ≫ f ≫ prod.fst) ≫ sliceSection hI σ Y = sliceSection hI σ D ≫ f := by
  apply prod.hom_ext
  · simp
  · simp only [Category.assoc, sliceSection_snd, h]
    simp only [← Category.assoc]
    congr 1
    exact hI.hom_ext _ _

/-- The isomorphism of fibers over `σ` induced by an isomorphism preserving the last
projection. -/
@[simps]
def sliceIso (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) : D ≅ Y where
  hom := sliceSection hI σ D ≫ e.hom ≫ prod.fst
  inv := sliceSection hI σ Y ≫ e.inv ≫ prod.fst
  hom_inv_id := by
    rw [← Category.assoc, sliceSection_comp hI σ e.hom h]
    simp
  inv_hom_id := by
    rw [← Category.assoc, sliceSection_comp hI σ e.inv (slice_inv_snd e h)]
    simp

/-- The slice is the restriction of `e` to the fibers over `σ`. -/
@[reassoc]
theorem sliceIso_hom_section (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) :
    (sliceIso hI σ e h).hom ≫ sliceSection hI σ Y = sliceSection hI σ D ≫ e.hom :=
  sliceSection_comp hI σ e.hom h

/-- The restriction of `e` to the fibers over `σ` is unique. -/
theorem sliceIso_hom_unique (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd)
    (g : D ⟶ Y) (hg : g ≫ sliceSection hI σ Y = sliceSection hI σ D ≫ e.hom) :
    g = (sliceIso hI σ e h).hom := by
  have := congrArg (· ≫ prod.fst) hg
  simpa using this

/-- For two presentations of `W` with the same last coordinate, the two identifications of any
fiber over `σ` differ by the slice. -/
theorem fiber_fst_sliceIso {W P : C} (A : W ≅ D ⨯ T) (B : W ≅ Y ⨯ T)
    (h : (A.symm ≪≫ B).hom ≫ prod.snd = prod.snd)
    {ι : P ⟶ W} {p : P ⟶ I} (hP : IsPullback ι p (A.hom ≫ prod.snd) σ) :
    (ι ≫ A.hom ≫ prod.fst) ≫ (sliceIso hI σ (A.symm ≪≫ B) h).hom = ι ≫ B.hom ≫ prod.fst := by
  have key : (ι ≫ A.hom ≫ prod.fst) ≫ sliceSection hI σ D = ι ≫ A.hom := by
    apply prod.hom_ext
    · simp
    · simp only [Category.assoc, sliceSection_snd]
      rw [hP.w]
      simp only [← Category.assoc]
      congr 1
      exact hI.hom_ext _ _
  rw [sliceIso_hom, ← Category.assoc, key]
  simp

/-- If the total space is a strict initial object, so is its base. -/
def sliceIsInitial [HasStrictInitialObjects C] (h : IsInitial (D ⨯ T)) : IsInitial D :=
  haveI := h.isIso_to (sliceSection hI σ D)
  h.ofIso (asIso (sliceSection hI σ D)).symm

end Slice

section BaseChange

variable {C' : Type u'} [Category.{v'} C'] (F : C ⥤ C') {I' T' : C'} (τ : F.obj T ≅ T')

/-- The comparison `F (X ⨯ T) ≅ F X ⨯ T'` for an identification `F T ≅ T'`. -/
def sliceProdIso (X : C) [HasBinaryProduct X T] [PreservesLimit (pair X T) F]
    [HasBinaryProduct (F.obj X) (F.obj T)] [HasBinaryProduct (F.obj X) T'] :
    F.obj (X ⨯ T) ≅ F.obj X ⨯ T' :=
  PreservesLimitPair.iso F X T ≪≫ prod.mapIso (Iso.refl _) τ

section

variable (X : C) [HasBinaryProduct X T] [PreservesLimit (pair X T) F]
  [HasBinaryProduct (F.obj X) (F.obj T)] [HasBinaryProduct (F.obj X) T']

@[reassoc (attr := simp)]
theorem sliceProdIso_hom_fst : (sliceProdIso F τ X).hom ≫ prod.fst = F.map prod.fst := by
  simp [sliceProdIso]

@[reassoc (attr := simp)]
theorem sliceProdIso_hom_snd :
    (sliceProdIso F τ X).hom ≫ prod.snd = F.map prod.snd ≫ τ.hom := by
  simp [sliceProdIso]

/-- The comparison carries the image of the graph of `σ` to the graph of `σ'`. -/
@[reassoc]
theorem map_sliceSection (hI : IsTerminal I) (σ : I ⟶ T) (hI' : IsTerminal I') (σ' : I' ⟶ T')
    (hσ : F.map σ ≫ τ.hom = hI'.from (F.obj I) ≫ σ') :
    F.map (sliceSection hI σ X) ≫ (sliceProdIso F τ X).hom = sliceSection hI' σ' (F.obj X) := by
  apply prod.hom_ext
  · simp [← F.map_comp]
  · simp only [Category.assoc, sliceProdIso_hom_snd, sliceSection_snd]
    rw [← Category.assoc, ← F.map_comp, sliceSection_snd, F.map_comp, Category.assoc, hσ,
      ← Category.assoc]
    congr 1
    exact hI'.hom_ext _ _

end

variable {D Y : C} [HasBinaryProduct D T] [HasBinaryProduct Y T]
  [PreservesLimit (pair D T) F] [PreservesLimit (pair Y T) F]
  [HasBinaryProduct (F.obj D) (F.obj T)] [HasBinaryProduct (F.obj D) T']
  [HasBinaryProduct (F.obj Y) (F.obj T)] [HasBinaryProduct (F.obj Y) T']

/-- The image of an isomorphism of products, read through the comparisons. -/
def sliceMapIso (e : D ⨯ T ≅ Y ⨯ T) : F.obj D ⨯ T' ≅ F.obj Y ⨯ T' :=
  (sliceProdIso F τ D).symm ≪≫ F.mapIso e ≪≫ sliceProdIso F τ Y

@[reassoc]
theorem sliceProdIso_hom_sliceMapIso (e : D ⨯ T ≅ Y ⨯ T) :
    (sliceProdIso F τ D).hom ≫ (sliceMapIso F τ e).hom =
      F.map e.hom ≫ (sliceProdIso F τ Y).hom := by
  simp [sliceMapIso]

theorem sliceMapIso_hom_snd (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) :
    (sliceMapIso F τ e).hom ≫ prod.snd = prod.snd := by
  rw [← cancel_epi (sliceProdIso F τ D).hom, sliceProdIso_hom_sliceMapIso_assoc,
    sliceProdIso_hom_snd, sliceProdIso_hom_snd, ← Category.assoc, ← F.map_comp, h]

/-- Slices commute with `F`, for any isomorphism `e'` corresponding to `F e`. -/
theorem sliceIso_map (hI : IsTerminal I) (σ : I ⟶ T) (hI' : IsTerminal I') (σ' : I' ⟶ T')
    (hσ : F.map σ ≫ τ.hom = hI'.from (F.obj I) ≫ σ')
    (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd)
    (e' : F.obj D ⨯ T' ≅ F.obj Y ⨯ T') (h' : e'.hom ≫ prod.snd = prod.snd)
    (he : (sliceProdIso F τ D).hom ≫ e'.hom = F.map e.hom ≫ (sliceProdIso F τ Y).hom) :
    sliceIso hI' σ' e' h' = F.mapIso (sliceIso hI σ e h) := by
  ext
  rw [sliceIso_hom, ← map_sliceSection F τ D hI σ hI' σ' hσ, Category.assoc,
    reassoc_of% he, sliceProdIso_hom_fst, Functor.mapIso_hom, sliceIso_hom,
    F.map_comp, F.map_comp]

/-- Slices commute with `F`, for the transported isomorphism. -/
theorem sliceIso_sliceMapIso (hI : IsTerminal I) (σ : I ⟶ T) (hI' : IsTerminal I')
    (σ' : I' ⟶ T') (hσ : F.map σ ≫ τ.hom = hI'.from (F.obj I) ≫ σ')
    (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) :
    sliceIso hI' σ' (sliceMapIso F τ e) (sliceMapIso_hom_snd F τ e h) =
      F.mapIso (sliceIso hI σ e h) :=
  sliceIso_map F τ hI σ hI' σ' hσ e h _ _ (sliceProdIso_hom_sliceMapIso F τ e)

end BaseChange

section Over

instance overPullback_preservesLimit_pair {S S' : C} (s : S' ⟶ S) [HasPullbacksAlong s]
    (D T : Over S) : PreservesLimit (pair D T) (Over.pullback s) :=
  haveI := (Over.mapPullbackAdj s).rightAdjoint_preservesLimits
  inferInstance

/-- Slices over the unit section commute with base change along `s : S' ⟶ S`. -/
theorem sliceIso_overPullback {S S' : C} (s : S' ⟶ S) [HasPullbacksAlong s]
    [HasBinaryProducts (Over S)] [HasBinaryProducts (Over S')]
    {T : Over S} {T' : Over S'} (τ : (Over.pullback s).obj T ≅ T')
    (σ : Over.mk (𝟙 S) ⟶ T) (σ' : Over.mk (𝟙 S') ⟶ T')
    (hσ : (Over.pullback s).map σ ≫ τ.hom = Over.mkIdTerminal.from _ ≫ σ')
    {D Y : Over S} (e : D ⨯ T ≅ Y ⨯ T) (h : e.hom ≫ prod.snd = prod.snd) :
    sliceIso Over.mkIdTerminal σ' (sliceMapIso (Over.pullback s) τ e)
        (sliceMapIso_hom_snd (Over.pullback s) τ e h) =
      (Over.pullback s).mapIso (sliceIso Over.mkIdTerminal σ e h) :=
  sliceIso_sliceMapIso (Over.pullback s) τ Over.mkIdTerminal σ Over.mkIdTerminal σ' hσ e h

end Over

end LaurentCancellation
