module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Descent of locally constant functions along connected fibers

Let `p : W ⟶ D` be a morphism of schemes with a section `e` and preconnected fibers. Every
locally constant function on `W` is the pullback of a unique function on `D`, namely its
restriction along `e`. The values lie in an arbitrary type, and `D` may be empty.
-/

@[expose] public section

universe u v

namespace LaurentCancellation

open CategoryTheory AlgebraicGeometry

variable {W D W' D' : Scheme.{u}} {α : Type v}

/-- Restriction of a function along a section. -/
def sectionDescend (e : D ⟶ W) (h : W → α) : D → α := fun d => h (e d)

@[simp] theorem sectionDescend_apply (e : D ⟶ W) (h : W → α) (d : D) :
    sectionDescend e h d = h (e d) := rfl

theorem sectionDescend_lc (e : D ⟶ W) {h : W → α} (hh : IsLocallyConstant h) :
    IsLocallyConstant (sectionDescend e h) :=
  hh.comp_continuous e.continuous

theorem section_apply {p : W ⟶ D} {e : D ⟶ W} (he : e ≫ p = 𝟙 D) (d : D) : p (e d) = d := by
  rw [← Scheme.Hom.comp_apply, he]
  rfl

/-- A locally constant function takes equal values at two points of a preconnected fiber. -/
theorem eq_of_mem_fiber (p : W ⟶ D) {d : D} (hc : PreconnectedSpace (p.fiber d)) {h : W → α}
    (hh : IsLocallyConstant h) {x y : W} (hx : p x = d) (hy : p y = d) : h x = h y := by
  have key := (hh.comp_continuous (p.fiberι d).continuous).apply_eq_of_preconnectedSpace
    ((p.fiberHomeo d).symm ⟨x, hx⟩) ((p.fiberHomeo d).symm ⟨y, hy⟩)
  simpa only [Function.comp_apply, Scheme.Hom.fiberι_fiberHomeo_symm] using key

/-- The restriction along the section pulls back to the original function. -/
theorem sectionDescend_comp (p : W ⟶ D) (e : D ⟶ W) (he : e ≫ p = 𝟙 D)
    (hc : ∀ d : D, PreconnectedSpace (p.fiber d)) {h : W → α} (hh : IsLocallyConstant h) :
    (fun w : W => sectionDescend e h (p w)) = h :=
  funext fun w => eq_of_mem_fiber p (hc (p w)) hh (section_apply he (p w)) rfl

/-- Any function pulling back to `h` is its restriction along the section. -/
theorem sectionDescend_unique (p : W ⟶ D) (e : D ⟶ W) (he : e ≫ p = 𝟙 D) {h : W → α}
    {g : D → α} (hg : (fun w : W => g (p w)) = h) : g = sectionDescend e h := by
  subst hg
  exact funext fun d => congrArg g (section_apply he d).symm

/-- Unique descent of a locally constant function. -/
theorem existsUnique_descend (p : W ⟶ D) (e : D ⟶ W) (he : e ≫ p = 𝟙 D)
    (hc : ∀ d : D, PreconnectedSpace (p.fiber d)) {h : W → α} (hh : IsLocallyConstant h) :
    ∃! g : D → α, IsLocallyConstant g ∧ (fun w : W => g (p w)) = h :=
  ⟨sectionDescend e h, ⟨sectionDescend_lc e hh, sectionDescend_comp p e he hc hh⟩,
    fun _ hg => sectionDescend_unique p e he hg.2⟩

/-- Descent commutes with pullback along a square of sections. -/
theorem sectionDescend_natural (e : D ⟶ W) (e' : D' ⟶ W') (k : W' ⟶ W) (l : D' ⟶ D)
    (hs : e' ≫ k = l ≫ e) (h : W → α) :
    sectionDescend e' (fun w' => h (k w')) = fun d' => sectionDescend e h (l d') := by
  funext d'
  simpa only [Scheme.Hom.comp_apply, sectionDescend_apply] using congrArg (fun f : D' ⟶ W => h (f d')) hs

end LaurentCancellation
