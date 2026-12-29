module

public import LaurentCancellation.Torus
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The complement of the zero section of the affine line

Over an arbitrary scheme `S`, the image of the zero section of the affine line is the complement
of the basic open of the coordinate `t`. This basic open represents the units, so it is
isomorphic to the torus over `S`, with `t` corresponding to the coordinate of the torus.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory AlgebraicGeometry

/-! ### Units and basic opens -/

/-- A global function becomes a unit after pullback exactly when the morphism lands in its basic
open. -/
theorem isUnit_appTop_iff {V X : Scheme.{u}} (g : V ⟶ X) (f : Γ(X, ⊤)) :
    IsUnit (g.appTop f) ↔ Set.range g ⊆ (X.basicOpen f : Set X) := by
  constructor
  · rintro h _ ⟨v, rfl⟩
    have hv : v ∈ g ⁻¹ᵁ X.basicOpen f := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]
      trivial
    exact hv
  · intro h
    apply RingedSpace.isUnit_of_isUnit_germ
    intro v hv
    have hv' : v ∈ g ⁻¹ᵁ X.basicOpen f := h ⟨v, rfl⟩
    rw [Scheme.preimage_basicOpen_top] at hv'
    exact (Scheme.mem_basicOpen _ _ v hv).mp hv'

/-! ### The affine line and its zero section -/

/-- The affine line over `S`. -/
abbrev affineLine (S : Scheme.{u}) : Scheme.{u} := AffineSpace PUnit.{u + 1} S

/-- The projection of the affine line. -/
abbrev affineLineProj (S : Scheme.{u}) : affineLine S ⟶ S := affineLine S ↘ S

/-- The coordinate of the affine line. -/
def affineLineCoord (S : Scheme.{u}) : Γ(affineLine S, ⊤) := AffineSpace.coord S PUnit.unit

/-- The morphism to the affine line with given projection and coordinate. -/
def affineLineLift {S V : Scheme.{u}} (f : V ⟶ S) (a : Γ(V, ⊤)) : V ⟶ affineLine S :=
  AffineSpace.homOfVector f fun _ => a

@[reassoc (attr := simp)]
theorem affineLineLift_proj {S V : Scheme.{u}} (f : V ⟶ S) (a : Γ(V, ⊤)) :
    affineLineLift f a ≫ affineLineProj S = f := AffineSpace.homOfVector_over _ _

@[simp] theorem affineLineLift_coord {S V : Scheme.{u}} (f : V ⟶ S) (a : Γ(V, ⊤)) :
    (affineLineLift f a).appTop (affineLineCoord S) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

theorem affineLine_hom_ext {S V : Scheme.{u}} {m n : V ⟶ affineLine S}
    (h₁ : m ≫ affineLineProj S = n ≫ affineLineProj S)
    (h₂ : m.appTop (affineLineCoord S) = n.appTop (affineLineCoord S)) : m = n :=
  AffineSpace.hom_ext h₁ fun _ => h₂

/-- The zero section of the affine line. -/
def zeroLine (S : Scheme.{u}) : S ⟶ affineLine S := affineLineLift (𝟙 S) 0

@[reassoc (attr := simp)]
theorem zeroLine_proj (S : Scheme.{u}) : zeroLine S ≫ affineLineProj S = 𝟙 S :=
  affineLineLift_proj _ _

@[simp] theorem zeroLine_coord (S : Scheme.{u}) :
    (zeroLine S).appTop (affineLineCoord S) = 0 := affineLineLift_coord _ _

/-- A morphism factors through the zero section exactly when the coordinate vanishes. -/
theorem eq_comp_zeroLine_iff {S V : Scheme.{u}} (m : V ⟶ affineLine S) :
    m = (m ≫ affineLineProj S) ≫ zeroLine S ↔ m.appTop (affineLineCoord S) = 0 := by
  have h : ((m ≫ affineLineProj S) ≫ zeroLine S).appTop (affineLineCoord S) = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, zeroLine_coord, map_zero]
  constructor
  · intro e
    rw [e, h]
  · intro e
    apply affineLine_hom_ext
    · rw [Category.assoc, zeroLine_proj, Category.comp_id]
    · rw [e, h]

/-- The locus where the coordinate is invertible. -/
def puncturedLineOpen (S : Scheme.{u}) : (affineLine S).Opens :=
  (affineLine S).basicOpen (affineLineCoord S)

/-- The image of the zero section is the complement of the invertible locus of the coordinate. -/
theorem zeroLine_range (S : Scheme.{u}) :
    Set.range (zeroLine S) = (puncturedLineOpen S : Set (affineLine S))ᶜ := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩ hs
    have hs' : s ∈ zeroLine S ⁻¹ᵁ (affineLine S).basicOpen (affineLineCoord S) := hs
    rw [Scheme.preimage_basicOpen_top, zeroLine_coord, Scheme.basicOpen_zero] at hs'
    exact hs'
  · intro hx
    let r := (affineLine S).fromSpecResidueField x
    have h0 : r.appTop (affineLineCoord S) = 0 := by
      by_contra hne
      have hu : IsUnit (r.appTop (affineLineCoord S)) := by
        let e := (Scheme.ΓSpecIso ((affineLine S).residueField x)).commRingCatIsoToRingEquiv
        rw [← isUnit_map_iff e, isUnit_iff_ne_zero]
        exact (map_ne_zero_iff e e.injective).mpr hne
      apply hx
      apply (isUnit_appTop_iff r _).mp hu
      rw [Scheme.range_fromSpecResidueField]
      rfl
    have hr := (eq_comp_zeroLine_iff r).mpr h0
    obtain ⟨y, hy⟩ : x ∈ Set.range r := by
      rw [Scheme.range_fromSpecResidueField]
      rfl
    refine ⟨(r ≫ affineLineProj S) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hr, hy]

/-! ### The punctured line -/

variable {S : Scheme.{u}}

/-- The complement of the zero section, as a scheme over `S`. -/
def puncturedLine (S : Scheme.{u}) : Over S :=
  Over.mk ((puncturedLineOpen S).ι ≫ affineLineProj S)

/-- The inclusion of the punctured line in the affine line. -/
def puncturedLineι (S : Scheme.{u}) : (puncturedLine S).left ⟶ affineLine S :=
  (puncturedLineOpen S).ι

instance (S : Scheme.{u}) : IsOpenImmersion (puncturedLineι S) :=
  inferInstanceAs (IsOpenImmersion (puncturedLineOpen S).ι)

@[reassoc]
theorem puncturedLineι_proj (S : Scheme.{u}) :
    puncturedLineι S ≫ affineLineProj S = (puncturedLine S).hom := rfl

theorem puncturedLineι_range (S : Scheme.{u}) :
    Set.range (puncturedLineι S) = (puncturedLineOpen S : Set (affineLine S)) :=
  Scheme.Opens.range_ι _

/-- The coordinate of the punctured line as a global unit. -/
def puncturedLineCoord (S : Scheme.{u}) : Γ((puncturedLine S).left, ⊤)ˣ :=
  ((isUnit_appTop_iff (puncturedLineι S) (affineLineCoord S)).mpr
    (puncturedLineι_range S).le).unit

@[simp] theorem puncturedLineCoord_val (S : Scheme.{u}) :
    (puncturedLineCoord S : Γ((puncturedLine S).left, ⊤)) =
      (puncturedLineι S).appTop (affineLineCoord S) := rfl

theorem affineLineLift_range {V : Scheme.{u}} (f : V ⟶ S) (v : Γ(V, ⊤)ˣ) :
    Set.range (affineLineLift f (v : Γ(V, ⊤))) ⊆ Set.range (puncturedLineι S) := by
  rw [puncturedLineι_range]
  apply (isUnit_appTop_iff _ _).mp
  rw [affineLineLift_coord]
  exact v.isUnit

/-- The morphism to the punctured line with a given coordinate. -/
def puncturedLineLift (W : Over S) (v : Γ(W.left, ⊤)ˣ) : W ⟶ puncturedLine S :=
  Over.homMk (IsOpenImmersion.lift (puncturedLineι S) (affineLineLift W.hom v)
    (affineLineLift_range W.hom v)) (by
      rw [← puncturedLineι_proj, IsOpenImmersion.lift_fac_assoc, affineLineLift_proj])

@[reassoc (attr := simp)]
theorem puncturedLineLift_ι (W : Over S) (v : Γ(W.left, ⊤)ˣ) :
    (puncturedLineLift W v).left ≫ puncturedLineι S = affineLineLift W.hom v :=
  IsOpenImmersion.lift_fac _ _ _

theorem unitsMap_puncturedLineCoord_val {V : Scheme.{u}} (m : V ⟶ (puncturedLine S).left) :
    (unitsMap m (puncturedLineCoord S) : Γ(V, ⊤)) =
      (m ≫ puncturedLineι S).appTop (affineLineCoord S) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Morphisms of `S`-schemes from `W` to the punctured line are the global units on `W`. -/
def puncturedLineEquiv (W : Over S) : (W ⟶ puncturedLine S) ≃ Γ(W.left, ⊤)ˣ where
  toFun h := unitsMap h.left (puncturedLineCoord S)
  invFun v := puncturedLineLift W v
  left_inv h := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono (puncturedLineι S), puncturedLineLift_ι]
    apply affineLine_hom_ext
    · rw [affineLineLift_proj, Category.assoc, puncturedLineι_proj, Over.w]
    · rw [affineLineLift_coord, unitsMap_puncturedLineCoord_val]
  right_inv v := by
    ext1
    rw [unitsMap_puncturedLineCoord_val, puncturedLineLift_ι, affineLineLift_coord]

theorem puncturedLineEquiv_apply {W : Over S} (h : W ⟶ puncturedLine S) :
    puncturedLineEquiv W h = unitsMap h.left (puncturedLineCoord S) := rfl

theorem puncturedLineEquiv_comp {V W : Over S} (g : V ⟶ W) (h : W ⟶ puncturedLine S) :
    puncturedLineEquiv V (g ≫ h) = unitsMap g.left (puncturedLineEquiv W h) :=
  unitsMap_comp g.left h.left _

/-! ### Comparison with the torus -/

/-- The punctured line is the torus. -/
def puncturedLineIso (S : Scheme.{u}) : puncturedLine S ≅ torus S where
  hom := (torusEquiv _).symm (puncturedLineEquiv _ (𝟙 _))
  inv := (puncturedLineEquiv _).symm (torusEquiv _ (𝟙 _))
  hom_inv_id := by
    apply (puncturedLineEquiv _).injective
    rw [puncturedLineEquiv_comp, Equiv.apply_symm_apply, ← torusEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (torusEquiv _).injective
    rw [torusEquiv_comp, Equiv.apply_symm_apply, ← puncturedLineEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]

/-- The coordinate of the torus corresponds to the coordinate of the affine line. -/
theorem torusEquiv_comp_puncturedLineIso_hom {W : Over S} (h : W ⟶ puncturedLine S) :
    torusEquiv W (h ≫ (puncturedLineIso S).hom) = puncturedLineEquiv W h := by
  rw [torusEquiv_comp, puncturedLineIso, Equiv.apply_symm_apply, ← puncturedLineEquiv_comp,
    Category.comp_id]

theorem puncturedLineEquiv_comp_puncturedLineIso_inv {W : Over S} (h : W ⟶ torus S) :
    puncturedLineEquiv W (h ≫ (puncturedLineIso S).inv) = torusEquiv W h := by
  rw [← torusEquiv_comp_puncturedLineIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The value of the torus coordinate is the pullback of the coordinate `t`. -/
theorem torusEquiv_puncturedLineIso_val {W : Over S} (h : W ⟶ puncturedLine S) :
    (torusEquiv W (h ≫ (puncturedLineIso S).hom) : Γ(W.left, ⊤)) =
      (h.left ≫ puncturedLineι S).appTop (affineLineCoord S) := by
  rw [torusEquiv_comp_puncturedLineIso_hom, puncturedLineEquiv_apply,
    unitsMap_puncturedLineCoord_val]

end LaurentCancellation
