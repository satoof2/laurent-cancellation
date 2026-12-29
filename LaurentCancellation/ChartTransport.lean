module

public import LaurentCancellation.Torus
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Fibers and substitutions in Laurent charts

The scheme-theoretic fibers of `D × T ⟶ D` are the spectra of Laurent polynomial rings over the
residue fields. In a Laurent chart the endomorphism `(pr, f)` of `D × T` attached to a global
unit `f` is the substitution of the Laurent polynomial of `f` for the variable, and this local
substitution is the base change of `(pr, f)`.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry Opposite LaurentPolynomial

variable {S : Scheme.{u}} (D : Over S)

/-! ### Fibers of the projection -/

/-- The fiber of `D × T ⟶ D` at `d` is the spectrum of the Laurent polynomial ring over the
residue field. -/
def torusFiberIso (d : D.left) :
    Spec (laurentRing (D.left.residueField d)) ≅ (prod.fst : D ⨯ torus S ⟶ D).left.fiber d :=
  (chart_isPullback D (D.left.fromSpecResidueField d)).isoPullback

@[reassoc (attr := simp)]
theorem torusFiberIso_hom_fiberι (d : D.left) :
    (torusFiberIso D d).hom ≫ (prod.fst : D ⨯ torus S ⟶ D).left.fiberι d =
      chart D (D.left.fromSpecResidueField d) :=
  (chart_isPullback D (D.left.fromSpecResidueField d)).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem torusFiberIso_hom_toResidueField (d : D.left) :
    (torusFiberIso D d).hom ≫ (prod.fst : D ⨯ torus S ⟶ D).left.fiberToSpecResidueField d =
      laurentFst (D.left.residueField d) :=
  (chart_isPullback D (D.left.fromSpecResidueField d)).isoPullback_hom_snd

/-- The Laurent polynomial of a unit at a point `x` of a chart is obtained from the one at the
image of `x` in `D` by extension of residue fields. -/
theorem chartUnit_residue {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) (x : Spec A)
    (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    chartUnit D ((Spec A).fromSpecResidueField x ≫ g) f =
      Units.map (laurentMap (g.residueFieldMap x).hom).toMonoidHom
        (chartUnit D (D.left.fromSpecResidueField (g x)) f) := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, chartUnit_restrict]

/-! ### Substitutions -/

section Subst

variable {A : CommRingCat.{u}}

/-- The endomorphism of `Spec A[T;T⁻¹]` given by the substitution `T ↦ v`. -/
def chartSubst (v : A[T;T⁻¹]ˣ) : Spec (laurentRing A) ⟶ Spec (laurentRing A) :=
  Spec.map (CommRingCat.ofHom (eval₂ C v))

@[reassoc (attr := simp)]
theorem chartSubst_fst (v : A[T;T⁻¹]ˣ) : chartSubst v ≫ laurentFst A = laurentFst A := by
  unfold chartSubst laurentFst
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact eval₂_comp_C _ _

@[simp] theorem chartSubst_unit (v : A[T;T⁻¹]ˣ) :
    unitsMap (chartSubst v) (laurentUnit A) = (specUnits (laurentRing A)).symm v := by
  refine (unitsMap_specMap_symm _ _).trans ?_
  exact congrArg (specUnits (laurentRing A)).symm (map_eval₂_tUnit _ _)

end Subst

variable {D}

/-- The endomorphism `(pr, f)` of `D × T` attached to a global unit `f`. -/
def coordMap (f : Γ((D ⨯ torus S).left, ⊤)ˣ) : D ⨯ torus S ⟶ D ⨯ torus S :=
  prod.lift prod.fst ((torusEquiv _).symm f)

@[reassoc (attr := simp)]
theorem coordMap_fst (f : Γ((D ⨯ torus S).left, ⊤)ˣ) : coordMap f ≫ prod.fst = prod.fst :=
  prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem coordMap_left_fst (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    (coordMap f).left ≫ (prod.fst : D ⨯ torus S ⟶ D).left =
      (prod.fst : D ⨯ torus S ⟶ D).left := by
  rw [← Over.comp_left, coordMap_fst]

@[simp] theorem coordMap_coord (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    unitsMap (coordMap f).left (coord D) = f := by
  rw [coord, ← torusEquiv_comp, coordMap, prod.lift_snd, Equiv.apply_symm_apply]

variable (D) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left)

/-- In a chart the morphism `(pr, f)` is the substitution of the Laurent polynomial of `f`. -/
@[reassoc]
theorem chartSubst_chart (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    chartSubst (chartUnit D g f) ≫ chart D g = chart D g ≫ (coordMap f).left := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, Category.assoc, chart_fst, chartSubst_fst_assoc, coordMap_left_fst,
      chart_fst]
  · rw [unitsMap_comp, unitsMap_comp, chart_coord, chartSubst_unit, coordMap_coord]
    exact MulEquiv.symm_apply_apply _ _

/-- The local substitution is the base change of `(pr, f)` along the chart. -/
theorem chartSubst_isPullback (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    IsPullback (chart D g) (chartSubst (chartUnit D g f)) (coordMap f).left (chart D g) := by
  refine IsPullback.of_bot ?_ (chartSubst_chart D g f).symm (chart_isPullback D g)
  rw [chartSubst_fst, coordMap_left_fst]
  exact chart_isPullback D g

end LaurentCancellation
