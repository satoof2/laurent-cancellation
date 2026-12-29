module

public import LaurentCancellation.Torus
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Base change of the split torus

For an arbitrary morphism `s : S' ⟶ S` of schemes, the functor `Over.pullback s` carries the
torus, its unit section, the products `D × T`, their coordinates and the morphisms between them
to the corresponding data over `S'`.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

variable {S S' : Scheme.{u}}

/-! ### The projection from a base change -/

/-- The projection from the base change of `W` to `W`. -/
def baseProj (s : S' ⟶ S) (W : Over S) : ((Over.pullback s).obj W).left ⟶ W.left :=
  pullback.fst W.hom s

/-- The base change is the fibre product. -/
theorem baseProj_isPullback (s : S' ⟶ S) (W : Over S) :
    IsPullback (baseProj s W) ((Over.pullback s).obj W).hom W.hom s :=
  IsPullback.of_hasPullback W.hom s

@[reassoc]
theorem pullbackMap_baseProj (s : S' ⟶ S) {W D : Over S} (h : W ⟶ D) :
    ((Over.pullback s).map h).left ≫ baseProj s D = baseProj s W ≫ h.left :=
  pullback.lift_fst _ _ _

/-! ### The torus and its functor of points -/

/-- The projection from the torus over `S` to the absolute torus. -/
def absProj (S : Scheme.{u}) : (torus S).left ⟶ absTorus.{u} :=
  (Over.forgetAdjStar S).counit.app absTorus

theorem torusEquiv_eq_absTorusEquiv (W : Over S) (h : W ⟶ torus S) :
    torusEquiv W h = absTorusEquiv W.left (h.left ≫ absProj S) :=
  congrArg (absTorusEquiv W.left) (Adjunction.homEquiv_symm_apply _ _ _ _)

/-- The base change of the torus is the torus. -/
def torusBaseIso (s : S' ⟶ S) : (Over.pullback s).obj (torus S) ≅ torus S' :=
  (Over.starPullbackIsoStar s).app absTorus

@[reassoc]
theorem torusBaseIso_absProj (s : S' ⟶ S) :
    (torusBaseIso s).hom.left ≫ absProj S' = baseProj s (torus S) ≫ absProj S := by
  unfold absProj torusBaseIso baseProj
  rw [Over.forgetAdjStar_counit_app, Over.forgetAdjStar_counit_app]
  have h : ((pullbackSymmetry (prod.fst : S ⨯ absTorus ⟶ S) s).hom ≫
      (pullbackProdFstIsoProd s absTorus).hom) ≫ prod.snd = pullback.fst _ _ ≫ prod.snd := by
    simp
  simp only [Iso.app_hom, Over.starPullbackIsoStar_hom_app_left]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ prod.snd) ?_)
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The unit defined by a morphism to the torus is pulled back under base change. -/
theorem torusEquiv_baseChange (s : S' ⟶ S) {W : Over S} (h : W ⟶ torus S) :
    torusEquiv ((Over.pullback s).obj W) ((Over.pullback s).map h ≫ (torusBaseIso s).hom) =
      unitsMap (baseProj s W) (torusEquiv W h) := by
  rw [torusEquiv_eq_absTorusEquiv, torusEquiv_eq_absTorusEquiv, ← absTorusEquiv_comp,
    Over.comp_left, Category.assoc, torusBaseIso_absProj, pullbackMap_baseProj_assoc]

@[reassoc]
theorem oneHom_baseChange (s : S' ⟶ S) (W : Over S) :
    (Over.pullback s).map (oneHom W) ≫ (torusBaseIso s).hom = oneHom ((Over.pullback s).obj W) := by
  apply (torusEquiv _).injective
  rw [torusEquiv_baseChange, torusEquiv_oneHom, torusEquiv_oneHom, map_one]

/-- The unit section is compatible with base change. The morphism `a` is the unique one, from
the base change of the terminal object over `S` to the terminal object over `S'`. -/
theorem oneSection_baseChange (s : S' ⟶ S)
    (a : (Over.pullback s).obj (Over.mk (𝟙 S)) ⟶ Over.mk (𝟙 S')) :
    (Over.pullback s).map (oneSection S) ≫ (torusBaseIso s).hom = a ≫ oneSection S' :=
  (oneHom_baseChange s _).trans (comp_oneSection a).symm

/-! ### Products with the torus -/

/-- The base change of `D × T` is the product of the base change of `D` with the torus. -/
def prodTorusBaseIso (s : S' ⟶ S) (D : Over S) :
    (Over.pullback s).obj (D ⨯ torus S) ≅ (Over.pullback s).obj D ⨯ torus S' :=
  PreservesLimitPair.iso (Over.pullback s) D (torus S) ≪≫
    prod.mapIso (Iso.refl _) (torusBaseIso s)

@[reassoc (attr := simp)]
theorem prodTorusBaseIso_hom_fst (s : S' ⟶ S) (D : Over S) :
    (prodTorusBaseIso s D).hom ≫ prod.fst = (Over.pullback s).map prod.fst := by
  simp [prodTorusBaseIso]

@[reassoc (attr := simp)]
theorem prodTorusBaseIso_hom_snd (s : S' ⟶ S) (D : Over S) :
    (prodTorusBaseIso s D).hom ≫ prod.snd =
      (Over.pullback s).map prod.snd ≫ (torusBaseIso s).hom := by
  simp [prodTorusBaseIso]

theorem prodTorusBaseIso_coord (s : S' ⟶ S) (D : Over S) :
    unitsMap (prodTorusBaseIso s D).hom.left (coord ((Over.pullback s).obj D)) =
      unitsMap (baseProj s (D ⨯ torus S)) (coord D) := by
  rw [coord, ← torusEquiv_comp, prodTorusBaseIso_hom_snd, torusEquiv_baseChange, coord]

/-- The unit section of `D × T` is compatible with base change. -/
@[reassoc]
theorem unitSection_baseChange (s : S' ⟶ S) (D : Over S) :
    (Over.pullback s).map (unitSection D) ≫ (prodTorusBaseIso s D).hom =
      unitSection ((Over.pullback s).obj D) := by
  apply Limits.prod.hom_ext
  · rw [Category.assoc, prodTorusBaseIso_hom_fst, ← Functor.map_comp, unitSection_fst,
      CategoryTheory.Functor.map_id, unitSection_fst]
  · rw [Category.assoc, prodTorusBaseIso_hom_snd, ← Functor.map_comp_assoc, unitSection_snd,
      oneHom_baseChange, unitSection_snd]

/-- The comparison of products is natural in the first factor. -/
@[reassoc]
theorem torusMap_baseChange (s : S' ⟶ S) {W D : Over S} (h : W ⟶ D) :
    (Over.pullback s).map (torusMap h) ≫ (prodTorusBaseIso s D).hom =
      (prodTorusBaseIso s W).hom ≫ torusMap ((Over.pullback s).map h) := by
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Category.assoc, prodTorusBaseIso_hom_fst, torusMap_fst,
      prodTorusBaseIso_hom_fst_assoc, ← Functor.map_comp, ← Functor.map_comp, torusMap_fst]
  · rw [Category.assoc, Category.assoc, prodTorusBaseIso_hom_snd, torusMap, torusMap, prod.map_snd,
      Category.comp_id, prodTorusBaseIso_hom_snd, ← Functor.map_comp_assoc, prod.map_snd,
      Category.comp_id]

/-! ### The projection to the original product -/

/-- The projection from the product over `S'` to the product over `S`. -/
def prodTorusProj (s : S' ⟶ S) (D : Over S) :
    ((Over.pullback s).obj D ⨯ torus S').left ⟶ (D ⨯ torus S).left :=
  (prodTorusBaseIso s D).inv.left ≫ baseProj s (D ⨯ torus S)

@[reassoc]
theorem prodTorusBaseIso_hom_proj (s : S' ⟶ S) (D : Over S) :
    (prodTorusBaseIso s D).hom.left ≫ prodTorusProj s D = baseProj s (D ⨯ torus S) := by
  rw [prodTorusProj, ← Over.comp_left_assoc, Iso.hom_inv_id, Over.id_left, Category.id_comp]

@[reassoc]
theorem prodTorusProj_fst (s : S' ⟶ S) (D : Over S) :
    prodTorusProj s D ≫ (prod.fst : D ⨯ torus S ⟶ D).left =
      (prod.fst : (Over.pullback s).obj D ⨯ torus S' ⟶ _).left ≫ baseProj s D := by
  rw [prodTorusProj, Category.assoc, ← pullbackMap_baseProj, ← prodTorusBaseIso_hom_fst,
    ← Over.comp_left_assoc, Iso.inv_hom_id_assoc]

theorem prodTorusProj_coord (s : S' ⟶ S) (D : Over S) :
    unitsMap (prodTorusProj s D) (coord D) = coord ((Over.pullback s).obj D) := by
  rw [prodTorusProj, unitsMap_comp, ← prodTorusBaseIso_coord, ← unitsMap_comp, ← Over.comp_left,
    Iso.inv_hom_id, Over.id_left, unitsMap_id]

@[reassoc]
theorem unitSection_prodTorusProj (s : S' ⟶ S) (D : Over S) :
    (unitSection ((Over.pullback s).obj D)).left ≫ prodTorusProj s D =
      baseProj s D ≫ (unitSection D).left := by
  rw [← unitSection_baseChange, Over.comp_left, Category.assoc, prodTorusBaseIso_hom_proj,
    pullbackMap_baseProj]

@[reassoc]
theorem torusMap_prodTorusProj (s : S' ⟶ S) {W D : Over S} (h : W ⟶ D) :
    (torusMap ((Over.pullback s).map h)).left ≫ prodTorusProj s D =
      prodTorusProj s W ≫ (torusMap h).left := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, prodTorusProj_fst, ← Over.comp_left_assoc, torusMap_fst, Over.comp_left,
      Category.assoc, pullbackMap_baseProj, Category.assoc, ← Over.comp_left, torusMap_fst,
      Over.comp_left, prodTorusProj_fst_assoc]
  · rw [unitsMap_comp, prodTorusProj_coord, torusMap_coord, unitsMap_comp, torusMap_coord,
      prodTorusProj_coord]

end LaurentCancellation
