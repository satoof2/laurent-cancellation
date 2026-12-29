module

public import LaurentCancellation.Alignment
public import LaurentCancellation.Slice
public import LaurentCancellation.TorusBaseChange

/-!
# Restriction to the unit section and base change

The aligned isomorphism restricts over the unit section to an isomorphism `X × T ≅ Y`. For a
morphism `s : S' ⟶ S` and the base change `F'` of `F`, read through the standard comparisons of
products, the level sets, the automorphisms `A` and `B`, the aligned isomorphism, the unit fiber
and the resulting isomorphism formed from `F'` are the base changes of those formed from `F`.
No hypothesis on `s`, `X` or `Y` is needed.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

variable {S S' : Scheme.{u}} {X Y : Over S}

/-! ### Restriction to the unit section -/

theorem sliceSection_eq_unitSection (D : Over S) :
    sliceSection Over.mkIdTerminal (oneSection S) D = unitSection D :=
  congrArg (prod.lift (𝟙 D)) (comp_oneSection _)

section Shorten

variable (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S)

/-- The isomorphism `X × T ≅ Y` obtained from the aligned isomorphism over the unit section. -/
def shorten : X ⨯ torus S ≅ Y :=
  sliceIso Over.mkIdTerminal (oneSection S) (alignedIso F) (alignedIso_hom_snd F)

theorem shorten_hom :
    (shorten F).hom = unitSection (X ⨯ torus S) ≫ (alignedIso F).hom ≫ prod.fst := by
  rw [← sliceSection_eq_unitSection]
  rfl

theorem shorten_inv :
    (shorten F).inv = unitSection Y ≫ (alignedIso F).inv ≫ prod.fst := by
  rw [← sliceSection_eq_unitSection]
  rfl

/-- The aligned isomorphism carries the unit section to the unit section. -/
@[reassoc]
theorem shorten_hom_unitSection :
    (shorten F).hom ≫ unitSection Y = unitSection (X ⨯ torus S) ≫ (alignedIso F).hom := by
  rw [← sliceSection_eq_unitSection, ← sliceSection_eq_unitSection]
  exact sliceIso_hom_section _ _ _ _

/-- The locus `u = 1` in `(X × T) × T`, parametrized by `X × T`. -/
def unitFiber : X ⨯ torus S ⟶ (X ⨯ torus S) ⨯ torus S :=
  unitSection (X ⨯ torus S) ≫ (alignA F).inv

/-- `unitFiber F` is the fiber over the unit section of the common coordinate `u`. -/
theorem unitFiber_isPullback :
    IsPullback (unitFiber F) (Over.mkIdTerminal.from _) ((alignA F).hom ≫ prod.snd)
      (oneSection S) := by
  have h := sliceSection_isPullback Over.mkIdTerminal (oneSection S) (X ⨯ torus S)
  rw [sliceSection_eq_unitSection] at h
  exact h.of_iso (Iso.refl _) (alignA F).symm (Iso.refl _) (Iso.refl _)
    (by simp [unitFiber]) (by simp) (by simp) (by simp)

/-- The first presentation identifies the unit fiber with `X × T` by `(p, r)`. -/
@[reassoc]
theorem unitFiber_alignA_fst : unitFiber F ≫ (alignA F).hom ≫ prod.fst = 𝟙 _ := by
  simp [unitFiber]

/-- The second presentation identifies the unit fiber with `Y` by `q`. -/
@[reassoc]
theorem unitFiber_fst : unitFiber F ≫ F.hom ≫ prod.fst = (shorten F).hom := by
  simp [shorten_hom, unitFiber, alignedIso, alignB_hom_fst]

end Shorten

/-! ### Compatibility with torus maps -/

section Pullback

theorem IsTorusMap.unitSection_comp {D' : Over S'} {D : Over S}
    {k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left} {l : D'.left ⟶ D.left}
    (hk : IsTorusMap k l) :
    (unitSection D').left ≫ k = l ≫ (unitSection D).left := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, hk.fst, ← Category.assoc, ← Over.comp_left, unitSection_fst,
      Category.assoc, ← Over.comp_left, unitSection_fst, Over.id_left, Over.id_left,
      Category.id_comp, Category.comp_id]
  · rw [unitsMap_comp, unitsMap_comp, hk.coord, unitSection_coord, unitSection_coord, map_one]

variable {X' Y' : Over S'} {F' : (X' ⨯ torus S') ⨯ torus S' ≅ Y' ⨯ torus S'}
  {F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S}
  {k₀ : X'.left ⟶ X.left} {k₁ : (X' ⨯ torus S').left ⟶ (X ⨯ torus S).left}
  {k₂ : ((X' ⨯ torus S') ⨯ torus S').left ⟶ ((X ⨯ torus S) ⨯ torus S).left}
  {n : Y'.left ⟶ Y.left} {m : (Y' ⨯ torus S').left ⟶ (Y ⨯ torus S).left}

theorem degW_pullback {D' : Over S'} {D : Over S} {G' : D' ⨯ torus S' ≅ Y' ⨯ torus S'}
    {G : D ⨯ torus S ≅ Y ⨯ torus S} {k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left}
    {l : D'.left ⟶ D.left} (hk : IsTorusMap k l) (hm : IsTorusMap m n)
    (h : G'.hom.left ≫ m = k ≫ G.hom.left) (w : (D' ⨯ torus S').left) :
    degW G' w = degW G (k w) := by
  rw [degW, degW, ← hm.coord, ← unitsMap_comp, h, unitsMap_comp,
    fiberDegree_pullback hk.fst hk.coord, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hk.fst]

theorem unitFiber_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (unitFiber F').left ≫ k₂ = k₁ ≫ (unitFiber F).left := by
  rw [unitFiber, unitFiber, Over.comp_left, Over.comp_left, Category.assoc,
    iso_inv_square _ _ (alignA_pullback h₁ h₂ hm h), ← Category.assoc, h₂.unitSection_comp,
    Category.assoc]

theorem shorten_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (shorten F').hom.left ≫ n = k₁ ≫ (shorten F).hom.left := by
  rw [← unitFiber_fst, ← unitFiber_fst]
  simp only [Over.comp_left, Category.assoc]
  rw [← hm.fst, reassoc_of% h, reassoc_of% (unitFiber_pullback h₁ h₂ hm h)]

end Pullback

/-! ### Base change along `s : S' ⟶ S` -/

section BaseChange

variable (s : S' ⟶ S)

/-- Morphisms to a base change over `S'` are determined by the projection. -/
theorem baseProj_hom_ext {V : Over S'} {W : Over S} {f g : V ⟶ (Over.pullback s).obj W}
    (h : f.left ≫ baseProj s W = g.left ≫ baseProj s W) : f = g :=
  Over.OverMorphism.ext <| (baseProj_isPullback s W).hom_ext h <| by rw [Over.w, Over.w]

theorem prodTorusProj_isTorusMap (D : Over S) :
    IsTorusMap (prodTorusProj s D) (baseProj s D) :=
  ⟨prodTorusProj_fst s D, prodTorusProj_coord s D⟩

theorem prodTorusProj_hom_ext {V : Over S'} {D : Over S}
    {f g : V ⟶ (Over.pullback s).obj D ⨯ torus S'}
    (h : f.left ≫ prodTorusProj s D = g.left ≫ prodTorusProj s D) : f = g := by
  rw [← cancel_mono (prodTorusBaseIso s D).inv]
  apply baseProj_hom_ext
  simpa only [prodTorusProj, Over.comp_left, Category.assoc] using h

/-- The base change of `(X × T) × T` is `(X' × T') × T'`. -/
def twoTorusBaseIso (X : Over S) :
    (Over.pullback s).obj ((X ⨯ torus S) ⨯ torus S) ≅
      ((Over.pullback s).obj X ⨯ torus S') ⨯ torus S' :=
  prodTorusBaseIso s (X ⨯ torus S) ≪≫ prod.mapIso (prodTorusBaseIso s X) (Iso.refl _)

/-- The projection of `(X' × T') × T'` to `(X × T) × T`. -/
def twoTorusProj (X : Over S) :
    (((Over.pullback s).obj X ⨯ torus S') ⨯ torus S').left ⟶ ((X ⨯ torus S) ⨯ torus S).left :=
  (torusMap (prodTorusBaseIso s X).inv).left ≫ prodTorusProj s (X ⨯ torus S)

@[reassoc]
theorem twoTorusBaseIso_hom_proj (X : Over S) :
    (twoTorusBaseIso s X).hom.left ≫ twoTorusProj s X = baseProj s _ := by
  have e : (twoTorusBaseIso s X).hom ≫ torusMap (prodTorusBaseIso s X).inv =
      (prodTorusBaseIso s (X ⨯ torus S)).hom := by
    apply Limits.prod.hom_ext <;> simp [twoTorusBaseIso, torusMap]
  rw [twoTorusProj, ← Category.assoc, ← Over.comp_left, e, prodTorusBaseIso_hom_proj]

theorem twoTorusProj_isTorusMap (X : Over S) :
    IsTorusMap (twoTorusProj s X) (prodTorusProj s X) where
  fst := by
    rw [twoTorusProj, Category.assoc, prodTorusProj_fst, ← Category.assoc, ← Over.comp_left,
      torusMap_fst, Over.comp_left, Category.assoc]
    rfl
  coord := by rw [twoTorusProj, unitsMap_comp, prodTorusProj_coord, torusMap_coord]

theorem twoTorusProj_hom_ext {V : Over S'}
    {f g : V ⟶ ((Over.pullback s).obj X ⨯ torus S') ⨯ torus S'}
    (h : f.left ≫ twoTorusProj s X = g.left ≫ twoTorusProj s X) : f = g := by
  have key : (twoTorusBaseIso s X).inv.left ≫ baseProj s _ = twoTorusProj s X := by
    rw [← twoTorusBaseIso_hom_proj, ← Category.assoc, iso_inv_hom_left, Category.id_comp]
  rw [← cancel_mono (twoTorusBaseIso s X).inv]
  apply baseProj_hom_ext
  simpa only [Over.comp_left, Category.assoc, key] using h

/-- The base change of `F`, read through the comparisons of products. -/
def baseIso (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S) :
    ((Over.pullback s).obj X ⨯ torus S') ⨯ torus S' ≅ (Over.pullback s).obj Y ⨯ torus S' :=
  (twoTorusBaseIso s X).symm ≪≫ (Over.pullback s).mapIso F ≪≫ prodTorusBaseIso s Y

variable (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S)

theorem baseIso_proj :
    (baseIso s F).hom.left ≫ prodTorusProj s Y = twoTorusProj s X ≫ F.hom.left := by
  have h : (twoTorusBaseIso s X).hom ≫ (baseIso s F).hom =
      (Over.pullback s).map F.hom ≫ (prodTorusBaseIso s Y).hom := by simp [baseIso]
  have h' := congrArg (fun f => f.left ≫ prodTorusProj s Y) h
  simp only [Over.comp_left, Category.assoc, prodTorusBaseIso_hom_proj, pullbackMap_baseProj,
    ← twoTorusBaseIso_hom_proj] at h'
  rw [← Category.id_comp ((baseIso s F).hom.left ≫ _), ← iso_inv_hom_left (twoTorusBaseIso s X),
    Category.assoc, h', ← Category.assoc, iso_inv_hom_left, Category.id_comp]

/-- The degrees `(a, c)` on `Y'` are pulled back from `Y`. -/
theorem degPair_baseIso (y : ((Over.pullback s).obj Y).left) :
    degPair (baseIso s F) y = degPair F (baseProj s Y y) :=
  degPair_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F) y

/-- The level sets of the degrees `(a, c)` are pulled back. -/
theorem levelOpen_degPairW_baseIso (i : ℤ × ℤ) :
    levelOpen (isLocallyConstant_degPairW (baseIso s F)) i =
      twoTorusProj s X ⁻¹ᵁ levelOpen (isLocallyConstant_degPairW F) i :=
  levelOpen_preimage _ _ _ (degPairW_pullback (prodTorusProj_isTorusMap s X)
    (twoTorusProj_isTorusMap s X) (prodTorusProj_isTorusMap s Y) (baseIso_proj s F)) i

theorem secondIso_baseIso_proj :
    (secondIso (baseIso s F)).hom.left ≫ prodTorusProj s Y =
      twoTorusProj s X ≫ (secondIso F).hom.left :=
  secondIso_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F)

/-- The level sets of the degree `b` are pulled back. -/
theorem levelOpen_degW_baseIso (b : ℤ) :
    levelOpen (isLocallyConstant_degW (secondIso (baseIso s F))) b =
      twoTorusProj s X ⁻¹ᵁ levelOpen (isLocallyConstant_degW (secondIso F)) b :=
  levelOpen_preimage _ _ _ (degW_pullback (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (secondIso_baseIso_proj s F)) b

/-- The common coordinate `u` is pulled back. -/
theorem commonUnit_baseIso :
    commonUnit (secondIso (baseIso s F)) =
      unitsMap (twoTorusProj s X) (commonUnit (secondIso F)) :=
  (commonUnit_pullback (twoTorusProj_isTorusMap s X) (prodTorusProj_isTorusMap s Y)
    (secondIso_baseIso_proj s F)).symm

/-- The automorphism `A` commutes with base change, and so does its inverse. -/
theorem alignA_baseIso :
    alignA (baseIso s F) =
      (twoTorusBaseIso s X).symm ≪≫ (Over.pullback s).mapIso (alignA F) ≪≫
        twoTorusBaseIso s X := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
  apply twoTorusProj_hom_ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Over.comp_left, Category.assoc,
    twoTorusBaseIso_hom_proj, pullbackMap_baseProj]
  rw [alignA_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F), twoTorusBaseIso_hom_proj_assoc]

/-- The automorphism `B` commutes with base change, and so does its inverse. -/
theorem alignB_baseIso :
    alignB (baseIso s F) =
      (prodTorusBaseIso s Y).symm ≪≫ (Over.pullback s).mapIso (alignB F) ≪≫
        prodTorusBaseIso s Y := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
  apply prodTorusProj_hom_ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Over.comp_left, Category.assoc,
    prodTorusBaseIso_hom_proj, pullbackMap_baseProj]
  rw [alignB_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F), prodTorusBaseIso_hom_proj_assoc]

/-- The aligned isomorphism commutes with base change. -/
theorem alignedIso_baseIso : alignedIso (baseIso s F) = baseIso s (alignedIso F) := by
  apply Iso.ext
  apply prodTorusProj_hom_ext
  rw [baseIso_proj]
  exact alignedIso_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F)

/-- The unit fiber commutes with base change. -/
@[reassoc]
theorem unitFiber_baseIso :
    (prodTorusBaseIso s X).hom ≫ unitFiber (baseIso s F) =
      (Over.pullback s).map (unitFiber F) ≫ (twoTorusBaseIso s X).hom := by
  apply twoTorusProj_hom_ext
  simp only [Over.comp_left, Category.assoc, twoTorusBaseIso_hom_proj, pullbackMap_baseProj]
  rw [unitFiber_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F), prodTorusBaseIso_hom_proj_assoc]

/-- Theorem 1.1, last assertion: the isomorphism `X × T ≅ Y` commutes with every base change. -/
theorem shorten_baseIso :
    shorten (baseIso s F) =
      (prodTorusBaseIso s X).symm ≪≫ (Over.pullback s).mapIso (shorten F) := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
  apply baseProj_hom_ext
  simp only [Functor.mapIso_hom, Over.comp_left, Category.assoc, pullbackMap_baseProj]
  rw [shorten_pullback (prodTorusProj_isTorusMap s X) (twoTorusProj_isTorusMap s X)
    (prodTorusProj_isTorusMap s Y) (baseIso_proj s F), prodTorusBaseIso_hom_proj_assoc]

end BaseChange

end LaurentCancellation
