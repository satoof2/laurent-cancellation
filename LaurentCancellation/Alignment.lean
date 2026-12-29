module

public import LaurentCancellation.Monomial
public import LaurentCancellation.LevelGlue
public import LaurentCancellation.Descent
public import LaurentCancellation.FiberDegree

/-!
# Alignment of two torus presentations

Let `F : (X × T) × T ≅ Y × T` be an isomorphism over an arbitrary scheme `S`. We construct an
automorphism `alignA F` over `X` and an automorphism `alignB F` over `Y` such that the composite
`(alignA F)⁻¹ ≫ F ≫ alignB F` preserves the last projection to `T`. The exponents used are
locally constant and may take infinitely many values. The construction depends only on the
choice `basis`, and it commutes with all pullbacks preserving the coordinates.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

/-! ### Units prescribed on the levels of a locally constant function -/

section LevelUnit

variable {W W' : Scheme.{u}} {I : Type v} {h : W → I} {h' : W' → I}

/-- The unit which on the level `i` is the restriction of `v i`. -/
def levelUnit (hh : IsLocallyConstant h) (v : I → Γ(W, ⊤)ˣ) : Γ(W, ⊤)ˣ :=
  absTorusEquiv W (levelGlue hh fun i => (levelOpen hh i).ι ≫ (absTorusEquiv W).symm (v i))

theorem unitsMap_ι_levelUnit (hh : IsLocallyConstant h) (v : I → Γ(W, ⊤)ˣ) (i : I) :
    unitsMap (levelOpen hh i).ι (levelUnit hh v) = unitsMap (levelOpen hh i).ι (v i) := by
  rw [levelUnit, ← absTorusEquiv_comp, ι_levelGlue, absTorusEquiv_comp, Equiv.apply_symm_apply]

/-- Units agreeing on every level are equal. -/
theorem levelUnit_ext (hh : IsLocallyConstant h) {f g : Γ(W, ⊤)ˣ}
    (e : ∀ i, unitsMap (levelOpen hh i).ι f = unitsMap (levelOpen hh i).ι g) : f = g := by
  apply (absTorusEquiv W).symm.injective
  refine level_hom_ext hh fun i => (absTorusEquiv _).injective ?_
  rw [absTorusEquiv_comp, absTorusEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e]

/-- Pullback along a morphism into one level. -/
theorem unitsMap_levelUnit_of_const (hh : IsLocallyConstant h) (v : I → Γ(W, ⊤)ˣ)
    (k : W' ⟶ W) (i : I) (hk : ∀ x, h (k x) = i) :
    unitsMap k (levelUnit hh v) = unitsMap k (v i) := by
  have hr : Set.range k ⊆ Set.range (levelOpen hh i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hk x
  rw [← IsOpenImmersion.lift_fac (levelOpen hh i).ι k hr, unitsMap_comp, unitsMap_comp,
    unitsMap_ι_levelUnit]

/-- Prescribed units commute with pullback. -/
theorem unitsMap_levelUnit (hh : IsLocallyConstant h) (hh' : IsLocallyConstant h') (k : W' ⟶ W)
    (E : ∀ x, h' x = h (k x)) (v : I → Γ(W, ⊤)ˣ) :
    unitsMap k (levelUnit hh v) = levelUnit hh' fun i => unitsMap k (v i) := by
  refine levelUnit_ext hh' fun i => ?_
  rw [unitsMap_ι_levelUnit, ← unitsMap_comp, ← unitsMap_comp]
  refine unitsMap_levelUnit_of_const hh v _ i fun x => ?_
  rw [Scheme.Hom.comp_apply, ← E]
  exact level_ι_apply hh' i x

/-- Pullback of a pair of units. -/
def pairMap (k : W' ⟶ W) (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ) : Γ(W', ⊤)ˣ × Γ(W', ⊤)ˣ :=
  (unitsMap k p.1, unitsMap k p.2)

theorem pairMap_monomial (k : W' ⟶ W) (B : Basis) (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ) :
    pairMap k (B.monomial p) = B.monomial (pairMap k p) := by
  simp only [pairMap, Basis.monomial, map_mul, map_zpow]

/-- The monomial change of a pair of units with a basis prescribed on every level. -/
def levelMonomial (hh : IsLocallyConstant h) (B : I → Basis) (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ) :
    Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ :=
  (levelUnit hh fun i => ((B i).monomial p).1, levelUnit hh fun i => ((B i).monomial p).2)

theorem pairMap_ι_levelMonomial (hh : IsLocallyConstant h) (B : I → Basis)
    (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ) (i : I) :
    pairMap (levelOpen hh i).ι (levelMonomial hh B p) =
      pairMap (levelOpen hh i).ι ((B i).monomial p) :=
  Prod.ext (unitsMap_ι_levelUnit hh _ i) (unitsMap_ι_levelUnit hh _ i)

theorem pairMap_levelMonomial (hh : IsLocallyConstant h) (hh' : IsLocallyConstant h')
    (k : W' ⟶ W) (E : ∀ x, h' x = h (k x)) (B : I → Basis) (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ) :
    pairMap k (levelMonomial hh B p) = levelMonomial hh' B (pairMap k p) := by
  have e := fun i => pairMap_monomial k (B i) p
  refine Prod.ext ((unitsMap_levelUnit hh hh' k E _).trans ?_)
    ((unitsMap_levelUnit hh hh' k E _).trans ?_)
  · exact congrArg (levelUnit hh') (funext fun i => congrArg Prod.fst (e i))
  · exact congrArg (levelUnit hh') (funext fun i => congrArg Prod.snd (e i))

theorem levelMonomial_comp (hh : IsLocallyConstant h) (B B' : I → Basis)
    (p : Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ)
    (hB : ∀ i (q : Γ((levelOpen hh i).toScheme, ⊤)ˣ × Γ((levelOpen hh i).toScheme, ⊤)ˣ),
      (B' i).monomial ((B i).monomial q) = q) :
    levelMonomial hh B' (levelMonomial hh B p) = p := by
  have e : ∀ i, pairMap (levelOpen hh i).ι (levelMonomial hh B' (levelMonomial hh B p)) =
      pairMap (levelOpen hh i).ι p := fun i => by
    rw [pairMap_ι_levelMonomial, pairMap_monomial, pairMap_ι_levelMonomial, pairMap_monomial, hB]
  exact Prod.ext (levelUnit_ext hh fun i => congrArg Prod.fst (e i))
    (levelUnit_ext hh fun i => congrArg Prod.snd (e i))

end LevelUnit

variable {S : Scheme.{u}}

/-- On the fiber over `d` the degree of a prescribed unit is that of the unit chosen there. -/
theorem fiberDegree_levelUnit (D : Over S) {I : Type v} {h : (D ⨯ torus S).left → I}
    (hh : IsLocallyConstant h) (v : I → Γ((D ⨯ torus S).left, ⊤)ˣ) (d : D.left) (i : I)
    (hi : ∀ w, (prod.fst : D ⨯ torus S ⟶ D).left w = d → h w = i) :
    fiberDegree D (levelUnit hh v) d = fiberDegree D (v i) d := by
  have e : chartUnit D (D.left.fromSpecResidueField d) (levelUnit hh v) =
      chartUnit D (D.left.fromSpecResidueField d) (v i) := by
    refine congrArg (specUnits _) (unitsMap_levelUnit_of_const hh v _ i fun x => hi _ ?_)
    rw [← Scheme.Hom.comp_apply, chart_fst, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  unfold fiberDegree
  rw [e]

/-! ### Two torus factors -/

section Twist

variable (X : Over S)

/-- The projection from `(X × T) × T` to `X`. -/
abbrev twoFst : (X ⨯ torus S) ⨯ torus S ⟶ X := prod.fst ≫ prod.fst

/-- The two coordinates of `(X × T) × T`. -/
def coordPair : Γ(((X ⨯ torus S) ⨯ torus S).left, ⊤)ˣ × Γ(((X ⨯ torus S) ⨯ torus S).left, ⊤)ˣ :=
  (unitsMap (prod.fst : (X ⨯ torus S) ⨯ torus S ⟶ _).left (coord X), coord (X ⨯ torus S))

variable {X}

/-- The morphism to `(X × T) × T` with given components. -/
def tripleHom {V : Over S} (f : V ⟶ X) (p : Γ(V.left, ⊤)ˣ × Γ(V.left, ⊤)ˣ) :
    V ⟶ (X ⨯ torus S) ⨯ torus S :=
  (prodTorusEquiv V _).symm ((prodTorusEquiv V X).symm (f, p.1), p.2)

theorem tripleHom_fst {V : Over S} (f : V ⟶ X) (p : Γ(V.left, ⊤)ˣ × Γ(V.left, ⊤)ˣ) :
    tripleHom f p ≫ prod.fst = (prodTorusEquiv V X).symm (f, p.1) :=
  congrArg Prod.fst ((prodTorusEquiv V (X ⨯ torus S)).apply_symm_apply _)

@[reassoc]
theorem tripleHom_twoFst {V : Over S} (f : V ⟶ X) (p : Γ(V.left, ⊤)ˣ × Γ(V.left, ⊤)ˣ) :
    tripleHom f p ≫ twoFst X = f := by
  rw [← Category.assoc, tripleHom_fst]
  exact congrArg Prod.fst ((prodTorusEquiv V X).apply_symm_apply _)

theorem tripleHom_coordPair {V : Over S} (f : V ⟶ X) (p : Γ(V.left, ⊤)ˣ × Γ(V.left, ⊤)ˣ) :
    pairMap (tripleHom f p).left (coordPair X) = p := by
  apply Prod.ext
  · change unitsMap _ (unitsMap _ (coord X)) = _
    rw [← unitsMap_comp, ← Over.comp_left, tripleHom_fst]
    exact congrArg Prod.snd ((prodTorusEquiv V X).apply_symm_apply _)
  · change unitsMap _ (coord (X ⨯ torus S)) = _
    exact congrArg Prod.snd ((prodTorusEquiv V (X ⨯ torus S)).apply_symm_apply _)

/-- Morphisms of schemes to `(X × T) × T` are determined by their three components. -/
theorem triple_left_hom_ext {V : Scheme.{u}} {m n : V ⟶ ((X ⨯ torus S) ⨯ torus S).left}
    (h₁ : m ≫ (twoFst X).left = n ≫ (twoFst X).left)
    (h₂ : pairMap m (coordPair X) = pairMap n (coordPair X)) : m = n := by
  refine prodTorus_left_hom_ext (prodTorus_left_hom_ext ?_ ?_) (congrArg Prod.snd h₂)
  · simpa only [Over.comp_left, Category.assoc] using h₁
  · rw [unitsMap_comp, unitsMap_comp]
    exact congrArg Prod.fst h₂

variable {I : Type v} {h : ((X ⨯ torus S) ⨯ torus S).left → I}

/-- A locally constant function on `(X × T) × T` depends only on the point of `X`. -/
theorem eq_of_twoFst_eq (hh : IsLocallyConstant h) {w w' : ((X ⨯ torus S) ⨯ torus S).left}
    (e : (twoFst X).left w = (twoFst X).left w') : h w = h w' := by
  have key := existsUnique_torusDescend (X ⨯ torus S) hh
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ := key
  obtain ⟨g', ⟨-, rfl⟩, -⟩ := existsUnique_torusDescend X hg
  refine congrArg g' ?_
  simpa only [Over.comp_left, Scheme.Hom.comp_apply] using e

/-- The monomial change of coordinates over `X` with a basis prescribed on every level. -/
def twistHom (hh : IsLocallyConstant h) (B : I → Basis) :
    (X ⨯ torus S) ⨯ torus S ⟶ (X ⨯ torus S) ⨯ torus S :=
  tripleHom (twoFst X) (levelMonomial hh B (coordPair X))

theorem twistHom_comp (hh : IsLocallyConstant h) (B B' : I → Basis)
    (hB : ∀ i (q : Γ((levelOpen hh i).toScheme, ⊤)ˣ × Γ((levelOpen hh i).toScheme, ⊤)ˣ),
      (B' i).monomial ((B i).monomial q) = q) :
    twistHom hh B ≫ twistHom hh B' = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply triple_left_hom_ext
  · rw [← Over.comp_left, ← Over.comp_left, Category.assoc, twistHom, twistHom, tripleHom_twoFst,
      tripleHom_twoFst, Category.id_comp]
  · have hp : ∀ w, h w = h ((twistHom hh B).left w) := fun w => eq_of_twoFst_eq hh <| by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, twistHom, tripleHom_twoFst]
    have e₁ : pairMap (twistHom hh B ≫ twistHom hh B').left (coordPair X) =
        pairMap (twistHom hh B).left (pairMap (twistHom hh B').left (coordPair X)) :=
      Prod.ext (unitsMap_comp _ _ _) (unitsMap_comp _ _ _)
    have e₂ : pairMap (𝟙 ((X ⨯ torus S) ⨯ torus S) : _ ⟶ _).left (coordPair X) = coordPair X :=
      Prod.ext (unitsMap_id _ _) (unitsMap_id _ _)
    rw [e₁, e₂, twistHom, twistHom, tripleHom_coordPair, ← twistHom,
      pairMap_levelMonomial hh hh _ hp, twistHom, tripleHom_coordPair,
      levelMonomial_comp hh B B' _ hB]

/-- The monomial change of coordinates is an automorphism over `X`. -/
def twistIso (hh : IsLocallyConstant h) (B : I → Basis)
    (hB : ∀ i, (B i).h * (B i).t - (B i).j * (B i).s = 1) :
    (X ⨯ torus S) ⨯ torus S ≅ (X ⨯ torus S) ⨯ torus S where
  hom := twistHom hh B
  inv := twistHom hh fun i => (B i).adj
  hom_inv_id := twistHom_comp hh _ _ fun i q => (B i).adj_monomial (hB i) q
  inv_hom_id := twistHom_comp hh _ _ fun i q => (B i).monomial_adj (hB i) q

end Twist

/-! ### The first step: a coordinate of degree zero -/

variable {X Y : Over S}

theorem iso_hom_inv_left {V W : Over S} (e : V ≅ W) : e.hom.left ≫ e.inv.left = 𝟙 _ := by
  rw [← Over.comp_left, e.hom_inv_id, Over.id_left]

theorem iso_inv_hom_left {V W : Over S} (e : V ≅ W) : e.inv.left ≫ e.hom.left = 𝟙 _ := by
  rw [← Over.comp_left, e.inv_hom_id, Over.id_left]

theorem iso_hom_inv_apply {V W : Over S} (e : V ≅ W) (w : W.left) :
    e.hom.left (e.inv.left w) = w := by
  rw [← Scheme.Hom.comp_apply, iso_inv_hom_left]
  rfl

section First

variable (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S)

/-- The degrees `(a, c)` over `Y` of the two coordinates, as a function on `Y`. -/
def degPair (y : Y.left) : ℤ × ℤ :=
  (fiberDegree Y (pairMap F.inv.left (coordPair X)).1 y,
    fiberDegree Y (pairMap F.inv.left (coordPair X)).2 y)

/-- The function `(a, c)` pulled back to `(X × T) × T`. -/
def degPairW (w : ((X ⨯ torus S) ⨯ torus S).left) : ℤ × ℤ :=
  degPair F ((prod.fst : Y ⨯ torus S ⟶ Y).left (F.hom.left w))

theorem isLocallyConstant_degPairW : IsLocallyConstant (degPairW F) :=
  ((isLocallyConstant_fiberDegree Y _).prodMk (isLocallyConstant_fiberDegree Y _)).comp_continuous
    ((prod.fst : Y ⨯ torus S ⟶ Y).left.continuous.comp F.hom.left.continuous)

/-- The automorphism `(p, r, z)` over `X`, built from the fixed choice `basis`. -/
def firstIso : (X ⨯ torus S) ⨯ torus S ≅ (X ⨯ torus S) ⨯ torus S :=
  twistIso (isLocallyConstant_degPairW F) (fun i => basis i.1 i.2) fun i => basis_det i.1 i.2

@[reassoc]
theorem firstIso_hom_twoFst : (firstIso F).hom ≫ twoFst X = twoFst X := tripleHom_twoFst _ _

/-- The new coordinates `(r, z)`. -/
theorem firstIso_coordPair : pairMap (firstIso F).hom.left (coordPair X) =
    levelMonomial (isLocallyConstant_degPairW F) (fun i => basis i.1 i.2) (coordPair X) :=
  tripleHom_coordPair _ _

/-- The second presentation after the change of coordinates over `X`. -/
def secondIso : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S := (firstIso F).symm ≪≫ F

/-- The coordinate `z` has degree zero over `Y`. -/
theorem fiberDegree_secondIso (y : Y.left) :
    fiberDegree Y (unitsMap (secondIso F).inv.left (coord (X ⨯ torus S))) y = 0 := by
  let hh := isLocallyConstant_degPairW F
  have hh' : IsLocallyConstant fun w => degPairW F (F.inv.left w) :=
    hh.comp_continuous F.inv.left.continuous
  have e : unitsMap (secondIso F).inv.left (coord (X ⨯ torus S)) =
      levelUnit hh' fun i => ((basis i.1 i.2).monomial (pairMap F.inv.left (coordPair X))).2 := by
    change unitsMap (F.inv ≫ (firstIso F).hom).left _ = _
    rw [Over.comp_left, unitsMap_comp]
    refine (congrArg (unitsMap F.inv.left) (congrArg Prod.snd (firstIso_coordPair F))).trans ?_
    exact congrArg Prod.snd
      (pairMap_levelMonomial hh hh' F.inv.left (fun _ => rfl) (fun i => basis i.1 i.2) _)
  rw [e, fiberDegree_levelUnit Y hh' _ y (degPair F y) fun w hw => by
    rw [degPairW, iso_hom_inv_apply, hw]]
  exact degree_z (fiberDegreeHom Y y) _ _ _ _ rfl rfl

end First

/-! ### The second step: a common coordinate -/

section Second

variable {D : Over S} (G : D ⨯ torus S ≅ Y ⨯ torus S)

/-- The degree `b` over `D` of the coordinate of `Y × T`, pulled back to `D × T`. -/
def degW (w : (D ⨯ torus S).left) : ℤ :=
  fiberDegree D (unitsMap G.hom.left (coord Y)) ((prod.fst : D ⨯ torus S ⟶ D).left w)

theorem isLocallyConstant_degW : IsLocallyConstant (degW G) :=
  (isLocallyConstant_fiberDegree D _).comp_continuous
    (prod.fst : D ⨯ torus S ⟶ D).left.continuous

/-- The unit `u = y z^(1-b)`. -/
def commonUnit : Γ((D ⨯ torus S).left, ⊤)ˣ :=
  levelUnit (isLocallyConstant_degW G) fun b =>
    unitsMap G.hom.left (coord Y) * coord D ^ (1 - b)

/-- The unit `u` read on `Y × T`. -/
def commonUnitY : Γ((Y ⨯ torus S).left, ⊤)ˣ := unitsMap G.inv.left (commonUnit G)

theorem unitsMap_commonUnitY : unitsMap G.hom.left (commonUnitY G) = commonUnit G := by
  rw [commonUnitY, ← unitsMap_comp, iso_hom_inv_left, unitsMap_id]

theorem fiberDegree_commonUnit (d : D.left) : fiberDegree D (commonUnit G) d = 1 := by
  rw [commonUnit, fiberDegree_levelUnit D _ _ d
    (fiberDegree D (unitsMap G.hom.left (coord Y)) d) fun w hw => by rw [degW, hw],
    fiberDegree_mul, fiberDegree_zpow, fiberDegree_coord]
  ring

theorem fiberDegree_commonUnitY
    (hG : ∀ y, fiberDegree Y (unitsMap G.inv.left (coord D)) y = 0) (y : Y.left) :
    fiberDegree Y (commonUnitY G) y = 1 := by
  have hh' : IsLocallyConstant fun w => degW G (G.inv.left w) :=
    (isLocallyConstant_degW G).comp_continuous G.inv.left.continuous
  obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_torusDescend Y hh'
  rw [commonUnitY, commonUnit, unitsMap_levelUnit _ hh' _ fun _ => rfl,
    fiberDegree_levelUnit Y hh' _ y (g y) fun w hw => by rw [← congrFun hg w, hw],
    map_mul, map_zpow, ← unitsMap_comp, iso_inv_hom_left, unitsMap_id, fiberDegree_mul,
    fiberDegree_zpow, fiberDegree_coord, hG, mul_zero, add_zero]

end Second

/-! ### The aligned isomorphism -/

section Main

variable (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S)

/-- The automorphism `(pr, u)` of `(X × T) × T` over `X × T`. -/
def commonIso : (X ⨯ torus S) ⨯ torus S ≅ (X ⨯ torus S) ⨯ torus S :=
  coordIso (commonUnit (secondIso F)) fun d => .inl (fiberDegree_commonUnit _ d)

/-- The automorphism `A = (p, r, u)` over `X`. -/
def alignA : (X ⨯ torus S) ⨯ torus S ≅ (X ⨯ torus S) ⨯ torus S := firstIso F ≪≫ commonIso F

/-- The automorphism `B = (q, u) ∘ F⁻¹` over `Y`. -/
def alignB : Y ⨯ torus S ≅ Y ⨯ torus S :=
  coordIso (commonUnitY (secondIso F)) fun y =>
    .inl (fiberDegree_commonUnitY _ (fiberDegree_secondIso F) y)

@[reassoc]
theorem alignA_hom_twoFst : (alignA F).hom ≫ twoFst X = twoFst X := by
  change ((firstIso F).hom ≫ coordMap _) ≫ prod.fst ≫ prod.fst = _
  rw [Category.assoc, coordMap_fst_assoc, firstIso_hom_twoFst]

@[reassoc]
theorem alignB_hom_fst : (alignB F).hom ≫ prod.fst = prod.fst := coordMap_fst _

/-- The composite `B ∘ F ∘ A⁻¹`. -/
def alignedIso : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S := (alignA F).symm ≪≫ F ≪≫ alignB F

theorem alignedIso_coord : unitsMap (alignedIso F).hom.left (coord Y) = coord (X ⨯ torus S) := by
  have e : (alignedIso F).hom =
      (commonIso F).inv ≫ (secondIso F).hom ≫ coordMap (commonUnitY (secondIso F)) := by
    change ((commonIso F).inv ≫ (firstIso F).inv) ≫ F.hom ≫ _ =
      (commonIso F).inv ≫ ((firstIso F).inv ≫ F.hom) ≫ _
    simp only [Category.assoc]
    rfl
  rw [e, Over.comp_left, Over.comp_left, unitsMap_comp, unitsMap_comp, coordMap_coord,
    unitsMap_commonUnitY]
  exact coordIso_inv_unit _ _

/-- The composite `B ∘ F ∘ A⁻¹` preserves the last projection. -/
@[reassoc]
theorem alignedIso_hom_snd : (alignedIso F).hom ≫ prod.snd = prod.snd := by
  apply (torusEquiv _).injective
  rw [torusEquiv_comp]
  exact alignedIso_coord F

/-- Theorem 1.1, common coordinate, over an arbitrary scheme `S`. -/
theorem exists_alignment : ∃ (A : (X ⨯ torus S) ⨯ torus S ≅ (X ⨯ torus S) ⨯ torus S)
    (B : Y ⨯ torus S ≅ Y ⨯ torus S), A.hom ≫ twoFst X = twoFst X ∧ B.hom ≫ prod.fst = prod.fst ∧
      (A.inv ≫ F.hom ≫ B.hom) ≫ prod.snd = prod.snd :=
  ⟨alignA F, alignB F, alignA_hom_twoFst F, alignB_hom_fst F, alignedIso_hom_snd F⟩

end Main

/-! ### Pullback

The base may change. A morphism `k` over `l` is a torus map if it preserves the coordinate. -/

section Pullback

variable {S' : Scheme.{u}}

/-- `k : D' × T ⟶ D × T` lies over `l : D' ⟶ D` and preserves the coordinate. -/
structure IsTorusMap {D' : Over S'} {D : Over S} (k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left)
    (l : D'.left ⟶ D.left) : Prop where
  fst : k ≫ (prod.fst : D ⨯ torus S ⟶ D).left = (prod.fst : D' ⨯ torus S' ⟶ D').left ≫ l
  coord : unitsMap k (coord D) = LaurentCancellation.coord D'

/-- A square with isomorphisms as horizontal sides commutes for the inverses as well. -/
theorem iso_inv_square {V' W' : Over S'} {V W : Over S} (e' : V' ≅ W') (e : V ≅ W)
    {k : V'.left ⟶ V.left} {m : W'.left ⟶ W.left} (h : e'.hom.left ≫ m = k ≫ e.hom.left) :
    e'.inv.left ≫ k = m ≫ e.inv.left := by
  rw [← Category.comp_id (e'.inv.left ≫ k), ← iso_hom_inv_left e, Category.assoc,
    ← Category.assoc k, ← h, ← Category.assoc, ← Category.assoc, iso_inv_hom_left,
    Category.id_comp]

section Second

variable {D' Y' : Over S'} {D : Over S} {G' : D' ⨯ torus S' ≅ Y' ⨯ torus S'}
  {G : D ⨯ torus S ≅ Y ⨯ torus S} {k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left}
  {l : D'.left ⟶ D.left} {m : (Y' ⨯ torus S').left ⟶ (Y ⨯ torus S).left} {n : Y'.left ⟶ Y.left}

theorem commonUnit_pullback (hk : IsTorusMap k l) (hm : IsTorusMap m n)
    (h : G'.hom.left ≫ m = k ≫ G.hom.left) : unitsMap k (commonUnit G) = commonUnit G' := by
  have hy : unitsMap k (unitsMap G.hom.left (coord Y)) = unitsMap G'.hom.left (coord Y') := by
    rw [← unitsMap_comp, ← h, unitsMap_comp, hm.coord]
  have hb : ∀ w, degW G' w = degW G (k w) := fun w => by
    rw [degW, degW, ← hy, fiberDegree_pullback hk.fst hk.coord, ← Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply, hk.fst]
  rw [commonUnit, unitsMap_levelUnit _ (isLocallyConstant_degW G') k hb, commonUnit]
  simp only [map_mul, map_zpow, hy, hk.coord]

theorem commonUnitY_pullback (hk : IsTorusMap k l) (hm : IsTorusMap m n)
    (h : G'.hom.left ≫ m = k ≫ G.hom.left) : unitsMap m (commonUnitY G) = commonUnitY G' := by
  rw [commonUnitY, ← unitsMap_comp, ← iso_inv_square G' G h, unitsMap_comp,
    commonUnit_pullback hk hm h, commonUnitY]

end Second

variable {X' Y' : Over S'} {F' : (X' ⨯ torus S') ⨯ torus S' ≅ Y' ⨯ torus S'}
  {F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S}
  {k₀ : X'.left ⟶ X.left} {k₁ : (X' ⨯ torus S').left ⟶ (X ⨯ torus S).left}
  {k₂ : ((X' ⨯ torus S') ⨯ torus S').left ⟶ ((X ⨯ torus S) ⨯ torus S).left}
  {n : Y'.left ⟶ Y.left} {m : (Y' ⨯ torus S').left ⟶ (Y ⨯ torus S).left}

theorem coordPair_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) :
    pairMap k₂ (coordPair X) = coordPair X' := by
  refine Prod.ext ?_ h₂.coord
  change unitsMap k₂ (unitsMap _ (coord X)) = unitsMap _ (coord X')
  rw [← unitsMap_comp, h₂.fst, unitsMap_comp, h₁.coord]

/-- The degrees `(a, c)` are compatible with pullback. -/
theorem degPair_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) (y : Y'.left) : degPair F' y = degPair F (n y) := by
  have e : pairMap F'.inv.left (coordPair X') = pairMap m (pairMap F.inv.left (coordPair X)) := by
    rw [← coordPair_pullback h₁ h₂]
    simp only [pairMap, ← unitsMap_comp, iso_inv_square F' F h]
  unfold degPair
  rw [e]
  exact Prod.ext (fiberDegree_pullback hm.fst hm.coord _ y)
    (fiberDegree_pullback hm.fst hm.coord _ y)

theorem degPairW_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) (w : ((X' ⨯ torus S') ⨯ torus S').left) :
    degPairW F' w = degPairW F (k₂ w) := by
  rw [degPairW, degPairW, degPair_pullback h₁ h₂ hm h]
  refine congrArg (degPair F) ?_
  simp only [← Scheme.Hom.comp_apply]
  rw [← h, Category.assoc, Category.assoc, hm.fst]

theorem firstIso_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (firstIso F').hom.left ≫ k₂ = k₂ ≫ (firstIso F).hom.left := by
  have hp : k₂ ≫ (twoFst X).left = (twoFst X').left ≫ k₀ := by
    rw [Over.comp_left, Over.comp_left, ← Category.assoc, h₂.fst, Category.assoc, h₁.fst,
      Category.assoc]
  have hc : ∀ {U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W) p,
      pairMap (f ≫ g) p = pairMap f (pairMap g p) := fun f g p =>
    Prod.ext (unitsMap_comp _ _ _) (unitsMap_comp _ _ _)
  apply triple_left_hom_ext
  · rw [Category.assoc, Category.assoc, hp, ← Over.comp_left, firstIso_hom_twoFst, hp,
      ← Category.assoc, ← Over.comp_left, firstIso_hom_twoFst]
  · rw [hc, hc, coordPair_pullback h₁ h₂, firstIso_coordPair, firstIso_coordPair,
      pairMap_levelMonomial _ (isLocallyConstant_degPairW F') k₂ (degPairW_pullback h₁ h₂ hm h),
      coordPair_pullback h₁ h₂]

theorem secondIso_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (secondIso F').hom.left ≫ m = k₂ ≫ (secondIso F).hom.left := by
  change ((firstIso F').inv ≫ F'.hom).left ≫ m = k₂ ≫ ((firstIso F).inv ≫ F.hom).left
  rw [Over.comp_left, Over.comp_left, Category.assoc, h, ← Category.assoc,
    iso_inv_square _ _ (firstIso_pullback h₁ h₂ hm h), Category.assoc]

/-- The automorphism `A` commutes with pullback. -/
theorem alignA_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (alignA F').hom.left ≫ k₂ = k₂ ≫ (alignA F).hom.left := by
  have hu := commonUnit_pullback h₂ hm (secondIso_pullback h₁ h₂ hm h)
  change ((firstIso F').hom ≫ coordMap _).left ≫ k₂ = k₂ ≫ ((firstIso F).hom ≫ coordMap _).left
  rw [Over.comp_left, Over.comp_left, Category.assoc, ← hu, coordMap_pullback h₂.fst h₂.coord,
    ← Category.assoc, firstIso_pullback h₁ h₂ hm h, Category.assoc]

/-- The automorphism `B` commutes with pullback. -/
theorem alignB_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁) (hm : IsTorusMap m n)
    (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (alignB F').hom.left ≫ m = m ≫ (alignB F).hom.left := by
  have hu := commonUnitY_pullback h₂ hm (secondIso_pullback h₁ h₂ hm h)
  change (coordMap _).left ≫ m = m ≫ (coordMap _).left
  rw [← hu, coordMap_pullback hm.fst hm.coord]

/-- The aligned isomorphism commutes with pullback. -/
theorem alignedIso_pullback (h₁ : IsTorusMap k₁ k₀) (h₂ : IsTorusMap k₂ k₁)
    (hm : IsTorusMap m n) (h : F'.hom.left ≫ m = k₂ ≫ F.hom.left) :
    (alignedIso F').hom.left ≫ m = k₂ ≫ (alignedIso F).hom.left := by
  change ((alignA F').inv ≫ F'.hom ≫ (alignB F').hom).left ≫ m =
    k₂ ≫ ((alignA F).inv ≫ F.hom ≫ (alignB F).hom).left
  simp only [Over.comp_left, Category.assoc]
  rw [alignB_pullback h₁ h₂ hm h, reassoc_of% h,
    ← Category.assoc, iso_inv_square _ _ (alignA_pullback h₁ h₂ hm h), Category.assoc]

end Pullback

end LaurentCancellation
