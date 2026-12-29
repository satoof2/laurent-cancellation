module

public import LaurentCancellation.BundleMap
public import LaurentCancellation.PuncturedBundle
public import LaurentCancellation.TorusBaseChange
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Finite products of locally trivial torus bundles

Let `L j` be a finite family of schemes over `U`, each isomorphic to the split torus over the
members of an open cover. The fibre product of the family over `U` is isomorphic to a power of
the torus over the same cover, with the coordinates and transition units of the factors. A factor
with transition units `1` is the torus over `U`, so factors of this kind split off as a power of
the torus. In this general part the local isomorphisms and their transition units are hypotheses.

The last part applies this to the complements of the zero sections of `𝒪(c j)` over the open subset
`D₊(F)` of projective space, where the only hypothesis is that `F` is homogeneous.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

variable {U : Scheme.{u}}

/-! ### The coordinate of the torus -/

/-- The coordinate of the torus over `U` as a global unit. -/
def torusCoord (U : Scheme.{u}) : Γ((torus U).left, ⊤)ˣ := torusEquiv (torus U) (𝟙 _)

theorem torusEquiv_eq_coord (W : Over U) (h : W ⟶ torus U) :
    torusEquiv W h = unitsMap h.left (torusCoord U) := by
  rw [torusCoord, ← torusEquiv_comp, Category.comp_id]

theorem torus_hom_ext {W : Over U} {h k : W ⟶ torus U}
    (H : unitsMap h.left (torusCoord U) = unitsMap k.left (torusCoord U)) : h = k :=
  (torusEquiv W).injective (by rw [torusEquiv_eq_coord, torusEquiv_eq_coord, H])

/-- The morphism to a power of the torus with given components. -/
def torusPowerLift {K : Type} [Fintype K] {W : Over U} (h : K → (W ⟶ torus U)) :
    W ⟶ torusPower U K := Pi.lift h

@[reassoc (attr := simp)]
theorem torusPowerLift_proj {K : Type} [Fintype K] {W : Over U} (h : K → (W ⟶ torus U)) (k : K) :
    torusPowerLift h ≫ torusPowerProj U k = h k := Pi.lift_comp_π _ _

theorem torusPower_hom_ext {K : Type} [Fintype K] {W : Over U} {h h' : W ⟶ torusPower U K}
    (H : ∀ k, h ≫ torusPowerProj U k = h' ≫ torusPowerProj U k) : h = h' :=
  Pi.hom_ext _ _ H

/-! ### One factor -/

section Line

variable {L : Over U} {V W W' : Scheme.{u}} {f : V ⟶ U}

/-- The coordinate of a `W`-point `p` of `L` lying over `t : W ⟶ V`, read in a morphism from
`L ×[U] V` to the torus over `V`. -/
def lineCoord (e : (Over.pullback f).obj L ⟶ torus V) (p : W ⟶ L.left) (t : W ⟶ V)
    (h : p ≫ L.hom = t ≫ f) : Γ(W, ⊤)ˣ :=
  torusEquiv (Over.mk t)
    ((Over.homMk (pullback.lift p t h) (pullback.lift_snd _ _ _) :
      Over.mk t ⟶ (Over.pullback f).obj L) ≫ e)

theorem lineCoord_congr (e : (Over.pullback f).obj L ⟶ torus V) {p p' : W ⟶ L.left}
    {t t' : W ⟶ V} (hp : p = p') (ht : t = t') (h : p ≫ L.hom = t ≫ f)
    (h' : p' ≫ L.hom = t' ≫ f) : lineCoord e p t h = lineCoord e p' t' h' := by
  subst hp ht
  rfl

/-- The coordinate of a point is the pullback of the coordinate of the torus. -/
theorem lineCoord_eq (e : (Over.pullback f).obj L ⟶ torus V) (p : W ⟶ L.left) (t : W ⟶ V)
    (h : p ≫ L.hom = t ≫ f) :
    lineCoord e p t h = unitsMap (pullback.lift p t h ≫ e.left) (torusCoord V) :=
  torusEquiv_eq_coord _ _

theorem lineCoord_comp (e : (Over.pullback f).obj L ⟶ torus V) (g : W' ⟶ W) (p : W ⟶ L.left)
    (t : W ⟶ V) (h : p ≫ L.hom = t ≫ f) (h' : (g ≫ p) ≫ L.hom = (g ≫ t) ≫ f) :
    lineCoord e (g ≫ p) (g ≫ t) h' = unitsMap g (lineCoord e p t h) := by
  rw [lineCoord_eq, lineCoord_eq, ← unitsMap_comp, ← Category.assoc]
  refine congrArg (fun m => unitsMap (m ≫ e.left) (torusCoord V)) ?_
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]

/-- In the standard trivialization of the torus the coordinate of a point is that of the torus. -/
theorem lineCoord_torusBaseIso (p : W ⟶ (torus U).left) (t : W ⟶ V)
    (h : p ≫ (torus U).hom = t ≫ f) :
    lineCoord (torusBaseIso f).hom p t h = unitsMap p (torusCoord U) := by
  have hU : torusCoord U = absTorusEquiv _ (absProj U) := by
    rw [torusCoord, torusEquiv_eq_absTorusEquiv, Over.id_left, Category.id_comp]
  rw [lineCoord, torusEquiv_eq_absTorusEquiv, hU, ← absTorusEquiv_comp, Over.comp_left,
    Category.assoc, torusBaseIso_absProj, ← Category.assoc]
  exact congrArg (fun q => absTorusEquiv W (q ≫ absProj U)) (pullback.lift_fst _ _ _)

end Line

variable (𝒰 : Scheme.OpenCover.{v} U)

/-- Isomorphisms of `L` with the torus over the members of an open cover. -/
abbrev LineTrivialization (L : Over U) :=
  ∀ a, (Over.pullback (𝒰.f a)).obj L ≅ torus (𝒰.X a)

variable {𝒰}

/-- The coordinates of `L` in the frames `a` and `b` differ by the unit `g a b`. -/
def IsLineTransition {L : Over U} (e : LineTrivialization 𝒰 L)
    (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ) : Prop :=
  ∀ (a b : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ L.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (hs : p ≫ L.hom = s ≫ 𝒰.f a) (ht : p ≫ L.hom = t ≫ 𝒰.f b),
    lineCoord (e a).hom p s hs =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (g a b) * lineCoord (e b).hom p t ht

variable (𝒰) in
/-- The standard trivialization of the torus. -/
def torusTrivialization : LineTrivialization 𝒰 (torus U) := fun a => torusBaseIso (𝒰.f a)

variable (𝒰) in
/-- The transition units of the torus are `1`. -/
theorem torus_isLineTransition : IsLineTransition (torusTrivialization 𝒰) fun _ _ => 1 := by
  intro a b W p s t hs ht
  rw [map_one, one_mul]
  exact (lineCoord_torusBaseIso p s hs).trans (lineCoord_torusBaseIso p t ht).symm

/-! ### Products -/

section Product

variable {J : Type} [Fintype J] {L : J → Over U}

/-- The trivialization of the fibre product given by trivializations of the factors. -/
def productTrivialization (e : ∀ j, LineTrivialization 𝒰 (L j)) : Trivialization 𝒰 (∏ᶜ L) J :=
  fun a => PreservesProduct.iso (Over.pullback (𝒰.f a)) L ≪≫ Pi.mapIso fun j => e j a

@[reassoc]
theorem productTrivialization_proj (e : ∀ j, LineTrivialization 𝒰 (L j)) (a : 𝒰.I₀) (j : J) :
    (productTrivialization e a).hom ≫ torusPowerProj (𝒰.X a) j =
      (Over.pullback (𝒰.f a)).map (Pi.π L j) ≫ (e j a).hom := by
  refine (Category.assoc (piComparison (Over.pullback (𝒰.f a)) L) _ _).trans ?_
  refine (congrArg (piComparison (Over.pullback (𝒰.f a)) L ≫ ·)
    (Pi.mapIso_hom_π (fun j => e j a) j)).trans ?_
  exact piComparison_comp_π_assoc _ _ _ _

/-- The coordinate `j` of a point of the product is the coordinate of its projection to `L j`. -/
theorem localCoord_product (e : ∀ j, LineTrivialization 𝒰 (L j)) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ (∏ᶜ L).left) (t : W ⟶ 𝒰.X a) (h : p ≫ (∏ᶜ L).hom = t ≫ 𝒰.f a) (j : J)
    (h' : (p ≫ (Pi.π L j).left) ≫ (L j).hom = t ≫ 𝒰.f a) :
    localCoord (productTrivialization e a).hom p t h j =
      lineCoord (e j a).hom (p ≫ (Pi.π L j).left) t h' := by
  unfold localCoord lineCoord
  rw [torusPowerEquiv_apply, Category.assoc, productTrivialization_proj, ← Category.assoc]
  refine congrArg (fun m => torusEquiv (Over.mk t) (m ≫ (e j a).hom)) ?_
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (pullback.lift p t h ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Pi.π L j).left)
      (pullback.lift_fst p t h)).trans (pullback.lift_fst _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (pullback.lift p t h ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd p t h).trans (pullback.lift_snd _ _ _).symm

/-- The transition units of the product are those of the factors. -/
theorem product_isTransition {e : ∀ j, LineTrivialization 𝒰 (L j)} {r : OverlapUnits 𝒰 J}
    (he : ∀ j, IsLineTransition (e j) fun a b => r a b j) :
    IsTransition (productTrivialization e) r := by
  intro a b W p s t hs ht
  funext j
  have hj : (p ≫ (Pi.π L j).left) ≫ (L j).hom = p ≫ (∏ᶜ L).hom := by
    rw [Category.assoc, Over.w]
  rw [Pi.mul_apply, unitsPull_apply, localCoord_product e a p s hs j (hj.trans hs),
    localCoord_product e b p t ht j (hj.trans ht)]
  exact he j a b _ s t _ _

end Product

/-! ### Trivial transition units -/

section Trivial

variable (𝒰) in
/-- The standard trivialization of a power of the torus over `U`. -/
def powerTrivialization (J : Type) [Fintype J] : Trivialization 𝒰 (torusPower U J) J :=
  productTrivialization (L := fun _ : J => torus U) fun _ => torusTrivialization 𝒰

variable (𝒰) in
theorem power_isTransition (J : Type) [Fintype J] :
    IsTransition (powerTrivialization 𝒰 J) fun _ _ => 1 :=
  product_isTransition (r := fun _ _ => 1) fun _ => torus_isLineTransition 𝒰

theorem isMultiplier_one {J : Type} [Fintype J] [DecidableEq J] :
    IsMultiplier (𝒰 := 𝒰) (1 : Matrix J J ℤ) (fun _ _ => 1) (fun _ _ => 1) fun _ => 1 := by
  intro a b
  simp only [map_one, monomialVec_one]

/-- A bundle with transition units `1` is a power of the torus over `U`. -/
def trivialBundleIso {J : Type} [Fintype J] [DecidableEq J] {P : Over U}
    {e : Trivialization 𝒰 P J} (he : IsTransition e fun _ _ => 1) : P ≅ torusPower U J :=
  bundleIso he (power_isTransition 𝒰 J) isMultiplier_one (one_mul 1) (one_mul 1)

/-- The isomorphism with a power of the torus preserves the local coordinates. -/
theorem trivialBundleIso_coord {J : Type} [Fintype J] [DecidableEq J] {P : Over U}
    {e : Trivialization 𝒰 P J} (he : IsTransition e fun _ _ => 1) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a) (h : p ≫ P.hom = t ≫ 𝒰.f a) (j : J) :
    unitsMap ((p ≫ (trivialBundleIso he).hom.left) ≫ (torusPowerProj U j).left) (torusCoord U) =
      localCoord (e a).hom p t h j := by
  have hq : (p ≫ (trivialBundleIso he).hom.left) ≫ (torusPower U J).hom = t ≫ 𝒰.f a := by
    rw [Category.assoc, Over.w, h]
  have hj : ((p ≫ (trivialBundleIso he).hom.left) ≫ (torusPowerProj U j).left) ≫ (torus U).hom =
      t ≫ 𝒰.f a := by
    rw [Category.assoc, Over.w, hq]
  have key := congrFun (localCoord_bundleMap he (power_isTransition 𝒰 J) isMultiplier_one a p t h
    hq) j
  rw [monomialVec_one_matrix, map_one, one_mul] at key
  rw [← key, ← lineCoord_torusBaseIso (f := 𝒰.f a) _ t hj]
  exact (localCoord_product (fun _ : J => torusTrivialization 𝒰) a _ t hq j hj).symm

variable {L : Over U} {e : LineTrivialization 𝒰 L}

/-- A scheme over `U` with transition units `1` is the torus over `U`. -/
def trivialLineIso (he : IsLineTransition e fun _ _ => 1) : L ≅ torus U :=
  (productUniqueIso fun _ : Unit => L).symm ≪≫
    trivialBundleIso (product_isTransition (L := fun _ : Unit => L) (e := fun _ => e)
      (r := fun _ _ => 1) fun _ => he) ≪≫
    productUniqueIso fun _ : Unit => torus U

/-- The isomorphism with the torus preserves the local coordinate. -/
theorem trivialLineIso_coord (he : IsLineTransition e fun _ _ => 1) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ L.left) (t : W ⟶ 𝒰.X a) (h : p ≫ L.hom = t ≫ 𝒰.f a) :
    unitsMap (p ≫ (trivialLineIso he).hom.left) (torusCoord U) = lineCoord (e a).hom p t h := by
  let i := (productUniqueIso fun _ : Unit => L).inv
  have hi : i ≫ Pi.π (fun _ : Unit => L) () = 𝟙 L := productUniqueIso_inv_π _ _
  have hp : (p ≫ i.left) ≫ (Pi.π (fun _ : Unit => L) ()).left = p := by
    rw [Category.assoc, ← Over.comp_left, hi, Over.id_left, Category.comp_id]
  have h₁ : (p ≫ i.left) ≫ (∏ᶜ fun _ : Unit => L).hom = t ≫ 𝒰.f a := by
    rw [Category.assoc, Over.w, h]
  have key := (trivialBundleIso_coord (product_isTransition (L := fun _ : Unit => L)
    (e := fun _ => e) (r := fun _ _ => 1) fun _ => he) a (p ≫ i.left) t h₁ ()).trans
    (localCoord_product (fun _ : Unit => e) a (p ≫ i.left) t h₁ () (by rw [hp, h]))
  refine Eq.trans ?_ (key.trans (lineCoord_congr _ hp rfl _ h))
  refine congrArg (fun q => unitsMap q (torusCoord U)) ?_
  simp only [trivialLineIso, Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc]
  rfl

end Trivial

/-! ### Splitting off trivial factors -/

section Append

variable {J K : Type} [Fintype J] [Fintype K] {L : J ⊕ K → Over U}

/-- Factors isomorphic to the torus split off as a power of the torus. The index type `K` may be
empty. -/
def appendTorusIso (z : ∀ k, L (.inr k) ≅ torus U) :
    ∏ᶜ L ≅ (∏ᶜ fun j => L (.inl j)) ⨯ torusPower U K where
  hom := prod.lift (Pi.lift fun j => Pi.π L (.inl j))
    (torusPowerLift fun k => Pi.π L (.inr k) ≫ (z k).hom)
  inv := Pi.lift fun x => match x with
    | .inl j => prod.fst ≫ Pi.π (fun j => L (.inl j)) j
    | .inr k => prod.snd ≫ torusPowerProj U k ≫ (z k).inv
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun x => ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    cases x with
    | inl j => exact (prod.lift_fst_assoc _ _ _).trans (Pi.lift_comp_π _ j)
    | inr k =>
      refine (prod.lift_snd_assoc _ _ _).trans ?_
      rw [torusPowerLift_proj_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp]
      refine Pi.hom_ext _ _ fun j => ?_
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    · rw [Category.assoc, prod.lift_snd, Category.id_comp]
      refine torusPower_hom_ext fun k => ?_
      rw [Category.assoc, torusPowerLift_proj, Pi.lift_comp_π_assoc]
      refine (Category.assoc _ _ _).trans (congrArg (prod.snd ≫ ·) ?_)
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem appendTorusIso_inl (z : ∀ k, L (.inr k) ≅ torus U) (j : J) :
    (appendTorusIso z).hom ≫ prod.fst ≫ Pi.π (fun j => L (.inl j)) j = Pi.π L (.inl j) :=
  (prod.lift_fst_assoc _ _ _).trans (Pi.lift_comp_π _ j)

@[reassoc]
theorem appendTorusIso_inr (z : ∀ k, L (.inr k) ≅ torus U) (k : K) :
    (appendTorusIso z).hom ≫ prod.snd ≫ torusPowerProj U k = Pi.π L (.inr k) ≫ (z k).hom :=
  (prod.lift_snd_assoc _ _ _).trans (torusPowerLift_proj _ k)

/-- A product of two factors, the second one isomorphic to the torus, is a cylinder over the
first one. -/
def cylinderIso {L : Fin 2 → Over U} (z : L 1 ≅ torus U) : ∏ᶜ L ≅ L 0 ⨯ torus U where
  hom := prod.lift (Pi.π L 0) (Pi.π L 1 ≫ z.hom)
  inv := Pi.lift (Fin.cons prod.fst (Fin.cons (prod.snd ≫ z.inv) finZeroElim))
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun x => ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    fin_cases x
    · exact prod.lift_fst _ _
    · refine (prod.lift_snd_assoc _ _ _).trans ?_
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp, Pi.lift_comp_π]
      rfl
    · rw [Category.assoc, prod.lift_snd, Category.id_comp, Pi.lift_comp_π_assoc]
      refine (Category.assoc _ _ _).trans ?_
      rw [Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem cylinderIso_hom_fst {L : Fin 2 → Over U} (z : L 1 ≅ torus U) :
    (cylinderIso z).hom ≫ prod.fst = Pi.π L 0 := prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem cylinderIso_hom_snd {L : Fin 2 → Over U} (z : L 1 ≅ torus U) :
    (cylinderIso z).hom ≫ prod.snd = Pi.π L 1 ≫ z.hom := prod.lift_snd _ _

end Append

/-! ### Products of punctured line bundles over a basic open subset of projective space -/

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-- The charts of the complement of the zero section of `𝒪(c)`, as a trivialization. -/
def twistTrivialization (c : ℤ) : LineTrivialization (frameCover F) (puncturedTwist hF c) :=
  puncturedTwistChart hF c

/-- The transition units of the complement of the zero section of `𝒪(c)` are `(x b / x a) ^ c`. -/
theorem twist_isLineTransition (c : ℤ) :
    IsLineTransition (twistTrivialization hF c) fun a b => frameOverlapUnit hF a b ^ c :=
  fun a b _ m s t hs ht => puncturedTwistChart_change hF c a b m s t hs ht

section Product

variable {J : Type} [Fintype J] (c : J → ℤ)

/-- The fibre product over `D₊(F)` of the complements of the zero sections of the `𝒪(c j)`. -/
def bundleProduct : Over (frameBase F).toScheme := ∏ᶜ fun j => puncturedTwist hF (c j)

/-- The projection to a factor. -/
def bundleProj (j : J) : bundleProduct hF c ⟶ puncturedTwist hF (c j) :=
  Pi.π (fun j => puncturedTwist hF (c j)) j

/-- Over every `D₊(F * x a)` the fibre product is a power of the torus. -/
def bundleChart : Trivialization (frameCover F) (bundleProduct hF c) J :=
  productTrivialization fun j => twistTrivialization hF (c j)

/-- The transition units of the fibre product are the `(x b / x a) ^ c j`. -/
theorem bundleChart_isTransition :
    IsTransition (bundleChart hF c) fun a b j => frameOverlapUnit hF a b ^ c j :=
  product_isTransition (𝒰 := frameCover F) (e := fun j => twistTrivialization hF (c j))
    (r := fun a b j => frameOverlapUnit hF a b ^ c j) fun j => twist_isLineTransition hF (c j)

/-- The coordinate `j` of a point is the coordinate of its projection to the factor `j`. -/
theorem bundleChart_coord (a : Fin (κ + 1)) {W : Scheme.{0}} (p : W ⟶ (bundleProduct hF c).left)
    (t : W ⟶ (frameCover F).X a) (h : p ≫ (bundleProduct hF c).hom = t ≫ (frameCover F).f a)
    (j : J) (h' : (p ≫ (bundleProj hF c j).left) ≫ (puncturedTwist hF (c j)).hom =
      t ≫ (frameCover F).f a) :
    localCoord (bundleChart hF c a).hom p t h j =
      puncturedTwistCoord hF (c j) a (p ≫ (bundleProj hF c j).left) t h' :=
  localCoord_product (fun j => twistTrivialization hF (c j)) a p t h j h'

end Product

/-! ### Exponent zero -/

theorem twist_zero_isLineTransition :
    IsLineTransition (twistTrivialization hF 0) fun _ _ => 1 := by
  simpa only [zpow_zero] using twist_isLineTransition hF 0

/-- The complement of the zero section of `𝒪(0)` is the torus over `D₊(F)`. -/
def puncturedZeroIso : puncturedTwist hF 0 ≅ torus (frameBase F).toScheme :=
  trivialLineIso (twist_zero_isLineTransition hF)

/-- The isomorphism with the torus preserves the coordinate in every frame. -/
theorem puncturedZeroIso_coord (a : Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ (puncturedTwist hF 0).left) (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF 0).hom = t ≫ (frameCover F).f a) :
    unitsMap (p ≫ (puncturedZeroIso hF).hom.left) (torusCoord (frameBase F).toScheme) =
      puncturedTwistCoord hF 0 a p t h :=
  trivialLineIso_coord (twist_zero_isLineTransition hF) a p t h

section Append

variable {J K : Type} [Fintype J] [Fintype K] (c : J → ℤ)

variable (K) in
/-- Exponents zero split off as a power of the torus. The index type `K` may be empty. -/
def bundleAppendZeroIso : bundleProduct hF (Sum.elim c fun _ : K => 0) ≅
    bundleProduct hF c ⨯ torusPower (frameBase F).toScheme K :=
  appendTorusIso (L := fun x : J ⊕ K => puncturedTwist hF (Sum.elim c (fun _ => 0) x))
    fun _ => puncturedZeroIso hF

theorem bundleAppendZeroIso_inl (j : J) :
    (bundleAppendZeroIso hF K c).hom ≫ prod.fst ≫ bundleProj hF c j =
      bundleProj hF (Sum.elim c fun _ : K => 0) (.inl j) :=
  appendTorusIso_inl (L := fun x : J ⊕ K => puncturedTwist hF (Sum.elim c (fun _ => 0) x))
    (fun _ => puncturedZeroIso hF) j

theorem bundleAppendZeroIso_inr (k : K) :
    (bundleAppendZeroIso hF K c).hom ≫ prod.snd ≫ torusPowerProj (frameBase F).toScheme k =
      bundleProj hF (Sum.elim c fun _ : K => 0) (.inr k) ≫ (puncturedZeroIso hF).hom :=
  appendTorusIso_inr (L := fun x : J ⊕ K => puncturedTwist hF (Sum.elim c (fun _ => 0) x))
    (fun _ => puncturedZeroIso hF) k

end Append

/-- The product with exponents `(r, 0)` is the cylinder over the complement of the zero section of
`𝒪(r)`. -/
def bundleCylinderIso (r : ℤ) :
    bundleProduct hF ![r, 0] ≅ puncturedTwist hF r ⨯ torus (frameBase F).toScheme :=
  cylinderIso (L := fun x : Fin 2 => puncturedTwist hF (![r, 0] x)) (puncturedZeroIso hF)

theorem bundleCylinderIso_fst (r : ℤ) :
    (bundleCylinderIso hF r).hom ≫ prod.fst = bundleProj hF ![r, 0] 0 :=
  cylinderIso_hom_fst (L := fun x : Fin 2 => puncturedTwist hF (![r, 0] x)) (puncturedZeroIso hF)

theorem bundleCylinderIso_snd (r : ℤ) :
    (bundleCylinderIso hF r).hom ≫ prod.snd =
      bundleProj hF ![r, 0] 1 ≫ (puncturedZeroIso hF).hom :=
  cylinderIso_hom_snd (L := fun x : Fin 2 => puncturedTwist hF (![r, 0] x)) (puncturedZeroIso hF)

end Projective

end LaurentCancellation
