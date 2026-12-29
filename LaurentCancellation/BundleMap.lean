module

public import LaurentCancellation.TorusMatrix
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Monomial maps between locally trivial torus bundles

Let `P` and `Q` be schemes over `U` that become powers of the split torus over the members of an
open cover. If the changes of coordinates are translations by units `u a b` and `v a b`, then the
local formulas `w = h a * z ^ M` glue to a morphism `P ⟶ Q` over `U` as soon as
`h a * u a b ^ M = v a b * h b` on every overlap. An invertible integer matrix gives an
isomorphism. The local trivializations and their transition units are hypotheses here.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

/-- Pullback of a column of global units. -/
def unitsPull {X Y : Scheme.{u}} {I : Type} (f : X ⟶ Y) : (I → Γ(Y, ⊤)ˣ) →* (I → Γ(X, ⊤)ˣ) where
  toFun z i := unitsMap f (z i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

@[simp] theorem unitsPull_apply {X Y : Scheme.{u}} {I : Type} (f : X ⟶ Y) (z : I → Γ(Y, ⊤)ˣ)
    (i : I) : unitsPull f z i = unitsMap f (z i) := rfl

theorem unitsPull_comp {X Y Z : Scheme.{u}} {I : Type} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : I → Γ(Z, ⊤)ˣ) : unitsPull (f ≫ g) z = unitsPull f (unitsPull g z) :=
  funext fun i => unitsMap_comp f g (z i)

theorem unitsPull_monomialVec {X Y : Scheme.{u}} {I J : Type} [Fintype J] (f : X ⟶ Y)
    (M : Matrix I J ℤ) (z : J → Γ(Y, ⊤)ˣ) :
    unitsPull f (monomialVec M z) = monomialVec M (unitsPull f z) :=
  (monomialVec_map (unitsMap f) M z).symm

variable {U : Scheme.{u}} {P Q : Over U} {I J : Type} [Fintype I] [Fintype J]

/-! ### Coordinates of points -/

section Coordinates

variable {V W W' : Scheme.{u}} {f : V ⟶ U}

/-- The coordinates of a `W`-point `p` of `P` lying over `t : W ⟶ V`, read in a morphism from
`P ×[U] V` to a power of the torus over `V`. -/
def localCoord (e : (Over.pullback f).obj P ⟶ torusPower V I) (p : W ⟶ P.left) (t : W ⟶ V)
    (h : p ≫ P.hom = t ≫ f) : I → Γ(W, ⊤)ˣ :=
  torusPowerEquiv (Over.mk t) I
    ((Over.homMk (pullback.lift p t h) (pullback.lift_snd _ _ _) :
      Over.mk t ⟶ (Over.pullback f).obj P) ≫ e)

theorem localCoord_congr (e : (Over.pullback f).obj P ⟶ torusPower V I) {p p' : W ⟶ P.left}
    {t t' : W ⟶ V} (hp : p = p') (ht : t = t') (h : p ≫ P.hom = t ≫ f)
    (h' : p' ≫ P.hom = t' ≫ f) : localCoord e p t h = localCoord e p' t' h' := by
  subst hp ht
  rfl

theorem localCoord_comp (e : (Over.pullback f).obj P ⟶ torusPower V I) (g : W' ⟶ W)
    (p : W ⟶ P.left) (t : W ⟶ V) (h : p ≫ P.hom = t ≫ f)
    (h' : (g ≫ p) ≫ P.hom = (g ≫ t) ≫ f) :
    localCoord e (g ≫ p) (g ≫ t) h' = unitsPull g (localCoord e p t h) := by
  let g' : Over.mk (g ≫ t) ⟶ Over.mk t := Over.homMk g rfl
  refine Eq.trans ?_ (torusPowerEquiv_comp g' _)
  refine congrArg (torusPowerEquiv (Over.mk (g ≫ t)) I) ?_
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans
      ((congrArg (g ≫ ·) (pullback.lift_fst p t h)).symm.trans (Category.assoc _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans
      ((congrArg (g ≫ ·) (pullback.lift_snd p t h)).symm.trans (Category.assoc _ _ _).symm)

/-- Points over `V` are determined by their coordinates in a trivialization. -/
theorem localCoord_injective (e : (Over.pullback f).obj P ≅ torusPower V I) {p q : W ⟶ P.left}
    {t : W ⟶ V} {hp : p ≫ P.hom = t ≫ f} {hq : q ≫ P.hom = t ≫ f}
    (h : localCoord e.hom p t hp = localCoord e.hom q t hq) : p = q := by
  have h₁ := (cancel_mono e.hom).mp ((torusPowerEquiv (Over.mk t) I).injective h)
  have h₂ := congrArg (fun m => m.left ≫ pullback.fst P.hom f) h₁
  exact (pullback.lift_fst _ _ hp).symm.trans (h₂.trans (pullback.lift_fst _ _ hq))

/-- The point over `t : W ⟶ V` with prescribed coordinates. -/
def localPoint (e : (Over.pullback f).obj P ≅ torusPower V I) (t : W ⟶ V)
    (z : I → Γ(W, ⊤)ˣ) : W ⟶ P.left :=
  ((torusPowerEquiv (Over.mk t) I).symm z ≫ e.inv).left ≫ pullback.fst P.hom f

theorem localPoint_hom (e : (Over.pullback f).obj P ≅ torusPower V I) (t : W ⟶ V)
    (z : I → Γ(W, ⊤)ˣ) : localPoint e t z ≫ P.hom = t ≫ f := by
  have h := Over.w ((torusPowerEquiv (Over.mk t) I).symm z ≫ e.inv)
  unfold localPoint
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ f) h

@[simp] theorem localCoord_localPoint (e : (Over.pullback f).obj P ≅ torusPower V I) (t : W ⟶ V)
    (z : I → Γ(W, ⊤)ˣ) (h : localPoint e t z ≫ P.hom = t ≫ f) :
    localCoord e.hom (localPoint e t z) t h = z := by
  unfold localCoord
  rw [← Equiv.eq_symm_apply, ← Iso.eq_comp_inv]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans
      (Over.w ((torusPowerEquiv (Over.mk t) I).symm z ≫ e.inv)).symm

theorem comp_localPoint (e : (Over.pullback f).obj P ≅ torusPower V I) (g : W' ⟶ W) (t : W ⟶ V)
    (z : I → Γ(W, ⊤)ˣ) : g ≫ localPoint e t z = localPoint e (g ≫ t) (unitsPull g z) := by
  have h : (g ≫ localPoint e t z) ≫ P.hom = (g ≫ t) ≫ f := by
    rw [Category.assoc, localPoint_hom, Category.assoc]
  apply localCoord_injective e (hp := h) (hq := localPoint_hom _ _ _)
  rw [localCoord_comp _ _ _ _ (localPoint_hom e t z), localCoord_localPoint,
    localCoord_localPoint]

end Coordinates

/-! ### Transition units -/

variable (𝒰 : Scheme.OpenCover.{v} U)

/-- A family of trivializations of `P` over the members of an open cover of `U`. -/
abbrev Trivialization (P : Over U) (I : Type) [Fintype I] :=
  ∀ a, (Over.pullback (𝒰.f a)).obj P ≅ torusPower (𝒰.X a) I

/-- A column of units on every overlap of an open cover. -/
abbrev OverlapUnits (I : Type) :=
  ∀ a b, I → Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ

variable {𝒰}

/-- The coordinates in the frames `a` and `b` differ by the translation `u a b`. -/
def IsTransition (e : Trivialization 𝒰 P I) (r : OverlapUnits 𝒰 I) : Prop :=
  ∀ (a b : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (hs : p ≫ P.hom = s ≫ 𝒰.f a) (ht : p ≫ P.hom = t ≫ 𝒰.f b),
    localCoord (e a).hom p s hs =
      unitsPull (pullback.lift s t (hs.symm.trans ht)) (r a b) * localCoord (e b).hom p t ht

/-- It suffices to compare the coordinates of the universal point over every overlap. -/
theorem isTransition_of_universal (e : Trivialization 𝒰 P I) (r : OverlapUnits 𝒰 I)
    (H : ∀ a b, localCoord (e a).hom
        (pullback.fst P.hom (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a))
        (pullback.snd _ _ ≫ pullback.fst _ _)
        (pullback.condition.trans (Category.assoc _ _ _).symm) =
      unitsPull (pullback.snd _ _) (r a b) * localCoord (e b).hom
        (pullback.fst P.hom (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a))
        (pullback.snd _ _ ≫ pullback.snd _ _)
        (by rw [pullback.condition, pullback.condition, Category.assoc])) :
    IsTransition e r := by
  intro a b W p s t hs ht
  let m : W ⟶ pullback (𝒰.f a) (𝒰.f b) := pullback.lift s t (hs.symm.trans ht)
  have hm₁ : m ≫ pullback.fst _ _ = s := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
  let n : W ⟶ pullback P.hom (pullback.fst (𝒰.f a) (𝒰.f b) ≫ 𝒰.f a) :=
    pullback.lift p m (by rw [← Category.assoc, hm₁, hs])
  have hn₁ : n ≫ pullback.fst _ _ = p := pullback.lift_fst _ _ _
  have hn₂ : n ≫ pullback.snd _ _ = m := pullback.lift_snd _ _ _
  have hns : n ≫ pullback.snd _ _ ≫ pullback.fst _ _ = s := by rw [← Category.assoc, hn₂, hm₁]
  have hnt : n ≫ pullback.snd _ _ ≫ pullback.snd _ _ = t := by rw [← Category.assoc, hn₂, hm₂]
  have h := congrArg (unitsPull n) (H a b)
  rw [map_mul, ← unitsPull_comp, hn₂] at h
  refine ((localCoord_congr _ hn₁ hns (by rw [hn₁, hns, hs]) hs).symm.trans
    (localCoord_comp _ _ _ _ _ _)).trans (h.trans ?_)
  exact congrArg (unitsPull m (r a b) * ·) ((localCoord_comp _ _ _ _ _ _).symm.trans
    (localCoord_congr _ hn₁ hnt (by rw [hn₁, hnt, ht]) ht))

/-- Morphisms over `U` to a locally trivial bundle agree if their coordinates do. -/
theorem bundle_hom_ext (e : Trivialization 𝒰 Q I) {F G : P ⟶ Q}
    (H : ∀ (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a)
      (_ : p ≫ P.hom = t ≫ 𝒰.f a) (hF : (p ≫ F.left) ≫ Q.hom = t ≫ 𝒰.f a)
      (hG : (p ≫ G.left) ≫ Q.hom = t ≫ 𝒰.f a),
      localCoord (e a).hom (p ≫ F.left) t hF = localCoord (e a).hom (p ≫ G.left) t hG) :
    F = G := by
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ P.hom) _ _ fun a => ?_
  have h : pullback.fst P.hom (𝒰.f a) ≫ P.hom = pullback.snd _ _ ≫ 𝒰.f a := pullback.condition
  exact localCoord_injective (e a) (H a (pullback.fst P.hom (𝒰.f a)) (pullback.snd _ _) h
    (by rw [Category.assoc, Over.w, h]) (by rw [Category.assoc, Over.w, h]))

/-! ### Gluing monomial maps -/

/-- The compatibility of local multipliers `h` with the transition units. -/
def IsMultiplier (M : Matrix I J ℤ) (r : OverlapUnits 𝒰 J) (s : OverlapUnits 𝒰 I)
    (h : ∀ a, I → Γ(𝒰.X a, ⊤)ˣ) : Prop :=
  ∀ a b, unitsPull (pullback.fst (𝒰.f a) (𝒰.f b)) (h a) * monomialVec M (r a b) =
    s a b * unitsPull (pullback.snd (𝒰.f a) (𝒰.f b)) (h b)

section Map

variable (eP : Trivialization 𝒰 P J) (eQ : Trivialization 𝒰 Q I) (M : Matrix I J ℤ)
  (h : ∀ a, I → Γ(𝒰.X a, ⊤)ˣ)

/-- The image of a point under the local formula `w = h a * z ^ M`. -/
def monomialPoint (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a)
    (hp : p ≫ P.hom = t ≫ 𝒰.f a) : W ⟶ Q.left :=
  localPoint (eQ a) t (unitsPull t (h a) * monomialVec M (localCoord (eP a).hom p t hp))

theorem monomialPoint_hom (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a)
    (hp : p ≫ P.hom = t ≫ 𝒰.f a) : monomialPoint eP eQ M h a p t hp ≫ Q.hom = t ≫ 𝒰.f a :=
  localPoint_hom _ _ _

theorem comp_monomialPoint (a : 𝒰.I₀) {W W' : Scheme.{u}} (g : W' ⟶ W) (p : W ⟶ P.left)
    (t : W ⟶ 𝒰.X a) (hp : p ≫ P.hom = t ≫ 𝒰.f a)
    (hp' : (g ≫ p) ≫ P.hom = (g ≫ t) ≫ 𝒰.f a) :
    g ≫ monomialPoint eP eQ M h a p t hp = monomialPoint eP eQ M h a (g ≫ p) (g ≫ t) hp' := by
  refine (comp_localPoint (eQ a) g t _).trans (congrArg (localPoint (eQ a) (g ≫ t)) ?_)
  rw [map_mul, unitsPull_monomialVec, ← unitsPull_comp,
    ← localCoord_comp (eP a).hom g p t hp hp']

theorem monomialPoint_congr (a : 𝒰.I₀) {W : Scheme.{u}} {p p' : W ⟶ P.left} {t t' : W ⟶ 𝒰.X a}
    (hp : p = p') (ht : t = t') (h₁ : p ≫ P.hom = t ≫ 𝒰.f a) (h₂ : p' ≫ P.hom = t' ≫ 𝒰.f a) :
    monomialPoint eP eQ M h a p t h₁ = monomialPoint eP eQ M h a p' t' h₂ := by
  subst hp ht
  rfl

variable {eP eQ M h} {r : OverlapUnits 𝒰 J} {s : OverlapUnits 𝒰 I}

/-- The local formulas agree on overlaps. -/
theorem monomialPoint_eq (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a b : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left)
    (x : W ⟶ 𝒰.X a) (y : W ⟶ 𝒰.X b) (hx : p ≫ P.hom = x ≫ 𝒰.f a)
    (hy : p ≫ P.hom = y ≫ 𝒰.f b) :
    monomialPoint eP eQ M h a p x hx = monomialPoint eP eQ M h b p y hy := by
  have ha := monomialPoint_hom eP eQ M h a p x hx
  have hb : monomialPoint eP eQ M h a p x hx ≫ Q.hom = y ≫ 𝒰.f b := by rw [ha, ← hx, hy]
  apply localCoord_injective (eQ b) (hp := hb) (hq := monomialPoint_hom _ _ _ _ _ _ _ _)
  have hq := hQ a b _ x y ha hb
  have hz := hP a b p x y hx hy
  let m : W ⟶ pullback (𝒰.f a) (𝒰.f b) := pullback.lift x y (hx.symm.trans hy)
  have hm := congrArg (unitsPull m) (hh a b)
  rw [map_mul, map_mul, ← unitsPull_comp, ← unitsPull_comp, unitsPull_monomialVec] at hm
  rw [show m ≫ pullback.fst _ _ = x from pullback.lift_fst _ _ _,
    show m ≫ pullback.snd _ _ = y from pullback.lift_snd _ _ _] at hm
  have hl : localCoord (eQ a).hom (monomialPoint eP eQ M h a p x hx) x ha =
      unitsPull x (h a) * monomialVec M (localCoord (eP a).hom p x hx) :=
    localCoord_localPoint _ _ _ _
  have hr : localCoord (eQ b).hom (monomialPoint eP eQ M h b p y hy) y
      (monomialPoint_hom _ _ _ _ _ _ _ _) =
      unitsPull y (h b) * monomialVec M (localCoord (eP b).hom p y hy) :=
    localCoord_localPoint _ _ _ _
  rw [hr]
  apply mul_left_cancel (a := unitsPull m (s a b))
  rw [← mul_assoc, ← hm, mul_assoc, ← monomialVec_mul]
  exact hq.symm.trans (hl.trans (congrArg (fun z => unitsPull x (h a) * monomialVec M z) hz))

/-- The local morphisms on the cover of `P` agree on overlaps. -/
theorem monomialPoint_overlap (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a b : 𝒰.I₀) :
    pullback.fst (pullback.fst P.hom (𝒰.f a)) (pullback.fst P.hom (𝒰.f b)) ≫
        monomialPoint eP eQ M h a (pullback.fst P.hom (𝒰.f a)) (pullback.snd _ _)
          pullback.condition =
      pullback.snd (pullback.fst P.hom (𝒰.f a)) (pullback.fst P.hom (𝒰.f b)) ≫
        monomialPoint eP eQ M h b (pullback.fst P.hom (𝒰.f b)) (pullback.snd _ _)
          pullback.condition := by
  have hc : pullback.fst (pullback.fst P.hom (𝒰.f a)) (pullback.fst P.hom (𝒰.f b)) ≫
      pullback.fst P.hom (𝒰.f a) = pullback.snd _ _ ≫ pullback.fst P.hom (𝒰.f b) :=
    pullback.condition
  have ha : pullback.fst P.hom (𝒰.f a) ≫ P.hom = pullback.snd _ _ ≫ 𝒰.f a := pullback.condition
  have hb : pullback.fst P.hom (𝒰.f b) ≫ P.hom = pullback.snd _ _ ≫ 𝒰.f b := pullback.condition
  have hb' : (pullback.snd (pullback.fst P.hom (𝒰.f a)) (pullback.fst P.hom (𝒰.f b)) ≫
      pullback.fst P.hom (𝒰.f b)) ≫ P.hom = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ 𝒰.f b := by
    rw [Category.assoc, hb, Category.assoc]
  rw [comp_monomialPoint eP eQ M h a _ _ _ _ (by rw [Category.assoc, ha, Category.assoc]),
    comp_monomialPoint eP eQ M h b _ _ _ _ hb']
  exact (monomialPoint_eq hP hQ hh a b _ _ _ _ (by rw [hc, hb'])).trans
    (monomialPoint_congr eP eQ M h b hc rfl _ _)

variable (eP eQ M h) in
/-- The local morphism on the member `a` of the cover of `P`. -/
def bundlePiece (a : 𝒰.I₀) : pullback P.hom (𝒰.f a) ⟶ Q.left :=
  monomialPoint eP eQ M h a (pullback.fst P.hom (𝒰.f a)) (pullback.snd _ _) pullback.condition

/-- The underlying morphism of schemes of `bundleMap`. -/
def bundleMapLeft (hP : IsTransition eP r) (hQ : IsTransition eQ s) (hh : IsMultiplier M r s h) :
    P.left ⟶ Q.left :=
  Scheme.Cover.glueMorphisms (𝒰.pullback₁ P.hom) (bundlePiece eP eQ M h)
    (fun a b => monomialPoint_overlap hP hQ hh a b)

theorem fst_bundleMapLeft (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a : 𝒰.I₀) :
    pullback.fst P.hom (𝒰.f a) ≫ bundleMapLeft hP hQ hh = bundlePiece eP eQ M h a :=
  Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ P.hom) (bundlePiece eP eQ M h)
    (fun a b => monomialPoint_overlap hP hQ hh a b) a

theorem bundleMapLeft_hom (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) : bundleMapLeft hP hQ hh ≫ Q.hom = P.hom := by
  have key : ∀ a : 𝒰.I₀, pullback.fst P.hom (𝒰.f a) ≫ bundleMapLeft hP hQ hh ≫ Q.hom =
      pullback.fst P.hom (𝒰.f a) ≫ P.hom := fun a => by
    rw [← Category.assoc, fst_bundleMapLeft]
    exact (monomialPoint_hom _ _ _ _ _ _ _ _).trans pullback.condition.symm
  exact Scheme.Cover.hom_ext (𝒰.pullback₁ P.hom) _ _ key

/-- The morphism over `U` given in every frame by `w = h a * z ^ M`. -/
def bundleMap (hP : IsTransition eP r) (hQ : IsTransition eQ s) (hh : IsMultiplier M r s h) :
    P ⟶ Q :=
  Over.homMk (bundleMapLeft hP hQ hh) (bundleMapLeft_hom hP hQ hh)

theorem fst_bundleMap (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a : 𝒰.I₀) :
    pullback.fst P.hom (𝒰.f a) ≫ (bundleMap hP hQ hh).left =
      monomialPoint eP eQ M h a (pullback.fst P.hom (𝒰.f a)) (pullback.snd _ _)
        pullback.condition :=
  fst_bundleMapLeft hP hQ hh a

/-- The value of the glued morphism on points. -/
theorem comp_bundleMap (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a)
    (hp : p ≫ P.hom = t ≫ 𝒰.f a) :
    p ≫ (bundleMap hP hQ hh).left = monomialPoint eP eQ M h a p t hp := by
  have hf : pullback.lift p t hp ≫ pullback.fst P.hom (𝒰.f a) = p := pullback.lift_fst _ _ _
  have hs : pullback.lift p t hp ≫ pullback.snd P.hom (𝒰.f a) = t := pullback.lift_snd _ _ _
  have h' : (pullback.lift p t hp ≫ pullback.fst P.hom (𝒰.f a)) ≫ P.hom =
      (pullback.lift p t hp ≫ pullback.snd P.hom (𝒰.f a)) ≫ 𝒰.f a := by rw [hf, hs, hp]
  calc p ≫ (bundleMap hP hQ hh).left
      = pullback.lift p t hp ≫ pullback.fst P.hom (𝒰.f a) ≫ (bundleMap hP hQ hh).left := by
        rw [← Category.assoc, hf]
    _ = _ := by rw [fst_bundleMap, comp_monomialPoint _ _ _ _ _ _ _ _ _ h']
    _ = _ := monomialPoint_congr eP eQ M h a hf hs _ _

/-- In every frame the glued morphism is `w = h a * z ^ M`. -/
theorem localCoord_bundleMap (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ P.left) (t : W ⟶ 𝒰.X a)
    (hp : p ≫ P.hom = t ≫ 𝒰.f a)
    (hq : (p ≫ (bundleMap hP hQ hh).left) ≫ Q.hom = t ≫ 𝒰.f a) :
    localCoord (eQ a).hom (p ≫ (bundleMap hP hQ hh).left) t hq =
      unitsPull t (h a) * monomialVec M (localCoord (eP a).hom p t hp) :=
  (localCoord_congr _ (comp_bundleMap hP hQ hh a p t hp) rfl _
    (monomialPoint_hom _ _ _ _ _ _ _ _)).trans (localCoord_localPoint _ _ _ _)

end Map

/-! ### Invertible matrices -/

section Iso

variable {eP : Trivialization 𝒰 P J} {eQ : Trivialization 𝒰 Q I} {M : Matrix I J ℤ}
  {N : Matrix J I ℤ} {h : ∀ a, I → Γ(𝒰.X a, ⊤)ˣ} {r : OverlapUnits 𝒰 J} {s : OverlapUnits 𝒰 I}

/-- The multipliers `h⁻¹ ^ N` of the inverse map. -/
theorem IsMultiplier.symm [DecidableEq J] (hh : IsMultiplier M r s h) (hNM : N * M = 1) :
    IsMultiplier N s r fun a => monomialVec N (h a)⁻¹ := by
  intro a b
  have H := congrArg (monomialVec N) (hh a b)
  rw [monomialVec_mul, monomialVec_mul, monomialVec_comp, hNM, monomialVec_one_matrix] at H
  simp only [unitsPull_monomialVec, map_inv, monomialVec_inv]
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, H, mul_assoc, mul_inv_cancel, mul_one]

/-- An invertible exponent matrix gives an isomorphism of bundles over `U`. -/
def bundleIso [DecidableEq I] [DecidableEq J] (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (hNM : N * M = 1) (hMN : M * N = 1) : P ≅ Q where
  hom := bundleMap hP hQ hh
  inv := bundleMap hQ hP (hh.symm hNM)
  hom_inv_id := by
    refine bundle_hom_ext eP fun a {W} p t hp hF hG => ?_
    have hq : (p ≫ (bundleMap hP hQ hh).left) ≫ Q.hom = t ≫ 𝒰.f a := by
      rw [Category.assoc, Over.w, hp]
    refine (localCoord_congr _ (Category.assoc p _ _).symm rfl hF
      (by rw [Category.assoc, Over.w, hq])).trans ?_
    refine Eq.trans ?_ (localCoord_congr _ (Category.comp_id p) rfl hG hp).symm
    rw [localCoord_bundleMap hQ hP (hh.symm hNM) a _ t hq,
      localCoord_bundleMap hP hQ hh a p t hp, monomialVec_mul, monomialVec_comp, hNM,
      monomialVec_one_matrix, unitsPull_monomialVec, map_inv, monomialVec_inv, inv_mul_cancel_left]
  inv_hom_id := by
    refine bundle_hom_ext eQ fun a {W} q t hq hF hG => ?_
    have hp : (q ≫ (bundleMap hQ hP (hh.symm hNM)).left) ≫ P.hom = t ≫ 𝒰.f a := by
      rw [Category.assoc, Over.w, hq]
    refine (localCoord_congr _ (Category.assoc q _ _).symm rfl hF
      (by rw [Category.assoc, Over.w, hp])).trans ?_
    refine Eq.trans ?_ (localCoord_congr _ (Category.comp_id q) rfl hG hq).symm
    rw [localCoord_bundleMap hP hQ hh a _ t hp,
      localCoord_bundleMap hQ hP (hh.symm hNM) a q t hq, monomialVec_mul, unitsPull_monomialVec,
      monomialVec_comp, monomialVec_comp, hMN, monomialVec_one_matrix, monomialVec_one_matrix,
      map_inv, mul_inv_cancel_left]

/-- The version for a square matrix with determinant `1` or `-1`. -/
def bundleIsoOfDet [DecidableEq I] {eP : Trivialization 𝒰 P I} {M : Matrix I I ℤ}
    {r : OverlapUnits 𝒰 I} (hP : IsTransition eP r) (hQ : IsTransition eQ s)
    (hh : IsMultiplier M r s h) (hM : IsUnit M.det) : P ≅ Q :=
  bundleIso hP hQ hh (Matrix.nonsing_inv_mul M hM) (Matrix.mul_nonsing_inv M hM)

end Iso

/-! ### Powers of a line bundle -/

section Powers

variable {M : Matrix I J ℤ} {c : J → ℤ} {d k : I → ℤ} {l : ℤ}

omit [Fintype I] in
/-- If the transition units are the powers `g ^ c` and `g ^ d` of one cocycle and `f` is a local
trivialization of its `l`-th power, then `f ^ k` is a multiplier whenever `d = l * k + M c`. -/
theorem isMultiplier_zpow (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ)
    (f : ∀ a, Γ(𝒰.X a, ⊤)ˣ)
    (hf : ∀ a b, unitsMap (pullback.fst (𝒰.f a) (𝒰.f b)) (f a) =
      g a b ^ l * unitsMap (pullback.snd (𝒰.f a) (𝒰.f b)) (f b))
    (hd : ∀ i, d i = l * k i + zAct M c i) :
    IsMultiplier M (fun a b j => g a b ^ c j) (fun a b i => g a b ^ d i)
      (fun a i => f a ^ k i) := by
  intro a b
  rw [monomialVec_zpow]
  funext i
  simp only [Pi.mul_apply, unitsPull_apply, map_zpow]
  rw [hf, mul_zpow, ← zpow_mul, hd, zpow_add, mul_right_comm]

end Powers

end LaurentCancellation
