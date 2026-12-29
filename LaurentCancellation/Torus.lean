module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# The split torus over an arbitrary scheme

`torus S` is the split one-dimensional torus over `S`. Morphisms from an `S`-scheme `W` to it
are the units of `Γ(W, ⊤)`. For every `g : Spec A ⟶ D` the base change of `D × T` along `g`
is the spectrum of the Laurent polynomial ring over `A`; no hypothesis on `D` or `S` is needed.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry Opposite LaurentPolynomial

/-! ### Laurent polynomial rings -/

section Ring

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- The variable of a Laurent polynomial ring as a unit. -/
def tUnit (R : Type*) [CommRing R] : R[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

@[simp] theorem tUnit_val : (tUnit R : R[T;T⁻¹]) = T 1 := rfl

theorem tUnit_zpow (n : ℤ) : ((tUnit R ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T n := by
  have h := eval₂_T (C : R →+* R[T;T⁻¹]) (tUnit R) n
  rw [← h]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have ih := ih (eval₂_T _ _ _)
    rw [T_add, map_mul, ih, eval₂_T, zpow_one, tUnit_val]
  | pred n ih =>
    have ih := ih (eval₂_T _ _ _)
    rw [T_sub, map_mul, ih, eval₂_T, zpow_neg_one]
    rfl

/-- A ring homomorphism from a Laurent polynomial ring is determined by its restriction to the
coefficients and the image of the variable. -/
theorem laurent_hom_ext {φ ψ : R[T;T⁻¹] →+* A} (hC : φ.comp C = ψ.comp C)
    (hT : Units.map φ.toMonoidHom (tUnit R) = Units.map ψ.toMonoidHom (tUnit R)) : φ = ψ := by
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    have h := congrArg (fun v : Aˣ => ((v ^ n : Aˣ) : A)) hT
    simp only [← map_zpow] at h
    have h' : φ (T n) = ψ (T n) := by
      rw [← tUnit_zpow]
      exact h
    rw [map_mul, map_mul, h']
    exact congrArg (· * ψ (T n)) (RingHom.congr_fun hC a)

theorem map_eval₂_tUnit (f : R →+* A) (x : Aˣ) :
    Units.map (eval₂ f x).toMonoidHom (tUnit R) = x := by
  ext
  change eval₂ f x (T 1) = x
  rw [eval₂_T, zpow_one]

theorem eval₂_comp_C (f : R →+* A) (x : Aˣ) : (eval₂ f x).comp C = f :=
  RingHom.ext fun r => eval₂_C f x r

/-- Change of coefficients, keeping the variable. -/
def laurentMap (f : A →+* B) : A[T;T⁻¹] →+* B[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ f

theorem laurentMap_comp_C (f : A →+* B) : (laurentMap f).comp C = C.comp f :=
  RingHom.ext fun a => AddMonoidAlgebra.mapRingHom_single f 0 a

theorem map_laurentMap_tUnit (f : A →+* B) :
    Units.map (laurentMap f).toMonoidHom (tUnit A) = tUnit B := by
  ext1
  exact (AddMonoidAlgebra.mapRingHom_single f 1 1).trans (by rw [map_one]; rfl)

end Ring

/-! ### Units and morphisms to affine schemes -/

/-- Pullback of global units. -/
def unitsMap {X Y : Scheme.{u}} (f : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] theorem unitsMap_val {X Y : Scheme.{u}} (f : X ⟶ Y) (v : Γ(Y, ⊤)ˣ) :
    (unitsMap f v : Γ(X, ⊤)) = f.appTop.hom v := rfl

@[simp] theorem unitsMap_id (X : Scheme.{u}) (v : Γ(X, ⊤)ˣ) : unitsMap (𝟙 X) v = v := by
  ext1
  simp

theorem unitsMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (v : Γ(Z, ⊤)ˣ) :
    unitsMap (f ≫ g) v = unitsMap f (unitsMap g v) := by
  ext1
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop f g) (v : Γ(Z, ⊤))

/-- Global units of an affine scheme. -/
def specUnits (A : CommRingCat.{u}) : Γ(Spec A, ⊤)ˣ ≃* Aˣ :=
  Units.mapEquiv (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.toMulEquiv

theorem unitsMap_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B) (v : Γ(Spec A, ⊤)ˣ) :
    specUnits B (unitsMap (Spec.map φ) v) = Units.map φ.hom.toMonoidHom (specUnits A v) := by
  ext1
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) (v : Γ(Spec A, ⊤))

theorem unitsMap_specMap_symm {A B : CommRingCat.{u}} (φ : A ⟶ B) (v : Aˣ) :
    unitsMap (Spec.map φ) ((specUnits A).symm v) =
      (specUnits B).symm (Units.map φ.hom.toMonoidHom v) := by
  apply (specUnits B).injective
  rw [unitsMap_specMap, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Morphisms to an affine scheme are ring homomorphisms to the global sections. -/
def specHomEquiv (V : Scheme.{u}) (A : CommRingCat.{u}) : (V ⟶ Spec A) ≃ (A ⟶ Γ(V, ⊤)) where
  toFun f := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  invFun φ := V.toSpecΓ ≫ Spec.map φ
  left_inv f := by
    dsimp only
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  right_inv φ := by
    dsimp only
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id, Category.comp_id]

theorem specHomEquiv_comp_specMap {V : Scheme.{u}} {A B : CommRingCat.{u}} (f : V ⟶ Spec B)
    (φ : A ⟶ B) : specHomEquiv V A (f ≫ Spec.map φ) = φ ≫ specHomEquiv V B f := by
  change (Scheme.ΓSpecIso A).inv ≫ (f ≫ Spec.map φ).appTop =
    φ ≫ (Scheme.ΓSpecIso B).inv ≫ f.appTop
  rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

theorem unitsMap_specUnits_symm {V : Scheme.{u}} {A : CommRingCat.{u}} (f : V ⟶ Spec A)
    (v : Aˣ) : unitsMap f ((specUnits A).symm v) =
      Units.map (specHomEquiv V A f).hom.toMonoidHom v := rfl

/-! ### Spectra of Laurent polynomial rings -/

/-- The Laurent polynomial ring as an object of `CommRingCat`. -/
abbrev laurentRing (A : CommRingCat.{u}) : CommRingCat.{u} := .of A[T;T⁻¹]

/-- The projection from the spectrum of the Laurent polynomial ring. -/
def laurentFst (A : CommRingCat.{u}) : Spec (laurentRing A) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom C)

/-- The variable as a global unit. -/
def laurentUnit (A : CommRingCat.{u}) : Γ(Spec (laurentRing A), ⊤)ˣ :=
  (specUnits (laurentRing A)).symm (tUnit A)

/-- The morphism of spectra given by a change of coefficients. -/
def laurentSpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    Spec (laurentRing B) ⟶ Spec (laurentRing A) :=
  Spec.map (CommRingCat.ofHom (laurentMap φ.hom))

/-- The section `T = 1`. -/
def laurentOne (A : CommRingCat.{u}) : Spec A ⟶ Spec (laurentRing A) :=
  Spec.map (CommRingCat.ofHom (eval₂ (RingHom.id A) 1))

/-- A morphism to the spectrum of a Laurent polynomial ring is a morphism to the spectrum of the
coefficients together with a global unit. -/
def laurentSpecEquiv (V : Scheme.{u}) (A : CommRingCat.{u}) :
    (V ⟶ Spec (laurentRing A)) ≃ (V ⟶ Spec A) × Γ(V, ⊤)ˣ where
  toFun m := (m ≫ laurentFst A, unitsMap m (laurentUnit A))
  invFun p := (specHomEquiv V (laurentRing A)).symm
    (CommRingCat.ofHom (eval₂ (specHomEquiv V A p.1).hom p.2))
  left_inv m := by
    rw [Equiv.symm_apply_eq]
    ext1
    apply laurent_hom_ext
    · refine (eval₂_comp_C _ _).trans ?_
      exact congrArg CommRingCat.Hom.hom (specHomEquiv_comp_specMap m _)
    · exact map_eval₂_tUnit _ _
  right_inv p := by
    apply Prod.ext
    · apply (specHomEquiv V A).injective
      refine (specHomEquiv_comp_specMap _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      ext1
      exact eval₂_comp_C _ _
    · refine (unitsMap_specUnits_symm _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact map_eval₂_tUnit _ _

theorem laurentSpec_hom_ext {V : Scheme.{u}} {A : CommRingCat.{u}}
    {m n : V ⟶ Spec (laurentRing A)} (h₁ : m ≫ laurentFst A = n ≫ laurentFst A)
    (h₂ : unitsMap m (laurentUnit A) = unitsMap n (laurentUnit A)) : m = n :=
  (laurentSpecEquiv V A).injective (Prod.ext h₁ h₂)

@[reassoc]
theorem laurentSpecMap_fst {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    laurentSpecMap φ ≫ laurentFst A = laurentFst B ≫ Spec.map φ := by
  unfold laurentSpecMap laurentFst
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact laurentMap_comp_C φ.hom

theorem laurentSpecMap_unit {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    unitsMap (laurentSpecMap φ) (laurentUnit A) = laurentUnit B := by
  refine (unitsMap_specMap_symm _ _).trans ?_
  exact congrArg (specUnits (laurentRing B)).symm (map_laurentMap_tUnit φ.hom)

@[reassoc (attr := simp)]
theorem laurentOne_fst (A : CommRingCat.{u}) : laurentOne A ≫ laurentFst A = 𝟙 _ := by
  unfold laurentOne laurentFst
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext1
  exact eval₂_comp_C _ _

@[simp] theorem laurentOne_unit (A : CommRingCat.{u}) :
    unitsMap (laurentOne A) (laurentUnit A) = 1 := by
  refine (unitsMap_specMap_symm _ _).trans ?_
  refine (congrArg (specUnits A).symm (map_eval₂_tUnit _ _)).trans ?_
  exact map_one _

/-! ### The torus and its functor of points -/

/-- The split torus over the terminal scheme. -/
def absTorus : Scheme.{u} := Spec (laurentRing (.of (ULift.{u} ℤ)))

/-- Morphisms to the absolute torus are global units. -/
def absTorusEquiv (V : Scheme.{u}) : (V ⟶ absTorus.{u}) ≃ Γ(V, ⊤)ˣ :=
  letI : Unique (V ⟶ Spec (.of (ULift.{u} ℤ))) :=
    { default := specULiftZIsTerminal.from V
      uniq := fun _ => specULiftZIsTerminal.hom_ext _ _ }
  (laurentSpecEquiv V _).trans (Equiv.uniqueProd _ _)

theorem absTorusEquiv_comp {V W : Scheme.{u}} (g : V ⟶ W) (h : W ⟶ absTorus.{u}) :
    absTorusEquiv V (g ≫ h) = unitsMap g (absTorusEquiv W h) :=
  unitsMap_comp g h _

/-- The split torus over an arbitrary scheme `S`. -/
def torus (S : Scheme.{u}) : Over S := (Over.star S).obj absTorus

variable {S : Scheme.{u}}

/-- Morphisms of `S`-schemes from `W` to the torus are the global units on `W`. -/
def torusEquiv (W : Over S) : (W ⟶ torus S) ≃ Γ(W.left, ⊤)ˣ :=
  ((Over.forgetAdjStar S).homEquiv W absTorus).symm.trans (absTorusEquiv W.left)

theorem torusEquiv_comp {V W : Over S} (g : V ⟶ W) (h : W ⟶ torus S) :
    torusEquiv V (g ≫ h) = unitsMap g.left (torusEquiv W h) := by
  refine (congrArg (absTorusEquiv V.left)
    ((Over.forgetAdjStar S).homEquiv_naturality_left_symm g h)).trans ?_
  exact absTorusEquiv_comp g.left _

theorem comp_torusEquiv_symm {V W : Over S} (g : V ⟶ W) (v : Γ(W.left, ⊤)ˣ) :
    g ≫ (torusEquiv W).symm v = (torusEquiv V).symm (unitsMap g.left v) := by
  apply (torusEquiv V).injective
  rw [torusEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The unit section of the torus. -/
def oneSection (S : Scheme.{u}) : Over.mk (𝟙 S) ⟶ torus S := (torusEquiv _).symm 1

/-- The constant morphism with value `1`. -/
def oneHom (W : Over S) : W ⟶ torus S := (torusEquiv W).symm 1

@[simp] theorem torusEquiv_oneHom (W : Over S) : torusEquiv W (oneHom W) = 1 :=
  Equiv.apply_symm_apply _ _

@[reassoc (attr := simp)]
theorem comp_oneHom {V W : Over S} (g : V ⟶ W) : g ≫ oneHom W = oneHom V := by
  unfold oneHom
  rw [comp_torusEquiv_symm, map_one]

/-- The constant morphism factors through the unit section. -/
theorem comp_oneSection {W : Over S} (g : W ⟶ Over.mk (𝟙 S)) : g ≫ oneSection S = oneHom W :=
  comp_oneHom g

/-! ### Products with the torus -/

/-- The coordinate of `D × T` as a global unit. -/
def coord (D : Over S) : Γ((D ⨯ torus S).left, ⊤)ˣ := torusEquiv _ prod.snd

/-- A morphism to `D × T` is a morphism to `D` and a global unit. -/
def prodTorusEquiv (V D : Over S) : (V ⟶ D ⨯ torus S) ≃ (V ⟶ D) × Γ(V.left, ⊤)ˣ where
  toFun m := (m ≫ prod.fst, unitsMap m.left (coord D))
  invFun p := prod.lift p.1 ((torusEquiv V).symm p.2)
  left_inv m := by
    apply Limits.prod.hom_ext
    · rw [prod.lift_fst]
    · dsimp only
      rw [prod.lift_snd, coord, ← torusEquiv_comp, Equiv.symm_apply_apply]
  right_inv p := by
    apply Prod.ext
    · exact prod.lift_fst _ _
    · dsimp only
      rw [coord, ← torusEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]

theorem prodTorus_hom_ext {V D : Over S} {m n : V ⟶ D ⨯ torus S}
    (h₁ : m ≫ prod.fst = n ≫ prod.fst)
    (h₂ : unitsMap m.left (coord D) = unitsMap n.left (coord D)) : m = n :=
  (prodTorusEquiv V D).injective (Prod.ext h₁ h₂)

/-- The unit section of `D × T` over `D`. -/
def unitSection (D : Over S) : D ⟶ D ⨯ torus S := prod.lift (𝟙 D) (oneHom D)

@[reassoc (attr := simp)]
theorem unitSection_fst (D : Over S) : unitSection D ≫ prod.fst = 𝟙 D := prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem unitSection_snd (D : Over S) : unitSection D ≫ prod.snd = oneHom D := prod.lift_snd _ _

@[simp] theorem unitSection_coord (D : Over S) : unitsMap (unitSection D).left (coord D) = 1 := by
  rw [coord, ← torusEquiv_comp, unitSection_snd, torusEquiv_oneHom]

/-- Restriction of `D × T` along a morphism of the first factor. -/
def torusMap {D' D : Over S} (h : D' ⟶ D) : D' ⨯ torus S ⟶ D ⨯ torus S := prod.map h (𝟙 _)

@[reassoc (attr := simp)]
theorem torusMap_fst {D' D : Over S} (h : D' ⟶ D) :
    torusMap h ≫ prod.fst = prod.fst ≫ h := prod.map_fst _ _

@[simp] theorem torusMap_coord {D' D : Over S} (h : D' ⟶ D) :
    unitsMap (torusMap h).left (coord D) = coord D' := by
  rw [coord, ← torusEquiv_comp, torusMap, prod.map_snd, Category.comp_id, coord]

@[reassoc]
theorem unitSection_torusMap {D' D : Over S} (h : D' ⟶ D) :
    unitSection D' ≫ torusMap h = h ≫ unitSection D := by
  apply prodTorus_hom_ext
  · simp
  · rw [Over.comp_left, Over.comp_left, unitsMap_comp, unitsMap_comp, torusMap_coord,
      unitSection_coord, unitSection_coord, map_one]

/-! ### Laurent charts -/

/-- The `S`-scheme `Spec A[T;T⁻¹]` associated with an affine `S`-scheme over `D`. -/
abbrev laurentOver (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) : Over S :=
  Over.mk (laurentFst A ≫ g ≫ D.hom)

/-- The Laurent chart of `D × T` above `g : Spec A ⟶ D`. -/
def chartOver (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    laurentOver D g ⟶ D ⨯ torus S :=
  (prodTorusEquiv _ D).symm (Over.homMk (laurentFst A ≫ g) (Category.assoc _ _ _), laurentUnit A)

/-- The underlying morphism of schemes of a Laurent chart. -/
def chart (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    Spec (laurentRing A) ⟶ (D ⨯ torus S).left := (chartOver D g).left

@[reassoc]
theorem chart_fst (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    chart D g ≫ (prod.fst : D ⨯ torus S ⟶ D).left = laurentFst A ≫ g :=
  congrArg (fun p => p.1.left) ((prodTorusEquiv (laurentOver D g) D).apply_symm_apply _)

theorem chart_coord (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    unitsMap (chart D g) (coord D) = laurentUnit A :=
  congrArg Prod.snd ((prodTorusEquiv (laurentOver D g) D).apply_symm_apply _)

/-- Morphisms of schemes to `D × T` are determined by the projection to `D` and the coordinate. -/
theorem prodTorus_left_hom_ext {D : Over S} {V : Scheme.{u}} {m n : V ⟶ (D ⨯ torus S).left}
    (h₁ : m ≫ (prod.fst : D ⨯ torus S ⟶ D).left = n ≫ (prod.fst : D ⨯ torus S ⟶ D).left)
    (h₂ : unitsMap m (coord D) = unitsMap n (coord D)) : m = n := by
  have hw : n ≫ (D ⨯ torus S).hom = m ≫ (D ⨯ torus S).hom := by
    rw [← Over.w (prod.fst : D ⨯ torus S ⟶ D), ← Category.assoc, ← Category.assoc, h₁]
  let m' : Over.mk (m ≫ (D ⨯ torus S).hom) ⟶ D ⨯ torus S := Over.homMk m rfl
  let n' : Over.mk (m ≫ (D ⨯ torus S).hom) ⟶ D ⨯ torus S := Over.homMk n hw
  have h : m' = n' := prodTorus_hom_ext (Over.OverMorphism.ext h₁) h₂
  exact congrArg CommaMorphism.left h

/-- The affine Laurent presentation: a chart is the base change of `D × T` along `g`. -/
theorem chart_isPullback (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    IsPullback (chart D g) (laurentFst A) (prod.fst : D ⨯ torus S ⟶ D).left g := by
  refine ⟨⟨chart_fst D g⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (laurentSpecEquiv s.pt A).symm (s.snd, unitsMap s.fst (coord D))) ?_ ?_ ?_⟩⟩
  · intro s
    have h := (laurentSpecEquiv s.pt A).apply_symm_apply (s.snd, unitsMap s.fst (coord D))
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply prodTorus_left_hom_ext
    · rw [Category.assoc, chart_fst, ← Category.assoc]
      exact (congrArg (· ≫ g) h₁).trans s.condition.symm
    · rw [unitsMap_comp, chart_coord]
      exact h₂
  · intro s
    exact congrArg Prod.fst
      ((laurentSpecEquiv s.pt A).apply_symm_apply (s.snd, unitsMap s.fst (coord D)))
  · intro s m h₁ h₂
    rw [Equiv.eq_symm_apply]
    apply Prod.ext
    · exact h₂
    · change unitsMap m (laurentUnit A) = _
      rw [← chart_coord D g, ← unitsMap_comp, h₁]

/-- Charts are compatible with restriction of the affine scheme. -/
@[reassoc]
theorem laurentSpecMap_chart (D : Over S) {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (g : Spec A ⟶ D.left) :
    laurentSpecMap φ ≫ chart D g = chart D (Spec.map φ ≫ g) := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, chart_fst, chart_fst, laurentSpecMap_fst_assoc]
  · rw [unitsMap_comp, chart_coord, chart_coord, laurentSpecMap_unit]

/-- Charts are compatible with morphisms of the first factor. -/
@[reassoc]
theorem chart_torusMap {D' D : Over S} (h : D' ⟶ D) {A : CommRingCat.{u}}
    (g : Spec A ⟶ D'.left) : chart D' g ≫ (torusMap h).left = chart D (g ≫ h.left) := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, ← Over.comp_left, torusMap_fst, Over.comp_left, chart_fst_assoc, chart_fst]
  · rw [unitsMap_comp, torusMap_coord, chart_coord, chart_coord]

/-- In a chart the unit section is evaluation at `T = 1`. -/
@[reassoc]
theorem laurentOne_chart (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    laurentOne A ≫ chart D g = g ≫ (unitSection D).left := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, chart_fst, laurentOne_fst_assoc, Category.assoc, ← Over.comp_left,
      unitSection_fst, Over.id_left, Category.comp_id]
  · rw [unitsMap_comp, chart_coord, laurentOne_unit, unitsMap_comp, unitSection_coord, map_one]

instance chart_isIso (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) [IsIso g] :
    IsIso (chart D g) := (chart_isPullback D g).isIso_fst_of_isIso

/-- If `D` is affine, then `D × T` is the spectrum of the Laurent polynomial ring over `Γ(D, ⊤)`.
The base scheme `S` is arbitrary. -/
def affineIso (D : Over S) [IsAffine D.left] :
    Spec (laurentRing Γ(D.left, ⊤)) ≅ (D ⨯ torus S).left :=
  asIso (chart D D.left.isoSpec.inv)

@[reassoc]
theorem affineIso_fst (D : Over S) [IsAffine D.left] :
    (affineIso D).hom ≫ (prod.fst : D ⨯ torus S ⟶ D).left =
      laurentFst _ ≫ D.left.isoSpec.inv := chart_fst _ _

theorem affineIso_coord (D : Over S) [IsAffine D.left] :
    unitsMap (affineIso D).hom (coord D) = laurentUnit _ := chart_coord _ _

@[reassoc]
theorem affineIso_unitSection (D : Over S) [IsAffine D.left] :
    laurentOne _ ≫ (affineIso D).hom = D.left.isoSpec.inv ≫ (unitSection D).left :=
  laurentOne_chart _ _

/-- The affine presentations are compatible with arbitrary morphisms of affine `S`-schemes. -/
@[reassoc]
theorem affineIso_naturality {D' D : Over S} [IsAffine D'.left] [IsAffine D.left] (h : D' ⟶ D) :
    laurentSpecMap h.left.appTop ≫ (affineIso D).hom =
      (affineIso D').hom ≫ (torusMap h).left := by
  change laurentSpecMap h.left.appTop ≫ chart D _ = chart D' _ ≫ (torusMap h).left
  rw [laurentSpecMap_chart, chart_torusMap, Scheme.isoSpec_inv_naturality]

/-! ### Units in Laurent charts -/

/-- A unit on `D × T` read as a Laurent polynomial above `g : Spec A ⟶ D`. -/
def chartUnit (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    Γ((D ⨯ torus S).left, ⊤)ˣ →* (A[T;T⁻¹])ˣ :=
  (specUnits (laurentRing A)).toMonoidHom.comp (unitsMap (chart D g))

@[simp] theorem chartUnit_coord (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) :
    chartUnit D g (coord D) = tUnit A := by
  change specUnits (laurentRing A) (unitsMap (chart D g) (coord D)) = _
  rw [chart_coord]
  exact MulEquiv.apply_symm_apply _ _

/-- Restriction changes the coefficients of a unit and keeps the variable. -/
theorem chartUnit_restrict (D : Over S) {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (g : Spec A ⟶ D.left) (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    chartUnit D (Spec.map φ ≫ g) f = Units.map (laurentMap φ.hom).toMonoidHom (chartUnit D g f) := by
  change specUnits (laurentRing B) (unitsMap (chart D (Spec.map φ ≫ g)) f) = _
  rw [← laurentSpecMap_chart, unitsMap_comp]
  exact unitsMap_specMap _ _

theorem chartUnit_torusMap {D' D : Over S} (h : D' ⟶ D) {A : CommRingCat.{u}}
    (g : Spec A ⟶ D'.left) (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    chartUnit D' g (unitsMap (torusMap h).left f) = chartUnit D (g ≫ h.left) f := by
  change specUnits (laurentRing A) (unitsMap (chart D' g) (unitsMap (torusMap h).left f)) = _
  rw [← unitsMap_comp, chart_torusMap]
  rfl

/-- A unit pulled back from `D` is constant in every chart. -/
theorem chartUnit_fst (D : Over S) {A : CommRingCat.{u}} (g : Spec A ⟶ D.left)
    (v : Γ(D.left, ⊤)ˣ) :
    chartUnit D g (unitsMap (prod.fst : D ⨯ torus S ⟶ D).left v) =
      Units.map (C : A →+* A[T;T⁻¹]).toMonoidHom (specUnits A (unitsMap g v)) := by
  change specUnits (laurentRing A) (unitsMap (chart D g) (unitsMap _ v)) = _
  rw [← unitsMap_comp, chart_fst, unitsMap_comp]
  exact unitsMap_specMap _ _

end LaurentCancellation
