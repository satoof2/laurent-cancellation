module

public import LaurentCancellation.ProjFrames
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The standard frames of `𝒪(c)` on `D₊(F)`

Over a part of `D₊(F)` where `x a` is invertible, the homogeneous coordinates span a line with the
normalized generator `(x i / x a)_i`. This is `𝒪(-1)`; its tensor powers and those of its dual are
the twists `𝒪(c)`, with frames `x a ^ c`. For every scheme `T` over `D₊(F)`, sections of `𝒪(c)` are
identified with families of functions satisfying `z a = (x b / x a) ^ c * z b`, compatibly with
pullback. The polynomial `F` is a section of `𝒪(ℓ)` with coefficients `F / x a ^ ℓ`.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open scoped TensorProduct

/-! ### Modules with a frame -/

/-- A generator of a module together with its coordinate: the module is free of rank one on
`gen`, and `coef` reads off the coefficient. -/
structure RankOneFrame (R M : Type*) [CommRing R] [AddCommMonoid M] [Module R M] where
  /-- The generator. -/
  gen : M
  /-- The coefficient with respect to the generator. -/
  coef : M →ₗ[R] R
  coef_gen : coef gen = 1
  coef_smul_gen : ∀ m, coef m • gen = m

namespace RankOneFrame

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

attribute [simp] coef_gen coef_smul_gen

theorem coef_smul (e : RankOneFrame R M) (r : R) : e.coef (r • e.gen) = r := by
  rw [map_smul, coef_gen, smul_eq_mul, mul_one]

/-- The trivialization defined by a frame. -/
def equiv (e : RankOneFrame R M) : R ≃ₗ[R] M where
  toLinearMap := LinearMap.toSpanSingleton R M e.gen
  invFun := e.coef
  left_inv r := e.coef_smul r
  right_inv m := e.coef_smul_gen m

/-- The dual frame. -/
def dual (e : RankOneFrame R M) : RankOneFrame R (Module.Dual R M) where
  gen := e.coef
  coef := Module.Dual.eval R M e.gen
  coef_gen := e.coef_gen
  coef_smul_gen ξ := by
    ext m
    change ξ e.gen * e.coef m = ξ m
    conv_rhs => rw [← e.coef_smul_gen m, map_smul, smul_eq_mul, mul_comm]

/-- The frame of a tensor power. -/
def pow (e : RankOneFrame R M) (n : ℕ) : RankOneFrame R (⨂[R]^n M) where
  gen := PiTensorProduct.tprod R fun _ => e.gen
  coef := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra R (Fin n) R).compLinearMap fun _ => e.coef)
  coef_gen := by simp
  coef_smul_gen m := by
    induction m using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [map_smul, smul_assoc]
      congr 1
      rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      refine (MultilinearMap.map_smul_univ (PiTensorProduct.tprod R) _ _).symm.trans ?_
      exact congrArg _ (funext fun i => e.coef_smul_gen _)
    | add x y hx hy => rw [map_add, add_smul, hx, hy]

/-- The frame of a tensor product. -/
def tensor (e : RankOneFrame R M) (e' : RankOneFrame R N) : RankOneFrame R (M ⊗[R] N) where
  gen := e.gen ⊗ₜ e'.gen
  coef := (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map e.coef e'.coef
  coef_gen := by simp
  coef_smul_gen m := by
    induction m using TensorProduct.inductionOn with
    | tmul x y =>
      simp [mul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    | add x y hx hy => rw [map_add, add_smul, hx, hy]

end RankOneFrame

/-! ### Twists of a module -/

/-- The integral tensor powers of a line: powers of the dual for positive exponents, and powers
of the module itself for negative exponents. If `M` is the tautological line `𝒪(-1)`, this is
`𝒪(c)`. -/
abbrev Twist (R M : Type*) [CommRing R] [AddCommMonoid M] [Module R M] (c : ℤ) : Type _ :=
  (⨂[R]^c.toNat (Module.Dual R M)) ⊗[R] (⨂[R]^(-c).toNat M)

namespace RankOneFrame

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The standard frame of a twist. -/
def twist (e : RankOneFrame R M) (c : ℤ) : RankOneFrame R (Twist R M c) :=
  (e.dual.pow c.toNat).tensor (e.pow (-c).toNat)

variable {e e' : RankOneFrame R M} {g : Rˣ}

theorem dual_gen_change (h : e.gen = (g : R) • e'.gen) :
    e'.dual.gen = (g : R) • e.dual.gen := by
  ext m
  change e'.coef m = (g : R) * e.coef m
  conv_lhs => rw [← e.coef_smul_gen m, h, smul_comm, map_smul, smul_eq_mul, map_smul, coef_gen,
    smul_eq_mul, mul_one]

theorem pow_gen_change {r : R} (h : e.gen = r • e'.gen) (n : ℕ) :
    (e.pow n).gen = r ^ n • (e'.pow n).gen := by
  change PiTensorProduct.tprod R (fun _ => e.gen) = r ^ n • PiTensorProduct.tprod R fun _ => e'.gen
  simp [h, MultilinearMap.map_smul_univ]

/-- If `e = g • e'` in the line `𝒪(-1)`, then the frames of the twist by `c` satisfy
`e' = g ^ c • e`. -/
theorem twist_gen_change (h : e.gen = (g : R) • e'.gen) (c : ℤ) :
    (e'.twist c).gen = ((g ^ c : Rˣ) : R) • (e.twist c).gen := by
  have h' : e'.gen = ((g⁻¹ : Rˣ) : R) • e.gen := by rw [h, smul_smul, Units.inv_mul, one_smul]
  have hg : g ^ c = g ^ c.toNat * g⁻¹ ^ (-c).toNat := by
    conv_lhs => rw [← Int.toNat_sub_toNat_neg c]
    rw [zpow_sub, zpow_natCast, zpow_natCast, inv_pow]
  change (e'.dual.pow _).gen ⊗ₜ[R] (e'.pow _).gen = _ • ((e.dual.pow _).gen ⊗ₜ[R] (e.pow _).gen)
  rw [pow_gen_change (dual_gen_change h), pow_gen_change h', TensorProduct.smul_tmul_smul, hg]
  push_cast
  rfl

theorem twist_coef_change (h : e.gen = (g : R) • e'.gen) (c : ℤ) (s : Twist R M c) :
    (e.twist c).coef s = ((g ^ c : Rˣ) : R) * (e'.twist c).coef s := by
  conv_lhs => rw [← (e'.twist c).coef_smul_gen s, twist_gen_change h, map_smul, map_smul, coef_gen]
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-! ### Restriction along a ring homomorphism -/

variable {S N : Type*} [CommRing S] [AddCommMonoid N] [Module S N]

/-- Restriction of the coefficient, with the frame carried to a frame. -/
def res (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N) : M →ₛₗ[φ] N where
  toFun m := φ (e.coef m) • f.gen
  map_add' m n := by rw [map_add, map_add, add_smul]
  map_smul' r m := by rw [map_smul, smul_eq_mul, map_mul, mul_smul]

theorem res_apply (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N) (m : M) :
    res φ e f m = φ (e.coef m) • f.gen := rfl

@[simp] theorem res_gen (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N) :
    res φ e f e.gen = f.gen := by rw [res_apply, coef_gen, map_one, one_smul]

@[simp] theorem coef_res (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N) (m : M) :
    f.coef (res φ e f m) = φ (e.coef m) := f.coef_smul _

@[simp] theorem res_id (e : RankOneFrame R M) (m : M) : res (RingHom.id R) e e m = m :=
  e.coef_smul_gen m

theorem res_comp {S' N' : Type*} [CommRing S'] [AddCommMonoid N'] [Module S' N'] (φ : R →+* S)
    (φ' : S →+* S') (e : RankOneFrame R M) (f : RankOneFrame S N) (f' : RankOneFrame S' N')
    (m : M) : res φ' f f' (res φ e f m) = res (φ'.comp φ) e f' m := by
  rw [res_apply φ', coef_res, res_apply, RingHom.comp_apply]

/-- Restriction does not depend on the frames, as long as the frames change compatibly. -/
theorem res_eq_of_change (φ : R →+* S) {e e' : RankOneFrame R M} {f f' : RankOneFrame S N} {r : R}
    (h : e.gen = r • e'.gen) (h' : f.gen = φ r • f'.gen) : res φ e f = res φ e' f' := by
  ext m
  have hm : e'.coef m = e.coef m * r := by
    conv_lhs => rw [← e.coef_smul_gen m, h, map_smul, map_smul, coef_gen, smul_eq_mul, smul_eq_mul,
      mul_one]
  rw [res_apply, res_apply, h', hm, map_mul, mul_smul]

/-- Equality of two restrictions, read in the coefficients of frames differing by `g`. -/
theorem res_eq_res_iff {R' M' : Type*} [CommRing R'] [AddCommMonoid M'] [Module R' M']
    (φ : R →+* S) (φ' : R' →+* S) (e : RankOneFrame R M) (e' : RankOneFrame R' M')
    {f f' : RankOneFrame S N} {g : S} (h : ∀ n, f.coef n = g * f'.coef n) (m : M) (m' : M') :
    res φ e f m = res φ' e' f' m' ↔ φ (e.coef m) = g * φ' (e'.coef m') := by
  rw [← f.equiv.symm.injective.eq_iff]
  change f.coef _ = f.coef _ ↔ _
  rw [coef_res, h, coef_res]

/-- Restriction of the dual is compatible with evaluation. -/
theorem dual_res_apply (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N)
    (ξ : Module.Dual R M) (m : M) :
    (res φ e.dual f.dual ξ) (res φ e f m) = φ (ξ m) := by
  change φ (ξ e.gen) * f.coef (res φ e f m) = _
  rw [coef_res, ← map_mul, mul_comm, ← smul_eq_mul, ← map_smul, coef_smul_gen]

/-- On pure tensors, restriction of a twist is the restriction of the factors. -/
theorem twist_res_tmul (φ : R →+* S) (e : RankOneFrame R M) (f : RankOneFrame S N) (c : ℤ)
    (ξ : Fin c.toNat → Module.Dual R M) (m : Fin (-c).toNat → M) :
    res φ (e.twist c) (f.twist c) (PiTensorProduct.tprod R ξ ⊗ₜ PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod S (fun i => res φ e.dual f.dual (ξ i)) ⊗ₜ
        PiTensorProduct.tprod S (fun i => res φ e f (m i)) := by
  have h : (e.twist c).coef (PiTensorProduct.tprod R ξ ⊗ₜ PiTensorProduct.tprod R m) =
      (∏ i, e.dual.coef (ξ i)) * ∏ i, e.coef (m i) := by
    simp [twist, tensor, pow]
  rw [res_apply, h, map_mul, map_prod, map_prod]
  simp only [res_apply, MultilinearMap.map_smul_univ, TensorProduct.smul_tmul_smul]
  rfl

end RankOneFrame

/-! ### Lines spanned by a normalized column -/

section Line

variable {ι R S : Type*} [CommRing R] [CommRing S] {L : Submodule R (ι → R)} {v w : ι → R}
  {a b : ι}

/-- The frame of a line given by a generating column with entry `1` at `a`; the coefficient is
the entry at `a`. -/
def lineFrame (v : ι → R) (a : ι) (hv : v a = 1) (hL : Submodule.span R {v} = L) :
    RankOneFrame R L where
  gen := ⟨v, hL ▸ Submodule.mem_span_singleton_self v⟩
  coef := LinearMap.proj a ∘ₗ L.subtype
  coef_gen := hv
  coef_smul_gen m := by
    obtain ⟨m, hm⟩ := m
    subst hL
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm
    ext i
    simp [hv]

@[simp] theorem lineFrame_gen (hv : v a = 1) (hL : Submodule.span R {v} = L) :
    ((lineFrame v a hv hL).gen : ι → R) = v := rfl

@[simp] theorem lineFrame_coef (hv : v a = 1) (hL : Submodule.span R {v} = L) (m : L) :
    (lineFrame v a hv hL).coef m = (m : ι → R) a := rfl

theorem span_eq_of_eq_smul {g : Rˣ} (h : v = (g : R) • w) :
    Submodule.span R {v} = Submodule.span R {w} := by
  rw [h]
  exact Submodule.span_singleton_smul_eq g.isUnit w

theorem lineFrame_change {g : Rˣ} (h : v = (g : R) • w) (hv : v a = 1) (hw : w b = 1)
    (hL : Submodule.span R {v} = L) (hL' : Submodule.span R {w} = L) :
    (lineFrame v a hv hL).gen = (g : R) • (lineFrame w b hw hL').gen :=
  Subtype.ext h

/-- Restriction of a line is entrywise application of the ring homomorphism. -/
theorem lineFrame_res (φ : R →+* S) (hv : v a = 1) (hL : Submodule.span R {v} = L)
    {L' : Submodule S (ι → S)} (hv' : (φ ∘ v) a = 1) (hL' : Submodule.span S {φ ∘ v} = L')
    (m : L) :
    (RankOneFrame.res φ (lineFrame v a hv hL) (lineFrame (φ ∘ v) a hv' hL') m : ι → S) =
      φ ∘ (m : ι → R) := by
  conv_rhs => rw [← (lineFrame v a hv hL).coef_smul_gen m]
  ext i
  simp [RankOneFrame.res_apply]

end Line

/-! ### Evaluation of degree zero fractions on open subschemes -/

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)

/-- A fraction of degree zero with denominator a power of `t`, as a global function on an open
subscheme contained in `D₊(t)`. -/
def fractionHom {W : (projSpace κ).Opens} {t : MvPolynomial (Fin (κ + 1)) ℂ}
    (h : W ≤ Proj.basicOpen 𝒜 t) : Away 𝒜 t →+* Γ(W.toScheme, ⊤) :=
  (Proj.awayToSection 𝒜 t ≫ (projSpace κ).presheaf.map (homOfLE h).op ≫ W.topIso.inv).hom

/-- Restriction of global functions between open subschemes. -/
theorem topIso_inv_homOfLE {X : Scheme.{0}} {W W' : X.Opens} (e : W' ≤ W) :
    W.topIso.inv ≫ (X.homOfLE e).appTop = X.presheaf.map (homOfLE e).op ≫ W'.topIso.inv := by
  rw [Scheme.homOfLE_appTop]
  refine (Functor.map_comp X.presheaf _ _).symm.trans
    (Eq.trans ?_ (Functor.map_comp X.presheaf _ _))
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

/-- Fractions are compatible with inclusions of open subschemes. -/
theorem homOfLE_fractionHom {W W' : (projSpace κ).Opens} {t : MvPolynomial (Fin (κ + 1)) ℂ}
    (e : W' ≤ W) (h : W ≤ Proj.basicOpen 𝒜 t) (s : Away 𝒜 t) :
    ((projSpace κ).homOfLE e).appTop.hom (fractionHom h s) = fractionHom (e.trans h) s := by
  refine ConcreteCategory.congr_hom (?_ : (Proj.awayToSection 𝒜 t ≫
    (projSpace κ).presheaf.map (homOfLE h).op ≫ W.topIso.inv) ≫ ((projSpace κ).homOfLE e).appTop =
    Proj.awayToSection 𝒜 t ≫ (projSpace κ).presheaf.map (homOfLE (e.trans h)).op ≫
      W'.topIso.inv) s
  rw [Category.assoc, Category.assoc, topIso_inv_homOfLE]
  refine congrArg (Proj.awayToSection 𝒜 t ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W'.topIso.inv) ?_)
  exact (Functor.map_comp (projSpace κ).presheaf _ _).symm

/-- Fractions are compatible with enlarging the denominator. -/
theorem fractionHom_awayMap {W : (projSpace κ).Opens} {d : ℕ}
    {Y Z t : MvPolynomial (Fin (κ + 1)) ℂ} (ht : t ∈ 𝒜 d) (e : Y = Z * t)
    (h : W ≤ Proj.basicOpen 𝒜 Y) (h' : W ≤ Proj.basicOpen 𝒜 Z) (s : Away 𝒜 Z) :
    fractionHom h (awayMap 𝒜 ht e s) = fractionHom h' s := by
  have key := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection 𝒜 ht e) s
  have hres : (projSpace κ).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨_, e⟩)).op ≫
      (projSpace κ).presheaf.map (homOfLE h).op = (projSpace κ).presheaf.map (homOfLE h').op :=
    (Functor.map_comp (projSpace κ).presheaf _ _).symm
  change W.topIso.inv.hom (((projSpace κ).presheaf.map (homOfLE h).op).hom
      ((Proj.awayToSection 𝒜 Y).hom (awayMap 𝒜 ht e s))) =
    W.topIso.inv.hom (((projSpace κ).presheaf.map (homOfLE h').op).hom
      ((Proj.awayToSection 𝒜 Z).hom s))
  refine congrArg W.topIso.inv.hom ?_
  refine (congrArg ((projSpace κ).presheaf.map (homOfLE h).op).hom key).trans ?_
  exact ConcreteCategory.congr_hom hres _

/-! ### Normalized homogeneous coordinates -/

/-- The fraction `x i / x a`, written as `F * x i / (F * x a)`. -/
def normalizedCoord (hF : F ∈ 𝒜 ℓ) (a i : Fin (κ + 1)) : Away 𝒜 (frameDen F a) :=
  Away.mk 𝒜 (frameDen_mem hF a) 1 (F * x i) (by rw [one_smul]; exact frameDen_mem hF i)

theorem normalizedCoord_self (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : normalizedCoord hF a a = 1 := by
  rw [ext_iff_val, val_one, normalizedCoord, Away.val_mk, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

/-- `x i / x a = (x b / x a) * (x i / x b)` over the common denominator. -/
theorem normalizedCoord_change (hF : F ∈ 𝒜 ℓ) (a b i : Fin (κ + 1)) :
    awayMap 𝒜 (frameVar_mem b) (rfl : framePairDen F a b = _) (normalizedCoord hF a i) =
      frameG hF a b * awayMap 𝒜 (frameVar_mem a) (framePairDen_eq F a b)
        (normalizedCoord hF b i) := by
  rw [normalizedCoord, normalizedCoord, awayMap_mk, awayMap_mk, frameG_val, ext_iff_val, val_mul,
    Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, framePairDen, frameDen]
  ring

/-! ### Points of the cover -/

private theorem appTop_comp_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (r : Γ(Z, ⊤)) :
    (f ≫ g).appTop.hom r = f.appTop.hom (g.appTop.hom r) :=
  ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop f g) r

private theorem appTop_square {W X Y Z : Scheme.{0}} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}
    (h : f ≫ g = f' ≫ g') (r : Γ(Z, ⊤)) :
    f.appTop.hom (g.appTop.hom r) = f'.appTop.hom (g'.appTop.hom r) := by
  rw [← appTop_comp_apply, h, appTop_comp_apply]

variable {V V' : Scheme.{0}} {a b c : Fin (κ + 1)}

/-- The column `(x i / x a)_i` pulled back along a morphism to `D₊(F * x a)`. -/
def pointCol (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) : Fin (κ + 1) → Γ(V, ⊤) :=
  fun i => ψ.appTop.hom (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl (normalizedCoord hF a i))

theorem pointCol_self (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) :
    pointCol hF ψ a = 1 := by
  rw [pointCol, normalizedCoord_self, map_one, map_one]

theorem pointCol_comp (hF : F ∈ 𝒜 ℓ) (χ : V' ⟶ V) (ψ : V ⟶ (frameOpen F a).toScheme) :
    pointCol hF (χ ≫ ψ) = χ.appTop.hom ∘ pointCol hF ψ := by
  funext i
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop χ ψ) _

/-- Two morphisms to members of the cover which agree over `D₊(F)`. -/
abbrev Overlap (ψ : V ⟶ (frameOpen F a).toScheme) (ψ' : V ⟶ (frameOpen F b).toScheme) : Prop :=
  ψ ≫ (projSpace κ).homOfLE (frameOpen_le F a) = ψ' ≫ (projSpace κ).homOfLE (frameOpen_le F b)

/-- The morphism to the intersection of two members of the cover. -/
def Overlap.lift {ψ : V ⟶ (frameOpen F a).toScheme} {ψ' : V ⟶ (frameOpen F b).toScheme}
    (h : Overlap ψ ψ') : V ⟶ (frameOpen F a ⊓ frameOpen F b).toScheme :=
  (framePair_isPullback F a b).lift ψ ψ' h

/-- The unit `x b / x a` on the intersection of two members of the cover. -/
def pairUnit (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    Γ((frameOpen F a ⊓ frameOpen F b).toScheme, ⊤)ˣ :=
  Units.map (fractionHom (framePair_eq F a b).ge).toMonoidHom (frameG hF a b)

/-- The transition unit `x b / x a` pulled back to an overlap. -/
def Overlap.unit (hF : F ∈ 𝒜 ℓ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') : Γ(V, ⊤)ˣ :=
  Units.map h.lift.appTop.hom.toMonoidHom (pairUnit hF a b)

theorem pointCol_pair (hF : F ∈ 𝒜 ℓ) (χ : V ⟶ (frameOpen F a ⊓ frameOpen F b).toScheme) :
    pointCol hF (χ ≫ (projSpace κ).homOfLE inf_le_left) =
      χ.appTop.hom (pairUnit hF a b) • pointCol hF (χ ≫ (projSpace κ).homOfLE inf_le_right) := by
  funext i
  rw [Pi.smul_apply, pointCol_comp, pointCol_comp, smul_eq_mul]
  refine Eq.trans ?_ (map_mul χ.appTop.hom _ _)
  refine congrArg χ.appTop.hom ?_
  refine (homOfLE_fractionHom _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (homOfLE_fractionHom _ _ _).symm)
  rw [← fractionHom_awayMap (frameVar_mem b) rfl (framePair_eq F a b).ge,
    normalizedCoord_change, map_mul, fractionHom_awayMap]
  rfl

/-- The columns of two members of the cover differ by the transition unit. -/
theorem pointCol_change (hF : F ∈ 𝒜 ℓ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    pointCol hF ψ = (h.unit hF : Γ(V, ⊤)) • pointCol hF ψ' := by
  have h₁ : h.lift ≫ (projSpace κ).homOfLE inf_le_left = ψ :=
    (framePair_isPullback F a b).lift_fst _ _ h
  have h₂ : h.lift ≫ (projSpace κ).homOfLE inf_le_right = ψ' :=
    (framePair_isPullback F a b).lift_snd _ _ h
  have h₃ := pointCol_pair hF h.lift
  rwa [h₁, h₂] at h₃

/-- The transition unit is the entry at `b` of the column normalized at `a`. -/
theorem Overlap.unit_eq (hF : F ∈ 𝒜 ℓ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    (h.unit hF : Γ(V, ⊤)) = pointCol hF ψ b := by
  rw [pointCol_change hF h, Pi.smul_apply, pointCol_self, smul_eq_mul, mul_one]

theorem Overlap.comp (χ : V' ⟶ V) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') : Overlap (χ ≫ ψ) (χ ≫ ψ') := by
  rw [Overlap, Category.assoc, Category.assoc, h]

theorem Overlap.unit_comp (hF : F ∈ 𝒜 ℓ) (χ : V' ⟶ V) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    (h.comp χ).unit hF = Units.map χ.appTop.hom.toMonoidHom (h.unit hF) := by
  ext1
  rw [Overlap.unit_eq, pointCol_comp]
  exact congrArg χ.appTop.hom (h.unit_eq hF).symm

/-- The transition unit on an open subscheme is the restriction of the section `x b / x a`. -/
theorem Overlap.unit_homOfLE (hF : F ∈ 𝒜 ℓ) {W : (projSpace κ).Opens} (ha : W ≤ frameOpen F a)
    (hb : W ≤ frameOpen F b)
    (h : Overlap ((projSpace κ).homOfLE ha) ((projSpace κ).homOfLE hb)) :
    h.unit hF = frameTop W (frameGOn hF ha hb) := by
  have e : h.lift = (projSpace κ).homOfLE (le_inf ha hb) := by
    apply (framePair_isPullback F a b).hom_ext
    · exact ((framePair_isPullback F a b).lift_fst _ _ h).trans
        (Scheme.homOfLE_homOfLE _ _ _).symm
    · exact ((framePair_isPullback F a b).lift_snd _ _ h).trans
        (Scheme.homOfLE_homOfLE _ _ _).symm
  rw [Overlap.unit, e, ← secRes_frameGOn hF (le_inf ha hb) inf_le_left inf_le_right,
    frameTop_secRes]
  rfl

/-! ### The tautological line and its twists -/

/-- The line spanned by the homogeneous coordinates, i.e. the sections of `𝒪(-1)`. -/
def tautLine (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) :
    Submodule Γ(V, ⊤) (Fin (κ + 1) → Γ(V, ⊤)) :=
  Submodule.span _ {pointCol hF ψ}

/-- On an overlap the two tautological lines are the same submodule. -/
theorem tautLine_eq (hF : F ∈ 𝒜 ℓ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') : tautLine hF ψ' = tautLine hF ψ :=
  (span_eq_of_eq_smul (pointCol_change hF h)).symm

/-- The frame of a tautological line given by the column of a member of the cover. -/
def tautFrame (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme)
    {L : Submodule Γ(V, ⊤) (Fin (κ + 1) → Γ(V, ⊤))} (hL : tautLine hF ψ = L) :
    RankOneFrame Γ(V, ⊤) L :=
  lineFrame (pointCol hF ψ) a (pointCol_self hF ψ) hL

/-- `𝒪(c)`, as a tensor power of the tautological line or of its dual. -/
abbrev TwistModule (hF : F ∈ 𝒜 ℓ) (c : ℤ) (ψ : V ⟶ (frameOpen F a).toScheme) : Type :=
  Twist Γ(V, ⊤) (tautLine hF ψ) c

/-- The standard frame `x a ^ c` of `𝒪(c)`. -/
def twistFrame (hF : F ∈ 𝒜 ℓ) (c : ℤ) (ψ : V ⟶ (frameOpen F a).toScheme) :
    RankOneFrame Γ(V, ⊤) (TwistModule hF c ψ) :=
  (tautFrame hF ψ rfl).twist c

/-- The standard frame `x b ^ c`, in the twist of the line written with the column at `a`. -/
def twistFrame' (hF : F ∈ 𝒜 ℓ) (c : ℤ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    RankOneFrame Γ(V, ⊤) (TwistModule hF c ψ) :=
  (tautFrame hF ψ' (tautLine_eq hF h)).twist c

/-- `x b ^ c = (x b / x a) ^ c • x a ^ c`. -/
theorem twistFrame_change (hF : F ∈ 𝒜 ℓ) (c : ℤ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    (twistFrame' hF c h).gen =
      ((h.unit hF ^ c : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) • (twistFrame hF c ψ).gen :=
  RankOneFrame.twist_gen_change (lineFrame_change (pointCol_change hF h) _ _ _ _) c

/-- Coefficients change by the same power in the opposite direction. -/
theorem twistFrame_coef_change (hF : F ∈ 𝒜 ℓ) (c : ℤ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') (s : TwistModule hF c ψ) :
    (twistFrame hF c ψ).coef s =
      ((h.unit hF ^ c : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) * (twistFrame' hF c h).coef s :=
  RankOneFrame.twist_coef_change (lineFrame_change (pointCol_change hF h) _ _ _ _) c s

/-- Restriction of the tautological line is entrywise pullback of functions. -/
theorem tautFrame_res (hF : F ∈ 𝒜 ℓ) (χ : V' ⟶ V) (ψ : V ⟶ (frameOpen F a).toScheme)
    (m : tautLine hF ψ) :
    (RankOneFrame.res χ.appTop.hom (tautFrame hF ψ rfl) (tautFrame hF (χ ≫ ψ) rfl) m :
      Fin (κ + 1) → Γ(V', ⊤)) = χ.appTop.hom ∘ (m : Fin (κ + 1) → Γ(V, ⊤)) := by
  conv_rhs => rw [← (tautFrame hF ψ rfl).coef_smul_gen m]
  funext i
  refine (congrArg (_ * ·) (congrFun (pointCol_comp hF χ ψ) i)).trans ?_
  exact (map_mul χ.appTop.hom _ _).symm

/-! ### Sections over a scheme over `D₊(F)` -/

section Sections

variable (T T' T'' : Over (frameBase F).toScheme)

/-- The part of `T` above a member of the cover. -/
abbrev piece (a : Fin (κ + 1)) : Scheme.{0} :=
  pullback T.hom ((projSpace κ).homOfLE (frameOpen_le F a))

/-- The projection from a part of `T` to the member of the cover. -/
abbrev pieceHom (a : Fin (κ + 1)) : piece T a ⟶ (frameOpen F a).toScheme := pullback.snd _ _

/-- The intersection of two parts of `T`. -/
abbrev pieceInter (a b : Fin (κ + 1)) : Scheme.{0} :=
  pullback (pullback.fst T.hom ((projSpace κ).homOfLE (frameOpen_le F a)))
    (pullback.fst T.hom ((projSpace κ).homOfLE (frameOpen_le F b)))

/-- The inclusion of the intersection in the first part. -/
abbrev interFst (a b : Fin (κ + 1)) : pieceInter T a b ⟶ piece T a := pullback.fst _ _

/-- The inclusion of the intersection in the second part. -/
abbrev interSnd (a b : Fin (κ + 1)) : pieceInter T a b ⟶ piece T b := pullback.snd _ _

theorem inter_overlap (a b : Fin (κ + 1)) :
    Overlap (interFst T a b ≫ pieceHom T a) (interSnd T a b ≫ pieceHom T b) := by
  rw [Overlap, Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
    pullback.condition_assoc]

/-- The transition unit `x b / x a` on the intersection of two parts of `T`. -/
def interUnit (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) : Γ(pieceInter T a b, ⊤)ˣ :=
  (inter_overlap T a b).unit hF

/-- A section of `𝒪(c)` over `T`: a family of sections over the parts of `T` which agree after
restriction to the intersections. -/
@[ext]
structure TwistSections (hF : F ∈ 𝒜 ℓ) (c : ℤ) where
  /-- The section over a part of `T`. -/
  sec : ∀ a, TwistModule hF c (pieceHom T a)
  compat : ∀ a b,
    RankOneFrame.res (interFst T a b).appTop.hom (twistFrame hF c (pieceHom T a))
        (twistFrame hF c (interFst T a b ≫ pieceHom T a)) (sec a) =
      RankOneFrame.res (interSnd T a b).appTop.hom (twistFrame hF c (pieceHom T b))
        (twistFrame' hF c (inter_overlap T a b)) (sec b)

/-- Families of functions satisfying the transition rule of `𝒪(c)`. -/
@[ext]
structure TwistCoords (hF : F ∈ 𝒜 ℓ) (c : ℤ) where
  /-- The coefficient over a part of `T`. -/
  coord : ∀ a, Γ(piece T a, ⊤)
  compat : ∀ a b, (interFst T a b).appTop.hom (coord a) =
    ((interUnit T hF a b ^ c : Γ(pieceInter T a b, ⊤)ˣ) : Γ(pieceInter T a b, ⊤)) *
      (interSnd T a b).appTop.hom (coord b)

variable {T T' T''}

/-- The transition rule holds for every pair of morphisms to two parts which agree in `T`. -/
theorem TwistCoords.compat_on {hF : F ∈ 𝒜 ℓ} {c : ℤ} (z : TwistCoords T hF c)
    {m : V ⟶ piece T a} {n : V ⟶ piece T b}
    (h : m ≫ pullback.fst _ _ = n ≫ pullback.fst _ _)
    (h' : Overlap (m ≫ pieceHom T a) (n ≫ pieceHom T b)) :
    m.appTop.hom (z.coord a) =
      ((h'.unit hF ^ c : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) * n.appTop.hom (z.coord b) := by
  let q : V ⟶ pieceInter T a b := pullback.lift m n h
  have h₁ : q ≫ interFst T a b = m := pullback.lift_fst _ _ _
  have h₂ : q ≫ interSnd T a b = n := pullback.lift_snd _ _ _
  have hu : Units.map q.appTop.hom.toMonoidHom (interUnit T hF a b) = h'.unit hF := by
    refine (Overlap.unit_comp hF q _).symm.trans (Units.ext ?_)
    rw [Overlap.unit_eq, Overlap.unit_eq, ← Category.assoc, h₁]
  have h₃ := congrArg q.appTop.hom (z.compat a b)
  rw [map_mul, ← appTop_comp_apply, ← appTop_comp_apply, h₁, h₂] at h₃
  rw [h₃, ← hu, ← map_zpow]
  rfl

/-- Agreement on an intersection is the transition rule for the coefficients. -/
theorem res_eq_iff (hF : F ∈ 𝒜 ℓ) (c : ℤ) (a b : Fin (κ + 1))
    (s : TwistModule hF c (pieceHom T a)) (s' : TwistModule hF c (pieceHom T b)) :
    RankOneFrame.res (interFst T a b).appTop.hom (twistFrame hF c (pieceHom T a))
        (twistFrame hF c (interFst T a b ≫ pieceHom T a)) s =
      RankOneFrame.res (interSnd T a b).appTop.hom (twistFrame hF c (pieceHom T b))
        (twistFrame' hF c (inter_overlap T a b)) s' ↔
    (interFst T a b).appTop.hom ((twistFrame hF c (pieceHom T a)).coef s) =
      ((interUnit T hF a b ^ c : Γ(pieceInter T a b, ⊤)ˣ) : Γ(pieceInter T a b, ⊤)) *
        (interSnd T a b).appTop.hom ((twistFrame hF c (pieceHom T b)).coef s') :=
  RankOneFrame.res_eq_res_iff _ _ _ _
    (twistFrame_coef_change hF c (inter_overlap T a b)) s s'

/-- In the standard frames, sections of `𝒪(c)` are families of functions with
`z a = (x b / x a) ^ c * z b`. -/
def twistSectionsEquiv (hF : F ∈ 𝒜 ℓ) (c : ℤ) : TwistSections T hF c ≃ TwistCoords T hF c where
  toFun s := ⟨fun a => (twistFrame hF c (pieceHom T a)).coef (s.sec a),
    fun a b => (res_eq_iff hF c a b _ _).mp (s.compat a b)⟩
  invFun z := ⟨fun a => z.coord a • (twistFrame hF c (pieceHom T a)).gen,
    fun a b => (res_eq_iff hF c a b _ _).mpr <| by
      rw [RankOneFrame.coef_smul, RankOneFrame.coef_smul]
      exact z.compat a b⟩
  left_inv s := TwistSections.ext <| funext fun _ => RankOneFrame.coef_smul_gen _ _
  right_inv z := TwistCoords.ext <| funext fun _ => RankOneFrame.coef_smul _ _

/-! ### Pullback of sections -/

/-- The morphism between the parts above a member of the cover. -/
def pieceMap (h : T' ⟶ T) (a : Fin (κ + 1)) : piece T' a ⟶ piece T a :=
  pullback.lift (pullback.fst _ _ ≫ h.left) (pieceHom T' a)
    (by rw [Category.assoc, Over.w, pullback.condition])

@[reassoc (attr := simp)]
theorem pieceMap_fst (h : T' ⟶ T) (a : Fin (κ + 1)) :
    pieceMap h a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h.left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pieceMap_pieceHom (h : T' ⟶ T) (a : Fin (κ + 1)) :
    pieceMap h a ≫ pieceHom T a = pieceHom T' a := pullback.lift_snd _ _ _

theorem pieceMap_id (a : Fin (κ + 1)) : pieceMap (𝟙 T) a = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

theorem pieceMap_comp (h' : T'' ⟶ T') (h : T' ⟶ T) (a : Fin (κ + 1)) :
    pieceMap (h' ≫ h) a = pieceMap h' a ≫ pieceMap h a := by
  apply pullback.hom_ext <;> simp

/-- The morphism between intersections of parts. -/
def interMap (h : T' ⟶ T) (a b : Fin (κ + 1)) : pieceInter T' a b ⟶ pieceInter T a b :=
  pullback.lift (interFst T' a b ≫ pieceMap h a) (interSnd T' a b ≫ pieceMap h b)
    (by rw [Category.assoc, Category.assoc, pieceMap_fst, pieceMap_fst, pullback.condition_assoc])

@[reassoc]
theorem interMap_fst (h : T' ⟶ T) (a b : Fin (κ + 1)) :
    interMap h a b ≫ interFst T a b = interFst T' a b ≫ pieceMap h a := pullback.lift_fst _ _ _

@[reassoc]
theorem interMap_snd (h : T' ⟶ T) (a b : Fin (κ + 1)) :
    interMap h a b ≫ interSnd T a b = interSnd T' a b ≫ pieceMap h b := pullback.lift_snd _ _ _

theorem interUnit_map (hF : F ∈ 𝒜 ℓ) (h : T' ⟶ T) (a b : Fin (κ + 1)) :
    Units.map (interMap h a b).appTop.hom.toMonoidHom (interUnit T hF a b) =
      interUnit T' hF a b := by
  refine (Overlap.unit_comp hF _ _).symm.trans (Units.ext ?_)
  rw [Overlap.unit_eq, interUnit, Overlap.unit_eq, interMap_fst_assoc, pieceMap_pieceHom]

/-- Pullback of coefficients. -/
def TwistCoords.map {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h : T' ⟶ T) (z : TwistCoords T hF c) :
    TwistCoords T' hF c where
  coord a := (pieceMap h a).appTop.hom (z.coord a)
  compat a b := by
    rw [← appTop_square (interMap_fst h a b), z.compat, map_mul,
      appTop_square (interMap_snd h a b), ← interUnit_map hF h, ← map_zpow]
    rfl

/-- Pullback of sections of `𝒪(c)`. -/
def TwistSections.map {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h : T' ⟶ T) (s : TwistSections T hF c) :
    TwistSections T' hF c :=
  (twistSectionsEquiv hF c).symm ((twistSectionsEquiv hF c s).map h)

theorem twistSectionsEquiv_map {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h : T' ⟶ T) (s : TwistSections T hF c) :
    twistSectionsEquiv hF c (s.map h) = (twistSectionsEquiv hF c s).map h :=
  Equiv.apply_symm_apply _ _

/-- Pullback of a section is restriction on each part. -/
theorem TwistSections.map_sec {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h : T' ⟶ T) (s : TwistSections T hF c)
    (a : Fin (κ + 1)) :
    (s.map h).sec a = RankOneFrame.res (pieceMap h a).appTop.hom (twistFrame hF c (pieceHom T a))
      (twistFrame hF c (pieceHom T' a)) (s.sec a) := rfl

theorem TwistCoords.map_id {hF : F ∈ 𝒜 ℓ} {c : ℤ} (z : TwistCoords T hF c) : z.map (𝟙 T) = z := by
  ext a
  simp [TwistCoords.map, pieceMap_id]

theorem TwistCoords.map_comp {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h' : T'' ⟶ T') (h : T' ⟶ T)
    (z : TwistCoords T hF c) : z.map (h' ≫ h) = (z.map h).map h' := by
  ext a
  change (pieceMap (h' ≫ h) a).appTop.hom _ = _
  rw [pieceMap_comp, appTop_comp_apply]
  rfl

theorem TwistSections.map_id {hF : F ∈ 𝒜 ℓ} {c : ℤ} (s : TwistSections T hF c) :
    s.map (𝟙 T) = s := by
  rw [TwistSections.map, TwistCoords.map_id, Equiv.symm_apply_apply]

theorem TwistSections.map_comp {hF : F ∈ 𝒜 ℓ} {c : ℤ} (h' : T'' ⟶ T') (h : T' ⟶ T)
    (s : TwistSections T hF c) : s.map (h' ≫ h) = (s.map h).map h' := by
  rw [TwistSections.map, TwistCoords.map_comp, ← twistSectionsEquiv_map, ← TwistSections.map]

end Sections

/-! ### The equation as a section of `𝒪(ℓ)` -/

/-- Constants as fractions of degree zero. -/
def constAway (t : MvPolynomial (Fin (κ + 1)) ℂ) : ℂ →+* Away 𝒜 t :=
  (fromZeroRingHom 𝒜 (Submonoid.powers t)).comp (algebraMap ℂ (𝒜 0))

theorem constAway_val (t : MvPolynomial (Fin (κ + 1)) ℂ) (r : ℂ) :
    (constAway t r).val = algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
      (Localization.Away t) (MvPolynomial.C r) := rfl

/-- A homogeneous polynomial `G` of degree `n` evaluated at the column `(x i / x a)_i` is
`F ^ n * G / (F * x a) ^ n`. -/
theorem eval_normalizedCoord (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) {n : ℕ}
    {G : MvPolynomial (Fin (κ + 1)) ℂ} (hG : G ∈ 𝒜 n) :
    (MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) G).val =
      Localization.mk (F ^ n * G)
        (⟨frameDen F a ^ n, n, rfl⟩ : Submonoid.powers (frameDen F a)) := by
  let ι : Away 𝒜 (frameDen F a) →+* Localization.Away (frameDen F a) := algebraMap _ _
  let α : MvPolynomial (Fin (κ + 1)) ℂ →+* Localization.Away (frameDen F a) := algebraMap _ _
  let s : Localization.Away (frameDen F a) :=
    Localization.mk F (⟨frameDen F a, 1, pow_one _⟩ : Submonoid.powers (frameDen F a))
  have hcol : ⇑ι ∘ normalizedCoord hF a = s • (⇑α ∘ x) := by
    funext i
    change (normalizedCoord hF a i).val = s * algebraMap _ _ (x i)
    rw [normalizedCoord, Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1
    ext1
    simp
  have hs : s ^ n * α G = Localization.mk (F ^ n * G)
      (⟨frameDen F a ^ n, n, rfl⟩ : Submonoid.powers (frameDen F a)) := by
    change _ * algebraMap _ _ G = _
    rw [Localization.mk_pow, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1
    ext1
    simp
  have hα : MvPolynomial.eval₂ (α.comp MvPolynomial.C) (⇑α ∘ x) G = α G :=
    (MvPolynomial.hom_eval₂ G MvPolynomial.C α x).symm.trans
      (congrArg α (MvPolynomial.eval₂_eta G))
  change ι _ = _
  rw [MvPolynomial.hom_eval₂, ← hs, ← hα]
  change MvPolynomial.eval₂ (α.comp MvPolynomial.C) (⇑ι ∘ normalizedCoord hF a) G = _
  rw [hcol, ← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
  exact (MvPolynomial.IsHomogeneous.map hG _).eval_smul s _

/-- `F` evaluated at the column `(x i / x a)_i` is the unit `F / x a ^ ℓ`. -/
theorem eval_normalizedCoord_self (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) F = frameF hF a := by
  rw [ext_iff_val, eval_normalizedCoord hF a hF, frameF_val, Away.val_mk]
  congr 1

/-- The unit `F / x a ^ ℓ` on a member of the cover. -/
def equationUnit (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : Γ((frameOpen F a).toScheme, ⊤)ˣ :=
  Units.map (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl).toMonoidHom (frameF hF a)

theorem equationUnit_eq (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    equationUnit hF a = frameTop (frameOpen F a) (frameFOn hF le_rfl) := rfl

/-- Constants as functions on a scheme over a member of the cover. -/
def constHom (ψ : V ⟶ (frameOpen F a).toScheme) : ℂ →+* Γ(V, ⊤) :=
  (ψ.appTop.hom.comp (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl)).comp
    (constAway (frameDen F a))

/-- On the tautological line, `F` is the `ℓ`-th power of the coordinate times `F / x a ^ ℓ`. -/
theorem eval_tautLine (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) (m : tautLine hF ψ) :
    MvPolynomial.eval₂ (constHom ψ) (m : Fin (κ + 1) → Γ(V, ⊤)) F =
      (tautFrame hF ψ rfl).coef m ^ ℓ * ψ.appTop.hom (equationUnit hF a) := by
  have h : MvPolynomial.eval₂ (constHom ψ) (pointCol hF ψ) F =
      ψ.appTop.hom (equationUnit hF a) := by
    refine (MvPolynomial.hom_eval₂ F (constAway (frameDen F a)) (ψ.appTop.hom.comp
      (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl)) _).symm.trans ?_
    rw [eval_normalizedCoord_self]
    rfl
  conv_lhs => rw [← (tautFrame hF ψ rfl).coef_smul_gen m]
  rw [← h, ← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
  exact (MvPolynomial.IsHomogeneous.map hF _).eval_smul _ _

theorem equationUnit_pair (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    ((projSpace κ).homOfLE inf_le_left).appTop.hom (equationUnit hF a) =
      (pairUnit hF a b : Γ((frameOpen F a ⊓ frameOpen F b).toScheme, ⊤)) ^ ℓ *
        ((projSpace κ).homOfLE inf_le_right).appTop.hom (equationUnit hF b) := by
  have h := congrArg Units.val (frameF_change hF a b)
  rw [Units.val_mul, Units.val_pow_eq_pow_val, awayRes_val, awayRes_val] at h
  refine (homOfLE_fractionHom _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (homOfLE_fractionHom _ _ _).symm)
  rw [← fractionHom_awayMap (frameVar_mem b) rfl (framePair_eq F a b).ge, h, map_mul, map_pow,
    fractionHom_awayMap]
  rfl

/-- `F / x a ^ ℓ = (x b / x a) ^ ℓ * (F / x b ^ ℓ)` on an overlap. -/
theorem equationUnit_change (hF : F ∈ 𝒜 ℓ) {ψ : V ⟶ (frameOpen F a).toScheme}
    {ψ' : V ⟶ (frameOpen F b).toScheme} (h : Overlap ψ ψ') :
    ψ.appTop.hom (equationUnit hF a) =
      (h.unit hF : Γ(V, ⊤)) ^ ℓ * ψ'.appTop.hom (equationUnit hF b) := by
  have h₁ : h.lift ≫ (projSpace κ).homOfLE inf_le_left = ψ :=
    (framePair_isPullback F a b).lift_fst _ _ h
  have h₂ : h.lift ≫ (projSpace κ).homOfLE inf_le_right = ψ' :=
    (framePair_isPullback F a b).lift_snd _ _ h
  have h₃ := congrArg h.lift.appTop.hom (equationUnit_pair hF a b)
  rwa [map_mul, map_pow, ← appTop_comp_apply, ← appTop_comp_apply, h₁, h₂] at h₃

/-- The section of `𝒪(ℓ)` defined by `F`, whose coefficient in the frame `x a ^ ℓ` is
`F / x a ^ ℓ`. -/
def equationSection (hF : F ∈ 𝒜 ℓ) (T : Over (frameBase F).toScheme) : TwistSections T hF ℓ :=
  (twistSectionsEquiv hF ℓ).symm
    { coord := fun a => (pieceHom T a).appTop.hom (equationUnit hF a)
      compat := fun a b => by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, ← appTop_comp_apply, ← appTop_comp_apply]
        exact equationUnit_change hF (inter_overlap T a b) }

theorem equationSection_coef (hF : F ∈ 𝒜 ℓ) (T : Over (frameBase F).toScheme)
    (a : Fin (κ + 1)) : (twistFrame hF ℓ (pieceHom T a)).coef ((equationSection hF T).sec a) =
      (pieceHom T a).appTop.hom (equationUnit hF a) :=
  RankOneFrame.coef_smul _ _

end LaurentCancellation
