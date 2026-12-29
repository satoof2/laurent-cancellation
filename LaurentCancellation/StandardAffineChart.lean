module

public import LaurentCancellation.TwistFrames
import Mathlib.Tactic.Ring

/-!
# Dehomogenization of the standard affine charts of projective space

For each index `a : Fin (κ + 1)`, the standard open subset `D₊(1 * x a)` of `ℙ^κ_ℂ` is isomorphic
to `Spec ℂ[{i // i ≠ a}]`, with coordinates `x i / x a` and constants `constAway`. For any
homogeneous polynomial `F` of degree `ℓ`, the preimage of `D₊(F)` in `D₊(1 * x a)` is the basic
open subset of the dehomogenization `f_a = F / x a ^ ℓ`.

Specializing to `κ = 1` gives the two standard affine charts of `ℙ¹_ℂ`, isomorphic to
`Spec ℂ[PUnit]`, whose overlap is the nonvanishing locus of each coordinate and satisfies
`z * y = 1`.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `1` is homogeneous of degree `0` in `ℂ[x₀,…,x_κ]`. -/
theorem one_mem_homogeneousSubmodule (κ : ℕ) :
    (1 : MvPolynomial (Fin (κ + 1)) ℂ) ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ 0 :=
  MvPolynomial.isHomogeneous_one _ _

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)

/-! ### Dehomogenization of polynomials and homogeneous localizations -/

/-- Dehomogenization at `x a = 1`, sending `x i` to `X ⟨i, _⟩` for `i ≠ a` and `x a` to `1`. -/
def dehomogPoly (a : Fin (κ + 1)) :
    MvPolynomial (Fin (κ + 1)) ℂ →+* MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => if h : i = a then 1 else MvPolynomial.X ⟨i, h⟩

@[simp] theorem dehomogPoly_C (a : Fin (κ + 1)) (r : ℂ) :
    dehomogPoly a (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem dehomogPoly_X (a i : Fin (κ + 1)) :
    dehomogPoly a (x i) = if h : i = a then 1 else MvPolynomial.X ⟨i, h⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ i

@[simp] theorem dehomogPoly_X_self (a : Fin (κ + 1)) : dehomogPoly a (x a) = 1 := by
  simp [dehomogPoly_X]

@[simp] theorem dehomogPoly_X_ne (a : Fin (κ + 1)) (i : {i : Fin (κ + 1) // i ≠ a}) :
    dehomogPoly a (x i.1) = MvPolynomial.X i := by
  simp [dehomogPoly_X, i.2]

@[simp] theorem dehomogPoly_frameDen_one (a : Fin (κ + 1)) :
    dehomogPoly a (frameDen 1 a) = 1 := by
  rw [frameDen, map_mul, map_one, dehomogPoly_X_self, one_mul]

/-- Extension of `dehomogPoly a` to `Localization.Away (1 * x a)`. -/
def dehomogLoc (a : Fin (κ + 1)) :
    Localization.Away (frameDen 1 a) →+* MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ :=
  IsLocalization.Away.lift (frameDen 1 a)
    (show IsUnit (dehomogPoly a (frameDen 1 a)) by rw [dehomogPoly_frameDen_one]; exact isUnit_one)

private theorem dehomogLoc_mk (a : Fin (κ + 1)) (g : MvPolynomial (Fin (κ + 1)) ℂ)
    (s : Submonoid.powers (frameDen 1 a)) :
    dehomogLoc a (Localization.mk g s) = dehomogPoly a g := by
  obtain ⟨n, hn⟩ := s.2
  have hs : dehomogLoc a (algebraMap _ (Localization.Away (frameDen 1 a)) (s : MvPolynomial (Fin (κ + 1)) ℂ)) = 1 := by
    rw [dehomogLoc, IsLocalization.Away.lift_eq, ← hn, map_pow, dehomogPoly_frameDen_one, one_pow]
  have hmul : Localization.mk g s *
      algebraMap _ (Localization.Away (frameDen 1 a)) (s : MvPolynomial (Fin (κ + 1)) ℂ) =
      algebraMap _ (Localization.Away (frameDen 1 a)) g := by
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_spec]

  have h := congrArg (dehomogLoc a) hmul
  rw [map_mul, hs, mul_one, dehomogLoc, IsLocalization.Away.lift_eq] at h
  exact h

/-- Forward dehomogenization map from `(ℂ[x₀,…,x_κ]_{1·x_a})₀` to `ℂ[{i // i ≠ a}]`. -/
def dehomogHom (a : Fin (κ + 1)) :
    Away 𝒜 (frameDen 1 a) →+* MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ :=
  (dehomogLoc a).comp (algebraMap (Away 𝒜 (frameDen 1 a)) (Localization.Away (frameDen 1 a)))

theorem dehomogHom_mk (a : Fin (κ + 1)) (r : ℕ) (g : MvPolynomial (Fin (κ + 1)) ℂ)
    (hg : g ∈ 𝒜 (r • (0 + 1))) :
    dehomogHom a (Away.mk 𝒜 (frameDen_mem (one_mem_homogeneousSubmodule κ) a) r g hg) =
      dehomogPoly a g :=
  dehomogLoc_mk a g ⟨frameDen 1 a ^ r, r, rfl⟩

@[simp] theorem dehomogHom_constAway (a : Fin (κ + 1)) (r : ℂ) :
    dehomogHom a (constAway (frameDen 1 a) r) = MvPolynomial.C r := by
  change dehomogLoc a (constAway (frameDen 1 a) r).val = _
  rw [constAway_val, dehomogLoc, IsLocalization.Away.lift_eq, dehomogPoly_C]

theorem dehomogHom_normalizedCoord (a i : Fin (κ + 1)) :
    dehomogHom a (normalizedCoord (one_mem_homogeneousSubmodule κ) a i) =
      if h : i = a then 1 else MvPolynomial.X ⟨i, h⟩ := by
  change dehomogLoc a (normalizedCoord (one_mem_homogeneousSubmodule κ) a i).val = _
  rw [normalizedCoord, Away.val_mk, dehomogLoc_mk, map_mul, map_one, one_mul, dehomogPoly_X]

@[simp] theorem dehomogHom_normalizedCoord_ne (a : Fin (κ + 1))
    (i : {i : Fin (κ + 1) // i ≠ a}) :
    dehomogHom a (normalizedCoord (one_mem_homogeneousSubmodule κ) a i.1) = MvPolynomial.X i := by
  simp [dehomogHom_normalizedCoord, i.2]

/-- Inverse homogenization map from `ℂ[{i // i ≠ a}]` to `(ℂ[x₀,…,x_κ]_{1·x_a})₀`. -/
def homogHom (a : Fin (κ + 1)) :
    MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ →+* Away 𝒜 (frameDen 1 a) :=
  MvPolynomial.eval₂Hom (constAway (frameDen 1 a))
    fun i => normalizedCoord (one_mem_homogeneousSubmodule κ) a i.1

@[simp] theorem homogHom_C (a : Fin (κ + 1)) (r : ℂ) :
    homogHom a (MvPolynomial.C r) = constAway (frameDen 1 a) r :=
  MvPolynomial.eval₂Hom_C _ _ r

@[simp] theorem homogHom_X (a : Fin (κ + 1)) (i : {i : Fin (κ + 1) // i ≠ a}) :
    homogHom a (MvPolynomial.X i) = normalizedCoord (one_mem_homogeneousSubmodule κ) a i.1 :=
  MvPolynomial.eval₂Hom_X' _ _ i

theorem homogHom_dehomogPoly (a : Fin (κ + 1)) (g : MvPolynomial (Fin (κ + 1)) ℂ) :
    homogHom a (dehomogPoly a g) =
      MvPolynomial.eval₂ (constAway (frameDen 1 a))
        (normalizedCoord (one_mem_homogeneousSubmodule κ) a) g := by
  change ((homogHom a).comp (dehomogPoly a)) g =
    MvPolynomial.eval₂Hom (constAway (frameDen 1 a))
      (normalizedCoord (one_mem_homogeneousSubmodule κ) a) g
  refine RingHom.congr_fun ?_ g
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    simp only [RingHom.comp_apply, dehomogPoly_X, MvPolynomial.eval₂Hom_X']
    split_ifs with h
    · subst h
      rw [map_one, normalizedCoord_self]
    · exact homogHom_X a ⟨i, h⟩

/-- The standard affine chart ring `(ℂ[x₀,…,x_κ]_{1·x_a})₀` is isomorphic to
`ℂ[{i // i ≠ a}]`. -/
def standardChartRingEquiv (a : Fin (κ + 1)) :
    Away 𝒜 (frameDen 1 a) ≃+* MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ where
  toFun := dehomogHom a
  invFun := homogHom a
  left_inv u := by
    obtain ⟨r, g, hg, rfl⟩ :=
      Away.mk_surjective 𝒜 (frameDen_mem (one_mem_homogeneousSubmodule κ) a) u
    have hg' : g ∈ 𝒜 r := by simpa using hg
    rw [dehomogHom_mk, homogHom_dehomogPoly, ext_iff_val,
      eval_normalizedCoord (one_mem_homogeneousSubmodule κ) a hg', Away.val_mk, one_pow, one_mul]
  right_inv p := by
    change ((dehomogHom a).comp (homogHom a)) p = RingHom.id _ p
    refine RingHom.congr_fun ?_ p
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  map_mul' := map_mul (dehomogHom a)
  map_add' := map_add (dehomogHom a)

@[simp] theorem standardChartRingEquiv_constAway (a : Fin (κ + 1)) (r : ℂ) :
    standardChartRingEquiv a (constAway (frameDen 1 a) r) = MvPolynomial.C r :=
  dehomogHom_constAway a r

@[simp] theorem standardChartRingEquiv_symm_C (a : Fin (κ + 1)) (r : ℂ) :
    (standardChartRingEquiv a).symm (MvPolynomial.C r) = constAway (frameDen 1 a) r :=
  homogHom_C a r

theorem standardChartRingEquiv_normalizedCoord (a i : Fin (κ + 1)) :
    standardChartRingEquiv a (normalizedCoord (one_mem_homogeneousSubmodule κ) a i) =
      if h : i = a then 1 else MvPolynomial.X ⟨i, h⟩ :=
  dehomogHom_normalizedCoord a i

@[simp] theorem standardChartRingEquiv_normalizedCoord_ne (a : Fin (κ + 1))
    (i : {i : Fin (κ + 1) // i ≠ a}) :
    standardChartRingEquiv a (normalizedCoord (one_mem_homogeneousSubmodule κ) a i.1) =
      MvPolynomial.X i :=
  dehomogHom_normalizedCoord_ne a i

@[simp] theorem standardChartRingEquiv_symm_X (a : Fin (κ + 1))
    (i : {i : Fin (κ + 1) // i ≠ a}) :
    (standardChartRingEquiv a).symm (MvPolynomial.X i) =
      normalizedCoord (one_mem_homogeneousSubmodule κ) a i.1 :=
  homogHom_X a i

theorem standardChartRingEquiv_mk (a : Fin (κ + 1)) (r : ℕ) (g : MvPolynomial (Fin (κ + 1)) ℂ)
    (hg : g ∈ 𝒜 (r • (0 + 1))) :
    standardChartRingEquiv a
        (Away.mk 𝒜 (frameDen_mem (one_mem_homogeneousSubmodule κ) a) r g hg) =
      dehomogPoly a g :=
  dehomogHom_mk a r g hg

theorem standardChartRingEquiv_symm_dehomogPoly (a : Fin (κ + 1))
    (g : MvPolynomial (Fin (κ + 1)) ℂ) :
    (standardChartRingEquiv a).symm (dehomogPoly a g) =
      MvPolynomial.eval₂ (constAway (frameDen 1 a))
        (normalizedCoord (one_mem_homogeneousSubmodule κ) a) g :=
  homogHom_dehomogPoly a g

/-! ### The standard affine chart isomorphism on schemes -/

private theorem ΓSpecIso_inv_comp_basicOpenIsoSpec_appTop (a : Fin (κ + 1)) :
    (Scheme.ΓSpecIso (.of (Away 𝒜 (frameDen 1 a)))).inv ≫
        (Proj.basicOpenIsoSpec 𝒜 (frameDen 1 a)
          (frameDen_mem (one_mem_homogeneousSubmodule κ) a) (Nat.succ_pos 0)).hom.appTop =
      CommRingCat.ofHom (fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl) := by
  have hfr : fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl =
      (Proj.awayToSection 𝒜 (frameDen 1 a) ≫ (frameOpen 1 a).topIso.inv).hom := by
    refine congrArg CommRingCat.Hom.hom (congrArg (Proj.awayToSection 𝒜 (frameDen 1 a) ≫ ·) ?_)
    refine (congrArg (· ≫ (frameOpen 1 a).topIso.inv)
      ((projSpace κ).presheaf.map_id _)).trans (Category.id_comp _)
  rw [hfr]
  exact (Iso.inv_comp_eq _).mpr (Proj.basicOpenToSpec_app_top 𝒜 (frameDen 1 a))

/-- The standard affine chart `D₊(1 * x a) ≅ Spec ℂ[{i // i ≠ a}]`. -/
def standardChartIso (a : Fin (κ + 1)) :
    (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme ≅
      Spec (.of (MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ)) :=
  Proj.basicOpenIsoSpec 𝒜 (frameDen 1 a)
      (frameDen_mem (one_mem_homogeneousSubmodule κ) a) (Nat.succ_pos 0) ≪≫
    Scheme.Spec.mapIso (standardChartRingEquiv a).symm.toCommRingCatIso.op

/-- The affine coordinate `x i / x a` as a global section on `D₊(1 * x a)`. -/
def standardChartCoord (a i : Fin (κ + 1)) :
    Γ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme, ⊤) :=
  fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl
    (normalizedCoord (one_mem_homogeneousSubmodule κ) a i)

@[simp] theorem standardChartCoord_self (a : Fin (κ + 1)) :
    standardChartCoord a a = 1 := by
  rw [standardChartCoord, normalizedCoord_self, map_one]

set_option maxHeartbeats 800000 in
/-- Pullback of a polynomial along `standardChartIso a`. -/
theorem standardChartIso_hom_appTop (a : Fin (κ + 1))
    (p : MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ) :
    (standardChartIso a).hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom p) =
      fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl
        ((standardChartRingEquiv a).symm p) := by
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (standardChartRingEquiv a).symm.toCommRingCatIso.hom
  have hcomp : (Scheme.ΓSpecIso _).inv ≫ (standardChartIso a).hom.appTop =
      (standardChartRingEquiv a).symm.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl) := by
    let e := Proj.basicOpenIsoSpec 𝒜 (frameDen 1 a) (frameDen_mem (one_mem_homogeneousSubmodule κ) a) (Nat.succ_pos 0)
    change (Scheme.ΓSpecIso _).inv ≫
        (Spec.map (standardChartRingEquiv a).symm.toCommRingCatIso.hom).appTop ≫ e.hom.appTop = _
    unfold e
    rw [← Category.assoc, ← hnat, Category.assoc, ΓSpecIso_inv_comp_basicOpenIsoSpec_appTop]
    rfl
  rw [← CommRingCat.comp_apply, hcomp, CommRingCat.comp_apply]
  rfl

/-- Constants pull back to `constAway` under `standardChartIso a`. -/
theorem standardChartIso_hom_appTop_C (a : Fin (κ + 1)) (r : ℂ) :
    (standardChartIso a).hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.C r)) =
      fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl (constAway (frameDen 1 a) r) := by
  rw [standardChartIso_hom_appTop, standardChartRingEquiv_symm_C]

/-- Polynomial variables pull back to `standardChartCoord` under `standardChartIso a`. -/
theorem standardChartIso_hom_appTop_X (a : Fin (κ + 1)) (i : {i : Fin (κ + 1) // i ≠ a}) :
    (standardChartIso a).hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X i)) =
      standardChartCoord a i.1 := by
  rw [standardChartIso_hom_appTop, standardChartRingEquiv_symm_X]
  rfl

/-- Inverse pullback on constants. -/
theorem standardChartIso_inv_appTop_constAway (a : Fin (κ + 1)) (r : ℂ) :
    (standardChartIso a).inv.appTop.hom
        (fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl (constAway (frameDen 1 a) r)) =
      (Scheme.ΓSpecIso _).inv.hom (MvPolynomial.C r) := by
  rw [← standardChartIso_hom_appTop_C, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

/-- Inverse pullback on coordinates. -/
theorem standardChartIso_inv_appTop_coord (a : Fin (κ + 1)) (i : {i : Fin (κ + 1) // i ≠ a}) :
    (standardChartIso a).inv.appTop.hom (standardChartCoord a i.1) =
      (Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X i) := by
  rw [← standardChartIso_hom_appTop_X, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

/-! ### Coordinate ratios on overlaps -/

/-- On the overlap `D₊(1 * x a) ⊓ D₊(1 * x b)`, the coordinates differ by the transition unit
`x b / x a`. -/
theorem standardChartCoord_pair (a b i : Fin (κ + 1)) :
    ((projSpace κ).homOfLE (inf_le_left : frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓
        frameOpen 1 b ≤ frameOpen 1 a)).appTop.hom (standardChartCoord a i) =
      (pairUnit (one_mem_homogeneousSubmodule κ) a b :
          Γ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓ frameOpen 1 b).toScheme, ⊤)) *
        ((projSpace κ).homOfLE (inf_le_right : frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓
          frameOpen 1 b ≤ frameOpen 1 b)).appTop.hom (standardChartCoord b i) := by
  have h := congrFun (pointCol_pair (one_mem_homogeneousSubmodule κ) (a := a) (b := b)
    (𝟙 (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓ frameOpen 1 b).toScheme)) i
  simpa [pointCol, standardChartCoord] using h

/-- On the overlap `D₊(1 * x a) ⊓ D₊(1 * x b)`, the `b`-th coordinate of chart `a` is the
transition unit `x b / x a`. -/
theorem standardChartCoord_pair_self (a b : Fin (κ + 1)) :
    ((projSpace κ).homOfLE (inf_le_left : frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓
        frameOpen 1 b ≤ frameOpen 1 a)).appTop.hom (standardChartCoord a b) =
      (pairUnit (one_mem_homogeneousSubmodule κ) a b :
        Γ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓ frameOpen 1 b).toScheme, ⊤)) := by
  rw [standardChartCoord_pair a b b, standardChartCoord_self, map_one, mul_one]

/-- On the overlap `D₊(1 * x a) ⊓ D₊(1 * x b)`, `(x b / x a) * (x a / x b) = 1`. -/
theorem standardChartCoord_pair_mul_symm (a b : Fin (κ + 1)) :
    ((projSpace κ).homOfLE (inf_le_left : frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓
        frameOpen 1 b ≤ frameOpen 1 a)).appTop.hom (standardChartCoord a b) *
      ((projSpace κ).homOfLE (inf_le_right : frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a ⊓
        frameOpen 1 b ≤ frameOpen 1 b)).appTop.hom (standardChartCoord b a) = 1 := by
  have h := standardChartCoord_pair a b a
  rw [standardChartCoord_self, map_one, ← standardChartCoord_pair_self a b] at h
  exact h.symm

/-- For any test scheme `V` mapping to two standard charts compatibly in `ℙ^κ`, the pulled-back
coordinates satisfy `x i / x a = (x b / x a) * (x i / x b)`. -/
theorem standardChartCoord_overlap {V : Scheme.{0}} {a b : Fin (κ + 1)}
    {ψ : V ⟶ (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme}
    {ψ' : V ⟶ (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) b).toScheme}
    (h : Overlap ψ ψ') (i : Fin (κ + 1)) :
    ψ.appTop.hom (standardChartCoord a i) =
      (h.unit (one_mem_homogeneousSubmodule κ) : Γ(V, ⊤)) *
        ψ'.appTop.hom (standardChartCoord b i) :=
  congrFun (pointCol_change (one_mem_homogeneousSubmodule κ) h) i

/-! ### Preimage of `D₊(F)` in a standard chart as `D(f_a)` -/

/-- The fraction `F / x a ^ ℓ` in `(ℂ[x₀,…,x_κ]_{1·x_a})₀`, corresponding to `dehomogPoly a F`. -/
def standardChartEq (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : Away 𝒜 (frameDen 1 a) :=
  Away.mk 𝒜 (frameDen_mem (one_mem_homogeneousSubmodule κ) a) ℓ F (by simpa using hF)

theorem standardChartEq_eq_eval (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    standardChartEq hF a =
      MvPolynomial.eval₂ (constAway (frameDen 1 a))
        (normalizedCoord (one_mem_homogeneousSubmodule κ) a) F := by
  rw [ext_iff_val, standardChartEq, Away.val_mk,
    eval_normalizedCoord (one_mem_homogeneousSubmodule κ) a hF, one_pow, one_mul]

@[simp] theorem standardChartRingEquiv_standardChartEq (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    standardChartRingEquiv a (standardChartEq hF a) = dehomogPoly a F :=
  standardChartRingEquiv_mk a ℓ F (by simpa using hF)

@[simp] theorem standardChartRingEquiv_symm_dehomogPoly_eq (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    (standardChartRingEquiv a).symm (dehomogPoly a F) = standardChartEq hF a := by
  rw [standardChartRingEquiv_symm_dehomogPoly, standardChartEq_eq_eval]

/-- The global section `f_a = F / x a ^ ℓ` on the standard chart `D₊(1 * x a)`. -/
def standardChartEqSec (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Γ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme, ⊤) :=
  fractionHom (W := frameOpen 1 a) (t := frameDen 1 a) le_rfl (standardChartEq hF a)

/-- The dehomogenized polynomial `dehomogPoly a F` pulls back to `standardChartEqSec hF a`. -/
theorem standardChartIso_hom_appTop_dehomogPoly (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    (standardChartIso a).hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehomogPoly a F)) =
      standardChartEqSec hF a := by
  rw [standardChartIso_hom_appTop, standardChartRingEquiv_symm_dehomogPoly_eq]
  rfl

theorem frameDen_eq_one_mul (F : MvPolynomial (Fin (κ + 1)) ℂ) (a : Fin (κ + 1)) :
    frameDen F a = frameDen 1 a * F := by
  unfold frameDen
  ring

/-- `D₊(F * x a) ≤ D₊(1 * x a)`. -/
theorem frameOpen_le_one (F : MvPolynomial (Fin (κ + 1)) ℂ) (a : Fin (κ + 1)) :
    frameOpen F a ≤ frameOpen 1 a :=
  Proj.basicOpen_mono 𝒜 _ _ ⟨F, frameDen_eq_one_mul F a⟩

/-- Restricting `standardChartEq hF a` to `D₊(F * x a)` gives the unit `frameF hF a`. -/
theorem awayMap_standardChartEq (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    awayMap 𝒜 hF (frameDen_eq_one_mul F a) (standardChartEq hF a) =
      (frameF hF a : Away 𝒜 (frameDen F a)) := by
  rw [standardChartEq, awayMap_mk, frameF_val, ext_iff_val, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul, frameDen]
  ring

/-- `Away 𝒜 (frameDen F a)` is the localization of `Away 𝒜 (frameDen 1 a)` at
`standardChartEq hF a`. -/
theorem isLocalization_away_frameDen (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    letI := (awayMap 𝒜 hF (frameDen_eq_one_mul F a)).toAlgebra
    IsLocalization.Away (standardChartEq hF a) (Away 𝒜 (frameDen F a)) := by
  have heq : HomogeneousLocalization.Away.isLocalizationElem
      (frameDen_mem (one_mem_homogeneousSubmodule κ) a) hF = standardChartEq hF a := by
    rw [ext_iff_val, HomogeneousLocalization.Away.isLocalizationElem, standardChartEq,
      Away.val_mk, Away.val_mk, pow_one]
  rw [← heq]
  exact HomogeneousLocalization.Away.isLocalization_mul
    (frameDen_mem (one_mem_homogeneousSubmodule κ) a) hF (frameDen_eq_one_mul F a)
    (Nat.succ_ne_zero 0)

private theorem applySchemeEq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (pt : X) :
    f pt = g pt := by rw [h]

set_option maxHeartbeats 800000 in
/-- The range of `D₊(F * x a) ⟶ D₊(1 * x a)` is the basic open subset of `f_a`. -/
theorem range_homOfLE_frameOpen_eq_basicOpen (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Set.range ((projSpace κ).homOfLE (frameOpen_le_one F a)) =
      ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme.basicOpen
        (standardChartEqSec hF a) : Set _) := by
  let e1 := Proj.basicOpenIsoSpec 𝒜 (frameDen 1 a)
    (frameDen_mem (one_mem_homogeneousSubmodule κ) a) (Nat.succ_pos 0)
  let eF := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  let φ := awayMap 𝒜 hF (frameDen_eq_one_mul F a)
  have hsq : eF.hom ≫ Spec.map (CommRingCat.ofHom φ) =
      (projSpace κ).homOfLE (frameOpen_le_one F a) ≫ e1.hom :=
    Proj.basicOpenToSpec_SpecMap_awayMap 𝒜 hF (frameDen_eq_one_mul F a)
  have hloc : letI := φ.toAlgebra
      IsLocalization.Away (standardChartEq hF a) (Away 𝒜 (frameDen F a)) :=
    isLocalization_away_frameDen hF a
  have hrange_spec : Set.range (Spec.map (CommRingCat.ofHom φ)) =
      (PrimeSpectrum.basicOpen (standardChartEq hF a)).carrier := by
    let _ := φ.toAlgebra
    exact PrimeSpectrum.localization_away_comap_range (Away 𝒜 (frameDen F a))
      (standardChartEq hF a)
  have hbasic : e1.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (standardChartEq hF a) =
      (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme.basicOpen
        (standardChartEqSec hF a) := by
    have h1 : (PrimeSpectrum.basicOpen (standardChartEq hF a) :
          (Spec (.of (Away 𝒜 (frameDen 1 a)))).Opens) =
        (Spec (.of (Away 𝒜 (frameDen 1 a)))).basicOpen
          ((Scheme.ΓSpecIso _).inv.hom (standardChartEq hF a)) :=
      (basicOpen_eq_of_affine (R := .of (Away 𝒜 (frameDen 1 a))) (standardChartEq hF a)).symm
    rw [h1, Scheme.preimage_basicOpen_top]
    unfold standardChartEqSec
    rw [← CommRingCat.comp_apply]
    unfold e1
    rw [ΓSpecIso_inv_comp_basicOpenIsoSpec_appTop]
    rfl

  ext y
  rw [← hbasic]
  change y ∈ Set.range ((projSpace κ).homOfLE (frameOpen_le_one F a)) ↔
    e1.hom y ∈ (PrimeSpectrum.basicOpen (standardChartEq hF a)).carrier
  rw [← hrange_spec]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨eF.hom z, ?_⟩
    exact applySchemeEq hsq z
  · rintro ⟨w, hw⟩
    refine ⟨eF.inv w, ?_⟩
    have h1 : e1.hom ((projSpace κ).homOfLE (frameOpen_le_one F a) (eF.inv w)) = e1.hom y := by
      have hs := (Iso.inv_comp_eq eF).mpr hsq.symm
      exact (applySchemeEq hs w).trans hw

    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e1)).injective h1

/-- The preimage of `D₊(F)` in the standard chart `D₊(1 * x a)` is `D(f_a)`. -/
theorem standardChart_preimage_frameBase (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).ι ⁻¹ᵁ frameBase F =
      (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme.basicOpen
        (standardChartEqSec hF a) := by
  ext y
  have hy_mem : y ∈ (frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).toScheme.basicOpen
        (standardChartEqSec hF a) ↔
      y ∈ Set.range ((projSpace κ).homOfLE (frameOpen_le_one F a)) := by
    rw [range_homOfLE_frameOpen_eq_basicOpen hF a]
    rfl
  refine Iff.trans ?_ hy_mem.symm
  let U := frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a
  let f := (projSpace κ).homOfLE (frameOpen_le_one F a)
  change U.ι y ∈ frameBase F ↔ y ∈ Set.range f
  have hcomp : f ≫ U.ι = (frameOpen F a).ι := Scheme.homOfLE_ι _ _
  have hr : Set.range (U.ι ∘ f) = (frameOpen F a : Set _) := by
    change Set.range (f ≫ U.ι) = _
    rw [hcomp, Scheme.Opens.range_ι]
  have hi : U.ι y ∈ Set.range (U.ι ∘ f) ↔ y ∈ Set.range f := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, U.ι.isOpenEmbedding.injective hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  rw [← hi, hr]
  have hm : U.ι y ∈ frameOpen 1 a := by
    change U.ι y ∈ (U : Set _)
    rw [← U.range_ι]
    exact ⟨y, rfl⟩

  have hx := (show U.ι y ∈ frameBase 1 ⊓ Proj.basicOpen 𝒜 (X a) by
    exact (congrArg (fun W => U.ι y ∈ W) (frameOpen_eq 1 a)).mp hm)
  have he := congrArg (fun W : (projSpace κ).Opens => U.ι y ∈ W) (frameOpen_eq F a)
  exact Iff.trans (show U.ι y ∈ frameBase F ↔ U.ι y ∈ frameBase F ⊓ Proj.basicOpen 𝒜 (X a) from
    ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩) (iff_of_eq he.symm)

/-- Under `standardChartIso a`, the preimage of `D₊(F)` is
`PrimeSpectrum.basicOpen (dehomogPoly a F)`. -/
theorem standardChartIso_preimage_frameBase (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    (standardChartIso a).inv ⁻¹ᵁ
        ((frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ) a).ι ⁻¹ᵁ frameBase F) =
      PrimeSpectrum.basicOpen (dehomogPoly a F) := by
  rw [standardChart_preimage_frameBase hF a, ← standardChartIso_hom_appTop_dehomogPoly hF a,
    Scheme.preimage_basicOpen_top, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    Iso.inv_hom_id, Scheme.Hom.id_appTop]
  exact basicOpen_eq_of_affine (R := .of (MvPolynomial {i : Fin (κ + 1) // i ≠ a} ℂ)) (dehomogPoly a F)

/-! ### The two standard charts of `ℙ¹_ℂ` (`κ = 1`) -/

/-- The standard chart `D₊(x₀)` of `ℙ¹_ℂ`. -/
abbrev p1Open0 : (projSpace 1).Opens :=
  frameOpen (1 : MvPolynomial (Fin 2) ℂ) (0 : Fin 2)

/-- The standard chart `D₊(x₁)` of `ℙ¹_ℂ`. -/
abbrev p1Open1 : (projSpace 1).Opens :=
  frameOpen (1 : MvPolynomial (Fin 2) ℂ) (1 : Fin 2)

/-- The two standard charts cover `ℙ¹_ℂ`. -/
theorem p1Open_sup : p1Open0 ⊔ p1Open1 = ⊤ := by
  have h := frameOpen_iSup (κ := 1) (1 : MvPolynomial (Fin 2) ℂ)
  rw [frameBase, Proj.basicOpen_one] at h
  rw [← h]
  apply le_antisymm
  · exact sup_le (le_iSup _ (0 : Fin 2)) (le_iSup _ (1 : Fin 2))
  · refine iSup_le fun i => ?_
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right

/-- The coordinate `z = x₁ / x₀` on `p1Open0`. -/
def p1Coord0 : Γ(p1Open0.toScheme, ⊤) :=
  standardChartCoord (κ := 1) (0 : Fin 2) (1 : Fin 2)

/-- The coordinate `y = x₀ / x₁` on `p1Open1`. -/
def p1Coord1 : Γ(p1Open1.toScheme, ⊤) :=
  standardChartCoord (κ := 1) (1 : Fin 2) (0 : Fin 2)

/-- Identification of the single coordinate index `{i : Fin 2 // i ≠ 0}` with `PUnit`. -/
def p1IndexEquiv0 : {i : Fin 2 // i ≠ (0 : Fin 2)} ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨1, by decide⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · rfl
  right_inv _ := rfl

/-- Identification of the single coordinate index `{i : Fin 2 // i ≠ 1}` with `PUnit`. -/
def p1IndexEquiv1 : {i : Fin 2 // i ≠ (1 : Fin 2)} ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨0, by decide⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · rfl
    · exact (hi rfl).elim
  right_inv _ := rfl

/-- The coordinate ring of `p1Open0` as `ℂ[PUnit]`. -/
def p1RingEquiv0 :
    Away (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (frameDen 1 (0 : Fin 2)) ≃+*
      MvPolynomial PUnit.{1} ℂ :=
  (standardChartRingEquiv (κ := 1) (0 : Fin 2)).trans
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).toRingEquiv

/-- The coordinate ring of `p1Open1` as `ℂ[PUnit]`. -/
def p1RingEquiv1 :
    Away (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (frameDen 1 (1 : Fin 2)) ≃+*
      MvPolynomial PUnit.{1} ℂ :=
  (standardChartRingEquiv (κ := 1) (1 : Fin 2)).trans
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).toRingEquiv

@[simp] theorem p1RingEquiv0_constAway (r : ℂ) :
    p1RingEquiv0 (constAway (frameDen 1 (0 : Fin 2)) r) = MvPolynomial.C r := by
  simp [p1RingEquiv0]

@[simp] theorem p1RingEquiv0_symm_C (r : ℂ) :
    p1RingEquiv0.symm (MvPolynomial.C r) = constAway (frameDen 1 (0 : Fin 2)) r := by
  simp [p1RingEquiv0]

@[simp] theorem p1RingEquiv0_coord :
    p1RingEquiv0 (normalizedCoord (one_mem_homogeneousSubmodule 1) (0 : Fin 2) (1 : Fin 2)) =
      MvPolynomial.X PUnit.unit := by
  change (MvPolynomial.renameEquiv ℂ p1IndexEquiv0)
      (standardChartRingEquiv (0 : Fin 2)
        (normalizedCoord (one_mem_homogeneousSubmodule 1) 0 1)) = _
  rw [standardChartRingEquiv_normalizedCoord_ne (0 : Fin 2) ⟨1, by decide⟩]
  simp [p1IndexEquiv0]

@[simp] theorem p1RingEquiv0_symm_X :
    p1RingEquiv0.symm (MvPolynomial.X PUnit.unit) =
      normalizedCoord (one_mem_homogeneousSubmodule 1) (0 : Fin 2) (1 : Fin 2) := by
  apply p1RingEquiv0.injective
  rw [RingEquiv.apply_symm_apply, p1RingEquiv0_coord]

@[simp] theorem p1RingEquiv1_constAway (r : ℂ) :
    p1RingEquiv1 (constAway (frameDen 1 (1 : Fin 2)) r) = MvPolynomial.C r := by
  simp [p1RingEquiv1]

@[simp] theorem p1RingEquiv1_symm_C (r : ℂ) :
    p1RingEquiv1.symm (MvPolynomial.C r) = constAway (frameDen 1 (1 : Fin 2)) r := by
  simp [p1RingEquiv1]

@[simp] theorem p1RingEquiv1_coord :
    p1RingEquiv1 (normalizedCoord (one_mem_homogeneousSubmodule 1) (1 : Fin 2) (0 : Fin 2)) =
      MvPolynomial.X PUnit.unit := by
  change (MvPolynomial.renameEquiv ℂ p1IndexEquiv1)
      (standardChartRingEquiv (1 : Fin 2)
        (normalizedCoord (one_mem_homogeneousSubmodule 1) 1 0)) = _
  rw [standardChartRingEquiv_normalizedCoord_ne (1 : Fin 2) ⟨0, by decide⟩]
  simp [p1IndexEquiv1]

@[simp] theorem p1RingEquiv1_symm_X :
    p1RingEquiv1.symm (MvPolynomial.X PUnit.unit) =
      normalizedCoord (one_mem_homogeneousSubmodule 1) (1 : Fin 2) (0 : Fin 2) := by
  apply p1RingEquiv1.injective
  rw [RingEquiv.apply_symm_apply, p1RingEquiv1_coord]

/-- The chart `p1Open0 ≅ Spec ℂ[PUnit]`. -/
def p1ChartIso0 : p1Open0.toScheme ≅ Spec (.of (MvPolynomial PUnit.{1} ℂ)) :=
  standardChartIso (κ := 1) (0 : Fin 2) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.op

/-- The chart `p1Open1 ≅ Spec ℂ[PUnit]`. -/
def p1ChartIso1 : p1Open1.toScheme ≅ Spec (.of (MvPolynomial PUnit.{1} ℂ)) :=
  standardChartIso (κ := 1) (1 : Fin 2) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.op

theorem p1ChartIso0_hom_appTop_C (r : ℂ) :
    p1ChartIso0.hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.C r)) =
      fractionHom (W := p1Open0) (t := frameDen 1 (0 : Fin 2)) le_rfl
        (constAway (frameDen 1 (0 : Fin 2)) r) := by
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.hom
  rw [p1ChartIso0, Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (0 : Fin 2)).hom.appTop.hom
      (((Scheme.ΓSpecIso _).inv ≫
        (Spec.map
          (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.hom).appTop).hom
        (MvPolynomial.C r)) = _
  rw [← hnat]
  rw [CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (0 : Fin 2)).hom.appTop.hom
    ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.rename p1IndexEquiv0.symm (MvPolynomial.C r))) = _
  rw [MvPolynomial.rename_C]
  exact standardChartIso_hom_appTop_C (κ := 1) 0 r

theorem p1ChartIso0_hom_appTop_X :
    p1ChartIso0.hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X PUnit.unit)) =
      p1Coord0 := by
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.hom
  rw [p1ChartIso0, Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (0 : Fin 2)).hom.appTop.hom
      (((Scheme.ΓSpecIso _).inv ≫
        (Spec.map
          (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.hom).appTop).hom
        (MvPolynomial.X PUnit.unit)) = _
  rw [← hnat]
  rw [CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (0 : Fin 2)).hom.appTop.hom
    ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.rename p1IndexEquiv0.symm (MvPolynomial.X PUnit.unit))) = _
  rw [MvPolynomial.rename_X]
  exact standardChartIso_hom_appTop_X (κ := 1) 0 ⟨1, by decide⟩

theorem p1ChartIso1_hom_appTop_C (r : ℂ) :
    p1ChartIso1.hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.C r)) =
      fractionHom (W := p1Open1) (t := frameDen 1 (1 : Fin 2)) le_rfl
        (constAway (frameDen 1 (1 : Fin 2)) r) := by
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.hom
  rw [p1ChartIso1, Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (1 : Fin 2)).hom.appTop.hom
      (((Scheme.ΓSpecIso _).inv ≫
        (Spec.map
          (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.hom).appTop).hom
        (MvPolynomial.C r)) = _
  rw [← hnat]
  rw [CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (1 : Fin 2)).hom.appTop.hom
    ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.rename p1IndexEquiv1.symm (MvPolynomial.C r))) = _
  rw [MvPolynomial.rename_C]
  exact standardChartIso_hom_appTop_C (κ := 1) 1 r

theorem p1ChartIso1_hom_appTop_X :
    p1ChartIso1.hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X PUnit.unit)) =
      p1Coord1 := by
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.hom
  rw [p1ChartIso1, Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (1 : Fin 2)).hom.appTop.hom
      (((Scheme.ΓSpecIso _).inv ≫
        (Spec.map
          (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.hom).appTop).hom
        (MvPolynomial.X PUnit.unit)) = _
  rw [← hnat]
  rw [CommRingCat.comp_apply]
  change (standardChartIso (κ := 1) (1 : Fin 2)).hom.appTop.hom
    ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.rename p1IndexEquiv1.symm (MvPolynomial.X PUnit.unit))) = _
  rw [MvPolynomial.rename_X]
  exact standardChartIso_hom_appTop_X (κ := 1) 1 ⟨0, by decide⟩

/-- The overlap `p1Open0 ⊓ p1Open1` inside `p1Open0` is the nonvanishing locus of `p1Coord0`. -/
theorem p1Open0_preimage_p1Open1 :
    p1Open0.ι ⁻¹ᵁ p1Open1 = p1Open0.toScheme.basicOpen p1Coord0 := by
  have hopen : p1Open1 = frameBase (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    rw [p1Open1, frameOpen_eq, frameBase, Proj.basicOpen_one, top_inf_eq]
    rfl
  have heq : standardChartEqSec (κ := 1) (frameVar_mem (1 : Fin 2)) (0 : Fin 2) = p1Coord0 := by
    rw [standardChartEqSec, p1Coord0, standardChartCoord]
    congr 1
    rw [ext_iff_val, standardChartEq, normalizedCoord, Away.val_mk, Away.val_mk]
    simp
  rw [hopen, standardChart_preimage_frameBase (frameVar_mem (1 : Fin 2)) (0 : Fin 2), heq]

/-- The overlap `p1Open0 ⊓ p1Open1` inside `p1Open1` is the nonvanishing locus of `p1Coord1`. -/
theorem p1Open1_preimage_p1Open0 :
    p1Open1.ι ⁻¹ᵁ p1Open0 = p1Open1.toScheme.basicOpen p1Coord1 := by
  have hopen : p1Open0 = frameBase (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    rw [p1Open0, frameOpen_eq, frameBase, Proj.basicOpen_one, top_inf_eq]
    rfl
  have heq : standardChartEqSec (κ := 1) (frameVar_mem (0 : Fin 2)) (1 : Fin 2) = p1Coord1 := by
    rw [standardChartEqSec, p1Coord1, standardChartCoord]
    congr 1
    rw [ext_iff_val, standardChartEq, normalizedCoord, Away.val_mk, Away.val_mk]
    simp
  rw [hopen, standardChart_preimage_frameBase (frameVar_mem (0 : Fin 2)) (1 : Fin 2), heq]

/-- On `p1Open0 ⊓ p1Open1`, the product of the two coordinates `z * y` is `1`. -/
theorem p1Coord_mul_on_overlap :
    ((projSpace 1).homOfLE (inf_le_left : p1Open0 ⊓ p1Open1 ≤ p1Open0)).appTop.hom p1Coord0 *
      ((projSpace 1).homOfLE (inf_le_right : p1Open0 ⊓ p1Open1 ≤ p1Open1)).appTop.hom p1Coord1 =
      1 :=
  standardChartCoord_pair_mul_symm (κ := 1) (0 : Fin 2) (1 : Fin 2)

/-- For any test scheme `V` with morphisms to `p1Open0` and `p1Open1` agreeing in `ℙ¹_ℂ`, the
pulled-back coordinates satisfy `z * y = 1`. -/
theorem p1Coord_mul_of_eq {V : Scheme.{0}} {ψ₀ : V ⟶ p1Open0.toScheme}
    {ψ₁ : V ⟶ p1Open1.toScheme} (h : ψ₀ ≫ p1Open0.ι = ψ₁ ≫ p1Open1.ι) :
    ψ₀.appTop.hom p1Coord0 * ψ₁.appTop.hom p1Coord1 = 1 := by
  have hov : Overlap ψ₀ ψ₁ := by
    rw [Overlap, ← cancel_mono (frameBase (1 : MvPolynomial (Fin 2) ℂ)).ι,
      Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    exact h
  have h1 := standardChartCoord_overlap hov (0 : Fin 2)
  have h2 := standardChartCoord_overlap hov (1 : Fin 2)
  rw [standardChartCoord_self, map_one] at h1 h2
  rw [p1Coord0, p1Coord1, h2, mul_one, ← h1]

end LaurentCancellation
