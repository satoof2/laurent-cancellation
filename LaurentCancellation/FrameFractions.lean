module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Units in homogeneous localizations

Let `F` be a homogeneous polynomial of degree `ℓ` in the variables `x a`. The fractions
`f a = F / x a ^ ℓ` and `g a b = x b / x a` are units in the degree zero parts of the
localizations at `F * x a` and `F * x a * x b`. They satisfy `f a = g a b ^ ℓ * f b` and
`g a b * g b c = g a c` after restriction. Nothing is assumed on `F` being nonzero or on the
indices being distinct.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Restriction of units -/

section Restriction

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

/-- Restriction of units from the localization at `Z` to the localization at `Y = Z * t`. -/
def awayRes {d : ℕ} {Y Z t : A} (ht : t ∈ 𝒜 d) (e : Y = Z * t) :
    (Away 𝒜 Z)ˣ →* (Away 𝒜 Y)ˣ :=
  Units.map (awayMap 𝒜 ht e).toMonoidHom

@[simp] theorem awayRes_val {d : ℕ} {Y Z t : A} (ht : t ∈ 𝒜 d) (e : Y = Z * t)
    (u : (Away 𝒜 Z)ˣ) : (awayRes ht e u : Away 𝒜 Y) = awayMap 𝒜 ht e u := rfl

end Restriction

/-! ### Denominators -/

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)

/-- The denominator `F * x a`. -/
abbrev frameDen (F : MvPolynomial (Fin (κ + 1)) ℂ) (a : Fin (κ + 1)) :
    MvPolynomial (Fin (κ + 1)) ℂ := F * x a

/-- The denominator `F * x a * x b`. -/
abbrev framePairDen (F : MvPolynomial (Fin (κ + 1)) ℂ) (a b : Fin (κ + 1)) :
    MvPolynomial (Fin (κ + 1)) ℂ := frameDen F a * x b

/-- The denominator `F * x a * x b * x c`. -/
abbrev frameTripleDen (F : MvPolynomial (Fin (κ + 1)) ℂ) (a b c : Fin (κ + 1)) :
    MvPolynomial (Fin (κ + 1)) ℂ := framePairDen F a b * x c

theorem frameVar_mem (a : Fin (κ + 1)) : x a ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℂ a

theorem frameDen_mem (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : frameDen F a ∈ 𝒜 (ℓ + 1) :=
  SetLike.mul_mem_graded hF (frameVar_mem a)

theorem framePairDen_mem (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) : framePairDen F a b ∈ 𝒜 (ℓ + 2) :=
  SetLike.mul_mem_graded (i := ℓ + 1) (frameDen_mem hF a) (frameVar_mem b)

theorem frameTripleDen_mem (hF : F ∈ 𝒜 ℓ) (a b c : Fin (κ + 1)) :
    frameTripleDen F a b c ∈ 𝒜 (ℓ + 3) :=
  SetLike.mul_mem_graded (i := ℓ + 2) (framePairDen_mem hF a b) (frameVar_mem c)

theorem framePairDen_eq (F : MvPolynomial (Fin (κ + 1)) ℂ) (a b : Fin (κ + 1)) :
    framePairDen F a b = frameDen F b * x a := mul_right_comm _ _ _

theorem frameTripleDen_eq_left (F : MvPolynomial (Fin (κ + 1)) ℂ) (a b c : Fin (κ + 1)) :
    frameTripleDen F a b c = framePairDen F b c * x a := by
  unfold frameTripleDen framePairDen frameDen
  ring

theorem frameTripleDen_eq_mid (F : MvPolynomial (Fin (κ + 1)) ℂ) (a b c : Fin (κ + 1)) :
    frameTripleDen F a b c = framePairDen F a c * x b := mul_right_comm _ _ _

/-! ### The units -/

private theorem mem_of_deg_eq {t : MvPolynomial (Fin (κ + 1)) ℂ} {m n : ℕ} (ht : t ∈ 𝒜 m)
    (e : m = n) : t ∈ 𝒜 n := e ▸ ht

theorem frameF_num_mem (hF : F ∈ 𝒜 ℓ) : F ^ (ℓ + 1) ∈ 𝒜 (ℓ • (ℓ + 1)) :=
  mem_of_deg_eq (SetLike.pow_mem_graded (ℓ + 1) hF) (mul_comm _ _)

theorem frameF_inv_num_mem (a : Fin (κ + 1)) : x a ^ (ℓ + 1) ∈ 𝒜 (1 • (ℓ + 1)) :=
  mem_of_deg_eq (SetLike.pow_mem_graded (ℓ + 1) (frameVar_mem a)) (mul_comm _ _)

theorem frameG_num_mem (hF : F ∈ 𝒜 ℓ) (b : Fin (κ + 1)) : F * x b ^ 2 ∈ 𝒜 (1 • (ℓ + 2)) :=
  mem_of_deg_eq (SetLike.mul_mem_graded hF (SetLike.pow_mem_graded 2 (frameVar_mem b))) (by simp)

private theorem mk_eq_mk_of_cross {t a c : MvPolynomial (Fin (κ + 1)) ℂ}
    {b d : Submonoid.powers t} (h : (d : MvPolynomial (Fin (κ + 1)) ℂ) * a = b * c) :
    Localization.mk a b = Localization.mk c d :=
  Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by rw [h]⟩)

/-- The unit `F / x a ^ ℓ`, written as `F ^ (ℓ + 1) / (F * x a) ^ ℓ`. -/
def frameF (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : (Away 𝒜 (frameDen F a))ˣ :=
  have h : Away.mk 𝒜 (frameDen_mem hF a) ℓ (F ^ (ℓ + 1)) (frameF_num_mem hF) *
      Away.mk 𝒜 (frameDen_mem hF a) 1 (x a ^ (ℓ + 1)) (frameF_inv_num_mem a) = 1 := by
    rw [ext_iff_val, val_mul, val_one, Away.val_mk, Away.val_mk, Localization.mk_mul,
      ← Localization.mk_one]
    apply mk_eq_mk_of_cross
    simp only [Submonoid.coe_one, Submonoid.coe_mul, frameDen]
    ring
  ⟨_, _, h, (mul_comm _ _).trans h⟩

@[simp] theorem frameF_val (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : (frameF hF a).val =
    Away.mk 𝒜 (frameDen_mem hF a) ℓ (F ^ (ℓ + 1)) (frameF_num_mem hF) := rfl

theorem frameF_inv_val (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : (frameF hF a)⁻¹.val =
    Away.mk 𝒜 (frameDen_mem hF a) 1 (x a ^ (ℓ + 1)) (frameF_inv_num_mem a) := rfl

/-- The unit `x b / x a`, written as `F * x b ^ 2 / (F * x a * x b)`. -/
def frameG (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) : (Away 𝒜 (framePairDen F a b))ˣ :=
  have h : Away.mk 𝒜 (framePairDen_mem hF a b) 1 (F * x b ^ 2) (frameG_num_mem hF b) *
      Away.mk 𝒜 (framePairDen_mem hF a b) 1 (F * x a ^ 2) (frameG_num_mem hF a) = 1 := by
    rw [ext_iff_val, val_mul, val_one, Away.val_mk, Away.val_mk, Localization.mk_mul,
      ← Localization.mk_one]
    apply mk_eq_mk_of_cross
    simp only [Submonoid.coe_one, Submonoid.coe_mul, framePairDen, frameDen]
    ring
  ⟨_, _, h, (mul_comm _ _).trans h⟩

@[simp] theorem frameG_val (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) : (frameG hF a b).val =
    Away.mk 𝒜 (framePairDen_mem hF a b) 1 (F * x b ^ 2) (frameG_num_mem hF b) := rfl

theorem frameG_inv_val (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) : (frameG hF a b)⁻¹.val =
    Away.mk 𝒜 (framePairDen_mem hF a b) 1 (F * x a ^ 2) (frameG_num_mem hF a) := rfl

/-! ### The identities after restriction -/

/-- `f a = g a b ^ ℓ * f b` in the localization at `F * x a * x b`. -/
theorem frameF_change (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    awayRes (Y := framePairDen F a b) (frameVar_mem b) rfl (frameF hF a) =
      frameG hF a b ^ ℓ * awayRes (frameVar_mem a) (framePairDen_eq F a b) (frameF hF b) := by
  ext1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, awayRes_val, awayRes_val, frameF_val, frameF_val,
    frameG_val, awayMap_mk, awayMap_mk, ext_iff_val, val_mul, val_pow, Away.val_mk, Away.val_mk,
    Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  apply mk_eq_mk_of_cross
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, framePairDen, frameDen]
  ring

/-- `g a b * g b c = g a c` in the localization at `F * x a * x b * x c`. -/
theorem frameG_cocycle (hF : F ∈ 𝒜 ℓ) (a b c : Fin (κ + 1)) :
    awayRes (Y := frameTripleDen F a b c) (frameVar_mem c) rfl (frameG hF a b) *
        awayRes (frameVar_mem a) (frameTripleDen_eq_left F a b c) (frameG hF b c) =
      awayRes (frameVar_mem b) (frameTripleDen_eq_mid F a b c) (frameG hF a c) := by
  ext1
  rw [Units.val_mul, awayRes_val, awayRes_val, awayRes_val, frameG_val, frameG_val, frameG_val,
    awayMap_mk, awayMap_mk, awayMap_mk, ext_iff_val, val_mul, Away.val_mk, Away.val_mk,
    Away.val_mk, Localization.mk_mul]
  apply mk_eq_mk_of_cross
  simp only [Submonoid.coe_mul, frameTripleDen, framePairDen, frameDen]
  ring

end LaurentCancellation
