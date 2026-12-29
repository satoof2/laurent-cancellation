module

public import LaurentCancellation.FrameFractions
public import LaurentCancellation.ProjCover

/-!
# Frame units as sections on projective space

The units `f a = F / x a ^ ℓ` and `g a b = x b / x a` of the homogeneous localizations are moved
to sections over open subsets of projective space. On every open subset contained in the relevant
`D₊(F * x a)` they satisfy `f a = g a b ^ ℓ * f b` and `g a b * g b c = g a c`. The last part passes
to global sections of open subschemes.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Restriction of units -/

section Restriction

variable {X : Scheme.{u}} {W V V' : X.Opens}

/-- Restriction of units to a smaller open subset. -/
def secRes (h : W ≤ V) : Γ(X, V)ˣ →* Γ(X, W)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

@[simp] theorem secRes_val (h : W ≤ V) (v : Γ(X, V)ˣ) :
    (secRes h v : Γ(X, W)) = X.presheaf.map (homOfLE h).op v := rfl

@[simp] theorem secRes_secRes (h : W ≤ V) (h' : V ≤ V') (v : Γ(X, V')ˣ) :
    secRes h (secRes h' v) = secRes (h.trans h') v := by
  ext1
  rw [secRes_val, secRes_val, secRes_val, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[simp] theorem secRes_self (h : V ≤ V) (v : Γ(X, V)ˣ) : secRes h v = v := by
  ext1
  have e : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id _
  rw [secRes_val, e]
  rfl

/-- Units over an open subset as global units of the open subscheme. -/
def frameTop (W : X.Opens) : Γ(X, W)ˣ →* Γ(W.toScheme, ⊤)ˣ :=
  Units.map W.topIso.inv.hom.toMonoidHom

/-- Restriction of sections is pullback along the inclusion of open subschemes. -/
theorem frameTop_secRes (h : W ≤ V) (v : Γ(X, V)ˣ) :
    frameTop W (secRes h v) =
      Units.map (X.homOfLE h).appTop.hom.toMonoidHom (frameTop V v) := by
  ext1
  have e : X.presheaf.map (homOfLE h).op ≫ W.topIso.inv = V.topIso.inv ≫ (X.homOfLE h).appTop := by
    rw [Scheme.homOfLE_appTop]
    have k : W.ι ''ᵁ ⊤ ≤ V.ι ''ᵁ ⊤ := X.ι_image_homOfLE_le_ι_image h ⊤
    change X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE W.ι_image_top.le).op =
      X.presheaf.map (homOfLE V.ι_image_top.le).op ≫ X.presheaf.map (homOfLE k).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact congrArg (fun k => k.hom v.val) e

end Restriction

/-! ### Fractions as sections -/

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- A unit of a homogeneous localization as a section over the basic open subset. -/
def frameSection (t : MvPolynomial (Fin (κ + 1)) ℂ) :
    (Away 𝒜 t)ˣ →* Γ(projSpace κ, Proj.basicOpen 𝒜 t)ˣ :=
  Units.map (Proj.awayToSection 𝒜 t).hom.toMonoidHom

/-- Restriction of sections is restriction of fractions. -/
theorem frameSection_res {d : ℕ} {Y Z t : MvPolynomial (Fin (κ + 1)) ℂ} (ht : t ∈ 𝒜 d)
    (e : Y = Z * t) (h : Proj.basicOpen 𝒜 Y ≤ Proj.basicOpen 𝒜 Z) (v : (Away 𝒜 Z)ˣ) :
    secRes h (frameSection Z v) = frameSection Y (awayRes ht e v) := by
  ext1
  exact (congrArg (fun k => k.hom v.val) (Proj.awayMap_awayToSection 𝒜 ht e)).symm

/-- The section `F / x a ^ ℓ` over `D₊(F * x a)`. -/
def localF (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : Γ(projSpace κ, frameOpen F a)ˣ :=
  frameSection (frameDen F a) (frameF hF a)

/-- The section `x b / x a` over `D₊(F * x a * x b)`. -/
def localG (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    Γ(projSpace κ, Proj.basicOpen 𝒜 (framePairDen F a b))ˣ :=
  frameSection (framePairDen F a b) (frameG hF a b)

theorem le_framePair {W : (projSpace κ).Opens} {a b : Fin (κ + 1)} (ha : W ≤ frameOpen F a)
    (hb : W ≤ frameOpen F b) : W ≤ Proj.basicOpen 𝒜 (framePairDen F a b) :=
  (le_inf ha hb).trans_eq (framePair_eq F a b).symm

theorem le_frameTriple {W : (projSpace κ).Opens} {a b c : Fin (κ + 1)} (ha : W ≤ frameOpen F a)
    (hb : W ≤ frameOpen F b) (hc : W ≤ frameOpen F c) :
    W ≤ Proj.basicOpen 𝒜 (frameTripleDen F a b c) :=
  (le_inf (le_inf ha hb) hc).trans_eq (frameTriple_eq F a b c).symm

/-! ### The units on an open subset -/

section On

variable {W W' : (projSpace κ).Opens} {a b c : Fin (κ + 1)}

/-- The unit `f a` on an open subset of `D₊(F * x a)`. -/
def frameFOn (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameOpen F a) : Γ(projSpace κ, W)ˣ := secRes ha (localF hF a)

/-- The unit `g a b` on an open subset of `D₊(F * x a) ⊓ D₊(F * x b)`. -/
def frameGOn (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    Γ(projSpace κ, W)ˣ :=
  secRes (le_framePair ha hb) (localG hF a b)

theorem secRes_frameFOn (hF : F ∈ 𝒜 ℓ) (h : W ≤ W') (ha : W' ≤ frameOpen F a) :
    secRes h (frameFOn hF ha) = frameFOn hF (h.trans ha) := secRes_secRes _ _ _

theorem secRes_frameGOn (hF : F ∈ 𝒜 ℓ) (h : W ≤ W') (ha : W' ≤ frameOpen F a) (hb : W' ≤ frameOpen F b) :
    secRes h (frameGOn hF ha hb) = frameGOn hF (h.trans ha) (h.trans hb) := secRes_secRes _ _ _

/-- `f a = g a b ^ ℓ * f b` on every open subset where both sides are defined. -/
theorem frame_change_on (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    frameFOn hF ha = frameGOn hF ha hb ^ ℓ * frameFOn hF hb := by
  have h := congrArg (fun v => secRes (le_framePair ha hb) (frameSection _ v))
    (frameF_change hF a b)
  rw [map_mul, map_mul, map_pow, map_pow,
    ← frameSection_res (frameVar_mem b) rfl (Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩),
    ← frameSection_res (frameVar_mem a) (framePairDen_eq F a b)
      (Proj.basicOpen_mono _ _ _ ⟨_, framePairDen_eq F a b⟩), secRes_secRes, secRes_secRes] at h
  exact h

/-- `g a b * g b c = g a c` on every open subset where all terms are defined. -/
theorem frame_cocycle_on (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b)
    (hc : W ≤ frameOpen F c) :
    frameGOn hF ha hb * frameGOn hF hb hc = frameGOn hF ha hc := by
  have h := congrArg (fun v => secRes (le_frameTriple ha hb hc) (frameSection _ v))
    (frameG_cocycle hF a b c)
  rw [map_mul, map_mul,
    ← frameSection_res (frameVar_mem c) rfl (Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩),
    ← frameSection_res (frameVar_mem a) (frameTripleDen_eq_left F a b c)
      (Proj.basicOpen_mono _ _ _ ⟨_, frameTripleDen_eq_left F a b c⟩),
    ← frameSection_res (frameVar_mem b) (frameTripleDen_eq_mid F a b c)
      (Proj.basicOpen_mono _ _ _ ⟨_, frameTripleDen_eq_mid F a b c⟩),
    secRes_secRes, secRes_secRes, secRes_secRes] at h
  exact h

@[simp] theorem frameGOn_self (hF : F ∈ 𝒜 ℓ) (ha ha' : W ≤ frameOpen F a) : frameGOn hF ha ha' = 1 :=
  mul_eq_left.mp (frame_cocycle_on hF ha ha ha)

theorem frameGOn_inv (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    (frameGOn hF ha hb)⁻¹ = frameGOn hF hb ha :=
  inv_eq_of_mul_eq_one_right (by rw [frame_cocycle_on, frameGOn_self])

end On

end LaurentCancellation
