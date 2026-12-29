module

public import LaurentCancellation.PuncturedBundle
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Tactic.Ring

/-!
# Whole projective space as a frame base, restricted transition units, and properness over `Spec ℂ`

Taking `F = 1` (of degree `0`) in `frameBase`, `frameOpen`, `frameCover`, `frameCocycle`, and
`twistAtlas` recovers the standard open cover of the whole projective space `ℙ^κ_ℂ` without
rebuilding the frame infrastructure.

This file provides:
1. The identification `wholeBase : frameBase 1 = ⊤`, the isomorphism
   `wholeBaseIso : (frameBase 1).toScheme ≅ projSpace κ`, the standard charts
   `fullChart : frameOpen 1 a = Proj.basicOpen _ (X a)`, and the inclusions from `D₊(F)`.
2. The comparison of the transition units `x_b / x_a` between `F = 1` and any homogeneous
   polynomial `F` of arbitrary degree `ℓ` (no positivity of `ℓ` is needed), on homogeneous
   localizations (`ratio_res`), sheaf sections (`ratio_on`), global sections (`frameTop_ratio_on`,
   `frameCocycle_restrict_on`), and test morphisms into fibre-product overlaps
   (`unitsMap_frameOverlapUnit_restrict`).
3. The ring isomorphism `degreeZeroRingEquiv : G 0 ≃+* ℂ`, the structure morphisms
   `projToSpecComplex : projSpace κ ⟶ Spec ℂ` and
   `wholeBaseToSpecComplex : (frameBase 1).toScheme ⟶ Spec ℂ`, and their properness.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Whole projective space as `frameBase 1` -/

section WholeBase

variable (κ : ℕ)

local notation "R" => MvPolynomial (Fin (κ + 1)) ℂ
local notation "G" => homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- The constant polynomial `1` is homogeneous of degree `0`. -/
theorem wholeHom : (1 : R) ∈ G 0 := isHomogeneous_one _ _

/-- Taking `F = 1` yields the whole projective space `⊤` as `frameBase`. -/
theorem wholeBase : frameBase (1 : R) = ⊤ := Proj.basicOpen_one _

/-- The isomorphism between `(frameBase 1).toScheme` and `projSpace κ`. -/
def wholeBaseIso : (frameBase (1 : R)).toScheme ≅ projSpace κ :=
  { hom := (projSpace κ).homOfLE (wholeBase κ).le
    inv := (projSpace κ).homOfLE (wholeBase κ).symm.le
    hom_inv_id := by simp
    inv_hom_id := by simp } ≪≫
    Scheme.topIso (projSpace κ)

@[simp]
theorem wholeBaseIso_hom : (wholeBaseIso κ).hom = (frameBase (1 : R)).ι := by
  change (projSpace κ).homOfLE (wholeBase κ).le ≫ (⊤ : (projSpace κ).Opens).ι = _
  rw [Scheme.homOfLE_ι]

/-- The twisted line atlas over the whole projective space `(frameBase 1).toScheme`. -/
def fullAtlas (c : ℤ) := twistAtlas (wholeHom κ) c

variable {κ}

/-- For `F = 1`, the standard chart `frameOpen 1 a` is `D₊(x_a)`. -/
theorem fullChart (a : Fin (κ + 1)) :
    frameOpen (1 : R) a = Proj.basicOpen G (X a) := by
  rw [frameOpen_eq, wholeBase, top_inf_eq]

/-- Every chart `D₊(F * x_a)` is contained in the standard chart `D₊(1 * x_a)`. -/
theorem intoFull {F : R} (a : Fin (κ + 1)) :
    frameOpen F a ≤ frameOpen (1 : R) a := by
  rw [fullChart, frameOpen_eq]
  exact inf_le_right

/-- Every basic open `D₊(F)` is contained in `frameBase 1 = ⊤`. -/
theorem baseIntoWhole (F : R) : frameBase F ≤ frameBase (1 : R) := by
  rw [wholeBase]
  exact le_top

/-- The open immersion `(frameBase F).toScheme ⟶ (frameBase 1).toScheme`. -/
def baseToWhole (F : R) : (frameBase F).toScheme ⟶ (frameBase (1 : R)).toScheme :=
  (projSpace κ).homOfLE (baseIntoWhole F)

/-- The open immersion `(frameOpen F a).toScheme ⟶ (frameOpen 1 a).toScheme`. -/
def chartToFull (F : R) (a : Fin (κ + 1)) :
    (frameOpen F a).toScheme ⟶ (frameOpen (1 : R) a).toScheme :=
  (projSpace κ).homOfLE (intoFull a)

@[reassoc (attr := simp)]
theorem chartToFull_comp_cover (F : R) (a : Fin (κ + 1)) :
    chartToFull F a ≫ (frameCover (1 : R)).f a = (frameCover F).f a ≫ baseToWhole F := by
  simp [chartToFull, baseToWhole, frameCover]

@[reassoc (attr := simp)]
theorem baseToWhole_comp_wholeBaseIso (F : R) :
    baseToWhole F ≫ (wholeBaseIso κ).hom = (frameBase F).ι := by
  rw [wholeBaseIso_hom, baseToWhole, Scheme.homOfLE_ι]

end WholeBase

/-! ### Comparison of transition units under restriction to `D₊(F)` -/

section Comparison

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "R" => MvPolynomial (Fin (κ + 1)) ℂ
local notation "G" => homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- The transition unit `x_b / x_a` for `F = 1` restricts in homogeneous localization to the
transition unit `x_b / x_a` for any homogeneous `F` of degree `ℓ`. -/
theorem ratio_res (hF : F ∈ G ℓ) (a b : Fin (κ + 1)) :
    awayRes (Y := framePairDen F a b) hF
      (show framePairDen F a b = framePairDen 1 a b * F by
        unfold framePairDen frameDen; ring) (frameG (wholeHom κ) a b) =
      frameG hF a b := by
  rw [Units.ext_iff, awayRes_val, frameG_val, awayMap_mk, frameG_val,
    ext_iff_val, Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, framePairDen, frameDen]
  ring

/-- On any open subset `W ≤ frameOpen F a ⊓ frameOpen F b`, the section `frameGOn` for `F = 1`
agrees with `frameGOn` for `F`. -/
theorem ratio_on (hF : F ∈ G ℓ) {W : (projSpace κ).Opens} {a b : Fin (κ + 1)}
    (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    frameGOn (wholeHom κ) (ha.trans (intoFull a)) (hb.trans (intoFull b)) =
      frameGOn hF ha hb := by
  have e : framePairDen F a b = framePairDen 1 a b * F := by
    unfold framePairDen frameDen; ring
  have h := congrArg (fun v => secRes (le_framePair ha hb) (frameSection _ v))
    (ratio_res hF a b)
  rw [← frameSection_res hF e (Proj.basicOpen_mono _ _ _ ⟨_, e⟩), secRes_secRes] at h
  exact h

/-- Passing to global sections of `W.toScheme` via `frameTop`, the transition units for `F = 1`
and `F` agree on any common open subset `W ≤ frameOpen F a ⊓ frameOpen F b`. -/
theorem frameTop_ratio_on (hF : F ∈ G ℓ) {W : (projSpace κ).Opens} {a b : Fin (κ + 1)}
    (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    frameTop W (frameGOn (wholeHom κ) (ha.trans (intoFull a)) (hb.trans (intoFull b))) =
      frameTop W (frameGOn hF ha hb) :=
  congrArg (frameTop W) (ratio_on hF ha hb)

/-- The unit cocycles `frameCocycle (wholeHom κ)` and `frameCocycle hF` give the same unit on every
common open subset `W ≤ frameOpen F a ⊓ frameOpen F b`. -/
theorem frameCocycle_restrict_on (hF : F ∈ G ℓ) {W : (projSpace κ).Opens} {a b : Fin (κ + 1)}
    (ha : W ≤ frameOpen F a) (hb : W ≤ frameOpen F b) :
    (frameCocycle (wholeHom κ)).on (ha.trans (intoFull a)) (hb.trans (intoFull b)) =
      (frameCocycle hF).on ha hb := by
  rw [frameCocycle_on, frameCocycle_on, frameTop_ratio_on]

/-- Pulling back the overlap unit `(frameCocycle (wholeHom κ)).unit a b` along the inclusion
`frameOpen F a ⊓ frameOpen F b ≤ frameOpen 1 a ⊓ frameOpen 1 b` yields `(frameCocycle hF).unit a b`. -/
theorem frameCocycle_restrict_unit (hF : F ∈ G ℓ) (a b : Fin (κ + 1)) :
    unitsMap ((projSpace κ).homOfLE (inf_le_inf (intoFull a) (intoFull b)))
      ((frameCocycle (wholeHom κ)).unit a b) = (frameCocycle hF).unit a b := by
  have h := frameCocycle_restrict_on hF (W := frameOpen F a ⊓ frameOpen F b)
    inf_le_left inf_le_right
  simpa [UnitCocycle.on, frameCocycle, unitsMap_id] using h

/-- Two test morphisms into `frameOpen F a` and `frameOpen F b` that agree over `frameBase F`
also agree over `frameBase 1` after composing with `chartToFull`. -/
theorem overlap_toFull {W : Scheme.{0}} {a b : Fin (κ + 1)}
    {s : W ⟶ (frameOpen F a).toScheme} {t : W ⟶ (frameOpen F b).toScheme}
    (h : s ≫ (frameCover F).f a = t ≫ (frameCover F).f b) :
    (s ≫ chartToFull F a) ≫ (frameCover (1 : R)).f a =
      (t ≫ chartToFull F b) ≫ (frameCover (1 : R)).f b := by
  have h' : (s ≫ (frameCover F).f a) ≫ baseToWhole F = (t ≫ (frameCover F).f b) ≫ baseToWhole F :=
    congrArg (· ≫ baseToWhole F) h
  simpa only [frameCover_f, chartToFull, baseToWhole, Category.assoc, Scheme.homOfLE_homOfLE] using h'

/-- Evaluating the cartesian overlap transition unit `frameOverlapUnit` on any test morphism into
the overlap gives the same unit for `F = 1` and for `F`. -/
theorem unitsMap_frameOverlapUnit_restrict (hF : F ∈ G ℓ) {W : Scheme.{0}} {a b : Fin (κ + 1)}
    {s : W ⟶ (frameOpen F a).toScheme} {t : W ⟶ (frameOpen F b).toScheme}
    (h : s ≫ (frameCover F).f a = t ≫ (frameCover F).f b) :
    unitsMap (pullback.lift (s ≫ chartToFull F a) (t ≫ chartToFull F b) (overlap_toFull h))
        (frameOverlapUnit (wholeHom κ) a b) =
      unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b) := by
  have hl : (framePair_isPullback F a b).lift s t h ≫
      (projSpace κ).homOfLE (inf_le_inf (intoFull a) (intoFull b)) =
      (framePair_isPullback (1 : R) a b).lift (s ≫ chartToFull F a) (t ≫ chartToFull F b)
        (overlap_toFull h) := by
    apply (framePair_isPullback (1 : R) a b).hom_ext
    · have h1 := (framePair_isPullback F a b).lift_fst s t h
      have h2 := (framePair_isPullback (1 : R) a b).lift_fst
        (s ≫ chartToFull F a) (t ≫ chartToFull F b) (overlap_toFull h)
      have h3 : (projSpace κ).homOfLE (inf_le_inf (intoFull a) (intoFull b)) ≫
          (projSpace κ).homOfLE (inf_le_left : frameOpen (1 : R) a ⊓ frameOpen (1 : R) b ≤ _) =
          (projSpace κ).homOfLE (inf_le_left : frameOpen F a ⊓ frameOpen F b ≤ _) ≫
            chartToFull F a := by
        simp [chartToFull]
      exact (Category.assoc _ _ _).trans ((congrArg _ h3).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartToFull F a) h1).trans h2.symm)))
    · have h1 := (framePair_isPullback F a b).lift_snd s t h
      have h2 := (framePair_isPullback (1 : R) a b).lift_snd
        (s ≫ chartToFull F a) (t ≫ chartToFull F b) (overlap_toFull h)
      have h3 : (projSpace κ).homOfLE (inf_le_inf (intoFull a) (intoFull b)) ≫
          (projSpace κ).homOfLE (inf_le_right : frameOpen (1 : R) a ⊓ frameOpen (1 : R) b ≤ _) =
          (projSpace κ).homOfLE (inf_le_right : frameOpen F a ⊓ frameOpen F b ≤ _) ≫
            chartToFull F b := by
        simp [chartToFull]
      exact (Category.assoc _ _ _).trans ((congrArg _ h3).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartToFull F b) h1).trans h2.symm)))
  rw [frameOverlapUnit, frameOverlapUnit, ← unitsMap_comp, ← unitsMap_comp,
    lift_isoPullback_inv (framePair_isPullback (1 : R) a b),
    lift_isoPullback_inv (framePair_isPullback F a b), ← hl, unitsMap_comp]
  exact congrArg (unitsMap ((framePair_isPullback F a b).lift s t h))
    (frameCocycle_restrict_unit hF a b)

/-- Integer powers of `frameOverlapUnit` also agree for `F = 1` and `F` on any test morphism into
the overlap. -/
theorem unitsMap_frameOverlapUnit_zpow_restrict (hF : F ∈ G ℓ) (c : ℤ) {W : Scheme.{0}}
    {a b : Fin (κ + 1)} {s : W ⟶ (frameOpen F a).toScheme} {t : W ⟶ (frameOpen F b).toScheme}
    (h : s ≫ (frameCover F).f a = t ≫ (frameCover F).f b) :
    unitsMap (pullback.lift (s ≫ chartToFull F a) (t ≫ chartToFull F b) (overlap_toFull h))
        (frameOverlapUnit (wholeHom κ) a b ^ c) =
      unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b ^ c) :=
  (map_zpow _ _ _).trans
    ((congrArg (· ^ c) (unitsMap_frameOverlapUnit_restrict hF h)).trans (map_zpow _ _ _).symm)

end Comparison

/-! ### Degree-zero ring, structure morphism to `Spec ℂ`, and properness -/

section Proper

variable (κ : ℕ)

local notation "R" => MvPolynomial (Fin (κ + 1)) ℂ
local notation "G" => homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- The degree-zero homogeneous part `G 0` of `ℂ[X₀, …, X_κ]` is isomorphic to `ℂ`. -/
def degreeZeroRingEquiv : G 0 ≃+* ℂ where
  toFun p := MvPolynomial.constantCoeff p.1
  invFun z := ⟨MvPolynomial.C z, isHomogeneous_C _ z⟩
  left_inv p := by
    apply Subtype.ext
    ext d
    by_cases hd : d = 0
    · subst hd
      simp [MvPolynomial.constantCoeff_eq]
    · have hw : Finsupp.weight 1 d ≠ 0 := by
        intro h0
        apply hd
        ext i
        by_contra hi
        have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
        have hle : d i ≤ d.sum (fun _ n => n) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        have hsum : d.sum (fun _ n => n) = 0 := by
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h0
        have : d i = 0 := Nat.le_zero.mp (hsum ▸ hle)
        exact hi this
      have hp0 : p.1.coeff d = 0 := by
        by_contra hne
        exact hw (p.2 hne)
      simp [MvPolynomial.coeff_C, Ne.symm hd, hp0]
  right_inv z := by simp
  map_mul' p q := map_mul MvPolynomial.constantCoeff p.1 q.1
  map_add' p q := map_add MvPolynomial.constantCoeff p.1 q.1

@[simp]
theorem degreeZeroRingEquiv_apply (p : G 0) :
    degreeZeroRingEquiv κ p = MvPolynomial.constantCoeff p.1 := rfl

@[simp]
theorem degreeZeroRingEquiv_symm_apply (z : ℂ) :
    ((degreeZeroRingEquiv κ).symm z : R) = MvPolynomial.C z := rfl

/-- `Proj.toSpecZero` on `projSpace κ` is proper. -/
theorem projProper : IsProper (Proj.toSpecZero G) := by
  let : Algebra.FiniteType (G 0) R :=
    ⟨⟨Finset.univ.image X, by simpa using adjoin_variables_eq_top κ⟩⟩
  infer_instance

/-- The isomorphism `Spec (G 0) ≅ Spec ℂ` induced by `degreeZeroRingEquiv κ`. -/
def specZeroIsoComplex :
    Spec (CommRingCat.of (G 0)) ≅ Spec (CommRingCat.of ℂ) :=
  Scheme.Spec.mapIso (degreeZeroRingEquiv κ).symm.toCommRingCatIso.op

/-- The structure morphism `projSpace κ ⟶ Spec ℂ`. -/
def projToSpecComplex : projSpace κ ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero G ≫ (specZeroIsoComplex κ).hom

/-- `projSpace κ` is proper over `Spec ℂ`. -/
instance projToSpecComplex_isProper : IsProper (projToSpecComplex κ) := by
  have : IsProper (Proj.toSpecZero G) := projProper κ
  unfold projToSpecComplex
  infer_instance

/-- The structure morphism `(frameBase 1).toScheme ⟶ Spec ℂ`. -/
def wholeBaseToSpecComplex :
    (frameBase (1 : R)).toScheme ⟶ Spec (CommRingCat.of ℂ) :=
  (wholeBaseIso κ).hom ≫ projToSpecComplex κ

/-- `(frameBase 1).toScheme` is proper over `Spec ℂ`. -/
instance wholeBaseToSpecComplex_isProper : IsProper (wholeBaseToSpecComplex κ) := by
  unfold wholeBaseToSpecComplex
  infer_instance

end Proper

end LaurentCancellation
