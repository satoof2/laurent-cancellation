module

public import LaurentCancellation.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Abstract nonisomorphism of punctured line bundles in rank one

Let `F ∈ ℂ[X₀, …, X_κ]` be a smooth form of degree `ℓ > κ + 1 ≥ 3`, `U = D₊(F) ⊂ ℙ^κ`, and
`L = 𝒪(1)|_U`. For any integer `r` coprime to `ℓ`, if the punctured total spaces `Lˣ` and
`(L^{\otimes r})ˣ` are isomorphic as complex schemes (without assuming compatibility with the
projection to `U`), then `r ≡ ±1 (mod ℓ)`.

In particular, when `r ≢ ±1 (mod ℓ)`—for instance `κ = 2`, `ℓ = 5`, `r = 2`—the punctured total
spaces `Lˣ` and `(L^{\otimes r})ˣ` are not isomorphic even as abstract complex varieties. This
proves the rank-one nonisomorphism in §5 ("A sharp example") independently of Lemma 5.1,
Picard group computations, and the stabilization isomorphism of LC-27.
-/

@[expose] public section

namespace LaurentCancellation

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

section SmoothBridge

/-- A smooth complex form of positive degree has gradient vanishing only at the origin over every
extension field of `ℂ`, matching the hypothesis `GradientZeroOnlyAtOrigin` of `Jacobian.lean`. -/
theorem IsSmoothForm.gradientZeroOnlyAtOrigin {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) :
    GradientZeroOnlyAtOrigin F :=
  fun K _ _ v hv ↦ hS.eq_zero_of_gradient_extension hF hℓ K v hv

end SmoothBridge

section Obstruction

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

private theorem ne_zero_of_isCoprime_gt_one {r : ℤ} {ℓ : ℕ} (hℓ1 : 1 < ℓ)
    (hcop : IsCoprime r (ℓ : ℤ)) : r ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, hab⟩ := hcop
  have hdvd : (ℓ : ℤ) ∣ 1 := ⟨b, by linarith⟩
  have hle : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  omega

/-- If the affine cone `D(F)` is isomorphic as a `ℂ`-scheme to `(𝒪(-r))ˣ` (without assuming
compatibility with the projection to `D₊(F)`), then `r ≡ 1 [ZMOD ℓ]` or `r ≡ -1 [ZMOD ℓ]`. -/
theorem congruence_pm_one_of_cone_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) (hS : IsSmoothForm F)
    {r : ℤ} (hcop : IsCoprime r (ℓ : ℤ))
    (φ : cone F ≅ (puncturedTwist hF (-r)).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      conePull (𝟙 (cone F)) (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C z))) :
    r ≡ 1 [ZMOD (ℓ : ℤ)] ∨ r ≡ -1 [ZMOD (ℓ : ℤ)] := by
  have hℓ0 : 0 < ℓ := by omega
  have hℓ1 : 1 < ℓ := by omega
  have hFp : Prime F := hS.prime_complex hF hℓ0 hκ
  have hgrad : GradientZeroOnlyAtOrigin F := hS.gradientZeroOnlyAtOrigin hF hℓ0
  have hr : r ≠ 0 := ne_zero_of_isCoprime_gt_one hℓ1 hcop
  obtain ⟨Y, C₀, q, ε, hprim, hpoly, hC₀, hq, hε, hcong, hJ⟩ :=
    exists_primitive_lift_of_cone_iso hF hℓ1 hFp hr hcop φ hφℂ
  have hn : Fintype.card (Fin (κ + 1)) < ℓ := by simpa using hℓ
  have ⟨_, hq1⟩ :=
    mapDegree_eq_one_and_exponent_eq_one hFp hF hn hgrad hprim hC₀ hq hpoly hJ
  have hrε : r ≡ ε [ZMOD (ℓ : ℤ)] := by simpa [hq1] using hcong
  rcases hε with rfl | rfl
  · exact Or.inl hrε
  · exact Or.inr hrε

/-- If `Lˣ = (𝒪(1)|_U)ˣ` and `(L^{\otimes r})ˣ = (𝒪(r)|_U)ˣ` are isomorphic as abstract
`ℂ`-schemes (without assuming compatibility with the projection to `U = D₊(F)`), then
`r ≡ 1 [ZMOD ℓ]` or `r ≡ -1 [ZMOD ℓ]`. -/
theorem congruence_pm_one_of_puncturedTwist_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) (hS : IsSmoothForm F)
    {r : ℤ} (hcop : IsCoprime r (ℓ : ℤ))
    (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF r).hom (constAway F z)) =
      basePull (puncturedTwist hF 1).hom (constAway F z)) :
    r ≡ 1 [ZMOD (ℓ : ℤ)] ∨ r ≡ -1 [ZMOD (ℓ : ℤ)] := by
  have hℓ0 : 0 < ℓ := by omega
  have hℓ1 : 1 < ℓ := by omega
  have hFp : Prime F := hS.prime_complex hF hℓ0 hκ
  have hgrad : GradientZeroOnlyAtOrigin F := hS.gradientZeroOnlyAtOrigin hF hℓ0
  have hr : r ≠ 0 := ne_zero_of_isCoprime_gt_one hℓ1 hcop
  obtain ⟨Y, C₀, q, ε, hprim, hpoly, hC₀, hq, hε, hcong, hJ⟩ :=
    exists_primitive_lift_of_puncturedTwist_iso hF hℓ1 hFp hr hcop φ hφℂ
  have hn : Fintype.card (Fin (κ + 1)) < ℓ := by simpa using hℓ
  have ⟨_, hq1⟩ :=
    mapDegree_eq_one_and_exponent_eq_one hFp hF hn hgrad hprim hC₀ hq hpoly hJ
  have hrε : r ≡ ε [ZMOD (ℓ : ℤ)] := by simpa [hq1] using hcong
  rcases hε with rfl | rfl
  · exact Or.inl hrε
  · exact Or.inr hrε

/-- `ZMod ℓ` formulation of `congruence_pm_one_of_puncturedTwist_iso`. -/
theorem zmod_eq_pm_one_of_puncturedTwist_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) (hS : IsSmoothForm F)
    {r : ℤ} (hcop : IsCoprime r (ℓ : ℤ))
    (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF r).hom (constAway F z)) =
      basePull (puncturedTwist hF 1).hom (constAway F z)) :
    (r : ZMod ℓ) = 1 ∨ (r : ZMod ℓ) = -1 := by
  rcases congruence_pm_one_of_puncturedTwist_iso hF hκ hℓ hS hcop φ hφℂ with h1 | hm1
  · left
    simpa using (ZMod.intCast_eq_intCast_iff r 1 ℓ).mpr h1
  · right
    simpa using (ZMod.intCast_eq_intCast_iff r (-1) ℓ).mpr hm1

/-- Abstract nonisomorphism: if `r` is coprime to `ℓ` and `r ≢ ±1 [ZMOD ℓ]`, then there is no
abstract `ℂ`-scheme isomorphism `(𝒪(1)|_U)ˣ ≅ (𝒪(r)|_U)ˣ`. -/
theorem not_abstract_iso_of_not_congruent_pm_one
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) (hS : IsSmoothForm F)
    {r : ℤ} (hcop : IsCoprime r (ℓ : ℤ))
    (hr1 : ¬ r ≡ 1 [ZMOD (ℓ : ℤ)]) (hrm1 : ¬ r ≡ -1 [ZMOD (ℓ : ℤ)]) :
    ¬ ∃ (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left),
        ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF r).hom (constAway F z)) =
          basePull (puncturedTwist hF 1).hom (constAway F z) := by
  rintro ⟨φ, hφℂ⟩
  rcases congruence_pm_one_of_puncturedTwist_iso hF hκ hℓ hS hcop φ hφℂ with h1 | hm1
  · exact hr1 h1
  · exact hrm1 hm1

/-- `ZMod ℓ` formulation of `not_abstract_iso_of_not_congruent_pm_one`. -/
theorem not_abstract_iso_of_zmod_ne_pm_one
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) (hS : IsSmoothForm F)
    {r : ℤ} (hcop : IsCoprime r (ℓ : ℤ))
    (hr1 : (r : ZMod ℓ) ≠ 1) (hrm1 : (r : ZMod ℓ) ≠ -1) :
    ¬ ∃ (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left),
        ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF r).hom (constAway F z)) =
          basePull (puncturedTwist hF 1).hom (constAway F z) := by
  rintro ⟨φ, hφℂ⟩
  rcases zmod_eq_pm_one_of_puncturedTwist_iso hF hκ hℓ hS hcop φ hφℂ with h1 | hm1
  · exact hr1 h1
  · exact hrm1 hm1

/-- Specialization to the sharp example of §5 (`κ = 2`, `ℓ = 5`, `r = 2`): for any smooth quintic
surface `V₊(F) ⊂ ℙ²`, the punctured total spaces `(𝒪(1)|_U)ˣ` and `(𝒪(2)|_U)ˣ` are not isomorphic
even as abstract complex varieties. -/
theorem not_abstract_iso_degree_five_two {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 5) (hS : IsSmoothForm F) :
    ¬ ∃ (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF 2).left),
        ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF 2).hom (constAway F z)) =
          basePull (puncturedTwist hF 1).hom (constAway F z) := by
  have hcop : IsCoprime (2 : ℤ) (5 : ℕ) := ⟨-2, 1, by norm_num⟩
  have hr1 : ¬ (2 : ℤ) ≡ 1 [ZMOD (5 : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    norm_num
  have hrm1 : ¬ (2 : ℤ) ≡ -1 [ZMOD (5 : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    norm_num
  exact not_abstract_iso_of_not_congruent_pm_one hF (by omega) (by omega) hS hcop hr1 hrm1

end Obstruction

end LaurentCancellation
