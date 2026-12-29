module

public import LaurentCancellation.Jacobian
public import LaurentCancellation.Units
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Primitive polynomial lifts and nonvanishing of the Jacobian

Given a tuple `Z` of elements in the localization `R[1/F]` of `R = k[σ]` away from a prime form
`F` of degree `ℓ > 1`, we clear denominators and remove all common factors of `F` by multiplying
`Z` by an integer power `F ^ t` (`t : ℤ` may be negative). This yields a primitive polynomial map
`Y : σ → R` (not all components divisible by `F`).

When `F(Z) = c ^ a * F ^ (ε * a)` with `a * r + b * ℓ = 1` and `ε = ±1`, homogeneity produces
`F(Y) = C (c ^ a) * F ^ q` with `q = ε * a + ℓ * t > 0` and `q * r ≡ ε [ZMOD ℓ]`, matching the
hypotheses of `LaurentCancellation.mapDegree_eq_one_and_exponent_eq_one` in `Jacobian.lean`.

To supply the remaining hypothesis `(jacobianMatrix Y).det ≠ 0` without assuming that the abstract
isomorphism preserves the base projection, we prove a purely algebraic derivation criterion: if the
map `Y` factors locally on a chart through a base-fixing power map `u ↦ α * u ^ m` (`m ≠ 0`) in
characteristic zero, then no nonzero `k`-derivation can vanish on `aeval Y (R)`, hence the
Jacobian determinant is nonzero.
-/

@[expose] public section

noncomputable section

universe u v w

namespace LaurentCancellation

open MvPolynomial Matrix

/-! ### Clearing denominators and removing common `F` factors -/

section Denominators

variable {R : Type u} [CommRing R]

/-- The element `F` viewed as a unit in a localization away from `F`. -/
def awayLocUnit (F : R) (S : Type w) [CommRing S] [Algebra R S] [IsLocalization.Away F S] : Sˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := S) F).unit

@[simp]
theorem awayLocUnit_val (F : R) (S : Type w) [CommRing S] [Algebra R S] [IsLocalization.Away F S] :
    ((awayLocUnit F S : Sˣ) : S) = algebraMap R S F :=
  rfl

/-- In a domain, localization away from a nonzero element is injective. -/
theorem algebraMap_injective_away [IsDomain R] {F : R} (hF : F ≠ 0)
    (S : Type w) [CommRing S] [Algebra R S] [IsLocalization.Away F S] :
    Function.Injective (algebraMap R S) := by
  intro a b h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (x := F) h
  exact mul_left_cancel₀ (pow_ne_zero n hF) hn

/-- A finite tuple in `R[1/F]` has a common power of `F` clearing all denominators. -/
theorem exists_clear_denominators {σ : Type v} [Fintype σ] {F : R} {S : Type w}
    [CommRing S] [Algebra R S] [IsLocalization.Away F S] (Z : σ → S) :
    ∃ (m : ℕ) (P : σ → R), ∀ i, algebraMap R S (F ^ m) * Z i = algebraMap R S (P i) := by
  classical
  have hsurj : ∀ i, ∃ (n : ℕ) (a : R), Z i * algebraMap R S F ^ n = algebraMap R S a :=
    fun i ↦ IsLocalization.Away.surj F (Z i)
  choose n a hna using hsurj
  let m : ℕ := Finset.univ.sup n
  refine ⟨m, fun i ↦ a i * F ^ (m - n i), fun i ↦ ?_⟩
  have hle : n i ≤ m := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hm : m = (m - n i) + n i := (Nat.sub_add_cancel hle).symm
  calc
    algebraMap R S (F ^ m) * Z i
        = algebraMap R S F ^ (m - n i) * (Z i * algebraMap R S F ^ n i) := by
          conv_lhs => rw [hm]
          rw [map_pow, pow_add]
          ring
    _ = algebraMap R S F ^ (m - n i) * algebraMap R S (a i) := by rw [hna i]
    _ = algebraMap R S (a i * F ^ (m - n i)) := by rw [map_mul, map_pow, mul_comm]

end Denominators

section CommonFactor

variable {σ : Type v} {k : Type u} [Field k]

/-- A prime multivariate polynomial over a field has positive total degree. -/
theorem totalDegree_pos_of_prime {F : MvPolynomial σ k} (hF : Prime F) : 0 < F.totalDegree := by
  by_contra h
  have h0 : F.totalDegree = 0 := Nat.eq_zero_of_not_pos h
  have hC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : F.coeff 0 ≠ 0 := fun hc ↦ hF.ne_zero (by rw [hC, hc, map_zero])
  exact hF.not_isUnit (by rw [hC]; exact hc.isUnit.map C)

/-- A nonzero polynomial tuple admits a maximal common power of a prime polynomial `F` that can be
factored out, leaving at least one component not divisible by `F`. -/
theorem exists_remove_common_factor {F : MvPolynomial σ k} (hF : Prime F)
    {P : σ → MvPolynomial σ k} (hP : P ≠ 0) :
    ∃ (d : ℕ) (Y : σ → MvPolynomial σ k), (∀ i, P i = F ^ d * Y i) ∧ ¬ ∀ i, F ∣ Y i := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hP
  have hdegF : 0 < F.totalDegree := totalDegree_pos_of_prime hF
  suffices ∀ N (Q : σ → MvPolynomial σ k), Q i₀ ≠ 0 → (Q i₀).totalDegree ≤ N →
      ∃ (d : ℕ) (Y : σ → MvPolynomial σ k), (∀ i, Q i = F ^ d * Y i) ∧ ¬ ∀ i, F ∣ Y i from
    this (P i₀).totalDegree P hi₀ le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Q hQ0 hQdeg
    by_cases hdiv : ∀ i, F ∣ Q i
    · choose Q' hQ' using hdiv
      have hQ'0 : Q' i₀ ≠ 0 := fun h ↦ hQ0 (by rw [hQ' i₀, h, mul_zero])
      have hlt : (Q' i₀).totalDegree < N := by
        have hmul := totalDegree_mul_of_isDomain hF.ne_zero hQ'0
        rw [← hQ' i₀] at hmul
        omega
      obtain ⟨d, Y, hY, hprim⟩ := ih (Q' i₀).totalDegree hlt Q' hQ'0 le_rfl
      refine ⟨d + 1, Y, fun i ↦ ?_, hprim⟩
      rw [hQ' i, hY i, pow_succ', mul_assoc]
    · exact ⟨0, Q, fun i ↦ by rw [pow_zero, one_mul], hdiv⟩

/-- Clearing denominators and removing common `F` factors from a nonzero tuple `Z` in `R[1/F]`.
The integer exponent `t` may be negative when `Z` already carries common positive powers of `F`. -/
theorem exists_primitive_lift [Fintype σ] {F : MvPolynomial σ k} (hF : Prime F)
    {S : Type w} [CommRing S] [Algebra (MvPolynomial σ k) S] [IsLocalization.Away F S]
    {Z : σ → S} (hZ : Z ≠ 0) :
    ∃ (t : ℤ) (Y : σ → MvPolynomial σ k),
      (∀ i, algebraMap (MvPolynomial σ k) S (Y i) = ((awayLocUnit F S ^ t : Sˣ) : S) * Z i) ∧
      ¬ ∀ i, F ∣ Y i := by
  obtain ⟨m, P, hP⟩ := exists_clear_denominators (F := F) Z
  have hP0 : P ≠ 0 := by
    intro h0
    apply hZ
    funext i
    have hi := hP i
    rw [h0, Pi.zero_apply, map_zero, map_pow] at hi
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := S) F m).mul_right_eq_zero).mp hi
  obtain ⟨d, Y, hPY, hprim⟩ := exists_remove_common_factor hF hP0
  refine ⟨(m : ℤ) - (d : ℤ), Y, fun i ↦ ?_, hprim⟩
  have h1 : algebraMap (MvPolynomial σ k) S (F ^ d) * algebraMap (MvPolynomial σ k) S (Y i) =
      algebraMap (MvPolynomial σ k) S (F ^ m) * Z i := by
    rw [← map_mul, ← hPY i, hP i]
  have h2 : (((awayLocUnit F S ^ (d : ℤ) : Sˣ) : S)) * algebraMap (MvPolynomial σ k) S (Y i) =
      (((awayLocUnit F S ^ (m : ℤ) : Sˣ) : S)) * Z i := by
    simpa only [zpow_natCast, Units.val_pow_eq_pow_val, awayLocUnit_val, map_pow] using h1
  have hmul := congrArg (fun x ↦ (((awayLocUnit F S ^ (-(d : ℤ)) : Sˣ) : S)) * x) h2
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_mul, ← Units.val_mul, ← zpow_add, neg_add_eq_sub] at hmul
  exact hmul

/-- The exponent `t : ℤ` and primitive polynomial tuple `Y` in a primitive lift are unique. -/
theorem primitive_lift_unique {F : MvPolynomial σ k} (hF : Prime F)
    {S : Type w} [CommRing S] [Algebra (MvPolynomial σ k) S] [IsLocalization.Away F S]
    {Z : σ → S} {t₁ t₂ : ℤ} {Y₁ Y₂ : σ → MvPolynomial σ k}
    (hY₁ : ∀ i, algebraMap (MvPolynomial σ k) S (Y₁ i) = ((awayLocUnit F S ^ t₁ : Sˣ) : S) * Z i)
    (hY₂ : ∀ i, algebraMap (MvPolynomial σ k) S (Y₂ i) = ((awayLocUnit F S ^ t₂ : Sˣ) : S) * Z i)
    (hprim₁ : ¬ ∀ i, F ∣ Y₁ i) (hprim₂ : ¬ ∀ i, F ∣ Y₂ i) :
    t₁ = t₂ ∧ Y₁ = Y₂ := by
  have hinj := algebraMap_injective_away hF.ne_zero S
  have hrel : ∀ {a b : ℤ} {A B : σ → MvPolynomial σ k},
      (∀ i, algebraMap (MvPolynomial σ k) S (A i) = ((awayLocUnit F S ^ a : Sˣ) : S) * Z i) →
      (∀ i, algebraMap (MvPolynomial σ k) S (B i) = ((awayLocUnit F S ^ b : Sˣ) : S) * Z i) →
      (¬ ∀ i, F ∣ B i) → b ≤ a := by
    intro a b A B hA hB hprimB
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, 0 < n ∧ b - a = (n : ℤ) :=
      ⟨(b - a).toNat, by omega, by omega⟩
    apply hprimB
    intro i
    have h1 : algebraMap (MvPolynomial σ k) S (B i) =
        (((awayLocUnit F S ^ (b - a) : Sˣ) : S)) * algebraMap (MvPolynomial σ k) S (A i) := by
      rw [hA i, hB i, ← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]
    have h2 : algebraMap (MvPolynomial σ k) S (B i) =
        algebraMap (MvPolynomial σ k) S (F ^ n * A i) := by
      rw [h1, hn, zpow_natCast, Units.val_pow_eq_pow_val, awayLocUnit_val, map_mul, map_pow]
    have h3 : B i = F ^ n * A i := hinj h2
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    exact ⟨F ^ n' * A i, by rw [h3, pow_succ', mul_assoc]⟩
  have ht : t₁ = t₂ := le_antisymm (hrel hY₂ hY₁ hprim₁) (hrel hY₁ hY₂ hprim₂)
  refine ⟨ht, funext fun i ↦ hinj ?_⟩
  rw [hY₁ i, hY₂ i, ht]

end CommonFactor

/-! ### Homogeneity, positivity of the exponent, and congruence -/

section Exponent

variable {σ : Type v} {k : Type u} [Field k]

/-- Scaling all inputs of a homogeneous polynomial of degree `ℓ` multiplies the value by `u ^ ℓ`. -/
theorem aeval_smul_of_isHomogeneous [Fintype σ] {S : Type w} [CommRing S] [Algebra k S]
    {F : MvPolynomial σ k} {ℓ : ℕ} (hℓ : F.IsHomogeneous ℓ) (u : S) (Z : σ → S) :
    aeval (fun i ↦ u * Z i) F = u ^ ℓ * aeval Z F := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' : ∑ i, d i = ℓ := by
    rw [← Finsupp.degree_eq_sum]
    exact not_not.mp (mt hℓ.coeff_eq_zero (mem_support_iff.mp hd))
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hd']
  ring

/-- From `F(Z) = c ^ a * F ^ (ε * a)` and `Y = F ^ t * Z` in `R[1/F]`, we obtain
`F(Y) = C (c ^ a) * F ^ q` in `R` with `q = ε * a + ℓ * t > 0` and `q * r ≡ ε [ZMOD ℓ]`. -/
theorem lift_equation_and_congruence [Fintype σ] {F : MvPolynomial σ k} {ℓ : ℕ}
    (hF : Prime F) (hℓ : F.IsHomogeneous ℓ) (hℓ1 : 1 < ℓ)
    {S : Type w} [CommRing S] [Algebra k S] [Algebra (MvPolynomial σ k) S]
    [IsScalarTower k (MvPolynomial σ k) S] [IsLocalization.Away F S]
    {Z : σ → S} {Y : σ → MvPolynomial σ k} {t : ℤ}
    (hY : ∀ i, algebraMap (MvPolynomial σ k) S (Y i) = ((awayLocUnit F S ^ t : Sˣ) : S) * Z i)
    {c : kˣ} {ε a b r : ℤ} (hε : ε = 1 ∨ ε = -1) (hbez : a * r + b * (ℓ : ℤ) = 1)
    (hFZ : aeval Z F = algebraMap k S ((c ^ a : kˣ) : k) *
      ((awayLocUnit F S ^ (ε * a) : Sˣ) : S)) :
    ∃ q : ℕ,
      (q : ℤ) = ε * a + (ℓ : ℤ) * t ∧
      0 < q ∧
      ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)] ∧
      aeval Y F = C ((c ^ a : kˣ) : k) * F ^ q := by
  have hinj := algebraMap_injective_away hF.ne_zero S
  let qInt : ℤ := ε * a + (ℓ : ℤ) * t
  have heqS : algebraMap (MvPolynomial σ k) S (aeval Y F) =
      algebraMap k S ((c ^ a : kˣ) : k) * ((awayLocUnit F S ^ qInt : Sˣ) : S) := by
    have hcomp : algebraMap (MvPolynomial σ k) S (aeval Y F) =
        aeval (fun i ↦ algebraMap (MvPolynomial σ k) S (Y i)) F :=
      comp_aeval_apply (f := Y) (IsScalarTower.toAlgHom k (MvPolynomial σ k) S) F
    rw [hcomp]
    simp_rw [hY]
    rw [aeval_smul_of_isHomogeneous hℓ, hFZ, ← mul_assoc, mul_comm (((awayLocUnit F S ^ t : Sˣ) : S) ^ ℓ),
      mul_assoc]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  have hq_nonneg : 0 ≤ qInt := by
    by_contra hneg
    push Not at hneg
    let m : ℕ := (-qInt).toNat
    have hm_pos : 0 < m := by omega
    have hm_eq : qInt = -(m : ℤ) := by omega
    have hmul : algebraMap (MvPolynomial σ k) S (F ^ m * aeval Y F) =
        algebraMap (MvPolynomial σ k) S (C ((c ^ a : kˣ) : k)) := by
      rw [map_mul, heqS, hm_eq, ← mul_assoc, mul_comm (algebraMap (MvPolynomial σ k) S (F ^ m)),
        mul_assoc]
      have hcancel : algebraMap (MvPolynomial σ k) S (F ^ m) *
          ((awayLocUnit F S ^ (-(m : ℤ)) : Sˣ) : S) = 1 := by
        rw [map_pow, ← awayLocUnit_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul,
          ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      rw [hcancel, mul_one, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) S, algebraMap_eq]
    have hpoly : F ^ m * aeval Y F = C ((c ^ a : kˣ) : k) := hinj hmul
    have hdvd : F ∣ C ((c ^ a : kˣ) : k) := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      exact ⟨F ^ m' * aeval Y F, by rw [← hpoly, hm', pow_succ', mul_assoc]⟩
    have hunit : IsUnit (C ((c ^ a : kˣ) : k) : MvPolynomial σ k) := (c ^ a).isUnit.map C
    exact hF.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
  let q : ℕ := qInt.toNat
  have hq_eq : (q : ℤ) = qInt := Int.toNat_of_nonneg hq_nonneg
  have hpoly : aeval Y F = C ((c ^ a : kˣ) : k) * F ^ q := by
    apply hinj
    rw [heqS, map_mul, map_pow, ← hq_eq, zpow_natCast, Units.val_pow_eq_pow_val, awayLocUnit_val,
      ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hcong : ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨ε * b - t * r, ?_⟩
    have har : a * r = 1 - b * (ℓ : ℤ) := by linarith
    calc
      ε - (q : ℤ) * r = ε - (ε * a + (ℓ : ℤ) * t) * r := by rw [hq_eq]
      _ = ε - ε * (a * r) - (ℓ : ℤ) * t * r := by ring
      _ = ε - ε * (1 - b * (ℓ : ℤ)) - (ℓ : ℤ) * t * r := by rw [har]
      _ = (ℓ : ℤ) * (ε * b - t * r) := by ring
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, Nat.cast_zero, zero_mul] at hcong
    have hdvd : (ℓ : ℤ) ∣ ε := by
      have h := Int.modEq_iff_dvd.mp hcong
      simpa using h
    have hdvd1 : (ℓ : ℤ) ∣ 1 := by
      rcases hε with rfl | rfl
      · exact hdvd
      · exact dvd_neg.mp hdvd
    have hle : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd1
    omega
  exact ⟨q, hq_eq, hq_pos, hcong, hpoly⟩

/-- Full primitive lift from `Z` in `R[1/F]` satisfying `F(Z) = c ^ a * F ^ (ε * a)`.
Nonvanishing of `Z` is deduced automatically from `F(Z)` being a unit. -/
theorem exists_primitive_lift_with_equation [Fintype σ] {F : MvPolynomial σ k} {ℓ : ℕ}
    (hF : Prime F) (hℓ : F.IsHomogeneous ℓ) (hℓ1 : 1 < ℓ)
    {S : Type w} [CommRing S] [Algebra k S] [Algebra (MvPolynomial σ k) S]
    [IsScalarTower k (MvPolynomial σ k) S] [IsLocalization.Away F S]
    {Z : σ → S} {c : kˣ} {ε a b r : ℤ} (hε : ε = 1 ∨ ε = -1) (hbez : a * r + b * (ℓ : ℤ) = 1)
    (hFZ : aeval Z F = algebraMap k S ((c ^ a : kˣ) : k) *
      ((awayLocUnit F S ^ (ε * a) : Sˣ) : S)) :
    ∃ (t : ℤ) (q : ℕ) (Y : σ → MvPolynomial σ k),
      (∀ i, algebraMap (MvPolynomial σ k) S (Y i) = ((awayLocUnit F S ^ t : Sˣ) : S) * Z i) ∧
      (¬ ∀ i, F ∣ Y i) ∧
      (q : ℤ) = ε * a + (ℓ : ℤ) * t ∧
      0 < q ∧
      ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)] ∧
      aeval Y F = C ((c ^ a : kˣ) : k) * F ^ q := by
  have hZ0 : Z ≠ 0 := by
    intro h0
    have hzero : aeval Z F = 0 := by
      rw [h0]
      have := aeval_smul_of_isHomogeneous hℓ (0 : S) (0 : σ → S)
      simp only [zero_mul, zero_pow (by omega : ℓ ≠ 0)] at this
      exact this
    rw [hzero] at hFZ
    have hunit : IsUnit (algebraMap k S ((c ^ a : kˣ) : k) *
        ((awayLocUnit F S ^ (ε * a) : Sˣ) : S)) :=
      ((c ^ a).isUnit.map (algebraMap k S)).mul (awayLocUnit F S ^ (ε * a)).isUnit
    have htriv : (0 : S) = 1 := isUnit_zero_iff.mp (hFZ ▸ hunit)
    have hinj := algebraMap_injective_away hF.ne_zero S
    exact zero_ne_one (hinj (by rw [map_zero, map_one, htriv]))
  obtain ⟨t, Y, hY, hprim⟩ := exists_primitive_lift hF hZ0
  obtain ⟨q, hq_eq, hq_pos, hcong, hpoly⟩ :=
    lift_equation_and_congruence hF hℓ hℓ1 hY hε hbez hFZ
  exact ⟨t, q, Y, hY, hprim, hq_eq, hq_pos, hcong, hpoly⟩

/-- Boundary example from `RankOneIndependentReview.md`: for `r = 1`, `a = 1 + ℓ`, `b = -1`,
and `Z = F • X` in `R[1/F]`, the primitive lift requires the negative exponent `t = -1`,
recovering `Y = X` and `q = 1`. -/
theorem boundary_example_neg_exponent [Nonempty σ] {F : MvPolynomial σ k} {ℓ : ℕ}
    (hF : Prime F) (hℓ : F.IsHomogeneous ℓ) (hℓ1 : 1 < ℓ)
    (S : Type w) [CommRing S] [Algebra k S] [Algebra (MvPolynomial σ k) S]
    [IsScalarTower k (MvPolynomial σ k) S] [IsLocalization.Away F S] :
    let Z : σ → S := fun i ↦ algebraMap (MvPolynomial σ k) S (F * X i)
    let t : ℤ := -1
    let Y : σ → MvPolynomial σ k := X
    ((1 + (ℓ : ℤ)) * 1 + (-1) * (ℓ : ℤ) = 1) ∧
    (∀ i, algebraMap (MvPolynomial σ k) S (Y i) = ((awayLocUnit F S ^ t : Sˣ) : S) * Z i) ∧
    (¬ ∀ i, F ∣ Y i) ∧
    (aeval Y F = C (1 : k) * F ^ 1) := by
  refine ⟨by ring, fun i ↦ ?_, ?_, by simp⟩
  · simp only [map_mul, zpow_neg_one, ← mul_assoc, ← awayLocUnit_val, Units.inv_mul, one_mul]
  · intro hdiv
    obtain ⟨i⟩ := ‹Nonempty σ›
    obtain ⟨Q, hQ⟩ := hdiv i
    have hQ0 : Q ≠ 0 := fun h ↦ X_ne_zero i (by rw [hQ, h, mul_zero])
    have hdeg : (X i : MvPolynomial σ k).totalDegree = F.totalDegree + Q.totalDegree := by
      rw [hQ, totalDegree_mul_of_isDomain hF.ne_zero hQ0]
    rw [totalDegree_X, hℓ.totalDegree hF.ne_zero] at hdeg
    omega

end Exponent

/-! ### Derivation criterion for nonvanishing of the Jacobian determinant -/

section DerivationCriterion

section GeneralDerivation

variable {k : Type u} [CommRing k] {K : Type w} [CommRing K] [Algebra k K]

/-- The subalgebra of constants of a `k`-derivation `D : K → K`. -/
def derivationConstSubalgebra (D : Derivation k K K) : Subalgebra k K where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    change D (a * b) = 0
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' r := D.map_algebraMap r

@[simp]
theorem mem_derivationConstSubalgebra (D : Derivation k K K) (x : K) :
    x ∈ derivationConstSubalgebra D ↔ D x = 0 :=
  Iff.rfl

/-- Power rule for integer powers of a unit under a `k`-derivation. -/
theorem derivation_zpow_unit (D : Derivation k K K) (u : Kˣ) (m : ℤ) :
    D ((u ^ m : Kˣ) : K) = (m : K) * ((u ^ (m - 1) : Kˣ) : K) * D (u : K) := by
  have hinv : D ((u⁻¹ : Kˣ) : K) = -(((u⁻¹ : Kˣ) : K) ^ 2) * D (u : K) := by
    have h0 : D ((u : K) * ((u⁻¹ : Kˣ) : K)) = 0 := by rw [Units.mul_inv, D.map_one_eq_zero]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have h1 : (u : K) * D ((u⁻¹ : Kˣ) : K) = -(((u⁻¹ : Kˣ) : K) * D (u : K)) := by
      linear_combination h0
    have h2 := congrArg (fun x ↦ ((u⁻¹ : Kˣ) : K) * x) h1
    rw [← mul_assoc, Units.inv_mul, one_mul] at h2
    rw [h2]
    ring
  cases m with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, D.leibniz_pow,
        nsmul_eq_mul, smul_eq_mul]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hsub, zpow_natCast, Units.val_pow_eq_pow_val]
      simp [mul_assoc]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, D.leibniz_pow, nsmul_eq_mul,
      smul_eq_mul, hinv]
    have hsub : Int.negSucc n - 1 = -((n + 2 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Int.cast_negSucc]
    have hpow : ((u⁻¹ : Kˣ) : K) ^ (n + 2) = ((u⁻¹ : Kˣ) : K) ^ n * ((u⁻¹ : Kˣ) : K) ^ 2 := by
      rw [pow_add]
    rw [hpow, Nat.add_sub_cancel]
    ring

end GeneralDerivation

section ExtendFractionRing

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]

/-- A `k`-derivation on a domain `R` extends to `FractionRing R` via the quotient rule. -/
theorem exists_extendDerivationToFractionRing (D : Derivation k R R) :
    ∃ D' : Derivation k (FractionRing R) (FractionRing R),
      ∀ r : R, D' (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (D r) := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  let raw : R → nonZeroDivisors R → FractionRing R :=
    fun a b ↦ (ι (D a) * ι b.1 - ι a * ι (D b.1)) / (ι b.1 * ι b.1)
  have hraw : ∀ {a c : R} {b d : nonZeroDivisors R},
      Localization.r (nonZeroDivisors R) (a, b) (c, d) → raw a b = raw c d := by
    intro a c b d hrel
    rw [Localization.r_iff_exists] at hrel
    obtain ⟨u, hu⟩ := hrel
    have habcd : d.1 * a = b.1 * c := mul_left_cancel₀ (nonZeroDivisors.ne_zero u.2) (by
      linear_combination hu)
    have hD := congrArg D habcd
    rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hD
    have hb0 : ι b.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero b.2)
    have hd0 : ι d.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero d.2)
    dsimp only [raw]
    rw [div_eq_div_iff (mul_ne_zero hb0 hb0) (mul_ne_zero hd0 hd0)]
    have h1 : ι d.1 * ι a = ι b.1 * ι c := by rw [← map_mul, ← map_mul, habcd]
    have h2 : ι d.1 * ι (D a) + ι a * ι (D d.1) = ι b.1 * ι (D c) + ι c * ι (D b.1) := by
      have := congrArg ι hD
      simpa only [map_add, map_mul] using this
    linear_combination ι b.1 * ι d.1 * h2 - (ι d.1 * ι (D b.1) + ι b.1 * ι (D d.1)) * h1
  let f : FractionRing R → FractionRing R :=
    fun x ↦ Localization.liftOn x raw hraw
  have hf_mk : ∀ (a : R) (b : nonZeroDivisors R),
      f (Localization.mk a b) = (ι (D a) * ι b.1 - ι a * ι (D b.1)) / (ι b.1 * ι b.1) :=
    fun a b ↦ Localization.liftOn_mk raw hraw a b
  have hf_add : ∀ x y : FractionRing R, f (x + y) = f x + f y := by
    intro x y
    induction x using Localization.induction_on with
    | H p =>
      induction y using Localization.induction_on with
      | H q =>
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        rw [Localization.add_mk, hf_mk, hf_mk, hf_mk]
        have hb0 : ι b.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero b.2)
        have hd0 : ι d.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero d.2)
        have hbd0 : ι (b * d).1 ≠ 0 := by
          rw [Submonoid.coe_mul, map_mul]
          exact mul_ne_zero hb0 hd0
        rw [div_add_div _ _ (mul_ne_zero hb0 hb0) (mul_ne_zero hd0 hd0),
          div_eq_div_iff (mul_ne_zero hbd0 hbd0)
            (mul_ne_zero (mul_ne_zero hb0 hb0) (mul_ne_zero hd0 hd0))]
        simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
        ring
  have hf_mul : ∀ x y : FractionRing R, f (x * y) = x * f y + y * f x := by
    intro x y
    induction x using Localization.induction_on with
    | H p =>
      induction y using Localization.induction_on with
      | H q =>
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        rw [Localization.mk_mul, hf_mk, hf_mk, hf_mk]
        have hb0 : ι b.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero b.2)
        have hd0 : ι d.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero d.2)
        have hbd0 : ι (b * d).1 ≠ 0 := by
          rw [Submonoid.coe_mul, map_mul]
          exact mul_ne_zero hb0 hd0
        have hmk1 : Localization.mk a b = ι a / ι b.1 := by
          rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
        have hmk2 : Localization.mk c d = ι c / ι d.1 := by
          rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
        rw [hmk1, hmk2]
        field_simp [hb0, hd0, hbd0]
        simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
        ring
  have hf_one : f 1 = 0 := by
    have h1 : (1 : FractionRing R) = Localization.mk 1 (1 : nonZeroDivisors R) := by
      rw [Localization.mk_one_eq_algebraMap, map_one]
    rw [h1, hf_mk, Submonoid.coe_one, D.map_one_eq_zero, map_zero, zero_mul, mul_zero, sub_self,
      zero_div]
  have hf_smul : ∀ (r : k) (x : FractionRing R), f (r • x) = r • f x := by
    intro r x
    have hmk : algebraMap k (FractionRing R) r =
        Localization.mk (algebraMap k R r) (1 : nonZeroDivisors R) := by
      rw [Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    have hfr : f (algebraMap k (FractionRing R) r) = 0 := by
      rw [hmk, hf_mk, Submonoid.coe_one, D.map_algebraMap, D.map_one_eq_zero, map_zero, zero_mul,
        mul_zero, sub_self, zero_div]
    rw [Algebra.smul_def, Algebra.smul_def, hf_mul, hfr, mul_zero, add_zero]
  refine ⟨{ toFun := f
            map_add' := hf_add
            map_smul' := hf_smul
            map_one_eq_zero' := hf_one
            leibniz' := fun x y ↦ by
              change f (x * y) = x * f y + y * f x
              exact hf_mul x y }, fun r ↦ ?_⟩
  rw [← Localization.mk_one_eq_algebraMap]
  change f (Localization.mk r (1 : nonZeroDivisors R)) = ι (D r)
  rw [hf_mk, Submonoid.coe_one, D.map_one_eq_zero, map_zero, map_one, mul_one, mul_zero, sub_zero,
    mul_one, div_one]

/-- The extension of a `k`-derivation on a domain `R` to `FractionRing R`. -/
def extendDerivationToFractionRing (D : Derivation k R R) :
    Derivation k (FractionRing R) (FractionRing R) :=
  (exists_extendDerivationToFractionRing D).choose

theorem extendDerivationToFractionRing_algebraMap (D : Derivation k R R) (r : R) :
    extendDerivationToFractionRing D (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing R) (D r) :=
  (exists_extendDerivationToFractionRing D).choose_spec r

end ExtendFractionRing

section JacobianNonvanishing

variable {σ : Type v} {k : Type u} [Fintype σ] [DecidableEq σ] [Field k]

/-- If the Jacobian determinant of `Y` vanishes, there is a nonzero `k`-derivation on `k[σ]`
vanishing on `aeval Y (k[σ])`. -/
theorem exists_derivation_vanishing_on_aeval_of_det_eq_zero {Y : σ → MvPolynomial σ k}
    (hJ : (jacobianMatrix Y).det = 0) :
    ∃ D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k),
      (∃ j, D (X j) ≠ 0) ∧ ∀ P : MvPolynomial σ k, D (aeval Y P) = 0 := by
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hJ
  let D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
    { toFun := fun P ↦ ∑ j : σ, v j * pderiv j P
      map_add' := fun P Q ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r P ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(pderiv j).map_smul, mul_smul_comm]
      map_one_eq_zero' := by simp
      leibniz' := fun P Q ↦ by
        change ∑ j : σ, v j * pderiv j (P * Q) =
          P * ∑ j : σ, v j * pderiv j Q + Q * ∑ j : σ, v j * pderiv j P
        simp only [pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring }
  refine ⟨D, ?_, fun P ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    refine ⟨j, ?_⟩
    have hDX : D (X j) = v j := by
      change ∑ i : σ, v i * pderiv i (X j) = v j
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [pderiv_X, hbj.symm]
      · simp
    rwa [hDX]
  · change ∑ j : σ, v j * pderiv j (aeval Y P) = 0
    simp only [pderiv_aeval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ j, pderiv j (Y i) * v j = 0 := congrFun hmul i
    calc
      ∑ j, v j * (aeval Y (pderiv i P) * pderiv j (Y i))
          = aeval Y (pderiv i P) * ∑ j, pderiv j (Y i) * v j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hi, mul_zero]

/-- Algebraic criterion for `(jacobianMatrix Y).det ≠ 0` in characteristic zero.
If `Y` factors locally through a `k`-algebra `B` generated by a base subalgebra `A` and a unit
`u` such that `A` lies in the fraction field of `aeval Y (R)` and some variable `X a` pulls back
to `α * u ^ m` with `α ∈ Aˣ` and `m ≠ 0`, then `det (jacobianMatrix Y) ≠ 0`. -/
theorem det_jacobianMatrix_ne_zero_of_local_factorization [CharZero k]
    {Y : σ → MvPolynomial σ k}
    {A B : Type w} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (iA : A →ₐ[k] B) (f : MvPolynomial σ k →ₐ[k] B)
    (g : B →ₐ[k] FractionRing (MvPolynomial σ k))
    (u : Bˣ) (α : Aˣ) (a : σ) {m : ℤ} (hm : m ≠ 0)
    (hcomp : g.comp f =
      (IsScalarTower.toAlgHom k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))).comp (aeval Y))
    (hrange : ∀ j : σ, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X j) ∈
      Set.range g)
    (hgen : Algebra.adjoin k (Set.range iA ∪ {(u : B), ((u⁻¹ : Bˣ) : B)}) = ⊤)
    (hA : ∀ x : A, ∃ p q : MvPolynomial σ k, f q * iA x = f p ∧ g (f q) ≠ 0)
    (hfiber : f (X a) = iA α * ((u ^ m : Bˣ) : B)) :
    (jacobianMatrix Y).det ≠ 0 := by
  intro hJ
  obtain ⟨D₀, ⟨j₀, hj₀⟩, hD₀⟩ := exists_derivation_vanishing_on_aeval_of_det_eq_zero hJ
  let D := extendDerivationToFractionRing D₀
  have hD_aeval : ∀ P : MvPolynomial σ k, D (g (f P)) = 0 := by
    intro P
    have h1 : g (f P) = algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (aeval Y P) :=
      AlgHom.congr_fun hcomp P
    rw [h1, extendDerivationToFractionRing_algebraMap, hD₀ P, map_zero]
  have hD_A : ∀ x : A, D (g (iA x)) = 0 := by
    intro x
    obtain ⟨p, q, hpq, hq0⟩ := hA x
    have h1 : g (f q) * g (iA x) = g (f p) := by rw [← map_mul, hpq]
    have h2 := congrArg D h1
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hD_aeval q, hD_aeval p, mul_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hq0
  let gu : (FractionRing (MvPolynomial σ k))ˣ := Units.map g.toMonoidHom u
  have hD_u : D (g (u : B)) = 0 := by
    have h1 : g (f (X a)) = g (iA α) * ((gu ^ m : (FractionRing (MvPolynomial σ k))ˣ) : _) := by
      rw [hfiber, map_mul]
      congr 1
      rw [show g ((u ^ m : Bˣ) : B) = ((Units.map g.toMonoidHom (u ^ m) : _) : _) from rfl,
        map_zpow]
    have h2 := congrArg D h1
    rw [hD_aeval (X a), D.leibniz, smul_eq_mul, smul_eq_mul, hD_A α, mul_zero, add_zero,
      derivation_zpow_unit D gu m] at h2
    have hα0 : g (iA α) ≠ 0 := ((α.isUnit.map iA).map g).ne_zero
    have hm0 : (m : FractionRing (MvPolynomial σ k)) ≠ 0 := by
      rw [← map_intCast (algebraMap k (FractionRing (MvPolynomial σ k)))]
      exact (map_ne_zero_iff _ (algebraMap k _).injective).mpr (Int.cast_ne_zero.mpr hm)
    have hupow0 : ((gu ^ (m - 1) : (FractionRing (MvPolynomial σ k))ˣ) :
        FractionRing (MvPolynomial σ k)) ≠ 0 := (gu ^ (m - 1)).ne_zero
    have hprod : g (iA α) * ((m : FractionRing (MvPolynomial σ k)) *
        ((gu ^ (m - 1) : (FractionRing (MvPolynomial σ k))ˣ) : _)) * D (gu : _) = 0 := by
      linear_combination -h2
    have hcoeff : g (iA α) * ((m : FractionRing (MvPolynomial σ k)) *
        ((gu ^ (m - 1) : (FractionRing (MvPolynomial σ k))ˣ) : _)) ≠ 0 :=
      mul_ne_zero hα0 (mul_ne_zero hm0 hupow0)
    exact (mul_eq_zero.mp hprod).resolve_left hcoeff
  have hD_uinv : D (g ((u⁻¹ : Bˣ) : B)) = 0 := by
    have h1 : g (u : B) * g ((u⁻¹ : Bˣ) : B) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h2 := congrArg D h1
    rw [D.leibniz, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hD_u, mul_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (u.isUnit.map g).ne_zero
  have hD_all : ∀ b : B, D (g b) = 0 := by
    have hle : (⊤ : Subalgebra k B) ≤ (derivationConstSubalgebra D).comap g := by
      rw [← hgen, Algebra.adjoin_le_iff]
      rintro b (⟨x, rfl⟩ | rfl | rfl)
      · exact hD_A x
      · exact hD_u
      · exact hD_uinv
    intro b
    exact hle trivial
  obtain ⟨b₀, hb₀⟩ := hrange j₀
  have hzero : D (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X j₀)) = 0 := by
    rw [← hb₀]
    exact hD_all b₀
  rw [extendDerivationToFractionRing_algebraMap] at hzero
  exact hj₀ (IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    (hzero.trans (map_zero _).symm))

end JacobianNonvanishing

end DerivationCriterion

/-! ### Combined bridge to `Jacobian.lean` -/

section Bridge

variable {σ : Type v} {k : Type u} [Fintype σ] [DecidableEq σ] [Field k]

/-- Combining the primitive lift, exponent congruence, Jacobian nonvanishing, and
`LaurentCancellation.mapDegree_eq_one_and_exponent_eq_one` yields `r ≡ ε [ZMOD ℓ]`. -/
theorem congruence_of_lift_and_jacobian {F : MvPolynomial σ k} {ℓ : ℕ}
    (hF : Prime F) (hℓ : F.IsHomogeneous ℓ) (hn : Fintype.card σ < ℓ)
    (hgrad : GradientZeroOnlyAtOrigin F)
    {Y : σ → MvPolynomial σ k} {c : kˣ} {ε a r : ℤ} {q : ℕ}
    (hprim : ¬ ∀ i, F ∣ Y i) (hq : 0 < q) (hcong : ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)])
    (hpoly : aeval Y F = C ((c ^ a : kˣ) : k) * F ^ q)
    (hJ : (jacobianMatrix Y).det ≠ 0) :
    r ≡ ε [ZMOD (ℓ : ℤ)] := by
  have ⟨_, hq1⟩ := mapDegree_eq_one_and_exponent_eq_one hF hℓ hn hgrad hprim (c ^ a).ne_zero hq
    hpoly hJ
  simpa [hq1] using hcong

end Bridge

/-! ### Scheme-level lift from an abstract isomorphism `D(F) ≅ (𝒪(-r))ˣ` -/

section SchemeConnection

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
open scoped LaurentPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- The family of units `c ^ (-ε * t) * s ^ (ε * t) * y` on `(𝒪(-r))ˣ`, with transition cocycle
of `𝒪(-1)`. -/
def scaledBezoutUnits (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1) (c : ℂˣ) (ε t : ℤ) :
    TwistUnits hF (-1) (puncturedTwist hF (-r)) where
  unit i :=
    unitsMap (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f i))
        (overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)) *
      (bezoutUnits hF hab).unit i
  change i j W k s t' hs ht' := by
    let uGlob := overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)
    have h1 : unitsMap (pullback.lift k s hs)
        (unitsMap (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f i)) uGlob) =
        unitsMap k uGlob :=
      (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_fst _ _ _) _)
    have h2 : unitsMap (pullback.lift k t' ht')
        (unitsMap (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f j)) uGlob) =
        unitsMap k uGlob :=
      (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_fst _ _ _) _)
    rw [map_mul (unitsMap (pullback.lift k s hs)), map_mul (unitsMap (pullback.lift k t' ht')),
      h1, h2, (bezoutUnits hF hab).change i j k s t' hs ht']
    rw [mul_left_comm]

/-- The scaled Bezout morphism `w ↦ c ^ (-ε * t) * y * s ^ (ε * t)` from `(𝒪(-r))ˣ` to
`(𝒪(-1))ˣ` over `D₊(F)`. -/
def scaledBezoutHom (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1) (c : ℂˣ) (ε t : ℤ) :
    puncturedTwist hF (-r) ⟶ puncturedTwist hF (-1) :=
  (puncturedTwistEquiv hF (-1) _).symm (scaledBezoutUnits hF hab c ε t)

/-- The scaled Bezout morphism into the affine cone `D(F)`, over `D₊(F)`. -/
def scaledBezoutConeHom (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ : 0 < ℓ) {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1) (c : ℂˣ) (ε t : ℤ) :
    puncturedTwist hF (-r) ⟶ coneOver hF hℓ :=
  scaledBezoutHom hF hab c ε t ≫ (coneIso hF hℓ).inv

/-- Coordinate of `scaledBezoutHom` in frame `i`. -/
theorem scaledBezoutHom_coord (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1) (c : ℂˣ) (ε t : ℤ) (i : Fin (κ + 1))
    {W : Scheme.{0}} (k : W ⟶ (puncturedTwist hF (-r)).left) (s : W ⟶ (frameCover F).X i)
    (h : k ≫ (puncturedTwist hF (-r)).hom = s ≫ (frameCover F).f i) :
    puncturedTwistCoord hF (-1) i (k ≫ (scaledBezoutHom hF hab c ε t).left) s
        (twist_point_hom (scaledBezoutHom hF hab c ε t) i h) =
      unitsMap k (overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)) *
        puncturedTwistCoord hF (-1) i (k ≫ (bezoutHom hF hab).left) s
          (twist_point_hom (bezoutHom hF hab) i h) := by
  refine (lineCoord_ofUnitSections (twist_isLineTransition hF (-1))
    (scaledBezoutUnits hF hab c ε t) i k s h).trans ?_
  dsimp only [UnitSections.at, scaledBezoutUnits]
  rw [map_mul (unitsMap (pullback.lift k s h))]
  congr 1
  · exact (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_fst _ _ _) _)
  · exact (lineCoord_ofUnitSections (twist_isLineTransition hF (-1))
      (bezoutUnits hF hab) i k s h).symm

/-- The standard Laurent chart `Spec A[T, T⁻¹] ⟶ (𝒪(-r))ˣ` over `D₊(F * x a)`. -/
def liftTwistChart (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (r : ℤ) (a : Fin (κ + 1)) :
    Spec (laurentRing (.of (Away 𝒜 (frameDen F a)))) ⟶ (puncturedTwist hF (-r)).left :=
  let A : CommRingCat.{0} := .of (Away 𝒜 (frameDen F a))
  let eA : Spec A ≅ (frameCover F).X a :=
    (Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)).symm
  unitPoint (twistTrivialization hF (-r) a) (laurentFst A ≫ eA.hom) (laurentUnit A)

private theorem laurent_adjoin_eq_top {A : Type*} [CommRing A] [Algebra ℂ A]
    (iA : A →ₐ[ℂ] A[T;T⁻¹]) (hiA : ∀ a, iA a = LaurentPolynomial.C a) :
    Algebra.adjoin ℂ
      (Set.range iA ∪
        {((tUnit A : A[T;T⁻¹]ˣ) : A[T;T⁻¹]), (((tUnit A)⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹])}) = ⊤ := by
  let S := Algebra.adjoin ℂ (Set.range iA ∪
    {((tUnit A : A[T;T⁻¹]ˣ) : A[T;T⁻¹]), (((tUnit A)⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹])})
  rw [eq_top_iff]
  suffices ∀ p : A[T;T⁻¹], p ∈ S from fun p _ ↦ this p
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    have hC : (LaurentPolynomial.C a : A[T;T⁻¹]) ∈ S :=
      Algebra.subset_adjoin (Or.inl ⟨a, hiA a⟩)
    have hT : (LaurentPolynomial.T 1 : A[T;T⁻¹]) ∈ S :=
      Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    have hTinv : (LaurentPolynomial.T (-1) : A[T;T⁻¹]) ∈ S :=
      Algebra.subset_adjoin (Or.inr (Or.inr rfl))
    have hTn : (LaurentPolynomial.T n : A[T;T⁻¹]) ∈ S := by
      cases n with
      | ofNat m =>
        have : (LaurentPolynomial.T (Int.ofNat m) : A[T;T⁻¹]) =
            (LaurentPolynomial.T 1 : A[T;T⁻¹]) ^ m := by
          rw [LaurentPolynomial.T_pow, mul_one, Int.ofNat_eq_natCast]
        rw [this]
        exact Subalgebra.pow_mem S hT m
      | negSucc m =>
        have : (LaurentPolynomial.T (Int.negSucc m) : A[T;T⁻¹]) =
            (LaurentPolynomial.T (-1) : A[T;T⁻¹]) ^ (m + 1) := by
          rw [LaurentPolynomial.T_pow]
          congr 1
          omega
        rw [this]
        exact Subalgebra.pow_mem S hTinv (m + 1)
    exact Subalgebra.mul_mem S hC hTn
  | add p q hp hq => exact Subalgebra.add_mem S hp hq

private theorem awayMap_constAway (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) (z : ℂ) :
    awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (constAway F z) =
      constAway (frameDen F a) z := by
  have h1 : constAway F z =
      Away.mk 𝒜 hF 0 (MvPolynomial.C z) (by simp) := by
    rw [ext_iff_val, constAway_val, Away.val_mk]
    exact (Localization.mk_one_eq_algebraMap _).symm
  rw [h1, awayMap_mk, ext_iff_val, Away.val_mk, constAway_val]
  simp only [pow_zero, mul_one]
  exact Localization.mk_one_eq_algebraMap (M := Submonoid.powers (frameDen F a)) (MvPolynomial.C z)

private theorem eval_normalizedCoord_mul_away_mk
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (a : Fin (κ + 1)) (d : ℕ) {p : MvPolynomial (Fin (κ + 1)) ℂ}
    (hp : p ∈ 𝒜 (d • (ℓ + 1))) :
    MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) (frameDen F a ^ d) *
        Away.mk 𝒜 (frameDen_mem hF a) d p hp =
      MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) p := by
  have hq : frameDen F a ^ d ∈ 𝒜 (d • (ℓ + 1)) := by
    rw [smul_eq_mul, mul_comm]
    exact (frameDen_mem hF a).pow d
  rw [ext_iff_val, val_mul, eval_normalizedCoord hF a hq, eval_normalizedCoord hF a hp,
    Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one]
  ring

/-- Lifting a basic open neighborhood of the generic point of `D(F)` along `φ` into a standard
Laurent chart of `(𝒪(-r))ˣ`. -/
private theorem exists_generic_chart_lift
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hFp : Prime F) (r : ℤ) (φ : cone F ≅ (puncturedTwist hF (-r)).left) :
    ∃ (a : Fin (κ + 1)) (s : Localization.Away F) (_ : s ≠ 0)
      (ψ : Spec (.of (Localization.Away s)) ⟶
        Spec (laurentRing (.of (Away 𝒜 (frameDen F a))))),
      ψ ≫ liftTwistChart hF r a =
        Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s))) ≫ φ.hom := by
  have : IsDomain (Localization.Away F) :=
    IsLocalization.Away.isDomain (S := Localization.Away F) hFp.ne_zero
  let η : cone F := ⟨⊥, Ideal.isPrime_bot⟩
  let 𝒰 := (frameCover F).pullback₁ (puncturedTwist hF (-r)).hom
  obtain ⟨a, x₀, hx₀⟩ := Scheme.Cover.exists_eq 𝒰 (φ.hom.base η)
  let a' : Fin (κ + 1) := a
  have : IsOpenImmersion ((frameCover F).f a') :=
    inferInstanceAs (IsOpenImmersion ((projSpace κ).homOfLE (frameOpen_le F a')))
  let f_open : pullback (puncturedTwist hF (-r)).hom ((frameCover F).f a') ⟶ cone F :=
    pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a') ≫ φ.inv
  have : IsOpenImmersion f_open := IsOpenImmersion.comp _ φ.inv
  have hopen : IsOpen (Set.range f_open.base) := f_open.isOpenEmbedding.isOpen_range
  have hη_mem : η ∈ Set.range f_open.base := by
    refine ⟨x₀, ?_⟩
    change φ.inv.base ((𝒰.f a).base x₀) = η
    rw [hx₀]
    change (φ.hom ≫ φ.inv).base η = η
    rw [φ.hom_inv_id]
    rfl
  obtain ⟨U, ⟨s, rfl⟩, hηU, hUsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen η hη_mem
  have hs0 : s ≠ 0 := by
    intro h0
    have : s ∉ (⊥ : Ideal (Localization.Away F)) := hηU
    rw [h0] at this
    exact this (Submodule.zero_mem _)
  let j : Spec (.of (Localization.Away s)) ⟶ cone F :=
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away F) (Localization.Away s)))
  have hj_range : Set.range j.base ⊆ Set.range f_open.base := by
    rintro _ ⟨q, rfl⟩
    apply hUsub
    change s ∉ (PrimeSpectrum.comap (algebraMap (Localization.Away F) (Localization.Away s)) q).asIdeal
    intro hs_mem
    have hunit : IsUnit (algebraMap (Localization.Away F) (Localization.Away s) s) :=
      IsLocalization.Away.algebraMap_isUnit s
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hs_mem hunit)
  let lift_j : Spec (.of (Localization.Away s)) ⟶
      pullback (puncturedTwist hF (-r)).hom ((frameCover F).f a') :=
    IsOpenImmersion.lift f_open j hj_range
  have hlift : lift_j ≫ pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a') =
      j ≫ φ.hom := by
    have h1 : lift_j ≫ f_open = j := IsOpenImmersion.lift_fac f_open j hj_range
    calc
      lift_j ≫ pullback.fst _ _
          = (lift_j ≫ pullback.fst _ _ ≫ φ.inv) ≫ φ.hom := by
            rw [Category.assoc, Category.assoc, φ.inv_hom_id, Category.comp_id]
      _ = j ≫ φ.hom := by rw [h1]
  let A : CommRingCat.{0} := .of (Away 𝒜 (frameDen F a'))
  let eA : Spec A ≅ (frameCover F).X a' :=
    (Proj.basicOpenIsoSpec 𝒜 (frameDen F a') (frameDen_mem hF a') (Nat.succ_pos ℓ)).symm
  let qChartInv : pullback (puncturedTwist hF (-r)).hom ((frameCover F).f a') ⟶
      Spec (laurentRing A) :=
    (laurentSpecEquiv _ A).symm
      (pullback.snd _ _ ≫ eA.inv,
        puncturedTwistCoord hF (-r) a' (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
  have hqInv : qChartInv ≫ liftTwistChart hF r a' =
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a') := by
    have hproj : qChartInv ≫ laurentFst A ≫ eA.hom = pullback.snd _ _ := by
      rw [← Category.assoc]
      have h1 : qChartInv ≫ laurentFst A = pullback.snd _ _ ≫ eA.inv :=
        congrArg Prod.fst ((laurentSpecEquiv _ A).apply_symm_apply _)
      rw [h1, Category.assoc, eA.inv_hom_id, Category.comp_id]
    have hunit : unitsMap qChartInv (laurentUnit A) =
        puncturedTwistCoord hF (-r) a' (pullback.fst _ _) (pullback.snd _ _) pullback.condition :=
      congrArg Prod.snd ((laurentSpecEquiv _ A).apply_symm_apply _)
    have hqhom : (qChartInv ≫ liftTwistChart hF r a') ≫ (puncturedTwist hF (-r)).hom =
        pullback.snd _ _ ≫ (frameCover F).f a' := by
      dsimp only [liftTwistChart]
      rw [Category.assoc, unitPoint_hom, ← Category.assoc, hproj]
    refine lineCoord_injective (twistTrivialization hF (-r) a') (hp := hqhom)
      (hq := pullback.condition) ?_
    refine (lineCoord_congr _ (comp_unitPoint _ qChartInv _ _) hproj.symm hqhom
      (unitPoint_hom _ _ _)).trans ?_
    rw [lineCoord_unitPoint, hunit]
    exact lineCoord_congr _ rfl rfl _ _
  refine ⟨a', s, hs0, lift_j ≫ qChartInv, ?_⟩
  rw [Category.assoc, hqInv]
  exact hlift

/-- On `D(F)`, the composition `φ ≫ scaledBezoutConeHom` equals the polynomial endomorphism `Y`. -/
private theorem scaledBezoutConeHom_eq_polyConeHom
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ : 0 < ℓ) {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1)
    {c : ℂˣ} {ε t : ℤ} {q : ℕ} {Y : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ}
    (φ : cone F ≅ (puncturedTwist hF (-r)).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      conePull (𝟙 (cone F)) (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C z)))
    (hφuGlob : unitsMap φ.hom
        (overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)) =
      coneFUnit F ^ t)
    (hY : ∀ i, algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) (Y i) =
      ((awayLocUnit F (Localization.Away F) ^ t : (Localization.Away F)ˣ) : Localization.Away F) *
        ((Scheme.ΓSpecIso (.of (Localization.Away F))).hom.hom
          (coneCoord (φ.hom ≫ (bezoutConeHom hF hℓ hab).left) i)))
    (hpoly : MvPolynomial.aeval Y F = MvPolynomial.C ((c ^ a : ℂˣ) : ℂ) * F ^ q) :
    let Y_cone_ring : Localization.Away F →+* Localization.Away F :=
      IsLocalization.Away.lift F
        (g := (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)).comp
          (MvPolynomial.aeval Y).toRingHom)
        (show IsUnit (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
            (Localization.Away F) (MvPolynomial.aeval Y F)) by
          rw [hpoly, map_mul, map_pow]
          exact ((c ^ a).isUnit.map MvPolynomial.C |>.map _).mul
            ((IsLocalization.Away.algebraMap_isUnit F).pow q))
    φ.hom ≫ (scaledBezoutConeHom hF hℓ hab c ε t).left =
      Spec.map (CommRingCat.ofHom Y_cone_ring) := by
  intro Y_cone_ring
  let Y_cone : cone F ⟶ cone F := Spec.map (CommRingCat.ofHom Y_cone_ring)
  let γInv : Localization.Away F →+* Γ(cone F, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
  let γHom : Γ(cone F, ⊤) →+* Localization.Away F :=
    (Scheme.ΓSpecIso (.of (Localization.Away F))).hom.hom
  have hγ_hom_inv : ∀ x, γInv (γHom x) = x := fun x ↦
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Localization.Away F))).hom_inv_id x
  have hconePull_id : conePull (𝟙 (cone F)) = γInv := by
    ext x
    change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫
      Scheme.Hom.appTop (𝟙 (cone F))).hom x = _
    rw [Scheme.Hom.id_appTop, Category.comp_id]
  have hY_cone_pull : ∀ G : MvPolynomial (Fin (κ + 1)) ℂ,
      conePull Y_cone (algebraMap _ _ G) =
        γInv (algebraMap _ _ (MvPolynomial.aeval Y G)) := by
    intro G
    change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫ Y_cone.appTop).hom _ = _
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change γInv (Y_cone_ring (algebraMap _ _ G)) = _
    rw [IsLocalization.Away.lift_eq]
    rfl
  let sLeft : (puncturedTwist hF (-r)).left ⟶ cone F :=
    (scaledBezoutConeHom hF hℓ hab c ε t).left
  let bLeft : (puncturedTwist hF (-r)).left ⟶ cone F :=
    (bezoutConeHom hF hℓ hab).left
  let uGlob : Γ((puncturedTwist hF (-r)).left, ⊤)ˣ :=
    overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)
  change φ.hom ≫ sLeft = Y_cone
  let 𝒱 := (frameCover F).pullback₁ (φ.hom ≫ (puncturedTwist hF (-r)).hom)
  refine Scheme.Cover.hom_ext 𝒱 _ _ fun i ↦ ?_
  let i' : Fin (κ + 1) := i
  let pi : pullback (φ.hom ≫ (puncturedTwist hF (-r)).hom) ((frameCover F).f i') ⟶ cone F :=
    pullback.fst (φ.hom ≫ (puncturedTwist hF (-r)).hom) ((frameCover F).f i')
  let ti : pullback (φ.hom ≫ (puncturedTwist hF (-r)).hom) ((frameCover F).f i') ⟶
      (frameCover F).X i' :=
    pullback.snd (φ.hom ≫ (puncturedTwist hF (-r)).hom) ((frameCover F).f i')
  have hpi : (pi ≫ φ.hom) ≫ (puncturedTwist hF (-r)).hom = ti ≫ (frameCover F).f i' := by
    rw [Category.assoc, pullback.condition]
  change pi ≫ φ.hom ≫ sLeft = pi ≫ Y_cone
  apply conePull_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers F) (MvPolynomial.ringHom_ext ?_ ?_)
  · intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, conePull_comp pi (φ.hom ≫ sLeft),
      conePull_comp pi Y_cone, RingHom.comp_apply, RingHom.comp_apply, hY_cone_pull,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hconePull_id, ← hφℂ z,
      conePull_comp φ.hom sLeft, RingHom.comp_apply, conePull_C hF hℓ sLeft z,
      show sLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
        Over.w (scaledBezoutConeHom hF hℓ hab c ε t)]
  · intro j
    have hproj_s : (pi ≫ φ.hom ≫ sLeft) ≫ coneProj hF hℓ = ti ≫ (frameCover F).f i' := by
      rw [Category.assoc, Category.assoc,
        show sLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
          Over.w (scaledBezoutConeHom hF hℓ hab c ε t),
        ← Category.assoc, hpi]
    have hproj_b : (pi ≫ φ.hom ≫ bLeft) ≫ coneProj hF hℓ = ti ≫ (frameCover F).f i' := by
      rw [Category.assoc, Category.assoc,
        show bLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
          Over.w (bezoutConeHom hF hℓ hab),
        ← Category.assoc, hpi]
    have hcoord_s : coneCoord (pi ≫ φ.hom ≫ sLeft) i' =
        (unitsMap (pi ≫ φ.hom) uGlob :
            Γ(pullback (φ.hom ≫ (puncturedTwist hF (-r)).hom) ((frameCover F).f i'), ⊤)) *
          coneCoord (pi ≫ φ.hom ≫ bLeft) i' := by
      have hs1 := coneHom_coord hF hℓ i' _ ti hproj_s
      have hb1 := coneHom_coord hF hℓ i' _ ti hproj_b
      have hids : (pi ≫ φ.hom ≫ sLeft) ≫ (coneHom hF hℓ).left =
          (pi ≫ φ.hom) ≫ (scaledBezoutHom hF hab c ε t).left := by
        change (pi ≫ φ.hom ≫ (scaledBezoutHom hF hab c ε t).left ≫ (coneIso hF hℓ).inv.left) ≫
            (coneIso hF hℓ).hom.left = _
        rw [Category.assoc, Category.assoc, Category.assoc, ← Over.comp_left, Iso.inv_hom_id,
          Over.id_left, Category.comp_id, Category.assoc]
      have hidb : (pi ≫ φ.hom ≫ bLeft) ≫ (coneHom hF hℓ).left =
          (pi ≫ φ.hom) ≫ (bezoutHom hF hab).left := by
        change (pi ≫ φ.hom ≫ (bezoutHom hF hab).left ≫ (coneIso hF hℓ).inv.left) ≫
            (coneIso hF hℓ).hom.left = _
        rw [Category.assoc, Category.assoc, Category.assoc, ← Over.comp_left, Iso.inv_hom_id,
          Over.id_left, Category.comp_id, Category.assoc]
      rw [← hs1, ← hb1]
      have hsc := scaledBezoutHom_coord hF hab c ε t i' (pi ≫ φ.hom) ti hpi
      have hval := congrArg Units.val hsc
      rw [Units.val_mul] at hval
      exact (congrArg Units.val (lineCoord_congr _ hids rfl _ _)).trans
        (hval.trans (congrArg (_ * ·) (congrArg Units.val (lineCoord_congr _ hidb.symm rfl _ _))))
    have hYc : coneCoord Y_cone j = γInv (algebraMap _ _ (Y j)) := by
      rw [coneCoord, hY_cone_pull, MvPolynomial.aeval_X]
    change coneCoord (pi ≫ φ.hom ≫ sLeft) j = coneCoord (pi ≫ Y_cone) j
    rw [coneCoord_eq hproj_s j, hcoord_s, mul_left_comm, ← coneCoord_eq hproj_b j,
      coneCoord_comp pi (φ.hom ≫ bLeft), coneCoord_comp pi Y_cone, hYc,
      unitsMap_comp, hφuGlob]
    change pi.appTop.hom ((coneFUnit F ^ t : Γ(cone F, ⊤)ˣ) : Γ(cone F, ⊤)) *
        pi.appTop.hom (coneCoord (φ.hom ≫ bLeft) j) =
      pi.appTop.hom (γInv (algebraMap _ _ (Y j)))
    rw [← map_mul]
    congr 1
    have hY_eq := congrArg γInv (hY j)
    rw [map_mul] at hY_eq
    refine Eq.trans ?_ hY_eq.symm
    congr 1
    · change ((specUnits (.of (Localization.Away F))).symm (awayUnit F) ^ t : Γ(cone F, ⊤)ˣ).val = _
      rw [← map_zpow]
      rfl
    · exact (hγ_hom_inv (coneCoord (φ.hom ≫ bLeft) j)).symm

private theorem piecePull_laurentChart
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (a_idx : Fin (κ + 1)) :
    let A := Away 𝒜 (frameDen F a_idx)
    let AC : CommRingCat.{0} := .of A
    let BC : CommRingCat.{0} := laurentRing AC
    let eA : Spec AC ≅ (frameOpen F a_idx).toScheme :=
      (Proj.basicOpenIsoSpec 𝒜 (frameDen F a_idx) (frameDen_mem hF a_idx) (Nat.succ_pos ℓ)).symm
    ((Scheme.ΓSpecIso BC).hom.hom.comp (piecePull (laurentFst AC ≫ eA.hom))) =
      (LaurentPolynomial.C : A →+* A[T;T⁻¹]) := by
  intro A AC BC eA
  let ψChart : Spec BC ⟶ (frameOpen F a_idx).toScheme := laurentFst AC ≫ eA.hom
  have h1 : specHomEquiv (Spec BC) AC (ψChart ≫ eA.inv) =
      CommRingCat.ofHom (piecePull ψChart) := by
    have hfr : fractionHom (W := frameOpen F a_idx) (t := frameDen F a_idx) le_rfl =
        (Proj.awayToSection 𝒜 (frameDen F a_idx) ≫
          (Proj.basicOpen 𝒜 (frameDen F a_idx)).topIso.inv).hom := by
      refine congrArg CommRingCat.Hom.hom
        (congrArg (Proj.awayToSection 𝒜 (frameDen F a_idx) ≫ ·) ?_)
      refine (congrArg (· ≫ (Proj.basicOpen 𝒜 (frameDen F a_idx)).topIso.inv)
        ((projSpace κ).presheaf.map_id _)).trans (Category.id_comp _)
    have hinv : (Scheme.ΓSpecIso AC).inv ≫ eA.inv.appTop =
        CommRingCat.ofHom (fractionHom (W := frameOpen F a_idx) (t := frameDen F a_idx) le_rfl) := by
      rw [hfr]
      exact (Iso.inv_comp_eq _).mpr (Proj.basicOpenToSpec_app_top 𝒜 (frameDen F a_idx))
    change (Scheme.ΓSpecIso AC).inv ≫ (ψChart ≫ eA.inv).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, hinv]
    rfl
  have hψe : ψChart ≫ eA.inv = laurentFst AC := by
    dsimp only [ψChart]
    rw [Category.assoc, eA.hom_inv_id, Category.comp_id]
  rw [hψe] at h1
  have h2 : specHomEquiv (Spec BC) AC (laurentFst AC) =
      CommRingCat.ofHom (LaurentPolynomial.C : A →+* A[T;T⁻¹]) ≫ (Scheme.ΓSpecIso BC).inv := by
    change (Scheme.ΓSpecIso AC).inv ≫ (Spec.map (CommRingCat.ofHom LaurentPolynomial.C)).appTop = _
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h3 : CommRingCat.ofHom (piecePull ψChart) ≫ (Scheme.ΓSpecIso BC).hom =
      CommRingCat.ofHom (LaurentPolynomial.C : A →+* A[T;T⁻¹]) := by
    rw [← h1, h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom h3

private theorem away_lift_fractionRing_injective (hFp : Prime F) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away F) F
      (g := algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
        (FractionRing (MvPolynomial (Fin (κ + 1)) ℂ)))
      (IsUnit.mk0 (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
        (FractionRing (MvPolynomial (Fin (κ + 1)) ℂ)) F)
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hFp.ne_zero))) := by
  let R := MvPolynomial (Fin (κ + 1)) ℂ
  let K := FractionRing R
  let ιSK : Localization.Away F →+* K :=
    IsLocalization.Away.lift F (g := algebraMap R K) (IsUnit.mk0 (algebraMap R K F)
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hFp.ne_zero))
  intro x y hxy
  obtain ⟨n, a', ha'⟩ := IsLocalization.Away.surj F x
  obtain ⟨m, b', hb'⟩ := IsLocalization.Away.surj F y
  have h1 : algebraMap R K (a' * F ^ m) = algebraMap R K (b' * F ^ n) := by
    have hx' := congrArg ιSK ha'
    have hy' := congrArg ιSK hb'
    simp only [map_mul, map_pow, ιSK, IsLocalization.Away.lift_eq] at hx' hy'
    rw [map_mul, map_mul, map_pow, map_pow, ← hx', ← hy', hxy]
    ring
  have h2 : a' * F ^ m = b' * F ^ n := IsFractionRing.injective R K h1
  have h3 : x * algebraMap R (Localization.Away F) F ^ (n + m) =
      y * algebraMap R (Localization.Away F) F ^ (n + m) := by
    calc
      x * algebraMap R (Localization.Away F) F ^ (n + m)
          = (x * algebraMap R _ F ^ n) * algebraMap R _ F ^ m := by rw [pow_add]; ring
      _ = algebraMap R _ (a' * F ^ m) := by rw [ha', map_mul, map_pow]
      _ = algebraMap R _ (b' * F ^ n) := by rw [h2]
      _ = (y * algebraMap R _ F ^ m) * algebraMap R _ F ^ n := by rw [hb', map_mul, map_pow]
      _ = y * algebraMap R _ F ^ (n + m) := by rw [pow_add]; ring
  exact ((IsLocalization.Away.algebraMap_isUnit F).pow (n + m)).mul_right_cancel h3

private theorem chart_fiber_and_base
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ : 0 < ℓ) {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1)
    {c : ℂˣ} {ε t : ℤ} (hε : ε = 1 ∨ ε = -1)
    {q : ℕ} (hq_eq : (q : ℤ) = ε * a + (ℓ : ℤ) * t) (a_idx : Fin (κ + 1)) :
    let A := Away 𝒜 (frameDen F a_idx)
    let AC : CommRingCat.{0} := .of A
    let BC : CommRingCat.{0} := laurentRing AC
    let qChart : Spec BC ⟶ (puncturedTwist hF (-r)).left := liftTwistChart hF r a_idx
    let sLeft : (puncturedTwist hF (-r)).left ⟶ cone F :=
      (scaledBezoutConeHom hF hℓ hab c ε t).left
    let fRing : MvPolynomial (Fin (κ + 1)) ℂ →+* A[T;T⁻¹] :=
      ((Scheme.ΓSpecIso BC).hom.hom.comp (conePull (qChart ≫ sLeft))).comp
        (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F))
    let α : Aˣ := Units.map (constAway (frameDen F a_idx)).toMonoidHom (c ^ (-ε * t)) *
      frameF hF a_idx ^ (-b + r * (ε * t))
    fRing (MvPolynomial.X a_idx) = LaurentPolynomial.C (α : A) *
        (((tUnit A ^ (ε * (q : ℤ)) : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) ∧
      ∀ x : A, ∃ p q' : MvPolynomial (Fin (κ + 1)) ℂ,
        fRing q' * LaurentPolynomial.C x = fRing p ∧ IsUnit (fRing q') := by
  intro A AC BC qChart sLeft fRing α
  let eA : Spec AC ≅ (frameOpen F a_idx).toScheme :=
    (Proj.basicOpenIsoSpec 𝒜 (frameDen F a_idx) (frameDen_mem hF a_idx) (Nat.succ_pos ℓ)).symm
  let ψChart : Spec BC ⟶ (frameOpen F a_idx).toScheme := laurentFst AC ≫ eA.hom
  have hqChart_hom : qChart ≫ (puncturedTwist hF (-r)).hom = ψChart ≫ (frameCover F).f a_idx :=
    unitPoint_hom _ _ _
  have hpiece_chart := piecePull_laurentChart hF a_idx
  let m : ℤ := ε * (q : ℤ)
  have hm_eq : a + (ℓ : ℤ) * (ε * t) = m := by
    rcases hε with rfl | rfl <;> dsimp only [m] <;> linarith
  have hproj_q : (qChart ≫ sLeft) ≫ coneProj hF hℓ = ψChart ≫ (frameCover F).f a_idx := by
    rw [Category.assoc,
      show sLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
        Over.w (scaledBezoutConeHom hF hℓ hab c ε t),
      hqChart_hom]
  have hfiber : fRing (MvPolynomial.X a_idx) =
      LaurentPolynomial.C (α : A) * (((tUnit A ^ m : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) := by
    have hcoord_q := coneHom_coord hF hℓ a_idx (qChart ≫ sLeft) ψChart hproj_q
    have hid_q : (qChart ≫ sLeft) ≫ (coneHom hF hℓ).left =
        qChart ≫ (scaledBezoutHom hF hab c ε t).left := by
      change (qChart ≫ (scaledBezoutHom hF hab c ε t).left ≫ (coneIso hF hℓ).inv.left) ≫
          (coneIso hF hℓ).hom.left = _
      rw [Category.assoc, Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
        Category.comp_id]
    have hsc := scaledBezoutHom_coord hF hab c ε t a_idx qChart ψChart hqChart_hom
    have hbz := bezoutHom_coord hF hab a_idx qChart ψChart hqChart_hom
    have htw := unitsMap_twistUnit hF r a_idx qChart ψChart hqChart_hom
    have hq_unit : puncturedTwistCoord hF (-r) a_idx qChart ψChart hqChart_hom =
        laurentUnit AC :=
      lineCoord_unitPoint (twistTrivialization hF (-r) a_idx) _ _ _
    have heq_unit : specUnits BC (unitsMap ψChart (equationUnit hF a_idx)) =
        Units.map (LaurentPolynomial.C : A →+* A[T;T⁻¹]).toMonoidHom (frameF hF a_idx) := by
      ext1
      exact RingHom.congr_fun hpiece_chart (frameF hF a_idx : A)
    have hc_unit : specUnits BC (unitsMap qChart (overConst (puncturedTwist hF (-r))
        (c ^ (-ε * t)))) =
        Units.map (LaurentPolynomial.C : A →+* A[T;T⁻¹]).toMonoidHom
          (Units.map (constAway (frameDen F a_idx)).toMonoidHom (c ^ (-ε * t))) := by
      ext1
      change (Scheme.ΓSpecIso BC).hom.hom
        (basePull (qChart ≫ (puncturedTwist hF (-r)).hom)
          (constAway F ((c ^ (-ε * t) : ℂˣ) : ℂ))) = _
      rw [hqChart_hom, basePull_comp_f ψChart, awayMap_constAway hF]
      exact RingHom.congr_fun hpiece_chart _
    have hunit_eq :
        specUnits BC (puncturedTwistCoord hF (-1) a_idx
          (qChart ≫ (scaledBezoutHom hF hab c ε t).left) ψChart
          (twist_point_hom (scaledBezoutHom hF hab c ε t) a_idx hqChart_hom)) =
        Units.map (LaurentPolynomial.C : A →+* A[T;T⁻¹]).toMonoidHom α * tUnit A ^ m := by
      rw [hsc, hbz, map_mul (unitsMap qChart), map_zpow (unitsMap qChart), htw, hq_unit,
        map_mul (specUnits BC), map_mul (specUnits BC), map_zpow (specUnits BC),
        map_mul (specUnits BC), map_mul (specUnits BC), map_zpow (specUnits BC),
        map_zpow (specUnits BC), map_zpow (specUnits BC), map_zpow (specUnits BC),
        hc_unit]
      erw [heq_unit]
      have hlu : specUnits BC (laurentUnit AC) = tUnit A :=
        MulEquiv.apply_symm_apply (specUnits BC) (tUnit A)
      rw [hlu, mul_zpow, ← zpow_mul, ← zpow_mul]
      dsimp only [α]
      rw [map_mul, map_zpow, ← hm_eq, zpow_add, zpow_add, map_mul, map_zpow, map_zpow, map_zpow]
      apply Units.ext
      simp only [Units.val_mul]
      ring
    have hval := congrArg Units.val hunit_eq
    change (Scheme.ΓSpecIso BC).hom.hom (coneCoord (qChart ≫ sLeft) a_idx) = _
    rw [← hcoord_q]
    exact (congrArg (fun u : Γ(Spec BC, ⊤)ˣ ↦ (Scheme.ΓSpecIso BC).hom.hom (u : Γ(Spec BC, ⊤)))
      (lineCoord_congr _ hid_q rfl _ _)).trans hval
  refine ⟨hfiber, fun x ↦ ?_⟩
  obtain ⟨d, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (frameDen_mem hF a_idx) x
  refine ⟨p, frameDen F a_idx ^ d, ?_, ?_⟩
  · let zU : Γ(Spec BC, ⊤)ˣ := (isUnit_coneCoord hproj_q).unit
    have hpt : qChart ≫ sLeft = conePoint hF ψChart zU := by
      refine cone_hom_ext hF hℓ (hproj_q.trans (conePoint_proj hF hℓ _ _).symm) fun j ↦ ?_
      rw [coneCoord_conePoint, coneCoord_eq hproj_q j, mul_comm]
      rfl
    have hfeval : ∀ (n : ℕ) (G : MvPolynomial (Fin (κ + 1)) ℂ) (hG : G ∈ 𝒜 n),
        fRing G = ((Scheme.ΓSpecIso BC).hom.hom (zU : Γ(Spec BC, ⊤))) ^ n *
          LaurentPolynomial.C
            (MvPolynomial.eval₂ (constAway (frameDen F a_idx)) (normalizedCoord hF a_idx) G) := by
      intro n G hG
      change (Scheme.ΓSpecIso BC).hom.hom (conePull (qChart ≫ sLeft) (algebraMap _ _ G)) = _
      rw [hpt, conePull_conePoint, eval_smul_pointCol hF _ _ hG, map_mul, map_pow]
      congr 1
      exact RingHom.congr_fun hpiece_chart _
    have hq_mem : frameDen F a_idx ^ d ∈ 𝒜 (d • (ℓ + 1)) := by
      rw [smul_eq_mul, mul_comm]
      exact (frameDen_mem hF a_idx).pow d
    rw [hfeval _ _ hq_mem, hfeval _ _ hp, mul_assoc]
    congr 1
    rw [← map_mul, eval_normalizedCoord_mul_away_mk hF a_idx d hp]
  · have huF : IsUnit (fRing F) :=
      (isUnit_conePull (qChart ≫ sLeft)).map (Scheme.ΓSpecIso BC).hom.hom
    have huX : IsUnit (fRing (MvPolynomial.X a_idx)) := by
      rw [hfiber]
      exact (α.isUnit.map LaurentPolynomial.C).mul (tUnit A ^ m).isUnit
    change IsUnit (fRing ((F * MvPolynomial.X a_idx) ^ d))
    rw [map_pow, map_mul]
    exact (huF.mul huX).pow d

private theorem exists_chart_algHoms_for_jacobian
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ : 0 < ℓ) (hFp : Prime F) {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1)
    {c : ℂˣ} {ε t : ℤ} {Y : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ}
    (φ : cone F ≅ (puncturedTwist hF (-r)).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      conePull (𝟙 (cone F)) (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C z)))
    (Y_cone : cone F ⟶ cone F)
    (hY_cone_pull : ∀ G : MvPolynomial (Fin (κ + 1)) ℂ,
      conePull Y_cone (algebraMap _ _ G) =
        (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
          (algebraMap _ _ (MvPolynomial.aeval Y G)))
    (hscaled_eq : φ.hom ≫ (scaledBezoutConeHom hF hℓ hab c ε t).left = Y_cone)
    (a_idx : Fin (κ + 1)) (s : Localization.Away F) (hs0 : s ≠ 0)
    (ψ : Spec (.of (Localization.Away s)) ⟶
      Spec (laurentRing (.of (Away 𝒜 (frameDen F a_idx)))))
    (hψ : ψ ≫ liftTwistChart hF r a_idx =
      Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away F) (Localization.Away s))) ≫ φ.hom) :
    let R := MvPolynomial (Fin (κ + 1)) ℂ
    let K := FractionRing R
    let A := Away 𝒜 (frameDen F a_idx)
    let BC : CommRingCat.{0} := laurentRing (.of A)
    let _ : Algebra ℂ A := (constAway (frameDen F a_idx)).toAlgebra
    ∃ (f : R →ₐ[ℂ] A[T;T⁻¹]) (g : A[T;T⁻¹] →ₐ[ℂ] K),
      (∀ P : R, f P = ((Scheme.ΓSpecIso BC).hom.hom
        (conePull (liftTwistChart hF r a_idx ≫ (scaledBezoutConeHom hF hℓ hab c ε t).left)
          (algebraMap R (Localization.Away F) P)))) ∧
      g.comp f = (IsScalarTower.toAlgHom ℂ R K).comp (MvPolynomial.aeval Y) ∧
      ∀ j : Fin (κ + 1), algebraMap R K (MvPolynomial.X j) ∈ Set.range g := by
  intro R K A BC _
  let γInv : Localization.Away F →+* Γ(cone F, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
  have hconePull_id : conePull (𝟙 (cone F)) = γInv := by
    ext x
    change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫
      Scheme.Hom.appTop (𝟙 (cone F))).hom x = _
    rw [Scheme.Hom.id_appTop, Category.comp_id]
  have : IsDomain (Localization.Away F) :=
    IsLocalization.Away.isDomain (S := Localization.Away F) hFp.ne_zero
  let AC : CommRingCat.{0} := .of A
  let B := A[T;T⁻¹]
  let eA : Spec AC ≅ (frameOpen F a_idx).toScheme :=
    (Proj.basicOpenIsoSpec 𝒜 (frameDen F a_idx) (frameDen_mem hF a_idx) (Nat.succ_pos ℓ)).symm
  let ψChart : Spec BC ⟶ (frameOpen F a_idx).toScheme := laurentFst AC ≫ eA.hom
  let qChart : Spec BC ⟶ (puncturedTwist hF (-r)).left := liftTwistChart hF r a_idx
  let sLeft : (puncturedTwist hF (-r)).left ⟶ cone F :=
    (scaledBezoutConeHom hF hℓ hab c ε t).left
  have hqChart_hom : qChart ≫ (puncturedTwist hF (-r)).hom = ψChart ≫ (frameCover F).f a_idx :=
    unitPoint_hom _ _ _
  have hBC_hom_inv : ∀ x, (Scheme.ΓSpecIso BC).inv.hom ((Scheme.ΓSpecIso BC).hom.hom x) = x :=
    fun x ↦ ConcreteCategory.congr_hom (Scheme.ΓSpecIso BC).hom_inv_id x
  have hs_inv_hom : ∀ x, (Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom
      ((Scheme.ΓSpecIso (.of (Localization.Away s))).inv.hom x) = x :=
    fun x ↦ ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (.of (Localization.Away s))).inv_hom_id x
  have hpiece_chart := piecePull_laurentChart hF a_idx
  let fRing : R →+* B :=
    ((Scheme.ΓSpecIso BC).hom.hom.comp (conePull (qChart ≫ sLeft))).comp
      (algebraMap R (Localization.Away F))
  have hfRing_C : ∀ z : ℂ, fRing (MvPolynomial.C z) = algebraMap ℂ B z := by
    intro z
    change (Scheme.ΓSpecIso BC).hom.hom
      (conePull (qChart ≫ sLeft) (algebraMap R _ (MvPolynomial.C z))) =
      LaurentPolynomial.C (constAway (frameDen F a_idx) z)
    rw [conePull_C hF hℓ (qChart ≫ sLeft) z, Category.assoc,
      show sLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
        Over.w (scaledBezoutConeHom hF hℓ hab c ε t),
      hqChart_hom, basePull_comp_f, awayMap_constAway hF]
    exact RingHom.congr_fun hpiece_chart (constAway (frameDen F a_idx) z)
  let f : R →ₐ[ℂ] B := { fRing with commutes' := hfRing_C }
  let ιSK : Localization.Away F →+* K :=
    IsLocalization.Away.lift (S := Localization.Away F) F (g := algebraMap R K)
      (IsUnit.mk0 (algebraMap R K F)
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hFp.ne_zero))
  have hsK : IsUnit (ιSK s) :=
    IsUnit.mk0 (ιSK s) ((map_ne_zero_iff ιSK (away_lift_fractionRing_injective hFp)).mpr hs0)
  let ιsK : Localization.Away s →+* K :=
    IsLocalization.Away.lift (S := Localization.Away s) s (g := ιSK) hsK
  let ψRing : B →+* Localization.Away s :=
    ((Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom.comp
      ((Scheme.ΓSpecIso BC).inv ≫ ψ.appTop).hom)
  let gRing : B →+* K := ιsK.comp ψRing
  have hspecMap_s : ∀ x : Localization.Away F,
      (Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom
        ((Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s)))).appTop.hom (γInv x)) =
        algebraMap (Localization.Away F) (Localization.Away s) x := by
    intro x
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (algebraMap (Localization.Away F) (Localization.Away s)))) x
    exact (congrArg (Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom hnat.symm).trans
      (hs_inv_hom _)
  have hgRing_C : ∀ z : ℂ, gRing (algebraMap ℂ B z) = algebraMap ℂ K z := by
    intro z
    change ιsK ((Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom
      (ψ.appTop.hom ((Scheme.ΓSpecIso BC).inv.hom
        (LaurentPolynomial.C (constAway (frameDen F a_idx) z))))) = algebraMap ℂ K z
    have h1 : (Scheme.ΓSpecIso BC).inv.hom (LaurentPolynomial.C (constAway (frameDen F a_idx) z)) =
        piecePull ψChart (constAway (frameDen F a_idx) z) := by
      rw [← RingHom.congr_fun hpiece_chart (constAway (frameDen F a_idx) z)]
      exact hBC_hom_inv _
    rw [h1, ← awayMap_constAway hF a_idx z, ← basePull_comp_f ψChart, ← hqChart_hom]
    have h2 : ψ.appTop.hom (basePull (qChart ≫ (puncturedTwist hF (-r)).hom) (constAway F z)) =
        (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s)))).appTop.hom
          (φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z))) := by
      have hcomp := congrArg (fun m ↦ m.appTop.hom
        (basePull (puncturedTwist hF (-r)).hom (constAway F z))) hψ
      simpa only [basePull, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        using hcomp
    rw [h2, hφℂ z, hconePull_id, hspecMap_s]
    dsimp only [ιsK, ιSK]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  let g : B →ₐ[ℂ] K := { gRing with commutes' := hgRing_C }
  have hcomp : g.comp f = (IsScalarTower.toAlgHom ℂ R K).comp (MvPolynomial.aeval Y) := by
    ext j
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
    change ιsK ((Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom
      (ψ.appTop.hom ((Scheme.ΓSpecIso BC).inv.hom ((Scheme.ΓSpecIso BC).hom.hom
        (conePull (qChart ≫ sLeft) (algebraMap R _ (MvPolynomial.X j))))))) =
      algebraMap R K (Y j)
    rw [hBC_hom_inv]
    have hmor : ψ ≫ qChart ≫ sLeft =
        Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s))) ≫ Y_cone := by
      rw [← Category.assoc, hψ, Category.assoc]
      exact congrArg (_ ≫ ·) hscaled_eq
    have hpull : ψ.appTop.hom (conePull (qChart ≫ sLeft) (algebraMap R _ (MvPolynomial.X j))) =
        conePull (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s))) ≫ Y_cone)
          (algebraMap R _ (MvPolynomial.X j)) :=
      (RingHom.congr_fun (conePull_comp ψ (qChart ≫ sLeft)) _).symm.trans
        (congrArg (fun m ↦ conePull m (algebraMap R _ (MvPolynomial.X j))) hmor)
    rw [hpull, conePull_comp, RingHom.comp_apply, hY_cone_pull, MvPolynomial.aeval_X, hspecMap_s]
    dsimp only [ιsK, ιSK]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  have hrange : ∀ j : Fin (κ + 1), algebraMap R K (MvPolynomial.X j) ∈ Set.range g := by
    intro j
    refine ⟨(Scheme.ΓSpecIso BC).hom.hom (coneCoord (qChart ≫ φ.inv) j), ?_⟩
    change ιsK ((Scheme.ΓSpecIso (.of (Localization.Away s))).hom.hom
      (ψ.appTop.hom ((Scheme.ΓSpecIso BC).inv.hom ((Scheme.ΓSpecIso BC).hom.hom
        (coneCoord (qChart ≫ φ.inv) j))))) = algebraMap R K (MvPolynomial.X j)
    rw [hBC_hom_inv]
    have hmor_inv : ψ ≫ qChart ≫ φ.inv =
        Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s))) := by
      rw [← Category.assoc, hψ, Category.assoc, φ.hom_inv_id, Category.comp_id]
    have hpull_inv : ψ.appTop.hom (coneCoord (qChart ≫ φ.inv) j) =
        (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away F) (Localization.Away s)))).appTop.hom
          (γInv (algebraMap R (Localization.Away F) (MvPolynomial.X j))) :=
      (coneCoord_comp ψ (qChart ≫ φ.inv) j).symm.trans
        (congrArg (fun m ↦ coneCoord m j) hmor_inv)
    rw [hpull_inv, hspecMap_s]
    dsimp only [ιsK, ιSK]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  exact ⟨f, g, fun _ ↦ rfl, hcomp, hrange⟩

/-- Nonvanishing of `(jacobianMatrix Y).det` from the factorization of `Y` through
`scaledBezoutConeHom` and `φ` on a generic Laurent chart. -/
private theorem det_jacobianMatrix_ne_zero_of_cone_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ : 0 < ℓ) (hFp : Prime F) {r a b : ℤ} (hab : a * r + b * (ℓ : ℤ) = 1)
    {c : ℂˣ} {ε t : ℤ} (hε : ε = 1 ∨ ε = -1)
    {q : ℕ} (hq_eq : (q : ℤ) = ε * a + (ℓ : ℤ) * t) (hq_pos : 0 < q)
    {Y : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ}
    (φ : cone F ≅ (puncturedTwist hF (-r)).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      conePull (𝟙 (cone F)) (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C z)))
    (Y_cone : cone F ⟶ cone F)
    (hY_cone_pull : ∀ G : MvPolynomial (Fin (κ + 1)) ℂ,
      conePull Y_cone (algebraMap _ _ G) =
        (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
          (algebraMap _ _ (MvPolynomial.aeval Y G)))
    (hscaled_eq : φ.hom ≫ (scaledBezoutConeHom hF hℓ hab c ε t).left = Y_cone) :
    (jacobianMatrix Y).det ≠ 0 := by
  obtain ⟨a_idx, s, hs0, ψ, hψ⟩ := exists_generic_chart_lift hF hFp r φ
  let A := Away 𝒜 (frameDen F a_idx)
  let _ : Algebra ℂ A := (constAway (frameDen F a_idx)).toAlgebra
  let iA : A →ₐ[ℂ] A[T;T⁻¹] := { (LaurentPolynomial.C : A →+* A[T;T⁻¹]) with commutes' := fun _ ↦ rfl }
  obtain ⟨f, g, hf_eq, hcomp, hrange⟩ :=
    exists_chart_algHoms_for_jacobian hF hℓ hFp hab φ hφℂ Y_cone hY_cone_pull hscaled_eq
      a_idx s hs0 ψ hψ
  have hgen : Algebra.adjoin ℂ
      (Set.range iA ∪ {((tUnit A : A[T;T⁻¹]ˣ) : A[T;T⁻¹]),
        (((tUnit A)⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹])}) = ⊤ :=
    laurent_adjoin_eq_top iA (fun _ ↦ rfl)
  let m : ℤ := ε * (q : ℤ)
  have hm : m ≠ 0 := by
    rcases hε with rfl | rfl <;> omega
  let α : Aˣ := Units.map (constAway (frameDen F a_idx)).toMonoidHom (c ^ (-ε * t)) *
    frameF hF a_idx ^ (-b + r * (ε * t))
  obtain ⟨hfiber₀, hbase⟩ := chart_fiber_and_base hF hℓ hab hε hq_eq a_idx
  have hfiber : f (MvPolynomial.X a_idx) = iA α * (((tUnit A ^ m : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) :=
    (hf_eq (MvPolynomial.X a_idx)).trans hfiber₀
  have hA : ∀ x : A, ∃ p q' : MvPolynomial (Fin (κ + 1)) ℂ, f q' * iA x = f p ∧ g (f q') ≠ 0 := by
    intro x
    obtain ⟨p, q', hpq, huq⟩ := hbase x
    refine ⟨p, q', ?_, ?_⟩
    · rw [hf_eq q', hf_eq p]
      exact hpq
    · rw [hf_eq q']
      exact (huq.map g).ne_zero
  exact det_jacobianMatrix_ne_zero_of_local_factorization iA f g (tUnit A) α a_idx hm
    hcomp hrange hgen hA hfiber

/-- Main theorem of LC-30C: from an abstract `ℂ`-scheme isomorphism
`φ : D(F) ≅ (𝒪(-r))ˣ` (without assuming compatibility with the projection to `D₊(F)`),
there exists a primitive polynomial map `Y` with `F(Y) = C₀ * F ^ q`, `C₀ ≠ 0`, `q > 0`,
`q * r ≡ ε [ZMOD ℓ]` (`ε = ±1`), and `(jacobianMatrix Y).det ≠ 0`. -/
theorem exists_primitive_lift_of_cone_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ1 : 1 < ℓ) (hFp : Prime F)
    {r : ℤ} (hr : r ≠ 0) (hcop : IsCoprime r (ℓ : ℤ))
    (φ : cone F ≅ (puncturedTwist hF (-r)).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      conePull (𝟙 (cone F)) (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C z))) :
    ∃ (Y : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ) (C₀ : ℂ) (q : ℕ) (ε : ℤ),
      (¬ ∀ i, F ∣ Y i) ∧
      MvPolynomial.aeval Y F = MvPolynomial.C C₀ * F ^ q ∧
      C₀ ≠ 0 ∧
      0 < q ∧
      (ε = 1 ∨ ε = -1) ∧
      ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)] ∧
      (jacobianMatrix Y).det ≠ 0 := by
  have hℓ : 0 < ℓ := by omega
  obtain ⟨c, ε, hε, hφs⟩ := exists_unitsMap_twistUnit_eq_zpow_pm_one hF hℓ hFp hr hcop φ
  obtain ⟨a, b, hab⟩ := hcop
  let yCone : cone F ⟶ cone F := φ.hom ≫ (bezoutConeHom hF hℓ hab).left
  let γHom : Γ(cone F, ⊤) →+* Localization.Away F :=
    (Scheme.ΓSpecIso (.of (Localization.Away F))).hom.hom
  let γInv : Localization.Away F →+* Γ(cone F, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
  have hγ_inv_hom : ∀ x, γHom (γInv x) = x := fun x ↦
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Localization.Away F))).inv_hom_id x
  have hconePull_id : conePull (𝟙 (cone F)) = γInv := by
    ext x
    change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫
      Scheme.Hom.appTop (𝟙 (cone F))).hom x = _
    rw [Scheme.Hom.id_appTop, Category.comp_id]
  let yRing : Localization.Away F →+* Localization.Away F := γHom.comp (conePull yCone)
  have hyRing_C : ∀ z : ℂ, yRing (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _ (MvPolynomial.C z)) =
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _ (MvPolynomial.C z) := by
    intro z
    let bLeft : (puncturedTwist hF (-r)).left ⟶ cone F := (bezoutConeHom hF hℓ hab).left
    change γHom (conePull (φ.hom ≫ bLeft) _) = _
    rw [conePull_comp, RingHom.comp_apply, conePull_C hF hℓ bLeft z,
      show bLeft ≫ coneProj hF hℓ = (puncturedTwist hF (-r)).hom from
        Over.w (bezoutConeHom hF hℓ hab),
      hφℂ z, hconePull_id, hγ_inv_hom]
  let Z : Fin (κ + 1) → Localization.Away F :=
    fun i ↦ yRing (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _ (MvPolynomial.X i))
  have hyRing_aeval : ∀ G : MvPolynomial (Fin (κ + 1)) ℂ,
      yRing (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _ G) = MvPolynomial.aeval Z G := by
    intro G
    have h1 : yRing.comp (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)) =
        (MvPolynomial.aeval Z).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (κ + 1)) ℂ)
            (Localization.Away F), MvPolynomial.algebraMap_eq] using hyRing_C z
      · intro i
        simp [Z]
    exact RingHom.congr_fun h1 G
  have hFZ : MvPolynomial.aeval Z F =
      algebraMap ℂ (Localization.Away F) ((c ^ a : ℂˣ) : ℂ) *
        ((awayLocUnit F (Localization.Away F) ^ (ε * a) : (Localization.Away F)ˣ) :
          Localization.Away F) := by
    rw [← hyRing_aeval F]
    have hunit : unitsMap yCone (coneFUnit F) = coneConst F (c ^ a) * coneFUnit F ^ (ε * a) := by
      calc
        unitsMap (φ.hom ≫ (bezoutConeHom hF hℓ hab).left) (coneFUnit F)
            = unitsMap φ.hom (unitsMap (bezoutConeHom hF hℓ hab).left (coneFUnit F)) :=
              unitsMap_comp (Z := cone F) _ _ _
        _ = unitsMap φ.hom (twistUnit hF r ^ a) := by rw [unitsMap_bezoutConeHom_F hF hℓ hab]
        _ = (coneConst F c * coneFUnit F ^ ε) ^ a := by rw [map_zpow, hφs]
        _ = coneConst F (c ^ a) * coneFUnit F ^ (ε * a) := by
              rw [mul_zpow, ← map_zpow, ← zpow_mul]
    have hval : γHom ((unitsMap yCone (coneFUnit F) : Γ(cone F, ⊤)ˣ) : Γ(cone F, ⊤)) =
        algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
          (MvPolynomial.C ((c ^ a : ℂˣ) : ℂ)) *
        ((awayLocUnit F (Localization.Away F) ^ (ε * a) : (Localization.Away F)ˣ) :
          Localization.Away F) := by
      rw [hunit, Units.val_mul, map_mul]
      congr 1
      · exact congrArg Units.val (MulEquiv.apply_symm_apply
          (specUnits (.of (Localization.Away F))) (awayConst F (c ^ a)))
      · change γHom (((specUnits (.of (Localization.Away F))).symm
            (awayUnit F) ^ (ε * a) : Γ(cone F, ⊤)ˣ) : Γ(cone F, ⊤)) = _
        rw [← map_zpow]
        exact congrArg Units.val (MulEquiv.apply_symm_apply
          (specUnits (.of (Localization.Away F))) (awayUnit F ^ (ε * a)))
    change γHom ((unitsMap yCone (coneFUnit F) : Γ(cone F, ⊤)ˣ) : Γ(cone F, ⊤)) = _
    simpa only [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (κ + 1)) ℂ)
      (Localization.Away F), MvPolynomial.algebraMap_eq] using hval
  obtain ⟨t, q, Y, hY, hprim, hq_eq, hq_pos, hcong, hpoly⟩ :=
    exists_primitive_lift_with_equation hFp hF hℓ1 hε hab hFZ
  have hφuGlob : unitsMap φ.hom
      (overConst (puncturedTwist hF (-r)) (c ^ (-ε * t)) * twistUnit hF r ^ (ε * t)) =
      coneFUnit F ^ t := by
    have hc : unitsMap φ.hom (overConst (puncturedTwist hF (-r)) (c ^ (-ε * t))) =
        coneConst F (c ^ (-ε * t)) := by
      ext1
      change φ.hom.appTop.hom (basePull (puncturedTwist hF (-r)).hom
        (constAway F ((c ^ (-ε * t) : ℂˣ) : ℂ))) = _
      rw [hφℂ, hconePull_id]
      rfl
    have hε2 : ε * (ε * t) = t := by
      rcases hε with rfl | rfl <;> ring
    have hzero : -ε * t + ε * t = 0 := by ring
    rw [map_mul, hc, map_zpow (unitsMap φ.hom), hφs, mul_zpow, ← map_zpow, ← zpow_mul, ← mul_assoc,
      ← map_mul, ← zpow_add, hzero, zpow_zero, map_one, one_mul, hε2]
  have hscaled_eq :=
    scaledBezoutConeHom_eq_polyConeHom hF hℓ hab φ hφℂ hφuGlob hY hpoly
  let Y_cone_ring : Localization.Away F →+* Localization.Away F :=
    IsLocalization.Away.lift F
      (g := (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)).comp
        (MvPolynomial.aeval Y).toRingHom)
      (show IsUnit (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
          (Localization.Away F) (MvPolynomial.aeval Y F)) by
        rw [hpoly, map_mul, map_pow]
        exact ((c ^ a).isUnit.map MvPolynomial.C |>.map _).mul
          ((IsLocalization.Away.algebraMap_isUnit F).pow q))
  have hY_cone_pull : ∀ G : MvPolynomial (Fin (κ + 1)) ℂ,
      conePull (Spec.map (CommRingCat.ofHom Y_cone_ring)) (algebraMap _ _ G) =
        γInv (algebraMap _ _ (MvPolynomial.aeval Y G)) := by
    intro G
    change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫
      (Spec.map (CommRingCat.ofHom Y_cone_ring)).appTop).hom _ = _
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change γInv (Y_cone_ring (algebraMap _ _ G)) = _
    rw [IsLocalization.Away.lift_eq]
    rfl
  have hJ :=
    det_jacobianMatrix_ne_zero_of_cone_iso hF hℓ hFp hab hε hq_eq hq_pos φ hφℂ
      (Spec.map (CommRingCat.ofHom Y_cone_ring)) hY_cone_pull hscaled_eq
  exact ⟨Y, ((c ^ a : ℂˣ) : ℂ), q, ε, hprim, hpoly, (c ^ a).ne_zero, hq_pos, hε, hcong, hJ⟩

/-- The same primitive lift theorem for an abstract `ℂ`-scheme isomorphism
`(𝒪(1))ˣ ≅ (𝒪(r))ˣ`. -/
theorem exists_primitive_lift_of_puncturedTwist_iso
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
    (hℓ1 : 1 < ℓ) (hFp : Prime F)
    {r : ℤ} (hr : r ≠ 0) (hcop : IsCoprime r (ℓ : ℤ))
    (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left)
    (hφℂ : ∀ z : ℂ, φ.hom.appTop.hom (basePull (puncturedTwist hF r).hom (constAway F z)) =
      basePull (puncturedTwist hF 1).hom (constAway F z)) :
    ∃ (Y : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ) (C₀ : ℂ) (q : ℕ) (ε : ℤ),
      (¬ ∀ i, F ∣ Y i) ∧
      MvPolynomial.aeval Y F = MvPolynomial.C C₀ * F ^ q ∧
      C₀ ≠ 0 ∧
      0 < q ∧
      (ε = 1 ∨ ε = -1) ∧
      ((q : ℤ) * r) ≡ ε [ZMOD (ℓ : ℤ)] ∧
      (jacobianMatrix Y).det ≠ 0 := by
  have hℓ : 0 < ℓ := by omega
  let φ' : cone F ≅ (puncturedTwist hF (-r)).left :=
    (Over.forget _).mapIso (puncturedTwistOneIso hF hℓ).symm ≪≫
      φ ≪≫ (Over.forget _).mapIso (puncturedTwistDual hF r)
  refine exists_primitive_lift_of_cone_iso hF hℓ1 hFp hr hcop φ' fun z ↦ ?_
  have h1 : ((puncturedTwistDual hF r).hom.left).appTop.hom
      (basePull (puncturedTwist hF (-r)).hom (constAway F z)) =
      basePull (puncturedTwist hF r).hom (constAway F z) := by
    change ((puncturedTwistDual hF r).hom.left ≫ (puncturedTwist hF (-r)).hom).appTop.hom _ = _
    rw [Over.w (puncturedTwistDual hF r).hom]
    rfl
  have h2 : ((puncturedTwistOneIso hF hℓ).inv.left).appTop.hom
      (basePull (puncturedTwist hF 1).hom (constAway F z)) =
      basePull (coneProj hF hℓ) (constAway F z) := by
    change ((puncturedTwistOneIso hF hℓ).inv.left ≫ (puncturedTwist hF 1).hom).appTop.hom _ = _
    rw [Over.w (puncturedTwistOneIso hF hℓ).inv]
    rfl
  change ((puncturedTwistOneIso hF hℓ).inv.left).appTop.hom
      (φ.hom.appTop.hom (((puncturedTwistDual hF r).hom.left).appTop.hom
        (basePull (puncturedTwist hF (-r)).hom (constAway F z)))) = _
  rw [h1, hφℂ z, h2]
  have hc := conePull_C hF hℓ (𝟙 (cone F)) z
  rw [Category.id_comp] at hc
  exact hc.symm

end SchemeConnection

end LaurentCancellation
