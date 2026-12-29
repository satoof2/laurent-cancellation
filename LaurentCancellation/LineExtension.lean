module

public import LaurentCancellation.ArbitraryLines
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Integer representatives for arbitrary line sheaves on `D₊(F)`

We prove the affine UFD frame theorem, the standard chart ring equivalence,
local triviality on these charts and primality of the hyperplane coordinate
when X 0 does not divide F. We obtain a common exponent on all intersections with chart zero.
We then compare the transition functions on every overlap and glue the coordinate
identities to obtain a zero-preserving isomorphism. If X 0 divides F, the zeroth
chart covers the base and we take exponent zero.

Let `F ∈ ℂ[x₀, …, x_κ]` be a nonzero homogeneous polynomial of degree `ℓ` and `U = D₊(F) ⊆ ℙ^κ_ℂ`.
Every line sheaf `L` (`IsLineSheaf L`) on `U` is trivial on each standard affine open
`U_a = D₊(F * x_a)`, whose coordinate ring is the UFD `ℂ[x_r / x_a : r ≠ a]_{F / x_a^ℓ}`.
Comparing frames across the hyperplane `x_0 = 0` via the prime-element unit decomposition
in localizations yields an integer `c : ℤ` and frames on `U_a` with transition units
`(x_b / x_a)^c`.

Consequently, for any line sheaf `L` on `U`, there exists `c : ℤ` such that:
1. the total space `lineBundle L hL` is isomorphic over `U` to `twistLine hF c`, preserving the
   zero section;
2. the punctured bundle `puncturedLineBundle L hL` is isomorphic over `U` to `puncturedTwist hF c`.

For any finite family of line sheaves `L j` (`j : J`) on `U`, there exists `c : J → ℤ` such that
the fibre product `puncturedLineProduct L hL` is isomorphic over `U` to `bundleProduct hF c`.
No smoothness, irreducibility, order condition, or classification of `Pic(U)` is assumed.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

/-! ### Unit decomposition at a prime element -/

section AwayPrimeUnits

variable {A : Type*} [CommRing A] [IsDomain A]

/-- In a domain `A`, the algebra map to `Localization.Away t` is injective for `t ≠ 0`. -/
theorem away_algebraMap_injective_of_ne_zero {t : A} (ht : t ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away t)) :=
  IsLocalization.injective (Localization.Away t)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht))

/-- In a domain `A`, every unit of `Localization.Away t` for a prime `t : A` is a unit of `A`
times an integer power of `t`. -/
theorem exists_eq_unit_mul_zpow_of_prime {t : A} (ht : Prime t)
    (u : (Localization.Away t)ˣ) :
    ∃ (v : Aˣ) (c : ℤ),
      u = Units.map (algebraMap A (Localization.Away t)).toMonoidHom v *
        (IsLocalization.Away.algebraMap_isUnit t).unit ^ c := by
  have hinj := away_algebraMap_injective_of_ne_zero ht.ne_zero
  obtain ⟨⟨p, ⟨s, m, hm⟩⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers t) (u : Localization.Away t)
  obtain ⟨⟨q, ⟨r, n, hn⟩⟩, hq⟩ :=
    IsLocalization.surj (Submonoid.powers t) ((u⁻¹ : (Localization.Away t)ˣ) : Localization.Away t)
  dsimp only at hp hq
  rw [← hm, map_pow] at hp
  rw [← hn, map_pow] at hq
  have hpq : p * q = t ^ (m + n) := by
    apply hinj
    rw [map_mul, map_pow, pow_add, ← hp, ← hq]
    calc ((u : Localization.Away t) * algebraMap A (Localization.Away t) t ^ m) *
          (((u⁻¹ : (Localization.Away t)ˣ) : Localization.Away t) *
            algebraMap A (Localization.Away t) t ^ n)
        = ((u : Localization.Away t) *
            ((u⁻¹ : (Localization.Away t)ˣ) : Localization.Away t)) *
          (algebraMap A (Localization.Away t) t ^ m *
            algebraMap A (Localization.Away t) t ^ n) := by ring
      _ = algebraMap A (Localization.Away t) t ^ m *
            algebraMap A (Localization.Away t) t ^ n := by rw [Units.mul_inv, one_mul]
  have hdvd : p ∣ t ^ (m + n) := ⟨q, hpq.symm⟩
  obtain ⟨j, -, w, hw⟩ := (dvd_prime_pow ht (m + n)).mp hdvd
  have hp_eq : p = (w⁻¹ : Aˣ) * t ^ j := by
    calc p = (p * (w : A)) * ((w⁻¹ : Aˣ) : A) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = t ^ j * (w⁻¹ : Aˣ) := by rw [hw]
      _ = (w⁻¹ : Aˣ) * t ^ j := mul_comm _ _
  refine ⟨w⁻¹, (j : ℤ) - m, ?_⟩
  apply Units.ext
  have h1 : (u : Localization.Away t) * algebraMap A (Localization.Away t) t ^ m =
      algebraMap A (Localization.Away t) (w⁻¹ : Aˣ) * algebraMap A (Localization.Away t) t ^ j := by
    rw [hp, hp_eq, map_mul, map_pow]
  have h2 : (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit ^
      ((j : ℤ) - m) : (Localization.Away t)ˣ) : Localization.Away t) *
      algebraMap A (Localization.Away t) t ^ m = algebraMap A (Localization.Away t) t ^ j := by
    let ut := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
    change (ut ^ ((j : ℤ) - m) : (Localization.Away t)ˣ).val * (ut : Localization.Away t) ^ m =
      (ut : Localization.Away t) ^ j
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
  have hu : IsUnit (algebraMap A (Localization.Away t) t ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit t).pow m
  apply hu.mul_right_cancel
  rw [h1, Units.val_mul, mul_assoc, h2]
  rfl

/-- Uniqueness of the unit factor and exponent in `Localization.Away t` for a prime `t : A`. -/
theorem unit_mul_zpow_inj_of_prime {t : A} (ht : Prime t) {v₁ v₂ : Aˣ} {c₁ c₂ : ℤ}
    (h : Units.map (algebraMap A (Localization.Away t)).toMonoidHom v₁ *
        (IsLocalization.Away.algebraMap_isUnit t).unit ^ c₁ =
      Units.map (algebraMap A (Localization.Away t)).toMonoidHom v₂ *
        (IsLocalization.Away.algebraMap_isUnit t).unit ^ c₂) :
    v₁ = v₂ ∧ c₁ = c₂ := by
  have hinj := away_algebraMap_injective_of_ne_zero ht.ne_zero
  set ι := Units.map (algebraMap A (Localization.Away t)).toMonoidHom
  set ut := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
  have hc : c₁ = c₂ := by
    by_contra hne
    have hpow : ut ^ (c₁ - c₂) = ι (v₂ * v₁⁻¹) := by
      rw [zpow_sub, map_mul, map_inv]
      apply mul_left_cancel (a := ι v₁)
      apply mul_right_cancel (b := ut ^ c₂)
      calc ι v₁ * (ut ^ c₁ * (ut ^ c₂)⁻¹) * ut ^ c₂
          = ι v₁ * ut ^ c₁ := by group
        _ = ι v₂ * ut ^ c₂ := h
        _ = ι v₁ * (ι v₂ * (ι v₁)⁻¹) * ut ^ c₂ := by
          rw [mul_left_comm (ι v₁), mul_inv_cancel, mul_one]
    have hnat : ∀ (d : ℕ), 0 < d → ∀ (v : Aˣ), ut ^ (d : ℤ) ≠ ι v := by
      intro d hd v hEq
      have hval := congrArg Units.val hEq
      rw [zpow_natCast, Units.val_pow_eq_pow_val] at hval
      change algebraMap A (Localization.Away t) t ^ d = algebraMap A (Localization.Away t) v at hval
      rw [← map_pow] at hval
      have htpow : t ^ d = (v : A) := hinj hval
      have hu : IsUnit (t ^ d) := htpow ▸ v.isUnit
      exact ht.not_isUnit ((isUnit_pow_iff hd.ne').mp hu)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < (c₂ - c₁).toNat := by omega
      have heq : ut ^ ((c₂ - c₁).toNat : ℤ) = ι (v₁ * v₂⁻¹) := by
        rw [Int.toNat_of_nonneg (by omega), ← neg_sub c₁ c₂, zpow_neg, hpow, ← map_inv,
          mul_inv_rev, inv_inv]
      exact hnat _ hpos _ heq
    · have hpos : 0 < (c₁ - c₂).toNat := by omega
      have heq : ut ^ ((c₁ - c₂).toNat : ℤ) = ι (v₂ * v₁⁻¹) := by
        rwa [Int.toNat_of_nonneg (by omega)]
      exact hnat _ hpos _ heq
  subst hc
  have hv : ι v₁ = ι v₂ := mul_right_cancel h
  exact ⟨Units.ext (hinj (congrArg Units.val hv)), rfl⟩

end AwayPrimeUnits

/-! ### UFD rational-frame correction -/

section AwayToFrac

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The canonical embedding `Localization.Away f →+* FractionRing R` for a nonzero `f` in a
domain `R`. -/
def awayToFrac {f : R} (hf : f ≠ 0) : Localization.Away f →+* FractionRing R :=
  IsLocalization.map (M := Submonoid.powers f) (T := nonZeroDivisors R) (FractionRing R)
    (RingHom.id R) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))

@[simp] theorem awayToFrac_algebraMap {f : R} (hf : f ≠ 0) (r : R) :
    awayToFrac hf (algebraMap R (Localization.Away f) r) = algebraMap R (FractionRing R) r :=
  IsLocalization.map_eq _ r

theorem awayToFrac_injective {f : R} (hf : f ≠ 0) : Function.Injective (awayToFrac hf) := by
  intro x y hxy
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers f) x
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) y
  dsimp only at hx hy
  have h1 : awayToFrac hf x * algebraMap R (FractionRing R) (f ^ m) =
      algebraMap R (FractionRing R) a := by
    have := congrArg (awayToFrac hf) hx
    simpa [map_mul, awayToFrac_algebraMap] using this
  have h2 : awayToFrac hf y * algebraMap R (FractionRing R) (f ^ n) =
      algebraMap R (FractionRing R) b := by
    have := congrArg (awayToFrac hf) hy
    simpa [map_mul, awayToFrac_algebraMap] using this
  have hab : a * f ^ n = b * f ^ m := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul, ← h1, ← h2, hxy]
    ring
  have hmul : x * algebraMap R (Localization.Away f) (f ^ (m + n)) =
      y * algebraMap R (Localization.Away f) (f ^ (m + n)) := by
    calc x * algebraMap R (Localization.Away f) (f ^ (m + n))
        = (x * algebraMap R (Localization.Away f) (f ^ m)) *
            algebraMap R (Localization.Away f) (f ^ n) := by rw [pow_add, map_mul, mul_assoc]
      _ = algebraMap R (Localization.Away f) (a * f ^ n) := by rw [hx, map_mul]
      _ = algebraMap R (Localization.Away f) (b * f ^ m) := by rw [hab]
      _ = (y * algebraMap R (Localization.Away f) (f ^ n)) *
            algebraMap R (Localization.Away f) (f ^ m) := by rw [hy, map_mul]
      _ = y * algebraMap R (Localization.Away f) (f ^ (m + n)) := by
            rw [pow_add, map_mul, mul_comm (algebraMap _ _ (f ^ m)), mul_assoc]
  have hu : IsUnit (algebraMap R (Localization.Away f) (f ^ (m + n))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow (m + n)
  exact hu.mul_right_cancel hmul

omit [IsDomain R] in
private theorem frac_ne_zero {x : R} (hx : x ≠ 0) :
    algebraMap R (FractionRing R) x ≠ 0 :=
  (map_ne_zero_iff (algebraMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R))).mpr
    hx

end AwayToFrac

section UFDCorrection

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private theorem exists_away_unit_of_normalizedFactors [NormalizationMonoid R] [DecidableEq R]
    {f : R} (hf : f ≠ 0) (q : (FractionRing R)ˣ)
    (hval : ∀ p : R, Prime p → normalize p = p → ¬ p ∣ f →
      ∀ (x y : R), x ≠ 0 → y ≠ 0 →
        (q : FractionRing R) = algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) y →
        (UniqueFactorizationMonoid.normalizedFactors x).count p =
        (UniqueFactorizationMonoid.normalizedFactors y).count p) :
    ∃ w : (Localization.Away f)ˣ, awayToFrac hf (w : Localization.Away f) = (q : FractionRing R) := by
  let φ : Localization.Away f →+* FractionRing R := awayToFrac hf
  have hφ_comp : ∀ r : R, φ (algebraMap R (Localization.Away f) r) =
      algebraMap R (FractionRing R) r := awayToFrac_algebraMap hf
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) (q : FractionRing R)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by
    intro hx0
    have : (q : FractionRing R) = 0 := by
      rw [← hxy, hx0, map_zero, zero_div]
    exact q.ne_zero this
  have hq_div : (q : FractionRing R) =
      algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) y := hxy.symm
  let fx := UniqueFactorizationMonoid.normalizedFactors x
  let fy := UniqueFactorizationMonoid.normalizedFactors y
  let s := fx ∩ fy
  let x' := (fx - s).prod
  let y' := (fy - s).prod
  have hxs : s ≤ fx := Multiset.inter_le_left
  have hys : s ≤ fy := Multiset.inter_le_right
  have hx_ass : Associated fx.prod x := UniqueFactorizationMonoid.prod_normalizedFactors hx0
  have hy_ass : Associated fy.prod y := UniqueFactorizationMonoid.prod_normalizedFactors hy0
  obtain ⟨ux, hux⟩ := hx_ass
  obtain ⟨uy, huy⟩ := hy_ass
  have hfx_eq : fx.prod = x' * s.prod := by
    rw [← Multiset.prod_add, tsub_add_cancel_of_le hxs]
  have hfy_eq : fy.prod = y' * s.prod := by
    rw [← Multiset.prod_add, tsub_add_cancel_of_le hys]
  have hs0 : s.prod ≠ 0 := by
    intro h0
    rw [hfx_eq, h0, mul_zero] at hux
    exact hx0 (by rw [← hux, zero_mul])
  have hx'_unit : IsUnit (algebraMap R (Localization.Away f) x') := by
    rw [map_multiset_prod, IsUnit.multisetProd_iff]
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    have hpx : p ∈ fx := Multiset.mem_of_le tsub_le_self hp
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hpx
    have hp_norm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hpx
    have hcnt : fy.count p < fx.count p := by
      have hpos : 0 < (fx - s).count p := Multiset.count_pos.mpr hp
      rw [Multiset.count_sub, Multiset.count_inter] at hpos
      omega
    have hpdvd : p ∣ f := by
      by_contra hndvd
      have heq : fx.count p = fy.count p := hval p hp_prime hp_norm hndvd x y hx0 hy0 hq_div
      omega
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R (Localization.Away f)) hpdvd)
      (IsLocalization.Away.algebraMap_isUnit f)
  have hy'_unit : IsUnit (algebraMap R (Localization.Away f) y') := by
    rw [map_multiset_prod, IsUnit.multisetProd_iff]
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    have hpy : p ∈ fy := Multiset.mem_of_le tsub_le_self hp
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hpy
    have hp_norm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hpy
    have hcnt : fx.count p < fy.count p := by
      have hpos : 0 < (fy - s).count p := Multiset.count_pos.mpr hp
      rw [Multiset.count_sub, Multiset.count_inter] at hpos
      omega
    have hpdvd : p ∣ f := by
      by_contra hndvd
      have heq : fx.count p = fy.count p := hval p hp_prime hp_norm hndvd x y hx0 hy0 hq_div
      omega
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R (Localization.Away f)) hpdvd)
      (IsLocalization.Away.algebraMap_isUnit f)
  let w : (Localization.Away f)ˣ :=
    Units.map (algebraMap R (Localization.Away f)).toMonoidHom (ux * uy⁻¹) *
      hx'_unit.unit * hy'_unit.unit⁻¹
  refine ⟨w, ?_⟩
  have hys0 : algebraMap R (FractionRing R) y ≠ 0 := frac_ne_zero hy0
  have hsp0 : algebraMap R (FractionRing R) s.prod ≠ 0 := frac_ne_zero hs0
  have hy'0 : algebraMap R (FractionRing R) y' ≠ 0 := by
    intro h0
    have : y' = 0 := IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm)
    rw [hfy_eq, this, zero_mul] at huy
    exact hy0 (by rw [← huy, zero_mul])
  have hw_val : φ (w : Localization.Away f) =
      (algebraMap R (FractionRing R) (ux : R) * (algebraMap R (FractionRing R) (uy : R))⁻¹) *
        algebraMap R (FractionRing R) x' * (algebraMap R (FractionRing R) y')⁻¹ := by
    have hinv_uy : φ (algebraMap R (Localization.Away f) ((uy⁻¹ : Rˣ) : R)) =
        (algebraMap R (FractionRing R) (uy : R))⁻¹ := by
      rw [hφ_comp]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    have hinv_y' : φ ((hy'_unit.unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
        (algebraMap R (FractionRing R) y')⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hφ_comp, ← map_mul]
      change φ (((hy'_unit.unit⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
        (hy'_unit.unit : Localization.Away f)) = 1
      rw [Units.inv_mul, map_one]
    simp only [w, Units.val_mul, map_mul, Units.coe_map, hinv_y']
    change φ (algebraMap R (Localization.Away f) (ux : R)) *
        φ (algebraMap R (Localization.Away f) ((uy⁻¹ : Rˣ) : R)) *
        φ (algebraMap R (Localization.Away f) x') * (algebraMap R (FractionRing R) y')⁻¹ = _
    rw [hφ_comp, hinv_uy, hφ_comp]
  rw [hw_val, hq_div]
  have hx_map : algebraMap R (FractionRing R) x =
      algebraMap R (FractionRing R) x' * algebraMap R (FractionRing R) s.prod *
        algebraMap R (FractionRing R) (ux : R) := by
    rw [← hux, hfx_eq, map_mul, map_mul]
  have hy_map : algebraMap R (FractionRing R) y =
      algebraMap R (FractionRing R) y' * algebraMap R (FractionRing R) s.prod *
        algebraMap R (FractionRing R) (uy : R) := by
    rw [← huy, hfy_eq, map_mul, map_mul]
  have huy0 : algebraMap R (FractionRing R) (uy : R) ≠ 0 := frac_ne_zero uy.ne_zero
  rw [hx_map, hy_map]
  field_simp [hsp0, hy'0, huy0]

/-- Pure UFD rational-frame correction: given finitely many nonzero elements `h b` generating the
unit ideal and elements `q b ∈ (FractionRing R)ˣ` whose pairwise ratios `q b / q b'` are units in
`Localization.Away (h b * h b')`, there exists a single `c ∈ (FractionRing R)ˣ` such that every
`c * q b` is a unit in `Localization.Away (h b)`. -/
theorem exists_ufd_correction {ι : Type*} [Fintype ι] {h : ι → R}
    (hh0 : ∀ b, h b ≠ 0) (hspan : Ideal.span (Set.range h) = ⊤)
    (q : ι → (FractionRing R)ˣ)
    (hratio : ∀ b b', ∃ u : (Localization.Away (h b * h b'))ˣ,
      awayToFrac (mul_ne_zero (hh0 b) (hh0 b')) (u : Localization.Away (h b * h b')) =
        ((q b * (q b')⁻¹ : (FractionRing R)ˣ) : FractionRing R)) :
    ∃ c : (FractionRing R)ˣ, ∀ b, ∃ w : (Localization.Away (h b))ˣ,
      awayToFrac (hh0 b) (w : Localization.Away (h b)) =
        ((c * q b : (FractionRing R)ˣ) : FractionRing R) := by
  classical
  let : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let K := FractionRing R
  -- Integer valuation at a normalized prime p
  let nval (p : R) (x y : R) : ℤ :=
    ((UniqueFactorizationMonoid.normalizedFactors x).count p : ℤ) -
    ((UniqueFactorizationMonoid.normalizedFactors y).count p : ℤ)
  have nval_eq : ∀ (p x₁ y₁ x₂ y₂ : R), x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
      algebraMap R K x₁ / algebraMap R K y₁ = algebraMap R K x₂ / algebraMap R K y₂ →
      nval p x₁ y₁ = nval p x₂ y₂ := by
    intro p x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq
    have hmul : x₁ * y₂ = x₂ * y₁ := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul]
      have hy₁' : algebraMap R K y₁ ≠ 0 := frac_ne_zero hy₁
      have hy₂' : algebraMap R K y₂ ≠ 0 := frac_ne_zero hy₂
      exact (div_eq_div_iff hy₁' hy₂').mp heq
    have hfac := congrArg (fun z => (UniqueFactorizationMonoid.normalizedFactors z).count p) hmul
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hx₁ hy₂,
      UniqueFactorizationMonoid.normalizedFactors_mul hx₂ hy₁,
      Multiset.count_add, Multiset.count_add] at hfac
    dsimp only [nval]
    omega
  -- Choose numerator and denominator for each q b
  have hrep : ∀ b, ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧
      (q b : K) = algebraMap R K x / algebraMap R K y := by
    intro b
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) (q b : K)
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hx0 : x ≠ 0 := by
      intro hx0
      exact (q b).ne_zero (by rw [← hxy, hx0, map_zero, zero_div])
    exact ⟨x, y, hx0, hy0, hxy.symm⟩
  choose num den hnum0 hden0 hq_eq using hrep
  -- Valuation of a unit of Localization.Away f at a prime not dividing f is 0
  have nval_away_unit : ∀ (f : R) (hf : f ≠ 0) (u : (Localization.Away f)ˣ) (p : R),
      Prime p → ¬ p ∣ f → ∀ (x y : R), x ≠ 0 → y ≠ 0 →
        awayToFrac hf (u : Localization.Away f) = algebraMap R K x / algebraMap R K y →
        nval p x y = 0 := by
    intro f hf u p hp hndvd x y hx0 hy0 hu
    have hle : ∀ (v : Localization.Away f) (a b : R), a ≠ 0 → b ≠ 0 →
        awayToFrac hf v = algebraMap R K a / algebraMap R K b →
        0 ≤ nval p a b := by
      intro v a b ha0 hb0 hv
      obtain ⟨⟨r, ⟨s, m, hm⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers f) v
      dsimp only at hr
      rw [← hm, map_pow] at hr
      have hv_map : awayToFrac hf v * algebraMap R K (f ^ m) = algebraMap R K r := by
        have := congrArg (awayToFrac hf) hr
        simpa [map_mul, map_pow, awayToFrac_algebraMap] using this
      have hfm0 : f ^ m ≠ 0 := pow_ne_zero m hf
      have hr0 : r ≠ 0 := by
        intro hr0
        rw [hr0, map_zero, hv] at hv_map
        have ha' : algebraMap R K a ≠ 0 := frac_ne_zero ha0
        have hb' : algebraMap R K b ≠ 0 := frac_ne_zero hb0
        have hfm' : algebraMap R K (f ^ m) ≠ 0 := frac_ne_zero hfm0
        exact mul_ne_zero (div_ne_zero ha' hb') hfm' hv_map
      have heq : algebraMap R K a / algebraMap R K b =
          algebraMap R K r / algebraMap R K (f ^ m) := by
        rw [← hv, eq_div_iff (frac_ne_zero hfm0)]
        exact hv_map
      rw [nval_eq p a b r (f ^ m) ha0 hb0 hr0 hfm0 heq]
      have hcnt : (UniqueFactorizationMonoid.normalizedFactors (f ^ m)).count p = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have hpdvd_pow : p ∣ f ^ m :=
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
        exact hndvd (hp.dvd_of_dvd_pow hpdvd_pow)
      dsimp only [nval]
      omega
    have h1 := hle (u : Localization.Away f) x y hx0 hy0 hu
    have hinv : awayToFrac hf ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) =
        algebraMap R K y / algebraMap R K x := by
      have hmul : awayToFrac hf ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
          (algebraMap R K x / algebraMap R K y) = 1 := by
        rw [← hu, ← map_mul, Units.inv_mul, map_one]
      have hx' : algebraMap R K x ≠ 0 := frac_ne_zero hx0
      have hy' : algebraMap R K y ≠ 0 := frac_ne_zero hy0
      calc awayToFrac hf ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f)
          = (awayToFrac hf ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
              (algebraMap R K x / algebraMap R K y)) * (algebraMap R K y / algebraMap R K x) := by
            field_simp [hx', hy']
        _ = algebraMap R K y / algebraMap R K x := by rw [hmul, one_mul]
    have h2 := hle ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) y x hy0 hx0 hinv
    dsimp only [nval] at h1 h2 ⊢
    omega
  -- For every prime p, there exists b with ¬ p ∣ h b
  have hex_ndvd : ∀ p : R, Prime p → ∃ b : ι, ¬ p ∣ h b := by
    intro p hp
    by_contra! hall
    have hle : Ideal.span (Set.range h) ≤ Ideal.span {p} := by
      rw [Ideal.span_le]
      rintro _ ⟨b, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hall b)
    rw [hspan, top_le_iff] at hle
    exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp hle)
  -- Compatibility of nval p (num b) (den b) across b with ¬ p ∣ h b
  have hval_compat : ∀ (p : R), Prime p → ∀ b b', ¬ p ∣ h b → ¬ p ∣ h b' →
      nval p (num b) (den b) = nval p (num b') (den b') := by
    intro p hp b b' hb hb'
    obtain ⟨u, hu⟩ := hratio b b'
    have hndvd : ¬ p ∣ h b * h b' := fun hd => (hp.dvd_or_dvd hd).elim hb hb'
    have hqratio : ((q b * (q b')⁻¹ : Kˣ) : K) =
        algebraMap R K (num b * den b') / algebraMap R K (den b * num b') := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hq_eq b, hq_eq b', map_mul, map_mul]
      have h1 : algebraMap R K (den b) ≠ 0 := frac_ne_zero (hden0 b)
      have h2 : algebraMap R K (num b') ≠ 0 := frac_ne_zero (hnum0 b')
      have h3 : algebraMap R K (den b') ≠ 0 := frac_ne_zero (hden0 b')
      field_simp [h1, h2, h3]
    have hzero := nval_away_unit (h b * h b') (mul_ne_zero (hh0 b) (hh0 b')) u p hp hndvd
      (num b * den b') (den b * num b') (mul_ne_zero (hnum0 b) (hden0 b'))
      (mul_ne_zero (hden0 b) (hnum0 b')) (hu.trans hqratio)
    dsimp only [nval] at hzero ⊢
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (hnum0 b) (hden0 b'),
      UniqueFactorizationMonoid.normalizedFactors_mul (hden0 b) (hnum0 b'),
      Multiset.count_add, Multiset.count_add] at hzero
    omega
  -- Finite support S of normalized prime factors appearing in any num b or den b
  let S : Finset R :=
    Finset.univ.biUnion fun b =>
      (UniqueFactorizationMonoid.normalizedFactors (num b)).toFinset ∪
      (UniqueFactorizationMonoid.normalizedFactors (den b)).toFinset
  have hS_prime : ∀ p ∈ S, Prime p := by
    intro p hp
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Multiset.mem_toFinset] at hp
    obtain ⟨b, hb | hb⟩ := hp
    · exact UniqueFactorizationMonoid.prime_of_normalized_factor p hb
    · exact UniqueFactorizationMonoid.prime_of_normalized_factor p hb
  have hS_norm : ∀ p ∈ S, normalize p = p := by
    intro p hp
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Multiset.mem_toFinset] at hp
    obtain ⟨b, hb | hb⟩ := hp
    · exact UniqueFactorizationMonoid.normalize_normalized_factor p hb
    · exact UniqueFactorizationMonoid.normalize_normalized_factor p hb
  -- Common exponent a p for p ∈ S
  let a (p : R) : ℤ :=
    if hp : Prime p then nval p (num (hex_ndvd p hp).choose) (den (hex_ndvd p hp).choose) else 0
  have ha_eq : ∀ p : R, Prime p → ∀ b, ¬ p ∣ h b → a p = nval p (num b) (den b) := by
    intro p hp b hb
    simp only [a, hp, ↓reduceDIte]
    exact hval_compat p hp _ b (hex_ndvd p hp).choose_spec hb
  -- Define c = ∏ p ∈ S, (algebraMap R K p) ^ (-a p)
  let cNum : R := ∏ p ∈ S, p ^ (-a p).toNat
  let cDen : R := ∏ p ∈ S, p ^ (a p).toNat
  have hcNum0 : cNum ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hS_prime p hp).ne_zero
  have hcDen0 : cDen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hS_prime p hp).ne_zero
  have hc_ne : algebraMap R K cNum / algebraMap R K cDen ≠ 0 :=
    div_ne_zero (frac_ne_zero hcNum0) (frac_ne_zero hcDen0)
  let c : Kˣ := Units.mk0 (algebraMap R K cNum / algebraMap R K cDen) hc_ne
  -- Compute nval p cNum cDen for any prime p
  have hnval_c : ∀ p : R, Prime p → normalize p = p →
      nval p cNum cDen = if p ∈ S then -a p else 0 := by
    intro p hp hnp
    have hprod_cnt : ∀ (e : R → ℕ),
        (UniqueFactorizationMonoid.normalizedFactors (∏ r ∈ S, r ^ e r)).count p =
          if p ∈ S then e p else 0 := by
      intro e
      have hfac : ∀ (T : Finset R), (∀ r ∈ T, Prime r) →
          UniqueFactorizationMonoid.normalizedFactors (∏ r ∈ T, r ^ e r) =
            ∑ r ∈ T, e r • UniqueFactorizationMonoid.normalizedFactors r := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert r₀ T' hr₀ ih =>
          intro hT
          have hr₀_ne : r₀ ^ e r₀ ≠ 0 :=
            pow_ne_zero _ (hT r₀ (Finset.mem_insert_self r₀ T')).ne_zero
          have hT'_ne : (∏ r ∈ T', r ^ e r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr =>
            pow_ne_zero _ (hT r (Finset.mem_insert_of_mem hr)).ne_zero
          rw [Finset.prod_insert hr₀, Finset.sum_insert hr₀,
            UniqueFactorizationMonoid.normalizedFactors_mul hr₀_ne hT'_ne,
            UniqueFactorizationMonoid.normalizedFactors_pow,
            ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))]
      rw [hfac S hS_prime, Multiset.count_sum']
      have hterm : ∀ r ∈ S,
          (e r • UniqueFactorizationMonoid.normalizedFactors r).count p =
            if r = p then e r else 0 := by
        intro r hr
        rw [Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible (hS_prime r hr).irreducible,
          hS_norm r hr, Multiset.count_singleton]
        by_cases hrp : r = p
        · subst hrp; simp
        · simp [hrp, Ne.symm hrp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    dsimp only [nval, cNum, cDen]
    rw [hprod_cnt (fun r => (-a r).toNat), hprod_cnt (fun r => (a r).toNat)]
    split_ifs <;> omega
  refine ⟨c, fun b => exists_away_unit_of_normalizedFactors (hh0 b) (c * q b) ?_⟩
  intro p hp hnp hndvd x y hx0 hy0 hxy
  have hcq : ((c * q b : Kˣ) : K) =
      algebraMap R K (cNum * num b) / algebraMap R K (cDen * den b) := by
    rw [Units.val_mul, hq_eq b, map_mul, map_mul]
    change (algebraMap R K cNum / algebraMap R K cDen) *
        (algebraMap R K (num b) / algebraMap R K (den b)) = _
    rw [div_mul_div_comm]
  have hnv : nval p x y = nval p (cNum * num b) (cDen * den b) :=
    nval_eq p x y (cNum * num b) (cDen * den b) hx0 hy0
      (mul_ne_zero hcNum0 (hnum0 b)) (mul_ne_zero hcDen0 (hden0 b)) (hxy.symm.trans hcq)
  have hnv_mul : nval p (cNum * num b) (cDen * den b) = nval p cNum cDen + nval p (num b) (den b) := by
    dsimp only [nval]
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hcNum0 (hnum0 b),
      UniqueFactorizationMonoid.normalizedFactors_mul hcDen0 (hden0 b),
      Multiset.count_add, Multiset.count_add]
    omega
  have hzero : nval p x y = 0 := by
    rw [hnv, hnv_mul, hnval_c p hp hnp, ← ha_eq p hp b hndvd]
    split_ifs with hpS
    · omega
    · have h1 : (UniqueFactorizationMonoid.normalizedFactors (num b)).count p = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        apply hpS
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Multiset.mem_toFinset]
        exact ⟨b, Or.inl hmem⟩
      have h2 : (UniqueFactorizationMonoid.normalizedFactors (den b)).count p = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        apply hpS
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Multiset.mem_toFinset]
        exact ⟨b, Or.inr hmem⟩
      have h3 : nval p (num b) (den b) = 0 := by dsimp only [nval]; omega
      rw [ha_eq p hp b hndvd, h3]
      simp
  dsimp only [nval] at hzero
  omega

end UFDCorrection

/-! ### Global frames on affine UFD schemes -/

section AffineUFDFrame

/-- A global section that restricts to a frame on every member of an open cover is a global
frame. -/
theorem isFrame_of_cover {X : Scheme.{u}} {L : X.Modules} {s : Γ(L, ⊤)}
    {ι : Type*} (V : ι → X.Opens) (hV : (⨆ b, V b) = ⊤)
    (hs : ∀ b, IsFrame (modRes (le_top : V b ≤ ⊤) s)) : IsFrame s := by
  intro W hW
  have hWcov : W ≤ ⨆ b, W ⊓ V b := by
    intro x hx
    have hx' : x ∈ ⨆ b, V b := hV.symm ▸ trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx'
    exact Opens.mem_iSup.mpr ⟨b, hx, hb⟩
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ hr
    refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun b => W ⊓ V b) W
      (fun b => homOfLE inf_le_left) hWcov r₁ r₂ fun b => ?_
    have hres := congrArg (modRes (inf_le_left : W ⊓ V b ≤ W)) hr
    rw [modRes_smul, modRes_smul, modRes_modRes] at hres
    have hb := (hs b (inf_le_right : W ⊓ V b ≤ V b)).1
    rw [modRes_modRes] at hb
    exact hb hres
  · intro t
    have hex : ∀ b, ∃ r : Γ(X, W ⊓ V b),
        r • modRes ((inf_le_left : W ⊓ V b ≤ W).trans hW) s =
          modRes (inf_le_left : W ⊓ V b ≤ W) t := by
      intro b
      obtain ⟨r, hr⟩ := (hs b (inf_le_right : W ⊓ V b ≤ V b)).2
        (modRes (inf_le_left : W ⊓ V b ≤ W) t)
      rw [modRes_modRes] at hr
      exact ⟨r, hr⟩
    choose r hr using hex
    obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun b => W ⊓ V b) W
      (fun b => homOfLE inf_le_left) hWcov r fun b₁ b₂ => by
      have h1 := congrArg (modRes (inf_le_left : (W ⊓ V b₁) ⊓ (W ⊓ V b₂) ≤ W ⊓ V b₁)) (hr b₁)
      have h2 := congrArg (modRes (inf_le_right : (W ⊓ V b₁) ⊓ (W ⊓ V b₂) ≤ W ⊓ V b₂)) (hr b₂)
      rw [modRes_smul, modRes_modRes, modRes_modRes] at h1 h2
      have hb := (hs b₁ (inf_le_left.trans inf_le_right :
        (W ⊓ V b₁) ⊓ (W ⊓ V b₂) ≤ V b₁)).1
      rw [modRes_modRes] at hb
      exact hb (h1.trans h2.symm)
    let g' : Γ(X, W) := g
    refine ⟨g', ?_⟩
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, L.isSheaf⟩ (fun b => W ⊓ V b) W
      (fun b => homOfLE inf_le_left) hWcov _ _ fun b => ?_
    change modRes (inf_le_left : W ⊓ V b ≤ W) (g' • modRes hW s) =
      modRes (inf_le_left : W ⊓ V b ≤ W) t
    rw [modRes_smul, modRes_modRes]
    exact (congrArg (fun c : Γ(X, W ⊓ V b) =>
      c • modRes ((inf_le_left : W ⊓ V b ≤ W).trans hW) s) (hg b)).trans (hr b)

/-- Multiplying a frame by a unit produces a frame. -/
theorem IsFrame.units_smul {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} {e : Γ(L, U)}
    (he : IsFrame e) (u : Γ(X, U)ˣ) : IsFrame (u • e) := by
  intro V h
  have hfn : (fun r : Γ(X, V) => r • modRes h (u • e)) =
      (fun r : Γ(X, V) => r • modRes h e) ∘ (fun r : Γ(X, V) => r * (secRes h u : Γ(X, V))) := by
    funext r
    simp only [Function.comp_apply, modRes_units_smul]
    rw [mul_smul]
    rfl
  rw [hfn]
  exact (he h).comp (Units.mulRight_bijective (secRes h u))

/-- Every line sheaf on an affine scheme whose ring of global sections is a UFD admits a global
frame. -/
theorem IsLineSheaf.exists_globalFrame_of_ufd {X : Scheme.{u}} [IsAffine X]
    [IsDomain Γ(X, ⊤)] [UniqueFactorizationMonoid Γ(X, ⊤)]
    {L : X.Modules} (hL : IsLineSheaf L) : ∃ s : Γ(L, ⊤), IsFrame s := by
  let R := Γ(X, ⊤)
  let K := FractionRing R
  -- Cover X by finitely many basic opens carrying frames of L
  have hpt : ∀ x : X, ∃ f : R, x ∈ X.basicOpen f ∧ ∃ e : Γ(L, X.basicOpen f), IsFrame e := by
    intro x
    obtain ⟨U, hxU, e, he⟩ := isLineSheaf_iff.mp hL x
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
      (isBasis_basicOpen X).exists_subset_of_mem_open hxU U.isOpen
    exact ⟨f, hxf, modRes hfU e, he.res hfU⟩
  choose f hxf e_raw he_raw using hpt
  have hcov_all : (Set.univ : Set X) ⊆ ⋃ x : X, (X.basicOpen (f x) : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hxf x⟩
  obtain ⟨T, hT⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => (X.basicOpen (f x) : Set X)) (fun x => (X.basicOpen (f x)).isOpen) hcov_all
  let ι := {x : X // x ∈ T}
  let h : ι → R := fun b => f b.1
  let V : ι → X.Opens := fun b => X.basicOpen (h b)
  let e : ∀ b : ι, Γ(L, V b) := fun b => e_raw b.1
  have he : ∀ b : ι, IsFrame (e b) := fun b => he_raw b.1
  have hh0 : ∀ b : ι, h b ≠ 0 := by
    intro b hb0
    have hmem : b.1 ∈ X.basicOpen (0 : R) := hb0 ▸ hxf b.1
    rw [Scheme.basicOpen_zero] at hmem
    exact hmem
  have hVcov : (⨆ b : ι, V b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hT (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hyT, hxy⟩ := hx
    exact Opens.mem_iSup.mpr ⟨⟨y, hyT⟩, hxy⟩
  have hspan : Ideal.span (Set.range h) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    rw [eq_top_iff]
    intro p _
    have hx : X.isoSpec.inv p ∈ ⨆ b : ι, V b := hVcov.symm ▸ trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
    have hpre : X.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (h b) = V b :=
      Scheme.toSpecΓ_preimage_basicOpen X (h b)
    rw [← hpre] at hb
    have hp : X.isoSpec.hom (X.isoSpec.inv p) = p := by
      change (X.isoSpec.inv ≫ X.isoSpec.hom) p = p
      rw [Iso.inv_hom_id]
      rfl
    exact Opens.mem_iSup.mpr ⟨b, hp ▸ hb⟩
  have hne_X : Nonempty X := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    exact ⟨X.isoSpec.inv ⟨m, hm.isPrime⟩⟩
  obtain ⟨x₀⟩ := hne_X
  have hx₀_cov : x₀ ∈ ⨆ b : ι, V b := hVcov.symm ▸ trivial
  obtain ⟨b₀, -⟩ := Opens.mem_iSup.mp hx₀_cov
  -- Embed Γ(X, X.basicOpen r) into FractionRing R for any r ≠ 0
  let awayEquiv (r : R) : Localization.Away r ≃ₐ[R] Γ(X, X.basicOpen r) :=
    IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, X.basicOpen r)
  let toFrac {r : R} (hr : r ≠ 0) : Γ(X, X.basicOpen r) →+* K :=
    (awayToFrac hr).comp (awayEquiv r).symm.toRingHom
  have toFrac_res_top : ∀ {r : R} (hr : r ≠ 0) (x : R),
      toFrac hr (X.presheaf.map (homOfLE (le_top : X.basicOpen r ≤ ⊤)).op x) =
        algebraMap R K x := by
    intro r hr x
    have halg : X.presheaf.map (homOfLE (le_top : X.basicOpen r ≤ ⊤)).op x =
        algebraMap R Γ(X, X.basicOpen r) x := rfl
    rw [halg]
    change awayToFrac hr ((awayEquiv r).symm (algebraMap R Γ(X, X.basicOpen r) x)) =
      algebraMap R K x
    rw [AlgEquiv.commutes, awayToFrac_algebraMap]
  have toFrac_injective : ∀ {r : R} (hr : r ≠ 0), Function.Injective (toFrac hr) := fun {r} hr =>
    (awayToFrac_injective hr).comp (awayEquiv r).symm.injective
  have toFrac_res : ∀ {r₁ r₂ : R} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
      (hle : X.basicOpen r₂ ≤ X.basicOpen r₁) (x : Γ(X, X.basicOpen r₁)),
      toFrac hr₂ (X.presheaf.map (homOfLE hle).op x) = toFrac hr₁ x := by
    intro r₁ r₂ hr₁ hr₂ hle
    have hcomp : (toFrac hr₂).comp (X.presheaf.map (homOfLE hle).op).hom = toFrac hr₁ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers r₁) (S := Γ(X, X.basicOpen r₁))
      ext x
      simp only [RingHom.comp_apply]
      change toFrac hr₂ (X.presheaf.map (homOfLE hle).op
          (X.presheaf.map (homOfLE (le_top : X.basicOpen r₁ ≤ ⊤)).op x)) =
        toFrac hr₁ (X.presheaf.map (homOfLE (le_top : X.basicOpen r₁ ≤ ⊤)).op x)
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      exact (toFrac_res_top hr₂ x).trans (toFrac_res_top hr₁ x).symm
    exact fun x => RingHom.congr_fun hcomp x
  -- Transition units between frames e b and e b' on X.basicOpen (h b * h b')
  have hle_left : ∀ b b' : ι, X.basicOpen (h b * h b') ≤ V b := fun b b' => by
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hle_right : ∀ b b' : ι, X.basicOpen (h b * h b') ≤ V b' := fun b b' => by
    rw [Scheme.basicOpen_mul]; exact inf_le_right
  have hu_ex : ∀ b b' : ι, ∃ u : Γ(X, X.basicOpen (h b * h b'))ˣ,
      modRes (hle_right b b') (e b') = u • modRes (hle_left b b') (e b) := fun b b' =>
    (((he b).res (hle_left b b')).existsUnique_unit ((he b').res (hle_right b b'))).exists
  choose u hu using hu_ex
  -- Rational frame ratios q b = toFrac (u b b₀)
  let q : ι → Kˣ := fun b =>
    Units.map (toFrac (mul_ne_zero (hh0 b) (hh0 b₀))).toMonoidHom (u b b₀)
  have hratio : ∀ b b' : ι,
      ∃ u' : (Localization.Away (h b * h b'))ˣ,
        awayToFrac (mul_ne_zero (hh0 b) (hh0 b')) (u' : Localization.Away (h b * h b')) =
          ((q b * (q b')⁻¹ : Kˣ) : K) := by
    intro b b'
    refine ⟨Units.map (awayEquiv (h b * h b')).symm.toRingHom.toMonoidHom (u b b'), ?_⟩
    have hmul : Units.map (toFrac (mul_ne_zero (hh0 b) (hh0 b'))).toMonoidHom (u b b') =
        q b * (q b')⁻¹ := by
      have h3ne : h b * h b' * h b₀ ≠ 0 := mul_ne_zero (mul_ne_zero (hh0 b) (hh0 b')) (hh0 b₀)
      have h3_bb' : X.basicOpen (h b * h b' * h b₀) ≤ X.basicOpen (h b * h b') := by
        rw [Scheme.basicOpen_mul]; exact inf_le_left
      have h3_bb0 : X.basicOpen (h b * h b' * h b₀) ≤ X.basicOpen (h b * h b₀) := by
        rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
        exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have h3_b'b0 : X.basicOpen (h b * h b' * h b₀) ≤ X.basicOpen (h b' * h b₀) := by
        rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
        exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have h3_b : X.basicOpen (h b * h b' * h b₀) ≤ V b := h3_bb'.trans (hle_left b b')
      have h3_b0 : X.basicOpen (h b * h b' * h b₀) ≤ V b₀ := h3_bb0.trans (hle_right b b₀)
      have eq1 := congrArg (modRes h3_bb') (hu b b')
      have eq2 := congrArg (modRes h3_b'b0) (hu b' b₀)
      have eq3 := congrArg (modRes h3_bb0) (hu b b₀)
      rw [modRes_units_smul, modRes_modRes, modRes_modRes] at eq1 eq2 eq3
      have hcoc : secRes h3_bb' (u b b') * secRes h3_b'b0 (u b' b₀) = secRes h3_bb0 (u b b₀) := by
        have h1 : modRes h3_b0 (e b₀) =
            (secRes h3_bb' (u b b') * secRes h3_b'b0 (u b' b₀)) • modRes h3_b (e b) := by
          rw [eq2, eq1, ← mul_smul, mul_comm (secRes h3_b'b0 (u b' b₀))]
        have huniq := ((he b).res h3_b).existsUnique_unit ((he b₀).res h3_b0)
        exact (huniq.choose_spec.2 _ h1).trans (huniq.choose_spec.2 _ eq3).symm
      apply eq_mul_inv_of_mul_eq
      apply Units.ext
      have hmap := congrArg (toFrac h3ne) (congrArg Units.val hcoc)
      simp only [Units.val_mul, map_mul, secRes_val] at hmap
      rw [toFrac_res (mul_ne_zero (hh0 b) (hh0 b')) h3ne h3_bb',
        toFrac_res (mul_ne_zero (hh0 b') (hh0 b₀)) h3ne h3_b'b0,
        toFrac_res (mul_ne_zero (hh0 b) (hh0 b₀)) h3ne h3_bb0] at hmap
      exact hmap
    exact congrArg Units.val hmul
  -- Apply UFD correction
  obtain ⟨c, hw_ex⟩ := exists_ufd_correction hh0 hspan q hratio
  choose w_loc hw_loc using hw_ex
  let w : ∀ b : ι, Γ(X, V b)ˣ := fun b =>
    Units.map (awayEquiv (h b)).toRingHom.toMonoidHom (w_loc b)
  have hw_frac : ∀ b : ι, toFrac (hh0 b) (w b : Γ(X, V b)) = ((c * q b : Kˣ) : K) := by
    intro b
    change awayToFrac (hh0 b) ((awayEquiv (h b)).symm ((awayEquiv (h b)) (w_loc b))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact hw_loc b
  -- Glue the local frames w b • e b
  let sb : ∀ b : ι, Γ(L, V b) := fun b => w b • e b
  obtain ⟨s, hs_eq, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, L.isSheaf⟩ V ⊤
    (fun b => homOfLE le_top) (by rw [hVcov]) sb fun b₁ b₂ => by
    have hmul_eq : V b₁ ⊓ V b₂ = X.basicOpen (h b₁ * h b₂) := (Scheme.basicOpen_mul _ _ _).symm
    change modRes (inf_le_left : V b₁ ⊓ V b₂ ≤ V b₁) (w b₁ • e b₁) =
      modRes (inf_le_right : V b₁ ⊓ V b₂ ≤ V b₂) (w b₂ • e b₂)
    rw [modRes_units_smul, modRes_units_smul]
    -- Transport hu b₁ b₂ along hmul_eq
    have hu' : modRes (inf_le_right : V b₁ ⊓ V b₂ ≤ V b₂) (e b₂) =
        secRes hmul_eq.le (u b₁ b₂) • modRes (inf_le_left : V b₁ ⊓ V b₂ ≤ V b₁) (e b₁) := by
      have := congrArg (modRes hmul_eq.le) (hu b₁ b₂)
      rw [modRes_units_smul, modRes_modRes, modRes_modRes] at this
      exact this
    rw [hu', ← mul_smul]
    congr 1
    -- Compare the two units in Γ(X, V b₁ ⊓ V b₂) via toFrac
    have hres_eq : secRes hmul_eq.ge (secRes (inf_le_left : V b₁ ⊓ V b₂ ≤ V b₁) (w b₁)) =
        secRes hmul_eq.ge (secRes (inf_le_right : V b₁ ⊓ V b₂ ≤ V b₂) (w b₂) *
          secRes hmul_eq.le (u b₁ b₂)) := by
      apply Units.ext
      apply toFrac_injective (mul_ne_zero (hh0 b₁) (hh0 b₂))
      simp only [map_mul, secRes_secRes, secRes_self, Units.val_mul, secRes_val]
      rw [toFrac_res (hh0 b₁) (mul_ne_zero (hh0 b₁) (hh0 b₂)) (hle_left b₁ b₂),
        toFrac_res (hh0 b₂) (mul_ne_zero (hh0 b₁) (hh0 b₂)) (hle_right b₁ b₂),
        hw_frac b₁, hw_frac b₂]
      obtain ⟨u', hu'⟩ := hratio b₁ b₂
      -- Direct computation: toFrac (u b₁ b₂) = q b₁ * (q b₂)⁻¹
      have hu_frac : toFrac (mul_ne_zero (hh0 b₁) (hh0 b₂)) (u b₁ b₂ : Γ(X, _)) =
          ((q b₁ * (q b₂)⁻¹ : Kˣ) : K) := by
        -- Same as in hratio
        have h3ne : h b₁ * h b₂ * h b₀ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hh0 b₁) (hh0 b₂)) (hh0 b₀)
        have h3_bb' : X.basicOpen (h b₁ * h b₂ * h b₀) ≤ X.basicOpen (h b₁ * h b₂) := by
          rw [Scheme.basicOpen_mul]; exact inf_le_left
        have h3_bb0 : X.basicOpen (h b₁ * h b₂ * h b₀) ≤ X.basicOpen (h b₁ * h b₀) := by
          rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
          exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
        have h3_b'b0 : X.basicOpen (h b₁ * h b₂ * h b₀) ≤ X.basicOpen (h b₂ * h b₀) := by
          rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
          exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
        have h3_b : X.basicOpen (h b₁ * h b₂ * h b₀) ≤ V b₁ := h3_bb'.trans (hle_left b₁ b₂)
        have h3_b0 : X.basicOpen (h b₁ * h b₂ * h b₀) ≤ V b₀ := h3_bb0.trans (hle_right b₁ b₀)
        have eq1 := congrArg (modRes h3_bb') (hu b₁ b₂)
        have eq2 := congrArg (modRes h3_b'b0) (hu b₂ b₀)
        have eq3 := congrArg (modRes h3_bb0) (hu b₁ b₀)
        rw [modRes_units_smul, modRes_modRes, modRes_modRes] at eq1 eq2 eq3
        have hcoc : secRes h3_bb' (u b₁ b₂) * secRes h3_b'b0 (u b₂ b₀) =
            secRes h3_bb0 (u b₁ b₀) := by
          have h1 : modRes h3_b0 (e b₀) =
              (secRes h3_bb' (u b₁ b₂) * secRes h3_b'b0 (u b₂ b₀)) • modRes h3_b (e b₁) := by
            rw [eq2, eq1, ← mul_smul, mul_comm (secRes h3_b'b0 (u b₂ b₀))]
          have huniq := ((he b₁).res h3_b).existsUnique_unit ((he b₀).res h3_b0)
          exact (huniq.choose_spec.2 _ h1).trans (huniq.choose_spec.2 _ eq3).symm
        have hmap := congrArg (toFrac h3ne) (congrArg Units.val hcoc)
        simp only [Units.val_mul, map_mul, secRes_val] at hmap
        rw [toFrac_res (mul_ne_zero (hh0 b₁) (hh0 b₂)) h3ne h3_bb',
          toFrac_res (mul_ne_zero (hh0 b₂) (hh0 b₀)) h3ne h3_b'b0,
          toFrac_res (mul_ne_zero (hh0 b₁) (hh0 b₀)) h3ne h3_bb0] at hmap
        have hmul' : Units.map (toFrac (mul_ne_zero (hh0 b₁) (hh0 b₂))).toMonoidHom (u b₁ b₂) =
            q b₁ * (q b₂)⁻¹ :=
          eq_mul_inv_of_mul_eq (Units.ext hmap)
        exact congrArg Units.val hmul'
      rw [hu_frac]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      have hq2 : ((q b₂ : Kˣ) : K) ≠ 0 := (q b₂).ne_zero
      field_simp [hq2]
    have hback := congrArg (secRes hmul_eq.le) hres_eq
    simpa only [secRes_secRes, secRes_self] using hback
  refine ⟨s, isFrame_of_cover V hVcov fun b => ?_⟩
  have hsb : modRes (le_top : V b ≤ ⊤) s = sb b := hs_eq b
  rw [hsb]
  exact (he b).units_smul (w b)

end AffineUFDFrame

section AtlasComparison

variable {Y : Scheme.{u}} {𝒰 : Scheme.OpenCover.{u} Y}
  {g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ}
  {M N : Over Y} (A : LineAtlas 𝒰 M g) (B : LineAtlas 𝒰 N g)

/-- Equal transition functions give an identification preserving all coordinates. -/
def LineAtlas.sameUnitsHom (A : LineAtlas 𝒰 M g) (B : LineAtlas 𝒰 N g) : M ⟶ N :=
  (B.lineHomEquiv M).symm (A.lineHomEquiv M (𝟙 _))

theorem LineAtlas.sameUnitsHom_comp {T : Over Y} (m : T ⟶ M) :
    B.lineHomEquiv T (m ≫ A.sameUnitsHom B) = A.lineHomEquiv T m := by
  apply Subtype.ext
  funext a
  rw [B.lineHomEquiv_comp, LineAtlas.sameUnitsHom, Equiv.apply_symm_apply,
    ← A.lineHomEquiv_comp, Category.comp_id]

def LineAtlas.sameUnitsIso (A : LineAtlas 𝒰 M g) (B : LineAtlas 𝒰 N g) : M ≅ N where
  hom := A.sameUnitsHom B
  inv := B.sameUnitsHom A
  hom_inv_id := by
    apply (A.lineHomEquiv _).injective
    rw [B.sameUnitsHom_comp, LineAtlas.sameUnitsHom, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (B.lineHomEquiv _).injective
    rw [A.sameUnitsHom_comp, LineAtlas.sameUnitsHom, Equiv.apply_symm_apply]

theorem LineAtlas.zero_sameUnitsIso :
    A.zeroHom ≫ (A.sameUnitsIso B).hom = B.zeroHom := by
  apply (B.lineHomEquiv _).injective
  change B.lineHomEquiv _ (A.zeroHom ≫ A.sameUnitsHom B) = _
  rw [A.sameUnitsHom_comp]
  apply Subtype.ext
  funext a
  rw [A.lineHomEquiv_zeroHom, B.lineHomEquiv_zeroHom]

variable {𝒱 : Scheme.OpenCover.{u} Y}
  {g' : ∀ a b, Γ(pullback (𝒱.f a) (𝒱.f b), ⊤)ˣ}
  (r : 𝒱.I₀ → 𝒰.I₀) (f : ∀ a, 𝒱.X a ⟶ 𝒰.X (r a))
  (hf : ∀ a, f a ≫ 𝒰.f (r a) = 𝒱.f a)

/-- Compatibility of transition units after refining the base cover. -/
def LineAtlas.MatchesRefinement
    (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ)
    (g' : ∀ a b, Γ(pullback (𝒱.f a) (𝒱.f b), ⊤)ˣ)
    (r : 𝒱.I₀ → 𝒰.I₀) (f : ∀ a, 𝒱.X a ⟶ 𝒰.X (r a))
    (hf : ∀ a, f a ≫ 𝒰.f (r a) = 𝒱.f a) : Prop :=
  ∀ a b, unitsMap (pullback.lift (pullback.fst (𝒱.f a) (𝒱.f b) ≫ f a)
      (pullback.snd _ _ ≫ f b) (by rw [Category.assoc, Category.assoc, hf, hf, pullback.condition]))
      (g (r a) (r b)) = g' a b

variable (hg : LineAtlas.MatchesRefinement (𝒰 := 𝒰) (𝒱 := 𝒱) g g' r f hf)

include hf hg in
theorem LineAtlas.MatchesRefinement.pull {a b : 𝒱.I₀} {W : Scheme.{u}}
    (s : W ⟶ 𝒱.X a) (t : W ⟶ 𝒱.X b) (h : s ≫ 𝒱.f a = t ≫ 𝒱.f b)
    (h' : (s ≫ f a) ≫ 𝒰.f (r a) = (t ≫ f b) ≫ 𝒰.f (r b)) :
    unitsMap (pullback.lift (s ≫ f a) (t ≫ f b) h') (g (r a) (r b)) =
      unitsMap (pullback.lift s t h) (g' a b) := by
  rw [← hg a b, ← unitsMap_comp]
  apply unitsMap_congr
  apply pullback.hom_ext <;> simp

/-- Rechart a line on a refinement without rescaling its fibre coordinates. -/
def LineAtlas.refineCover (A : LineAtlas 𝒰 M g)
    (r : 𝒱.I₀ → 𝒰.I₀) (f : ∀ a, 𝒱.X a ⟶ 𝒰.X (r a))
    (hf : ∀ a, f a ≫ 𝒰.f (r a) = 𝒱.f a)
    (hg : LineAtlas.MatchesRefinement (𝒰 := 𝒰) (𝒱 := 𝒱) g g' r f hf) :
    LineAtlas 𝒱 M g' where
  chart a := twistMap (f a) 1 ≫ A.chart (r a)
  isPullback a := by
    have h := (twistMap_isPullback (f a) 1).paste_horiz (A.isPullback (r a))
    rwa [hf] at h
  change a b _ p q h he := by
    have hh : ((p ≫ twistMap (f a) 1) ≫ affineLineProj _) ≫ 𝒰.f (r a) =
        ((q ≫ twistMap (f b) 1) ≫ affineLineProj _) ≫ 𝒰.f (r b) := by
      simpa only [Category.assoc, twistMap_proj_assoc, hf] using h
    have hu := A.change (r a) (r b) _ _ hh (by simpa only [Category.assoc] using he)
    have h' : ((p ≫ affineLineProj _) ≫ f a) ≫ 𝒰.f (r a) =
        ((q ≫ affineLineProj _) ≫ f b) ≫ 𝒰.f (r b) := by
      simpa only [Category.assoc, hf] using h
    rw [← LineAtlas.MatchesRefinement.pull r f hf hg _ _ h h']
    simp only [comp_twistMap_coord, map_one, Units.val_one, one_mul] at hu
    refine hu.trans ?_
    congr 2
    apply unitsMap_congr
    apply pullback.hom_ext <;> simp

include hf hg in
theorem LineAtlas.refineCover_zeroHom :
    (A.refineCover r f hf hg).zeroHom = A.zeroHom := by
  apply Over.OverMorphism.ext
  change (A.refineCover r f hf hg).lineZero = A.lineZero
  apply 𝒱.hom_ext
  intro a
  rw [LineAtlas.f_lineZero]
  change zeroLine _ ≫ twistMap (f a) 1 ≫ A.chart (r a) = _
  have hz : zeroLine _ ≫ twistMap (f a) 1 = f a ≫ zeroLine _ := by
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, zeroLine_proj_assoc, Category.assoc,
        zeroLine_proj, Category.comp_id]
    · rw [comp_twistMap_coord, zeroLine_coord, mul_zero, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, zeroLine_coord, map_zero]
  rw [← Category.assoc, hz, Category.assoc, ← A.f_lineZero, ← Category.assoc, hf]

end AtlasComparison

/-! ### Dehomogenization of `Away 𝒜 (F * x a)` -/

section Dehomog

open HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ

/-- The affine coordinates on `D₊(x a)` are indexed by `{r : Fin (κ + 1) // r ≠ a}`. -/
abbrev ChartCoord (κ : ℕ) (a : Fin (κ + 1)) : Type := {r : Fin (κ + 1) // r ≠ a}

/-- Dehomogenization at `x a = 1`. -/
def dehomog (a : Fin (κ + 1)) :
    MvPolynomial (Fin (κ + 1)) ℂ →ₐ[ℂ] MvPolynomial (ChartCoord κ a) ℂ :=
  MvPolynomial.aeval fun i => if h : i = a then 1 else MvPolynomial.X ⟨i, h⟩

@[simp] theorem dehomog_X_self (a : Fin (κ + 1)) : dehomog a (MvPolynomial.X a) = 1 := by
  simp [dehomog]

@[simp] theorem dehomog_X_ne {a r : Fin (κ + 1)} (hr : r ≠ a) :
    dehomog a (MvPolynomial.X r) = MvPolynomial.X ⟨r, hr⟩ := by
  simp [dehomog, hr]

@[simp] theorem dehomog_C (a : Fin (κ + 1)) (z : ℂ) :
    dehomog a (MvPolynomial.C z) = MvPolynomial.C z := by
  simp [dehomog]

theorem dehomog_monomial (a : Fin (κ + 1)) (m : Fin (κ + 1) →₀ ℕ) (z : ℂ) :
    dehomog a (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m.comapDomain Subtype.val Subtype.val_injective.injOn) z := by
  rw [MvPolynomial.monomial_eq, map_mul, dehomog_C, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [map_pow, dehomog_X_self, one_pow, one_mul]
  symm
  refine Finset.prod_bij (fun (r : ChartCoord κ a) _ => r.1) (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ => ?_)
  rw [dehomog_X_ne r.2]
  rfl

theorem coeff_dehomog_of_mem {a : Fin (κ + 1)} {d : ℕ}
    {G : MvPolynomial (Fin (κ + 1)) ℂ} (hG : G ∈ 𝒜 d)
    {m} (hm_mem : m ∈ G.support) :
    (dehomog a G).coeff (m.comapDomain (Subtype.val : ChartCoord κ a → Fin (κ + 1))
      Subtype.val_injective.injOn) = G.coeff m := by
  have hsum : ∀ n ∈ G.support, ∑ i : Fin (κ + 1), n i = d := by
    intro n hn
    have hdeg := hG (MvPolynomial.mem_support_iff.mp hn)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    simpa using hdeg
  let m' : ChartCoord κ a →₀ ℕ :=
    m.comapDomain (Subtype.val : ChartCoord κ a → Fin (κ + 1)) Subtype.val_injective.injOn
  conv_lhs => rw [G.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ n ∈ G.support,
      (dehomog a (MvPolynomial.monomial n (G.coeff n))).coeff m' =
        if n = m then G.coeff n else 0 := by
    intro n hn
    rw [dehomog_monomial, MvPolynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp [m']
    · have hne : n.comapDomain Subtype.val Subtype.val_injective.injOn ≠ m' := by
        intro heq
        apply hnm
        ext i
        by_cases hia : i = a
        · subst i
          have h1 := hsum n hn
          have h2 := hsum m hm_mem
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1 h2
          have hrest : ∑ j ∈ Finset.univ.erase a, n j = ∑ j ∈ Finset.univ.erase a, m j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            exact DFunLike.congr_fun heq ⟨j, (Finset.mem_erase.mp hj).1⟩
          omega
        · exact DFunLike.congr_fun heq ⟨i, hia⟩
      simp [hne, hnm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' G.support m, ite_eq_left hm_mem]

/-- Dehomogenization at `x a = 1` is injective on homogeneous polynomials of a fixed degree. -/
theorem dehomog_injective_on_homogeneous {a : Fin (κ + 1)} {d : ℕ}
    {G : MvPolynomial (Fin (κ + 1)) ℂ} (hG : G ∈ 𝒜 d) (h0 : dehomog a G = 0) : G = 0 := by
  ext m
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hm0
  have hm_mem : m ∈ G.support := MvPolynomial.mem_support_iff.mpr hm0
  have h := coeff_dehomog_of_mem (a := a) hG hm_mem
  rw [h0, AddMonoidAlgebra.coeff_zero] at h
  exact hm0 h.symm

/-- If `F` is homogeneous and not divisible by `X 0`, then `X ⟨0, ha⟩` does not divide
`dehomog a F`. -/
theorem not_dvd_dehomog_of_not_dvd_X_zero {a : Fin (κ + 1)} (ha : a ≠ 0)
    (hF : F ∈ 𝒜 ℓ) (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F) :
    ¬ MvPolynomial.X (⟨0, ha.symm⟩ : ChartCoord κ a) ∣ dehomog a F := by
  intro hdvd
  apply hndvd
  have hzero : ∀ m ∈ F.support, m 0 ≠ 0 := by
    intro m hm
    let m' : ChartCoord κ a →₀ ℕ :=
      m.comapDomain (Subtype.val : ChartCoord κ a → Fin (κ + 1)) Subtype.val_injective.injOn
    have hm'_mem : m' ∈ (dehomog a F).support := by
      rw [MvPolynomial.mem_support_iff, coeff_dehomog_of_mem hF hm]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨Q, hQ⟩ := hdvd
    have hQcoeff := congrArg (fun P : MvPolynomial (ChartCoord κ a) ℂ => P.coeff m') hQ
    rw [MvPolynomial.coeff_X_mul'] at hQcoeff
    intro hm0
    have h0 : m' ⟨0, ha.symm⟩ = 0 := hm0
    simp only [Finsupp.mem_support_iff, h0, ne_eq, not_true_eq_false, ↓reduceIte] at hQcoeff
    exact (MvPolynomial.mem_support_iff.mp hm'_mem) hQcoeff
  refine ⟨∑ m ∈ F.support, MvPolynomial.monomial (m - Finsupp.single 0 1) (F.coeff m), ?_⟩
  conv_lhs => rw [F.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hle : Finsupp.single (0 : Fin (κ + 1)) 1 ≤ m := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa using Nat.one_le_iff_ne_zero.mpr (hzero m hm)
    · simp [Ne.symm hi]
  rw [add_tsub_cancel_of_le hle]

/-- The element `x r / x a = (F * x r) / (F * x a)` in `Away 𝒜 (frameDen F a)`. -/
def ratioInAway (hF : F ∈ 𝒜 ℓ) (a r : Fin (κ + 1)) : Away 𝒜 (frameDen F a) :=
  Away.mk 𝒜 (frameDen_mem hF a) 1 (F * MvPolynomial.X r) (by simpa using frameDen_mem hF r)

theorem ratioInAway_self (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : ratioInAway hF a a = 1 := by
  rw [ext_iff_val, val_one, ratioInAway, Away.val_mk, ← Localization.mk_one]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp [frameDen]

/-- The scalar map `ℂ →+* Away 𝒜 (frameDen F a)`. -/
def awayConstHom (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) : ℂ →+* Away 𝒜 (frameDen F a) where
  toFun z := Away.mk 𝒜 (frameDen_mem hF a) 0 (MvPolynomial.C z)
    (by simp)
  map_one' := by
    rw [ext_iff_val, val_one, Away.val_mk, map_one, ← Localization.mk_one]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp⟩)
  map_mul' z w := by
    rw [ext_iff_val, val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, map_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp
  map_zero' := by
    rw [ext_iff_val, val_zero, Away.val_mk, map_zero, Localization.mk_zero]
  map_add' z w := by
    rw [ext_iff_val, val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk, map_add]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp [add_comm]

/-- Homogenizing a polynomial in `x r / x a` (`r ≠ a`) into `Away 𝒜 (frameDen F a)`. -/
def dehomogToAway (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    MvPolynomial (ChartCoord κ a) ℂ →+* Away 𝒜 (frameDen F a) :=
  MvPolynomial.eval₂Hom (awayConstHom hF a) (fun r => ratioInAway hF a r.1)

@[simp] theorem dehomogToAway_C (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) (z : ℂ) :
    dehomogToAway hF a (MvPolynomial.C z) = awayConstHom hF a z :=
  MvPolynomial.eval₂Hom_C _ _ z

@[simp] theorem dehomogToAway_X (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) (r : ChartCoord κ a) :
    dehomogToAway hF a (MvPolynomial.X r) = ratioInAway hF a r.1 :=
  MvPolynomial.eval₂Hom_X' _ _ r

/-- For any homogeneous `G ∈ 𝒜 d`, `(dehomogToAway (dehomog a G)).val * (F * x a)^d = F^d * G`
in `Localization.Away (F * x a)`. -/
theorem dehomogToAway_dehomog_val (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) {d : ℕ}
    {G : MvPolynomial (Fin (κ + 1)) ℂ} (hG : G ∈ 𝒜 d) :
    (dehomogToAway hF a (dehomog a G)).val *
        algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
          (frameDen F a ^ d) =
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (F ^ d * G) := by
  have hval_hom : ∀ (x y : Away 𝒜 (frameDen F a)), (x + y).val = x.val + y.val := val_add
  conv_lhs => rw [G.as_sum, map_sum, map_sum]
  conv_rhs => rw [G.as_sum, Finset.mul_sum, map_sum]
  have hval_sum : ∀ (s : Finset (Fin (κ + 1) →₀ ℕ))
      (g : (Fin (κ + 1) →₀ ℕ) → Away 𝒜 (frameDen F a)),
      (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih => rw [Finset.sum_insert hm, Finset.sum_insert hm, val_add, ih]
  rw [hval_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin (κ + 1), m i = d := by
    have h := hG (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    simpa using h
  rw [dehomog_monomial, MvPolynomial.monomial_eq, map_mul, dehomogToAway_C,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hprod : (∏ r : ChartCoord κ a,
      dehomogToAway hF a (MvPolynomial.X r ^ m r.1)) =
      ∏ i : Fin (κ + 1), ratioInAway hF a i ^ m i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ratioInAway_self, one_pow,
      one_mul]
    refine Finset.prod_bij (fun (r : ChartCoord κ a) _ => r.1)
      (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun r _ => by rw [map_pow, dehomogToAway_X])
  change (awayConstHom hF a (G.coeff m) *
      ∏ r : ChartCoord κ a, dehomogToAway hF a (MvPolynomial.X r ^ m r.1)).val * _ = _
  rw [hprod, val_mul]
  have hval_prod : (∏ i : Fin (κ + 1), ratioInAway hF a i ^ m i).val =
      ∏ i : Fin (κ + 1), (ratioInAway hF a i).val ^ m i := by
    have h1 : ∀ (s : Finset (Fin (κ + 1))) (g : Fin (κ + 1) → Away 𝒜 (frameDen F a)),
        (∏ i ∈ s, g i).val = ∏ i ∈ s, (g i).val := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, val_mul, ih]
    rw [h1]
    exact Finset.prod_congr rfl fun i _ => val_pow _ _
  rw [hval_prod]
  have hCval : (awayConstHom hF a (G.coeff m)).val =
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (MvPolynomial.C (G.coeff m)) := by
    rw [awayConstHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Away.val_mk]
    exact Localization.mk_one_eq_algebraMap _
  have hrat : ∀ i : Fin (κ + 1),
      (ratioInAway hF a i).val * algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (frameDen F a) =
        algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (F * MvPolynomial.X i) := by
    intro i
    rw [ratioInAway, Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp [frameDen, mul_comm]
  rw [hCval, mul_assoc, ← hdeg, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  have hfactor : ∀ i : Fin (κ + 1),
      (ratioInAway hF a i).val ^ m i *
        algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (frameDen F a ^ m i) =
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) ((F * MvPolynomial.X i) ^ m i) := by
    intro i
    rw [map_pow, ← mul_pow, hrat i, map_pow]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i), ← map_prod, ← map_mul]
  congr 1
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem dehomogToAway_dehomog_F (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    dehomogToAway hF a (dehomog a F) = (frameF hF a : Away 𝒜 (frameDen F a)) := by
  rw [ext_iff_val]
  have h := dehomogToAway_dehomog_val hF a hF
  have hu : IsUnit (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
      (frameDen F a ^ ℓ)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (frameDen F a)).pow ℓ
  apply hu.mul_right_cancel
  rw [h, frameF_val, Away.val_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp [pow_succ', mul_comm, mul_assoc]

/-- The ring homomorphism `Localization.Away (dehomog a F) →+* Away 𝒜 (frameDen F a)`. -/
def dehomogLocToAway (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Localization.Away (dehomog a F) →+* Away 𝒜 (frameDen F a) :=
  IsLocalization.Away.lift (dehomog a F) (g := dehomogToAway hF a)
    (by rw [dehomogToAway_dehomog_F]; exact (frameF hF a).isUnit)

/-- The ring homomorphism `Away 𝒜 (frameDen F a) →+* Localization.Away (dehomog a F)`. -/
def awayToDehomog (_hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Away 𝒜 (frameDen F a) →+* Localization.Away (dehomog a F) :=
  let lift : Localization.Away (frameDen F a) →+* Localization.Away (dehomog a F) :=
    IsLocalization.Away.lift (frameDen F a)
      (g := (algebraMap (MvPolynomial (ChartCoord κ a) ℂ) (Localization.Away (dehomog a F))).comp
        (dehomog a).toRingHom)
      (by
        change IsUnit (algebraMap _ _ (dehomog a (F * MvPolynomial.X a)))
        rw [map_mul, dehomog_X_self, mul_one]
        exact IsLocalization.Away.algebraMap_isUnit (dehomog a F))
  { toFun x := lift x.val
    map_one' := by rw [val_one, map_one]
    map_mul' x y := by rw [val_mul, map_mul]
    map_zero' := by rw [val_zero, map_zero]
    map_add' x y := by rw [val_add, map_add] }

/-- Ring isomorphism `Away 𝒜 (F * x a) ≃+* Localization.Away (dehomog a F)`. -/
def awayEquivDehomog (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Away 𝒜 (frameDen F a) ≃+* Localization.Away (dehomog a F) :=
  RingEquiv.ofRingHom (awayToDehomog hF a) (dehomogLocToAway hF a)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (dehomog a F))
      apply MvPolynomial.ringHom_ext
      · intro z
        simp only [RingHom.comp_apply, RingHom.id_apply, dehomogLocToAway,
          IsLocalization.Away.lift_eq, dehomogToAway_C, awayToDehomog, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]
        have hc : (awayConstHom hF a z).val =
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
              (MvPolynomial.C z) := by
          rw [awayConstHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Away.val_mk]
          exact Localization.mk_one_eq_algebraMap _
        rw [hc, IsLocalization.Away.lift_eq]
        simp
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, dehomogLocToAway,
          IsLocalization.Away.lift_eq, dehomogToAway_X, awayToDehomog, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]
        have hu : IsUnit (algebraMap (MvPolynomial (ChartCoord κ a) ℂ)
            (Localization.Away (dehomog a F)) (dehomog a F)) :=
          IsLocalization.Away.algebraMap_isUnit (dehomog a F)
        apply hu.mul_right_cancel
        have hmul : (ratioInAway hF a r.1).val *
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
              (frameDen F a) =
            algebraMap _ _ (F * MvPolynomial.X r.1) := by
          rw [ratioInAway, Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
            ← Localization.mk_one_eq_algebraMap]
          refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
          simp [frameDen, mul_comm]
        have hlift := congrArg (IsLocalization.Away.lift (frameDen F a)
          (g := (algebraMap (MvPolynomial (ChartCoord κ a) ℂ)
            (Localization.Away (dehomog a F))).comp (dehomog a).toRingHom)
          (by
            change IsUnit (algebraMap _ _ (dehomog a (F * MvPolynomial.X a)))
            rw [map_mul, dehomog_X_self, mul_one]
            exact IsLocalization.Away.algebraMap_isUnit (dehomog a F))) hmul
        simp only [map_mul, IsLocalization.Away.lift_eq, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frameDen, dehomog_X_self, map_one, mul_one,
          dehomog_X_ne r.2] at hlift
        conv_rhs => rw [mul_comm]
        exact hlift)
    (by
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, RingHom.id_apply]
      obtain ⟨k, hk⟩ := x.den_mem
      change frameDen F a ^ k = x.den at hk
      by_cases hs0 : x.den = 0
      · have h0 : (0 : Localization.Away (frameDen F a)) = 1 := by
          have : IsUnit (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
              (0 : MvPolynomial (Fin (κ + 1)) ℂ)) := by
            rw [← hs0, ← hk, map_pow]
            exact (IsLocalization.Away.algebraMap_isUnit (frameDen F a)).pow k
          rw [map_zero, isUnit_zero_iff] at this
          exact this
        have : Subsingleton (Localization.Away (frameDen F a)) := subsingleton_of_zero_eq_one h0
        rw [ext_iff_val]
        exact Subsingleton.elim _ _
      · have hdeg_eq : x.deg = k * (ℓ + 1) := by
          have h1 : x.den ∈ 𝒜 x.deg := x.den_mem_deg
          have h2 : x.den ∈ 𝒜 (k * (ℓ + 1)) := by
            rw [← hk]
            simpa [smul_eq_mul] using SetLike.pow_mem_graded k (frameDen_mem hF a)
          exact MvPolynomial.IsHomogeneous.inj_right h1 h2 hs0
        have hn_deg : x.num ∈ 𝒜 (k * (ℓ + 1)) := hdeg_eq ▸ x.num_mem_deg
        have hval_x : x.val *
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a))
              (frameDen F a ^ k) =
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) x.num := by
          rw [hk, mul_comm, ← Algebra.smul_def]
          exact den_smul_val x
        have haway_mul : awayToDehomog hF a x *
            algebraMap (MvPolynomial (ChartCoord κ a) ℂ) (Localization.Away (dehomog a F))
              (dehomog a F ^ k) =
            algebraMap _ _ (dehomog a x.num) := by
          let lift : Localization.Away (frameDen F a) →+* Localization.Away (dehomog a F) :=
            IsLocalization.Away.lift (frameDen F a)
              (g := (algebraMap (MvPolynomial (ChartCoord κ a) ℂ)
                (Localization.Away (dehomog a F))).comp (dehomog a).toRingHom)
              (by
                change IsUnit (algebraMap _ _ (dehomog a (F * MvPolynomial.X a)))
                rw [map_mul, dehomog_X_self, mul_one]
                exact IsLocalization.Away.algebraMap_isUnit (dehomog a F))
          have h := congrArg lift hval_x
          rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            frameDen, map_pow, map_mul, dehomog_X_self, map_one, mul_one] at h
          rw [map_pow]
          exact h
        have hcomp := congrArg (dehomogLocToAway hF a) haway_mul
        rw [map_mul] at hcomp
        have happ : ∀ P, dehomogLocToAway hF a (algebraMap _ (Localization.Away (dehomog a F)) P) =
            dehomogToAway hF a P := fun P => IsLocalization.Away.lift_eq _ _ _
        rw [happ, happ, map_pow, dehomogToAway_dehomog_F] at hcomp
        have hunit : IsUnit ((frameF hF a : Away 𝒜 (frameDen F a)) ^ k) :=
          (frameF hF a).isUnit.pow k
        apply hunit.mul_right_cancel
        rw [hcomp, ext_iff_val, val_mul, val_pow]
        have hmul_den := dehomogToAway_dehomog_val hF a hn_deg
        have hu_den : IsUnit (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ)
            (Localization.Away (frameDen F a)) (frameDen F a ^ (k * (ℓ + 1)))) := by
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (frameDen F a)).pow (k * (ℓ + 1))
        apply hu_den.mul_right_cancel
        rw [hmul_den]
        have hF_pow : (frameF hF a : Away 𝒜 (frameDen F a)).val ^ k *
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (frameDen F a ^ (k * ℓ)) =
            algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away (frameDen F a)) (F ^ (k * (ℓ + 1))) := by
          rw [frameF_val, Away.val_mk, Localization.mk_pow, ← Localization.mk_one_eq_algebraMap,
            Localization.mk_mul, ← Localization.mk_one_eq_algebraMap]
          refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
          simp only [Submonoid.coe_one, SubmonoidClass.coe_pow, one_mul, mul_one, ← pow_mul]
          ring
        have hsplit : frameDen F a ^ (k * (ℓ + 1)) =
            frameDen F a ^ k * frameDen F a ^ (k * ℓ) := by
          rw [← pow_add]
          congr 1
          ring
        conv_rhs => rw [hsplit, map_mul, mul_mul_mul_comm, hval_x, hF_pow, ← map_mul, mul_comm])

/-- Standard charts of the hypersurface complement have factorial coordinate rings. -/
def frameOpenRingEquiv (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Γ((frameOpen F a).toScheme, ⊤) ≃+* Localization.Away (dehomog a F) :=
  let e := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  ((Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).trans
    (awayEquivDehomog hF a)

theorem IsLineSheaf.exists_frameOpen_frame (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    (a : Fin (κ + 1)) {L : (frameOpen F a).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ s : Γ(L, ⊤), IsFrame s := by
  let e := frameOpenRingEquiv hF a
  have hn : dehomog a F ≠ 0 := fun h => hne (dehomog_injective_on_homogeneous hF h)
  have := IsLocalization.Away.isDomain (S := Localization.Away (dehomog a F)) hn
  have := e.toMulEquiv.isDomain _
  have := e.symm.toMulEquiv.uniqueFactorizationMonoid (by infer_instance)
  have : IsAffine (frameOpen F a).toScheme :=
    Proj.isAffineOpen_basicOpen 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  exact hL.exists_globalFrame_of_ufd

/-- The hyperplane coordinate stays prime after removing the hypersurface. -/
theorem prime_chart_zero (hF : F ∈ 𝒜 ℓ) {a : Fin (κ + 1)} (ha : a ≠ 0)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F) :
    Prime (algebraMap (MvPolynomial (ChartCoord κ a) ℂ) (Localization.Away (dehomog a F))
      (MvPolynomial.X ⟨0, ha.symm⟩)) := by
  let x : MvPolynomial (ChartCoord κ a) ℂ := MvPolynomial.X ⟨0, ha.symm⟩
  have hp : Prime x := MvPolynomial.prime_X
  have hd : ¬ x ∣ dehomog a F := not_dvd_dehomog_of_not_dvd_X_zero ha hF hndvd
  have hn : dehomog a F ≠ 0 := fun h => hd (h.symm ▸ dvd_zero x)
  let S := Submonoid.powers (dehomog a F)
  let T := Localization.Away (dehomog a F)
  apply (IsLocalization.toLocalizationMap S T).map_prime hp
  · intro h
    exact hp.ne_zero (away_algebraMap_injective_of_ne_zero hn (h.trans (map_zero _).symm))
  · intro hu
    obtain ⟨_, ⟨n, rfl⟩, hdvd⟩ := (IsLocalization.algebraMap_isUnit_iff S (S := T) (x := x)).mp hu
    exact hd (hp.dvd_of_dvd_pow hdvd)

theorem IsLineSheaf.pullback {X Y : Scheme.{u}} {L : X.Modules}
    (hL : IsLineSheaf L) (f : Y ⟶ X) :
    IsLineSheaf ((Scheme.Modules.pullback f).obj L) := by
  apply isLineSheaf_iff.mpr
  intro y
  obtain ⟨V, hy, e, he⟩ := isLineSheaf_iff.mp hL (f y)
  exact ⟨f ⁻¹ᵁ V, hy, _, he.pullback f⟩

theorem IsLineSheaf.restrict {X Y : Scheme.{u}} {L : X.Modules}
    (hL : IsLineSheaf L) (j : Y ⟶ X) [IsOpenImmersion j] :
    IsLineSheaf (L.restrict j) :=
  (hL.pullback j).of_iso ((Adjunction.leftAdjointUniq
    (Scheme.Modules.pullbackPushforwardAdjunction j)
    (Scheme.Modules.restrictAdjunction j)).app L)

abbrev frameBaseOpen (F : MvPolynomial (Fin (κ + 1)) ℂ) (a : Fin (κ + 1)) :
    (frameBase F).toScheme.Opens := (projSpace κ).homOfLE (frameOpen_le F a) ''ᵁ ⊤

theorem frameBaseOpen_iSup (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    (⨆ a, frameBaseOpen F a) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨a, x, hx⟩ := Scheme.Cover.exists_eq (frameCover F) y
  exact Opens.mem_iSup.mpr ⟨a, x, trivial, hx⟩

theorem IsLineSheaf.exists_frameBaseOpen_frame (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) (a : Fin (κ + 1)) :
    ∃ s : Γ(L, frameBaseOpen F a), IsFrame s := by
  let j := (projSpace κ).homOfLE (frameOpen_le F a)
  have : IsOpenImmersion j := by unfold j; infer_instance
  obtain ⟨s, hs⟩ := (hL.restrict j).exists_frameOpen_frame hF hne a
  exact ⟨_, hs.of_restrict j⟩

def standardLineCover (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) : FrameCover L where
  I := Fin (κ + 1)
  V := frameBaseOpen F
  iSup_eq_top := frameBaseOpen_iSup F
  frame a := (hL.exists_frameBaseOpen_frame hF hne a).choose
  isFrame a := (hL.exists_frameBaseOpen_frame hF hne a).choose_spec

/-- A zero-preserving isomorphism restricts to the complements of the zero sections. -/
def puncturedIsoOfZero {X : Scheme.{u}} {P Q A B : Over X}
    (i : P ⟶ A) (j : Q ⟶ B) [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (z : Over.mk (𝟙 X) ⟶ A) (w : Over.mk (𝟙 X) ⟶ B)
    (hi : Set.range i.left = (Set.range z.left)ᶜ)
    (hj : Set.range j.left = (Set.range w.left)ᶜ)
    (e : A ≅ B) (hz : z ≫ e.hom = w) : P ≅ Q := by
  have he : Function.Bijective e.hom.left := by
    refine Function.bijective_iff_has_inverse.mpr ⟨e.inv.left, ?_, ?_⟩
    · intro x
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
      rfl
    · intro x
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
      rfl
  have hr : Set.range (i.left ≫ e.hom.left) = Set.range j.left := by
    rw [hj, ← hz, Over.comp_left]
    change Set.range (e.hom.left ∘ i.left) = (Set.range (e.hom.left ∘ z.left))ᶜ
    rw [Set.range_comp, Set.range_comp, hi, Set.image_compl_eq he]
  refine Over.isoMk (IsOpenImmersion.isoOfRangeEq _ _ hr) ?_
  rw [← Over.w j, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
    Category.assoc, Over.w, Over.w]

def puncturedLineIsoTwistOfZero (hF : F ∈ 𝒜 ℓ) (c : ℤ)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L)
    (e : lineBundle L hL ≅ twistLine hF c)
    (hz : lineBundleZero L hL ≫ e.hom = (twistAtlas hF c).zeroHom) :
    puncturedLineBundle L hL ≅ puncturedTwist hF c :=
  puncturedIsoOfZero _ _ _ _ (puncturedLineBundleι_range L hL)
    (puncturedTwistι_range hF c) e hz

theorem exists_bundleProduct_iso_of_zero (hF : F ∈ 𝒜 ℓ) {J : Type} [Fintype J]
    (L : J → (frameBase F).toScheme.Modules) (hL : ∀ j, IsLineSheaf (L j))
    (h : ∀ j, ∃ (c : ℤ) (e : lineBundle (L j) (hL j) ≅ twistLine hF c),
      lineBundleZero (L j) (hL j) ≫ e.hom = (twistAtlas hF c).zeroHom) :
    ∃ c : J → ℤ, Nonempty (puncturedLineProduct L hL ≅ bundleProduct hF c) := by
  choose c e hz using h
  exact ⟨c, ⟨Pi.mapIso fun j =>
    puncturedLineIsoTwistOfZero hF (c j) (hL j) (e j) (hz j)⟩⟩

/-- Correct a frame on an affine open so its ratio with the prescribed frame
on the principal open is a pure integral power of the prime equation. -/
theorem IsFrame.correct_on_basicOpen {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X, U)] {L : X.Modules}
    {t : Γ(X, U)} (ht : Prime t) {e : Γ(L, U)} (he : IsFrame e)
    {s : Γ(L, X.basicOpen t)} (hs : IsFrame s) :
    ∃ (c : ℤ) (e' : Γ(L, U)) (w : Γ(X, X.basicOpen t)ˣ),
      IsFrame e' ∧ w.val = X.presheaf.map (homOfLE (X.basicOpen_le t)).op t ∧
      s = (w ^ c) • modRes (X.basicOpen_le t) e' := by
  have := hU.isLocalization_basicOpen t
  let R := Γ(X, U)
  let T := Γ(X, X.basicOpen t)
  let φ := IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) T
  let ψ := Units.mapEquiv φ.toMulEquiv
  obtain ⟨u, hu, _⟩ := (he.res (X.basicOpen_le t)).existsUnique_unit hs
  obtain ⟨v, c, hc⟩ := exists_eq_unit_mul_zpow_of_prime ht (ψ.symm u)
  let w := ψ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
  refine ⟨c, v • e, w, he.units_smul v, ?_, ?_⟩
  · exact φ.commutes t
  · have hv : ψ (Units.map (algebraMap R (Localization.Away t)).toMonoidHom v) =
        secRes (X.basicOpen_le t) v := Units.ext (φ.commutes v.val)
    have h := congrArg ψ hc
    rw [MulEquiv.apply_symm_apply, map_mul, map_zpow, hv] at h
    rw [hu, h, modRes_units_smul, mul_comm, mul_smul]

/-- A ratio of two frames defined across the divisor cannot absorb a nonzero
power of its local equation. -/
theorem IsFrame.basicOpen_exponent_unique {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X, U)] {L : X.Modules}
    {t : Γ(X, U)} (ht : Prime t) {e f : Γ(L, U)} (he : IsFrame e) (hf : IsFrame f)
    {w : Γ(X, X.basicOpen t)ˣ}
    (hw : w.val = X.presheaf.map (homOfLE (X.basicOpen_le t)).op t)
    {c d : ℤ} (h : (w ^ c) • modRes (X.basicOpen_le t) e =
      (w ^ d) • modRes (X.basicOpen_le t) f) : c = d ∧ e = f := by
  have := hU.isLocalization_basicOpen t
  let R := Γ(X, U)
  let T := Γ(X, X.basicOpen t)
  let φ := IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) T
  let ψ := Units.mapEquiv φ.toMulEquiv
  let ρ := Units.map (algebraMap R (Localization.Away t)).toMonoidHom
  let z := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
  have hz : ψ z = w := Units.ext ((φ.commutes t).trans hw.symm)
  obtain ⟨v, hv, _⟩ := he.existsUnique_unit hf
  have hρ : ψ (ρ v) = secRes (X.basicOpen_le t) v := Units.ext (φ.commutes v.val)
  rw [hv, modRes_units_smul, ← mul_smul, mul_comm] at h
  have he' := he.res (X.basicOpen_le t)
  have heq := (he'.existsUnique_unit (he'.units_smul (w ^ c))).unique rfl h
  have hpow : ρ 1 * z ^ c = ρ v * z ^ d := by
    apply ψ.injective
    rw [map_one, one_mul, map_mul, map_zpow, map_zpow, hρ, hz, heq]
  obtain ⟨hv1, hcd⟩ := unit_mul_zpow_inj_of_prime ht hpow
  exact ⟨hcd, by rw [hv, ← hv1, one_smul]⟩

/-- On an overlap, changing the local equation by a unit preserves the exponent
and determines the transition between the corrected frames. -/
theorem IsFrame.compare_basicOpen_corrections {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X, U)] {L : X.Modules}
    {t : Γ(X, U)} (ht : Prime t) {e f : Γ(L, U)} (he : IsFrame e) (hf : IsFrame f)
    {w w' : Γ(X, X.basicOpen t)ˣ}
    (hw : w.val = X.presheaf.map (homOfLE (X.basicOpen_le t)).op t)
    (g : Γ(X, U)ˣ) (hg : w = secRes (X.basicOpen_le t) g * w')
    {c d : ℤ} (h : (w ^ c) • modRes (X.basicOpen_le t) e =
      (w' ^ d) • modRes (X.basicOpen_le t) f) :
    c = d ∧ f = (g ^ c) • e := by
  have h' : (w ^ c) • modRes (X.basicOpen_le t) e =
      (w ^ d) • modRes (X.basicOpen_le t) ((g ^ (-d)) • f) := by
    rw [h, modRes_units_smul, ← mul_smul, hg, mul_zpow, map_zpow, zpow_neg]
    rw [mul_comm _ (w' ^ d), mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨hcd, hef⟩ := he.basicOpen_exponent_unique hU ht (hf.units_smul _) hw h'
  exact ⟨hcd, by rw [hef, hcd, ← mul_smul, zpow_neg, mul_inv_cancel, one_smul]⟩

abbrev frameBaseInclusion (F : MvPolynomial (Fin (κ + 1)) ℂ) (a : Fin (κ + 1)) :=
  (projSpace κ).homOfLE (frameOpen_le F a)

def frameBaseRingEquiv (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    Γ((frameBase F).toScheme, frameBaseOpen F a) ≃+* Localization.Away (dehomog a F) :=
  ((frameBaseInclusion F a).appIso ⊤).commRingCatIsoToRingEquiv.trans
    (frameOpenRingEquiv hF a)

theorem isAffineOpen_frameBaseOpen (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    IsAffineOpen (frameBaseOpen F a) := by
  have : IsAffine (frameOpen F a).toScheme := frameOpen_isAffineOpen hF a
  change IsAffineOpen (frameBaseInclusion F a ''ᵁ ⊤)
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

def frameBaseRatio (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    Γ((frameBase F).toScheme, frameBaseOpen F a) :=
  let e := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  ((frameBaseInclusion F a).appIso ⊤).inv
    (e.hom.appTop ((Scheme.ΓSpecIso _).inv (ratioInAway hF a b)))

theorem frameBaseRatio_eq (hF : F ∈ 𝒜 ℓ) {a b : Fin (κ + 1)} (hb : b ≠ a) :
    frameBaseRatio hF a b = (frameBaseRingEquiv hF a).symm
      (algebraMap _ (Localization.Away (dehomog a F))
        (MvPolynomial.X (⟨b, hb⟩ : ChartCoord κ a) : MvPolynomial (ChartCoord κ a) ℂ)) := by
  have hx : (awayEquivDehomog hF a).symm
      (algebraMap _ (Localization.Away (dehomog a F))
        (MvPolynomial.X (⟨b, hb⟩ : ChartCoord κ a) : MvPolynomial (ChartCoord κ a) ℂ)) =
      ratioInAway hF a b := by
    change dehomogLocToAway hF a _ = _
    rw [dehomogLocToAway, IsLocalization.Away.lift_eq, dehomogToAway_X]
  let e := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  exact congrArg (fun r : Away 𝒜 (frameDen F a) =>
    ((frameBaseInclusion F a).appIso ⊤).inv
      (e.hom.appTop ((Scheme.ΓSpecIso _).inv r))) hx.symm

theorem prime_frameBaseRatio_zero (hF : F ∈ 𝒜 ℓ) {a : Fin (κ + 1)} (ha : a ≠ 0)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F) :
    Prime (frameBaseRatio hF a 0) := by
  rw [frameBaseRatio_eq hF ha.symm, MulEquiv.prime_iff]
  exact prime_chart_zero hF ha hndvd

theorem ratioInAway_pow (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    ratioInAway hF a b ^ (ℓ + 1) =
      Away.isLocalizationElem (frameDen_mem hF a) (frameDen_mem hF b) := by
  rw [ext_iff_val, val_pow, ratioInAway, Away.val_mk, Localization.mk_pow,
    Away.isLocalizationElem, Away.val_mk]
  congr 1
  apply Subtype.ext
  simp

theorem basicOpen_frameBaseRatio (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    (frameBase F).toScheme.basicOpen (frameBaseRatio hF a b) =
      frameBaseOpen F a ⊓ frameBaseOpen F b := by
  let e := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  let r := ratioInAway hF a b
  have hp : e.inv ⁻¹ᵁ ((frameOpen F a).ι ⁻¹ᵁ frameOpen F b) =
      PrimeSpectrum.basicOpen r := by
    change Proj.awayι 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (frameDen F b) = _
    rw [Proj.awayι_preimage_basicOpen 𝒜 (frameDen_mem hF a) (Nat.succ_pos ℓ)
      (frameDen_mem hF b) (Nat.succ_pos ℓ), ← ratioInAway_pow, PrimeSpectrum.basicOpen_pow _ _ (Nat.succ_pos ℓ)]
  have hq : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen r =
      (frameOpen F a).ι ⁻¹ᵁ frameOpen F b := by
    rw [← hp]
    ext x
    change (e.hom ≫ e.inv) x ∈ ((frameOpen F a).ι ⁻¹ᵁ frameOpen F b) ↔ _
    rw [Iso.hom_inv_id]
    rfl
  have hbasic : (frameOpen F a).toScheme.basicOpen
      (e.hom.appTop ((Scheme.ΓSpecIso _).inv r)) = (frameOpen F a).ι ⁻¹ᵁ frameOpen F b := by
    refine (Scheme.preimage_basicOpen_top e.hom ((Scheme.ΓSpecIso _).inv r)).symm.trans ?_
    exact (congrArg (fun V => e.hom ⁻¹ᵁ V)
      (basicOpen_eq_of_affine (R := CommRingCat.of (Away 𝒜 (frameDen F a))) r)).trans hq
  refine (Scheme.image_basicOpen (frameBaseInclusion F a)
    (U := ⊤) (e.hom.appTop ((Scheme.ΓSpecIso _).inv r))).symm.trans ?_
  refine (congrArg (fun V => frameBaseInclusion F a ''ᵁ V) hbasic).trans ?_
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, trivial, rfl⟩, ⟨⟨x.val, hx⟩, trivial, Subtype.ext
      (((projSpace κ).homOfLE_apply (frameOpen_le F b) ⟨x.val, hx⟩).trans
        ((projSpace κ).homOfLE_apply (frameOpen_le F a) x).symm)⟩⟩
  · rintro ⟨⟨x, _, rfl⟩, ⟨z, _, hz⟩⟩
    refine ⟨x, ?_, rfl⟩
    have hzx : z.val = x.val := by
      change frameBaseInclusion F b z = frameBaseInclusion F a x at hz
      exact ((projSpace κ).homOfLE_apply (frameOpen_le F b) z).symm.trans
        ((congrArg Subtype.val hz).trans ((projSpace κ).homOfLE_apply (frameOpen_le F a) x))
    change x.val ∈ frameOpen F b
    exact hzx ▸ z.property

theorem isDomain_frameBaseOpen (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0) (a : Fin (κ + 1)) :
    IsDomain Γ((frameBase F).toScheme, frameBaseOpen F a) := by
  have hn : dehomog a F ≠ 0 := fun h => hne (dehomog_injective_on_homogeneous hF h)
  have := IsLocalization.Away.isDomain (S := Localization.Away (dehomog a F)) hn
  exact (frameBaseRingEquiv hF a).toMulEquiv.isDomain _

theorem frameBaseRatio_open_le (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    (frameBase F).toScheme.basicOpen (frameBaseRatio hF a b) ≤ frameBaseOpen F b :=
  (basicOpen_frameBaseRatio hF a b).trans_le inf_le_right

theorem IsLineSheaf.correct_frameBaseOpen (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L)
    {s : Γ(L, frameBaseOpen F 0)} (hs : IsFrame s)
    {a : Fin (κ + 1)} (ha : a ≠ 0) :
    ∃ (c : ℤ) (e : Γ(L, frameBaseOpen F a))
        (w : Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a 0))ˣ),
      IsFrame e ∧ w.val = (frameBase F).toScheme.presheaf.map
        (homOfLE ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0))).op
          (frameBaseRatio hF a 0) ∧
      modRes (frameBaseRatio_open_le hF a 0) s = (w ^ c) •
        modRes ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0)) e := by
  have hn : F ≠ 0 := fun h => hndvd (h.symm ▸ dvd_zero _)
  have := isDomain_frameBaseOpen hF hn a
  obtain ⟨e, he⟩ := hL.exists_frameBaseOpen_frame hF hn a
  exact he.correct_on_basicOpen (isAffineOpen_frameBaseOpen hF a)
    (prime_frameBaseRatio_zero hF ha hndvd) (hs.res (frameBaseRatio_open_le hF a 0))

theorem prime_not_dvd_after_localization {R : Type*} [CommRing R] [IsDomain R]
    {p f x : R} (hp : Prime p) (hf : ¬ p ∣ f) (hx : ¬ p ∣ x) :
    ¬ algebraMap R (Localization.Away f) p ∣ algebraMap R (Localization.Away f) x := by
  rintro ⟨y, hy⟩
  obtain ⟨⟨q, ⟨r, n, hn⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers f) y
  dsimp only at hq
  have h : x * f ^ n = p * q := by
    apply away_algebraMap_injective_of_ne_zero (t := f) (fun h => hf (h.symm ▸ dvd_zero p))
    rw [← hn] at hq
    rw [map_mul, hy, mul_assoc, hq, map_mul]
  exact hf (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (show p ∣ x * f ^ n from ⟨q, h⟩)).resolve_left hx))

theorem frameBaseRatio_not_dvd (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {a b : Fin (κ + 1)} (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a) :
    ¬ frameBaseRatio hF a 0 ∣ frameBaseRatio hF a b := by
  rw [frameBaseRatio_eq hF ha.symm, frameBaseRatio_eq hF hba]
  intro h
  have hd := map_dvd (frameBaseRingEquiv hF a) h
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hd
  refine prime_not_dvd_after_localization MvPolynomial.prime_X
    (not_dvd_dehomog_of_not_dvd_X_zero ha hF hndvd) ?_ hd
  rw [MvPolynomial.X_dvd_X]
  exact fun h => hb (congrArg Subtype.val h.symm)

theorem prime_restrict_basicOpen {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X, U)] {p f : Γ(X, U)}
    (hp : Prime p) (hf : ¬ p ∣ f) :
    Prime (X.presheaf.map (homOfLE (X.basicOpen_le f)).op p) := by
  have := hU.isLocalization_basicOpen f
  let S := Submonoid.powers f
  let T := Γ(X, X.basicOpen f)
  have hn : f ≠ 0 := fun h => hf (h.symm ▸ dvd_zero p)
  apply (IsLocalization.toLocalizationMap S T).map_prime hp
  · intro h
    have hi : Function.Injective (algebraMap Γ(X, U) T) :=
      IsLocalization.injective T (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hn))
    exact hp.ne_zero (hi (h.trans (map_zero _).symm))
  · intro hu
    obtain ⟨_, ⟨n, rfl⟩, hdvd⟩ := (IsLocalization.algebraMap_isUnit_iff S (S := T) (x := p)).mp hu
    exact hf (hp.dvd_of_dvd_pow hdvd)

theorem prime_frameBaseRatio_overlap (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {a b : Fin (κ + 1)} (ha : a ≠ 0) (hb : b ≠ 0) :
    Prime ((frameBase F).toScheme.presheaf.map
      (homOfLE (inf_le_left : frameBaseOpen F a ⊓ frameBaseOpen F b ≤ frameBaseOpen F a)).op
        (frameBaseRatio hF a 0)) := by
  have hp := prime_frameBaseRatio_zero hF ha hndvd
  have := isDomain_frameBaseOpen hF (fun h => hndvd (h.symm ▸ dvd_zero _)) a
  suffices h : ∀ (V : (frameBase F).toScheme.Opens) (hle : V ≤ frameBaseOpen F a),
      V = frameBaseOpen F a ⊓ frameBaseOpen F b →
      Prime ((frameBase F).toScheme.presheaf.map (homOfLE hle).op (frameBaseRatio hF a 0)) from
    h _ _ rfl
  intro V hle hV
  by_cases hba : b = a
  · rw [hba, inf_idem] at hV
    subst V
    change Prime ((frameBase F).toScheme.presheaf.map (𝟙 (op (frameBaseOpen F a))) _)
    rw [(frameBase F).toScheme.presheaf.map_id]
    exact hp
  · rw [← basicOpen_frameBaseRatio hF] at hV
    subst V
    exact prime_restrict_basicOpen (isAffineOpen_frameBaseOpen hF a) hp
      (frameBaseRatio_not_dvd hF hndvd ha hb hba)

theorem isAffineOpen_frameBaseOverlap (hF : F ∈ 𝒜 ℓ) (a b : Fin (κ + 1)) :
    IsAffineOpen (frameBaseOpen F a ⊓ frameBaseOpen F b) := by
  rw [← basicOpen_frameBaseRatio hF]
  exact (isAffineOpen_frameBaseOpen hF a).basicOpen _

theorem isDomain_frameBaseOverlap (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {a b : Fin (κ + 1)} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDomain Γ((frameBase F).toScheme, frameBaseOpen F a ⊓ frameBaseOpen F b) := by
  have hA := isDomain_frameBaseOpen hF (fun h => hndvd (h.symm ▸ dvd_zero _)) a
  by_cases hba : b = a
  · rw [hba, inf_idem]
    exact hA
  rw [← basicOpen_frameBaseRatio hF]
  have := (isAffineOpen_frameBaseOpen hF a).isLocalization_basicOpen (frameBaseRatio hF a b)
  have hn : frameBaseRatio hF a b ≠ 0 :=
    fun h => frameBaseRatio_not_dvd hF hndvd ha hb hba (h.symm ▸ dvd_zero _)
  exact IsLocalization.Away.isDomain (S := Γ((frameBase F).toScheme,
    (frameBase F).toScheme.basicOpen (frameBaseRatio hF a b))) hn

theorem associated_of_basicOpen_eq {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsDomain Γ(X, U)] {p q : Γ(X, U)}
    (hp : Prime p) (hq : Prime q) (h : X.basicOpen p = X.basicOpen q) : Associated p q := by
  have hl : PrimeSpectrum.basicOpen q ≤ PrimeSpectrum.basicOpen p := by
    rw [← hU.fromSpec_preimage_basicOpen, ← hU.fromSpec_preimage_basicOpen, h]
    exact le_rfl
  rw [PrimeSpectrum.basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff] at hl
  obtain ⟨n, hn⟩ := hl
  rw [Ideal.mem_span_singleton] at hn
  exact hp.irreducible.associated_of_dvd hq.irreducible (hp.dvd_of_dvd_pow hn)

theorem compare_frame_exponents {X : Scheme.{u}} {A B V : X.Opens}
    (hV : IsAffineOpen V) [IsDomain Γ(X, V)] (ha : V ≤ A) (hb : V ≤ B)
    {p : Γ(X, A)} {q : Γ(X, B)}
    (hp : Prime (X.presheaf.map (homOfLE ha).op p))
    (hq : Prime (X.presheaf.map (homOfLE hb).op q))
    (heq : V ⊓ X.basicOpen p = V ⊓ X.basicOpen q)
    {L : X.Modules} {e : Γ(L, A)} {f : Γ(L, B)} (he : IsFrame e) (hf : IsFrame f)
    {w : Γ(X, X.basicOpen p)ˣ} {z : Γ(X, X.basicOpen q)ˣ}
    (hw : w.val = X.presheaf.map (homOfLE (X.basicOpen_le p)).op p)
    (hz : z.val = X.presheaf.map (homOfLE (X.basicOpen_le q)).op q)
    {c d : ℤ}
    (h : ∀ (W : X.Opens) (i : W ≤ X.basicOpen p) (j : W ≤ X.basicOpen q),
      modRes i ((w ^ c) • modRes (X.basicOpen_le p) e) =
      modRes j ((z ^ d) • modRes (X.basicOpen_le q) f)) : c = d := by
  let P := X.presheaf.map (homOfLE ha).op p
  let Q := X.presheaf.map (homOfLE hb).op q
  have hPQ : X.basicOpen P = X.basicOpen Q := by
    unfold P Q
    rw [Scheme.basicOpen_res, Scheme.basicOpen_res, heq]
  obtain ⟨g, hg⟩ := associated_of_basicOpen_eq hV hq hp hPQ.symm
  have i : X.basicOpen P ≤ X.basicOpen p := (X.basicOpen_res p (homOfLE ha).op).trans_le inf_le_right
  have j : X.basicOpen P ≤ X.basicOpen q :=
    (hPQ.trans (X.basicOpen_res q (homOfLE hb).op)).trans_le inf_le_right
  let k := X.basicOpen_le P
  have hw' : (secRes i w).val = X.presheaf.map (homOfLE k).op P := by
    unfold P
    rw [secRes_val, hw, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hz' : (secRes j z).val = X.presheaf.map (homOfLE k).op Q := by
    unfold Q
    rw [secRes_val, hz, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hu : secRes i w = secRes k g * secRes j z := by
    apply Units.ext
    rw [hw', Units.val_mul, hz', secRes_val, ← map_mul, mul_comm]
    exact congrArg (X.presheaf.map (homOfLE k).op) hg.symm
  have hh := h _ i j
  rw [modRes_units_smul, modRes_units_smul, map_zpow, map_zpow,
    modRes_modRes, modRes_modRes] at hh
  refine ((he.res ha).compare_basicOpen_corrections hV hp (hf.res hb) hw' g hu
    (c := c) (d := d) ?_).1
  rw [modRes_modRes, modRes_modRes]
  exact hh

/-- The frame on the zeroth chart extends across each other chart after
removing the same integral power of the local hyperplane equation. -/
theorem IsLineSheaf.exists_common_exponent (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L)
    {s : Γ(L, frameBaseOpen F 0)} (hs : IsFrame s) :
    ∃ c : ℤ, ∀ a : Fin (κ + 1), a ≠ 0 →
      ∃ (e : Γ(L, frameBaseOpen F a))
        (w : Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a 0))ˣ),
      IsFrame e ∧ w.val = (frameBase F).toScheme.presheaf.map
        (homOfLE ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0))).op
          (frameBaseRatio hF a 0) ∧
      modRes (frameBaseRatio_open_le hF a 0) s = (w ^ c) •
        modRes ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0)) e := by
  let I := {a : Fin (κ + 1) // a ≠ 0}
  choose c e w h using fun a : I => hL.correct_frameBaseOpen hF hndvd hs a.property
  have hc : ∀ a b : I, c a = c b := by
    intro a b
    have := isDomain_frameBaseOverlap hF hndvd a.property b.property
    have hb : Prime ((frameBase F).toScheme.presheaf.map
        (homOfLE (inf_le_right : frameBaseOpen F a.val ⊓ frameBaseOpen F b.val ≤
          frameBaseOpen F b.val)).op (frameBaseRatio hF b.val 0)) := by
      have aux : ∀ (V : (frameBase F).toScheme.Opens) (hle : V ≤ frameBaseOpen F b.val),
          V = frameBaseOpen F b.val ⊓ frameBaseOpen F a.val →
          Prime ((frameBase F).toScheme.presheaf.map (homOfLE hle).op
            (frameBaseRatio hF b.val 0)) := by
        rintro V hle rfl
        exact prime_frameBaseRatio_overlap hF hndvd b.property a.property
      exact aux _ _ (inf_comm _ _)
    refine compare_frame_exponents (isAffineOpen_frameBaseOverlap hF a.val b.val)
      inf_le_left inf_le_right (prime_frameBaseRatio_overlap hF hndvd a.property b.property)
      hb ?_ (h a).1 (h b).1 (h a).2.1 (h b).2.1 ?_
    · rw [basicOpen_frameBaseRatio, basicOpen_frameBaseRatio]
      rw [← inf_assoc, ← inf_assoc, inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right]
    · intro W i j
      rw [← (h a).2.2, ← (h b).2.2, modRes_modRes, modRes_modRes]
  by_cases hi : Nonempty I
  · obtain ⟨b⟩ := hi
    refine ⟨c b, fun a ha => ?_⟩
    rw [hc b ⟨a, ha⟩]
    exact ⟨_, _, h ⟨a, ha⟩⟩
  · exact ⟨0, fun a ha => (hi ⟨⟨a, ha⟩⟩).elim⟩

@[simp] theorem frameBaseRatio_self (hF : F ∈ 𝒜 ℓ) (a : Fin (κ + 1)) :
    frameBaseRatio hF a a = 1 := by
  simp [frameBaseRatio, ratioInAway_self]
  exact map_one ((frameBaseInclusion F a).appIso ⊤).inv.hom

/-- Standard frames with one exponent, including the chart indexed by zero. -/
theorem IsLineSheaf.exists_power_frames (hF : F ∈ 𝒜 ℓ)
    (hndvd : ¬ MvPolynomial.X (0 : Fin (κ + 1)) ∣ F)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ (c : ℤ) (e : ∀ a, Γ(L, frameBaseOpen F a)),
      (∀ a, IsFrame (e a)) ∧ ∀ a,
      ∃ w : Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a 0))ˣ,
      w.val = (frameBase F).toScheme.presheaf.map
        (homOfLE ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0))).op
          (frameBaseRatio hF a 0) ∧
      modRes (frameBaseRatio_open_le hF a 0) (e 0) = (w ^ c) •
        modRes ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0)) (e a) := by
  have hn : F ≠ 0 := fun h => hndvd (h.symm ▸ dvd_zero _)
  obtain ⟨s, hs⟩ := hL.exists_frameBaseOpen_frame hF hn 0
  obtain ⟨c, hc⟩ := hL.exists_common_exponent hF hndvd hs
  let e : ∀ a, Γ(L, frameBaseOpen F a) := fun a =>
    if ha : a = 0 then ha.symm ▸ s else (hc a ha).choose
  have h0 : e 0 = s := by simp [e]
  refine ⟨c, e, ?_, ?_⟩
  · intro a
    by_cases ha : a = 0
    · subst a
      rwa [h0]
    · simp only [e, dite_eq_right ha]
      exact (hc a ha).choose_spec.choose_spec.1
  · intro a
    rw [h0]
    by_cases ha : a = 0
    · subst a
      refine ⟨1, ?_, ?_⟩
      · exact (congrArg ((frameBase F).toScheme.presheaf.map
          (homOfLE ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF 0 0))).op)
          (frameBaseRatio_self hF 0)).trans (map_one _) |>.symm
      · rw [h0, one_zpow, one_smul]
    · simp only [e, dite_eq_right ha]
      exact ⟨_, (hc a ha).choose_spec.choose_spec.2⟩

theorem frameBaseOpen_eq_top_of_dvd {a : Fin (κ + 1)} (hd : MvPolynomial.X a ∣ F) :
    frameBaseOpen F a = ⊤ := by
  have hle : frameBase F ≤ frameOpen F a := by
    rw [frameOpen_eq]
    exact le_inf le_rfl (Proj.basicOpen_mono 𝒜 _ _ hd)
  apply top_unique
  intro x _
  refine ⟨⟨x.val, hle x.property⟩, trivial, Subtype.ext ?_⟩
  exact (projSpace κ).homOfLE_apply (frameOpen_le F a) ⟨x.val, hle x.property⟩

theorem IsLineSheaf.exists_globalFrame_of_coord_dvd (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {a : Fin (κ + 1)} (hd : MvPolynomial.X a ∣ F)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ s : Γ(L, ⊤), IsFrame s := by
  obtain ⟨s, hs⟩ := hL.exists_frameBaseOpen_frame hF hne a
  exact ⟨_, hs.res (frameBaseOpen_eq_top_of_dvd hd).ge⟩

/-- No condition on divisibility by a coordinate is required. -/
theorem IsLineSheaf.exists_power_frames_of_ne_zero (hF : F ∈ 𝒜 ℓ)
    (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ (c : ℤ) (e : ∀ a, Γ(L, frameBaseOpen F a)),
      (∀ a, IsFrame (e a)) ∧ ∀ a,
      ∃ w : Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a 0))ˣ,
      w.val = (frameBase F).toScheme.presheaf.map
        (homOfLE ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0))).op
          (frameBaseRatio hF a 0) ∧
      modRes (frameBaseRatio_open_le hF a 0) (e 0) = (w ^ c) •
        modRes ((frameBase F).toScheme.basicOpen_le (frameBaseRatio hF a 0)) (e a) := by
  by_cases hd : MvPolynomial.X (0 : Fin (κ + 1)) ∣ F
  · obtain ⟨s, hs⟩ := hL.exists_globalFrame_of_coord_dvd hF hne hd
    refine ⟨0, fun a => modRes le_top s, fun a => hs.res le_top, fun a => ?_⟩
    have := (isAffineOpen_frameBaseOpen hF a).isLocalization_basicOpen (frameBaseRatio hF a 0)
    have hu := IsLocalization.Away.algebraMap_isUnit
      (S := Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a 0)))
      (frameBaseRatio hF a 0)
    refine ⟨hu.unit, rfl, ?_⟩
    rw [zpow_zero, one_smul, modRes_modRes, modRes_modRes]
  · exact hL.exists_power_frames hF hd

section RatioComparison

theorem appTop_factor_open {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
    {W : X.Opens} (h : W ≤ j ''ᵁ ⊤) (p : W.toScheme ⟶ Y) (hp : p ≫ j = W.ι) :
    p.appTop = (j.appIso ⊤).inv ≫ X.presheaf.map (homOfLE h).op ≫ W.topIso.inv := by
  refine (IsOpenImmersion.app_eq_appIso_inv_app_of_comp_eq p j W.ι hp.symm ⊤).trans ?_
  congr 1
  rw [Scheme.Opens.ι_app]
  change X.presheaf.map (homOfLE _).op ≫ W.toScheme.presheaf.map _ =
    X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE W.ι_image_top.le).op
  rw [← Functor.map_comp]
  exact (X.presheaf.map_comp _ _).symm

variable {W : (frameBase F).toScheme.Opens} {a b : Fin (κ + 1)}

def frameBaseLift (ha : W ≤ frameBaseOpen F a) : W.toScheme ⟶ (frameOpen F a).toScheme :=
  IsOpenImmersion.lift (frameBaseInclusion F a) W.ι (by
    rw [Scheme.Opens.range_ι]
    intro x hx
    obtain ⟨y, _, hy⟩ := ha hx
    exact ⟨y, hy⟩)

theorem frameBaseLift_fac (ha : W ≤ frameBaseOpen F a) :
    frameBaseLift ha ≫ frameBaseInclusion F a = W.ι :=
  IsOpenImmersion.lift_fac _ _ _

theorem frameBaseLift_overlap (ha : W ≤ frameBaseOpen F a) (hb : W ≤ frameBaseOpen F b) :
    Overlap (frameBaseLift ha) (frameBaseLift hb) :=
  (frameBaseLift_fac ha).trans (frameBaseLift_fac hb).symm

theorem pointCol_frameBaseLift (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameBaseOpen F a)
    (i : Fin (κ + 1)) :
    pointCol hF (frameBaseLift ha) i = W.topIso.inv
      ((frameBase F).toScheme.presheaf.map (homOfLE ha).op (frameBaseRatio hF a i)) := by
  have h₁ : fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl =
      (Proj.awayToSection 𝒜 (frameDen F a) ≫ (frameOpen F a).topIso.inv).hom := by
    refine congrArg CommRingCat.Hom.hom (congrArg (Proj.awayToSection 𝒜 (frameDen F a) ≫ ·) ?_)
    refine (congrArg (· ≫ (frameOpen F a).topIso.inv)
      ((projSpace κ).presheaf.map_id _)).trans (Category.id_comp _)
  let e := Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)
  have h₂ : (Scheme.ΓSpecIso (.of (Away 𝒜 (frameDen F a)))).inv ≫ e.hom.appTop =
      CommRingCat.ofHom (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl) := by
    rw [h₁]
    exact (Iso.inv_comp_eq _).mpr (Proj.basicOpenToSpec_app_top 𝒜 (frameDen F a))
  have h₃ := ConcreteCategory.congr_hom h₂.symm (ratioInAway hF a i)
  rw [pointCol, appTop_factor_open (frameBaseInclusion F a) ha _ (frameBaseLift_fac ha)]
  refine congrArg W.topIso.inv ?_
  refine congrArg ((frameBase F).toScheme.presheaf.map (homOfLE ha).op) ?_
  exact congrArg ((frameBaseInclusion F a).appIso ⊤).inv h₃

def frameBaseUnit (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameBaseOpen F a) (hb : W ≤ frameBaseOpen F b) :
    Γ((frameBase F).toScheme, W)ˣ :=
  Units.map W.topIso.hom.hom.toMonoidHom ((frameBaseLift_overlap ha hb).unit hF)

theorem frameBaseUnit_val (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameBaseOpen F a) (hb : W ≤ frameBaseOpen F b) :
    (frameBaseUnit hF ha hb).val =
      (frameBase F).toScheme.presheaf.map (homOfLE ha).op (frameBaseRatio hF a b) := by
  change W.topIso.hom ((frameBaseLift_overlap ha hb).unit hF).val = _
  rw [Overlap.unit_eq, pointCol_frameBaseLift, Iso.inv_hom_id_apply]

theorem frameBaseRatio_change (hF : F ∈ 𝒜 ℓ) (ha : W ≤ frameBaseOpen F a)
    (hb : W ≤ frameBaseOpen F b) (i : Fin (κ + 1)) :
    (frameBase F).toScheme.presheaf.map (homOfLE ha).op (frameBaseRatio hF a i) =
      (frameBaseUnit hF ha hb).val *
        (frameBase F).toScheme.presheaf.map (homOfLE hb).op (frameBaseRatio hF b i) := by
  have h := congrFun (pointCol_change hF (frameBaseLift_overlap ha hb)) i
  rw [Pi.smul_apply, smul_eq_mul, pointCol_frameBaseLift, pointCol_frameBaseLift] at h
  have h' := congrArg W.topIso.hom.hom h
  rw [map_mul] at h'
  simp only [Iso.inv_hom_id_apply] at h'
  exact h'

theorem frameBaseRatio_ne_zero (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0) (a b : Fin (κ + 1)) :
    frameBaseRatio hF a b ≠ 0 := by
  have := isDomain_frameBaseOpen hF hne a
  by_cases h : b = a
  · subst b
    rw [frameBaseRatio_self]
    exact one_ne_zero
  rw [frameBaseRatio_eq hF h]
  have hn : dehomog a F ≠ 0 := fun h => hne (dehomog_injective_on_homogeneous hF h)
  exact (map_ne_zero_iff _ (frameBaseRingEquiv hF a).symm.injective).mpr
    ((map_ne_zero_iff _ (away_algebraMap_injective_of_ne_zero hn)).mpr (MvPolynomial.X_ne_zero _))

theorem frameBase_res_injective (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    (ha : W ≤ frameBaseOpen F a) (hW : W = frameBaseOpen F a ⊓ frameBaseOpen F b) :
    Function.Injective ((frameBase F).toScheme.presheaf.map (homOfLE ha).op) ∧
      IsDomain Γ((frameBase F).toScheme, W) := by
  rw [← basicOpen_frameBaseRatio hF] at hW
  subst W
  have := isDomain_frameBaseOpen hF hne a
  have := (isAffineOpen_frameBaseOpen hF a).isLocalization_basicOpen (frameBaseRatio hF a b)
  let T := Γ((frameBase F).toScheme, (frameBase F).toScheme.basicOpen (frameBaseRatio hF a b))
  have hn := frameBaseRatio_ne_zero hF hne a b
  exact ⟨IsLocalization.injective T (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hn)),
    IsLocalization.Away.isDomain (S := T) hn⟩

theorem IsFrame.eq_of_basicOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] {L : X.Modules} {e : Γ(L, U)} (he : IsFrame e)
    {p : Γ(X, U)} (hp : p ≠ 0) {s t : Γ(L, U)}
    (h : modRes (X.basicOpen_le p) s = modRes (X.basicOpen_le p) t) : s = t := by
  have := hU.isLocalization_basicOpen p
  have hi : Function.Injective (algebraMap Γ(X, U) Γ(X, X.basicOpen p)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  obtain ⟨r, rfl⟩ := (he le_rfl).2 s
  obtain ⟨q, rfl⟩ := (he le_rfl).2 t
  change modRes _ (r • _) = modRes _ (q • _) at h
  rw [modRes_smul, modRes_smul] at h
  have hr : r = q := hi (((he.res le_rfl) (X.basicOpen_le p)).1 h)
  rw [hr]

theorem frame_transition_of_common_power {X : Scheme.{u}} {A B V : X.Opens}
    (hV : IsAffineOpen V) [IsDomain Γ(X, V)] (ha : V ≤ A) (hb : V ≤ B)
    {p : Γ(X, A)} {q : Γ(X, B)}
    (hp : X.presheaf.map (homOfLE ha).op p ≠ 0)
    (g : Γ(X, V)ˣ)
    (hg : X.presheaf.map (homOfLE ha).op p = g.val * X.presheaf.map (homOfLE hb).op q)
    (heq : V ⊓ X.basicOpen p = V ⊓ X.basicOpen q)
    {L : X.Modules} {e : Γ(L, A)} {f : Γ(L, B)} (he : IsFrame e)
    {w : Γ(X, X.basicOpen p)ˣ} {z : Γ(X, X.basicOpen q)ˣ}
    (hw : w.val = X.presheaf.map (homOfLE (X.basicOpen_le p)).op p)
    (hz : z.val = X.presheaf.map (homOfLE (X.basicOpen_le q)).op q)
    {c : ℤ}
    (h : ∀ (W : X.Opens) (i : W ≤ X.basicOpen p) (j : W ≤ X.basicOpen q),
      modRes i ((w ^ c) • modRes (X.basicOpen_le p) e) =
      modRes j ((z ^ c) • modRes (X.basicOpen_le q) f)) :
    modRes hb f = (g ^ c) • modRes ha e := by
  let P := X.presheaf.map (homOfLE ha).op p
  let Q := X.presheaf.map (homOfLE hb).op q
  have hPQ : X.basicOpen P = X.basicOpen Q := by
    unfold P Q
    rw [Scheme.basicOpen_res, Scheme.basicOpen_res, heq]
  have i : X.basicOpen P ≤ X.basicOpen p := (X.basicOpen_res p (homOfLE ha).op).trans_le inf_le_right
  have j : X.basicOpen P ≤ X.basicOpen q :=
    (hPQ.trans (X.basicOpen_res q (homOfLE hb).op)).trans_le inf_le_right
  let k := X.basicOpen_le P
  have hw' : (secRes i w).val = X.presheaf.map (homOfLE k).op P := by
    unfold P
    rw [secRes_val, hw, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hz' : (secRes j z).val = X.presheaf.map (homOfLE k).op Q := by
    unfold Q
    rw [secRes_val, hz, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hu : secRes i w = secRes k g * secRes j z := by
    apply Units.ext
    rw [hw', Units.val_mul, hz', secRes_val, ← map_mul]
    exact congrArg (X.presheaf.map (homOfLE k).op) hg
  have hh := h _ i j
  rw [modRes_units_smul, modRes_units_smul, map_zpow, map_zpow, hu,
    mul_zpow, mul_comm, mul_smul, modRes_modRes, modRes_modRes] at hh
  apply (he.res ha).eq_of_basicOpen hV hp
  rw [modRes_units_smul, map_zpow, modRes_modRes, modRes_modRes]
  exact (MulAction.injective (secRes j z ^ c) hh.symm)

theorem IsLineSheaf.exists_transition_frames (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ (c : ℤ) (e : ∀ a, Γ(L, frameBaseOpen F a)), (∀ a, IsFrame (e a)) ∧
      ∀ a b, modRes (inf_le_right : frameBaseOpen F a ⊓ frameBaseOpen F b ≤ _) (e b) =
        (frameBaseUnit hF (a := a) (b := b) inf_le_left inf_le_right ^ c) •
          modRes inf_le_left (e a) := by
  obtain ⟨c, e, he, hw⟩ := hL.exists_power_frames_of_ne_zero hF hne
  refine ⟨c, e, he, fun a b => ?_⟩
  obtain ⟨w, hw₁, hw₂⟩ := hw a
  obtain ⟨z, hz₁, hz₂⟩ := hw b
  obtain ⟨hi, hdom⟩ := frameBase_res_injective hF hne
    (inf_le_left : frameBaseOpen F a ⊓ frameBaseOpen F b ≤ frameBaseOpen F a) (b := b) rfl
  have hp := (map_ne_zero_iff _ hi).mpr (frameBaseRatio_ne_zero hF hne a 0)
  refine frame_transition_of_common_power (isAffineOpen_frameBaseOverlap hF a b)
    inf_le_left inf_le_right hp _ (frameBaseRatio_change hF (a := a) (b := b)
      inf_le_left inf_le_right 0) ?_ (he a) hw₁ hz₁ ?_
  · rw [basicOpen_frameBaseRatio, basicOpen_frameBaseRatio, ← inf_assoc, ← inf_assoc,
      inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right]
  · intro W i j
    rw [← hw₂, ← hz₂, modRes_modRes, modRes_modRes]

theorem frameTop_frameBaseUnit (hF : F ∈ 𝒜 ℓ)
    (ha : W ≤ frameBaseOpen F a) (hb : W ≤ frameBaseOpen F b) :
    frameTop W (frameBaseUnit hF ha hb) = (frameBaseLift_overlap ha hb).unit hF := by
  apply Units.ext
  exact Iso.hom_inv_id_apply W.topIso _

theorem frameBaseUnit_pull (hF : F ∈ 𝒜 ℓ) (c : ℤ)
    (ha : W ≤ frameBaseOpen F a) (hb : W ≤ frameBaseOpen F b)
    {T : Scheme.{0}} (k : T ⟶ W.toScheme) (s : T ⟶ (frameOpen F a).toScheme)
    (t : T ⟶ (frameOpen F b).toScheme) (h : Overlap s t)
    (hk : k ≫ W.ι = s ≫ frameBaseInclusion F a) :
    unitsMap (pullback.lift s t h) (frameOverlapUnit hF a b ^ c) =
      unitsMap k (frameTop W (frameBaseUnit hF ha hb ^ c)) := by
  have hs : k ≫ frameBaseLift ha = s := by
    rw [← cancel_mono (frameBaseInclusion F a), Category.assoc, frameBaseLift_fac, hk]
  rw [unitsMap_frameOverlapUnit_zpow, map_zpow, frameTop_frameBaseUnit, map_zpow]
  congr 1
  apply Units.ext
  rw [Overlap.unit_eq, unitsMap_val, Overlap.unit_eq, ← hs, pointCol_comp]
  rfl

def powerFrameCover {L : (frameBase F).toScheme.Modules}
    (e : ∀ a, Γ(L, frameBaseOpen F a)) (he : ∀ a, IsFrame (e a)) : FrameCover L where
  I := Fin (κ + 1)
  V := frameBaseOpen F
  iSup_eq_top := frameBaseOpen_iSup F
  frame := e
  isFrame := he

theorem powerFrameCover_matches (hF : F ∈ 𝒜 ℓ) (c : ℤ)
    {L : (frameBase F).toScheme.Modules}
    (e : ∀ a, Γ(L, frameBaseOpen F a)) (he : ∀ a, IsFrame (e a))
    (ht : ∀ a b, modRes (inf_le_right : frameBaseOpen F a ⊓ frameBaseOpen F b ≤ _) (e b) =
      (frameBaseUnit hF (a := a) (b := b) inf_le_left inf_le_right ^ c) •
        modRes inf_le_left (e a)) :
    LineAtlas.MatchesRefinement (𝒰 := frameCover F) (𝒱 := (powerFrameCover e he).openCover)
      (fun a b => frameOverlapUnit hF a b ^ c) (powerFrameCover e he).overlapUnit
      (fun a => a) (fun _ => frameBaseLift le_rfl) (fun _ => frameBaseLift_fac le_rfl) := by
  intro a b
  change Fin (κ + 1) at a b
  let H := isPullback_opens_inf (frameBaseOpen F a) (frameBaseOpen F b)
  have htr : (powerFrameCover e he).transitionUnit a b =
      frameBaseUnit hF (a := a) (b := b) inf_le_left inf_le_right ^ c :=
    ((powerFrameCover e he).transitionUnit_unique a b (ht a b)).symm
  change _ = unitsMap H.isoPullback.inv (frameTop _ ((powerFrameCover e he).transitionUnit a b))
  rw [htr]
  refine frameBaseUnit_pull hF c inf_le_left inf_le_right _ _ _ _ ?_
  change H.isoPullback.inv ≫ (frameBaseOpen F a ⊓ frameBaseOpen F b).ι =
    (pullback.fst (frameBaseOpen F a).ι (frameBaseOpen F b).ι ≫
      frameBaseLift (a := a) le_rfl) ≫ frameBaseInclusion F a
  rw [Category.assoc, frameBaseLift_fac]
  exact (congrArg (H.isoPullback.inv ≫ ·)
    (Scheme.homOfLE_ι _ (inf_le_left : frameBaseOpen F a ⊓ frameBaseOpen F b ≤ frameBaseOpen F a)).symm).trans
      (by rw [← Category.assoc, H.isoPullback_inv_fst])

/-- Every line sheaf on the complement has an integer representative,
with an isomorphism of total spaces over the base preserving the zero section. -/
theorem IsLineSheaf.exists_twist_iso (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ (c : ℤ) (φ : lineBundle L hL ≅ twistLine hF c),
      lineBundleZero L hL ≫ φ.hom = (twistAtlas hF c).zeroHom := by
  obtain ⟨c, e, he, ht⟩ := hL.exists_transition_frames hF hne
  let C := powerFrameCover e he
  let D := hL.nonempty_frameCover.some
  have hm := powerFrameCover_matches hF c e he ht
  let A : LineAtlas C.openCover (twistLine hF c) C.overlapUnit :=
    (twistAtlas hF c).refineCover (fun a => a) (fun _ => frameBaseLift le_rfl)
      (fun _ => frameBaseLift_fac le_rfl) hm
  refine ⟨c, D.lineTotalIso C ≪≫ C.lineAtlas.sameUnitsIso A, ?_⟩
  change D.zeroHom ≫ (D.lineTotalIso C).hom ≫ (C.lineAtlas.sameUnitsIso A).hom = _
  rw [← Category.assoc, D.zeroHom_comp_lineTotalIso_hom]
  exact (C.lineAtlas.zero_sameUnitsIso A).trans
    ((twistAtlas hF c).refineCover_zeroHom _ _ _ hm)

/-- The same integer represents the complement of the zero section. -/
theorem IsLineSheaf.exists_puncturedTwist_iso (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {L : (frameBase F).toScheme.Modules} (hL : IsLineSheaf L) :
    ∃ c : ℤ, Nonempty (puncturedLineBundle L hL ≅ puncturedTwist hF c) := by
  obtain ⟨c, φ, hφ⟩ := hL.exists_twist_iso hF hne
  exact ⟨c, ⟨puncturedLineIsoTwistOfZero hF c hL φ hφ⟩⟩

/-- Finite punctured products, including the empty product, over the complement. -/
theorem exists_puncturedLineProduct_iso (hF : F ∈ 𝒜 ℓ) (hne : F ≠ 0)
    {J : Type} [Fintype J] (L : J → (frameBase F).toScheme.Modules)
    (hL : ∀ j, IsLineSheaf (L j)) :
    ∃ c : J → ℤ, Nonempty (puncturedLineProduct L hL ≅ bundleProduct hF c) :=
  exists_bundleProduct_iso_of_zero hF L hL (fun j => (hL j).exists_twist_iso hF hne)

end RatioComparison

end Dehomog



end LaurentCancellation
