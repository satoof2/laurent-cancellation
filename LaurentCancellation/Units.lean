module

public import LaurentCancellation.Cone
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Units on the affine cone and twisted punctured line bundles

For a prime form `F` of positive degree `ℓ`, every unit of `Localization.Away F` is uniquely a
nonzero scalar times an integer power of `F`. Scaling the variables by a primitive `|r|`-th root of
unity fixes `c * F ^ m` if and only if `|r|` divides `ℓ * m`, which forces `r ∣ m` when `r` and
`ℓ` are coprime.

When the ground field is algebraically closed, the scalar units form the unique maximal divisible
subgroup of the unit group, so any group isomorphism between two such unit groups sends a generator
modulo scalars to a scalar multiple of the other generator to the power `±1`.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

/-! ### Units of `Localization.Away F` and scaling by roots of unity -/

section AwayUnits

open MvPolynomial

variable {σ : Type v} {k : Type u} [Field k]

/-- The element `F` as a unit in `Localization.Away F`. -/
def awayUnit (F : MvPolynomial σ k) : (Localization.Away F)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit F).unit

@[simp] theorem awayUnit_val (F : MvPolynomial σ k) :
    (awayUnit F : Localization.Away F) = algebraMap (MvPolynomial σ k) (Localization.Away F) F :=
  rfl

/-- Scalar units inside `Localization.Away F`. -/
def awayConst (F : MvPolynomial σ k) : kˣ →* (Localization.Away F)ˣ :=
  Units.map ((algebraMap (MvPolynomial σ k) (Localization.Away F)).comp C).toMonoidHom

@[simp] theorem awayConst_val (F : MvPolynomial σ k) (c : kˣ) :
    (awayConst F c : Localization.Away F) =
      algebraMap (MvPolynomial σ k) (Localization.Away F) (C (c : k)) :=
  rfl

theorem away_algebraMap_injective {F : MvPolynomial σ k} (hF : F ≠ 0) :
    Function.Injective (algebraMap (MvPolynomial σ k) (Localization.Away F)) :=
  IsLocalization.injective (Localization.Away F)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hF))

/-- Every unit of `Localization.Away F` for a prime polynomial `F` is a scalar times a power of
`F`. -/
theorem exists_eq_awayConst_mul_zpow {F : MvPolynomial σ k} (hFp : Prime F)
    (u : (Localization.Away F)ˣ) :
    ∃ (c : kˣ) (m : ℤ), u = awayConst F c * awayUnit F ^ m := by
  have hinj := away_algebraMap_injective hFp.ne_zero
  obtain ⟨⟨p, ⟨s, m, hm⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers F) (u : Localization.Away F)
  obtain ⟨⟨q, ⟨t, n, hn⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers F)
    ((u⁻¹ : (Localization.Away F)ˣ) : Localization.Away F)
  dsimp only at hp hq
  rw [← hm, map_pow] at hp
  rw [← hn, map_pow] at hq
  have hpq : p * q = F ^ (m + n) := by
    apply hinj
    rw [map_mul, map_pow, pow_add, ← hp, ← hq]
    calc ((u : Localization.Away F) * algebraMap _ _ F ^ m) *
          (((u⁻¹ : (Localization.Away F)ˣ) : Localization.Away F) * algebraMap _ _ F ^ n)
        = ((u : Localization.Away F) * ((u⁻¹ : (Localization.Away F)ˣ) : Localization.Away F)) *
            (algebraMap _ _ F ^ m * algebraMap _ _ F ^ n) := by ring
      _ = algebraMap _ _ F ^ m * algebraMap _ _ F ^ n := by rw [Units.mul_inv, one_mul]
  have hdvd : p ∣ F ^ (m + n) := ⟨q, hpq.symm⟩
  obtain ⟨j, -, w, hw⟩ := (dvd_prime_pow hFp (m + n)).mp hdvd
  have hw_deg : ((w⁻¹ : (MvPolynomial σ k)ˣ) : MvPolynomial σ k).totalDegree = 0 := by
    have h1 := congrArg MvPolynomial.totalDegree w.inv_mul
    rw [totalDegree_mul_of_isDomain w⁻¹.ne_zero w.ne_zero, totalDegree_one] at h1
    omega
  have hc : ((w⁻¹ : (MvPolynomial σ k)ˣ) : MvPolynomial σ k) =
      C (((w⁻¹ : (MvPolynomial σ k)ˣ) : MvPolynomial σ k).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp hw_deg
  set c : k := ((w⁻¹ : (MvPolynomial σ k)ˣ) : MvPolynomial σ k).coeff 0
  have hc0 : c ≠ 0 := by
    rintro hc0
    rw [hc0, map_zero] at hc
    exact w⁻¹.ne_zero hc
  have hp_eq : p = C c * F ^ j := by
    calc p = (p * (w : MvPolynomial σ k)) * ((w⁻¹ : (MvPolynomial σ k)ˣ) : MvPolynomial σ k) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = F ^ j * C c := by rw [hw, hc]
      _ = C c * F ^ j := mul_comm _ _
  refine ⟨Units.mk0 c hc0, (j : ℤ) - m, ?_⟩
  apply Units.ext
  have h1 : (u : Localization.Away F) * algebraMap (MvPolynomial σ k) (Localization.Away F) F ^ m =
      algebraMap (MvPolynomial σ k) (Localization.Away F) (C c) *
        algebraMap (MvPolynomial σ k) (Localization.Away F) F ^ j := by
    rw [hp, hp_eq, map_mul, map_pow]
  have h2 : ((awayUnit F ^ ((j : ℤ) - m) : (Localization.Away F)ˣ) : Localization.Away F) *
      algebraMap _ _ F ^ m = algebraMap _ _ F ^ j := by
    rw [← awayUnit_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val, awayUnit_val]
  have huF : IsUnit (algebraMap (MvPolynomial σ k) (Localization.Away F) F ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit F).pow m
  apply huF.mul_right_cancel
  rw [h1, Units.val_mul, awayConst_val, mul_assoc, h2]
  rfl

/-- The scalar factor and the exponent of `F` in `Localization.Away F` are unique. -/
theorem awayConst_mul_zpow_inj {F : MvPolynomial σ k} (hFp : Prime F)
    {c₁ c₂ : kˣ} {m₁ m₂ : ℤ}
    (h : awayConst F c₁ * awayUnit F ^ m₁ = awayConst F c₂ * awayUnit F ^ m₂) :
    c₁ = c₂ ∧ m₁ = m₂ := by
  have hinj := away_algebraMap_injective hFp.ne_zero
  have hm : m₁ = m₂ := by
    by_contra hne
    have hpow : awayUnit F ^ (m₁ - m₂) = awayConst F (c₂ * c₁⁻¹) := by
      rw [zpow_sub, map_mul, map_inv]
      apply mul_left_cancel (a := awayConst F c₁)
      apply mul_right_cancel (b := awayUnit F ^ m₂)
      calc awayConst F c₁ * (awayUnit F ^ m₁ * (awayUnit F ^ m₂)⁻¹) * awayUnit F ^ m₂
          = awayConst F c₁ * awayUnit F ^ m₁ := by group
        _ = awayConst F c₂ * awayUnit F ^ m₂ := h
        _ = awayConst F c₁ * (awayConst F c₂ * (awayConst F c₁)⁻¹) * awayUnit F ^ m₂ := by
          rw [mul_left_comm (awayConst F c₁), mul_inv_cancel, mul_one]
    have hnat : ∀ (d : ℕ), 0 < d → ∀ (c : kˣ), awayUnit F ^ (d : ℤ) ≠ awayConst F c := by
      intro d hd c hEq
      have hval := congrArg Units.val hEq
      rw [zpow_natCast, Units.val_pow_eq_pow_val, awayUnit_val, awayConst_val, ← map_pow] at hval
      have hFpow : F ^ d = C (c : k) := hinj hval
      have hu : IsUnit (F ^ d) := hFpow ▸ c.isUnit.map C
      exact hFp.not_isUnit ((isUnit_pow_iff hd.ne').mp hu)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < (m₂ - m₁).toNat := by omega
      have heq : awayUnit F ^ ((m₂ - m₁).toNat : ℤ) = awayConst F (c₁ * c₂⁻¹) := by
        rw [Int.toNat_of_nonneg (by omega), ← neg_sub m₁ m₂, zpow_neg, hpow, ← map_inv,
          mul_inv_rev, inv_inv]
      exact hnat _ hpos _ heq
    · have hpos : 0 < (m₁ - m₂).toNat := by omega
      have heq : awayUnit F ^ ((m₁ - m₂).toNat : ℤ) = awayConst F (c₂ * c₁⁻¹) := by
        rwa [Int.toNat_of_nonneg (by omega)]
      exact hnat _ hpos _ heq
  subst hm
  have hc : awayConst F c₁ = awayConst F c₂ := mul_right_cancel h
  have hval := congrArg Units.val hc
  simp only [awayConst_val] at hval
  exact ⟨Units.ext (C_injective σ k (hinj hval)), rfl⟩

/-- The unit group of `Localization.Away F` for a prime polynomial `F` is `kˣ × ℤ`. -/
def awayUnitsEquiv {F : MvPolynomial σ k} (hFp : Prime F) :
    (Localization.Away F)ˣ ≃* kˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective
    ({ toFun := fun p => awayConst F p.1 * awayUnit F ^ (Multiplicative.toAdd p.2)
       map_one' := by simp
       map_mul' := fun p q => by
         simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, zpow_add]
         rw [mul_mul_mul_comm] } : kˣ × Multiplicative ℤ →* (Localization.Away F)ˣ)
    ⟨fun p q h => by
        obtain ⟨h1, h2⟩ := awayConst_mul_zpow_inj hFp h
        exact Prod.ext h1 (Multiplicative.toAdd.injective h2),
      fun u => by
        obtain ⟨c, m, rfl⟩ := exists_eq_awayConst_mul_zpow hFp u
        exact ⟨(c, Multiplicative.ofAdd m), by simp⟩⟩).symm

@[simp] theorem awayUnitsEquiv_symm_apply {F : MvPolynomial σ k} (hFp : Prime F)
    (c : kˣ) (m : ℤ) :
    (awayUnitsEquiv hFp).symm (c, Multiplicative.ofAdd m) =
      awayConst F c * awayUnit F ^ m :=
  rfl

@[simp] theorem awayUnitsEquiv_awayConst {F : MvPolynomial σ k} (hFp : Prime F) (c : kˣ) :
    awayUnitsEquiv hFp (awayConst F c) = (c, 1) := by
  rw [← MulEquiv.eq_symm_apply]
  change awayConst F c = awayConst F c * awayUnit F ^ (0 : ℤ)
  simp

@[simp] theorem awayUnitsEquiv_awayUnit {F : MvPolynomial σ k} (hFp : Prime F) :
    awayUnitsEquiv hFp (awayUnit F) = (1, Multiplicative.ofAdd 1) := by
  rw [← MulEquiv.eq_symm_apply]
  change awayUnit F = awayConst F 1 * awayUnit F ^ (1 : ℤ)
  simp

/-! ### Scaling by a scalar and invariance under roots of unity -/

/-- The `k`-algebra endomorphism of `MvPolynomial σ k` scaling every variable by `ζ`. -/
def mvScale (ζ : kˣ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => C (ζ : k) * X i

@[simp] theorem mvScale_X (ζ : kˣ) (i : σ) :
    mvScale ζ (X i : MvPolynomial σ k) = C (ζ : k) * X i :=
  aeval_X _ i

@[simp] theorem mvScale_C (ζ : kˣ) (a : k) :
    mvScale ζ (C a : MvPolynomial σ k) = C a :=
  aeval_C _ a

/-- Scaling multiplies every homogeneous polynomial of degree `d` by `ζ ^ d`. -/
theorem mvScale_of_isHomogeneous (ζ : kˣ) {d : ℕ} {G : MvPolynomial σ k}
    (hG : G.IsHomogeneous d) :
    mvScale ζ G = C ((ζ : k) ^ d) * G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [monomial_eq, map_mul, mvScale_C]
  simp only [Finsupp.prod]
  rw [map_prod]
  simp only [map_pow, mvScale_X, mul_pow, Finset.prod_mul_distrib]
  simp only [← map_pow C]
  rw [← map_prod C, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- The scaling endomorphism of `Localization.Away F` induced by `X i ↦ ζ * X i` for a
homogeneous polynomial `F`. -/
def awayScale {ℓ : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous ℓ) (ζ : kˣ) :
    Localization.Away F →+* Localization.Away F :=
  IsLocalization.Away.lift F (g := (algebraMap (MvPolynomial σ k) (Localization.Away F)).comp
    (mvScale ζ).toRingHom) (show IsUnit (((algebraMap (MvPolynomial σ k) (Localization.Away F)).comp
      (mvScale ζ).toRingHom) F) by
    change IsUnit (algebraMap (MvPolynomial σ k) (Localization.Away F) (mvScale ζ F))
    rw [mvScale_of_isHomogeneous ζ hF, map_mul]
    exact ((ζ.isUnit.pow ℓ).map C |>.map _).mul (IsLocalization.Away.algebraMap_isUnit F))

@[simp] theorem awayScale_algebraMap {ℓ : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous ℓ)
    (ζ : kˣ) (G : MvPolynomial σ k) :
    awayScale hF ζ (algebraMap (MvPolynomial σ k) (Localization.Away F) G) =
      algebraMap (MvPolynomial σ k) (Localization.Away F) (mvScale ζ G) :=
  IsLocalization.Away.lift_eq F _ G

theorem awayScale_awayConst {ℓ : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous ℓ)
    (ζ c : kˣ) :
    Units.map (awayScale hF ζ).toMonoidHom (awayConst F c) = awayConst F c := by
  ext1
  simp [awayConst_val, awayScale_algebraMap]

theorem awayScale_awayUnit {ℓ : ℕ} {F : MvPolynomial σ k} (hF : F.IsHomogeneous ℓ) (ζ : kˣ) :
    Units.map (awayScale hF ζ).toMonoidHom (awayUnit F) =
      awayConst F (ζ ^ ℓ) * awayUnit F := by
  ext1
  simp [awayUnit_val, awayConst_val, awayScale_algebraMap, mvScale_of_isHomogeneous ζ hF, map_mul]

/-- A unit `c * F ^ m` is fixed by scaling by `ζ` if and only if `ζ ^ (ℓ * m) = 1`. -/
theorem awayScale_fixed_iff {ℓ : ℕ} {F : MvPolynomial σ k} (hFp : Prime F)
    (hF : F.IsHomogeneous ℓ) (ζ c : kˣ) (m : ℤ) :
    Units.map (awayScale hF ζ).toMonoidHom (awayConst F c * awayUnit F ^ m) =
        awayConst F c * awayUnit F ^ m ↔
      ζ ^ ((ℓ : ℤ) * m) = 1 := by
  rw [map_mul, map_zpow, awayScale_awayConst, awayScale_awayUnit, mul_zpow, ← map_zpow,
    ← mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_mul]
  constructor
  · intro h
    have hc := (awayConst_mul_zpow_inj hFp h).1
    exact mul_left_cancel (a := c) (hc.trans (mul_one c).symm)
  · intro h
    rw [h, mul_one]

/-- If `c * F ^ m` is fixed by scaling by a primitive `|r|`-th root of unity and `r` is coprime to
`ℓ`, then `r` divides `m`. -/
theorem dvd_of_awayScale_fixed {ℓ : ℕ} {F : MvPolynomial σ k} (hFp : Prime F)
    (hF : F.IsHomogeneous ℓ) {r : ℤ} {ζ : kˣ} (hζ : IsPrimitiveRoot (ζ : k) r.natAbs)
    (hcop : IsCoprime r (ℓ : ℤ)) {c : kˣ} {m : ℤ}
    (hfix : Units.map (awayScale hF ζ).toMonoidHom (awayConst F c * awayUnit F ^ m) =
      awayConst F c * awayUnit F ^ m) :
    r ∣ m := by
  have h1 : (ζ : k) ^ ((ℓ : ℤ) * m) = 1 := by
    have h := (awayScale_fixed_iff hFp hF ζ c m).mp hfix
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_one] using congrArg Units.val h
  have hdvd : (r.natAbs : ℤ) ∣ (ℓ : ℤ) * m := (hζ.zpow_eq_one_iff_dvd _).mp h1
  have hr : r ∣ (ℓ : ℤ) * m := Int.natAbs_dvd.mp hdvd
  exact hcop.dvd_of_dvd_mul_left hr

end AwayUnits

/-! ### Divisible subgroups and the sign of an isomorphism -/

section DivisibleSign

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, the divisible elements of `kˣ × ℤ` are the scalars. -/
theorem isDivisible_iff_snd_eq_one {G : Type*} [CommGroup G]
    (e : G ≃* kˣ × Multiplicative ℤ) (g : G) :
    (∀ n : ℕ, 0 < n → ∃ w : G, w ^ n = g) ↔ (e g).2 = 1 := by
  constructor
  · intro hdiv
    set m : ℤ := Multiplicative.toAdd (e g).2
    obtain ⟨w, hw⟩ := hdiv (m.natAbs + 1) (Nat.succ_pos _)
    have h2 : (e w).2 ^ (m.natAbs + 1) = (e g).2 := by
      have := congrArg (fun x => (e x).2) hw
      rw [map_pow] at this
      exact this
    have hmul : ((m.natAbs + 1 : ℕ) : ℤ) * Multiplicative.toAdd (e w).2 = m := by
      have := congrArg Multiplicative.toAdd h2
      simpa only [toAdd_pow, nsmul_eq_mul] using this
    have hdvd : ((m.natAbs + 1 : ℕ) : ℤ) ∣ m := ⟨_, hmul.symm⟩
    have hm0 : m = 0 := by
      have hnat : m.natAbs + 1 ∣ m.natAbs := Int.ofNat_dvd_left.mp hdvd
      by_contra hne
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat
      omega
    exact Multiplicative.toAdd.injective (hm0.trans toAdd_one.symm)
  · intro h2 n hn
    let p : Polynomial k := Polynomial.X ^ n - Polynomial.C ((e g).1 : k)
    have hdeg : p.degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hn]
      exact_mod_cast hn.ne'
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
    have han : a ^ n = ((e g).1 : k) := by
      have : a ^ n - ((e g).1 : k) = 0 := by
        simpa [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using ha
      exact sub_eq_zero.mp this
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at han
      exact (e g).1.ne_zero han.symm
    refine ⟨e.symm (Units.mk0 a ha0, 1), ?_⟩
    apply e.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    ext
    · simp [han]
    · simp [h2]

/-- Any group isomorphism between two groups isomorphic to `kˣ × ℤ` (with `k` algebraically closed)
carries a generator modulo scalars to an element of exponent `±1`. -/
theorem mulEquiv_snd_eq_pm_one {G H : Type*} [CommGroup G] [CommGroup H]
    (eG : G ≃* kˣ × Multiplicative ℤ) (eH : H ≃* kˣ × Multiplicative ℤ)
    (φ : H ≃* G) {h : H} (hh : (eH h).2 = Multiplicative.ofAdd 1) :
    (eG (φ h)).2 = Multiplicative.ofAdd 1 ∨ (eG (φ h)).2 = Multiplicative.ofAdd (-1) := by
  have hdiv_pres : ∀ x : H, (eH x).2 = 1 → (eG (φ x)).2 = 1 := by
    intro x hx
    rw [← isDivisible_iff_snd_eq_one eG]
    intro n hn
    obtain ⟨w, hw⟩ := (isDivisible_iff_snd_eq_one eH x).mpr hx n hn
    exact ⟨φ w, by rw [← map_pow, hw]⟩
  set g₀ : G := eG.symm (1, Multiplicative.ofAdd 1)
  set a : ℤ := Multiplicative.toAdd (eG (φ h)).2
  set b : ℤ := Multiplicative.toAdd (eH (φ.symm g₀)).2
  have hscalar : (eH (φ.symm g₀ * h ^ (-b))).2 = 1 := by
    rw [map_mul, map_zpow, Prod.snd_mul]
    apply Multiplicative.toAdd.injective
    simp [hh, b]
  have hφ : (eG (g₀ * (φ h) ^ (-b))).2 = 1 := by
    have := hdiv_pres _ hscalar
    rwa [map_mul, map_zpow, MulEquiv.apply_symm_apply] at this
  have hab : 1 + (-b) * a = 0 := by
    have := congrArg Multiplicative.toAdd hφ
    simpa [g₀, a, mul_comm] using this
  have hmul : a * b = 1 := by linarith
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨b, hmul.symm⟩) with ha | ha
  · left
    exact Multiplicative.toAdd.injective (by simpa [a] using ha)
  · right
    exact Multiplicative.toAdd.injective (by simpa [a] using ha)

end DivisibleSign

/-! ### Gluing global units and injectivity of power maps on Laurent polynomials -/

section GluingUnits

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial

/-- Two global units are equal if they agree on every member of an open cover. -/
theorem units_eq_of_cover {X : Scheme.{u}} (𝒱 : Scheme.OpenCover.{v} X)
    {u w : Γ(X, ⊤)ˣ} (h : ∀ a, unitsMap (𝒱.f a) u = unitsMap (𝒱.f a) w) : u = w := by
  apply (absTorusEquiv X).symm.injective
  refine 𝒱.hom_ext _ _ fun a => ?_
  apply (absTorusEquiv (𝒱.X a)).injective
  rw [absTorusEquiv_comp, absTorusEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h a

/-- Glue a compatible family of units on an open cover into a global unit. -/
def glueUnits {X : Scheme.{u}} (𝒱 : Scheme.OpenCover.{v} X)
    (u : ∀ a, Γ(𝒱.X a, ⊤)ˣ)
    (h : ∀ a b, unitsMap (pullback.fst (𝒱.f a) (𝒱.f b)) (u a) =
      unitsMap (pullback.snd (𝒱.f a) (𝒱.f b)) (u b)) : Γ(X, ⊤)ˣ :=
  absTorusEquiv X (𝒱.glueMorphisms (fun a => (absTorusEquiv (𝒱.X a)).symm (u a)) fun a b => by
    apply (absTorusEquiv _).injective
    rw [absTorusEquiv_comp, absTorusEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h a b)

theorem unitsMap_glueUnits {X : Scheme.{u}} (𝒱 : Scheme.OpenCover.{v} X)
    (u : ∀ a, Γ(𝒱.X a, ⊤)ˣ)
    (h : ∀ a b, unitsMap (pullback.fst (𝒱.f a) (𝒱.f b)) (u a) =
      unitsMap (pullback.snd (𝒱.f a) (𝒱.f b)) (u b)) (a : 𝒱.I₀) :
    unitsMap (𝒱.f a) (glueUnits 𝒱 u h) = u a := by
  rw [glueUnits, ← absTorusEquiv_comp, 𝒱.ι_glueMorphisms, Equiv.apply_symm_apply]

/-- Raising the Laurent variable `T` to a nonzero integer power `r` is an injective ring
endomorphism. -/
theorem eval₂_tUnit_zpow_injective {R : Type*} [CommRing R] {r : ℤ} (hr : r ≠ 0) :
    Function.Injective (eval₂ (C : R →+* R[T;T⁻¹]) (tUnit R ^ r)) := by
  have hcoeff : ∀ (p : R[T;T⁻¹]) (n : ℤ),
      (eval₂ (C : R →+* R[T;T⁻¹]) (tUnit R ^ r) p).coeff (r * n) = p.coeff n := by
    intro p n
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T m a =>
      rw [RingHom.map_mul, eval₂_C, eval₂_T, ← zpow_mul, tUnit_zpow, ← single_eq_C_mul_T,
        ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hmn : m = n
      · subst hmn
        simp
      · have hrmn : r * m ≠ r * n := fun h => hmn (mul_left_cancel₀ hr h)
        simp [hmn, hrmn]
  intro p q hpq
  ext n
  rw [← hcoeff p n, ← hcoeff q n, hpq]

end GluingUnits

/-! ### Global units, power maps, and scaling on `D(F)` and `(𝒪(-r))ˣ` -/

section ProjectiveUnits

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization LaurentPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)

/-- The element `F` as a global unit on the affine cone `D(F)`. -/
def coneFUnit (F : MvPolynomial (Fin (κ + 1)) ℂ) : Γ(cone F, ⊤)ˣ :=
  (specUnits (.of (Localization.Away F))).symm (awayUnit F)

/-- Scalar units on the affine cone `D(F)`. -/
def coneConst (F : MvPolynomial (Fin (κ + 1)) ℂ) : ℂˣ →* Γ(cone F, ⊤)ˣ :=
  (specUnits (.of (Localization.Away F))).symm.toMonoidHom.comp (awayConst F)

/-- The unit group of the affine cone `D(F)` for a prime form `F` is `ℂˣ × ℤ`. -/
def coneUnitsEquiv (hFp : Prime F) : Γ(cone F, ⊤)ˣ ≃* ℂˣ × Multiplicative ℤ :=
  (specUnits (.of (Localization.Away F))).trans (awayUnitsEquiv hFp)

@[simp] theorem coneUnitsEquiv_symm_apply (hFp : Prime F) (c : ℂˣ) (m : ℤ) :
    (coneUnitsEquiv hFp).symm (c, Multiplicative.ofAdd m) = coneConst F c * coneFUnit F ^ m := by
  change (specUnits (.of (Localization.Away F))).symm
      ((awayUnitsEquiv hFp).symm (c, Multiplicative.ofAdd m)) = _
  rw [awayUnitsEquiv_symm_apply, map_mul, map_zpow]
  rfl

@[simp] theorem coneUnitsEquiv_coneFUnit (hFp : Prime F) :
    coneUnitsEquiv hFp (coneFUnit F) = (1, Multiplicative.ofAdd 1) := by
  change awayUnitsEquiv hFp (specUnits (.of (Localization.Away F))
    ((specUnits (.of (Localization.Away F))).symm (awayUnit F))) = _
  rw [MulEquiv.apply_symm_apply, awayUnitsEquiv_awayUnit]

@[simp] theorem coneUnitsEquiv_coneConst (hFp : Prime F) (c : ℂˣ) :
    coneUnitsEquiv hFp (coneConst F c) = (c, 1) := by
  change awayUnitsEquiv hFp (specUnits (.of (Localization.Away F))
    ((specUnits (.of (Localization.Away F))).symm (awayConst F c))) = _
  rw [MulEquiv.apply_symm_apply, awayUnitsEquiv_awayConst]

theorem unitsMap_coneFUnit {V : Scheme.{0}} (m : V ⟶ cone F) :
    (unitsMap m (coneFUnit F) : Γ(V, ⊤)) = conePull m (algebraMap _ _ F) :=
  rfl

theorem unitsMap_coneConst {V : Scheme.{0}} (m : V ⟶ cone F) (c : ℂˣ) :
    (unitsMap m (coneConst F c) : Γ(V, ⊤)) =
      conePull m (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C (c : ℂ))) :=
  rfl

/-- Scalar units on `D₊(F)`. -/
def baseConst (F : MvPolynomial (Fin (κ + 1)) ℂ) : ℂˣ →* Γ((frameBase F).toScheme, ⊤)ˣ :=
  Units.map ((fractionHom (W := frameBase F) (t := F) le_rfl).comp (constAway F)).toMonoidHom

/-- Scalar units on any scheme over `D₊(F)`. -/
def overConst (T : Over (frameBase F).toScheme) : ℂˣ →* Γ(T.left, ⊤)ˣ :=
  (unitsMap T.hom).comp (baseConst F)

theorem unitsMap_overConst {T T' : Over (frameBase F).toScheme} (f : T ⟶ T') (c : ℂˣ) :
    unitsMap f.left (overConst T' c) = overConst T c := by
  change unitsMap f.left (unitsMap T'.hom (baseConst F c)) = unitsMap T.hom (baseConst F c)
  rw [← unitsMap_comp, Over.w]

theorem overConst_coneOver (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) (c : ℂˣ) :
    overConst (coneOver hF hℓ) c = coneConst F c := by
  ext1
  have h := conePull_C hF hℓ (𝟙 (cone F)) (c : ℂ)
  rw [Category.id_comp] at h
  exact h.symm

section TwistUnit

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (r : ℤ)

theorem twistUnit_piece_eq (a b : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ (puncturedTwist hF (-r)).left) (s : W ⟶ (frameCover F).X a)
    (t : W ⟶ (frameCover F).X b)
    (hs : k ≫ (puncturedTwist hF (-r)).hom = s ≫ (frameCover F).f a)
    (ht : k ≫ (puncturedTwist hF (-r)).hom = t ≫ (frameCover F).f b) :
    puncturedTwistCoord hF (-r) a k s hs ^ (ℓ : ℤ) * unitsMap s (equationUnit hF a) ^ r =
      puncturedTwistCoord hF (-r) b k t ht ^ (ℓ : ℤ) * unitsMap t (equationUnit hF b) ^ r := by
  have huchange := twist_isLineTransition hF (-r) a b k s t hs ht
  have hfchange : unitsMap s (equationUnit hF a) =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (frameOverlapUnit hF a b ^ (ℓ : ℤ)) *
        unitsMap t (equationUnit hF b) := by
    rw [← equationUnits_at hF (puncturedTwist hF (-r)) a k s hs,
      ← equationUnits_at hF (puncturedTwist hF (-r)) b k t ht]
    exact (equationUnits hF (puncturedTwist hF (-r))).change a b k s t hs ht
  change lineCoord (twistTrivialization hF (-r) a).hom k s hs ^ (ℓ : ℤ) *
      unitsMap s (equationUnit hF a) ^ r =
    lineCoord (twistTrivialization hF (-r) b).hom k t ht ^ (ℓ : ℤ) *
      unitsMap t (equationUnit hF b) ^ r
  rw [huchange, hfchange, mul_zpow, mul_zpow, map_zpow, map_zpow, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add]
  have hexp : (-r) * (ℓ : ℤ) + (ℓ : ℤ) * r = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

theorem twistUnit_compat (a b : Fin (κ + 1)) :
    unitsMap (pullback.fst
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
      (puncturedTwistCoord hF (-r) a
          (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          pullback.condition ^ (ℓ : ℤ) *
        unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (equationUnit hF a) ^ r) =
    unitsMap (pullback.snd
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
      (puncturedTwistCoord hF (-r) b
          (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b))
          (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f b))
          pullback.condition ^ (ℓ : ℤ) *
        unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f b))
          (equationUnit hF b) ^ r) := by
  have hk : pullback.snd
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b) =
    pullback.fst
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a) :=
    pullback.condition.symm
  have hs : (pullback.fst
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a)) ≫
      (puncturedTwist hF (-r)).hom =
      (pullback.fst
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a)) ≫
        (frameCover F).f a := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have ht : (pullback.fst
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a)) ≫
      (puncturedTwist hF (-r)).hom =
      (pullback.snd
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
      pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f b)) ≫
        (frameCover F).f b := by
    rw [← hk, Category.assoc, pullback.condition, Category.assoc]
  have hu₁ := (lineCoord_comp (twistTrivialization hF (-r) a).hom
    (pullback.fst
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
    (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
    (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
    pullback.condition hs).symm
  have hu₂ := ((lineCoord_comp (twistTrivialization hF (-r) b).hom
    (pullback.snd
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
    (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b))
    (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f b))
    pullback.condition (by rw [hk]; exact ht)).symm).trans
    (lineCoord_congr _ hk rfl _ ht)
  have hf₁ := (unitsMap_comp
    (pullback.fst
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
    (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
    (equationUnit hF a)).symm
  have hf₂ := (unitsMap_comp
    (pullback.snd
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
      (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f b)))
    (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f b))
    (equationUnit hF b)).symm
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    ((map_zpow _ _ _).trans (congrArg (· ^ (ℓ : ℤ)) hu₁))
    ((map_zpow _ _ _).trans (congrArg (· ^ r) hf₁)))).trans ?_
  refine (twistUnit_piece_eq hF r a b _ _ _ hs ht).trans ?_
  exact ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    ((map_zpow _ _ _).trans (congrArg (· ^ (ℓ : ℤ)) hu₂))
    ((map_zpow _ _ _).trans (congrArg (· ^ r) hf₂)))).symm

/-- The global unit `s = w ^ ℓ * F ^ r` on `(𝒪(-r))ˣ` over `D₊(F)`. -/
def twistUnit : Γ((puncturedTwist hF (-r)).left, ⊤)ˣ :=
  glueUnits ((frameCover F).pullback₁ (puncturedTwist hF (-r)).hom)
    (fun a =>
      puncturedTwistCoord hF (-r) a
          (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          pullback.condition ^ (ℓ : ℤ) *
        unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (equationUnit hF a) ^ r)
    (fun a b => twistUnit_compat hF r a b)

/-- In frame `a`, the global unit `s` equals `u_a ^ ℓ * f_a ^ r`. -/
theorem unitsMap_twistUnit (a : Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ (puncturedTwist hF (-r)).left) (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF (-r)).hom = t ≫ (frameCover F).f a) :
    unitsMap p (twistUnit hF r) =
      puncturedTwistCoord hF (-r) a p t h ^ (ℓ : ℤ) * unitsMap t (equationUnit hF a) ^ r := by
  have hp : pullback.lift p t h ≫ pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a) =
      p := pullback.lift_fst _ _ _
  have ht : pullback.lift p t h ≫ pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a) =
      t := pullback.lift_snd _ _ _
  conv_lhs => rw [← hp]
  rw [unitsMap_comp]
  have hg : unitsMap (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
      (twistUnit hF r) =
      puncturedTwistCoord hF (-r) a
          (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          pullback.condition ^ (ℓ : ℤ) *
        unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
          (equationUnit hF a) ^ r :=
    unitsMap_glueUnits ((frameCover F).pullback₁ (puncturedTwist hF (-r)).hom) _ _ a
  rw [hg, map_mul, map_zpow, map_zpow]
  have hu : unitsMap (pullback.lift p t h)
      (puncturedTwistCoord hF (-r) a (pullback.fst _ _) (pullback.snd _ _) pullback.condition) =
      puncturedTwistCoord hF (-r) a p t h :=
    (lineCoord_comp _ _ _ _ _ (by rw [hp, ht]; exact h)).symm.trans (lineCoord_congr _ hp ht _ h)
  have hf : unitsMap (pullback.lift p t h)
      (unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f a))
        (equationUnit hF a)) = unitsMap t (equationUnit hF a) :=
    (unitsMap_comp _ _ _).symm.trans (unitsMap_congr ht _)
  rw [hu, hf]

end TwistUnit

section PowerMap

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hℓ : 0 < ℓ) (r : ℤ)

/-- The family of units `x_a ^ r` on `D(F)`, with transition cocycle of `𝒪(-r)`. -/
def conePowerUnits : TwistUnits hF (-r) (coneOver hF hℓ) where
  unit a := (coneUnits hF hℓ).unit a ^ r
  change a b W k s t hs ht := by
    rw [map_zpow, map_zpow, (coneUnits hF hℓ).change a b k s t hs ht, mul_zpow, map_zpow,
      ← zpow_mul, neg_one_mul, map_zpow]

/-- The power morphism `p : D(F) ⟶ (𝒪(-r))ˣ` sending `x` to `x ^ r`. -/
def conePowerHom : coneOver hF hℓ ⟶ puncturedTwist hF (-r) :=
  (puncturedTwistEquiv hF (-r) _).symm (conePowerUnits hF hℓ r)

theorem conePowerHom_coord (a : Fin (κ + 1)) {W : Scheme.{0}} (k : W ⟶ cone F)
    (t : W ⟶ (frameCover F).X a) (h : k ≫ coneProj hF hℓ = t ≫ (frameCover F).f a) :
    puncturedTwistCoord hF (-r) a (k ≫ (conePowerHom hF hℓ r).left) t
        (twist_point_hom (conePowerHom hF hℓ r) a h) =
      (isUnit_coneCoord h).unit ^ r := by
  refine (lineCoord_ofUnitSections (twist_isLineTransition hF (-r))
    (conePowerUnits hF hℓ r) a k t h).trans ?_
  refine (map_zpow (unitsMap (pullback.lift k t h)) ((coneUnits hF hℓ).unit a) r).trans ?_
  congr 1
  ext1
  change (pullback.lift k t h).appTop.hom (coneCoord (pullback.fst _ _) a) = coneCoord k a
  rw [← coneCoord_comp, pullback.lift_fst]

/-- Pulling back the global unit `s` along `p : x ↦ x ^ r` gives `F ^ r`. -/
theorem unitsMap_conePowerHom_twistUnit :
    unitsMap (conePowerHom hF hℓ r).left (twistUnit hF r) = coneFUnit F ^ r := by
  refine units_eq_of_cover ((frameCover F).pullback₁ (coneProj hF hℓ)) fun (a : Fin (κ + 1)) => ?_
  change unitsMap (pullback.fst (coneProj hF hℓ) ((frameCover F).f a))
      (unitsMap (conePowerHom hF hℓ r).left (twistUnit hF r)) =
    unitsMap (pullback.fst (coneProj hF hℓ) ((frameCover F).f a)) (coneFUnit F ^ r)
  have hcomp : unitsMap (pullback.fst (coneProj hF hℓ) ((frameCover F).f a))
      (unitsMap (conePowerHom hF hℓ r).left (twistUnit hF r)) =
      unitsMap (pullback.fst (coneProj hF hℓ) ((frameCover F).f a) ≫
        (conePowerHom hF hℓ r).left) (twistUnit hF r) :=
    (unitsMap_comp (Y := cone F) _ _ _).symm
  refine hcomp.trans ?_
  refine (unitsMap_twistUnit hF r a _ (pullback.snd (coneProj hF hℓ) ((frameCover F).f a))
    (twist_point_hom (conePowerHom hF hℓ r) a pullback.condition)).trans ?_
  have hc := conePowerHom_coord hF hℓ r a (pullback.fst (coneProj hF hℓ) ((frameCover F).f a))
    (pullback.snd (coneProj hF hℓ) ((frameCover F).f a)) pullback.condition
  refine (congrArg (fun u => u ^ (ℓ : ℤ) * _) hc).trans ?_
  rw [← zpow_mul, mul_comm r (ℓ : ℤ), zpow_mul, ← mul_zpow, map_zpow]
  congr 1
  ext1
  rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, unitsMap_coneFUnit]
  exact (conePull_equation (hF := hF) (hℓ := hℓ) pullback.condition).symm

/-- For `r ≠ 0`, pullback of global units along `p : x ↦ x ^ r` is injective. -/
theorem unitsMap_conePowerHom_injective (hr : r ≠ 0) :
    Function.Injective (unitsMap (conePowerHom hF hℓ r).left) := by
  intro u v huv
  refine units_eq_of_cover ((frameCover F).pullback₁ (puncturedTwist hF (-r)).hom)
    fun (a : Fin (κ + 1)) => ?_
  let A : CommRingCat.{0} := .of (Away 𝒜 (frameDen F a))
  let eA : Spec A ≅ (frameCover F).X a :=
    (Proj.basicOpenIsoSpec 𝒜 (frameDen F a) (frameDen_mem hF a) (Nat.succ_pos ℓ)).symm
  let qChart : Spec (laurentRing A) ⟶ (puncturedTwist hF (-r)).left :=
    unitPoint (twistTrivialization hF (-r) a) (laurentFst A ≫ eA.hom) (laurentUnit A)
  let qChartInv : pullback (puncturedTwist hF (-r)).hom ((frameCover F).f a) ⟶
      Spec (laurentRing A) :=
    (laurentSpecEquiv _ A).symm
      (pullback.snd _ _ ≫ eA.inv,
        puncturedTwistCoord hF (-r) a (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
  have hqInv : qChartInv ≫ qChart =
      pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f a) := by
    have hproj : qChartInv ≫ laurentFst A ≫ eA.hom = pullback.snd _ _ := by
      rw [← Category.assoc]
      have h1 : qChartInv ≫ laurentFst A = pullback.snd _ _ ≫ eA.inv :=
        congrArg Prod.fst ((laurentSpecEquiv _ A).apply_symm_apply _)
      rw [h1, Category.assoc, eA.inv_hom_id, Category.comp_id]
    have hunit : unitsMap qChartInv (laurentUnit A) =
        puncturedTwistCoord hF (-r) a (pullback.fst _ _) (pullback.snd _ _) pullback.condition :=
      congrArg Prod.snd ((laurentSpecEquiv _ A).apply_symm_apply _)
    have hqhom : (qChartInv ≫ qChart) ≫ (puncturedTwist hF (-r)).hom =
        pullback.snd _ _ ≫ (frameCover F).f a := by
      rw [Category.assoc, unitPoint_hom, ← Category.assoc, hproj]
    refine lineCoord_injective (twistTrivialization hF (-r) a) (hp := hqhom)
      (hq := pullback.condition) ?_
    refine (lineCoord_congr _ (comp_unitPoint _ qChartInv _ _) hproj.symm hqhom
      (unitPoint_hom _ _ _)).trans ?_
    rw [lineCoord_unitPoint, hunit]
    exact lineCoord_congr _ rfl rfl _ _
  let pChart : Spec (laurentRing A) ⟶ cone F :=
    conePoint hF (laurentFst A ≫ eA.hom) (laurentUnit A)
  let laurentPow : Spec (laurentRing A) ⟶ Spec (laurentRing A) :=
    Spec.map (CommRingCat.ofHom (eval₂ (C : A →+* A[T;T⁻¹]) (tUnit A ^ r)))
  have hpowFst : laurentPow ≫ laurentFst A = laurentFst A := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext1
    exact eval₂_comp_C _ _
  have hpowUnit : unitsMap laurentPow (laurentUnit A) = laurentUnit A ^ r := by
    change unitsMap (Spec.map _) ((specUnits (laurentRing A)).symm (tUnit A)) = _
    rw [unitsMap_specMap_symm]
    change (specUnits (laurentRing A)).symm
      (Units.map (eval₂ (C : A →+* A[T;T⁻¹]) (tUnit A ^ r)).toMonoidHom (tUnit A)) = _
    rw [map_eval₂_tUnit, map_zpow]
    rfl
  have hcomm : pChart ≫ (conePowerHom hF hℓ r).left = laurentPow ≫ qChart := by
    have hp_proj : pChart ≫ coneProj hF hℓ = (laurentFst A ≫ eA.hom) ≫ (frameCover F).f a :=
      conePoint_proj hF hℓ _ _
    have h1 : (pChart ≫ (conePowerHom hF hℓ r).left) ≫ (puncturedTwist hF (-r)).hom =
        (laurentFst A ≫ eA.hom) ≫ (frameCover F).f a :=
      twist_point_hom (conePowerHom hF hℓ r) a hp_proj
    have h2 : (laurentPow ≫ qChart) ≫ (puncturedTwist hF (-r)).hom =
        (laurentFst A ≫ eA.hom) ≫ (frameCover F).f a := by
      rw [Category.assoc, unitPoint_hom, ← Category.assoc, ← Category.assoc, hpowFst]
    have hpow_base : laurentPow ≫ laurentFst A ≫ eA.hom = laurentFst A ≫ eA.hom := by
      rw [← Category.assoc, hpowFst]
    refine lineCoord_injective (twistTrivialization hF (-r) a) (hp := h1) (hq := h2) ?_
    refine (conePowerHom_coord hF hℓ r a pChart _ hp_proj).trans ?_
    refine Eq.trans ?_ ((lineCoord_congr _ (comp_unitPoint _ laurentPow _ _) hpow_base.symm h2
      (unitPoint_hom _ _ _)).trans (lineCoord_unitPoint _ _ _ _)).symm
    rw [hpowUnit]
    congr 1
    ext1
    change coneCoord pChart a = (laurentUnit A : Γ(Spec (laurentRing A), ⊤))
    rw [coneCoord_conePoint, pointCol_self, mul_one]
  have hpow_eq : unitsMap laurentPow (unitsMap qChart u) =
      unitsMap laurentPow (unitsMap qChart v) := by
    calc unitsMap laurentPow (unitsMap qChart u)
        = unitsMap (laurentPow ≫ qChart) u := (unitsMap_comp _ _ _).symm
      _ = unitsMap (pChart ≫ (conePowerHom hF hℓ r).left) u := by rw [← hcomm]
      _ = unitsMap pChart (unitsMap (conePowerHom hF hℓ r).left u) :=
          unitsMap_comp (Y := cone F) _ _ _
      _ = unitsMap pChart (unitsMap (conePowerHom hF hℓ r).left v) := by rw [huv]
      _ = unitsMap (pChart ≫ (conePowerHom hF hℓ r).left) v :=
          (unitsMap_comp (Y := cone F) _ _ _).symm
      _ = unitsMap (laurentPow ≫ qChart) v := by rw [hcomm]
      _ = unitsMap laurentPow (unitsMap qChart v) := unitsMap_comp _ _ _
  have hq_eq : unitsMap qChart u = unitsMap qChart v := by
    apply (specUnits (laurentRing A)).injective
    apply Units.ext
    apply eval₂_tUnit_zpow_injective (R := A) hr
    have hspec := congrArg (specUnits (laurentRing A)) hpow_eq
    change specUnits (laurentRing A) (unitsMap (Spec.map _) (unitsMap qChart u)) =
      specUnits (laurentRing A) (unitsMap (Spec.map _) (unitsMap qChart v)) at hspec
    rw [unitsMap_specMap, unitsMap_specMap] at hspec
    exact congrArg Units.val hspec
  change unitsMap (pullback.fst _ _) u = unitsMap (pullback.fst _ _) v
  rw [← hqInv, unitsMap_comp, unitsMap_comp, hq_eq]

end PowerMap

/-! ### Scaling on the cone, unit group of `(𝒪(-r))ˣ`, and abstract isomorphisms -/

section ScalingAndUnits

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hℓ : 0 < ℓ)

/-- The scaling endomorphism `x ↦ ζ • x` of the affine cone `D(F)`. -/
def coneScale (ζ : ℂˣ) : cone F ⟶ cone F :=
  Spec.map (CommRingCat.ofHom (awayScale (show F.IsHomogeneous ℓ from hF) ζ))

theorem conePull_coneScale (ζ : ℂˣ) :
    conePull (coneScale hF ζ) =
      (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom.comp
        (awayScale (show F.IsHomogeneous ℓ from hF) ζ) := by
  change ((Scheme.ΓSpecIso (.of (Localization.Away F))).inv ≫
    (Spec.map (CommRingCat.ofHom
      (awayScale (show F.IsHomogeneous ℓ from hF) ζ))).appTop).hom = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem coneCoord_comp_coneScale {W : Scheme.{0}} (m : W ⟶ cone F) (ζ : ℂˣ) (i : Fin (κ + 1)) :
    coneCoord (m ≫ coneScale hF ζ) i =
      conePull m (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
        (MvPolynomial.C (ζ : ℂ))) * coneCoord m i := by
  rw [coneCoord, conePull_comp]
  have h1 : conePull (coneScale hF ζ)
      (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) (x i)) =
      (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom
        (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F)
            (MvPolynomial.C (ζ : ℂ)) *
          algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) (x i)) := by
    rw [conePull_coneScale, RingHom.comp_apply, awayScale_algebraMap, mvScale_X, map_mul]
  rw [RingHom.comp_apply, h1, map_mul, map_mul]
  rfl

/-- Scaling `x ↦ ζ • x` preserves the projection `D(F) ⟶ D₊(F)`. -/
theorem coneScale_proj (ζ : ℂˣ) : coneScale hF ζ ≫ coneProj hF hℓ = coneProj hF hℓ := by
  rw [comp_coneProj_eq_iff]
  intro s
  obtain ⟨n, G, hG, rfl⟩ := Away.mk_surjective 𝒜 hF s
  have hF' : F.IsHomogeneous ℓ := hF
  have hG' : G.IsHomogeneous (n • ℓ) := hG
  have hval : (Away.mk 𝒜 hF n G hG).val *
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) F ^ n =
      algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) G := by
    rw [Away.val_mk, ← map_pow, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, Submonoid.coe_one]
    ring
  have hfix : awayScale hF' ζ (Away.mk 𝒜 hF n G hG).val = (Away.mk 𝒜 hF n G hG).val := by
    have hU' : IsUnit (awayScale hF' ζ
        (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) (Localization.Away F) F ^ n)) :=
      ((IsLocalization.Away.algebraMap_isUnit F).pow n).map _
    apply hU'.mul_right_cancel
    rw [← map_mul, hval, awayScale_algebraMap, map_pow, awayScale_algebraMap,
      mvScale_of_isHomogeneous ζ hG', mvScale_of_isHomogeneous ζ hF', map_mul, map_mul, mul_pow,
      ← map_pow, ← map_pow MvPolynomial.C, ← pow_mul, smul_eq_mul, mul_comm n ℓ, ← hval]
    ring
  rw [conePull_coneScale, RingHom.comp_apply, hfix]
  have hid : conePull (𝟙 (cone F)) (Away.mk 𝒜 hF n G hG).val =
      (Scheme.ΓSpecIso (.of (Localization.Away F))).inv.hom (Away.mk 𝒜 hF n G hG).val := by
    rw [conePull, specHomEquiv, Equiv.coe_fn_mk, Scheme.Hom.id_appTop, Category.comp_id]
  rw [← hid]
  exact (comp_coneProj_eq_iff hF hℓ (𝟙 (cone F)) (coneProj hF hℓ)).mp
    (Category.id_comp _) (Away.mk 𝒜 hF n G hG)

/-- Scaling `x ↦ ζ • x` as a morphism of schemes over `D₊(F)`. -/
def coneScaleOver (ζ : ℂˣ) : coneOver hF hℓ ⟶ coneOver hF hℓ :=
  Over.homMk (coneScale hF ζ) (coneScale_proj hF hℓ ζ)

/-- If `ζ ^ r = 1`, then `p : x ↦ x ^ r` is invariant under scaling by `ζ`. -/
theorem coneScaleOver_conePowerHom {r : ℤ} {ζ : ℂˣ} (hζ : ζ ^ r = 1) :
    coneScaleOver hF hℓ ζ ≫ conePowerHom hF hℓ r = conePowerHom hF hℓ r := by
  refine line_hom_ext (twistTrivialization hF (-r)) fun a W k t h => ?_
  have hk : (k ≫ (coneScaleOver hF hℓ ζ).left) ≫ (coneOver hF hℓ).hom = t ≫ (frameCover F).f a := by
    rw [Category.assoc, Over.w, h]
  refine (lineCoord_congr _ (Category.assoc k _ _).symm rfl _
    (twist_point_hom (conePowerHom hF hℓ r) a hk)).trans ?_
  refine (conePowerHom_coord hF hℓ r a _ t hk).trans ?_
  refine Eq.trans ?_ (conePowerHom_coord hF hℓ r a k t h).symm
  have hmul : (isUnit_coneCoord (hF := hF) (hℓ := hℓ) hk).unit =
      unitsMap (Y := cone F) k (coneConst F ζ) * (isUnit_coneCoord (hF := hF) (hℓ := hℓ) h).unit := by
    ext1
    exact coneCoord_comp_coneScale hF k ζ a
  rw [hmul, mul_zpow]
  have h1 : unitsMap (Y := cone F) k (coneConst F ζ) ^ r = 1 := by
    rw [← map_zpow, ← map_zpow, hζ, map_one, map_one]
  rw [h1, one_mul]

/-- The unit group of `(𝒪(-r))ˣ` over `D₊(F)` is `ℂˣ × ℤ`, generated modulo scalars by `s`. -/
def twistUnitsEquiv (hFp : Prime F) {r : ℤ} (hr : r ≠ 0) (hcop : IsCoprime r (ℓ : ℤ)) :
    Γ((puncturedTwist hF (-r)).left, ⊤)ˣ ≃* ℂˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective
    ({ toFun := fun p => overConst (puncturedTwist hF (-r)) p.1 *
          twistUnit hF r ^ (Multiplicative.toAdd p.2)
       map_one' := by simp
       map_mul' := fun p q => by
         simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, zpow_add]
         rw [mul_mul_mul_comm] } :
      ℂˣ × Multiplicative ℤ →* Γ((puncturedTwist hF (-r)).left, ⊤)ˣ)
    ⟨fun p q h => by
        have hp := congrArg (unitsMap (conePowerHom hF hℓ r).left) h
        have h1 (y : ℂˣ × Multiplicative ℤ) :
            specUnits (.of (Localization.Away F))
              (unitsMap (X := cone F) (conePowerHom hF hℓ r).left
                (overConst (puncturedTwist hF (-r)) y.1 *
                  twistUnit hF r ^ (Multiplicative.toAdd y.2))) =
              awayConst F y.1 * awayUnit F ^ (r * Multiplicative.toAdd y.2) := by
          rw [map_mul, map_zpow]
          have hc : unitsMap (X := cone F) (conePowerHom hF hℓ r).left
              (overConst (puncturedTwist hF (-r)) y.1) = coneConst F y.1 :=
            (unitsMap_overConst (conePowerHom hF hℓ r) y.1).trans (overConst_coneOver hF hℓ y.1)
          have hs : unitsMap (X := cone F) (conePowerHom hF hℓ r).left (twistUnit hF r) =
              coneFUnit F ^ r := unitsMap_conePowerHom_twistUnit hF hℓ r
          rw [hc, hs, ← zpow_mul, map_mul, map_zpow]
          exact congrArg₂ (· * ·) (MulEquiv.apply_symm_apply _ _)
            (congrArg (· ^ (r * Multiplicative.toAdd y.2)) (MulEquiv.apply_symm_apply _ _))
        have hspec : awayConst F p.1 * awayUnit F ^ (r * Multiplicative.toAdd p.2) =
            awayConst F q.1 * awayUnit F ^ (r * Multiplicative.toAdd q.2) :=
          (h1 p).symm.trans ((congrArg (specUnits (.of (Localization.Away F))) hp).trans (h1 q))
        obtain ⟨hc, hm⟩ := awayConst_mul_zpow_inj hFp hspec
        exact Prod.ext hc (Multiplicative.toAdd.injective (mul_left_cancel₀ hr hm)),
      fun v => by
        let n : ℕ := r.natAbs
        have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hr
        have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
          Complex.isPrimitiveRoot_exp n hn
        let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (hprim.ne_zero hn)
        have hζ_prim : IsPrimitiveRoot (ζ : ℂ) r.natAbs := hprim
        have hζr : ζ ^ r = 1 := by
          apply Units.ext
          rw [Units.val_zpow_eq_zpow_val, Units.val_one]
          exact (hζ_prim.zpow_eq_one_iff_dvd r).mpr (Int.natAbs_dvd.mpr dvd_rfl)
        have hinv : unitsMap (coneScale hF ζ)
            (unitsMap (X := cone F) (conePowerHom hF hℓ r).left v) =
            unitsMap (X := cone F) (conePowerHom hF hℓ r).left v := by
          have hc : unitsMap (coneScale hF ζ)
              (unitsMap (X := cone F) (conePowerHom hF hℓ r).left v) =
              unitsMap (coneScale hF ζ ≫ (conePowerHom hF hℓ r).left) v :=
            (unitsMap_comp (X := cone F) (Y := cone F) (Z := (puncturedTwist hF (-r)).left) _ _ _).symm
          exact hc.trans (congrArg (fun f => unitsMap f v)
            (congrArg Over.Hom.left (coneScaleOver_conePowerHom hF hℓ hζr)))
        obtain ⟨c, m, hm⟩ := exists_eq_awayConst_mul_zpow hFp
          (specUnits (.of (Localization.Away F))
            (unitsMap (X := cone F) (conePowerHom hF hℓ r).left v))
        have hF' : F.IsHomogeneous ℓ := hF
        have hfix : Units.map (awayScale hF' ζ).toMonoidHom (awayConst F c * awayUnit F ^ m) =
            awayConst F c * awayUnit F ^ m := by
          rw [← hm]
          have hs := congrArg (specUnits (.of (Localization.Away F))) hinv
          exact (unitsMap_specMap (CommRingCat.ofHom (awayScale hF' ζ)) _).symm.trans hs
        obtain ⟨k, rfl⟩ := dvd_of_awayScale_fixed hFp hF' hζ_prim hcop hfix
        refine ⟨(c, Multiplicative.ofAdd k), ?_⟩
        apply unitsMap_conePowerHom_injective hF hℓ r hr
        change unitsMap (X := cone F) (conePowerHom hF hℓ r).left
            (overConst (puncturedTwist hF (-r)) c * twistUnit hF r ^ k) =
          unitsMap (X := cone F) (conePowerHom hF hℓ r).left v
        rw [map_mul, map_zpow]
        have hc : unitsMap (X := cone F) (conePowerHom hF hℓ r).left
            (overConst (puncturedTwist hF (-r)) c) = coneConst F c :=
          (unitsMap_overConst (conePowerHom hF hℓ r) c).trans (overConst_coneOver hF hℓ c)
        have hs : unitsMap (X := cone F) (conePowerHom hF hℓ r).left (twistUnit hF r) =
            coneFUnit F ^ r := unitsMap_conePowerHom_twistUnit hF hℓ r
        rw [hc, hs, ← zpow_mul]
        apply (specUnits (.of (Localization.Away F))).injective
        rw [hm, map_mul, map_zpow]
        exact congrArg₂ (· * ·) (MulEquiv.apply_symm_apply _ _)
          (congrArg (· ^ (r * k)) (MulEquiv.apply_symm_apply _ _))⟩).symm

@[simp] theorem twistUnitsEquiv_symm_apply (hFp : Prime F) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) (c : ℂˣ) (k : ℤ) :
    (twistUnitsEquiv hF hℓ hFp hr hcop).symm (c, Multiplicative.ofAdd k) =
      overConst (puncturedTwist hF (-r)) c * twistUnit hF r ^ k :=
  rfl

@[simp] theorem twistUnitsEquiv_twistUnit (hFp : Prime F) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) :
    twistUnitsEquiv hF hℓ hFp hr hcop (twistUnit hF r) = (1, Multiplicative.ofAdd 1) := by
  rw [← MulEquiv.eq_symm_apply]
  change twistUnit hF r = overConst (puncturedTwist hF (-r)) 1 * twistUnit hF r ^ (1 : ℤ)
  simp

include hℓ in
/-- Any abstract isomorphism `φ : D(F) ≅ (𝒪(-r))ˣ` pulls back the global unit `s` to a nonzero
scalar multiple of `F ^ ε` with `ε = ±1`. -/
theorem exists_unitsMap_twistUnit_eq_zpow_pm_one (hFp : Prime F) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) (φ : cone F ≅ (puncturedTwist hF (-r)).left) :
    ∃ (c : ℂˣ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      unitsMap φ.hom (twistUnit hF r) = coneConst F c * coneFUnit F ^ ε := by
  let ψ : Γ((puncturedTwist hF (-r)).left, ⊤)ˣ ≃* Γ(cone F, ⊤)ˣ :=
    { toFun := unitsMap φ.hom
      invFun := unitsMap φ.inv
      left_inv := fun u => by rw [← unitsMap_comp, φ.inv_hom_id, unitsMap_id]
      right_inv := fun u => by rw [← unitsMap_comp, φ.hom_inv_id, unitsMap_id]
      map_mul' := fun u v => map_mul _ u v }
  have hsign := mulEquiv_snd_eq_pm_one (coneUnitsEquiv hFp)
    (twistUnitsEquiv hF hℓ hFp hr hcop) ψ
    (congrArg Prod.snd (twistUnitsEquiv_twistUnit hF hℓ hFp hr hcop))
  set p := coneUnitsEquiv hFp (ψ (twistUnit hF r))
  refine ⟨p.1, Multiplicative.toAdd p.2, ?_, ?_⟩
  · rcases hsign with h1 | h1
    · left
      exact congrArg Multiplicative.toAdd h1
    · right
      exact congrArg Multiplicative.toAdd h1
  · rw [← coneUnitsEquiv_symm_apply hFp, ofAdd_toAdd]
    exact ((coneUnitsEquiv hFp).symm_apply_apply _).symm

/-- The same sign result for an abstract isomorphism `(𝒪(1))ˣ ≅ (𝒪(r))ˣ`. -/
theorem exists_unitsMap_twistUnit_eq_zpow_pm_one_of_puncturedTwist (hFp : Prime F) {r : ℤ}
    (hr : r ≠ 0) (hcop : IsCoprime r (ℓ : ℤ))
    (φ : (puncturedTwist hF 1).left ≅ (puncturedTwist hF r).left) :
    ∃ (c : ℂˣ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      unitsMap ((Over.forget _).mapIso (puncturedTwistOneIso hF hℓ).symm ≪≫
          φ ≪≫ (Over.forget _).mapIso (puncturedTwistDual hF r)).hom (twistUnit hF r) =
        coneConst F c * coneFUnit F ^ ε :=
  exists_unitsMap_twistUnit_eq_zpow_pm_one hF hℓ hFp hr hcop _

end ScalingAndUnits

/-! ### Bezout morphism `y = w ^ a * F ^ (-b)` and relative isomorphisms over `D₊(F)` -/

section Bezout

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) {r a b : ℤ}

/-- The family of units `w_i ^ a * f_i ^ (-b)` on `(𝒪(-r))ˣ`, with transition cocycle of
`𝒪(-1)` when `a * r + b * ℓ = 1`. -/
def bezoutUnits (hab : a * r + b * (ℓ : ℤ) = 1) : TwistUnits hF (-1) (puncturedTwist hF (-r)) where
  unit i :=
    puncturedTwistCoord hF (-r) i
        (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f i))
        (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
        pullback.condition ^ a *
      unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
        (equationUnit hF i) ^ (-b)
  change i j W k s t hs ht := by
    have hu₁ : unitsMap (pullback.lift k s hs)
        (puncturedTwistCoord hF (-r) i (pullback.fst _ _) (pullback.snd _ _) pullback.condition) =
        puncturedTwistCoord hF (-r) i k s hs :=
      (lineCoord_comp _ _ _ _ _ (by rw [pullback.lift_fst, pullback.lift_snd]; exact hs)).symm.trans
        (lineCoord_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ hs)
    have hu₂ : unitsMap (pullback.lift k t ht)
        (puncturedTwistCoord hF (-r) j (pullback.fst _ _) (pullback.snd _ _) pullback.condition) =
        puncturedTwistCoord hF (-r) j k t ht :=
      (lineCoord_comp _ _ _ _ _ (by rw [pullback.lift_fst, pullback.lift_snd]; exact ht)).symm.trans
        (lineCoord_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ ht)
    have hf₁ : unitsMap (pullback.lift k s hs)
        (unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
          (equationUnit hF i)) = unitsMap s (equationUnit hF i) :=
      (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
    have hf₂ : unitsMap (pullback.lift k t ht)
        (unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f j))
          (equationUnit hF j)) = unitsMap t (equationUnit hF j) :=
      (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
    have huchange := twist_isLineTransition hF (-r) i j k s t hs ht
    have hfchange : unitsMap s (equationUnit hF i) =
        unitsMap (pullback.lift s t (hs.symm.trans ht)) (frameOverlapUnit hF i j ^ (ℓ : ℤ)) *
          unitsMap t (equationUnit hF j) := by
      rw [← equationUnits_at hF (puncturedTwist hF (-r)) i k s hs,
        ← equationUnits_at hF (puncturedTwist hF (-r)) j k t ht]
      exact (equationUnits hF (puncturedTwist hF (-r))).change i j k s t hs ht
    rw [map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, map_zpow, hu₁, hu₂, hf₁, hf₂]
    change lineCoord (twistTrivialization hF (-r) i).hom k s hs ^ a *
        unitsMap s (equationUnit hF i) ^ (-b) =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (frameOverlapUnit hF i j) ^ (-1 : ℤ) *
        (lineCoord (twistTrivialization hF (-r) j).hom k t ht ^ a *
          unitsMap t (equationUnit hF j) ^ (-b))
    rw [huchange, hfchange, mul_zpow, mul_zpow, map_zpow, map_zpow, ← zpow_mul,
      ← zpow_mul, mul_mul_mul_comm, ← zpow_add]
    have hexp : (-r) * a + (ℓ : ℤ) * (-b) = -1 := by linarith
    rw [hexp]

/-- The Bezout morphism `y : (𝒪(-r))ˣ ⟶ (𝒪(-1))ˣ` over `D₊(F)` given by `y = w ^ a * F ^ (-b)`. -/
def bezoutHom (hab : a * r + b * (ℓ : ℤ) = 1) :
    puncturedTwist hF (-r) ⟶ puncturedTwist hF (-1) :=
  (puncturedTwistEquiv hF (-1) _).symm (bezoutUnits hF hab)

/-- In frame `i`, the Bezout morphism has coordinate `w_i ^ a * f_i ^ (-b)`. -/
theorem bezoutHom_coord (hab : a * r + b * (ℓ : ℤ) = 1) (i : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ (puncturedTwist hF (-r)).left) (t : W ⟶ (frameCover F).X i)
    (h : k ≫ (puncturedTwist hF (-r)).hom = t ≫ (frameCover F).f i) :
    puncturedTwistCoord hF (-1) i (k ≫ (bezoutHom hF hab).left) t
        (twist_point_hom (bezoutHom hF hab) i h) =
      puncturedTwistCoord hF (-r) i k t h ^ a * unitsMap t (equationUnit hF i) ^ (-b) := by
  refine (lineCoord_ofUnitSections (twist_isLineTransition hF (-1))
    (bezoutUnits hF hab) i k t h).trans ?_
  change unitsMap (pullback.lift k t h)
      (puncturedTwistCoord hF (-r) i
          (pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f i))
          (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
          pullback.condition ^ a *
        unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
          (equationUnit hF i) ^ (-b)) = _
  rw [map_mul, map_zpow, map_zpow]
  have hu : unitsMap (pullback.lift k t h)
      (puncturedTwistCoord hF (-r) i (pullback.fst _ _) (pullback.snd _ _) pullback.condition) =
      puncturedTwistCoord hF (-r) i k t h :=
    (lineCoord_comp _ _ _ _ _ (by rw [pullback.lift_fst, pullback.lift_snd]; exact h)).symm.trans
      (lineCoord_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ h)
  have hf : unitsMap (pullback.lift k t h)
      (unitsMap (pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i))
        (equationUnit hF i)) = unitsMap t (equationUnit hF i) :=
    (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
  rw [hu, hf]

/-- The identity `y ^ r * s ^ b = w` in every standard frame. -/
theorem bezoutHom_power_mul (hab : a * r + b * (ℓ : ℤ) = 1) (i : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ (puncturedTwist hF (-r)).left) (t : W ⟶ (frameCover F).X i)
    (h : k ≫ (puncturedTwist hF (-r)).hom = t ≫ (frameCover F).f i) :
    puncturedTwistCoord hF (-1) i (k ≫ (bezoutHom hF hab).left) t
        (twist_point_hom (bezoutHom hF hab) i h) ^ r *
      unitsMap k (twistUnit hF r) ^ b =
    puncturedTwistCoord hF (-r) i k t h := by
  rw [bezoutHom_coord hF hab i k t h, unitsMap_twistUnit hF r i k t h, mul_zpow, mul_zpow,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have h1 : a * r + (ℓ : ℤ) * b = 1 := by linarith
  have h2 : (-b) * r + r * b = 0 := by ring
  rw [h1, h2, zpow_one, zpow_zero, mul_one]

/-- The Bezout morphism into the affine cone `D(F)`, over `D₊(F)`. -/
def bezoutConeHom (hℓ : 0 < ℓ) (hab : a * r + b * (ℓ : ℤ) = 1) :
    puncturedTwist hF (-r) ⟶ coneOver hF hℓ :=
  bezoutHom hF hab ≫ (coneIso hF hℓ).inv

/-- The identity `F(y) = s ^ a` on `(𝒪(-r))ˣ`. -/
theorem unitsMap_bezoutConeHom_F (hℓ : 0 < ℓ) (hab : a * r + b * (ℓ : ℤ) = 1) :
    unitsMap (bezoutConeHom hF hℓ hab).left (coneFUnit F) = twistUnit hF r ^ a := by
  refine units_eq_of_cover ((frameCover F).pullback₁ (puncturedTwist hF (-r)).hom)
    fun (i : Fin (κ + 1)) => ?_
  let k := pullback.fst (puncturedTwist hF (-r)).hom ((frameCover F).f i)
  let t := pullback.snd (puncturedTwist hF (-r)).hom ((frameCover F).f i)
  have hkt : k ≫ (puncturedTwist hF (-r)).hom = t ≫ (frameCover F).f i := pullback.condition
  have hproj : (k ≫ (bezoutConeHom hF hℓ hab).left) ≫ (coneOver hF hℓ).hom =
      t ≫ (frameCover F).f i := by
    rw [Category.assoc, Over.w, hkt]
  have hcoord : (isUnit_coneCoord (hF := hF) (hℓ := hℓ) hproj).unit =
      puncturedTwistCoord hF (-1) i (k ≫ (bezoutHom hF hab).left) t
        (twist_point_hom (bezoutHom hF hab) i hkt) := by
    ext1
    have hc := coneHom_coord hF hℓ i (k ≫ (bezoutConeHom hF hℓ hab).left) t hproj
    have hid : (k ≫ (bezoutConeHom hF hℓ hab).left) ≫ (coneHom hF hℓ).left =
        k ≫ (bezoutHom hF hab).left := by
      rw [Category.assoc, bezoutConeHom, Over.comp_left, Category.assoc]
      change k ≫ (bezoutHom hF hab).left ≫ (coneIso hF hℓ).inv.left ≫ (coneIso hF hℓ).hom.left = _
      rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
    exact hc.symm.trans (congrArg Units.val (lineCoord_congr _ hid rfl _ _))
  have hcomp : unitsMap k (unitsMap (Y := cone F) (bezoutConeHom hF hℓ hab).left (coneFUnit F)) =
      unitsMap (k ≫ (bezoutConeHom hF hℓ hab).left) (coneFUnit F) :=
    (unitsMap_comp (Z := cone F) _ _ _).symm
  change unitsMap k (unitsMap (Y := cone F) (bezoutConeHom hF hℓ hab).left (coneFUnit F)) =
    unitsMap k (twistUnit hF r ^ a)
  rw [hcomp, map_zpow, unitsMap_twistUnit hF r i k t hkt]
  ext1
  change conePull (k ≫ (bezoutConeHom hF hℓ hab).left) (algebraMap _ _ F) = _
  refine (conePull_equation (hF := hF) (hℓ := hℓ) hproj).trans ?_
  change ((isUnit_coneCoord (hF := hF) (hℓ := hℓ) hproj).unit :
      Γ(pullback (puncturedTwist hF (-r)).hom ((frameCover F).f i), ⊤)) ^ ℓ *
      (unitsMap t (equationUnit hF i)).val =
    ((puncturedTwistCoord hF (-r) i k t hkt ^ (ℓ : ℤ) *
      unitsMap t (equationUnit hF i) ^ r) ^ a).val
  rw [hcoord, bezoutHom_coord hF hab i k t hkt, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_assoc, ← zpow_add_one]
  congr 1
  · rw [mul_comm a (ℓ : ℤ)]
  · congr 1
    linarith

/-- Two morphisms into `(𝒪(c))ˣ` over `D₊(F)` differ by a global unit `m / n`. -/
theorem twistRatio_compat (c : ℤ) {T : Over (frameBase F).toScheme}
    (m n : T ⟶ puncturedTwist hF c) (i j : Fin (κ + 1)) :
    unitsMap (pullback.fst (pullback.fst T.hom ((frameCover F).f i))
        (pullback.fst T.hom ((frameCover F).f j)))
      (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ m.left) (pullback.snd _ _)
          (twist_point_hom m i pullback.condition) *
        (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ n.left) (pullback.snd _ _)
          (twist_point_hom n i pullback.condition))⁻¹) =
    unitsMap (pullback.snd (pullback.fst T.hom ((frameCover F).f i))
        (pullback.fst T.hom ((frameCover F).f j)))
      (puncturedTwistCoord hF c j (pullback.fst _ _ ≫ m.left) (pullback.snd _ _)
          (twist_point_hom m j pullback.condition) *
        (puncturedTwistCoord hF c j (pullback.fst _ _ ≫ n.left) (pullback.snd _ _)
          (twist_point_hom n j pullback.condition))⁻¹) := by
  let pi := pullback.fst T.hom ((frameCover F).f i)
  let pj := pullback.fst T.hom ((frameCover F).f j)
  let p := pullback.fst pi pj
  let q := pullback.snd pi pj
  have hk : q ≫ pj = p ≫ pi := pullback.condition.symm
  have hs : (p ≫ pi) ≫ T.hom =
      (p ≫ pullback.snd T.hom ((frameCover F).f i)) ≫ (frameCover F).f i := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have ht : (p ≫ pi) ≫ T.hom =
      (q ≫ pullback.snd T.hom ((frameCover F).f j)) ≫ (frameCover F).f j := by
    rw [← hk, Category.assoc, pullback.condition, Category.assoc]
  have hm₁ : unitsMap p
      (puncturedTwistCoord hF c i (pi ≫ m.left) (pullback.snd _ _)
        (twist_point_hom m i pullback.condition)) =
      puncturedTwistCoord hF c i ((p ≫ pi) ≫ m.left) _ (twist_point_hom m i hs) :=
    (lineCoord_comp _ _ _ _ _ (by rw [← Category.assoc]; exact twist_point_hom m i hs)).symm.trans
      (lineCoord_congr _ (Category.assoc _ _ _).symm rfl _ _)
  have hm₂ : unitsMap q
      (puncturedTwistCoord hF c j (pj ≫ m.left) (pullback.snd _ _)
        (twist_point_hom m j pullback.condition)) =
      puncturedTwistCoord hF c j ((p ≫ pi) ≫ m.left) _ (twist_point_hom m j ht) :=
    (lineCoord_comp _ _ _ _ _ (by
      rw [← Category.assoc, hk]; exact twist_point_hom m j ht)).symm.trans
      (lineCoord_congr _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) hk)) rfl _ _)
  have hn₁ : unitsMap p
      (puncturedTwistCoord hF c i (pi ≫ n.left) (pullback.snd _ _)
        (twist_point_hom n i pullback.condition)) =
      puncturedTwistCoord hF c i ((p ≫ pi) ≫ n.left) _ (twist_point_hom n i hs) :=
    (lineCoord_comp _ _ _ _ _ (by rw [← Category.assoc]; exact twist_point_hom n i hs)).symm.trans
      (lineCoord_congr _ (Category.assoc _ _ _).symm rfl _ _)
  have hn₂ : unitsMap q
      (puncturedTwistCoord hF c j (pj ≫ n.left) (pullback.snd _ _)
        (twist_point_hom n j pullback.condition)) =
      puncturedTwistCoord hF c j ((p ≫ pi) ≫ n.left) _ (twist_point_hom n j ht) :=
    (lineCoord_comp _ _ _ _ _ (by
      rw [← Category.assoc, hk]; exact twist_point_hom n j ht)).symm.trans
      (lineCoord_congr _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ n.left) hk)) rfl _ _)
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) hm₁
    ((map_inv _ _).trans (congrArg (·⁻¹) hn₁)))).trans ?_
  refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·) hm₂
    ((map_inv _ _).trans (congrArg (·⁻¹) hn₂)))).symm
  change lineCoord (twistTrivialization hF c i).hom ((p ≫ pi) ≫ m.left) _ _ *
      (lineCoord (twistTrivialization hF c i).hom ((p ≫ pi) ≫ n.left) _ _)⁻¹ =
    lineCoord (twistTrivialization hF c j).hom ((p ≫ pi) ≫ m.left) _ _ *
      (lineCoord (twistTrivialization hF c j).hom ((p ≫ pi) ≫ n.left) _ _)⁻¹
  rw [twist_isLineTransition hF c i j _ _ _ (twist_point_hom m i hs) (twist_point_hom m j ht),
    twist_isLineTransition hF c i j _ _ _ (twist_point_hom n i hs) (twist_point_hom n j ht),
    mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- The global unit ratio `m / n` of two morphisms `T ⟶ (𝒪(c))ˣ` over `D₊(F)`. -/
def twistRatio (c : ℤ) {T : Over (frameBase F).toScheme} (m n : T ⟶ puncturedTwist hF c) :
    Γ(T.left, ⊤)ˣ :=
  glueUnits ((frameCover F).pullback₁ T.hom)
    (fun i =>
      puncturedTwistCoord hF c i (pullback.fst _ _ ≫ m.left) (pullback.snd _ _)
          (twist_point_hom m i pullback.condition) *
        (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ n.left) (pullback.snd _ _)
          (twist_point_hom n i pullback.condition))⁻¹)
    (fun i j => twistRatio_compat hF c m n i j)

theorem unitsMap_twistRatio_mul (c : ℤ) {T : Over (frameBase F).toScheme}
    (m n : T ⟶ puncturedTwist hF c) (i : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ T.left) (t : W ⟶ (frameCover F).X i) (h : k ≫ T.hom = t ≫ (frameCover F).f i) :
    unitsMap k (twistRatio hF c m n) *
        puncturedTwistCoord hF c i (k ≫ n.left) t (twist_point_hom n i h) =
      puncturedTwistCoord hF c i (k ≫ m.left) t (twist_point_hom m i h) := by
  have hk : pullback.lift k t h ≫ pullback.fst T.hom ((frameCover F).f i) = k :=
    pullback.lift_fst _ _ _
  have ht : pullback.lift k t h ≫ pullback.snd T.hom ((frameCover F).f i) = t :=
    pullback.lift_snd _ _ _
  have hg : unitsMap (pullback.fst T.hom ((frameCover F).f i)) (twistRatio hF c m n) =
      puncturedTwistCoord hF c i (pullback.fst _ _ ≫ m.left) (pullback.snd _ _)
          (twist_point_hom m i pullback.condition) *
        (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ n.left) (pullback.snd _ _)
          (twist_point_hom n i pullback.condition))⁻¹ :=
    unitsMap_glueUnits ((frameCover F).pullback₁ T.hom) _ _ i
  have hm : unitsMap (pullback.lift k t h)
      (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ m.left) (pullback.snd _ _)
        (twist_point_hom m i pullback.condition)) =
      puncturedTwistCoord hF c i (k ≫ m.left) t (twist_point_hom m i h) :=
    (lineCoord_comp _ _ _ _ _ (by
      rw [← Category.assoc, hk, ht]; exact twist_point_hom m i h)).symm.trans
      (lineCoord_congr _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) hk)) ht _ _)
  have hn : unitsMap (pullback.lift k t h)
      (puncturedTwistCoord hF c i (pullback.fst _ _ ≫ n.left) (pullback.snd _ _)
        (twist_point_hom n i pullback.condition)) =
      puncturedTwistCoord hF c i (k ≫ n.left) t (twist_point_hom n i h) :=
    (lineCoord_comp _ _ _ _ _ (by
      rw [← Category.assoc, hk, ht]; exact twist_point_hom n i h)).symm.trans
      (lineCoord_congr _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ n.left) hk)) ht _ _)
  have hratio : unitsMap k (twistRatio hF c m n) =
      puncturedTwistCoord hF c i (k ≫ m.left) t (twist_point_hom m i h) *
        (puncturedTwistCoord hF c i (k ≫ n.left) t (twist_point_hom n i h))⁻¹ := by
    conv_lhs => rw [← hk]
    rw [unitsMap_comp, hg, map_mul, map_inv, hm, hn]
  rw [hratio, mul_assoc, inv_mul_cancel, mul_one]

/-- If `D(F)` and `(𝒪(-r))ˣ` are isomorphic over `D₊(F)`, then `r ≡ ±1 (mod ℓ)`. -/
theorem dvd_sub_or_add_one_of_over_iso (hFp : Prime F) (hℓ : 0 < ℓ) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) (φ : coneOver hF hℓ ≅ puncturedTwist hF (-r)) :
    (ℓ : ℤ) ∣ r - 1 ∨ (ℓ : ℤ) ∣ r + 1 := by
  obtain ⟨c, ε, hε, hφs⟩ := exists_unitsMap_twistUnit_eq_zpow_pm_one hF hℓ hFp hr hcop
    ((Over.forget _).mapIso φ)
  obtain ⟨a, b, hab⟩ := hcop
  let m : coneOver hF hℓ ⟶ puncturedTwist hF (-1) := φ.hom ≫ bezoutHom hF hab
  let u : Γ(cone F, ⊤)ˣ := twistRatio hF (-1) m (coneHom hF hℓ)
  obtain ⟨d, k, hdk⟩ := exists_eq_awayConst_mul_zpow hFp
    (specUnits (.of (Localization.Away F)) u)
  have hu_eq : u = coneConst F d * coneFUnit F ^ k := by
    apply (specUnits (.of (Localization.Away F))).injective
    rw [hdk, map_mul, map_zpow]
    exact congrArg₂ (· * ·) (MulEquiv.apply_symm_apply _ _).symm
      (congrArg (· ^ k) (MulEquiv.apply_symm_apply _ _).symm)
  have hFy : unitsMap (X := cone F) (Y := cone F)
      (φ.hom ≫ bezoutConeHom hF hℓ hab).left (coneFUnit F) =
      u ^ (ℓ : ℤ) * coneFUnit F := by
    refine units_eq_of_cover ((frameCover F).pullback₁ (coneOver hF hℓ).hom)
      fun (i : Fin (κ + 1)) => ?_
    let p := pullback.fst (coneOver hF hℓ).hom ((frameCover F).f i)
    let t := pullback.snd (coneOver hF hℓ).hom ((frameCover F).f i)
    have hpt : p ≫ (coneOver hF hℓ).hom = t ≫ (frameCover F).f i := pullback.condition
    have hproj : (p ≫ (φ.hom ≫ bezoutConeHom hF hℓ hab).left) ≫ (coneOver hF hℓ).hom =
        t ≫ (frameCover F).f i := by
      rw [Category.assoc, Over.w, hpt]
    have hcoord : (isUnit_coneCoord (hF := hF) (hℓ := hℓ) hproj).unit =
        puncturedTwistCoord hF (-1) i (p ≫ m.left) t (twist_point_hom m i hpt) := by
      ext1
      have hc := coneHom_coord hF hℓ i (p ≫ (φ.hom ≫ bezoutConeHom hF hℓ hab).left) t hproj
      have hid : (p ≫ (φ.hom ≫ bezoutConeHom hF hℓ hab).left) ≫ (coneHom hF hℓ).left =
          p ≫ m.left := by
        rw [Category.assoc, Over.comp_left, bezoutConeHom, Over.comp_left, Category.assoc,
          Category.assoc]
        change p ≫ φ.hom.left ≫ (bezoutHom hF hab).left ≫
            (coneIso hF hℓ).inv.left ≫ (coneIso hF hℓ).hom.left = _
        rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
        rfl
      exact hc.symm.trans (congrArg Units.val (lineCoord_congr _ hid rfl _ _))
    have hu_piece : unitsMap p u *
        puncturedTwistCoord hF (-1) i (p ≫ (coneHom hF hℓ).left) t
          (twist_point_hom (coneHom hF hℓ) i hpt) =
        puncturedTwistCoord hF (-1) i (p ≫ m.left) t (twist_point_hom m i hpt) :=
      unitsMap_twistRatio_mul hF (-1) m (coneHom hF hℓ) i p t hpt
    have hcomp : unitsMap p (unitsMap (X := cone F) (Y := cone F)
          (φ.hom ≫ bezoutConeHom hF hℓ hab).left (coneFUnit F)) =
        unitsMap (p ≫ (φ.hom ≫ bezoutConeHom hF hℓ hab).left) (coneFUnit F) :=
      (unitsMap_comp (Y := cone F) (Z := cone F) _ _ _).symm
    refine hcomp.trans ?_
    refine Eq.trans ?_ ((map_mul (unitsMap (Y := cone F) p) (u ^ (ℓ : ℤ)) (coneFUnit F)).trans
      (congrArg (· * unitsMap (Y := cone F) p (coneFUnit F))
        (map_zpow (unitsMap (Y := cone F) p) u (ℓ : ℤ)))).symm
    ext1
    change conePull (p ≫ (φ.hom ≫ bezoutConeHom hF hℓ hab).left) (algebraMap _ _ F) =
      (unitsMap (Y := cone F) p u ^ (ℓ : ℤ)).val * conePull p (algebraMap _ _ F)
    refine (conePull_equation (hF := hF) (hℓ := hℓ) hproj).trans ?_
    refine Eq.trans ?_
      (congrArg ((unitsMap (Y := cone F) p u ^ (ℓ : ℤ)).val * ·)
        (conePull_equation (hF := hF) (hℓ := hℓ) hpt)).symm
    change ((isUnit_coneCoord (hF := hF) (hℓ := hℓ) hproj).unit).val ^ ℓ *
        (unitsMap t (equationUnit hF i)).val =
      (unitsMap (Y := cone F) p u ^ (ℓ : ℤ)).val *
        (coneCoord p i ^ ℓ * (unitsMap t (equationUnit hF i)).val)
    have hcc : (puncturedTwistCoord hF (-1) i (p ≫ (coneHom hF hℓ).left) t
        (twist_point_hom (coneHom hF hℓ) i hpt)).val = coneCoord p i :=
      coneHom_coord hF hℓ i p t hpt
    rw [hcoord, ← hu_piece, Units.val_mul]
    refine (congrArg (fun z => (↑(unitsMap p u) * z) ^ ℓ * (unitsMap t (equationUnit hF i)).val)
      hcc).trans ?_
    rw [mul_pow, zpow_natCast, Units.val_pow_eq_pow_val, mul_assoc]
    rfl
  have hFy' : unitsMap (X := cone F) (Y := cone F)
      (φ.hom ≫ bezoutConeHom hF hℓ hab).left (coneFUnit F) =
      coneConst F (c ^ a) * coneFUnit F ^ (ε * a) := by
    have hc : unitsMap (X := cone F) (Y := cone F)
        (φ.hom ≫ bezoutConeHom hF hℓ hab).left (coneFUnit F) =
        unitsMap (X := cone F) φ.hom.left
          (unitsMap (Y := cone F) (bezoutConeHom hF hℓ hab).left (coneFUnit F)) :=
      unitsMap_comp (X := cone F) (Y := (puncturedTwist hF (-r)).left) (Z := cone F)
        φ.hom.left (bezoutConeHom hF hℓ hab).left (coneFUnit F)
    have hBF : unitsMap (Y := cone F) (bezoutConeHom hF hℓ hab).left (coneFUnit F) =
        twistUnit hF r ^ a := unitsMap_bezoutConeHom_F hF hℓ hab
    refine hc.trans ((congrArg (unitsMap (X := cone F) φ.hom.left) hBF).trans ?_)
    rw [map_zpow]
    have hφs' : unitsMap (X := cone F) φ.hom.left (twistUnit hF r) =
        coneConst F c * coneFUnit F ^ ε := hφs
    rw [hφs', mul_zpow, ← map_zpow, ← zpow_mul]
  have heq : coneConst F (c ^ a) * coneFUnit F ^ (ε * a) =
      coneConst F (d ^ (ℓ : ℤ)) * coneFUnit F ^ (k * (ℓ : ℤ) + 1) := by
    rw [← hFy', hFy, hu_eq, mul_zpow, ← map_zpow, ← zpow_mul, mul_assoc, ← zpow_add_one]
  have hspec := congrArg (specUnits (.of (Localization.Away F))) heq
  simp only [map_mul, map_zpow, coneConst, coneFUnit, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hspec
  rw [← map_zpow, ← map_zpow] at hspec
  have hexp : ε * a = k * (ℓ : ℤ) + 1 := (awayConst_mul_zpow_inj hFp hspec).2
  rcases hε with rfl | rfl
  · left
    refine ⟨-(b + k * r), ?_⟩
    have hr' := congrArg (· * r) hexp
    linarith
  · right
    refine ⟨b - k * r, ?_⟩
    have hr' := congrArg (· * r) hexp
    linarith

/-- If `D(F)` and `(𝒪(-r))ˣ` are isomorphic over `D₊(F)`, then `r ≡ ±1 (mod ℓ)` in `ZMod ℓ`. -/
theorem congr_pm_one_of_over_iso (hFp : Prime F) (hℓ : 0 < ℓ) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) (φ : coneOver hF hℓ ≅ puncturedTwist hF (-r)) :
    (r : ZMod ℓ) = 1 ∨ (r : ZMod ℓ) = -1 := by
  rcases dvd_sub_or_add_one_of_over_iso hF hFp hℓ hr hcop φ with h | h
  · left
    have h' : (r : ZMod ℓ) = ((1 : ℤ) : ZMod ℓ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub r 1 ℓ).mpr (by simpa [neg_sub] using h.neg_right)
    simpa using h'
  · right
    have h' : (r : ZMod ℓ) = ((-1 : ℤ) : ZMod ℓ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub r (-1) ℓ).mpr
        (by simpa [neg_add, sub_eq_add_neg] using h.neg_right)
    simpa using h'

/-- If `(𝒪(1))ˣ` and `(𝒪(r))ˣ` are isomorphic over `D₊(F)`, then `r ≡ ±1 (mod ℓ)`. -/
theorem congr_pm_one_of_puncturedTwist_over_iso (hFp : Prime F) (hℓ : 0 < ℓ) {r : ℤ} (hr : r ≠ 0)
    (hcop : IsCoprime r (ℓ : ℤ)) (φ : puncturedTwist hF 1 ≅ puncturedTwist hF r) :
    (r : ZMod ℓ) = 1 ∨ (r : ZMod ℓ) = -1 :=
  congr_pm_one_of_over_iso hF hFp hℓ hr hcop
    ((puncturedTwistOneIso hF hℓ).symm ≪≫ φ ≪≫ puncturedTwistDual hF r)

end Bezout

end ProjectiveUnits

end LaurentCancellation
