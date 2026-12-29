module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace LaurentCancellation

/-- Integer coefficients for the two-entry case. The condition `l ∣ a * s - 1` says that
`a` is inverse to `s` modulo `l`. -/
theorem crtPairCoeffs {m l r s : ℤ} (hml : IsCoprime m l) (hr : IsCoprime r m)
    (hs : IsCoprime s l) :
    ∃ a c f : ℤ, m ∣ a - r ∧ l ∣ a * s - 1 ∧ m * l ∣ a * f - 1 ∧
      a * f - l * c = 1 ∧ m ∣ c ∧ l ∣ f - s := by
  obtain ⟨u, v, huv⟩ := hml
  obtain ⟨x, y, hxy⟩ := hr
  obtain ⟨t, w, htw⟩ := hs
  obtain ⟨a, d, e, had, hae⟩ : ∃ a d e : ℤ, a = r + m * d ∧ a = t + l * e :=
    ⟨r * v * l + t * u * m, (t - r) * u, (r - t) * v,
      by linear_combination r * huv, by linear_combination t * huv⟩
  have ham : IsCoprime a m := ⟨x, y - x * d, by linear_combination x * had + hxy⟩
  have hsa : s * a + (w - s * e) * l = 1 := by linear_combination s * hae + htw
  have hal : IsCoprime a l := ⟨s, w - s * e, hsa⟩
  obtain ⟨f, g, hfg⟩ := ham.mul_right hal
  refine ⟨a, -g * m, f, ⟨d, by linear_combination had⟩,
    ⟨-(w - s * e), by linear_combination hsa⟩, ⟨-g, by linear_combination hfg⟩,
    by linear_combination hfg, ⟨-g, by ring⟩,
    ⟨f * (w - s * e) - s * g * m, by linear_combination s * hfg - f * hsa⟩⟩

/-- The two-entry case with natural moduli and `c = (a * f - 1) / l`. -/
theorem crtPairCoeffs_div {m l : ℕ} {r s : ℤ} (hl : 1 < l) (hml : m.Coprime l)
    (hr : IsCoprime r m) (hs : IsCoprime s l) :
    ∃ a f : ℤ, a ≡ r [ZMOD m] ∧ a * s ≡ 1 [ZMOD l] ∧ a * f ≡ 1 [ZMOD m * l] ∧
      a * f - l * ((a * f - 1) / l) = 1 ∧ (m : ℤ) ∣ (a * f - 1) / l ∧ f ≡ s [ZMOD l] := by
  obtain ⟨a, c, f, har, has, haf, hdet, hc, hf⟩ :=
    crtPairCoeffs (Nat.isCoprime_iff_coprime.mpr hml) hr hs
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
  have hdiv : (a * f - 1) / l = c :=
    Int.ediv_eq_of_eq_mul_right hl0 (by linear_combination hdet)
  exact ⟨a, f, (Int.modEq_iff_dvd.mpr har).symm, (Int.modEq_iff_dvd.mpr has).symm,
    (Int.modEq_iff_dvd.mpr haf).symm, by rw [hdiv]; exact hdet, by rwa [hdiv],
    (Int.modEq_iff_dvd.mpr hf).symm⟩

variable {G : Type*} [AddCommGroup G]

theorem zsmul_eq_of_dvd_sub {m a b : ℤ} {p : G} (hp : m • p = 0) (h : m ∣ a - b) :
    a • p = b • p := by
  obtain ⟨k, hk⟩ := h
  rw [← sub_eq_zero, ← sub_smul, hk, mul_comm, mul_smul, hp, smul_zero]

theorem crtPairAct {m l r s a c f : ℤ} {p q : G} (hp : m • p = 0) (hq : l • q = 0)
    (ha : m ∣ a - r) (hc : m ∣ c) (hf : l ∣ f - s) :
    a • p + l • q = r • p ∧ c • p + f • q = s • q := by
  constructor
  · rw [hq, add_zero, zsmul_eq_of_dvd_sub hp ha]
  · rw [zsmul_eq_of_dvd_sub hp (b := 0) (by simpa using hc), zero_smul, zero_add,
      zsmul_eq_of_dvd_sub hq hf]

/-- Two elements of coprime finite orders are multiplied by prescribed units by one integer
matrix of determinant one. -/
theorem crtPair {p q : G} {r s : ℤ} (hq : 1 < addOrderOf q)
    (hpq : (addOrderOf p).Coprime (addOrderOf q))
    (hr : IsCoprime r (addOrderOf p)) (hs : IsCoprime s (addOrderOf q)) :
    ∃ a f : ℤ, a * f - addOrderOf q * ((a * f - 1) / addOrderOf q) = 1 ∧
      a • p + (addOrderOf q : ℤ) • q = r • p ∧
      ((a * f - 1) / addOrderOf q) • p + f • q = s • q := by
  obtain ⟨a, f, ha, -, -, hdet, hc, hf⟩ := crtPairCoeffs_div hq hpq hr hs
  exact ⟨a, f, hdet, crtPairAct (addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl)
    (addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl) ha.symm.dvd hc hf.symm.dvd⟩

end LaurentCancellation
