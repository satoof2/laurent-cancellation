module

public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

@[expose] public section

namespace LaurentCancellation

/-- Rows of the exponent matrix for the monomials r and z in §2. -/
structure Basis where
  h : ℤ
  j : ℤ
  s : ℤ
  t : ℤ

/-- A fixed choice depending only on the two degrees. -/
def basis (a c : ℤ) : Basis :=
  if a = 0 ∧ c = 0 then ⟨1, 0, 0, 1⟩
  else
    let g : ℤ := Int.gcd a c
    ⟨Int.gcdA a c, Int.gcdB a c, -(c / g), a / g⟩

@[simp] theorem basis_zero : basis 0 0 = ⟨1, 0, 0, 1⟩ := rfl

theorem basis_spec (a c : ℤ) :
    (basis a c).h * (basis a c).t - (basis a c).j * (basis a c).s = 1 ∧
    a * (basis a c).s + c * (basis a c).t = 0 := by
  by_cases hz : a = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  let g : ℤ := Int.gcd a c
  have hg : g ≠ 0 := Int.ofNat_ne_zero.mpr (mt Int.gcd_eq_zero_iff.mp hz)
  have ha : a / g * g = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a c)
  have hc : c / g * g = c := Int.ediv_mul_cancel (Int.gcd_dvd_right a c)
  simp only [basis, ite_eq_right hz]
  constructor
  · apply mul_right_cancel₀ hg
    rw [sub_mul, mul_assoc, mul_assoc, neg_mul, ha, hc, one_mul]
    exact (by ring : Int.gcdA a c * a - Int.gcdB a c * -c =
      a * Int.gcdA a c + c * Int.gcdB a c).trans (Int.gcd_eq_gcd_ab a c).symm
  · apply mul_right_cancel₀ hg
    rw [add_mul, mul_assoc, mul_assoc, neg_mul, ha, hc]
    ring

theorem basis_det (a c : ℤ) :
    (basis a c).h * (basis a c).t - (basis a c).j * (basis a c).s = 1 :=
  (basis_spec a c).1

theorem basis_degree (a c : ℤ) :
    a * (basis a c).s + c * (basis a c).t = 0 :=
  (basis_spec a c).2

end LaurentCancellation
