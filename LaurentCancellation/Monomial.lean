module

public import LaurentCancellation.Basis
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace LaurentCancellation

variable {G : Type*} [CommGroup G]

def Basis.monomial (B : Basis) (p : G × G) : G × G :=
  (p.1 ^ B.h * p.2 ^ B.j, p.1 ^ B.s * p.2 ^ B.t)

def Basis.adj (B : Basis) : Basis := ⟨B.t, -B.j, -B.s, B.h⟩

theorem Basis.adj_monomial (B : Basis) (hd : B.h * B.t - B.j * B.s = 1)
    (p : G × G) : B.adj.monomial (B.monomial p) = p := by
  apply Prod.ext
  · simp only [adj, monomial, mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      show B.h * B.t + B.s * -B.j = 1 by rw [← hd]; ring,
      show B.j * B.t + B.t * -B.j = 0 by ring, zpow_one, zpow_zero, mul_one]
  · simp only [adj, monomial, mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      show B.h * -B.s + B.s * B.h = 0 by ring,
      show B.j * -B.s + B.t * B.h = 1 by rw [← hd]; ring, zpow_one, zpow_zero, one_mul]

theorem Basis.monomial_adj (B : Basis) (hd : B.h * B.t - B.j * B.s = 1)
    (p : G × G) : B.monomial (B.adj.monomial p) = p := by
  have h : B.adj.h * B.adj.t - B.adj.j * B.adj.s = 1 := by
    unfold adj
    rw [← hd]
    ring
  simpa [adj] using B.adj.adj_monomial h p

def monomialEquiv (a c : ℤ) : G × G ≃ G × G where
  toFun := (basis a c).monomial
  invFun := (basis a c).adj.monomial
  left_inv := (basis a c).adj_monomial (basis_det a c)
  right_inv := (basis a c).monomial_adj (basis_det a c)

open Additive

theorem degree_z (d : Additive G →+ ℤ) (x₁ x₂ : G) (a c : ℤ)
    (ha : d (ofMul x₁) = a) (hc : d (ofMul x₂) = c) :
    d (ofMul ((basis a c).monomial (x₁, x₂)).2) = 0 := by
  simp only [Basis.monomial, ofMul_mul, ofMul_zpow, map_add, map_zsmul,
    ha, hc, zsmul_eq_mul, Int.cast_id]
  rw [mul_comm _ a, mul_comm _ c, basis_degree]

theorem degree_u (dy dz : Additive G →+ ℤ) (y z : G) (b : ℤ)
    (hy : dy (ofMul y) = 1) (hz : dy (ofMul z) = 0)
    (hb : dz (ofMul y) = b) (hzz : dz (ofMul z) = 1) :
    dy (ofMul (y * z ^ (1 - b))) = 1 ∧ dz (ofMul (y * z ^ (1 - b))) = 1 := by
  simp only [ofMul_mul, ofMul_zpow, map_add, map_zsmul, hy, hz, hb, hzz, zsmul_eq_mul, Int.cast_id]
  constructor <;> ring

end LaurentCancellation
