module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LaurentCancellation.Degree35

/-- Exponent matrix of Example 4.3. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := !![12, 7; 5, 3]

def c : Fin 2 → ℤ := ![7, 5]
def k : Fin 2 → ℤ := ![-3, -1]
def d : Fin 2 → ℤ := ![14, 15]

theorem det_M : M.det = 1 := by
  rw [Matrix.det_fin_two]
  rfl

theorem mulVec_c : M.mulVec c = ![119, 50] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, c]

theorem degree_eq : d = (35 : ℤ) • k + M.mulVec c := by
  rw [mulVec_c]
  funext i
  fin_cases i <;> rfl

variable {G : Type*} [CommGroup G]

def forward (f : G) (z : G × G) : G × G :=
  (z.1 ^ 12 * z.2 ^ 7 / f ^ 3, z.1 ^ 5 * z.2 ^ 3 / f)

def inverse (f : G) (w : G × G) : G × G :=
  (f ^ 2 * w.1 ^ 3 / w.2 ^ 7, w.2 ^ 12 / (f ^ 3 * w.1 ^ 5))

theorem inverse_forward (f : G) (z : G × G) : inverse f (forward f z) = z := by
  apply Prod.ext <;> apply Additive.ofMul.injective <;>
    simp only [forward, inverse, ofMul_mul, ofMul_div, ofMul_pow] <;>
    abel

theorem forward_inverse (f : G) (w : G × G) : forward f (inverse f w) = w := by
  apply Prod.ext <;> apply Additive.ofMul.injective <;>
    simp only [forward, inverse, ofMul_mul, ofMul_div, ofMul_pow] <;>
    abel

theorem forward_chart (f g : G) (z : G × G) :
    forward (g ^ 35 * f) (g ^ 7 * z.1, g ^ 5 * z.2) =
      (g ^ 14 * (forward f z).1, g ^ 15 * (forward f z).2) := by
  apply Prod.ext <;> apply Additive.ofMul.injective <;>
    simp only [forward, ofMul_mul, ofMul_div, ofMul_pow] <;>
    abel

theorem inverse_chart (f g : G) (w : G × G) :
    inverse (g ^ 35 * f) (g ^ 14 * w.1, g ^ 15 * w.2) =
      (g ^ 7 * (inverse f w).1, g ^ 5 * (inverse f w).2) := by
  apply Prod.ext <;> apply Additive.ofMul.injective <;>
    simp only [inverse, ofMul_mul, ofMul_div, ofMul_pow] <;>
    abel

end LaurentCancellation.Degree35
