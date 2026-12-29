module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Laurent polynomials with coefficients in powers of a fractional ideal

For an invertible fractional ideal `U` of `D` in `K` and `e : ℤ`, the Laurent polynomials whose
coefficient at `T i` lies in `U ^ (e * i)` for every `i : ℤ` form a subring of `K[T;T⁻¹]`. It is
the ring `A_e = ⨁ i, U ^ (e * i) T ^ i`. The construction needs only a commutative ring `D` and
a field `K` over it; in the application `K` is the fraction field of a domain `D`.
-/

@[expose] public section

namespace LaurentCancellation

open scoped LaurentPolynomial nonZeroDivisors

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]

/-! ### Scalar multiples of fractional ideals -/

section Scalar

variable [IsFractionRing D K]

/-- Membership in `(c)V` for `c ≠ 0`, by the inverse scalar. -/
theorem mem_spanSingleton_mul_iff_inv_mul_mem {c : K} (hc : c ≠ 0) (V : FractionalIdeal D⁰ K)
    (a : K) : a ∈ FractionalIdeal.spanSingleton D⁰ c * V ↔ c⁻¹ * a ∈ V := by
  constructor
  · intro h
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self D⁰ c⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · intro h
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self D⁰ c) h
    rwa [mul_inv_cancel_left₀ hc] at this

/-- The elements of `(c)V` are the multiples `c * v` with `v ∈ V`. -/
theorem mem_spanSingleton_mul_iff {c : K} (hc : c ≠ 0) (V : FractionalIdeal D⁰ K) (a : K) :
    a ∈ FractionalIdeal.spanSingleton D⁰ c * V ↔ ∃ v ∈ V, a = c * v := by
  rw [mem_spanSingleton_mul_iff_inv_mul_mem hc]
  constructor
  · exact fun h ↦ ⟨c⁻¹ * a, h, (mul_inv_cancel_left₀ hc a).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]

end Scalar

/-! ### The coefficient ring -/

/-- The subring of `K[T;T⁻¹]` of elements whose coefficient at `T i` lies in `U ^ (e * i)`. -/
def coeffSubring (U : (FractionalIdeal D⁰ K)ˣ) (e : ℤ) : Subring K[T;T⁻¹] where
  carrier := {f | ∀ i : ℤ, f.coeff i ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) :
    FractionalIdeal D⁰ K)}
  zero_mem' i := by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact Submodule.zero_mem _
  add_mem' hf hg i := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hf i) (hg i)
  neg_mem' {f} hf i := by
    have h : (-f).coeff i = -f.coeff i := by simp
    rw [h]
    exact Submodule.neg_mem _ (hf i)
  one_mem' i := by
    rw [← LaurentPolynomial.single_zero_one_eq_one, AddMonoidAlgebra.coeff_single]
    obtain rfl | hi := eq_or_ne i 0
    · simpa using FractionalIdeal.one_mem_one D⁰
    · rw [Finsupp.single_eq_of_ne hi]
      exact Submodule.zero_mem _
  mul_mem' {f g} hf hg i := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦ ?_
    dsimp only
    split_ifs with h
    · have := FractionalIdeal.mul_mem_mul (hf j) (hg k)
      rwa [← Units.val_mul, ← zpow_add, ← mul_add, h] at this
    · exact Submodule.zero_mem _

variable {U : (FractionalIdeal D⁰ K)ˣ} {e : ℤ}

theorem mem_coeffSubring {f : K[T;T⁻¹]} : f ∈ coeffSubring U e ↔
    ∀ i : ℤ, f.coeff i ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) :=
  Iff.rfl

/-- A monomial `a T ^ i` lies in the ring exactly when `a ∈ U ^ (e * i)`. -/
theorem single_mem_coeffSubring {i : ℤ} {a : K} :
    (.single i a : K[T;T⁻¹]) ∈ coeffSubring U e ↔
      a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  constructor
  · intro h
    have := h i
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h j
    rw [AddMonoidAlgebra.coeff_single]
    obtain rfl | hj := eq_or_ne j i
    · rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hj]
      exact Submodule.zero_mem _

theorem C_mul_T_mem_coeffSubring {i : ℤ} {a : K} :
    LaurentPolynomial.C a * LaurentPolynomial.T i ∈ coeffSubring U e ↔
      a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, single_mem_coeffSubring]

/-- The constants of the ring are the elements of `D`. -/
theorem C_mem_coeffSubring {a : K} :
    LaurentPolynomial.C a ∈ coeffSubring U e ↔ ∃ d : D, algebraMap D K d = a := by
  rw [← LaurentPolynomial.single_eq_C, single_mem_coeffSubring, mul_zero, zpow_zero,
    Units.val_one, FractionalIdeal.mem_one_iff]

theorem C_algebraMap_mem_coeffSubring (d : D) :
    LaurentPolynomial.C (algebraMap D K d) ∈ coeffSubring U e :=
  C_mem_coeffSubring.mpr ⟨d, rfl⟩

/-! ### Decomposition into monomials -/

/-- Every monomial of an element of the ring lies in the ring. -/
theorem single_coeff_mem_coeffSubring {f : K[T;T⁻¹]} (hf : f ∈ coeffSubring U e) (i : ℤ) :
    (.single i (f.coeff i) : K[T;T⁻¹]) ∈ coeffSubring U e :=
  single_mem_coeffSubring.mpr (hf i)

/-- An element of the ring is the finite sum of its monomials, taken in the ring. -/
theorem coeffSubring_eq_sum (f : coeffSubring U e) :
    f = ∑ i ∈ f.val.coeff.support,
      (⟨.single i (f.val.coeff i), single_coeff_mem_coeffSubring f.2 i⟩ : coeffSubring U e) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact (AddMonoidAlgebra.sum_coeff_single f.val).symm

/-- Induction on elements of the ring: monomials with allowed coefficients, and sums. -/
theorem coeffSubring_induction {motive : K[T;T⁻¹] → Prop} (zero : motive 0)
    (single : ∀ (i : ℤ) (a : K),
      a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) → motive (.single i a))
    (add : ∀ f ∈ coeffSubring U e, ∀ g ∈ coeffSubring U e, motive f → motive g → motive (f + g))
    {f : K[T;T⁻¹]} (hf : f ∈ coeffSubring U e) : motive f := by
  have h : f ∈ coeffSubring U e ∧ motive f := by
    rw [← AddMonoidAlgebra.sum_coeff_single f]
    refine Finset.sum_induction _ (fun g ↦ g ∈ coeffSubring U e ∧ motive g)
      (fun g₁ g₂ h₁ h₂ ↦ ⟨add_mem h₁.1 h₂.1, add g₁ h₁.1 g₂ h₂.1 h₁.2 h₂.2⟩)
      ⟨zero_mem _, zero⟩ fun i _ ↦ ⟨single_coeff_mem_coeffSubring hf i, single i _ (hf i)⟩
  exact h.2

end LaurentCancellation
