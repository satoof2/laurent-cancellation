module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.SetTheory.Cardinal.ToNat

/-!
# Transcendence degree from pure powers

For the numerical step in Lemma 5.1, the section ring only needs to embed
into the polynomial ring with all pure powers of one positive degree in its image.
The construction of this embedding belongs to the geometric comparison.
-/

public section

namespace LaurentCancellation

open MvPolynomial Algebra

/-- A subalgebra containing all pure powers of a fixed positive degree has
full transcendence degree by integrality of the ambient polynomial ring. -/
theorem trdeg_of_pure_powers {K ι : Type} [Field K] (A : Subalgebra K (MvPolynomial ι K))
    {d : ℕ} (hd : 0 < d) (h : ∀ i : ι, (X i : MvPolynomial ι K) ^ d ∈ A) :
    trdeg K A = Cardinal.mk ι := by
  have alg : Algebra.IsAlgebraic A (MvPolynomial ι K) := by
    constructor
    intro p
    apply IsIntegral.isAlgebraic
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := A) (x := algebraMap K A a)
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      exact hp.mul (IsIntegral.of_pow hd (isIntegral_algebraMap (R := A) (x := ⟨_, h i⟩)))
  have H := trdeg_add_eq K A (A := MvPolynomial ι K)
  rw [trdeg_eq_zero_iff.mpr alg, add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at H
  exact H

variable {κ d : ℕ}

/-- The image algebra on the κ + 1 homogeneous coordinates has full transcendence degree. -/
theorem trdeg_complex_of_pure_powers (A : Subalgebra ℂ (MvPolynomial (Fin (κ + 1)) ℂ))
    (hd : 0 < d) (h : ∀ i, (X i : MvPolynomial (Fin (κ + 1)) ℂ) ^ d ∈ A) :
    trdeg ℂ A = ↑(κ + 1 : ℕ) := by
  rw [trdeg_of_pure_powers A hd h, Cardinal.mk_fin]

variable {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Transport the finite cardinal equality back to the section ring, allowing
the source to live in a larger universe than the polynomial ring. -/
theorem trdeg_of_injective_pure_powers (φ : S →ₐ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ)
    (hφ : Function.Injective φ) (hd : 0 < d) (h : ∀ i, X i ^ d ∈ φ.range) :
    trdeg ℂ S = ↑(κ + 1 : ℕ) := by
  have H := (AlgEquiv.ofInjective φ hφ).lift_trdeg_eq
  rw [trdeg_complex_of_pure_powers φ.range hd h, Cardinal.lift_natCast] at H
  simpa using H

/-- Numerical logarithmic Kodaira dimension for a ring with the indicated embedding.
The preceding cardinal equality guarantees finiteness and positivity before subtraction. -/
theorem logKodairaDimension_of_pure_powers (φ : S →ₐ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ)
    (hφ : Function.Injective φ) (hd : 0 < d) (h : ∀ i, X i ^ d ∈ φ.range) :
    (trdeg ℂ S).toNat - 1 = κ := by
  rw [trdeg_of_injective_pure_powers φ hφ hd h, Cardinal.toNat_natCast, Nat.add_sub_cancel]

end LaurentCancellation
