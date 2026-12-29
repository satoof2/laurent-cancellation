module

public import Mathlib.RingTheory.PicardGroup

@[expose] public section

namespace LaurentCancellation

open CommRing (Pic)
open scoped TensorProduct

universe u v

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The iterated tensor power as a bundled module: `R` in degree zero, then `- ⊗[R] M`. -/
noncomputable def tensorPowObj : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | k + 1 => ModuleCat.of R (tensorPowObj k ⊗[R] M)

/-- The iterated tensor power `(((R ⊗ M) ⊗ M) ⊗ ⋯) ⊗ M` with `k` factors `M`. -/
def TensorPow (k : ℕ) : Type u := tensorPowObj R M k

noncomputable instance (k : ℕ) : AddCommGroup (TensorPow R M k) :=
  inferInstanceAs (AddCommGroup (tensorPowObj R M k))

noncomputable instance (k : ℕ) : Module R (TensorPow R M k) :=
  inferInstanceAs (Module R (tensorPowObj R M k))

/-- The zeroth tensor power is the base ring. -/
noncomputable def tensorPowZero : TensorPow R M 0 ≃ₗ[R] R := .refl R R

/-- The recursion for tensor powers. -/
noncomputable def tensorPowSucc (k : ℕ) :
    TensorPow R M (k + 1) ≃ₗ[R] TensorPow R M k ⊗[R] M := .refl R (TensorPow R M k ⊗[R] M)

variable [Module.Invertible R M]

instance tensorPow_invertible (k : ℕ) : Module.Invertible R (TensorPow R M k) := by
  induction k with
  | zero => exact .congr (tensorPowZero R M).symm
  | succ k ih => exact .congr (tensorPowSucc R M k).symm

/-- The class of a tensor power is the power of the class. -/
theorem mk_tensorPow (k : ℕ) : Pic.mk R (TensorPow R M k) = Pic.mk R M ^ k := by
  induction k with
  | zero => rw [pow_zero, Pic.mk_eq_one_iff]; exact ⟨tensorPowZero R M⟩
  | succ k ih =>
    rw [pow_succ, ← ih, ← Pic.mk_tensor, Pic.mk_eq_mk_iff]
    exact ⟨tensorPowSucc R M k⟩

variable {R M}

/-- A relation `[M] ^ m = 1` trivializes the `m`-th tensor power. -/
theorem nonempty_tensorPow_equiv_self {m : ℕ} (hm : Pic.mk R M ^ m = 1) :
    Nonempty (TensorPow R M m ≃ₗ[R] R) :=
  Pic.mk_eq_one_iff.mp ((mk_tensorPow R M m).trans hm)

/-- A relation `[N] = [M] ^ r` identifies the `r`-th tensor power with `N`. -/
theorem nonempty_tensorPow_equiv {N : Type v} [AddCommGroup N] [Module R N]
    [Module.Invertible R N] {r : ℕ} (hN : Pic.mk R N = Pic.mk R M ^ r) :
    Nonempty (TensorPow R M r ≃ₗ[R] N) :=
  Pic.mk_eq_mk_iff.mp ((mk_tensorPow R M r).trans hN.symm)

/-- Both isomorphisms, from the power relations alone. No condition on `m` or `r` is needed. -/
theorem nonempty_tensorPow_equivs {N : Type v} [AddCommGroup N] [Module R N]
    [Module.Invertible R N] {m r : ℕ} (hm : Pic.mk R M ^ m = 1)
    (hN : Pic.mk R N = Pic.mk R M ^ r) :
    Nonempty (TensorPow R M m ≃ₗ[R] R) ∧ Nonempty (TensorPow R M r ≃ₗ[R] N) :=
  ⟨nonempty_tensorPow_equiv_self hm, nonempty_tensorPow_equiv hN⟩

/-- An order condition on the class gives the power relation used above. -/
theorem mk_pow_eq_one_of_orderOf_eq {m : ℕ} (hm : orderOf (Pic.mk R M) = m) :
    Pic.mk R M ^ m = 1 :=
  hm ▸ pow_orderOf_eq_one _

end LaurentCancellation
