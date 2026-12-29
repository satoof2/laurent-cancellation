module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace LaurentCancellation

variable {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Ring L] [Algebra R L]
  {I : Ideal R}

/-- An endomorphism with image in `I • ⊤` raises the `I`-adic filtration by one step. -/
theorem map_pow_smul_top_le {N : Module.End R M} (hN : ∀ x, N x ∈ I • (⊤ : Submodule R M))
    (j : ℕ) : (I ^ j • (⊤ : Submodule R M)).map N ≤ I ^ (j + 1) • ⊤ := by
  rw [Submodule.map_smul'', pow_succ, Submodule.mul_smul]
  refine Submodule.smul_mono le_rfl ?_
  rintro _ ⟨x, -, rfl⟩
  exact hN x

theorem pow_apply_mem {N : Module.End R M} (hN : ∀ x, N x ∈ I • (⊤ : Submodule R M))
    (j : ℕ) (x : M) : (N ^ j) x ∈ I ^ j • (⊤ : Submodule R M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' N, mul_apply_eq_comp]
    exact map_pow_smul_top_le hN j (Submodule.mem_map_of_mem ih)

theorem pow_eq_zero_of_mem_smul_top {N : Module.End R M}
    (hN : ∀ x, N x ∈ I • (⊤ : Submodule R M)) {m : ℕ} (hI : I ^ m = 0) : N ^ m = 0 := by
  ext x
  simpa [hI] using pow_apply_mem hN m x

/-- The finite geometric series `∑ (-(A - 1)) ^ j` is a two-sided inverse of `A`. -/
theorem geom_sum_inverse {A : Module.End R M}
    (hA : ∀ x, A x - x ∈ I • (⊤ : Submodule R M)) {m : ℕ} (hI : I ^ m = 0) :
    (∑ j ∈ Finset.range m, (-(A - 1)) ^ j) * A = 1 ∧
      A * (∑ j ∈ Finset.range m, (-(A - 1)) ^ j) = 1 := by
  have h : (-(A - 1)) ^ m = 0 :=
    pow_eq_zero_of_mem_smul_top (I := I) (fun x => neg_mem (hA x)) hI
  have e : 1 - -(A - 1) = A := by abel
  have h₁ := geom_sum_mul_neg (-(A - 1)) m
  have h₂ := mul_neg_geom_sum (-(A - 1)) m
  rw [h, e, sub_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem linear_bijective_of_sub_mem (hI : IsNilpotent I) (A : Module.End R M)
    (hA : ∀ x, A x - x ∈ I • (⊤ : Submodule R M)) : Function.Bijective A := by
  obtain ⟨m, hm⟩ := hI
  obtain ⟨h₁, h₂⟩ := geom_sum_inverse hA hm
  exact Function.bijective_iff_has_inverse.mpr
    ⟨_, fun x => LinearMap.congr_fun h₁ x, fun x => LinearMap.congr_fun h₂ x⟩

/-- An algebra endomorphism congruent to the identity modulo a nilpotent ideal is bijective. -/
theorem algHom_bijective_of_sub_mem (hI : IsNilpotent I) (σ : L →ₐ[R] L)
    (hσ : ∀ x, σ x - x ∈ I • (⊤ : Submodule R L)) : Function.Bijective σ :=
  linear_bijective_of_sub_mem hI σ.toLinearMap hσ

/-- The resulting algebra automorphism. -/
noncomputable def nilLiftEquiv (hI : IsNilpotent I) (σ : L →ₐ[R] L)
    (hσ : ∀ x, σ x - x ∈ I • (⊤ : Submodule R L)) : L ≃ₐ[R] L :=
  AlgEquiv.ofBijective σ (algHom_bijective_of_sub_mem hI σ hσ)

@[simp] theorem nilLiftEquiv_apply (hI : IsNilpotent I) (σ : L →ₐ[R] L)
    (hσ : ∀ x, σ x - x ∈ I • (⊤ : Submodule R L)) (x : L) :
    nilLiftEquiv hI σ hσ x = σ x := rfl

@[simp] theorem nilLiftEquiv_toAlgHom (hI : IsNilpotent I) (σ : L →ₐ[R] L)
    (hσ : ∀ x, σ x - x ∈ I • (⊤ : Submodule R L)) :
    (nilLiftEquiv hI σ hσ).toAlgHom = σ := rfl

/-- The inverse is the finite geometric series of the paper. -/
theorem nilLiftEquiv_symm_apply (hI : IsNilpotent I) (σ : L →ₐ[R] L)
    (hσ : ∀ x, σ x - x ∈ I • (⊤ : Submodule R L)) {m : ℕ} (hm : I ^ m = 0) (x : L) :
    (nilLiftEquiv hI σ hσ).symm x =
      (∑ j ∈ Finset.range m, (-(σ.toLinearMap - 1)) ^ j : Module.End R L) x := by
  rw [AlgEquiv.symm_apply_eq]
  exact (LinearMap.congr_fun (geom_sum_inverse (A := σ.toLinearMap) hσ hm).2 x).symm

end LaurentCancellation
