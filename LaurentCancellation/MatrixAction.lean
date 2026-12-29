module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LaurentCancellation

variable {ι κ μ G : Type*} [AddCommGroup G]

/-- Action of an integer matrix on a column in an additive abelian group. -/
def zAct [Fintype κ] (M : Matrix ι κ ℤ) (p : κ → G) : ι → G :=
  fun i => ∑ j, M i j • p j

theorem zAct_apply [Fintype κ] (M : Matrix ι κ ℤ) (p : κ → G) (i : ι) :
    zAct M p i = ∑ j, M i j • p j := rfl

@[simp] theorem zAct_one [Fintype ι] [DecidableEq ι] (p : ι → G) :
    zAct (1 : Matrix ι ι ℤ) p = p := by
  funext i
  simp [zAct, Matrix.one_apply, ite_smul]

theorem zAct_mul [Fintype κ] [Fintype μ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ)
    (p : μ → G) : zAct (A * B) p = zAct A (zAct B p) := by
  funext i
  simp only [zAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem zAct_reindex [Fintype κ] {ι' κ' : Type*} [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    (M : Matrix ι κ ℤ) (p : κ' → G) (i : ι) :
    zAct (Matrix.reindex e f M) p (e i) = zAct M (p ∘ f) i := by
  simp only [zAct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv f _ _ fun j => by simp).symm

/-- Two distinct coordinates followed by all the others. -/
noncomputable def pairEquiv {i j : ι} (h : i ≠ j) :
    Fin 2 ⊕ {k : ι // k ≠ i ∧ k ≠ j} ≃ ι :=
  Equiv.ofBijective (Sum.elim ![i, j] Subtype.val) <| by
    constructor
    · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a
        exacts [(hb.1 hab.symm).elim, (hb.2 hab.symm).elim]
      · fin_cases b
        exacts [(ha.1 hab).elim, (ha.2 hab).elim]
      · simpa using hab
    · intro k
      by_cases hi : k = i
      · exact ⟨.inl 0, by simp [hi]⟩
      by_cases hj : k = j
      · exact ⟨.inl 1, by simp [hj]⟩
      exact ⟨.inr ⟨k, hi, hj⟩, rfl⟩

@[simp] theorem pairEquiv_zero {i j : ι} (h : i ≠ j) : pairEquiv h (.inl 0) = i := rfl

@[simp] theorem pairEquiv_one {i j : ι} (h : i ≠ j) : pairEquiv h (.inl 1) = j := rfl

@[simp] theorem pairEquiv_inr {i j : ι} (h : i ≠ j) (k : {k : ι // k ≠ i ∧ k ≠ j}) :
    pairEquiv h (.inr k) = k := rfl

section Pair

variable [DecidableEq ι]

/-- The matrix acting by `B` on the coordinates `i`, `j` and trivially elsewhere. -/
noncomputable def pairMatrix {i j : ι} (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix ι ι ℤ :=
  Matrix.reindex (pairEquiv h) (pairEquiv h) (Matrix.fromBlocks B 0 0 1)

variable [Fintype ι] {i j : ι}

theorem det_pairMatrix (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (pairMatrix h B).det = B.det := by
  rw [pairMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem zAct_pairMatrix_left (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℤ) (p : ι → G) :
    zAct (pairMatrix h B) p i = B 0 0 • p i + B 0 1 • p j := by
  refine (zAct_reindex (pairEquiv h) (pairEquiv h) (Matrix.fromBlocks B 0 0 1) p (.inl 0)).trans ?_
  simp [zAct_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem zAct_pairMatrix_right (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℤ) (p : ι → G) :
    zAct (pairMatrix h B) p j = B 1 0 • p i + B 1 1 • p j := by
  refine (zAct_reindex (pairEquiv h) (pairEquiv h) (Matrix.fromBlocks B 0 0 1) p (.inl 1)).trans ?_
  simp [zAct_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem zAct_pairMatrix_of_ne (h : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℤ) (p : ι → G)
    {k : ι} (hi : k ≠ i) (hj : k ≠ j) : zAct (pairMatrix h B) p k = p k := by
  refine (zAct_reindex (pairEquiv h) (pairEquiv h) (Matrix.fromBlocks B 0 0 1) p
    (.inr ⟨k, hi, hj⟩)).trans ?_
  simp [zAct_apply, Fintype.sum_sum_type, Matrix.one_apply, ite_smul]

end Pair

end LaurentCancellation
