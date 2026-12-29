module

public import LaurentCancellation.CrtPair
public import LaurentCancellation.MatrixAction
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace LaurentCancellation

section Finite

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- One step of the construction: multiply the entry `i` by `r` using `j` as auxiliary entry,
leaving every entry other than `i` unchanged. -/
theorem exists_zAct_eq_update {i j : ι} (h : i ≠ j) {m l r : ℤ} (hml : IsCoprime m l)
    (hr : IsCoprime r m) :
    ∃ M : Matrix ι ι ℤ, M.det = 1 ∧ ∀ p : ι → G, m • p i = 0 → l • p j = 0 →
      zAct M p = Function.update p i (r • p i) := by
  obtain ⟨a, c, f, ha, -, -, hdet, hc, hf⟩ := crtPairCoeffs hml hr (isCoprime_one_left (x := l))
  refine ⟨pairMatrix h !![a, l; c, f], ?_, fun p hp hq => ?_⟩
  · rw [det_pairMatrix, Matrix.det_fin_two_of, hdet]
  obtain ⟨hi, hj⟩ := crtPairAct hp hq ha hc hf
  funext k
  by_cases hki : k = i
  · subst hki
    simpa [zAct_pairMatrix_left] using hi
  by_cases hkj : k = j
  · subst hkj
    simpa [zAct_pairMatrix_right, hki] using hj
  · rw [zAct_pairMatrix_of_ne h _ p hki hkj, Function.update_of_ne hki]

/-- Integers `m i` annihilating the entries suffice; they need not be the exact orders. -/
theorem exists_zAct_eq_smul [Nontrivial ι] {m r : ι → ℤ} {p : ι → G}
    (hm : Pairwise fun i j => IsCoprime (m i) (m j)) (hr : ∀ i, IsCoprime (r i) (m i))
    (hp : ∀ i, m i • p i = 0) :
    ∃ M : Matrix ι ι ℤ, M.det = 1 ∧ ∀ i, zAct M p i = r i • p i := by
  suffices H : ∀ S : Finset ι, ∃ M : Matrix ι ι ℤ, M.det = 1 ∧
      zAct M p = fun k => if k ∈ S then r k • p k else p k by
    obtain ⟨M, hdet, hM⟩ := H Finset.univ
    exact ⟨M, hdet, fun i => by simp [hM]⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, Matrix.det_one, by simp⟩
  | insert i S hi ih =>
    obtain ⟨M, hdet, hM⟩ := ih
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨N, hN, hact⟩ := exists_zAct_eq_update (G := G) hji.symm (hm hji.symm) (hr i)
    refine ⟨N * M, by rw [Matrix.det_mul, hN, hdet, one_mul], ?_⟩
    rw [zAct_mul, hM, hact _ (by simp [hi, hp]) ?_]
    · funext k
      by_cases hk : k = i
      · subst hk
        simp [hi]
      · simp [hk]
    · split_ifs
      · rw [smul_comm, hp, smul_zero]
      · exact hp j

/-- Integral form of the construction. The matrix depends only on the moduli and multipliers;
its column `j` is congruent modulo `m j` to that of the diagonal matrix with entries `r`. -/
theorem crtMatrixCoeffs [Nontrivial ι] {m : ι → ℕ} {r : ι → ℤ}
    (hm : Pairwise fun i j => (m i).Coprime (m j)) (hr : ∀ i, IsCoprime (r i) (m i)) :
    ∃ M : Matrix ι ι ℤ, M.det = 1 ∧
      ∀ i j, (m j : ℤ) ∣ M i j - Matrix.diagonal r i j := by
  -- Treat all columns at once in the product of the groups `ZMod (m j)`.
  let e : ι → ∀ j, ZMod (m j) := fun i => Pi.single i 1
  obtain ⟨M, hdet, hM⟩ := exists_zAct_eq_smul (m := fun i => (m i : ℤ)) (p := e)
    (fun i j hij => Nat.isCoprime_iff_coprime.mpr (hm hij)) hr (fun i => by
      funext j
      by_cases hij : j = i
      · subst hij
        simp [e]
      · simp [e, hij])
  refine ⟨M, hdet, fun i j => ?_⟩
  have h := congrFun (hM i) j
  have hl : zAct M e i j = (M i j : ZMod (m j)) := by
    rw [zAct_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk
      simp [e, hk.symm]
    · simp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← hl, h, sub_eq_zero]
  by_cases hij : i = j
  · subst hij
    simp [e]
  · simp [e, hij, Ne.symm hij]

/-- Columnwise congruence to a diagonal matrix gives its action on every annihilated column. -/
theorem zAct_eq_smul_of_dvd {m r : ι → ℤ} {M : Matrix ι ι ℤ} {p : ι → G}
    (hM : ∀ i j, m j ∣ M i j - Matrix.diagonal r i j) (hp : ∀ j, m j • p j = 0) (i : ι) :
    zAct M p i = r i • p i := by
  rw [zAct_apply, Finset.sum_congr rfl fun j _ => zsmul_eq_of_dvd_sub (hp j) (hM i j)]
  simp [Matrix.diagonal_apply, ite_smul]

end Finite

/-- Lemma 4.1. A column of length at least two whose entries have pairwise coprime orders is
multiplied entrywise by prescribed units by one integer matrix of determinant one. -/
theorem crtMatrix {G : Type*} [AddCommGroup G] {n : ℕ} (hn : 2 ≤ n) {p : Fin n → G}
    {r : Fin n → ℤ} (hp : Pairwise fun i j => (addOrderOf (p i)).Coprime (addOrderOf (p j)))
    (hr : ∀ i, IsCoprime (r i) (addOrderOf (p i))) :
    ∃ M : Matrix.SpecialLinearGroup (Fin n) ℤ,
      ∀ i, zAct (M : Matrix (Fin n) (Fin n) ℤ) p i = r i • p i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨M, hdet, hM⟩ := crtMatrixCoeffs hp hr
  exact ⟨⟨M, hdet⟩, zAct_eq_smul_of_dvd hM fun j =>
    addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl⟩

end LaurentCancellation
