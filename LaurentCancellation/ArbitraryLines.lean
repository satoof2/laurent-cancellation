module

public import LaurentCancellation.PuncturedFrames
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proposition 4.2 for arbitrary line bundle representatives

Let `U` be an arbitrary scheme, and let `L j, Q j` (`j : J`, with `J` finite and nontrivial) be
arbitrary line sheaves on `U` (`IsLineSheaf`) whose isomorphism classes in `LineClass U` satisfy
`[L j] ^ m j = 1` (with `0 < m j`) and `[Q j] = [L j] ^ r j`, where the `m j` are pairwise coprime
and each `r j` is prime to `m j`.

Combining `nonempty_sheafPow_isos` (`AffineLines`), `CommonFrameCover` (`PuncturedFrames`), and
`exists_torsionBundleIso` (`TorsionMultiplier`), the fibre products `∏ᶜ (L j)ˣ` and `∏ᶜ (Q j)ˣ`
over `U` are isomorphic over `U`, and hence remain isomorphic after taking the product with
`torusPower U (Fin s)` for every `s : ℕ`. The same determinant-one integer matrix `M` (extended by
an identity block for each `s`) carries the tuple of classes of `L` to that of `Q` in the torsion
group `Additive (LineClass U)ˣ`.

No affineness, smoothness, irreducibility, Picard group computation, explicit integer exponents
`c`, local frames, power trivializations, or comparison isomorphisms are assumed. Applying this to
`U = D₊(F)` with distinct primes `m i` and `2 ≤ r i ≤ m i - 2` yields Proposition 4.2 for arbitrary
line bundle representatives.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

/-! ### Arithmetic hypotheses -/

/-- A natural number strictly between `0` and a prime `p` is coprime to `p` in `ℤ`. -/
theorem isCoprime_of_prime_lt {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hrp : r < p) :
    IsCoprime (r : ℤ) (p : ℤ) := by
  have h : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd hr0 hd
    omega
  exact Nat.isCoprime_iff_coprime.mpr h.symm

/-- A natural number in `[2, p - 2]` is coprime to the prime `p` in `ℤ`. -/
theorem isCoprime_of_prime_range {p r : ℕ} (hp : p.Prime) (h₂ : 2 ≤ r) (hr : r ≤ p - 2) :
    IsCoprime (r : ℤ) (p : ℤ) :=
  isCoprime_of_prime_lt hp (by omega) (by omega)

/-- Distinct primes are pairwise coprime. -/
theorem coprime_of_distinct_primes {J : Type*} {m : J → ℕ} (hp : ∀ j, (m j).Prime)
    (hinj : Function.Injective m) : Pairwise fun i j => (m i).Coprime (m j) :=
  fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)

/-! ### Fibre products and stabilization -/

/-- The fibre product over `U` of the complements of the zero sections of the line sheaves `L j`. -/
def puncturedLineProduct {U : Scheme.{u}} {J : Type} [Fintype J] (L : J → U.Modules)
    (hL : ∀ j, IsLineSheaf (L j)) : Over U :=
  ∏ᶜ fun j => puncturedLineBundle (L j) (hL j)

/-- Stabilizing an isomorphism over `U` by taking the product with `torusPower U (Fin s)`. -/
def stabilizeOverIso {U : Scheme.{u}} {P Q : Over U} (Φ : P ≅ Q) (s : ℕ) :
    P ⨯ torusPower U (Fin s) ≅ Q ⨯ torusPower U (Fin s) :=
  prod.mapIso Φ (Iso.refl _)

/-! ### Torsion units in `LineClass U` and matrix orbits -/

/-- A line sheaf whose class has a positive annihilating power `m` defines a unit in
`LineClass U`. -/
def lineClassUnit {U : Scheme.{u}} (L : U.Modules) (hL : IsLineSheaf L) {m : ℕ} (hm0 : 0 < m)
    (hm : lineClass L hL ^ m = 1) : (LineClass U)ˣ where
  val := lineClass L hL
  inv := lineClass L hL ^ (m - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hm0, hm]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hm0, hm]

@[simp] theorem lineClassUnit_val {U : Scheme.{u}} (L : U.Modules) (hL : IsLineSheaf L) {m : ℕ}
    (hm0 : 0 < m) (hm : lineClass L hL ^ m = 1) :
    (lineClassUnit L hL hm0 hm : LineClass U) = lineClass L hL := rfl

theorem lineClassUnit_pow {U : Scheme.{u}} (L : U.Modules) (hL : IsLineSheaf L) {m : ℕ}
    (hm0 : 0 < m) (hm : lineClass L hL ^ m = 1) :
    lineClassUnit L hL hm0 hm ^ m = 1 :=
  Units.ext (by simp [hm])

theorem lineClassUnit_pow_eq {U : Scheme.{u}} {L Q : U.Modules} (hL : IsLineSheaf L)
    (hQ : IsLineSheaf Q) {m r : ℕ} (hm0 : 0 < m) (hm : lineClass L hL ^ m = 1)
    (hr : lineClass Q hQ = lineClass L hL ^ r) :
    lineClassUnit Q hQ hm0 (by rw [hr, ← pow_mul, mul_comm, pow_mul, hm, one_pow]) =
      lineClassUnit L hL hm0 hm ^ r :=
  Units.ext (by simp [hr])

/-- Extending a matrix by an identity block acts on a column extended by zeros. -/
theorem zAct_fromBlocks_one_elim {J K G : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    [DecidableEq K] [AddCommGroup G] (M : Matrix J J ℤ) (p : J → G) :
    zAct (Matrix.fromBlocks M 0 0 (1 : Matrix K K ℤ)) (Sum.elim p fun _ => 0) =
      Sum.elim (zAct M p) fun _ => 0 := by
  funext x
  cases x <;> simp [zAct_apply, Fintype.sum_sum_type]

/-- The additive class of `L` inside `Additive (LineClass U)ˣ`. -/
def addLineClass {U : Scheme.{u}} (L : U.Modules) (hL : IsLineSheaf L) {m : ℕ} (hm0 : 0 < m)
    (hm : lineClass L hL ^ m = 1) : Additive (LineClass U)ˣ :=
  Additive.ofMul (lineClassUnit L hL hm0 hm)

theorem zsmul_addLineClass_eq_zero {U : Scheme.{u}} (L : U.Modules) (hL : IsLineSheaf L) {m : ℕ}
    (hm0 : 0 < m) (hm : lineClass L hL ^ m = 1) :
    (m : ℤ) • addLineClass L hL hm0 hm = 0 := by
  rw [natCast_zsmul]
  exact congrArg Additive.ofMul (lineClassUnit_pow L hL hm0 hm)

theorem addLineClass_eq_zsmul {U : Scheme.{u}} {L Q : U.Modules} (hL : IsLineSheaf L)
    (hQ : IsLineSheaf Q) {m r : ℕ} (hm0 : 0 < m) (hm : lineClass L hL ^ m = 1)
    (hr : lineClass Q hQ = lineClass L hL ^ r) :
    addLineClass Q hQ hm0 (by rw [hr, ← pow_mul, mul_comm, pow_mul, hm, one_pow]) =
      (r : ℤ) • addLineClass L hL hm0 hm := by
  rw [natCast_zsmul]
  exact congrArg Additive.ofMul (lineClassUnit_pow_eq hL hQ hm0 hm hr)

/-! ### Main theorems for arbitrary line sheaves over an arbitrary scheme -/

section ArbitraryBase

variable {U : Scheme.{u}}

/-- General Proposition 4.2 for arbitrary line sheaves on an arbitrary scheme `U`. If the classes
of `L j` are annihilated by pairwise coprime positive integers `m j`, and `[Q j] = [L j] ^ r j`
with `r j` prime to `m j`, then:
1. the fibre products `∏ᶜ (L j)ˣ` and `∏ᶜ (Q j)ˣ` are isomorphic over `U`,
2. their stabilizations by `torusPower U (Fin s)` are isomorphic over `U` for every `s : ℕ`, and
3. a single determinant-one integer matrix `M` (extended by an identity block for every `s`)
   carries the classes of `L` to those of `Q` in `Additive (LineClass U)ˣ`. -/
theorem arbitraryLines_iso_of_coprime_annihilators {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial J] {L Q : J → U.Modules} (hL : ∀ j, IsLineSheaf (L j))
    (hQ : ∀ j, IsLineSheaf (Q j)) {m r : J → ℕ} (hm0 : ∀ j, 0 < m j)
    (hm_cop : Pairwise fun i j => (m i).Coprime (m j))
    (hr_cop : ∀ j, IsCoprime (r j : ℤ) (m j : ℤ))
    (hm_pow : ∀ j, lineClass (L j) (hL j) ^ m j = 1)
    (hr_eq : ∀ j, lineClass (Q j) (hQ j) = lineClass (L j) (hL j) ^ r j) :
    (∃ M : Matrix J J ℤ, M.det = 1 ∧
      (∀ i, zAct M (fun j => addLineClass (L j) (hL j) (hm0 j) (hm_pow j)) i =
        addLineClass (Q i) (hQ i) (hm0 i)
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul, hm_pow i, one_pow])) ∧
      ∀ s : ℕ,
        (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ)).det = 1 ∧
        zAct (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ))
          (Sum.elim (fun j => addLineClass (L j) (hL j) (hm0 j) (hm_pow j)) fun _ => 0) =
        Sum.elim (fun i => addLineClass (Q i) (hQ i) (hm0 i)
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul, hm_pow i, one_pow])) fun _ => 0) ∧
    Nonempty (puncturedLineProduct L hL ≅ puncturedLineProduct Q hQ) ∧
    ∀ s : ℕ, Nonempty (puncturedLineProduct L hL ⨯ torusPower U (Fin s) ≅
      puncturedLineProduct Q hQ ⨯ torusPower U (Fin s)) := by
  have hisos : ∀ j, Nonempty (sheafPow (L j) (m j) ≅ 𝟙_ U.Modules) ∧
      Nonempty (sheafPow (L j) (r j) ≅ Q j) :=
    fun j => nonempty_sheafPow_isos (hL j) (hQ j) (hm_pow j) (hr_eq j)
  let φ : ∀ j, sheafPow (L j) (m j) ≅ 𝟙_ U.Modules := fun j => (hisos j).1.some
  let ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j := fun j => (hisos j).2.some
  obtain ⟨C⟩ := exists_commonFrameCover hL
  obtain ⟨M, b, Φ, hdet, hM, _⟩ := exists_torsionBundleIso (r := fun j => (r j : ℤ))
    hm_cop hr_cop (C.isLineTransition hL) (C.pow_isLineTransition hQ ψ)
    (C.isPowerTrivialization φ)
  have hdvd : ∀ i j, (m j : ℤ) ∣ M i j - Matrix.diagonal (fun k => (r k : ℤ)) i j := fun i j =>
    ⟨b i j, by rw [hM i j, add_sub_cancel_left]⟩
  have horbit : ∀ i, zAct M (fun j => addLineClass (L j) (hL j) (hm0 j) (hm_pow j)) i =
      addLineClass (Q i) (hQ i) (hm0 i)
        (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul, hm_pow i, one_pow]) := fun i => by
    rw [zAct_eq_smul_of_dvd hdvd (fun j => zsmul_addLineClass_eq_zero (L j) (hL j) (hm0 j)
      (hm_pow j)) i, addLineClass_eq_zsmul (hL i) (hQ i) (hm0 i) (hm_pow i) (hr_eq i)]
  refine ⟨⟨M, hdet, horbit, fun s => ⟨?_, ?_⟩⟩, ⟨Φ⟩, fun s => ⟨stabilizeOverIso Φ s⟩⟩
  · rw [Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one, one_mul]
  · rw [zAct_fromBlocks_one_elim, funext horbit]

/-- Proposition 4.2 for arbitrary line sheaves on an arbitrary scheme `U` with `n ≥ 2` and pairwise
coprime positive orders `m i`. -/
theorem arbitraryLines_iso_of_coprime_orders {n : ℕ} (hn : 2 ≤ n) {L Q : Fin n → U.Modules}
    (hL : ∀ i, IsLineSheaf (L i)) (hQ : ∀ i, IsLineSheaf (Q i)) {m r : Fin n → ℕ}
    (hm0 : ∀ i, 0 < m i) (hord : ∀ i, orderOf (lineClass (L i) (hL i)) = m i)
    (hm_cop : Pairwise fun i j => (m i).Coprime (m j))
    (hr_cop : ∀ i, IsCoprime (r i : ℤ) (m i : ℤ))
    (hr_eq : ∀ i, lineClass (Q i) (hQ i) = lineClass (L i) (hL i) ^ r i) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧
      (∀ i, zAct M (fun j => addLineClass (L j) (hL j) (hm0 j)
          (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) i =
        addLineClass (Q i) (hQ i) (hm0 i)
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) ∧
      ∀ s : ℕ,
        (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ)).det = 1 ∧
        zAct (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ))
          (Sum.elim (fun j => addLineClass (L j) (hL j) (hm0 j)
            (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) fun _ => 0) =
        Sum.elim (fun i => addLineClass (Q i) (hQ i) (hm0 i)
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) fun _ => 0) ∧
    Nonempty (puncturedLineProduct L hL ≅ puncturedLineProduct Q hQ) ∧
    ∀ s : ℕ, Nonempty (puncturedLineProduct L hL ⨯ torusPower U (Fin s) ≅
      puncturedLineProduct Q hQ ⨯ torusPower U (Fin s)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact arbitraryLines_iso_of_coprime_annihilators hL hQ hm0 hm_cop hr_cop
    (fun i => lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i)) hr_eq

/-- Proposition 4.2 for arbitrary line sheaves on an arbitrary scheme `U` under the numerical data
of the paper: `n ≥ 2`, distinct prime orders `m i`, and `2 ≤ r i ≤ m i - 2`. -/
theorem arbitraryLines_iso_of_prime_orders {n : ℕ} (hn : 2 ≤ n) {L Q : Fin n → U.Modules}
    (hL : ∀ i, IsLineSheaf (L i)) (hQ : ∀ i, IsLineSheaf (Q i)) {m r : Fin n → ℕ}
    (hp : ∀ i, (m i).Prime) (hinj : Function.Injective m)
    (hord : ∀ i, orderOf (lineClass (L i) (hL i)) = m i)
    (h₂ : ∀ i, 2 ≤ r i) (hr : ∀ i, r i ≤ m i - 2)
    (hr_eq : ∀ i, lineClass (Q i) (hQ i) = lineClass (L i) (hL i) ^ r i) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧
      (∀ i, zAct M (fun j => addLineClass (L j) (hL j) (hp j).pos
          (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) i =
        addLineClass (Q i) (hQ i) (hp i).pos
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) ∧
      ∀ s : ℕ,
        (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ)).det = 1 ∧
        zAct (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ))
          (Sum.elim (fun j => addLineClass (L j) (hL j) (hp j).pos
            (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) fun _ => 0) =
        Sum.elim (fun i => addLineClass (Q i) (hQ i) (hp i).pos
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) fun _ => 0) ∧
    Nonempty (puncturedLineProduct L hL ≅ puncturedLineProduct Q hQ) ∧
    ∀ s : ℕ, Nonempty (puncturedLineProduct L hL ⨯ torusPower U (Fin s) ≅
      puncturedLineProduct Q hQ ⨯ torusPower U (Fin s)) :=
  arbitraryLines_iso_of_coprime_orders hn hL hQ (fun i => (hp i).pos) hord
    (coprime_of_distinct_primes hp hinj) (fun i => isCoprime_of_prime_range (hp i) (h₂ i) (hr i))
    hr_eq

end ArbitraryBase

/-! ### Specialization to `U = D₊(F) ⊆ ℙ^κ_ℂ` -/

section ProjectiveComplement

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Proposition 4.2 on `U = D₊(F)` for arbitrary line bundle representatives `L i, Q i` with
distinct prime orders `m i` and `2 ≤ r i ≤ m i - 2`, without assuming `Pic(U) = ℤ / ℓℤ`,
smoothness, irreducibility, or explicit exponents `c`. -/
theorem proposition_4_2_arbitraryLines {κ : ℕ} (F : MvPolynomial (Fin (κ + 1)) ℂ)
    {n : ℕ} (hn : 2 ≤ n) {L Q : Fin n → (frameBase F).toScheme.Modules}
    (hL : ∀ i, IsLineSheaf (L i)) (hQ : ∀ i, IsLineSheaf (Q i)) {m r : Fin n → ℕ}
    (hp : ∀ i, (m i).Prime) (hinj : Function.Injective m)
    (hord : ∀ i, orderOf (lineClass (L i) (hL i)) = m i)
    (h₂ : ∀ i, 2 ≤ r i) (hr : ∀ i, r i ≤ m i - 2)
    (hr_eq : ∀ i, lineClass (Q i) (hQ i) = lineClass (L i) (hL i) ^ r i) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = 1 ∧
      (∀ i, zAct M (fun j => addLineClass (L j) (hL j) (hp j).pos
          (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) i =
        addLineClass (Q i) (hQ i) (hp i).pos
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) ∧
      ∀ s : ℕ,
        (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ)).det = 1 ∧
        zAct (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin s) (Fin s) ℤ))
          (Sum.elim (fun j => addLineClass (L j) (hL j) (hp j).pos
            (lineClass_pow_eq_one_of_orderOf_eq (hL j) (hord j))) fun _ => 0) =
        Sum.elim (fun i => addLineClass (Q i) (hQ i) (hp i).pos
          (by rw [hr_eq i, ← pow_mul, mul_comm, pow_mul,
            lineClass_pow_eq_one_of_orderOf_eq (hL i) (hord i), one_pow])) fun _ => 0) ∧
    Nonempty (puncturedLineProduct L hL ≅ puncturedLineProduct Q hQ) ∧
    ∀ s : ℕ, Nonempty (puncturedLineProduct L hL ⨯ torusPower (frameBase F).toScheme (Fin s) ≅
      puncturedLineProduct Q hQ ⨯ torusPower (frameBase F).toScheme (Fin s)) :=
  arbitraryLines_iso_of_prime_orders hn hL hQ hp hinj hord h₂ hr hr_eq

end ProjectiveComplement

end LaurentCancellation
