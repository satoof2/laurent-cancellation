module

public import LaurentCancellation.CrtMatrix
public import LaurentCancellation.Degree35
public import LaurentCancellation.RankOne
import Mathlib.Data.Nat.Prime.Basic

/-!
# Isomorphisms between products of punctured line bundles

Let `F` be homogeneous of degree `ℓ`, and let `P(c)` be the fibre product over `D₊(F)` of the
complements of the zero sections of the `𝒪(c j)`. If an invertible integer matrix `M` satisfies
`M c ≡ d` modulo `ℓ`, then `w i = (F / x a ^ ℓ) ^ k i * ∏ j, z j ^ M i j` with
`k = (d - M c) / ℓ` defines an isomorphism `P(c) ≅ P(d)` over `D₊(F)`. For at least two exponents
`c j` whose residues modulo `ℓ` have pairwise coprime orders, and `d i ≡ r i * c i` with `r i` prime
to the order of `c i`, such a matrix exists. This is Proposition 4.2 for the line bundles `𝒪(c)`
with given integers `c`.

The orders are those of the residues in `ZMod ℓ`. The Picard group of `D₊(F)` is not computed here,
and line bundles given only up to isomorphism are not treated.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

/-! ### Exponents -/

section Exponents

variable {I J : Type} [Fintype J]

/-- The exponents `k = (d - M c) / l` of the local multipliers. -/
def twistExponent (l : ℤ) (M : Matrix I J ℤ) (c : J → ℤ) (d : I → ℤ) (i : I) : ℤ :=
  (d i - zAct M c i) / l

theorem twistExponent_spec {l : ℤ} {M : Matrix I J ℤ} {c : J → ℤ} {d : I → ℤ}
    (h : ∀ i, l ∣ d i - zAct M c i) (i : I) :
    d i = l * twistExponent l M c d i + zAct M c i := by
  rw [twistExponent, Int.mul_ediv_cancel' (h i), sub_add_cancel]

/-- The congruence `M c ≡ d` is the equality of the residues. -/
theorem dvd_sub_zAct_iff {ℓ : ℕ} {M : Matrix I J ℤ} {c : J → ℤ} {d : I → ℤ} (i : I) :
    (ℓ : ℤ) ∣ d i - zAct M c i ↔ zAct M (fun j => (c j : ZMod ℓ)) i = (d i : ZMod ℓ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, eq_comm, zAct_apply,
    zAct_apply, Int.cast_sum]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]

/-- The matrix `M` with an identity block acts on a column extended by zeros. -/
theorem zAct_fromBlocks_one {K G : Type*} [Fintype K] [DecidableEq K] [AddCommGroup G]
    (M : Matrix I J ℤ) (p : J → G) :
    zAct (Matrix.fromBlocks M 0 0 (1 : Matrix K K ℤ)) (Sum.elim p fun _ => 0) =
      Sum.elim (zAct M p) fun _ => 0 := by
  funext x
  cases x <;> simp [zAct_apply, Fintype.sum_sum_type]

end Exponents

/-! ### Stabilization -/

section Stable

universe u

variable {U : Scheme.{u}} {P Q : Over U} (e : P ≅ Q) (K : Type) [Fintype K]

/-- The product of an isomorphism with the identity of a power of the torus. The index type `K` may
be empty. -/
def stableIso : P ⨯ torusPower U K ≅ Q ⨯ torusPower U K := prod.mapIso e (Iso.refl _)

@[reassoc (attr := simp)]
theorem stableIso_hom_fst : (stableIso e K).hom ≫ prod.fst = prod.fst ≫ e.hom :=
  prod.map_fst _ _

@[reassoc (attr := simp)]
theorem stableIso_hom_snd : (stableIso e K).hom ≫ prod.snd = prod.snd :=
  (prod.map_snd _ _).trans (Category.comp_id _)

end Stable

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
  {I : Type} [Fintype I] [DecidableEq I]

/-! ### The isomorphism of a matrix -/

section Matrix

variable {M : Matrix I I ℤ} {c d k : I → ℤ}

/-- The isomorphism `P(c) ≅ P(d)` over `D₊(F)` given by an invertible matrix `M` and exponents `k`
with `d = ℓ * k + M c`. -/
def twistProductIso (hd : ∀ i, d i = ℓ * k i + zAct M c i) (hM : IsUnit M.det) :
    bundleProduct hF c ≅ bundleProduct hF d :=
  bundleIsoOfDet (bundleChart_isTransition hF c) (bundleChart_isTransition hF d)
    (isMultiplier_zpow _ _ (unitsMap_equationUnit hF) hd) hM

variable (hd : ∀ i, d i = ℓ * k i + zAct M c i) (hM : IsUnit M.det) {W : Scheme.{0}}

/-- In every frame the isomorphism is `w i = (F / x a ^ ℓ) ^ k i * ∏ j, z j ^ M i j`. -/
theorem twistProductIso_coord (a : Fin (κ + 1)) (p : W ⟶ (bundleProduct hF c).left)
    (t : W ⟶ (frameCover F).X a) (h : p ≫ (bundleProduct hF c).hom = t ≫ (frameCover F).f a)
    (h' : (p ≫ (twistProductIso hF hd hM).hom.left) ≫ (bundleProduct hF d).hom =
      t ≫ (frameCover F).f a) (i : I) :
    localCoord (bundleChart hF d a).hom (p ≫ (twistProductIso hF hd hM).hom.left) t h' i =
      unitsMap t (equationUnit hF a) ^ k i *
        ∏ j, localCoord (bundleChart hF c a).hom p t h j ^ M i j := by
  refine (congrFun (localCoord_bundleMap (bundleChart_isTransition hF c)
    (bundleChart_isTransition hF d) (isMultiplier_zpow _ _ (unitsMap_equationUnit hF) hd)
    a p t h h') i).trans ?_
  exact congrArg (· * _) (map_zpow (unitsMap t) (equationUnit hF a) (k i))

/-- The inverse divides by the multipliers and applies the monomials of the inverse matrix. -/
theorem twistProductIso_inv_coord (a : Fin (κ + 1)) (q : W ⟶ (bundleProduct hF d).left)
    (t : W ⟶ (frameCover F).X a) (h : q ≫ (bundleProduct hF d).hom = t ≫ (frameCover F).f a)
    (h' : (q ≫ (twistProductIso hF hd hM).inv.left) ≫ (bundleProduct hF c).hom =
      t ≫ (frameCover F).f a) (j : I) :
    localCoord (bundleChart hF c a).hom (q ≫ (twistProductIso hF hd hM).inv.left) t h' j =
      ∏ i, ((unitsMap t (equationUnit hF a) ^ k i)⁻¹ *
        localCoord (bundleChart hF d a).hom q t h i) ^ M⁻¹ j i := by
  have e : (q ≫ (twistProductIso hF hd hM).inv.left) ≫ (twistProductIso hF hd hM).hom.left = q := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have key : (fun i => (unitsMap t (equationUnit hF a) ^ k i)⁻¹ *
      localCoord (bundleChart hF d a).hom q t h i) =
      monomialVec M (localCoord (bundleChart hF c a).hom
        (q ≫ (twistProductIso hF hd hM).inv.left) t h') := by
    funext i
    rw [inv_mul_eq_iff_eq_mul, monomialVec_apply,
      ← twistProductIso_coord hF hd hM a _ t h' (by rw [e, h]) i]
    exact congrFun (localCoord_congr _ e.symm rfl _ _) i
  rw [← monomialVec_apply, key, monomialVec_comp, Matrix.nonsing_inv_mul M hM,
    monomialVec_one_matrix]

end Matrix

/-- If the residues of `c` and `d` modulo `ℓ` lie in one orbit of the invertible integer matrices,
then `P(c)` and `P(d)` are isomorphic over `D₊(F)`. -/
theorem nonempty_twistProductIso {M : Matrix I I ℤ} (hM : IsUnit M.det) {c d : I → ℤ}
    (h : ∀ i, zAct M (fun j => (c j : ZMod ℓ)) i = (d i : ZMod ℓ)) :
    Nonempty (bundleProduct hF c ≅ bundleProduct hF d) :=
  ⟨twistProductIso hF (twistExponent_spec fun i => (dvd_sub_zAct_iff i).mpr (h i)) hM⟩

/-- Exponents congruent modulo `ℓ` give isomorphic bundles, so only the residues matter. -/
theorem nonempty_twistProductIso_of_dvd {c d : I → ℤ} (h : ∀ i, (ℓ : ℤ) ∣ d i - c i) :
    Nonempty (bundleProduct hF c ≅ bundleProduct hF d) :=
  nonempty_twistProductIso hF (M := (1 : Matrix I I ℤ))
    (by rw [Matrix.det_one]; exact isUnit_one)
    fun i => (dvd_sub_zAct_iff i).mp (by rw [zAct_one]; exact h i)

end Projective

/-! ### Exponents with coprime orders -/

section Coprime

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One matrix of determinant one multiplies the residues of `c` by the `r i`. Integers `m i` with
`ℓ ∣ m i * c i` suffice; they need not be the exact orders of the residues. -/
theorem exists_matrix_residues [Nontrivial I] {ℓ : ℕ} {m : I → ℕ} {r c d : I → ℤ}
    (hm : Pairwise fun i j => (m i).Coprime (m j)) (hr : ∀ i, IsCoprime (r i) (m i))
    (hc : ∀ i, (ℓ : ℤ) ∣ m i * c i) (hd : ∀ i, (ℓ : ℤ) ∣ d i - r i * c i) :
    ∃ M : Matrix I I ℤ, M.det = 1 ∧
      ∀ i, zAct M (fun j => (c j : ZMod ℓ)) i = (d i : ZMod ℓ) := by
  obtain ⟨M, hdet, hM⟩ := crtMatrixCoeffs hm hr
  refine ⟨M, hdet, fun i => ?_⟩
  rw [zAct_eq_smul_of_dvd (p := fun j => (c j : ZMod ℓ)) hM (fun j => ?_) i]
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hd i)
    rw [Int.cast_sub, sub_eq_zero] at this
    rw [this, zsmul_eq_mul, Int.cast_mul]
  · rw [zsmul_eq_mul, ← Int.cast_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hc j)

/-- An integer between `2` and `p - 2` is prime to the prime `p`. -/
theorem isCoprime_of_mem_range {p : ℕ} (hp : p.Prime) {r : ℤ} (h₂ : 2 ≤ r) (h : r ≤ p - 2) :
    IsCoprime r p := by
  have h' : Nat.Coprime p r.natAbs := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact Int.isCoprime_iff_gcd_eq_one.mpr h'.symm

end Coprime

section Representatives

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-- Proposition 4.2 for the bundles `𝒪(c i)` and `𝒪(d i)` with `d i ≡ r i * c i` modulo `ℓ`. If
the residues of the `c i` have pairwise coprime orders and `r i` is prime to the order of `c i`,
one matrix of determinant one carries the residues of `c` to those of `d`, also after appending
zeros. The bundles are isomorphic over `D₊(F)`, also after a product with a power of the torus. -/
theorem twistProduct_iso_of_coprime_orders {n : ℕ} (hn : 2 ≤ n) {r c d : Fin n → ℤ}
    (hm : Pairwise fun i j =>
      (addOrderOf (c i : ZMod ℓ)).Coprime (addOrderOf (c j : ZMod ℓ)))
    (hr : ∀ i, IsCoprime (r i) (addOrderOf (c i : ZMod ℓ)))
    (hd : ∀ i, (ℓ : ℤ) ∣ d i - r i * c i) :
    (∀ s : ℕ, ∃ M : Matrix (Fin n ⊕ Fin s) (Fin n ⊕ Fin s) ℤ, M.det = 1 ∧
      zAct M (Sum.elim (fun j => (c j : ZMod ℓ)) fun _ => 0) =
        Sum.elim (fun i => (d i : ZMod ℓ)) fun _ => 0) ∧
    Nonempty (bundleProduct hF c ≅ bundleProduct hF d) ∧
    ∀ s : ℕ, Nonempty (bundleProduct hF c ⨯ torusPower (frameBase F).toScheme (Fin s) ≅
      bundleProduct hF d ⨯ torusPower (frameBase F).toScheme (Fin s)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨M, hdet, hM⟩ := exists_matrix_residues hm hr (fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _) hd
  obtain ⟨e⟩ := nonempty_twistProductIso hF (hdet ▸ isUnit_one) hM
  refine ⟨fun s => ⟨Matrix.fromBlocks M 0 0 1, ?_, ?_⟩, ⟨e⟩,
    fun s => ⟨stableIso e (Fin s)⟩⟩
  · rw [Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one, one_mul]
  · rw [zAct_fromBlocks_one, funext hM]

/-- The numerical data of the paper: the orders of the residues are distinct primes `m i` and
`2 ≤ r i ≤ m i - 2`. That `ℓ` is the product of the `m i` and `5 ≤ m i` is not needed. -/
theorem twistProduct_iso_of_prime_orders {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℕ}
    (hp : ∀ i, (m i).Prime) (hinj : Function.Injective m) {r c d : Fin n → ℤ}
    (hc : ∀ i, addOrderOf (c i : ZMod ℓ) = m i) (h₂ : ∀ i, 2 ≤ r i) (hr : ∀ i, r i ≤ m i - 2)
    (hd : ∀ i, (ℓ : ℤ) ∣ d i - r i * c i) :
    (∀ s : ℕ, ∃ M : Matrix (Fin n ⊕ Fin s) (Fin n ⊕ Fin s) ℤ, M.det = 1 ∧
      zAct M (Sum.elim (fun j => (c j : ZMod ℓ)) fun _ => 0) =
        Sum.elim (fun i => (d i : ZMod ℓ)) fun _ => 0) ∧
    Nonempty (bundleProduct hF c ≅ bundleProduct hF d) ∧
    ∀ s : ℕ, Nonempty (bundleProduct hF c ⨯ torusPower (frameBase F).toScheme (Fin s) ≅
      bundleProduct hF d ⨯ torusPower (frameBase F).toScheme (Fin s)) := by
  refine twistProduct_iso_of_coprime_orders hF hn (fun i j hij => ?_) (fun i => ?_) hd
  · beta_reduce
    rw [hc, hc]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  · rw [hc]
    exact isCoprime_of_mem_range (hp i) (h₂ i) (hr i)

end Representatives

/-! ### Degree 35 -/

section Degree35

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ 35)

theorem degree35_exponents (i : Fin 2) :
    Degree35.d i = ((35 : ℕ) : ℤ) * Degree35.k i + zAct Degree35.M Degree35.c i :=
  congrFun Degree35.degree_eq i

/-- The isomorphism of Example 4.3 between the products with exponents `(7, 5)` and `(14, 15)`. -/
def degree35Iso : bundleProduct hF Degree35.c ≅ bundleProduct hF Degree35.d :=
  twistProductIso hF degree35_exponents (Degree35.det_M ▸ isUnit_one)

variable {W : Scheme.{0}}

/-- The coordinates of a point of a product of two factors, as a pair. -/
def pairCoord (c : Fin 2 → ℤ) (a : Fin (κ + 1)) (p : W ⟶ (bundleProduct hF c).left)
    (t : W ⟶ (frameCover F).X a) (h : p ≫ (bundleProduct hF c).hom = t ≫ (frameCover F).f a) :
    Γ(W, ⊤)ˣ × Γ(W, ⊤)ˣ :=
  (localCoord (bundleChart hF c a).hom p t h 0, localCoord (bundleChart hF c a).hom p t h 1)

/-- In every frame the isomorphism is `(z₁ ^ 12 * z₂ ^ 7 / f ^ 3, z₁ ^ 5 * z₂ ^ 3 / f)` with
`f = F / x a ^ 35`. -/
theorem degree35Iso_coord (a : Fin (κ + 1)) (p : W ⟶ (bundleProduct hF Degree35.c).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (bundleProduct hF Degree35.c).hom = t ≫ (frameCover F).f a)
    (h' : (p ≫ (degree35Iso hF).hom.left) ≫ (bundleProduct hF Degree35.d).hom =
      t ≫ (frameCover F).f a) :
    pairCoord hF Degree35.d a (p ≫ (degree35Iso hF).hom.left) t h' =
      Degree35.forward (unitsMap t (equationUnit hF a)) (pairCoord hF Degree35.c a p t h) := by
  have H := twistProductIso_coord hF degree35_exponents (Degree35.det_M ▸ isUnit_one) a p t h h'
  apply Prod.ext
  · refine (H 0).trans ?_
    rw [Fin.prod_univ_two]
    change _ ^ (-3 : ℤ) * (_ ^ (12 : ℤ) * _ ^ (7 : ℤ)) = _ ^ 12 * _ ^ 7 / _ ^ 3
    rw [div_eq_mul_inv, mul_comm, zpow_neg]
    rfl
  · refine (H 1).trans ?_
    rw [Fin.prod_univ_two]
    change _ ^ (-1 : ℤ) * (_ ^ (5 : ℤ) * _ ^ (3 : ℤ)) = _ ^ 5 * _ ^ 3 / _
    rw [div_eq_mul_inv, mul_comm, zpow_neg_one]
    rfl

/-- In every frame the inverse is `(f ^ 2 * w₁ ^ 3 / w₂ ^ 7, w₂ ^ 12 / (f ^ 3 * w₁ ^ 5))`. -/
theorem degree35Iso_inv_coord (a : Fin (κ + 1)) (q : W ⟶ (bundleProduct hF Degree35.d).left)
    (t : W ⟶ (frameCover F).X a)
    (h : q ≫ (bundleProduct hF Degree35.d).hom = t ≫ (frameCover F).f a)
    (h' : (q ≫ (degree35Iso hF).inv.left) ≫ (bundleProduct hF Degree35.c).hom =
      t ≫ (frameCover F).f a) :
    pairCoord hF Degree35.c a (q ≫ (degree35Iso hF).inv.left) t h' =
      Degree35.inverse (unitsMap t (equationUnit hF a)) (pairCoord hF Degree35.d a q t h) := by
  have e : (q ≫ (degree35Iso hF).inv.left) ≫ (degree35Iso hF).hom.left = q := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have H := degree35Iso_coord hF a (q ≫ (degree35Iso hF).inv.left) t h' (by rw [e, h])
  simp only [e] at H
  rw [H, Degree35.inverse_forward]

end Degree35

end LaurentCancellation
