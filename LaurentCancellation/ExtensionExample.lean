module

public import LaurentCancellation.CoefficientsExample
public import LaurentCancellation.Degree
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Extending isomorphisms of coefficient rings to Laurent polynomials over the field

Let `D` be a domain of characteristic zero, algebraic over `ℤ`, with fraction field `K`. The ring
`K[T;T⁻¹]` is the localization of every ring `coeffSubring U e` at the nonzero integers. So a ring
isomorphism between two such rings extends to an automorphism of `K[T;T⁻¹]`.

An isomorphism of Laurent polynomial rings over fields maps constants to constants: if `a` and
`a + 1` are nonzero, the images of both are units, hence monomials, which forces degree zero. It is
therefore given by an isomorphism `σ` of the fields and `T ↦ c T ^ ε` with `c ≠ 0` and `ε = ±1`.
Comparing coefficients gives `c ^ i * σ (U ^ (e * i)) = V ^ (f * (ε * i))` for every integer `i`.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open scoped LaurentPolynomial nonZeroDivisors
open LaurentPolynomial (C T)

/-! ### Isomorphisms of Laurent polynomial rings over fields -/

section Field

variable {K L : Type*} [Field K] [Field L]

/-- If `f` and `f + 1` are Laurent units over a field, then `f` is constant. -/
theorem exists_eq_C_of_isUnit_add_one {f : K[T;T⁻¹]} (hf : IsUnit f) (hf' : IsUnit (f + 1)) :
    ∃ b : K, f = C b := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, hv⟩ := hf'
  obtain ⟨b, i, hb, hu⟩ := exists_eq_C_mul_T u
  obtain rfl | hi := eq_or_ne i 0
  · exact ⟨b, by rw [hu, LaurentPolynomial.T_zero, mul_one]⟩
  have hc (j : ℤ) : v.val.coeff j = Finsupp.single i b j + Finsupp.single 0 1 j := by
    rw [hv, hu, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_zero_one_eq_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
  refine absurd ((existsUnique_coeff_ne_zero v).unique (y₁ := i) (y₂ := 0) ?_ ?_) hi
  · rw [hc, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi, add_zero]
    exact hb
  · rw [hc, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi.symm, zero_add]
    exact one_ne_zero

/-- A ring homomorphism of Laurent polynomial rings over fields maps constants to constants. -/
theorem exists_map_C_eq_C (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) (a : K) : ∃ b : L, Φ (C a) = C b := by
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, by simp only [map_zero]⟩
  obtain h | h := eq_or_ne (a + 1) 0
  · exact ⟨-1, by rw [eq_neg_of_add_eq_zero_left h, map_neg, map_neg, map_neg, map_one, map_one,
      map_one]⟩
  · refine exists_eq_C_of_isUnit_add_one ((ha.isUnit.map C).map Φ) ?_
    have := (h.isUnit.map C).map Φ
    rwa [map_add, map_add, map_one, map_one] at this

/-- The homomorphism of fields induced on constants. -/
def laurentConstHom (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) : K →+* L where
  toFun a := (exists_map_C_eq_C Φ a).choose
  map_one' := C.injective <| by
    rw [← (exists_map_C_eq_C Φ 1).choose_spec, map_one, map_one, map_one]
  map_zero' := C.injective <| by
    rw [← (exists_map_C_eq_C Φ 0).choose_spec, map_zero, map_zero, map_zero]
  map_mul' a b := C.injective <| by
    rw [← (exists_map_C_eq_C Φ (a * b)).choose_spec, map_mul, map_mul, map_mul,
      ← (exists_map_C_eq_C Φ a).choose_spec, ← (exists_map_C_eq_C Φ b).choose_spec]
  map_add' a b := C.injective <| by
    rw [← (exists_map_C_eq_C Φ (a + b)).choose_spec, map_add, map_add, map_add,
      ← (exists_map_C_eq_C Φ a).choose_spec, ← (exists_map_C_eq_C Φ b).choose_spec]

theorem map_C_eq_constHom (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) (a : K) : Φ (C a) = C (laurentConstHom Φ a) :=
  (exists_map_C_eq_C Φ a).choose_spec

/-- The isomorphism of fields induced on constants. -/
def constEquiv (Φ : K[T;T⁻¹] ≃+* L[T;T⁻¹]) : K ≃+* L :=
  RingEquiv.ofRingHom (laurentConstHom (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]))
    (laurentConstHom (Φ.symm : L[T;T⁻¹] →+* K[T;T⁻¹]))
    (RingHom.ext fun a => C.injective <| by
      rw [RingHom.comp_apply, ← map_C_eq_constHom, ← map_C_eq_constHom]
      exact Φ.apply_symm_apply _)
    (RingHom.ext fun a => C.injective <| by
      rw [RingHom.comp_apply, ← map_C_eq_constHom, ← map_C_eq_constHom]
      exact Φ.symm_apply_apply _)

theorem map_C_eq_constEquiv (Φ : K[T;T⁻¹] ≃+* L[T;T⁻¹]) (a : K) : Φ (C a) = C (constEquiv Φ a) :=
  map_C_eq_constHom (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) a

/-- A homomorphism with `T ↦ c T ^ n` maps `T ^ i` to `c ^ i T ^ (n * i)`. -/
theorem map_T_of_map_T_one (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) {c : L} (hc : c ≠ 0) {n : ℤ}
    (h : Φ (T 1) = C c * T n) (i : ℤ) : Φ (T i) = C (c ^ i) * T (n * i) := by
  let p : Multiplicative ℤ →* L[T;T⁻¹] :=
    { toFun i := Φ (T i.toAdd)
      map_one' := by rw [toAdd_one, LaurentPolynomial.T_zero, map_one]
      map_mul' i j := by rw [toAdd_mul, LaurentPolynomial.T_add, map_mul] }
  let q : Multiplicative ℤ →* L[T;T⁻¹] :=
    { toFun i := C (c ^ i.toAdd) * T (n * i.toAdd)
      map_one' := by
        rw [toAdd_one, zpow_zero, mul_zero, LaurentPolynomial.T_zero, map_one, one_mul]
      map_mul' i j := by
        rw [toAdd_mul, zpow_add₀ hc, mul_add, LaurentPolynomial.T_add, map_mul, mul_mul_mul_comm] }
  have hpq : p = q := MonoidHom.ext_mint <| by
    change Φ (T 1) = C (c ^ (1 : ℤ)) * T (n * 1)
    rw [h, zpow_one, mul_one]
  exact DFunLike.congr_fun hpq (Multiplicative.ofAdd i)

/-- An isomorphism of Laurent polynomial rings over fields is given by an isomorphism of the
fields and `T ↦ c T ^ ε` with `c ≠ 0` and `ε = ±1`. -/
theorem exists_monomial_formula (Φ : K[T;T⁻¹] ≃+* L[T;T⁻¹]) :
    ∃ (c : L) (ε : ℤ), c ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ (i : ℤ) (a : K), Φ (C a * T i) = C (c ^ i * constEquiv Φ a) * T (ε * i) := by
  obtain ⟨u, hu⟩ := (LaurentPolynomial.isUnit_T (R := K) 1).map Φ
  obtain ⟨v, hv⟩ := (LaurentPolynomial.isUnit_T (R := L) 1).map Φ.symm
  obtain ⟨c, ε, hc, h⟩ := exists_eq_C_mul_T u
  obtain ⟨c', j, -, h'⟩ := exists_eq_C_mul_T v
  have key (i : ℤ) (a : K) : Φ (C a * T i) = C (c ^ i * constEquiv Φ a) * T (ε * i) := by
    rw [map_mul, map_C_eq_constEquiv, map_mul, mul_comm (C (c ^ i)), mul_assoc]
    exact congrArg _ (map_T_of_map_T_one (Φ : K[T;T⁻¹] →+* L[T;T⁻¹]) hc (hu.symm.trans h) i)
  refine ⟨c, ε, hc, Int.eq_one_or_neg_one_of_mul_eq_one (v := j) ?_, key⟩
  have e : (T 1 : L[T;T⁻¹]) = C (c ^ j * constEquiv Φ c') * T (ε * j) := by
    rw [← key, ← h', hv, RingEquiv.apply_symm_apply]
  by_contra hne
  have := congrArg (fun f : L[T;T⁻¹] => f.coeff 1) e
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← one_mul (T 1), ← map_one C,
    ← LaurentPolynomial.single_eq_C_mul_T] at this
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at this
  exact one_ne_zero this

end Field

/-! ### Denominators -/

section Localization

variable {D K : Type*} [CommRing D] [IsDomain D] [CharZero D] [Algebra.IsAlgebraic ℤ D]
  [Field K] [Algebra D K] [IsFractionRing D K]

omit [CharZero D] in
/-- Every element of `K` has a nonzero integer multiple in a given nonzero fractional ideal. -/
theorem exists_intCast_mul_mem {V : FractionalIdeal D⁰ K} (hV : V ≠ 0) (a : K) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : K) * a ∈ V := by
  obtain ⟨d, hd, hd0⟩ : ∃ d ∈ V, d ≠ 0 := by
    by_contra! h
    exact hV (FractionalIdeal.eq_zero_iff.mpr h)
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := D) (a / d)
  obtain ⟨z, n, hn, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) y).exists_smul_eq_mul x hy
  have hy' : algebraMap D K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  refine ⟨n, hn, ?_⟩
  have h' : (n : K) * algebraMap D K x = algebraMap D K y * algebraMap D K z := by
    rw [← map_mul, ← h, zsmul_eq_mul, map_mul, map_intCast]
  have e : (n : K) * a = z • d := by
    rw [Algebra.smul_def, ← div_mul_cancel₀ a hd0, ← hxy, ← mul_assoc, ← mul_div_assoc, h',
      mul_div_cancel_left₀ _ hy']
  rw [e]
  exact Submodule.smul_mem (V : Submodule D K) z hd

omit [CharZero D] in
/-- Every Laurent polynomial over `K` has a nonzero integer multiple in the coefficient ring. -/
theorem exists_intCast_mul_mem_coeffSubring (U : (FractionalIdeal D⁰ K)ˣ) (e : ℤ)
    (f : K[T;T⁻¹]) : ∃ n : ℤ, n ≠ 0 ∧ (n : K[T;T⁻¹]) * f ∈ coeffSubring U e := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm, hp⟩ := hp
    obtain ⟨n, hn, hq⟩ := hq
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    have := add_mem (mul_mem (intCast_mem (coeffSubring U e) n) hp)
      (mul_mem (intCast_mem (coeffSubring U e) m) hq)
    convert this using 1
    push_cast
    ring
  | C_mul_T i a =>
    obtain ⟨n, hn, h⟩ := exists_intCast_mul_mem (U ^ (e * i)).ne_zero a
    refine ⟨n, hn, ?_⟩
    rw [← map_intCast (C : K →+* K[T;T⁻¹]) n, ← mul_assoc, ← map_mul]
    exact C_mul_T_mem_coeffSubring.mpr h

/-- `K[T;T⁻¹]` is the localization of the coefficient ring at the nonzero integers. -/
instance coeffSubring_isLocalization (U : (FractionalIdeal D⁰ K)ˣ) (e : ℤ) :
    IsLocalization (Algebra.algebraMapSubmonoid (coeffSubring U e) ℤ⁰) K[T;T⁻¹] := by
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective D K)
  refine (isLocalization_iff _ _).mpr ⟨?_, fun f => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, hn, rfl⟩
    have h0 : (n : K) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
    have h := h0.isUnit.map (C : K →+* K[T;T⁻¹])
    simpa using h
  · obtain ⟨n, hn, h⟩ := exists_intCast_mul_mem_coeffSubring U e f
    refine ⟨(⟨_, h⟩, ⟨algebraMap ℤ _ n, n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩), ?_⟩
    change f * ((algebraMap ℤ (coeffSubring U e) n : coeffSubring U e) : K[T;T⁻¹]) = n * f
    rw [mul_comm]
    simp
  · rw [Subtype.ext h]

/-! ### Extension of isomorphisms -/

variable {U V : (FractionalIdeal D⁰ K)ˣ} {e f : ℤ}

/-- The extension to `K[T;T⁻¹]` of an isomorphism of coefficient rings. -/
def coeffExtend (φ : coeffSubring U e ≃+* coeffSubring V f) : K[T;T⁻¹] ≃+* K[T;T⁻¹] :=
  IsLocalization.ringEquivOfRingEquiv (M := Algebra.algebraMapSubmonoid (coeffSubring U e) ℤ⁰)
    (T := Algebra.algebraMapSubmonoid (coeffSubring V f) ℤ⁰) _ _ φ <| by
      refine (Submonoid.map_map _ _ _).trans (congrArg (Submonoid.map · ℤ⁰) ?_)
      exact MonoidHom.ext fun n => by simp

/-- The extension agrees with the given isomorphism on the coefficient ring. -/
@[simp] theorem coeffExtend_coe (φ : coeffSubring U e ≃+* coeffSubring V f)
    (x : coeffSubring U e) : coeffExtend φ x = φ x :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

@[simp] theorem coeffExtend_symm_coe (φ : coeffSubring U e ≃+* coeffSubring V f)
    (y : coeffSubring V f) : (coeffExtend φ).symm y = φ.symm y := by
  rw [RingEquiv.symm_apply_eq, coeffExtend_coe, RingEquiv.apply_symm_apply]

/-- The extension maps exactly the source ring to the target ring. -/
theorem coeffExtend_mem_iff (φ : coeffSubring U e ≃+* coeffSubring V f) {x : K[T;T⁻¹]} :
    coeffExtend φ x ∈ coeffSubring V f ↔ x ∈ coeffSubring U e := by
  constructor
  · intro h
    have := coeffExtend_symm_coe φ ⟨_, h⟩
    rw [RingEquiv.symm_apply_apply] at this
    exact this ▸ (φ.symm _).2
  · intro h
    exact coeffExtend_coe φ ⟨x, h⟩ ▸ (φ _).2

/-- An isomorphism of coefficient rings is given by an automorphism `σ` of `K` and `T ↦ c T ^ ε`
with `c ≠ 0` and `ε = ±1`, and it matches the coefficients of degree `i` with those of degree
`ε * i`. -/
theorem exists_coeffSubring_formula (φ : coeffSubring U e ≃+* coeffSubring V f) :
    ∃ (σ : K ≃+* K) (c : K) (ε : ℤ), c ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ (i : ℤ) (a : K), coeffExtend φ (C a * T i) = C (c ^ i * σ a) * T (ε * i)) ∧
      ∀ (i : ℤ) (a : K),
        c ^ i * σ a ∈ ((V ^ (f * (ε * i)) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) ↔
          a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  obtain ⟨c, ε, hc, hε, h⟩ := exists_monomial_formula (coeffExtend φ)
  refine ⟨constEquiv (coeffExtend φ), c, ε, hc, hε, h, fun i a => ?_⟩
  rw [← C_mul_T_mem_coeffSubring, ← h, coeffExtend_mem_iff, C_mul_T_mem_coeffSubring]

/-- The equalities `c ^ i * σ (U ^ (e * i)) = V ^ (f * (ε * i))` of subsets of `K`. -/
theorem exists_coeffSubring_image_eq (φ : coeffSubring U e ≃+* coeffSubring V f) :
    ∃ (σ : K ≃+* K) (c : K) (ε : ℤ), c ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ (i : ℤ) (a : K), coeffExtend φ (C a * T i) = C (c ^ i * σ a) * T (ε * i)) ∧
      ∀ i : ℤ, (fun a => c ^ i * σ a) ''
          {a | a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K)} =
        {b | b ∈ ((V ^ (f * (ε * i)) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K)} := by
  obtain ⟨σ, c, ε, hc, hε, h, H⟩ := exists_coeffSubring_formula φ
  refine ⟨σ, c, ε, hc, hε, h, fun i => Set.Subset.antisymm ?_ fun b hb => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (H i a).mpr ha
  · have e' : c ^ i * σ (σ.symm ((c ^ i)⁻¹ * b)) = b := by
      rw [RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ (zpow_ne_zero i hc)]
    exact ⟨_, (H i _).mp (e'.symm ▸ hb), e'⟩

end Localization

end LaurentCancellation
