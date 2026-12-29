module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section

namespace LaurentCancellation

open scoped LaurentPolynomial

section Field

variable {K : Type*} [Field K]

/-- A Laurent unit over a field has exactly one nonzero coefficient. -/
theorem existsUnique_coeff_ne_zero (u : K[T;T⁻¹]ˣ) : ∃! i : ℤ, u.val.coeff i ≠ 0 := by
  have hA : u.val.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp u.ne_zero)
  have hB : u⁻¹.val.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp u⁻¹.ne_zero)
  have key : ∀ a ∈ u.val.coeff.support, ∀ b ∈ u⁻¹.val.coeff.support,
      UniqueAdd u.val.coeff.support u⁻¹.val.coeff.support a b → a + b = 0 := by
    intro a ha b hb h
    by_contra hab
    have hm := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h
    rw [u.mul_inv, ← LaurentPolynomial.single_zero_one_eq_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hab] at hm
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) hm.symm
  have hmax := key _ (Finset.max'_mem _ hA) _ (Finset.max'_mem _ hB) (by
    intro i j hi hj h
    have := Finset.le_max' _ i hi
    have := Finset.le_max' _ j hj
    omega)
  have hmin := key _ (Finset.min'_mem _ hA) _ (Finset.min'_mem _ hB) (by
    intro i j hi hj h
    have := Finset.min'_le _ i hi
    have := Finset.min'_le _ j hj
    omega)
  have hB' := Finset.min'_le _ _ (Finset.max'_mem _ hB)
  refine ⟨_, Finsupp.mem_support_iff.mp (Finset.max'_mem _ hA), fun i hi ↦ ?_⟩
  have h₁ := Finset.le_max' _ i (Finsupp.mem_support_iff.mpr hi)
  have h₂ := Finset.min'_le _ i (Finsupp.mem_support_iff.mpr hi)
  omega

/-- A Laurent unit over a field is a nonzero monomial. -/
theorem exists_eq_C_mul_T (u : K[T;T⁻¹]ˣ) :
    ∃ (a : K) (i : ℤ), a ≠ 0 ∧ u.val = LaurentPolynomial.C a * LaurentPolynomial.T i := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_coeff_ne_zero u
  refine ⟨u.val.coeff i, i, hi, ?_⟩
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  ext j
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hj : j = i
  · rw [hj, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hj]
    exact not_not.mp (mt (huniq j) hj)

end Field

variable {R S : Type*} [CommRing R] [CommRing S]

/-- At each prime exactly one coefficient of a Laurent unit is nonzero in the residue field. -/
theorem existsUnique_coeff_notMem (u : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) :
    ∃! i : ℤ, u.val.coeff i ∉ p.asIdeal := by
  have h := existsUnique_coeff_ne_zero (Units.map
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R p.asIdeal.ResidueField)).toMonoidHom u)
  simpa [Ideal.algebraMap_residueField_eq_zero] using h

/-- The signed exponent of a Laurent unit at a prime. -/
noncomputable def degreeAt (u : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) : ℤ :=
  (existsUnique_coeff_notMem u p).choose

theorem coeff_degreeAt_notMem (u : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) :
    u.val.coeff (degreeAt u p) ∉ p.asIdeal :=
  (existsUnique_coeff_notMem u p).choose_spec.1

theorem degreeAt_eq_iff {u : R[T;T⁻¹]ˣ} {p : PrimeSpectrum R} {i : ℤ} :
    degreeAt u p = i ↔ u.val.coeff i ∉ p.asIdeal :=
  ⟨fun h ↦ h ▸ coeff_degreeAt_notMem u p,
    fun h ↦ (existsUnique_coeff_notMem u p).unique (coeff_degreeAt_notMem u p) h⟩

theorem coeff_mem_of_ne_degreeAt {u : R[T;T⁻¹]ˣ} {p : PrimeSpectrum R} {i : ℤ}
    (h : i ≠ degreeAt u p) : u.val.coeff i ∈ p.asIdeal :=
  not_not.mp (mt degreeAt_eq_iff.mpr h.symm)

/-- The locus of degree `i` is the basic open set of the coefficient of index `i`. -/
theorem degreeAt_preimage_singleton (u : R[T;T⁻¹]ˣ) (i : ℤ) :
    degreeAt u ⁻¹' {i} = PrimeSpectrum.basicOpen (u.val.coeff i) := by
  ext p
  exact degreeAt_eq_iff

theorem isLocallyConstant_degreeAt (u : R[T;T⁻¹]ˣ) : IsLocallyConstant (degreeAt u) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦ by
    rw [degreeAt_preimage_singleton]
    exact (PrimeSpectrum.basicOpen _).isOpen

/-- The degree as a locally constant function on the spectrum. -/
noncomputable def degree (u : R[T;T⁻¹]ˣ) : LocallyConstant (PrimeSpectrum R) ℤ :=
  ⟨degreeAt u, isLocallyConstant_degreeAt u⟩

@[simp] theorem degree_apply (u : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) :
    degree u p = degreeAt u p := rfl

theorem isClopen_basicOpen_coeff (u : R[T;T⁻¹]ˣ) (i : ℤ) :
    IsClopen (PrimeSpectrum.basicOpen (u.val.coeff i) : Set (PrimeSpectrum R)) := by
  rw [← degreeAt_preimage_singleton]
  exact (isLocallyConstant_degreeAt u).isClopen_fiber i

/-- The degree is compatible with every homomorphism of coefficient rings. -/
theorem degreeAt_map (h : R →+* S) (u : R[T;T⁻¹]ˣ) (q : PrimeSpectrum S) :
    degreeAt (Units.map (AddMonoidAlgebra.mapRingHom ℤ h).toMonoidHom u) q =
      degreeAt u (PrimeSpectrum.comap h q) := by
  rw [degreeAt_eq_iff]
  simpa using coeff_degreeAt_notMem u (PrimeSpectrum.comap h q)

theorem degreeAt_eq_of_eq_C_mul_T {u : R[T;T⁻¹]ˣ} {p : PrimeSpectrum R} {a : R} {i : ℤ}
    (hu : u.val = LaurentPolynomial.C a * LaurentPolynomial.T i) (ha : a ∉ p.asIdeal) :
    degreeAt u p = i := by
  rwa [degreeAt_eq_iff, hu, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

theorem degreeAt_mul (u v : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) :
    degreeAt (u * v) p = degreeAt u p + degreeAt v p := by
  let ρ := algebraMap R p.asIdeal.ResidueField
  let q : PrimeSpectrum p.asIdeal.ResidueField := ⊥
  have hq : PrimeSpectrum.comap ρ q = p := by
    ext x
    exact Ideal.algebraMap_residueField_eq_zero
  rw [← hq, ← degreeAt_map, ← degreeAt_map, ← degreeAt_map, map_mul]
  obtain ⟨a, i, ha, hu⟩ := exists_eq_C_mul_T
    (Units.map (AddMonoidAlgebra.mapRingHom ℤ ρ).toMonoidHom u)
  obtain ⟨b, j, hb, hv⟩ := exists_eq_C_mul_T
    (Units.map (AddMonoidAlgebra.mapRingHom ℤ ρ).toMonoidHom v)
  rw [degreeAt_eq_of_eq_C_mul_T hu (p := q) ha, degreeAt_eq_of_eq_C_mul_T hv (p := q) hb]
  refine degreeAt_eq_of_eq_C_mul_T (a := a * b) ?_ (p := q) (mul_ne_zero ha hb)
  rw [Units.val_mul, hu, hv, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]

/-- The degree at a prime as an additive homomorphism. -/
noncomputable def degreeHom (p : PrimeSpectrum R) : Additive R[T;T⁻¹]ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun u ↦ degreeAt u.toMul p) fun u v ↦ degreeAt_mul u.toMul v.toMul p

@[simp] theorem degreeHom_ofMul (p : PrimeSpectrum R) (u : R[T;T⁻¹]ˣ) :
    degreeHom p (Additive.ofMul u) = degreeAt u p := rfl

@[simp] theorem degreeAt_one (p : PrimeSpectrum R) : degreeAt (1 : R[T;T⁻¹]ˣ) p = 0 :=
  map_zero (degreeHom p)

@[simp] theorem degreeAt_inv (u : R[T;T⁻¹]ˣ) (p : PrimeSpectrum R) :
    degreeAt u⁻¹ p = -degreeAt u p :=
  map_neg (degreeHom p) (Additive.ofMul u)

theorem degreeAt_zpow (u : R[T;T⁻¹]ˣ) (n : ℤ) (p : PrimeSpectrum R) :
    degreeAt (u ^ n) p = n * degreeAt u p :=
  (map_zsmul (degreeHom p) n (Additive.ofMul u)).trans (zsmul_eq_mul _ _)

theorem degree_mul (u v : R[T;T⁻¹]ˣ) : degree (u * v) = degree u + degree v :=
  LocallyConstant.ext (degreeAt_mul u v)

end LaurentCancellation
