module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Simple poles of determinants with a common logarithmic differential

Expand one row at a time. Once a row has been replaced by the common vector,
all other multiples of that vector can be removed by determinant-preserving
row operations. This works over any commutative ring, even for singular matrices.
-/

public section

namespace LaurentCancellation

open Matrix

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The rank-one perturbation contributes exactly the single-row terms. -/
theorem det_common_row (A M : Matrix ι ι R) (e v : ι → R)
    (h : ∀ i j, M i j = A i j + e i * v j) :
    M.det = A.det + ∑ i, e i * (A.updateRow i v).det := by
  let B (s : Finset ι) : Matrix ι ι R := Matrix.of fun i j =>
    if i ∈ s then M i j else A i j
  have aux (s : Finset ι) :
      (B s).det = A.det + ∑ i ∈ s, e i * (A.updateRow i v).det := by
    induction s using Finset.induction_on with
    | empty =>
      have hb : B ∅ = A := by ext; simp [B]
      simp [hb]
    | @insert k s hk ih =>
      have hb : B (insert k s) = (B s).updateRow k (B s k + e k • v) := by
        ext i j
        by_cases hi : i = k
        · subst i
          simp [B, hk, h, smul_eq_mul]
        · simp [Matrix.updateRow_apply, B, hi]
      have hd : ((B s).updateRow k v).det = (A.updateRow k v).det := by
        apply Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun i => if i ∈ s then e i else 0) k (by simp [hk])
        intro i j
        by_cases hi : i = k
        · subst i
          simp [hk]
        · by_cases his : i ∈ s <;> simp [Matrix.updateRow_apply, hi, B, his, h]
      rw [hb, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
        Matrix.det_updateRow_smul, hd, ih, Finset.sum_insert hk, add_assoc, add_comm _ (e k * _)]
  have hall : B Finset.univ = M := by ext; simp [B]
  exact hall ▸ aux Finset.univ

section Regular

variable [CommRing K] (φ : R →+* K)

/-- Denominator clearing with a prescribed regular numerator. Only the equality
`φ t * w j = φ (v j)` is needed, so this also applies before choosing a fraction field. -/
theorem det_common_pole_eq (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (e v : ι → R) (w : ι → K)
    (hw : ∀ j, φ t * w j = φ (v j))
    (h : ∀ i j, M i j = φ (A i j) + φ (e i) * w j) :
    φ t * M.det = φ (t * A.det + ∑ i, e i * (A.updateRow i v).det) := by
  have hd := det_common_row (φ.mapMatrix A) M (fun i => φ (e i)) w h
  rw [hd, mul_add, Finset.mul_sum, map_add, map_mul, φ.map_det, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : φ.mapMatrix (A.updateRow i v) =
      (φ.mapMatrix A).updateRow i (φ t • w) := by
    ext k j
    by_cases hk : k = i
    · subst k
      change φ (A.updateRow i v i j) = _
      rw [Matrix.updateRow_self, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, hw]
    · change φ (A.updateRow i v k j) = _
      rw [Matrix.updateRow_ne hk, Matrix.updateRow_ne hk]
      rfl
  rw [map_mul, φ.map_det, hr, Matrix.det_updateRow_smul, mul_left_comm]

/-- If every coefficient vanishes, the determinant is regular without a denominator. -/
theorem det_regular_of_zero_coeff (A : Matrix ι ι R) (M : Matrix ι ι K)
    (e : ι → ℕ) (w : ι → K) (he : ∀ i, e i = 0)
    (h : ∀ i j, M i j = φ (A i j) + (e i : K) * w j) :
    M.det = φ A.det := by
  rw [φ.map_det]
  congr 1
  ext i j
  simpa [he] using h i j

end Regular

section Field

variable [Field K] (φ : R →+* K)

/-- A logarithmic row has the form of a regular row plus `eᵢ v/t`.
The formula includes the empty determinant and allows all multiplicities to vanish. -/
theorem det_simplePole_eq (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (ht : φ t ≠ 0) (e : ι → ℕ) (v : ι → R)
    (h : ∀ i j, M i j = φ (A i j) + (e i : K) * φ (v j) / φ t) :
    φ t * M.det = φ (t * A.det + ∑ i, (e i : R) * (A.updateRow i v).det) := by
  apply det_common_pole_eq φ A M t (fun i => (e i : R)) v (fun j => φ (v j) / φ t)
  · intro j
    exact mul_div_cancel₀ _ ht
  · intro i j
    rw [h, map_natCast, ← mul_div_assoc]

/-- When only row `k` may carry a pole, the numerator contains just one row-replacement determinant. -/
theorem det_simplePole_one_row (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (ht : φ t ≠ 0) (e : ι → ℕ) (v : ι → R)
    (k : ι) (he : ∀ i, i ≠ k → e i = 0)
    (h : ∀ i j, M i j = φ (A i j) + (e i : K) * φ (v j) / φ t) :
    φ t * M.det = φ (t * A.det + (e k : R) * (A.updateRow k v).det) := by
  rw [det_simplePole_eq φ A M t ht e v h, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  intro i _ hi
  simp [he i hi]

/-- In dimension zero the determinant is already regular. -/
theorem det_empty_regular [IsEmpty ι] (M : Matrix ι ι K) :
    M.det = φ 1 := by
  rw [Matrix.det_isEmpty, map_one]

end Field

section FractionField

variable [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ιₖ" => algebraMap R K

/-- A common logarithmic denominator contributes at most one pole to the top form. -/
theorem det_simplePole (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (ht : t ≠ 0) (e : ι → ℕ) (v : ι → R)
    (h : ∀ i j, M i j = ιₖ (A i j) + (e i : K) * ιₖ (v j) / ιₖ t) :
    ιₖ t * M.det ∈ Set.range ιₖ := by
  have ht' := (map_ne_zero_iff ιₖ (IsFractionRing.injective R K)).mpr ht
  exact ⟨_, (det_simplePole_eq ιₖ A M t ht' e v h).symm⟩

/-- The pole order of the tensor power is at most `j`, also for `j = 0`. -/
theorem det_simplePole_pow (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (ht : t ≠ 0) (e : ι → ℕ) (v : ι → R)
    (h : ∀ i j, M i j = ιₖ (A i j) + (e i : K) * ιₖ (v j) / ιₖ t) (j : ℕ) :
    ιₖ t ^ j * M.det ^ j ∈ Set.range ιₖ := by
  obtain ⟨x, hx⟩ := det_simplePole A M t ht e v h
  exact ⟨x ^ j, by rw [map_pow, hx, mul_pow]⟩

/-- For a regular coefficient of a pluriform, only the frame change is raised to `j`. -/
theorem det_simplePole_pow_coeff (A : Matrix ι ι R) (M : Matrix ι ι K)
    (t : R) (ht : t ≠ 0) (e : ι → ℕ) (v : ι → R)
    (h : ∀ i j, M i j = ιₖ (A i j) + (e i : K) * ιₖ (v j) / ιₖ t) (j : ℕ) (a : R) :
    ιₖ t ^ j * (ιₖ a * M.det ^ j) ∈ Set.range ιₖ := by
  obtain ⟨x, hx⟩ := det_simplePole_pow A M t ht e v h j
  exact ⟨a * x, by rw [map_mul, hx, mul_left_comm]⟩

/-- Entrywise version for a chart calculation performed entirely in the fraction field.
It suffices to check regularity of the entries after subtracting the logarithmic part. -/
theorem det_simplePole_of_regular_entries (M : Matrix ι ι K)
    (t : R) (ht : t ≠ 0) (e : ι → ℕ) (v : ι → K)
    (hv : ∀ j, v j ∈ Set.range ιₖ)
    (h : ∀ i j, M i j - (e i : K) * v j / ιₖ t ∈ Set.range ιₖ) :
    ιₖ t * M.det ∈ Set.range ιₖ := by
  choose u hu using hv
  choose a ha using h
  apply det_simplePole (Matrix.of a) M t ht e u
  intro i j
  rw [Matrix.of_apply, hu, ha, sub_add_cancel]

end FractionField

end LaurentCancellation
