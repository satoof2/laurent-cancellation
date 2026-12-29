module

public import LaurentCancellation.MatrixAction
public import LaurentCancellation.Torus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Monomial morphisms of split tori

An integer matrix `M` sends a column `z` of units to the column with entries `∏ j, z j ^ M i j`.
Rows index the output and columns the input. The same formula gives a morphism between finite
powers of the split torus over an arbitrary scheme.
-/

@[expose] public section

namespace LaurentCancellation

/-! ### Monomials in a commutative group -/

section Group

variable {I J K G H : Type*} [CommGroup G] [CommGroup H]

/-- The column of monomials with exponent matrix `M`. -/
def monomialVec [Fintype J] (M : Matrix I J ℤ) (z : J → G) : I → G :=
  fun i => (zAct M (fun j => Additive.ofMul (z j)) i).toMul

theorem monomialVec_apply [Fintype J] (M : Matrix I J ℤ) (z : J → G) (i : I) :
    monomialVec M z i = ∏ j, z j ^ M i j := by
  simp only [monomialVec, zAct_apply, toMul_sum, toMul_zsmul, toMul_ofMul]

@[simp] theorem monomialVec_one_matrix [Fintype J] [DecidableEq J] (z : J → G) :
    monomialVec (1 : Matrix J J ℤ) z = z := by
  funext i
  simp only [monomialVec, zAct_one, toMul_ofMul]

/-- The matrix applied first is the right factor. -/
theorem monomialVec_comp [Fintype I] [Fintype J] (N : Matrix K I ℤ) (M : Matrix I J ℤ)
    (z : J → G) : monomialVec N (monomialVec M z) = monomialVec (N * M) z := by
  funext i
  simp only [monomialVec, ofMul_toMul, zAct_mul]

theorem monomialVec_mul [Fintype J] (M : Matrix I J ℤ) (z w : J → G) :
    monomialVec M (z * w) = monomialVec M z * monomialVec M w := by
  funext i
  simp only [monomialVec_apply, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- The monomials with exponent matrix `M` as a group homomorphism. -/
def monomialHom [Fintype J] (M : Matrix I J ℤ) : (J → G) →* (I → G) :=
  MonoidHom.mk' (monomialVec M) (monomialVec_mul M)

@[simp] theorem monomialHom_apply [Fintype J] (M : Matrix I J ℤ) (z : J → G) :
    monomialHom M z = monomialVec M z := rfl

@[simp] theorem monomialVec_one [Fintype J] (M : Matrix I J ℤ) :
    monomialVec M (1 : J → G) = 1 := map_one (monomialHom M)

theorem monomialVec_inv [Fintype J] (M : Matrix I J ℤ) (z : J → G) :
    monomialVec M z⁻¹ = (monomialVec M z)⁻¹ := map_inv (monomialHom M) z

/-- Monomials commute with homomorphisms of the coefficient group. -/
theorem monomialVec_map [Fintype J] (φ : G →* H) (M : Matrix I J ℤ) (z : J → G) :
    monomialVec M (fun j => φ (z j)) = fun i => φ (monomialVec M z i) := by
  funext i
  simp only [monomialVec_apply, map_prod, map_zpow]

/-- On powers of one element the exponents transform by `M`. -/
theorem monomialVec_zpow [Fintype J] (M : Matrix I J ℤ) (g : G) (c : J → ℤ) :
    monomialVec M (fun j => g ^ c j) = fun i => g ^ zAct M c i := by
  funext i
  apply Additive.ofMul.injective
  simp only [monomialVec, zAct_apply, ofMul_toMul, ofMul_zpow, Finset.sum_smul, smul_smul,
    smul_eq_mul]

end Group

/-! ### Finite powers of the torus -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

variable (S : Scheme.{u}) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The power of the split torus over `S` indexed by `I`. -/
def torusPower (I : Type) [Fintype I] : Over S := ∏ᶜ fun _ : I => torus S

/-- The coordinate projections. -/
def torusPowerProj (i : I) : torusPower S I ⟶ torus S := Pi.π (fun _ : I => torus S) i

variable {S}

/-- Morphisms to a power of the torus are columns of global units. -/
def torusPowerEquiv (W : Over S) (I : Type) [Fintype I] :
    (W ⟶ torusPower S I) ≃ (I → Γ(W.left, ⊤)ˣ) where
  toFun f i := torusEquiv W (f ≫ torusPowerProj S i)
  invFun z := Pi.lift fun i => (torusEquiv W).symm (z i)
  left_inv f := by
    refine Pi.hom_ext _ _ fun i => ?_
    exact (Pi.lift_comp_π _ i).trans (Equiv.symm_apply_apply _ _)
  right_inv z := by
    funext i
    exact (congrArg (torusEquiv W) (Pi.lift_comp_π _ i)).trans (Equiv.apply_symm_apply _ _)

theorem torusPowerEquiv_apply (W : Over S) (f : W ⟶ torusPower S I) (i : I) :
    torusPowerEquiv W I f i = torusEquiv W (f ≫ torusPowerProj S i) := rfl

theorem torusPowerEquiv_comp {V W : Over S} (g : V ⟶ W) (f : W ⟶ torusPower S I) :
    torusPowerEquiv V I (g ≫ f) = fun i => unitsMap g.left (torusPowerEquiv W I f i) := by
  funext i
  rw [torusPowerEquiv_apply, Category.assoc, torusEquiv_comp, torusPowerEquiv_apply]

theorem comp_torusPowerEquiv_symm {V W : Over S} (g : V ⟶ W) (z : I → Γ(W.left, ⊤)ˣ) :
    g ≫ (torusPowerEquiv W I).symm z =
      (torusPowerEquiv V I).symm fun i => unitsMap g.left (z i) := by
  apply (torusPowerEquiv V I).injective
  rw [torusPowerEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (S)

/-- The morphism of tori with exponent matrix `M`. -/
def torusMatrix (M : Matrix I J ℤ) : torusPower S J ⟶ torusPower S I :=
  (torusPowerEquiv _ I).symm (monomialVec M (torusPowerEquiv _ J (𝟙 (torusPower S J))))

variable {S}

/-- On units `torusMatrix S M` is given by the monomials with exponent matrix `M`. -/
theorem torusPowerEquiv_matrix {W : Over S} (f : W ⟶ torusPower S J) (M : Matrix I J ℤ) :
    torusPowerEquiv W I (f ≫ torusMatrix S M) = monomialVec M (torusPowerEquiv W J f) := by
  rw [torusMatrix, comp_torusPowerEquiv_symm, Equiv.apply_symm_apply, ← monomialVec_map,
    ← torusPowerEquiv_comp, Category.comp_id]

theorem torusPowerEquiv_symm_matrix {W : Over S} (z : J → Γ(W.left, ⊤)ˣ) (M : Matrix I J ℤ) :
    (torusPowerEquiv W J).symm z ≫ torusMatrix S M =
      (torusPowerEquiv W I).symm (monomialVec M z) := by
  rw [Equiv.eq_symm_apply, torusPowerEquiv_matrix, Equiv.apply_symm_apply]

variable (S)

@[simp] theorem torusMatrix_one [DecidableEq I] :
    torusMatrix S (1 : Matrix I I ℤ) = 𝟙 (torusPower S I) := by
  rw [torusMatrix, monomialVec_one_matrix, Equiv.symm_apply_apply]

/-- Composition of morphisms corresponds to the product with the first matrix on the right. -/
@[reassoc]
theorem torusMatrix_comp (M : Matrix I J ℤ) (N : Matrix K I ℤ) :
    torusMatrix S M ≫ torusMatrix S N = torusMatrix S (N * M) := by
  apply (torusPowerEquiv _ K).injective
  rw [torusPowerEquiv_matrix, torusMatrix, Equiv.apply_symm_apply, monomialVec_comp, torusMatrix,
    Equiv.apply_symm_apply]

/-- Two-sided inverse integer matrices give an isomorphism of tori. -/
@[simps]
def torusMatrixIso [DecidableEq I] [DecidableEq J] (M : Matrix I J ℤ) (N : Matrix J I ℤ)
    (hNM : N * M = 1) (hMN : M * N = 1) : torusPower S J ≅ torusPower S I where
  hom := torusMatrix S M
  inv := torusMatrix S N
  hom_inv_id := by rw [torusMatrix_comp, hNM, torusMatrix_one]
  inv_hom_id := by rw [torusMatrix_comp, hMN, torusMatrix_one]

/-- A square integer matrix with determinant `1` or `-1` gives an automorphism of the torus. -/
def torusMatrixIsoOfDet [DecidableEq I] (M : Matrix I I ℤ) (h : IsUnit M.det) :
    torusPower S I ≅ torusPower S I :=
  torusMatrixIso S M M⁻¹ (Matrix.nonsing_inv_mul M h) (Matrix.mul_nonsing_inv M h)

@[simp] theorem torusMatrixIsoOfDet_hom [DecidableEq I] (M : Matrix I I ℤ) (h : IsUnit M.det) :
    (torusMatrixIsoOfDet S M h).hom = torusMatrix S M := rfl

@[simp] theorem torusMatrixIsoOfDet_inv [DecidableEq I] (M : Matrix I I ℤ) (h : IsUnit M.det) :
    (torusMatrixIsoOfDet S M h).inv = torusMatrix S M⁻¹ := rfl

end

end LaurentCancellation
