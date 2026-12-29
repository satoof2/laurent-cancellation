module

public import LaurentCancellation.BundleProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cylinders over punctured line bundles

Let `F` be homogeneous of degree `ℓ` and let `r` be an integer prime to `ℓ`. The complements of the
zero sections of `𝒪(m)` and `𝒪(r * m)` over the open subset `D₊(F)` of projective space become
isomorphic over `D₊(F)` after taking the product with the torus. The exponent matrix has first
column `(r, ℓ)`, and `F` trivializes `𝒪(ℓ)`. For `r = 2` and `ℓ = 5` the rows `(2, 1)` and `(5, 2)`
give an explicit isomorphism.

Whether the complements themselves are isomorphic is not considered here.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

/-! ### Exponent matrices -/

/-- A column of two coprime integers is the first column of a matrix with determinant `1`. -/
theorem exists_matrix_of_isCoprime {r l : ℤ} (h : IsCoprime r l) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M 0 0 = r ∧ M 1 0 = l ∧ M.det = 1 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨!![r, -v; l, u], rfl, rfl, ?_⟩
  rw [Matrix.det_fin_two_of, ← huv]
  ring

/-- The exponents `(r * m, 0)` are the image of `(m, 0)` up to the multiple `(0, -m)` of `l`. -/
theorem cylinder_exponents {M : Matrix (Fin 2) (Fin 2) ℤ} {r l : ℤ} (h₀ : M 0 0 = r)
    (h₁ : M 1 0 = l) (m : ℤ) (i : Fin 2) :
    (![r * m, 0] : Fin 2 → ℤ) i =
      l * (![0, -m] : Fin 2 → ℤ) i + zAct M (![m, 0] : Fin 2 → ℤ) i := by
  rw [zAct_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [h₀]
  · simp [h₁]

/-- The exponent matrix for `r = 2` and `ℓ = 5`. -/
def matrixTwoFive : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 5, 2]

theorem matrixTwoFive_det : matrixTwoFive.det = -1 := by
  rw [matrixTwoFive, Matrix.det_fin_two_of]
  norm_num

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

/-! ### The trivialization of `𝒪(ℓ)` -/

/-- The units `F / x a ^ ℓ` form a trivialization of the `ℓ`-th power of the cocycle
`x b / x a`. -/
theorem unitsMap_equationUnit (a b : Fin (κ + 1)) :
    unitsMap (pullback.fst ((frameCover F).f a) ((frameCover F).f b)) (equationUnit hF a) =
      frameOverlapUnit hF a b ^ (ℓ : ℤ) *
        unitsMap (pullback.snd ((frameCover F).f a) ((frameCover F).f b)) (equationUnit hF b) := by
  have h : Overlap (pullback.fst ((frameCover F).f a) ((frameCover F).f b))
      (pullback.snd ((frameCover F).f a) ((frameCover F).f b)) := pullback.condition
  have e : h.unit hF = frameOverlapUnit hF a b := by
    refine (unitsMap_frameOverlapUnit hF h).symm.trans
      ((unitsMap_congr ?_ _).trans (unitsMap_id _ _))
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
  rw [← e, zpow_natCast]
  ext1
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  exact equationUnit_change hF h

/-! ### The isomorphism of cylinders -/

section Cylinder

variable {M : Matrix (Fin 2) (Fin 2) ℤ} {r : ℤ} (h₀ : M 0 0 = r) (h₁ : M 1 0 = ℓ) (m : ℤ)

include h₀ h₁ in
/-- The local multipliers `(1, (F / x a ^ ℓ) ^ (-m))`. -/
theorem cylinder_isMultiplier :
    IsMultiplier (𝒰 := frameCover F) M
      (fun a b j => frameOverlapUnit hF a b ^ (![m, 0] : Fin 2 → ℤ) j)
      (fun a b i => frameOverlapUnit hF a b ^ (![r * m, 0] : Fin 2 → ℤ) i)
      (fun a i => equationUnit hF a ^ (![0, -m] : Fin 2 → ℤ) i) :=
  isMultiplier_zpow _ _ (unitsMap_equationUnit hF) (cylinder_exponents h₀ h₁ m)

variable (hM : IsUnit M.det)

/-- The isomorphism of the fibre products with exponents `(m, 0)` and `(r * m, 0)`. -/
def cylinderProductIso : bundleProduct hF ![m, 0] ≅ bundleProduct hF ![r * m, 0] :=
  bundleIsoOfDet (bundleChart_isTransition hF _) (bundleChart_isTransition hF _)
    (cylinder_isMultiplier hF h₀ h₁ m) hM

/-- The isomorphism over `D₊(F)` between the products of the torus with the complements of the zero
sections of `𝒪(m)` and `𝒪(r * m)`, for an invertible matrix with first column `(r, ℓ)`. -/
def twistCylinderIso : puncturedTwist hF m ⨯ torus (frameBase F).toScheme ≅
    puncturedTwist hF (r * m) ⨯ torus (frameBase F).toScheme :=
  (bundleCylinderIso hF m).symm ≪≫ cylinderProductIso hF h₀ h₁ m hM ≪≫
    bundleCylinderIso hF (r * m)

/-! ### The formula in the standard frames -/

variable {W : Scheme.{0}}

/-- The coordinate in the frame `x a ^ m` of the first component of a point of the cylinder. -/
def cylinderCoord (a : Fin (κ + 1))
    (p : W ⟶ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a) :
    Γ(W, ⊤)ˣ :=
  puncturedTwistCoord hF m a
    (p ≫ (prod.fst : puncturedTwist hF m ⨯ torus (frameBase F).toScheme ⟶ _).left) t
    (by rw [Category.assoc, Over.w, h])

/-- The torus coordinate of a point of the cylinder. -/
def cylinderParam (p : W ⟶ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).left) :
    Γ(W, ⊤)ˣ :=
  unitsMap (p ≫ (prod.snd : puncturedTwist hF m ⨯ torus (frameBase F).toScheme ⟶ _).left)
    (torusCoord (frameBase F).toScheme)

/-- The coordinates of a point of the fibre product are those of its image in the cylinder. -/
theorem localCoord_cylinder (a : Fin (κ + 1)) (p : W ⟶ (bundleProduct hF ![m, 0]).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (bundleProduct hF ![m, 0]).hom = t ≫ (frameCover F).f a)
    (h' : (p ≫ (bundleCylinderIso hF m).hom.left) ≫
      (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a) :
    localCoord (bundleChart hF ![m, 0] a).hom p t h =
      ![cylinderCoord hF m a (p ≫ (bundleCylinderIso hF m).hom.left) t h',
        cylinderParam hF m (p ≫ (bundleCylinderIso hF m).hom.left)] := by
  have hj (j : Fin 2) : (p ≫ (bundleProj hF ![m, 0] j).left) ≫
      (puncturedTwist hF ((![m, 0] : Fin 2 → ℤ) j)).hom = t ≫ (frameCover F).f a := by
    rw [Category.assoc, Over.w, h]
  have e₀ : p ≫ (bundleProj hF ![m, 0] 0).left = (p ≫ (bundleCylinderIso hF m).hom.left) ≫
      (prod.fst : puncturedTwist hF m ⨯ torus (frameBase F).toScheme ⟶ _).left :=
    (congrArg (fun f => p ≫ f.left) (bundleCylinderIso_fst hF m)).symm.trans
      (Category.assoc _ _ _).symm
  have e₁ : (p ≫ (bundleProj hF ![m, 0] 1).left) ≫ (puncturedZeroIso hF).hom.left =
      (p ≫ (bundleCylinderIso hF m).hom.left) ≫
        (prod.snd : puncturedTwist hF m ⨯ torus (frameBase F).toScheme ⟶ _).left :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun f => p ≫ f.left) (bundleCylinderIso_snd hF m)).symm.trans
        (Category.assoc _ _ _).symm)
  funext j
  refine (bundleChart_coord hF ![m, 0] a p t h j (hj j)).trans ?_
  fin_cases j
  · exact lineCoord_congr (puncturedTwistChart hF m a).hom e₀ rfl _ _
  · exact (puncturedZeroIso_coord hF a _ t (hj 1)).symm.trans (unitsMap_congr e₁ _)

theorem comp_twistCylinderIso_hom (a : Fin (κ + 1))
    (p : W ⟶ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a) :
    (p ≫ (twistCylinderIso hF h₀ h₁ m hM).hom.left) ≫
      (puncturedTwist hF (r * m) ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a := by
  rw [Category.assoc, Over.w, h]

/-- In every frame the coordinates `(z, w)` go to
`(z ^ M 0 0 * w ^ M 0 1, (F / x a ^ ℓ) ^ (-m) * (z ^ M 1 0 * w ^ M 1 1))`. -/
theorem twistCylinderIso_coords (a : Fin (κ + 1))
    (p : W ⟶ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF m ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a) :
    cylinderCoord hF (r * m) a (p ≫ (twistCylinderIso hF h₀ h₁ m hM).hom.left) t
        (comp_twistCylinderIso_hom hF h₀ h₁ m hM a p t h) =
      cylinderCoord hF m a p t h ^ M 0 0 * cylinderParam hF m p ^ M 0 1 ∧
    cylinderParam hF (r * m) (p ≫ (twistCylinderIso hF h₀ h₁ m hM).hom.left) =
      unitsMap t (equationUnit hF a) ^ (-m) *
        (cylinderCoord hF m a p t h ^ M 1 0 * cylinderParam hF m p ^ M 1 1) := by
  let q : W ⟶ (bundleProduct hF ![m, 0]).left := p ≫ (bundleCylinderIso hF m).inv.left
  let q' : W ⟶ (bundleProduct hF ![r * m, 0]).left :=
    q ≫ (cylinderProductIso hF h₀ h₁ m hM).hom.left
  have hq : q ≫ (bundleProduct hF ![m, 0]).hom = t ≫ (frameCover F).f a := by
    rw [Category.assoc, Over.w, h]
  have hq' : q' ≫ (bundleProduct hF ![r * m, 0]).hom = t ≫ (frameCover F).f a := by
    rw [Category.assoc, Over.w, hq]
  have e : q ≫ (bundleCylinderIso hF m).hom.left = p := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have e' : q' ≫ (bundleCylinderIso hF (r * m)).hom.left =
      p ≫ (twistCylinderIso hF h₀ h₁ m hM).hom.left := by
    simp only [q', q, twistCylinderIso, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
      Category.assoc]
  have key := localCoord_bundleMap (bundleChart_isTransition hF ![m, 0])
    (bundleChart_isTransition hF ![r * m, 0]) (cylinder_isMultiplier hF h₀ h₁ m) a q t hq hq'
  have L := localCoord_cylinder hF m a q t hq (by rw [e, h])
  have R := localCoord_cylinder hF (r * m) a q' t hq'
    (by rw [e']; exact comp_twistCylinderIso_hom hF h₀ h₁ m hM a p t h)
  simp only [e] at L
  simp only [e'] at R
  have K := R.symm.trans (key.trans (by rw [L]))
  constructor
  · refine (congrFun K 0).trans ?_
    rw [Pi.mul_apply, monomialVec_apply, Fin.prod_univ_two]
    exact (congrArg (· * _) ((map_zpow (unitsMap t) (equationUnit hF a) 0).trans
      (zpow_zero _))).trans (one_mul _)
  · refine (congrFun K 1).trans ?_
    rw [Pi.mul_apply, monomialVec_apply, Fin.prod_univ_two]
    exact congrArg (· * _) (map_zpow (unitsMap t) (equationUnit hF a) (-m))

end Cylinder

/-- If `r` is prime to the degree of `F`, the complements of the zero sections of `𝒪(m)` and
`𝒪(r * m)` over `D₊(F)` have isomorphic products with the torus over `D₊(F)`. -/
theorem nonempty_twistCylinderIso {r : ℤ} (h : IsCoprime r (ℓ : ℤ)) (m : ℤ) :
    Nonempty (puncturedTwist hF m ⨯ torus (frameBase F).toScheme ≅
      puncturedTwist hF (r * m) ⨯ torus (frameBase F).toScheme) := by
  obtain ⟨M, h₀, h₁, hM⟩ := exists_matrix_of_isCoprime h
  exact ⟨twistCylinderIso hF h₀ h₁ m (hM ▸ isUnit_one)⟩

/-- The case of `𝒪(1)` and `𝒪(r)`. -/
theorem nonempty_cylinderIso {r : ℤ} (h : IsCoprime r (ℓ : ℤ)) :
    Nonempty (puncturedTwist hF 1 ⨯ torus (frameBase F).toScheme ≅
      puncturedTwist hF r ⨯ torus (frameBase F).toScheme) := by
  simpa only [mul_one] using nonempty_twistCylinderIso hF h 1

end Projective

/-! ### Degree five -/

section Quintic

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ 5)

/-- The isomorphism with exponent rows `(2, 1)` and `(5, 2)` for `F` of degree five. -/
def quinticCylinderIso : puncturedTwist hF 1 ⨯ torus (frameBase F).toScheme ≅
    puncturedTwist hF 2 ⨯ torus (frameBase F).toScheme :=
  twistCylinderIso (M := matrixTwoFive) (r := 2) hF rfl rfl 1
    (matrixTwoFive_det ▸ isUnit_one.neg)

/-- In every frame the coordinates `(z, w)` go to `(z ^ 2 * w, (F / x a ^ 5)⁻¹ * (z ^ 5 * w ^ 2))`.
-/
theorem quinticCylinderIso_coords (a : Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ (puncturedTwist hF 1 ⨯ torus (frameBase F).toScheme).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF 1 ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a)
    (h' : (p ≫ (quinticCylinderIso hF).hom.left) ≫
      (puncturedTwist hF 2 ⨯ torus (frameBase F).toScheme).hom = t ≫ (frameCover F).f a) :
    cylinderCoord hF 2 a (p ≫ (quinticCylinderIso hF).hom.left) t h' =
      cylinderCoord hF 1 a p t h ^ 2 * cylinderParam hF 1 p ∧
    cylinderParam hF 2 (p ≫ (quinticCylinderIso hF).hom.left) =
      (unitsMap t (equationUnit hF a))⁻¹ *
        (cylinderCoord hF 1 a p t h ^ 5 * cylinderParam hF 1 p ^ 2) := by
  have H := twistCylinderIso_coords (M := matrixTwoFive) (r := 2) hF rfl rfl 1
    (matrixTwoFive_det ▸ isUnit_one.neg) a p t h
  refine ⟨H.1.trans ?_, H.2.trans ?_⟩
  · change _ ^ (2 : ℤ) * _ ^ (1 : ℤ) = _
    rw [zpow_one]
    rfl
  · change _ ^ (-1 : ℤ) * (_ ^ (5 : ℤ) * _ ^ (2 : ℤ)) = _
    rw [zpow_neg_one]
    rfl

end Quintic

end LaurentCancellation
