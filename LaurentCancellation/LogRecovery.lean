module

public import LaurentCancellation.LogSystems
public import LaurentCancellation.LogInvariance
public import LaurentCancellation.VeroneseLinear
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Linear recovery from the first logarithmic system

Let `d = ℓ - (κ + 1)`. The monomials of degree `d` form a basis `H` of the forms of degree `d`.
For an isomorphism `f` over `Spec ℂ` of two products of punctured line bundles, transport `H`
through the identification of the first logarithmic systems,
`T = E₁ ∘ firstPullback f ∘ E₂⁻¹`, and put `G α = T (H α)`.

Write `u i` for the base coordinate `x i / x 0` of the chart `(0, false)` of the first model in its
common field, and `v i` for the base coordinate of the chart `(0, false)` of the second model,
pulled back along `f`. Then `u 0 = v 0 = 1`, and with `λ = firstFactor ≠ 0`
`G α (u) = λ * ∏ i, v i ^ α i`
for every multi-index `α`. Evaluating both sides of the second Veronese identity gives
`λ ^ d * ∏ i, v i ^ α i`. Both sides are forms of degree `d²`, and evaluation at `u` is injective on
forms of one degree, since it is dehomogenization at `x 0` followed by the embedding of the chart
ring. Hence `SecondIdentity` holds and `recover_units` gives `g` and `c` with
`G α = c * ∏ i, (g x)_i ^ α i`. With `w i = (g x)_i (u)` the pure power gives `λ = c * w 0 ^ d`,
so `w 0 ≠ 0`, and the mixed indices give `λ * v i = c * w 0 ^ (d - 1) * w i`. Hence
`w i = w 0 * v i`. Degree one is included.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra compactOver sectionsAlgebra sectionsModule

/-! ### The monomial basis of the forms of one degree -/

section Monomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] (d : ℕ)

/-- Exponents of total degree `d` as finitely supported functions and as functions. -/
def degreeIndexEquiv : {m : σ →₀ ℕ | m.degree = d} ≃ VeroneseLinear.Index σ d where
  toFun m := ⟨m.val, by rw [← Finsupp.degree_eq_sum]; exact m.property⟩
  invFun α := ⟨Finsupp.equivFunOnFinite.symm α.val, by
    change Finsupp.degree _ = d
    rw [Finsupp.degree_eq_sum]
    exact α.property⟩
  left_inv m := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply m.val)
  right_inv α := Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply α.val)

/-- The basis of the forms of degree `d` by the monomials `∏ i, x i ^ α i`. -/
def formMonomialBasis : VeroneseLinear.FormBasis σ ℂ d :=
  ((basisRestrictSupport ℂ {m : σ →₀ ℕ | m.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ ℂ d).symm)).reindex
      (degreeIndexEquiv d)

theorem formMonomialBasis_val (α : VeroneseLinear.Index σ d) :
    (formMonomialBasis d α).val = monomial (Finsupp.equivFunOnFinite.symm α.val) 1 := by
  simp only [formMonomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp _).symm (Finsupp.single _ 1)).val = _
  ext m
  simp [AddMonoidAlgebra.supportedEquivFinsupp, degreeIndexEquiv, coeff_monomial]
  exact Finsupp.single_apply

/-- The value of a monomial of the basis. -/
theorem aeval_formMonomialBasis {A : Type*} [CommRing A] [Algebra ℂ A] (z : σ → A)
    (α : VeroneseLinear.Index σ d) :
    aeval z (formMonomialBasis d α).val = ∏ i, z i ^ α.val i := by
  rw [formMonomialBasis_val, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

end Monomial

/-! ### Products over the pure and mixed indices -/

section Index
variable {M : Type*} [CommMonoid M] {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

private theorem prod_pureIndex (z : σ → M) (o : σ) :
    ∏ j, z j ^ (VeroneseLinear.pureIndex d o).val j = z o ^ d := by
  simp [VeroneseLinear.pureIndex]

private theorem prod_mixedIndex (hd : 0 < d) (z : σ → M) (o i : σ) :
    ∏ j, z j ^ (VeroneseLinear.mixedIndex hd o i).val j = z o ^ (d - 1) * z i := by
  simp only [VeroneseLinear.mixedIndex, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero,
    pow_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end Index

/-! ### Evaluation at the base coordinates of a chart -/

section Evaluation
variable {κ ℓ : ℕ} {J : Type} [Fintype J] (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool)

/-- Evaluation at the coordinates `x i / x a` is dehomogenization at `x a` followed by the
embedding of the chart ring. -/
private theorem aeval_baseVar (P : MvPolynomial (Fin (κ + 1)) ℂ) :
    aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i)) P =
      logChartEmbedding c a ε (rename Sum.inl (dehomogPoly a P)) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [aeval_C, dehomogPoly_C, rename_C, logChartEmbedding_C]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, map_mul, map_mul, map_mul]; rfl

/-- Evaluation at the coordinates `x i / x a` is injective on forms of one degree. -/
private theorem eq_of_aeval_baseVar {n : ℕ} {P Q : MvPolynomial (Fin (κ + 1)) ℂ}
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (h : aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i)) P =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i)) Q) : P = Q := by
  by_contra hne
  have hd : (P - Q).IsHomogeneous n :=
    Submodule.sub_mem (homogeneousSubmodule (Fin (κ + 1)) ℂ n) hP hQ
  apply dehomogPoly_ne_zero a hd (sub_ne_zero.mpr hne)
  apply rename_injective Sum.inl Sum.inl_injective
  apply logChartEmbedding_injective c a ε
  rw [map_zero, map_zero, ← aeval_baseVar, map_sub, h, sub_self]

end Evaluation

/-! ### The transported basis -/

section Rows
variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F)
variable (hpos : 0 < ℓ) (hn : κ + 1 ≤ ℓ)
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- The identification of the first systems, read on forms of degree `ℓ - (κ + 1)`. -/
private def formPullback :
    homogeneousSubmodule (Fin (κ + 1)) ℂ (ℓ - (κ + 1)) ≃ₗ[ℂ]
      homogeneousSubmodule (Fin (κ + 1)) ℂ (ℓ - (κ + 1)) :=
  (firstSystemEquiv c₂ hF hS hpos hn).symm.trans
    ((firstPullback hF hS hpos f hf).trans (firstSystemEquiv c₁ hF hS hpos hn))

/-- The common factor: the transported form at the first coordinates is the given form at the
pulled back second coordinates, times `firstFactor`. -/
private theorem aeval_formPullback (a : Fin (κ + 1)) (ε : J₁ → Bool) (b : Fin (κ + 1))
    (δ : J₂ → Bool) (P : homogeneousSubmodule (Fin (κ + 1)) ℂ (ℓ - (κ + 1))) :
    aeval (fun i => logChartEmbedding c₁ a ε (logBaseVar a J₁ i))
        (formPullback hF hS hpos hn f hf P).val =
      firstFactor hF hS hpos f hf a ε b δ *
        aeval (fun i => logInteriorChart f hf b δ (logBaseVar b J₂ i)) P.val := by
  rw [formPullback, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← embedding_firstSystem hF hS hpos hn, embedding_firstPullback hF hS hpos f hf a ε b δ,
    embedding_firstSystem_symm hF hS hpos hn]
  congr 1
  exact AlgHom.congr_fun (comp_aeval _ (logInteriorEquiv f hf : LogField κ c₂ →ₐ[ℂ] LogField κ c₁))
    P.val

end Rows

section Main
variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- The rows of an invertible matrix recovered from the first logarithmic system. In the chart
`(0, false)` of the first model, with `u i = x i / x 0` there, `v i = x i / x 0` of the chart
`(0, false)` of the second model pulled back along `f`, and `w i = (g u)_i`, the coordinate `w 0` is
nonzero and `w i = w 0 * v i` for every `i`. -/
theorem exists_logRows (hS : IsSmoothForm F) (hκ : 2 ≤ κ) (hℓ : κ + 1 < ℓ) :
    ∃ g : GL (Fin (κ + 1)) ℂ,
      aeval (fun i => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ i))
          (VeroneseLinear.rowForm g.val 0) ≠ 0 ∧
      ∀ i, aeval (fun i => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ i))
          (VeroneseLinear.rowForm g.val i) =
        aeval (fun i => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ i))
            (VeroneseLinear.rowForm g.val 0) *
          logInteriorChart f hf 0 (fun _ => false) (logBaseVar 0 J₂ i) := by
  have hpos : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  have hn : κ + 1 ≤ ℓ := hℓ.le
  have hd : 0 < ℓ - (κ + 1) := Nat.sub_pos_of_lt hℓ
  have : Nontrivial (Fin (κ + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  set d := ℓ - (κ + 1) with hdd
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  set u : Fin (κ + 1) → LogField κ c₁ :=
    fun i => logChartEmbedding c₁ 0 (fun _ => false) (logBaseVar 0 J₁ i) with hu
  set v : Fin (κ + 1) → LogField κ c₁ :=
    fun i => logInteriorChart f hf 0 (fun _ => false) (logBaseVar 0 J₂ i) with hv
  set lam := firstFactor hF hS hpos f hf 0 (fun _ => false) 0 (fun _ => false) with hlam
  have hlam0 : lam ≠ 0 := firstFactor_ne_zero hF hS hpos f hf _ _ _ _
  have hv0 : v 0 = 1 := by
    simp only [hv, logBaseVar_self, map_one]
  let G := (formMonomialBasis (σ := Fin (κ + 1)) d).map (formPullback hF hS hpos hn f hf)
  have hG (α : VeroneseLinear.Index (Fin (κ + 1)) d) :
      aeval u (G α).val = lam * ∏ i, v i ^ α.val i := by
    rw [Module.Basis.map_apply, aeval_formPullback hF hS hpos hn f hf 0 _ 0 (fun _ => false),
      aeval_formMonomialBasis]
  have hGp : aeval u (G (VeroneseLinear.pureIndex d 0)).val = lam := by
    rw [hG, prod_pureIndex, hv0, one_pow, mul_one]
  have hGm (i : Fin (κ + 1)) : aeval u (G (VeroneseLinear.mixedIndex hd 0 i)).val = lam * v i := by
    rw [hG, prod_mixedIndex, hv0, one_pow, one_mul]
  -- The second identity, evaluated at `u`.
  have hsec : VeroneseLinear.SecondIdentity hd 0 G := by
    intro α
    have hL : ((G α).val * (G (VeroneseLinear.pureIndex d 0)).val ^ (d - 1)).IsHomogeneous
        (d * d) := by
      have h := (G α).property.mul ((G (VeroneseLinear.pureIndex d 0)).property.pow (n := d - 1))
      convert h using 1
      nth_rewrite 2 [← hd1]
      ring
    have hR : (∏ i, (G (VeroneseLinear.mixedIndex hd 0 i)).val ^ α.val i).IsHomogeneous
        (d * d) := by
      have h := IsHomogeneous.prod Finset.univ
        (fun i => (G (VeroneseLinear.mixedIndex hd 0 i)).val ^ α.val i) (fun i => d * α.val i)
        fun i _ => (G (VeroneseLinear.mixedIndex hd 0 i)).property.pow (α.val i)
      rwa [← Finset.mul_sum, α.property] at h
    apply eq_of_aeval_baseVar c₁ 0 (fun _ => false) hL hR
    change aeval u _ = aeval u _
    rw [map_mul, map_pow, map_prod, hG, hGp]
    simp_rw [map_pow, hGm, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, α.property]
    nth_rewrite 3 [← hd1]
    ring
  obtain ⟨M, c, hM⟩ := VeroneseLinear.recover_units hd 0 G hsec
  set w : Fin (κ + 1) → LogField κ c₁ := fun i => aeval u (VeroneseLinear.rowForm M.val i)
    with hw
  have hval (α : VeroneseLinear.Index (Fin (κ + 1)) d) :
      aeval u (G α).val = algebraMap ℂ (LogField κ c₁) c.val * ∏ i, w i ^ α.val i := by
    rw [hM α, map_mul, aeval_C, map_prod]
    simp_rw [map_pow]
    rfl
  have hc : algebraMap ℂ (LogField κ c₁) c.val ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ (LogField κ c₁)).injective).mpr c.ne_zero
  have hp : lam = algebraMap ℂ (LogField κ c₁) c.val * w 0 ^ d := by
    rw [← hGp, hval, prod_pureIndex]
  have hw0 : w 0 ≠ 0 := by
    intro h0
    apply hlam0
    rw [hp, h0, zero_pow hd.ne', mul_zero]
  refine ⟨M, hw0, fun i => ?_⟩
  have hm : lam * v i = algebraMap ℂ (LogField κ c₁) c.val * (w 0 ^ (d - 1) * w i) := by
    rw [← hGm, hval, prod_mixedIndex]
  change w i = w 0 * v i
  apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero (d - 1) hw0))
  rw [mul_assoc, ← hm, hp, show w 0 ^ d = w 0 ^ (d - 1) * w 0 by rw [← pow_succ, hd1]]
  ring

end Main
end LaurentCancellation
