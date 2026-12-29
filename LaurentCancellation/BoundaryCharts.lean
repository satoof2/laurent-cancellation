module
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import LaurentCancellation.Cone
public import LaurentCancellation.StandardAffineChart
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section
noncomputable section
namespace LaurentCancellation
open MvPolynomial IsLocalRing KaehlerDifferential

section Local
variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]

private def tangentMap (d : Ω[R⁄ℂ] →ₗ[R] R) :
    maximalIdeal R →ₗ[R] ResidueField R where
  toFun x := residue R (d (D ℂ R x.val))
  map_add' x y := by simp
  map_smul' r x := by
    change residue R (d (D ℂ R (r * x.val))) = r • residue R (d (D ℂ R x.val))
    simp [Derivation.leibniz, Algebra.smul_def, ResidueField.algebraMap_eq,
      (residue_eq_zero_iff _).mpr x.property]

private def tangentFunctional (d : Ω[R⁄ℂ] →ₗ[R] R) :
    CotangentSpace R →ₗ[ResidueField R] ResidueField R :=
  LinearMap.extendScalarsOfSurjective (R := R) (S := ResidueField R) residue_surjective
    (Ideal.Cotangent.lift (tangentMap d) (by
      intro x y
      change residue R (d (D ℂ R (x.val * y.val))) = 0
      simp [Derivation.leibniz, (residue_eq_zero_iff _).mpr x.property,
        (residue_eq_zero_iff _).mpr y.property]))

private theorem tangentFunctional_apply (d : Ω[R⁄ℂ] →ₗ[R] R) (x : maximalIdeal R) :
    tangentFunctional d (toCotangentSpace R x) = residue R (d (D ℂ R x.val)) := by
  unfold tangentFunctional
  rfl
end Local

variable {σ : Type}
variable (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime]
local notation "S" => Localization.AtPrime P

private def localPartial (i : σ) : Ω[S⁄ℂ] →ₗ[S] S := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) P.primeCompl
  exact (LinearMap.liftBaseChange S ((Algebra.linearMap (MvPolynomial σ ℂ) S).comp
    (pderiv (R := ℂ) i).liftKaehlerDifferential)).comp
      (tensorKaehlerEquivOfFormallyEtale ℂ (MvPolynomial σ ℂ) S).symm.toLinearMap

private theorem localPartial_apply (i : σ) (g : (MvPolynomial σ ℂ)) :
    localPartial P i (D ℂ S (algebraMap (MvPolynomial σ ℂ) S g)) = algebraMap (MvPolynomial σ ℂ) S (pderiv i g) := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) P.primeCompl
  simp [localPartial, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- Local equation of a branch passing through the prime. -/
def boundaryGerm (g : MvPolynomial σ ℂ) (h : g ∈ P) : maximalIdeal S :=
  ⟨algebraMap _ S g, (IsLocalization.AtPrime.to_map_mem_maximal_iff S P g).mpr h⟩

/-- Diagonal partial derivatives separate branch classes even at nonclosed points. -/
theorem independentBoundaryGerms {ι : Type} (g : ι → MvPolynomial σ ℂ)
    (h : ∀ i, g i ∈ P)
    (sep : ∀ i, ∃ r, pderiv r (g i) ∉ P ∧ ∀ j, j ≠ i → pderiv r (g j) = 0) :
    LinearIndependent (ResidueField S) (fun i =>
      toCotangentSpace S (boundaryGerm P (g i) (h i))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  obtain ⟨r, hr, hz⟩ := sep i
  have he := congrArg (tangentFunctional (localPartial P r)) hc
  simp only [map_sum, map_smul, tangentFunctional_apply, boundaryGerm,
    localPartial_apply, map_zero, smul_eq_mul] at he
  rw [Finset.sum_eq_single_of_mem i hi (by
    intro j _ hji
    simp [hz j hji])] at he
  exact (mul_eq_zero.mp he).resolve_right (by
    rw [residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S P]
    exact hr)

/-- Independent classes extend to generators of the maximal ideal indexed by a
basis of the cotangent space, with cardinality equal to the local dimension. -/
theorem extendBoundaryParameters {R ι : Type} [CommRing R]
    [IsRegularLocalRing R] (g : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => toCotangentSpace R (g i))) :
    ∃ (T : Type) (_ : Fintype T) (v : T → maximalIdeal R),
      Set.range g ⊆ Set.range v ∧ Submodule.span R (Set.range v) = ⊤ ∧
      (Fintype.card T : WithBot ℕ∞) = ringKrullDim R := by
  classical
  let q := toCotangentSpace R
  let l := h.linearIndepOn_id
  let T := ↥(l.extend (Set.subset_univ _))
  let b : Module.Basis T (ResidueField R) (CotangentSpace R) := Module.Basis.extend l
  let : Finite T := b.linearIndependent.finite
  let := Fintype.ofFinite T
  have hv (t : T) : ∃ x : maximalIdeal R, q x = b t ∧ ∀ i, q (g i) = b t → x = g i := by
    by_cases he : ∃ i, q (g i) = b t
    · obtain ⟨i, hi⟩ := he
      exact ⟨g i, hi, fun j hj => congrArg g (h.injective (hi.trans hj.symm))⟩
    · obtain ⟨x, hx⟩ := (maximalIdeal R).toCotangent_surjective (b t)
      exact ⟨x, hx, fun i hi => (he ⟨i, hi⟩).elim⟩
  choose v hv using hv
  refine ⟨T, inferInstance, v, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    let t : T := ⟨q (g i), Module.Basis.subset_extend l ⟨i, rfl⟩⟩
    exact ⟨t, (hv t).2 i (Module.Basis.extend_apply_self l t).symm⟩
  · apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show (maximalIdeal R).toCotangent ∘ v = ⇑b from funext fun t => (hv t).1]
    exact b.span_eq
  · rw [← Module.finrank_eq_card_basis b]
    exact (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance

section Chart
variable {κ ℓ : ℕ} {J : Type} (a : Fin (κ + 1))
    (F : MvPolynomial (Fin (κ + 1)) ℂ)
local notation "I" => {i : Fin (κ + 1) // i ≠ a}

theorem pderiv_dehomogPoly (r : I) :
    pderiv r (dehomogPoly a F) = dehomogPoly a (pderiv r.val F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hx : pderiv r (dehomogPoly a (X j)) = dehomogPoly a (pderiv r.val (X j)) := by
      by_cases hj : j = a
      · subst j
        rw [dehomogPoly_X_self, pderiv_one, pderiv_X_of_ne (Ne.symm r.property), map_zero]
      · rw [dehomogPoly_X_ne a ⟨j,hj⟩]
        by_cases he : j = r.val
        · subst j
          simp
        · rw [pderiv_X_of_ne (show (⟨j,hj⟩ : I) ≠ r from fun e => he (congrArg Subtype.val e)),
            pderiv_X_of_ne he, map_zero]
    simp only [map_mul, pderiv_mul, map_add, hp, hx]

/-- Equation of the base divisor on the affine chart with extra fibre variables. -/
def boundaryBase (J : Type) : MvPolynomial (I ⊕ J) ℂ :=
  rename Sum.inl (dehomogPoly a F)

theorem boundaryBase_pivot (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ)
    (hℓ : 0 < ℓ) (Q : Ideal (MvPolynomial (I ⊕ J) ℂ)) [Q.IsPrime]
    (hq : boundaryBase a F J ∈ Q) :
    ∃ r : I, pderiv (Sum.inl r) (boundaryBase a F J) ∉ Q := by
  classical
  let R := MvPolynomial (I ⊕ J) ℂ
  let T := Localization.AtPrime Q
  let φ : R →+* ResidueField T := (residue T).comp (algebraMap R T)
  have hz (g : R) : φ g = 0 ↔ g ∈ Q :=
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q g)
  let ψ := φ.comp ((rename (R := ℂ) (Sum.inl : I → I ⊕ J)).toRingHom.comp (dehomogPoly a))
  let v := fun i => ψ (X i)
  have ha : v a = 1 := by simp [v, ψ]
  have he : (aeval v : _ →ₐ[ℂ] ResidueField T).toRingHom = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      change algebraMap ℂ _ c = residue T (algebraMap R T (rename Sum.inl (dehomogPoly a (C c))))
      rw [dehomogPoly_C, rename_C]
      exact (IsScalarTower.algebraMap_apply ℂ T (ResidueField T) c).trans
        (congrArg (residue T) (IsScalarTower.algebraMap_apply ℂ R T c))
    · intro i
      exact aeval_X v i
  by_contra! hn
  have hd (i) (hi : i ≠ a) : ψ (pderiv i F) = 0 := by
    have hh := hn ⟨i, hi⟩
    rw [boundaryBase, pderiv_rename Sum.inl_injective, pderiv_dehomogPoly] at hh
    exact (hz _).mpr hh
  have hv := hS.eq_zero_of_gradient_extension hF hℓ (ResidueField T) v (by
    intro i
    change (aeval v : _ →ₐ[ℂ] ResidueField T).toRingHom _ = _
    rw [he]
    by_cases hi : i = a
    · subst i
      have eu := congrArg ψ hF.sum_X_mul_pderiv
      rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (by
        intro j _ hj
        rw [map_mul, hd j hj, mul_zero]), map_mul, show ψ (X a) = 1 from ha,
        one_mul, map_nsmul, show ψ F = 0 from (hz _).mpr hq, smul_zero] at eu
      exact eu
    exact hd i hi)
  exact one_ne_zero (ha.symm.trans (congrFun hv a))

/-- The base branch and one branch for each fibre coordinate. -/
def boundaryBranch : Option J → MvPolynomial (I ⊕ J) ℂ
  | none => boundaryBase a F J
  | some j => X (.inr j)

variable (Q : Ideal (MvPolynomial ({i : Fin (κ + 1) // i ≠ a} ⊕ J) ℂ)) [Q.IsPrime]

abbrev VanishingBranch (a : Fin (κ + 1)) (F : MvPolynomial (Fin (κ + 1)) ℂ)
    (Q : Ideal (MvPolynomial ({i : Fin (κ + 1) // i ≠ a} ⊕ J) ℂ)) : Type :=
  {b : Option J // boundaryBranch a F b ∈ Q}

private theorem fibre_partial (j : J) :
    pderiv (Sum.inr j) (boundaryBase a F J) = 0 := by
  unfold boundaryBase
  generalize dehomogPoly a F = f
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, pderiv_X_of_ne]

theorem boundaryBranch_separating (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ)
    (hℓ : 0 < ℓ) (i : VanishingBranch a F Q) :
    ∃ r, pderiv r (boundaryBranch a F i.val) ∉ Q ∧
      ∀ j : VanishingBranch a F Q, j ≠ i → pderiv r (boundaryBranch a F j.val) = 0 := by
  rcases i with ⟨_|i, hi⟩
  · obtain ⟨r, hr⟩ := boundaryBase_pivot a F hS hF hℓ Q hi
    refine ⟨.inl r, hr, ?_⟩
    rintro ⟨_|j, hj⟩ h
    · exact (h rfl).elim
    · exact pderiv_X_of_ne (by simp)
  · refine ⟨.inr i, ?_, ?_⟩
    · rw [boundaryBranch, pderiv_X_self]
      exact Ideal.IsPrime.one_notMem ‹Q.IsPrime›
    · rintro ⟨_|j, hj⟩ h
      · exact fibre_partial a F i
      · apply pderiv_X_of_ne
        exact fun e => h (Subtype.ext (congrArg some (Sum.inr.inj e)))

def chartBoundaryGerm (i : VanishingBranch a F Q) :=
  boundaryGerm Q (boundaryBranch a F i.val) i.property

theorem chartBoundary_independent (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ)
    (hℓ : 0 < ℓ) :
    LinearIndependent (ResidueField (Localization.AtPrime Q)) (fun i =>
      toCotangentSpace (Localization.AtPrime Q) (chartBoundaryGerm a F Q i)) :=
  independentBoundaryGerms Q (fun i : VanishingBranch a F Q => boundaryBranch a F i.val)
    (fun i => i.property) (boundaryBranch_separating a F Q hS hF hℓ)

/-- At every prime the vanishing branches are part of a regular system of parameters. -/
theorem chartBoundary_parameters [Finite J] (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ)
    (hℓ : 0 < ℓ) :
    ∃ (T : Type) (_ : Fintype T) (v : T → maximalIdeal (Localization.AtPrime Q)),
      Set.range (chartBoundaryGerm a F Q) ⊆ Set.range v ∧ Submodule.span (Localization.AtPrime Q) (Set.range v) = ⊤ ∧
      (Fintype.card T : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime Q) :=
  extendBoundaryParameters _ (chartBoundary_independent a F Q hS hF hℓ)

open scoped Classical in
/-- Locally the full equation is the product of exactly the vanishing branches
times a unit. This includes points off the divisor and charts with no fibres. -/
theorem chartBoundary_factorization [Fintype J] :
    ∃ u : (Localization.AtPrime Q)ˣ,
      algebraMap _ (Localization.AtPrime Q)
        (boundaryBase a F J * ∏ j : J, X (Sum.inr j)) =
      (∏ i : VanishingBranch a F Q, (chartBoundaryGerm a F Q i).val) * ↑u := by
  let p := fun b : Option J => boundaryBranch a F b ∈ Q
  let f := fun b : Option J => algebraMap _ (Localization.AtPrime Q) (boundaryBranch a F b)
  have hu : IsUnit (∏ i : {b // ¬ p b}, f i.val) := by
    apply IsUnit.prod_univ_iff.mpr
    intro i
    exact IsLocalization.map_units (Localization.AtPrime Q)
      (⟨boundaryBranch a F i.val, i.property⟩ : Q.primeCompl)
  refine ⟨hu.unit, ?_⟩
  have he := Fintype.prod_subtype_mul_prod_subtype p f
  rw [Fintype.prod_option] at he
  rw [map_mul, map_prod]
  exact he.symm

end Chart
end LaurentCancellation
