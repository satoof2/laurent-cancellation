module

public import LaurentCancellation.LogFrame

/-! # Logarithmic systems and homogeneous forms

A family of chart coefficients with the transition functions of `θ ^⊗ j` does not involve the fibre
variables: over a fixed base chart, reversing one fibre direction replaces its variable by the
reciprocal, and only constants are polynomials on both sides. The remaining base coefficients glue
to one form of degree `j d`, where `d = ℓ - (κ + 1)`. Conversely every form of this degree gives a
compatible family by dehomogenization. Hence the global sections of `ω(E) ^⊗ j` are linearly
equivalent to the forms of degree `j d`, compatibly with products and with the unit in degree zero.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory TopologicalSpace Opposite
open scoped LaurentPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ}

/-! ### Descent to the base charts -/

section Descent

variable {d : ℤ} {j : ℕ} {h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J}

/-- Reversing one fibre direction expresses the coefficient in the reciprocal variable. -/
theorem logFamilies_regularAtInfinity (hh : h ∈ logFamilies c d j) (a : Fin (κ + 1))
    (ε : J → Bool) : LogCoefficients.RegularAtInfinity (compactRingEquiv a J (h a ε)) := by
  classical
  intro i
  let τ : LogChartRing a J →+* (MvPolynomial J (LogCoefficients.Chart a))[T;T⁻¹] :=
    Polynomial.toLaurent.comp
      ((LogCoefficients.inVariable i).comp (compactRingEquiv a J : LogChartRing a J →+* _))
  let δ : J → Bool := Function.update ε i (!ε i)
  refine ⟨compactRingEquiv a J (h a δ), ?_⟩
  let τ' : LogChartRing a J →+* (MvPolynomial J (LogCoefficients.Chart a))[T;T⁻¹] :=
    LaurentPolynomial.invert.toRingEquiv.toRingHom.comp τ
  refine logFamilies_reverse (S := (MvPolynomial J (LogCoefficients.Chart a))[T;T⁻¹])
    (a := a) (ε := ε) (δ := δ) (φ := τ) (ψ := τ') hh (fun r => ?_) (fun k => ?_) fun k => ?_
  · simp [τ', τ, LogCoefficients.inVariable]
  · simp [τ', τ, LogCoefficients.inVariable]
  · by_cases hk : k = i
    · subst k
      have hne : ε i ≠ δ i := by simp [δ]
      rw [ite_eq_right hne]
      have hτ : τ (X (Sum.inr i)) = LaurentPolynomial.T 1 := by
        simp [τ, LogCoefficients.inVariable]
      have hτ' : τ' (X (Sum.inr i)) = LaurentPolynomial.T (-1) :=
        (congrArg LaurentPolynomial.invert hτ).trans (LaurentPolynomial.invert_T 1)
      rw [hτ, hτ', ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    · have he : ε k = δ k := by simp [δ, hk]
      rw [ite_eq_left he]
      simp [τ', τ, LogCoefficients.inVariable, hk]

/-- On every chart the coefficient is a polynomial in the base variables. -/
theorem logFamilies_exists_base (hh : h ∈ logFamilies c d j) (a : Fin (κ + 1)) (ε : J → Bool) :
    ∃ p : LogCoefficients.Chart a, h a ε = rename Sum.inl p := by
  refine ⟨constantCoeff (compactRingEquiv a J (h a ε)), ?_⟩
  rw [← compactRingEquiv_base, ← (logFamilies_regularAtInfinity hh a ε).eq_C,
    RingEquiv.symm_apply_apply]

variable (J) in
/-- Restriction of a chart to the points whose fibre coordinates all have the value `1`. -/
def fibreOne (a : Fin (κ + 1)) : LogChartRing a J →+* LogCoefficients.Chart a :=
  eval₂Hom C (Sum.elim X fun _ => 1)

omit [Fintype J] in
@[simp] theorem fibreOne_rename (a : Fin (κ + 1)) (p : LogCoefficients.Chart a) :
    fibreOne J a (rename Sum.inl p) = p := by
  have he : (fibreOne J a).comp (rename (R := ℂ) Sum.inl).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro r <;> simp [fibreOne]
  exact RingHom.congr_fun he p

/-- The base coefficient does not depend on the fibre directions. -/
theorem logFamilies_eq_rename (hh : h ∈ logFamilies c d j) (a : Fin (κ + 1)) (ε δ : J → Bool) :
    h a ε = rename Sum.inl (fibreOne J a (h a δ)) := by
  obtain ⟨p, hp⟩ := logFamilies_exists_base hh a ε
  have he : fibreOne J a (h a ε) = fibreOne J a (h a δ) :=
    logFamilies_reverse hh (fun _ => rfl) (fun _ => rfl) fun k => by simp [fibreOne]
  rw [← he, hp, fibreOne_rename]

end Descent

/-! ### Compatibility of the base coefficients -/

section Compatible

/-- The zero section over the generic point of the base, in the chart `(a, false)`. -/
def zeroSectionEval (J : Type) (a : Fin (κ + 1)) :
    LogChartRing a J →+* FractionRing (MvPolynomial (Fin (κ + 1)) ℂ) :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _).comp C)
    (Sum.elim (fun i => LogCoefficients.x i.val / LogCoefficients.x a) fun _ => 0)

omit [Fintype J] in
theorem zeroSectionEval_rename (a : Fin (κ + 1)) (p : LogCoefficients.Chart a) :
    zeroSectionEval J a (rename Sum.inl p) = LogCoefficients.ratioEval a p := by
  have he : (zeroSectionEval J a).comp (rename (R := ℂ) Sum.inl).toRingHom =
      LogCoefficients.ratioEval a := by
    apply MvPolynomial.ringHom_ext <;> intro r <;>
      simp [zeroSectionEval, LogCoefficients.ratioEval]
  exact RingHom.congr_fun he p

omit [Fintype J] in
theorem zeroSectionEval_baseVar (a i : Fin (κ + 1)) :
    zeroSectionEval J a (logBaseVar a J i) = LogCoefficients.x i / LogCoefficients.x a := by
  by_cases hi : i = a
  · subst i
    rw [logBaseVar_self, map_one, div_self (LogCoefficients.x_ne a)]
  · rw [logBaseVar_ne a ⟨i, hi⟩]
    simp [zeroSectionEval]

omit [Fintype J] in
/-- The zero sections of two charts with the same fibre directions are the same point. -/
theorem zeroSectionEval_agree (a b : Fin (κ + 1)) (ε : J → Bool) :
    ChartAgree c a ε b ε (zeroSectionEval J a) (zeroSectionEval J b) := by
  refine ⟨fun r => by simp [zeroSectionEval], Units.mk0
    (LogCoefficients.x b / LogCoefficients.x a)
    (div_ne_zero (LogCoefficients.x_ne b) (LogCoefficients.x_ne a)), fun i => ?_, fun k => ?_⟩
  · rw [zeroSectionEval_baseVar, zeroSectionEval_baseVar, Units.val_mk0, mul_comm,
      div_mul_div_cancel₀ (LogCoefficients.x_ne b)]
  · rw [ite_eq_left rfl]
    simp [zeroSectionEval]

/-- The base coefficients of a family satisfy the gluing condition of forms of degree `j d`. -/
theorem logFamilies_compatible {d j : ℕ}
    {h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} (hh : h ∈ logFamilies c (d : ℤ) j)
    (ε : J → Bool) :
    LogCoefficients.Compatible (j * d) fun a => fibreOne J a (h a ε) := by
  rw [LogCoefficients.compatible_iff_transition]
  intro a b
  have hA := zeroSectionEval_agree (c := c) a b ε
  have he := logFamilies_agree hh hA
  rw [logFamilies_eq_rename hh a ε ε, logFamilies_eq_rename hh b ε ε, zeroSectionEval_rename,
    zeroSectionEval_rename, zpow_natCast, ← pow_mul, Units.val_pow_eq_pow_val, hA.unit_val,
    zeroSectionEval_baseVar, mul_comm d j] at he
  exact he

/-- The dehomogenizations of a form of degree `j d` are a compatible family. -/
theorem form_mem_logFamilies {d j : ℕ} {P : MvPolynomial (Fin (κ + 1)) ℂ}
    (hP : P.IsHomogeneous (j * d)) :
    (fun a _ => boundaryBase a P J) ∈ logFamilies c (d : ℤ) j := by
  intro a ε b δ
  have hA := logChartEmbedding_agree c a ε b δ
  rw [hA.boundaryBase hP, Units.val_pow_eq_pow_val, hA.unit_val, zpow_natCast, ← pow_mul,
    mul_comm d j]

end Compatible

/-! ### Families and forms -/

section Families

variable (κ c) in
/-- The compatible family of a form of degree `j d`. -/
def formFamily (d j : ℕ) :
    homogeneousSubmodule (Fin (κ + 1)) ℂ (j * d) →ₗ[ℂ] logFamilies (κ := κ) c (d : ℤ) j where
  toFun P := ⟨fun a _ => boundaryBase a P.val J, form_mem_logFamilies P.property⟩
  map_add' P Q := by
    apply Subtype.ext
    funext a ε
    simp [boundaryBase]
  map_smul' r P := by
    apply Subtype.ext
    funext a ε
    simp [boundaryBase, smul_eq_C_mul]

theorem formFamily_bijective (d j : ℕ) : Function.Bijective (formFamily κ c d j) := by
  constructor
  · intro P Q he
    apply (LogCoefficients.chartEquiv (κ := κ) (j * d)).injective
    apply Subtype.ext
    funext a
    exact rename_injective _ Sum.inl_injective
      (congrFun (congrFun (congrArg Subtype.val he) a) fun _ => false)
  · intro h
    let ε₀ : J → Bool := fun _ => false
    let P := (LogCoefficients.chartEquiv (κ := κ) (j * d)).symm
      ⟨_, logFamilies_compatible h.property ε₀⟩
    refine ⟨P, Subtype.ext (funext fun a => funext fun ε => ?_)⟩
    change rename Sum.inl (dehomogPoly a P.val) = h.val a ε
    rw [LogCoefficients.chartEquiv_symm_apply, ← logFamilies_eq_rename h.property a ε ε₀]

variable (κ c) in
/-- Compatible families of exponent `d` and tensor degree `j` are the forms of degree `j d`. -/
def familyFormEquiv (d j : ℕ) :
    logFamilies (κ := κ) c (d : ℤ) j ≃ₗ[ℂ] homogeneousSubmodule (Fin (κ + 1)) ℂ (j * d) :=
  (LinearEquiv.ofBijective (formFamily κ c d j) (formFamily_bijective d j)).symm

@[simp] theorem familyFormEquiv_symm_apply (d j : ℕ)
    (P : homogeneousSubmodule (Fin (κ + 1)) ℂ (j * d)) (a : Fin (κ + 1)) (ε : J → Bool) :
    ((familyFormEquiv κ c d j).symm P).val a ε = rename Sum.inl (dehomogPoly a P.val) := rfl

theorem familyFormEquiv_apply (d j : ℕ) (h : logFamilies (κ := κ) c (d : ℤ) j)
    (a : Fin (κ + 1)) (ε : J → Bool) :
    h.val a ε = rename Sum.inl (dehomogPoly a (familyFormEquiv κ c d j h).val) := by
  rw [← familyFormEquiv_symm_apply (c := c) d j _ a ε, LinearEquiv.symm_apply_apply]

end Families

/-! ### Global sections and forms -/

section Sections

attribute [local instance] compactOver sectionsAlgebra sectionsModule

variable {a : Fin (κ + 1)} {ε : J → Bool} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)
variable (hn : κ + 1 ≤ ℓ)

variable (c) in
/-- Global sections of `ω(E) ^⊗ j` are the forms of degree `j (ℓ - (κ + 1))`. -/
def logFormEquiv (j : ℕ) : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤) ≃ₗ[ℂ]
    homogeneousSubmodule (Fin (κ + 1)) ℂ (j * (ℓ - (κ + 1))) :=
  (logSectionsEquiv c hF hS hℓ j).trans
    ((LinearEquiv.ofEq _ _ (by rw [Nat.cast_sub hn])).trans
      (familyFormEquiv κ c (ℓ - (κ + 1)) j))

/-- On every chart the coefficient of a section is the dehomogenization of its form. -/
theorem logCoeff_eq_form (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logCoeff c a ε hF hS hℓ j s =
      rename Sum.inl (dehomogPoly a (logFormEquiv c hF hS hℓ hn j s).val) :=
  familyFormEquiv_apply (c := c) (ℓ - (κ + 1)) j
    (LinearEquiv.ofEq _ _ (by rw [Nat.cast_sub hn]) (logSectionsEquiv c hF hS hℓ j s)) a ε

/-- The section of a form has its dehomogenizations as coefficients. -/
@[simp] theorem logCoeff_formEquiv_symm (j : ℕ)
    (P : homogeneousSubmodule (Fin (κ + 1)) ℂ (j * (ℓ - (κ + 1)))) :
    logCoeff c a ε hF hS hℓ j ((logFormEquiv c hF hS hℓ hn j).symm P) =
      rename Sum.inl (dehomogPoly a P.val) := by
  rw [logCoeff_eq_form hF hS hℓ hn, LinearEquiv.apply_symm_apply]

/-- The form of a section is determined by its degree and by one chart coefficient. -/
theorem logFormEquiv_eq_of_coeff {j : ℕ} {s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)}
    {P : MvPolynomial (Fin (κ + 1)) ℂ} (hP : P.IsHomogeneous (j * (ℓ - (κ + 1))))
    (h : logCoeff c a ε hF hS hℓ j s = rename Sum.inl (dehomogPoly a P)) :
    (logFormEquiv c hF hS hℓ hn j s).val = P := by
  have he : dehomogPoly a (logFormEquiv c hF hS hℓ hn j s).val = dehomogPoly a P :=
    rename_injective _ Sum.inl_injective ((logCoeff_eq_form hF hS hℓ hn j s).symm.trans h)
  apply IsFractionRing.injective (MvPolynomial (Fin (κ + 1)) ℂ)
    (FractionRing (MvPolynomial (Fin (κ + 1)) ℂ))
  rw [← LogCoefficients.recover a (logFormEquiv c hF hS hℓ hn j s).property, he,
    LogCoefficients.recover a hP]

/-! ### Values of the coefficients -/

/-- At every ring-valued point of a chart the coefficient is the value of the form at the
normalized base coordinates. -/
theorem map_logCoeff {S : Type} [CommRing S] (φ : LogChartRing a J →+* S) (j : ℕ)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    φ (logCoeff c a ε hF hS hℓ j s) = eval₂Hom (φ.comp C) (fun i => φ (logBaseVar a J i))
      (logFormEquiv c hF hS hℓ hn j s).val := by
  rw [logCoeff_eq_form hF hS hℓ hn]
  exact map_boundaryBase φ _

/-- The coefficient in the common function field is the form at the normalized coordinates. -/
theorem embedding_logCoeff (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i))
        (logFormEquiv c hF hS hℓ hn j s).val := by
  rw [map_logCoeff hF hS hℓ hn]
  have hC : (logChartEmbedding c a ε).comp C = algebraMap ℂ (LogField κ c) :=
    RingHom.ext fun r => logChartEmbedding_C c a ε r
  rw [hC]
  rfl

/-- Evaluation of the section of a form in the common function field. -/
theorem embedding_logCoeff_symm (j : ℕ)
    (P : homogeneousSubmodule (Fin (κ + 1)) ℂ (j * (ℓ - (κ + 1)))) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j ((logFormEquiv c hF hS hℓ hn j).symm P)) =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i)) P.val := by
  rw [embedding_logCoeff hF hS hℓ hn, LinearEquiv.apply_symm_apply]

/-! ### The graded linear map to the polynomial ring -/

variable (c) in
/-- The form of a section, as an element of the polynomial ring. -/
def logFormMap (j : ℕ) :
    Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤) →ₗ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ :=
  (homogeneousSubmodule (Fin (κ + 1)) ℂ (j * (ℓ - (κ + 1)))).subtype ∘ₗ
    (logFormEquiv c hF hS hℓ hn j).toLinearMap

@[simp] theorem logFormMap_apply (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logFormMap c hF hS hℓ hn j s = (logFormEquiv c hF hS hℓ hn j s).val := rfl

theorem logFormMap_injective (j : ℕ) : Function.Injective (logFormMap c hF hS hℓ hn j) :=
  Subtype.val_injective.comp (logFormEquiv c hF hS hℓ hn j).injective

theorem logFormMap_range (j : ℕ) : LinearMap.range (logFormMap c hF hS hℓ hn j) =
    homogeneousSubmodule (Fin (κ + 1)) ℂ (j * (ℓ - (κ + 1))) := by
  rw [logFormMap, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

/-- The unit section corresponds to the constant form `1`. -/
theorem logFormMap_one : logFormMap c hF hS hℓ hn 0 (structureSection 1) = 1 := by
  refine logFormEquiv_eq_of_coeff (a := 0) (ε := fun _ => false) hF hS hℓ hn ?_ ?_
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · rw [map_one, map_one]
    exact logCoeff_one hF hS hℓ

/-- Products of sections correspond to products of forms. -/
theorem logFormMap_mul {i j : ℕ} (s : Γ(sheafPow (logCanonicalSheaf c hF) i, ⊤))
    (t : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logFormMap c hF hS hℓ hn (i + j) (powMul s t) =
      logFormMap c hF hS hℓ hn i s * logFormMap c hF hS hℓ hn j t := by
  refine logFormEquiv_eq_of_coeff (a := 0) (ε := fun _ => false) hF hS hℓ hn ?_ ?_
  · rw [Nat.add_mul]
    exact IsHomogeneous.mul (logFormEquiv c hF hS hℓ hn i s).property
      (logFormEquiv c hF hS hℓ hn j t).property
  · rw [logCoeff_mul, logCoeff_eq_form hF hS hℓ hn, logCoeff_eq_form hF hS hℓ hn, map_mul, map_mul]
    rfl

end Sections

end LaurentCancellation
