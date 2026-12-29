module

public import LaurentCancellation.LogRationalSections

/-! # Logarithmic frames and sections of the compact product

This file specializes the frames, coordinates and rational tensors of the compact product to the
statements used for the logarithmic systems and for their invariance.

* The partial derivatives of a chart extend to the common function field and preserve the chart
  ring. The coefficient of a product of differentials, or of logarithmic differentials, in the
  ordinary frame is the determinant of these derivatives.
* The logarithmic coefficient of a section is `h = ρ ^ j B ^ j z`, where `z` is its coefficient in
  the ordinary frame. A rational tensor is a global section exactly when `B ^ j z ∈ A` on every
  chart, and on the interior exactly when `z` is regular.
* Global sections of `ω(E) ^⊗ j` are linearly equivalent to the families of chart coefficients
  with `h_a = (x b / x a) ^ (j d) h_b`, where `d = ℓ - (κ + 1)`. The equation holds at every
  ring-valued point of two charts. Reversing fibre directions leaves the coefficient unchanged.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra


section ExponentOne

variable {X : Scheme.{0}} [IsIntegral X] {L : X.Modules} {I Λ : Type} [AddCommGroup Λ]
  [Module X.functionField Λ] (F : RationalFrames X L I Λ) {O : X.Opens} [Nonempty O]

namespace RationalFrames

theorem exists_pow_one (s : Γ(L, O)) : ∃ s' : Γ(sheafPow L 1, O), (F.pow 1).rational O s' =
    PiTensorProduct.tprod X.functionField fun _ : Fin 1 => F.rational O s := by
  have hb : Function.Bijective ((λ_ L).hom.app O) := ConcreteCategory.bijective_of_isIso _
  refine ⟨(hb.2 s).choose, (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective ?_⟩
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  exact (F.rational_pow_one _).trans (congrArg _ (hb.2 s).choose_spec)

theorem rational_of_pow_one {s : Γ(sheafPow L 1, O)} {t : Λ}
    (h : (F.pow 1).rational O s = PiTensorProduct.tprod X.functionField fun _ : Fin 1 => t) :
    F.rational O ((λ_ L).hom.app O s) = t :=
  (F.rational_pow_one s).symm.trans ((congrArg _ h).trans
    (PiTensorProduct.subsingletonEquiv_apply_tprod _ _))

/-- An element is rational for the sheaf exactly when it is rational for its first tensor power. -/
theorem mem_range_pow_one (t : Λ) :
    t ∈ Set.range (F.rational O) ↔ (PiTensorProduct.tprod X.functionField fun _ : Fin 1 => t) ∈
      Set.range ((F.pow 1).rational O) :=
  ⟨fun h => ⟨_, (F.exists_pow_one h.choose).choose_spec.trans
      (congrArg (fun x => PiTensorProduct.tprod X.functionField fun _ : Fin 1 => x)
        h.choose_spec)⟩,
    fun h => ⟨_, F.rational_of_pow_one h.choose_spec⟩⟩

end RationalFrames

end ExponentOne

section Frame

open Module KaehlerDifferential
open scoped TensorProduct

variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ}
variable {a : Fin (κ + 1)} {ε : J → Bool} {b : Fin (κ + 1)} {δ : J → Bool}

attribute [local instance] compactOver sectionsAlgebra sectionsModule

/-! ### Coordinates and derivations of the common field -/

variable (κ J) in
/-- The common order of the coordinates: base coordinates, then fibre coordinates. -/
def coordinateOrder : Fin (κ + Fintype.card J) ≃ Fin κ ⊕ J :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (logFibreOrder J).symm)

theorem logChartIndex_order (a : Fin (κ + 1)) (i : Fin (κ + Fintype.card J)) :
    logChartIndex a J i = sumIndex a J (coordinateOrder κ J i) :=
  logChartIndex_eq a i

variable (c a ε) in
/-- The coordinates of a chart in the common field. -/
def chartCoord : Fin κ ⊕ J → LogField κ c :=
  Sum.elim (fun i => logChartEmbedding c a ε (logBaseVar a J (a.succAbove i)))
    fun j => logChartEmbedding c a ε (X (Sum.inr j))

theorem chartCoord_eq (i : Fin κ ⊕ J) :
    chartCoord c a ε i = logChartEmbedding c a ε (X (sumIndex a J i)) := by
  rcases i with i | j
  · exact congrArg (logChartEmbedding c a ε) (logBaseVar_ne a ⟨a.succAbove i, a.succAbove_ne i⟩)
  · rfl

variable (c a ε) in
/-- The partial derivatives of a chart, extended to the common field. -/
def chartDerivation (i : Fin κ ⊕ J) : Derivation ℂ (LogField κ c) (LogField κ c) :=
  letI := (logChartEmbedding c a ε).toAlgebra
  haveI := logChartEmbedding_isFractionRing c a ε
  haveI : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  localPartial (nonZeroDivisors (LogChartRing a J)) (LogField κ c) (sumIndex a J i)

/-- The extended derivatives preserve the chart ring. -/
theorem chartDerivation_embedding (i : Fin κ ⊕ J) (p : LogChartRing a J) :
    chartDerivation c a ε i (logChartEmbedding c a ε p) =
      logChartEmbedding c a ε (pderiv (sumIndex a J i) p) := by
  let := (logChartEmbedding c a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c a ε
  have : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  exact localPartial_algebraMap (nonZeroDivisors (LogChartRing a J)) (LogField κ c)
    (sumIndex a J i) p

theorem chartDerivation_coord [DecidableEq J] (i j : Fin κ ⊕ J) :
    chartDerivation c a ε j (chartCoord c a ε i) = if i = j then 1 else 0 := by
  rw [chartCoord_eq, chartDerivation_embedding, pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((sumIndex a J).injective h')), map_zero]

/-- The coefficient of a product of multiples of exact differentials in the ordinary frame. Rows
are the factors, columns the coordinates. With `w i = (g i)⁻¹` in some rows this covers
logarithmic differentials. -/
theorem lineCoeff_wedge (w g : Fin κ ⊕ J → LogField κ c) [DecidableEq J] :
    lineCoeff (ordinaryBasis c a ε) (exteriorPower.ιMulti (LogField κ c) (κ + Fintype.card J)
        fun i => w (coordinateOrder κ J i) • D ℂ (LogField κ c) (g (coordinateOrder κ J i))) =
      (Matrix.of fun i j => w i * chartDerivation c a ε j (g i)).det := by
  let := (logChartEmbedding c a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c a ε
  have : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  refine (topFrame_repr (nonZeroDivisors (LogChartRing a J)) (LogField κ c)
    (logChartIndex a J) _ ()).trans ?_
  rw [topCoeff_ιMulti, ← Matrix.det_submatrix_equiv_self (coordinateOrder κ J)]
  congr 1
  ext i j
  rw [Matrix.of_apply, map_smul, Finsupp.smul_apply, diffBasis_repr_D, logChartIndex_order]
  rfl

/-- The Jacobian formula in the common field. -/
theorem lineCoeff_wedge_D (g : Fin κ ⊕ J → LogField κ c) [DecidableEq J] :
    lineCoeff (ordinaryBasis c a ε) (exteriorPower.ιMulti (LogField κ c) (κ + Fintype.card J)
        fun i => D ℂ (LogField κ c) (g (coordinateOrder κ J i))) =
      (Matrix.of fun i j => chartDerivation c a ε j (g i)).det := by
  have h := lineCoeff_wedge (c := c) (a := a) (ε := ε) (fun _ => 1) g
  simpa only [one_smul, one_mul] using h

/-! ### Logarithmic forms with arbitrary coordinates -/

variable (c) in
/-- The oriented form `ρ du ∧ dy / (f ∏ y)` for arbitrary elements of the common field. The
forms of the charts, and their images under homomorphisms of fields, have this shape. -/
def rationalLogForm (a : Fin (κ + 1)) (ε : J → Bool) (u : Fin (κ + 1) → LogField κ c)
    (y : J → LogField κ c) (f : LogField κ c) : RationalLine κ c :=
  (chartSign a ε / (f * ∏ j, y j)) • exteriorPower.ιMulti (LogField κ c) (κ + Fintype.card J)
    fun i => D ℂ (LogField κ c)
      (Sum.elim (fun i => u (a.succAbove i)) y (coordinateOrder κ J i))

theorem lineCoeff_rationalLogForm (u : Fin (κ + 1) → LogField κ c) (y : J → LogField κ c)
    (f : LogField κ c) [DecidableEq J] :
    lineCoeff (ordinaryBasis c a ε) (rationalLogForm c b δ u y f) =
      logFormCoeff (chartDerivation c a ε) b δ u y f := by
  rw [rationalLogForm, map_smul, lineCoeff_wedge_D, smul_eq_mul]
  rfl

/-- The same form with logarithmic differentials in the fibre directions. -/
theorem rationalLogForm_eq_dlog (u : Fin (κ + 1) → LogField κ c) (y : J → LogField κ c)
    (f : LogField κ c) (hy : ∀ j, y j ≠ 0) :
    rationalLogForm c a ε u y f = (chartSign a ε / f) •
      exteriorPower.ιMulti (LogField κ c) (κ + Fintype.card J)
        fun i => logFrame (D ℂ (LogField κ c)) a u y (coordinateOrder κ J i) := by
  classical
  apply (lineCoeff (ordinaryBasis c a ε)).injective
  rw [lineCoeff_rationalLogForm, logFormCoeff_eq _ _ _ _ _ _ hy, map_smul, smul_eq_mul]
  congr 1
  have h (i : Fin κ ⊕ J) : logFrame (D ℂ (LogField κ c)) a u y i =
      Sum.elim (fun _ => 1) (fun j => (y j)⁻¹) i •
        D ℂ (LogField κ c) (Sum.elim (fun i => u (a.succAbove i)) y i) := by
    rcases i with i | j
    · exact (one_smul _ _).symm
    · rfl
  simp only [h]
  rw [lineCoeff_wedge]
  congr 1
  ext i j
  rcases i with i | i
  · exact (one_mul _).symm
  · rfl

variable {F : MvPolynomial (Fin (κ + 1)) ℂ}

theorem embedding_equation :
    logChartEmbedding c a ε (compactEquation a J F) =
      logChartEmbedding c a ε (boundaryBase a F J) *
        ∏ j, logChartEmbedding c a ε (X (Sum.inr j)) := by
  rw [compactEquation, map_mul, map_prod]

/-- The frame of a chart is the oriented form in its coordinates. -/
theorem rationalFrame_eq :
    rationalFrame c a ε F = rationalLogForm c a ε
      (fun r => logChartEmbedding c a ε (logBaseVar a J r))
      (fun j => logChartEmbedding c a ε (X (Sum.inr j)))
      (logChartEmbedding c a ε (boundaryBase a F J)) := by
  rw [rationalFrame, rationalLogForm, embedding_equation, rationalForm]
  congr 2
  funext i
  rw [logChartIndex_order]
  exact congrArg _ (chartCoord_eq _).symm

/-- The determinant of the second chart with respect to the first. -/
theorem lineCoeff_rationalFrame [DecidableEq J] :
    lineCoeff (ordinaryBasis c a ε) (rationalFrame c b δ F) =
      logFormCoeff (chartDerivation c a ε) b δ
        (fun r => logChartEmbedding c b δ (logBaseVar b J r))
        (fun j => logChartEmbedding c b δ (X (Sum.inr j)))
        (logChartEmbedding c b δ (boundaryBase b F J)) := by
  rw [rationalFrame_eq, lineCoeff_rationalLogForm]

/-! ### Coefficients of sections -/

variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)

/-- The logarithmic coefficient `h` of a section and its coefficient `z` in the ordinary frame
satisfy `h = ρ ^ j B ^ j z`. -/
theorem logCoeff_ordinary (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) =
      chartSign a ε ^ j * logChartEmbedding c a ε (compactEquation a J F) ^ j *
        tensorCoeff (ordinaryBasis c a ε) j (logRational c hF hS hℓ j ⊤ s) := by
  rw [logCoeff_spec, mul_assoc, equation_mul_tensorCoeff hF hS hℓ, ← mul_assoc, ← mul_pow,
    chartSign_mul_self, one_pow, one_mul]

/-- A rational tensor whose ordinary coefficients satisfy the pole condition on every chart is
the rational element of a unique global section. -/
theorem existsUnique_logRational (j : ℕ) (t : ⨂[LogField κ c]^j (RationalLine κ c))
    (h : ∀ (a : Fin (κ + 1)) (ε : J → Bool), logChartEmbedding c a ε (compactEquation a J F) ^ j *
      tensorCoeff (ordinaryBasis c a ε) j t ∈ Set.range (logChartEmbedding c a ε)) :
    ∃! s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤), logRational c hF hS hℓ j ⊤ s = t := by
  obtain ⟨s, hs⟩ := (mem_range_logRational_top_iff hF hS hℓ j t).mpr h
  exact ⟨s, hs, fun s' hs' => logRational_injective hF hS hℓ j (hs'.trans hs.symm)⟩

/-- When `κ + 1 ≤ ℓ` the transition function is a power with natural exponent. -/
theorem logCoeff_change_nat (hn : κ + 1 ≤ ℓ) (j : ℕ)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) =
      logChartEmbedding c a ε (logBaseVar a J b) ^ (j * (ℓ - (κ + 1))) *
        logChartEmbedding c b δ (logCoeff c b δ hF hS hℓ j s) := by
  rw [logCoeff_change (b := b) (δ := δ) hF hS hℓ, ← Nat.cast_sub hn, zpow_natCast, ← pow_mul,
    mul_comm j]

/-! ### Exponent one -/

variable (c) in
/-- The rational top form of a section of the logarithmic canonical sheaf. -/
def lineRational (W : (compactProduct κ c).left.Opens) [Nonempty W] :
    Γ(logCanonicalSheaf c hF, W) →ₗ[ℂ] RationalLine κ c :=
  { (logFrames c hF hS hℓ).rational W with
    map_smul' := fun r s => by
      refine ((logFrames c hF hS hℓ).rational W).map_smulₛₗ (algebraMap ℂ _ r) s |>.trans ?_
      rw [const_field]
      exact algebraMap_smul _ r _ }

variable {W : (compactProduct κ c).left.Opens}

theorem lineRational_injective [Nonempty W] : Function.Injective (lineRational c hF hS hℓ W) :=
  (logFrames c hF hS hℓ).rational_injective W

/-- The line and its first tensor power have the same rational elements. -/
theorem logRational_one [Nonempty W] (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, W)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c hF hS hℓ 1 W s) =
      lineRational c hF hS hℓ W ((λ_ (logCanonicalSheaf c hF)).hom.app W s) :=
  (logFrames c hF hS hℓ).rational_pow_one s

/-- A rational top form is a global section of the logarithmic canonical sheaf exactly when its
coefficient `z` satisfies `B z ∈ A` on every chart. -/
theorem mem_range_lineRational_iff (t : RationalLine κ c) :
    t ∈ Set.range (lineRational c hF hS hℓ ⊤) ↔ ∀ (a : Fin (κ + 1)) (ε : J → Bool),
      logChartEmbedding c a ε (compactEquation a J F) * lineCoeff (ordinaryBasis c a ε) t ∈
        Set.range (logChartEmbedding c a ε) := by
  refine ((logFrames c hF hS hℓ).mem_range_pow_one (O := ⊤) t).trans
    ((mem_range_logRational_top_iff hF hS hℓ 1 _).trans ?_)
  refine forall_congr' fun a => forall_congr' fun ε => ?_
  rw [pow_one, tensorCoeff_one_tprod]

/-! ### The interior -/

theorem chartSec_isUnit (hW : W ≤ chartOpen c a ε) (p : LogChartRing a J)
    (h : ∀ y, chartLift hW y ∈ PrimeSpectrum.basicOpen p) : IsUnit (chartSec hW p) := by
  let r := (chartLift hW).appTop ((Scheme.ΓSpecIso (.of (LogChartRing a J))).inv p)
  have hb : W.toScheme.basicOpen r = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top, eq_top_iff]
    intro y _
    change chartLift hW y ∈ (Spec (.of (LogChartRing a J))).basicOpen _
    rw [basicOpen_eq_of_affine (R := .of (LogChartRing a J))]
    exact h y
  have hr : IsUnit r := RingedSpace.isUnit_of_isUnit_germ W.toScheme.toRingedSpace ⊤ r
    fun y hy => (W.toScheme.mem_basicOpen r y hy).mp (hb.symm ▸ hy)
  exact hr.map W.topIso.hom.hom

/-- The boundary equation is invertible on the interior. -/
theorem equation_isUnit (hW : W ≤ chartOpen c a ε) (hI : W ≤ atlasInterior c hF) :
    IsUnit (chartSec hW (compactEquation a J F)) := by
  refine chartSec_isUnit hW _ fun y => ?_
  rw [← compactSpecChart_interior a c hF ε]
  change (chartLift hW ≫ compactSpecChart a c ε) y ∈ atlasInterior c hF
  rw [chartLift_fac]
  exact hI y.2

/-- On an open subset of the interior of a chart, sections are the rational tensors with regular
ordinary coefficient. -/
theorem mem_range_logRational_interior (j : ℕ) [Nonempty W] (hW : W ≤ chartOpen c a ε)
    (hI : W ≤ atlasInterior c hF) (t : ⨂[LogField κ c]^j (RationalLine κ c)) :
    t ∈ Set.range (logRational c hF hS hℓ j W) ↔ tensorCoeff (ordinaryBasis c a ε) j t ∈
      Set.range (algebraMap Γ((compactProduct κ c).left, W) (LogField κ c)) := by
  rw [mem_range_logRational_iff hF hS hℓ j hW]
  let f : Γ((compactProduct κ c).left, W) →+* LogField κ c := algebraMap _ _
  obtain ⟨u, hu⟩ := (equation_isUnit hF hW hI).pow j
  have hf : f u = logChartEmbedding c a ε (compactEquation a J F) ^ j := by
    rw [hu, map_pow]
    exact congrArg (· ^ j) (chartSec_field hW _)
  rw [← hf]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨↑u⁻¹ * r, (map_mul f _ _).trans ?_⟩
    rw [show f r = _ from hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨r, hr⟩
    exact ⟨u * r, (map_mul f _ _).trans (congrArg (f u * ·) hr)⟩

/-! ### Global sections and compatible families -/

variable (c) in
/-- Families of functions on the charts with the transition functions of `θ ^⊗ j`, where `θ`
changes by the power `d` of the base ratio. -/
def logFamilies (d : ℤ) (j : ℕ) :
    Submodule ℂ (∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J) where
  carrier := {h | ∀ a ε b δ, logChartEmbedding c a ε (h a ε) =
    (logChartEmbedding c a ε (logBaseVar a J b) ^ d) ^ j * logChartEmbedding c b δ (h b δ)}
  zero_mem' a ε b δ := by simp
  add_mem' {h k} hh hk a ε b δ := by
    simp only [Pi.add_apply, map_add, mul_add]
    rw [hh a ε b δ, hk a ε b δ]
  smul_mem' r h hh a ε b δ := by
    simp only [Pi.smul_apply, smul_eq_C_mul, map_mul, logChartEmbedding_C]
    rw [hh a ε b δ, mul_left_comm]

theorem mem_logFamilies {d : ℤ} {j : ℕ} {h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} :
    h ∈ logFamilies c d j ↔ ∀ a ε b δ, logChartEmbedding c a ε (h a ε) =
      (logChartEmbedding c a ε (logBaseVar a J b) ^ d) ^ j * logChartEmbedding c b δ (h b δ) :=
  Iff.rfl

theorem logFamilies_mul {d : ℤ} {i j : ℕ}
    {h k : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} (hh : h ∈ logFamilies c d i)
    (hk : k ∈ logFamilies c d j) : (fun a ε => h a ε * k a ε) ∈ logFamilies c d (i + j) := by
  intro a ε b δ
  rw [map_mul, map_mul, hh a ε b δ, hk a ε b δ, pow_add]
  ring

variable (c) in
/-- Global sections of `ω(E) ^⊗ j` are the compatible families of coefficients. -/
def logSectionsEquiv (j : ℕ) : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤) ≃ₗ[ℂ]
    logFamilies (κ := κ) c ((ℓ : ℤ) - (κ + 1 : ℕ)) j :=
  .ofBijective
    ((LinearMap.pi fun a => LinearMap.pi fun ε => logCoeff c a ε hF hS hℓ j).codRestrict _
      fun s a ε b δ => logCoeff_change hF hS hℓ j s) (by
    constructor
    · intro s t h
      have hc := congrArg Subtype.val h
      obtain ⟨_, _, hu⟩ := existsUnique_section hF hS hℓ j
        (fun a ε => logCoeff c a ε hF hS hℓ j t) fun a ε b δ => logCoeff_change hF hS hℓ j t
      exact (hu s fun a ε => congrFun (congrFun hc a) ε).trans (hu t fun _ _ => rfl).symm
    · intro h
      obtain ⟨s, hs, _⟩ := existsUnique_section hF hS hℓ j h.1 h.2
      exact ⟨s, Subtype.ext (funext fun a => funext fun ε => hs a ε)⟩)

@[simp] theorem logSectionsEquiv_apply (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤))
    (a : Fin (κ + 1)) (ε : J → Bool) :
    (logSectionsEquiv c hF hS hℓ j s).1 a ε = logCoeff c a ε hF hS hℓ j s := rfl

@[simp] theorem logCoeff_symm (j : ℕ) (h : logFamilies (κ := κ) c ((ℓ : ℤ) - (κ + 1 : ℕ)) j) :
    logCoeff c a ε hF hS hℓ j ((logSectionsEquiv c hF hS hℓ j).symm h) = h.1 a ε :=
  congrArg (fun k => k.1 a ε) ((logSectionsEquiv c hF hS hℓ j).apply_symm_apply h)

/-! ### Values at ring-valued points -/

section Values

variable {S : Type} [CommRing S] {φ : LogChartRing a J →+* S} {ψ : LogChartRing b J →+* S}

/-- The transition equation at every ring-valued point of two charts. -/
theorem logFamilies_agree {d : ℤ} {j : ℕ}
    {h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} (hh : h ∈ logFamilies c d j)
    (hA : ChartAgree c a ε b δ φ ψ) :
    φ (h a ε) = (((hA.unit ^ d) ^ j : Sˣ) : S) * ψ (h b δ) := by
  let O := LogOverlapRing a ε b δ
  let hO := overlapSecond_agree c a ε b δ
  let f : O →+* S := IsLocalization.Away.lift (logOverlapDen a ε b δ) hA.den_isUnit
  have hf : f.comp (algebraMap (LogChartRing a J) O) = φ :=
    IsLocalization.Away.lift_comp _ _
  have hA' := hO.comp f
  rw [hf] at hA'
  have hg : f.comp (overlapSecond c a ε b δ) = ψ := hA'.unique hA
  have key : algebraMap (LogChartRing a J) O (h a ε) =
      (((hO.unit ^ d) ^ j : Oˣ) : O) * overlapSecond c a ε b δ (h b δ) := by
    apply overlapEmbedding_injective c a ε b δ
    let k := overlapEmbedding c a ε b δ
    have hu : ((Units.map k.toMonoidHom hO.unit : (LogField κ c)ˣ) : LogField κ c) =
        logChartEmbedding c a ε (logBaseVar a J b) :=
      (congrArg k hO.unit_val).trans (overlapEmbedding_algebraMap c a ε b δ _)
    have hp : k (((hO.unit ^ d) ^ j : Oˣ) : O) =
        (logChartEmbedding c a ε (logBaseVar a J b) ^ d) ^ j := by
      change ((Units.map k.toMonoidHom ((hO.unit ^ d) ^ j) : (LogField κ c)ˣ) : LogField κ c) = _
      rw [map_pow, map_zpow, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hu]
    rw [map_mul, hp, overlapEmbedding_algebraMap, overlapEmbedding_second]
    exact hh a ε b δ
  have hu : Units.map f.toMonoidHom hO.unit = hA.unit := Units.ext (by
    rw [hA.unit_val, ← hf]
    exact congrArg f hO.unit_val)
  have hp : f (((hO.unit ^ d) ^ j : Oˣ) : O) = (((hA.unit ^ d) ^ j : Sˣ) : S) := by
    rw [← hu, ← map_zpow, ← map_pow]
    rfl
  exact (RingHom.congr_fun hf _).symm.trans ((congrArg f key).trans ((map_mul f _ _).trans
    (congrArg₂ (· * ·) hp (RingHom.congr_fun hg _))))

omit [Fintype J] in
/-- Two charts with the same base chart agree at a point exactly when the base coordinates are
equal and every fibre coordinate is equal or inverse. -/
theorem chartAgree_same_base {φ ψ : LogChartRing a J →+* S} :
    ChartAgree c a ε a δ φ ψ ↔ (∀ r, φ (C r) = ψ (C r)) ∧
      (∀ i, φ (X (Sum.inl i)) = ψ (X (Sum.inl i))) ∧
      ∀ j, if ε j = δ j then φ (X (Sum.inr j)) = ψ (X (Sum.inr j))
        else φ (X (Sum.inr j)) * ψ (X (Sum.inr j)) = 1 := by
  constructor
  · intro h
    have hu : h.unit = 1 := Units.ext (by rw [h.unit_val, logBaseVar_self, map_one, Units.val_one])
    refine ⟨h.const, fun i => ?_, fun j => ?_⟩
    · have := h.base i.val
      rwa [hu, Units.val_one, one_mul, logBaseVar_ne] at this
    · split
      next hj =>
        have := h.fibre_same hj
        rwa [hu, one_zpow, Units.val_one, one_mul] at this
      next hj =>
        have := h.fibre_opposite hj
        rwa [hu, one_zpow, Units.val_one, one_mul] at this
  · rintro ⟨hC, hb, hf⟩
    refine ⟨hC, 1, fun i => ?_, fun j => ?_⟩
    · rw [Units.val_one, one_mul]
      by_cases hi : i = a
      · rw [hi, logBaseVar_self, map_one, map_one]
      · rw [logBaseVar_ne a ⟨i, hi⟩]
        exact hb ⟨i, hi⟩
    · simp only [one_zpow, Units.val_one, one_mul]
      exact hf j

/-- Reversing fibre directions over a fixed base chart does not change the coefficient. In
particular this applies to the reversal of a single direction. -/
theorem logFamilies_reverse {d : ℤ} {j : ℕ}
    {h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} (hh : h ∈ logFamilies c d j)
    {φ ψ : LogChartRing a J →+* S} (hC : ∀ r, φ (C r) = ψ (C r))
    (hb : ∀ i, φ (X (Sum.inl i)) = ψ (X (Sum.inl i)))
    (hf : ∀ j, if ε j = δ j then φ (X (Sum.inr j)) = ψ (X (Sum.inr j))
      else φ (X (Sum.inr j)) * ψ (X (Sum.inr j)) = 1) : φ (h a ε) = ψ (h a δ) := by
  have hA : ChartAgree c a ε a δ φ ψ := chartAgree_same_base.mpr ⟨hC, hb, hf⟩
  have hu : hA.unit = 1 := Units.ext (by rw [hA.unit_val, logBaseVar_self, map_one, Units.val_one])
  rw [logFamilies_agree hh hA, hu, one_zpow, one_pow, Units.val_one, one_mul]

/-- The ratio of the values of two sections at a point does not depend on the chart. -/
theorem logFamilies_ratio {d : ℤ} {j : ℕ}
    {h k : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J} (hh : h ∈ logFamilies c d j)
    (hk : k ∈ logFamilies c d j) (hA : ChartAgree c a ε b δ φ ψ) :
    φ (h a ε) * ψ (k b δ) = φ (k a ε) * ψ (h b δ) := by
  rw [logFamilies_agree hh hA, logFamilies_agree hk hA]
  ring

end Values

/-- The pullback of a global section along a morphism is, on the inverse image of a chart, the
pullback of its coefficient times the pullback of the frame. In particular this evaluates
sections at the points of the interior. -/
theorem pullback_logSection {T : Scheme.{0}} (f : T ⟶ (compactProduct κ c).left) (j : ℕ)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    pullbackSection f (modRes (le_top : chartOpen c a ε ≤ ⊤) s) =
      f.app (chartOpen c a ε) (chartSec le_rfl (logCoeff c a ε hF hS hℓ j s)) •
        pullbackSection f (powSection (logFrameSection c a ε hF hS hℓ) j) := by
  rw [← logCoeff_smul (a := a) (ε := ε) hF hS hℓ, pullbackSection_smul]

theorem pullback_logFrame_isFrame {T : Scheme.{0}} (f : T ⟶ (compactProduct κ c).left) (j : ℕ) :
    IsFrame (pullbackSection f (powSection (logFrameSection c a ε hF hS hℓ) j)) :=
  ((logFrameSection_isFrame hF hS hℓ).pow j).pullback f

end Frame

end LaurentCancellation
