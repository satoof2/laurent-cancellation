module

public import LaurentCancellation.LogInteriorMap
public import LaurentCancellation.LogTopTransport
public import LaurentCancellation.LogPivotPole
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Transport of logarithmic top forms between two compact products

Let `σ : K₂ ≃ₐ[ℂ] K₁` be an isomorphism of the common fields of two compact products. Over a
valuation ring of `K₁` one chart of the second product has coordinates in the ring, compatibly with
`σ`. In such a chart the coefficient of the image of a logarithmic form is a Jacobian over the
boundary equation, hence it has at most a simple pole at a prime of a source chart. It is regular
if the boundary equation of the second product is a unit.

When `σ` comes from an isomorphism `f` of the interiors, the second case applies to every prime
which does not divide the boundary equation of the source chart. Removing the denominators prime by
prime shows that the image of a global section of the logarithmic canonical sheaf is again the
rational form of a global section. The same statement for the inverse of `f` gives an equivalence.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory
open ChartValuation
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ}
variable (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁)

/-! ### Charts of the second model over a valuation ring -/

section Lift
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra R (LogField κ c₁)]
variable {σ} {b : Fin (κ + 1)} {δ : J₂ → Bool} {ψ : LogChartRing b J₂ →ₐ[ℂ] R}

/-- A lift determines the complex structure of the common field over the local ring. -/
theorem LogLift.isScalarTower (hψ : LogLift σ b δ ψ) : IsScalarTower ℂ R (LogField κ c₁) :=
  .of_algebraMap_eq fun r => by
    have h := hψ (C r)
    rw [logChartEmbedding_C, σ.commutes, ← algebraMap_eq, ψ.commutes] at h
    exact h.symm

/-- Nonzero functions on the target chart have nonzero values in the local ring. -/
theorem LogLift.ne_zero (hψ : LogLift σ b δ ψ) {p : LogChartRing b J₂} (hp : p ≠ 0) :
    ψ p ≠ 0 := by
  intro h
  have he := hψ p
  rw [h, map_zero] at he
  exact (map_ne_zero_iff _ σ.injective).mpr
    ((map_ne_zero_iff _ (logChartEmbedding_injective c₂ b δ)).mpr hp) he.symm

/-- It suffices to check a lift on the coordinates. -/
theorem logLift_of_coord [IsScalarTower ℂ R (LogField κ c₁)]
    (h : ∀ i, algebraMap R (LogField κ c₁) (ψ (X i)) = σ (logChartEmbedding c₂ b δ (X i))) :
    LogLift σ b δ ψ := by
  have he : (IsScalarTower.toAlgHom ℂ R (LogField κ c₁)).comp ψ =
      (σ : LogField κ c₂ →ₐ[ℂ] LogField κ c₁).comp (logChartAlgHom c₂ b δ) :=
    MvPolynomial.algHom_ext h
  exact fun p => DFunLike.congr_fun he p

variable (σ R) in
/-- Every valuation ring of the first common field lies over a chart of the second model. No
geometric origin of `σ` is needed. -/
theorem exists_logLift_of_valuationRing [IsDomain R] [ValuationRing R]
    [IsFractionRing R (LogField κ c₁)] [IsScalarTower ℂ R (LogField κ c₁)] :
    ∃ (b : Fin (κ + 1)) (δ : J₂ → Bool) (ψ : LogChartRing b J₂ →ₐ[ℂ] R), LogLift σ b δ ψ := by
  let ε₀ : J₂ → Bool := fun _ => false
  have hn {b : Fin (κ + 1)} {p : LogChartRing b J₂} (hp : p ≠ 0) :
      σ (logChartEmbedding c₂ b ε₀ p) ≠ 0 :=
    (map_ne_zero_iff _ σ.injective).mpr
      ((map_ne_zero_iff _ (logChartEmbedding_injective c₂ b ε₀)).mpr hp)
  obtain ⟨b, δ, ψ, hb, hbase, hfib⟩ := choose_target (J := J₂) R
    (fun i => σ (logChartEmbedding c₂ 0 ε₀ (logBaseVar 0 J₂ i)))
    ⟨0, hn (logBaseVar_ne_zero 0 0)⟩
    (fun b j => σ (logChartEmbedding c₂ b ε₀ (X (Sum.inr j)))) fun b j => hn (X_ne_zero _)
  refine ⟨b, δ, ψ, logLift_of_coord ?_⟩
  rintro (i | j)
  · have h := logChartEmbedding_agree c₂ 0 ε₀ b δ
    have hi := h.base i.val
    rw [h.unit_val, logBaseVar_ne] at hi
    rw [hbase, hi, map_mul, mul_div_cancel_left₀ _ hb]
  · have h := (chartAgree_same_base.mp (logChartEmbedding_agree c₂ b ε₀ b δ)).2.2 j
    rw [(hfib j).2]
    cases hj : δ j with
    | false =>
      rw [ite_eq_left (show ε₀ j = δ j from hj.symm)] at h
      simp [h]
    | true =>
      rw [ite_eq_right (show ε₀ j ≠ δ j by simp [ε₀, hj])] at h
      simp only [ite_true]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← map_mul, h, map_one]

end Lift

/-! ### The coefficient in a lifted chart -/

section Coefficient

/-- The variables of a target chart, numbered by the rows of the transported determinant. -/
def targetIndex (b : Fin (κ + 1)) :
    Fin (κ + Fintype.card J₁) ≃ {i : Fin (κ + 1) // i ≠ b} ⊕ J₂ :=
  (finCongr (logField_degree_eq σ).symm).trans ((coordinateOrder κ J₂).trans (sumIndex b J₂))

theorem targetIndex_apply (b : Fin (κ + 1)) (i : Fin (κ + Fintype.card J₁)) :
    targetIndex σ b i = sumIndex b J₂ (targetRow σ i) := rfl

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra R (LogField κ c₁)]
variable {σ} {b : Fin (κ + 1)} {δ : J₂ → Bool} {ψ : LogChartRing b J₂ →ₐ[ℂ] R}

/-- The coefficient of the image of `h θ₂` in the ordinary frame of a source chart, with all
target functions evaluated in the local ring. -/
theorem LogLift.lineCoeff_transport (hψ : LogLift σ b δ ψ) (a : Fin (κ + 1)) (ε : J₁ → Bool)
    (F : MvPolynomial (Fin (κ + 1)) ℂ) (h : LogChartRing b J₂) :
    lineCoeff (ordinaryBasis c₁ a ε)
        (lineTransport σ (logChartEmbedding c₂ b δ h • rationalFrame c₂ b δ F)) =
      algebraMap R (LogField κ c₁)
          ((-1) ^ ((b : ℕ) + (Finset.univ.filter fun j => δ j = true).card) * ψ h) /
        algebraMap R (LogField κ c₁) (ψ (boundaryBase b F J₂ * ∏ r : J₂, X (Sum.inr r))) *
        (Matrix.of fun i j => chartDerivation c₁ a ε (coordinateOrder κ J₁ j)
          (algebraMap R (LogField κ c₁) (ψ (X (targetIndex σ b i))))).det := by
  rw [lineTransport_smul, map_smul, lineCoeff_transport_frame, smul_eq_mul, chartSign_eq, map_mul,
    hψ h, hψ, ← compactEquation, map_pow, map_neg, map_one, ← mul_assoc, ← mul_div_assoc,
    mul_comm (σ _)]
  congr 3
  ext i j
  rw [hψ, chartCoord_eq, targetIndex_apply]

end Coefficient

/-! ### Poles at the primes of a source chart -/

section Poles
variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable {σ} {a : Fin (κ + 1)} {ε : J₁ → Bool} {t : LogChartRing a J₁}
variable {P : Ideal (LogChartRing a J₁)} [P.IsPrime]
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra (LogChartRing a J₁) R]
  [IsLocalization.AtPrime R P] [Algebra R (LogField κ c₁)]
variable {b : Fin (κ + 1)} {δ : J₂ → Bool} {ψ : LogChartRing b J₂ →ₐ[ℂ] R}

/-- If the boundary equation of the target chart is a unit, the coefficient is regular. -/
theorem LogLift.regularAt_of_isUnit (hψ : LogLift σ b δ ψ) (hP : P = Ideal.span {t})
    (hR : ∀ p, algebraMap R (LogField κ c₁) (algebraMap (LogChartRing a J₁) R p) =
      logChartEmbedding c₁ a ε p)
    (hu : IsUnit (ψ (compactEquation b J₂ F))) (h : LogChartRing b J₂) :
    letI := (logChartEmbedding c₁ a ε).toAlgebra
    RegularAt t (lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport σ (logChartEmbedding c₂ b δ h • rationalFrame c₂ b δ F))) := by
  let := (logChartEmbedding c₁ a ε).toAlgebra
  have : IsScalarTower (LogChartRing a J₁) R (LogField κ c₁) :=
    .of_algebraMap_eq fun p => (hR p).symm
  rw [hψ.lineCoeff_transport a ε F h]
  exact regularAt_target_frame_interior b F hP
    (fun j => chartDerivation c₁ a ε (coordinateOrder κ J₁ j))
    (fun j p => ⟨_, (chartDerivation_embedding (coordinateOrder κ J₁ j) p).symm⟩)
    (targetIndex σ b) ψ hu _

/-- In any lifted chart the coefficient has at most a simple pole. -/
theorem LogLift.regularAt_mul [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsFractionRing R (LogField κ c₁)] (hψ : LogLift σ b δ ψ)
    (hF : F.IsHomogeneous ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)
    (ht : Prime t) (hP : P = Ideal.span {t})
    (hR : ∀ p, algebraMap R (LogField κ c₁) (algebraMap (LogChartRing a J₁) R p) =
      logChartEmbedding c₁ a ε p) (h : LogChartRing b J₂) :
    letI := (logChartEmbedding c₁ a ε).toAlgebra
    RegularAt t (logChartEmbedding c₁ a ε t * lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport σ (logChartEmbedding c₂ b δ h • rationalFrame c₂ b δ F))) := by
  let := (logChartEmbedding c₁ a ε).toAlgebra
  have : IsScalarTower (LogChartRing a J₁) R (LogField κ c₁) :=
    .of_algebraMap_eq fun p => (hR p).symm
  have := hψ.isScalarTower
  rw [hψ.lineCoeff_transport a ε F h]
  exact regularAt_target_frame b F hS hF hℓ ht hP
    (fun j => chartDerivation c₁ a ε (coordinateOrder κ J₁ j))
    (fun j p => ⟨_, (chartDerivation_embedding (coordinateOrder κ J₁ j) p).symm⟩)
    (targetIndex σ b) ψ
    (hψ.ne_zero (left_ne_zero_of_mul (compactEquation_ne_zero (J := J₂) b hS hF hℓ)))
    (fun r => hψ.ne_zero (X_ne_zero _)) _

end Poles

/-! ### Sections of the second model -/

section Sections
variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)
attribute [local instance] compactOver sectionsAlgebra sectionsModule

/-- In the first tensor power a section is its logarithmic coefficient times the frame, on every
chart. -/
theorem logRational_one_eq {J : Type} [Fintype J] {c : J → ℤ} (b : Fin (κ + 1)) (δ : J → Bool)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c hF hS hℓ 1 ⊤ s) =
      logChartEmbedding c b δ (logCoeff c b δ hF hS hℓ 1 s) • rationalFrame c b δ F := by
  rw [logRational_eq (a := b) (ε := δ) hF hS hℓ, map_smul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- Sections of the sheaf and of its first tensor power have the same rational forms. -/
theorem mem_range_lineRational_iff_one {J : Type} [Fintype J] {c : J → ℤ} (t : RationalLine κ c) :
    t ∈ Set.range (lineRational c hF hS hℓ ⊤) ↔
      ∃ s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤),
        PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c hF hS hℓ 1 ⊤ s) = t := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨s', rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((λ_ (logCanonicalSheaf c hF)).hom.app ⊤)).2 s
    exact ⟨s', logRational_one hF hS hℓ s'⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, (logRational_one hF hS hℓ s).symm⟩

/-- At every prime of a source chart the image of a section has at most a simple pole. This holds
for every isomorphism of the common fields. -/
theorem regularAt_transport_boundary (a : Fin (κ + 1)) (ε : J₁ → Bool) {t : LogChartRing a J₁}
    (ht : Prime t) (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    letI := (logChartEmbedding c₁ a ε).toAlgebra
    RegularAt t (logChartEmbedding c₁ a ε t * lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport σ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
        (logRational c₂ hF hS hℓ 1 ⊤ s)))) := by
  have hp : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  let P := Ideal.span {t}
  let R := Localization.AtPrime P
  let := (logLocalEmbedding c₁ a ε P).toAlgebra
  have hR (p) : algebraMap R (LogField κ c₁) (algebraMap (LogChartRing a J₁) R p) =
      logChartEmbedding c₁ a ε p := logLocalEmbedding_algebraMap c₁ a ε P p
  have : IsFractionRing R (LogField κ c₁) := logLocalEmbedding_isFractionRing c₁ a ε P
  have : IsDomain R := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have : IsDiscreteValuationRing R := dvr_at_prime (P := P) ht rfl
  have : IsScalarTower ℂ R (LogField κ c₁) := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply ℂ (LogChartRing a J₁) R, hR]
    exact (logChartEmbedding_C c₁ a ε r).symm
  obtain ⟨b, δ, ψ, hψ⟩ := exists_logLift_of_valuationRing σ R
  rw [logRational_one_eq hF hS hℓ b δ]
  exact hψ.regularAt_mul hF hS hℓ ht rfl hR _

variable [IsIntegral (bundleProduct hF c₁).left] [IsIntegral (bundleProduct hF c₂).left]
variable (f : (bundleProduct hF c₁).left ≅ (bundleProduct hF c₂).left)
variable (hf : f.hom ≫ bundleToSpecComplex c₂ hF = bundleToSpecComplex c₁ hF)

/-- At a prime off the boundary the image of a section under an isomorphism of the interiors is
regular. -/
theorem regularAt_transport_interior (a : Fin (κ + 1)) (ε : J₁ → Bool) {t : LogChartRing a J₁}
    (ht : Prime t) (hB : ¬ t ∣ compactEquation a J₁ F)
    (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    letI := (logChartEmbedding c₁ a ε).toAlgebra
    RegularAt t (lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport (logInteriorEquiv f hf) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
        (logRational c₂ hF hS hℓ 1 ⊤ s)))) := by
  have hp : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  let := (logLocalEmbedding c₁ a ε (Ideal.span {t})).toAlgebra
  obtain ⟨b, δ, ψ, hψ, hu⟩ := exists_logLift_localization a ε f hf hB
  rw [logRational_one_eq hF hS hℓ b δ]
  exact hψ.regularAt_of_isUnit rfl (logLocalEmbedding_algebraMap c₁ a ε _) hu _

/-- On every source chart the image of a section satisfies the pole condition `B z ∈ A`. -/
theorem equation_mul_transport_mem (a : Fin (κ + 1)) (ε : J₁ → Bool)
    (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    logChartEmbedding c₁ a ε (compactEquation a J₁ F) * lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport (logInteriorEquiv f hf) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
        (logRational c₂ hF hS hℓ 1 ⊤ s))) ∈ Set.range (logChartEmbedding c₁ a ε) := by
  let := (logChartEmbedding c₁ a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c₁ a ε
  have h := remove_chart_poles (K := LogField κ c₁) (compactEquation a J₁ F)
    (lineCoeff (ordinaryBasis c₁ a ε)
      (lineTransport (logInteriorEquiv f hf) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
        (logRational c₂ hF hS hℓ 1 ⊤ s)))) 1
    (fun t ht hB => regularAt_transport_interior hF hS hℓ f hf a ε ht hB s)
    (fun t ht _ => by
      rw [pow_one]
      exact regularAt_transport_boundary _ hF hS hℓ a ε ht s)
  rw [pow_one] at h
  exact h

/-- The transport along an isomorphism of the interiors sends rational forms of global sections to
rational forms of global sections. -/
theorem lineTransport_mem_range {t : RationalLine κ c₂}
    (ht : t ∈ Set.range (lineRational c₂ hF hS hℓ ⊤)) :
    lineTransport (logInteriorEquiv f hf) t ∈ Set.range (lineRational c₁ hF hS hℓ ⊤) := by
  obtain ⟨s, rfl⟩ := (mem_range_lineRational_iff_one hF hS hℓ t).mp ht
  exact (mem_range_lineRational_iff hF hS hℓ _).mpr fun a ε =>
    equation_mul_transport_mem hF hS hℓ f hf a ε s

/-- The inverse transport also preserves global sections. -/
theorem lineTransport_symm_mem_range {t : RationalLine κ c₁}
    (ht : t ∈ Set.range (lineRational c₁ hF hS hℓ ⊤)) :
    (lineTransport (logInteriorEquiv f hf)).symm t ∈
      Set.range (lineRational c₂ hF hS hℓ ⊤) := by
  rw [lineTransport_symm, ← logInteriorEquiv_symm]
  exact lineTransport_mem_range hF hS hℓ f.symm (bundleIso_symm_complex f hf) ht

/-- A rational form is a global section exactly when its image is. -/
theorem lineTransport_mem_range_iff (t : RationalLine κ c₂) :
    lineTransport (logInteriorEquiv f hf) t ∈ Set.range (lineRational c₁ hF hS hℓ ⊤) ↔
      t ∈ Set.range (lineRational c₂ hF hS hℓ ⊤) :=
  ⟨fun h => by simpa using lineTransport_symm_mem_range hF hS hℓ f hf h,
    lineTransport_mem_range hF hS hℓ f hf⟩

/-- The image of a section of the first tensor power comes from a unique such section. -/
theorem existsUnique_transport_one (s : Γ(sheafPow (logCanonicalSheaf c₂ hF) 1, ⊤)) :
    ∃! s' : Γ(sheafPow (logCanonicalSheaf c₁ hF) 1, ⊤),
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c₁ hF hS hℓ 1 ⊤ s') =
        lineTransport (logInteriorEquiv f hf) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)
          (logRational c₂ hF hS hℓ 1 ⊤ s)) := by
  obtain ⟨s', hs'⟩ := (mem_range_lineRational_iff_one hF hS hℓ _).mp
    (lineTransport_mem_range hF hS hℓ f hf
      ((mem_range_lineRational_iff_one hF hS hℓ _).mpr ⟨s, rfl⟩))
  exact ⟨s', hs', fun s'' hs'' => logRational_injective hF hS hℓ 1
    ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective (hs''.trans hs'.symm))⟩

end Sections
end LaurentCancellation
