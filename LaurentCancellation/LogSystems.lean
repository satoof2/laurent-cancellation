module

public import LaurentCancellation.Compact
public import LaurentCancellation.LogSectionRing
public import LaurentCancellation.LogSystemEquiv
public import LaurentCancellation.LogTrdeg

/-! # The logarithmic canonical ring and the first logarithmic system

Let `F` be a smooth form of degree `ℓ > κ + 1` and let `ω(E)` be the logarithmic canonical sheaf of
the compact product with weights `c`. The sections of all powers `ω(E) ^⊗ j` form a `ℂ`-algebra
under the product of sections. Its map to the polynomial ring in `κ + 1` variables is injective, and
the image contains all forms of degree `ℓ - (κ + 1)`, in particular the powers of the variables.
Hence its transcendence degree is `κ + 1`, and the logarithmic Kodaira dimension is `κ`.

The sections of the first power are linearly equivalent to the forms of degree `ℓ - (κ + 1)`. The
value of a section in the function field is the value of its form at the normalized base coordinates.

For arbitrary line sheaves on the complement of the hypersurface, both statements hold for the
compactification of the product of punctured line bundles given by
`exists_smoothProperCompactification`, with the same weights and the same isomorphism of interiors.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial TopologicalSpace
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra compactOver sectionsAlgebra sectionsModule

variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F)

/-! ### The ring of all logarithmic systems -/

section Ring

variable (hℓ : κ + 1 < ℓ)

variable (c) in
/-- The forms of the sections of all powers of `ω(E)` satisfy the hypotheses for the section
ring. -/
theorem logFormMap_isSectionEmbedding :
    IsSectionEmbedding (ℓ - (κ + 1)) (logFormMap c hF hS (Nat.zero_lt_of_lt hℓ) hℓ.le) :=
  .of_range (Nat.sub_pos_of_lt hℓ) (logFormMap_injective hF hS _ _) (logFormMap_range hF hS _ _)
    (logFormMap_one hF hS _ _) fun _ _ => logFormMap_mul hF hS _ _

variable (c) in
/-- The logarithmic canonical ring `⨁ j, Γ(ω(E) ^⊗ j)`, with the product of sections. -/
@[reducible] def logRing : CommRing (SectionSum (logCanonicalSheaf c hF)) :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).commRing

variable (c) in
/-- The complex algebra structure of the logarithmic canonical ring. -/
@[reducible] def logRingAlgebra : letI := logRing c hF hS hℓ
    Algebra ℂ (SectionSum (logCanonicalSheaf c hF)) :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).algebra

variable (c) in
/-- The homomorphism from the logarithmic canonical ring to the polynomial ring. -/
def logRingHom : letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
    SectionSum (logCanonicalSheaf c hF) →ₐ[ℂ] MvPolynomial (Fin (κ + 1)) ℂ :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).algHom

theorem logRingHom_single (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    (letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
     logRingHom c hF hS hℓ (SectionSum.single _ j s)) =
      (logFormEquiv c hF hS (Nat.zero_lt_of_lt hℓ) hℓ.le j s).val :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).algHom_single j s

theorem logRingHom_injective : letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
    Function.Injective (logRingHom c hF hS hℓ) :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).algHom_injective

/-- Every form of degree `ℓ - (κ + 1)` comes from the logarithmic canonical ring. -/
theorem mem_range_logRingHom {P : MvPolynomial (Fin (κ + 1)) ℂ}
    (hP : P.IsHomogeneous (ℓ - (κ + 1))) :
    letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
    P ∈ (logRingHom c hF hS hℓ).range :=
  (logFormMap_isSectionEmbedding c hF hS hℓ).mem_range_of_mem
    (by rw [logFormMap_range, one_mul]) hP

variable (c) in
/-- The logarithmic canonical ring has transcendence degree `κ + 1`. -/
theorem trdeg_logRing : letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
    Algebra.trdeg ℂ (SectionSum (logCanonicalSheaf c hF)) = ↑(κ + 1 : ℕ) :=
  letI := logRing c hF hS hℓ
  letI := logRingAlgebra c hF hS hℓ
  trdeg_of_injective_pure_powers (logRingHom c hF hS hℓ) (logRingHom_injective hF hS hℓ)
    (Nat.sub_pos_of_lt hℓ) fun i => mem_range_logRingHom hF hS hℓ (isHomogeneous_X_pow i _)

variable (c) in
/-- The logarithmic Kodaira dimension of the compact pair, as the transcendence degree of the
logarithmic canonical ring minus one. -/
def logKodairaDimension : ℕ :=
  letI := logRing c hF hS hℓ
  letI := logRingAlgebra c hF hS hℓ
  (Algebra.trdeg ℂ (SectionSum (logCanonicalSheaf c hF))).toNat - 1

variable (c) in
/-- The logarithmic Kodaira dimension is `κ`, for every number of fibre directions. -/
theorem logKodairaDimension_eq : logKodairaDimension c hF hS hℓ = κ := by
  rw [logKodairaDimension, trdeg_logRing, Cardinal.toNat_natCast, Nat.add_sub_cancel]

end Ring

/-! ### The first logarithmic system -/

section First

variable (hℓ : 0 < ℓ) (hn : κ + 1 ≤ ℓ) {a : Fin (κ + 1)} {ε : J → Bool}

variable (c) in
/-- The sections of `ω(E) ^⊗ 1` are the forms of degree `ℓ - (κ + 1)`. -/
def firstSystemEquiv : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤) ≃ₗ[ℂ]
    homogeneousSubmodule (Fin (κ + 1)) ℂ (ℓ - (κ + 1)) :=
  (logFormEquiv c hF hS hℓ hn 1).trans (LinearEquiv.ofEq _ _ (by rw [one_mul]))

@[simp] theorem firstSystemEquiv_val (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    (firstSystemEquiv c hF hS hℓ hn s).val = (logFormEquiv c hF hS hℓ hn 1 s).val := rfl

/-- On every chart the coefficient of a section is the dehomogenization of its form. -/
theorem logCoeff_firstSystem (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    logCoeff c a ε hF hS hℓ 1 s =
      rename Sum.inl (dehomogPoly a (firstSystemEquiv c hF hS hℓ hn s).val) :=
  logCoeff_eq_form hF hS hℓ hn 1 s

/-- In the function field the coefficient is the form at the normalized base coordinates. -/
theorem embedding_firstSystem (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ 1 s) =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i))
        (firstSystemEquiv c hF hS hℓ hn s).val :=
  embedding_logCoeff hF hS hℓ hn 1 s

/-- The coefficient of the section of a form in the function field. -/
theorem embedding_firstSystem_symm (P : homogeneousSubmodule (Fin (κ + 1)) ℂ (ℓ - (κ + 1))) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ 1
      ((firstSystemEquiv c hF hS hℓ hn).symm P)) =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i)) P.val := by
  rw [embedding_firstSystem hF hS hℓ hn, LinearEquiv.apply_symm_apply]

/-- The value of a section at every ring-valued point of a chart. -/
theorem map_firstSystem {S : Type} [CommRing S] (φ : LogChartRing a J →+* S)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    φ (logCoeff c a ε hF hS hℓ 1 s) = eval₂Hom (φ.comp C) (fun i => φ (logBaseVar a J i))
      (firstSystemEquiv c hF hS hℓ hn s).val :=
  map_logCoeff hF hS hℓ hn φ 1 s

/-- The rational top form of a section is the value of its form times the logarithmic frame. -/
theorem logRational_firstSystem (a : Fin (κ + 1)) (ε : J → Bool)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) 1, ⊤)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (logRational c hF hS hℓ 1 ⊤ s) =
      aeval (fun i => logChartEmbedding c a ε (logBaseVar a J i))
        (firstSystemEquiv c hF hS hℓ hn s).val • rationalFrame c a ε F := by
  rw [logRational_eq (a := a) (ε := ε), embedding_firstSystem hF hS hℓ hn, map_smul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

end First

/-! ### Products of arbitrary punctured line bundles -/

/-- For arbitrary line sheaves on the complement of the hypersurface, one smooth proper
compactification of the product of their punctured bundles with normal crossings boundary has a
logarithmic canonical ring of transcendence degree `κ + 1` and logarithmic Kodaira dimension `κ`. -/
theorem exists_compactification_logKodairaDimension (hℓ : κ + 1 < ℓ)
    (L : J → (frameBase F).toScheme.Modules) (hL : ∀ j, IsLineSheaf (L j)) :
    ∃ (c : J → ℤ) (e : puncturedLineProduct L hL ≅ atlasInteriorOver c hF),
      (IsProper ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
        Smooth ((compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) ∧
        HasCompactSNCCharts J F (atlasInterior c hF) ∧
        Dense (atlasInterior c hF : Set (compactProduct κ c).left) ∧
        IsOpenImmersion (e.hom.left ≫ (atlasInterior c hF).ι) ∧
        (e.hom.left ≫ (atlasInterior c hF).ι) ≫ (compactProduct κ c).hom =
          (puncturedLineProduct L hL).hom ≫ baseToWhole F) ∧
      (letI := logRing c hF hS hℓ; letI := logRingAlgebra c hF hS hℓ
       Algebra.trdeg ℂ (SectionSum (logCanonicalSheaf c hF)) = ↑(κ + 1 : ℕ)) ∧
      logKodairaDimension c hF hS hℓ = κ := by
  obtain ⟨c, e, h⟩ := exists_smoothProperCompactification hF hS (Nat.zero_lt_of_lt hℓ) L hL
  exact ⟨c, e, h, trdeg_logRing c hF hS hℓ, logKodairaDimension_eq c hF hS hℓ⟩

end LaurentCancellation
