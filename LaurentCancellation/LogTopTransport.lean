module

public import LaurentCancellation.LogFrame

/-!
# Transport of top forms along isomorphisms of function fields

An isomorphism `σ` of `k`-algebras carries `r • dg₁ ∧ ⋯ ∧ dg_N` to
`σ r • d(σ g₁) ∧ ⋯ ∧ d(σ g_N)`. For the function fields of two compact products the numbers of
fibre directions agree, since both are determined by the rank of the differentials. The index types
of the fibre directions need not be the same, so the exterior powers are identified along the
equality of the degrees.

The coefficient of the image of a frame is a determinant with rows and columns in `Fin N`. Rows are
the coordinates of the target chart, columns the derivatives of the source chart, both in the order
`coordinateOrder`, base coordinates first. The sign and the boundary equation of the target chart
are kept.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation

open Module MvPolynomial KaehlerDifferential

section Algebra

variable {k S T U : Type*} [CommRing k] [CommRing S] [CommRing T] [CommRing U]
  [Algebra k S] [Algebra k T] [Algebra k U]

/-! ### Differentials -/

/-- The map of differentials `r • dg ↦ σ r • d(σ g)` of a homomorphism of algebras. -/
def kaehlerMap (σ : S →ₐ[k] T) : Ω[S⁄k] →ₗ[k] Ω[T⁄k] :=
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  (KaehlerDifferential.map k k S T).restrictScalars k

@[simp]
theorem kaehlerMap_D (σ : S →ₐ[k] T) (g : S) : kaehlerMap σ (D k S g) = D k T (σ g) := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  exact KaehlerDifferential.map_D k k S T g

theorem kaehlerMap_smul (σ : S →ₐ[k] T) (r : S) (w : Ω[S⁄k]) :
    kaehlerMap σ (r • w) = σ r • kaehlerMap σ w := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  exact ((KaehlerDifferential.map k k S T).map_smul r w).trans (algebraMap_smul T r _).symm

theorem kaehlerMap_comp (τ : T →ₐ[k] U) (σ : S →ₐ[k] T) (w : Ω[S⁄k]) :
    kaehlerMap τ (kaehlerMap σ w) = kaehlerMap (τ.comp σ) w := by
  have hw : w ∈ Submodule.span S (Set.range (D k S)) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, rfl⟩ := hw
    simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [kaehlerMap_smul, hx, AlgHom.comp_apply]

theorem kaehlerMap_id (w : Ω[S⁄k]) : kaehlerMap (AlgHom.id k S) w = w := by
  have hw : w ∈ Submodule.span S (Set.range (D k S)) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, rfl⟩ := hw
    simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [kaehlerMap_smul, hx, AlgHom.id_apply]

/-- An isomorphism of algebras identifies the differentials, semilinearly. -/
def kaehlerTransport (σ : S ≃ₐ[k] T) : Ω[S⁄k] ≃ₗ[k] Ω[T⁄k] :=
  .ofLinearMap (kaehlerMap σ.toAlgHom) (kaehlerMap σ.symm.toAlgHom)
    (LinearMap.ext fun w => by
      rw [LinearMap.comp_apply, kaehlerMap_comp]
      convert kaehlerMap_id w
      ext x
      exact σ.apply_symm_apply x)
    (LinearMap.ext fun w => by
      rw [LinearMap.comp_apply, kaehlerMap_comp]
      convert kaehlerMap_id w
      ext x
      exact σ.symm_apply_apply x)

@[simp]
theorem kaehlerTransport_D (σ : S ≃ₐ[k] T) (g : S) :
    kaehlerTransport σ (D k S g) = D k T (σ g) :=
  kaehlerMap_D _ g

theorem kaehlerTransport_smul (σ : S ≃ₐ[k] T) (r : S) (w : Ω[S⁄k]) :
    kaehlerTransport σ (r • w) = σ r • kaehlerTransport σ w :=
  kaehlerMap_smul _ r w

theorem kaehlerTransport_symm (σ : S ≃ₐ[k] T) :
    (kaehlerTransport σ).symm = kaehlerTransport σ.symm := rfl

/-- Ordered bases of the differentials of isomorphic algebras have the same length. -/
theorem basis_length_eq {S T : Type} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    [Nontrivial S] [Nontrivial T] (σ : S ≃ₐ[k] T) {m n : ℕ}
    (b : Basis (Fin m) S Ω[S⁄k]) (b' : Basis (Fin n) T Ω[T⁄k]) : m = n := by
  have h := rank_eq_of_equiv_equiv σ (kaehlerTransport σ).toAddEquiv σ.bijective
    (kaehlerTransport_smul σ)
  rw [rank_eq_card_basis b, rank_eq_card_basis b', Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

/-! ### Exterior powers -/

variable {m n p : ℕ}

/-- A property of forms holds if it is additive and holds for multiples of products of exact
differentials. The product may be empty. -/
theorem form_induction {P : ⋀[S]^m Ω[S⁄k] → Prop}
    (wedge : ∀ (r : S) (g : Fin m → S), P (r • exteriorPower.ιMulti S m fun i => D k S (g i)))
    (add : ∀ x y, P x → P y → P (x + y)) (x : ⋀[S]^m Ω[S⁄k]) : P x := by
  have hx : x ∈ Submodule.span S (exteriorPower.ιMulti S m ''
      {f : Fin m → Ω[S⁄k] | Set.range f ⊆ Set.range (D k S)}) := by
    rw [exteriorPower.ιMulti_span_of_span S m _ (span_range_derivation k S)]
    trivial
  suffices H : ∀ r : S, P (r • x) by simpa using H 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    choose g hg using fun i => hv (Set.mem_range_self i)
    obtain rfl : (fun i => D k S (g i)) = v := funext hg
    exact fun r => wedge r g
  | zero => exact fun r => by simpa using wedge 0 0
  | add x y _ _ hx hy => exact fun r => by simpa only [smul_add] using add _ _ (hx r) (hy r)
  | smul s x _ hx => exact fun r => by simpa only [smul_smul] using hx (r * s)

/-- Exterior powers of equal degree. -/
def degreeCast (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h : m = n) :
    (⋀[R]^m M) ≃ₗ[R] ⋀[R]^n M :=
  .ofEq _ _ (by rw [h])

theorem degreeCast_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h : m = n)
    (v : Fin m → M) : degreeCast R h (exteriorPower.ιMulti R m v) =
      exteriorPower.ιMulti R n fun i => v (Fin.cast h.symm i) := by
  subst h
  rfl

/-- The map of forms of a homomorphism of algebras, between equal degrees. -/
def formMap (σ : S →ₐ[k] T) (h : m = n) : (⋀[S]^m Ω[S⁄k]) →ₗ[k] ⋀[T]^n Ω[T⁄k] :=
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  ((degreeCast T h).restrictScalars k).toLinearMap ∘ₗ (topRestrict k S T m).restrictScalars k

theorem formMap_ιMulti (σ : S →ₐ[k] T) (h : m = n) (v : Fin m → Ω[S⁄k]) :
    formMap σ h (exteriorPower.ιMulti S m v) =
      exteriorPower.ιMulti T n fun i => kaehlerMap σ (v (Fin.cast h.symm i)) := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  exact (congrArg (degreeCast T h) (topRestrict_ιMulti k S T m v)).trans (degreeCast_ιMulti h _)

theorem formMap_smul (σ : S →ₐ[k] T) (h : m = n) (r : S) (x : ⋀[S]^m Ω[S⁄k]) :
    formMap σ h (r • x) = σ r • formMap σ h x := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k S T := .of_algebraMap_eq fun r => (σ.commutes r).symm
  have H : topRestrict k S T m (r • x) = σ r • topRestrict k S T m x :=
    ((topRestrict k S T m).map_smul r x).trans (algebraMap_smul T r _).symm
  exact (congrArg (degreeCast T h) H).trans ((degreeCast T h).map_smul _ _)

theorem formMap_comp (τ : T →ₐ[k] U) (σ : S →ₐ[k] T) (h : m = n) (h' : n = p)
    (x : ⋀[S]^m Ω[S⁄k]) :
    formMap τ h' (formMap σ h x) = formMap (τ.comp σ) (h.trans h') x := by
  induction x using form_induction with
  | wedge r g => simp [formMap_smul, formMap_ιMulti]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem formMap_id (h : m = m) (x : ⋀[S]^m Ω[S⁄k]) : formMap (AlgHom.id k S) h x = x := by
  induction x using form_induction with
  | wedge r g => simp [formMap_smul, formMap_ιMulti]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An isomorphism of algebras identifies the forms of equal degrees, semilinearly. -/
def formTransport (σ : S ≃ₐ[k] T) (h : m = n) : (⋀[S]^m Ω[S⁄k]) ≃ₗ[k] ⋀[T]^n Ω[T⁄k] :=
  .ofLinearMap (formMap σ.toAlgHom h) (formMap σ.symm.toAlgHom h.symm)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, formMap_comp]
      convert formMap_id rfl x
      ext y
      exact σ.apply_symm_apply y)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, formMap_comp]
      convert formMap_id rfl x
      ext y
      exact σ.symm_apply_apply y)

theorem formTransport_smul (σ : S ≃ₐ[k] T) (h : m = n) (r : S) (x : ⋀[S]^m Ω[S⁄k]) :
    formTransport σ h (r • x) = σ r • formTransport σ h x :=
  formMap_smul _ h r x

theorem formTransport_ιMulti (σ : S ≃ₐ[k] T) (h : m = n) (v : Fin m → Ω[S⁄k]) :
    formTransport σ h (exteriorPower.ιMulti S m v) =
      exteriorPower.ιMulti T n fun i => kaehlerTransport σ (v (Fin.cast h.symm i)) :=
  formMap_ιMulti _ h v

/-- The image of a product of multiples of exact differentials. -/
theorem formTransport_wedge (σ : S ≃ₐ[k] T) (h : m = n) (w g : Fin m → S) :
    formTransport σ h (exteriorPower.ιMulti S m fun i => w i • D k S (g i)) =
      exteriorPower.ιMulti T n fun i =>
        σ (w (Fin.cast h.symm i)) • D k T (σ (g (Fin.cast h.symm i))) := by
  simp only [formTransport_ιMulti, kaehlerTransport_smul, kaehlerTransport_D]

/-- Reordering the factors multiplies the image by the sign. -/
theorem formTransport_perm (σ : S ≃ₐ[k] T) (h : m = n) (v : Fin m → Ω[S⁄k])
    (π : Equiv.Perm (Fin m)) :
    formTransport σ h (exteriorPower.ιMulti S m fun i => v (π i)) =
      Equiv.Perm.sign π • formTransport σ h (exteriorPower.ιMulti S m v) := by
  have H := (exteriorPower.ιMulti S m).map_perm v π
  refine (congrArg (formTransport σ h) H).trans ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]

theorem formTransport_symm (σ : S ≃ₐ[k] T) (h : m = n) :
    (formTransport σ h).symm = formTransport σ.symm h.symm := rfl

theorem formTransport_trans (σ : S ≃ₐ[k] T) (τ : T ≃ₐ[k] U) (h : m = n) (h' : n = p)
    (x : ⋀[S]^m Ω[S⁄k]) : formTransport τ h' (formTransport σ h x) =
      formTransport (σ.trans τ) (h.trans h') x :=
  formMap_comp _ _ h h' x

end Algebra

/-! ### The rational lines of two compact products -/

section Line

variable {κ : ℕ} {J₁ J₂ J₃ : Type} [Fintype J₁] [Fintype J₂] [Fintype J₃]
  {c₁ : J₁ → ℤ} {c₂ : J₂ → ℤ} {c₃ : J₃ → ℤ}
  {a : Fin (κ + 1)} {ε : J₁ → Bool} {b : Fin (κ + 1)} {δ : J₂ → Bool}

section Basis
variable {J : Type} [Fintype J]

/-- The differentials of the coordinates of a chart, in the common order. -/
def chartDiffBasis (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool) :
    Basis (Fin (κ + Fintype.card J)) (LogField κ c) Ω[LogField κ c⁄ℂ] :=
  letI := (logChartEmbedding c a ε).toAlgebra
  haveI := logChartEmbedding_isFractionRing c a ε
  haveI : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  orderedBasis (nonZeroDivisors (LogChartRing a J)) (LogField κ c) (logChartIndex a J)

end Basis

/-- Compact products with isomorphic function fields have the same dimension. -/
theorem logField_degree_eq (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁) :
    κ + Fintype.card J₂ = κ + Fintype.card J₁ :=
  basis_length_eq σ (chartDiffBasis c₂ 0 fun _ => false) (chartDiffBasis c₁ 0 fun _ => false)

theorem logField_card_eq (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁) :
    Fintype.card J₂ = Fintype.card J₁ :=
  Nat.add_left_cancel (logField_degree_eq σ)

/-- The transport `T_σ` of rational top forms. -/
def lineTransport (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁) :
    RationalLine κ c₂ ≃ₗ[ℂ] RationalLine κ c₁ :=
  formTransport σ (logField_degree_eq σ)

variable (σ : LogField κ c₂ ≃ₐ[ℂ] LogField κ c₁)

theorem lineTransport_smul (r : LogField κ c₂) (x : RationalLine κ c₂) :
    lineTransport σ (r • x) = σ r • lineTransport σ x :=
  formTransport_smul σ _ r x

/-- The inverse of the transport is the transport of the inverse. -/
theorem lineTransport_symm : (lineTransport σ).symm = lineTransport σ.symm := rfl

theorem lineTransport_trans (τ : LogField κ c₁ ≃ₐ[ℂ] LogField κ c₃) (x : RationalLine κ c₂) :
    lineTransport τ (lineTransport σ x) = lineTransport (σ.trans τ) x :=
  formTransport_trans σ τ _ _ x

/-- The target coordinate in the given row. -/
def targetRow (i : Fin (κ + Fintype.card J₁)) : Fin κ ⊕ J₂ :=
  coordinateOrder κ J₂ (Fin.cast (logField_degree_eq σ).symm i)

theorem targetRow_base (i : Fin κ) : targetRow σ (Fin.castAdd _ i) = Sum.inl i := by
  have h : Fin.cast (logField_degree_eq σ).symm (Fin.castAdd (Fintype.card J₁) i) =
      Fin.castAdd (Fintype.card J₂) i := Fin.ext rfl
  simp [targetRow, h, coordinateOrder]

theorem targetRow_fibre (i : Fin (Fintype.card J₁)) : targetRow σ (Fin.natAdd κ i) =
    Sum.inr ((logFibreOrder J₂).symm (Fin.cast (logField_card_eq σ).symm i)) := by
  have h : Fin.cast (logField_degree_eq σ).symm (Fin.natAdd κ i) =
      Fin.natAdd κ (Fin.cast (logField_card_eq σ).symm i) := Fin.ext rfl
  simp [targetRow, h, coordinateOrder]

/-- The image of a weighted product of differentials. The factors stay in the common order. -/
theorem lineTransport_wedge (w g : Fin κ ⊕ J₂ → LogField κ c₂) :
    lineTransport σ (exteriorPower.ιMulti (LogField κ c₂) (κ + Fintype.card J₂) fun i =>
        w (coordinateOrder κ J₂ i) • D ℂ (LogField κ c₂) (g (coordinateOrder κ J₂ i))) =
      exteriorPower.ιMulti (LogField κ c₁) (κ + Fintype.card J₁) fun i =>
        σ (w (targetRow σ i)) • D ℂ (LogField κ c₁) (σ (g (targetRow σ i))) :=
  formTransport_wedge σ _ _ _

/-- The coefficient of a weighted product with factors indexed by `Fin N`. -/
theorem lineCoeff_wedge_fin (w g : Fin (κ + Fintype.card J₁) → LogField κ c₁) :
    lineCoeff (ordinaryBasis c₁ a ε) (exteriorPower.ιMulti (LogField κ c₁) (κ + Fintype.card J₁)
        fun i => w i • D ℂ (LogField κ c₁) (g i)) =
      (Matrix.of fun i j => w i * chartDerivation c₁ a ε (coordinateOrder κ J₁ j) (g i)).det := by
  classical
  have h := lineCoeff_wedge (c := c₁) (a := a) (ε := ε)
    (fun i => w ((coordinateOrder κ J₁).symm i)) (fun i => g ((coordinateOrder κ J₁).symm i))
  simp only [Equiv.symm_apply_apply] at h
  rw [h, ← Matrix.det_submatrix_equiv_self (coordinateOrder κ J₁)]
  congr 1
  ext i j
  simp

/-- The coefficient of the image of a weighted product. Rows are the factors in the target order,
columns the derivatives in the source order. -/
theorem lineCoeff_transport_wedge (w g : Fin κ ⊕ J₂ → LogField κ c₂) :
    lineCoeff (ordinaryBasis c₁ a ε) (lineTransport σ
        (exteriorPower.ιMulti (LogField κ c₂) (κ + Fintype.card J₂) fun i =>
          w (coordinateOrder κ J₂ i) • D ℂ (LogField κ c₂) (g (coordinateOrder κ J₂ i)))) =
      (Matrix.of fun i j => σ (w (targetRow σ i)) *
        chartDerivation c₁ a ε (coordinateOrder κ J₁ j) (σ (g (targetRow σ i)))).det := by
  rw [lineTransport_wedge, lineCoeff_wedge_fin]

/-! ### Images of the frames -/

theorem map_chartSign {K L G : Type*} [Field K] [Field L] [FunLike G K L] [RingHomClass G K L]
    {J : Type*} [Fintype J] (φ : G) (a : Fin (κ + 1)) (ε : J → Bool) :
    φ (chartSign a ε) = chartSign a ε := by
  simp only [chartSign_eq, map_pow, map_neg, map_one]

/-- An oriented form as a product of ordinary differentials of the base coordinates and
logarithmic differentials of the fibre coordinates. -/
theorem rationalLogForm_eq_weighted (u : Fin (κ + 1) → LogField κ c₂) (y : J₂ → LogField κ c₂)
    (f : LogField κ c₂) (hy : ∀ j, y j ≠ 0) :
    rationalLogForm c₂ b δ u y f = (chartSign b δ / f) •
      exteriorPower.ιMulti (LogField κ c₂) (κ + Fintype.card J₂) fun i =>
        Sum.elim (fun _ => 1) (fun j => (y j)⁻¹) (coordinateOrder κ J₂ i) • D ℂ (LogField κ c₂)
          (Sum.elim (fun i => u (b.succAbove i)) y (coordinateOrder κ J₂ i)) := by
  rw [rationalLogForm_eq_dlog u y f hy]
  congr 2
  funext i
  rcases coordinateOrder κ J₂ i with i | j
  · exact (one_smul _ _).symm
  · rfl

/-- The coefficient of the image of an oriented form. The denominator is the image of the full
boundary equation. -/
theorem lineCoeff_transport_logForm (u : Fin (κ + 1) → LogField κ c₂) (y : J₂ → LogField κ c₂)
    (f : LogField κ c₂) :
    lineCoeff (ordinaryBasis c₁ a ε) (lineTransport σ (rationalLogForm c₂ b δ u y f)) =
      chartSign b δ / (σ f * ∏ j, σ (y j)) *
        (Matrix.of fun i j => chartDerivation c₁ a ε (coordinateOrder κ J₁ j)
          (σ (Sum.elim (fun i => u (b.succAbove i)) y (targetRow σ i)))).det := by
  have h := lineCoeff_transport_wedge (a := a) (ε := ε) σ (fun _ => 1)
    (Sum.elim (fun i => u (b.succAbove i)) y)
  simp only [one_smul, map_one, one_mul] at h
  rw [rationalLogForm, lineTransport_smul, map_smul, h, smul_eq_mul, map_div₀, map_mul, map_prod,
    map_chartSign]

/-- The same coefficient with logarithmic rows in the fibre directions. -/
theorem lineCoeff_transport_dlog (u : Fin (κ + 1) → LogField κ c₂) (y : J₂ → LogField κ c₂)
    (f : LogField κ c₂) (hy : ∀ j, y j ≠ 0) :
    lineCoeff (ordinaryBasis c₁ a ε) (lineTransport σ (rationalLogForm c₂ b δ u y f)) =
      chartSign b δ / σ f *
        (Matrix.of fun i j =>
          σ (Sum.elim (fun _ => 1) (fun j => (y j)⁻¹) (targetRow σ i)) *
          chartDerivation c₁ a ε (coordinateOrder κ J₁ j)
            (σ (Sum.elim (fun i => u (b.succAbove i)) y (targetRow σ i)))).det := by
  rw [rationalLogForm_eq_weighted u y f hy, lineTransport_smul, map_smul,
    lineCoeff_transport_wedge, smul_eq_mul, map_div₀, map_chartSign]

variable {F : MvPolynomial (Fin (κ + 1)) ℂ}

private theorem frame_coord (i : Fin κ ⊕ J₂) :
    Sum.elim (fun i => logChartEmbedding c₂ b δ (logBaseVar b J₂ (b.succAbove i)))
      (fun j => logChartEmbedding c₂ b δ (X (Sum.inr j))) i = chartCoord c₂ b δ i := rfl

/-- The coefficient of the image of a frame in the ordinary frame of a source chart, with the
full boundary equation as denominator. -/
theorem lineCoeff_transport_frame :
    lineCoeff (ordinaryBasis c₁ a ε) (lineTransport σ (rationalFrame c₂ b δ F)) =
      chartSign b δ / σ (logChartEmbedding c₂ b δ (compactEquation b J₂ F)) *
        (Matrix.of fun i j => chartDerivation c₁ a ε (coordinateOrder κ J₁ j)
          (σ (chartCoord c₂ b δ (targetRow σ i)))).det := by
  rw [rationalFrame_eq, lineCoeff_transport_logForm, embedding_equation, map_mul, map_prod]
  simp only [frame_coord]

/-- The coefficient of the image of a frame with logarithmic rows in the fibre directions. Only
the base equation remains in the denominator. -/
theorem lineCoeff_transport_frame_dlog :
    lineCoeff (ordinaryBasis c₁ a ε) (lineTransport σ (rationalFrame c₂ b δ F)) =
      chartSign b δ / σ (logChartEmbedding c₂ b δ (boundaryBase b F J₂)) *
        (Matrix.of fun i j =>
          Sum.elim (fun _ => 1) (fun r => (σ (chartCoord c₂ b δ (Sum.inr r)))⁻¹) (targetRow σ i) *
          chartDerivation c₁ a ε (coordinateOrder κ J₁ j)
            (σ (chartCoord c₂ b δ (targetRow σ i)))).det := by
  have hy (j : J₂) : logChartEmbedding c₂ b δ (X (Sum.inr j)) ≠ 0 :=
    (map_ne_zero_iff _ (logChartEmbedding_injective c₂ b δ)).mpr (X_ne_zero _)
  rw [rationalFrame_eq, lineCoeff_transport_dlog _ _ _ _ hy]
  simp only [frame_coord]
  congr 3
  ext i j
  congr 1
  rcases targetRow σ i with i | r
  · exact map_one σ
  · exact map_inv₀ σ _

/-! ### The common factor -/

variable {ι₁ ι₂ : Type*} [Unique ι₁] [Unique ι₂]

/-- In any frames the transport is `σ` followed by multiplication by the coefficient of the image
of the frame. The factor is the same for all forms. -/
theorem lineCoeff_transport (e₁ : Basis ι₁ (LogField κ c₁) (RationalLine κ c₁))
    (e₂ : Basis ι₂ (LogField κ c₂) (RationalLine κ c₂)) (x : RationalLine κ c₂) :
    lineCoeff e₁ (lineTransport σ x) =
      lineCoeff e₁ (lineTransport σ (e₂ default)) * σ (lineCoeff e₂ x) := by
  conv_lhs => rw [← lineCoeff_smul_frame e₂ x, lineTransport_smul, map_smul, smul_eq_mul, mul_comm]

theorem lineCoeff_transport_ne_zero (e₁ : Basis ι₁ (LogField κ c₁) (RationalLine κ c₁))
    (e₂ : Basis ι₂ (LogField κ c₂) (RationalLine κ c₂)) :
    lineCoeff e₁ (lineTransport σ (e₂ default)) ≠ 0 := by
  rw [ne_eq, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact e₂.ne_zero _

end Line

end LaurentCancellation
