module

public import LaurentCancellation.LogChartRing

/-! # Overlaps of the polynomial charts and their common field

Two charts of `compactProduct κ c` are compared on an arbitrary test scheme, first through the base
coordinates and then through the side of each fibre. The overlap is the basic open subset where the
base ratio and the coordinates of the fibres with opposite sides are units. The compact product is
integral, and its function field contains every chart ring as an order with the full field of
fractions. It is also the function field of the interior.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ}
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

/-! ### Test points of the standard charts of projective space -/

section Base
variable {T : Scheme.{0}} {a b : Fin (κ + 1)}

private theorem appTop_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (r : Γ(Z, ⊤)) :
    (f ≫ g).appTop r = f.appTop (g.appTop r) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- A complex constant on a standard chart of projective space. -/
def standardConst (a : Fin (κ + 1)) (r : ℂ) : Γ((V a).toScheme, ⊤) :=
  fractionHom (W := V a) (t := frameDen 1 a) le_rfl (constAway (frameDen 1 a) r)

theorem standardConst_eq (a : Fin (κ + 1)) (r : ℂ) :
    standardConst a r = ((V a).ι ≫ projToSpecComplex κ).appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv r) := by
  rw [← standardChart_over, appTop_comp, ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv,
    ← Scheme.ΓSpecIso_inv_naturality]
  exact (standardChartIso_hom_appTop_C a r).symm

/-- A morphism to a standard chart is determined by constants and coordinates. -/
theorem standardChart_hom_ext {p q : T ⟶ (V a).toScheme}
    (hC : ∀ r, p.appTop (standardConst a r) = q.appTop (standardConst a r))
    (hX : ∀ i, p.appTop (standardChartCoord a i) = q.appTop (standardChartCoord a i)) :
    p = q := by
  rw [← cancel_mono (standardChartIso a).hom]
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change (p ≫ (standardChartIso a).hom).appTop _ = (q ≫ (standardChartIso a).hom).appTop _
    rw [appTop_comp, appTop_comp]
    erw [standardChartIso_hom_appTop_C]
    exact hC r
  · intro i
    change (p ≫ (standardChartIso a).hom).appTop _ = (q ≫ (standardChartIso a).hom).appTop _
    rw [appTop_comp, appTop_comp]
    erw [standardChartIso_hom_appTop_X]
    exact hX i.val

theorem standardChart_preimage_chart (a b : Fin (κ + 1)) :
    (V a).ι ⁻¹ᵁ V b = (V a).toScheme.basicOpen (standardChartCoord a b) := by
  have hb : (X b : MvPolynomial (Fin (κ + 1)) ℂ) ∈
      homogeneousSubmodule (Fin (κ + 1)) ℂ 1 := isHomogeneous_X _ _
  have h := standardChart_preimage_frameBase hb a
  have he : standardChartEqSec hb a = standardChartCoord a b := by
    unfold standardChartEqSec standardChartCoord standardChartEq normalizedCoord
    simp only [one_mul]
  rw [he] at h
  rw [fullChart b]
  exact h

/-- Proportional coordinate vectors define the same point of projective space. -/
theorem overlap_of_coords {p : T ⟶ (V a).toScheme} {q : T ⟶ (V b).toScheme}
    (hC : ∀ r, p.appTop (standardConst a r) = q.appTop (standardConst b r)) (g : Γ(T, ⊤)ˣ)
    (hX : ∀ i, p.appTop (standardChartCoord a i) = g * q.appTop (standardChartCoord b i)) :
    Overlap p q := by
  have hb : p.appTop (standardChartCoord a b) = g := by
    rw [hX, standardChartCoord_self, map_one, mul_one]
  have hr : Set.range (p ≫ (V a).ι) ⊆ Set.range (V b).ι := by
    rw [(V b).range_ι]
    rintro _ ⟨t, rfl⟩
    change p t ∈ (V a).ι ⁻¹ᵁ V b
    rw [standardChart_preimage_chart]
    have ht : t ∈ p ⁻¹ᵁ (V a).toScheme.basicOpen (standardChartCoord a b) := by
      rw [Scheme.preimage_basicOpen_top, hb, Scheme.basicOpen_of_isUnit _ g.isUnit]
      trivial
    exact ht
  let s := IsOpenImmersion.lift (V b).ι (p ≫ (V a).ι) hr
  have hs : s ≫ (V b).ι = p ≫ (V a).ι := IsOpenImmersion.lift_fac _ _ _
  have ho : Overlap p s := by
    rw [Overlap, ← cancel_mono (frameBase (1 : MvPolynomial (Fin (κ + 1)) ℂ)).ι,
      Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, hs]
  have hu : (ho.unit (one_mem_homogeneousSubmodule κ) : Γ(T, ⊤)) = g :=
    (ho.unit_eq _).trans hb
  have he : s = q := by
    apply standardChart_hom_ext
    · intro r
      rw [← hC, standardConst_eq, standardConst_eq, ← appTop_comp, ← appTop_comp,
        reassoc_of% hs]
    · intro i
      have h := congrFun (pointCol_change (one_mem_homogeneousSubmodule κ) ho) i
      rw [Pi.smul_apply, smul_eq_mul, hu] at h
      exact g.isUnit.mul_left_cancel (h.symm.trans (hX i))
  rwa [he] at ho

end Base

/-! ### Agreement of two chart points -/

section Agree
variable {J : Type}

/-- The base coordinate `x i / x a` in the chart ring, equal to one for `i = a`. -/
def logBaseVar (a : Fin (κ + 1)) (J : Type) (i : Fin (κ + 1)) : LogChartRing a J :=
  rename Sum.inl (dehomogPoly a (X i))

@[simp] theorem logBaseVar_self (a : Fin (κ + 1)) : logBaseVar a J a = 1 := by
  rw [logBaseVar, dehomogPoly_X_self, map_one]

@[simp] theorem logBaseVar_ne (a : Fin (κ + 1)) (i : {i : Fin (κ + 1) // i ≠ a}) :
    logBaseVar a J i.val = X (Sum.inl i) := by
  rw [logBaseVar, dehomogPoly_X_ne, rename_X]

theorem logBaseVar_ne_zero (a i : Fin (κ + 1)) : logBaseVar a J i ≠ 0 := by
  by_cases h : i = a
  · subst i
    rw [logBaseVar_self]
    exact one_ne_zero
  · rw [logBaseVar_ne a ⟨i, h⟩]
    exact X_ne_zero _

/-- The exponent of a fibre coordinate on each side. -/
def logSign (i : Bool) : ℤ := if i then -1 else 1

variable {S S' : Type} [CommRing S] [CommRing S']
variable (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool) (b : Fin (κ + 1)) (δ : J → Bool)

/-- The relations between the coordinates of one point in the charts `(a, ε)` and `(b, δ)`. -/
def ChartAgree (φ : LogChartRing a J →+* S) (ψ : LogChartRing b J →+* S) : Prop :=
  (∀ r, φ (C r) = ψ (C r)) ∧ ∃ g : Sˣ,
    (∀ i, φ (logBaseVar a J i) = g * ψ (logBaseVar b J i)) ∧
    ∀ j, if ε j = δ j
      then φ (X (Sum.inr j)) = ↑(g ^ (logSign (δ j) * c j)) * ψ (X (Sum.inr j))
      else φ (X (Sum.inr j)) * (↑(g ^ (logSign (δ j) * c j)) * ψ (X (Sum.inr j))) = 1

variable {c a ε b δ} {φ : LogChartRing a J →+* S} {ψ : LogChartRing b J →+* S}

/-- The base ratio `x b / x a` on an overlap. -/
def ChartAgree.unit (h : ChartAgree c a ε b δ φ ψ) : Sˣ := h.2.choose

theorem ChartAgree.unit_val (h : ChartAgree c a ε b δ φ ψ) :
    (h.unit : S) = φ (logBaseVar a J b) := by
  rw [h.2.choose_spec.1 b, logBaseVar_self, map_one, mul_one]
  rfl

theorem ChartAgree.const (h : ChartAgree c a ε b δ φ ψ) (r : ℂ) : φ (C r) = ψ (C r) := h.1 r

theorem ChartAgree.base (h : ChartAgree c a ε b δ φ ψ) (i : Fin (κ + 1)) :
    φ (logBaseVar a J i) = h.unit * ψ (logBaseVar b J i) := h.2.choose_spec.1 i

theorem ChartAgree.fibre_same (h : ChartAgree c a ε b δ φ ψ) {j : J} (hj : ε j = δ j) :
    φ (X (Sum.inr j)) = ↑(h.unit ^ (logSign (δ j) * c j)) * ψ (X (Sum.inr j)) := by
  have := h.2.choose_spec.2 j
  rwa [ite_eq_left hj] at this

theorem ChartAgree.fibre_opposite (h : ChartAgree c a ε b δ φ ψ) {j : J} (hj : ε j ≠ δ j) :
    φ (X (Sum.inr j)) * (↑(h.unit ^ (logSign (δ j) * c j)) * ψ (X (Sum.inr j))) = 1 := by
  have := h.2.choose_spec.2 j
  rwa [ite_eq_right hj] at this

theorem ChartAgree.comp (h : ChartAgree c a ε b δ φ ψ) (f : S →+* S') :
    ChartAgree c a ε b δ (f.comp φ) (f.comp ψ) := by
  obtain ⟨hc, g, hb, hf⟩ := h
  have hg (n : ℤ) : (↑((Units.map f.toMonoidHom g) ^ n) : S') = f ↑(g ^ n) := by
    rw [← map_zpow]
    rfl
  refine ⟨fun r => congrArg f (hc r), Units.map f.toMonoidHom g, fun i => ?_, fun j => ?_⟩
  · exact (congrArg f (hb i)).trans (map_mul f _ _)
  · have hj := hf j
    rw [hg]
    split
    next hs =>
      rw [ite_eq_left hs] at hj
      exact (congrArg f hj).trans (map_mul f _ _)
    next hs =>
      rw [ite_eq_right hs] at hj
      have := congrArg f hj
      rwa [map_mul, map_mul, map_one] at this

theorem chartAgree_equiv (e : S ≃+* S') :
    ChartAgree c a ε b δ ((e : S →+* S').comp φ) ((e : S →+* S').comp ψ) ↔
      ChartAgree c a ε b δ φ ψ := by
  refine ⟨fun h => ?_, fun h => h.comp _⟩
  have := h.comp (e.symm : S' →+* S)
  simpa only [← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp] using this

end Agree

/-! ### Comparison with the geometric charts -/

section Points
variable {J : Type} [Fintype J] (c : J → ℤ) {T : Scheme.{0}}
variable {a b : Fin (κ + 1)} (ε δ : J → Bool)

/-- The coordinates of a test point of a chart. -/
def chartPoint (x : T ⟶ Spec (.of (LogChartRing a J))) : LogChartRing a J →+* Γ(T, ⊤) :=
  x.appTop.hom.comp (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv.hom

omit [Fintype J] in
theorem chartPoint_fibre (x : T ⟶ Spec (.of (LogChartRing a J))) (j : J) :
    chartPoint x (X (Sum.inr j)) =
      (x ≫ (logChartIso a J).inv).appTop (AffineSpace.coord (V a).toScheme j) := by
  rw [appTop_comp, logChartIso_inv_coord]
  rfl

omit [Fintype J] in
theorem chartPoint_base (x : T ⟶ Spec (.of (LogChartRing a J))) (i : Fin (κ + 1)) :
    chartPoint x (logBaseVar a J i) =
      ((x ≫ (logChartIso a J).inv) ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme)).appTop
        (standardChartCoord a i) := by
  rw [appTop_comp, appTop_comp]
  change _ = x.appTop ((logChartIso a J).inv.appTop (logBaseCoord a J i))
  by_cases h : i = a
  · subst i
    rw [logBaseVar_self, logBaseCoord_self, map_one, map_one, map_one]
  · rw [logBaseVar_ne a ⟨i, h⟩, logChartIso_inv_baseCoord a J ⟨i, h⟩]
    rfl

omit [Fintype J] in
theorem chartPoint_const (x : T ⟶ Spec (.of (LogChartRing a J))) (r : ℂ) :
    chartPoint x (C r) =
      ((x ≫ (logChartIso a J).inv) ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme)).appTop
        (standardConst a r) := by
  rw [appTop_comp, appTop_comp]
  change _ = x.appTop ((logChartIso a J).inv.appTop (logConst a J r))
  rw [logChartIso_inv_const]
  rfl

theorem weight_zpow {T : Scheme.{0}} (i : Bool) (u : Γ(T, ⊤)ˣ) (n : ℤ) :
    RelativeP1.weight i (u ^ n) = u ^ (logSign i * n) := by
  cases i <;> simp [RelativeP1.weight, logSign]

/-- Over a fixed base overlap, two atlas points agree exactly when the transported fibre
coordinates agree on equal sides and are inverse on opposite sides. -/
theorem compactAtlas_overlap_iff {x : T ⟶ AffineSpace J (V a).toScheme}
    {y : T ⟶ AffineSpace J (V b).toScheme}
    (h : Overlap (x ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme))
      (y ≫ (AffineSpace J (V b).toScheme ↘ (V b).toScheme))) :
    x ≫ compactAtlasChart c a ε = y ≫ compactAtlasChart c b δ ↔
      ∀ j, if ε j = δ j
        then x.appTop (AffineSpace.coord _ j) =
          ↑(h.unit (one_mem_homogeneousSubmodule κ) ^ (logSign (δ j) * c j)) *
            y.appTop (AffineSpace.coord _ j)
        else x.appTop (AffineSpace.coord _ j) *
          (↑(h.unit (one_mem_homogeneousSubmodule κ) ^ (logSign (δ j) * c j)) *
            y.appTop (AffineSpace.coord _ j)) = 1 := by
  have h₁ : h.lift ≫ (projSpace κ).homOfLE inf_le_left = _ :=
    (framePair_isPullback _ a b).lift_fst _ _ h
  have h₂ : h.lift ≫ (projSpace κ).homOfLE inf_le_right = _ :=
    (framePair_isPullback _ a b).lift_snd _ _ h
  have hu : unitsMap h.lift ((frameCocycle (wholeHom κ)).unit a b) =
      h.unit (one_mem_homogeneousSubmodule κ) := by
    rw [Overlap.unit]
    rfl
  rw [← compactAtlas_transport c δ y h.lift h₂.symm,
    compactAtlas_side_iff c ε δ x _ (by rw [AffineSpace.homOfVector_over, h₁])]
  refine forall_congr' fun j => ?_
  rw [AffineSpace.homOfVector_appTop_coord, weight_zpow, map_zpow, hu]

/-- Equality of chart points is the coordinate relation, on every test scheme. -/
theorem compactSpecChart_eq_iff (x : T ⟶ Spec (.of (LogChartRing a J)))
    (y : T ⟶ Spec (.of (LogChartRing b J))) :
    x ≫ compactSpecChart a c ε = y ≫ compactSpecChart b c δ ↔
      ChartAgree c a ε b δ (chartPoint x) (chartPoint y) := by
  let x' := x ≫ (logChartIso a J).inv
  let y' := y ≫ (logChartIso b J).inv
  have hx : x ≫ compactSpecChart a c ε = x' ≫ compactAtlasChart c a ε :=
    (Category.assoc _ _ _).symm
  have hy : y ≫ compactSpecChart b c δ = y' ≫ compactAtlasChart c b δ :=
    (Category.assoc _ _ _).symm
  constructor
  · intro h
    have h' := h
    rw [hx, hy] at h'
    have ho : Overlap (x' ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme))
        (y' ≫ (AffineSpace J (V b).toScheme ↘ (V b).toScheme)) := by
      have := congrArg (· ≫ (compactProduct κ c).hom) h'
      simp only [Category.assoc, compactAtlasChart_base] at this
      rw [Overlap, Category.assoc, Category.assoc]
      exact this
    refine ⟨fun r => ?_, ho.unit (one_mem_homogeneousSubmodule κ), fun i => ?_, fun j => ?_⟩
    · have hc := congrArg (· ≫ (compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ) h
      simp only [Category.assoc, compactSpecChart_complex] at hc
      have := congrArg (fun f : T ⟶ Spec (.of ℂ) => f.appTop ((Scheme.ΓSpecIso _).inv r)) hc
      simp only [appTop_comp] at this
      rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv,
        ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
        ← Scheme.ΓSpecIso_inv_naturality] at this
      exact this
    · rw [chartPoint_base, chartPoint_base]
      exact congrFun (pointCol_change (one_mem_homogeneousSubmodule κ) ho) i
    · rw [chartPoint_fibre, chartPoint_fibre]
      exact (compactAtlas_overlap_iff c ε δ ho).mp h' j
  · rintro ⟨hc, g, hb, hf⟩
    have ho : Overlap (x' ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme))
        (y' ≫ (AffineSpace J (V b).toScheme ↘ (V b).toScheme)) := by
      apply overlap_of_coords (g := g)
      · intro r
        rw [← chartPoint_const, ← chartPoint_const, hc]
      · intro i
        rw [← chartPoint_base, ← chartPoint_base, hb]
    have hu : ho.unit (one_mem_homogeneousSubmodule κ) = g := by
      apply Units.ext
      rw [Overlap.unit_eq]
      change ((x ≫ (logChartIso a J).inv) ≫ _).appTop (standardChartCoord a b) = _
      rw [← chartPoint_base, hb, logBaseVar_self, map_one, mul_one]
    rw [hx, hy, compactAtlas_overlap_iff c ε δ ho, hu]
    intro j
    have := hf j
    rwa [chartPoint_fibre, chartPoint_fibre] at this

variable {S : Type} [CommRing S]

/-- Ring-valued points agree in the compact product exactly when their coordinates agree. -/
theorem specMap_chart_eq_iff (φ : LogChartRing a J →+* S) (ψ : LogChartRing b J →+* S) :
    Spec.map (CommRingCat.ofHom φ) ≫ compactSpecChart a c ε =
        Spec.map (CommRingCat.ofHom ψ) ≫ compactSpecChart b c δ ↔
      ChartAgree c a ε b δ φ ψ := by
  have h {a : Fin (κ + 1)} (φ : LogChartRing a J →+* S) :
      chartPoint (Spec.map (CommRingCat.ofHom φ)) =
        ((Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv : S →+* _).comp φ := by
    apply RingHom.ext
    intro p
    change (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso _).inv p) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [compactSpecChart_eq_iff, h, h, chartAgree_equiv]

end Points

/-! ### Units on an overlap and the ratio of the boundary equations -/

section Units
variable {J S : Type} [CommRing S] {c : J → ℤ} {a b : Fin (κ + 1)} {ε δ : J → Bool}
variable {φ : LogChartRing a J →+* S} {ψ : LogChartRing b J →+* S}

theorem ChartAgree.fibre_isUnit (h : ChartAgree c a ε b δ φ ψ) {j : J} (hj : ε j ≠ δ j) :
    IsUnit (φ (X (Sum.inr j))) :=
  IsUnit.of_mul_eq_one _ (h.fibre_opposite hj)

theorem map_boundaryBase (φ : LogChartRing a J →+* S) (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    φ (boundaryBase a F J) =
      eval₂Hom (φ.comp C) (fun i => φ (logBaseVar a J i)) F := by
  have he : (φ.comp (rename (R := ℂ) Sum.inl).toRingHom).comp (dehomogPoly a) =
      eval₂Hom (φ.comp C) (fun i => φ (logBaseVar a J i)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      rw [eval₂Hom_X']
      rfl
  exact RingHom.congr_fun he F

/-- The base equations differ by the `ℓ`-th power of the base ratio. -/
theorem ChartAgree.boundaryBase (h : ChartAgree c a ε b δ φ ψ)
    {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ) :
    φ (boundaryBase a F J) = ↑(h.unit ^ ℓ) * ψ (boundaryBase b F J) := by
  rw [map_boundaryBase, map_boundaryBase]
  have hv : (fun i => φ (logBaseVar a J i)) =
      (h.unit : S) • fun i => ψ (logBaseVar b J i) := funext h.base
  have hc : φ.comp C = ψ.comp C := RingHom.ext h.const
  rw [hv, hc]
  change eval₂ _ _ F = _ * eval₂ _ _ F
  rw [eval₂_eq_eval_map, eval₂_eq_eval_map, (hF.map _).eval_smul, Units.val_pow_eq_pow_val]

/-- A uniform form of the two fibre relations. -/
theorem ChartAgree.fibre (h : ChartAgree c a ε b δ φ ψ) (j : J) :
    φ (X (Sum.inr j)) = ↑(h.unit ^ (logSign (δ j) * c j)) *
      (if ε j = δ j then 1 else φ (X (Sum.inr j)) ^ 2) * ψ (X (Sum.inr j)) := by
  split
  next hj => rw [mul_one, ← h.fibre_same hj]
  next hj =>
    calc φ (X (Sum.inr j)) = φ (X (Sum.inr j)) * 1 := (mul_one _).symm
      _ = φ (X (Sum.inr j)) * (φ (X (Sum.inr j)) *
          (↑(h.unit ^ (logSign (δ j) * c j)) * ψ (X (Sum.inr j)))) := by
        rw [h.fibre_opposite hj]
      _ = _ := by ring

private theorem prod_zpow_sum {ι : Type} (u : Sˣ) (n : ι → ℤ) (s : Finset ι) :
    ∏ j ∈ s, u ^ n j = u ^ ∑ j ∈ s, n j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

variable [Fintype J]

/-- The explicit ratio of the two boundary equations. -/
theorem ChartAgree.equation (h : ChartAgree c a ε b δ φ ψ)
    {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ) :
    φ (compactEquation a J F) =
      ↑(h.unit ^ ((ℓ : ℤ) + ∑ j, logSign (δ j) * c j)) *
        (∏ j, if ε j = δ j then 1 else φ (X (Sum.inr j)) ^ 2) * ψ (compactEquation b J F) := by
  rw [compactEquation, compactEquation, map_mul, map_mul, map_prod, map_prod,
    h.boundaryBase hF, zpow_add, zpow_natCast, ← prod_zpow_sum, Units.val_mul, Units.coe_prod]
  rw [Finset.prod_congr rfl fun j _ => h.fibre j, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  ring

theorem ChartAgree.square_isUnit (h : ChartAgree c a ε b δ φ ψ) :
    IsUnit (∏ j, if ε j = δ j then 1 else φ (X (Sum.inr j)) ^ 2) := by
  apply IsUnit.prod_univ_iff.mpr
  intro j
  split
  next => exact isUnit_one
  next hj => exact (h.fibre_isUnit hj).pow 2

/-- The two boundary equations generate the same ideal on the overlap. -/
theorem ChartAgree.equation_associated (h : ChartAgree c a ε b δ φ ψ)
    {F : MvPolynomial (Fin (κ + 1)) ℂ} (hF : F.IsHomogeneous ℓ) :
    ∃ v : Sˣ, φ (compactEquation a J F) = v * ψ (compactEquation b J F) :=
  ⟨h.unit ^ ((ℓ : ℤ) + ∑ j, logSign (δ j) * c j) * h.square_isUnit.unit, by
    rw [Units.val_mul, IsUnit.unit_spec, h.equation hF]⟩

theorem ChartAgree.symm (h : ChartAgree c a ε b δ φ ψ) : ChartAgree c b δ a ε ψ φ :=
  (specMap_chart_eq_iff c δ ε ψ φ).mp ((specMap_chart_eq_iff c ε δ φ ψ).mpr h).symm

/-- Coordinate changes on a triple overlap compose. -/
theorem ChartAgree.trans {d : Fin (κ + 1)} {ζ : J → Bool} {χ : LogChartRing d J →+* S}
    (h : ChartAgree c a ε b δ φ ψ) (h' : ChartAgree c b δ d ζ ψ χ) :
    ChartAgree c a ε d ζ φ χ :=
  (specMap_chart_eq_iff c ε ζ φ χ).mp (((specMap_chart_eq_iff c ε δ φ ψ).mpr h).trans
    ((specMap_chart_eq_iff c δ ζ ψ χ).mpr h'))

/-- The base ratios satisfy the multiplicative cocycle identity. -/
theorem ChartAgree.unit_trans {d : Fin (κ + 1)} {ζ : J → Bool} {χ : LogChartRing d J →+* S}
    (h : ChartAgree c a ε b δ φ ψ) (h' : ChartAgree c b δ d ζ ψ χ) :
    (h.trans h').unit = h.unit * h'.unit := by
  apply Units.ext
  rw [Units.val_mul, unit_val, h.base d, h'.unit_val]

theorem ChartAgree.unit_symm (h : ChartAgree c a ε b δ φ ψ) : h.symm.unit = h.unit⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Units.ext
  rw [Units.val_mul, unit_val, unit_val, mul_comm, h.unit_val.symm, ← h.base a, logBaseVar_self,
    map_one, Units.val_one]

/-- The point in the second chart is determined by the point in the first. -/
theorem ChartAgree.unique {ψ' : LogChartRing b J →+* S} (h : ChartAgree c a ε b δ φ ψ)
    (h' : ChartAgree c a ε b δ φ ψ') : ψ = ψ' := by
  have he := ((specMap_chart_eq_iff c ε δ φ ψ).mpr h).symm.trans
    ((specMap_chart_eq_iff c ε δ φ ψ').mpr h')
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp he))

end Units

/-! ### The overlap as a basic open subset -/

section Overlap
variable {J : Type} [Fintype J] (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool)
variable (b : Fin (κ + 1)) (δ : J → Bool)

/-- The product of the base ratio and the coordinates of the fibres whose side changes. -/
def logOverlapDen : LogChartRing a J :=
  logBaseVar a J b * ∏ j, if ε j = δ j then 1 else X (Sum.inr j)

theorem logOverlapDen_ne_zero : logOverlapDen a ε b δ ≠ 0 := by
  refine mul_ne_zero (logBaseVar_ne_zero a b) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  split
  · exact one_ne_zero
  · exact X_ne_zero _

@[simp] theorem logOverlapDen_self : logOverlapDen a ε a ε = 1 := by
  simp [logOverlapDen]

variable {S : Type} [CommRing S]
variable {c a ε b δ} {φ : LogChartRing a J →+* S} {ψ : LogChartRing b J →+* S}

theorem ChartAgree.den_isUnit (h : ChartAgree c a ε b δ φ ψ) :
    IsUnit (φ (logOverlapDen a ε b δ)) := by
  rw [logOverlapDen, map_mul, map_prod, ← h.unit_val]
  refine h.unit.isUnit.mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
  split
  next => rw [map_one]; exact isUnit_one
  next hj => exact h.fibre_isUnit hj

theorem isUnit_logOverlapDen (h : IsUnit (φ (logOverlapDen a ε b δ))) :
    IsUnit (φ (logBaseVar a J b)) ∧ ∀ j, ε j ≠ δ j → IsUnit (φ (X (Sum.inr j))) := by
  rw [logOverlapDen, map_mul, map_prod, IsUnit.mul_iff] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have := IsUnit.prod_univ_iff.mp h.2 j
  rwa [ite_eq_right hj] at this

variable (c) in
/-- The coordinates in the chart `(b, δ)` of a point of `(a, ε)` in the overlap. -/
def overlapHom (φ : LogChartRing a J →+* S) (h : IsUnit (φ (logOverlapDen a ε b δ))) :
    LogChartRing b J →+* S :=
  let g := (isUnit_logOverlapDen h).1.unit
  eval₂Hom (φ.comp C) (Sum.elim (fun i => ↑g⁻¹ * φ (logBaseVar a J i.val)) fun j =>
    ↑(g ^ (logSign (δ j) * c j))⁻¹ *
      if ε j = δ j then φ (X (Sum.inr j)) else Ring.inverse (φ (X (Sum.inr j))))

theorem overlapHom_agree (h : IsUnit (φ (logOverlapDen a ε b δ))) :
    ChartAgree c a ε b δ φ (overlapHom c φ h) := by
  refine ⟨fun r => ?_, (isUnit_logOverlapDen h).1.unit, fun i => ?_, fun j => ?_⟩
  · rw [overlapHom, eval₂Hom_C]
    rfl
  · by_cases hi : i = b
    · subst i
      rw [logBaseVar_self, map_one, mul_one, IsUnit.unit_spec]
    · rw [logBaseVar_ne b ⟨i, hi⟩, overlapHom, eval₂Hom_X', Sum.elim_inl,
        Units.mul_inv_cancel_left]
  · rw [overlapHom, eval₂Hom_X', Sum.elim_inr, Units.mul_inv_cancel_left]
    split
    next => rfl
    next hj => exact Ring.mul_inverse_cancel _ ((isUnit_logOverlapDen h).2 j hj)

/-- A ring-valued point of a chart lies in another chart exactly when the denominator is a unit. -/
theorem exists_chartAgree_iff (φ : LogChartRing a J →+* S) :
    (∃ ψ : LogChartRing b J →+* S, ChartAgree c a ε b δ φ ψ) ↔
      IsUnit (φ (logOverlapDen a ε b δ)) :=
  ⟨fun ⟨_, h⟩ => h.den_isUnit, fun h => ⟨_, overlapHom_agree h⟩⟩

variable (c a ε b δ) in
/-- The inverse image of one chart in another is the basic open set of the denominator. -/
theorem logOverlap_preimage :
    compactSpecChart a c ε ⁻¹ᵁ (compactSpecChart b c δ).opensRange =
      PrimeSpectrum.basicOpen (logOverlapDen a ε b δ) := by
  ext p
  change compactSpecChart a c ε p ∈ Set.range (compactSpecChart b c δ) ↔
    logOverlapDen a ε b δ ∉ p.asIdeal
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback p q hq.symm
    have h := ((compactSpecChart_eq_iff c ε δ _ _).mp
      (pullback.condition (f := compactSpecChart a c ε) (g := compactSpecChart b c δ))).den_isUnit
    have hm : t ∈ (pullback.fst (compactSpecChart a c ε) (compactSpecChart b c δ)) ⁻¹ᵁ
        (Spec (.of (LogChartRing a J))).basicOpen
          ((Scheme.ΓSpecIso _).inv (logOverlapDen a ε b δ)) := by
      rw [Scheme.preimage_basicOpen_top]
      change t ∈ Scheme.basicOpen _ (chartPoint _ (logOverlapDen a ε b δ))
      rw [Scheme.basicOpen_of_isUnit _ h]
      trivial
    rw [basicOpen_eq_of_affine] at hm
    rw [← ht]
    exact hm
  · intro hp
    let L := Localization.Away (logOverlapDen a ε b δ)
    let φ := algebraMap (LogChartRing a J) L
    have h := (specMap_chart_eq_iff c ε δ φ _).mpr
      (overlapHom_agree (IsLocalization.Away.algebraMap_isUnit (logOverlapDen a ε b δ)))
    have hr : p ∈ Set.range (PrimeSpectrum.comap φ) := by
      rw [PrimeSpectrum.localization_away_comap_range L (logOverlapDen a ε b δ)]
      exact hp
    obtain ⟨q, rfl⟩ := hr
    exact ⟨Spec.map (CommRingCat.ofHom (overlapHom c φ _)) q,
      (congrArg (fun f : Spec (.of L) ⟶ (compactProduct κ c).left => f q) h).symm⟩

/-! ### The localized transition maps -/

variable (c a ε b δ) in
/-- The coordinate ring of an overlap, seen from its first chart. -/
abbrev LogOverlapRing := Localization.Away (logOverlapDen a ε b δ)

variable (c a ε b δ) in
/-- The coordinates of the second chart on the overlap. -/
def overlapSecond : LogChartRing b J →+* LogOverlapRing a ε b δ :=
  overlapHom c (algebraMap _ _) (IsLocalization.Away.algebraMap_isUnit (logOverlapDen a ε b δ))

variable (c a ε b δ) in
theorem overlapSecond_agree :
    ChartAgree c a ε b δ (algebraMap _ (LogOverlapRing a ε b δ)) (overlapSecond c a ε b δ) :=
  overlapHom_agree _

variable (c a ε b δ) in
/-- Change of the first chart of an overlap ring. -/
def overlapMap : LogOverlapRing b δ a ε →+* LogOverlapRing a ε b δ :=
  IsLocalization.Away.lift (logOverlapDen b δ a ε) (overlapSecond_agree c a ε b δ).symm.den_isUnit

variable (c a ε b δ) in
theorem overlapMap_algebraMap (p : LogChartRing b J) :
    overlapMap c a ε b δ (algebraMap _ _ p) = overlapSecond c a ε b δ p :=
  IsLocalization.Away.lift_eq _ _ _

variable (c a ε b δ) in
theorem overlapMap_second (p : LogChartRing a J) :
    overlapMap c a ε b δ (overlapSecond c b δ a ε p) = algebraMap _ _ p := by
  have h := (overlapSecond_agree c b δ a ε).comp (overlapMap c a ε b δ)
  have he : (overlapMap c a ε b δ).comp (algebraMap _ _) = overlapSecond c a ε b δ :=
    RingHom.ext (overlapMap_algebraMap c a ε b δ)
  rw [he] at h
  exact RingHom.congr_fun (h.unique (overlapSecond_agree c a ε b δ).symm) p

variable (c a ε b δ) in
theorem overlapMap_overlapMap (s : LogOverlapRing a ε b δ) :
    overlapMap c a ε b δ (overlapMap c b δ a ε s) = s := by
  have h : (overlapMap c a ε b δ).comp (overlapMap c b δ a ε) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (logOverlapDen a ε b δ))
    apply RingHom.ext
    intro p
    change overlapMap c a ε b δ (overlapMap c b δ a ε (algebraMap _ _ p)) = algebraMap _ _ p
    rw [overlapMap_algebraMap, overlapMap_second]
  exact RingHom.congr_fun h s

variable (c a ε b δ) in
/-- The two descriptions of the coordinate ring of an overlap. -/
def overlapEquiv : LogOverlapRing b δ a ε ≃+* LogOverlapRing a ε b δ :=
  { overlapMap c a ε b δ with
    invFun := overlapMap c b δ a ε
    left_inv := overlapMap_overlapMap c b δ a ε
    right_inv := overlapMap_overlapMap c a ε b δ }

@[simp] theorem overlapEquiv_apply (s : LogOverlapRing b δ a ε) :
    overlapEquiv c a ε b δ s = overlapMap c a ε b δ s := rfl

@[simp] theorem overlapEquiv_symm_apply (s : LogOverlapRing a ε b δ) :
    (overlapEquiv c a ε b δ).symm s = overlapMap c b δ a ε s := rfl

end Overlap

/-! ### Integrality and the common generic point -/

section Integral
variable {J : Type} [Fintype J] (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool)

private abbrev zeroPoint (a : Fin (κ + 1)) (J : Type) : Spec (.of (LogChartRing a J)) :=
  (⟨⊥, inferInstance⟩ : PrimeSpectrum (LogChartRing a J))

omit [Fintype J] in
private theorem zeroPoint_specializes (p : Spec (.of (LogChartRing a J))) :
    zeroPoint a J ⤳ p :=
  (PrimeSpectrum.le_iff_specializes (⟨⊥, inferInstance⟩ : PrimeSpectrum (LogChartRing a J)) p).mp
    (show (⊥ : Ideal (LogChartRing a J)) ≤ _ from bot_le)

private theorem zeroPoint_to (b : Fin (κ + 1)) (δ : J → Bool) :
    compactSpecChart b c δ (zeroPoint b J) ⤳ compactSpecChart a c ε (zeroPoint a J) := by
  have h : zeroPoint a J ∈ compactSpecChart a c ε ⁻¹ᵁ (compactSpecChart b c δ).opensRange := by
    rw [logOverlap_preimage]
    exact logOverlapDen_ne_zero a ε b δ
  obtain ⟨q, hq⟩ := h
  change _ ⤳ compactSpecChart a c ε (zeroPoint a J)
  rw [← hq]
  exact (zeroPoint_specializes b q).map (compactSpecChart b c δ).continuous

instance compactProduct_irreducible : IrreducibleSpace (compactProduct κ c).left := by
  let η := compactSpecChart 0 c (fun _ => false) (zeroPoint (0 : Fin (κ + 1)) J)
  have h : closure {η} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨a, ε, p, rfl⟩ := compactSpecChart_cover c x
    exact ((zeroPoint_to c a ε 0 fun _ => false).trans
      ((zeroPoint_specializes a p).map (compactSpecChart a c ε).continuous)).mem_closure
  have hi : IsIrreducible (Set.univ : Set (compactProduct κ c).left) := by
    rw [← h]
    exact isIrreducible_singleton.closure
  exact { isPreirreducible_univ := hi.2, toNonempty := ⟨η⟩ }

instance compactProduct_reduced : IsReduced (compactProduct κ c).left := by
  have h (a : Fin (κ + 1)) : IsReduced (AffineSpace J (V a).toScheme) :=
    isReduced_of_isOpenImmersion (logChartIso a J).hom
  have (i : (compactAtlasCover κ c).I₀) : IsReduced ((compactAtlasCover κ c).X i) := h i.1
  exact IsReduced.of_openCover _ (compactAtlasCover κ c)

instance compactProduct_integral : IsIntegral (compactProduct κ c).left :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The zero ideal of every chart is the generic point of the compact product. -/
theorem compactSpecChart_generic :
    compactSpecChart a c ε (⟨⊥, inferInstance⟩ : PrimeSpectrum (LogChartRing a J)) =
      genericPoint (compactProduct κ c).left := by
  rw [← genericPoint_eq_of_isOpenImmersion (compactSpecChart a c ε),
    genericPoint_eq_bot_of_affine]
  rfl

end Integral

/-! ### Function fields and open immersions -/

section FunctionField
variable {X Y Z : Scheme.{0}}

/-- An open immersion of irreducible schemes identifies the function fields. -/
def functionFieldIso (f : X ⟶ Y) [IsOpenImmersion f] [IrreducibleSpace X] [IrreducibleSpace Y] :
    Y.functionField ≅ X.functionField :=
  Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f).symm) ≪≫
    asIso (f.stalkMap (genericPoint X))

@[reassoc]
theorem functionFieldIso_fromSpecStalk (f : X ⟶ Y) [IsOpenImmersion f] [IrreducibleSpace X]
    [IrreducibleSpace Y] :
    Spec.map (functionFieldIso f).hom ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  change Spec.map (Y.presheaf.stalkSpecializes
    (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f)) ≫
      f.stalkMap (genericPoint X)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem functionFieldIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z] :
    functionFieldIso (f ≫ g) = functionFieldIso g ≪≫ functionFieldIso f := by
  apply Iso.ext
  apply Spec.map_injective
  rw [← cancel_mono (Z.fromSpecStalk (genericPoint Z)), functionFieldIso_fromSpecStalk,
    Iso.trans_hom, Spec.map_comp, Category.assoc, functionFieldIso_fromSpecStalk,
    functionFieldIso_fromSpecStalk_assoc]

/-- An integral domain in the function field of its spectrum. -/
def specToField (R : CommRingCat.{0}) [IsDomain R] : R →+* (Spec R).functionField :=
  (StructureSheaf.toStalk R (genericPoint (Spec R))).hom

theorem specToField_isFractionRing (R : CommRingCat.{0}) [IsDomain R] :
    letI := (specToField R).toAlgebra
    IsFractionRing R (Spec R).functionField :=
  functionField_isFractionRing_of_affine R

theorem specToField_spec (R : CommRingCat.{0}) [IsDomain R] :
    Spec.map (CommRingCat.ofHom (specToField R)) =
      (Spec R).fromSpecStalk (genericPoint (Spec R)) :=
  (Spec.fromSpecStalk_eq' R _).symm

end FunctionField

/-! ### The common field of the charts -/

section Field
variable {J : Type} [Fintype J] (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool)
variable (b : Fin (κ + 1)) (δ : J → Bool)

variable (κ) in
/-- The function field of the compact product. -/
abbrev LogField := (compactProduct κ c).left.functionField

/-- The canonical map from a chart ring to the common field. -/
def logChartEmbedding : LogChartRing a J →+* LogField κ c :=
  (functionFieldIso (compactSpecChart a c ε)).inv.hom.comp
    (specToField (.of (LogChartRing a J)))

/-- The embedding is the generic point of the compact product, read in the chart. -/
theorem logChartEmbedding_spec :
    Spec.map (CommRingCat.ofHom (logChartEmbedding c a ε)) ≫ compactSpecChart a c ε =
      (compactProduct κ c).left.fromSpecStalk (genericPoint (compactProduct κ c).left) := by
  change Spec.map (CommRingCat.ofHom (specToField (.of (LogChartRing a J))) ≫
      (functionFieldIso (compactSpecChart a c ε)).inv) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, specToField_spec, ← functionFieldIso_fromSpecStalk,
    ← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]

theorem logChartEmbedding_unique (φ : LogChartRing a J →+* LogField κ c)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ compactSpecChart a c ε =
      (compactProduct κ c).left.fromSpecStalk (genericPoint (compactProduct κ c).left)) :
    φ = logChartEmbedding c a ε := by
  rw [← logChartEmbedding_spec c a ε, cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- All chart coordinates satisfy the transition formulas in one field. -/
theorem logChartEmbedding_agree :
    ChartAgree c a ε b δ (logChartEmbedding c a ε) (logChartEmbedding c b δ) :=
  (specMap_chart_eq_iff c ε δ _ _).mp
    ((logChartEmbedding_spec c a ε).trans (logChartEmbedding_spec c b δ).symm)

/-- The common field is the field of fractions of every chart ring. -/
theorem logChartEmbedding_isFractionRing :
    letI := (logChartEmbedding c a ε).toAlgebra
    IsFractionRing (LogChartRing a J) (LogField κ c) := by
  let A := LogChartRing a J
  let L := (Spec (.of A)).functionField
  let : Algebra A L := (specToField (.of A)).toAlgebra
  have : IsFractionRing A L := specToField_isFractionRing (.of A)
  let := (logChartEmbedding c a ε).toAlgebra
  let e : L ≃ₐ[A] LogField κ c :=
    AlgEquiv.ofRingEquiv
      (f := (functionFieldIso (compactSpecChart a c ε)).symm.commRingCatIsoToRingEquiv)
      fun _ => rfl
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A) e

theorem logChartEmbedding_injective : Function.Injective (logChartEmbedding c a ε) := by
  let := (logChartEmbedding c a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c a ε
  exact IsFractionRing.injective (LogChartRing a J) (LogField κ c)

/-- The fraction field of a chart ring is the common field. -/
def logFractionEquiv : FractionRing (LogChartRing a J) ≃+* LogField κ c :=
  letI := (logChartEmbedding c a ε).toAlgebra
  haveI := logChartEmbedding_isFractionRing c a ε
  (FractionRing.algEquiv (LogChartRing a J) (LogField κ c)).toRingEquiv

@[simp] theorem logFractionEquiv_algebraMap (p : LogChartRing a J) :
    logFractionEquiv c a ε (algebraMap _ _ p) = logChartEmbedding c a ε p := by
  let := (logChartEmbedding c a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c a ε
  exact (FractionRing.algEquiv (LogChartRing a J) (LogField κ c)).commutes p

/-- Complex constants in the common field. -/
instance logFieldAlgebra : Algebra ℂ (LogField κ c) :=
  ((logChartEmbedding c (0 : Fin (κ + 1)) fun _ => false).comp C).toAlgebra

@[simp] theorem logChartEmbedding_C (r : ℂ) :
    logChartEmbedding c a ε (C r) = algebraMap ℂ (LogField κ c) r :=
  (logChartEmbedding_agree c a ε 0 fun _ => false).const r

/-- The chart embedding as a homomorphism of complex algebras. -/
def logChartAlgHom : LogChartRing a J →ₐ[ℂ] LogField κ c :=
  { logChartEmbedding c a ε with commutes' := logChartEmbedding_C c a ε }

@[simp] theorem logChartAlgHom_apply (p : LogChartRing a J) :
    logChartAlgHom c a ε p = logChartEmbedding c a ε p := rfl

/-- The overlap ring inside the common field. -/
def overlapEmbedding : LogOverlapRing a ε b δ →+* LogField κ c :=
  IsLocalization.Away.lift (logOverlapDen a ε b δ) (logChartEmbedding_agree c a ε b δ).den_isUnit

@[simp] theorem overlapEmbedding_algebraMap (p : LogChartRing a J) :
    overlapEmbedding c a ε b δ (algebraMap _ _ p) = logChartEmbedding c a ε p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem overlapEmbedding_second (p : LogChartRing b J) :
    overlapEmbedding c a ε b δ (overlapSecond c a ε b δ p) = logChartEmbedding c b δ p := by
  have h := (overlapSecond_agree c a ε b δ).comp (overlapEmbedding c a ε b δ)
  have he : (overlapEmbedding c a ε b δ).comp (algebraMap _ _) = logChartEmbedding c a ε :=
    RingHom.ext (overlapEmbedding_algebraMap c a ε b δ)
  rw [he] at h
  exact RingHom.congr_fun (h.unique (logChartEmbedding_agree c a ε b δ)) p

/-- The chart change of an overlap ring is the identity of the common field. -/
theorem overlapEmbedding_equiv (s : LogOverlapRing b δ a ε) :
    overlapEmbedding c a ε b δ (overlapEquiv c a ε b δ s) = overlapEmbedding c b δ a ε s := by
  have h : (overlapEmbedding c a ε b δ).comp (overlapMap c a ε b δ) =
      overlapEmbedding c b δ a ε := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (logOverlapDen b δ a ε))
    apply RingHom.ext
    intro p
    change overlapEmbedding c a ε b δ (overlapMap c a ε b δ (algebraMap _ _ p)) =
      overlapEmbedding c b δ a ε (algebraMap _ _ p)
    rw [overlapMap_algebraMap, overlapEmbedding_second, overlapEmbedding_algebraMap]
  exact RingHom.congr_fun h s

theorem overlapEmbedding_injective : Function.Injective (overlapEmbedding c a ε b δ) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq
    (Submonoid.powers (logOverlapDen a ε b δ)) s
  have h := congrArg (overlapEmbedding c a ε b δ)
    (IsLocalization.mk'_spec (LogOverlapRing a ε b δ) p q)
  rw [map_mul, hs, zero_mul, overlapEmbedding_algebraMap] at h
  rw [(map_eq_zero_iff _ (logChartEmbedding_injective c a ε)).mp h.symm, IsLocalization.mk'_zero]

end Field

/-! ### The interior -/

section Interior
variable {J : Type} [Fintype J] (c : J → ℤ) {F : MvPolynomial (Fin (κ + 1)) ℂ}
variable (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

theorem genericPoint_mem_atlasInterior (h : F ≠ 0) :
    genericPoint (compactProduct κ c).left ∈ atlasInterior c hF := by
  rw [← compactSpecChart_generic c 0 fun _ => false]
  exact logChart_generic_mem 0 hF c _ h

theorem bundleProduct_integral (h : F ≠ 0) : IsIntegral (bundleProduct hF c).left := by
  obtain ⟨x, _⟩ := genericPoint_mem_atlasInterior c hF h
  have : Nonempty (bundleProduct hF c).left := ⟨x⟩
  exact isIntegral_of_isOpenImmersion (atlasInteriorMap c hF)

/-- The function field of the original product of punctured bundles is the common field. -/
def interiorFieldIso [IsIntegral (bundleProduct hF c).left] :
    LogField κ c ≅ (bundleProduct hF c).left.functionField :=
  functionFieldIso (atlasInteriorMap c hF)

/-- The identification is induced by the interior inclusion on generic points. -/
theorem interiorFieldIso_spec [IsIntegral (bundleProduct hF c).left] :
    Spec.map (interiorFieldIso c hF).hom ≫
        (compactProduct κ c).left.fromSpecStalk (genericPoint (compactProduct κ c).left) =
      (bundleProduct hF c).left.fromSpecStalk (genericPoint (bundleProduct hF c).left) ≫
        atlasInteriorMap c hF :=
  functionFieldIso_fromSpecStalk _

/-- The chart coordinates of the generic point of the interior. -/
theorem interiorFieldIso_chart [IsIntegral (bundleProduct hF c).left] (a : Fin (κ + 1))
    (ε : J → Bool) :
    Spec.map (CommRingCat.ofHom ((interiorFieldIso c hF).hom.hom.comp
        (logChartEmbedding c a ε))) ≫ compactSpecChart a c ε =
      (bundleProduct hF c).left.fromSpecStalk (genericPoint (bundleProduct hF c).left) ≫
        atlasInteriorMap c hF := by
  rw [← interiorFieldIso_spec, ← logChartEmbedding_spec c a ε, ← Spec.map_comp_assoc]
  rfl

end Interior
end LaurentCancellation
