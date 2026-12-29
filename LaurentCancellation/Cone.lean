module

public import LaurentCancellation.RankOne
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The affine cone over the complement of a hypersurface

Let `F` be a form of positive degree `ℓ` in `x_0, …, x_κ` over `ℂ`. The nonzero vectors of `𝒪(-1)`
over `D₊(F)` form the open subset `D(F)` of affine space: a point `x` corresponds to the vector `x`
on the line `[x]`. Passing to the dual vector identifies the nonzero vectors of `𝒪(c)` and
`𝒪(-c)`. Morphisms to these spaces are families of units with the transition rule of `𝒪(c)`, and
`F` is such a family for `𝒪(ℓ)`.

The first part concerns forms whose only singular point is the origin. In at least three variables
such a form is prime, and its gradient vanishes only at the origin over every extension field.
Smoothness is used in the form of this Jacobian condition on the affine cone.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

/-! ### Forms with an isolated singularity -/

section Smooth

open MvPolynomial

variable {σ : Type v} {k : Type u} [Field k] {F : MvPolynomial σ k} {ℓ : ℕ}

/-- The Jacobian condition: the origin is the only point of the affine cone `F = 0` at which all
partial derivatives vanish. -/
def IsSmoothForm (F : MvPolynomial σ k) : Prop :=
  ∀ v : σ → k, eval v F = 0 → (∀ i, eval v (pderiv i F) = 0) → v = 0

theorem eval_eq_zero_of_gradient [Fintype σ] [CharZero k] (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ)
    {v : σ → k} (h : ∀ i, eval v (pderiv i F) = 0) : eval v F = 0 := by
  have e := congrArg (eval v) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, h, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, map_natCast]
    at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hℓ.ne')

/-- The gradient of a smooth form vanishes only at the origin. -/
theorem IsSmoothForm.eq_zero_of_gradient [Fintype σ] [CharZero k] (hS : IsSmoothForm F)
    (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) {v : σ → k} (h : ∀ i, eval v (pderiv i F) = 0) :
    v = 0 :=
  hS v (eval_eq_zero_of_gradient hF hℓ h) h

/-- A power of every variable lies in the ideal of the partial derivatives. -/
theorem IsSmoothForm.exists_X_pow_mem [Fintype σ] [CharZero k] [IsAlgClosed k]
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) (i : σ) :
    ∃ n : ℕ, X i ^ n ∈ Ideal.span (Set.range fun j => pderiv j F) := by
  change X i ∈ (Ideal.span (Set.range fun j => pderiv j F)).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  intro v hv
  have h : v = 0 := hS.eq_zero_of_gradient hF hℓ fun j =>
    hv _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [h, aeval_X, Pi.zero_apply]

/-- Over every reduced algebra, in particular over every extension field, the gradient of a smooth
form vanishes only at the origin. -/
theorem IsSmoothForm.eq_zero_of_aeval_gradient [Fintype σ] [CharZero k] [IsAlgClosed k]
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) {K : Type*} [CommRing K]
    [IsReduced K] [Algebra k K] {v : σ → K} (h : ∀ i, aeval v (pderiv i F) = 0) : v = 0 := by
  funext i
  obtain ⟨n, hn⟩ := hS.exists_X_pow_mem hF hℓ i
  have hle : Ideal.span (Set.range fun j => pderiv j F) ≤ RingHom.ker (aeval v : _ →ₐ[k] K) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  have e : aeval v (X i ^ n : MvPolynomial σ k) = 0 := hle hn
  rw [map_pow, aeval_X] at e
  exact eq_zero_of_pow_eq_zero e

/-- A factor of a nonzero form which does not vanish at the origin is constant. -/
theorem eq_C_of_mul_isHomogeneous [Infinite k] {A B : MvPolynomial σ k}
    (hF : (A * B).IsHomogeneous ℓ) (h0 : A * B ≠ 0) (hB : eval 0 B ≠ 0) : B = C (eval 0 B) := by
  let line (v : σ → k) : MvPolynomial σ k →ₐ[k] Polynomial k :=
    aeval fun i => Polynomial.C (v i) * Polynomial.X
  have hline (v : σ → k) (G : MvPolynomial σ k) (r : k) :
      (line v G).eval r = eval (r • v) G := by
    change Polynomial.evalRingHom r (aeval _ G) = _
    rw [aeval_def, hom_eval₂, ← eval₂_id]
    congr 1
    · ext; simp
    · funext i
      change Polynomial.eval r (Polynomial.C (v i) * Polynomial.X) = r * v i
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have key (v : σ → k) (hv : eval v (A * B) ≠ 0) : eval v B = eval 0 B := by
    have e : line v (A * B) = Polynomial.C (eval v (A * B)) * Polynomial.X ^ ℓ := by
      refine Polynomial.funext fun r => ?_
      rw [hline, hF.eval_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
    have hd : line v B ∣ Polynomial.X ^ ℓ := by
      rw [← (Polynomial.isUnit_C.mpr hv.isUnit).dvd_mul_left, ← e, map_mul]
      exact dvd_mul_left _ _
    obtain ⟨j, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X ℓ).mp hd
    obtain ⟨c, hc, hcw⟩ := Polynomial.isUnit_iff.mp w.isUnit
    have hj : j = 0 := by
      by_contra hj
      have := congrArg (Polynomial.eval 0) hw
      rw [Polynomial.eval_mul, hline, zero_smul, ← hcw, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow hj] at this
      exact hB ((mul_eq_zero.mp this).resolve_right hc.ne_zero)
    have h1 (r : k) : eval (r • v) B * c = 1 := by
      have := congrArg (Polynomial.eval r) hw
      rwa [Polynomial.eval_mul, hline, ← hcw, Polynomial.eval_C, hj, pow_zero,
        Polynomial.eval_one] at this
    refine mul_right_cancel₀ hc.ne_zero ?_
    rw [← zero_smul k v, h1 0, ← h1 1, one_smul]
  have hz : A * B * (B - C (eval 0 B)) = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_mul, map_sub, eval_C, map_zero]
    by_cases hv : eval v (A * B) = 0
    · rw [hv, zero_mul]
    · rw [key v hv, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h0)

/-- In at least three variables two polynomials vanishing at the origin have another common
zero. -/
theorem exists_common_zero [Fintype σ] [IsAlgClosed k] (hσ : 3 ≤ Fintype.card σ)
    {A B : MvPolynomial σ k} (hA : eval 0 A = 0) (hB : eval 0 B = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ eval v A = 0 ∧ eval v B = 0 := by
  classical
  let m : Ideal (MvPolynomial σ k) := RingHom.ker (eval (0 : σ → k))
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hle : Ideal.span (({A, B} : Finset (MvPolynomial σ k)) : Set _) ≤ m := by
    rw [Ideal.span_le]
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact hA
    · exact hB
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le hle
  have hqp : q.IsPrime := hq.1.1
  have hq2 : q.height ≤ 2 := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq).trans
    (by exact_mod_cast Finset.card_le_two)
  have hm3 : 3 ≤ m.height := by
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hσ
    let P (s : Set σ) : Ideal (MvPolynomial σ k) := Ideal.span (X '' s)
    have hP (s : Set σ) : (P s).IsPrime := span_X_image_isPrime s
    have hX (s : Set σ) (i : σ) (hi : i ∉ s) : (X i : MvPolynomial σ k) ∉ P s := by
      intro h
      obtain ⟨j, hj, hij⟩ := mem_ideal_span_X_image.mp h (Finsupp.single i 1)
        (by rw [support_X]; exact Finset.mem_singleton_self _)
      rcases eq_or_ne j i with rfl | hne
      · exact hi hj
      · exact hij (Finsupp.single_eq_of_ne hne)
    have hlt (s t : Set σ) (hst : s ⊆ t) (i : σ) (hi : i ∈ t) (hi' : i ∉ s) : P s < P t :=
      lt_of_le_of_ne (Ideal.span_mono (Set.image_mono hst)) fun h =>
        hX s i hi' (h ▸ Ideal.subset_span ⟨i, hi, rfl⟩)
    have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime
      (hlt ∅ {a} (Set.empty_subset _) a rfl (Set.notMem_empty a))
    have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime
      (hlt {a} {a, b} (by simp) b (by simp) (by simpa using hab.symm))
    have hPm : P {a, b} ≤ m := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact eval_X i
    have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne hPm fun h => hX {a, b} c (by simp [hac.symm, hbc.symm])
        (h ▸ (eval_X c : eval (0 : σ → k) (X c) = 0)))
    calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ (P ∅).height + 1 + 1 + 1 := by gcongr; exact bot_le
      _ ≤ (P {a}).height + 1 + 1 := by gcongr
      _ ≤ (P {a, b}).height + 1 := by gcongr
      _ ≤ m.height := h₃
  by_contra! hv
  have hmq : m ≤ q := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q]
    intro p hp v hvq
    have hAB (G : MvPolynomial σ k) (hG : G ∈ ({A, B} : Finset (MvPolynomial σ k))) :
        eval v G = 0 := hvq G (hq.1.2 (Ideal.subset_span hG))
    have h0 : v = 0 := by
      by_contra h0
      exact hv v h0 (hAB A (by simp)) (hAB B (by simp))
    rw [h0]
    exact hp
  have := hm3.trans ((Ideal.height_mono hmq).trans hq2)
  exact absurd this (by norm_num)

/-- A smooth form of positive degree in at least three variables is irreducible. -/
theorem IsSmoothForm.irreducible [Fintype σ] [IsAlgClosed k] (hS : IsSmoothForm F)
    (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) (hσ : 3 ≤ Fintype.card σ) : Irreducible F := by
  classical
  have hF0 : eval 0 F = 0 := by
    have := hF.eval_smul (0 : k) 0
    rwa [zero_smul, zero_pow hℓ.ne', zero_mul] at this
  have hne : F ≠ 0 := by
    rintro rfl
    obtain ⟨i⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    exact one_ne_zero (congrFun (hS (fun _ => 1) (map_zero _) fun j => by simp) i)
  have hC {G : MvPolynomial σ k} (hG : eval 0 G ≠ 0) (e : G = C (eval 0 G)) : IsUnit G := by
    rw [e]
    exact hG.isUnit.map C
  refine ⟨fun h => ?_, fun A B hAB => ?_⟩
  · exact (h.map (eval 0)).ne_zero hF0
  · subst hAB
    by_cases hA : eval 0 A = 0
    · by_cases hB : eval 0 B = 0
      · obtain ⟨v, hv, hvA, hvB⟩ := exists_common_zero hσ hA hB
        exact absurd (hS v (by rw [map_mul, hvA, zero_mul]) fun i => by
          rw [pderiv_mul, map_add, map_mul, map_mul, hvA, hvB, mul_zero, zero_mul, add_zero]) hv
      · exact .inr (hC hB (eq_C_of_mul_isHomogeneous hF hne hB))
    · rw [mul_comm] at hF hne
      exact .inl (hC hA (eq_C_of_mul_isHomogeneous hF hne hA))

/-- A smooth form of positive degree in at least three variables is prime. -/
theorem IsSmoothForm.prime [Fintype σ] [IsAlgClosed k] (hS : IsSmoothForm F)
    (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) (hσ : 3 ≤ Fintype.card σ) : Prime F :=
  (hS.irreducible hF hℓ hσ).prime

/-- The equation of a smooth hypersurface in projective space of dimension at least two over `ℂ`
is prime. -/
theorem IsSmoothForm.prime_complex {κ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) (hκ : 2 ≤ κ) : Prime F :=
  hS.prime hF hℓ (by rw [Fintype.card_fin]; omega)

/-- Over every extension field of `ℂ` the gradient of a smooth form vanishes only at the
origin. -/
theorem IsSmoothForm.eq_zero_of_gradient_extension {κ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ) (K : Type*) [Field K]
    [Algebra ℂ K] (v : Fin (κ + 1) → K) (h : ∀ i, aeval v (pderiv i F) = 0) : v = 0 :=
  hS.eq_zero_of_aeval_gradient hF hℓ h

end Smooth

open CategoryTheory Limits AlgebraicGeometry

/-! ### Morphisms to a locally trivial bundle of punctured lines -/

section UnitSections

variable {U : Scheme.{u}} {L L' : Over U}

section Point

variable {V W W' : Scheme.{u}} {f : V ⟶ U}

/-- The point over `t : W ⟶ V` with a given unit as coordinate. -/
def unitPoint (e : (Over.pullback f).obj L ≅ torus V) (t : W ⟶ V) (z : Γ(W, ⊤)ˣ) : W ⟶ L.left :=
  ((torusEquiv (Over.mk t)).symm z ≫ e.inv).left ≫ pullback.fst L.hom f

theorem unitPoint_hom (e : (Over.pullback f).obj L ≅ torus V) (t : W ⟶ V) (z : Γ(W, ⊤)ˣ) :
    unitPoint e t z ≫ L.hom = t ≫ f := by
  have h := Over.w ((torusEquiv (Over.mk t)).symm z ≫ e.inv)
  unfold unitPoint
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ f) h

theorem lineCoord_injective (e : (Over.pullback f).obj L ≅ torus V) {p q : W ⟶ L.left}
    {t : W ⟶ V} {hp : p ≫ L.hom = t ≫ f} {hq : q ≫ L.hom = t ≫ f}
    (h : lineCoord e.hom p t hp = lineCoord e.hom q t hq) : p = q := by
  have h₁ := (cancel_mono e.hom).mp ((torusEquiv (Over.mk t)).injective h)
  have h₂ := congrArg (fun m => m.left ≫ pullback.fst L.hom f) h₁
  exact (pullback.lift_fst _ _ hp).symm.trans (h₂.trans (pullback.lift_fst _ _ hq))

@[simp] theorem lineCoord_unitPoint (e : (Over.pullback f).obj L ≅ torus V) (t : W ⟶ V)
    (z : Γ(W, ⊤)ˣ) (h : unitPoint e t z ≫ L.hom = t ≫ f) :
    lineCoord e.hom (unitPoint e t z) t h = z := by
  unfold lineCoord
  rw [← Equiv.eq_symm_apply, ← Iso.eq_comp_inv]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans
      (Over.w ((torusEquiv (Over.mk t)).symm z ≫ e.inv)).symm

theorem comp_unitPoint (e : (Over.pullback f).obj L ≅ torus V) (g : W' ⟶ W) (t : W ⟶ V)
    (z : Γ(W, ⊤)ˣ) : g ≫ unitPoint e t z = unitPoint e (g ≫ t) (unitsMap g z) := by
  have h : (g ≫ unitPoint e t z) ≫ L.hom = (g ≫ t) ≫ f := by
    rw [Category.assoc, unitPoint_hom, Category.assoc]
  apply lineCoord_injective e (hp := h) (hq := unitPoint_hom _ _ _)
  rw [lineCoord_comp _ _ _ _ (unitPoint_hom e t z), lineCoord_unitPoint, lineCoord_unitPoint]

end Point

variable {𝒰 : Scheme.OpenCover.{v} U}

/-- Families of units on the pullback of the cover to `T` with `z a = g a b * z b` on overlaps. -/
@[ext]
structure UnitSections (g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ) (T : Over U) where
  /-- The unit over the part of `T` above a member of the cover. -/
  unit : ∀ a, Γ(pullback T.hom (𝒰.f a), ⊤)ˣ
  change : ∀ (a b) {W : Scheme.{u}} (k : W ⟶ T.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (hs : k ≫ T.hom = s ≫ 𝒰.f a) (ht : k ≫ T.hom = t ≫ 𝒰.f b),
    unitsMap (pullback.lift k s hs) (unit a) =
      unitsMap (pullback.lift s t (hs.symm.trans ht)) (g a b) *
        unitsMap (pullback.lift k t ht) (unit b)

variable {g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ} {T T' : Over U}

/-- The value of a family of units at a point of `T` lying over a member of the cover. -/
def UnitSections.at (z : UnitSections g T) (a : 𝒰.I₀) {W : Scheme.{u}} (k : W ⟶ T.left)
    (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) : Γ(W, ⊤)ˣ :=
  unitsMap (pullback.lift k t h) (z.unit a)

theorem UnitSections.unit_eq_at (z : UnitSections g T) (a : 𝒰.I₀) :
    z.unit a = z.at a (pullback.fst _ _) (pullback.snd _ _) pullback.condition := by
  have e : pullback.lift (pullback.fst T.hom (𝒰.f a)) (pullback.snd _ _) pullback.condition =
      𝟙 _ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
    · rw [pullback.lift_snd, Category.id_comp]
  rw [UnitSections.at, e, unitsMap_id]

/-- The inverse family has the inverse transition units. -/
def UnitSections.inv (z : UnitSections g T) : UnitSections (fun a b => (g a b)⁻¹) T where
  unit a := (z.unit a)⁻¹
  change a b W k s t hs ht := by
    rw [map_inv, map_inv, map_inv, z.change a b k s t hs ht, mul_inv]

theorem UnitSections.inv_at (z : UnitSections g T) (a : 𝒰.I₀) {W : Scheme.{u}} (k : W ⟶ T.left)
    (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) : z.inv.at a k t h = (z.at a k t h)⁻¹ :=
  map_inv _ _

variable {e : LineTrivialization 𝒰 L} {e' : LineTrivialization 𝒰 L'}

theorem pullback_point_hom (m : T ⟶ L) (a : 𝒰.I₀) {W : Scheme.{u}} {k : W ⟶ T.left}
    {t : W ⟶ 𝒰.X a} (h : k ≫ T.hom = t ≫ 𝒰.f a) : (k ≫ m.left) ≫ L.hom = t ≫ 𝒰.f a := by
  rw [Category.assoc, Over.w, h]

/-- The coordinates of a morphism to `L`. -/
def toUnitSections (he : IsLineTransition e g) (m : T ⟶ L) : UnitSections g T where
  unit a := lineCoord (e a).hom (pullback.fst T.hom (𝒰.f a) ≫ m.left) (pullback.snd _ _)
    (pullback_point_hom m a pullback.condition)
  change a b W k s t hs ht := by
    have key : ∀ (c : 𝒰.I₀) (r : W ⟶ 𝒰.X c) (hr : k ≫ T.hom = r ≫ 𝒰.f c),
        unitsMap (pullback.lift k r hr) (lineCoord (e c).hom
          (pullback.fst T.hom (𝒰.f c) ≫ m.left) (pullback.snd _ _)
          (pullback_point_hom m c pullback.condition)) =
        lineCoord (e c).hom (k ≫ m.left) r (pullback_point_hom m c hr) := by
      intro c r hr
      have h₁ : pullback.lift k r hr ≫ pullback.fst T.hom (𝒰.f c) ≫ m.left = k ≫ m.left := by
        rw [← Category.assoc, pullback.lift_fst]
      have h₂ : pullback.lift k r hr ≫ pullback.snd T.hom (𝒰.f c) = r := pullback.lift_snd _ _ _
      rw [← lineCoord_comp _ _ _ _ _ (by rw [h₁, h₂]; exact pullback_point_hom m c hr)]
      exact lineCoord_congr _ h₁ h₂ _ _
    rw [key a s hs, key b t ht]
    exact he a b _ s t _ _

theorem toUnitSections_at (he : IsLineTransition e g) (m : T ⟶ L) (a : 𝒰.I₀) {W : Scheme.{u}}
    (k : W ⟶ T.left) (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) :
    (toUnitSections he m).at a k t h =
      lineCoord (e a).hom (k ≫ m.left) t (pullback_point_hom m a h) := by
  have h₁ : pullback.lift k t h ≫ pullback.fst T.hom (𝒰.f a) ≫ m.left = k ≫ m.left := by
    rw [← Category.assoc, pullback.lift_fst]
  have h₂ : pullback.lift k t h ≫ pullback.snd T.hom (𝒰.f a) = t := pullback.lift_snd _ _ _
  refine (lineCoord_comp _ _ _ _ _ (by rw [h₁, h₂]; exact pullback_point_hom m a h)).symm.trans ?_
  exact lineCoord_congr _ h₁ h₂ _ _

/-- The local morphisms with given coordinates agree on overlaps. -/
theorem unitPoint_eq (he : IsLineTransition e g) (z : UnitSections g T) (a b : 𝒰.I₀)
    {W : Scheme.{u}} (k : W ⟶ T.left) (s : W ⟶ 𝒰.X a) (t : W ⟶ 𝒰.X b)
    (hs : k ≫ T.hom = s ≫ 𝒰.f a) (ht : k ≫ T.hom = t ≫ 𝒰.f b) :
    unitPoint (e a) s (z.at a k s hs) = unitPoint (e b) t (z.at b k t ht) := by
  have hb := unitPoint_hom (e b) t (z.at b k t ht)
  apply lineCoord_injective (e a) (hp := unitPoint_hom _ _ _) (hq := hb.trans (ht.symm.trans hs))
  rw [lineCoord_unitPoint, he a b _ s t (hb.trans (ht.symm.trans hs)) hb, lineCoord_unitPoint]
  exact z.change a b k s t hs ht

theorem comp_unitPoint_unit (z : UnitSections g T) (a : 𝒰.I₀) {W : Scheme.{u}}
    (n : W ⟶ pullback T.hom (𝒰.f a)) {k : W ⟶ T.left} {t : W ⟶ 𝒰.X a}
    (h₁ : n ≫ pullback.fst _ _ = k) (h₂ : n ≫ pullback.snd _ _ = t)
    (h : k ≫ T.hom = t ≫ 𝒰.f a) :
    n ≫ unitPoint (e a) (pullback.snd T.hom (𝒰.f a)) (z.unit a) =
      unitPoint (e a) t (z.at a k t h) := by
  have hn : n = pullback.lift k t h := by
    apply pullback.hom_ext
    · rw [h₁, pullback.lift_fst]
    · rw [h₂, pullback.lift_snd]
  rw [comp_unitPoint, h₂, UnitSections.at, hn]

/-- The underlying morphism glued from local coordinates. -/
def ofUnitSectionsLeft (he : IsLineTransition e g) (z : UnitSections g T) : T.left ⟶ L.left :=
  Scheme.Cover.glueMorphisms (𝒰.pullback₁ T.hom)
    (fun a => unitPoint (e a) (pullback.snd T.hom (𝒰.f a)) (z.unit a)) (fun a b => by
      let p := pullback.fst (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b))
      let q := pullback.snd (pullback.fst T.hom (𝒰.f a)) (pullback.fst T.hom (𝒰.f b))
      have hpq : q ≫ pullback.fst _ _ = p ≫ pullback.fst _ _ := pullback.condition.symm
      have hs : (p ≫ pullback.fst _ _) ≫ T.hom = (p ≫ pullback.snd _ _) ≫ 𝒰.f a := by
        rw [Category.assoc, pullback.condition, Category.assoc]
      have ht : (p ≫ pullback.fst _ _) ≫ T.hom = (q ≫ pullback.snd _ _) ≫ 𝒰.f b := by
        rw [← hpq, Category.assoc, pullback.condition, Category.assoc]
      exact (comp_unitPoint_unit z a p rfl rfl hs).trans
        ((unitPoint_eq he z a b _ _ _ hs ht).trans (comp_unitPoint_unit z b q hpq rfl ht).symm))

theorem fst_ofUnitSectionsLeft (he : IsLineTransition e g) (z : UnitSections g T) (a : 𝒰.I₀) :
    pullback.fst T.hom (𝒰.f a) ≫ ofUnitSectionsLeft he z =
      unitPoint (e a) (pullback.snd T.hom (𝒰.f a)) (z.unit a) :=
  Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ T.hom) _ _ a

/-- The morphism to `L` with given coordinates. -/
def ofUnitSections (he : IsLineTransition e g) (z : UnitSections g T) : T ⟶ L :=
  Over.homMk (ofUnitSectionsLeft he z) (by
    have key : ∀ a : 𝒰.I₀, pullback.fst T.hom (𝒰.f a) ≫ ofUnitSectionsLeft he z ≫ L.hom =
        pullback.fst T.hom (𝒰.f a) ≫ T.hom := fun a => by
      rw [← Category.assoc, fst_ofUnitSectionsLeft, unitPoint_hom, pullback.condition]
    exact Scheme.Cover.hom_ext (𝒰.pullback₁ T.hom) _ _ key)

theorem comp_ofUnitSections (he : IsLineTransition e g) (z : UnitSections g T) (a : 𝒰.I₀)
    {W : Scheme.{u}} (k : W ⟶ T.left) (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) :
    k ≫ (ofUnitSections he z).left = unitPoint (e a) t (z.at a k t h) := by
  have hk : pullback.lift k t h ≫ pullback.fst T.hom (𝒰.f a) = k := pullback.lift_fst _ _ _
  conv_lhs => rw [← hk, Category.assoc]
  exact (congrArg (_ ≫ ·) (fst_ofUnitSectionsLeft he z a)).trans
    (comp_unitPoint_unit z a _ hk (pullback.lift_snd _ _ _) h)

/-- The coordinates of the morphism defined by a family of units. -/
theorem lineCoord_ofUnitSections (he : IsLineTransition e g) (z : UnitSections g T) (a : 𝒰.I₀)
    {W : Scheme.{u}} (k : W ⟶ T.left) (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) :
    lineCoord (e a).hom (k ≫ (ofUnitSections he z).left) t (pullback_point_hom _ a h) =
      z.at a k t h :=
  (lineCoord_congr _ (comp_ofUnitSections he z a k t h) rfl _ (unitPoint_hom _ _ _)).trans
    (lineCoord_unitPoint _ _ _ _)

/-- Morphisms to `L` are determined by their coordinates. -/
theorem line_hom_ext (e : LineTrivialization 𝒰 L) {m n : T ⟶ L}
    (H : ∀ (a : 𝒰.I₀) {W : Scheme.{u}} (k : W ⟶ T.left) (t : W ⟶ 𝒰.X a)
      (h : k ≫ T.hom = t ≫ 𝒰.f a),
      lineCoord (e a).hom (k ≫ m.left) t (pullback_point_hom m a h) =
        lineCoord (e a).hom (k ≫ n.left) t (pullback_point_hom n a h)) : m = n := by
  apply Over.OverMorphism.ext
  exact Scheme.Cover.hom_ext (𝒰.pullback₁ T.hom) _ _ fun a =>
    lineCoord_injective (e a) (H a _ _ pullback.condition)

/-- A locally trivial bundle of punctured lines represents the families of units with its
transition rule. -/
def unitSectionsEquiv (he : IsLineTransition e g) (T : Over U) : (T ⟶ L) ≃ UnitSections g T where
  toFun := toUnitSections he
  invFun := ofUnitSections he
  left_inv m := line_hom_ext e fun a W k t h => by
    rw [lineCoord_ofUnitSections he _ a k t h, toUnitSections_at]
  right_inv z := by
    ext1
    funext a
    exact (lineCoord_ofUnitSections he z a _ _ pullback.condition).trans (z.unit_eq_at a).symm

theorem unitSectionsEquiv_at (he : IsLineTransition e g) (m : T ⟶ L) (a : 𝒰.I₀)
    {W : Scheme.{u}} (k : W ⟶ T.left) (t : W ⟶ 𝒰.X a) (h : k ≫ T.hom = t ≫ 𝒰.f a) :
    (unitSectionsEquiv he T m).at a k t h =
      lineCoord (e a).hom (k ≫ m.left) t (pullback_point_hom m a h) :=
  toUnitSections_at he m a k t h

/-- The passage from a nonzero vector to the dual vector with value `1` on it. -/
def dualHom (he : IsLineTransition e g) (he' : IsLineTransition e' fun a b => (g a b)⁻¹) :
    L ⟶ L' := ofUnitSections he' (toUnitSections he (𝟙 L)).inv

/-- In every frame the dual vector has the inverse coordinate. -/
theorem lineCoord_dualHom (he : IsLineTransition e g)
    (he' : IsLineTransition e' fun a b => (g a b)⁻¹) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ L.left) (t : W ⟶ 𝒰.X a) (h : p ≫ L.hom = t ≫ 𝒰.f a) :
    lineCoord (e' a).hom (p ≫ (dualHom he he').left) t (pullback_point_hom _ a h) =
      (lineCoord (e a).hom p t h)⁻¹ := by
  rw [dualHom, lineCoord_ofUnitSections he' _ a p t h, UnitSections.inv_at, toUnitSections_at]
  exact congrArg (·⁻¹) (lineCoord_congr _ (Category.comp_id p) rfl _ _)

/-- Dual bundles have isomorphic complements of the zero section. -/
def dualIso (he : IsLineTransition e g) (he' : IsLineTransition e' fun a b => (g a b)⁻¹) :
    L ≅ L' :=
  have he'' : IsLineTransition e fun a b => ((g a b)⁻¹)⁻¹ := by simpa only [inv_inv] using he
  { hom := dualHom he he'
    inv := dualHom he' he''
    hom_inv_id := line_hom_ext e fun a W k t h => by
      have h₁ := pullback_point_hom (dualHom he he') a h
      refine (lineCoord_congr _ (Category.assoc k _ _).symm rfl _ (pullback_point_hom _ a h₁)).trans
        ((lineCoord_dualHom he' he'' a _ t h₁).trans ?_)
      rw [lineCoord_dualHom he he' a k t h, inv_inv]
      exact lineCoord_congr _ (Category.comp_id k).symm rfl _ _
    inv_hom_id := line_hom_ext e' fun a W k t h => by
      have h₁ := pullback_point_hom (dualHom he' he'') a h
      refine (lineCoord_congr _ (Category.assoc k _ _).symm rfl _ (pullback_point_hom _ a h₁)).trans
        ((lineCoord_dualHom he he' a _ t h₁).trans ?_)
      rw [lineCoord_dualHom he' he'' a k t h, inv_inv]
      exact lineCoord_congr _ (Category.comp_id k).symm rfl _ _ }

end UnitSections

/-! ### Twists over the complement of a hypersurface -/

section Projective

open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)

section Twist

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (c : ℤ)

/-- Families of units on the parts of `T` satisfying `z a = (x b / x a) ^ c * z b`. -/
abbrev TwistUnits (T : Over (frameBase F).toScheme) : Type :=
  UnitSections (𝒰 := frameCover F) (fun a b => frameOverlapUnit hF a b ^ c) T

variable {hF c} in
theorem twist_point_hom {T : Over (frameBase F).toScheme} (m : T ⟶ puncturedTwist hF c)
    (a : Fin (κ + 1)) {W : Scheme.{0}} {k : W ⟶ T.left} {t : W ⟶ (frameCover F).X a}
    (h : k ≫ T.hom = t ≫ (frameCover F).f a) :
    (k ≫ m.left) ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a := by
  rw [Category.assoc, Over.w, h]

/-- Morphisms to the nonzero vectors of `𝒪(c)` are families of units with its transition rule. -/
def puncturedTwistEquiv (T : Over (frameBase F).toScheme) :
    (T ⟶ puncturedTwist hF c) ≃ TwistUnits hF c T :=
  unitSectionsEquiv (twist_isLineTransition hF c) T

theorem puncturedTwistEquiv_at {T : Over (frameBase F).toScheme} (m : T ⟶ puncturedTwist hF c)
    (a : Fin (κ + 1)) {W : Scheme.{0}} (k : W ⟶ T.left) (t : W ⟶ (frameCover F).X a)
    (h : k ≫ T.hom = t ≫ (frameCover F).f a) :
    (puncturedTwistEquiv hF c T m).at a k t h =
      puncturedTwistCoord hF c a (k ≫ m.left) t (twist_point_hom m a h) :=
  unitSectionsEquiv_at (twist_isLineTransition hF c) m a k t h

theorem twist_neg_isLineTransition :
    IsLineTransition (twistTrivialization hF (-c)) fun a b => (frameOverlapUnit hF a b ^ c)⁻¹ := by
  simpa only [zpow_neg] using twist_isLineTransition hF (-c)

/-- The passage to the dual vector identifies the nonzero vectors of `𝒪(c)` and `𝒪(-c)`. -/
def puncturedTwistDual : puncturedTwist hF c ≅ puncturedTwist hF (-c) :=
  dualIso (twist_isLineTransition hF c) (twist_neg_isLineTransition hF c)

/-- In every frame the dual vector has the inverse coordinate. -/
theorem puncturedTwistDual_coord (a : Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ (puncturedTwist hF c).left) (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF c).hom = t ≫ (frameCover F).f a) :
    puncturedTwistCoord hF (-c) a (p ≫ (puncturedTwistDual hF c).hom.left) t
        (twist_point_hom _ a h) = (puncturedTwistCoord hF c a p t h)⁻¹ :=
  lineCoord_dualHom (twist_isLineTransition hF c) (twist_neg_isLineTransition hF c) a p t h

/-- The nowhere vanishing section of `𝒪(ℓ)` defined by `F`, given by the units `F / x a ^ ℓ`. -/
def equationUnits (T : Over (frameBase F).toScheme) : TwistUnits hF ℓ T where
  unit a := unitsMap (pullback.snd T.hom ((frameCover F).f a)) (equationUnit hF a)
  change a b W k s t hs ht := by
    have h := (congrArg (unitsMap (pullback.lift s t (hs.symm.trans ht)))
      (unitsMap_equationUnit hF a b)).trans (map_mul _ _ _)
    have h₁ := (unitsMap_comp (pullback.lift s t (hs.symm.trans ht)) (pullback.fst _ _)
      (equationUnit hF a)).symm.trans (unitsMap_congr (pullback.lift_fst _ _ _) _)
    have h₂ := (unitsMap_comp (pullback.lift s t (hs.symm.trans ht)) (pullback.snd _ _)
      (equationUnit hF b)).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
    have h₃ := (unitsMap_comp (pullback.lift k s hs) (pullback.snd _ _)
      (equationUnit hF a)).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
    have h₄ := (unitsMap_comp (pullback.lift k t ht) (pullback.snd _ _)
      (equationUnit hF b)).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)
    exact h₃.trans (h₁.symm.trans (h.trans (congrArg (_ * ·) (h₂.trans h₄.symm))))

theorem equationUnits_at (T : Over (frameBase F).toScheme) (a : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ T.left) (t : W ⟶ (frameCover F).X a) (h : k ≫ T.hom = t ≫ (frameCover F).f a) :
    (equationUnits hF T).at a k t h = unitsMap t (equationUnit hF a) :=
  (unitsMap_comp _ _ _).symm.trans (unitsMap_congr (pullback.lift_snd _ _ _) _)

/-- The section of the nonzero vectors of `𝒪(ℓ)` defined by `F`, over any `T`. -/
def equationHom (T : Over (frameBase F).toScheme) : T ⟶ puncturedTwist hF ℓ :=
  (puncturedTwistEquiv hF ℓ T).symm (equationUnits hF T)

theorem equationHom_coord (T : Over (frameBase F).toScheme) (a : Fin (κ + 1)) {W : Scheme.{0}}
    (k : W ⟶ T.left) (t : W ⟶ (frameCover F).X a) (h : k ≫ T.hom = t ≫ (frameCover F).f a) :
    puncturedTwistCoord hF ℓ a (k ≫ (equationHom hF T).left) t (twist_point_hom _ a h) =
      unitsMap t (equationUnit hF a) :=
  (lineCoord_ofUnitSections (twist_isLineTransition hF ℓ) (equationUnits hF T) a k t h).trans
    (equationUnits_at hF T a k t h)

end Twist

/-! ### The affine cone -/

/-- The open subset `D(F)` of affine space. -/
abbrev cone (F : MvPolynomial (Fin (κ + 1)) ℂ) : Scheme.{0} := Spec (.of (Localization.Away F))

section Points

variable {V W : Scheme.{0}}

/-- Pullback of functions on `D(F)`. -/
def conePull (m : V ⟶ cone F) : Localization.Away F →+* Γ(V, ⊤) :=
  (specHomEquiv V (.of (Localization.Away F)) m).hom

/-- The coordinates of a point of `D(F)`. -/
def coneCoord (m : V ⟶ cone F) (i : Fin (κ + 1)) : Γ(V, ⊤) :=
  conePull m (algebraMap _ _ (x i))

/-- The point of `D(F)` defined by a ring homomorphism. -/
def coneMk (θ : Localization.Away F →+* Γ(V, ⊤)) : V ⟶ cone F :=
  (specHomEquiv V (.of (Localization.Away F))).symm (CommRingCat.ofHom θ)

@[simp] theorem conePull_coneMk (θ : Localization.Away F →+* Γ(V, ⊤)) :
    conePull (coneMk θ) = θ :=
  congrArg CommRingCat.Hom.hom (Equiv.apply_symm_apply _ _)

theorem conePull_injective {m n : V ⟶ cone F} (h : conePull m = conePull n) : m = n :=
  (specHomEquiv V (.of (Localization.Away F))).injective (CommRingCat.hom_ext h)

theorem conePull_comp (k : W ⟶ V) (m : V ⟶ cone F) :
    conePull (k ≫ m) = k.appTop.hom.comp (conePull m) := by
  refine congrArg CommRingCat.Hom.hom (?_ : (Scheme.ΓSpecIso _).inv ≫ (k ≫ m).appTop =
    ((Scheme.ΓSpecIso _).inv ≫ m.appTop) ≫ k.appTop)
  rw [Scheme.Hom.comp_appTop, Category.assoc]

theorem coneCoord_comp (k : W ⟶ V) (m : V ⟶ cone F) (i : Fin (κ + 1)) :
    coneCoord (k ≫ m) i = k.appTop.hom (coneCoord m i) := by
  rw [coneCoord, conePull_comp]
  rfl

theorem isUnit_conePull (m : V ⟶ cone F) : IsUnit (conePull m (algebraMap _ _ F)) :=
  (IsLocalization.Away.algebraMap_isUnit F).map _

end Points

/-- Functions of degree zero on `D₊(F)`, pulled back along a morphism to `D₊(F)`. -/
def basePull {V : Scheme.{0}} (n : V ⟶ (frameBase F).toScheme) : Away 𝒜 F →+* Γ(V, ⊤) :=
  n.appTop.hom.comp (fractionHom (W := frameBase F) (t := F) le_rfl)

/-- The affine open subset `D₊(F)` as a spectrum. -/
def baseIsoSpec (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) : (frameBase F).toScheme ≅ Spec (.of (Away 𝒜 F)) :=
  Proj.basicOpenIsoSpec 𝒜 F hF hℓ

theorem specHomEquiv_baseIsoSpec (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) {V : Scheme.{0}}
    (n : V ⟶ (frameBase F).toScheme) :
    specHomEquiv V (.of (Away 𝒜 F)) (n ≫ (baseIsoSpec hF hℓ).hom) =
      CommRingCat.ofHom (basePull n) := by
  have h₁ : fractionHom (W := frameBase F) (t := F) le_rfl =
      (Proj.awayToSection 𝒜 F ≫ (Proj.basicOpen 𝒜 F).topIso.inv).hom := by
    refine congrArg CommRingCat.Hom.hom (congrArg (Proj.awayToSection 𝒜 F ≫ ·) ?_)
    refine (congrArg (· ≫ (Proj.basicOpen 𝒜 F).topIso.inv)
      ((projSpace κ).presheaf.map_id _)).trans (Category.id_comp _)
  have h₂ : (Scheme.ΓSpecIso (.of (Away 𝒜 F))).inv ≫ (baseIsoSpec hF hℓ).hom.appTop =
      CommRingCat.ofHom (fractionHom (W := frameBase F) (t := F) le_rfl) := by
    rw [h₁]
    exact (Iso.inv_comp_eq _).mpr (Proj.basicOpenToSpec_app_top 𝒜 F)
  change (Scheme.ΓSpecIso _).inv ≫ (n ≫ (baseIsoSpec hF hℓ).hom).appTop = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, h₂]
  rfl

/-- The projection `x ↦ [x]` from `D(F)` to `D₊(F)`. -/
def coneProj (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) : cone F ⟶ (frameBase F).toScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (Away 𝒜 F) (Localization.Away F))) ≫
    (baseIsoSpec hF hℓ).inv

/-- A point of `D(F)` lies over a point of `D₊(F)` when functions of degree zero have the same
values. -/
theorem comp_coneProj_eq_iff (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) {V : Scheme.{0}} (m : V ⟶ cone F)
    (n : V ⟶ (frameBase F).toScheme) :
    m ≫ coneProj hF hℓ = n ↔ ∀ s : Away 𝒜 F, conePull m s.val = basePull n s := by
  rw [coneProj, ← Category.assoc, Iso.comp_inv_eq,
    ← (specHomEquiv V (.of (Away 𝒜 F))).injective.eq_iff, specHomEquiv_baseIsoSpec,
    specHomEquiv_comp_specMap]
  constructor
  · intro h s
    exact ConcreteCategory.congr_hom h s
  · intro h
    ext s
    exact h s

/-- The projection of `D(F)` is compatible with constants. -/
theorem conePull_C (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) {V : Scheme.{0}} (m : V ⟶ cone F) (r : ℂ) :
    conePull m (algebraMap (MvPolynomial (Fin (κ + 1)) ℂ) _ (MvPolynomial.C r)) =
      basePull (m ≫ coneProj hF hℓ) (constAway F r) :=
  (congrArg (conePull m) (constAway_val F r).symm).trans
    ((comp_coneProj_eq_iff hF hℓ m _).mp rfl (constAway F r))

/-- Points of `D(F)` are determined by their coordinates and their image in `D₊(F)`. -/
theorem cone_hom_ext (hF : F ∈ 𝒜 ℓ) (hℓ : 0 < ℓ) {V : Scheme.{0}} {m n : V ⟶ cone F}
    (h : m ≫ coneProj hF hℓ = n ≫ coneProj hF hℓ) (h' : ∀ i, coneCoord m i = coneCoord n i) :
    m = n := by
  apply conePull_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers F) (MvPolynomial.ringHom_ext ?_ h')
  intro r
  exact (conePull_C hF hℓ m r).trans ((congrArg (fun k => basePull k _) h).trans
    (conePull_C hF hℓ n r).symm)

/-! ### Points over a member of the cover -/

section Chart

variable {V : Scheme.{0}} {a : Fin (κ + 1)}

/-- Fractions on a member of the cover, pulled back along a morphism to it. -/
def piecePull (ψ : V ⟶ (frameOpen F a).toScheme) : Away 𝒜 (frameDen F a) →+* Γ(V, ⊤) :=
  ψ.appTop.hom.comp (fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl)

theorem basePull_comp_f (ψ : V ⟶ (frameOpen F a).toScheme) (s : Away 𝒜 F) :
    basePull (ψ ≫ (frameCover F).f a) s =
      piecePull ψ (awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) s) := by
  refine (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop ψ ((frameCover F).f a)) _).trans ?_
  refine congrArg ψ.appTop.hom ((homOfLE_fractionHom (frameOpen_le F a) le_rfl s).trans ?_)
  exact (fractionHom_awayMap (frameVar_mem a) rfl _ _ s).symm

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

omit hF in
theorem coneFraction_num_mem (hℓ : 0 < ℓ) (a i : Fin (κ + 1)) :
    x i * x a ^ (ℓ - 1) ∈ 𝒜 (1 • ℓ) := by
  have h : x i * x a ^ (ℓ - 1) ∈ 𝒜 (1 + 1 * (ℓ - 1)) :=
    (MvPolynomial.isHomogeneous_X ℂ i).mul ((MvPolynomial.isHomogeneous_X ℂ a).pow (ℓ - 1))
  have e : 1 + 1 * (ℓ - 1) = 1 • ℓ := by
    rw [one_mul, one_smul]
    omega
  exact e ▸ h

/-- The fraction `x i * x a ^ (ℓ - 1) / F`. -/
def coneFraction (hℓ : 0 < ℓ) (a i : Fin (κ + 1)) : Away 𝒜 F :=
  Away.mk 𝒜 hF 1 (x i * x a ^ (ℓ - 1)) (coneFraction_num_mem hℓ a i)

theorem coneFraction_val (hℓ : 0 < ℓ) (a i : Fin (κ + 1)) :
    (coneFraction hF hℓ a i).val * algebraMap _ (Localization.Away F) F =
      algebraMap _ _ (x i) * algebraMap _ _ (x a) ^ (ℓ - 1) := by
  rw [coneFraction, Away.val_mk, ← Localization.mk_one_eq_algebraMap,
    ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_pow,
    Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, one_pow]
  ring

theorem awayMap_coneFraction_self (hℓ : 0 < ℓ) (a : Fin (κ + 1)) :
    awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (coneFraction hF hℓ a a) *
      frameF hF a = 1 := by
  rw [coneFraction, awayMap_mk, frameF_val, ext_iff_val, val_mul, val_one, Away.val_mk,
    Away.val_mk, Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, frameDen, Nat.add_sub_cancel]
  ring

theorem awayMap_coneFraction (hℓ : 0 < ℓ) (a i : Fin (κ + 1)) :
    awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (coneFraction hF hℓ a i) =
      normalizedCoord hF a i *
        awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (coneFraction hF hℓ a a) := by
  rw [coneFraction, coneFraction, normalizedCoord, awayMap_mk, awayMap_mk, ext_iff_val, val_mul,
    Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, frameDen]
  ring

section Point

variable {hF} {hℓ : 0 < ℓ} {m : V ⟶ cone F} {ψ : V ⟶ (frameOpen F a).toScheme}

theorem conePull_coneFraction (h : m ≫ coneProj hF hℓ = ψ ≫ (frameCover F).f a)
    (i : Fin (κ + 1)) :
    piecePull ψ (awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (coneFraction hF hℓ a i)) *
      conePull m (algebraMap _ _ F) = coneCoord m i * coneCoord m a ^ (ℓ - 1) := by
  rw [← basePull_comp_f, ← (comp_coneProj_eq_iff hF hℓ m _).mp h, ← map_mul, coneFraction_val,
    map_mul, map_pow]
  rfl

/-- Over `D₊(F * x a)` the coordinate `x a` is a unit. -/
theorem isUnit_coneCoord (h : m ≫ coneProj hF hℓ = ψ ≫ (frameCover F).f a) :
    IsUnit (coneCoord m a) := by
  have h₁ := (IsUnit.of_mul_eq_one _ (awayMap_coneFraction_self hF hℓ a)).map (piecePull ψ)
  have h₂ := h₁.mul (isUnit_conePull m)
  rw [conePull_coneFraction h] at h₂
  exact isUnit_of_mul_isUnit_left h₂

/-- The coordinates of a point `x` are `x i = (x i / x a) * x a`. -/
theorem coneCoord_eq (h : m ≫ coneProj hF hℓ = ψ ≫ (frameCover F).f a) (i : Fin (κ + 1)) :
    coneCoord m i = pointCol hF ψ i * coneCoord m a := by
  apply ((isUnit_coneCoord h).pow (ℓ - 1)).mul_right_cancel
  rw [← conePull_coneFraction h i, awayMap_coneFraction, map_mul, mul_assoc,
    conePull_coneFraction h a, mul_assoc]
  rfl

/-- The value of `F` at a point `x` is `x a ^ ℓ * (F / x a ^ ℓ)`. -/
theorem conePull_equation (h : m ≫ coneProj hF hℓ = ψ ≫ (frameCover F).f a) :
    conePull m (algebraMap _ _ F) = coneCoord m a ^ ℓ * unitsMap ψ (equationUnit hF a) := by
  have h₁ := congrArg (piecePull ψ) (awayMap_coneFraction_self hF hℓ a)
  rw [map_mul, map_one] at h₁
  have h₂ := conePull_coneFraction h a
  rw [← pow_succ', Nat.sub_add_cancel hℓ] at h₂
  rw [← h₂, mul_right_comm]
  exact ((congrArg (· * _) h₁).trans (one_mul _)).symm

end Point

/-! ### The vector with given coordinate -/

/-- The value of a form at the column `(u * x i / x a)_i`. -/
theorem eval_smul_pointCol (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)) {n : ℕ}
    {G : MvPolynomial (Fin (κ + 1)) ℂ} (hG : G ∈ 𝒜 n) :
    MvPolynomial.eval₂ (constHom ψ) (u • pointCol hF ψ) G =
      u ^ n * piecePull ψ
        (MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) G) := by
  rw [← MvPolynomial.eval_map]
  refine ((MvPolynomial.IsHomogeneous.map hG _).eval_smul u _).trans ?_
  rw [MvPolynomial.eval_map]
  exact congrArg (_ * ·) (MvPolynomial.hom_eval₂ G _ (piecePull ψ) _).symm

theorem isUnit_eval_equation (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)ˣ) :
    IsUnit (MvPolynomial.eval₂Hom (constHom ψ) ((u : Γ(V, ⊤)) • pointCol hF ψ) F) := by
  change IsUnit (MvPolynomial.eval₂ _ _ F)
  rw [eval_smul_pointCol hF ψ _ hF, eval_normalizedCoord_self]
  exact (u.isUnit.pow ℓ).mul ((frameF hF a).isUnit.map _)

/-- The point `(u * x i / x a)_i` of `D(F)`. -/
def conePoint (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)ˣ) : V ⟶ cone F :=
  coneMk (IsLocalization.Away.lift F (isUnit_eval_equation hF ψ u))

theorem conePull_conePoint (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)ˣ)
    (G : MvPolynomial (Fin (κ + 1)) ℂ) : conePull (conePoint hF ψ u) (algebraMap _ _ G) =
      MvPolynomial.eval₂ (constHom ψ) ((u : Γ(V, ⊤)) • pointCol hF ψ) G := by
  rw [conePoint, conePull_coneMk]
  exact IsLocalization.Away.lift_eq F (isUnit_eval_equation hF ψ u) G

theorem coneCoord_conePoint (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)ˣ)
    (i : Fin (κ + 1)) : coneCoord (conePoint hF ψ u) i = u * pointCol hF ψ i := by
  rw [coneCoord, conePull_conePoint, MvPolynomial.eval₂_X]
  rfl

theorem awayMap_mul_frameF_pow (a : Fin (κ + 1)) (n : ℕ) {G : MvPolynomial (Fin (κ + 1)) ℂ}
    (hG : G ∈ 𝒜 (n • ℓ)) :
    awayMap 𝒜 (frameVar_mem a) (rfl : frameDen F a = _) (Away.mk 𝒜 hF n G hG) *
        (frameF hF a : Away 𝒜 (frameDen F a)) ^ n =
      MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a) G := by
  rw [awayMap_mk, frameF_val, ext_iff_val, val_mul, val_pow, eval_normalizedCoord hF a hG,
    Away.val_mk, Away.val_mk, Localization.mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, SubmonoidClass.coe_pow, frameDen, smul_eq_mul]
  ring

/-- The point `(u * x i / x a)_i` lies over the given point of `D₊(F * x a)`. -/
theorem conePoint_proj (hℓ : 0 < ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) (u : Γ(V, ⊤)ˣ) :
    conePoint hF ψ u ≫ coneProj hF hℓ = ψ ≫ (frameCover F).f a := by
  rw [comp_coneProj_eq_iff]
  intro s
  obtain ⟨n, G, hG, rfl⟩ := Away.mk_surjective 𝒜 hF s
  rw [basePull_comp_f]
  have hU : IsUnit (conePull (conePoint hF ψ u) (algebraMap _ _ F)) := isUnit_conePull _
  apply (hU.pow n).mul_right_cancel
  have e : (Away.mk 𝒜 hF n G hG).val * algebraMap _ (Localization.Away F) F ^ n =
      algebraMap _ _ G := by
    rw [Away.val_mk, ← map_pow, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, Submonoid.coe_one]
    ring
  rw [← map_pow, ← map_mul, e, map_pow, conePull_conePoint, conePull_conePoint,
    eval_smul_pointCol hF ψ _ hG, eval_smul_pointCol hF ψ _ hF, eval_normalizedCoord_self,
    ← awayMap_mul_frameF_pow hF a n hG, map_mul, map_pow, mul_pow, ← pow_mul, smul_eq_mul,
    mul_comm ℓ n]
  ring

end Chart

/-! ### The comparison -/

section Comparison

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hℓ : 0 < ℓ)

/-- The affine cone over `D₊(F)`. -/
def coneOver : Over (frameBase F).toScheme := Over.mk (coneProj hF hℓ)

/-- The coordinates `x a` satisfy the transition rule of `𝒪(-1)`. -/
def coneUnits : TwistUnits hF (-1) (coneOver hF hℓ) where
  unit a := (isUnit_coneCoord (hF := hF) (hℓ := hℓ)
    (m := pullback.fst (coneOver hF hℓ).hom ((frameCover F).f a))
    (ψ := pullback.snd _ _) pullback.condition).unit
  change a b W k s t hs ht := by
    have hv (c : Fin (κ + 1)) (r : W ⟶ (frameCover F).X c)
        (hr : k ≫ (coneOver hF hℓ).hom = r ≫ (frameCover F).f c) :
        (pullback.lift k r hr).appTop.hom
          (coneCoord (pullback.fst (coneOver hF hℓ).hom ((frameCover F).f c)) c) =
            coneCoord k c :=
      (coneCoord_comp (pullback.lift k r hr) (pullback.fst _ _) c).symm.trans
        (congrArg (coneCoord · c) (pullback.lift_fst _ _ _))
    have h : Overlap s t := hs.symm.trans ht
    have hu := (unitsMap_frameOverlapUnit_zpow hF (-1) h).trans (zpow_neg_one _)
    refine Eq.trans (eq_inv_mul_iff_mul_eq.mpr ?_) (congrArg (· * _) hu.symm)
    refine Units.ext ((congrArg₂ (· * ·) (h.unit_eq hF) (hv a s hs)).trans ?_)
    exact (coneCoord_eq (hF := hF) (hℓ := hℓ) hs b).symm.trans (hv b t ht).symm

/-- The morphism `x ↦ ([x], x)` from `D(F)` to the nonzero vectors of `𝒪(-1)`. -/
def coneHom : coneOver hF hℓ ⟶ puncturedTwist hF (-1) :=
  (puncturedTwistEquiv hF (-1) _).symm (coneUnits hF hℓ)

/-- The coordinate of the vector `x` in the frame `x a ^ (-1)` is `x a`. -/
theorem coneHom_coord (a : Fin (κ + 1)) {W : Scheme.{0}} (k : W ⟶ cone F)
    (t : W ⟶ (frameCover F).X a) (h : k ≫ coneProj hF hℓ = t ≫ (frameCover F).f a) :
    (puncturedTwistCoord hF (-1) a (k ≫ (coneHom hF hℓ).left) t
      (twist_point_hom (coneHom hF hℓ) a h) : Γ(W, ⊤)) = coneCoord k a := by
  refine (congrArg Units.val (lineCoord_ofUnitSections (twist_isLineTransition hF (-1))
    (coneUnits hF hℓ) a k t h)).trans ?_
  refine (coneCoord_comp _ _ a).symm.trans ?_
  exact congrArg (coneCoord · a) (pullback.lift_fst _ _ _)

theorem comp_coneHom_injective {W : Scheme.{0}} {m n : W ⟶ cone F}
    (h : m ≫ (coneHom hF hℓ).left = n ≫ (coneHom hF hℓ).left) : m = n := by
  have hw (k : W ⟶ cone F) : (k ≫ (coneHom hF hℓ).left) ≫ (puncturedTwist hF (-1)).hom =
      k ≫ coneProj hF hℓ :=
    (Category.assoc _ _ _).trans (congrArg (k ≫ ·) (Over.w (coneHom hF hℓ)))
  have hp : m ≫ coneProj hF hℓ = n ≫ coneProj hF hℓ :=
    (hw m).symm.trans ((congrArg (· ≫ (puncturedTwist hF (-1)).hom) h).trans (hw n))
  refine Scheme.Cover.hom_ext ((frameCover F).pullback₁ (m ≫ coneProj hF hℓ)) _ _ fun a => ?_
  change pullback.fst (m ≫ coneProj hF hℓ) ((frameCover F).f a) ≫ m = pullback.fst _ _ ≫ n
  have hm : (pullback.fst (m ≫ coneProj hF hℓ) ((frameCover F).f a) ≫ m) ≫ coneProj hF hℓ =
      pullback.snd _ _ ≫ (frameCover F).f a := by rw [Category.assoc, pullback.condition]
  have hn : (pullback.fst (m ≫ coneProj hF hℓ) ((frameCover F).f a) ≫ n) ≫ coneProj hF hℓ =
      pullback.snd _ _ ≫ (frameCover F).f a := by
    rw [Category.assoc, ← hp, pullback.condition]
  have ha : coneCoord (pullback.fst (m ≫ coneProj hF hℓ) ((frameCover F).f a) ≫ m) a =
      coneCoord (pullback.fst (m ≫ coneProj hF hℓ) ((frameCover F).f a) ≫ n) a := by
    rw [← coneHom_coord hF hℓ a _ _ hm, ← coneHom_coord hF hℓ a _ _ hn]
    exact congrArg Units.val (lineCoord_congr _ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)) rfl _ _)
  refine cone_hom_ext hF hℓ (hm.trans hn.symm) fun i => ?_
  rw [coneCoord_eq hm i, coneCoord_eq hn i, ha]

/-- The vector of `D(F)` defined by a nonzero vector of `𝒪(-1)` over a member of the cover. -/
theorem conePoint_coneHom (a : Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ (puncturedTwist hF (-1)).left) (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF (-1)).hom = t ≫ (frameCover F).f a) :
    conePoint hF t (puncturedTwistCoord hF (-1) a p t h) ≫ (coneHom hF hℓ).left = p := by
  have hc := conePoint_proj hF hℓ t (puncturedTwistCoord hF (-1) a p t h)
  refine lineCoord_injective (twistTrivialization hF (-1) a)
    (hp := twist_point_hom (coneHom hF hℓ) a hc) (hq := h) (Units.ext ?_)
  refine (coneHom_coord hF hℓ a _ t hc).trans ((coneCoord_conePoint hF t _ a).trans ?_)
  exact (congrArg (_ * ·) (pointCol_self hF t)).trans (mul_one _)

/-- The inverse morphism on the part above a member of the cover. -/
def coneInvPiece (a : Fin (κ + 1)) :
    pullback (puncturedTwist hF (-1)).hom ((frameCover F).f a) ⟶ cone F :=
  conePoint hF (pullback.snd (puncturedTwist hF (-1)).hom ((frameCover F).f a))
    (puncturedTwistCoord hF (-1) a (pullback.fst _ _) (pullback.snd _ _) pullback.condition)

theorem coneInvPiece_coneHom (a : Fin (κ + 1)) :
    coneInvPiece hF a ≫ (coneHom hF hℓ).left = pullback.fst _ _ :=
  conePoint_coneHom hF hℓ a _ _ _

/-- The inverse morphism, sending a nonzero vector of `𝒪(-1)` to its coordinates. -/
def coneInv : (puncturedTwist hF (-1)).left ⟶ cone F :=
  Scheme.Cover.glueMorphisms ((frameCover F).pullback₁ (puncturedTwist hF (-1)).hom)
    (coneInvPiece hF) (fun a b => comp_coneHom_injective hF hℓ
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (coneInvPiece_coneHom hF hℓ a))).trans
        (pullback.condition.trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (coneInvPiece_coneHom hF hℓ b))).symm)))

theorem fst_coneInv (a : Fin (κ + 1)) :
    pullback.fst (puncturedTwist hF (-1)).hom ((frameCover F).f a) ≫ coneInv hF hℓ =
      coneInvPiece hF a :=
  Scheme.Cover.ι_glueMorphisms ((frameCover F).pullback₁ (puncturedTwist hF (-1)).hom) _ _ a

theorem coneInv_coneHom : coneInv hF hℓ ≫ (coneHom hF hℓ).left = 𝟙 _ := by
  have key : ∀ a : Fin (κ + 1), pullback.fst (puncturedTwist hF (-1)).hom ((frameCover F).f a) ≫
      coneInv hF hℓ ≫ (coneHom hF hℓ).left = pullback.fst _ _ ≫ 𝟙 _ := fun a =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fst_coneInv hF hℓ a)).trans
      ((coneInvPiece_coneHom hF hℓ a).trans (Category.comp_id _).symm))
  exact Scheme.Cover.hom_ext ((frameCover F).pullback₁ (puncturedTwist hF (-1)).hom) _ _ key

/-- The coordinates of the image of a nonzero vector are `u * x i / x a`. -/
theorem comp_coneInv (a : Fin (κ + 1)) {W : Scheme.{0}} (p : W ⟶ (puncturedTwist hF (-1)).left)
    (t : W ⟶ (frameCover F).X a)
    (h : p ≫ (puncturedTwist hF (-1)).hom = t ≫ (frameCover F).f a) :
    p ≫ coneInv hF hℓ = conePoint hF t (puncturedTwistCoord hF (-1) a p t h) :=
  comp_coneHom_injective hF hℓ (((Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) (coneInv_coneHom hF hℓ)).trans (Category.comp_id _))).trans
      (conePoint_coneHom hF hℓ a p t h).symm)

/-- The nonzero vectors of `𝒪(-1)` over `D₊(F)` are the open subset `D(F)` of affine space. -/
def coneIso : coneOver hF hℓ ≅ puncturedTwist hF (-1) :=
  Over.isoMk
    { hom := (coneHom hF hℓ).left
      inv := coneInv hF hℓ
      hom_inv_id := comp_coneHom_injective hF hℓ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (coneInv_coneHom hF hℓ)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
      inv_hom_id := coneInv_coneHom hF hℓ }
    (Over.w (coneHom hF hℓ))

theorem coneIso_hom : (coneIso hF hℓ).hom = coneHom hF hℓ := rfl

/-- The nonzero vectors of `𝒪(1)` over `D₊(F)` are the open subset `D(F)` of affine space. -/
def puncturedTwistOneIso : puncturedTwist hF 1 ≅ coneOver hF hℓ :=
  puncturedTwistDual hF 1 ≪≫ (coneIso hF hℓ).symm

end Comparison

end Projective

end LaurentCancellation
