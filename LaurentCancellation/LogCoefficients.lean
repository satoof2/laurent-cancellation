module

public import LaurentCancellation.Degree
public import LaurentCancellation.StandardAffineChart
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Descent of polynomial coefficients and recovery of homogeneous forms -/
@[expose] public section
noncomputable section
namespace LaurentCancellation.LogCoefficients
open MvPolynomial
open scoped LaurentPolynomial

section Fibre
variable {A J : Type*} [CommRing A]

private theorem constant_of_invert (p q : Polynomial A)
    (h : p.toLaurent = LaurentPolynomial.invert q.toLaurent) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [Polynomial.coeff_C, ite_eq_right hn]
  by_contra hc
  have hp : (n : ℤ) ∈ p.toLaurent.coeff.support := by
    rw [LaurentPolynomial.support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨n, Polynomial.mem_support_iff.mpr hc, rfl⟩
  rw [h, Finsupp.mem_support_iff, LaurentPolynomial.invert_apply, ← Finsupp.mem_support_iff,
      LaurentPolynomial.support_coeff_toLaurent] at hp
  obtain ⟨m, _, hm⟩ := Finset.mem_map.mp hp
  change (m : ℤ) = -(n : ℤ) at hm
  omega

open scoped Classical in
/-- Regard the selected variable as the polynomial variable, leaving all others as coefficients. -/
def inVariable (i : J) : MvPolynomial J A →+* Polynomial (MvPolynomial J A) :=
  eval₂Hom (Polynomial.C.comp C) fun j => if j = i then Polynomial.X else Polynomial.C (X j)

/-- On each one-coordinate overlap there is a polynomial in the reciprocal coordinate. -/
def RegularAtInfinity (p : MvPolynomial J A) : Prop :=
  ∀ i : J, ∃ q : MvPolynomial J A, (inVariable i p).toLaurent =
    LaurentPolynomial.invert (inVariable i q).toLaurent


private theorem kill_one {p : MvPolynomial J A} (h : RegularAtInfinity p)
    (i : J) (v w : J → MvPolynomial J A) (he : ∀ j, j ≠ i → v j = w j) :
    aeval v p = aeval w p := by
  classical
  obtain ⟨q, hq⟩ := h i
  have hh := constant_of_invert _ _ hq
  let E (t : MvPolynomial J A) :=
    (Polynomial.evalRingHom t).comp (inVariable (A := A) i)
  have ht : E (X i) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [E, inVariable]
    · intro j; by_cases hj : j = i <;> simp [E, inVariable, hj]
  have hv : (aeval v).toRingHom.comp (E 0) = (aeval w).toRingHom.comp (E 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [E, inVariable]
    · intro j
      by_cases hj : j = i
      · simp [E, inVariable, hj]
      · simp [E, inVariable, hj, he j hj]
  have hp : E 0 p = p := by
    calc
      _ = E (X i) p := by
        simp only [E, RingHom.comp_apply, Polynomial.coe_evalRingHom]
        rw [hh, Polynomial.eval_C, Polynomial.eval_C]
      _ = p := by rw [ht]; rfl
  simpa only [RingHom.comp_apply, hp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    DFunLike.congr_fun hv p

theorem RegularAtInfinity.eq_C [Finite J] {p : MvPolynomial J A} (h : RegularAtInfinity p) :
    p = C (constantCoeff p) := by
  classical
  let := Fintype.ofFinite J
  let v (s : Finset J) := fun j => if j ∈ s then (0 : MvPolynomial J A) else X j
  have hv (s : Finset J) : aeval (v s) p = p := by
    induction s using Finset.induction_on with
    | empty => simp [v]; rw [aeval_X_left]; rfl
    | @insert i s _ ih =>
      exact (kill_one h i _ _ (fun j hj => by simp [v, hj])).trans ih
  have he : (aeval (v Finset.univ)).toRingHom = C.comp (constantCoeff (σ := J) (R := A)) := by
    apply MvPolynomial.ringHom_ext <;> intro j <;> simp [v]
  exact (hv _).symm.trans (DFunLike.congr_fun he p)

theorem regularAtInfinity_C (a : A) : RegularAtInfinity (C a : MvPolynomial J A) := by
  intro i
  exact ⟨C a, by simp [inVariable]⟩

end Fibre

variable {κ D E : ℕ}
local notation "Idx" => Fin (κ + 1)
local notation "R" => MvPolynomial Idx ℂ
local notation "K" => FractionRing R


abbrev Chart (a : Idx) := MvPolynomial {i : Idx // i ≠ a} ℂ

/-- Evaluation on the affine chart recovers the normalized value of a form. -/
theorem eval_dehomog {L : Type*} [Field L] (φ : ℂ →+* L) (v : Idx → L)
    (a : Idx) (ha : v a ≠ 0) {P : R} (hp : P.IsHomogeneous D) :
    eval₂Hom φ (fun i : {i : Idx // i ≠ a} => v i / v a) (dehomogPoly a P) =
      eval₂Hom φ v P / v a ^ D := by
  have he : (eval₂Hom φ (fun i : {i : Idx // i ≠ a} => v i / v a)).comp (dehomogPoly a) =
      eval₂Hom φ ((v a)⁻¹ • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      rw [RingHom.comp_apply, dehomogPoly_X, eval₂Hom_X', Pi.smul_apply, smul_eq_mul]
      split
      · subst i; rw [map_one, inv_mul_cancel₀ ha]
      · rw [eval₂Hom_X', div_eq_mul_inv, mul_comm]
  rw [← RingHom.comp_apply, he]
  change eval₂ φ _ P = eval₂ φ v P / _
  rw [eval₂_eq_eval_map, eval₂_eq_eval_map, (hp.map φ).eval_smul,
    inv_pow, div_eq_mul_inv, mul_comm]

theorem clear_chart (a : Idx) (h : Chart a) :
    ∃ (m : ℕ) (P : R), P.IsHomogeneous m ∧ dehomogPoly a P = h := by
  induction h using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ c, dehomogPoly_C a c⟩
  | add p q hp hq =>
    obtain ⟨m,P,hP,rfl⟩ := hp
    obtain ⟨n,Q,hQ,rfl⟩ := hq
    refine ⟨m+n, P * X a ^ n + X a ^ m * Q, (hP.mul (isHomogeneous_X_pow _ _)).add
      ((isHomogeneous_X_pow _ _).mul hQ), ?_⟩
    simp
  | mul_X p i hp =>
    obtain ⟨m,P,hP,rfl⟩ := hp
    exact ⟨m+1, P * X i.val, hP.mul (isHomogeneous_X _ _), by simp⟩

private theorem cancel_degree (a : Idx) (m : ℕ) {P : R}
    (h : (X a ^ m * P).IsHomogeneous (m + D)) : P.IsHomogeneous D := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add] at h
    apply ih
    intro d hd
    have hh := h (d := Finsupp.single a 1 + d) (by rwa [coeff_X_mul])
    rw [map_add, Finsupp.weight_single, one_smul, Pi.one_apply] at hh
    omega

def x (i : Idx) : K := algebraMap R K (X i)

theorem x_ne (i : Idx) : x i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (X_ne_zero i)

def ratioEval (a : Idx) : Chart a →+* K :=
  eval₂Hom ((algebraMap R K).comp C) fun i => x i.val / x a

theorem recover (a : Idx) {P : R} (hp : P.IsHomogeneous D) :
    x a ^ D * ratioEval a (dehomogPoly a P) = algebraMap R K P := by
  have he : eval₂Hom ((algebraMap R K).comp C) x = algebraMap R K := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; exact eval₂Hom_X' _ _ _
  rw [ratioEval, eval_dehomog _ x a (x_ne a) hp, he, mul_div_cancel₀ _ (pow_ne_zero _ (x_ne a))]

theorem ratioEval_injective (a : Idx) : Function.Injective (ratioEval a) := by
  intro p q hp
  obtain ⟨m,P,hP,rfl⟩ := clear_chart a p
  obtain ⟨n,Q,hQ,rfl⟩ := clear_chart a q
  have he : P * X a ^ n = Q * X a ^ m := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, map_pow, map_pow, ← recover a hP, ← recover a hQ, hp]
    change x a ^ m * _ * x a ^ n = x a ^ n * _ * x a ^ m
    ac_rfl
  simpa using congrArg (dehomogPoly a) he

/-- Agreement of the degree-adjusted representatives in the common fraction field. -/
def Compatible (D : ℕ) (h : ∀ a : Idx, Chart a) : Prop :=
  ∀ a b, x a ^ D * ratioEval a (h a) = x b ^ D * ratioEval b (h b)

theorem compatible_dehomog {P : R} (hp : P.IsHomogeneous D) :
    Compatible D (fun a => dehomogPoly a P) :=
  fun a b => (recover a hp).trans (recover b hp).symm

private theorem clear_weighted (D : ℕ) (a : Idx) (h : Chart a) :
    ∃ (m : ℕ) (P : R), P.IsHomogeneous (m + D) ∧
      algebraMap R K P = x a ^ m * (x a ^ D * ratioEval a h) := by
  obtain ⟨m,Q,hQ,rfl⟩ := clear_chart a h
  refine ⟨m,Q * X a ^ D, hQ.mul (isHomogeneous_X_pow _ _), ?_⟩
  rw [map_mul, map_pow, ← recover a hQ]
  change _ * x a ^ D = _
  ac_rfl

/-- Two distinct coordinates suffice to eliminate all denominators. -/
theorem rehomogenize {h : ∀ a : Idx, Chart a} (hc : Compatible D h)
    {a b : Idx} (hab : a ≠ b) :
    ∃! P : R, P.IsHomogeneous D ∧ ∀ i, dehomogPoly i P = h i := by
  obtain ⟨m,P,hP,hp⟩ := clear_weighted D a (h a)
  obtain ⟨n,Q,_,hq⟩ := clear_weighted D b (h b)
  have he : P * X b ^ n = X a ^ m * Q := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, map_pow, map_pow, hp, hq, hc a b]
    change _ * x b ^ n = x a ^ m * _
    ac_rfl
  have hr : IsRelPrime (X a : R) (X b) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (mt X_dvd_X.mp hab)
  obtain ⟨G,hG⟩ := (hr.pow (m := m) (n := n)).dvd_of_dvd_mul_right
    (show (X a : R) ^ m ∣ P * X b ^ n from ⟨Q,he⟩)
  subst P
  have hg := cancel_degree a m hP
  have hv : algebraMap R K G = x a ^ D * ratioEval a (h a) := by
    rw [map_mul, map_pow] at hp
    exact mul_left_cancel₀ (pow_ne_zero m (x_ne a)) hp
  refine ⟨G, ⟨hg, fun i => ?_⟩, ?_⟩
  · apply ratioEval_injective
    apply mul_left_cancel₀ (pow_ne_zero D (x_ne i))
    rw [recover i hg, hv, hc a i]
  · rintro H ⟨hH,hde⟩
    apply IsFractionRing.injective R K
    rw [← recover a hH, hde, hv]

theorem compatible_iff_transition (D : ℕ) (h : ∀ a : Idx, Chart a) :
    Compatible D h ↔ ∀ a b, ratioEval a (h a) =
      (x b / x a) ^ D * ratioEval b (h b) := by
  unfold Compatible
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero D (x_ne a)), mul_comm (ratioEval a _)]

theorem Compatible.mul {h k : ∀ a : Idx, Chart a} (hh : Compatible D h)
    (hk : Compatible E k) : Compatible (D + E) (fun a => h a * k a) := by
  intro a b
  simp only [pow_add, map_mul]
  rw [mul_mul_mul_comm, hh a b, hk a b, mul_mul_mul_comm]

/-- The one-coordinate case has a single chart and no affine variables. -/
theorem rehomogenize_all {h : ∀ a : Idx, Chart a} (hc : Compatible D h) :
    ∃! P : R, P.IsHomogeneous D ∧ ∀ i, dehomogPoly i P = h i := by
  by_cases hd : ∃ i : Idx, i ≠ 0
  · obtain ⟨i,hi⟩ := hd
    exact rehomogenize hc hi
  push Not at hd
  have he : (C.comp constantCoeff : Chart (0 : Idx) →+* Chart (0 : Idx)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; exact (i.property (hd _)).elim
  let P : R := C (constantCoeff (h 0)) * X 0 ^ D
  have hp : P.IsHomogeneous D := isHomogeneous_C_mul_X_pow _ _ _
  have hde (i : Idx) : dehomogPoly i P = h i := by
    rw [hd i]
    simp only [P, map_mul, map_pow, dehomogPoly_X_self, one_pow, mul_one, dehomogPoly_C]
    exact DFunLike.congr_fun he (h 0)
  refine ⟨P, ⟨hp,hde⟩, ?_⟩
  rintro Q ⟨hq,hq'⟩
  apply IsFractionRing.injective R K
  rw [← recover 0 hq, ← recover 0 hp, hq', hde]

variable (κ) in
/-- The compatible coefficient families of fixed degree. -/
def families (D : ℕ) : Submodule ℂ (∀ a : Fin (κ + 1), Chart a) where
  carrier := {h | Compatible D h}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro h k hh hk a b
    simp only [Pi.add_apply, map_add, mul_add]
    rw [hh a b, hk a b]
  smul_mem' := by
    intro c h hh a b
    have he (i : Idx) : ratioEval i (c • h i) =
        algebraMap R K (C c) * ratioEval i (h i) := by
      rw [smul_eq_C_mul, map_mul]
      simp [ratioEval]
    simp only [Pi.smul_apply, he]
    rw [mul_left_comm, hh a b, mul_left_comm]

/-- Dehomogenization identifies forms with compatible chart families. -/
def chartEquiv (D : ℕ) :
    homogeneousSubmodule Idx ℂ D ≃ₗ[ℂ] families κ D := by
  let f : homogeneousSubmodule Idx ℂ D →ₗ[ℂ] families κ D :=
    { toFun := fun P => ⟨fun i => dehomogPoly i P.val, compatible_dehomog P.property⟩
      map_add' := by
        intro P Q
        apply Subtype.ext
        funext i
        exact map_add (dehomogPoly i) P.val Q.val
      map_smul' := by
        intro c P
        apply Subtype.ext
        funext i
        change dehomogPoly i (c • P.val) = c • dehomogPoly i P.val
        rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, dehomogPoly_C] }
  apply LinearEquiv.ofBijective f
  constructor
  · intro P Q he
    apply Subtype.ext
    apply IsFractionRing.injective R K
    let a : Idx := 0
    have ht : dehomogPoly a P.val = dehomogPoly a Q.val :=
      congrFun (congrArg Subtype.val he) a
    rw [← recover a (D := D) P.property, ← recover a (D := D) Q.property, ht]
  · intro h
    obtain ⟨P,⟨hp,hde⟩,_⟩ := rehomogenize_all (D := D) (h := h.val) h.property
    exact ⟨⟨P,hp⟩, Subtype.ext (funext hde)⟩

@[simp] theorem chartEquiv_apply (D : ℕ)
    (P : homogeneousSubmodule Idx ℂ D) (i : Idx) :
    (chartEquiv (κ := κ) D P).val i = dehomogPoly i P.val := rfl

@[simp] theorem chartEquiv_symm_apply (D : ℕ)
    (h : families κ D) (i : Idx) :
    dehomogPoly i ((chartEquiv (κ := κ) D).symm h).val = h.val i :=
  congrFun (congrArg Subtype.val ((chartEquiv (κ := κ) D).apply_symm_apply h)) i

theorem chartEquiv_mul
    (P : homogeneousSubmodule Idx ℂ D) (Q : homogeneousSubmodule Idx ℂ E) (i : Idx) :
    (chartEquiv (κ := κ) (D + E) ⟨P.val * Q.val,
      IsHomogeneous.mul (m := D) (n := E) P.property Q.property⟩).val i =
      (chartEquiv (κ := κ) D P).val i * (chartEquiv (κ := κ) E Q).val i :=
  map_mul (dehomogPoly i) _ _

@[simp] theorem chartEquiv_one (i : Idx) :
    (chartEquiv (κ := κ) 0 ⟨1, one_mem_homogeneousSubmodule κ⟩).val i = 1 :=
  map_one (dehomogPoly i)

@[simp] theorem chartEquiv_purePower (D : ℕ) (i : Idx) :
    (chartEquiv (κ := κ) D ⟨X i ^ D, isHomogeneous_X_pow i D⟩).val i = 1 := by
  rw [chartEquiv_apply]
  simp

theorem regularAtInfinity_iff {A J : Type*} [CommRing A] [Finite J] (p : MvPolynomial J A) :
    RegularAtInfinity p ↔ ∃! a : A, C a = p := by
  constructor
  · intro h
    exact ⟨constantCoeff p, h.eq_C.symm, fun a ha => by rw [← ha, constantCoeff_C]⟩
  · rintro ⟨a, rfl, _⟩
    exact regularAtInfinity_C a

end LaurentCancellation.LogCoefficients
