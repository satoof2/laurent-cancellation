module

public import LaurentCancellation.SimplePole
public import LaurentCancellation.BoundaryCharts
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.NumDen
import LaurentCancellation.LogCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Choosing charts over a valuation ring and removing height-one denominators -/
@[expose] public section
noncomputable section
namespace LaurentCancellation.ChartValuation
open IsLocalRing

section Coordinates
variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The multiplicative valuation is largest at a coordinate of minimum order. -/
theorem choose_base {I : Type*} [Finite I] (x : I → K) (hx : ∃ i, x i ≠ 0) :
    ∃ a, x a ≠ 0 ∧ ∃ u : I → R, u a = 1 ∧ ∀ i, algebraMap R K (u i) = x i / x a := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨i,hi⟩ := hx
  let v := ValuationRing.valuation R K
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨i,Finset.mem_univ _⟩
  have hn : x a ≠ 0 := by
    intro h
    have hh : v (x i) ≤ v (x a) := ha i (Finset.mem_univ _)
    rw [h, map_zero] at hh
    exact hi (v.zero_iff.mp (nonpos_iff_eq_zero.mp hh))
  have hu (j : I) : ∃ r : R, algebraMap R K r = x j / x a := by
    apply (ValuationRing.mem_integer_iff R K _).mp
    change v (x j / x a) ≤ 1
    rw [map_div₀, div_le_one₀ (show 0 < v (x a) from pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hn))]
    exact ha j (Finset.mem_univ _)
  choose u hu using hu
  exact ⟨a,hn,u,IsFractionRing.injective R K (by rw [hu,div_self hn,map_one]),hu⟩

theorem choose_fibres {J : Type*} (z : J → K) (hz : ∀ j, z j ≠ 0) :
    ∃ (s : J → Bool) (y : J → R), ∀ j, y j ≠ 0 ∧
      algebraMap R K (y j) = if s j then (z j)⁻¹ else z j := by
  let v := ValuationRing.valuation R K
  have aux (j : J) : ∃ (b : Bool) (r : R), r ≠ 0 ∧
      algebraMap R K r = if b then (z j)⁻¹ else z j := by
    by_cases h : v (z j) ≤ 1
    · obtain ⟨r,hr⟩ := (ValuationRing.mem_integer_iff R K (z j)).mp h
      exact ⟨false,r,fun e => hz j (hr.symm.trans (by rw [e,map_zero])),hr⟩
    · have hh : v ((z j)⁻¹) ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
      obtain ⟨r,hr⟩ := (ValuationRing.mem_integer_iff R K _).mp hh
      exact ⟨true,r,fun e => inv_ne_zero (hz j) (hr.symm.trans (by rw [e,map_zero])),hr⟩
  choose s y hy using aux
  exact ⟨s,y,hy⟩
end Coordinates


section Poles
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℂ K]
    {ι : Type*}
local notation "φ" => algebraMap R K

/-- A logarithmic derivative splits with the same uniformizer in every direction. -/
theorem dlog_split {t y : R} (ht : Irreducible t) (hy : y ≠ 0)
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j r, D j (φ r) ∈ Set.range φ) :
    ∃ (e : ℕ) (u : Rˣ) (a : ι → R), y = u.val * t ^ e ∧
      ∀ j, D j (φ y) / φ y = φ (a j) + (e : K) * D j (φ t) / φ t := by
  obtain ⟨e,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy ht
  choose v hv using fun j => hD j u.val
  refine ⟨e,u,fun j => v j * ↑u⁻¹, rfl, fun j => ?_⟩
  have hu := (u.isUnit.map φ).ne_zero
  have htn := (map_ne_zero_iff φ (IsFractionRing.injective R K)).mpr ht.ne_zero
  simp only [map_mul φ, map_pow φ, hv, map_units_inv]
  cases e with
  | zero => simp [div_eq_mul_inv]
  | succ n =>
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ]
    field_simp
    ring

/-- Ordinary rows and logarithmic rows can occur in any order. -/
theorem det_dlog_regular [Fintype ι] [DecidableEq ι] {t : R} (ht : Irreducible t)
    (D : ι → Derivation ℂ K K) (hD : ∀ j r, D j (φ r) ∈ Set.range φ)
    (M : Matrix ι ι K)
    (rows : ∀ i, (∀ j, M i j ∈ Set.range φ) ∨
      ∃ y : R, y ≠ 0 ∧ ∀ j, M i j = D j (φ y) / φ y)
    (n : ℕ) (c : R) :
    φ t ^ n * (φ c * M.det ^ n) ∈ Set.range φ := by
  choose v hv using fun j => hD j t
  have aux (i : ι) : ∃ (e : ℕ) (a : ι → R),
      ∀ j, M i j = φ (a j) + (e : K) * φ (v j) / φ t := by
    rcases rows i with h | ⟨y,hy,he⟩
    · choose a ha using h
      exact ⟨0,a, fun j => by simp [ha]⟩
    · obtain ⟨e,_,a,_,ha⟩ := dlog_split ht hy D hD
      exact ⟨e,a,fun j => by rw [he,ha,hv]⟩
  choose e a ha using aux
  exact det_simplePole_pow_coeff (Matrix.of a) M t ht.ne_zero e v ha n c

end Poles

section Denominators
variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K]
    [Algebra A K] [IsFractionRing A K]

/-- A fraction admits a denominator away from the prime element t. -/
def RegularAt (t : A) (z : K) : Prop :=
  ∃ s : A, ¬ t ∣ s ∧ ∃ c : A, z * algebraMap A K s = algebraMap A K c

theorem remove_denominators [UniqueFactorizationMonoid A] (z : K)
    (h : ∀ t : A, Prime t → RegularAt t z) : z ∈ Set.range (algebraMap A K) := by
  apply IsFractionRing.isInteger_of_isUnit_den
  by_contra hn
  obtain ⟨t,ht,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A z).property)
  obtain ⟨s,hs,c,hc⟩ := h t (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)
  apply hs
  refine hd.trans ((IsFractionRing.num_den_reduced A z).symm.dvd_of_dvd_mul_right ?_)
  refine ⟨c, IsFractionRing.injective A K ?_⟩
  rw [map_mul, map_mul, ← hc,
    ← (IsFractionRing.num_mul_den_eq_num_iff_eq (A := A) (x := z) (y := z)).mpr rfl]
  ring

theorem remove_chart_poles [UniqueFactorizationMonoid A] (B : A) (z : K) (n : ℕ)
    (interior : ∀ t : A, Prime t → ¬ t ∣ B → RegularAt t z)
    (boundary : ∀ t : A, Prime t → t ∣ B → RegularAt t (algebraMap A K t ^ n * z)) :
    algebraMap A K B ^ n * z ∈ Set.range (algebraMap A K) := by
  apply remove_denominators
  intro t ht
  by_cases h : t ∣ B
  · obtain ⟨s,hs,c,hc⟩ := boundary t ht h
    obtain ⟨b,rfl⟩ := h
    refine ⟨s,hs,b ^ n * c,?_⟩
    rw [map_mul, mul_pow, map_mul, map_pow, ← hc]
    ring
  · obtain ⟨s,hs,c,hc⟩ := interior t ht h
    refine ⟨s,hs,B ^ n * c,?_⟩
    rw [map_mul, map_pow, ← hc, mul_assoc]

end Denominators

section PrimeChart
variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    [Algebra A R] {t : A} {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime R P]

omit [IsDomain R] in
include P in
theorem uniformizer_at_prime (ht : Prime t) (hp : P = Ideal.span {t})
    [IsLocalRing R] : Prime (algebraMap A R t) := by
  have he : Ideal.span {algebraMap A R t} = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, hp, Ideal.map_span, Set.image_singleton]
  have hn : algebraMap A R t ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)).mpr ht.ne_zero
  exact (Ideal.span_singleton_prime hn).mp (he.symm ▸ (maximalIdeal.isMaximal R).isPrime)

include P in
theorem dvr_at_prime [IsNoetherianRing R] [IsLocalRing R]
    (ht : Prime t) (hp : P = Ideal.span {t}) : IsDiscreteValuationRing R := by
  have he : Ideal.span {algebraMap A R t} = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, hp, Ideal.map_span, Set.image_singleton]
  have hn : ¬ IsField R := by
    rw [isField_iff_maximalIdeal_eq, ← he, Ideal.span_singleton_eq_bot]
    exact (uniformizer_at_prime (R := R) ht hp).ne_zero
  have hpr : (maximalIdeal R).IsPrincipal := ⟨⟨_,he.symm⟩⟩
  exact ((IsDiscreteValuationRing.TFAE R hn).out 1 5).mpr hpr

variable {K : Type*} [Field K] [Algebra A K] [Algebra R K] [IsScalarTower A R K]

omit [IsDomain A] [IsDomain R] in
include P in
theorem regularAt_of_local (hp : P = Ideal.span {t}) {z : K}
    (h : z ∈ Set.range (algebraMap R K)) : RegularAt t z := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨⟨c,s⟩,hc⟩ := IsLocalization.surj P.primeCompl r
  refine ⟨s,fun hd => s.property (hp.ge (Ideal.mem_span_singleton.mpr hd)),c,?_⟩
  rw [IsScalarTower.algebraMap_apply A R K, IsScalarTower.algebraMap_apply A R K, ← map_mul]
  exact congrArg (algebraMap R K) hc

end PrimeChart

section LocalDerivation
variable {A R K : Type*} [CommRing A] [CommRing R] [Field K] [Algebra ℂ K]
    [Algebra A R] [Algebra A K] [Algebra R K] [IsScalarTower A R K]

/-- Regularity of a field derivation on the polynomial ring suffices at every localization. -/
theorem derivative_local (M : Submonoid A) [IsLocalization M R]
    (D : Derivation ℂ K K) (h : ∀ a, D (algebraMap A K a) ∈ Set.range (algebraMap A K))
    (r : R) : D (algebraMap R K r) ∈ Set.range (algebraMap R K) := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj M r
  change r * algebraMap A R s.val = algebraMap A R a at hs
  obtain ⟨u,hu⟩ := IsLocalization.map_units R s
  obtain ⟨b,hb⟩ := h a
  obtain ⟨c,hc⟩ := h s.val
  have he := congrArg (fun x => D (algebraMap R K x)) hs
  simp only [map_mul (algebraMap R K), ← IsScalarTower.algebraMap_apply, Derivation.leibniz,
    smul_eq_mul, ← hb, ← hc] at he
  refine ⟨(algebraMap A R b - r * algebraMap A R c) * ↑u⁻¹, ?_⟩
  rw [map_mul, map_sub, map_mul, map_units_inv, hu, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← he,
    add_sub_cancel_left, mul_comm (algebraMap A K s.val), mul_assoc]
  have hn : algebraMap A K s.val ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A R K, ← hu]
    exact (u.isUnit.map _).ne_zero
  rw [mul_inv_cancel₀ hn, mul_one]
end LocalDerivation

/-- The local determinant estimate in the denominator language of the source UFD. -/
theorem regularAt_dlog {A R K ι : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Algebra A R] {P : Ideal A} [P.IsPrime] [IsLocalization.AtPrime R P]
    [Field K] [Algebra A K] [Algebra R K] [IsFractionRing R K]
    [IsScalarTower A R K] [Algebra ℂ K] [Fintype ι] [DecidableEq ι]
    {t : A} (ht : Prime t) (hp : P = Ideal.span {t})
    (D : ι → Derivation ℂ K K)
    (hD : ∀ j a, D j (algebraMap A K a) ∈ Set.range (algebraMap A K))
    (M : Matrix ι ι K)
    (rows : ∀ i, (∀ j, M i j ∈ Set.range (algebraMap R K)) ∨
      ∃ y : R, y ≠ 0 ∧ ∀ j, M i j = D j (algebraMap R K y) / algebraMap R K y)
    (n : ℕ) (c : R) :
    RegularAt t (algebraMap A K t ^ n * (algebraMap R K c * M.det ^ n)) := by
  let : IsDiscreteValuationRing R := dvr_at_prime ht hp
  apply regularAt_of_local (R := R) hp
  rw [IsScalarTower.algebraMap_apply A R K]
  exact det_dlog_regular (uniformizer_at_prime (R := R) ht hp).irreducible D
    (fun j => derivative_local P.primeCompl (D j) (hD j)) M rows n c

section Target
open MvPolynomial
variable {κ ℓ : ℕ} {J : Type}
local notation "Idx" => Fin (κ + 1)

/-- Coordinate algebra with base coordinates on the left and fibre coordinates on the right. -/
abbrev TargetRing (a : Idx) (J : Type) := MvPolynomial ({i : Idx // i ≠ a} ⊕ J) ℂ

variable (R : Type*) [CommRing R] [Algebra ℂ R]

/-- Fibre values may depend on the base chart. Signs are chosen only after selecting that chart. -/
theorem choose_target [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (x : Idx → K) (hx : ∃ i, x i ≠ 0)
    (z : Idx → J → K) (hz : ∀ a j, z a j ≠ 0) :
    ∃ (a : Idx) (s : J → Bool) (ψ : TargetRing a J →ₐ[ℂ] R), x a ≠ 0 ∧
      (∀ i : {i : Idx // i ≠ a}, algebraMap R K (ψ (X (.inl i))) = x i.val / x a) ∧
      ∀ j, ψ (X (.inr j)) ≠ 0 ∧
        algebraMap R K (ψ (X (.inr j))) = if s j then (z a j)⁻¹ else z a j := by
  obtain ⟨a,ha,u,_,hu⟩ := choose_base R x hx
  obtain ⟨s,y,hy⟩ := choose_fibres R (z a) (hz a)
  refine ⟨a,s,aeval (Sum.elim (fun i : {i : Idx // i ≠ a} => u i.val) y),ha,?_,?_⟩
  · intro i
    rw [aeval_X]
    exact hu _
  · intro j
    rw [aeval_X]
    exact hy j

variable {R} in
/-- At the centre of a valuation the base equation is a unit or can replace a base coordinate. -/
theorem target_pivot [IsLocalRing R] (a : Idx) (F : MvPolynomial Idx ℂ)
    (hS : IsSmoothForm F) (hF : F.IsHomogeneous ℓ) (hℓ : 0 < ℓ)
    (ψ : TargetRing a J →ₐ[ℂ] R) :
    IsUnit (ψ (boundaryBase a F J)) ∨
      ∃ i : {i : Idx // i ≠ a}, IsUnit (ψ (pderiv (.inl i) (boundaryBase a F J))) := by
  by_cases h : IsUnit (ψ (boundaryBase a F J))
  · exact Or.inl h
  let Q := Ideal.comap ψ (maximalIdeal R)
  obtain ⟨i,hi⟩ := boundaryBase_pivot a F hS hF hℓ Q h
  exact Or.inr ⟨i,not_not.mp hi⟩

variable {R} in
/-- A generic point off the hypersurface has nonzero dehomogenized equation. -/
theorem target_base_ne {K : Type*} [Field K] [Algebra R K]
    (x : Idx → K) (a : Idx) (ha : x a ≠ 0)
    (F : MvPolynomial Idx ℂ) (hF : F.IsHomogeneous ℓ)
    (hx : eval₂Hom ((algebraMap R K).comp (algebraMap ℂ R)) x F ≠ 0)
    (ψ : TargetRing a J →ₐ[ℂ] R)
    (hψ : ∀ i : {i : Idx // i ≠ a}, algebraMap R K (ψ (X (.inl i))) = x i.val / x a) :
    ψ (boundaryBase a F J) ≠ 0 := by
  let φ := (algebraMap R K).comp (algebraMap ℂ R)
  have he : (algebraMap R K).comp (ψ.toRingHom.comp
      (rename (R := ℂ) (Sum.inl : {i : Idx // i ≠ a} → _ ⊕ J)).toRingHom) =
      eval₂Hom φ (fun i : {i : Idx // i ≠ a} => x i.val / x a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_C, eval₂Hom_C]
      exact congrArg (algebraMap R K) (ψ.commutes c)
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, eval₂Hom_X']
      exact hψ i
  have hv := DFunLike.congr_fun he (dehomogPoly a F)
  rw [LogCoefficients.eval_dehomog φ x a ha hF] at hv
  change algebraMap R K (ψ (boundaryBase a F J)) = _ at hv
  intro hz
  rw [hz,map_zero] at hv
  exact div_ne_zero hx (pow_ne_zero ℓ ha) hv.symm

variable {R} in
/-- All target branches factor simultaneously with a single uniformizer. -/
theorem target_branch_orders [IsDomain R] [IsDiscreteValuationRing R]
    (a : Idx) (F : MvPolynomial Idx ℂ) (ψ : TargetRing a J →ₐ[ℂ] R)
    (hb : ψ (boundaryBase a F J) ≠ 0) (hy : ∀ j : J, ψ (X (.inr j)) ≠ 0)
    {t : R} (ht : Irreducible t) :
    ∃ (e : Option J → ℕ) (u : Option J → Rˣ),
      ∀ i, ψ (boundaryBranch a F i) = (u i).val * t ^ e i := by
  have hn (i : Option J) : ψ (boundaryBranch a F i) ≠ 0 := by
    cases i with
    | none => exact hb
    | some j => exact hy j
  choose e u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hn i) ht
  exact ⟨e,u,hu⟩

end Target
end LaurentCancellation.ChartValuation
