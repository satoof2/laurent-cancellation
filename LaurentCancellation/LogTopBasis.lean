module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Top differential forms on localizations of polynomial rings

Let `S` be a localization of the polynomial ring `A` in finitely many variables over `k`.
The differentials of the variables form a basis of `Ω[S⁄k]`, and their product in a chosen
order `e : Fin N ≃ σ` is a basis of the top exterior power. The coordinate of a product
of `N` differentials is the determinant of partial derivatives, with one row for each new
differential and one column for each old variable. All statements are compatible with
further restriction. Principal opens, local rings at primes and the fraction field are
covered at once by the submonoid `p`.
-/

@[expose] public section

namespace LaurentCancellation

open Module MvPolynomial KaehlerDifferential

noncomputable section

section TopPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : ℕ}

/-- The increasing enumeration of an `N`-element subset of `Fin N` is the identity. -/
theorem enum_top (s : Set.powersetCard (Fin N) N) (i : Fin N) :
    Set.powersetCard.ofFinEmbEquiv.symm s i = i := by
  have h := ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.range_inj_of_wellFoundedLT
    strictMono_id).mp (by
    rw [Set.range_id]
    exact (Finite.injective_iff_surjective.mp
      (Set.powersetCard.ofFinEmbEquiv.symm s).injective).range_eq)
  exact congrFun h i

/-- The full subset of `Fin N`, as a subset with `N` elements. -/
def fullSet (N : ℕ) : Set.powersetCard (Fin N) N :=
  ⟨Finset.univ, by simp [Set.powersetCard.mem_iff]⟩

/-- There is exactly one subset of `Fin N` with `N` elements. -/
instance topSubsingleton (N : ℕ) : Subsingleton (Set.powersetCard (Fin N) N) where
  allEq s t := Subtype.ext <|
    ((Finset.card_eq_iff_eq_univ _).mp (by simp)).trans
      ((Finset.card_eq_iff_eq_univ _).mp (by simp)).symm

/-- The coordinate on the top exterior power attached to an ordered basis. -/
def topEquiv (b : Basis (Fin N) R M) : (⋀[R]^N M) ≃ₗ[R] R :=
  (b.exteriorPower N).repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R (fullSet N)

/-- The top coordinate of a product is the determinant of the coordinates of its factors. -/
theorem topEquiv_ιMulti (b : Basis (Fin N) R M) (v : Fin N → M) :
    topEquiv b (exteriorPower.ιMulti R N v) = (Matrix.of fun i j => b.repr (v i) j).det := by
  change (b.exteriorPower N).repr _ (fullSet N) = _
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [enum_top, Basis.coord_apply]

theorem topEquiv_self (b : Basis (Fin N) R M) :
    topEquiv b (exteriorPower.ιMulti R N b) = 1 := by
  rw [topEquiv_ιMulti, ← Matrix.det_one (n := Fin N)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply]

/-- Every top form is its coordinate times the product of the basis. -/
theorem topEquiv_smul (b : Basis (Fin N) R M) (ω : ⋀[R]^N M) :
    topEquiv b ω • exteriorPower.ιMulti R N b = ω :=
  (topEquiv b).injective (by rw [map_smul, topEquiv_self, smul_eq_mul, mul_one])

theorem ιMulti_eq_det_smul (b : Basis (Fin N) R M) (v : Fin N → M) :
    exteriorPower.ιMulti R N v =
      (Matrix.of fun i j => b.repr (v i) j).det • exteriorPower.ιMulti R N b := by
  rw [← topEquiv_ιMulti, topEquiv_smul]

/-- The top exterior power is free on the product of the basis, including `N = 0`. -/
def topBasis (b : Basis (Fin N) R M) : Basis Unit R (⋀[R]^N M) :=
  .ofRepr (topEquiv b ≪≫ₗ (Finsupp.uniqueLinearEquiv R R ()).symm)

theorem topBasis_repr (b : Basis (Fin N) R M) (ω : ⋀[R]^N M) (i : Unit) :
    (topBasis b).repr ω i = topEquiv b ω :=
  (Finsupp.uniqueLinearEquiv R R ()).apply_symm_apply (topEquiv b ω)

theorem topBasis_apply (b : Basis (Fin N) R M) (i : Unit) :
    topBasis b i = exteriorPower.ιMulti R N b := by
  apply (topEquiv b).injective
  rw [← topBasis_repr b _ i, topEquiv_self, Basis.repr_self, Finsupp.single_eq_same]

end TopPower

section Restriction

variable (k S T : Type*) [CommRing k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (N : ℕ)

/-- Restriction of top forms along a map of `k`-algebras. It is defined without choosing
coordinates and is linear over the source ring. -/
def topRestrict : (⋀[S]^N Ω[S⁄k]) →ₗ[S] ⋀[T]^N Ω[T⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    { ((exteriorPower.ιMulti T N (M := Ω[T⁄k])).toMultilinearMap.restrictScalars
        S).compLinearMap (fun _ => KaehlerDifferential.map k k S T) with
      map_eq_zero_of_eq' := fun _ _ _ h hij =>
        (exteriorPower.ιMulti T N).map_eq_zero_of_eq _
          (congrArg (KaehlerDifferential.map k k S T) h) hij }

theorem topRestrict_ιMulti (v : Fin N → Ω[S⁄k]) :
    topRestrict k S T N (exteriorPower.ιMulti S N v) =
      exteriorPower.ιMulti T N fun i => KaehlerDifferential.map k k S T (v i) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem topRestrict_ιMulti_D (g : Fin N → S) :
    topRestrict k S T N (exteriorPower.ιMulti S N fun i => D k S (g i)) =
      exteriorPower.ιMulti T N fun i => D k T (algebraMap S T (g i)) := by
  simp only [topRestrict_ιMulti, KaehlerDifferential.map_D]

variable {k S T N}

/-- Matching bases of differentials give matching coordinates of differentials. -/
theorem repr_map {ι : Type*} (b : Basis ι S Ω[S⁄k]) (c : Basis ι T Ω[T⁄k])
    (h : ∀ i, KaehlerDifferential.map k k S T (b i) = c i) (ω : Ω[S⁄k]) (i : ι) :
    c.repr (KaehlerDifferential.map k k S T ω) i = algebraMap S T (b.repr ω i) := by
  classical
  have H : ((Finsupp.lapply i ∘ₗ c.repr.toLinearMap).restrictScalars S) ∘ₗ
      KaehlerDifferential.map k k S T =
      Algebra.linearMap S T ∘ₗ Finsupp.lapply i ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun j => ?_
    simp [h, Finsupp.single_apply, apply_ite (algebraMap S T)]
  exact LinearMap.congr_fun H ω

/-- Matching ordered bases give matching coordinates of top forms. -/
theorem topEquiv_restrict (b : Basis (Fin N) S Ω[S⁄k]) (c : Basis (Fin N) T Ω[T⁄k])
    (h : ∀ i, KaehlerDifferential.map k k S T (b i) = c i) (ω : ⋀[S]^N Ω[S⁄k]) :
    topEquiv c (topRestrict k S T N ω) = algebraMap S T (topEquiv b ω) := by
  have hc : topRestrict k S T N (exteriorPower.ιMulti S N b) = exteriorPower.ιMulti T N c := by
    rw [topRestrict_ιMulti]
    simp only [h]
  conv_lhs => rw [← topEquiv_smul b ω, map_smul, hc, ← algebraMap_smul T, map_smul,
    topEquiv_self, smul_eq_mul, mul_one]

/-- If `T` is a localization of `S` and `Ω[S⁄k]` has an ordered basis, then restriction of
top forms is the localization of the top exterior power. -/
theorem topRestrict_isLocalizedModule (q : Submonoid S) [IsLocalization q T]
    (b : Basis (Fin N) S Ω[S⁄k]) : IsLocalizedModule q (topRestrict k S T N) := by
  let c := b.ofIsLocalizedModule T q (KaehlerDifferential.map k k S T)
  have hc (i : Fin N) : KaehlerDifferential.map k k S T (b i) = c i :=
    (b.ofIsLocalizedModule_apply T q _ i).symm
  have H : topRestrict k S T N = ((topEquiv c).symm.restrictScalars S).toLinearMap ∘ₗ
      Algebra.linearMap S T ∘ₗ (topEquiv b).toLinearMap := by
    ext1
    ext1 v
    apply (topEquiv c).injective
    simpa using topEquiv_restrict b c hc (exteriorPower.ιMulti S N v)
  rw [H]
  infer_instance

/-- With an ordered basis on the source and target, restriction is injective when the ring
map is. -/
theorem topRestrict_injective (b : Basis (Fin N) S Ω[S⁄k]) (c : Basis (Fin N) T Ω[T⁄k])
    (h : ∀ i, KaehlerDifferential.map k k S T (b i) = c i)
    (hST : Function.Injective (algebraMap S T)) :
    Function.Injective (topRestrict k S T N) := by
  intro x y hxy
  apply (topEquiv b).injective
  apply hST
  rw [← topEquiv_restrict b c h, ← topEquiv_restrict b c h, hxy]

variable (k S T N) in
/-- Restrictions compose. -/
theorem topRestrict_trans (T' : Type*) [CommRing T'] [Algebra k T'] [Algebra S T']
    [Algebra T T'] [IsScalarTower k S T'] [IsScalarTower k T T'] [IsScalarTower S T T']
    (ω : ⋀[S]^N Ω[S⁄k]) :
    topRestrict k T T' N (topRestrict k S T N ω) = topRestrict k S T' N ω := by
  have hmap : ((KaehlerDifferential.map k k T T').restrictScalars S) ∘ₗ
      KaehlerDifferential.map k k S T = KaehlerDifferential.map k k S T' := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simp [← IsScalarTower.algebraMap_apply]
  have H : ((topRestrict k T T' N).restrictScalars S) ∘ₗ topRestrict k S T N =
      topRestrict k S T' N := by
    ext1
    ext1 v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, topRestrict_ιMulti]
    congr 1
    ext1 i
    exact LinearMap.congr_fun hmap (v i)
  exact LinearMap.congr_fun H ω

variable (k S N) in
theorem topRestrict_self (ω : ⋀[S]^N Ω[S⁄k]) : topRestrict k S S N ω = ω := by
  have hmap : KaehlerDifferential.map k k S S = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simp
  have H : topRestrict k S S N = LinearMap.id := by
    ext1
    ext1 v
    simp only [LinearMap.compAlternatingMap_apply, topRestrict_ιMulti, hmap, LinearMap.id_apply]
  exact LinearMap.congr_fun H ω

end Restriction

section Localization

variable {k σ : Type*} [CommRing k] (p : Submonoid (MvPolynomial σ k))
  (S : Type*) [CommRing S] [Algebra (MvPolynomial σ k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial σ k) S] [IsLocalization p S]

/-- The differentials of the variables form a basis on every localization. -/
def diffBasis : Basis σ S Ω[S⁄k] :=
  (mvPolynomialBasis k σ).ofIsLocalizedModule S p
    (KaehlerDifferential.map k k (MvPolynomial σ k) S)

theorem diffBasis_apply (i : σ) :
    diffBasis p S i = D k S (algebraMap (MvPolynomial σ k) S (X i)) := by
  rw [diffBasis, Basis.ofIsLocalizedModule_apply, mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]

/-- The partial derivative in the variable `i`, extended to the localization. -/
def localPartial (i : σ) : Derivation k S S :=
  ((diffBasis p S).coord i).compDer (D k S)

theorem diffBasis_repr_D (f : S) (i : σ) :
    (diffBasis p S).repr (D k S f) i = localPartial p S i f := rfl

/-- On polynomials the extended derivative is the usual partial derivative. In particular
it preserves the image of the polynomial ring. -/
@[simp]
theorem localPartial_algebraMap (i : σ) (a : MvPolynomial σ k) :
    localPartial p S i (algebraMap (MvPolynomial σ k) S a) =
      algebraMap (MvPolynomial σ k) S (pderiv i a) := by
  rw [← diffBasis_repr_D, ← KaehlerDifferential.map_D k k, diffBasis,
    Basis.ofIsLocalizedModule_repr_apply, mvPolynomialBasis_repr_apply]

include p in
/-- A derivation on the localization is determined by its values on the variables. -/
theorem derivation_ext_X {M : Type*} [AddCommGroup M] [Module S M] [Module k M]
    [IsScalarTower k S M] {d d' : Derivation k S M}
    (h : ∀ i, d (algebraMap (MvPolynomial σ k) S (X i)) =
      d' (algebraMap (MvPolynomial σ k) S (X i))) : d = d' := by
  have H : d.liftKaehlerDifferential = d'.liftKaehlerDifferential :=
    (diffBasis p S).ext fun i => by simpa [diffBasis_apply] using h i
  rw [← d.liftKaehlerDifferential_comp, H, d'.liftKaehlerDifferential_comp]

/-- The extension of a partial derivative to the localization is unique. -/
theorem localPartial_unique (i : σ) (d : Derivation k S S)
    (h : ∀ a, d (algebraMap (MvPolynomial σ k) S a) =
      algebraMap (MvPolynomial σ k) S (pderiv i a)) : d = localPartial p S i :=
  derivation_ext_X p S fun j => by rw [h, localPartial_algebraMap]

/-- The differential is the sum of the partial derivatives times the differentials of the
variables. -/
theorem D_eq_sum [Fintype σ] (f : S) :
    D k S f = ∑ i, localPartial p S i f •
      D k S (algebraMap (MvPolynomial σ k) S (X i)) := by
  conv_lhs => rw [← (diffBasis p S).sum_repr (D k S f)]
  simp only [diffBasis_repr_D, diffBasis_apply]

variable {N : ℕ}

/-- The basis of differentials in the chosen order of variables. -/
def orderedBasis (e : Fin N ≃ σ) : Basis (Fin N) S Ω[S⁄k] :=
  (diffBasis p S).reindex e.symm

theorem orderedBasis_apply (e : Fin N ≃ σ) (i : Fin N) :
    orderedBasis p S e i = D k S (algebraMap (MvPolynomial σ k) S (X (e i))) := by
  simp [orderedBasis, diffBasis_apply]

theorem orderedBasis_repr_D (e : Fin N ≃ σ) (f : S) (i : Fin N) :
    (orderedBasis p S e).repr (D k S f) i = localPartial p S (e i) f := by
  simp [orderedBasis, diffBasis_repr_D]

omit [IsScalarTower k (MvPolynomial σ k) S] in
variable (k) in
/-- The ordinary top form, the product of the differentials of the variables in the chosen
order. It does not depend on a presentation of `S` as a localization. -/
def topForm (e : Fin N ≃ σ) : ⋀[S]^N Ω[S⁄k] :=
  exteriorPower.ιMulti S N fun i => D k S (algebraMap (MvPolynomial σ k) S (X (e i)))

theorem topForm_eq (e : Fin N ≃ σ) :
    topForm k S e = exteriorPower.ιMulti S N (orderedBasis p S e) := by
  rw [topForm]
  congr 1
  ext1 i
  rw [orderedBasis_apply]

/-- The coefficient of a top form with respect to `topForm`. -/
def topCoeff (e : Fin N ≃ σ) : (⋀[S]^N Ω[S⁄k]) ≃ₗ[S] S :=
  topEquiv (orderedBasis p S e)

@[simp]
theorem topCoeff_topForm (e : Fin N ≃ σ) : topCoeff p S e (topForm k S e) = 1 := by
  rw [topForm_eq p, topCoeff, topEquiv_self]

theorem topCoeff_smul (e : Fin N ≃ σ) (ω : ⋀[S]^N Ω[S⁄k]) :
    topCoeff p S e ω • topForm k S e = ω := by
  rw [topForm_eq p, topCoeff, topEquiv_smul]

theorem topCoeff_symm (e : Fin N ≃ σ) (a : S) :
    (topCoeff p S e).symm a = a • topForm k S e := by
  rw [LinearEquiv.symm_apply_eq, map_smul, topCoeff_topForm, smul_eq_mul, mul_one]

/-- The ordinary top form is a frame of the top exterior power. -/
def topFrame (e : Fin N ≃ σ) : Basis Unit S (⋀[S]^N Ω[S⁄k]) :=
  topBasis (orderedBasis p S e)

theorem topFrame_apply (e : Fin N ≃ σ) (i : Unit) : topFrame p S e i = topForm k S e := by
  rw [topFrame, topBasis_apply, topForm_eq p]

theorem topFrame_repr (e : Fin N ≃ σ) (ω : ⋀[S]^N Ω[S⁄k]) (i : Unit) :
    (topFrame p S e).repr ω i = topCoeff p S e ω :=
  topBasis_repr _ _ _

/-- The coefficient of a product of arbitrary differentials. Rows are the new factors and
columns are the old variables. -/
theorem topCoeff_ιMulti (e : Fin N ≃ σ) (v : Fin N → Ω[S⁄k]) :
    topCoeff p S e (exteriorPower.ιMulti S N v) =
      (Matrix.of fun i j => (diffBasis p S).repr (v i) (e j)).det := by
  rw [topCoeff, topEquiv_ιMulti]
  simp [orderedBasis]

/-- The coefficient of a product of exact differentials is the Jacobian determinant. -/
theorem topCoeff_ιMulti_D (e : Fin N ≃ σ) (g : Fin N → S) :
    topCoeff p S e (exteriorPower.ιMulti S N fun i => D k S (g i)) =
      (Matrix.of fun i j => localPartial p S (e j) (g i)).det := by
  simp only [topCoeff_ιMulti, diffBasis_repr_D]

/-- The Jacobian formula. The functions `g` may be the variables of another chart. -/
theorem ιMulti_D_eq_det_smul (e : Fin N ≃ σ) (g : Fin N → S) :
    exteriorPower.ιMulti S N (fun i => D k S (g i)) =
      (Matrix.of fun i j => localPartial p S (e j) (g i)).det • topForm k S e := by
  rw [← topCoeff_ιMulti_D, topCoeff_smul]

omit [IsScalarTower k (MvPolynomial σ k) S] in
/-- Reordering the variables multiplies the top form by the sign. -/
theorem topForm_perm (e : Fin N ≃ σ) (π : Equiv.Perm (Fin N)) :
    topForm k S (π.trans e) = Equiv.Perm.sign π • topForm k S e :=
  (exteriorPower.ιMulti S N).map_perm
    (fun i => D k S (algebraMap (MvPolynomial σ k) S (X (e i)))) π

end Localization

section Naturality

variable {k σ : Type*} [CommRing k] (p q : Submonoid (MvPolynomial σ k))
  (S T : Type*) [CommRing S] [CommRing T]
  [Algebra (MvPolynomial σ k) S] [Algebra k S] [IsScalarTower k (MvPolynomial σ k) S]
  [Algebra (MvPolynomial σ k) T] [Algebra k T] [IsScalarTower k (MvPolynomial σ k) T]
  [Algebra S T] [IsScalarTower k S T] [IsScalarTower (MvPolynomial σ k) S T]
  [IsLocalization p S] [IsLocalization q T] {N : ℕ}

theorem map_diffBasis (i : σ) :
    KaehlerDifferential.map k k S T (diffBasis p S i) = diffBasis q T i := by
  rw [diffBasis_apply, diffBasis_apply, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

theorem map_orderedBasis (e : Fin N ≃ σ) (i : Fin N) :
    KaehlerDifferential.map k k S T (orderedBasis p S e i) = orderedBasis q T e i := by
  simp only [orderedBasis, Basis.reindex_apply, map_diffBasis p q]

/-- Extended partial derivatives commute with restriction. For `T` the fraction field, this
says that its partial derivatives preserve every intermediate localization. -/
theorem localPartial_restrict (i : σ) (f : S) :
    localPartial q T i (algebraMap S T f) = algebraMap S T (localPartial p S i f) := by
  rw [← diffBasis_repr_D, ← KaehlerDifferential.map_D k k,
    repr_map (diffBasis p S) (diffBasis q T) (map_diffBasis p q S T), diffBasis_repr_D]

omit [IsScalarTower k (MvPolynomial σ k) S] [IsScalarTower k (MvPolynomial σ k) T] in
/-- The ordinary top form restricts to the ordinary top form. -/
theorem topRestrict_topForm (e : Fin N ≃ σ) :
    topRestrict k S T N (topForm k S e) = topForm k T e := by
  rw [topForm, topRestrict_ιMulti_D, topForm]
  simp only [← IsScalarTower.algebraMap_apply]

/-- Taking the coefficient of a top form commutes with restriction. -/
theorem topCoeff_restrict (e : Fin N ≃ σ) (ω : ⋀[S]^N Ω[S⁄k]) :
    topCoeff q T e (topRestrict k S T N ω) = algebraMap S T (topCoeff p S e ω) :=
  topEquiv_restrict _ _ (map_orderedBasis p q S T e) ω

include p q in
/-- Restriction of top forms is injective along an injective map of localizations. -/
theorem topRestrict_injective_of_localization (e : Fin N ≃ σ)
    (h : Function.Injective (algebraMap S T)) : Function.Injective (topRestrict k S T N) :=
  topRestrict_injective _ _ (map_orderedBasis p q S T e) h

include p in
/-- A top form over `T` comes from `S` exactly when its coefficient does. -/
theorem mem_range_topRestrict_iff (e : Fin N ≃ σ) (ω : ⋀[T]^N Ω[T⁄k]) :
    ω ∈ Set.range (topRestrict k S T N) ↔ topCoeff q T e ω ∈ Set.range (algebraMap S T) := by
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨topCoeff p S e η, (topCoeff_restrict p q S T e η).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨(topCoeff p S e).symm a, (topCoeff q T e).injective ?_⟩
    rw [topCoeff_restrict p q, LinearEquiv.apply_symm_apply, ha]

end Naturality

section Cases

variable {k σ : Type*} [CommRing k] {N : ℕ} (e : Fin N ≃ σ)

/-- The polynomial ring is its own localization at the trivial submonoid, so the results
above also apply to restriction from the polynomial ring itself. -/
instance polynomial_isLocalization : IsLocalization (⊥ : Submonoid (MvPolynomial σ k))
    (MvPolynomial σ k) :=
  IsLocalization.self (by rintro _ rfl; exact isUnit_one)

theorem localPartial_polynomial (i : σ) :
    localPartial (⊥ : Submonoid (MvPolynomial σ k)) (MvPolynomial σ k) i = pderiv i :=
  (localPartial_unique ⊥ (MvPolynomial σ k) i (pderiv i) fun _ => rfl).symm

/-- The ordinary frame on the principal open of `f`. -/
abbrev awayTopFrame (f : MvPolynomial σ k) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial σ k) S] [Algebra k S] [IsScalarTower k (MvPolynomial σ k) S]
    [IsLocalization.Away f S] : Basis Unit S (⋀[S]^N Ω[S⁄k]) :=
  topFrame (Submonoid.powers f) S e

/-- The ordinary frame on the local ring at a prime. -/
abbrev primeTopFrame (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (S : Type*) [CommRing S]
    [Algebra (MvPolynomial σ k) S] [Algebra k S] [IsScalarTower k (MvPolynomial σ k) S]
    [IsLocalization.AtPrime S P] : Basis Unit S (⋀[S]^N Ω[S⁄k]) :=
  topFrame P.primeCompl S e

end Cases

section FractionField

variable {k σ : Type*} [Field k] {N : ℕ} (e : Fin N ≃ σ)
  (K : Type*) [Field K] [Algebra (MvPolynomial σ k) K] [Algebra k K]
  [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]

/-- The ordinary frame over the fraction field. -/
abbrev fieldTopFrame : Basis Unit K (⋀[K]^N Ω[K⁄k]) :=
  topFrame (nonZeroDivisors (MvPolynomial σ k)) K e

variable (k) in
/-- The partial derivative on the fraction field. -/
abbrev fieldPartial (i : σ) : Derivation k K K :=
  localPartial (nonZeroDivisors (MvPolynomial σ k)) K i

/-- The quotient rule for the partial derivative on the fraction field. -/
theorem fieldPartial_div (i : σ) (a b : MvPolynomial σ k) (hb : b ≠ 0) :
    fieldPartial k K i (algebraMap (MvPolynomial σ k) K a / algebraMap (MvPolynomial σ k) K b) =
      algebraMap (MvPolynomial σ k) K (pderiv i a * b - a * pderiv i b) /
        algebraMap (MvPolynomial σ k) K b ^ 2 := by
  have hb' : algebraMap (MvPolynomial σ k) K b ≠ 0 := by
    simpa using hb
  rw [Derivation.leibniz_div]
  simp only [localPartial_algebraMap, smul_eq_mul, map_sub, map_mul]
  field_simp

end FractionField

end

end LaurentCancellation
