module

public import LaurentCancellation.Main
public import LaurentCancellation.RelativeSpec
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The affine case

For a commutative ring `k` and commutative `k`-algebras `A` and `B` put `L_n(A) = A[ℤⁿ]`. If
`L₂(A)` and `L₁(B)` are isomorphic as `k`-algebras, then so are `L₁(A)` and `B`. If `L_n(A)` and
`L_n(B)` are isomorphic as `k`-algebras for one `n ≥ 1`, then so are `L₁(A)` and `L₁(B)`.
The statements are read off from the ones over the base scheme `Spec k`.
-/

@[expose] public section

noncomputable section

universe u v w w'

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial

/-! ### Laurent polynomial algebras in several variables -/

/-- The Laurent polynomial algebra `L_n(A) = A[ℤⁿ]`. -/
abbrev laurentAlg (A : Type*) [CommRing A] (n : ℕ) : Type _ := AddMonoidAlgebra A (Fin n → ℤ)

/-- Splitting off the last exponent. -/
def lastExponent (n : ℕ) : (Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ) where
  toFun f := (f (Fin.last n), fun i => f i.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv f := Fin.snoc_init_self f
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl

section Algebra

variable (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]

/-- `L₀(A) = A`. -/
def laurentAlgZero : laurentAlg A 0 ≃ₐ[k] A := AddMonoidAlgebra.uniqueAlgEquiv k (Fin 0 → ℤ)

/-- `L_{n+1}(A)` is the Laurent polynomial ring over `L_n(A)`. -/
def laurentAlgSucc (n : ℕ) : laurentAlg A (n + 1) ≃ₐ[k] (laurentAlg A n)[T;T⁻¹] :=
  (AddMonoidAlgebra.domCongr k A (lastExponent n)).trans (AddMonoidAlgebra.curryAlgEquiv k)

/-- `L₁(A) = A[T;T⁻¹]`. -/
def laurentAlgOne : laurentAlg A 1 ≃ₐ[k] A[T;T⁻¹] :=
  (laurentAlgSucc k A 0).trans (AddMonoidAlgebra.mapAlgEquiv k ℤ (laurentAlgZero k A))

/-- `L₂(A) = A[T;T⁻¹][T;T⁻¹]`. -/
def laurentAlgTwo : laurentAlg A 2 ≃ₐ[k] A[T;T⁻¹][T;T⁻¹] :=
  (laurentAlgSucc k A 1).trans (AddMonoidAlgebra.mapAlgEquiv k ℤ (laurentAlgOne k A))

end Algebra

/-! ### Spectra of Laurent polynomial algebras -/

section Spectra

variable {k : Type u} [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

variable (k) in
/-- The spectrum of `A[T;T⁻¹]` over `Spec k` is the product of `Spec A` with the torus. -/
def relativeSpecLaurent :
    relativeSpec k A[T;T⁻¹] ≅ relativeSpec k A ⨯ torus (Spec (CommRingCat.of k)) :=
  Over.isoMk (asIso (chart (relativeSpec k A) (𝟙 (Spec (CommRingCat.of A))))) <| by
    change chart _ _ ≫ _ = Spec.map _
    rw [← Over.w (prod.fst : relativeSpec k A ⨯ torus _ ⟶ relativeSpec k A), chart_fst_assoc,
      Category.id_comp]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl

/-- The projection to `Spec A` corresponds to the inclusion of the coefficients. -/
theorem relativeSpecLaurent_hom_fst :
    (relativeSpecLaurent k A).hom ≫ prod.fst =
      relativeSpecMap (IsScalarTower.toAlgHom k A A[T;T⁻¹]) := by
  apply Over.OverMorphism.ext
  exact (chart_fst _ _).trans (Category.comp_id _)

variable (k) in
/-- The spectrum of `L_n(A)` over `Spec k` is `Spec A × T^n`. -/
def relativeSpecLaurentAlg :
    ∀ n, relativeSpec k (laurentAlg A n) ≅ torusPow (relativeSpec k A) n
  | 0 => (relativeSpecIso (laurentAlgZero k A)).symm
  | n + 1 => (relativeSpecIso (laurentAlgSucc k A n)).symm ≪≫
      relativeSpecLaurent k (laurentAlg A n) ≪≫
        prod.mapIso (relativeSpecLaurentAlg n) (Iso.refl _)

variable {A} {B : Type u} [CommRing B] [Algebra k B]

/-- An isomorphism of Laurent polynomial algebras as an isomorphism of products with tori. -/
def torusPowIsoOfAlgEquiv {p q : ℕ} (e : laurentAlg A p ≃ₐ[k] laurentAlg B q) :
    torusPow (relativeSpec k A) p ≅ torusPow (relativeSpec k B) q :=
  (relativeSpecLaurentAlg k A p).symm ≪≫ (relativeSpecIso e).symm ≪≫ relativeSpecLaurentAlg k B q

/-- An isomorphism of products with tori as an isomorphism of Laurent polynomial algebras. -/
def algEquivOfTorusPowIso {p q : ℕ}
    (i : torusPow (relativeSpec k A) p ≅ torusPow (relativeSpec k B) q) :
    laurentAlg A p ≃ₐ[k] laurentAlg B q :=
  algEquivOfRelativeSpecIso
    (relativeSpecLaurentAlg k B q ≪≫ i.symm ≪≫ (relativeSpecLaurentAlg k A p).symm)

theorem nonempty_laurentAlg_iff {p q : ℕ} :
    Nonempty (laurentAlg A p ≃ₐ[k] laurentAlg B q) ↔
      Nonempty (torusPow (relativeSpec k A) p ≅ torusPow (relativeSpec k B) q) :=
  ⟨Nonempty.map torusPowIsoOfAlgEquiv, Nonempty.map algEquivOfTorusPowIso⟩

/-- The isomorphism `A[r;r⁻¹] ≃ B` obtained from an isomorphism `A[x₁^±1, x₂^±1] ≃ B[y^±1]` by
Theorem 1.1. -/
def laurentShorten (e : A[T;T⁻¹][T;T⁻¹] ≃ₐ[k] B[T;T⁻¹]) : A[T;T⁻¹] ≃ₐ[k] B :=
  algEquivOfRelativeSpecIso <|
    (shorten <| prod.mapIso (relativeSpecLaurent k A).symm (Iso.refl _) ≪≫
      (relativeSpecLaurent k A[T;T⁻¹]).symm ≪≫ (relativeSpecIso e).symm ≪≫
        relativeSpecLaurent k B).symm ≪≫ (relativeSpecLaurent k A).symm

/-- Shortening for algebras in the universe of the base ring, unequal exponents. -/
theorem laurentAlg_shortening_of_lt_aux {p q : ℕ} (hpq : q < p)
    (h : Nonempty (laurentAlg A p ≃ₐ[k] laurentAlg B q)) :
    Nonempty (laurentAlg A (p - q) ≃ₐ[k] B) :=
  (nonempty_laurentAlg_iff (q := 0).mpr
    (torusPow_shortening_of_lt hpq (nonempty_laurentAlg_iff.mp h))).map
      fun e => e.trans (laurentAlgZero k B)

/-- Shortening for algebras in the universe of the base ring, equal exponents. -/
theorem laurentAlg_shortening_iff_aux {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (laurentAlg A n ≃ₐ[k] laurentAlg B n) ↔
      Nonempty (laurentAlg A 1 ≃ₐ[k] laurentAlg B 1) := by
  rw [nonempty_laurentAlg_iff, nonempty_laurentAlg_iff, torusPow_shortening_iff hn,
    torusPow_shortening_iff le_rfl]

end Spectra

/-! ### Arbitrary universes -/

section Universe

/-- An isomorphism of algebras over `k` is one over any ring identified with `k`. -/
def changeScalars {k K P Q : Type*} [CommRing k] [CommRing K] [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] [Algebra K P] [Algebra K Q] (ι : K ≃+* k)
    (hP : ∀ r, algebraMap K P r = algebraMap k P (ι r))
    (hQ : ∀ r, algebraMap K Q r = algebraMap k Q (ι r)) (e : P ≃ₐ[k] Q) : P ≃ₐ[K] Q :=
  AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun r => by
    rw [hP, hQ]
    exact e.commutes (ι r)

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {B : Type w} [CommRing B] [Algebra k B]

/-- The lift of an algebra to larger universes. -/
abbrev uliftAlgebra (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] :
    Algebra (ULift.{w} k) (ULift.{w'} A) := ULift.algebra' k (ULift.{w'} A)

attribute [local instance] uliftAlgebra

theorem laurentAlg_ulift_iff (p q : ℕ) :
    Nonempty (laurentAlg A p ≃ₐ[k] laurentAlg B q) ↔
      Nonempty (laurentAlg (ULift.{max u w} A) p ≃ₐ[ULift.{max v w} k]
        laurentAlg (ULift.{max u v} B) q) := by
  let a : laurentAlg (ULift.{max u w} A) p ≃ₐ[k] laurentAlg A p :=
    AddMonoidAlgebra.mapAlgEquiv k _ ULift.algEquiv
  let b : laurentAlg (ULift.{max u v} B) q ≃ₐ[k] laurentAlg B q :=
    AddMonoidAlgebra.mapAlgEquiv k _ ULift.algEquiv
  constructor
  · rintro ⟨e⟩
    exact ⟨changeScalars ULift.ringEquiv (fun _ => rfl) (fun _ => rfl)
      ((a.trans e).trans b.symm)⟩
  · rintro ⟨e⟩
    exact ⟨(a.symm.trans (changeScalars ULift.ringEquiv.symm (fun _ => rfl) (fun _ => rfl) e)).trans
      b⟩

/-- Corollary 1.2 for algebras, unequal exponents: for `p > q`, an isomorphism of `k`-algebras
`L_p(A) ≃ L_q(B)` implies `L_{p-q}(A) ≃ B`. -/
theorem laurentAlg_shortening_of_lt {p q : ℕ} (hpq : q < p)
    (h : Nonempty (laurentAlg A p ≃ₐ[k] laurentAlg B q)) :
    Nonempty (laurentAlg A (p - q) ≃ₐ[k] B) := by
  have h' := laurentAlg_shortening_of_lt_aux hpq ((laurentAlg_ulift_iff p q).mp h)
  exact ((laurentAlg_ulift_iff (p - q) 0).mpr
    (h'.map fun e => e.trans (laurentAlgZero _ _).symm)).map fun e => e.trans (laurentAlgZero k B)

/-- Corollary 1.2 for algebras, equal exponents. -/
theorem laurentAlg_shortening_iff {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (laurentAlg A n ≃ₐ[k] laurentAlg B n) ↔
      Nonempty (laurentAlg A 1 ≃ₐ[k] laurentAlg B 1) := by
  rw [laurentAlg_ulift_iff, laurentAlg_ulift_iff 1 1]
  exact laurentAlg_shortening_iff_aux hn

/-- Proposition 2.2. Let `A` and `B` be commutative algebras over a commutative ring `k`. If
`L₂(A) ≃ L₁(B)` over `k`, then `L₁(A) ≃ B` over `k`. If `L_n(A) ≃ L_n(B)` over `k` for one
`n ≥ 1`, then `L₁(A) ≃ L₁(B)` over `k`. -/
theorem affine_shortening :
    (Nonempty (laurentAlg A 2 ≃ₐ[k] laurentAlg B 1) → Nonempty (laurentAlg A 1 ≃ₐ[k] B)) ∧
    ∀ n, 1 ≤ n → Nonempty (laurentAlg A n ≃ₐ[k] laurentAlg B n) →
      Nonempty (laurentAlg A 1 ≃ₐ[k] laurentAlg B 1) :=
  ⟨laurentAlg_shortening_of_lt (by omega), fun _ hn => (laurentAlg_shortening_iff hn).mp⟩

/-- Proposition 2.2 for Laurent polynomial rings in one variable. -/
theorem laurentPolynomial_shortening :
    (Nonempty (A[T;T⁻¹][T;T⁻¹] ≃ₐ[k] B[T;T⁻¹]) → Nonempty (A[T;T⁻¹] ≃ₐ[k] B)) ∧
    ∀ n, 1 ≤ n → Nonempty (laurentAlg A n ≃ₐ[k] laurentAlg B n) →
      Nonempty (A[T;T⁻¹] ≃ₐ[k] B[T;T⁻¹]) :=
  ⟨fun h => (affine_shortening.1 (h.map fun e =>
      ((laurentAlgTwo k A).trans e).trans (laurentAlgOne k B).symm)).map
        fun e => (laurentAlgOne k A).symm.trans e,
    fun n hn h => (affine_shortening.2 n hn h).map
      fun e => ((laurentAlgOne k A).symm.trans e).trans (laurentAlgOne k B)⟩

end Universe

end LaurentCancellation
