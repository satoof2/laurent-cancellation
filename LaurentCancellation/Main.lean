module

public import LaurentCancellation.BaseChange
public import LaurentCancellation.TorusMatrix

/-!
# Common coordinates and shortening

`common_coordinate` is Theorem 1.1 and `shortening_iff`, `shortening_of_lt` are Corollary 1.2,
over an arbitrary scheme `S` and for arbitrary `S`-schemes `X` and `Y`. The corollary is proved
for the iterated products `torusPow X n = (⋯(X × T) × ⋯) × T` and transported to the products
`X × T^n` with the power `torusPower S (Fin n)`.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

variable {S : Scheme.{u}} {X Y : Over S}

/-! ### Theorem 1.1 -/

/-- Theorem 1.1. For every isomorphism `F : X × T² ≅ Y × T` over `S`, `alignA F` is an
automorphism over `X`, `alignB F` is an automorphism over `Y`, and `B ∘ F ∘ A⁻¹` preserves the
last projection. These automorphisms and the resulting isomorphism `shorten F : X × T ≅ Y`
commute with every base change, read through the standard comparisons of products. -/
theorem common_coordinate (F : (X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S) :
    ((alignA F).hom ≫ twoFst X = twoFst X ∧ (alignB F).hom ≫ prod.fst = prod.fst ∧
      ((alignA F).inv ≫ F.hom ≫ (alignB F).hom) ≫ prod.snd = prod.snd) ∧
    (shorten F).hom ≫ unitSection Y =
      unitSection (X ⨯ torus S) ≫ (alignA F).inv ≫ F.hom ≫ (alignB F).hom ∧
    ∀ (S' : Scheme.{u}) (s : S' ⟶ S),
      alignA (baseIso s F) = (twoTorusBaseIso s X).symm ≪≫
        (Over.pullback s).mapIso (alignA F) ≪≫ twoTorusBaseIso s X ∧
      alignB (baseIso s F) = (prodTorusBaseIso s Y).symm ≪≫
        (Over.pullback s).mapIso (alignB F) ≪≫ prodTorusBaseIso s Y ∧
      shorten (baseIso s F) = (prodTorusBaseIso s X).symm ≪≫
        (Over.pullback s).mapIso (shorten F) :=
  ⟨⟨alignA_hom_twoFst F, alignB_hom_fst F, alignedIso_hom_snd F⟩, shorten_hom_unitSection F,
    fun _ s => ⟨alignA_baseIso s F, alignB_baseIso s F, shorten_baseIso s F⟩⟩

/-- Theorem 1.1, consequence for isomorphism classes. -/
theorem nonempty_iso_of_two_one (h : Nonempty ((X ⨯ torus S) ⨯ torus S ≅ Y ⨯ torus S)) :
    Nonempty (X ⨯ torus S ≅ Y) :=
  h.map shorten

/-! ### Corollary 1.2 for iterated products -/

/-- The product of an isomorphism with the identity of the iterated torus. -/
def torusPowCongr (e : X ≅ Y) : ∀ n, torusPow X n ≅ torusPow Y n
  | 0 => e
  | n + 1 => prod.mapIso (torusPowCongr e n) (Iso.refl (torus S))

/-- One application of Theorem 1.1 lowers both exponents by one. -/
def shortenStep {m n : ℕ} (F : torusPow X (m + 2) ≅ torusPow Y (n + 1)) :
    torusPow X (m + 1) ≅ torusPow Y n :=
  shorten (X := torusPow X m) (Y := torusPow Y n) F

theorem torusPow_shortening_succ (n : ℕ) :
    Nonempty (torusPow X (n + 1) ≅ torusPow Y (n + 1)) ↔
      Nonempty (X ⨯ torus S ≅ Y ⨯ torus S) := by
  constructor
  · induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (h.map shortenStep)
  · rintro ⟨e⟩
    induction n with
    | zero => exact ⟨e⟩
    | succ n ih => exact ih.map fun e' => prod.mapIso e' (Iso.refl (torus S))

/-- Corollary 1.2, equal exponents. -/
theorem torusPow_shortening_iff {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (torusPow X n ≅ torusPow Y n) ↔ Nonempty (X ⨯ torus S ≅ Y ⨯ torus S) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact torusPow_shortening_succ n

/-- Corollary 1.2, unequal exponents. The case `q = 0` is trivial and included. -/
theorem torusPow_shortening_of_lt {p q : ℕ} (hpq : q < p)
    (h : Nonempty (torusPow X p ≅ torusPow Y q)) : Nonempty (torusPow X (p - q) ≅ Y) := by
  induction q generalizing p with
  | zero => exact h
  | succ q ih =>
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    rw [show m + 2 - (q + 1) = m + 1 - q by omega]
    exact ih (by omega) (h.map shortenStep)

/-! ### Comparison with the power of the torus -/

/-- The morphism to a power of the torus with given components. -/
def finTorusLift {W : Over S} {n : ℕ} (f : Fin n → (W ⟶ torus S)) : W ⟶ torusPower S (Fin n) :=
  Pi.lift f

@[reassoc (attr := simp)]
theorem finTorusLift_proj {W : Over S} {n : ℕ} (f : Fin n → (W ⟶ torus S)) (i : Fin n) :
    finTorusLift f ≫ torusPowerProj S i = f i := Pi.lift_comp_π _ i

theorem finTorus_hom_ext {W : Over S} {n : ℕ} {f g : W ⟶ torusPower S (Fin n)}
    (h : ∀ i, f ≫ torusPowerProj S i = g ≫ torusPowerProj S i) : f = g := Pi.hom_ext _ _ h

/-- The product with the power with no factor. -/
def prodTorusPowerZero (X : Over S) : X ≅ X ⨯ torusPower S (Fin 0) where
  hom := prod.lift (𝟙 X) (finTorusLift fun i => i.elim0)
  inv := prod.fst
  hom_inv_id := prod.lift_fst _ _
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp
    · exact finTorus_hom_ext fun i => i.elim0

/-- Splitting off the last factor of a power. -/
def torusPowerSucc (S : Scheme.{u}) (n : ℕ) :
    torusPower S (Fin (n + 1)) ≅ torusPower S (Fin n) ⨯ torus S where
  hom := prod.lift (finTorusLift fun i => torusPowerProj S i.castSucc)
    (torusPowerProj S (Fin.last n))
  inv := finTorusLift (Fin.lastCases prod.snd fun i => prod.fst ≫ torusPowerProj S i)
  hom_inv_id := by
    refine finTorus_hom_ext fun i => ?_
    induction i using Fin.lastCases <;> simp
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · refine finTorus_hom_ext fun i => ?_
      simp
    · simp

/-- Adjoining one more factor to a comparison with a power. -/
def prodTorusPowerSucc {W : Over S} {n : ℕ} (e : W ≅ X ⨯ torusPower S (Fin n)) :
    W ⨯ torus S ≅ X ⨯ torusPower S (Fin (n + 1)) :=
  prod.mapIso e (Iso.refl (torus S)) ≪≫ prod.associator X (torusPower S (Fin n)) (torus S) ≪≫
    prod.mapIso (Iso.refl X) (torusPowerSucc S n).symm

theorem prodTorusPowerSucc_hom_fst {W : Over S} {n : ℕ} (e : W ≅ X ⨯ torusPower S (Fin n)) :
    (prodTorusPowerSucc e).hom ≫ prod.fst = prod.fst ≫ e.hom ≫ prod.fst := by
  simp [prodTorusPowerSucc]

/-- The iterated product is the product with the power of the torus. -/
def torusPowIso (X : Over S) : ∀ n, torusPow X n ≅ X ⨯ torusPower S (Fin n)
  | 0 => prodTorusPowerZero X
  | n + 1 => prodTorusPowerSucc (torusPowIso X n)

/-- The comparison lies over `X`. -/
theorem torusPowIso_hom_fst (X : Over S) (n : ℕ) :
    (torusPowIso X n).hom ≫ prod.fst = torusPowFst X n := by
  induction n with
  | zero => exact prod.lift_fst _ _
  | succ n ih =>
    exact (prodTorusPowerSucc_hom_fst (torusPowIso X n)).trans (congrArg (prod.fst ≫ ·) ih)

/-! ### Corollary 1.2 -/

/-- Corollary 1.2, equal exponents: for `n ≥ 1`, `X × T^n ≅ Y × T^n` if and only if
`X × T ≅ Y × T`. -/
theorem shortening_iff {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (X ⨯ torusPower S (Fin n) ≅ Y ⨯ torusPower S (Fin n)) ↔
      Nonempty (X ⨯ torus S ≅ Y ⨯ torus S) := by
  rw [← torusPow_shortening_iff hn]
  exact ⟨Nonempty.map fun e => torusPowIso X n ≪≫ e ≪≫ (torusPowIso Y n).symm,
    Nonempty.map fun e => (torusPowIso X n).symm ≪≫ e ≪≫ torusPowIso Y n⟩

/-- Corollary 1.2, unequal exponents: for `p > q`, `X × T^p ≅ Y × T^q` implies
`X × T^(p-q) ≅ Y`. -/
theorem shortening_of_lt {p q : ℕ} (hpq : q < p)
    (h : Nonempty (X ⨯ torusPower S (Fin p) ≅ Y ⨯ torusPower S (Fin q))) :
    Nonempty (X ⨯ torusPower S (Fin (p - q)) ≅ Y) :=
  (torusPow_shortening_of_lt hpq
    (h.map fun e => torusPowIso X p ≪≫ e ≪≫ (torusPowIso Y q).symm)).map
      fun e => (torusPowIso X (p - q)).symm ≪≫ e

end LaurentCancellation
