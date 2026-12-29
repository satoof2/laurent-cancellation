module

public import LaurentCancellation.ConnectedDescent
public import LaurentCancellation.ChartTransport
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Descent of locally constant functions along products with the torus

For every scheme `S` and every `S`-scheme `D`, a locally constant function on `D × T^n` is the
pullback of a unique function on `D`, namely its restriction along the unit section. The power
is the iterated product `(⋯(D × T) × ⋯) × T`, and `n = 0` is allowed.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial

variable {S : Scheme.{u}} {α : Type v}

/-! ### Connectedness of the fibers -/

/-- The spectrum of a Laurent polynomial ring over a domain is irreducible. -/
theorem laurentSpec_irreducible (A : CommRingCat.{u}) [IsDomain A] :
    IrreducibleSpace (Spec (laurentRing A)) := by
  have : IsDomain A[T;T⁻¹] := inferInstanceAs (IsDomain (AddMonoidAlgebra A ℤ))
  exact PrimeSpectrum.irreducibleSpace (R := A[T;T⁻¹])

/-- The fibers of `D × T ⟶ D` are connected. -/
theorem torusFiber_connected (D : Over S) (d : D.left) :
    ConnectedSpace ((prod.fst : D ⨯ torus S ⟶ D).left.fiber d) := by
  have : IsDomain (D.left.residueField d) := inferInstance
  have := laurentSpec_irreducible (D.left.residueField d)
  exact (torusFiberIso D d).hom.homeomorph.surjective.connectedSpace
    (torusFiberIso D d).hom.homeomorph.continuous

@[reassoc (attr := simp)]
theorem unitSection_left_fst (D : Over S) :
    (unitSection D).left ≫ (prod.fst : D ⨯ torus S ⟶ D).left = 𝟙 D.left := by
  rw [← Over.comp_left, unitSection_fst, Over.id_left]

/-! ### One factor -/

/-- A locally constant function on `D × T` is the pullback of its restriction to `D`. -/
theorem torusDescend_comp (D : Over S) {h : (D ⨯ torus S).left → α} (hh : IsLocallyConstant h) :
    (fun w => sectionDescend (unitSection D).left h ((prod.fst : D ⨯ torus S ⟶ D).left w)) = h :=
  sectionDescend_comp _ _ (unitSection_left_fst D)
    (fun d => (torusFiber_connected D d).toPreconnectedSpace) hh

/-- Locally constant functions on `D × T` descend uniquely to `D`. -/
theorem existsUnique_torusDescend (D : Over S) {h : (D ⨯ torus S).left → α}
    (hh : IsLocallyConstant h) :
    ∃! g : D.left → α, IsLocallyConstant g ∧
      (fun w => g ((prod.fst : D ⨯ torus S ⟶ D).left w)) = h :=
  existsUnique_descend _ _ (unitSection_left_fst D)
    (fun d => (torusFiber_connected D d).toPreconnectedSpace) hh

/-- Descent from `D × T` commutes with pullback along `D' ⟶ D`. -/
theorem torusDescend_natural {D' D : Over S} (k : D' ⟶ D) (h : (D ⨯ torus S).left → α) :
    sectionDescend (unitSection D').left (fun w => h ((torusMap k).left w)) =
      fun d => sectionDescend (unitSection D).left h (k.left d) :=
  sectionDescend_natural _ _ _ _
    (by rw [← Over.comp_left, unitSection_torusMap, Over.comp_left]) h

/-! ### Iterated products -/

/-- The iterated product of `D` with `n` copies of the torus. -/
def torusPow (D : Over S) : ℕ → Over S
  | 0 => D
  | n + 1 => torusPow D n ⨯ torus S

/-- The projection from the iterated product to `D`. -/
def torusPowFst (D : Over S) : ∀ n, torusPow D n ⟶ D
  | 0 => 𝟙 D
  | n + 1 => (prod.fst : torusPow D n ⨯ torus S ⟶ _) ≫ torusPowFst D n

/-- The unit section of the iterated product. -/
def torusPowSection (D : Over S) : ∀ n, D ⟶ torusPow D n
  | 0 => 𝟙 D
  | n + 1 => torusPowSection D n ≫ unitSection (torusPow D n)

/-- Restriction of the iterated product along a morphism of the first factor. -/
def torusPowMap {D' D : Over S} (k : D' ⟶ D) : ∀ n, torusPow D' n ⟶ torusPow D n
  | 0 => k
  | n + 1 => torusMap (torusPowMap k n)

@[reassoc (attr := simp)]
theorem torusPowSection_fst (D : Over S) (n : ℕ) :
    torusPowSection D n ≫ torusPowFst D n = 𝟙 D := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    change (torusPowSection D n ≫ unitSection _) ≫ prod.fst ≫ torusPowFst D n = _
    rw [Category.assoc, unitSection_fst_assoc, ih]

@[reassoc]
theorem torusPowMap_fst {D' D : Over S} (k : D' ⟶ D) (n : ℕ) :
    torusPowMap k n ≫ torusPowFst D n = torusPowFst D' n ≫ k := by
  induction n with
  | zero => exact (Category.comp_id k).trans (Category.id_comp k).symm
  | succ n ih =>
    change torusMap (torusPowMap k n) ≫ prod.fst ≫ torusPowFst D n =
      (prod.fst ≫ torusPowFst D' n) ≫ k
    rw [torusMap_fst_assoc, ih, Category.assoc]

@[reassoc]
theorem torusPowSection_map {D' D : Over S} (k : D' ⟶ D) (n : ℕ) :
    torusPowSection D' n ≫ torusPowMap k n = k ≫ torusPowSection D n := by
  induction n with
  | zero => exact (Category.id_comp k).trans (Category.comp_id k).symm
  | succ n ih =>
    change (torusPowSection D' n ≫ unitSection _) ≫ torusMap (torusPowMap k n) =
      k ≫ torusPowSection D n ≫ unitSection _
    rw [Category.assoc, unitSection_torusMap, reassoc_of% ih]

theorem torusPowSection_left_fst (D : Over S) (n : ℕ) :
    (torusPowSection D n).left ≫ (torusPowFst D n).left = 𝟙 D.left := by
  rw [← Over.comp_left, torusPowSection_fst, Over.id_left]

/-- A locally constant function on `D × T^n` is the pullback of its restriction to `D`. -/
theorem torusPowDescend_comp (D : Over S) (n : ℕ) {h : (torusPow D n).left → α}
    (hh : IsLocallyConstant h) :
    (fun w => sectionDescend (torusPowSection D n).left h ((torusPowFst D n).left w)) = h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := ih (sectionDescend_lc (unitSection (torusPow D n)).left hh)
    have h₂ := torusDescend_comp (torusPow D n) hh
    funext w
    exact (congrFun h₁ ((prod.fst : torusPow D n ⨯ torus S ⟶ _).left w)).trans (congrFun h₂ w)

/-- Locally constant functions on `D × T^n` descend uniquely to `D`. -/
theorem existsUnique_torusPowDescend (D : Over S) (n : ℕ) {h : (torusPow D n).left → α}
    (hh : IsLocallyConstant h) :
    ∃! g : D.left → α, IsLocallyConstant g ∧ (fun w => g ((torusPowFst D n).left w)) = h :=
  ⟨sectionDescend (torusPowSection D n).left h,
    ⟨sectionDescend_lc _ hh, torusPowDescend_comp D n hh⟩,
    fun _ hg => sectionDescend_unique _ _ (torusPowSection_left_fst D n) hg.2⟩

/-- Descent from `D × T^n` commutes with pullback along `D' ⟶ D`. -/
theorem torusPowDescend_natural {D' D : Over S} (k : D' ⟶ D) (n : ℕ)
    (h : (torusPow D n).left → α) :
    sectionDescend (torusPowSection D' n).left (fun w => h ((torusPowMap k n).left w)) =
      fun d => sectionDescend (torusPowSection D n).left h (k.left d) :=
  sectionDescend_natural _ _ _ _
    (by rw [← Over.comp_left, torusPowSection_map, Over.comp_left]) h

/-- Unique descent for a scheme `W` presented as `D × T^n` by an isomorphism `F`. -/
theorem existsUnique_descend_of_iso (D : Over S) (n : ℕ) {W : Scheme.{u}}
    (F : W ≅ (torusPow D n).left) {h : W → α} (hh : IsLocallyConstant h) :
    ∃! g : D.left → α, IsLocallyConstant g ∧
      (fun w => g ((F.hom ≫ (torusPowFst D n).left) w)) = h := by
  have hF : ∀ w, F.inv (F.hom w) = w := fun w => by
    rw [← Scheme.Hom.comp_apply, F.hom_inv_id]
    rfl
  have hs : ((torusPowSection D n).left ≫ F.inv) ≫ F.hom ≫ (torusPowFst D n).left = 𝟙 _ := by
    rw [Category.assoc, F.inv_hom_id_assoc, torusPowSection_left_fst]
  refine ⟨sectionDescend ((torusPowSection D n).left ≫ F.inv) h,
    ⟨sectionDescend_lc _ hh, ?_⟩, fun _ hg => sectionDescend_unique _ _ hs hg.2⟩
  funext w
  have key := congrFun (torusPowDescend_comp D n (hh.comp_continuous F.inv.continuous)) (F.hom w)
  simpa only [sectionDescend_apply, Function.comp_apply, Scheme.Hom.comp_apply, hF] using key

end LaurentCancellation
