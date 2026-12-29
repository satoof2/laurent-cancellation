module

public import LaurentCancellation.BundleProducts
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! # Proper finite relative products and their open charts -/

@[expose] public section
noncomputable section

namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry

universe u
variable {B : Scheme.{u}}

private def splitFirst {n : ℕ} (L : Fin (n+1) → Over B) :
    ∏ᶜ L ≅ L 0 ⨯ (∏ᶜ fun i : Fin n => L i.succ) where
  hom := prod.lift (Pi.π L 0) (Pi.lift fun i : Fin n => Pi.π L i.succ)
  inv := Pi.lift (Fin.cases prod.fst fun i =>
    prod.snd ≫ Pi.π (fun j : Fin n => L j.succ) i)
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    cases i using Fin.cases
    · exact prod.lift_fst _ _
    · exact (prod.lift_snd_assoc _ _ _).trans (Pi.lift_comp_π _ _)
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp, Pi.lift_comp_π]
      rfl
    · rw [Category.assoc, prod.lift_snd, Category.id_comp]
      refine Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
      rfl

private theorem properOfOverIso {X Y : Over B} (e : X ≅ Y) (h : IsProper Y.hom) :
    IsProper X.hom := by
  rw [← Over.w e.hom]
  infer_instance

private theorem properFinProduct {n : ℕ} (L : Fin n → Over B)
    (h : ∀ i, IsProper (L i).hom) : IsProper (∏ᶜ L).hom := by
  induction n with
  | zero =>
    let e : ∏ᶜ L ≅ Over.mk (𝟙 B) :=
      { hom := Over.homMk (∏ᶜ L).hom
        inv := Pi.lift fun i => Fin.elim0 i
        hom_inv_id := Pi.hom_ext _ _ fun i => Fin.elim0 i
        inv_hom_id := by ext; simp }
    exact properOfOverIso e (show IsProper (𝟙 B) by infer_instance)
  | succ n ih =>
    let T := ∏ᶜ fun i : Fin n => L i.succ
    have ht : IsProper T.hom := ih _ fun i => h i.succ
    have hh := h 0
    apply properOfOverIso (splitFirst L)
    rw [← Over.w (prod.fst (X := L 0) (Y := T)), ← Over.prodLeftIsoPullback_hom_fst]
    infer_instance

variable {J : Type} [Finite J] (L : J → Over B)

/-- A finite relative product of proper schemes is proper, including the empty family. -/
theorem properFamilyProduct (h : ∀ j, IsProper (L j).hom) : IsProper (∏ᶜ L).hom := by
  let e := (Finite.equivFin J).symm
  exact properOfOverIso (Pi.reindex e L).symm (properFinProduct _ fun i => h (e i))

variable (V : ∀ j, (L j).left.Opens)

/-- The simultaneous inverse image of the chosen opens. -/
def familyProductOpen : (∏ᶜ L).left.Opens :=
  ⨅ j, (Pi.π L j).left ⁻¹ᵁ V j

theorem mem_familyProductOpen (p : (∏ᶜ L).left) :
    p ∈ familyProductOpen L V ↔ ∀ j, (Pi.π L j).left p ∈ V j := by
  rw [familyProductOpen, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

/-- Choosing one of the two opens independently in each factor covers the product. -/
theorem familyProductOpen_cover (W : ∀ j, Bool → (L j).left.Opens)
    (h : ∀ j, W j false ⊔ W j true = ⊤) :
    (⨆ s : J → Bool, familyProductOpen L (fun j => W j (s j))) = ⊤ := by
  apply top_unique
  intro p _
  have hp (j : J) : ∃ b, (Pi.π L j).left p ∈ W j b := by
    have hm : (Pi.π L j).left p ∈ W j false ⊔ W j true := by rw [h]; trivial
    exact Or.elim hm (fun t => ⟨false, t⟩) (fun t => ⟨true, t⟩)
  choose s hs using hp
  exact (le_iSup (fun t : J → Bool => familyProductOpen L (fun j => W j (t j))) s)
    ((mem_familyProductOpen L _ p).mpr hs)

variable {X Y : Over B}

/-- An open subscheme with its induced structure map. -/
def familyOpenOver (X : Over B) (U : X.left.Opens) : Over B := Over.mk (U.ι ≫ X.hom)

def familyOpenIncl (X : Over B) (U : X.left.Opens) : familyOpenOver X U ⟶ X :=
  Over.homMk U.ι rfl

instance familyOpenIncl_mono (X : Over B) (U : X.left.Opens) :
    Mono (familyOpenIncl X U) := by
  have : Mono (familyOpenIncl X U).left := by
    change Mono U.ι
    infer_instance
  exact Over.mono_of_mono_left _

theorem familyOpenRange (U : X.left.Opens) (f : Y ⟶ X) (h : ∀ p, f.left p ∈ U) :
    Set.range f.left ⊆ Set.range U.ι := by
  rw [U.range_ι]
  rintro _ ⟨p, rfl⟩
  exact h p

def familyOpenLift (U : X.left.Opens) (f : Y ⟶ X) (h : ∀ p, f.left p ∈ U) :
    Y ⟶ familyOpenOver X U := by
  let g := IsOpenImmersion.lift U.ι f.left (familyOpenRange U f h)
  refine Over.homMk g ?_
  change g ≫ U.ι ≫ X.hom = _
  rw [← Category.assoc, show g ≫ U.ι = f.left from IsOpenImmersion.lift_fac _ _ _, Over.w]

theorem familyOpenLift_incl (U : X.left.Opens) (f : Y ⟶ X) (h : ∀ p, f.left p ∈ U) :
    familyOpenLift U f h ≫ familyOpenIncl X U = f := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac U.ι f.left (familyOpenRange U f h)

theorem familyOpenIncl_mem (U : X.left.Opens) (p : (familyOpenOver X U).left) :
    (familyOpenIncl X U).left p ∈ U := by
  change U.ι p ∈ (U : Set _)
  rw [← U.range_ι]
  exact ⟨p, rfl⟩

/-- Product of the selected open immersions. -/
def familyProductIncl : (∏ᶜ fun j => familyOpenOver (L j) (V j)) ⟶ ∏ᶜ L :=
  Pi.lift fun j => Pi.π (fun i => familyOpenOver (L i) (V i)) j ≫ familyOpenIncl _ _

theorem familyProductIncl_mem (p) :
    (familyProductIncl L V).left p ∈ familyProductOpen L V := by
  rw [mem_familyProductOpen]
  intro j
  change ((familyProductIncl L V ≫ Pi.π L j).left) p ∈ V j
  rw [familyProductIncl, Pi.lift_comp_π]
  exact familyOpenIncl_mem (V j) _

def familyProductProj (j : J) :
    familyOpenOver (∏ᶜ L) (familyProductOpen L V) ⟶ familyOpenOver (L j) (V j) :=
  familyOpenLift (V j) (familyOpenIncl _ (familyProductOpen L V) ≫ Pi.π L j)
    (fun p => (mem_familyProductOpen L V _).mp (familyOpenIncl_mem (familyProductOpen L V) p) j)

@[reassoc (attr := simp)]
theorem familyProductProj_incl (j : J) :
    familyProductProj L V j ≫ familyOpenIncl (L j) (V j) =
      familyOpenIncl _ (familyProductOpen L V) ≫ Pi.π L j :=
  familyOpenLift_incl _ _ _

private theorem familyProductProj_fac :
    Pi.lift (familyProductProj L V) ≫ familyProductIncl L V =
      familyOpenIncl _ (familyProductOpen L V) := by
  refine Pi.hom_ext _ _ fun j => ?_
  rw [Category.assoc, familyProductIncl, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    familyProductProj_incl]

/-- The relative product of open subschemes is the open cut out by all projections. -/
def familyProductOpenIso :
    familyOpenOver (∏ᶜ L) (familyProductOpen L V) ≅
      ∏ᶜ fun j => familyOpenOver (L j) (V j) where
  hom := Pi.lift (familyProductProj L V)
  inv := familyOpenLift _ (familyProductIncl L V) (familyProductIncl_mem L V)
  hom_inv_id := by
    rw [← cancel_mono (familyOpenIncl _ (familyProductOpen L V)), Category.assoc,
      familyOpenLift_incl, familyProductProj_fac, Category.id_comp]
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun j => ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp,
      ← cancel_mono (familyOpenIncl (L j) (V j)), Category.assoc,
      familyProductProj_incl, ← Category.assoc, familyOpenLift_incl,
      familyProductIncl, Pi.lift_comp_π]

@[reassoc (attr := simp)]
theorem familyProductOpenIso_hom_incl :
    (familyProductOpenIso L V).hom ≫ familyProductIncl L V =
      familyOpenIncl _ (familyProductOpen L V) :=
  familyProductProj_fac L V

@[reassoc (attr := simp)]
theorem familyProductOpenIso_inv_incl :
    (familyProductOpenIso L V).inv ≫ familyOpenIncl _ (familyProductOpen L V) =
      familyProductIncl L V :=
  familyOpenLift_incl _ (familyProductIncl L V) (familyProductIncl_mem L V)

end LaurentCancellation
