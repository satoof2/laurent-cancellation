module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Spectra of algebras as schemes over the base

For a commutative ring `k`, isomorphisms of `k`-algebras `A ≃ₐ[k] B` correspond to isomorphisms
`Spec B ≅ Spec A` over `Spec k`. The correspondence is contravariant, and no hypothesis on the
structure maps is needed.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-- The spectrum of a commutative `k`-algebra as a scheme over `Spec k`. -/
abbrev relativeSpec (A : Type u) [CommRing A] [Algebra k A] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.algebraMap k A)

variable {k}
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

/-! ### Morphisms -/

/-- Morphisms `Spec B ⟶ Spec A` over `Spec k` are homomorphisms `A →ₐ[k] B`. -/
def relativeSpecHomEquiv : (relativeSpec k B ⟶ relativeSpec k A) ≃ (A →ₐ[k] B) :=
  Equiv.trans
    { toFun := fun φ => ⟨φ.left, Over.w φ⟩
      invFun := fun s => Over.homMk s.val s.property
      left_inv := fun φ => Over.homMk_eta φ _
      right_inv := fun _ => rfl }
    (Spec.homEquivAlgHom (R := k) (A := A) (B := B))

/-- The morphism of spectra over `Spec k` given by a homomorphism of `k`-algebras. -/
def relativeSpecMap (f : A →ₐ[k] B) : relativeSpec k B ⟶ relativeSpec k A :=
  relativeSpecHomEquiv.symm f

@[simp] theorem relativeSpecHomEquiv_map (f : A →ₐ[k] B) :
    relativeSpecHomEquiv (relativeSpecMap f) = f := Equiv.apply_symm_apply _ _

@[simp] theorem relativeSpecMap_homEquiv (φ : relativeSpec k B ⟶ relativeSpec k A) :
    relativeSpecMap (relativeSpecHomEquiv φ) = φ := Equiv.symm_apply_apply _ _

theorem relativeSpecHom_apply (φ : relativeSpec k B ⟶ relativeSpec k A) (a : A) :
    relativeSpecHomEquiv φ a = (Spec.preimage φ.left).hom a := rfl

@[simp] theorem relativeSpecMap_left (f : A →ₐ[k] B) :
    (relativeSpecMap f).left = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

@[simp] theorem relativeSpecHom_id :
    relativeSpecHomEquiv (𝟙 (relativeSpec k A)) = AlgHom.id k A := by
  ext a
  exact ConcreteCategory.congr_hom (Spec.preimage_id (R := CommRingCat.of A)) a

/-- Composition of morphisms over `Spec k` corresponds to composition in the opposite order. -/
theorem relativeSpecHom_comp (φ : relativeSpec k C ⟶ relativeSpec k B)
    (ψ : relativeSpec k B ⟶ relativeSpec k A) :
    relativeSpecHomEquiv (φ ≫ ψ) = (relativeSpecHomEquiv φ).comp (relativeSpecHomEquiv ψ) := by
  ext a
  rw [relativeSpecHom_apply, Over.comp_left, Spec.preimage_comp]
  rfl

@[simp] theorem relativeSpecMap_id : relativeSpecMap (AlgHom.id k A) = 𝟙 _ := by
  apply relativeSpecHomEquiv.injective
  rw [relativeSpecHomEquiv_map, relativeSpecHom_id]

theorem relativeSpecMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    relativeSpecMap (g.comp f) = relativeSpecMap g ≫ relativeSpecMap f := by
  apply relativeSpecHomEquiv.injective
  rw [relativeSpecHom_comp, relativeSpecHomEquiv_map, relativeSpecHomEquiv_map,
    relativeSpecHomEquiv_map]

/-! ### Isomorphisms -/

/-- The isomorphism of spectra over `Spec k` given by an isomorphism of `k`-algebras. -/
@[simps]
def relativeSpecIso (e : A ≃ₐ[k] B) : relativeSpec k B ≅ relativeSpec k A where
  hom := relativeSpecMap e.toAlgHom
  inv := relativeSpecMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← relativeSpecMap_comp, ← relativeSpecMap_id]
    congr 1
    ext b
    exact e.apply_symm_apply b
  inv_hom_id := by
    rw [← relativeSpecMap_comp, ← relativeSpecMap_id]
    congr 1
    ext a
    exact e.symm_apply_apply a

/-- The isomorphism of `k`-algebras given by an isomorphism of spectra over `Spec k`. -/
def algEquivOfRelativeSpecIso (i : relativeSpec k B ≅ relativeSpec k A) : A ≃ₐ[k] B :=
  AlgEquiv.ofAlgHom (relativeSpecHomEquiv i.hom) (relativeSpecHomEquiv i.inv)
    (by rw [← relativeSpecHom_comp, i.hom_inv_id, relativeSpecHom_id])
    (by rw [← relativeSpecHom_comp, i.inv_hom_id, relativeSpecHom_id])

theorem algEquivOfRelativeSpecIso_apply (i : relativeSpec k B ≅ relativeSpec k A) (a : A) :
    algEquivOfRelativeSpecIso i a = relativeSpecHomEquiv i.hom a := rfl

theorem algEquivOfRelativeSpecIso_symm_apply (i : relativeSpec k B ≅ relativeSpec k A) (b : B) :
    (algEquivOfRelativeSpecIso i).symm b = relativeSpecHomEquiv i.inv b := rfl

/-- Isomorphisms of `k`-algebras are isomorphisms of spectra over `Spec k`. -/
def relativeSpecIsoEquiv : (A ≃ₐ[k] B) ≃ (relativeSpec k B ≅ relativeSpec k A) where
  toFun := relativeSpecIso
  invFun := algEquivOfRelativeSpecIso
  left_inv e := by
    ext a
    exact DFunLike.congr_fun (relativeSpecHomEquiv_map e.toAlgHom) a
  right_inv i := Iso.ext (relativeSpecMap_homEquiv i.hom)

theorem nonempty_algEquiv_iff :
    Nonempty (A ≃ₐ[k] B) ↔ Nonempty (relativeSpec k B ≅ relativeSpec k A) :=
  relativeSpecIsoEquiv.nonempty_congr

end LaurentCancellation
