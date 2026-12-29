module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Line sheaves and their tensor powers

Let `X` be a scheme. The tensor product of sheaves of `𝒪_X`-modules is the sheafification of the
tensor product of presheaves. Morphisms of presheaves of modules that are locally injective and
locally surjective are stable under tensor products (`modW_whiskerRight`), so the symmetric
monoidal structure on presheaves of modules descends to `X.Modules`.

A line sheaf is a sheaf of modules locally isomorphic to the structure sheaf. The isomorphism
classes of line sheaves form a commutative monoid `LineClass X`. If the classes of two line sheaves
satisfy `[L] ^ m = 1` and `[Q] = [L] ^ r`, then `L ^ ⊗ m ≅ 𝒪` and `L ^ ⊗ r ≅ Q`
(`nonempty_sheafPow_isos`). The existence of inverses in `LineClass X` is neither used nor proved.

A frame of `L` over `U` is a section which is a basis of the sections over every smaller open.
Tensor products of frames are frames. If `e' = u e`, the units obtained from a trivialization of
`L ^ ⊗ m` satisfy `t' = u ^ m t`, and the frames of `Q` obtained from `L ^ ⊗ r ≅ Q` differ by
`u ^ r` (`powUnit_smul`, `app_powSection_smul`).

No affineness assumption is made; `X = Spec R` is a special case.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
open scoped TensorProduct

namespace LaurentCancellation

/-! ### Relations in a tensor product -/

/-- If `∑ i, m i ⊗ n i = 0`, then the `n i` are combinations of finitely many `y p` whose
coefficients satisfy linear relations with the `m i` and finitely many further elements `μ`, where
the coefficients of each `μ` annihilate the family `y`. -/
theorem exists_relations_of_sum_tmul_eq_zero {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {k : ℕ} (m : Fin k → M) (n : Fin k → N)
    (h : ∑ i, m i ⊗ₜ[R] n i = 0) :
    ∃ (l : ℕ) (y : Fin l → N) (α : Fin k → Fin l → R) (s : Finset M) (β : M → Fin l → R),
      (∀ i, n i = ∑ p, α i p • y p) ∧ (∀ μ, ∑ p, β μ p • y p = 0) ∧
      ∀ p, ∑ i, α i p • m i + ∑ μ ∈ s, β μ p • μ = 0 := by
  classical
  let G : ((Fin k ⊕ M) →₀ R) →ₗ[R] M := Finsupp.linearCombination R (Sum.elim m id)
  have hG : Function.Surjective G := fun μ => ⟨Finsupp.single (.inr μ) 1, by simp [G]⟩
  let z : ((Fin k ⊕ M) →₀ R) ⊗[R] N := ∑ i, Finsupp.single (Sum.inl i) 1 ⊗ₜ n i
  have hz : G.rTensor N z = 0 := by simpa [z, G] using h
  have hex : Function.Exact (LinearMap.ker G).subtype G := LinearMap.exact_subtype_ker_map G
  obtain ⟨w, hw⟩ := (rTensor_exact (M := LinearMap.ker G) N hex hG z).mp hz
  obtain ⟨l, κ, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  have key : ∀ c, ∑ p, (κ p : (Fin k ⊕ M) →₀ R) c • y p = Sum.elim n 0 c := fun c => by
    have := congr(TensorProduct.finsuppScalarLeft R N (Fin k ⊕ M) $hw c)
    simp only [z, map_sum, LinearMap.rTensor_tmul, Finset.sum_apply',
      TensorProduct.finsuppScalarLeft_apply_tmul_apply, Submodule.subtype_apply] at this
    rw [this]
    rcases c with i | μ
    · simp [Finsupp.single_apply]
    · simp
  refine ⟨l, y, fun i p => (κ p : (Fin k ⊕ M) →₀ R) (.inl i),
    Finset.univ.biUnion fun p => (κ p : (Fin k ⊕ M) →₀ R).support.toRight,
    fun μ p => (κ p : (Fin k ⊕ M) →₀ R) (.inr μ), fun i => (key (.inl i)).symm,
    fun μ => key (.inr μ), fun p => ?_⟩
  have hp : G (κ p) = 0 := (κ p).2
  rw [show G (κ p) = _ from Finsupp.linearCombination_apply _ _, Finsupp.sum_of_support_subset
    (s := Finset.univ.disjSum (Finset.univ.biUnion fun p =>
      (κ p : (Fin k ⊕ M) →₀ R).support.toRight)) _ _ _ (by simp), Finset.sum_disjSum] at hp
  · simpa using hp
  · rintro (i | μ) hc
    · simp
    · simp only [Finset.inr_mem_disjSum, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_toRight]
      exact ⟨p, hc⟩

/-! ### Presheaves of modules -/

variable {X : Scheme.{u}}

instance : MonoidalCategory X.PresheafOfModules :=
  inferInstanceAs (MonoidalCategory (PresheafOfModulesOfCommRing.{u} X.presheaf))

instance : SymmetricCategory X.PresheafOfModules :=
  inferInstanceAs (SymmetricCategory (PresheafOfModulesOfCommRing.{u} X.presheaf))

/-- The sections of a presheaf of modules over `U`. -/
abbrev PreSec (P : X.PresheafOfModules) (U : X.Opens) : Type u :=
  PresheafOfModulesOfCommRing.obj (R := X.presheaf) P (op U)

/-- Restriction of sections of a presheaf of modules. -/
def preRes (P : X.PresheafOfModules) {U V : X.Opens} (h : V ≤ U) : PreSec P U →+ PreSec P V :=
  (P.presheaf.map (homOfLE h).op).hom

section

variable (P Q : X.PresheafOfModules) {U V W : X.Opens}

theorem preRes_smul (h : V ≤ U) (r : Γ(X, U)) (s : PreSec P U) :
    preRes P h (r • s) = X.presheaf.map (homOfLE h).op r • preRes P h s := P.map_smul _ _ _

theorem preRes_preRes (h : V ≤ U) (h' : W ≤ V) (s : PreSec P U) :
    preRes P h' (preRes P h s) = preRes P (h'.trans h) s :=
  congr(($(P.presheaf.map_comp (homOfLE h).op (homOfLE h').op).hom : _ → _) s).symm

theorem preRes_tmul (h : V ≤ U) (s : PreSec P U) (t : PreSec Q U) :
    preRes (P ⊗ Q) h (s ⊗ₜ[Γ(X, U)] t : PreSec P U ⊗[Γ(X, U)] PreSec Q U) =
      (preRes P h s ⊗ₜ[Γ(X, V)] preRes Q h t : PreSec P V ⊗[Γ(X, V)] PreSec Q V) := rfl

variable {P Q}

/-- A morphism of presheaves of modules on sections over `U`. -/
def preApp (f : P ⟶ Q) (U : X.Opens) : PreSec P U →ₗ[Γ(X, U)] PreSec Q U := (f.app (op U)).hom

theorem preApp_preRes (f : P ⟶ Q) (h : V ≤ U) (s : PreSec P U) :
    preApp f V (preRes P h s) = preRes Q h (preApp f U s) :=
  PresheafOfModules.naturality_apply f (homOfLE h).op s

theorem preApp_comp {C : X.PresheafOfModules} (f : P ⟶ Q) (g : Q ⟶ C) (U : X.Opens)
    (s : PreSec P U) : preApp (f ≫ g) U s = preApp g U (preApp f U s) := rfl

end

/-- Finitely many neighbourhoods of a point of `U` contain a common one inside `U`. -/
theorem exists_opens_le {x : X} {U : X.Opens} (hx : x ∈ U) {ι : Type*} [Finite ι]
    (V : ι → X.Opens) (hV : ∀ i, x ∈ V i) :
    ∃ W : X.Opens, W ≤ U ∧ x ∈ W ∧ ∀ i, W ≤ V i := by
  cases nonempty_fintype ι
  exact ⟨U ⊓ Finset.univ.inf V, inf_le_left,
    ⟨hx, by simpa [← SetLike.mem_coe, Opens.coe_finset_inf] using hV⟩,
    fun i => inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))⟩

/-- A section with zero image vanishes locally. -/
def IsLocInj {P Q : X.PresheafOfModules} (f : P ⟶ Q) : Prop :=
  ∀ (U : X.Opens) (s : PreSec P U), preApp f U s = 0 → ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
    x ∈ V ∧ preRes P h s = 0

/-- Every section is locally in the image. -/
def IsLocSurj {P Q : X.PresheafOfModules} (f : P ⟶ Q) : Prop :=
  ∀ (U : X.Opens) (t : PreSec Q U), ∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U),
    x ∈ V ∧ ∃ s : PreSec P V, preApp f V s = preRes Q h t

variable (X) in
/-- The morphisms of presheaves of modules inverted by sheafification. -/
abbrev modW : MorphismProperty X.PresheafOfModules :=
  ((Opens.grothendieckTopology X).W (A := AddCommGrpCat.{u})).inverseImage
    (PresheafOfModules.toPresheaf _)

variable {P Q : X.PresheafOfModules} {f : P ⟶ Q}

/-- The morphisms in `modW X` are the locally injective and locally surjective ones. -/
theorem modW_iff : modW X f ↔ IsLocInj f ∧ IsLocSurj f := by
  change (Opens.grothendieckTopology X).W ((PresheafOfModules.toPresheaf _).map f) ↔ _
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  refine and_congr ⟨fun h U s hs x hx => ?_, fun h => ⟨fun {U} s t hst => ?_⟩⟩
    ⟨fun h U t x hx => ?_, fun h => ⟨fun {U} t x hx => ?_⟩⟩
  · obtain ⟨V, i, hV, hx⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map f) (X := op U) s 0 (hs.trans (map_zero _).symm) x hx
    exact ⟨V, i.le, hx, hV.trans (map_zero _)⟩
  · intro x hx
    obtain ⟨V, i, hx, hV⟩ := h U.unop (s - t : PreSec P U.unop)
      ((map_sub (preApp f U.unop) _ _).trans (sub_eq_zero.mpr hst)) x hx
    exact ⟨V, homOfLE i, sub_eq_zero.mp ((map_sub (preRes P i) _ _).symm.trans hV), hx⟩
  · obtain ⟨V, i, ⟨s, hs⟩, hx⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map f) (U := op U) t x hx
    exact ⟨V, i.le, hx, s, hs⟩
  · obtain ⟨V, i, hx, s, hs⟩ := h U t x hx
    exact ⟨V, homOfLE i, ⟨s, hs⟩, hx⟩

/-- Local injectivity is stable under tensor products, for locally surjective morphisms. -/
theorem IsLocInj.whiskerRight (hi : IsLocInj f) (hs : IsLocSurj f) (C : X.PresheafOfModules) :
    IsLocInj (f ▷ C) := by
  intro U s h x hx
  obtain ⟨k, a, c, rfl⟩ := TensorProduct.exists_sum_tmul_eq (R := Γ(X, U)) (M := PreSec P U)
    (N := PreSec C U) s
  replace h : (preApp f U).rTensor (PreSec C U) (∑ i, a i ⊗ₜ[Γ(X, U)] c i) = 0 := h
  simp only [map_sum, LinearMap.rTensor_tmul] at h
  obtain ⟨l, y, α, S, β, hc, hβ, hα⟩ := exists_relations_of_sum_tmul_eq_zero _ _ h
  choose V hVU hxV b hb using fun μ : S => hs U μ x hx
  obtain ⟨W, hWU, hxW, hW⟩ := exists_opens_le hx V hxV
  let r : Γ(X, U) → Γ(X, W) := X.presheaf.map (homOfLE hWU).op
  let e : Fin l → PreSec P W := fun p => ∑ i, r (α i p) • preRes P hWU (a i) +
    ∑ μ : S, r (β μ p) • preRes P (hW μ) (b μ)
  have he : ∀ p, preApp f W (e p) = 0 := fun p => by
    have := congr(preRes Q hWU $(hα p))
    simp only [e, map_add, map_sum, map_smul, preApp_preRes, hb, preRes_preRes]
    rw [← Finset.sum_coe_sort S] at this
    simpa only [map_add, map_sum, preRes_smul, map_zero] using this
  choose V' hV' hxV' he' using fun p => hi W (e p) (he p) x hxW
  obtain ⟨W', hWW, hxW', hW'⟩ := exists_opens_le hxW V' hxV'
  refine ⟨W', hWW.trans hWU, hxW', ?_⟩
  refine (preRes_preRes _ hWU hWW _).symm.trans ?_
  have key : preRes (P ⊗ C) hWU (∑ i, a i ⊗ₜ[Γ(X, U)] c i : PreSec P U ⊗[Γ(X, U)] PreSec C U) =
      (∑ p, e p ⊗ₜ[Γ(X, W)] preRes C hWU (y p) : PreSec P W ⊗[Γ(X, W)] PreSec C W) := by
    have hβ' : ∀ μ, ∑ p, r (β μ p) • preRes C hWU (y p) = 0 := fun μ => by
      simpa only [map_sum, preRes_smul, map_zero] using congr(preRes C hWU $(hβ μ))
    simp only [e, TensorProduct.add_tmul, TensorProduct.sum_tmul, Finset.sum_add_distrib,
      TensorProduct.smul_tmul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin l))
      (t := Finset.univ (α := S))]
    simp only [← TensorProduct.tmul_sum, hβ', TensorProduct.tmul_zero, Finset.sum_const_zero,
      add_zero]
    refine (map_sum (preRes (P ⊗ C) hWU) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [preRes_tmul, hc i, map_sum]
    simp only [preRes_smul, r]
    rfl
  refine (congrArg (preRes (P ⊗ C) hWW) key).trans ?_
  refine (map_sum (preRes (P ⊗ C) hWW) _ _).trans (Finset.sum_eq_zero fun p _ => ?_)
  rw [preRes_tmul, ← preRes_preRes P (hV' p) (hW' p), he', map_zero,
    TensorProduct.zero_tmul]
  rfl

theorem IsLocSurj.whiskerRight (hs : IsLocSurj f) (C : X.PresheafOfModules) :
    IsLocSurj (f ▷ C) := by
  intro U t x hx
  obtain ⟨k, b, c, rfl⟩ := TensorProduct.exists_sum_tmul_eq (R := Γ(X, U)) (M := PreSec Q U)
    (N := PreSec C U) t
  choose V hVU hxV a ha using fun i => hs U (b i) x hx
  obtain ⟨W, hWU, hxW, hW⟩ := exists_opens_le hx V hxV
  refine ⟨W, hWU, hxW, (∑ i, preRes P (hW i) (a i) ⊗ₜ[Γ(X, W)] preRes C hWU (c i) :
    PreSec P W ⊗[Γ(X, W)] PreSec C W), ?_⟩
  refine (map_sum ((preApp f W).rTensor (PreSec C W)) _ _).trans <|
    (Finset.sum_congr rfl fun i _ => ?_).trans (map_sum (preRes (Q ⊗ C) hWU) _ _).symm
  change preApp f W (preRes P (hW i) (a i)) ⊗ₜ[Γ(X, W)] preRes C hWU (c i) =
    preRes Q hWU (b i) ⊗ₜ[Γ(X, W)] preRes C hWU (c i)
  rw [preApp_preRes, ha, preRes_preRes]

theorem modW_whiskerRight (hf : modW X f) (C : X.PresheafOfModules) : modW X (f ▷ C) := by
  rw [modW_iff] at hf ⊢
  exact ⟨hf.1.whiskerRight hf.2 C, hf.2.whiskerRight C⟩

instance : (modW X).IsMonoidal where
  whiskerRight _ hf C := modW_whiskerRight hf C
  whiskerLeft C _ _ f hf := ((modW X).arrow_mk_iso_iff
    (Arrow.isoMk (β_ C _) (β_ C _))).mpr (modW_whiskerRight hf C)

/-! ### The tensor product of sheaves of modules -/

variable (X) in
/-- Sheafification of presheaves of modules. -/
abbrev modSheafification : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

variable (X) in
/-- The presheaf of modules underlying a sheaf of modules. -/
abbrev modForget : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)

variable (X) in
/-- Sheafification is left adjoint to the forgetful functor. -/
abbrev modAdj : modSheafification X ⊣ modForget X :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

instance : (modSheafification X).IsLocalization (modW X) :=
  inferInstanceAs ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).IsLocalization _)

variable (X) in
/-- The structure sheaf as a sheaf of modules. -/
abbrev unitSheaf : X.Modules := SheafOfModules.unit X.ringCatSheaf

instance : IsIso (modAdj X).counit :=
  inferInstanceAs (IsIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit)

variable (X) in
/-- The structure sheaf is its own sheafification. -/
def sheafificationUnitIso : (modSheafification X).obj (𝟙_ X.PresheafOfModules) ≅ unitSheaf X :=
  (asIso (modAdj X).counit).app (unitSheaf X)

instance : MonoidalCategory X.Modules :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (L := modSheafification X) (W := modW X)
    (sheafificationUnitIso X)))

instance : SymmetricCategory X.Modules :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (L := modSheafification X) (W := modW X)
    (sheafificationUnitIso X)))

instance : (modSheafification X).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (L := modSheafification X) (W := modW X) (sheafificationUnitIso X)).Monoidal

instance : (modForget X).LaxMonoidal := (modAdj X).rightAdjointLaxMonoidal

theorem tensorUnit_modules : 𝟙_ X.Modules = unitSheaf X := rfl

theorem modW_unit (P : X.PresheafOfModules) : modW X ((modAdj X).unit.app P) :=
  (Opens.grothendieckTopology X).W_toSheafify P.presheaf

/-- The comparison from the presheaf tensor product to the sheaf tensor product is locally
bijective. -/
theorem modW_mu (L M : X.Modules) :
    modW X (Functor.LaxMonoidal.μ (modForget X) L M) := by
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
  exact (modW X).comp_mem _ _ (modW_unit _) (MorphismProperty.of_isIso _ _)

/-! ### Pure tensors -/

section PureTensor

variable {L L' M M' : X.Modules} {U V : X.Opens}

/-- Sections of a sheaf of modules, as sections of the underlying presheaf. -/
def toPre (s : Γ(L, U)) : PreSec ((modForget X).obj L) U := s

/-- Inverse of `toPre`. -/
def ofPre (s : PreSec ((modForget X).obj L) U) : Γ(L, U) := s

theorem ofPre_smul (r : Γ(X, U)) (s : PreSec ((modForget X).obj L) U) :
    ofPre (r • s) = r • ofPre s := rfl

theorem toPre_smul (r : Γ(X, U)) (s : Γ(L, U)) : toPre (r • s) = r • toPre s := rfl

theorem map_ofPre (h : V ≤ U) (s : PreSec ((modForget X).obj L) U) :
    L.presheaf.map (homOfLE h).op (ofPre s) = ofPre (preRes _ h s) := rfl

theorem app_ofPre (f : L ⟶ L') (s : PreSec ((modForget X).obj L) U) :
    f.app U (ofPre s) = ofPre (preApp ((modForget X).map f) U s) := rfl

/-- The section `s ⊗ t` of the presheaf tensor product. -/
def preTmul {P Q : X.PresheafOfModules} (s : PreSec P U) (t : PreSec Q U) : PreSec (P ⊗ Q) U :=
  (s ⊗ₜ[Γ(X, U)] t : PreSec P U ⊗[Γ(X, U)] PreSec Q U)

/-- The section `s ⊗ t` of `L ⊗ M`. -/
def tmulSection (s : Γ(L, U)) (t : Γ(M, U)) : Γ(L ⊗ M, U) :=
  ofPre (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U (preTmul (toPre s) (toPre t)))

theorem smul_tmulSection (r : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tmulSection (r • s) t = r • tmulSection s t := by
  rw [tmulSection, tmulSection, ← ofPre_smul, ← map_smul]
  rfl

theorem tmulSection_smul (r : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tmulSection s (r • t) = r • tmulSection s t := by
  rw [tmulSection, tmulSection, ← ofPre_smul, ← map_smul]
  exact congrArg (fun z => ofPre (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U z))
    (TensorProduct.tmul_smul (R := Γ(X, U)) r (toPre s) (toPre t))

theorem map_tmulSection (h : V ≤ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ⊗ M).presheaf.map (homOfLE h).op (tmulSection s t) =
      tmulSection (L.presheaf.map (homOfLE h).op s) (M.presheaf.map (homOfLE h).op t) := by
  rw [tmulSection, map_ofPre, ← preApp_preRes]
  rfl

theorem tensorHom_app_tmulSection (f : L ⟶ L') (g : M ⟶ M') (s : Γ(L, U)) (t : Γ(M, U)) :
    (f ⊗ₘ g).app U (tmulSection s t) = tmulSection (f.app U s) (g.app U t) := by
  rw [tmulSection, app_ofPre, ← preApp_comp, ← Functor.LaxMonoidal.μ_natural, preApp_comp]
  rfl

end PureTensor

/-! ### Frames -/

/-- The tensor product of two bases with one element is a basis. -/
theorem bijective_smul_tmul {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {a : A} {b : B} (ha : Function.Bijective fun r : R => r • a)
    (hb : Function.Bijective fun r : R => r • b) :
    Function.Bijective fun r : R => r • (a ⊗ₜ[R] b) := by
  let ea : R ≃ₗ[R] A := .ofBijective (LinearMap.toSpanSingleton R A a) ha
  let eb : R ≃ₗ[R] B := .ofBijective (LinearMap.toSpanSingleton R B b) hb
  convert ((TensorProduct.lid R R).symm ≪≫ₗ TensorProduct.congr ea eb).bijective using 1
  funext r
  have h1 : ea 1 = a := one_smul R a
  have h2 : eb r = r • b := rfl
  simp [h1, h2]

section Frame

variable {L M : X.Modules} {U V W : X.Opens}

/-- Restriction of sections. -/
abbrev modRes (h : V ≤ U) (s : Γ(L, U)) : Γ(L, V) := L.presheaf.map (homOfLE h).op s

theorem modRes_modRes (h : V ≤ U) (h' : W ≤ V) (s : Γ(L, U)) :
    modRes h' (modRes h s) = modRes (h'.trans h) s :=
  preRes_preRes ((modForget X).obj L) h h' (toPre s)

theorem modRes_smul (h : V ≤ U) (r : Γ(X, U)) (s : Γ(L, U)) :
    modRes h (r • s) = X.presheaf.map (homOfLE h).op r • modRes h s := L.map_smul _ _ _

/-- `e` is a frame of `L` over `U` if it is a basis of the sections over every smaller open. -/
def IsFrame (e : Γ(L, U)) : Prop :=
  ∀ ⦃V : X.Opens⦄ (h : V ≤ U), Function.Bijective fun r : Γ(X, V) => r • modRes h e

theorem IsFrame.res {e : Γ(L, U)} (he : IsFrame e) (h : V ≤ U) : IsFrame (modRes h e) := by
  intro W h'
  rw [modRes_modRes]
  exact he _

theorem IsFrame.map {e : Γ(L, U)} (he : IsFrame e) (φ : L ≅ M) : IsFrame (φ.hom.app U e) := by
  intro V h
  have hb : Function.Bijective (φ.hom.app V) := ConcreteCategory.bijective_of_isIso _
  convert hb.comp (he h) using 1
  funext r
  exact ((φ.hom.app_smul r _).trans (congrArg (r • ·)
    (congr(($(φ.hom.mapPresheaf.naturality (homOfLE h).op)) e)))).symm

theorem IsFrame.injective_tmul {e : Γ(L, U)} {f : Γ(M, U)} (he : IsFrame e) (hf : IsFrame f)
    (h : V ≤ U) : Function.Injective fun r : Γ(X, V) => r • modRes h (tmulSection e f) := by
  have hμ := (modW_iff.mp (modW_mu L M)).1
  have key : ∀ r : Γ(X, V), r • modRes h (tmulSection e f) = 0 → r = 0 := fun r hr => by
    have h0 := hμ V (r • preTmul (toPre (modRes h e)) (toPre (modRes h f))) (by
      rw [map_smul]
      rw [modRes, map_tmulSection] at hr
      exact hr)
    choose W hWV hxW hW using h0
    refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : V => W x.1 x.2) V
      (fun x => homOfLE (hWV x.1 x.2))
      (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩) r 0 fun x => ?_
    refine ((bijective_smul_tmul (he ((hWV x.1 x.2).trans h)) (hf ((hWV x.1 x.2).trans h))).1
      ?_).trans (map_zero _).symm
    have := hW x.1 x.2
    rw [preRes_smul] at this
    rw [← modRes_modRes h (hWV x.1 x.2), ← modRes_modRes h (hWV x.1 x.2)]
    exact this.trans (zero_smul _ _).symm
  intro r r' hrr
  exact sub_eq_zero.mp (key _ ((sub_smul _ _ _).trans (sub_eq_zero.mpr hrr)))

/-- The tensor product of two frames is a frame. -/
theorem IsFrame.tmul {e : Γ(L, U)} {f : Γ(M, U)} (he : IsFrame e) (hf : IsFrame f) :
    IsFrame (tmulSection e f) := by
  intro V h
  refine ⟨he.injective_tmul hf h, fun t => ?_⟩
  have hs := (modW_iff.mp (modW_mu L M)).2 V (toPre t)
  choose W hWV hxW s hs using hs
  have hr : ∀ x hx, ∃ r : Γ(X, W x hx), r • modRes ((hWV x hx).trans h) (tmulSection e f) =
      modRes (hWV x hx) t := fun x hx => by
    obtain ⟨r, hr⟩ := (bijective_smul_tmul (he ((hWV x hx).trans h)) (hf ((hWV x hx).trans h))).2
      (s x hx)
    refine ⟨r, ?_⟩
    have := hs x hx
    rw [← hr] at this
    rw [modRes, map_tmulSection, ← smul_tmulSection]
    exact this
  choose r hr using hr
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun x : V => W x.1 x.2) V
    (fun x => homOfLE (hWV x.1 x.2)) (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩)
    (fun x => r x.1 x.2) (fun x y => he.injective_tmul hf
      (inf_le_left.trans ((hWV x.1 x.2).trans h)) (by
        have hx := congrArg (modRes (L := L ⊗ M) (inf_le_left : W x.1 x.2 ⊓ W y.1 y.2 ≤ _))
          (hr x.1 x.2)
        have hy := congrArg (modRes (L := L ⊗ M) (inf_le_right : W x.1 x.2 ⊓ W y.1 y.2 ≤ _))
          (hr y.1 y.2)
        rw [modRes_smul, modRes_modRes, modRes_modRes] at hx hy
        exact hx.trans hy.symm))
  refine ⟨g, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, (L ⊗ M).isSheaf⟩ (fun x : V => W x.1 x.2) V
      (fun x => homOfLE (hWV x.1 x.2))
      (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩) _ _ fun x => ?_
  refine (modRes_smul (hWV x.1 x.2) g _).trans ?_
  rw [modRes_modRes]
  exact (congrArg (fun c : Γ(X, W x.1 x.2) =>
    c • modRes ((hWV x.1 x.2).trans h) (tmulSection e f)) (hg x)).trans (hr x.1 x.2)

/-- Two frames over the same open differ by a unique unit. -/
theorem IsFrame.existsUnique_unit {e e' : Γ(L, U)} (he : IsFrame e) (he' : IsFrame e') :
    ∃! u : Γ(X, U)ˣ, e' = u • e := by
  have h1 : ∀ s : Γ(L, U), modRes le_rfl s = s := fun s =>
    congr($(L.presheaf.map_id (op U)) s)
  have hb := he le_rfl
  have hb' := he' le_rfl
  rw [h1] at hb hb'
  obtain ⟨r, hr : r • e = e'⟩ := hb.2 e'
  obtain ⟨r', hr' : r' • e' = e⟩ := hb'.2 e
  have h : r' * r = 1 := hb.1 (show (r' * r) • e = (1 : Γ(X, U)) • e by
    rw [mul_smul, hr, hr', one_smul])
  exact ⟨⟨r, r', (mul_comm _ _).trans h, h⟩, hr.symm,
    fun u hu => Units.ext (hb.1 (hu.symm.trans hr.symm))⟩

/-- A function on `U`, as a section of the unit sheaf. -/
def structureSection (r : Γ(X, U)) : Γ(𝟙_ X.Modules, U) := r

theorem smul_structureSection (r s : Γ(X, U)) :
    r • structureSection s = structureSection (r * s) := rfl

theorem modRes_structureSection (h : V ≤ U) (r : Γ(X, U)) :
    modRes h (structureSection r) = structureSection (X.presheaf.map (homOfLE h).op r) := rfl

theorem isFrame_structureSection_one : IsFrame (structureSection (1 : Γ(X, U))) := by
  intro V h
  have hr : (fun r : Γ(X, V) => r • modRes h (structureSection 1)) =
      structureSection := funext fun r => by
    rw [modRes_structureSection, smul_structureSection, map_one, mul_one]
  rw [hr]
  exact Function.bijective_id

/-- A frame of the structure sheaf is a unit. -/
theorem IsFrame.existsUnique_structureSection {s : Γ(𝟙_ X.Modules, U)} (hs : IsFrame s) :
    ∃! t : Γ(X, U)ˣ, s = structureSection t := by
  obtain ⟨t, ht, huniq⟩ := isFrame_structureSection_one.existsUnique_unit hs
  have h : ∀ v : Γ(X, U)ˣ, v • structureSection (1 : Γ(X, U)) = structureSection v := fun v =>
    (smul_structureSection (v : Γ(X, U)) 1).trans (congrArg structureSection (mul_one _))
  exact ⟨t, ht.trans (h t), fun v hv => huniq v (hv.trans (h v).symm)⟩

/-! ### Tensor powers -/

/-- The tensor powers of a sheaf of modules. -/
def sheafPow (L : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | k + 1 => sheafPow L k ⊗ L

/-- The section `e ⊗ ⋯ ⊗ e` of a tensor power. -/
def powSection (e : Γ(L, U)) : ∀ k, Γ(sheafPow L k, U)
  | 0 => structureSection 1
  | k + 1 => tmulSection (powSection e k) e

theorem powSection_zero (e : Γ(L, U)) : powSection e 0 = structureSection 1 := rfl

theorem powSection_succ (e : Γ(L, U)) (k : ℕ) :
    powSection e (k + 1) = tmulSection (powSection e k) e := rfl

theorem modRes_powSection (h : V ≤ U) (e : Γ(L, U)) (k : ℕ) :
    modRes h (powSection e k) = powSection (modRes h e) k := by
  induction k with
  | zero => exact (modRes_structureSection h 1).trans (congrArg structureSection (map_one _))
  | succ k ih => exact (map_tmulSection h _ _).trans (congrArg (tmulSection · _) ih)

theorem powSection_smul (r : Γ(X, U)) (e : Γ(L, U)) (k : ℕ) :
    powSection (r • e) k = r ^ k • powSection e k := by
  induction k with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [powSection_succ, ih, smul_tmulSection, tmulSection_smul, ← mul_smul, ← pow_succ]
    rfl

theorem IsFrame.pow {e : Γ(L, U)} (he : IsFrame e) (k : ℕ) : IsFrame (powSection e k) := by
  induction k with
  | zero => exact isFrame_structureSection_one
  | succ k ih => exact ih.tmul he

end Frame

/-! ### Line sheaves -/

section Line

variable {L M : X.Modules}

/-- Sheaves of modules locally isomorphic to the structure sheaf. -/
def IsLineSheaf (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (L.restrict U.ι ≅ unitSheaf U)

/-- A frame of a restriction along an open immersion is a frame on the image. -/
theorem IsFrame.of_restrict {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {W : Y.Opens}
    {e : Γ(L.restrict j, W)} (he : IsFrame e) :
    IsFrame (L := L) (U := j ''ᵁ W) ((L.restrictAppIso j W).hom e) := by
  intro V h
  obtain ⟨V, rfl⟩ : ∃ V' : Y.Opens, V = j ''ᵁ V' :=
    ⟨j ⁻¹ᵁ V, by rw [j.image_preimage_eq_opensRange_inf]; exact
      (inf_eq_right.mpr (h.trans (j.image_le_opensRange W))).symm⟩
  have h' : V ≤ W := (j.image_le_image_iff _ _).mp h
  have hb : Function.Bijective (j.appIso V).hom := ConcreteCategory.bijective_of_isIso _
  have hc : Function.Bijective (L.restrictAppIso j V).hom := ConcreteCategory.bijective_of_isIso _
  convert hc.comp ((he h').comp hb) using 1
  funext r
  have := Scheme.Modules.smul_restrictAppIso_hom_apply j L V ((j.appIso V).hom r) (modRes h' e)
  simp only [Iso.hom_inv_id_apply] at this
  exact this.symm

/-- The isomorphism with the structure sheaf given by a frame. -/
theorem IsFrame.nonempty_iso {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e) :
    Nonempty (L.restrict U.ι ≅ unitSheaf U) := by
  have hU : ∀ W : (U : Scheme.{u}).Opens, U.ι ''ᵁ W ≤ U := fun W => by
    simpa using U.ι.image_le_opensRange W
  let s : (L.restrict U.ι).val.sections := PresheafOfModules.sectionsMk
    (fun W => modRes (hU W.unop) e) (fun W W' i =>
      modRes_modRes (hU W.unop) (U.ι.image_mono i.unop.le) e)
  let φ : unitSheaf U ⟶ L.restrict U.ι := (SheafOfModules.unitHomEquiv _).symm s
  have hφ : IsIso φ := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    have hb : Function.Bijective (U.ι.appIso W).inv := ConcreteCategory.bijective_of_isIso _
    exact (he (hU W)).comp hb
  exact ⟨(asIso φ).symm⟩

/-- A sheaf of modules is a line sheaf if and only if it has frames around every point. -/
theorem isLineSheaf_iff :
    IsLineSheaf L ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ e : Γ(L, U), IsFrame e := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨U, hx, ⟨φ⟩⟩ := h x
    exact ⟨U.ι ''ᵁ ⊤, ⟨⟨x, hx⟩, trivial, rfl⟩, _,
      (isFrame_structureSection_one.map φ.symm).of_restrict U.ι⟩
  · obtain ⟨U, hx, e, he⟩ := h x
    exact ⟨U, hx, he.nonempty_iso⟩

theorem isLineSheaf_unit : IsLineSheaf (𝟙_ X.Modules) :=
  isLineSheaf_iff.mpr fun _ => ⟨⊤, trivial, _, isFrame_structureSection_one⟩

theorem IsLineSheaf.of_iso (hL : IsLineSheaf L) (φ : L ≅ M) : IsLineSheaf M :=
  isLineSheaf_iff.mpr fun x =>
    let ⟨U, hx, _, he⟩ := isLineSheaf_iff.mp hL x
    ⟨U, hx, _, he.map φ⟩

theorem IsLineSheaf.tensor (hL : IsLineSheaf L) (hM : IsLineSheaf M) : IsLineSheaf (L ⊗ M) := by
  rw [isLineSheaf_iff] at hL hM ⊢
  intro x
  obtain ⟨U, hx, e, he⟩ := hL x
  obtain ⟨V, hx', f, hf⟩ := hM x
  exact ⟨U ⊓ V, ⟨hx, hx'⟩, _, (he.res inf_le_left).tmul (hf.res inf_le_right)⟩

theorem IsLineSheaf.pow (hL : IsLineSheaf L) (k : ℕ) : IsLineSheaf (sheafPow L k) := by
  induction k with
  | zero => exact isLineSheaf_unit
  | succ k ih => exact ih.tensor hL

/-! ### Isomorphism classes -/

variable (X) in
/-- The isomorphism classes of line sheaves, with the tensor product as multiplication. -/
def LineClass : Submonoid (Skeleton X.Modules) where
  carrier := {c | ∃ L : X.Modules, IsLineSheaf L ∧ toSkeleton L = c}
  one_mem' := ⟨_, isLineSheaf_unit, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨L, hL, rfl⟩ ⟨M, hM, rfl⟩
    exact ⟨_, hL.tensor hM, Skeleton.toSkeleton_tensorObj L M⟩

/-- The class of a line sheaf. -/
def lineClass (L : X.Modules) (hL : IsLineSheaf L) : LineClass X := ⟨toSkeleton L, L, hL, rfl⟩

/-- Two line sheaves have the same class if and only if they are isomorphic. -/
theorem lineClass_eq_iff (hL : IsLineSheaf L) (hM : IsLineSheaf M) :
    lineClass L hL = lineClass M hM ↔ Nonempty (L ≅ M) :=
  Subtype.ext_iff.trans toSkeleton_eq_toSkeleton_iff

theorem lineClass_unit : lineClass (𝟙_ X.Modules) isLineSheaf_unit = 1 := rfl

theorem lineClass_tensor (hL : IsLineSheaf L) (hM : IsLineSheaf M) :
    lineClass (L ⊗ M) (hL.tensor hM) = lineClass L hL * lineClass M hM :=
  Subtype.ext (Skeleton.toSkeleton_tensorObj L M)

theorem lineClass_pow (hL : IsLineSheaf L) (k : ℕ) :
    lineClass (sheafPow L k) (hL.pow k) = lineClass L hL ^ k := by
  induction k with
  | zero => exact lineClass_unit.trans (pow_zero _).symm
  | succ k ih => rw [pow_succ, ← ih]; exact lineClass_tensor (hL.pow k) hL

/-- The relations `[L] ^ m = 1` and `[Q] = [L] ^ r` between classes give isomorphisms
`L ^ ⊗ m ≅ 𝒪` and `L ^ ⊗ r ≅ Q`, for arbitrary representatives. -/
theorem nonempty_sheafPow_isos {Q : X.Modules} (hL : IsLineSheaf L) (hQ : IsLineSheaf Q) {m r : ℕ}
    (hm : lineClass L hL ^ m = 1) (hr : lineClass Q hQ = lineClass L hL ^ r) :
    Nonempty (sheafPow L m ≅ 𝟙_ X.Modules) ∧ Nonempty (sheafPow L r ≅ Q) :=
  ⟨(lineClass_eq_iff (hL.pow m) isLineSheaf_unit).mp ((lineClass_pow hL m).trans hm),
    (lineClass_eq_iff (hL.pow r) hQ).mp ((lineClass_pow hL r).trans hr.symm)⟩

/-- An order condition on the class gives the first relation used above. -/
theorem lineClass_pow_eq_one_of_orderOf_eq (hL : IsLineSheaf L) {m : ℕ}
    (hm : orderOf (lineClass L hL) = m) : lineClass L hL ^ m = 1 :=
  hm ▸ pow_orderOf_eq_one _

/-! ### Local expressions of the isomorphisms -/

variable {Q : X.Modules} {U V : X.Opens} {m r : ℕ}

/-- The value of a trivialization of `L ^ ⊗ m` on the `m`-th power of a frame is a unit. -/
theorem existsUnique_powUnit (φ : sheafPow L m ≅ 𝟙_ X.Modules) {e : Γ(L, U)} (he : IsFrame e) :
    ∃! t : Γ(X, U)ˣ, φ.hom.app U (powSection e m) = structureSection t :=
  ((he.pow m).map φ).existsUnique_structureSection

/-- The unit `t` with `φ (e ⊗ ⋯ ⊗ e) = t`. -/
def powUnit (φ : sheafPow L m ≅ 𝟙_ X.Modules) {e : Γ(L, U)} (he : IsFrame e) : Γ(X, U)ˣ :=
  (existsUnique_powUnit φ he).choose

theorem app_powSection (φ : sheafPow L m ≅ 𝟙_ X.Modules) {e : Γ(L, U)} (he : IsFrame e) :
    φ.hom.app U (powSection e m) = structureSection (powUnit φ he : Γ(X, U)) :=
  (existsUnique_powUnit φ he).choose_spec.1

theorem app_modRes (φ : L ⟶ M) (h : V ≤ U) (s : Γ(L, U)) :
    φ.app V (modRes h s) = modRes h (φ.app U s) :=
  congr(($(φ.mapPresheaf.naturality (homOfLE h).op)) s)

theorem powUnit_res (φ : sheafPow L m ≅ 𝟙_ X.Modules) {e : Γ(L, U)} (he : IsFrame e)
    (h : V ≤ U) : (powUnit φ (he.res h) : Γ(X, V)) =
      X.presheaf.map (homOfLE h).op (powUnit φ he) := by
  have := app_powSection φ (he.res h)
  rw [← modRes_powSection, app_modRes, app_powSection φ he] at this
  exact this.symm

/-- If `e' = u e`, the units of a trivialization of `L ^ ⊗ m` satisfy `t' = u ^ m t`. -/
theorem powUnit_smul (φ : sheafPow L m ≅ 𝟙_ X.Modules) {e e' : Γ(L, U)} (he : IsFrame e)
    (he' : IsFrame e') {u : Γ(X, U)ˣ} (hu : e' = u • e) :
    powUnit φ he' = u ^ m * powUnit φ he := by
  subst hu
  have h := (congrArg (φ.hom.app U) (powSection_smul (u : Γ(X, U)) e m)).symm.trans
    (app_powSection φ he')
  rw [φ.hom.app_smul, app_powSection φ he, smul_structureSection] at h
  exact Units.ext (by push_cast; exact h.symm)

/-- An isomorphism `L ^ ⊗ r ≅ Q` sends powers of frames to frames of `Q`. -/
theorem IsFrame.powMap (ψ : sheafPow L r ≅ Q) {e : Γ(L, U)} (he : IsFrame e) :
    IsFrame (ψ.hom.app U (powSection e r)) := (he.pow r).map ψ

/-- If `e' = u e`, the frames of `Q` obtained from `e'` and `e` differ by `u ^ r`. -/
theorem app_powSection_smul (ψ : sheafPow L r ≅ Q) (e : Γ(L, U)) (u : Γ(X, U)ˣ) :
    ψ.hom.app U (powSection (u • e) r) = u ^ r • ψ.hom.app U (powSection e r) := by
  rw [show u • e = (u : Γ(X, U)) • e from rfl, powSection_smul, ψ.hom.app_smul,
    ← Units.val_pow_eq_pow_val]
  rfl

end Line

end LaurentCancellation
