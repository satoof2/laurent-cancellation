module

public import LaurentCancellation.LogBoundaryTwist
public import LaurentCancellation.LogTopBasis
public import LaurentCancellation.LogJacobian
public import LaurentCancellation.PuncturedFrames

/-! # The logarithmic canonical sheaf of the compact product

The sheaf of top differential forms is the sheafification of `U ↦ ⋀ᴺ Ω[Γ(X, U)⁄ℂ]`, and the dual of
the reduced boundary is the sheafification of `U ↦ Hom(I|_U, 𝒪_U)`. Their tensor product is the
logarithmic canonical sheaf. On every chart it has the frame `θ = ρ ν ⊗ B⁻¹`, where `ν` is the
product of the differentials of the chart coordinates, `B` the boundary equation and `ρ` a sign.
The Jacobian determinant gives `θ_b = (x b / x a) ^ d θ_a` with `d = ℓ - (κ + 1)`, for all pairs of
charts, so the sheaf is the pullback of `𝒪(d)` from projective space, with `x a ^ d` sent to `θ_a`.

The first sections are general: frames of a sheafification, and the isomorphism of two sheaves of
modules with frames having the same transition functions.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Frames of a sheafification -/

section Sheafify
universe u
variable {X : Scheme.{u}} {P : X.PresheafOfModules} {U V : X.Opens}

/-- The section of the sheafification given by a section of a presheaf of modules. -/
def sheafSection (s : PreSec P U) : Γ((modSheafification X).obj P, U) :=
  ofPre (preApp ((modAdj X).unit.app P) U s)

theorem modRes_sheafSection (h : V ≤ U) (s : PreSec P U) :
    modRes h (sheafSection s) = sheafSection (preRes P h s) := by
  rw [sheafSection, modRes, map_ofPre, ← preApp_preRes]
  rfl

theorem sheafSection_smul (r : Γ(X, U)) (s : PreSec P U) :
    sheafSection (r • s) = r • sheafSection s := by
  rw [sheafSection, map_smul, ofPre_smul]
  rfl

/-- Functions agreeing near every point agree. -/
theorem section_eq_of_local {r r' : Γ(X, V)}
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧
      X.presheaf.map (homOfLE hW).op r = X.presheaf.map (homOfLE hW).op r') : r = r' := by
  choose W hW hx hr using h
  exact TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : V => W x.1 x.2) V
    (fun x => homOfLE (hW x.1 x.2))
    (fun x hx' => Opens.mem_iSup.mpr ⟨⟨x, hx'⟩, hx x hx'⟩) r r' fun x => hr x.1 x.2

/-- Sections of a sheaf of modules agreeing near every point agree. -/
theorem modSection_eq_of_local {L : X.Modules} {s s' : Γ(L, V)}
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ modRes hW s = modRes hW s') :
    s = s' := by
  choose W hW hx hr using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨_, L.isSheaf⟩ (fun x : V => W x.1 x.2) V
    (fun x => homOfLE (hW x.1 x.2))
    (fun x hx' => Opens.mem_iSup.mpr ⟨⟨x, hx'⟩, hx x hx'⟩) s s' fun x => hr x.1 x.2

/-- A section which is locally a generator and has no annihilator is a frame. -/
theorem isFrame_of_local {L : X.Modules} (e : Γ(L, U))
    (hi : ∀ (V : X.Opens) (h : V ≤ U) (r : Γ(X, V)), r • modRes h e = 0 → r = 0)
    (hs : ∀ (V : X.Opens) (_ : V ≤ U) (t : Γ(L, V)), ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V)
      (hU : W ≤ U), x ∈ W ∧ ∃ r : Γ(X, W), r • modRes hU e = modRes hW t) : IsFrame e := by
  have inj : ∀ (V : X.Opens) (h : V ≤ U), Function.Injective fun r : Γ(X, V) => r • modRes h e :=
    fun V h r r' hr => sub_eq_zero.mp (hi V h _ ((sub_smul _ _ _).trans (sub_eq_zero.mpr hr)))
  intro V h
  refine ⟨inj V h, fun t => ?_⟩
  choose W hW hU hx r hr using hs V h t
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun x : V => W x.1 x.2) V
    (fun x => homOfLE (hW x.1 x.2)) (fun x hx' => Opens.mem_iSup.mpr ⟨⟨x, hx'⟩, hx x hx'⟩)
    (fun x => r x.1 x.2) (fun x y => inj _ (inf_le_left.trans (hU x.1 x.2)) (by
      have h₁ := congrArg (modRes (L := L) (inf_le_left : W x.1 x.2 ⊓ W y.1 y.2 ≤ _))
        (hr x.1 x.2)
      have h₂ := congrArg (modRes (L := L) (inf_le_right : W x.1 x.2 ⊓ W y.1 y.2 ≤ _))
        (hr y.1 y.2)
      rw [modRes_smul, modRes_modRes, modRes_modRes] at h₁ h₂
      exact h₁.trans h₂.symm))
  refine ⟨g, modSection_eq_of_local fun x hx' => ⟨W x hx', hW x hx', hx x hx', ?_⟩⟩
  refine (modRes_smul (hW x hx') g _).trans ?_
  rw [modRes_modRes]
  exact (congrArg (fun k : Γ(X, W x hx') => k • modRes (hU x hx') e) (hg ⟨x, hx'⟩)).trans
    (hr x hx')

/-- A presheaf section which is a basis on arbitrarily small open sets becomes a frame of the
sheafification. -/
theorem isFrame_sheafSection (e : PreSec P U)
    (h : ∀ V ≤ U, ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      Function.Bijective fun r : Γ(X, W) => r • preRes P hW e) : IsFrame (sheafSection e) := by
  have hu := modW_iff.mp (modW_unit P)
  refine isFrame_of_local _ (fun V hV r hr => ?_) fun V hV t x hx => ?_
  · refine section_eq_of_local fun x hx => ?_
    rw [modRes_sheafSection, ← sheafSection_smul] at hr
    obtain ⟨V', hV', hx', h0⟩ := hu.1 V _ hr x hx
    replace h0 : preRes P hV' (r • preRes P hV e) = 0 := h0
    obtain ⟨W, hW, hWV, hxW, hb⟩ := h V' (hV'.trans hV) x hx'
    refine ⟨W, hWV.trans hV', hxW, ?_⟩
    rw [map_zero]
    apply hb.1
    have h1 := congrArg (preRes P hWV) h0
    rw [preRes_preRes, map_zero, preRes_smul, preRes_preRes] at h1
    exact h1.trans (zero_smul _ _).symm
  · obtain ⟨V', hV', hx', s, hs⟩ := hu.2 V (toPre t) x hx
    obtain ⟨W, hW, hWV, hxW, hb⟩ := h V' (hV'.trans hV) x hx'
    obtain ⟨r, hr⟩ := hb.2 (preRes P hWV s)
    refine ⟨W, hWV.trans hV', hW, hxW, r, ?_⟩
    rw [modRes_sheafSection, ← sheafSection_smul]
    refine (congrArg sheafSection hr).trans ?_
    rw [← modRes_sheafSection, ← modRes_modRes hV' hWV]
    exact congrArg (modRes hWV) hs

end Sheafify

/-! ### Sheaves with the same transition functions -/

section Glue
universe u v
variable {X : Scheme.{u}} {L M : X.Modules} {I : Type v} {U : I → X.Opens}

/-- Two families of frames with the same transition functions near every point. -/
def SameTransitions (e : ∀ i, Γ(L, U i)) (f : ∀ i, Γ(M, U i)) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ∃ (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j), x ∈ W ∧
    ∃ r : Γ(X, W), modRes hj (e j) = r • modRes hi (e i) ∧ modRes hj (f j) = r • modRes hi (f i)

variable {e : ∀ i, Γ(L, U i)} {f : ∀ i, Γ(M, U i)}

theorem SameTransitions.symm (h : SameTransitions e f) : SameTransitions f e := by
  intro i j x hi hj
  obtain ⟨W, h₁, h₂, hx, r, h₃, h₄⟩ := h i j x hi hj
  exact ⟨W, h₁, h₂, hx, r, h₄, h₃⟩

/-- Sections with the same coefficients in all frames. -/
def SameCoefficients (e : ∀ i, Γ(L, U i)) (f : ∀ i, Γ(M, U i)) {V : X.Opens}
    (s : Γ(L, V)) (t : Γ(M, V)) : Prop :=
  ∀ (i : I) (W : X.Opens) (hV : W ≤ V) (hi : W ≤ U i) (r : Γ(X, W)),
    modRes hV s = r • modRes hi (e i) → modRes hV t = r • modRes hi (f i)

theorem SameTransitions.coefficients (h : SameTransitions e f) (he : ∀ i, IsFrame (e i))
    {i j : I} {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) {p q : Γ(X, W)}
    (hpq : p • modRes hi (e i) = q • modRes hj (e j)) :
    p • modRes hi (f i) = q • modRes hj (f j) := by
  refine modSection_eq_of_local fun x hx => ?_
  obtain ⟨W', hi', hj', hx', r, h₁, h₂⟩ := h i j x (hi hx) (hj hx)
  refine ⟨W ⊓ W', inf_le_left, ⟨hx, hx'⟩, ?_⟩
  have g₁ := congrArg (modRes (inf_le_right : W ⊓ W' ≤ W')) h₁
  have g₂ := congrArg (modRes (inf_le_right : W ⊓ W' ≤ W')) h₂
  have g₃ := congrArg (modRes (inf_le_left : W ⊓ W' ≤ W)) hpq
  rw [modRes_smul, modRes_modRes, modRes_modRes] at g₁ g₂
  rw [modRes_smul, modRes_smul, modRes_modRes, modRes_modRes, g₁, ← mul_smul] at g₃
  rw [modRes_smul, modRes_smul, modRes_modRes, modRes_modRes, g₂, ← mul_smul]
  exact congrArg (· • modRes _ (f i)) ((he i _).1 g₃)

theorem SameCoefficients.unique (hU : ∀ x, ∃ i, x ∈ U i) (he : ∀ i, IsFrame (e i))
    {V : X.Opens} {s : Γ(L, V)} {t t' : Γ(M, V)} (h : SameCoefficients e f s t)
    (h' : SameCoefficients e f s t') : t = t' := by
  refine modSection_eq_of_local fun x hx => ?_
  obtain ⟨i, hi⟩ := hU x
  obtain ⟨r, hr⟩ := (he i (inf_le_right : V ⊓ U i ≤ U i)).2 (modRes inf_le_left s)
  exact ⟨V ⊓ U i, inf_le_left, ⟨hx, hi⟩,
    (h i _ _ _ r hr.symm).trans (h' i _ _ _ r hr.symm).symm⟩

theorem SameTransitions.exists_section (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) {V : X.Opens} (s : Γ(L, V)) :
    ∃ t : Γ(M, V), SameCoefficients e f s t := by
  choose i hi using hU
  have hr (x : V) := (he (i x.1) (inf_le_right : V ⊓ U (i x.1) ≤ _)).2 (modRes inf_le_left s)
  choose r hr using hr
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩
    (fun x : V => V ⊓ U (i x.1)) V (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hi x⟩)
    (fun x => (r x • modRes inf_le_right (f (i x.1)) : Γ(M, V ⊓ U (i x.1)))) (fun x y => by
      have h₁ := congrArg (modRes (inf_le_left : (V ⊓ U (i x.1)) ⊓ (V ⊓ U (i y.1)) ≤ _)) (hr x)
      have h₂ := congrArg (modRes (inf_le_right : (V ⊓ U (i x.1)) ⊓ (V ⊓ U (i y.1)) ≤ _)) (hr y)
      rw [modRes_smul, modRes_modRes, modRes_modRes] at h₁ h₂
      have h₃ := h.coefficients he _ _ (h₁.trans h₂.symm)
      refine (modRes_smul _ _ _).trans (Eq.trans ?_ (modRes_smul _ _ _).symm)
      rw [modRes_modRes, modRes_modRes]
      exact h₃)
  refine ⟨t, fun j W hV hj q hq => modSection_eq_of_local fun x hx => ?_⟩
  let x' : V := ⟨x, hV hx⟩
  have hW : W ⊓ U (i x) ≤ V ⊓ U (i x) := inf_le_inf_right _ hV
  refine ⟨W ⊓ U (i x), inf_le_left, ⟨hx, hi x⟩, ?_⟩
  have h₁ := congrArg (modRes hW) (hr x')
  have h₂ := congrArg (modRes (inf_le_left : W ⊓ U (i x) ≤ W)) hq
  have h₃ := congrArg (modRes hW) (show modRes inf_le_left t = _ from ht x')
  rw [modRes_smul, modRes_modRes, modRes_modRes] at h₁ h₂ h₃
  rw [modRes_modRes, modRes_smul, modRes_modRes, h₃]
  exact h.coefficients he _ _ (h₁.trans h₂)

theorem SameCoefficients.add (he : ∀ i, IsFrame (e i)) {V : X.Opens} {s s' : Γ(L, V)}
    {t t' : Γ(M, V)} (h : SameCoefficients e f s t) (h' : SameCoefficients e f s' t') :
    SameCoefficients e f (s + s') (t + t') := by
  intro i W hV hi r hr
  obtain ⟨p, hp⟩ := (he i hi).2 (modRes hV s)
  obtain ⟨q, hq⟩ := (he i hi).2 (modRes hV s')
  replace hr : modRes hV s + modRes hV s' = r • modRes hi (e i) :=
    (map_add (L.presheaf.map (homOfLE hV).op).hom s s').symm.trans hr
  rw [← hp, ← hq] at hr
  have hpq : p + q = r := (he i hi).1 ((add_smul _ _ _).trans hr)
  refine (map_add (M.presheaf.map (homOfLE hV).op).hom t t').trans ?_
  rw [← hpq, add_smul]
  exact congrArg₂ (· + ·) (h i W hV hi p hp.symm) (h' i W hV hi q hq.symm)

theorem SameCoefficients.smul (he : ∀ i, IsFrame (e i)) {V : X.Opens} {s : Γ(L, V)}
    {t : Γ(M, V)} (h : SameCoefficients e f s t) (a : Γ(X, V)) :
    SameCoefficients e f (a • s) (a • t) := by
  intro i W hV hi r hr
  obtain ⟨p, hp⟩ := (he i hi).2 (modRes hV s)
  rw [modRes_smul, ← hp, ← mul_smul] at hr
  have hpq := (he i hi).1 hr
  rw [modRes_smul, h i W hV hi p hp.symm, ← mul_smul]
  exact congrArg (· • modRes hi (f i)) hpq

theorem SameCoefficients.res {V V' : X.Opens} {s : Γ(L, V)} {t : Γ(M, V)}
    (h : SameCoefficients e f s t) (hV : V' ≤ V) :
    SameCoefficients e f (modRes hV s) (modRes hV t) := by
  intro i W hW hi r hr
  rw [modRes_modRes] at hr ⊢
  exact h i W _ hi r hr

theorem SameTransitions.frame (h : SameTransitions e f) (he : ∀ i, IsFrame (e i)) (i : I) :
    SameCoefficients e f (e i) (f i) := by
  intro j W hV hj r hr
  have := h.coefficients he hV hj (p := 1) (q := r) (by rw [one_smul, hr])
  rwa [one_smul] at this

/-- The morphism sending every frame to the frame with the same index. -/
def SameTransitions.hom (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) : L ⟶ M :=
  have uniq {V : X.Opens} {s : Γ(L, V)} {t : Γ(M, V)} (ht : SameCoefficients e f s t) :
      (h.exists_section hU he s).choose = t :=
    (h.exists_section hU he s).choose_spec.unique hU he ht
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun s : Γ(L, V.unop) =>
        (h.exists_section hU he s).choose) fun s s' =>
        uniq ((h.exists_section hU he s).choose_spec.add he
          (h.exists_section hU he s').choose_spec))
      naturality V V' k := by
        ext s
        exact uniq ((h.exists_section hU he s).choose_spec.res k.unop.le) }
    fun V a s => uniq ((h.exists_section hU he s).choose_spec.smul he a)⟩

theorem SameTransitions.hom_app (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) {V : X.Opens} (s : Γ(L, V)) :
    SameCoefficients e f s ((h.hom hU he).app V s) :=
  (h.exists_section hU he s).choose_spec

theorem SameTransitions.hom_hom (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) (hf : ∀ i, IsFrame (f i)) :
    h.hom hU he ≫ h.symm.hom hU hf = 𝟙 L := by
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  change (h.symm.hom hU hf).app V ((h.hom hU he).app V s) = s
  refine modSection_eq_of_local fun x hx => ?_
  obtain ⟨i, hi⟩ := hU x
  obtain ⟨r, hr⟩ := (he i (inf_le_right : V ⊓ U i ≤ U i)).2 (modRes inf_le_left s)
  exact ⟨V ⊓ U i, inf_le_left, ⟨hx, hi⟩, (h.symm.hom_app hU hf _ i _ _ _ r
    (h.hom_app hU he s i _ _ _ r hr.symm)).trans hr⟩

/-- Sheaves with frames having the same transition functions are isomorphic, by an isomorphism
matching the frames. -/
def SameTransitions.iso (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) (hf : ∀ i, IsFrame (f i)) : L ≅ M where
  hom := h.hom hU he
  inv := h.symm.hom hU hf
  hom_inv_id := h.hom_hom hU he hf
  inv_hom_id := h.symm.hom_hom hU hf he

theorem SameTransitions.iso_frame (h : SameTransitions e f) (hU : ∀ x, ∃ i, x ∈ U i)
    (he : ∀ i, IsFrame (e i)) (hf : ∀ i, IsFrame (f i)) (i : I) :
    (h.iso hU he hf).hom.app (U i) (e i) = f i :=
  (h.hom_app hU he (e i)).unique hU he (h.frame he i)

end Glue

/-! ### The sheaf of top differential forms -/

section Differentials
open KaehlerDifferential
variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]

/-- Complex constants as functions on an open subset of a scheme over `Spec ℂ`. -/
def complexSections (U : X.Opens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (X ↘ Spec (.of ℂ)).appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- The sections of the structure sheaf of a scheme over `Spec ℂ` are `ℂ`-algebras. -/
abbrev sectionsAlgebra (U : X.Opens) : Algebra ℂ Γ(X, U) := (complexSections X U).toAlgebra

attribute [local instance] sectionsAlgebra

variable {X} {U V W : X.Opens}

theorem complexSections_res (h : V ≤ U) (r : ℂ) :
    X.presheaf.map (homOfLE h).op (algebraMap ℂ Γ(X, U) r) = algebraMap ℂ Γ(X, V) r := by
  change (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.presheaf.map (homOfLE h).op)
    ((X ↘ Spec (.of ℂ)).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r)) = _
  rw [← Functor.map_comp]
  rfl

/-- Functions on a smaller open set as an algebra over functions on a larger one. -/
abbrev resAlgebra (h : V ≤ U) : Algebra Γ(X, U) Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

theorem resAlgebra_tower (h : V ≤ U) :
    let := resAlgebra h
    IsScalarTower ℂ Γ(X, U) Γ(X, V) :=
  let := resAlgebra h
  .of_algebraMap_eq fun r => (complexSections_res h r).symm

/-- Restriction of top differential forms, sending `f dg₁ ∧ ⋯ ∧ dg_N` to the same expression. -/
def topFormRes (N : ℕ) (h : V ≤ U) :
    (⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) →+ ⋀[Γ(X, V)]^N Ω[Γ(X, V)⁄ℂ] :=
  let := resAlgebra h
  have := resAlgebra_tower h
  (topRestrict ℂ Γ(X, U) Γ(X, V) N).toAddMonoidHom

theorem topFormRes_smul {N : ℕ} (h : V ≤ U) (r : Γ(X, U)) (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) :
    topFormRes N h (r • ω) = X.presheaf.map (homOfLE h).op r • topFormRes N h ω := by
  let := resAlgebra h
  have := resAlgebra_tower h
  exact (map_smul (topRestrict ℂ Γ(X, U) Γ(X, V) N) r ω).trans (algebraMap_smul _ _ _).symm

theorem topFormRes_D {N : ℕ} (h : V ≤ U) (g : Fin N → Γ(X, U)) :
    topFormRes N h (exteriorPower.ιMulti _ N fun i => D ℂ Γ(X, U) (g i)) =
      exteriorPower.ιMulti _ N fun i => D ℂ Γ(X, V) (X.presheaf.map (homOfLE h).op (g i)) := by
  let := resAlgebra h
  have := resAlgebra_tower h
  exact topRestrict_ιMulti_D ℂ Γ(X, U) Γ(X, V) N g

theorem topFormRes_self {N : ℕ} (h : U ≤ U) (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) :
    topFormRes N h ω = ω := by
  have he : resAlgebra h = Algebra.id Γ(X, U) := by
    apply Algebra.algebra_ext
    intro r
    exact congrArg (fun k => k.hom r) (X.presheaf.map_id (op U))
  have H : ∀ (i : Algebra Γ(X, U) Γ(X, U)) (_ : i = Algebra.id _)
      (t : @IsScalarTower ℂ Γ(X, U) Γ(X, U) _ i.toSMul _),
      @topRestrict ℂ Γ(X, U) Γ(X, U) _ _ _ _ _ i t N ω = ω := by
    rintro _ rfl t
    exact topRestrict_self ℂ Γ(X, U) N ω
  exact H _ he (resAlgebra_tower h)

theorem topFormRes_trans {N : ℕ} (h : V ≤ U) (h' : W ≤ V) (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) :
    topFormRes N h' (topFormRes N h ω) = topFormRes N (h'.trans h) ω := by
  let := resAlgebra h
  let := resAlgebra h'
  let := resAlgebra (h'.trans h)
  have := resAlgebra_tower h
  have := resAlgebra_tower h'
  have := resAlgebra_tower (h'.trans h)
  have : IsScalarTower Γ(X, U) Γ(X, V) Γ(X, W) := .of_algebraMap_eq fun r =>
    congrArg (fun k => k.hom r) (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op)
  exact topRestrict_trans ℂ Γ(X, U) Γ(X, V) N Γ(X, W) ω

variable (X) in
/-- The presheaf `U ↦ ⋀ᴺ Ω[Γ(X, U)⁄ℂ]`, with the restriction of differentials. -/
def topFormPresheaf (N : ℕ) : X.PresheafOfModules :=
  let M : X.Opensᵒᵖ ⥤ Ab :=
    { obj U := AddCommGrpCat.of (⋀[Γ(X, U.unop)]^N Ω[Γ(X, U.unop)⁄ℂ])
      map f := AddCommGrpCat.ofHom (topFormRes N f.unop.le)
      map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ω => topFormRes_self _ ω)
      map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ω =>
        (topFormRes_trans f.unop.le g.unop.le ω).symm) }
  let : ∀ U : X.Opensᵒᵖ, Module (X.ringCatSheaf.obj.obj U) (M.obj U) := fun U =>
    inferInstanceAs (Module Γ(X, U.unop) (⋀[Γ(X, U.unop)]^N Ω[Γ(X, U.unop)⁄ℂ]))
  PresheafOfModules.ofPresheaf M fun _ _ f r ω => topFormRes_smul f.unop.le r ω

/-- A top differential form as a section of the presheaf. -/
def topFormSection {N : ℕ} (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) : PreSec (topFormPresheaf X N) U := ω

theorem preRes_topFormSection {N : ℕ} (h : V ≤ U) (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) :
    preRes _ h (topFormSection ω) = topFormSection (topFormRes N h ω) := rfl

theorem smul_topFormSection {N : ℕ} (r : Γ(X, U)) (ω : ⋀[Γ(X, U)]^N Ω[Γ(X, U)⁄ℂ]) :
    r • topFormSection ω = topFormSection (r • ω) := rfl

variable (X) in
/-- The top exterior power of the sheaf of differentials over `ℂ`. -/
abbrev topFormSheaf (N : ℕ) : X.Modules := (modSheafification X).obj (topFormPresheaf X N)

end Differentials

/-! ### The dual of an ideal sheaf -/

section IdealDual
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem res_mem_ideal {U W : X.affineOpens} (h : U.1 ≤ W.1) (x : I.ideal W) :
    X.presheaf.map (homOfLE h).op x.val ∈ I.ideal U := by
  rw [← I.map_ideal (show U ≤ W from h)]
  exact Ideal.mem_map_of_mem _ x.property

/-- Restriction of sections of an ideal sheaf between affine open sets. -/
def idealRes {U W : X.affineOpens} (h : U.1 ≤ W.1) (x : I.ideal W) : I.ideal U :=
  ⟨_, res_mem_ideal I h x⟩

/-- The homomorphisms from the restriction of `I` to `U` to the structure sheaf: compatible
families of functionals on the ideals of all affine open subsets of `U`. -/
def idealDual (U : X.Opens) :
    AddSubgroup (∀ W : {W : X.affineOpens // W.1 ≤ U}, I.ideal W.1 → Γ(X, W.1.1)) where
  carrier := {φ | (∀ W (r : Γ(X, W.1.1)) (x y : I.ideal W.1), φ W (r • x + y) = r * φ W x + φ W y) ∧
    ∀ (W W' : {W : X.affineOpens // W.1 ≤ U}) (h : W'.1.1 ≤ W.1.1) (x : I.ideal W.1),
      φ W' (idealRes I h x) = X.presheaf.map (homOfLE h).op (φ W x)}
  zero_mem' := by
    refine ⟨fun W r x y => ?_, fun W W' h x => ?_⟩
    · simp
    · simp
  add_mem' {φ ψ} hφ hψ := by
    refine ⟨fun W r x y => ?_, fun W W' h x => ?_⟩
    · simp only [Pi.add_apply, hφ.1, hψ.1]
      ring
    · simp only [Pi.add_apply, hφ.2 W W' h, hψ.2 W W' h, map_add]
  neg_mem' {φ} hφ := by
    refine ⟨fun W r x y => ?_, fun W W' h x => ?_⟩
    · simp only [Pi.neg_apply, hφ.1]
      ring
    · simp only [Pi.neg_apply, hφ.2 W W' h, map_neg]

variable {I} {U V : X.Opens}

@[ext]
theorem idealDual_ext {φ ψ : idealDual I U} (h : ∀ W x, φ.1 W x = ψ.1 W x) : φ = ψ :=
  Subtype.ext (funext fun W => funext (h W))

private theorem res_res {A B D : X.Opens} (h : B ≤ A) (h' : D ≤ B) (r : Γ(X, A)) :
    X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE (h'.trans h)).op r :=
  (congrArg (fun k => k.hom r) (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op)).symm

instance : SMul Γ(X, U) (idealDual I U) where
  smul r φ := ⟨fun W x => X.presheaf.map (homOfLE W.2).op r * φ.1 W x, by
    refine ⟨fun W s x y => ?_, fun W W' h x => ?_⟩
    · dsimp only
      rw [φ.2.1]
      ring
    · dsimp only
      rw [φ.2.2 W W' h, map_mul, res_res]⟩

theorem idealDual_smul_apply (r : Γ(X, U)) (φ : idealDual I U) (W) (x : I.ideal W.1) :
    (r • φ).1 W x = X.presheaf.map (homOfLE W.2).op r * φ.1 W x := rfl

instance : Module Γ(X, U) (idealDual I U) where
  one_smul φ := by ext W x; simp [idealDual_smul_apply]
  mul_smul r s φ := by ext W x; simp [idealDual_smul_apply, mul_assoc]
  smul_zero r := by
    ext W x
    exact mul_zero _
  smul_add r φ ψ := by
    ext W x
    exact mul_add _ _ _
  add_smul r s φ := by
    ext W x
    change _ = X.presheaf.map (homOfLE W.2).op r * φ.1 W x +
      X.presheaf.map (homOfLE W.2).op s * φ.1 W x
    rw [idealDual_smul_apply, map_add, add_mul]
  zero_smul φ := by
    ext W x
    rw [idealDual_smul_apply, map_zero, zero_mul]
    rfl

/-- Restriction of homomorphisms to a smaller open set. -/
def idealDualRes (h : V ≤ U) : idealDual I U →+ idealDual I V where
  toFun φ := ⟨fun W => φ.1 ⟨W.1, W.2.trans h⟩, fun W => φ.2.1 ⟨W.1, W.2.trans h⟩,
    fun W W' => φ.2.2 ⟨W.1, W.2.trans h⟩ ⟨W'.1, W'.2.trans h⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (I) in
/-- The presheaf `U ↦ Hom(I|_U, 𝒪_U)`. -/
def idealDualPresheaf : X.PresheafOfModules :=
  let M : X.Opensᵒᵖ ⥤ Ab :=
    { obj U := AddCommGrpCat.of (idealDual I U.unop)
      map f := AddCommGrpCat.ofHom (idealDualRes f.unop.le)
      map_id U := rfl
      map_comp f g := rfl }
  let (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) (M.obj U) :=
    inferInstanceAs (Module Γ(X, U.unop) (idealDual I U.unop))
  PresheafOfModules.ofPresheaf M fun U V f r φ => by
    apply idealDual_ext
    intro W x
    exact congrArg (· * φ.1 ⟨W.1, W.2.trans f.unop.le⟩ x) (res_res f.unop.le W.2 r).symm

/-- A homomorphism as a section of the presheaf. -/
def idealDualSection (φ : idealDual I U) : PreSec (idealDualPresheaf I) U := φ

theorem preRes_idealDualSection (h : V ≤ U) (φ : idealDual I U) :
    preRes _ h (idealDualSection φ) = idealDualSection (idealDualRes h φ) := rfl

theorem smul_idealDualSection (r : Γ(X, U)) (φ : idealDual I U) :
    r • idealDualSection φ = idealDualSection (r • φ) := rfl

variable (I) in
/-- The sheaf dual to an ideal sheaf. -/
abbrev idealDualSheaf : X.Modules := (modSheafification X).obj (idealDualPresheaf I)

/-- On an affine open set a homomorphism gives an element of the dual module of the ideal. -/
def idealDualEval (W : X.affineOpens) :
    idealDual I W.1 →ₗ[Γ(X, W.1)] Module.Dual Γ(X, W.1) (I.ideal W) where
  toFun φ :=
    { toFun := φ.1 ⟨W, le_rfl⟩
      map_add' x y := by simpa using φ.2.1 ⟨W, le_rfl⟩ 1 x y
      map_smul' r x := by
        have h0 := φ.2.1 ⟨W, le_rfl⟩ 1 0 0
        have h := φ.2.1 ⟨W, le_rfl⟩ r x 0
        simp only [smul_zero, add_zero, one_mul, left_eq_add] at h0
        simpa only [add_zero, h0, RingHom.id_apply, smul_eq_mul] using h }
  map_add' _ _ := rfl
  map_smul' r φ := by
    ext x
    change X.presheaf.map (homOfLE le_rfl).op r * _ = r * _
    rw [show X.presheaf.map (homOfLE (le_rfl : W.1 ≤ W.1)).op r = r from
      congrArg (fun k => k.hom r) (X.presheaf.map_id (op W.1))]
    rfl

/-- `t` is an equation of `I` on `U`: on every affine open subset it generates the ideal and is
not a zero divisor. -/
def IsEquation (I : X.IdealSheafData) (t : Γ(X, U)) : Prop :=
  ∀ W : X.affineOpens, ∀ h : W.1 ≤ U, I.ideal W = Ideal.span {X.presheaf.map (homOfLE h).op t} ∧
    X.presheaf.map (homOfLE h).op t ∈ nonZeroDivisors Γ(X, W.1)

variable {t : Γ(X, U)}

theorem IsEquation.res (ht : IsEquation I t) (h : V ≤ U) :
    IsEquation I (X.presheaf.map (homOfLE h).op t) := by
  intro W hW
  rw [res_res]
  exact ht W _

/-- The equation as an element of the ideal. -/
def IsEquation.gen (ht : IsEquation I t) (W : {W : X.affineOpens // W.1 ≤ U}) : I.ideal W.1 :=
  ⟨X.presheaf.map (homOfLE W.2).op t, by
    rw [(ht W.1 W.2).1]
    exact Ideal.mem_span_singleton_self _⟩

theorem IsEquation.exists_coeff (ht : IsEquation I t) (W : {W : X.affineOpens // W.1 ≤ U})
    (x : I.ideal W.1) : ∃ r : Γ(X, W.1.1), r • ht.gen W = x := by
  have hx : x.1 ∈ Ideal.span {X.presheaf.map (homOfLE W.2).op t} := by
    rw [← (ht W.1 W.2).1]
    exact x.2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
  exact ⟨r, Subtype.ext hr⟩

theorem IsEquation.coeff_unique (ht : IsEquation I t) (W : {W : X.affineOpens // W.1 ≤ U})
    {r s : Γ(X, W.1.1)} (h : r • ht.gen W = s • ht.gen W) : r = s :=
  (mul_cancel_right_mem_nonZeroDivisors (ht W.1 W.2).2).mp (congrArg Subtype.val h)

theorem IsEquation.res_gen (ht : IsEquation I t) (W W' : {W : X.affineOpens // W.1 ≤ U})
    (h : W'.1.1 ≤ W.1.1) (r : Γ(X, W.1.1)) :
    idealRes I h (r • ht.gen W) = X.presheaf.map (homOfLE h).op r • ht.gen W' := by
  apply Subtype.ext
  change X.presheaf.map (homOfLE h).op (r * X.presheaf.map (homOfLE W.2).op t) =
    X.presheaf.map (homOfLE h).op r * X.presheaf.map (homOfLE W'.2).op t
  rw [map_mul, res_res]

/-- The homomorphism `r t ↦ r`, i.e. division by the equation. -/
def IsEquation.inverse (ht : IsEquation I t) : idealDual I U :=
  ⟨fun W x => (ht.exists_coeff W x).choose, by
    refine ⟨fun W r x y => ht.coeff_unique W ?_, fun W W' h x => ht.coeff_unique W' ?_⟩
    · rw [(ht.exists_coeff W _).choose_spec, add_smul, mul_smul,
        (ht.exists_coeff W x).choose_spec, (ht.exists_coeff W y).choose_spec]
    · rw [(ht.exists_coeff W' _).choose_spec, ← ht.res_gen W W' h,
        (ht.exists_coeff W x).choose_spec]⟩

theorem IsEquation.inverse_smul_gen (ht : IsEquation I t)
    (W : {W : X.affineOpens // W.1 ≤ U}) (r : Γ(X, W.1.1)) :
    ht.inverse.1 W (r • ht.gen W) = r :=
  ht.coeff_unique W (ht.exists_coeff W _).choose_spec

theorem idealDual_smul_arg (φ : idealDual I U) (W) (r : Γ(X, W.1.1)) (x : I.ideal W.1) :
    φ.1 W (r • x) = r * φ.1 W x := by
  have h0 := φ.2.1 W 1 0 0
  have h := φ.2.1 W r x 0
  simp only [smul_zero, add_zero, one_mul, left_eq_add] at h0
  simpa only [add_zero, h0] using h

/-- A homomorphism is determined by its values on the equation. -/
theorem IsEquation.dual_ext (ht : IsEquation I t) {φ ψ : idealDual I U}
    (h : ∀ W, φ.1 W (ht.gen W) = ψ.1 W (ht.gen W)) : φ = ψ := by
  ext W x
  obtain ⟨r, rfl⟩ := ht.exists_coeff W x
  rw [idealDual_smul_arg, idealDual_smul_arg, h]

theorem IsEquation.inverse_gen (ht : IsEquation I t) (W) : ht.inverse.1 W (ht.gen W) = 1 := by
  simpa using ht.inverse_smul_gen W 1

theorem IsEquation.inverse_res (ht : IsEquation I t) (h : V ≤ U) :
    idealDualRes h ht.inverse = (ht.res h).inverse := by
  apply (ht.res h).dual_ext
  intro W
  rw [(ht.res h).inverse_gen W]
  have hg : (ht.res h).gen W = ht.gen ⟨W.1, W.2.trans h⟩ := Subtype.ext (res_res h W.2 t)
  rw [hg]
  exact ht.inverse_gen ⟨W.1, W.2.trans h⟩

/-- Changing the equation by a factor changes its inverse by the same factor. -/
theorem IsEquation.inverse_change (ht : IsEquation I t) {t' v : Γ(X, U)} (ht' : IsEquation I t')
    (h : t = v * t') : ht'.inverse = v • ht.inverse := by
  apply ht.dual_ext
  intro W
  rw [idealDual_smul_apply, ht.inverse_gen, mul_one]
  have hg : ht.gen W = X.presheaf.map (homOfLE W.2).op v • ht'.gen W := Subtype.ext (by
    change X.presheaf.map (homOfLE W.2).op t = _ * X.presheaf.map (homOfLE W.2).op t'
    rw [h, map_mul])
  rw [hg, ht'.inverse_smul_gen]

theorem IsEquation.inverse_bijective (ht : IsEquation I t) (hU : IsAffineOpen U) :
    Function.Bijective fun r : Γ(X, U) => r • ht.inverse := by
  let W : {W : X.affineOpens // W.1 ≤ U} := ⟨⟨U, hU⟩, le_rfl⟩
  have hid (r : Γ(X, U)) : X.presheaf.map (homOfLE W.2).op r = r :=
    congrArg (fun k => k.hom r) (X.presheaf.map_id (op U))
  constructor
  · intro r s h
    have := congrArg (fun φ : idealDual I U => φ.1 W (ht.gen W)) h
    simp only [idealDual_smul_apply, ht.inverse_gen, mul_one] at this
    rwa [hid, hid] at this
  · intro φ
    refine ⟨φ.1 W (ht.gen W), ht.dual_ext fun W' => ?_⟩
    rw [idealDual_smul_apply, ht.inverse_gen, mul_one, ← φ.2.2 W W' W'.2]
    exact congrArg (φ.1 W') (Subtype.ext (res_res le_rfl W'.2 t))

/-- The inverse of an equation is a frame of the dual sheaf. -/
theorem IsEquation.isFrame (ht : IsEquation I t) :
    IsFrame (sheafSection (idealDualSection ht.inverse)) := by
  apply isFrame_sheafSection
  intro V hV x hx
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  refine ⟨W, hWV.trans hV, hWV, hxW, ?_⟩
  rw [preRes_idealDualSection, ht.inverse_res]
  exact (ht.res (hWV.trans hV)).inverse_bijective hW

end IdealDual

/-! ### Chart coordinates as sections -/

section ChartSections
variable {κ ℓ : ℕ} {J : Type} [Fintype J] (c : J → ℤ)
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

/-- The structure morphism of the compact product. -/
abbrev compactOver : (compactProduct κ c).left.Over (Spec (.of ℂ)) :=
  ⟨(compactProduct κ c).hom ≫ wholeBaseToSpecComplex κ⟩

attribute [local instance] compactOver sectionsAlgebra

variable (a : Fin (κ + 1)) (ε : J → Bool) (b : Fin (κ + 1)) (δ : J → Bool)

/-- The open image of a chart. -/
abbrev chartOpen : (compactProduct κ c).left.Opens := (compactSpecChart a c ε).opensRange

variable {c a ε b δ} {W W' : (compactProduct κ c).left.Opens}

/-- The inclusion of an open subset of a chart, read in the chart. -/
def chartLift (hW : W ≤ chartOpen c a ε) : W.toScheme ⟶ Spec (.of (LogChartRing a J)) :=
  IsOpenImmersion.lift (compactSpecChart a c ε) W.ι (by rw [W.range_ι]; exact hW)

@[reassoc]
theorem chartLift_fac (hW : W ≤ chartOpen c a ε) :
    chartLift hW ≫ compactSpecChart a c ε = W.ι := IsOpenImmersion.lift_fac _ _ _

/-- Polynomials in the chart coordinates as functions on an open subset of the chart. -/
def chartSec (hW : W ≤ chartOpen c a ε) : LogChartRing a J →+* Γ((compactProduct κ c).left, W) :=
  W.topIso.hom.hom.comp (chartPoint (chartLift hW))

/-- The coordinates of two charts are related on every open subset of their overlap. -/
theorem chartSec_agree (hW : W ≤ chartOpen c a ε) (hW' : W ≤ chartOpen c b δ) :
    ChartAgree c a ε b δ (chartSec hW) (chartSec hW') :=
  ((compactSpecChart_eq_iff c ε δ _ _).mp
    ((chartLift_fac hW).trans (chartLift_fac hW').symm)).comp W.topIso.hom.hom

theorem chartSec_res (hW : W ≤ chartOpen c a ε) (h : W' ≤ W) (p : LogChartRing a J) :
    (compactProduct κ c).left.presheaf.map (homOfLE h).op (chartSec hW p) =
      chartSec (h.trans hW) p := by
  have hl : chartLift (h.trans hW) = (compactProduct κ c).left.homOfLE h ≫ chartLift hW := by
    rw [← cancel_mono (compactSpecChart a c ε), Category.assoc, chartLift_fac, chartLift_fac,
      Scheme.homOfLE_ι]
  have e : (compactProduct κ c).left.presheaf.map (homOfLE h).op ≫ W'.topIso.inv =
      W.topIso.inv ≫ ((compactProduct κ c).left.homOfLE h).appTop := by
    rw [Scheme.homOfLE_appTop]
    have k : W'.ι ''ᵁ ⊤ ≤ W.ι ''ᵁ ⊤ := (compactProduct κ c).left.ι_image_homOfLE_le_ι_image h ⊤
    change (compactProduct κ c).left.presheaf.map (homOfLE h).op ≫
        (compactProduct κ c).left.presheaf.map (homOfLE W'.ι_image_top.le).op =
      (compactProduct κ c).left.presheaf.map (homOfLE W.ι_image_top.le).op ≫
        (compactProduct κ c).left.presheaf.map (homOfLE k).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have e' : W.topIso.hom ≫ (compactProduct κ c).left.presheaf.map (homOfLE h).op =
      ((compactProduct κ c).left.homOfLE h).appTop ≫ W'.topIso.hom := by
    rw [← cancel_mono W'.topIso.inv, Category.assoc, e, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  change ((compactProduct κ c).left.presheaf.map (homOfLE h).op).hom
    (W.topIso.hom.hom (chartPoint (chartLift hW) p)) = W'.topIso.hom.hom (chartPoint _ p)
  have hp : chartPoint (chartLift (h.trans hW)) p =
      ((compactProduct κ c).left.homOfLE h).appTop (chartPoint (chartLift hW) p) := by
    rw [hl, chartPoint, Scheme.Hom.comp_appTop]
    rfl
  rw [hp]
  exact congrArg (fun k => k.hom (chartPoint (chartLift hW) p)) e'

theorem chartSec_const (hW : W ≤ chartOpen c a ε) (r : ℂ) :
    chartSec hW (C r) = algebraMap ℂ Γ((compactProduct κ c).left, W) r := by
  have hx : chartLift hW ≫ Spec.map (CommRingCat.ofHom C) =
      W.ι ≫ ((compactProduct κ c).left ↘ Spec (.of ℂ)) := by
    rw [← compactSpecChart_complex a c ε, chartLift_fac_assoc]
    rfl
  have h₁ := congrArg (fun k : W.toScheme ⟶ Spec (.of ℂ) =>
    k.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r)) hx
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h₁
  have h₂ := congrArg (fun k => k.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (C : ℂ →+* LogChartRing a J)))
  have h₃ : W.ι.appTop ≫ W.topIso.hom =
      (compactProduct κ c).left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop]
    change _ ≫ (compactProduct κ c).left.presheaf.map _ = _
    rw [← Functor.map_comp]
    rfl
  change W.topIso.hom.hom ((chartLift hW).appTop ((Scheme.ΓSpecIso _).inv (C r))) = _
  refine (congrArg (fun s => W.topIso.hom.hom ((chartLift hW).appTop s)) h₂).trans ?_
  exact (congrArg W.topIso.hom.hom h₁).trans (congrArg (fun k => k.hom
    (((compactProduct κ c).left ↘ Spec (.of ℂ)).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r))) h₃)

theorem toSpecΓ_chartSec (hW : W ≤ chartOpen c a ε) :
    W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartSec hW)) = chartLift hW := by
  have h : CommRingCat.ofHom (chartSec hW) =
      (Scheme.ΓSpecIso _).inv ≫ (chartLift hW).appTop ≫ W.topIso.hom := rfl
  rw [h, Spec.map_comp, Spec.map_comp, Scheme.Opens.toSpecΓ, Category.assoc, Category.assoc,
    ← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp,
    ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- The function field of the compact product receives the sections compatibly with the chart
embeddings. -/
theorem chartSec_field [Nonempty W] (hW : W ≤ chartOpen c a ε) (p : LogChartRing a J) :
    algebraMap Γ((compactProduct κ c).left, W) (LogField κ c) (chartSec hW p) =
      logChartEmbedding c a ε p := by
  have hg : genericPoint (compactProduct κ c).left ∈ W :=
    ((genericPoint_spec _).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
  let φ : LogChartRing a J →+* LogField κ c :=
    ((compactProduct κ c).left.presheaf.germ W _ hg).hom.comp (chartSec hW)
  have h : φ = logChartEmbedding c a ε := by
    apply logChartEmbedding_unique
    change Spec.map (CommRingCat.ofHom (chartSec hW) ≫
      (compactProduct κ c).left.presheaf.germ W _ hg) ≫ _ = _
    rw [Spec.map_comp, ← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ, Category.assoc, Category.assoc,
      reassoc_of% toSpecΓ_chartSec hW, chartLift_fac, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact RingHom.congr_fun h p

theorem chartSec_bijective (h : chartOpen c a ε ≤ chartOpen c a ε) :
    Function.Bijective (chartSec h) := by
  have : IsIso (chartLift h) := inferInstanceAs (IsIso (IsOpenImmersion.isoOfRangeEq
    (chartOpen c a ε).ι (compactSpecChart a c ε) (Scheme.Opens.range_ι _)).hom)
  have h₁ : Function.Bijective (Scheme.ΓSpecIso (.of (LogChartRing a J))).inv :=
    ConcreteCategory.bijective_of_isIso _
  have : IsIso (chartLift h).appTop := inferInstanceAs (IsIso ((chartLift h).app ⊤))
  have h₂ : Function.Bijective (chartLift h).appTop := ConcreteCategory.bijective_of_isIso _
  have h₃ : Function.Bijective (chartOpen c a ε).topIso.hom :=
    ConcreteCategory.bijective_of_isIso _
  exact h₃.comp (h₂.comp h₁)

/-- The principal open subset of a chart defined by a polynomial. -/
def chartBasic (c : J → ℤ) (a : Fin (κ + 1)) (ε : J → Bool) (p : LogChartRing a J) :
    (compactProduct κ c).left.Opens :=
  (compactProduct κ c).left.basicOpen (chartSec (le_refl (chartOpen c a ε)) p)

theorem chartBasic_le (p : LogChartRing a J) : chartBasic c a ε p ≤ chartOpen c a ε :=
  Scheme.basicOpen_le _ _

theorem chartBasic_isLocalization (p : LogChartRing a J) :
    let := (chartSec (chartBasic_le (c := c) (ε := ε) p)).toAlgebra
    IsLocalization.Away p Γ((compactProduct κ c).left, chartBasic c a ε p) := by
  let X := (compactProduct κ c).left
  let e : LogChartRing a J ≃+* Γ(X, chartOpen c a ε) :=
    RingEquiv.ofBijective _ (chartSec_bijective le_rfl)
  have hU : IsAffineOpen (chartOpen c a ε) := isAffineOpen_opensRange _
  have h₁ := hU.isLocalization_basicOpen (e p)
  have h₂ := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers (e p))
    Γ(X, X.basicOpen (e p)) e.symm
  have hM : (Submonoid.powers (e p)).map e.symm = Submonoid.powers p := by
    rw [Submonoid.map_powers]
    exact congrArg _ (e.symm_apply_apply p)
  rw [hM] at h₂
  have hA : (chartSec (chartBasic_le (c := c) (ε := ε) p)).toAlgebra =
      ((algebraMap Γ(X, chartOpen c a ε) Γ(X, X.basicOpen (e p))).comp
        e.symm.symm.toRingHom).toAlgebra :=
    Algebra.algebra_ext _ _ fun q => (chartSec_res le_rfl _ q).symm
  change @IsLocalization _ _ (Submonoid.powers p) _ _ (chartSec (chartBasic_le p)).toAlgebra
  rw [hA]
  exact h₂

theorem exists_chartBasic {x : (compactProduct κ c).left} (hW : W ≤ chartOpen c a ε) (hx : x ∈ W) :
    ∃ p, x ∈ chartBasic c a ε p ∧ chartBasic c a ε p ≤ W := by
  have hU : IsAffineOpen (chartOpen c a ε) := isAffineOpen_opensRange _
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
  obtain ⟨p, rfl⟩ := (chartSec_bijective (c := c) (a := a) (ε := ε) le_rfl).2 f
  exact ⟨p, hxf, hf⟩

/-! ### The projection to projective space -/

variable (c) in
/-- The projection of the compact product to projective space. -/
def compactToProj : (compactProduct κ c).left ⟶ projSpace κ :=
  (compactProduct κ c).hom ≫ (wholeBaseIso κ).hom

variable (c a ε) in
@[reassoc]
theorem compactSpecChart_toProj :
    compactSpecChart a c ε ≫ compactToProj c =
      ((logChartIso a J).inv ≫ (AffineSpace J (V a).toScheme ↘ (V a).toScheme)) ≫ (V a).ι := by
  change ((logChartIso a J).inv ≫ compactAtlasChart c a ε) ≫ _ = _
  rw [compactToProj, Category.assoc, compactAtlasChart_base_assoc, wholeBaseIso_hom, atlasBase,
    Scheme.homOfLE_ι, Category.assoc]

theorem chartOpen_le : chartOpen c a ε ≤ compactToProj c ⁻¹ᵁ V a := by
  rintro _ ⟨y, rfl⟩
  change (compactSpecChart a c ε ≫ compactToProj c) y ∈ V a
  rw [compactSpecChart_toProj]
  exact Subtype.property _

private theorem topIso_lift {Y P : Scheme.{0}} (f : Y ⟶ P) {W : Y.Opens} {O : P.Opens}
    (h : W ≤ f ⁻¹ᵁ O) (l : W.toScheme ⟶ O.toScheme) (hl : l ≫ O.ι = W.ι ≫ f) (s : Γ(P, O)) :
    W.topIso.hom (l.appTop (O.topIso.inv s)) = Y.presheaf.map (homOfLE h).op (f.app O s) := by
  have he : l = f.resLE O W h := by
    rw [← cancel_mono O.ι, hl, Scheme.Hom.resLE_comp_ι]
  have hc : O.topIso.inv ≫ l.appTop ≫ W.topIso.hom = f.app O ≫ Y.presheaf.map (homOfLE h).op := by
    rw [he, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rfl
  exact congrArg (fun k => k.hom s) hc

private theorem ratio_of_lift {Y : Scheme.{0}} (f : Y ⟶ projSpace κ) {W : Y.Opens}
    (h : W ≤ f ⁻¹ᵁ (V a ⊓ V b)) {p : W.toScheme ⟶ (V a).toScheme} {q : W.toScheme ⟶ (V b).toScheme}
    (hp : p ≫ (V a).ι = W.ι ≫ f) (hq : q ≫ (V b).ι = W.ι ≫ f) :
    W.topIso.hom (p.appTop (standardChartCoord a b)) =
      Y.presheaf.map (homOfLE h).op (f.app (V a ⊓ V b)
        (frameGOn (wholeHom κ) (inf_le_left : V a ⊓ V b ≤ V a) inf_le_right :
          Γ(projSpace κ, _)ˣ)) := by
  have ho : Overlap p q := by
    rw [Overlap, ← cancel_mono (frameBase (1 : MvPolynomial (Fin (κ + 1)) ℂ)).ι, Category.assoc,
      Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, hp, hq]
  have h₁ : ho.lift ≫ (projSpace κ).homOfLE inf_le_left = p :=
    (framePair_isPullback _ a b).lift_fst _ _ ho
  have hl : ho.lift ≫ (V a ⊓ V b).ι = W.ι ≫ f := by
    rw [← Scheme.homOfLE_ι (projSpace κ) (inf_le_left : V a ⊓ V b ≤ V a), ← Category.assoc, h₁, hp]
  exact (congrArg W.topIso.hom (ho.unit_eq (wholeHom κ)).symm).trans (topIso_lift f h ho.lift hl _)

/-- The base ratio of two charts is the pullback of `x b / x a`. -/
theorem chartSec_unit (hW : W ≤ chartOpen c a ε) (hW' : W ≤ chartOpen c b δ)
    (h : W ≤ compactToProj c ⁻¹ᵁ (V a ⊓ V b)) :
    ((chartSec_agree hW hW').unit : Γ((compactProduct κ c).left, W)) =
      (compactProduct κ c).left.presheaf.map (homOfLE h).op ((compactToProj c).app (V a ⊓ V b)
        (frameGOn (wholeHom κ) (inf_le_left : V a ⊓ V b ≤ V a) inf_le_right :
          Γ(projSpace κ, _)ˣ)) := by
  have hp : ((chartLift hW ≫ (logChartIso a J).inv) ≫
      (AffineSpace J (V a).toScheme ↘ (V a).toScheme)) ≫ (V a).ι = W.ι ≫ compactToProj c := by
    rw [← chartLift_fac hW, Category.assoc (chartLift hW) (compactSpecChart a c ε),
      compactSpecChart_toProj]
    simp only [Category.assoc]
  have hq : ((chartLift hW' ≫ (logChartIso b J).inv) ≫
      (AffineSpace J (V b).toScheme ↘ (V b).toScheme)) ≫ (V b).ι = W.ι ≫ compactToProj c := by
    rw [← chartLift_fac hW', Category.assoc (chartLift hW') (compactSpecChart b c δ),
      compactSpecChart_toProj]
    simp only [Category.assoc]
  rw [ChartAgree.unit_val]
  change W.topIso.hom (chartPoint (chartLift hW) (logBaseVar a J b)) = _
  rw [chartPoint_base]
  exact ratio_of_lift (compactToProj c) h hp hq

end ChartSections

/-! ### Serre twists of projective space -/

section Serre
variable {κ : ℕ}
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

private theorem proj_res {A B D : (projSpace κ).Opens} (h : B ≤ A) (h' : D ≤ B)
    (r : Γ(projSpace κ, A)) :
    (projSpace κ).presheaf.map (homOfLE h').op ((projSpace κ).presheaf.map (homOfLE h).op r) =
      (projSpace κ).presheaf.map (homOfLE (h'.trans h)).op r :=
  (congrArg (fun k => k.hom r)
    ((projSpace κ).presheaf.map_comp (homOfLE h).op (homOfLE h').op)).symm

/-- The power `(x b / x a) ^ d` on an open subset of two standard charts. -/
def ratioPow (d : ℤ) {a b : Fin (κ + 1)} {W : (projSpace κ).Opens} (ha : W ≤ V a) (hb : W ≤ V b) :
    Γ(projSpace κ, W) :=
  ((frameGOn (wholeHom κ) ha hb ^ d : Γ(projSpace κ, W)ˣ) : Γ(projSpace κ, W))

theorem ratioPow_res (d : ℤ) {a b : Fin (κ + 1)} {W W' : (projSpace κ).Opens} (h : W' ≤ W)
    (ha : W ≤ V a)
    (hb : W ≤ V b) : (projSpace κ).presheaf.map (homOfLE h).op (ratioPow d ha hb) =
      ratioPow d (h.trans ha) (h.trans hb) := by
  rw [ratioPow, ← secRes_val, map_zpow, secRes_frameGOn, ratioPow]

theorem ratioPow_mul (d : ℤ) {a b e : Fin (κ + 1)} {W : (projSpace κ).Opens} (ha : W ≤ V a)
    (hb : W ≤ V b)
    (he : W ≤ V e) : ratioPow d ha hb * ratioPow d hb he = ratioPow d ha he := by
  rw [ratioPow, ratioPow, ← Units.val_mul, ← mul_zpow, frame_cocycle_on, ratioPow]

@[simp] theorem ratioPow_self (d : ℤ) {a : Fin (κ + 1)} {W : (projSpace κ).Opens}
    (ha ha' : W ≤ V a) :
    ratioPow d ha ha' = 1 := by
  rw [ratioPow, frameGOn_self, one_zpow, Units.val_one]

/-- Sections of `𝒪(d)`: functions `s a` on the parts in the standard charts, the coefficients of
`x a ^ d`, with `s a = (x b / x a) ^ d s b`. -/
def serreSections (d : ℤ) (U : (projSpace κ).Opens) :
    AddSubgroup (∀ a : Fin (κ + 1), Γ(projSpace κ, U ⊓ V a)) where
  carrier := {s | ∀ (a b : Fin (κ + 1)) (W : (projSpace κ).Opens) (ha : W ≤ U ⊓ V a)
    (hb : W ≤ U ⊓ V b),
    (projSpace κ).presheaf.map (homOfLE ha).op (s a) =
      ratioPow d (ha.trans inf_le_right) (hb.trans inf_le_right) *
        (projSpace κ).presheaf.map (homOfLE hb).op (s b)}
  zero_mem' a b W ha hb := by simp
  add_mem' {s t} hs ht a b W ha hb := by
    simp only [Pi.add_apply, map_add, hs a b W ha hb, ht a b W ha hb, mul_add]
  neg_mem' {s} hs a b W ha hb := by
    simp only [Pi.neg_apply, map_neg, hs a b W ha hb, mul_neg]

variable {d : ℤ} {U U' : (projSpace κ).Opens}

instance : SMul Γ(projSpace κ, U) (serreSections d U) where
  smul r s := ⟨fun a =>
    (projSpace κ).presheaf.map (homOfLE (inf_le_left : U ⊓ V a ≤ U)).op r * s.1 a, by
    intro a b W ha hb
    dsimp only
    rw [map_mul, map_mul, s.2 a b W ha hb, proj_res, proj_res]
    ring⟩

theorem serreSections_smul_apply (r : Γ(projSpace κ, U)) (s : serreSections d U) (a : Fin (κ + 1)) :
    (r • s).1 a = (projSpace κ).presheaf.map (homOfLE inf_le_left).op r * s.1 a := rfl

instance : Module Γ(projSpace κ, U) (serreSections d U) where
  one_smul s := Subtype.ext <| funext fun a => by rw [serreSections_smul_apply, map_one, one_mul]
  mul_smul r r' s := Subtype.ext <| funext fun a => by
    simp only [serreSections_smul_apply, map_mul, mul_assoc]
  smul_zero r := Subtype.ext <| funext fun a => mul_zero _
  smul_add r s t := Subtype.ext <| funext fun a => mul_add _ _ _
  add_smul r r' s := Subtype.ext <| funext fun a => by
    rw [serreSections_smul_apply, map_add, add_mul]
    rfl
  zero_smul s := Subtype.ext <| funext fun a => by
    rw [serreSections_smul_apply, map_zero, zero_mul]
    rfl

/-- Restriction of sections of `𝒪(d)`. -/
def serreRes (d : ℤ) (h : U' ≤ U) : serreSections (κ := κ) d U →+ serreSections (κ := κ) d U' where
  toFun s := ⟨fun a => (projSpace κ).presheaf.map (homOfLE (inf_le_inf_right (V a) h)).op (s.1 a),
    fun a b W ha hb => by
      rw [proj_res, proj_res]
      exact s.2 a b W _ _⟩
  map_zero' := Subtype.ext <| funext fun a => map_zero _
  map_add' s t := Subtype.ext <| funext fun a => map_add _ _ _

theorem serreRes_self (h : U ≤ U) (s : serreSections (κ := κ) d U) : serreRes d h s = s :=
  Subtype.ext <| funext fun a => congrArg (fun k => k.hom (s.1 a)) ((projSpace κ).presheaf.map_id _)

theorem serreRes_trans {U'' : (projSpace κ).Opens} (h : U' ≤ U) (h' : U'' ≤ U')
    (s : serreSections (κ := κ) d U) :
    serreRes d h' (serreRes d h s) = serreRes d (h'.trans h) s :=
  Subtype.ext <| funext fun a => proj_res _ _ (s.1 a)

theorem serreRes_smul (h : U' ≤ U) (r : Γ(projSpace κ, U)) (s : serreSections (κ := κ) d U) :
    serreRes d h (r • s) = (projSpace κ).presheaf.map (homOfLE h).op r • serreRes d h s :=
  Subtype.ext <| funext fun a => by
    refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
    exact (proj_res _ _ r).trans (proj_res _ _ r).symm

variable (κ) in
/-- The presheaf of sections of `𝒪(d)`. -/
def serrePresheaf (d : ℤ) : (projSpace κ).PresheafOfModules :=
  let M : (projSpace κ).Opensᵒᵖ ⥤ Ab :=
    { obj U := AddCommGrpCat.of (serreSections (κ := κ) d U.unop)
      map f := AddCommGrpCat.ofHom (serreRes d f.unop.le)
      map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => serreRes_self le_rfl s)
      map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        (serreRes_trans f.unop.le g.unop.le s).symm) }
  let (U : (projSpace κ).Opensᵒᵖ) : Module ((projSpace κ).ringCatSheaf.obj.obj U) (M.obj U) :=
    inferInstanceAs (Module Γ(projSpace κ, U.unop) (serreSections (κ := κ) d U.unop))
  PresheafOfModules.ofPresheaf M fun _ _ f r s => serreRes_smul f.unop.le r s

/-- A section of `𝒪(d)` as a section of the presheaf. -/
def serreSection (s : serreSections (κ := κ) d U) : PreSec (serrePresheaf κ d) U := s

theorem preRes_serreSection (h : U' ≤ U) (s : serreSections (κ := κ) d U) :
    preRes _ h (serreSection s) = serreSection (serreRes d h s) := rfl

theorem smul_serreSection (r : Γ(projSpace κ, U)) (s : serreSections (κ := κ) d U) :
    r • serreSection s = serreSection (r • s) := rfl

variable (κ) in
/-- The Serre twist `𝒪(d)` on projective space. -/
abbrev serreTwist (d : ℤ) : (projSpace κ).Modules :=
  (modSheafification (projSpace κ)).obj (serrePresheaf κ d)

/-- The section `x b ^ d` over an open subset of the chart `x b ≠ 0`. -/
def serrePower (d : ℤ) {b : Fin (κ + 1)} (hU : U ≤ V b) : serreSections d U :=
  ⟨fun a => ratioPow d (inf_le_right : U ⊓ V a ≤ V a) (inf_le_left.trans hU), fun a e W ha he => by
    rw [ratioPow_res, ratioPow_res, ratioPow_mul]⟩

theorem serrePower_res (h : U' ≤ U) {b : Fin (κ + 1)} (hU : U ≤ V b) :
    serreRes d h (serrePower d hU) = serrePower d (h.trans hU) :=
  Subtype.ext <| funext fun _ => ratioPow_res _ _ _ _

/-- `x b ^ d = (x b / x a) ^ d x a ^ d`. -/
theorem serrePower_change {a b : Fin (κ + 1)} (ha : U ≤ V a) (hb : U ≤ V b) :
    serrePower d hb = ratioPow d ha hb • serrePower d ha :=
  Subtype.ext <| funext fun e => by
    rw [serreSections_smul_apply, ratioPow_res, mul_comm]
    exact (ratioPow_mul d _ _ _).symm

theorem serrePower_bijective {b : Fin (κ + 1)} (hU : U ≤ V b) :
    Function.Bijective fun r : Γ(projSpace κ, U) => r • serrePower d hU := by
  have hid (r : Γ(projSpace κ, U)) : (projSpace κ).presheaf.map (homOfLE (le_inf le_rfl hU)).op
      ((projSpace κ).presheaf.map (homOfLE inf_le_left).op r) = r :=
    (proj_res _ _ r).trans (congrArg (fun k => k.hom r) ((projSpace κ).presheaf.map_id (op U)))
  constructor
  · intro r r' h
    have := congrArg (fun s : serreSections d U =>
      (projSpace κ).presheaf.map (homOfLE (le_inf le_rfl hU)).op (s.1 b)) h
    simp only [serreSections_smul_apply, serrePower, ratioPow_self, mul_one] at this
    rwa [hid, hid] at this
  · intro s
    refine ⟨(projSpace κ).presheaf.map (homOfLE (le_inf le_rfl hU)).op (s.1 b), Subtype.ext <|
      funext fun a => ?_⟩
    have h := s.2 a b (U ⊓ V a) le_rfl (le_inf inf_le_left (inf_le_left.trans hU))
    rw [show (projSpace κ).presheaf.map (homOfLE (le_refl (U ⊓ V a))).op (s.1 a) = s.1 a from
      congrArg (fun k => k.hom (s.1 a)) ((projSpace κ).presheaf.map_id _)] at h
    rw [serreSections_smul_apply, proj_res, h, mul_comm]
    rfl

/-- The standard frame `x b ^ d` of `𝒪(d)` on the chart `x b ≠ 0`. -/
def serreFrame (d : ℤ) (b : Fin (κ + 1)) : Γ(serreTwist κ d, V b) :=
  sheafSection (serreSection (serrePower d (le_refl (V b))))

theorem serreFrame_isFrame (d : ℤ) (b : Fin (κ + 1)) : IsFrame (serreFrame d b) := by
  apply isFrame_sheafSection
  intro U hU x hx
  refine ⟨U, hU, le_rfl, hx, ?_⟩
  rw [preRes_serreSection, serrePower_res]
  exact serrePower_bijective hU

theorem serreFrame_change (d : ℤ) {a b : Fin (κ + 1)} {W : (projSpace κ).Opens} (ha : W ≤ V a)
    (hb : W ≤ V b) :
    modRes hb (serreFrame d b) = ratioPow d ha hb • modRes ha (serreFrame d a) := by
  rw [serreFrame, serreFrame, modRes_sheafSection, modRes_sheafSection, preRes_serreSection,
    preRes_serreSection, serrePower_res, serrePower_res, ← sheafSection_smul, smul_serreSection,
    ← serrePower_change]

end Serre

/-! ### The ordinary top form of a chart -/

section Canonical
open KaehlerDifferential
variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ}
variable {a : Fin (κ + 1)} {ε : J → Bool} {b : Fin (κ + 1)} {δ : J → Bool}
variable {W W' : (compactProduct κ c).left.Opens}
local notation "V" => frameOpen (1 : MvPolynomial (Fin (κ + 1)) ℂ)

attribute [local instance] compactOver sectionsAlgebra

/-- The product of the differentials of the coordinates of a chart, in the common order. -/
def chartForm (hW : W ≤ chartOpen c a ε) :
    ⋀[Γ((compactProduct κ c).left, W)]^(κ + Fintype.card J)
      Ω[Γ((compactProduct κ c).left, W)⁄ℂ] :=
  exteriorPower.ιMulti _ _ fun i => D ℂ _ (chartSec hW (X (logChartIndex a J i)))

theorem chartForm_res (hW : W ≤ chartOpen c a ε) (h : W' ≤ W) :
    topFormRes _ h (chartForm hW) = chartForm (h.trans hW) := by
  rw [chartForm, topFormRes_D]
  simp only [chartSec_res]
  rfl

theorem chartForm_bijective (p : LogChartRing a J) :
    Function.Bijective fun r : Γ((compactProduct κ c).left, chartBasic c a ε p) =>
      r • chartForm (chartBasic_le (c := c) (ε := ε) p) := by
  let := (chartSec (chartBasic_le (c := c) (ε := ε) p)).toAlgebra
  have := chartBasic_isLocalization (c := c) (ε := ε) p
  have : IsScalarTower ℂ (LogChartRing a J) Γ((compactProduct κ c).left, chartBasic c a ε p) :=
    .of_algebraMap_eq fun r => (chartSec_const _ r).symm
  convert (topCoeff (Submonoid.powers p) Γ((compactProduct κ c).left, chartBasic c a ε p)
    (logChartIndex a J)).symm.bijective using 1
  funext r
  exact (topCoeff_symm _ _ _ r).symm

variable (c a ε) in
/-- The ordinary top form of a chart, as a section of the sheaf of top forms. -/
def chartFormSection :
    Γ(topFormSheaf (compactProduct κ c).left (κ + Fintype.card J), chartOpen c a ε) :=
  sheafSection (topFormSection (chartForm le_rfl))

theorem chartFormSection_isFrame : IsFrame (chartFormSection c a ε) := by
  apply isFrame_sheafSection
  intro U hU x hx
  obtain ⟨p, hp, hpU⟩ := exists_chartBasic hU hx
  refine ⟨_, chartBasic_le p, hpU, hp, ?_⟩
  rw [preRes_topFormSection, chartForm_res]
  exact chartForm_bijective p

/-! ### The boundary equation of a chart -/

variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)

theorem chartSec_range (p : LogChartRing a J) :
    (rangeSections (compactSpecChart a c ε)).hom p = chartSec (le_refl (chartOpen c a ε)) p := by
  have hU : IsAffineOpen (chartOpen c a ε) := isAffineOpen_opensRange _
  have : IsIso (chartOpen c a ε).toSpecΓ := inferInstanceAs (IsIso hU.isoSpec.hom)
  have h : (rangeSections (compactSpecChart a c ε)).hom =
      CommRingCat.ofHom (chartSec (le_refl (chartOpen c a ε))) := by
    apply Spec.map_injective
    refine (cancel_epi (chartOpen c a ε).toSpecΓ).mp ((cancel_mono (compactSpecChart a c ε)).mp ?_)
    refine (Category.assoc _ _ _).trans ((congrArg ((chartOpen c a ε).toSpecΓ ≫ ·)
      (rangeSections_spec _)).trans (hU.toSpecΓ_fromSpec.trans ?_))
    exact ((congrArg (· ≫ compactSpecChart a c ε) (toSpecΓ_chartSec le_rfl)).trans
      (chartLift_fac _)).symm
  rw [h]
  rfl

theorem chartSec_ne_zero [Nonempty W] (hW : W ≤ chartOpen c a ε) {p : LogChartRing a J}
    (hp : p ≠ 0) : chartSec hW p ≠ 0 := by
  intro h
  have := chartSec_field hW p
  rw [h, map_zero] at this
  exact hp ((map_eq_zero_iff _ (logChartEmbedding_injective c a ε)).mp this.symm)

theorem chartSec_nonZeroDivisor (hW : W ≤ chartOpen c a ε) {p : LogChartRing a J}
    (hp : p ≠ 0) : chartSec hW p ∈ nonZeroDivisors Γ((compactProduct κ c).left, W) := by
  by_cases h : Nonempty W
  · exact mem_nonZeroDivisors_iff_ne_zero.mpr (chartSec_ne_zero hW hp)
  · have he : W = ⊥ := by
      ext x
      exact ⟨fun hx => h ⟨⟨x, hx⟩⟩, fun hx => hx.elim⟩
    subst he
    have : Subsingleton Γ((compactProduct κ c).left, ⊥) := inferInstance
    rw [Subsingleton.elim (chartSec hW p) 1]
    exact one_mem _

theorem chartEquation_isEquation (hS : IsSmoothForm F) (hℓ : 0 < ℓ) (hW : W ≤ chartOpen c a ε) :
    IsEquation (atlasBoundary c hF) (chartSec hW (compactEquation a J F)) := by
  intro U hU
  rw [chartSec_res]
  refine ⟨?_, chartSec_nonZeroDivisor _ (compactEquation_ne_zero a hS hF hℓ)⟩
  have h : U ≤ rangeAffine (compactSpecChart a c ε) := hU.trans hW
  rw [← (atlasBoundary c hF).map_ideal h, atlasBoundary_chart c hF a ε hS hℓ, Ideal.map_span,
    Set.image_singleton, chartSec_range]
  exact congrArg (fun t => Ideal.span {t}) (chartSec_res le_rfl _ _)

variable (c a ε) in
/-- The inverse of the boundary equation of a chart, as a section of the dual of the boundary. -/
def chartInverse (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    Γ(idealDualSheaf (atlasBoundary c hF), chartOpen c a ε) :=
  sheafSection (idealDualSection (chartEquation_isEquation hF hS hℓ le_rfl).inverse)

theorem chartInverse_isFrame (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    IsFrame (chartInverse c a ε hF hS hℓ) :=
  (chartEquation_isEquation hF hS hℓ le_rfl).isFrame

/-! ### The Jacobian in the common field -/

/-- Base variables first, then fibre variables, both without numbering. -/
def sumIndex (a : Fin (κ + 1)) (J : Type) : Fin κ ⊕ J ≃ {i : Fin (κ + 1) // i ≠ a} ⊕ J :=
  Equiv.sumCongr (finSuccAboveEquiv a) (Equiv.refl J)

theorem logChartIndex_eq (a : Fin (κ + 1)) (i : Fin (κ + Fintype.card J)) :
    logChartIndex a J i = sumIndex a J
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (logFibreOrder J).symm)) i) := by
  simp only [logChartIndex, sumIndex, Equiv.trans_apply]
  rcases finSumFinEquiv.symm i with j | j <;> rfl

omit [Fintype J] in
private theorem sumIndex_coord {K : Type} [Field K] (φ : LogChartRing a J →+* K) (i : Fin κ ⊕ J) :
    φ (X (sumIndex a J i)) = Sum.elim (fun i => φ (logBaseVar a J (a.succAbove i)))
      (fun j => φ (X (Sum.inr j))) i := by
  rcases i with i | j
  · exact congrArg φ (logBaseVar_ne a ⟨a.succAbove i, a.succAbove_ne i⟩).symm
  · rfl

theorem chartSign_map {K : Type} [Field K] (φ : ℂ →+* K) (a : Fin (κ + 1)) (ε : J → Bool) :
    φ (chartSign a ε) = chartSign a ε := by
  simp [chartSign]

private theorem endSign_eq (s : Bool) : endSign s = logSign s := by cases s <;> rfl

include hF in
/-- The Jacobian of the coordinates of the second chart with respect to the first, on a principal
open subset of the first chart. -/
theorem chartForm_transition [Nonempty W] {p : LogChartRing a J} (hp : W = chartBasic c a ε p)
    (hW : W ≤ chartOpen c a ε) (hW' : W ≤ chartOpen c b δ) :
    ∃ r : Γ((compactProduct κ c).left, W), chartForm hW' = r • chartForm hW ∧
      chartSign b δ / logChartEmbedding c b δ (compactEquation b J F) *
          algebraMap _ (LogField κ c) r =
        logChartEmbedding c a ε (logBaseVar a J b) ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) *
          (chartSign a ε / logChartEmbedding c a ε (compactEquation a J F)) := by
  subst hp
  let S := Γ((compactProduct κ c).left, chartBasic c a ε p)
  let K := LogField κ c
  let Ea := logChartEmbedding c a ε
  let Eb := logChartEmbedding c b δ
  let : Algebra (LogChartRing a J) S := (chartSec hW).toAlgebra
  have : IsLocalization.Away p S := chartBasic_isLocalization (c := c) (ε := ε) p
  have : IsScalarTower ℂ (LogChartRing a J) S :=
    .of_algebraMap_eq fun r => (chartSec_const _ r).symm
  let : Algebra (LogChartRing a J) K := Ea.toAlgebra
  let : Algebra ℂ K := (Ea.comp C).toAlgebra
  have : IsScalarTower ℂ (LogChartRing a J) K := .of_algebraMap_eq fun r => rfl
  have : IsScalarTower (LogChartRing a J) S K :=
    .of_algebraMap_eq fun q => (chartSec_field hW q).symm
  have : IsScalarTower ℂ S K := .of_algebraMap_eq fun r => by
    rw [← chartSec_const hW r]
    exact (chartSec_field hW (C r)).symm
  have : IsFractionRing (LogChartRing a J) K := logChartEmbedding_isFractionRing c a ε
  let q := nonZeroDivisors (LogChartRing a J)
  let g : Fin (κ + Fintype.card J) → S := fun i => chartSec hW' (X (logChartIndex b J i))
  let M : Matrix (Fin (κ + Fintype.card J)) (Fin (κ + Fintype.card J)) S :=
    Matrix.of fun i j => localPartial (Submonoid.powers p) S (logChartIndex a J j) (g i)
  refine ⟨M.det, ιMulti_D_eq_det_smul (Submonoid.powers p) S (logChartIndex a J) g, ?_⟩
  let dd : Fin κ ⊕ J → Derivation ℂ K K := fun j => localPartial q K (sumIndex a J j)
  let u : Fin (κ + 1) → K := fun r => Ea (logBaseVar a J r)
  let yb : J → K := fun j => Eb (X (Sum.inr j))
  let e₀ := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin κ)) (logFibreOrder J).symm)
  classical
  have hdet : algebraMap S K M.det =
      (chartJacobian dd b (fun r => Eb (logBaseVar b J r)) yb).det := by
    rw [RingHom.map_det, ← Matrix.det_submatrix_equiv_self e₀]
    congr 1
    ext i j
    change algebraMap S K (localPartial _ S (logChartIndex a J j) (g i)) =
      localPartial q K (sumIndex a J (e₀ j)) _
    rw [← localPartial_restrict (Submonoid.powers p) q S K, logChartIndex_eq a j]
    congr 1
    refine (chartSec_field hW' _).trans ?_
    rw [logChartIndex_eq b i]
    exact sumIndex_coord Eb _
  have hA := logChartEmbedding_agree c a ε b δ
  have hu0 : u b ≠ 0 := (map_ne_zero_iff _ (logChartEmbedding_injective c a ε)).mpr
    (logBaseVar_ne_zero a b)
  have huv : (hA.unit : K) = u b := hA.unit_val
  have hy (j : J) : Ea (X (Sum.inr j)) ≠ 0 :=
    (map_ne_zero_iff _ (logChartEmbedding_injective c a ε)).mpr (X_ne_zero _)
  let z : J → K := fun j => Ea (X (Sum.inr j)) ^ endSign (ε j)
  have hz (j : J) : z j ≠ 0 := zpow_ne_zero _ (hy j)
  have h := logFormCoeff_transition dd a b ε δ u z c (Ea (boundaryBase a F J)) ℓ
    (by simp only [u, logBaseVar_self, map_one]) hu0 hz
  have e₁ : (fun r => u r / u b) = fun r => Eb (logBaseVar b J r) := funext fun r => by
    rw [div_eq_iff hu0, mul_comm, ← huv]
    exact hA.base r
  have e₂ : (fun i => (u b ^ (-c i) * z i) ^ endSign (δ i)) = yb := funext fun j => by
    have hzp (n : ℤ) : (↑(hA.unit ^ n) : K) = u b ^ n := by rw [Units.val_zpow_eq_zpow_val, huv]
    rw [end_transition (u b) _ (c j) (ε j) (δ j)]
    have hzz : z j ^ endSign (ε j) = Ea (X (Sum.inr j)) := by
      rw [← zpow_mul, endSign_mul_self, zpow_one]
    rw [hzz]
    by_cases hj : ε j = δ j
    · have := hA.fibre_same hj
      rw [hzp, ← endSign_eq] at this
      rw [hj, endSign_mul_self, zpow_one]
      change _ = Eb _
      change Ea _ = _ * Eb _ at this
      rw [this, ← mul_assoc, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, one_mul]
    · have := hA.fibre_opposite hj
      rw [hzp, ← endSign_eq] at this
      have hs : endSign (ε j) * endSign (δ j) = -1 := by
        revert hj
        cases ε j <;> cases δ j <;> simp
      rw [hs, zpow_neg_one, zpow_neg]
      change _ = Eb _
      change Ea _ * (_ * Eb _) = 1 at this
      rw [← mul_inv, inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← this]
      ring
  have e₃ : Ea (boundaryBase a F J) / u b ^ ℓ = Eb (boundaryBase b F J) := by
    rw [div_eq_iff (pow_ne_zero _ hu0), mul_comm, ← huv, ← Units.val_pow_eq_pow_val]
    exact hA.boundaryBase hF
  have e₄ : (fun i => z i ^ endSign (ε i)) = fun j => Ea (X (Sum.inr j)) := funext fun j => by
    rw [← zpow_mul, endSign_mul_self, zpow_one]
  have hdual (i j : Fin κ ⊕ J) : dd j (Sum.elim (fun i => u (a.succAbove i))
      (fun j => Ea (X (Sum.inr j))) i) = if i = j then 1 else 0 := by
    rw [← sumIndex_coord Ea i]
    refine (localPartial_algebraMap q K _ _).trans ?_
    rw [pderiv_X, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij ((sumIndex a J).injective h)), map_zero]
  have hB {a : Fin (κ + 1)} (φ : LogChartRing a J →+* K) :
      φ (boundaryBase a F J) * ∏ j, φ (X (Sum.inr j)) = φ (compactEquation a J F) := by
    rw [compactEquation, map_mul, map_prod]
  rw [e₁, e₂, e₃, e₄, logFormCoeff_of_dual dd a ε u _ _ hdual, logFormCoeff, hB Ea, hB Eb,
    ← hdet] at h
  exact h

/-! ### The logarithmic canonical sheaf and its frames -/

variable (c) in
/-- The sheaf of ordinary top forms, twisted by the dual of the reduced boundary. -/
abbrev logCanonicalSheaf : (compactProduct κ c).left.Modules :=
  topFormSheaf (compactProduct κ c).left (κ + Fintype.card J) ⊗ idealDualSheaf (atlasBoundary c hF)

/-- The orientation of a chart as a unit. -/
def signUnit (a : Fin (κ + 1)) (ε : J → Bool) (W : (compactProduct κ c).left.Opens) :
    Γ((compactProduct κ c).left, W)ˣ :=
  Units.map (algebraMap ℂ Γ((compactProduct κ c).left, W)).toMonoidHom
    ⟨chartSign a ε, chartSign a ε, chartSign_mul_self a ε, chartSign_mul_self a ε⟩

theorem signUnit_res (h : W' ≤ W) :
    secRes h (signUnit (c := c) a ε W) = signUnit a ε W' :=
  Units.ext (complexSections_res h _)

variable (c a ε) in
/-- The logarithmic frame `θ = ρ ν ⊗ B⁻¹` of a chart. -/
def logFrameSection (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    Γ(logCanonicalSheaf c hF, chartOpen c a ε) :=
  signUnit a ε (chartOpen c a ε) •
    tmulSection (chartFormSection c a ε) (chartInverse c a ε hF hS hℓ)

theorem logFrameSection_isFrame (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    IsFrame (logFrameSection c a ε hF hS hℓ) :=
  (chartFormSection_isFrame.tmul (chartInverse_isFrame hF hS hℓ)).units_smul _

theorem logCanonicalSheaf_isLineSheaf (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    IsLineSheaf (logCanonicalSheaf c hF) :=
  isLineSheaf_iff.mpr fun x =>
    let ⟨_, _, hx⟩ := compactSpecChart_cover c x
    ⟨_, hx, _, logFrameSection_isFrame hF hS hℓ⟩

theorem logFrameSection_res (hS : IsSmoothForm F) (hℓ : 0 < ℓ) (hW : W ≤ chartOpen c a ε) :
    modRes hW (logFrameSection c a ε hF hS hℓ) = signUnit a ε W •
      tmulSection (sheafSection (topFormSection (chartForm hW)))
        (sheafSection (idealDualSection (chartEquation_isEquation hF hS hℓ hW).inverse)) := by
  rw [logFrameSection, modRes_units_smul, signUnit_res, modRes, map_tmulSection]
  congr 2
  · refine (modRes_sheafSection hW _).trans ?_
    rw [preRes_topFormSection, chartForm_res]
  · refine (modRes_sheafSection hW _).trans ?_
    rw [preRes_idealDualSection, IsEquation.inverse_res]
    congr 3
    exact chartSec_res le_rfl hW _

/-- The logarithmic frames change by the power `ℓ - (κ + 1)` of the base ratio. Base charts and
fibre ends change simultaneously. -/
theorem logFrameSection_change (hS : IsSmoothForm F) (hℓ : 0 < ℓ) (hW : W ≤ chartOpen c a ε)
    (hW' : W ≤ chartOpen c b δ) :
    modRes hW' (logFrameSection c b δ hF hS hℓ) =
      (chartSec_agree hW hW').unit ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) •
        modRes hW (logFrameSection c a ε hF hS hℓ) := by
  refine modSection_eq_of_local fun x hx => ?_
  obtain ⟨p, hxp, hp⟩ := exists_chartBasic hW hx
  have : Nonempty (chartBasic c a ε p) := ⟨⟨x, hxp⟩⟩
  refine ⟨chartBasic c a ε p, hp, hxp, ?_⟩
  have h₁ := hp.trans hW
  have h₂ := hp.trans hW'
  have hu : secRes hp (chartSec_agree hW hW').unit = (chartSec_agree h₁ h₂).unit := Units.ext (by
    rw [secRes_val, ChartAgree.unit_val, ChartAgree.unit_val, chartSec_res])
  rw [modRes_units_smul, map_zpow, hu, modRes_modRes, modRes_modRes,
    logFrameSection_res hF hS hℓ h₂, logFrameSection_res hF hS hℓ h₁]
  obtain ⟨r, hr, hK⟩ := chartForm_transition hF rfl h₁ h₂
  obtain ⟨v, hv⟩ := (chartSec_agree h₁ h₂).equation_associated hF
  rw [hr, (chartEquation_isEquation hF hS hℓ h₁).inverse_change
    (chartEquation_isEquation hF hS hℓ h₂) hv, ← smul_topFormSection, sheafSection_smul,
    ← smul_idealDualSection, sheafSection_smul, smul_tmulSection, tmulSection_smul]
  let S := Γ((compactProduct κ c).left, chartBasic c a ε p)
  let u := (chartSec_agree h₁ h₂).unit
  have key : (signUnit (c := c) b δ (chartBasic c a ε p) : S) * r * v =
      ((u ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) : Sˣ) : S) *
        (signUnit (c := c) a ε (chartBasic c a ε p) : S) := by
    let f : S →+* LogField κ c := algebraMap S (LogField κ c)
    have hf : Function.Injective f := FaithfulSMul.algebraMap_injective S (LogField κ c)
    have hs (a' : Fin (κ + 1)) (ε' : J → Bool) :
        f (signUnit (c := c) a' ε' (chartBasic c a ε p) : S) = chartSign a' ε' :=
      chartSign_map (f.comp (algebraMap ℂ S)) a' ε'
    have hz : f ((u ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) : Sˣ) : S) =
        logChartEmbedding c a ε (logBaseVar a J b) ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) := by
      have h0 : f (u : S) = logChartEmbedding c a ε (logBaseVar a J b) := by
        rw [ChartAgree.unit_val]
        exact chartSec_field h₁ _
      change ((Units.map f.toMonoidHom (u ^ _) : (LogField κ c)ˣ) : LogField κ c) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      exact congrArg (· ^ _) h0
    have hB : logChartEmbedding c a ε (compactEquation a J F) =
        f v * logChartEmbedding c b δ (compactEquation b J F) := by
      rw [← chartSec_field h₁, ← chartSec_field h₂, hv]
      exact map_mul f _ _
    have hBa : logChartEmbedding c a ε (compactEquation a J F) ≠ 0 :=
      (map_ne_zero_iff _ (logChartEmbedding_injective c a ε)).mpr
        (compactEquation_ne_zero a hS hF hℓ)
    have hBb : logChartEmbedding c b δ (compactEquation b J F) ≠ 0 :=
      (map_ne_zero_iff _ (logChartEmbedding_injective c b δ)).mpr
        (compactEquation_ne_zero b hS hF hℓ)
    apply hf
    rw [map_mul, map_mul, map_mul, hs, hs, hz]
    calc chartSign b δ * f r * f v
        = (chartSign b δ / logChartEmbedding c b δ (compactEquation b J F) * f r) *
          (f v * logChartEmbedding c b δ (compactEquation b J F)) := by field_simp
      _ = _ := by
        rw [← hB]
        refine (congrArg (· * _) hK).trans ?_
        rw [mul_assoc, div_mul_cancel₀ _ hBa]
  let t : Γ(logCanonicalSheaf c hF, chartBasic c a ε p) :=
    tmulSection (sheafSection (topFormSection (chartForm h₁)))
      (sheafSection (idealDualSection (chartEquation_isEquation hF hS hℓ h₁).inverse))
  change (signUnit (c := c) b δ (chartBasic c a ε p) : S) • (r • ((v : S) • t)) =
    ((u ^ ((ℓ : ℤ) - (κ + 1 : ℕ)) : Sˣ) : S) •
      ((signUnit (c := c) a ε (chartBasic c a ε p) : S) • t)
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← key]

/-! ### The rational form of the frames -/

theorem sections_field_tower [Nonempty W] (hW : W ≤ chartOpen c a ε) :
    IsScalarTower ℂ Γ((compactProduct κ c).left, W) (LogField κ c) :=
  .of_algebraMap_eq fun r => by
    rw [← chartSec_const hW r, chartSec_field hW, logChartEmbedding_C]

variable (c a ε) in
/-- The product `ν` of the differentials of the chart coordinates over the common field. -/
def rationalForm : ⋀[LogField κ c]^(κ + Fintype.card J) Ω[LogField κ c⁄ℂ] :=
  exteriorPower.ιMulti _ _ fun i => D ℂ _ (logChartEmbedding c a ε (X (logChartIndex a J i)))

/-- The ordinary top form of a chart restricts to its rational form. -/
theorem topRestrict_chartForm [Nonempty W] (hW : W ≤ chartOpen c a ε) :
    have := sections_field_tower hW
    topRestrict ℂ Γ((compactProduct κ c).left, W) (LogField κ c) _ (chartForm hW) =
      rationalForm c a ε := by
  have := sections_field_tower hW
  refine (topRestrict_ιMulti_D ℂ _ _ _ _).trans ?_
  simp only [chartSec_field]
  rfl

variable (c a ε F) in
/-- The rational logarithmic form `θ = ρ ν / B`. -/
def rationalFrame : ⋀[LogField κ c]^(κ + Fintype.card J) Ω[LogField κ c⁄ℂ] :=
  (chartSign a ε / logChartEmbedding c a ε (compactEquation a J F)) • rationalForm c a ε

include hF in
/-- `θ_b = (x b / x a) ^ d θ_a` in the top exterior power over the common field. -/
theorem rationalFrame_change :
    rationalFrame c b δ F = logChartEmbedding c a ε (logBaseVar a J b) ^
      ((ℓ : ℤ) - (κ + 1 : ℕ)) • rationalFrame c a ε F := by
  have hg (a : Fin (κ + 1)) (ε : J → Bool) :
      genericPoint (compactProduct κ c).left ∈ chartOpen c a ε :=
    ⟨_, compactSpecChart_generic c a ε⟩
  obtain ⟨p, hx, hp⟩ := exists_chartBasic (c := c) (a := a) (ε := ε)
    (inf_le_left : chartOpen c a ε ⊓ chartOpen c b δ ≤ _) ⟨hg a ε, hg b δ⟩
  have : Nonempty (chartBasic c a ε p) := ⟨⟨_, hx⟩⟩
  obtain ⟨r, hr, hK⟩ := chartForm_transition hF rfl (hp.trans inf_le_left) (hp.trans inf_le_right)
  have := sections_field_tower (hp.trans inf_le_left)
  have h : rationalForm c b δ =
      algebraMap _ (LogField κ c) r • rationalForm c a ε :=
    (topRestrict_chartForm (hp.trans inf_le_right)).symm.trans
      ((congrArg (topRestrict ℂ _ (LogField κ c) _) hr).trans
        ((map_smul (topRestrict ℂ _ (LogField κ c) _) r _).trans
          ((algebraMap_smul (LogField κ c) r _).symm.trans
            (congrArg (algebraMap _ (LogField κ c) r • ·)
              (topRestrict_chartForm (hp.trans inf_le_left))))))
  rw [rationalFrame, rationalFrame, h, smul_smul, smul_smul, hK]

/-- On an affine open subset of a chart, a functional on the boundary ideal which takes the value
one on the boundary equation is the element `B⁻¹` of the common field. By
`IsEquation.inverse_gen` this applies to the inverse of the equation. -/
theorem boundaryDualEquiv_of_equation (h0 : F ≠ 0) (U : (compactProduct κ c).left.affineOpens)
    [Nonempty U.1] (hU : U.1 ≤ chartOpen c a ε)
    (φ : Module.Dual Γ((compactProduct κ c).left, U.1) ((atlasBoundary c hF).ideal U))
    (x : (atlasBoundary c hF).ideal U) (hx : x.val = chartSec hU (compactEquation a J F))
    (h1 : φ x = 1) :
    (boundaryDualEquiv c hF h0 U φ : LogField κ c) =
      (logChartEmbedding c a ε (compactEquation a J F))⁻¹ := by
  have h := boundaryDualEquiv_mul c hF h0 U φ x
  rw [h1, hx, map_one, chartSec_field] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-! ### Comparison with the pullback of a Serre twist -/

/-- The pullback of the standard frame `x a ^ d` to a chart. -/
def twistChartFrame (c : J → ℤ) (d : ℤ) (a : Fin (κ + 1)) (ε : J → Bool) :
    Γ((Scheme.Modules.pullback (compactToProj c)).obj (serreTwist κ d), chartOpen c a ε) :=
  modRes chartOpen_le (pullbackSection (compactToProj c) (serreFrame d a))

theorem twistChartFrame_isFrame (d : ℤ) : IsFrame (twistChartFrame c d a ε) :=
  ((serreFrame_isFrame d a).pullback (compactToProj c)).res _

theorem twistChartFrame_change (d : ℤ) (hW : W ≤ chartOpen c a ε) (hW' : W ≤ chartOpen c b δ) :
    modRes hW' (twistChartFrame c d b δ) =
      (chartSec_agree hW hW').unit ^ d • modRes hW (twistChartFrame c d a ε) := by
  have h : W ≤ compactToProj c ⁻¹ᵁ (V a ⊓ V b) :=
    fun x hx => ⟨chartOpen_le (hW hx), chartOpen_le (hW' hx)⟩
  have hs := congrArg (fun s => modRes h (pullbackSection (compactToProj c) s))
    (serreFrame_change d (inf_le_left : V a ⊓ V b ≤ V a) inf_le_right)
  simp only [pullbackSection_smul, modRes_smul, ← pullbackSection_modRes, modRes_modRes] at hs
  rw [twistChartFrame, twistChartFrame, modRes_modRes, modRes_modRes]
  refine hs.trans (congrArg (· • modRes _ (pullbackSection (compactToProj c) (serreFrame d a))) ?_)
  let ψ : Γ(projSpace κ, V a ⊓ V b) →+* Γ((compactProduct κ c).left, W) :=
    ((compactToProj c).app (V a ⊓ V b) ≫
      (compactProduct κ c).left.presheaf.map (homOfLE h).op).hom
  have hu : Units.map ψ.toMonoidHom (frameGOn (wholeHom κ) inf_le_left inf_le_right) =
      (chartSec_agree hW hW').unit := Units.ext (chartSec_unit hW hW' h).symm
  change ψ (ratioPow d inf_le_left inf_le_right) = _
  rw [← hu, ← map_zpow]
  rfl

theorem sameTransitions_twist (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    SameTransitions (I := Fin (κ + 1) × (J → Bool))
      (fun i => twistChartFrame c ((ℓ : ℤ) - (κ + 1 : ℕ)) i.1 i.2)
      (fun i => logFrameSection c i.1 i.2 hF hS hℓ) := fun i j _ hi hj =>
  ⟨chartOpen c i.1 i.2 ⊓ chartOpen c j.1 j.2, inf_le_left, inf_le_right, ⟨hi, hj⟩, _,
    twistChartFrame_change _ inf_le_left inf_le_right,
    logFrameSection_change hF hS hℓ inf_le_left inf_le_right⟩

variable (c) in
/-- The logarithmic canonical sheaf is the pullback of `𝒪(ℓ - (κ + 1))`. -/
def logCanonicalIso (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    (Scheme.Modules.pullback (compactToProj c)).obj (serreTwist κ ((ℓ : ℤ) - (κ + 1 : ℕ))) ≅
      logCanonicalSheaf c hF :=
  (sameTransitions_twist hF hS hℓ).iso
    (fun x => let ⟨a, ε, hx⟩ := compactSpecChart_cover c x; ⟨(a, ε), hx⟩)
    (fun _ => twistChartFrame_isFrame _) (fun _ => logFrameSection_isFrame hF hS hℓ)

/-- The isomorphism sends `x a ^ d` to `θ` on every chart. -/
theorem logCanonicalIso_frame (hS : IsSmoothForm F) (hℓ : 0 < ℓ) :
    (logCanonicalIso c hF hS hℓ).hom.app (chartOpen c a ε)
        (twistChartFrame c ((ℓ : ℤ) - (κ + 1 : ℕ)) a ε) = logFrameSection c a ε hF hS hℓ :=
  (sameTransitions_twist hF hS hℓ).iso_frame _ _ _ (a, ε)

end Canonical

end LaurentCancellation
