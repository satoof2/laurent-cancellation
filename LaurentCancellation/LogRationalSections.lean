module

public import LaurentCancellation.LogTensorBasis
public import LaurentCancellation.LogCanonicalLine

/-! # Rational values of logarithmic pluricanonical sections

A sheaf of modules on an integral scheme with frames on a cover, and a line over the function field
with frames having the same transition functions, give an injection of the sections over every
nonempty open set into the line. An element of the line is a section exactly when its coefficients
are regular on a cover. The construction passes to tensor powers and respects their products.

For the logarithmic canonical sheaf `ω(E)` of the compact product, the line is the top exterior
power of the differentials of the function field `K`. The sections of `ω(E)^⊗ j` inject into its
tensor power over `K`, for every natural number `j`. A tensor with coefficients `z` in the ordinary
frames is a global section exactly when `B ^ j z ∈ A` on every chart. The coefficients of a global
section in the frames `θ^⊗ j` are elements `h` of the chart rings with `h_a = (x b / x a) ^ (j d)
h_b`, and every such family comes from a unique section.
-/

@[expose] public section
noncomputable section
namespace LaurentCancellation
open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra


/-! ### Unitors and associators on pure tensors -/

section PowMul

variable {X : Scheme.{0}} {L M N : X.Modules} {U V : X.Opens}

private theorem forget_unit :
    Functor.LaxMonoidal.ε (modForget X) = 𝟙 (𝟙_ X.PresheafOfModules) := by
  rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]
  exact (modAdj X).right_triangle_components (unitSheaf X)

theorem rightUnitor_tmulSection (s : Γ(L, U)) (r : Γ(X, U)) :
    (ρ_ L).hom.app U (tmulSection s (structureSection r)) = r • s := by
  have h : (ρ_ ((modForget X).obj L)).hom =
      Functor.LaxMonoidal.μ (modForget X) L (𝟙_ X.Modules) ≫ (modForget X).map (ρ_ L).hom := by
    refine (Functor.LaxMonoidal.right_unitality (modForget X) L).trans ?_
    rw [forget_unit]
    exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)
  rw [tmulSection, app_ofPre]
  refine ((congrArg ofPre (preApp_comp _ _ U _)).symm.trans
    (congrArg (fun f => ofPre (preApp f U (preTmul (toPre s) (toPre (structureSection r)))))
      h.symm)).trans ?_
  exact TensorProduct.rid_tmul (R := Γ(X, U)) (M := PreSec ((modForget X).obj L) U) (toPre s) r

theorem leftUnitor_tmulSection (r : Γ(X, U)) (s : Γ(L, U)) :
    (λ_ L).hom.app U (tmulSection (structureSection r) s) = r • s := by
  have h : (λ_ ((modForget X).obj L)).hom =
      Functor.LaxMonoidal.μ (modForget X) (𝟙_ X.Modules) L ≫ (modForget X).map (λ_ L).hom := by
    refine (Functor.LaxMonoidal.left_unitality (modForget X) L).trans ?_
    rw [forget_unit]
    exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)
  rw [tmulSection, app_ofPre]
  refine ((congrArg ofPre (preApp_comp _ _ U _)).symm.trans
    (congrArg (fun f => ofPre (preApp f U (preTmul (toPre (structureSection r)) (toPre s))))
      h.symm)).trans ?_
  exact TensorProduct.lid_tmul (R := Γ(X, U)) (M := PreSec ((modForget X).obj L) U) (toPre s) r

theorem associator_tmulSection (s : Γ(L, U)) (t : Γ(M, U)) (u : Γ(N, U)) :
    (α_ L M N).hom.app U (tmulSection (tmulSection s t) u) =
      tmulSection s (tmulSection t u) := by
  have h := Functor.LaxMonoidal.associativity (modForget X) L M N
  let x := preTmul (preTmul (toPre s) (toPre t)) (toPre u)
  have hx := congrArg (fun f => ofPre (preApp f U x)) h
  simp only [preApp_comp] at hx
  exact hx

theorem associator_inv_tmulSection (s : Γ(L, U)) (t : Γ(M, U)) (u : Γ(N, U)) :
    (α_ L M N).inv.app U (tmulSection s (tmulSection t u)) =
      tmulSection (tmulSection s t) u := by
  rw [← associator_tmulSection]
  exact congrArg (fun f : (L ⊗ M) ⊗ N ⟶ (L ⊗ M) ⊗ N => f.app U (tmulSection (tmulSection s t) u))
    (α_ L M N).hom_inv_id

theorem tmulSection_add (s : Γ(L, U)) (t t' : Γ(M, U)) :
    tmulSection s (t + t') = tmulSection s t + tmulSection s t' := by
  refine (congrArg (fun z => ofPre (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U z))
    (TensorProduct.tmul_add (R := Γ(X, U)) (toPre s) (toPre t) (toPre t'))).trans ?_
  exact map_add (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U) _ _

theorem add_tmulSection (s s' : Γ(L, U)) (t : Γ(M, U)) :
    tmulSection (s + s') t = tmulSection s t + tmulSection s' t := by
  refine (congrArg (fun z => ofPre (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U z))
    (TensorProduct.add_tmul (R := Γ(X, U)) (toPre s) (toPre s') (toPre t))).trans ?_
  exact map_add (preApp (Functor.LaxMonoidal.μ (modForget X) L M) U) _ _

/-! ### Products of sections of tensor powers -/

variable (L) in
/-- The product of two tensor powers, by the associators of the tensor product of sheaves. -/
def sheafPowAdd (i : ℕ) : ∀ j, sheafPow L i ⊗ sheafPow L j ≅ sheafPow L (i + j)
  | 0 => ρ_ _
  | j + 1 => (α_ (sheafPow L i) (sheafPow L j) L).symm ≪≫ whiskerRightIso (sheafPowAdd i j) L

/-- The product of sections of tensor powers. -/
def powMul {i j : ℕ} (s : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U)) :
    Γ(sheafPow L (i + j), U) :=
  (sheafPowAdd L i j).hom.app U (tmulSection s t)

theorem powMul_structureSection {i : ℕ} (s : Γ(sheafPow L i, U)) (r : Γ(X, U)) :
    powMul (j := 0) s (structureSection r) = r • s :=
  rightUnitor_tmulSection s r

theorem powMul_tmulSection {i j : ℕ} (s : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U))
    (e : Γ(L, U)) :
    powMul (j := j + 1) s (tmulSection t e) = tmulSection (powMul s t) e := by
  change (((α_ (sheafPow L i) (sheafPow L j) L).inv ≫ (sheafPowAdd L i j).hom ▷ L)).app U
    (tmulSection s (tmulSection t e)) = _
  have h := congrArg (((sheafPowAdd L i j).hom ▷ L).app U) (associator_inv_tmulSection s t e)
  refine h.trans ?_
  rw [← MonoidalCategory.tensorHom_id]
  exact tensorHom_app_tmulSection _ _ _ _

theorem smul_powMul {i j : ℕ} (r : Γ(X, U)) (s : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U)) :
    powMul (r • s) t = r • powMul s t := by
  rw [powMul, smul_tmulSection]
  exact (sheafPowAdd L i j).hom.app_smul r _

theorem powMul_smul {i j : ℕ} (r : Γ(X, U)) (s : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U)) :
    powMul s (r • t) = r • powMul s t := by
  rw [powMul, tmulSection_smul]
  exact (sheafPowAdd L i j).hom.app_smul r _

theorem powMul_add {i j : ℕ} (s : Γ(sheafPow L i, U)) (t t' : Γ(sheafPow L j, U)) :
    powMul s (t + t') = powMul s t + powMul s t' := by
  rw [powMul, tmulSection_add]
  exact map_add _ _ _

theorem add_powMul {i j : ℕ} (s s' : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U)) :
    powMul (s + s') t = powMul s t + powMul s' t := by
  rw [powMul, add_tmulSection]
  exact map_add _ _ _

theorem modRes_powMul {i j : ℕ} (h : V ≤ U) (s : Γ(sheafPow L i, U)) (t : Γ(sheafPow L j, U)) :
    modRes h (powMul s t) = powMul (modRes h s) (modRes h t) := by
  rw [powMul, ← app_modRes]
  exact congrArg _ (map_tmulSection h s t)

theorem powMul_powSection (e : Γ(L, U)) (i j : ℕ) :
    powMul (powSection e i) (powSection e j) = powSection e (i + j) := by
  induction j with
  | zero => exact (powMul_structureSection _ 1).trans (one_smul _ _)
  | succ j ih =>
    exact (powMul_tmulSection _ _ _).trans (congrArg (tmulSection · e) ih)

end PowMul

/-! ### Sheaves with rational frames -/

open Module PiTensorProduct
open scoped TensorProduct

section Rational

variable {X : Scheme.{0}} [IsIntegral X]

theorem algebraMap_res {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (r : Γ(X, U)) :
    algebraMap Γ(X, V) X.functionField (X.presheaf.map (homOfLE h).op r) =
      algebraMap Γ(X, U) X.functionField r :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ r

theorem algebraMap_field_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (algebraMap Γ(X, U) X.functionField) :=
  X.germToFunctionField_injective U

theorem nonempty_inf (U V : X.Opens) [hU : Nonempty U] [hV : Nonempty V] :
    Nonempty (U ⊓ V : X.Opens) := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
    ⟨_, hU.some.2⟩ ⟨_, hV.some.2⟩
  exact ⟨⟨x, hx⟩⟩

variable (X) in
/-- Frames of a sheaf of modules on a cover, together with frames of a line over the function field
which have the same transition functions. -/
structure RationalFrames (L : X.Modules) (I : Type) (Λ : Type) [AddCommGroup Λ]
    [Module X.functionField Λ] where
  /-- The open sets of the cover. -/
  U : I → X.Opens
  cover : ∀ x, ∃ i, x ∈ U i
  nonempty : ∀ i, Nonempty (U i)
  /-- The frames of the sheaf. -/
  e : ∀ i, Γ(L, U i)
  frame : ∀ i, IsFrame (e i)
  /-- The frames of the line over the function field. -/
  b : I → Basis Unit X.functionField Λ
  change : ∀ i j (W : X.Opens) [Nonempty W] (hi : W ≤ U i) (hj : W ≤ U j), ∃ r : Γ(X, W),
    modRes hj (e j) = r • modRes hi (e i) ∧
      b j () = algebraMap Γ(X, W) X.functionField r • b i ()

namespace RationalFrames

variable {L : X.Modules} {I Λ : Type} [AddCommGroup Λ] [Module X.functionField Λ]
variable (F : RationalFrames X L I Λ) {O W : X.Opens}

/-- A member of the cover meeting a given open set. -/
def index (O : X.Opens) [h : Nonempty O] : I := (F.cover h.some.1).choose

instance (O : X.Opens) [h : Nonempty O] : Nonempty (O ⊓ F.U (F.index O) : X.Opens) :=
  ⟨⟨h.some.1, h.some.2, (F.cover h.some.1).choose_spec⟩⟩

/-- The coefficient of a section on an open subset of a member of the cover. -/
def coef {i : I} (hO : W ≤ O) (hi : W ≤ F.U i) (s : Γ(L, O)) : Γ(X, W) :=
  ((F.frame i).res hi).coef (modRes hO s)

theorem coef_smul {i : I} (hO : W ≤ O) (hi : W ≤ F.U i) (s : Γ(L, O)) :
    F.coef hO hi s • modRes hi (F.e i) = modRes hO s :=
  ((F.frame i).res hi).coef_smul _

theorem coef_eq {i : I} {hO : W ≤ O} (hi : W ≤ F.U i) {s : Γ(L, O)} {r : Γ(X, W)}
    (h : r • modRes hi (F.e i) = modRes hO s) : F.coef hO hi s = r :=
  ((F.frame i).res hi).coef_eq h

/-- The rational element computed in the frame `index O`. -/
def rationalValue (O : X.Opens) [Nonempty O] (s : Γ(L, O)) : Λ :=
  algebraMap Γ(X, O ⊓ F.U (F.index O)) X.functionField (F.coef inf_le_left inf_le_right s) •
    F.b (F.index O) ()

private theorem rationalValue_eq [Nonempty O] [Nonempty W] {i : I} (hO : W ≤ O) (hi : W ≤ F.U i)
    {s : Γ(L, O)} {r : Γ(X, W)} (h : r • modRes hi (F.e i) = modRes hO s) :
    F.rationalValue O s = algebraMap Γ(X, W) X.functionField r • F.b i () := by
  let P := O ⊓ F.U (F.index O)
  have := nonempty_inf W P
  have hP := F.coef_smul (inf_le_left : P ≤ O) inf_le_right s
  obtain ⟨u, hu, hb⟩ := F.change i (F.index O) (W ⊓ P) (inf_le_left.trans hi)
    (inf_le_right.trans inf_le_right)
  have h₁ := congrArg (modRes (inf_le_left : W ⊓ P ≤ W)) h
  have h₂ := congrArg (modRes (inf_le_right : W ⊓ P ≤ P)) hP
  rw [modRes_smul, modRes_modRes, modRes_modRes] at h₁ h₂
  rw [hu, ← mul_smul] at h₂
  have hr := (F.frame i (inf_le_left.trans hi)).1 (h₂.trans h₁.symm)
  have hK := congrArg (algebraMap Γ(X, W ⊓ P) X.functionField) hr
  rw [map_mul, algebraMap_res, algebraMap_res] at hK
  rw [rationalValue, hb, ← mul_smul, hK]

/-- The rational element of a section over a nonempty open set. -/
def rational (O : X.Opens) [Nonempty O] :
    Γ(L, O) →ₛₗ[algebraMap Γ(X, O) X.functionField] Λ where
  toFun := F.rationalValue O
  map_add' s t := by
    have h : F.coef inf_le_left (inf_le_right : O ⊓ F.U (F.index O) ≤ _) (s + t) =
        F.coef inf_le_left inf_le_right s + F.coef inf_le_left inf_le_right t :=
      F.coef_eq _ (by rw [add_smul, coef_smul, coef_smul]; exact (map_add _ _ _).symm)
    rw [rationalValue, h, map_add, add_smul]
    rfl
  map_smul' r s := by
    have h : F.coef inf_le_left (inf_le_right : O ⊓ F.U (F.index O) ≤ _) (r • s) =
        X.presheaf.map (homOfLE inf_le_left).op r * F.coef inf_le_left inf_le_right s :=
      F.coef_eq _ (by rw [mul_smul, coef_smul, modRes_smul])
    rw [rationalValue, h, map_mul, mul_smul, algebraMap_res]
    rfl

/-- The rational element is computed by the coefficient in any frame on any smaller open set. -/
theorem rational_eq [Nonempty O] [Nonempty W] {i : I} (hO : W ≤ O) (hi : W ≤ F.U i)
    {s : Γ(L, O)} {r : Γ(X, W)} (h : r • modRes hi (F.e i) = modRes hO s) :
    F.rational O s = algebraMap Γ(X, W) X.functionField r • F.b i () :=
  F.rationalValue_eq hO hi h

theorem rational_coef [Nonempty O] [Nonempty W] {i : I} (hO : W ≤ O) (hi : W ≤ F.U i)
    (s : Γ(L, O)) :
    F.rational O s = algebraMap Γ(X, W) X.functionField (F.coef hO hi s) • F.b i () :=
  F.rational_eq hO hi (F.coef_smul hO hi s)

theorem rational_frame (i : I) [Nonempty (F.U i)] : F.rational (F.U i) (F.e i) = F.b i () := by
  rw [F.rational_eq (i := i) (r := 1) le_rfl le_rfl (one_smul _ _), map_one, one_smul]

/-- Restriction does not change the rational element. -/
theorem rational_res [Nonempty O] [Nonempty W] (h : W ≤ O) (s : Γ(L, O)) :
    F.rational W (modRes h s) = F.rational O s := by
  have hc := F.coef_smul (inf_le_left : W ⊓ F.U (F.index W) ≤ W) inf_le_right (modRes h s)
  rw [F.rational_eq _ _ hc]
  rw [modRes_modRes] at hc
  exact (F.rational_eq _ _ hc).symm

theorem rational_injective (O : X.Opens) [Nonempty O] : Function.Injective (F.rational O) := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs => modSection_eq_of_local fun x hx => ?_
  obtain ⟨i, hi⟩ := F.cover x
  have : Nonempty (O ⊓ F.U i : X.Opens) := ⟨⟨x, hx, hi⟩⟩
  refine ⟨O ⊓ F.U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  rw [F.rational_coef (inf_le_left : O ⊓ F.U i ≤ O) inf_le_right s] at hs
  have h0 := (smul_eq_zero.mp hs).resolve_right ((F.b i).ne_zero ())
  rw [← F.coef_smul (inf_le_left : O ⊓ F.U i ≤ O) inf_le_right s,
    (map_eq_zero_iff _ (algebraMap_field_injective _)).mp h0, zero_smul]
  exact (map_zero _).symm

theorem lineCoeff_rational [Nonempty O] [Nonempty W] {i : I} (hO : W ≤ O) (hi : W ≤ F.U i)
    (s : Γ(L, O)) :
    lineCoeff (F.b i) (F.rational O s) =
      algebraMap Γ(X, W) X.functionField (F.coef hO hi s) := by
  rw [F.rational_coef hO hi s, map_smul]
  exact (congrArg _ (lineCoeff_frame (F.b i))).trans (mul_one _)

/-- An element of the line over the function field is a section over `O` exactly when its
coefficients are regular on a cover of `O` by open subsets of members of the cover. -/
theorem mem_range_iff [Nonempty O] {ι : Type} (W : ι → X.Opens) [∀ i, Nonempty (W i)] (k : ι → I)
    (hO : ∀ i, W i ≤ O) (hk : ∀ i, W i ≤ F.U (k i)) (hW : ∀ x ∈ O, ∃ i, x ∈ W i) (t : Λ) :
    t ∈ Set.range (F.rational O) ↔ ∀ i, lineCoeff (F.b (k i)) t ∈
      Set.range (algebraMap Γ(X, W i) X.functionField) := by
  constructor
  · rintro ⟨s, rfl⟩ i
    exact ⟨_, (F.lineCoeff_rational (hO i) (hk i) s).symm⟩
  intro h
  choose r hr using h
  let s (i : ι) : Γ(L, W i) := r i • modRes (hk i) (F.e (k i))
  have hs (i : ι) : F.rational (W i) (s i) = t := by
    rw [F.rational_eq (i := k i) (r := r i) le_rfl (hk i)
      (congr($(L.presheaf.map_id (op (W i))) (s i))).symm, hr]
    exact lineCoeff_smul_frame (F.b (k i)) t
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, L.isSheaf⟩ W O
    (fun i => homOfLE (hO i)) (fun x hx => Opens.mem_iSup.mpr (hW x hx)) s (fun i j => by
      have := nonempty_inf (W i) (W j)
      apply F.rational_injective (W i ⊓ W j)
      exact ((F.rational_res inf_le_left (s i)).trans (hs i)).trans
        ((F.rational_res inf_le_right (s j)).trans (hs j)).symm)
  obtain ⟨x⟩ := ‹Nonempty O›
  obtain ⟨i, -⟩ := hW x.1 x.2
  exact ⟨g, (F.rational_res (hO i) g).symm.trans ((congrArg _ (hg i)).trans (hs i))⟩

/-- The rational frames of a tensor power. -/
def pow (n : ℕ) : RationalFrames X (sheafPow L n) I (⨂[X.functionField]^n Λ) where
  U := F.U
  cover := F.cover
  nonempty := F.nonempty
  e i := powSection (F.e i) n
  frame i := (F.frame i).pow n
  b i := tensorBasis (F.b i) n
  change i j W _ hi hj := by
    obtain ⟨r, hr, hb⟩ := F.change i j W hi hj
    refine ⟨r ^ n, ?_, ?_⟩
    · rw [modRes_powSection, modRes_powSection, hr, powSection_smul]
    · rw [tensorBasis_apply, tensorBasis_apply]
      refine (congrArg (PiTensorProduct.tprod _) (funext fun _ => hb)).trans ?_
      refine ((PiTensorProduct.tprod X.functionField).map_smul_univ
        (fun _ : Fin n => algebraMap Γ(X, W) X.functionField r) (fun _ => F.b i ())).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_pow (algebraMap Γ(X, W) X.functionField)]
      rfl

end RationalFrames

end Rational

/-! ### Products, units and exponent one -/

/-- The product `⨂^i M × ⨂^j M → ⨂^(i + j) M` given by concatenation. -/
local infixl:70 " ₜ* " => @GradedMonoid.GMul.mul ℕ (fun i => ⨂[_]^i _) _ _ _ _

section Graded

variable {X : Scheme.{0}} [IsIntegral X] {L : X.Modules} {I Λ : Type} [AddCommGroup Λ]
  [Module X.functionField Λ] (F : RationalFrames X L I Λ) {O : X.Opens} [Nonempty O]

namespace RationalFrames

theorem rational_powMul {i j : ℕ} (s : Γ(sheafPow L i, O)) (t : Γ(sheafPow L j, O)) :
    (F.pow (i + j)).rational O (powMul s t) =
      (F.pow i).rational O s ₜ* (F.pow j).rational O t := by
  let k := F.index O
  let W := O ⊓ F.U k
  have hO : W ≤ O := inf_le_left
  have hk : W ≤ F.U k := inf_le_right
  have hs := (F.pow i).coef_smul (i := k) hO hk s
  have ht := (F.pow j).coef_smul (i := k) hO hk t
  have h : ((F.pow i).coef (i := k) hO hk s * (F.pow j).coef (i := k) hO hk t) •
      modRes hk ((F.pow (i + j)).e k) = modRes hO (powMul s t) := by
    rw [modRes_powMul, ← hs, ← ht, smul_powMul, powMul_smul, ← mul_smul]
    refine congrArg _ ?_
    change modRes hk (powSection (F.e k) (i + j)) =
      powMul (modRes hk (powSection (F.e k) i)) (modRes hk (powSection (F.e k) j))
    rw [← modRes_powMul, powMul_powSection]
  rw [(F.pow (i + j)).rational_eq (i := k) hO hk h, (F.pow i).rational_coef (i := k) hO hk s,
    (F.pow j).rational_coef (i := k) hO hk t, tensorMul_smul_smul, map_mul]
  congr 1
  apply (tensorCoeff (F.b k) (i + j)).injective
  rw [tensorCoeff_mul]
  exact (lineCoeff_frame _).trans
    (((congrArg₂ (· * ·) (lineCoeff_frame (tensorBasis (F.b k) i))
      (lineCoeff_frame (tensorBasis (F.b k) j))).trans (mul_one _)).symm)

theorem rational_structureSection (r : Γ(X, O)) :
    (F.pow 0).rational O (structureSection r) =
      TensorPower.algebraMap₀ (algebraMap Γ(X, O) X.functionField r) := by
  let k := F.index O
  let W := O ⊓ F.U k
  have h : X.presheaf.map (homOfLE (inf_le_left : W ≤ O)).op r •
      modRes (inf_le_right : W ≤ F.U k) ((F.pow 0).e k) =
        modRes (inf_le_left : W ≤ O) (structureSection r) := by
    let f := (X.presheaf.map (homOfLE (inf_le_left : W ≤ O)).op).hom
    let g := (X.presheaf.map (homOfLE (inf_le_right : W ≤ F.U k)).op).hom
    change f r * g 1 = f r
    rw [map_one, mul_one]
  rw [(F.pow 0).rational_eq (i := k) _ _ h, algebraMap_res, TensorPower.algebraMap₀_eq_smul_one]
  congr 1
  apply (tensorCoeff (F.b k) 0).injective
  rw [tensorCoeff_one]
  exact lineCoeff_frame _

/-- In exponent one the rational element is that of the sheaf itself. -/
theorem rational_pow_one (s : Γ(sheafPow L 1, O)) :
    subsingletonEquiv (0 : Fin 1) ((F.pow 1).rational O s) =
      F.rational O ((λ_ L).hom.app O s) := by
  let k := F.index O
  let W := O ⊓ F.U k
  have hO : W ≤ O := inf_le_left
  have hk : W ≤ F.U k := inf_le_right
  have hs := (F.pow 1).coef_smul (i := k) hO hk s
  have h : (F.pow 1).coef (i := k) hO hk s • modRes hk (F.e k) =
      modRes hO ((λ_ L).hom.app O s) := by
    have h₁ := (congrArg ((λ_ L).hom.app W) hs).trans (app_modRes (λ_ L).hom hO s)
    refine Eq.trans ?_ h₁
    refine Eq.trans ?_ ((λ_ L).hom.app_smul _ _).symm
    refine congrArg _ ?_
    exact ((congrArg ((λ_ L).hom.app W) (modRes_powSection hk (F.e k) 1)).trans
      ((leftUnitor_tmulSection 1 _).trans (one_smul _ _))).symm
  rw [F.rational_eq hO hk h, (F.pow 1).rational_coef (i := k) hO hk s, map_smul]
  refine congrArg _ ?_
  change subsingletonEquiv (0 : Fin 1) (tensorBasis (F.b k) 1 ()) = _
  rw [tensorBasis_apply, subsingletonEquiv_apply_tprod]

end RationalFrames

end Graded

/-! ### The logarithmic frames of the compact product -/

section Logarithmic

open KaehlerDifferential

variable {κ ℓ : ℕ} {J : Type} [Fintype J] {c : J → ℤ}
variable {a : Fin (κ + 1)} {ε : J → Bool} {b : Fin (κ + 1)} {δ : J → Bool}
variable {W : (compactProduct κ c).left.Opens}
variable {F : MvPolynomial (Fin (κ + 1)) ℂ}
  (hF : F ∈ homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ) (hS : IsSmoothForm F) (hℓ : 0 < ℓ)

attribute [local instance] compactOver sectionsAlgebra

variable (κ c) in
/-- The line of top differential forms over the common field. -/
abbrev RationalLine : Type := ⋀[LogField κ c]^(κ + Fintype.card J) Ω[LogField κ c⁄ℂ]

variable (c a ε) in
/-- The frame `ν` of the ordinary top forms of the common field, for the coordinates of a chart. -/
def ordinaryBasis : Basis Unit (LogField κ c) (RationalLine κ c) :=
  letI := (logChartEmbedding c a ε).toAlgebra
  haveI := logChartEmbedding_isFractionRing c a ε
  haveI : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  topFrame (nonZeroDivisors (LogChartRing a J)) (LogField κ c) (logChartIndex a J)

theorem ordinaryBasis_apply (i : Unit) : ordinaryBasis c a ε i = rationalForm c a ε := by
  let := (logChartEmbedding c a ε).toAlgebra
  have := logChartEmbedding_isFractionRing c a ε
  have : IsScalarTower ℂ (LogChartRing a J) (LogField κ c) :=
    .of_algebraMap_eq fun r => (logChartEmbedding_C c a ε r).symm
  exact topFrame_apply (nonZeroDivisors (LogChartRing a J)) (LogField κ c) (logChartIndex a J) i

include hF hS hℓ in
theorem embedding_equation_ne_zero : logChartEmbedding c a ε (compactEquation a J F) ≠ 0 :=
  (map_ne_zero_iff _ (logChartEmbedding_injective c a ε)).mpr (compactEquation_ne_zero a hS hF hℓ)

include hF hS hℓ in
theorem frameFactor_isUnit :
    IsUnit (chartSign a ε / logChartEmbedding c a ε (compactEquation a J F)) :=
  (div_ne_zero (left_ne_zero_of_mul_eq_one (chartSign_mul_self a ε))
    (embedding_equation_ne_zero hF hS hℓ)).isUnit

variable (c a ε) in
/-- The logarithmic frame `θ = ρ ν / B` of the rational line. -/
def logBasis : Basis Unit (LogField κ c) (RationalLine κ c) :=
  (ordinaryBasis c a ε).isUnitSMul fun _ => frameFactor_isUnit (c := c) (a := a) (ε := ε) hF hS hℓ

theorem logBasis_apply (i : Unit) : logBasis c a ε hF hS hℓ i = rationalFrame c a ε F := by
  rw [logBasis, Basis.isUnitSMul_apply, ordinaryBasis_apply, rationalFrame]

theorem chartUnit_field [Nonempty W] (hW : W ≤ chartOpen c a ε) (hW' : W ≤ chartOpen c b δ)
    (n : ℤ) :
    algebraMap Γ((compactProduct κ c).left, W) (LogField κ c)
        (((chartSec_agree hW hW').unit ^ n : Γ((compactProduct κ c).left, W)ˣ)) =
      logChartEmbedding c a ε (logBaseVar a J b) ^ n := by
  let f : Γ((compactProduct κ c).left, W) →+* LogField κ c := algebraMap _ _
  have h0 : f (chartSec_agree hW hW').unit = logChartEmbedding c a ε (logBaseVar a J b) := by
    rw [ChartAgree.unit_val]
    exact chartSec_field hW _
  change ((Units.map f.toMonoidHom ((chartSec_agree hW hW').unit ^ n) : (LogField κ c)ˣ) :
    LogField κ c) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact congrArg (· ^ n) h0

theorem chartOpen_nonempty : Nonempty (chartOpen c a ε) :=
  ⟨⟨_, _, compactSpecChart_generic c a ε⟩⟩

variable (c) in
/-- The logarithmic frames of all charts, with their rational forms. -/
def logFrames : RationalFrames (compactProduct κ c).left (logCanonicalSheaf c hF)
    (Fin (κ + 1) × (J → Bool)) (RationalLine κ c) where
  U i := chartOpen c i.1 i.2
  cover x := let ⟨a, ε, hx⟩ := compactSpecChart_cover c x; ⟨(a, ε), hx⟩
  nonempty _ := chartOpen_nonempty
  e i := logFrameSection c i.1 i.2 hF hS hℓ
  frame _ := logFrameSection_isFrame hF hS hℓ
  b i := logBasis c i.1 i.2 hF hS hℓ
  change i j W _ hi hj := ⟨_, logFrameSection_change hF hS hℓ hi hj, by
    rw [logBasis_apply, logBasis_apply, chartUnit_field]
    exact rationalFrame_change hF⟩

/-! ### Rational values of global sections -/

/-- Sections of a sheaf of modules over a complex scheme as a complex vector space. -/
abbrev sectionsModule {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (M : X.Modules) (U : X.Opens) :
    Module ℂ Γ(M, U) := Module.compHom _ (algebraMap ℂ Γ(X, U))

attribute [local instance] sectionsModule

theorem const_field (W : (compactProduct κ c).left.Opens) [Nonempty W] (r : ℂ) :
    algebraMap Γ((compactProduct κ c).left, W) (LogField κ c) (algebraMap ℂ _ r) =
      algebraMap ℂ (LogField κ c) r := by
  have := chartOpen_nonempty (κ := κ) (c := c) (a := 0) (ε := fun _ => false)
  have := nonempty_inf W (chartOpen c 0 fun _ => false)
  rw [← algebraMap_res (inf_le_left : W ⊓ chartOpen c 0 (fun _ => false) ≤ W),
    complexSections_res, ← chartSec_const inf_le_right, chartSec_field, logChartEmbedding_C]

theorem field_tower (W : (compactProduct κ c).left.Opens) [Nonempty W] :
    IsScalarTower ℂ Γ((compactProduct κ c).left, W) (LogField κ c) :=
  .of_algebraMap_eq fun r => (const_field W r).symm

instance topOpen_nonempty : Nonempty (⊤ : (compactProduct κ c).left.Opens) :=
  ⟨⟨genericPoint _, trivial⟩⟩

variable (c) in
/-- The rational tensor of a section of `ω(E)^⊗ j` over a nonempty open set. -/
def logRational (j : ℕ) (W : (compactProduct κ c).left.Opens) [Nonempty W] :
    Γ(sheafPow (logCanonicalSheaf c hF) j, W) →ₗ[ℂ] ⨂[LogField κ c]^j (RationalLine κ c) :=
  { ((logFrames c hF hS hℓ).pow j).rational W with
    map_smul' := fun r s => by
      refine (((logFrames c hF hS hℓ).pow j).rational W).map_smulₛₗ (algebraMap ℂ _ r) s |>.trans ?_
      rw [const_field]
      exact algebraMap_smul _ r _ }

theorem logRational_apply (j : ℕ) [Nonempty W] (s) :
    logRational c hF hS hℓ j W s = ((logFrames c hF hS hℓ).pow j).rational W s := rfl

/-- Sections of every tensor power of the logarithmic canonical sheaf inject into the tensor power
of the rational line. -/
theorem logRational_injective (j : ℕ) [Nonempty W] :
    Function.Injective (logRational c hF hS hℓ j W) :=
  ((logFrames c hF hS hℓ).pow j).rational_injective W

theorem logRational_res (j : ℕ) {W' : (compactProduct κ c).left.Opens} [Nonempty W] [Nonempty W']
    (h : W' ≤ W) (s) :
    logRational c hF hS hℓ j W' (modRes h s) = logRational c hF hS hℓ j W s :=
  ((logFrames c hF hS hℓ).pow j).rational_res h s

theorem logRational_mul {i j : ℕ} [Nonempty W] (s : Γ(sheafPow (logCanonicalSheaf c hF) i, W))
    (t : Γ(sheafPow (logCanonicalSheaf c hF) j, W)) :
    logRational c hF hS hℓ (i + j) W (powMul s t) =
      logRational c hF hS hℓ i W s ₜ* logRational c hF hS hℓ j W t :=
  (logFrames c hF hS hℓ).rational_powMul s t

theorem logRational_zero [Nonempty W] (r : Γ((compactProduct κ c).left, W)) :
    logRational c hF hS hℓ 0 W (structureSection r) =
      TensorPower.algebraMap₀ (algebraMap _ (LogField κ c) r) :=
  (logFrames c hF hS hℓ).rational_structureSection r

/-! ### The condition on the coefficients -/

private theorem mem_range_sign {R K : Type*} [CommRing R] [Field K] (f : R →+* K) {s : R} {k : K}
    (hs : s * s = 1) : f s * k ∈ Set.range f ↔ k ∈ Set.range f := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨s * r, by rw [map_mul, hr, ← mul_assoc, ← map_mul, hs, map_one, one_mul]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨s * r, map_mul _ _ _⟩

/-- The coefficients in the ordinary and in the logarithmic frame. -/
theorem equation_mul_tensorCoeff (j : ℕ) (t : ⨂[LogField κ c]^j (RationalLine κ c)) :
    logChartEmbedding c a ε (compactEquation a J F) ^ j * tensorCoeff (ordinaryBasis c a ε) j t =
      chartSign a ε ^ j * tensorCoeff (logBasis c a ε hF hS hℓ) j t := by
  have h : logBasis c a ε hF hS hℓ default =
      (chartSign a ε / logChartEmbedding c a ε (compactEquation a J F)) •
        ordinaryBasis c a ε default := by
    rw [logBasis_apply, ordinaryBasis_apply, rationalFrame]
  rw [tensorCoeff_change_of_smul _ _ h, ← mul_assoc, ← mul_pow,
    mul_div_cancel₀ _ (embedding_equation_ne_zero hF hS hℓ)]

private theorem equation_mem_range (j : ℕ) (t : ⨂[LogField κ c]^j (RationalLine κ c))
    {R : Type} [CommRing R] (f : R →+* LogField κ c) (g : ℂ →+* R) :
    logChartEmbedding c a ε (compactEquation a J F) ^ j * tensorCoeff (ordinaryBasis c a ε) j t ∈
      Set.range f ↔ tensorCoeff (logBasis c a ε hF hS hℓ) j t ∈ Set.range f := by
  have h : f (g (chartSign a ε ^ j)) = chartSign a ε ^ j := by
    rw [map_pow, map_pow]
    exact congrArg (· ^ j) (chartSign_map (f.comp g) a ε)
  rw [equation_mul_tensorCoeff hF hS hℓ, ← h]
  exact mem_range_sign f (by rw [← map_mul, ← mul_pow, chartSign_mul_self, one_pow, map_one])

/-- On an open subset of a chart, a rational tensor `z ν^⊗ j` is a section exactly when `B ^ j z` is
regular. -/
theorem mem_range_logRational_iff (j : ℕ) [Nonempty W] (hW : W ≤ chartOpen c a ε)
    (t : ⨂[LogField κ c]^j (RationalLine κ c)) :
    t ∈ Set.range (logRational c hF hS hℓ j W) ↔
      logChartEmbedding c a ε (compactEquation a J F) ^ j *
        tensorCoeff (ordinaryBasis c a ε) j t ∈
          Set.range (algebraMap Γ((compactProduct κ c).left, W) (LogField κ c)) := by
  rw [equation_mem_range hF hS hℓ j t (algebraMap _ _) (algebraMap ℂ _)]
  exact (((logFrames c hF hS hℓ).pow j).mem_range_iff (fun _ : Unit => W) (fun _ => (a, ε))
    (fun _ => le_rfl) (fun _ => hW) (fun _ hx => ⟨(), hx⟩) t).trans
    ⟨fun h => h (), fun h _ => h⟩

/-- The functions on a chart are the elements of the chart ring. -/
theorem range_chartEmbedding :
    Set.range (algebraMap Γ((compactProduct κ c).left, chartOpen c a ε) (LogField κ c)
      (self := haveI := chartOpen_nonempty (c := c) (a := a) (ε := ε); inferInstance)) =
      Set.range (logChartEmbedding c a ε) := by
  have := chartOpen_nonempty (c := c) (a := a) (ε := ε)
  ext k
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, rfl⟩ := (chartSec_bijective (c := c) (a := a) (ε := ε) le_rfl).2 r
    exact ⟨p, (chartSec_field le_rfl p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, chartSec_field le_rfl p⟩

private theorem mem_range_top (j : ℕ) (t : ⨂[LogField κ c]^j (RationalLine κ c)) :
    t ∈ Set.range (logRational c hF hS hℓ j ⊤) ↔ ∀ (a : Fin (κ + 1)) (ε : J → Bool),
      tensorCoeff (logBasis c a ε hF hS hℓ) j t ∈ Set.range (logChartEmbedding c a ε) := by
  have (i : Fin (κ + 1) × (J → Bool)) : Nonempty (chartOpen c i.1 i.2) := chartOpen_nonempty
  have hr := ((logFrames c hF hS hℓ).pow j).mem_range_iff (O := ⊤)
    (fun i : Fin (κ + 1) × (J → Bool) => chartOpen c i.1 i.2) (fun i => i)
    (fun _ => le_top) (fun _ => le_rfl)
    (fun x _ => let ⟨a, ε, hx⟩ := compactSpecChart_cover c x; ⟨(a, ε), hx⟩) t
  refine Iff.trans hr ?_
  constructor
  · intro h a ε
    rw [← range_chartEmbedding]
    exact h (a, ε)
  · intro h i
    have := h i.1 i.2
    rw [← range_chartEmbedding] at this
    exact this

/-- A rational tensor is a global section of `ω(E)^⊗ j` exactly when, for every chart, its
coefficient `z` in the ordinary frame satisfies `B ^ j z ∈ A`. -/
theorem mem_range_logRational_top_iff (j : ℕ) (t : ⨂[LogField κ c]^j (RationalLine κ c)) :
    t ∈ Set.range (logRational c hF hS hℓ j ⊤) ↔ ∀ (a : Fin (κ + 1)) (ε : J → Bool),
      logChartEmbedding c a ε (compactEquation a J F) ^ j *
        tensorCoeff (ordinaryBasis c a ε) j t ∈ Set.range (logChartEmbedding c a ε) := by
  rw [mem_range_top]
  exact forall_congr' fun a => forall_congr' fun ε =>
    (equation_mem_range hF hS hℓ j t (logChartEmbedding c a ε) C).symm

/-! ### The coefficients of a global section -/

theorem exists_logCoeff (j : ℕ) (a : Fin (κ + 1)) (ε : J → Bool)
    (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    ∃ h : LogChartRing a J, logChartEmbedding c a ε h =
      tensorCoeff (logBasis c a ε hF hS hℓ) j (logRational c hF hS hℓ j ⊤ s) :=
  (mem_range_top hF hS hℓ j _).mp ⟨s, rfl⟩ a ε

variable (c a ε) in
/-- The element of the chart ring underlying `logCoeff`. -/
def logCoeffValue (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) : LogChartRing a J :=
  (exists_logCoeff hF hS hℓ j a ε s).choose

theorem logCoeffValue_spec (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeffValue c a ε hF hS hℓ j s) =
      tensorCoeff (logBasis c a ε hF hS hℓ) j (logRational c hF hS hℓ j ⊤ s) :=
  (exists_logCoeff hF hS hℓ j a ε s).choose_spec

variable (c a ε) in
/-- The coefficient in `θ^⊗ j` of a global section, as an element of the chart ring. -/
def logCoeff (j : ℕ) : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤) →ₗ[ℂ] LogChartRing a J where
  toFun := logCoeffValue c a ε hF hS hℓ j
  map_add' s t := logChartEmbedding_injective c a ε (by
    rw [map_add, logCoeffValue_spec, logCoeffValue_spec, logCoeffValue_spec, map_add, map_add])
  map_smul' r s := logChartEmbedding_injective c a ε (by
    rw [logCoeffValue_spec, RingHom.id_apply, smul_eq_C_mul, map_mul, logCoeffValue_spec,
      logChartEmbedding_C, map_smul, ← algebraMap_smul (LogField κ c) r, map_smul, smul_eq_mul])

theorem logCoeff_spec (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) =
      tensorCoeff (logBasis c a ε hF hS hℓ) j (logRational c hF hS hℓ j ⊤ s) :=
  logCoeffValue_spec hF hS hℓ j s

theorem logRational_eq (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logRational c hF hS hℓ j ⊤ s = logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) •
      PiTensorProduct.tprod (LogField κ c) fun _ : Fin j => rationalFrame c a ε F := by
  rw [logCoeff_spec]
  have h := tensorCoeff_smul_frame (logBasis c a ε hF hS hℓ) j (logRational c hF hS hℓ j ⊤ s)
  rw [logBasis_apply] at h
  exact h.symm

/-- A global section is recovered on every chart from its coefficient. -/
theorem logCoeff_smul (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    chartSec (le_refl (chartOpen c a ε)) (logCoeff c a ε hF hS hℓ j s) •
      powSection (logFrameSection c a ε hF hS hℓ) j =
      modRes (le_top : chartOpen c a ε ≤ ⊤) s := by
  have := chartOpen_nonempty (c := c) (a := a) (ε := ε)
  apply logRational_injective hF hS hℓ j
  rw [logRational_res hF hS hℓ j le_top s, logRational_eq (a := a) (ε := ε) hF hS hℓ]
  refine (((logFrames c hF hS hℓ).pow j).rational (chartOpen c a ε)).map_smulₛₗ _ _ |>.trans ?_
  have h := ((logFrames c hF hS hℓ).pow j).rational_eq (i := (a, ε)) (O := chartOpen c a ε)
    (W := chartOpen c a ε) (r := 1) le_rfl le_rfl
    (s := powSection (logFrameSection c a ε hF hS hℓ) j) (one_smul _ _)
  rw [map_one, one_smul] at h
  refine congrArg₂ (· • ·) (chartSec_field le_rfl _) (h.trans ?_)
  refine (tensorBasis_apply (logBasis c a ε hF hS hℓ) j ()).trans ?_
  rw [logBasis_apply]

/-- The coefficients of a global section change by the power `j (ℓ - (κ + 1))` of the base ratio. -/
theorem logCoeff_change (j : ℕ) (s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logChartEmbedding c a ε (logCoeff c a ε hF hS hℓ j s) =
      (logChartEmbedding c a ε (logBaseVar a J b) ^ ((ℓ : ℤ) - (κ + 1 : ℕ))) ^ j *
        logChartEmbedding c b δ (logCoeff c b δ hF hS hℓ j s) := by
  rw [logCoeff_spec, logCoeff_spec]
  refine tensorCoeff_change_of_smul _ _ ?_ j _
  rw [logBasis_apply, logBasis_apply]
  exact rationalFrame_change hF

theorem logCoeff_mul {i j : ℕ} (s : Γ(sheafPow (logCanonicalSheaf c hF) i, ⊤))
    (t : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤)) :
    logCoeff c a ε hF hS hℓ (i + j) (powMul s t) =
      logCoeff c a ε hF hS hℓ i s * logCoeff c a ε hF hS hℓ j t :=
  logChartEmbedding_injective c a ε (by
    rw [map_mul, logCoeff_spec, logCoeff_spec, logCoeff_spec, logRational_mul, tensorCoeff_mul])

theorem logCoeff_one : logCoeff c a ε hF hS hℓ 0 (structureSection 1) = 1 :=
  logChartEmbedding_injective c a ε (by
    refine (logCoeff_spec hF hS hℓ 0 _).trans ?_
    refine (congrArg _ (logRational_zero hF hS hℓ 1)).trans ?_
    rw [tensorCoeff_algebraMap₀, map_one, map_one])

/-- A family of elements of the chart ring with the transition functions of `θ^⊗ j` comes from a
unique global section. -/
theorem existsUnique_section (j : ℕ) (h : ∀ a : Fin (κ + 1), (J → Bool) → LogChartRing a J)
    (hh : ∀ a ε b δ, logChartEmbedding c a ε (h a ε) =
      (logChartEmbedding c a ε (logBaseVar a J b) ^ ((ℓ : ℤ) - (κ + 1 : ℕ))) ^ j *
        logChartEmbedding c b δ (h b δ)) :
    ∃! s : Γ(sheafPow (logCanonicalSheaf c hF) j, ⊤),
      ∀ a ε, logCoeff c a ε hF hS hℓ j s = h a ε := by
  let b₀ : Fin (κ + 1) := 0
  let δ₀ : J → Bool := fun _ => false
  let t := (tensorCoeff (logBasis c b₀ δ₀ hF hS hℓ) j).symm (logChartEmbedding c b₀ δ₀ (h b₀ δ₀))
  have ht (a : Fin (κ + 1)) (ε : J → Bool) :
      tensorCoeff (logBasis c a ε hF hS hℓ) j t = logChartEmbedding c a ε (h a ε) := by
    rw [hh a ε b₀ δ₀, tensorCoeff_change_of_smul (logBasis c a ε hF hS hℓ)
      (logBasis c b₀ δ₀ hF hS hℓ) (by
        rw [logBasis_apply, logBasis_apply]
        exact rationalFrame_change hF) j t, LinearEquiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := (mem_range_top hF hS hℓ j t).mpr fun a ε => ⟨h a ε, (ht a ε).symm⟩
  refine ⟨s, fun a ε => logChartEmbedding_injective c a ε (by rw [logCoeff_spec, hs, ht]),
    fun s' hs' => logRational_injective hF hS hℓ j ?_⟩
  rw [hs, logRational_eq (a := b₀) (ε := δ₀) hF hS hℓ, hs']
  refine ((tensorCoeff_symm_apply _ _ _).trans ?_).symm
  rw [logBasis_apply]

/-! ### Comparison with differentials and functionals -/

section Comparison

variable {V W : (compactProduct κ c).left.Opens}

/-- Restriction of top forms to a smaller open set does not change the rational form. -/
theorem topRestrict_topFormRes [Nonempty V] [Nonempty W] (h : V ≤ W) (N : ℕ)
    (ω : ⋀[Γ((compactProduct κ c).left, W)]^N Ω[Γ((compactProduct κ c).left, W)⁄ℂ]) :
    (have := field_tower V
     topRestrict ℂ Γ((compactProduct κ c).left, V) (LogField κ c) N (topFormRes N h ω)) =
      (have := field_tower W
       topRestrict ℂ Γ((compactProduct κ c).left, W) (LogField κ c) N ω) := by
  let := resAlgebra h
  have := resAlgebra_tower h
  have := field_tower V
  have := field_tower W
  have : IsScalarTower Γ((compactProduct κ c).left, W) Γ((compactProduct κ c).left, V)
    (LogField κ c) := .of_algebraMap_eq fun r => (algebraMap_res h r).symm
  exact topRestrict_trans ℂ _ _ N (LogField κ c) ω

/-- The section `r ν ⊗ q B⁻¹` has the rational element `r q ν / B`. -/
theorem rational_chart_tmul [Nonempty V] (hV : V ≤ chartOpen c a ε)
    (r q : Γ((compactProduct κ c).left, V)) :
    (logFrames c hF hS hℓ).rational V
        (tmulSection (sheafSection (topFormSection (r • chartForm hV)))
          (sheafSection (idealDualSection
            (q • (chartEquation_isEquation hF hS hℓ hV).inverse)))) =
      (algebraMap _ (LogField κ c) r * algebraMap _ (LogField κ c) q *
        (logChartEmbedding c a ε (compactEquation a J F))⁻¹) • rationalForm c a ε := by
  let f : Γ((compactProduct κ c).left, V) →+* LogField κ c := algebraMap _ _
  let ρ : Γ((compactProduct κ c).left, V) := signUnit a ε V
  have hρ : ρ * ρ = 1 := (map_mul (algebraMap ℂ _) _ _).symm.trans
    ((congrArg (algebraMap ℂ _) (chartSign_mul_self a ε)).trans (map_one _))
  have hfρ : f ρ = chartSign a ε := chartSign_map (f.comp (algebraMap ℂ _)) a ε
  have hs : (r * q * ρ) • modRes hV (logFrameSection c a ε hF hS hℓ) =
      tmulSection (sheafSection (topFormSection (r • chartForm hV)))
        (sheafSection (idealDualSection
          (q • (chartEquation_isEquation hF hS hℓ hV).inverse))) := by
    rw [logFrameSection_res hF hS hℓ hV, ← smul_topFormSection, sheafSection_smul,
      ← smul_idealDualSection, sheafSection_smul, smul_tmulSection, tmulSection_smul, ← mul_smul]
    refine (mul_smul (r * q * ρ) ρ _).symm.trans ?_
    rw [mul_assoc, hρ, mul_one]
  have hsign : (chartSign a ε : LogField κ c) * chartSign a ε = 1 := chartSign_mul_self a ε
  have h := (logFrames c hF hS hℓ).rational_eq (i := (a, ε)) le_rfl hV
    (hs.trans (congr($((logCanonicalSheaf c hF).presheaf.map_id (op V)) _)).symm)
  refine h.trans ?_
  change f (r * q * ρ) • logBasis c a ε hF hS hℓ () = _
  rw [logBasis_apply, rationalFrame, smul_smul, map_mul, map_mul, hfρ]
  congr 1
  rw [div_eq_mul_inv]
  linear_combination
    (f r * f q * (logChartEmbedding c a ε (compactEquation a J F))⁻¹) * hsign

/-- A functional on the boundary ideal is evaluated in the function field through its coefficient
with respect to the inverse equation. -/
theorem idealDual_field (W : (compactProduct κ c).left.affineOpens) [Nonempty W.1] [Nonempty V]
    (hVW : V ≤ W.1) (hV : V ≤ chartOpen c a ε) (hA : IsAffineOpen V)
    (φ : idealDual (atlasBoundary c hF) W.1) (x : (atlasBoundary c hF).ideal W)
    (q : Γ((compactProduct κ c).left, V))
    (hq : q • (chartEquation_isEquation hF hS hℓ hV).inverse = idealDualRes hVW φ) :
    algebraMap _ (LogField κ c) (φ.1 ⟨W, le_rfl⟩ x) =
      algebraMap _ (LogField κ c) q * (logChartEmbedding c a ε (compactEquation a J F))⁻¹ *
        algebraMap _ (LogField κ c) x.1 := by
  have hE := chartEquation_isEquation (c := c) (a := a) (ε := ε) hF hS hℓ hV
  let f : Γ((compactProduct κ c).left, V) →+* LogField κ c := algebraMap _ _
  obtain ⟨z, hz⟩ := hE.exists_coeff ⟨⟨V, hA⟩, le_rfl⟩ (idealRes _ hVW x)
  have hx : algebraMap _ (LogField κ c) x.1 =
      f z * logChartEmbedding c a ε (compactEquation a J F) := by
    refine (algebraMap_res hVW x.1).symm.trans ?_
    refine (congrArg f (congrArg Subtype.val hz).symm).trans ?_
    refine (map_mul f _ _).trans (congrArg (f z * ·) ?_)
    exact (algebraMap_res le_rfl _).trans (chartSec_field hV _)
  have h₁ : φ.1 ⟨⟨V, hA⟩, hVW⟩ (idealRes _ hVW x) = q * z := by
    change (idealDualRes hVW φ).1 ⟨⟨V, hA⟩, le_rfl⟩ _ = _
    rw [← hq, ← hz]
    refine (congrArg (_ * ·) (hE.inverse_smul_gen ⟨⟨V, hA⟩, le_rfl⟩ z)).trans ?_
    exact congrArg (· * z) (congr($((compactProduct κ c).left.presheaf.map_id (op V)) q))
  have hφ : algebraMap _ (LogField κ c) (φ.1 ⟨W, le_rfl⟩ x) = f q * f z := by
    refine (algebraMap_res hVW _).symm.trans ?_
    refine (congrArg f ((φ.2.2 ⟨W, le_rfl⟩ ⟨⟨V, hA⟩, hVW⟩ hVW x).symm.trans h₁)).trans ?_
    exact map_mul f _ _
  rw [hx, hφ, mul_comm (f z), mul_assoc,
    inv_mul_cancel_left₀ (embedding_equation_ne_zero hF hS hℓ)]

private theorem rational_tmul_chart (W : (compactProduct κ c).left.affineOpens) [Nonempty W.1]
    [Nonempty V] (hVW : V ≤ W.1) (hV : V ≤ chartOpen c a ε) (hA : IsAffineOpen V)
    (ω : ⋀[Γ((compactProduct κ c).left, W.1)]^(κ + Fintype.card J)
      Ω[Γ((compactProduct κ c).left, W.1)⁄ℂ])
    (φ : idealDual (atlasBoundary c hF) W.1) (x : (atlasBoundary c hF).ideal W)
    (r q : Γ((compactProduct κ c).left, V)) (hr : r • chartForm hV = topFormRes _ hVW ω)
    (hq : q • (chartEquation_isEquation hF hS hℓ hV).inverse = idealDualRes hVW φ) :
    algebraMap _ (LogField κ c) x.1 • (logFrames c hF hS hℓ).rational W.1
        (tmulSection (sheafSection (topFormSection ω)) (sheafSection (idealDualSection φ))) =
      algebraMap _ (LogField κ c) (φ.1 ⟨W, le_rfl⟩ x) •
        (have := field_tower W.1
         topRestrict ℂ Γ((compactProduct κ c).left, W.1) (LogField κ c) _ ω) := by
  have hs : modRes hVW (tmulSection (sheafSection (topFormSection ω))
      (sheafSection (idealDualSection φ))) =
      tmulSection (sheafSection (topFormSection (r • chartForm hV)))
        (sheafSection (idealDualSection
          (q • (chartEquation_isEquation hF hS hℓ hV).inverse))) := by
    refine (map_tmulSection hVW _ _).trans (congrArg₂ tmulSection ?_ ?_)
    · refine (modRes_sheafSection hVW _).trans ?_
      rw [preRes_topFormSection]
      exact congrArg (fun z => sheafSection (topFormSection z)) hr.symm
    · refine (modRes_sheafSection hVW _).trans ?_
      rw [preRes_idealDualSection]
      exact congrArg (fun z => sheafSection (idealDualSection z)) hq.symm
  have h₁ := ((logFrames c hF hS hℓ).rational_res hVW _).symm.trans
    ((congrArg _ hs).trans (rational_chart_tmul hF hS hℓ hV r q))
  have := sections_field_tower hV
  have h₂ : (have := field_tower W.1
      topRestrict ℂ Γ((compactProduct κ c).left, W.1) (LogField κ c) _ ω) =
      algebraMap _ (LogField κ c) r • rationalForm c a ε := by
    refine (topRestrict_topFormRes hVW _ ω).symm.trans ?_
    refine (congrArg (topRestrict ℂ _ (LogField κ c) _) hr.symm).trans ?_
    refine (map_smul (topRestrict ℂ _ (LogField κ c) _) r _).trans ?_
    exact (algebraMap_smul (LogField κ c) r _).symm.trans
      (congrArg (algebraMap _ (LogField κ c) r • ·) (topRestrict_chartForm hV))
  rw [h₁, h₂, idealDual_field hF hS hℓ W hVW hV hA φ x q hq, smul_smul, smul_smul]
  congr 1
  ring

/-- Every nonempty open set contains a nonempty principal open subset of a chart. -/
theorem exists_chartBasic_le (W : (compactProduct κ c).left.Opens) [Nonempty W] (a : Fin (κ + 1))
    (ε : J → Bool) : ∃ p, Nonempty (chartBasic c a ε p) ∧ chartBasic c a ε p ≤ W := by
  have := chartOpen_nonempty (c := c) (a := a) (ε := ε)
  obtain ⟨y⟩ := nonempty_inf W (chartOpen c a ε)
  obtain ⟨p, hyp, hp⟩ := exists_chartBasic (inf_le_right : W ⊓ chartOpen c a ε ≤ _) y.2
  exact ⟨p, ⟨⟨y.1, hyp⟩⟩, hp.trans inf_le_left⟩

theorem chartBasic_isAffineOpen (p : LogChartRing a J) : IsAffineOpen (chartBasic c a ε p) :=
  (show IsAffineOpen (chartOpen c a ε) from isAffineOpen_opensRange _).basicOpen _

/-- The rational element of `ω ⊗ φ`, for a top form `ω` and a functional `φ` on the boundary ideal
over an affine open set, is `φ(x) ω / x` for every nonzero `x` in the ideal. -/
theorem rational_tmul (W : (compactProduct κ c).left.affineOpens) [Nonempty W.1]
    (ω : ⋀[Γ((compactProduct κ c).left, W.1)]^(κ + Fintype.card J)
      Ω[Γ((compactProduct κ c).left, W.1)⁄ℂ])
    (φ : idealDual (atlasBoundary c hF) W.1) (x : (atlasBoundary c hF).ideal W) :
    algebraMap _ (LogField κ c) x.1 • (logFrames c hF hS hℓ).rational W.1
        (tmulSection (sheafSection (topFormSection ω)) (sheafSection (idealDualSection φ))) =
      algebraMap _ (LogField κ c) (φ.1 ⟨W, le_rfl⟩ x) •
        (have := field_tower W.1
         topRestrict ℂ Γ((compactProduct κ c).left, W.1) (LogField κ c) _ ω) := by
  obtain ⟨p, hn, hVW⟩ := exists_chartBasic_le (c := c) W.1 0 fun _ => false
  have hV := chartBasic_le (c := c) (ε := fun _ => false) p
  have hr : ∃ r : Γ((compactProduct κ c).left, chartBasic c 0 (fun _ => false) p),
      r • chartForm hV = topFormRes _ hVW ω := (chartForm_bijective p).2 _
  have hq : ∃ q : Γ((compactProduct κ c).left, chartBasic c 0 (fun _ => false) p),
      q • (chartEquation_isEquation hF hS hℓ hV).inverse = idealDualRes hVW φ := 
    ((chartEquation_isEquation hF hS hℓ hV).inverse_bijective (chartBasic_isAffineOpen p)).2 _
  obtain ⟨r, hr⟩ := hr
  obtain ⟨q, hq⟩ := hq
  exact rational_tmul_chart hF hS hℓ W hVW hV (chartBasic_isAffineOpen p) ω φ x r q hr hq

end Comparison

end Logarithmic

end LaurentCancellation
