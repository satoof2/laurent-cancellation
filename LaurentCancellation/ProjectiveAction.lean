module

public import LaurentCancellation.WholeFrames
public import LaurentCancellation.VeroneseLinear
public import LaurentCancellation.LineExtension
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Ring

/-!
# The action of invertible matrices on projective space

An invertible matrix `M` acts on `ℙ^κ_ℂ` by `v ↦ M v`. On coordinate rings this is the graded
substitution `x i ↦ ∑ j, M i j * x j`, where the rows are the linear forms `rowForm` of
`VeroneseLinear`. Products of matrices act as composites with the right factor first, the inverse
matrix gives the inverse, and the action is over `Spec ℂ`.

If a point with column `(x i / x a)_i` is sent to a point with column `(y i / y b)_i`, then
`M (x i / x a)_i = u • (y i / y b)_i` for the unit `u = (M x)_b / x a`. This describes the action on
the tautological line `𝒪(-1)`.

If the preimage of an open subset is the same open subset, the automorphism restricts to it. For
`D₊(F)` and every integer `c`, multiplication of the coordinate by `u ^ (-c)` gives an automorphism
of the total space of `𝒪(c)` over the restricted automorphism `a`, hence `a^* 𝒪(c) ≅ 𝒪(c)`, also
after removing the zero section. That `D₊(F)` is preserved is a hypothesis here.
-/

@[expose] public section

noncomputable section

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
open scoped Graded

attribute [local instance] MvPolynomial.gradedAlgebra

variable {κ : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ
local notation "x" => (MvPolynomial.X : Fin (κ + 1) → MvPolynomial (Fin (κ + 1)) ℂ)
local notation "Mat" => Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℂ

/-! ### Linear substitutions -/

theorem rowForm_mem (M : Mat) (i : Fin (κ + 1)) : VeroneseLinear.rowForm M i ∈ 𝒜 1 :=
  Submodule.sum_mem _ fun j _ => by
    have h := (MvPolynomial.isHomogeneous_C (Fin (κ + 1)) (M i j)).mul
      (MvPolynomial.isHomogeneous_X ℂ j)
    rwa [zero_add] at h

/-- The graded substitution `x i ↦ ∑ j, M i j * x j`. -/
def linearSubst (M : Mat) : 𝒜 →+*ᵍ 𝒜 where
  toRingHom := (MvPolynomial.aeval (VeroneseLinear.rowForm M)).toRingHom
  map_mem {i p} hp := by
    have h := MvPolynomial.IsHomogeneous.aeval hp (VeroneseLinear.rowForm M) (rowForm_mem M)
    rwa [one_mul] at h

theorem linearSubst_apply (M : Mat) (p : MvPolynomial (Fin (κ + 1)) ℂ) :
    linearSubst M p = MvPolynomial.aeval (VeroneseLinear.rowForm M) p := rfl

@[simp] theorem linearSubst_X (M : Mat) (i : Fin (κ + 1)) :
    linearSubst M (x i) = VeroneseLinear.rowForm M i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem linearSubst_C (M : Mat) (r : ℂ) :
    linearSubst M (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

theorem linearSubst_one : linearSubst (1 : Mat) = .id 𝒜 := by
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    exact linearSubst_C 1 r
  · intro i
    refine (linearSubst_X 1 i).trans ?_
    simp [VeroneseLinear.rowForm, Matrix.one_apply]

/-- Substitution reverses products of matrices. -/
theorem linearSubst_mul (M N : Mat) :
    linearSubst (M * N) = (linearSubst N).comp (linearSubst M) := by
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    change linearSubst (M * N) (MvPolynomial.C r) =
      linearSubst N (linearSubst M (MvPolynomial.C r))
    simp
  · intro i
    change linearSubst (M * N) (x i) = linearSubst N (linearSubst M (x i))
    rw [linearSubst_X, linearSubst_X]
    simp only [VeroneseLinear.rowForm, map_sum, map_mul, linearSubst_C, linearSubst_X,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- An invertible substitution does not shrink the irrelevant ideal. -/
theorem irrelevant_le_map_linearSubst (g : GL (Fin (κ + 1)) ℂ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant 𝒜).map (linearSubst g.val) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi p hp
  have hq : linearSubst g⁻¹.val p ∈ 𝒜 i := (linearSubst g⁻¹.val).map_mem hp
  have e : linearSubst g.val (linearSubst g⁻¹.val p) = p := by
    rw [← GradedRingHom.comp_apply, ← linearSubst_mul, Units.inv_mul, linearSubst_one]
    rfl
  rw [← e]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi hq)

/-! ### The automorphism of projective space -/

/-- The morphism `v ↦ M v` of projective space. -/
def projHom (g : GL (Fin (κ + 1)) ℂ) : projSpace κ ⟶ projSpace κ :=
  Proj.map (linearSubst g.val) (irrelevant_le_map_linearSubst g)

theorem projMap_congr {f f' : 𝒜 →+*ᵍ 𝒜} (e : f = f')
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hf' : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f') :
    Proj.map f hf = Proj.map f' hf' := by
  subst e
  rfl

@[simp] theorem projHom_one : projHom (1 : GL (Fin (κ + 1)) ℂ) = 𝟙 (projSpace κ) :=
  (projMap_congr linearSubst_one _ (by simp)).trans Proj.map_id

/-- Matrix products act as composites, the right factor first. -/
theorem projHom_mul (g h : GL (Fin (κ + 1)) ℂ) : projHom (g * h) = projHom h ≫ projHom g :=
  (projMap_congr (linearSubst_mul g.val h.val) _ (HomogeneousIdeal.irrelevant_le_map_comp
    (irrelevant_le_map_linearSubst g) (irrelevant_le_map_linearSubst h))).trans
    (Proj.map_comp _ _ _ _)

/-- The automorphism `v ↦ M v` of projective space; its inverse is given by the inverse matrix. -/
def projAut (g : GL (Fin (κ + 1)) ℂ) : projSpace κ ≅ projSpace κ where
  hom := projHom g
  inv := projHom g⁻¹
  hom_inv_id := by rw [← projHom_mul, inv_mul_cancel, projHom_one]
  inv_hom_id := by rw [← projHom_mul, mul_inv_cancel, projHom_one]

@[simp] theorem projAut_hom (g : GL (Fin (κ + 1)) ℂ) : (projAut g).hom = projHom g := rfl

@[simp] theorem projAut_inv (g : GL (Fin (κ + 1)) ℂ) : (projAut g).inv = projHom g⁻¹ := rfl

theorem projAut_one : projAut (1 : GL (Fin (κ + 1)) ℂ) = Iso.refl _ := Iso.ext projHom_one

theorem projAut_mul (g h : GL (Fin (κ + 1)) ℂ) : projAut (g * h) = projAut h ≪≫ projAut g :=
  Iso.ext (projHom_mul g h)

theorem projAut_symm (g : GL (Fin (κ + 1)) ℂ) : (projAut g).symm = projAut g⁻¹ :=
  Iso.ext rfl

instance (g : GL (Fin (κ + 1)) ℂ) : IsIso (projHom g) := (projAut g).isIso_hom

/-- The preimage of `D₊(F)` is `D₊` of the substituted polynomial. -/
theorem projHom_preimage_frameBase (g : GL (Fin (κ + 1)) ℂ) (F : MvPolynomial (Fin (κ + 1)) ℂ) :
    projHom g ⁻¹ᵁ frameBase F = frameBase (linearSubst g.val F) := rfl

theorem projHom_preimage_frameOpen (g : GL (Fin (κ + 1)) ℂ) (F : MvPolynomial (Fin (κ + 1)) ℂ)
    (b : Fin (κ + 1)) : projHom g ⁻¹ᵁ frameOpen F b =
      Proj.basicOpen 𝒜 (linearSubst g.val F * VeroneseLinear.rowForm g.val b) := by
  rw [← linearSubst_X, ← map_mul]
  rfl

/-! ### Evaluation of fractions -/

section Eval

variable {V : Scheme.{0}}

/-- Evaluation of degree zero fractions with denominator `t` along a morphism to `D₊(t)`. -/
def evalAway (φ : V ⟶ projSpace κ) (t : MvPolynomial (Fin (κ + 1)) ℂ)
    (h : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 t) : Away 𝒜 t →+* Γ(V, ⊤) :=
  (Proj.awayToSection 𝒜 t ≫ φ.appLE _ ⊤ h).hom

theorem evalAway_awayMap (φ : V ⟶ projSpace κ) {d : ℕ} {Y Z t : MvPolynomial (Fin (κ + 1)) ℂ}
    (ht : t ∈ 𝒜 d) (e : Y = Z * t) (h : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 Y)
    (h' : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 Z) (q : Away 𝒜 Z) :
    evalAway φ Y h (awayMap 𝒜 ht e q) = evalAway φ Z h' q := by
  have h₁ := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection 𝒜 ht e) q
  have h₂ := Scheme.Hom.map_appLE φ h (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨_, e⟩)).op
  change (φ.appLE _ ⊤ h).hom ((Proj.awayToSection 𝒜 Y).hom (awayMap 𝒜 ht e q)) =
    (φ.appLE _ ⊤ h').hom ((Proj.awayToSection 𝒜 Z).hom q)
  refine (congrArg (φ.appLE _ ⊤ h).hom h₁).trans ?_
  exact ConcreteCategory.congr_hom h₂ _

theorem evalAway_projHom (φ : V ⟶ projSpace κ) (g : GL (Fin (κ + 1)) ℂ) {d : ℕ}
    {t : MvPolynomial (Fin (κ + 1)) ℂ} (ht : t ∈ 𝒜 d)
    (h : ⊤ ≤ (φ ≫ projHom g) ⁻¹ᵁ Proj.basicOpen 𝒜 t)
    (h' : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (linearSubst g.val t)) (q : Away 𝒜 t) :
    evalAway (φ ≫ projHom g) t h q =
      evalAway φ (linearSubst g.val t) h' (Away.map (linearSubst g.val) t q) := by
  have key : Proj.awayToSection 𝒜 t ≫ (φ ≫ projHom g).appLE _ ⊤ h =
      CommRingCat.ofHom (Away.map (linearSubst g.val) t) ≫
        Proj.awayToSection 𝒜 (linearSubst g.val t) ≫ φ.appLE _ ⊤ h' := by
    have h₁ := Proj.awayToSection_comp_appLE (linearSubst g.val)
      (irrelevant_le_map_linearSubst g) ht
    have h₂ := Scheme.Hom.appLE_comp_appLE φ (projHom g) (Proj.basicOpen 𝒜 t)
      (Proj.basicOpen 𝒜 (linearSubst g.val t)) ⊤ le_rfl h'
    refine (congrArg (Proj.awayToSection 𝒜 t ≫ ·) h₂.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.appLE _ ⊤ h') h₁).trans ?_)
    exact Category.assoc _ _ _
  exact ConcreteCategory.congr_hom key q

theorem top_le_preimage {W : (projSpace κ).Opens} (ψ : V ⟶ W.toScheme) :
    ⊤ ≤ (ψ ≫ W.ι) ⁻¹ᵁ W := fun v _ => (ψ v).2

theorem topIso_inv_eq_appLE (W : (projSpace κ).Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ W.ι_preimage_self.ge := by
  rw [Scheme.Opens.ι_appLE]
  rfl

theorem appTop_fractionHom {W : (projSpace κ).Opens} {t : MvPolynomial (Fin (κ + 1)) ℂ}
    (h : W ≤ Proj.basicOpen 𝒜 t) (ψ : V ⟶ W.toScheme) (q : Away 𝒜 t) :
    ψ.appTop.hom (fractionHom h q) =
      evalAway (ψ ≫ W.ι) t (fun _ hv => h (top_le_preimage ψ hv)) q := by
  have key : (Proj.awayToSection 𝒜 t ≫ (projSpace κ).presheaf.map (homOfLE h).op ≫
      W.topIso.inv) ≫ ψ.appTop = Proj.awayToSection 𝒜 t ≫
        (ψ ≫ W.ι).appLE _ ⊤ (fun _ hv => h (top_le_preimage ψ hv)) := by
    have e' : ψ.appTop = ψ.appLE ⊤ ⊤ (show ⊤ ≤ ψ ⁻¹ᵁ ⊤ from fun _ _ => trivial) :=
      Scheme.Hom.app_eq_appLE ψ
    rw [Category.assoc, Category.assoc, topIso_inv_eq_appLE, e', Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.map_appLE]
  exact ConcreteCategory.congr_hom key q

end Eval

/-! ### Compatibility with the structure morphism -/

theorem away_map_constAway (g : GL (Fin (κ + 1)) ℂ) (t : MvPolynomial (Fin (κ + 1)) ℂ) (r : ℂ) :
    Away.map (linearSubst g.val) t (constAway t r) = constAway (linearSubst g.val t) r := by
  rw [ext_iff_val, constAway_val]
  change Localization.mk (linearSubst g.val (MvPolynomial.C r)) _ = _
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

theorem projHom_toSpecZero (g : GL (Fin (κ + 1)) ℂ) :
    projHom g ≫ Proj.toSpecZero 𝒜 = Proj.toSpecZero 𝒜 := by
  have key : ∀ (i : ℕ) (hi : 0 < i) (t : MvPolynomial (Fin (κ + 1)) ℂ) (ht : t ∈ 𝒜 i),
      Proj.awayι 𝒜 (linearSubst g.val t) ((linearSubst g.val).2 ht) hi ≫ projHom g ≫
        Proj.toSpecZero 𝒜 =
      Proj.awayι 𝒜 (linearSubst g.val t) ((linearSubst g.val).2 ht) hi ≫ Proj.toSpecZero 𝒜 := by
    intro i hi t ht
    rw [projHom, Proj.awayι_comp_map_assoc _ _ hi _ ht, Proj.awayι_toSpecZero,
      Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (RingHom.ext fun p => ?_)
    obtain ⟨r, rfl⟩ := (degreeZeroRingEquiv κ).symm.surjective p
    exact away_map_constAway g _ r
  exact (Proj.mapAffineOpenCover (linearSubst g.val)
    (irrelevant_le_map_linearSubst g)).openCover.hom_ext _ _ fun s =>
      key s.1 s.1.2 s.2 s.2.2

/-- The automorphism is a morphism over `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem projHom_toSpecComplex (g : GL (Fin (κ + 1)) ℂ) :
    projHom g ≫ projToSpecComplex κ = projToSpecComplex κ := by
  rw [projToSpecComplex, ← Category.assoc, projHom_toSpecZero]

/-! ### Constants and coordinate ratios -/

section Ratio

variable {V V' : Scheme.{0}} {ℓ m n : ℕ} {F G H : MvPolynomial (Fin (κ + 1)) ℂ}
  {a a' b b' c : Fin (κ + 1)}

theorem top_le_frameDen (ψ : V ⟶ (frameOpen F a).toScheme) :
    ⊤ ≤ (ψ ≫ (frameOpen F a).ι) ⁻¹ᵁ Proj.basicOpen 𝒜 (frameDen F a) := top_le_preimage ψ

/-- Constants do not depend on the denominator used to evaluate them. -/
theorem evalAway_constAway (φ : V ⟶ projSpace κ) {d e : ℕ} {s t : MvPolynomial (Fin (κ + 1)) ℂ}
    (hs : s ∈ 𝒜 d) (ht : t ∈ 𝒜 e) (h : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 s)
    (h' : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 t) (r : ℂ) :
    evalAway φ s h (constAway s r) = evalAway φ t h' (constAway t r) := by
  have hst : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (s * t) := by
    rw [Proj.basicOpen_mul]
    exact fun v hv => ⟨h hv, h' hv⟩
  rw [← evalAway_awayMap φ ht rfl hst h, ← evalAway_awayMap φ hs (mul_comm s t) hst h']
  exact congrArg _ ((awayMap_fromZeroRingHom 𝒜 ht rfl _).trans
    (awayMap_fromZeroRingHom 𝒜 hs (mul_comm s t) _).symm)

theorem constHom_eval (ψ : V ⟶ (frameOpen F a).toScheme) (r : ℂ) :
    constHom ψ r = evalAway (ψ ≫ (frameOpen F a).ι) (frameDen F a) (top_le_frameDen ψ)
      (constAway (frameDen F a) r) :=
  appTop_fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl ψ _

theorem pointCol_eval (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) (i : Fin (κ + 1)) :
    pointCol hF ψ i = evalAway (ψ ≫ (frameOpen F a).ι) (frameDen F a) (top_le_frameDen ψ)
      (normalizedCoord hF a i) :=
  appTop_fractionHom (W := frameOpen F a) (t := frameDen F a) le_rfl ψ _

theorem constHom_comp (χ : V' ⟶ V) (ψ : V ⟶ (frameOpen F a).toScheme) :
    constHom (χ ≫ ψ) = χ.appTop.hom.comp (constHom ψ) := by
  apply RingHom.ext
  intro r
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop χ ψ) _

/-- The column `M (x i / x a)_i`, i.e. the linear forms of the rows of `M` divided by `x a`. -/
def movedCol (g : GL (Fin (κ + 1)) ℂ) (hF : F ∈ 𝒜 ℓ) (ψ : V ⟶ (frameOpen F a).toScheme) :
    Fin (κ + 1) → Γ(V, ⊤) :=
  (g.val.map (constHom ψ)).mulVec (pointCol hF ψ)

theorem rowForm_num_mem (g : GL (Fin (κ + 1)) ℂ) (hF : F ∈ 𝒜 ℓ) (i : Fin (κ + 1)) :
    F * VeroneseLinear.rowForm g.val i ∈ 𝒜 (1 • (ℓ + 1)) := by
  rw [one_smul]
  exact SetLike.mul_mem_graded hF (rowForm_mem g.val i)

theorem movedCol_eval (g : GL (Fin (κ + 1)) ℂ) (hF : F ∈ 𝒜 ℓ)
    (ψ : V ⟶ (frameOpen F a).toScheme) (i : Fin (κ + 1)) :
    movedCol g hF ψ i = evalAway (ψ ≫ (frameOpen F a).ι) (frameDen F a) (top_le_frameDen ψ)
      (Away.mk 𝒜 (frameDen_mem hF a) 1 (F * VeroneseLinear.rowForm g.val i)
        (rowForm_num_mem g hF i)) := by
  have h : MvPolynomial.eval₂ (constAway (frameDen F a)) (normalizedCoord hF a)
      (VeroneseLinear.rowForm g.val i) = Away.mk 𝒜 (frameDen_mem hF a) 1
        (F * VeroneseLinear.rowForm g.val i) (rowForm_num_mem g hF i) := by
    rw [ext_iff_val, eval_normalizedCoord hF a (rowForm_mem g.val i), Away.val_mk, pow_one]
  rw [← h, ← MvPolynomial.coe_eval₂Hom, VeroneseLinear.rowForm, map_sum, map_sum]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', ← constHom_eval,
    ← pointCol_eval]
  rfl

/-- `ψ'` is the image of `ψ` under `v ↦ M v`, both read in standard charts. -/
abbrev Moved (g : GL (Fin (κ + 1)) ℂ) (ψ : V ⟶ (frameOpen F a).toScheme)
    (ψ' : V ⟶ (frameOpen G b).toScheme) : Prop :=
  (ψ ≫ (frameOpen F a).ι) ≫ projHom g = ψ' ≫ (frameOpen G b).ι

namespace Moved

variable {g h : GL (Fin (κ + 1)) ℂ} {ψ : V ⟶ (frameOpen F a).toScheme}
  {ψ' : V ⟶ (frameOpen G b).toScheme} {ψ'' : V ⟶ (frameOpen H c).toScheme}

theorem top_le (o : Moved g ψ ψ') : ⊤ ≤ (ψ ≫ (frameOpen F a).ι) ⁻¹ᵁ
    Proj.basicOpen 𝒜 (linearSubst g.val (frameDen G b)) := by
  have k := top_le_frameDen ψ'
  rw [← o] at k
  exact k

theorem top_le_mul (o : Moved g ψ ψ') : ⊤ ≤ (ψ ≫ (frameOpen F a).ι) ⁻¹ᵁ
    Proj.basicOpen 𝒜 (frameDen F a * linearSubst g.val (frameDen G b)) := by
  rw [Proj.basicOpen_mul]
  exact fun v hv => ⟨top_le_frameDen ψ hv, o.top_le hv⟩

theorem evalAway_eq (o : Moved g ψ ψ') (hG : G ∈ 𝒜 m) (q : Away 𝒜 (frameDen G b)) :
    evalAway (ψ' ≫ (frameOpen G b).ι) (frameDen G b) (top_le_frameDen ψ') q =
      evalAway (ψ ≫ (frameOpen F a).ι) (linearSubst g.val (frameDen G b)) o.top_le
        (Away.map (linearSubst g.val) _ q) := by
  rw [← evalAway_projHom _ g (frameDen_mem hG b) (by rw [o]; exact top_le_frameDen ψ')]
  congr 1
  simp only [o]

/-- The automorphism fixes constants. -/
theorem constHom_eq (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    constHom ψ' = constHom ψ := by
  apply RingHom.ext
  intro r
  rw [constHom_eval, constHom_eval, o.evalAway_eq hG, away_map_constAway]
  exact evalAway_constAway _ ((linearSubst g.val).map_mem (frameDen_mem hG b))
    (frameDen_mem hF a) _ _ r

/-- The action on coordinate ratios: `(M x)_i / x a = ((M x)_b / x a) * (y i / y b)`. -/
theorem movedCol_apply (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) (i : Fin (κ + 1)) :
    movedCol g hF ψ i = movedCol g hF ψ b * pointCol hG ψ' i := by
  have hs : linearSubst g.val (frameDen G b) ∈ 𝒜 (m + 1) :=
    (linearSubst g.val).map_mem (frameDen_mem hG b)
  rw [movedCol_eval, movedCol_eval, pointCol_eval, o.evalAway_eq hG,
    ← evalAway_awayMap _ hs rfl o.top_le_mul, ← evalAway_awayMap _ hs rfl o.top_le_mul,
    ← evalAway_awayMap _ (frameDen_mem hF a) (mul_comm _ _) o.top_le_mul o.top_le, ← map_mul]
  refine congrArg _ ?_
  rw [normalizedCoord, Away.map_mk, awayMap_mk, awayMap_mk, awayMap_mk, ext_iff_val, val_mul,
    Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, map_mul, linearSubst_X, frameDen, pow_one]
  ring

theorem isUnit_movedCol (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    IsUnit (movedCol g hF ψ b) := by
  have hs : linearSubst g.val (frameDen G b) ∈ 𝒜 (m + 1) :=
    (linearSubst g.val).map_mem (frameDen_mem hG b)
  have hT := SetLike.mul_mem_graded (frameDen_mem hF a) hs
  have hn : F * x a ^ 2 * linearSubst g.val G ∈ 𝒜 (1 • (ℓ + 1 + (m + 1))) := by
    have k := SetLike.mul_mem_graded (SetLike.mul_mem_graded hF
      (SetLike.pow_mem_graded 2 (frameVar_mem a))) ((linearSubst g.val).map_mem hG)
    have e : ℓ + 2 • 1 + m = 1 • (ℓ + 1 + (m + 1)) := by simp; omega
    rw [e] at k
    exact k
  rw [movedCol_eval, ← evalAway_awayMap _ hs rfl o.top_le_mul]
  refine IsUnit.map _ (IsUnit.of_mul_eq_one (Away.mk 𝒜 hT 1 _ hn) ?_)
  rw [awayMap_mk, ext_iff_val, val_mul, val_one, Away.val_mk, Away.val_mk, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, map_mul, linearSubst_X, frameDen, pow_one]
  ring

/-- The unit `(M x)_b / x a`. -/
def unit (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) : Γ(V, ⊤)ˣ :=
  (o.isUnit_movedCol hF hG).unit

@[simp] theorem unit_val (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    (o.unit hF hG : Γ(V, ⊤)) = movedCol g hF ψ b := rfl

/-- The matrix sends the normalized column at `a` to a unit multiple of the one at `b`. -/
theorem movedCol_eq (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    movedCol g hF ψ = (o.unit hF hG : Γ(V, ⊤)) • pointCol hG ψ' :=
  funext fun i => o.movedCol_apply hF hG i

theorem comp (χ : V' ⟶ V) (o : Moved g ψ ψ') : Moved g (χ ≫ ψ) (χ ≫ ψ') := by
  have k := congrArg (χ ≫ ·) o
  simpa only [Moved, Category.assoc] using k

theorem unit_comp (χ : V' ⟶ V) (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    (o.comp χ).unit hF hG = unitsMap χ (o.unit hF hG) := by
  ext1
  rw [unit_val, unitsMap_val, unit_val, movedCol, movedCol, constHom_comp, pointCol_comp]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, RingHom.comp_apply,
    Function.comp_apply]

theorem mul (o : Moved h ψ ψ') (o' : Moved g ψ' ψ'') : Moved (g * h) ψ ψ'' := by
  rw [Moved, projHom_mul, ← Category.assoc, o, o']

/-- The units of a composite multiply. -/
theorem unit_mul (o : Moved h ψ ψ') (o' : Moved g ψ' ψ'') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m)
    (hH : H ∈ 𝒜 n) : (o.mul o').unit hF hH = o.unit hF hG * o'.unit hG hH := by
  ext1
  have e : movedCol (g * h) hF ψ = (g.val.map (constHom ψ)).mulVec (movedCol h hF ψ) := by
    rw [movedCol, movedCol, Matrix.mulVec_mulVec, Units.val_mul, Matrix.map_mul]
  rw [unit_val, e, o.movedCol_eq hF hG, Matrix.mulVec_smul, ← o.constHom_eq hF hG]
  rfl

/-- Units for different charts at the source and target. -/
theorem unit_change {ψ₁ : V ⟶ (frameOpen F a).toScheme} {ψ₂ : V ⟶ (frameOpen F a').toScheme}
    {ψ₁' : V ⟶ (frameOpen G b).toScheme} {ψ₂' : V ⟶ (frameOpen G b').toScheme}
    (o₁ : Moved g ψ₁ ψ₁') (o₂ : Moved g ψ₂ ψ₂') (v : Overlap ψ₁ ψ₂) (v' : Overlap ψ₁' ψ₂')
    (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    o₁.unit hF hG * v'.unit hG = v.unit hF * o₂.unit hF hG := by
  have hι : ψ₁ ≫ (frameOpen F a).ι = ψ₂ ≫ (frameOpen F a').ι := by
    have k := congrArg (· ≫ (frameBase F).ι) v
    simpa only [Category.assoc, Scheme.homOfLE_ι] using k
  have hc : constHom ψ₁ = constHom ψ₂ := by
    apply RingHom.ext
    intro r
    have k : ∀ (φ : V ⟶ projSpace κ) (e : φ = ψ₂ ≫ (frameOpen F a').ι)
        (h₁ : ⊤ ≤ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (frameDen F a)),
        evalAway φ (frameDen F a) h₁ (constAway _ r) = constHom ψ₂ r := by
      rintro _ rfl h₁
      rw [constHom_eval]
      exact evalAway_constAway _ (frameDen_mem hF a) (frameDen_mem hF a') _ _ r
    rw [constHom_eval]
    exact k _ hι _
  have e : movedCol g hF ψ₁ = (v.unit hF : Γ(V, ⊤)) • movedCol g hF ψ₂ := by
    rw [movedCol, movedCol, pointCol_change hF v, Matrix.mulVec_smul, hc]
  ext1
  rw [Units.val_mul, Units.val_mul, Overlap.unit_eq, unit_val, unit_val,
    ← o₁.movedCol_apply hF hG, e]
  rfl

/-- The matrix acts on `𝒪(-1)`: it carries the line spanned by the coordinates of a point to the
line of the image point. -/
def tautAction (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) :
    tautLine hF ψ ≃ₗ[Γ(V, ⊤)] tautLine hG ψ' :=
  (tautFrame hF ψ rfl).equiv.symm ≪≫ₗ LinearEquiv.smulOfUnit (o.unit hF hG) ≪≫ₗ
    (tautFrame hG ψ' rfl).equiv

/-- The action on `𝒪(-1)` is multiplication of columns by the matrix. -/
theorem tautAction_coe (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) (v : tautLine hF ψ) :
    (o.tautAction hF hG v : Fin (κ + 1) → Γ(V, ⊤)) =
      (g.val.map (constHom ψ)).mulVec (v : Fin (κ + 1) → Γ(V, ⊤)) := by
  have e : (v : Fin (κ + 1) → Γ(V, ⊤)) = (tautFrame hF ψ rfl).coef v • pointCol hF ψ :=
    (congrArg Subtype.val ((tautFrame hF ψ rfl).coef_smul_gen v)).symm
  conv_rhs => rw [e, Matrix.mulVec_smul]
  change _ = _ • movedCol g hF ψ
  rw [o.movedCol_eq hF hG, smul_smul, mul_comm]
  rfl

/-- In the standard frames the action on `𝒪(-1)` is multiplication by `(M x)_b / x a`. -/
theorem tautAction_coef (o : Moved g ψ ψ') (hF : F ∈ 𝒜 ℓ) (hG : G ∈ 𝒜 m) (v : tautLine hF ψ) :
    (tautFrame hG ψ' rfl).coef (o.tautAction hF hG v) =
      (o.unit hF hG : Γ(V, ⊤)) * (tautFrame hF ψ rfl).coef v :=
  RankOneFrame.coef_smul _ _

end Moved

end Ratio

/-! ### Restriction to a preserved open subset -/

/-- An automorphism of a scheme restricts to every open subset equal to its preimage. -/
def isoRestrictOpen {X : Scheme.{0}} (e : X ≅ X) (O : X.Opens) (hO : e.hom ⁻¹ᵁ O = O)
    (hO' : e.inv ⁻¹ᵁ O = O) : O.toScheme ≅ O.toScheme where
  hom := e.hom.resLE O O hO.ge
  inv := e.inv.resLE O O hO'.ge
  hom_inv_id := by
    rw [← cancel_mono O.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono O.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

theorem iso_inv_preimage {X : Scheme.{0}} (e : X ≅ X) {O : X.Opens} (hO : e.hom ⁻¹ᵁ O = O) :
    e.inv ⁻¹ᵁ O = O := by
  have h : e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ O) = O := by
    rw [← Scheme.Hom.comp_preimage, Iso.inv_hom_id]
    rfl
  rwa [hO] at h

/-- Two inclusions, for the matrix and its inverse, give equality with the preimage. -/
theorem projHom_preimage_eq_of_le {g : GL (Fin (κ + 1)) ℂ} {O : (projSpace κ).Opens}
    (h : O ≤ projHom g ⁻¹ᵁ O) (h' : O ≤ projHom g⁻¹ ⁻¹ᵁ O) : projHom g ⁻¹ᵁ O = O := by
  refine le_antisymm (fun p hp => ?_) h
  have k : projHom g⁻¹ (projHom g p) ∈ O := h' hp
  rwa [← Scheme.Hom.comp_apply, show projHom g ≫ projHom g⁻¹ = 𝟙 _ from (projAut g).hom_inv_id]
    at k

/-- A form which is an eigenvector of the substitution defines a preserved open subset. -/
theorem projHom_preimage_frameBase_eq {g : GL (Fin (κ + 1)) ℂ}
    {F : MvPolynomial (Fin (κ + 1)) ℂ} {r : ℂ} (hr : r ≠ 0)
    (h : linearSubst g.val F = MvPolynomial.C r * F) :
    projHom g ⁻¹ᵁ frameBase F = frameBase F := by
  rw [projHom_preimage_frameBase, h]
  refine le_antisymm (Proj.basicOpen_mono 𝒜 _ _ (Dvd.intro_left _ rfl))
    (Proj.basicOpen_mono 𝒜 _ _ ⟨MvPolynomial.C r⁻¹, ?_⟩)
  rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul]

section Restrict

variable (g h : GL (Fin (κ + 1)) ℂ) {O : (projSpace κ).Opens}

/-- The automorphism of an open subset preserved by the matrix. -/
def projRestrict (hO : projHom g ⁻¹ᵁ O = O) : O.toScheme ≅ O.toScheme :=
  isoRestrictOpen (projAut g) O hO (iso_inv_preimage (projAut g) hO)

@[reassoc (attr := simp)]
theorem projRestrict_hom_ι (hO : projHom g ⁻¹ᵁ O = O) :
    (projRestrict g hO).hom ≫ O.ι = O.ι ≫ projHom g := Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem projRestrict_inv_ι (hO : projHom g ⁻¹ᵁ O = O) :
    (projRestrict g hO).inv ≫ O.ι = O.ι ≫ projHom g⁻¹ := Scheme.Hom.resLE_comp_ι _ _

theorem projHom_mul_preimage {g h : GL (Fin (κ + 1)) ℂ} (hg : projHom g ⁻¹ᵁ O = O)
    (hh : projHom h ⁻¹ᵁ O = O) : projHom (g * h) ⁻¹ᵁ O = O := by
  rw [projHom_mul, Scheme.Hom.comp_preimage, hg, hh]

theorem projRestrict_mul (hg : projHom g ⁻¹ᵁ O = O) (hh : projHom h ⁻¹ᵁ O = O) :
    projRestrict (g * h) (projHom_mul_preimage hg hh) =
      projRestrict h hh ≪≫ projRestrict g hg := by
  apply Iso.ext
  rw [← cancel_mono O.ι, projRestrict_hom_ι, Iso.trans_hom, Category.assoc, projRestrict_hom_ι,
    projRestrict_hom_ι_assoc, projHom_mul]

/-- The restriction is a morphism over `Spec ℂ`. -/
theorem projRestrict_toSpecComplex (hO : projHom g ⁻¹ᵁ O = O) :
    (projRestrict g hO).hom ≫ O.ι ≫ projToSpecComplex κ = O.ι ≫ projToSpecComplex κ := by
  rw [projRestrict_hom_ι_assoc, projHom_toSpecComplex]

end Restrict

/-! ### Comparison of `𝒪(c)` with its pullback -/

/-- An isomorphism of line bundles with equal transition units preserves the coordinates. -/
theorem LineAtlas.lineCoord_sameUnitsIso {Y : Scheme.{0}} {𝒰 : Scheme.OpenCover.{0} Y}
    {u : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ} {M N : Over Y} (A : LineAtlas 𝒰 M u)
    (B : LineAtlas 𝒰 N u) (i : 𝒰.I₀) {W : Scheme.{0}} (p : W ⟶ M.left) (t : W ⟶ 𝒰.X i)
    (hp : p ≫ M.hom = t ≫ 𝒰.f i) (hp' : (p ≫ (A.sameUnitsIso B).hom.left) ≫ N.hom = t ≫ 𝒰.f i) :
    B.lineCoord i (p ≫ (A.sameUnitsIso B).hom.left) t hp' = A.lineCoord i p t hp := by
  let T : Over Y := Over.mk (t ≫ 𝒰.f i)
  let k : T ⟶ M := Over.homMk p hp
  have hk : 𝟙 W ≫ T.hom = t ≫ 𝒰.f i := Category.id_comp _
  let w : W ⟶ pullback T.hom (𝒰.f i) := pullback.lift (𝟙 W) t hk
  have key : ∀ {L : Over Y} (E : LineAtlas 𝒰 L u) (q : T ⟶ L)
      (hq : q.left ≫ L.hom = t ≫ 𝒰.f i),
      w.appTop ((E.lineHomEquiv T q).1 i) = E.lineCoord i q.left t hq := by
    intro L E q hq
    refine (E.lineCoord_comp i w _ _ (LineAtlas.piece_hom q i) (by
      rw [Category.assoc, LineAtlas.piece_hom, Category.assoc])).symm.trans ?_
    apply E.lineCoord_congr
    · rw [← Category.assoc, pullback.lift_fst]
      exact Category.id_comp _
    · exact pullback.lift_snd _ _ _
  have e := congrArg (fun z => w.appTop (z.1 i)) (A.sameUnitsHom_comp B k)
  exact (key B (k ≫ (A.sameUnitsIso B).hom) hp').symm.trans (e.trans (key A k hp))

/-- The coordinate of a point given in a chart composed with a change of base and a rescaling. -/
theorem LineAtlas.lineCoord_twistMap {Y : Scheme.{0}} {𝒰 : Scheme.OpenCover.{0} Y}
    {u : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ} {L : Over Y} (A : LineAtlas 𝒰 L u) (i : 𝒰.I₀)
    {X W : Scheme.{0}} (f : X ⟶ 𝒰.X i) (r : Γ(X, ⊤)ˣ) (w : W ⟶ X) (z : Γ(W, ⊤))
    {p : W ⟶ L.left} (hp : affineLineLift w z ≫ twistMap f r ≫ A.chart i = p)
    {t : W ⟶ 𝒰.X i} (ht : w ≫ f = t) (h : p ≫ L.hom = t ≫ 𝒰.f i) :
    A.lineCoord i p t h = (unitsMap w r : Γ(W, ⊤)) * z := by
  have e : p = A.linePoint i t ((unitsMap w r : Γ(W, ⊤)) * z) := by
    rw [← hp, ← Category.assoc, LineAtlas.linePoint]
    congr 1
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, affineLineLift_proj_assoc, affineLineLift_proj, ht]
    · rw [comp_twistMap_coord, affineLineLift_proj, affineLineLift_coord, affineLineLift_coord]
  exact (A.lineCoord_congr i e rfl h (A.linePoint_hom _ _ _)).trans (A.lineCoord_linePoint _ _ _ _)

section Twist

variable {ℓ : ℕ} {F : MvPolynomial (Fin (κ + 1)) ℂ} (g : GL (Fin (κ + 1)) ℂ)

/-- The part of `D₊(F * x a)` which the matrix sends to `D₊(F * x b)`. -/
def movedOpen (F : MvPolynomial (Fin (κ + 1)) ℂ) (i : Fin (κ + 1) × Fin (κ + 1)) :
    (projSpace κ).Opens := frameOpen F i.1 ⊓ projHom g ⁻¹ᵁ frameOpen F i.2

variable {g} in
theorem movedOpen_iSup (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F) :
    (⨆ i, movedOpen g F i) = frameBase F := by
  apply le_antisymm
  · exact iSup_le fun i => inf_le_left.trans (frameOpen_le F i.1)
  · intro p hp
    have hp' : projHom g p ∈ frameBase F := hU.ge hp
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp ((frameOpen_iSup F).ge hp)
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp ((frameOpen_iSup F).ge hp')
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(a, b), ha, hb⟩

/-- The cover of `D₊(F)` by the open subsets `movedOpen`. -/
abbrev movedCover (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F) :
    (frameBase F).toScheme.OpenCover := frameFamilyCover (movedOpen_iSup hU)

theorem movedOpen_le_src (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedOpen g F i ≤ frameOpen F i.1 := inf_le_left

theorem movedOpen_le_tgt (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedOpen g F i ≤ projHom g ⁻¹ᵁ frameOpen F i.2 := inf_le_right

theorem movedOpen_le_base (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedOpen g F i ≤ frameBase F := (movedOpen_le_src g i).trans (frameOpen_le F i.1)

/-- The inclusion of a member of `movedCover` in `D₊(F)`. -/
def movedIncl (i : Fin (κ + 1) × Fin (κ + 1)) :
    (movedOpen g F i).toScheme ⟶ (frameBase F).toScheme :=
  (projSpace κ).homOfLE (movedOpen_le_base g i)

/-- The chart of a member of `movedCover` at the source. -/
def movedSrc (i : Fin (κ + 1) × Fin (κ + 1)) :
    (movedOpen g F i).toScheme ⟶ (frameOpen F i.1).toScheme :=
  (projSpace κ).homOfLE (movedOpen_le_src g i)

/-- The matrix on a member of `movedCover`, with values in the chart at the target. -/
def movedTgt (i : Fin (κ + 1) × Fin (κ + 1)) :
    (movedOpen g F i).toScheme ⟶ (frameOpen F i.2).toScheme :=
  (projHom g).resLE _ _ (movedOpen_le_tgt g i)

@[reassoc]
theorem movedSrc_ι (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedSrc g i ≫ (frameOpen F i.1).ι = (movedOpen g F i).ι := Scheme.homOfLE_ι _ _

@[reassoc]
theorem movedTgt_ι (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedTgt g i ≫ (frameOpen F i.2).ι = (movedOpen g F i).ι ≫ projHom g :=
  Scheme.Hom.resLE_comp_ι _ _

theorem moved_src_tgt (i : Fin (κ + 1) × Fin (κ + 1)) :
    Moved g (movedSrc (F := F) g i) (movedTgt g i) := by
  rw [Moved, movedSrc_ι, movedTgt_ι]

@[reassoc]
theorem movedSrc_cover (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedSrc g i ≫ (projSpace κ).homOfLE (frameOpen_le F i.1) = movedIncl g i :=
  Scheme.homOfLE_homOfLE _ _ _

variable (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (κ + 1)) ℂ ℓ)
  (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F) (c : ℤ)

@[reassoc]
theorem movedTgt_cover (i : Fin (κ + 1) × Fin (κ + 1)) :
    movedTgt g i ≫ (projSpace κ).homOfLE (frameOpen_le F i.2) =
      movedIncl g i ≫ (projRestrict g hU).hom := by
  rw [← cancel_mono (frameBase F).ι, Category.assoc, Category.assoc, projRestrict_hom_ι,
    Scheme.homOfLE_ι, movedTgt_ι, movedIncl, Scheme.homOfLE_ι_assoc]

/-- The unit `(M x)_b / x a` on `movedOpen (a, b)`. -/
def movedUnit (i : Fin (κ + 1) × Fin (κ + 1)) : Γ((movedOpen g F i).toScheme, ⊤)ˣ :=
  (moved_src_tgt g i).unit hF hF

/-- The transition units `(x a' / x a) ^ c` on `movedCover`. -/
def movedTransition (i j : Fin (κ + 1) × Fin (κ + 1)) :
    Γ(pullback (movedIncl (F := F) g i) (movedIncl g j), ⊤)ˣ :=
  unitsMap (pullback.lift (pullback.fst _ _ ≫ movedSrc g i) (pullback.snd _ _ ≫ movedSrc g j)
    (by rw [Category.assoc, Category.assoc, movedSrc_cover, movedSrc_cover, pullback.condition]) :
    _ ⟶ pullback ((projSpace κ).homOfLE (frameOpen_le F i.1))
      ((projSpace κ).homOfLE (frameOpen_le F j.1))) (frameOverlapUnit hF i.1 j.1 ^ c)

theorem movedTransition_pull {W : Scheme.{0}} {i j : Fin (κ + 1) × Fin (κ + 1)}
    (s : W ⟶ (movedOpen g F i).toScheme) (t : W ⟶ (movedOpen g F j).toScheme)
    (h : s ≫ movedIncl g i = t ≫ movedIncl g j)
    (v : Overlap (s ≫ movedSrc g i) (t ≫ movedSrc g j)) :
    unitsMap (pullback.lift s t h) (movedTransition g hF c i j) = v.unit hF ^ c := by
  refine (unitsMap_comp _ _ _).symm.trans ((unitsMap_congr ?_ _).trans
    (unitsMap_frameOverlapUnit_zpow hF c v))
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm

theorem movedTransition_matches : LineAtlas.MatchesRefinement (𝒰 := frameCover F)
    (𝒱 := movedCover g hU) (fun a b => frameOverlapUnit hF a b ^ c) (movedTransition g hF c)
    Prod.fst (movedSrc g) (movedSrc_cover g) := fun _ _ => rfl

/-- The charts of `𝒪(c)` on `movedCover`. -/
def movedAtlasSrc : LineAtlas (movedCover g hU) (twistLine hF c) (movedTransition g hF c) :=
  (twistAtlas hF c).refineCover Prod.fst (movedSrc g) (movedSrc_cover g)
    (movedTransition_matches g hF hU c)

/-- `𝒪(c)` over `D₊(F)`, with the projection followed by the inverse automorphism. This is the
pullback along the automorphism. -/
abbrev twistMoved : Over (frameBase F).toScheme :=
  Over.mk ((twistLine hF c).hom ≫ (projRestrict g hU).inv)

/-- The chart of the pullback of `𝒪(c)`, rescaled by `((M x)_b / x a) ^ (-c)`. -/
def movedChart (i : Fin (κ + 1) × Fin (κ + 1)) :
    affineLine (movedOpen g F i).toScheme ⟶ (twistLine hF c).left :=
  twistMap (movedTgt g i) (movedUnit g hF i ^ (-c)) ≫ twistChart hF c i.2

theorem movedChart_isPullback (i : Fin (κ + 1) × Fin (κ + 1)) :
    IsPullback (movedChart g hF c i) (affineLineProj (movedOpen g F i).toScheme)
      ((twistLine hF c).hom ≫ (projRestrict g hU).inv) (movedIncl g i) := by
  have h : IsPullback (movedChart g hF c i) (affineLineProj (movedOpen g F i).toScheme)
      (twistLine hF c).hom (movedTgt g i ≫ (projSpace κ).homOfLE (frameOpen_le F i.2)) :=
    (twistMap_isPullback (movedTgt g i) (movedUnit g hF i ^ (-c))).paste_horiz
      (twistChart_isPullback hF c i.2)
  rw [movedTgt_cover g hU] at h
  refine IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) (projRestrict g hU).symm
    ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

theorem movedChart_change (i j : Fin (κ + 1) × Fin (κ + 1)) {W : Scheme.{0}}
    (p : W ⟶ affineLine (movedOpen g F i).toScheme)
    (q : W ⟶ affineLine (movedOpen g F j).toScheme)
    (h : (p ≫ affineLineProj _) ≫ movedIncl g i = (q ≫ affineLineProj _) ≫ movedIncl g j)
    (hU : projHom g ⁻¹ᵁ frameBase F = frameBase F)
    (he : p ≫ movedChart g hF c i = q ≫ movedChart g hF c j) :
    p.appTop (affineLineCoord _) =
      (unitsMap (pullback.lift _ _ h) (movedTransition g hF c i j) : Γ(W, ⊤)) *
        q.appTop (affineLineCoord _) := by
  have vs : Overlap ((p ≫ affineLineProj _) ≫ movedSrc g i)
      ((q ≫ affineLineProj _) ≫ movedSrc g j) := by
    rw [Overlap, Category.assoc, Category.assoc _ (movedSrc g j), movedSrc_cover,
      movedSrc_cover, h]
  have vt : Overlap ((p ≫ affineLineProj _) ≫ movedTgt g i)
      ((q ≫ affineLineProj _) ≫ movedTgt g j) := by
    rw [Overlap, Category.assoc, Category.assoc _ (movedTgt g j), movedTgt_cover g hU,
      movedTgt_cover g hU, ← Category.assoc, h, Category.assoc]
  have ep : (p ≫ twistMap (movedTgt g i) (movedUnit g hF i ^ (-c))) ≫ affineLineProj _ =
      (p ≫ affineLineProj _) ≫ movedTgt g i := by
    rw [Category.assoc, twistMap_proj, Category.assoc]
  have eq : (q ≫ twistMap (movedTgt g j) (movedUnit g hF j ^ (-c))) ≫ affineLineProj _ =
      (q ≫ affineLineProj _) ≫ movedTgt g j := by
    rw [Category.assoc, twistMap_proj, Category.assoc]
  have h' : Overlap ((p ≫ twistMap (movedTgt g i) (movedUnit g hF i ^ (-c))) ≫ affineLineProj _)
      ((q ≫ twistMap (movedTgt g j) (movedUnit g hF j ^ (-c))) ≫ affineLineProj _) := by
    rw [ep, eq]
    exact vt
  have k := (twistAtlas hF c).change i.2 j.2 _ _ h'
    ((Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm))
  have hu : h'.unit hF = vt.unit hF := by
    ext1
    rw [Overlap.unit_eq, Overlap.unit_eq, ep]
  have k' : (unitsMap (p ≫ affineLineProj _) (movedUnit g hF i ^ (-c)) : Γ(W, ⊤)) *
      p.appTop (affineLineCoord _) = ((vt.unit hF ^ c : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) *
        ((unitsMap (q ≫ affineLineProj _) (movedUnit g hF j ^ (-c)) : Γ(W, ⊤)) *
          q.appTop (affineLineCoord _)) := by
    rw [← comp_twistMap_coord p (movedTgt g i), ← comp_twistMap_coord q (movedTgt g j), ← hu,
      ← unitsMap_frameOverlapUnit_zpow hF c h']
    exact k
  have hc := Moved.unit_change ((moved_src_tgt g i).comp (p ≫ affineLineProj _))
    ((moved_src_tgt g j).comp (q ≫ affineLineProj _)) vs vt hF hF
  rw [Moved.unit_comp, Moved.unit_comp] at hc
  change unitsMap _ (movedUnit g hF i) * _ = _ * unitsMap _ (movedUnit g hF j) at hc
  have hz : unitsMap (p ≫ affineLineProj _) (movedUnit g hF i) ^ c * (vt.unit hF ^ c *
      unitsMap (q ≫ affineLineProj _) (movedUnit g hF j) ^ (-c)) = vs.unit hF ^ c := by
    rw [← mul_assoc, ← mul_zpow, hc, mul_zpow, zpow_neg, mul_inv_cancel_right]
  rw [movedTransition_pull g hF c _ _ h vs, ← hz]
  rw [map_zpow, map_zpow] at k'
  rw [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, ← k', ← mul_assoc, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

/-- The charts of the pullback of `𝒪(c)` on `movedCover`. -/
def movedAtlasTgt : LineAtlas (movedCover g hU) (twistMoved g hF hU c)
    (movedTransition g hF c) where
  chart := movedChart g hF c
  isPullback := movedChart_isPullback g hF hU c
  change i j _ p q h he := movedChart_change g hF c i j p q h hU he

/-- `𝒪(c)` is isomorphic to its pullback along the automorphism of `D₊(F)`. -/
def twistMovedIso : twistLine hF c ≅ twistMoved g hF hU c :=
  (movedAtlasSrc g hF hU c).sameUnitsIso (movedAtlasTgt g hF hU c)

/-- The automorphism of the total space of `𝒪(c)` lying over the automorphism of `D₊(F)`. -/
def twistAut : (twistLine hF c).left ≅ (twistLine hF c).left :=
  (Over.forget _).mapIso (twistMovedIso g hF hU c)

@[reassoc]
theorem twistAut_hom_comp : (twistAut g hF hU c).hom ≫ (twistLine hF c).hom =
    (twistLine hF c).hom ≫ (projRestrict g hU).hom := by
  have h : (twistMovedIso g hF hU c).hom.left ≫ (twistLine hF c).hom ≫ (projRestrict g hU).inv =
      (twistLine hF c).hom := Over.w (twistMovedIso g hF hU c).hom
  rw [← Category.assoc, Iso.comp_inv_eq] at h
  exact h

/-- In the frames `x a ^ c` and `x b ^ c` the automorphism of `𝒪(c)` multiplies the coordinate by
`((M x)_b / x a) ^ (-c)`. For `c = -1` this is the action on the tautological line. -/
theorem twistAut_coord {W : Scheme.{0}} {a b : Fin (κ + 1)} (p : W ⟶ (twistLine hF c).left)
    (s : W ⟶ (frameOpen F a).toScheme) (t : W ⟶ (frameOpen F b).toScheme) (o : Moved g s t)
    (hs : p ≫ (twistLine hF c).hom = s ≫ (projSpace κ).homOfLE (frameOpen_le F a))
    (ht : (p ≫ (twistAut g hF hU c).hom) ≫ (twistLine hF c).hom =
      t ≫ (projSpace κ).homOfLE (frameOpen_le F b)) :
    (twistAtlas hF c).lineCoord b (p ≫ (twistAut g hF hU c).hom) t ht =
      ((o.unit hF hF ^ (-c) : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) * (twistAtlas hF c).lineCoord a p s hs := by
  have hw : Set.range (s ≫ (frameOpen F a).ι) ⊆ movedOpen g F (a, b) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨top_le_preimage s trivial, ?_⟩
    have k : (t ≫ (frameOpen F b).ι) y ∈ frameOpen F b := top_le_preimage t trivial
    rw [← o] at k
    exact k
  let w : W ⟶ (movedOpen g F (a, b)).toScheme :=
    IsOpenImmersion.lift (movedOpen g F (a, b)).ι (s ≫ (frameOpen F a).ι) (by
      rwa [Scheme.Opens.range_ι])
  have hwι : w ≫ (movedOpen g F (a, b)).ι = s ≫ (frameOpen F a).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hws : w ≫ movedSrc g (a, b) = s := by
    rw [← cancel_mono (frameOpen F a).ι, Category.assoc, ← hwι]
    exact congrArg (w ≫ ·) (movedSrc_ι g (a, b))
  have hwt : w ≫ movedTgt g (a, b) = t := by
    rw [← cancel_mono (frameOpen F b).ι, Category.assoc, ← o, ← hwι, Category.assoc]
    exact congrArg (w ≫ ·) (movedTgt_ι g (a, b))
  have hp : p ≫ (twistLine hF c).hom = w ≫ movedIncl g (a, b) := by
    rw [hs, ← hws, Category.assoc]
    exact congrArg (w ≫ ·) (movedSrc_cover g (a, b))
  have hp' : (p ≫ (twistMovedIso g hF hU c).hom.left) ≫ (twistMoved g hF hU c).hom =
      w ≫ movedIncl g (a, b) := by
    rw [Category.assoc, Over.w, hp]
  have key := LineAtlas.lineCoord_sameUnitsIso (movedAtlasSrc g hF hU c)
    (movedAtlasTgt g hF hU c) (a, b) p w hp hp'
  -- The coordinate of a refined chart is the old one up to the scaling of the chart.
  have hsrc := LineAtlas.lineCoord_twistMap (twistAtlas hF c) a (movedSrc g (a, b)) 1 w _
    ((movedAtlasSrc g hF hU c).linePoint_lineCoord (a, b) p w hp) hws hs
  have htgt := LineAtlas.lineCoord_twistMap (twistAtlas hF c) b (movedTgt g (a, b))
    (movedUnit g hF (a, b) ^ (-c)) w _
    ((movedAtlasTgt g hF hU c).linePoint_lineCoord (a, b) _ w hp') hwt ht
  have hu : unitsMap w (movedUnit g hF (a, b)) = o.unit hF hF := by
    refine (Moved.unit_comp w (moved_src_tgt g (a, b)) hF hF).symm.trans (Units.ext ?_)
    exact congrArg (fun s => movedCol g hF s b) hws
  rw [map_one, Units.val_one, one_mul] at hsrc
  rw [map_zpow, hu] at htgt
  exact htgt.trans (congrArg (_ * ·) (key.trans hsrc.symm))

/-- The automorphism of the total space makes `𝒪(c)` the pullback of itself. -/
theorem twistAut_isPullback : IsPullback (twistAut g hF hU c).hom (twistLine hF c).hom
    (twistLine hF c).hom (projRestrict g hU).hom :=
  IsPullback.of_horiz_isIso ⟨twistAut_hom_comp g hF hU c⟩

/-- `a^* 𝒪(c) ≅ 𝒪(c)` over `D₊(F)`, for the automorphism `a` given by the matrix. -/
def twistPullbackIso : (Over.pullback (projRestrict g hU).hom).obj (twistLine hF c) ≅
    twistLine hF c :=
  Over.isoMk (twistAut_isPullback g hF hU c).isoPullback.symm
    (twistAut_isPullback g hF hU c).isoPullback_inv_snd

/-! ### The complement of the zero section -/

theorem lineZero_twistAut : (twistAtlas hF c).lineZero ≫ (twistAut g hF hU c).hom =
    (projRestrict g hU).hom ≫ (twistAtlas hF c).lineZero := by
  have h₁' : (movedAtlasSrc g hF hU c).zeroHom = (twistAtlas hF c).zeroHom :=
    LineAtlas.refineCover_zeroHom (𝒰 := frameCover F) (𝒱 := movedCover g hU)
      (g := fun a b => frameOverlapUnit hF a b ^ c) (g' := movedTransition g hF c)
      (twistAtlas hF c) Prod.fst (movedSrc g) (movedSrc_cover g) (movedTransition_matches g hF hU c)
  have h₁ : (movedAtlasSrc g hF hU c).lineZero = (twistAtlas hF c).lineZero :=
    congrArg Over.Hom.left h₁'
  have h₂ : (movedAtlasSrc g hF hU c).lineZero ≫ (twistAut g hF hU c).hom =
      (movedAtlasTgt g hF hU c).lineZero :=
    congrArg Over.Hom.left
      ((movedAtlasSrc g hF hU c).zero_sameUnitsIso (movedAtlasTgt g hF hU c))
  refine (congrArg (· ≫ (twistAut g hF hU c).hom) h₁).symm.trans (h₂.trans ?_)
  refine (movedCover g hU).hom_ext _ _ fun i => ?_
  refine (LineAtlas.f_lineZero _ i).trans ?_
  have hz : zeroLine _ ≫ twistMap (movedTgt (F := F) g i) (movedUnit g hF i ^ (-c)) =
      movedTgt g i ≫ zeroLine _ := by
    apply affineLine_hom_ext
    · rw [Category.assoc, twistMap_proj, zeroLine_proj_assoc, Category.assoc, zeroLine_proj,
        Category.comp_id]
    · rw [comp_twistMap_coord, zeroLine_coord, mul_zero, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, zeroLine_coord, map_zero]
  change zeroLine _ ≫ twistMap (movedTgt g i) (movedUnit g hF i ^ (-c)) ≫
    (twistAtlas hF c).chart i.2 = movedIncl g i ≫ (projRestrict g hU).hom ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (twistAtlas hF c).chart i.2) hz).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (movedTgt g i ≫ ·) ((twistAtlas hF c).f_lineZero i.2).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (twistAtlas hF c).lineZero) (movedTgt_cover g hU i)).trans
      (Category.assoc _ _ _))

theorem twistAut_preimage_puncturedOpen : (twistAut g hF hU c).hom ⁻¹ᵁ
    (twistAtlas hF c).puncturedOpen = (twistAtlas hF c).puncturedOpen := by
  have h (y : (frameBase F).toScheme) : (twistAut g hF hU c).hom ((twistAtlas hF c).lineZero y) =
      (twistAtlas hF c).lineZero ((projRestrict g hU).hom y) := by
    rw [← Scheme.Hom.comp_apply, lineZero_twistAut, Scheme.Hom.comp_apply]
  ext y
  change ¬ (twistAut g hF hU c).hom y ∈ Set.range (twistAtlas hF c).lineZero ↔
    ¬ y ∈ Set.range (twistAtlas hF c).lineZero
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨(projRestrict g hU).inv z, (twistAut g hF hU c).hom.isOpenEmbedding.injective ?_⟩
    have k : (projRestrict g hU).hom ((projRestrict g hU).inv z) = z := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    exact (h _).trans ((congrArg (twistAtlas hF c).lineZero k).trans hz)
  · rintro ⟨z, rfl⟩
    exact ⟨_, (h z).symm⟩

/-- The automorphism of `𝒪(c)ˣ` lying over the automorphism of `D₊(F)`. -/
def puncturedTwistAut : (puncturedTwist hF c).left ≅ (puncturedTwist hF c).left :=
  isoRestrictOpen (twistAut g hF hU c) (twistAtlas hF c).puncturedOpen
    (twistAut_preimage_puncturedOpen g hF hU c)
    (iso_inv_preimage _ (twistAut_preimage_puncturedOpen g hF hU c))

@[reassoc]
theorem puncturedTwistAut_ι : (puncturedTwistAut g hF hU c).hom ≫ (puncturedTwistι hF c).left =
    (puncturedTwistι hF c).left ≫ (twistAut g hF hU c).hom := Scheme.Hom.resLE_comp_ι _ _

@[reassoc]
theorem puncturedTwistAut_hom_comp : (puncturedTwistAut g hF hU c).hom ≫
    (puncturedTwist hF c).hom = (puncturedTwist hF c).hom ≫ (projRestrict g hU).hom := by
  rw [← Over.w (puncturedTwistι hF c), ← Category.assoc, puncturedTwistAut_ι, Category.assoc,
    twistAut_hom_comp, Category.assoc]

/-- `a^* 𝒪(c)ˣ ≅ 𝒪(c)ˣ` over `D₊(F)`. -/
def puncturedTwistPullbackIso :
    (Over.pullback (projRestrict g hU).hom).obj (puncturedTwist hF c) ≅ puncturedTwist hF c :=
  have h : IsPullback (puncturedTwistAut g hF hU c).hom (puncturedTwist hF c).hom
      (puncturedTwist hF c).hom (projRestrict g hU).hom :=
    IsPullback.of_horiz_isIso ⟨puncturedTwistAut_hom_comp g hF hU c⟩
  Over.isoMk h.isoPullback.symm h.isoPullback_inv_snd

end Twist

end LaurentCancellation
