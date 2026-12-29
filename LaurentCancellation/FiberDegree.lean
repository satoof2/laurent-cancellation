module

public import LaurentCancellation.ChartTransport
public import LaurentCancellation.Substitution
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The fiberwise degree of a unit on `D × T`

A global unit `f` on `D × T` has at each point `d` of `D` the exponent of the monomial which it
defines over the residue field of `d`. This degree is locally constant and additive, and it
commutes with pullback. If it takes values in `{1, -1}`, the sign being allowed to vary, then
`(pr, f)` is an automorphism of `D × T` over `D`. No hypothesis on `D` or `S` is needed.
-/

@[expose] public section

noncomputable section

universe u

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry Opposite LaurentPolynomial TopologicalSpace Topology

variable {S : Scheme.{u}} (D : Over S)

/-! ### Definition and comparison with charts -/

/-- The exponent of a unit on `D × T` on the fiber over the residue field of `d`. -/
def fiberDegree (f : Γ((D ⨯ torus S).left, ⊤)ˣ) (d : D.left) : ℤ :=
  degreeAt (chartUnit D (D.left.fromSpecResidueField d) f)
    (default : PrimeSpectrum (D.left.residueField d))

/-- In a Laurent chart the fiberwise degree is the degree of the Laurent polynomial. -/
theorem fiberDegree_chart {A : CommRingCat.{u}} (g : Spec A ⟶ D.left)
    (f : Γ((D ⨯ torus S).left, ⊤)ˣ) (x : Spec A) :
    fiberDegree D f (g x) = degreeAt (chartUnit D g f) x := by
  let q : PrimeSpectrum ((Spec A).residueField x) := default
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective ((Spec A).fromSpecResidueField x)
  have hq : PrimeSpectrum.comap ρ.hom q = x := by
    change Spec.map ρ q = x
    rw [hρ]
    exact Scheme.fromSpecResidueField_apply x q
  have h₁ : degreeAt (chartUnit D ((Spec A).fromSpecResidueField x ≫ g) f) q =
      degreeAt (chartUnit D g f) x := by
    rw [← hρ, chartUnit_restrict]
    refine (degreeAt_map ρ.hom _ q).trans ?_
    rw [hq]
  rw [← h₁, chartUnit_residue]
  refine Eq.trans ?_ (degreeAt_map (g.residueFieldMap x).hom _ q).symm
  exact congrArg (degreeAt _) (Subsingleton.elim _ _)

/-- The degree is a locally constant function on `D`. -/
theorem isLocallyConstant_fiberDegree (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    IsLocallyConstant (fiberDegree D f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro d
  obtain ⟨V, hV, hd, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := d) trivial
  let g := hV.fromSpec
  obtain ⟨x, rfl⟩ : d ∈ Set.range g := hV.range_fromSpec ▸ hd
  rw [← g.isOpenEmbedding.map_nhds_eq, Filter.eventually_map]
  filter_upwards [(isLocallyConstant_degreeAt (chartUnit D g f)).eventually_eq x] with y hy
  rw [fiberDegree_chart, fiberDegree_chart, hy]

/-! ### Additivity -/

/-- The degree at a point as an additive homomorphism. -/
def fiberDegreeHom (d : D.left) : Additive Γ((D ⨯ torus S).left, ⊤)ˣ →+ ℤ :=
  (degreeHom (default : PrimeSpectrum (D.left.residueField d))).comp
    (chartUnit D (D.left.fromSpecResidueField d)).toAdditive

@[simp] theorem fiberDegreeHom_ofMul (d : D.left) (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    fiberDegreeHom D d (Additive.ofMul f) = fiberDegree D f d := rfl

theorem fiberDegree_mul (f g : Γ((D ⨯ torus S).left, ⊤)ˣ) (d : D.left) :
    fiberDegree D (f * g) d = fiberDegree D f d + fiberDegree D g d :=
  map_add (fiberDegreeHom D d) (Additive.ofMul f) (Additive.ofMul g)

@[simp] theorem fiberDegree_one (d : D.left) : fiberDegree D 1 d = 0 :=
  map_zero (fiberDegreeHom D d)

@[simp] theorem fiberDegree_inv (f : Γ((D ⨯ torus S).left, ⊤)ˣ) (d : D.left) :
    fiberDegree D f⁻¹ d = -fiberDegree D f d :=
  map_neg (fiberDegreeHom D d) (Additive.ofMul f)

theorem fiberDegree_zpow (f : Γ((D ⨯ torus S).left, ⊤)ˣ) (n : ℤ) (d : D.left) :
    fiberDegree D (f ^ n) d = n * fiberDegree D f d :=
  (map_zsmul (fiberDegreeHom D d) n (Additive.ofMul f)).trans (zsmul_eq_mul _ _)

/-- The coordinate has degree one. -/
@[simp] theorem fiberDegree_coord (d : D.left) : fiberDegree D (coord D) d = 1 := by
  unfold fiberDegree
  rw [chartUnit_coord]
  exact degreeAt_eq_of_eq_C_mul_T (a := 1) (by rw [tUnit_val, map_one, one_mul])
    (fun h => (default : PrimeSpectrum (D.left.residueField d)).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr h))

/-- A unit pulled back from `D` has degree zero. -/
@[simp] theorem fiberDegree_fst (v : Γ(D.left, ⊤)ˣ) (d : D.left) :
    fiberDegree D (unitsMap (prod.fst : D ⨯ torus S ⟶ D).left v) d = 0 := by
  unfold fiberDegree
  rw [chartUnit_fst]
  let w := specUnits _ (unitsMap (D.left.fromSpecResidueField d) v)
  refine degreeAt_eq_of_eq_C_mul_T (a := (w : D.left.residueField d)) ?_ fun h =>
    (default : PrimeSpectrum (D.left.residueField d)).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h w.isUnit)
  rw [T_zero, mul_one]
  rfl

/-! ### Pullback

The base `S` may change as well: `k` is any morphism over `l` which preserves the coordinate. -/

section Pullback

variable {S' : Scheme.{u}} {D} {D' : Over S'} {k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left}
  {l : D'.left ⟶ D.left}

theorem chart_comp_of_coord
    (hk : k ≫ (prod.fst : D ⨯ torus S ⟶ D).left = (prod.fst : D' ⨯ torus S' ⟶ D').left ≫ l)
    (hc : unitsMap k (coord D) = coord D') {A : CommRingCat.{u}} (g : Spec A ⟶ D'.left) :
    chart D' g ≫ k = chart D (g ≫ l) := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, hk, chart_fst_assoc, chart_fst]
  · rw [unitsMap_comp, hc, chart_coord, chart_coord]

/-- The degree commutes with every pullback preserving the coordinate. -/
theorem fiberDegree_pullback
    (hk : k ≫ (prod.fst : D ⨯ torus S ⟶ D).left = (prod.fst : D' ⨯ torus S' ⟶ D').left ≫ l)
    (hc : unitsMap k (coord D) = coord D') (f : Γ((D ⨯ torus S).left, ⊤)ˣ) (d : D'.left) :
    fiberDegree D' (unitsMap k f) d = fiberDegree D f (l d) := by
  let q : Spec (D'.left.residueField d) := (default : PrimeSpectrum (D'.left.residueField d))
  have h : chartUnit D' (D'.left.fromSpecResidueField d) (unitsMap k f) =
      chartUnit D (D'.left.fromSpecResidueField d ≫ l) f := by
    change specUnits _ (unitsMap _ (unitsMap k f)) = _
    rw [← unitsMap_comp, chart_comp_of_coord hk hc]
    rfl
  have hq : (D'.left.fromSpecResidueField d ≫ l) q = l d := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← hq, fiberDegree_chart, ← h]
  rfl

/-- The degree commutes with pullback along every morphism `D' ⟶ D` over `S`. -/
theorem fiberDegree_torusMap {D' D : Over S} (h : D' ⟶ D) (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (d : D'.left) :
    fiberDegree D' (unitsMap (torusMap h).left f) d = fiberDegree D f (h.left d) :=
  fiberDegree_pullback (by rw [← Over.comp_left, torusMap_fst, Over.comp_left])
    (torusMap_coord h) f d

/-- The morphism `(pr, f)` commutes with every pullback preserving the coordinate. -/
theorem coordMap_pullback
    (hk : k ≫ (prod.fst : D ⨯ torus S ⟶ D).left = (prod.fst : D' ⨯ torus S' ⟶ D').left ≫ l)
    (hc : unitsMap k (coord D) = coord D') (f : Γ((D ⨯ torus S).left, ⊤)ˣ) :
    (coordMap (unitsMap k f)).left ≫ k = k ≫ (coordMap f).left := by
  apply prodTorus_left_hom_ext
  · rw [Category.assoc, Category.assoc, hk, coordMap_left_fst_assoc, coordMap_left_fst, hk]
  · rw [unitsMap_comp, unitsMap_comp, hc, coordMap_coord, coordMap_coord]

end Pullback

/-! ### Units of degree `1` or `-1` are coordinates -/

theorem isIso_chartSubst {A : CommRingCat.{u}} {v : A[T;T⁻¹]ˣ}
    (hv : (∀ p, degreeAt v p = 1) ∨ ∀ p, degreeAt v p = -1) : IsIso (chartSubst v) :=
  isIso_SpecMap_iff.mpr (subst_bijective hv)

theorem mem_range_chart {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) (w : (D ⨯ torus S).left)
    (x : Spec A) (h : (prod.fst : D ⨯ torus S ⟶ D).left w = g x) : w ∈ Set.range (chart D g) := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback w x h
  refine ⟨(chart_isPullback D g).isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz]

variable {D}

/-- Above an affine chart on which the sign is constant, `(pr, f)` is an isomorphism. -/
theorem isIso_coordMap_restrict {A : CommRingCat.{u}} (g : Spec A ⟶ D.left) [IsOpenImmersion g]
    [IsOpenImmersion (chart D g)] {f : Γ((D ⨯ torus S).left, ⊤)ˣ}
    (hf : (∀ x, fiberDegree D f (g x) = 1) ∨ ∀ x, fiberDegree D f (g x) = -1) :
    IsIso ((coordMap f).left ∣_ (chart D g).opensRange) := by
  have : IsIso (chartSubst (chartUnit D g f)) := isIso_chartSubst <|
    hf.imp (fun h x => (fiberDegree_chart D g f x).symm.trans (h x))
      fun h x => (fiberDegree_chart D g f x).symm.trans (h x)
  have h : IsIso (pullback.snd (coordMap f).left (chart D g)) := by
    rw [← (chartSubst_isPullback D g f).isoPullback_inv_snd]
    infer_instance
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictOpensRange (coordMap f).left (chart D g))).mpr h

theorem isIso_coordMap_left {f : Γ((D ⨯ torus S).left, ⊤)ˣ}
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) : IsIso (coordMap f).left := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun w => ?_
  let d := (prod.fst : D ⨯ torus S ⟶ D).left w
  let L : D.left.Opens := ⟨{x | fiberDegree D f x = fiberDegree D f d},
    ((isLocallyConstant_fiberDegree D f).isClopen_fiber _).isOpen⟩
  obtain ⟨V, hV, hd, hVL⟩ := exists_isAffineOpen_mem_and_subset (U := L) (x := d) rfl
  let g := hV.fromSpec
  have hgV : Set.range g = V := hV.range_fromSpec
  have hg : ∀ x, fiberDegree D f (g x) = fiberDegree D f d := fun x =>
    hVL (hgV ▸ Set.mem_range_self x : g x ∈ (V : Set D.left))
  have : IsOpenImmersion (chart D g) :=
    MorphismProperty.of_isPullback (chart_isPullback D g).flip inferInstance
  obtain ⟨x, hx⟩ : d ∈ Set.range g := hgV ▸ hd
  refine ⟨(chart D g).opensRange, mem_range_chart D g w x hx.symm, ?_⟩
  exact isIso_coordMap_restrict g ((hf d).imp (fun h x => (hg x).trans h) fun h x => (hg x).trans h)

/-- §3, Lemma fiber: a unit whose degree takes values in `{1, -1}` is a coordinate. -/
theorem isIso_coordMap {f : Γ((D ⨯ torus S).left, ⊤)ˣ}
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) : IsIso (coordMap f) := by
  have : IsIso ((Over.forget S).map (coordMap f)) := isIso_coordMap_left hf
  exact isIso_of_reflects_iso (coordMap f) (Over.forget S)

/-- The automorphism `(pr, f)` of `D × T` attached to a unit of degree `1` or `-1`. -/
def coordIso (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) : D ⨯ torus S ≅ D ⨯ torus S :=
  letI := isIso_coordMap hf
  asIso (coordMap f)

@[simp] theorem coordIso_hom (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) :
    (coordIso f hf).hom = coordMap f := rfl

@[reassoc (attr := simp)]
theorem coordIso_inv_fst (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) :
    (coordIso f hf).inv ≫ prod.fst = prod.fst := by
  rw [Iso.inv_comp_eq, coordIso_hom, coordMap_fst]

/-- The inverse carries `f` to the coordinate. -/
@[simp] theorem coordIso_inv_unit (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1) :
    unitsMap (coordIso f hf).inv.left f = coord D := by
  refine (congrArg (unitsMap (coordIso f hf).inv.left) (coordMap_coord f).symm).trans ?_
  rw [← unitsMap_comp, ← Over.comp_left, ← coordIso_hom f hf, Iso.inv_hom_id, Over.id_left,
    unitsMap_id]

/-- The inverses commute with every pullback preserving the coordinate. -/
theorem coordIso_inv_pullback {S' : Scheme.{u}} {D' : Over S'}
    {k : (D' ⨯ torus S').left ⟶ (D ⨯ torus S).left} {l : D'.left ⟶ D.left}
    (hk : k ≫ (prod.fst : D ⨯ torus S ⟶ D).left = (prod.fst : D' ⨯ torus S' ⟶ D').left ≫ l)
    (hc : unitsMap k (coord D) = coord D') (f : Γ((D ⨯ torus S).left, ⊤)ˣ)
    (hf : ∀ d, fiberDegree D f d = 1 ∨ fiberDegree D f d = -1)
    (hf' : ∀ d, fiberDegree D' (unitsMap k f) d = 1 ∨ fiberDegree D' (unitsMap k f) d = -1) :
    (coordIso (unitsMap k f) hf').inv.left ≫ k = k ≫ (coordIso f hf).inv.left := by
  have h₁ : (coordIso (unitsMap k f) hf').inv.left ≫ (coordMap (unitsMap k f)).left = 𝟙 _ := by
    rw [← coordIso_hom _ hf', ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have h₂ : (coordMap f).left ≫ (coordIso f hf).inv.left = 𝟙 _ := by
    rw [← coordIso_hom _ hf, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  rw [← Category.comp_id ((coordIso (unitsMap k f) hf').inv.left ≫ k), ← h₂, Category.assoc,
    ← Category.assoc k, ← coordMap_pullback hk hc, Category.assoc, reassoc_of% h₁]

end LaurentCancellation
