module

public import LaurentCancellation.StandardAffineChart
public import LaurentCancellation.WholeFrames

/-! # The relative projective line and scaling by a unit -/

@[expose] public section
noncomputable section
namespace LaurentCancellation.RelativeP1
open CategoryTheory Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
abbrev base := Spec (CommRingCat.of ℂ)
local notation "G" => homogeneousSubmodule (Fin 2) ℂ

def side : Bool → (projSpace 1).Opens
  | false => p1Open0
  | true => p1Open1

def coord : (i : Bool) → Γ((side i).toScheme, ⊤)
  | false => p1Coord0
  | true => p1Coord1

def polyIso : (i : Bool) → (side i).toScheme ≅ Spec (.of (MvPolynomial PUnit.{1} ℂ))
  | false => p1ChartIso0
  | true => p1ChartIso1

def sideIso (i : Bool) : (side i).toScheme ≅ affineLine base :=
  polyIso i ≪≫ (AffineSpace.SpecIso PUnit (.of ℂ)).symm

theorem sideIso_coord (i : Bool) :
    (sideIso i).hom.appTop (affineLineCoord base) = coord i := by
  rw [sideIso, Iso.trans_hom, appTop_comp_apply, Iso.symm_hom, affineLineCoord,
    AffineSpace.SpecIso_inv_appTop_coord]
  cases i
  · exact p1ChartIso0_hom_appTop_X
  · exact p1ChartIso1_hom_appTop_X

set_option maxHeartbeats 600000 in
theorem sideIso_over (i : Bool) :
    (sideIso i).hom ≫ affineLineProj base = (side i).ι ≫ projToSpecComplex 1 := by
  rw [sideIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, affineLineProj,
    AffineSpace.SpecIso_inv_over]
  cases i
  · let e := Proj.basicOpenIsoSpec G (frameDen 1 (0 : Fin 2))
      (frameDen_mem (one_mem_homogeneousSubmodule 1) _) (Nat.succ_pos 0)
    apply (cancel_epi e.inv).mp
    simp only [polyIso, p1ChartIso0, standardChartIso, Iso.trans_hom]
    change e.inv ≫ e.hom ≫ Spec.map (standardChartRingEquiv (0 : Fin 2)).symm.toCommRingCatIso.hom ≫
      Spec.map (MvPolynomial.renameEquiv ℂ p1IndexEquiv0).symm.toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom C) = _
    rw [e.inv_hom_id_assoc]
    rw [projToSpecComplex, ← Category.assoc, ← Category.assoc]
    change _ = (Proj.awayι G (frameDen 1 (0 : Fin 2))
      (frameDen_mem (one_mem_homogeneousSubmodule 1) _) (Nat.succ_pos 0) ≫ Proj.toSpecZero G) ≫
      Spec.map (degreeZeroRingEquiv 1).symm.toCommRingCatIso.hom
    rw [Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z : 2
    change (standardChartRingEquiv (0 : Fin 2)).symm
      (rename p1IndexEquiv0.symm (C z)) = constAway _ z
    rw [rename_C, standardChartRingEquiv_symm_C]
  · let e := Proj.basicOpenIsoSpec G (frameDen 1 (1 : Fin 2))
      (frameDen_mem (one_mem_homogeneousSubmodule 1) _) (Nat.succ_pos 0)
    apply (cancel_epi e.inv).mp
    simp only [polyIso, p1ChartIso1, standardChartIso, Iso.trans_hom]
    change e.inv ≫ e.hom ≫ Spec.map (standardChartRingEquiv (1 : Fin 2)).symm.toCommRingCatIso.hom ≫
      Spec.map (MvPolynomial.renameEquiv ℂ p1IndexEquiv1).symm.toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom C) = _
    rw [e.inv_hom_id_assoc]
    rw [projToSpecComplex, ← Category.assoc, ← Category.assoc]
    change _ = (Proj.awayι G (frameDen 1 (1 : Fin 2))
      (frameDen_mem (one_mem_homogeneousSubmodule 1) _) (Nat.succ_pos 0) ≫ Proj.toSpecZero G) ≫
      Spec.map (degreeZeroRingEquiv 1).symm.toCommRingCatIso.hom
    rw [Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z : 2
    change (standardChartRingEquiv (1 : Fin 2)).symm
      (rename p1IndexEquiv1.symm (C z)) = constAway _ z
    rw [rename_C, standardChartRingEquiv_symm_C]

variable {W V T Z : Scheme.{0}} (b : W ⟶ base)

abbrev space := pullback b (projToSpecComplex 1)
abbrev proj : space b ⟶ W := pullback.fst _ _
abbrev second : space b ⟶ projSpace 1 := pullback.snd _ _

instance : IsProper (proj b) := by unfold proj; infer_instance

def sideMap (i : Bool) : affineLine W ⟶ (side i).toScheme :=
  twistMap b 1 ≫ (sideIso i).inv

theorem sideMap_coord (i : Bool) :
    (sideMap b i).appTop (coord i) = affineLineCoord W := by
  rw [← sideIso_coord, ← appTop_comp_apply, sideMap, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, twistMap, affineLineLift_coord, map_one, Units.val_one, one_mul]

theorem sideMap_pullback (i : Bool) :
    IsPullback (sideMap b i) (affineLineProj W) ((side i).ι ≫ projToSpecComplex 1) b := by
  have h : IsPullback (sideIso i).inv (affineLineProj base)
      ((side i).ι ≫ projToSpecComplex 1) (𝟙 base) :=
    .of_horiz_isIso ⟨by rw [← sideIso_over, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  simpa only [Category.comp_id, sideMap] using (twistMap_isPullback b 1).paste_horiz h

def chart (i : Bool) : affineLine W ⟶ space b :=
  pullback.lift (affineLineProj W) (sideMap b i ≫ (side i).ι)
    (by rw [Category.assoc]; exact (sideMap_pullback b i).w.symm)

@[reassoc (attr := simp)]
theorem chart_proj (i : Bool) : chart b i ≫ proj b = affineLineProj W :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem chart_second (i : Bool) : chart b i ≫ second b = sideMap b i ≫ (side i).ι :=
  pullback.lift_snd _ _ _

theorem chart_pullback (i : Bool) :
    IsPullback (chart b i) (sideMap b i) (second b) (side i).ι := by
  apply IsPullback.of_right _ (chart_second b i) (IsPullback.of_hasPullback b _)
  rw [chart_proj]
  exact (sideMap_pullback b i).flip

instance (i : Bool) : IsOpenImmersion (chart b i) :=
  MorphismProperty.of_isPullback (chart_pullback b i).flip inferInstance

theorem exists_chart (p : space b) : ∃ i x, chart b i x = p := by
  have h : second b p ∈ p1Open0 ⊔ p1Open1 := by rw [p1Open_sup]; trivial
  have hi : ∃ i, second b p ∈ side i := Or.elim h (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨q, hq⟩ : second b p ∈ Set.range (side i).ι := by rw [Scheme.Opens.range_ι]; exact hi
  obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback (chart_pullback b i) p q hq.symm
  exact ⟨i,x,hx⟩

@[simps! I₀ X f]
def cover : (space b).OpenCover where
  I₀ := Bool
  X _ := affineLine W
  f := chart b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨exists_chart b, inferInstance⟩

theorem range_chart (i : Bool) :
    Set.range (chart b i) = (second b ⁻¹ᵁ side i : (space b).Opens).carrier := by
  ext p
  change _ ↔ second b p ∈ (side i : Set _)
  rw [← (side i).range_ι]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨sideMap b i x, by rw [← Scheme.Hom.comp_apply, ← chart_second]; rfl⟩
  · rintro ⟨q,hq⟩
    obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback (chart_pullback b i) p q hq.symm
    exact ⟨x,hx⟩

theorem overlap_open (i : Bool) :
    chart b i ⁻¹ᵁ (second b ⁻¹ᵁ side (!i)) = puncturedLineOpen W := by
  have h : (side i).ι ⁻¹ᵁ side (!i) = (side i).toScheme.basicOpen (coord i) := by
    cases i
    · exact p1Open0_preimage_p1Open1
    · exact p1Open1_preimage_p1Open0
  rw [← Scheme.Hom.comp_preimage, chart_second, Scheme.Hom.comp_preimage,
    h, Scheme.preimage_basicOpen_top, sideMap_coord]
  rfl

theorem overlap_mul (i : Bool) {x y : T ⟶ affineLine W}
    (h : x ≫ chart b i = y ≫ chart b (!i)) :
    x.appTop (affineLineCoord W) * y.appTop (affineLineCoord W) = 1 := by
  have hh := congrArg (· ≫ second b) h
  simp only [Category.assoc, chart_second] at hh
  rw [← Category.assoc, ← Category.assoc] at hh
  have hm : (x ≫ sideMap b i).appTop (coord i) *
      (y ≫ sideMap b (!i)).appTop (coord (!i)) = 1 := by
    cases i
    · exact p1Coord_mul_of_eq hh
    · rw [mul_comm]; exact p1Coord_mul_of_eq hh.symm
  rwa [appTop_comp_apply, appTop_comp_apply, sideMap_coord, sideMap_coord] at hm

theorem overlap_eq (i : Bool) {x y : T ⟶ affineLine W}
    (hp : x ≫ affineLineProj W = y ≫ affineLineProj W)
    (hm : x.appTop (affineLineCoord W) * y.appTop (affineLineCoord W) = 1) :
    x ≫ chart b i = y ≫ chart b (!i) := by
  have hx : IsUnit (x.appTop (affineLineCoord W)) :=
    ⟨⟨_, _, hm, (mul_comm _ _).trans hm⟩, rfl⟩
  have hu := (isUnit_appTop_iff x (affineLineCoord W)).mp hx
  have hr : Set.range (x ≫ chart b i) ⊆ Set.range (chart b (!i)) := by
    rw [range_chart]
    rintro _ ⟨p,rfl⟩
    change x p ∈ chart b i ⁻¹ᵁ (second b ⁻¹ᵁ side (!i))
    rw [overlap_open]
    exact hu ⟨p,rfl⟩
  let z := IsOpenImmersion.lift (chart b (!i)) (x ≫ chart b i) hr
  have hz : x ≫ chart b i = z ≫ chart b (!i) := (IsOpenImmersion.lift_fac _ _ hr).symm
  have he : z = y := by
    apply affineLine_hom_ext
    · rw [← chart_proj b (!i), ← Category.assoc, ← hz, Category.assoc, chart_proj,
        chart_proj, hp]
    · exact hx.mul_left_cancel ((overlap_mul b i hz).trans hm.symm)
  rwa [he] at hz

def weight (i : Bool) (r : Γ(W, ⊤)ˣ) := if i then r⁻¹ else r

variable {b} {d : V ⟶ base} {e : Z ⟶ base} (f : W ⟶ V) (hf : f ≫ d = b)
    (r : Γ(W, ⊤)ˣ)

theorem twist_compatible (i j : Bool) {x y : T ⟶ affineLine W}
    (h : x ≫ chart b i = y ≫ chart b j) (d : V ⟶ base) :
    x ≫ twistMap f (weight i r) ≫ chart d i =
      y ≫ twistMap f (weight j r) ≫ chart d j := by
  by_cases hij : i = j
  · subst j
    rw [(cancel_mono (chart b i)).mp h]
  have hj : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  have hp := congrArg (· ≫ proj b) h
  simp only [Category.assoc, chart_proj] at hp
  rw [← Category.assoc, ← Category.assoc]
  apply overlap_eq
  · rw [Category.assoc, Category.assoc, twistMap_proj, twistMap_proj,
      ← Category.assoc, hp, Category.assoc]
  · have hw : weight (!i) r = (weight i r)⁻¹ := by cases i <;> simp [weight]
    rw [comp_twistMap_coord, comp_twistMap_coord, hp, hw, map_inv, mul_mul_mul_comm,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, overlap_mul b i h]

/-- Scaling on the two charts, glued along the punctured line. -/
def scale (b : W ⟶ base) (d : V ⟶ base) (f : W ⟶ V) (r : Γ(W, ⊤)ˣ) :
    space b ⟶ space d :=
  (cover b).glueMorphisms (fun i => twistMap f (weight i r) ≫ chart d i)
    (fun i j => twist_compatible f r i j (pullback.condition (f := chart b i) (g := chart b j)) d)

variable (b d) in
@[reassoc]
theorem chart_scale (i : Bool) :
    chart b i ≫ scale b d f r = twistMap f (weight i r) ≫ chart d i :=
  (cover b).ι_glueMorphisms _ _ i

theorem chart_ext {m n : space b ⟶ T}
    (h : ∀ i, chart b i ≫ m = chart b i ≫ n) : m = n :=
  (cover b).hom_ext _ _ h

@[reassoc (attr := simp)]
theorem scale_proj (b : W ⟶ base) (d : V ⟶ base) :
    scale b d f r ≫ proj d = proj b ≫ f := by
  apply chart_ext
  intro i
  rw [chart_scale_assoc, chart_proj, twistMap_proj, chart_proj_assoc]

@[simp]
theorem scale_id (b : W ⟶ base) : scale b b (𝟙 W) 1 = 𝟙 _ := by
  apply chart_ext
  intro i
  rw [chart_scale, show weight i (1 : Γ(W, ⊤)ˣ) = 1 by simp [weight],
    twistMap_id, Category.id_comp, Category.comp_id]

@[reassoc]
theorem scale_comp (b : W ⟶ base) (d : V ⟶ base) (e : Z ⟶ base)
    (g : V ⟶ Z) (s : Γ(V, ⊤)ˣ) :
    scale b d f r ≫ scale d e g s = scale b e (f ≫ g) (unitsMap f s * r) := by
  apply chart_ext
  intro i
  rw [chart_scale_assoc, chart_scale, ← Category.assoc, twistMap_comp, chart_scale]
  have hw : unitsMap f (weight i s) * weight i r = weight i (unitsMap f s * r) := by
    cases i
    · rfl
    · change unitsMap f (s⁻¹) * r⁻¹ = (unitsMap f s * r)⁻¹
      rw [map_inv, mul_inv]
  rw [hw]

/-- The two distinguished sections, zero and infinity. -/
def endpoint (b : W ⟶ base) (i : Bool) : W ⟶ space b := zeroLine W ≫ chart b i

@[simp] theorem endpoint_proj (b : W ⟶ base) (i : Bool) :
    endpoint b i ≫ proj b = 𝟙 W := by simp [endpoint]

@[reassoc] theorem endpoint_scale (b : W ⟶ base) (d : V ⟶ base) (i : Bool) :
    endpoint b i ≫ scale b d f r = f ≫ endpoint d i := by
  have hz : zeroLine W ≫ twistMap f (weight i r) = f ≫ zeroLine V := by
    apply affineLine_hom_ext
    · simp
    · rw [comp_twistMap_coord, appTop_comp_apply, zeroLine_coord, zeroLine_coord, mul_zero, map_zero]
  rw [endpoint, endpoint, Category.assoc, chart_scale, ← Category.assoc, hz, Category.assoc]

def scaleIso (b : W ⟶ base) (r : Γ(W, ⊤)ˣ) : space b ≅ space b where
  hom := scale b b (𝟙 W) r
  inv := scale b b (𝟙 W) r⁻¹
  hom_inv_id := by rw [scale_comp, Category.id_comp, unitsMap_id, inv_mul_cancel, scale_id]
  inv_hom_id := by rw [scale_comp, Category.id_comp, unitsMap_id, mul_inv_cancel, scale_id]

include hf in
theorem scale_one_second :
    scale b d f 1 ≫ second d = second b := by
  apply chart_ext
  intro i
  rw [chart_scale_assoc, chart_second, chart_second,
    show weight i (1 : Γ(W, ⊤)ˣ) = 1 by simp [weight], sideMap, sideMap, ← Category.assoc,
    ← Category.assoc, twistMap_comp, hf, map_one, one_mul, Category.assoc]

include hf in
theorem scale_pullback :
    IsPullback (scale b d f r) (proj b) (proj d) f := by
  have h : IsPullback (scale b d f 1) (proj b) (proj d) f := by
    apply IsPullback.of_right _ (scale_proj f 1 b d)
      (IsPullback.of_hasPullback d (projToSpecComplex 1)).flip
    rw [scale_one_second f hf, hf]
    exact (IsPullback.of_hasPullback b (projToSpecComplex 1)).flip
  have h' : IsPullback (scaleIso b r).hom (proj b) (proj b) (𝟙 W) :=
    .of_horiz_isIso ⟨scale_proj (𝟙 W) r b b⟩
  have hh := h'.paste_horiz h
  change IsPullback (scale b b (𝟙 W) r ≫ _) _ _ _ at hh
  rwa [scale_comp, Category.id_comp, map_one, one_mul] at hh


/-- On either chart the affine coordinate scales by the corresponding weight. -/
theorem scale_coord (i : Bool) (x : T ⟶ affineLine W) :
    (x ≫ twistMap f (weight i r)).appTop (affineLineCoord V) =
      unitsMap (x ≫ affineLineProj W) (weight i r) * x.appTop (affineLineCoord W) :=
  comp_twistMap_coord _ _ _

include hf in
/-- The inverse image of each target chart is exactly the corresponding source chart. -/
theorem scale_chart_pullback (i : Bool) :
    IsPullback (chart b i) (twistMap f (weight i r)) (scale b d f r) (chart d i) := by
  apply IsPullback.of_right _ (chart_scale _ _ _ _ i) (scale_pullback f hf r).flip
  rw [chart_proj, chart_proj]
  exact (twistMap_isPullback f (weight i r)).flip

end LaurentCancellation.RelativeP1
