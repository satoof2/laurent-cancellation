module

public import LaurentCancellation.AffineLines
public import LaurentCancellation.TorsionMultiplier

/-!
# Punctured line bundles and power coefficients for arbitrary line sheaves

For a line sheaf `L` on an arbitrary scheme `X`, a cover by opens with local frames yields a unit
cocycle `u a b` with `e b = u a b • e a`. Gluing affine lines along this cocycle gives the total
space `lineTotal` over `X`, which represents global sections of the pullback sheaf
`(Scheme.Modules.pullback T.hom).obj L` naturally in `T : Over X`, with the zero section
corresponding to `0`. Hence the total space and the complement of its zero section are independent
of the choice of frame cover up to canonical isomorphism over `X`.

For a finite family of line sheaves `L j`, intersecting local frame opens at each point gives a
common open cover. Given isomorphisms `φ j : sheafPow (L j) (m j) ≅ 𝟙_` and
`ψ j : sheafPow (L j) (r j) ≅ Q j`, the frames `ψ j (e a j ^ ⊗ r j)` trivialize the punctured
bundles of `Q j` with transition units `w a b j ^ (r j : ℤ)`, and the units
`t a j = φ j (e a j ^ ⊗ m j)` satisfy `IsPowerTrivialization m w t`, matching the input
specification of `TorsionMultiplier`.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory

/-! ### Open covers from families of open subsets -/

section OpenCover

variable {X : Scheme.{u}}

/-- The open cover of `X` by a family of open subsets whose supremum is `⊤`. -/
abbrev openCoverOfOpens {I : Type u} (V : I → X.Opens) (hV : (⨆ a, V a) = ⊤) :
    Scheme.OpenCover.{u} X where
  I₀ := I
  X a := (V a).toScheme
  f a := (V a).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    have hx : x ∈ ⨆ a, V a := hV.symm ▸ trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact ⟨a, ⟨x, ha⟩, rfl⟩

/-- The intersection of two open subsets is the fibre product of their inclusions into `X`. -/
theorem isPullback_opens_inf (U V : X.Opens) :
    IsPullback (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      U.ι V.ι := by
  refine (isPullback_opens_inf_le (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) X.topIso ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [Scheme.topIso]
  · simp [Scheme.topIso]

variable {I : Type u} {V : I → X.Opens} (g : UnitCocycle V) (hV : (⨆ a, V a) = ⊤)

/-- The glued line over `X` with transition cocycle `g`. -/
def gluedLine : Over X :=
  Over.mk (lineProj g 1 hV ≫ (⊤ : X.Opens).ι)

/-- The chart of `gluedLine` over `V a`. -/
def gluedLineChart (a : I) : affineLine (V a).toScheme ⟶ (gluedLine g hV).left :=
  lineChart g 1 hV a

/-- The transition unit `g a b` on `pullback (V a).ι (V b).ι`. -/
def gluedLineOverlapUnit (a b : I) :
    Γ(pullback ((openCoverOfOpens V hV).f a) ((openCoverOfOpens V hV).f b), ⊤)ˣ :=
  unitsMap (isPullback_opens_inf (V a) (V b)).isoPullback.inv (g.unit a b)

theorem gluedLineChart_isPullback (a : I) :
    IsPullback (gluedLineChart g hV a) (affineLineProj (V a).toScheme) (gluedLine g hV).hom
      ((openCoverOfOpens V hV).f a) := by
  refine (lineChart_isPullback g 1 hV a).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) X.topIso ?_ ?_ ?_ ?_
  · simp [gluedLine, gluedLineChart]
  · simp
  · simp [gluedLine, Scheme.topIso]
  · simp [Scheme.topIso]

theorem gluedLineChart_change_iff (a b : I) {T : Scheme.{u}}
    {m : T ⟶ affineLine (V a).toScheme} {n : T ⟶ affineLine (V b).toScheme}
    (h : (m ≫ affineLineProj _) ≫ (openCoverOfOpens V hV).f a =
      (n ≫ affineLineProj _) ≫ (openCoverOfOpens V hV).f b) :
    m ≫ gluedLineChart g hV a = n ≫ gluedLineChart g hV b ↔
      m.appTop (affineLineCoord _) =
        (unitsMap (pullback.lift _ _ h) (gluedLineOverlapUnit g hV a b) : Γ(T, ⊤)) *
          n.appTop (affineLineCoord _) := by
  have hp := isPullback_opens_inf (V a) (V b)
  have key : unitsMap (pullback.lift _ _ h) (gluedLineOverlapUnit g hV a b) =
      unitsMap (hp.lift _ _ h) (g.unit a b) :=
    (unitsMap_comp _ _ _).symm.trans
      (congrArg (unitsMap · (g.unit a b)) (lift_isoPullback_inv hp h))
  have hm := (hp.lift_fst _ _ h).symm
  have hn := (hp.lift_snd _ _ h).symm
  have hiff := lineChart_eq_iff (g := g) (c := 1) (hU := hV) hm hn
  rw [zpow_one] at hiff
  simpa only [gluedLine, gluedLineChart, Over.mk_left, key] using hiff

/-- The `LineAtlas` of `gluedLine g hV` over `openCoverOfOpens V hV`. -/
def gluedLineAtlas :
    LineAtlas (openCoverOfOpens V hV) (gluedLine g hV) (gluedLineOverlapUnit g hV) where
  chart := gluedLineChart g hV
  isPullback := gluedLineChart_isPullback g hV
  change a b _ _ _ h := (gluedLineChart_change_iff g hV a b h).mp

end OpenCover

/-! ### Transporting line trivializations along isomorphisms -/

section Transport

variable {U : Scheme.{u}} {𝒰 : Scheme.OpenCover.{v} U}

/-- Transport a `LineTrivialization` along an isomorphism in `Over U`. -/
def LineTrivialization.ofIso {A B : Over U} (e : LineTrivialization 𝒰 A) (Φ : A ≅ B) :
    LineTrivialization 𝒰 B :=
  fun a => (Over.pullback (𝒰.f a)).mapIso Φ.symm ≪≫ e a

theorem lineCoord_ofIso {A B : Over U} (e : LineTrivialization 𝒰 A) (Φ : A ≅ B) (a : 𝒰.I₀)
    {W : Scheme.{u}} (p : W ⟶ B.left) (t : W ⟶ 𝒰.X a) (h : p ≫ B.hom = t ≫ 𝒰.f a) :
    lineCoord (e.ofIso Φ a).hom p t h =
      lineCoord (e a).hom (p ≫ Φ.inv.left) t (by rw [Category.assoc, Over.w, h]) := by
  unfold lineCoord LineTrivialization.ofIso
  rw [Iso.trans_hom, ← Category.assoc]
  refine congrArg (fun m => torusEquiv (Over.mk t) (m ≫ (e a).hom)) ?_
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  apply pullback.hom_ext
  · simp [Over.pullback]
  · simp [Over.pullback]

theorem IsLineTransition.ofIso {A B : Over U} {e : LineTrivialization 𝒰 A}
    {g : ∀ a b, Γ(pullback (𝒰.f a) (𝒰.f b), ⊤)ˣ} (he : IsLineTransition e g) (Φ : A ≅ B) :
    IsLineTransition (e.ofIso Φ) g := by
  intro a b W p s t hs ht
  rw [lineCoord_ofIso, lineCoord_ofIso]
  exact he a b (p ≫ Φ.inv.left) s t (by rw [Category.assoc, Over.w, hs])
    (by rw [Category.assoc, Over.w, ht])

end Transport

/-! ### Pullback of frames along scheme morphisms -/

section PullbackFrame

variable {X T : Scheme.{u}}

/-- The section of `(Scheme.Modules.pullback f).obj L` over `f ⁻¹ᵁ U` induced by `s : Γ(L, U)`. -/
def pullbackSection (f : T ⟶ X) {L : X.Modules} {U : X.Opens} (s : Γ(L, U)) :
    Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s

theorem pullbackSection_smul (f : T ⟶ X) {L : X.Modules} {U : X.Opens} (r : Γ(X, U))
    (s : Γ(L, U)) :
    pullbackSection f (r • s) = f.app U r • pullbackSection f s :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app_smul r s

theorem pullbackSection_units_smul (f : T ⟶ X) {L : X.Modules} {U : X.Opens} (u : Γ(X, U)ˣ)
    (s : Γ(L, U)) :
    pullbackSection f (u • s) = f.app U (u : Γ(X, U)) • pullbackSection f s :=
  pullbackSection_smul f (u : Γ(X, U)) s

theorem pullbackSection_modRes (f : T ⟶ X) {L : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (s : Γ(L, U)) :
    modRes (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx) (pullbackSection f s) =
      pullbackSection f (modRes h s) :=
  (app_modRes ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) h s).symm

theorem unitHomEquiv_symm_app_one {Y : Scheme.{u}} {M : Y.Modules}
    (s : M.val.sections) (U : Y.Opens) :
    let φ : unitSheaf Y ⟶ M := (SheafOfModules.unitHomEquiv M).symm s
    φ.app U (structureSection (1 : Γ(Y, U))) = s.val (.op U) :=
  one_smul Γ(Y, U) (show Γ(M, U) from s.val (.op U))

/-- The pullback of the structure sheaf is the structure sheaf. -/
def pullbackUnitIso (f : T ⟶ X) :
    (Scheme.Modules.pullback f).obj (unitSheaf X) ≅ unitSheaf T := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let s₁ : ((Scheme.Modules.pushforward f).obj (unitSheaf T)).val.sections :=
    PresheafOfModules.sectionsMk
      (fun U => (structureSection (1 : Γ(T, f ⁻¹ᵁ U.unop)) :
        Γ((Scheme.Modules.pushforward f).obj (unitSheaf T), U.unop)))
      (fun U V i => (modRes_structureSection (show f ⁻¹ᵁ V.unop ≤ f ⁻¹ᵁ U.unop from
        fun _ hx => i.unop.le hx) (1 : Γ(T, f ⁻¹ᵁ U.unop))).trans
        (congrArg structureSection (map_one _)))
  let hom : (Scheme.Modules.pullback f).obj (unitSheaf X) ⟶ unitSheaf T :=
    (adj.homEquiv _ _).symm ((SheafOfModules.unitHomEquiv _).symm s₁)
  let s₂ : ((Scheme.Modules.pullback f).obj (unitSheaf X)).val.sections :=
    PresheafOfModules.sectionsMk
      (fun U => modRes (show U.unop ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)
        (pullbackSection f (structureSection (1 : Γ(X, ⊤)))))
      (fun U V i => modRes_modRes _ i.unop.le _)
  let inv : unitSheaf T ⟶ (Scheme.Modules.pullback f).obj (unitSheaf X) :=
    (SheafOfModules.unitHomEquiv _).symm s₂
  have hhom_app : ∀ (U : X.Opens),
      hom.app (f ⁻¹ᵁ U) (pullbackSection f (structureSection (1 : Γ(X, U)))) =
        structureSection (1 : Γ(T, f ⁻¹ᵁ U)) := by
    intro U
    have h1 : (adj.homEquiv _ _ hom).app U (structureSection (1 : Γ(X, U))) =
        (structureSection (1 : Γ(T, f ⁻¹ᵁ U)) :
          Γ((Scheme.Modules.pushforward f).obj (unitSheaf T), U)) := by
      have heq : adj.homEquiv _ _ hom = (SheafOfModules.unitHomEquiv _).symm s₁ :=
        Equiv.apply_symm_apply _ _
      rw [heq]
      exact unitHomEquiv_symm_app_one s₁ U
    exact h1
  have hinv_app : ∀ (U : T.Opens),
      inv.app U (structureSection (1 : Γ(T, U))) =
        modRes (show U ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)
          (pullbackSection f (structureSection (1 : Γ(X, ⊤)))) := fun U =>
    unitHomEquiv_symm_app_one s₂ U
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adj.homEquiv _ _).injective
    apply (SheafOfModules.unitHomEquiv _).injective
    ext U
    have h1 : (adj.homEquiv _ _ (hom ≫ inv)).app U.unop
        (structureSection (1 : Γ(X, U.unop))) =
        inv.app (f ⁻¹ᵁ U.unop) (hom.app (f ⁻¹ᵁ U.unop)
          (pullbackSection f (structureSection (1 : Γ(X, U.unop))))) := rfl
    have h2 : (adj.homEquiv _ _ (𝟙 _)).app U.unop (structureSection (1 : Γ(X, U.unop))) =
        pullbackSection f (structureSection (1 : Γ(X, U.unop))) := by
      simp [Adjunction.homEquiv_unit, pullbackSection, adj]
    change (adj.homEquiv _ _ (hom ≫ inv)).app U.unop (structureSection 1) =
      (adj.homEquiv _ _ (𝟙 _)).app U.unop (structureSection 1)
    rw [h1, h2, hhom_app, hinv_app, pullbackSection_modRes]
    congr 1
    exact (modRes_structureSection (le_top : U.unop ≤ ⊤) 1).trans
      (congrArg structureSection (map_one _))
  · apply (SheafOfModules.unitHomEquiv _).injective
    ext U
    change hom.app U.unop (inv.app U.unop (structureSection 1)) = structureSection 1
    rw [hinv_app, app_modRes, hhom_app]
    exact (modRes_structureSection _ 1).trans (congrArg structureSection (map_one _))

theorem pullbackUnitIso_inv_app_top (f : T ⟶ X) :
    (pullbackUnitIso f).inv.app ⊤ (structureSection (1 : Γ(T, ⊤))) =
      pullbackSection f (structureSection (1 : Γ(X, ⊤))) := by
  have h := unitHomEquiv_symm_app_one
    (M := (Scheme.Modules.pullback f).obj (unitSheaf X))
    (PresheafOfModules.sectionsMk
      (fun U => modRes (show U.unop ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial)
        (pullbackSection f (structureSection (1 : Γ(X, ⊤)))))
      (fun U V i => modRes_modRes _ i.unop.le _)) ⊤
  refine h.trans ?_
  exact congr($(((Scheme.Modules.pullback f).obj (unitSheaf X)).presheaf.map_id (op ⊤)) _)

/-- The morphism `unitSheaf U.toScheme ⟶ L.restrict U.ι` sending `1` to a frame `e`. -/
def IsFrame.isoHom {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (_ : IsFrame e) :
    unitSheaf U.toScheme ⟶ L.restrict U.ι :=
  (SheafOfModules.unitHomEquiv _).symm <| PresheafOfModules.sectionsMk
    (fun W => modRes (show U.ι ''ᵁ W.unop ≤ U by simpa using U.ι.image_le_opensRange W.unop) e)
    (fun W _ i => modRes_modRes _ (U.ι.image_mono i.unop.le) e)

instance IsFrame.isIso_isoHom {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e) :
    IsIso he.isoHom := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb : Function.Bijective (U.ι.appIso W).inv := ConcreteCategory.bijective_of_isIso _
  exact (he (show U.ι ''ᵁ W ≤ U by simpa using U.ι.image_le_opensRange W)).comp hb

/-- The explicit isomorphism `unitSheaf U.toScheme ≅ L.restrict U.ι` defined by a frame `e`. -/
def IsFrame.iso {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e) :
    unitSheaf U.toScheme ≅ L.restrict U.ι :=
  asIso he.isoHom

theorem IsFrame.iso_hom_app_top {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e) :
    (L.restrictAppIso U.ι ⊤).hom (he.iso.hom.app ⊤ (structureSection (1 : Γ(U.toScheme, ⊤)))) =
      modRes (show U.ι ''ᵁ ⊤ ≤ U by simp) e :=
  unitHomEquiv_symm_app_one (M := L.restrict U.ι) _ ⊤

/-- Commutation of pullback and restriction to an open subset `U`, constructed directly as the
conjugate of the corresponding isomorphism of pushforwards. -/
def pullbackRestrictIso (f : T ⟶ X) (U : X.Opens) (L : X.Modules) :
    ((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι) := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι)
  let adj₂ := (Scheme.Modules.restrictAdjunction U.ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))
  let β : Scheme.Modules.pushforward (f ∣_ U) ⋙ Scheme.Modules.pushforward U.ι ≅
      Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f :=
    Scheme.Modules.pushforwardComp (f ∣_ U) U.ι ≪≫
      Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U) ≪≫
      (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).symm
  let hom := (adj₁.homEquiv L _).symm (adj₂.unit.app L ≫ β.hom.app _)
  let inv := (adj₂.homEquiv L _).symm (adj₁.unit.app L ≫ β.inv.app _)
  have h1 : adj₁.unit.app L ≫ (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙
      Scheme.Modules.pushforward f).map hom = adj₂.unit.app L ≫ β.hom.app _ :=
    (adj₁.homEquiv_unit L _ hom).symm.trans ((adj₁.homEquiv L _).apply_symm_apply _)
  have h2 : adj₂.unit.app L ≫ (Scheme.Modules.pushforward (f ∣_ U) ⋙
      Scheme.Modules.pushforward U.ι).map inv = adj₁.unit.app L ≫ β.inv.app _ :=
    (adj₂.homEquiv_unit L _ inv).symm.trans ((adj₂.homEquiv L _).apply_symm_apply _)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adj₁.homEquiv L _).injective
    rw [adj₁.homEquiv_unit, adj₁.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      h1, Category.assoc, ← β.hom.naturality, ← Category.assoc, h2, Category.assoc]
    have hβ : β.inv.app (((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι) ≫
        β.hom.app (((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι) = 𝟙 _ :=
      β.inv_hom_id_app _
    simp only [Functor.comp_map]
    exact (congrArg (adj₁.unit.app L ≫ ·) hβ).trans (Category.comp_id _)
  · apply (adj₂.homEquiv L _).injective
    rw [adj₂.homEquiv_unit, adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      h2, Category.assoc, ← β.inv.naturality, ← Category.assoc, h1, Category.assoc]
    have hβ : β.hom.app ((Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι)) ≫
        β.inv.app ((Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι)) = 𝟙 _ :=
      β.hom_inv_id_app _
    simp only [Functor.comp_map]
    exact (congrArg (adj₂.unit.app L ≫ ·) hβ).trans (Category.comp_id _)

/-- Pullback of a frame along any scheme morphism is a frame on the preimage open. -/
theorem IsFrame.pullback (f : T ⟶ X) {L : X.Modules} {U : X.Opens} {e : Γ(L, U)}
    (he : IsFrame e) : IsFrame (pullbackSection f e) := by
  let f' := f ∣_ U
  let iso : unitSheaf (f ⁻¹ᵁ U).toScheme ≅
      ((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι :=
    (pullbackUnitIso f').symm ≪≫ (Scheme.Modules.pullback f').mapIso he.iso ≪≫
      (pullbackRestrictIso f U L).symm
  have hframe : IsFrame (L := (Scheme.Modules.pullback f).obj L) (U := (f ⁻¹ᵁ U).ι ''ᵁ ⊤)
      ((((Scheme.Modules.pullback f).obj L).restrictAppIso (f ⁻¹ᵁ U).ι ⊤).hom
        (iso.hom.app ⊤ (structureSection (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))))) :=
    (isFrame_structureSection_one.map iso).of_restrict (f ⁻¹ᵁ U).ι
  have himg : (f ⁻¹ᵁ U).ι ''ᵁ ⊤ = f ⁻¹ᵁ U := Scheme.Opens.ι_image_top (f ⁻¹ᵁ U)
  have heq : (((Scheme.Modules.pullback f).obj L).restrictAppIso (f ⁻¹ᵁ U).ι ⊤).hom
      (iso.hom.app ⊤ (structureSection (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)))) =
      modRes himg.le (pullbackSection f e) := by
    let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι)
    let adj₂ := (Scheme.Modules.restrictAdjunction U.ι).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f')
    let β : Scheme.Modules.pushforward f' ⋙ Scheme.Modules.pushforward U.ι ≅
        Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f :=
      Scheme.Modules.pushforwardComp f' U.ι ≪≫
        Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U) ≪≫
        (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).symm
    have hmate : adj₁.unit.app L ≫ (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙
        Scheme.Modules.pushforward f).map (pullbackRestrictIso f U L).hom =
        adj₂.unit.app L ≫ β.hom.app _ :=
      (adj₁.homEquiv_unit L _ (pullbackRestrictIso f U L).hom).symm.trans
        ((adj₁.homEquiv L _).apply_symm_apply (adj₂.unit.app L ≫ β.hom.app _))
    have hnat : ((Scheme.Modules.pullback f').map he.iso.hom).app ⊤
        (pullbackSection f' (structureSection (1 : Γ(U.toScheme, ⊤)))) =
        pullbackSection f' (he.iso.hom.app ⊤ (structureSection (1 : Γ(U.toScheme, ⊤)))) := by
      have h := congr(($(
        (Scheme.Modules.pullbackPushforwardAdjunction f').unit.naturality he.iso.hom)).app ⊤
        (structureSection (1 : Γ(U.toScheme, ⊤))))
      exact h.symm
    have h1 : iso.hom.app ⊤ (structureSection (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))) =
        (pullbackRestrictIso f U L).inv.app ⊤
          (pullbackSection f' (he.iso.hom.app ⊤ (structureSection (1 : Γ(U.toScheme, ⊤))))) := by
      change (pullbackRestrictIso f U L).inv.app ⊤
        (((Scheme.Modules.pullback f').map he.iso.hom).app ⊤
          ((pullbackUnitIso f').inv.app ⊤ (structureSection (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))))) = _
      rw [pullbackUnitIso_inv_app_top, hnat]
    rw [h1]
    have htopU : U.ι ⁻¹ᵁ U = ⊤ := by ext x; exact iff_true_intro x.2
    have htopfU : (f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U) = ⊤ := by ext x; exact iff_true_intro x.2
    have hstep := congr(($(hmate)).app U e)
    have hL : (pullbackRestrictIso f U L).hom.app ⊤
        ((((Scheme.Modules.pullback f).obj L).restrictAppIso (f ⁻¹ᵁ U).ι ⊤).inv
          (modRes himg.le (pullbackSection f e))) =
        pullbackSection f' (he.iso.hom.app ⊤ (structureSection (1 : Γ(U.toScheme, ⊤)))) := by
      have hL1 : ((adj₁.unit.app L).app U) e =
          (((Scheme.Modules.pullback f).obj L).restrictAppIso (f ⁻¹ᵁ U).ι
            ((f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))).inv
            (modRes ((f ⁻¹ᵁ U).ι.image_preimage_le (f ⁻¹ᵁ U)) (pullbackSection f e)) := rfl
      have hR1 : ((adj₂.unit.app L).app U) e =
          pullbackSection f' ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).inv
            (modRes (U.ι.image_preimage_le U) e)) := rfl
      have hop : (f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U) = f' ⁻¹ᵁ (U.ι ⁻¹ᵁ U) := by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι]
      have hβ : (β.hom.app ((Scheme.Modules.restrictFunctor U.ι ⋙
          Scheme.Modules.pullback f').obj L)).app U =
          ((Scheme.Modules.pullback f').obj (L.restrict U.ι)).presheaf.map
            (eqToHom hop).op := by
        simp only [β, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
          Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
          Scheme.Modules.pushforwardCongr_hom_app_app]
        rfl
      have hstep' : (pullbackRestrictIso f U L).hom.app ((f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
          ((((Scheme.Modules.pullback f).obj L).restrictAppIso (f ⁻¹ᵁ U).ι
            ((f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))).inv
            (modRes ((f ⁻¹ᵁ U).ι.image_preimage_le (f ⁻¹ᵁ U)) (pullbackSection f e))) =
          ((Scheme.Modules.pullback f').obj (L.restrict U.ι)).presheaf.map (eqToHom hop).op
            (pullbackSection f' ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).inv
              (modRes (U.ι.image_preimage_le U) e))) := by
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, hL1, hR1, hβ] at hstep
        exact hstep
      have h2 := congrArg (modRes (L := (Scheme.Modules.pullback f').obj (L.restrict U.ι))
        htopfU.ge) hstep'
      rw [← app_modRes (pullbackRestrictIso f U L).hom htopfU.ge] at h2
      refine Eq.trans ?_ (h2.trans ?_)
      · congr 1
        exact (modRes_modRes ((f ⁻¹ᵁ U).ι.image_preimage_le (f ⁻¹ᵁ U))
          ((f ⁻¹ᵁ U).ι.image_mono htopfU.ge) (pullbackSection f e)).symm
      · have hcomp : modRes (L := (Scheme.Modules.pullback f').obj (L.restrict U.ι)) htopfU.ge
            (((Scheme.Modules.pullback f').obj (L.restrict U.ι)).presheaf.map (eqToHom hop).op
              (pullbackSection f' ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).inv
                (modRes (U.ι.image_preimage_le U) e)))) =
            modRes (show f' ⁻¹ᵁ ⊤ ≤ f' ⁻¹ᵁ (U.ι ⁻¹ᵁ U) from fun _ hx => htopU.ge hx)
              (pullbackSection f' ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).inv
                (modRes (U.ι.image_preimage_le U) e))) := by
          rw [modRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        rw [hcomp, pullbackSection_modRes f' htopU.ge]
        refine congrArg (pullbackSection f') ?_
        have h3 : modRes (L := L.restrict U.ι) htopU.ge
            ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).inv (modRes (U.ι.image_preimage_le U) e)) =
            (L.restrictAppIso U.ι ⊤).inv (modRes (show U.ι ''ᵁ ⊤ ≤ U by simp) e) :=
          modRes_modRes (U.ι.image_preimage_le U) (U.ι.image_mono htopU.ge) e
        rw [h3, ← he.iso_hom_app_top]
        exact (L.restrictAppIso U.ι ⊤).hom_inv_id_apply _
    have := congrArg ((pullbackRestrictIso f U L).inv.app ⊤) hL
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app] at this
    exact this.symm
  rw [heq] at hframe
  intro V hV
  have h1 := hframe (hV.trans himg.ge)
  simpa only [modRes_modRes] using h1

/-- Composition of pullbacks of module sheaves, constructed directly as the conjugate of
`pushforwardComp`. -/
def pullbackCompIso {T' : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ X) (L : X.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj L) ≅
      (Scheme.Modules.pullback (g ≫ f)).obj L := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let β : Scheme.Modules.pushforward (g ≫ f) ≅
      Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward f :=
    (Scheme.Modules.pushforwardComp g f).symm
  let hom := (adj₁.homEquiv L _).symm (adj₂.unit.app L ≫ β.hom.app _)
  let inv := (adj₂.homEquiv L _).symm (adj₁.unit.app L ≫ β.inv.app _)
  have h1 : adj₁.unit.app L ≫ (Scheme.Modules.pushforward g ⋙
      Scheme.Modules.pushforward f).map hom = adj₂.unit.app L ≫ β.hom.app _ :=
    (adj₁.homEquiv_unit L _ hom).symm.trans ((adj₁.homEquiv L _).apply_symm_apply _)
  have h2 : adj₂.unit.app L ≫ (Scheme.Modules.pushforward (g ≫ f)).map inv =
      adj₁.unit.app L ≫ β.inv.app _ :=
    (adj₂.homEquiv_unit L _ inv).symm.trans ((adj₂.homEquiv L _).apply_symm_apply _)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adj₁.homEquiv L _).injective
    rw [adj₁.homEquiv_unit, adj₁.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      h1, Category.assoc, ← β.hom.naturality, ← Category.assoc, h2, Category.assoc]
    have hβ : β.inv.app ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj L)) ≫
        β.hom.app ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj L)) = 𝟙 _ :=
      β.inv_hom_id_app _
    simp only [Functor.comp_map]
    exact (congrArg (adj₁.unit.app L ≫ ·) hβ).trans (Category.comp_id _)
  · apply (adj₂.homEquiv L _).injective
    rw [adj₂.homEquiv_unit, adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      h2, Category.assoc, ← β.inv.naturality, ← Category.assoc, h1, Category.assoc]
    have hβ : β.hom.app ((Scheme.Modules.pullback (g ≫ f)).obj L) ≫
        β.inv.app ((Scheme.Modules.pullback (g ≫ f)).obj L) = 𝟙 _ :=
      β.hom_inv_id_app _
    exact (congrArg (adj₂.unit.app L ≫ ·) hβ).trans (Category.comp_id _)

theorem pullbackCompIso_hom_pullbackSection {T' : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ X)
    {L : X.Modules} {U : X.Opens} (s : Γ(L, U)) :
    (pullbackCompIso g f L).hom.app ((g ≫ f) ⁻¹ᵁ U) (pullbackSection g (pullbackSection f s)) =
      pullbackSection (g ≫ f) s := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let β : Scheme.Modules.pushforward (g ≫ f) ≅
      Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward f :=
    (Scheme.Modules.pushforwardComp g f).symm
  have h1 : adj₁.unit.app L ≫ (Scheme.Modules.pushforward g ⋙
      Scheme.Modules.pushforward f).map (pullbackCompIso g f L).hom =
      adj₂.unit.app L ≫ β.hom.app _ :=
    (adj₁.homEquiv_unit L _ (pullbackCompIso g f L).hom).symm.trans
      ((adj₁.homEquiv L _).apply_symm_apply _)
  have h := congr(($(h1)).app U s)
  exact h

theorem pullbackCongr_hom_pullbackSection {f₁ f₂ : T ⟶ X} (heq : f₁ = f₂) {L : X.Modules}
    {U : X.Opens} (e : Γ(L, U)) :
    ((Scheme.Modules.pullbackCongr heq).app L).hom.app (f₁ ⁻¹ᵁ U) (pullbackSection f₁ e) =
      ((Scheme.Modules.pullback f₂).obj L).presheaf.map
        (eqToHom (by rw [heq])).op (pullbackSection f₂ e) := by
  subst heq
  simp [Scheme.Modules.pullbackCongr]

/-- The canonical isomorphism `(pullback k.left).obj ((pullback T.hom).obj L) ≅ (pullback T'.hom).obj L`
for a morphism `k : T' ⟶ T` in `Over X`. -/
def pullbackOverIso (L : X.Modules) {T' T : Over X} (k : T' ⟶ T) :
    (Scheme.Modules.pullback k.left).obj ((Scheme.Modules.pullback T.hom).obj L) ≅
      (Scheme.Modules.pullback T'.hom).obj L :=
  pullbackCompIso k.left T.hom L ≪≫ (Scheme.Modules.pullbackCongr (Over.w k)).app L

/-- Functorial pullback of global sections along a morphism in `Over X`. -/
def pullbackOverMap (L : X.Modules) {T' T : Over X} (k : T' ⟶ T) :
    Γ((Scheme.Modules.pullback T.hom).obj L, ⊤) →+ Γ((Scheme.Modules.pullback T'.hom).obj L, ⊤) :=
  ((pullbackOverIso L k).hom.app ⊤).hom.comp
    (((Scheme.Modules.pullbackPushforwardAdjunction k.left).unit.app
      ((Scheme.Modules.pullback T.hom).obj L)).app ⊤).hom

theorem pullbackOverMap_apply (L : X.Modules) {T' T : Over X} (k : T' ⟶ T)
    (s : Γ((Scheme.Modules.pullback T.hom).obj L, ⊤)) :
    pullbackOverMap L k s = (pullbackOverIso L k).hom.app ⊤ (pullbackSection k.left s) := rfl

theorem presheaf_map_eqToHom_inv {Y : Scheme.{u}} (M : Y.Modules) {U V : Y.Opens}
    (h₁ : U = V) (h₂ : V = U) (s : Γ(M, V)) :
    M.presheaf.map (eqToHom h₂).op (M.presheaf.map (eqToHom h₁).op s) = s := by
  subst h₁; simp

theorem pullbackOverIso_hom_pullbackSection (L : X.Modules) {T' T : Over X} (k : T' ⟶ T)
    {U : X.Opens} (e : Γ(L, U)) :
    (pullbackOverIso L k).hom.app (k.left ⁻¹ᵁ (T.hom ⁻¹ᵁ U))
        (pullbackSection k.left (pullbackSection T.hom e)) =
      ((Scheme.Modules.pullback T'.hom).obj L).presheaf.map
        (eqToHom (show (k.left ≫ T.hom) ⁻¹ᵁ U = T'.hom ⁻¹ᵁ U by rw [Over.w k])).op
        (pullbackSection T'.hom e) := by
  refine (congrArg (((Scheme.Modules.pullbackCongr (Over.w k)).app L).hom.app
    ((k.left ≫ T.hom) ⁻¹ᵁ U)) (pullbackCompIso_hom_pullbackSection k.left T.hom e)).trans ?_
  exact pullbackCongr_hom_pullbackSection (Over.w k) e

theorem modRes_pullbackOverMap (L : X.Modules) {T' T : Over X} (k : T' ⟶ T)
    {U : X.Opens} (s : Γ((Scheme.Modules.pullback T.hom).obj L, ⊤))
    (r : Γ(T.left, T.hom ⁻¹ᵁ U)) (e : Γ(L, U))
    (hs : modRes (le_top : T.hom ⁻¹ᵁ U ≤ ⊤) s = r • pullbackSection T.hom e) :
    modRes (le_top : T'.hom ⁻¹ᵁ U ≤ ⊤) (pullbackOverMap L k s) =
      (T'.left.presheaf.map (eqToHom (show T'.hom ⁻¹ᵁ U = k.left ⁻¹ᵁ T.hom ⁻¹ᵁ U by
        rw [← Over.w k, Scheme.Hom.comp_preimage])).op
        (k.left.app (T.hom ⁻¹ᵁ U) r)) • pullbackSection T'.hom e := by
  have hres : modRes (le_top : T'.hom ⁻¹ᵁ U ≤ ⊤)
      ((pullbackOverIso L k).hom.app ⊤ (pullbackSection k.left s)) =
      (pullbackOverIso L k).hom.app (T'.hom ⁻¹ᵁ U)
        (modRes (le_top : T'.hom ⁻¹ᵁ U ≤ ⊤) (pullbackSection k.left s)) :=
    (app_modRes (pullbackOverIso L k).hom (le_top : T'.hom ⁻¹ᵁ U ≤ ⊤) (pullbackSection k.left s)).symm
  rw [pullbackOverMap_apply, hres]
  have hop : k.left ⁻¹ᵁ (T.hom ⁻¹ᵁ U) = T'.hom ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, Over.w k]
  have h1 : modRes (le_top : T'.hom ⁻¹ᵁ U ≤ ⊤) (pullbackSection k.left s) =
      ((Scheme.Modules.pullback k.left).obj ((Scheme.Modules.pullback T.hom).obj L)).presheaf.map
        (eqToHom hop.symm).op
        (k.left.app (T.hom ⁻¹ᵁ U) r • pullbackSection k.left (pullbackSection T.hom e)) := by
    rw [← pullbackSection_smul, ← hs, ← pullbackSection_modRes]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [h1, Scheme.Modules.map_smul, (pullbackOverIso L k).hom.app_smul]
  congr 1
  have hnat : ∀ {M N : T'.left.Modules} (ψ : M ⟶ N) {U₁ U₂ : T'.left.Opens} (h : U₁ = U₂)
      (x : Γ(M, U₂)), ψ.app U₁ (M.presheaf.map (eqToHom h).op x) =
        N.presheaf.map (eqToHom h).op (ψ.app U₂ x) := by
    rintro M N ψ U₁ _ rfl x; simp
  refine (hnat (pullbackOverIso L k).hom hop.symm _).trans ?_
  refine (congrArg (((Scheme.Modules.pullback T'.hom).obj L).presheaf.map
    (eqToHom hop.symm).op) (pullbackOverIso_hom_pullbackSection L k e)).trans ?_
  exact presheaf_map_eqToHom_inv ((Scheme.Modules.pullback T'.hom).obj L) hop hop.symm
    (pullbackSection T'.hom e)

end PullbackFrame

/-! ### Frame covers, total spaces, and representability -/

section FrameCover

variable {X : Scheme.{u}}

/-- An open cover of `X` together with a frame of `L` on every member. -/
structure FrameCover (L : X.Modules) where
  I : Type u
  V : I → X.Opens
  iSup_eq_top : (⨆ a, V a) = ⊤
  frame : ∀ a, Γ(L, V a)
  isFrame : ∀ a, IsFrame (frame a)

/-- The canonical isomorphism `(f ⁻¹ᵁ U).toScheme ≅ pullback f U.ι`. -/
def pullbackOpenIso {T : Scheme.{u}} (f : T ⟶ X) (U : X.Opens) :
    (f ⁻¹ᵁ U).toScheme ≅ pullback f U.ι :=
  (isPullback_morphismRestrict f U).flip.isoPullback

@[reassoc (attr := simp)]
theorem pullbackOpenIso_hom_fst {T : Scheme.{u}} (f : T ⟶ X) (U : X.Opens) :
    (pullbackOpenIso f U).hom ≫ pullback.fst f U.ι = (f ⁻¹ᵁ U).ι :=
  (isPullback_morphismRestrict f U).flip.isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem pullbackOpenIso_hom_snd {T : Scheme.{u}} (f : T ⟶ X) (U : X.Opens) :
    (pullbackOpenIso f U).hom ≫ pullback.snd f U.ι = f ∣_ U :=
  (isPullback_morphismRestrict f U).flip.isoPullback_hom_snd

/-- Ring isomorphism `Γ(pullback f U.ι, ⊤) ≅ Γ(T, f ⁻¹ᵁ U)`. -/
def pullbackOpenTopIso {T : Scheme.{u}} (f : T ⟶ X) (U : X.Opens) :
    Γ(pullback f U.ι, ⊤) ≅ Γ(T, f ⁻¹ᵁ U) :=
  (Scheme.Γ.mapIso (pullbackOpenIso f U).op) ≪≫ (f ⁻¹ᵁ U).topIso

theorem topIso_inv_homOfLE_appTop {T : Scheme.{u}} {W₁ W₂ : T.Opens} (h : W₁ ≤ W₂)
    (r : Γ(T, W₂)) :
    (T.homOfLE h).appTop (W₂.topIso.inv r) =
      W₁.topIso.inv (T.presheaf.map (homOfLE h).op r) := by
  have e : T.presheaf.map (homOfLE h).op ≫ W₁.topIso.inv = W₂.topIso.inv ≫ (T.homOfLE h).appTop := by
    rw [Scheme.homOfLE_appTop]
    have k : W₁.ι ''ᵁ ⊤ ≤ W₂.ι ''ᵁ ⊤ := T.ι_image_homOfLE_le_ι_image h ⊤
    change T.presheaf.map (homOfLE h).op ≫ T.presheaf.map (homOfLE W₁.ι_image_top.le).op =
      T.presheaf.map (homOfLE W₂.ι_image_top.le).op ≫ T.presheaf.map (homOfLE k).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact (congrArg (fun k => k.hom r) e).symm

theorem morphismRestrict_appTop_topIso_inv {T : Scheme.{u}} (f : T ⟶ X) (U : X.Opens)
    (r : Γ(X, U)) :
    (f ∣_ U).appTop (U.topIso.inv r) = (f ⁻¹ᵁ U).topIso.inv (f.app U r) := by
  have e : U.topIso.inv ≫ (f ∣_ U).appTop = f.app U ≫ (f ⁻¹ᵁ U).topIso.inv := by
    have hι : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
    have hop : (f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = (f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, hι, Scheme.Hom.comp_preimage]
    have h2 : U.ι.app U ≫ (f ∣_ U).app (U.ι ⁻¹ᵁ U) =
        f.app U ≫ (f ⁻¹ᵁ U).ι.app (f ⁻¹ᵁ U) ≫
          (f ⁻¹ᵁ U).toScheme.presheaf.map (eqToHom hop).op := by
      have h := Scheme.Hom.congr_app hι U
      rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h
      exact h.trans (Category.assoc _ _ _)
    have hU : U.ι.app U = U.topIso.inv ≫
        U.toScheme.presheaf.map (homOfLE (show U.ι ⁻¹ᵁ U ≤ ⊤ from le_top)).op := by
      rw [Scheme.Opens.ι_app]
      change X.presheaf.map (homOfLE _).op =
        X.presheaf.map (homOfLE U.ι_image_top.le).op ≫ X.presheaf.map (homOfLE _).op
      rw [← Functor.map_comp]; rfl
    have hfU : (f ⁻¹ᵁ U).ι.app (f ⁻¹ᵁ U) = (f ⁻¹ᵁ U).topIso.inv ≫
        (f ⁻¹ᵁ U).toScheme.presheaf.map (homOfLE (show (f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ ⊤ from le_top)).op := by
      rw [Scheme.Opens.ι_app]
      change T.presheaf.map (homOfLE _).op =
        T.presheaf.map (homOfLE (f ⁻¹ᵁ U).ι_image_top.le).op ≫ T.presheaf.map (homOfLE _).op
      rw [← Functor.map_comp]; rfl
    have htop1 : (f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = ⊤ := by
      rw [hop]; ext x; exact iff_true_intro x.2
    rw [hU, hfU, Category.assoc] at h2
    have hnat : U.toScheme.presheaf.map (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op ≫
        (f ∣_ U).app (U.ι ⁻¹ᵁ U) =
        (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).toScheme.presheaf.map (eqToHom htop1).op :=
      (f ∣_ U).naturality (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op
    rw [hnat, ← Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp] at h2
    have : IsIso ((f ⁻¹ᵁ U).toScheme.presheaf.map (eqToHom htop1).op) := inferInstance
    rw [← cancel_mono ((f ⁻¹ᵁ U).toScheme.presheaf.map (eqToHom htop1).op)]
    exact h2
  exact congrArg (fun k => k.hom r) e

/-- The unique coefficient of a section with respect to a frame on the same open. -/
theorem IsFrame.existsUnique_coef {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e)
    (s : Γ(L, U)) : ∃! r : Γ(X, U), r • e = s := by
  have hb := he le_rfl
  have h1 : modRes (le_rfl : U ≤ U) e = e := congr($(L.presheaf.map_id (op U)) e)
  rw [h1] at hb
  obtain ⟨r, hr⟩ := hb.2 s
  exact ⟨r, hr, fun r' hr' => hb.1 (hr'.trans hr.symm)⟩

/-- The coefficient of `s` in the frame `e`. -/
def IsFrame.coef {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e) (s : Γ(L, U)) :
    Γ(X, U) :=
  (he.existsUnique_coef s).choose

theorem IsFrame.coef_smul {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e)
    (s : Γ(L, U)) : he.coef s • e = s :=
  (he.existsUnique_coef s).choose_spec.1

theorem IsFrame.coef_eq {L : X.Modules} {U : X.Opens} {e : Γ(L, U)} (he : IsFrame e)
    {r : Γ(X, U)} {s : Γ(L, U)} (h : r • e = s) : he.coef s = r :=
  ((he.existsUnique_coef s).choose_spec.2 r h).symm

theorem modRes_units_smul {L : X.Modules} {U V : X.Opens} (h : V ≤ U) (u : Γ(X, U)ˣ)
    (s : Γ(L, U)) : modRes h (u • s) = secRes h u • modRes h s :=
  modRes_smul h (u : Γ(X, U)) s

namespace FrameCover

variable {L : X.Modules} (F : FrameCover L)

/-- The transition unit `u a b` on `F.V a ⊓ F.V b` with `e b = u a b • e a`. -/
def transitionUnit (a b : F.I) : Γ(X, F.V a ⊓ F.V b)ˣ :=
  ((F.isFrame a).res inf_le_left |>.existsUnique_unit ((F.isFrame b).res inf_le_right)).choose

theorem frame_change (a b : F.I) :
    modRes (inf_le_right : F.V a ⊓ F.V b ≤ F.V b) (F.frame b) =
      F.transitionUnit a b • modRes (inf_le_left : F.V a ⊓ F.V b ≤ F.V a) (F.frame a) :=
  ((F.isFrame a).res inf_le_left |>.existsUnique_unit ((F.isFrame b).res inf_le_right)).choose_spec.1

theorem transitionUnit_unique (a b : F.I) {u : Γ(X, F.V a ⊓ F.V b)ˣ}
    (hu : modRes (inf_le_right : F.V a ⊓ F.V b ≤ F.V b) (F.frame b) =
      u • modRes (inf_le_left : F.V a ⊓ F.V b ≤ F.V a) (F.frame a)) :
    u = F.transitionUnit a b :=
  ((F.isFrame a).res inf_le_left |>.existsUnique_unit ((F.isFrame b).res inf_le_right)).choose_spec.2
    u hu

theorem transitionUnit_cocycle (a b c : F.I) :
    secRes (inf_le_left : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a ⊓ F.V b) (F.transitionUnit a b) *
      secRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        F.V a ⊓ F.V b ⊓ F.V c ≤ F.V b ⊓ F.V c) (F.transitionUnit b c) =
    secRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a ⊓ F.V c) (F.transitionUnit a c) := by
  have ha : IsFrame (modRes (inf_le_left.trans inf_le_left : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a)
      (F.frame a)) := (F.isFrame a).res _
  have hab := congrArg (modRes (inf_le_left : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a ⊓ F.V b))
    (F.frame_change a b)
  have hbc := congrArg (modRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
    F.V a ⊓ F.V b ⊓ F.V c ≤ F.V b ⊓ F.V c)) (F.frame_change b c)
  have hac := congrArg (modRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
    F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a ⊓ F.V c)) (F.frame_change a c)
  rw [modRes_modRes, modRes_units_smul, modRes_modRes] at hab hbc hac
  have h1 : modRes (inf_le_right : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V c) (F.frame c) =
      (secRes (inf_le_left : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V a ⊓ F.V b) (F.transitionUnit a b) *
        secRes (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (F.transitionUnit b c)) •
      modRes (inf_le_left.trans inf_le_left) (F.frame a) := by
    rw [hbc, hab, ← mul_smul, mul_comm]
  have h2 : modRes (inf_le_right : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V c) (F.frame c) =
      secRes (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (F.transitionUnit a c) •
      modRes (inf_le_left.trans inf_le_left) (F.frame a) := hac
  have huniq := ha.existsUnique_unit ((F.isFrame c).res (inf_le_right : F.V a ⊓ F.V b ⊓ F.V c ≤ F.V c))
  exact (huniq.choose_spec.2 _ h1).trans (huniq.choose_spec.2 _ h2).symm

/-- The unit cocycle on `F.V` associated to the local frames `F.frame`. -/
def cocycle : UnitCocycle F.V where
  unit a b := frameTop (F.V a ⊓ F.V b) (F.transitionUnit a b)
  cocycle a b c := by
    simp only [unitsMap, ← frameTop_secRes, ← map_mul, F.transitionUnit_cocycle]

/-- The open cover of `X` by the opens `F.V a`. -/
abbrev openCover : Scheme.OpenCover.{u} X := openCoverOfOpens F.V F.iSup_eq_top

/-- The transition unit on the fibre product `pullback (F.openCover.f a) (F.openCover.f b)`. -/
def overlapUnit (a b : F.I) :
    Γ(pullback (F.openCover.f a) (F.openCover.f b), ⊤)ˣ :=
  gluedLineOverlapUnit F.cocycle F.iSup_eq_top a b

/-- The total space of `L` glued from the frames `F.frame`. -/
def lineTotal : Over X := gluedLine F.cocycle F.iSup_eq_top

/-- The `LineAtlas` of `F.lineTotal` over `F.openCover`. -/
def lineAtlas : LineAtlas F.openCover F.lineTotal F.overlapUnit :=
  gluedLineAtlas F.cocycle F.iSup_eq_top

/-- The zero section of `F.lineTotal` as a morphism in `Over X`. -/
abbrev zeroHom : Over.mk (𝟙 X) ⟶ F.lineTotal := F.lineAtlas.zeroHom

/-- The complement of the zero section of `F.lineTotal`. -/
def punctured : Over X := F.lineAtlas.punctured

/-- The inclusion of the complement of the zero section into `F.lineTotal`. -/
def puncturedι : F.punctured ⟶ F.lineTotal := F.lineAtlas.puncturedι

instance : IsOpenImmersion F.puncturedι.left :=
  inferInstanceAs (IsOpenImmersion F.lineAtlas.puncturedOpen.ι)

/-- The local trivializations of `F.punctured` over `F.openCover`. -/
def puncturedTrivialization : LineTrivialization F.openCover F.punctured :=
  F.lineAtlas.puncturedChart

/-- The transition law of `F.punctured` over `F.openCover`. -/
theorem punctured_isLineTransition :
    IsLineTransition F.puncturedTrivialization F.overlapUnit :=
  fun a b _ m s t hs ht => F.lineAtlas.puncturedChart_change a b m s t hs ht

/-! ### Representability by global sections of the pullback sheaf -/

/-- Existence and uniqueness of the global section of `(Scheme.Modules.pullback T.hom).obj L`
associated to a compatible family of functions on `pullback T.hom (F.V a).ι`. -/
theorem existsUnique_sectionsToGlobal (T : Over X)
    (z : LineAtlas.Sections (𝒰 := F.openCover) F.overlapUnit T) :
    ∃! s : Γ((Scheme.Modules.pullback T.hom).obj L, ⊤),
      ∀ a : F.I, modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) s =
        (pullbackOpenTopIso T.hom (F.V a)).hom (z.1 a) • pullbackSection T.hom (F.frame a) := by
  let M := (Scheme.Modules.pullback T.hom).obj L
  let r : ∀ a, Γ(T.left, T.hom ⁻¹ᵁ F.V a) := fun a => (pullbackOpenTopIso T.hom (F.V a)).hom (z.1 a)
  have hcov : ⊤ ≤ ⨆ a, T.hom ⁻¹ᵁ F.V a := by
    intro x _
    have hx : T.hom x ∈ ⨆ a, F.V a := F.iSup_eq_top.symm ▸ trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  have hcompat : ∀ a b : F.I,
      modRes (inf_le_left : T.hom ⁻¹ᵁ F.V a ⊓ T.hom ⁻¹ᵁ F.V b ≤ T.hom ⁻¹ᵁ F.V a)
        (r a • pullbackSection T.hom (F.frame a)) =
      modRes (inf_le_right : T.hom ⁻¹ᵁ F.V a ⊓ T.hom ⁻¹ᵁ F.V b ≤ T.hom ⁻¹ᵁ F.V b)
        (r b • pullbackSection T.hom (F.frame b)) := by
    intro a b
    let W := T.hom ⁻¹ᵁ (F.V a ⊓ F.V b)
    have hWa : W ≤ T.hom ⁻¹ᵁ F.V a := fun _ hx => hx.1
    have hWb : W ≤ T.hom ⁻¹ᵁ F.V b := fun _ hx => hx.2
    let k : W.toScheme ⟶ T.left := W.ι
    let s : W.toScheme ⟶ (F.V a).toScheme :=
      (T.hom ∣_ (F.V a ⊓ F.V b)) ≫ X.homOfLE (inf_le_left : F.V a ⊓ F.V b ≤ F.V a)
    let t : W.toScheme ⟶ (F.V b).toScheme :=
      (T.hom ∣_ (F.V a ⊓ F.V b)) ≫ X.homOfLE (inf_le_right : F.V a ⊓ F.V b ≤ F.V b)
    have hs : k ≫ T.hom = s ≫ (F.V a).ι := by
      rw [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    have ht : k ≫ T.hom = t ≫ (F.V b).ι := by
      rw [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    have hz := z.2 a b k s t hs ht
    have hlift_a : pullback.lift k s hs =
        T.left.homOfLE hWa ≫ (pullbackOpenIso T.hom (F.V a)).hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullbackOpenIso_hom_fst, Scheme.homOfLE_ι]
      · rw [pullback.lift_snd, Category.assoc, pullbackOpenIso_hom_snd]
        rw [← cancel_mono (F.V a).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          morphismRestrict_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    have hlift_b : pullback.lift k t ht =
        T.left.homOfLE hWb ≫ (pullbackOpenIso T.hom (F.V b)).hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullbackOpenIso_hom_fst, Scheme.homOfLE_ι]
      · rw [pullback.lift_snd, Category.assoc, pullbackOpenIso_hom_snd]
        rw [← cancel_mono (F.V b).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          morphismRestrict_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    have hlift_ab : pullback.lift s t (hs.symm.trans ht) =
        (T.hom ∣_ (F.V a ⊓ F.V b)) ≫ (isPullback_opens_inf (F.V a) (F.V b)).isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
    have hu : (unitsMap (pullback.lift s t (hs.symm.trans ht)) (F.overlapUnit a b) : Γ(W.toScheme, ⊤)) =
        W.topIso.inv (T.hom.app (F.V a ⊓ F.V b) (F.transitionUnit a b)) := by
      rw [hlift_ab, overlapUnit, gluedLineOverlapUnit, ← unitsMap_comp, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      exact morphismRestrict_appTop_topIso_inv T.hom (F.V a ⊓ F.V b) (F.transitionUnit a b)
    have hza : (pullback.lift k s hs).appTop (z.1 a) =
        W.topIso.inv (T.left.presheaf.map (homOfLE hWa).op (r a)) := by
      rw [hlift_a, appTop_comp_apply, ← topIso_inv_homOfLE_appTop]
      congr 1
      change (pullbackOpenIso T.hom (F.V a)).hom.appTop (z.1 a) =
        (T.hom ⁻¹ᵁ F.V a).topIso.inv ((T.hom ⁻¹ᵁ F.V a).topIso.hom
          ((pullbackOpenIso T.hom (F.V a)).hom.appTop (z.1 a)))
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
    have hzb : (pullback.lift k t ht).appTop (z.1 b) =
        W.topIso.inv (T.left.presheaf.map (homOfLE hWb).op (r b)) := by
      rw [hlift_b, appTop_comp_apply, ← topIso_inv_homOfLE_appTop]
      congr 1
      change (pullbackOpenIso T.hom (F.V b)).hom.appTop (z.1 b) =
        (T.hom ⁻¹ᵁ F.V b).topIso.inv ((T.hom ⁻¹ᵁ F.V b).topIso.hom
          ((pullbackOpenIso T.hom (F.V b)).hom.appTop (z.1 b)))
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
    rw [hza, hzb, hu, ← map_mul] at hz
    have hreq : T.left.presheaf.map (homOfLE hWa).op (r a) =
        T.hom.app (F.V a ⊓ F.V b) (F.transitionUnit a b) *
          T.left.presheaf.map (homOfLE hWb).op (r b) :=
      (ConcreteCategory.bijective_of_isIso W.topIso.inv).1 hz
    rw [modRes_smul, modRes_smul]
    change T.left.presheaf.map (homOfLE hWa).op (r a) •
        modRes hWa (pullbackSection T.hom (F.frame a)) =
      T.left.presheaf.map (homOfLE hWb).op (r b) •
        modRes hWb (pullbackSection T.hom (F.frame b))
    rw [pullbackSection_modRes T.hom (inf_le_left : F.V a ⊓ F.V b ≤ F.V a),
      pullbackSection_modRes T.hom (inf_le_right : F.V a ⊓ F.V b ≤ F.V b),
      F.frame_change a b, pullbackSection_units_smul, hreq, mul_smul, smul_comm]
  exact TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ (fun a => T.hom ⁻¹ᵁ F.V a) ⊤
    (fun a => homOfLE le_top) hcov (fun a => r a • pullbackSection T.hom (F.frame a)) hcompat

/-- Convert a compatible family of functions on `pullback T.hom (F.V a).ι` to a global section of
`(Scheme.Modules.pullback T.hom).obj L`. -/
def sectionsToGlobal (T : Over X)
    (z : LineAtlas.Sections (𝒰 := F.openCover) F.overlapUnit T) :
    Γ((Scheme.Modules.pullback T.hom).obj L, ⊤) :=
  (F.existsUnique_sectionsToGlobal T z).choose

theorem modRes_sectionsToGlobal (T : Over X)
    (z : LineAtlas.Sections (𝒰 := F.openCover) F.overlapUnit T) (a : F.I) :
    modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) (F.sectionsToGlobal T z) =
      (pullbackOpenTopIso T.hom (F.V a)).hom (z.1 a) • pullbackSection T.hom (F.frame a) :=
  (F.existsUnique_sectionsToGlobal T z).choose_spec.1 a

/-- Convert a global section of `(Scheme.Modules.pullback T.hom).obj L` to a compatible family
of functions on `pullback T.hom (F.V a).ι`. -/
def globalToSections (T : Over X) (s : Γ((Scheme.Modules.pullback T.hom).obj L, ⊤)) :
    LineAtlas.Sections (𝒰 := F.openCover) F.overlapUnit T := by
  let r : ∀ a, Γ(T.left, T.hom ⁻¹ᵁ F.V a) :=
    fun a => ((F.isFrame a).pullback T.hom).coef (modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) s)
  have hr : ∀ a, r a • pullbackSection T.hom (F.frame a) =
      modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) s := fun a =>
    ((F.isFrame a).pullback T.hom).coef_smul _
  refine ⟨fun a => (pullbackOpenTopIso T.hom (F.V a)).inv (r a), ?_⟩
  intro a b W k p q hp hq
  let Uab := T.hom ⁻¹ᵁ (F.V a ⊓ F.V b)
  have hUa : Uab ≤ T.hom ⁻¹ᵁ F.V a := fun _ hx => hx.1
  have hUb : Uab ≤ T.hom ⁻¹ᵁ F.V b := fun _ hx => hx.2
  have hreq : T.left.presheaf.map (homOfLE hUa).op (r a) =
      T.hom.app (F.V a ⊓ F.V b) (F.transitionUnit a b) *
        T.left.presheaf.map (homOfLE hUb).op (r b) := by
    have hb := ((F.isFrame a).pullback T.hom) hUa
    apply hb.1
    have h1 := congrArg (modRes hUa) (hr a)
    have h2 := congrArg (modRes hUb) (hr b)
    rw [modRes_smul, modRes_modRes] at h1 h2
    dsimp only
    rw [h1, ← h2, pullbackSection_modRes T.hom (inf_le_right : F.V a ⊓ F.V b ≤ F.V b),
      F.frame_change a b, pullbackSection_units_smul,
      ← pullbackSection_modRes T.hom (inf_le_left : F.V a ⊓ F.V b ≤ F.V a), mul_smul, smul_comm]
  have hrange : Set.range k ⊆ (Uab : Set T.left) := by
    rintro _ ⟨w, rfl⟩
    have hwa : T.hom (k w) ∈ F.V a := by
      rw [← Scheme.Hom.comp_apply, hp, Scheme.Hom.comp_apply]
      exact (p w).2
    have hwb : T.hom (k w) ∈ F.V b := by
      rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply]
      exact (q w).2
    exact ⟨hwa, hwb⟩
  let l : W ⟶ Uab.toScheme := IsOpenImmersion.lift Uab.ι k (by rwa [Uab.range_ι])
  have hl : l ≫ Uab.ι = k := IsOpenImmersion.lift_fac _ _ _
  have hlift_a : pullback.lift k p hp =
      l ≫ T.left.homOfLE hUa ≫ (pullbackOpenIso T.hom (F.V a)).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackOpenIso_hom_fst,
        Scheme.homOfLE_ι, hl]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackOpenIso_hom_snd,
        ← cancel_mono (F.V a).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι_assoc, ← Category.assoc, hl, hp]
  have hlift_b : pullback.lift k q hq =
      l ≫ T.left.homOfLE hUb ≫ (pullbackOpenIso T.hom (F.V b)).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackOpenIso_hom_fst,
        Scheme.homOfLE_ι, hl]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackOpenIso_hom_snd,
        ← cancel_mono (F.V b).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι_assoc, ← Category.assoc, hl, hq]
  have hlift_ab : pullback.lift p q (hp.symm.trans hq) =
      l ≫ (T.hom ∣_ (F.V a ⊓ F.V b)) ≫ (isPullback_opens_inf (F.V a) (F.V b)).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
        ← cancel_mono (F.V a).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι, ← Category.assoc, hl, hp]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
        ← cancel_mono (F.V b).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι, ← Category.assoc, hl, hq]
  have ha_val : (pullback.lift k p hp).appTop ((pullbackOpenTopIso T.hom (F.V a)).inv (r a)) =
      l.appTop (Uab.topIso.inv (T.left.presheaf.map (homOfLE hUa).op (r a))) := by
    rw [hlift_a, appTop_comp_apply, appTop_comp_apply]
    congr 1
    rw [← topIso_inv_homOfLE_appTop]
    congr 1
    change ((pullbackOpenIso T.hom (F.V a)).hom ≫ (pullbackOpenIso T.hom (F.V a)).inv).appTop _ = _
    rw [Iso.hom_inv_id]; rfl
  have hb_val : (pullback.lift k q hq).appTop ((pullbackOpenTopIso T.hom (F.V b)).inv (r b)) =
      l.appTop (Uab.topIso.inv (T.left.presheaf.map (homOfLE hUb).op (r b))) := by
    rw [hlift_b, appTop_comp_apply, appTop_comp_apply]
    congr 1
    rw [← topIso_inv_homOfLE_appTop]
    congr 1
    change ((pullbackOpenIso T.hom (F.V b)).hom ≫ (pullbackOpenIso T.hom (F.V b)).inv).appTop _ = _
    rw [Iso.hom_inv_id]; rfl
  have hu_val : (unitsMap (pullback.lift p q (hp.symm.trans hq)) (F.overlapUnit a b) : Γ(W, ⊤)) =
      l.appTop (Uab.topIso.inv (T.hom.app (F.V a ⊓ F.V b) (F.transitionUnit a b))) := by
    rw [hlift_ab, overlapUnit, gluedLineOverlapUnit, ← unitsMap_comp, Category.assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change (l ≫ T.hom ∣_ (F.V a ⊓ F.V b)).appTop ((F.V a ⊓ F.V b).topIso.inv (F.transitionUnit a b)) = _
    rw [appTop_comp_apply, morphismRestrict_appTop_topIso_inv]
  rw [ha_val, hb_val, hu_val, ← map_mul, ← map_mul, hreq]

/-- Compatible families of functions on `T` are in bijection with global sections of the pullback
of `L` along `T.hom`. -/
def sectionsEquivGlobal (T : Over X) :
    LineAtlas.Sections (𝒰 := F.openCover) F.overlapUnit T ≃
      Γ((Scheme.Modules.pullback T.hom).obj L, ⊤) where
  toFun := F.sectionsToGlobal T
  invFun := F.globalToSections T
  left_inv z := by
    apply Subtype.ext
    funext a
    apply (ConcreteCategory.bijective_of_isIso (pullbackOpenTopIso T.hom (F.V a)).hom).1
    have hinv : (pullbackOpenTopIso T.hom (F.V a)).hom
        ((F.globalToSections T (F.sectionsToGlobal T z)).1 a) =
        ((F.isFrame a).pullback T.hom).coef
          (modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) (F.sectionsToGlobal T z)) := by
      exact (pullbackOpenTopIso T.hom (F.V a)).inv_hom_id_apply _
    rw [hinv]
    exact ((F.isFrame a).pullback T.hom).coef_eq (F.modRes_sectionsToGlobal T z a).symm
  right_inv s := by
    let M := (Scheme.Modules.pullback T.hom).obj L
    have hcov : ⊤ ≤ ⨆ a, T.hom ⁻¹ᵁ F.V a := by
      intro x _
      have hx : T.hom x ∈ ⨆ a, F.V a := F.iSup_eq_top.symm ▸ trivial
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨a, ha⟩
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun a => T.hom ⁻¹ᵁ F.V a) ⊤
      (fun a => homOfLE le_top) hcov _ _ fun a => ?_
    change modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) (F.sectionsToGlobal T (F.globalToSections T s)) =
      modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) s
    rw [F.modRes_sectionsToGlobal T (F.globalToSections T s) a]
    have hinv : (pullbackOpenTopIso T.hom (F.V a)).hom ((F.globalToSections T s).1 a) =
        ((F.isFrame a).pullback T.hom).coef (modRes (le_top : T.hom ⁻¹ᵁ F.V a ≤ ⊤) s) := by
      exact (pullbackOpenTopIso T.hom (F.V a)).inv_hom_id_apply _
    rw [hinv]
    exact ((F.isFrame a).pullback T.hom).coef_smul _

/-- The total space `F.lineTotal` represents global sections of the pullback of `L`. -/
def lineTotalEquiv (T : Over X) :
    (T ⟶ F.lineTotal) ≃ Γ((Scheme.Modules.pullback T.hom).obj L, ⊤) :=
  (F.lineAtlas.lineHomEquiv T).trans (F.sectionsEquivGlobal T)

/-- Naturality of `lineTotalEquiv` in `T : Over X`. -/
theorem lineTotalEquiv_comp {T' T : Over X} (k : T' ⟶ T) (m : T ⟶ F.lineTotal) :
    F.lineTotalEquiv T' (k ≫ m) = pullbackOverMap L k (F.lineTotalEquiv T m) := by
  let M' := (Scheme.Modules.pullback T'.hom).obj L
  have hcov : ⊤ ≤ ⨆ a, T'.hom ⁻¹ᵁ F.V a := by
    intro x _
    have hx : T'.hom x ∈ ⨆ a, F.V a := F.iSup_eq_top.symm ▸ trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M'.isSheaf⟩ (fun a => T'.hom ⁻¹ᵁ F.V a) ⊤
    (fun a => homOfLE le_top) hcov _ _ fun a => ?_
  change modRes (le_top : T'.hom ⁻¹ᵁ F.V a ≤ ⊤) (F.lineTotalEquiv T' (k ≫ m)) =
    modRes (le_top : T'.hom ⁻¹ᵁ F.V a ≤ ⊤) (pullbackOverMap L k (F.lineTotalEquiv T m))
  have hL := F.modRes_sectionsToGlobal T' (F.lineAtlas.lineHomEquiv T' (k ≫ m)) a
  have hR := modRes_pullbackOverMap L k (F.lineTotalEquiv T m)
    ((pullbackOpenTopIso T.hom (F.V a)).hom ((F.lineAtlas.lineHomEquiv T m).1 a))
    (F.frame a) (F.modRes_sectionsToGlobal T (F.lineAtlas.lineHomEquiv T m) a)
  rw [lineTotalEquiv, Equiv.trans_apply, sectionsEquivGlobal, Equiv.coe_fn_mk, hL, hR]
  congr 1
  -- Compare the two pulled-back local coordinates on `T'.hom ⁻¹ᵁ F.V a`
  have hcomp := F.lineAtlas.lineHomEquiv_comp k m a
  rw [hcomp]
  let p : pullback T'.hom (F.V a).ι ⟶ pullback T.hom (F.V a).ι :=
    pullback.lift (pullback.fst T'.hom (F.V a).ι ≫ k.left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])
  have hop : k.left ⁻¹ᵁ (T.hom ⁻¹ᵁ F.V a) = T'.hom ⁻¹ᵁ F.V a := by
    rw [← Scheme.Hom.comp_preimage, Over.w k]
  let k' : (T'.hom ⁻¹ᵁ F.V a).toScheme ⟶ (T.hom ⁻¹ᵁ F.V a).toScheme :=
    (T'.left.isoOfEq hop.symm).hom ≫ (k.left ∣_ (T.hom ⁻¹ᵁ F.V a))
  have hsq : (pullbackOpenIso T'.hom (F.V a)).hom ≫ p =
      k' ≫ (pullbackOpenIso T.hom (F.V a)).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullbackOpenIso_hom_fst_assoc,
        Category.assoc, pullbackOpenIso_hom_fst, Category.assoc, morphismRestrict_ι,
        Scheme.isoOfEq_hom_ι_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullbackOpenIso_hom_snd,
        Category.assoc, pullbackOpenIso_hom_snd, ← cancel_mono (F.V a).ι,
        morphismRestrict_ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc, Over.w k]
  apply (ConcreteCategory.bijective_of_isIso (T'.hom ⁻¹ᵁ F.V a).topIso.inv).1
  have h1 : (T'.hom ⁻¹ᵁ F.V a).topIso.inv
      ((pullbackOpenTopIso T'.hom (F.V a)).hom (p.appTop ((F.lineAtlas.lineHomEquiv T m).1 a))) =
      ((pullbackOpenIso T'.hom (F.V a)).hom ≫ p).appTop ((F.lineAtlas.lineHomEquiv T m).1 a) := by
    rw [appTop_comp_apply]
    exact (T'.hom ⁻¹ᵁ F.V a).topIso.hom_inv_id_apply _
  rw [h1, hsq, appTop_comp_apply]
  have h2 : (pullbackOpenIso T.hom (F.V a)).hom.appTop ((F.lineAtlas.lineHomEquiv T m).1 a) =
      (T.hom ⁻¹ᵁ F.V a).topIso.inv
        ((pullbackOpenTopIso T.hom (F.V a)).hom ((F.lineAtlas.lineHomEquiv T m).1 a)) :=
    ((T.hom ⁻¹ᵁ F.V a).topIso.hom_inv_id_apply _).symm
  rw [h2]
  change ((T'.left.isoOfEq hop.symm).hom ≫ (k.left ∣_ (T.hom ⁻¹ᵁ F.V a))).appTop _ = _
  rw [appTop_comp_apply, morphismRestrict_appTop_topIso_inv]
  exact topIso_inv_homOfLE_appTop (h := hop.ge) _

/-- The zero section corresponds to `0` under `lineTotalEquiv`. -/
theorem lineTotalEquiv_zeroHom : F.lineTotalEquiv _ F.zeroHom = 0 := by
  let M := (Scheme.Modules.pullback (Over.mk (𝟙 X)).hom).obj L
  have hcov : ⊤ ≤ ⨆ a, (Over.mk (𝟙 X)).hom ⁻¹ᵁ F.V a := by
    intro x _
    have hx : (Over.mk (𝟙 X)).hom x ∈ ⨆ a, F.V a := F.iSup_eq_top.symm ▸ trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun a => (Over.mk (𝟙 X)).hom ⁻¹ᵁ F.V a) ⊤
    (fun a => homOfLE le_top) hcov _ _ fun a => ?_
  change modRes (le_top : (Over.mk (𝟙 X)).hom ⁻¹ᵁ F.V a ≤ ⊤) (F.lineTotalEquiv _ F.zeroHom) =
    modRes (le_top : (Over.mk (𝟙 X)).hom ⁻¹ᵁ F.V a ≤ ⊤) 0
  rw [lineTotalEquiv, Equiv.trans_apply, sectionsEquivGlobal, Equiv.coe_fn_mk,
    F.modRes_sectionsToGlobal, F.lineAtlas.lineHomEquiv_zeroHom, map_zero, zero_smul]
  exact (map_zero _).symm

/-! ### Independence of the frame cover -/

/-- Canonical isomorphism between the total spaces built from two frame covers of the same line
sheaf `L`. -/
def lineTotalIso (F₁ F₂ : FrameCover L) : F₁.lineTotal ≅ F₂.lineTotal where
  hom := (F₂.lineTotalEquiv F₁.lineTotal).symm (F₁.lineTotalEquiv F₁.lineTotal (𝟙 _))
  inv := (F₁.lineTotalEquiv F₂.lineTotal).symm (F₂.lineTotalEquiv F₂.lineTotal (𝟙 _))
  hom_inv_id := by
    apply (F₁.lineTotalEquiv F₁.lineTotal).injective
    rw [F₁.lineTotalEquiv_comp, Equiv.apply_symm_apply, ← F₂.lineTotalEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (F₂.lineTotalEquiv F₂.lineTotal).injective
    rw [F₂.lineTotalEquiv_comp, Equiv.apply_symm_apply, ← F₁.lineTotalEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]

theorem lineTotalEquiv_comp_lineTotalIso_hom (F₁ F₂ : FrameCover L) {T : Over X}
    (m : T ⟶ F₁.lineTotal) :
    F₂.lineTotalEquiv T (m ≫ (F₁.lineTotalIso F₂).hom) = F₁.lineTotalEquiv T m := by
  rw [F₂.lineTotalEquiv_comp, lineTotalIso, Equiv.apply_symm_apply, ← F₁.lineTotalEquiv_comp,
    Category.comp_id]

theorem zeroHom_comp_lineTotalIso_hom (F₁ F₂ : FrameCover L) :
    F₁.zeroHom ≫ (F₁.lineTotalIso F₂).hom = F₂.zeroHom := by
  apply (F₂.lineTotalEquiv _).injective
  rw [F₁.lineTotalEquiv_comp_lineTotalIso_hom F₂, F₁.lineTotalEquiv_zeroHom,
    F₂.lineTotalEquiv_zeroHom]

theorem lineTotalIso_preimage_puncturedOpen (F₁ F₂ : FrameCover L) :
    (F₁.lineTotalIso F₂).hom.left ⁻¹ᵁ F₂.lineAtlas.puncturedOpen = F₁.lineAtlas.puncturedOpen := by
  ext y
  change ¬ (F₁.lineTotalIso F₂).hom.left y ∈ Set.range F₂.lineAtlas.lineZero ↔
    ¬ y ∈ Set.range F₁.lineAtlas.lineZero
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have h0 : (F₁.lineTotalIso F₂).hom.left (F₁.lineAtlas.lineZero x) = F₂.lineAtlas.lineZero x := by
      have := congrArg (fun m : Over.mk (𝟙 X) ⟶ F₂.lineTotal => m.left x)
        (F₁.zeroHom_comp_lineTotalIso_hom F₂)
      exact this
    have hinj : Function.Injective (F₁.lineTotalIso F₂).hom.left := by
      intro a b hab
      have := congrArg (F₁.lineTotalIso F₂).inv.left hab
      simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id, Over.id_left] at this
      exact this
    exact hinj (h0.trans hx)
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    have h0 : (F₁.lineTotalIso F₂).hom.left (F₁.lineAtlas.lineZero x) = F₂.lineAtlas.lineZero x := by
      have := congrArg (fun m : Over.mk (𝟙 X) ⟶ F₂.lineTotal => m.left x)
        (F₁.zeroHom_comp_lineTotalIso_hom F₂)
      exact this
    exact h0.symm

/-- Canonical isomorphism between the punctured bundles built from two frame covers of `L`. -/
def puncturedIso (F₁ F₂ : FrameCover L) : F₁.punctured ≅ F₂.punctured := by
  let f := (F₁.lineTotalIso F₂).hom.left
  let g := (F₁.lineTotalIso F₂).inv.left
  have hf : f ⁻¹ᵁ F₂.lineAtlas.puncturedOpen = F₁.lineAtlas.puncturedOpen :=
    F₁.lineTotalIso_preimage_puncturedOpen F₂
  have hg : g ⁻¹ᵁ F₁.lineAtlas.puncturedOpen = F₂.lineAtlas.puncturedOpen :=
    F₂.lineTotalIso_preimage_puncturedOpen F₁
  let toLeft : F₁.punctured.left ⟶ F₂.punctured.left :=
    (F₁.lineTotal.left.isoOfEq hf.symm).hom ≫ (f ∣_ F₂.lineAtlas.puncturedOpen)
  let invLeft : F₂.punctured.left ⟶ F₁.punctured.left :=
    (F₂.lineTotal.left.isoOfEq hg.symm).hom ≫ (g ∣_ F₁.lineAtlas.puncturedOpen)
  have hto_ι : toLeft ≫ F₂.puncturedι.left = F₁.puncturedι.left ≫ f := by
    change ((F₁.lineTotal.left.isoOfEq hf.symm).hom ≫ (f ∣_ F₂.lineAtlas.puncturedOpen)) ≫
      F₂.lineAtlas.puncturedOpen.ι = F₁.lineAtlas.puncturedOpen.ι ≫ f
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hinv_ι : invLeft ≫ F₁.puncturedι.left = F₂.puncturedι.left ≫ g := by
    change ((F₂.lineTotal.left.isoOfEq hg.symm).hom ≫ (g ∣_ F₁.lineAtlas.puncturedOpen)) ≫
      F₁.lineAtlas.puncturedOpen.ι = F₂.lineAtlas.puncturedOpen.ι ≫ g
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  refine Over.isoMk ⟨toLeft, invLeft, ?_, ?_⟩ ?_
  · rw [← cancel_mono F₁.puncturedι.left, Category.assoc, hinv_ι, ← Category.assoc, hto_ι,
      Category.assoc, Category.id_comp]
    have hfg : f ≫ g = 𝟙 _ := by
      change (F₁.lineTotalIso F₂).hom.left ≫ (F₁.lineTotalIso F₂).inv.left = 𝟙 _
      rw [← Over.comp_left, Iso.hom_inv_id]; rfl
    rw [hfg, Category.comp_id]
  · rw [← cancel_mono F₂.puncturedι.left, Category.assoc, hto_ι, ← Category.assoc, hinv_ι,
      Category.assoc, Category.id_comp]
    have hgf : g ≫ f = 𝟙 _ := by
      change (F₁.lineTotalIso F₂).inv.left ≫ (F₁.lineTotalIso F₂).hom.left = 𝟙 _
      rw [← Over.comp_left, Iso.inv_hom_id]; rfl
    rw [hgf, Category.comp_id]
  · change toLeft ≫ (F₂.puncturedι.left ≫ F₂.lineTotal.hom) =
      F₁.puncturedι.left ≫ F₁.lineTotal.hom
    rw [← Category.assoc, hto_ι, Category.assoc, Over.w]

end FrameCover

/-! ### Intrinsic total space and punctured bundle of a line sheaf -/

/-- Every line sheaf admits a frame cover. -/
theorem IsLineSheaf.nonempty_frameCover {L : X.Modules} (hL : IsLineSheaf L) :
    Nonempty (FrameCover L) := by
  choose U hx e he using isLineSheaf_iff.mp hL
  refine ⟨⟨X, U, ?_, e, he⟩⟩
  rw [eq_top_iff]
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- The total space of a line sheaf `L` over `X`. -/
def lineBundle (L : X.Modules) (hL : IsLineSheaf L) : Over X :=
  hL.nonempty_frameCover.some.lineTotal

/-- The zero section of `lineBundle L hL`. -/
def lineBundleZero (L : X.Modules) (hL : IsLineSheaf L) : Over.mk (𝟙 X) ⟶ lineBundle L hL :=
  hL.nonempty_frameCover.some.zeroHom

/-- `lineBundle L hL` represents global sections of `(Scheme.Modules.pullback T.hom).obj L`. -/
def lineBundleEquiv (L : X.Modules) (hL : IsLineSheaf L) (T : Over X) :
    (T ⟶ lineBundle L hL) ≃ Γ((Scheme.Modules.pullback T.hom).obj L, ⊤) :=
  hL.nonempty_frameCover.some.lineTotalEquiv T

theorem lineBundleEquiv_comp (L : X.Modules) (hL : IsLineSheaf L) {T' T : Over X} (k : T' ⟶ T)
    (m : T ⟶ lineBundle L hL) :
    lineBundleEquiv L hL T' (k ≫ m) = pullbackOverMap L k (lineBundleEquiv L hL T m) :=
  hL.nonempty_frameCover.some.lineTotalEquiv_comp k m

theorem lineBundleEquiv_zero (L : X.Modules) (hL : IsLineSheaf L) :
    lineBundleEquiv L hL _ (lineBundleZero L hL) = 0 :=
  hL.nonempty_frameCover.some.lineTotalEquiv_zeroHom

/-- The complement of the zero section of a line sheaf `L` over `X`. -/
def puncturedLineBundle (L : X.Modules) (hL : IsLineSheaf L) : Over X :=
  hL.nonempty_frameCover.some.punctured

/-- The open immersion of `puncturedLineBundle L hL` into `lineBundle L hL`. -/
def puncturedLineBundleι (L : X.Modules) (hL : IsLineSheaf L) :
    puncturedLineBundle L hL ⟶ lineBundle L hL :=
  hL.nonempty_frameCover.some.puncturedι

instance (L : X.Modules) (hL : IsLineSheaf L) : IsOpenImmersion (puncturedLineBundleι L hL).left :=
  inferInstanceAs (IsOpenImmersion hL.nonempty_frameCover.some.puncturedι.left)

theorem puncturedLineBundleι_range (L : X.Modules) (hL : IsLineSheaf L) :
    Set.range (puncturedLineBundleι L hL).left = (Set.range (lineBundleZero L hL).left)ᶜ :=
  hL.nonempty_frameCover.some.lineAtlas.puncturedOpen.range_ι

/-- Any frame cover of `L` yields a punctured bundle canonically isomorphic to
`puncturedLineBundle L hL`. -/
def FrameCover.puncturedIsoBundle {L : X.Modules} (F : FrameCover L) (hL : IsLineSheaf L) :
    F.punctured ≅ puncturedLineBundle L hL :=
  F.puncturedIso hL.nonempty_frameCover.some

end FrameCover

/-! ### Common frame covers for finite families and power coefficients -/

section CommonCover

variable {X : Scheme.{u}}

/-- A common open cover of `X` together with a local frame of each `L j` on every member. -/
structure CommonFrameCover {J : Type*} (L : J → X.Modules) where
  I : Type u
  V : I → X.Opens
  iSup_eq_top : (⨆ a, V a) = ⊤
  frame : ∀ a j, Γ(L j, V a)
  isFrame : ∀ a j, IsFrame (frame a j)

/-- A finite family of line sheaves admits a common frame cover, obtained by intersecting local
frame opens at each point of `X`. -/
theorem exists_commonFrameCover {J : Type*} [Finite J] {L : J → X.Modules}
    (hL : ∀ j, IsLineSheaf (L j)) : Nonempty (CommonFrameCover L) := by
  have hpoint : ∀ x : X, ∃ (W : X.Opens), x ∈ W ∧ ∀ j, ∃ e : Γ(L j, W), IsFrame e := by
    intro x
    choose U hx e he using fun j => isLineSheaf_iff.mp (hL j) x
    obtain ⟨W, _, hxW, hWU⟩ := exists_opens_le (U := ⊤) trivial U hx
    exact ⟨W, hxW, fun j => ⟨modRes (hWU j) (e j), (he j).res (hWU j)⟩⟩
  choose V hxV hframe using hpoint
  choose e he using hframe
  refine ⟨⟨X, V, ?_, e, he⟩⟩
  rw [eq_top_iff]
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hxV x⟩

namespace CommonFrameCover

variable {J : Type} {L : J → X.Modules} (C : CommonFrameCover L)

/-- The common open cover of `X`. -/
abbrev openCover : Scheme.OpenCover.{u} X := openCoverOfOpens C.V C.iSup_eq_top

/-- The frame cover of the `j`-th line sheaf extracted from `C`. -/
abbrev toFrameCover (j : J) : FrameCover (L j) where
  I := C.I
  V := C.V
  iSup_eq_top := C.iSup_eq_top
  frame a := C.frame a j
  isFrame a := C.isFrame a j

/-- The transition unit `u a b j` on `C.V a ⊓ C.V b` with `e b j = u a b j • e a j`. -/
def transitionUnit (a b : C.I) (j : J) : Γ(X, C.V a ⊓ C.V b)ˣ :=
  (C.toFrameCover j).transitionUnit a b

/-- The transition units on the fibre products of `C.openCover`, in the format of `OverlapUnits`. -/
def overlapUnits : OverlapUnits C.openCover J :=
  fun a b j => (C.toFrameCover j).overlapUnit a b

/-- The frame cover of `Q j` obtained by transporting the `r j`-th powers of the frames of `L j`
along `ψ j : sheafPow (L j) (r j) ≅ Q j`. -/
abbrev powFrameCover {Q : J → X.Modules} {r : J → ℕ}
    (ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j) (j : J) : FrameCover (Q j) where
  I := C.I
  V := C.V
  iSup_eq_top := C.iSup_eq_top
  frame a := (ψ j).hom.app (C.V a) (powSection (C.frame a j) (r j))
  isFrame a := (C.isFrame a j).powMap (ψ j)

theorem powFrameCover_transitionUnit {Q : J → X.Modules} {r : J → ℕ}
    (ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j) (a b : C.I) (j : J) :
    (C.powFrameCover ψ j).transitionUnit a b = C.transitionUnit a b j ^ r j := by
  symm
  apply (C.powFrameCover ψ j).transitionUnit_unique a b
  change modRes (inf_le_right : C.V a ⊓ C.V b ≤ C.V b)
      ((ψ j).hom.app (C.V b) (powSection (C.frame b j) (r j))) =
    (C.transitionUnit a b j ^ r j) •
      modRes (inf_le_left : C.V a ⊓ C.V b ≤ C.V a)
        ((ψ j).hom.app (C.V a) (powSection (C.frame a j) (r j)))
  rw [← app_modRes, ← app_modRes, modRes_powSection, modRes_powSection]
  have hchg : modRes (inf_le_right : C.V a ⊓ C.V b ≤ C.V b) (C.frame b j) =
      C.transitionUnit a b j • modRes (inf_le_left : C.V a ⊓ C.V b ≤ C.V a) (C.frame a j) :=
    (C.toFrameCover j).frame_change a b
  rw [hchg, app_powSection_smul]

theorem powFrameCover_overlapUnit {Q : J → X.Modules} {r : J → ℕ}
    (ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j) (a b : C.I) (j : J) :
    (C.powFrameCover ψ j).overlapUnit a b = C.overlapUnits a b j ^ (r j : ℤ) := by
  rw [zpow_natCast]
  change unitsMap (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv
      (frameTop (C.V a ⊓ C.V b) ((C.powFrameCover ψ j).transitionUnit a b)) =
    (unitsMap (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv
      (frameTop (C.V a ⊓ C.V b) (C.transitionUnit a b j))) ^ r j
  rw [C.powFrameCover_transitionUnit ψ a b j, map_pow, map_pow]

/-- The local units `t a j = φ j (e a j ^ ⊗ m j)` on the members of `C.openCover`. -/
def powUnits {m : J → ℕ} (φ : ∀ j, sheafPow (L j) (m j) ≅ 𝟙_ X.Modules)
    (a : C.I) (j : J) : Γ(C.openCover.X a, ⊤)ˣ :=
  frameTop (C.V a) (powUnit (φ j) (C.isFrame a j))

/-- On double overlaps, the units `t a j` satisfy `t b j = w a b j ^ m j * t a j`. -/
theorem isPowerTrivialization {m : J → ℕ} (φ : ∀ j, sheafPow (L j) (m j) ≅ 𝟙_ X.Modules) :
    IsPowerTrivialization m C.overlapUnits (C.powUnits φ) := by
  intro a b j
  have hpow : powUnit (φ j) ((C.isFrame b j).res (inf_le_right : C.V a ⊓ C.V b ≤ C.V b)) =
      C.transitionUnit a b j ^ m j *
        powUnit (φ j) ((C.isFrame a j).res (inf_le_left : C.V a ⊓ C.V b ≤ C.V a)) :=
    powUnit_smul (φ j) ((C.isFrame a j).res inf_le_left) ((C.isFrame b j).res inf_le_right)
      ((C.toFrameCover j).frame_change a b)
  have hres_a : powUnit (φ j) ((C.isFrame a j).res (inf_le_left : C.V a ⊓ C.V b ≤ C.V a)) =
      secRes (inf_le_left : C.V a ⊓ C.V b ≤ C.V a) (powUnit (φ j) (C.isFrame a j)) :=
    Units.ext (powUnit_res (φ j) (C.isFrame a j) inf_le_left)
  have hres_b : powUnit (φ j) ((C.isFrame b j).res (inf_le_right : C.V a ⊓ C.V b ≤ C.V b)) =
      secRes (inf_le_right : C.V a ⊓ C.V b ≤ C.V b) (powUnit (φ j) (C.isFrame b j)) :=
    Units.ext (powUnit_res (φ j) (C.isFrame b j) inf_le_right)
  rw [hres_a, hres_b] at hpow
  have htop := congrArg (frameTop (C.V a ⊓ C.V b)) hpow
  rw [map_mul, map_pow, frameTop_secRes, frameTop_secRes] at htop
  have hpull := congrArg (unitsMap (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv) htop
  rw [map_mul, map_pow] at hpull
  have hfst : (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv ≫
      X.homOfLE (inf_le_left : C.V a ⊓ C.V b ≤ C.V a) =
      pullback.fst (C.openCover.f a) (C.openCover.f b) :=
    (isPullback_opens_inf (C.V a) (C.V b)).isoPullback_inv_fst
  have hsnd : (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv ≫
      X.homOfLE (inf_le_right : C.V a ⊓ C.V b ≤ C.V b) =
      pullback.snd (C.openCover.f a) (C.openCover.f b) :=
    (isPullback_opens_inf (C.V a) (C.V b)).isoPullback_inv_snd
  have hL : unitsMap (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv
      (Units.map (X.homOfLE (inf_le_right : C.V a ⊓ C.V b ≤ C.V b)).appTop.hom.toMonoidHom
        (C.powUnits φ b j)) =
      unitsMap (pullback.snd (C.openCover.f a) (C.openCover.f b)) (C.powUnits φ b j) := by
    change unitsMap _ (unitsMap (X.homOfLE _) _) = _
    rw [← unitsMap_comp, hsnd]
  have hR : unitsMap (isPullback_opens_inf (C.V a) (C.V b)).isoPullback.inv
      (Units.map (X.homOfLE (inf_le_left : C.V a ⊓ C.V b ≤ C.V a)).appTop.hom.toMonoidHom
        (C.powUnits φ a j)) =
      unitsMap (pullback.fst (C.openCover.f a) (C.openCover.f b)) (C.powUnits φ a j) := by
    change unitsMap _ (unitsMap (X.homOfLE _) _) = _
    rw [← unitsMap_comp, hfst]
  exact hL.symm.trans (hpull.trans (congrArg (C.overlapUnits a b j ^ m j * ·) hR))

/-- The local trivializations of the intrinsic punctured bundle `puncturedLineBundle (L j) (hL j)`
over the common cover `C.openCover`. -/
def lineTrivialization (hL : ∀ j, IsLineSheaf (L j)) (j : J) :
    LineTrivialization C.openCover (puncturedLineBundle (L j) (hL j)) :=
  (C.toFrameCover j).puncturedTrivialization.ofIso ((C.toFrameCover j).puncturedIsoBundle (hL j))

/-- The transition law for `C.lineTrivialization hL j`. -/
theorem isLineTransition (hL : ∀ j, IsLineSheaf (L j)) (j : J) :
    IsLineTransition (C.lineTrivialization hL j) fun a b => C.overlapUnits a b j :=
  (C.toFrameCover j).punctured_isLineTransition.ofIso _

/-- The local trivializations of the intrinsic punctured bundle `puncturedLineBundle (Q j) (hQ j)`
over `C.openCover`, obtained from the frames `ψ j (e a j ^ ⊗ r j)`. -/
def powLineTrivialization {Q : J → X.Modules} {r : J → ℕ}
    (hQ : ∀ j, IsLineSheaf (Q j)) (ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j) (j : J) :
    LineTrivialization C.openCover (puncturedLineBundle (Q j) (hQ j)) :=
  (C.powFrameCover ψ j).puncturedTrivialization.ofIso
    ((C.powFrameCover ψ j).puncturedIsoBundle (hQ j))

/-- The transition law for `C.powLineTrivialization hQ ψ j`, with output transition units
`C.overlapUnits a b j ^ (r j : ℤ)`. -/
theorem pow_isLineTransition {Q : J → X.Modules} {r : J → ℕ}
    (hQ : ∀ j, IsLineSheaf (Q j)) (ψ : ∀ j, sheafPow (L j) (r j) ≅ Q j) (j : J) :
    IsLineTransition (C.powLineTrivialization hQ ψ j)
      fun a b => C.overlapUnits a b j ^ (r j : ℤ) := by
  have h := (C.powFrameCover ψ j).punctured_isLineTransition.ofIso
    ((C.powFrameCover ψ j).puncturedIsoBundle (hQ j))
  intro a b W p s t hs ht
  simpa only [powLineTrivialization, C.powFrameCover_overlapUnit ψ a b j] using h a b p s t hs ht

end CommonFrameCover

end CommonCover

end LaurentCancellation
