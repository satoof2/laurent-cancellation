module

public import LaurentCancellation.CoefficientsExample

/-!
# Weighted changes of exponents on `A(U, e)[x, x⁻¹]`

Write `t` for the variable of `coeffSubring U e` and `x` for the variable of a second Laurent
polynomial ring over it. An additive automorphism `M` of `ℤ × ℤ` and a homomorphism
`w : ℤ × ℤ → Kˣ` give the automorphism `a t ^ i x ^ j ↦ w (i, j) a t ^ i' x ^ j'`,
`(i', j') = M (i, j)`, of `K[t, t⁻¹][x, x⁻¹]`. If `(w p) U ^ (e * p.1) = V ^ (f * (M p).1)` for all
`p`, it restricts to an isomorphism `A(U, e)[x, x⁻¹] ≃+* A(V, f)[x, x⁻¹]`.
-/

@[expose] public section

namespace LaurentCancellation

open scoped LaurentPolynomial nonZeroDivisors

section Weight

variable {K G : Type*} [Field K] [AddCommGroup G]

/-- The algebra endomorphism `a X ^ p ↦ w p * a X ^ (M p)`. -/
noncomputable def weightHom (M : G ≃+ G) (w : Multiplicative G →* Kˣ) :
    AddMonoidAlgebra K G →ₐ[K] AddMonoidAlgebra K G :=
  AddMonoidAlgebra.lift K (AddMonoidAlgebra K G) G
    { toFun := fun p ↦ .single (M p.toAdd) (w p : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun p q ↦ by simp [AddMonoidAlgebra.single_mul_single] }

theorem weightHom_single (M : G ≃+ G) (w : Multiplicative G →* Kˣ) (p : G) (a : K) :
    weightHom M w (.single p a) = .single (M p) (w (.ofAdd p) * a) := by
  rw [weightHom, AddMonoidAlgebra.lift_single]
  simp [mul_comm]

/-- The weight `p ↦ (w (M⁻¹ p))⁻¹` of the inverse. -/
def inverseWeight (M : G ≃+ G) (w : Multiplicative G →* Kˣ) : Multiplicative G →* Kˣ :=
  (w.comp (AddMonoidHom.toMultiplicative M.symm.toAddMonoidHom))⁻¹

theorem inverseWeight_ofAdd (M : G ≃+ G) (w : Multiplicative G →* Kˣ) (p : G) :
    inverseWeight M w (.ofAdd p) = (w (.ofAdd (M.symm p)))⁻¹ := rfl

/-- The algebra automorphism `a X ^ p ↦ w p * a X ^ (M p)`. -/
noncomputable def weightEquiv (M : G ≃+ G) (w : Multiplicative G →* Kˣ) :
    AddMonoidAlgebra K G ≃ₐ[K] AddMonoidAlgebra K G :=
  AlgEquiv.ofAlgHom (weightHom M w) (weightHom M.symm (inverseWeight M w))
    (AddMonoidAlgebra.algHom_ext
      (fun p ↦ by simp [weightHom_single, inverseWeight_ofAdd]) (by ext))
    (AddMonoidAlgebra.algHom_ext
      (fun p ↦ by simp [weightHom_single, inverseWeight_ofAdd]) (by ext))

theorem weightEquiv_single (M : G ≃+ G) (w : Multiplicative G →* Kˣ) (p : G) (a : K) :
    weightEquiv M w (.single p a) = .single (M p) (w (.ofAdd p) * a) :=
  weightHom_single M w p a

theorem weightEquiv_symm_single (M : G ≃+ G) (w : Multiplicative G →* Kˣ) (p : G) (a : K) :
    (weightEquiv M w).symm (.single p a) =
      .single (M.symm p) ((w (.ofAdd (M.symm p)))⁻¹ * a) := by
  rw [AlgEquiv.symm_apply_eq, weightEquiv_single]
  simp

/-- The coefficient of the image at `M p`. -/
theorem coeff_weightEquiv (M : G ≃+ G) (w : Multiplicative G →* Kˣ) (F : AddMonoidAlgebra K G)
    (p : G) : (weightEquiv M w F).coeff (M p) = w (.ofAdd p) * F.coeff p := by
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp only [Finsupp.sum, map_sum, weightEquiv_single, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain rfl | h := eq_or_ne p q
  · simp
  · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (M.injective.ne h), mul_zero]

end Weight

/-! ### The iterated Laurent polynomial ring -/

section Iterated

variable {K : Type*} [Field K]

/-- `K[t, t⁻¹][x, x⁻¹]` as the monoid algebra of `ℤ × ℤ`; the pair `(i, j)` is `t ^ i x ^ j`. -/
noncomputable def iteratedEquiv : AddMonoidAlgebra K (ℤ × ℤ) ≃+* K[T;T⁻¹][T;T⁻¹] :=
  (AddMonoidAlgebra.domCongr K K (AddEquiv.prodComm (M := ℤ) (N := ℤ))).toRingEquiv.trans
    AddMonoidAlgebra.curryRingEquiv

theorem iteratedEquiv_single (p : ℤ × ℤ) (a : K) :
    iteratedEquiv (.single p a) = .single p.2 (.single p.1 a) := by
  change AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.domCongr K K _ (.single p a)) = _
  rw [AddMonoidAlgebra.domCongr_single]
  exact AddMonoidAlgebra.curryRingEquiv_single p.2 p.1 a

theorem iteratedEquiv_symm_single (i j : ℤ) (a : K) :
    iteratedEquiv.symm (.single j (.single i a)) = .single (i, j) a := by
  rw [RingEquiv.symm_apply_eq, iteratedEquiv_single]

theorem coeff_iteratedEquiv (F : AddMonoidAlgebra K (ℤ × ℤ)) (p : ℤ × ℤ) :
    ((iteratedEquiv F).coeff p.2).coeff p.1 = F.coeff p := by
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp only [Finsupp.sum, map_sum, iteratedEquiv_single, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h₂ : p.2 = q.2
  · by_cases h₁ : p.1 = q.1
    · rw [Prod.ext h₁ h₂, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [h₂, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h₁,
        Finsupp.single_eq_of_ne fun h ↦ h₁ (congrArg Prod.fst h)]
  · rw [Finsupp.single_eq_of_ne h₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finsupp.single_eq_of_ne fun h ↦ h₂ (congrArg Prod.snd h)]

/-- The automorphism `a t ^ i x ^ j ↦ w (i, j) a t ^ i' x ^ j'`, `(i', j') = M (i, j)`. -/
noncomputable def iteratedWeightEquiv (M : ℤ × ℤ ≃+ ℤ × ℤ) (w : Multiplicative (ℤ × ℤ) →* Kˣ) :
    K[T;T⁻¹][T;T⁻¹] ≃+* K[T;T⁻¹][T;T⁻¹] :=
  (iteratedEquiv.symm.trans (weightEquiv M w).toRingEquiv).trans iteratedEquiv

theorem iteratedWeightEquiv_single (M : ℤ × ℤ ≃+ ℤ × ℤ) (w : Multiplicative (ℤ × ℤ) →* Kˣ)
    (i j : ℤ) (a : K) : iteratedWeightEquiv M w (.single j (.single i a)) =
      .single (M (i, j)).2 (.single (M (i, j)).1 (w (.ofAdd (i, j)) * a)) := by
  change iteratedEquiv (weightEquiv M w (iteratedEquiv.symm _)) = _
  rw [iteratedEquiv_symm_single, weightEquiv_single, iteratedEquiv_single]

theorem coeff_iteratedWeightEquiv (M : ℤ × ℤ ≃+ ℤ × ℤ) (w : Multiplicative (ℤ × ℤ) →* Kˣ)
    (F : K[T;T⁻¹][T;T⁻¹]) (p : ℤ × ℤ) :
    ((iteratedWeightEquiv M w F).coeff (M p).2).coeff (M p).1 =
      w (.ofAdd p) * (F.coeff p.2).coeff p.1 := by
  change ((iteratedEquiv (weightEquiv M w (iteratedEquiv.symm F))).coeff _).coeff _ = _
  rw [coeff_iteratedEquiv, coeff_weightEquiv, ← coeff_iteratedEquiv, RingEquiv.apply_symm_apply]

end Iterated

/-! ### The cylinder over the coefficient ring -/

section Cylinder

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]

/-- The inclusion of `A(U, e)[x, x⁻¹]` in `K[t, t⁻¹][x, x⁻¹]`. -/
noncomputable def cylinderInclusion (U : (FractionalIdeal D⁰ K)ˣ) (e : ℤ) :
    (coeffSubring U e)[T;T⁻¹] →+* K[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (coeffSubring U e).subtype

variable {U V : (FractionalIdeal D⁰ K)ˣ} {e f : ℤ}

theorem cylinderInclusion_single (j : ℤ) (a : coeffSubring U e) :
    cylinderInclusion U e (.single j a) = .single j (a : K[T;T⁻¹]) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem cylinderInclusion_injective : Function.Injective (cylinderInclusion U e) :=
  AddMonoidAlgebra.map_injective (coeffSubring U e).subtype.toAddMonoidHom Subtype.val_injective

/-- The image consists of the elements whose coefficient at `t ^ i x ^ j` is in `U ^ (e * i)`. -/
theorem mem_range_cylinderInclusion {F : K[T;T⁻¹][T;T⁻¹]} :
    F ∈ (cylinderInclusion U e).range ↔ ∀ p : ℤ × ℤ, (F.coeff p.2).coeff p.1 ∈
      ((U ^ (e * p.1) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  constructor
  · rintro ⟨F, rfl⟩ p
    rw [cylinderInclusion, AddMonoidAlgebra.coeff_mapRingHom]
    exact (F.coeff p.2).2 p.1
  · intro h
    rw [← AddMonoidAlgebra.sum_coeff_single F]
    exact Subring.sum_mem _ fun j _ ↦
      ⟨.single j ⟨F.coeff j, fun i ↦ h (i, j)⟩, cylinderInclusion_single _ _⟩

/-- `A(U, e)[x, x⁻¹]` is isomorphic to its image. -/
noncomputable def cylinderRangeEquiv (U : (FractionalIdeal D⁰ K)ˣ) (e : ℤ) :
    (coeffSubring U e)[T;T⁻¹] ≃+* (cylinderInclusion U e).range :=
  RingEquiv.ofBijective (cylinderInclusion U e).rangeRestrict
    ⟨fun _ _ h ↦ cylinderInclusion_injective (congrArg Subtype.val h),
      (cylinderInclusion U e).rangeRestrict_surjective⟩

variable [IsFractionRing D K]

/-- The condition on ideals, for a single coefficient. -/
theorem weight_mul_mem_iff {M : ℤ × ℤ ≃+ ℤ × ℤ} {w : Multiplicative (ℤ × ℤ) →* Kˣ} {p : ℤ × ℤ}
    (h : toPrincipalIdeal D K (w (.ofAdd p)) * U ^ (e * p.1) = V ^ (f * (M p).1)) (a : K) :
    w (.ofAdd p) * a ∈ ((V ^ (f * (M p).1) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) ↔
      a ∈ ((U ^ (e * p.1) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  rw [← h, Units.val_mul, coe_toPrincipalIdeal,
    mem_spanSingleton_mul_iff_inv_mul_mem (w (.ofAdd p)).ne_zero,
    inv_mul_cancel_left₀ (w (.ofAdd p)).ne_zero]

/-- The automorphism of the ambient ring carries one image onto the other. -/
theorem iteratedWeightEquiv_mem_range_iff {M : ℤ × ℤ ≃+ ℤ × ℤ}
    {w : Multiplicative (ℤ × ℤ) →* Kˣ}
    (h : ∀ p : ℤ × ℤ, toPrincipalIdeal D K (w (.ofAdd p)) * U ^ (e * p.1) = V ^ (f * (M p).1))
    (F : K[T;T⁻¹][T;T⁻¹]) :
    iteratedWeightEquiv M w F ∈ (cylinderInclusion V f).range ↔
      F ∈ (cylinderInclusion U e).range := by
  rw [mem_range_cylinderInclusion, mem_range_cylinderInclusion]
  refine M.surjective.forall.trans (forall_congr' fun p ↦ ?_)
  rw [coeff_iteratedWeightEquiv, weight_mul_mem_iff (h p)]

/-- The isomorphism `A(U, e)[x, x⁻¹] ≃+* A(V, f)[x, x⁻¹]` given by `M` and `w`. -/
noncomputable def cylinderEquiv (M : ℤ × ℤ ≃+ ℤ × ℤ) (w : Multiplicative (ℤ × ℤ) →* Kˣ)
    (h : ∀ p : ℤ × ℤ, toPrincipalIdeal D K (w (.ofAdd p)) * U ^ (e * p.1) = V ^ (f * (M p).1)) :
    (coeffSubring U e)[T;T⁻¹] ≃+* (coeffSubring V f)[T;T⁻¹] :=
  ((cylinderRangeEquiv U e).trans ((iteratedWeightEquiv M w).restrict _ _
    fun F ↦ (iteratedWeightEquiv_mem_range_iff h F).symm)).trans (cylinderRangeEquiv V f).symm

variable {M : ℤ × ℤ ≃+ ℤ × ℤ} {w : Multiplicative (ℤ × ℤ) →* Kˣ}
  (h : ∀ p : ℤ × ℤ, toPrincipalIdeal D K (w (.ofAdd p)) * U ^ (e * p.1) = V ^ (f * (M p).1))

/-- `cylinderEquiv` is the restriction of the automorphism of the ambient ring. -/
theorem cylinderInclusion_cylinderEquiv (F : (coeffSubring U e)[T;T⁻¹]) :
    cylinderInclusion V f (cylinderEquiv M w h F) =
      iteratedWeightEquiv M w (cylinderInclusion U e F) :=
  congrArg Subtype.val ((cylinderRangeEquiv V f).apply_symm_apply _)

theorem cylinderInclusion_cylinderEquiv_symm (F : (coeffSubring V f)[T;T⁻¹]) :
    cylinderInclusion U e ((cylinderEquiv M w h).symm F) =
      (iteratedWeightEquiv M w).symm (cylinderInclusion V f F) := by
  rw [RingEquiv.eq_symm_apply, ← cylinderInclusion_cylinderEquiv h, RingEquiv.apply_symm_apply]

/-- The image of `a t ^ i x ^ j` is `w (i, j) a t ^ i' x ^ j'`, `(i', j') = M (i, j)`. -/
theorem cylinderEquiv_single (i j : ℤ) (a : K)
    (ha : a ∈ ((U ^ (e * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K)) :
    cylinderEquiv M w h (.single j ⟨.single i a, single_mem_coeffSubring.mpr ha⟩) =
      .single (M (i, j)).2 ⟨.single (M (i, j)).1 (w (.ofAdd (i, j)) * a),
        single_mem_coeffSubring.mpr ((weight_mul_mem_iff (h (i, j)) a).mpr ha)⟩ := by
  apply cylinderInclusion_injective
  rw [cylinderInclusion_cylinderEquiv, cylinderInclusion_single, cylinderInclusion_single,
    iteratedWeightEquiv_single]

include h in
/-- The inverse weight carries `V ^ (f * p.1)` into `U ^ (e * (M⁻¹ p).1)`. -/
theorem inverse_weight_mul_mem {p : ℤ × ℤ} {a : K}
    (ha : a ∈ ((V ^ (f * p.1) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K)) :
    (w (.ofAdd (M.symm p)) : K)⁻¹ * a ∈
      ((U ^ (e * (M.symm p).1) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K) := by
  rw [← weight_mul_mem_iff (h (M.symm p)), mul_inv_cancel_left₀ (Units.ne_zero _),
    AddEquiv.apply_symm_apply]
  exact ha

/-- The preimage of `a t ^ i x ^ j` is `(w (i', j'))⁻¹ a t ^ i' x ^ j'`, `(i', j') = M⁻¹ (i, j)`. -/
theorem cylinderEquiv_symm_single (i j : ℤ) (a : K)
    (ha : a ∈ ((V ^ (f * i) : (FractionalIdeal D⁰ K)ˣ) : FractionalIdeal D⁰ K)) :
    (cylinderEquiv M w h).symm (.single j ⟨.single i a, single_mem_coeffSubring.mpr ha⟩) =
      .single (M.symm (i, j)).2
        ⟨.single (M.symm (i, j)).1 ((w (.ofAdd (M.symm (i, j))) : K)⁻¹ * a),
          single_mem_coeffSubring.mpr (inverse_weight_mul_mem h (p := (i, j)) ha)⟩ := by
  apply cylinderInclusion_injective
  rw [cylinderInclusion_cylinderEquiv_symm, cylinderInclusion_single, cylinderInclusion_single,
    RingEquiv.symm_apply_eq, iteratedWeightEquiv_single]
  simp

end Cylinder

end LaurentCancellation
