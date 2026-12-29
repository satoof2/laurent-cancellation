module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor powers of a line with a frame

A frame of a module is a basis indexed by a type with one element. Every tensor power then has
a frame, and its coefficient is computed on pure tensors by the product of the coefficients of
the factors. Restriction maps are semilinear over an explicit ring homomorphism, so several charts
can be embedded in one field without choosing algebra instances. All statements include
the tensor power of exponent zero.
-/

@[expose] public section

namespace LaurentCancellation

open Module PiTensorProduct
open scoped TensorProduct

/-- The product `⨂^i M × ⨂^j M → ⨂^(i + j) M` given by concatenation. -/
local infixl:70 " ₜ* " => @GradedMonoid.GMul.mul ℕ (fun i => ⨂[_]^i _) _ _ _ _

/-- The unit of the graded product, in exponent zero. -/
local notation "ₜ1" => @GradedMonoid.GOne.one ℕ (fun i => ⨂[_]^i _) _ _

section Coefficients

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Unique ι]

/-- The coefficient with respect to a frame, as a linear isomorphism. -/
noncomputable def lineCoeff (b : Basis ι R M) : M ≃ₗ[R] R :=
  b.repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R (default : ι)

theorem lineCoeff_apply (b : Basis ι R M) (x : M) : lineCoeff b x = b.repr x default := rfl

@[simp]
theorem lineCoeff_frame (b : Basis ι R M) : lineCoeff b (b default) = 1 := by
  simp [lineCoeff_apply]

@[simp]
theorem lineCoeff_symm_apply (b : Basis ι R M) (r : R) :
    (lineCoeff b).symm r = r • b default := by
  rw [LinearEquiv.symm_apply_eq, map_smul, lineCoeff_frame, smul_eq_mul, mul_one]

/-- An element is its coefficient times the frame. -/
theorem lineCoeff_smul_frame (b : Basis ι R M) (x : M) : lineCoeff b x • b default = x := by
  rw [← lineCoeff_symm_apply, LinearEquiv.symm_apply_apply]

/-- The unit by which the second frame is obtained from the first. -/
noncomputable def frameRatio {ι' : Type*} [Unique ι'] (b : Basis ι R M) (c : Basis ι' R M) :
    Rˣ where
  val := lineCoeff b (c default)
  inv := lineCoeff c (b default)
  val_inv := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, lineCoeff_smul_frame, lineCoeff_frame]
  inv_val := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, lineCoeff_smul_frame, lineCoeff_frame]

variable {ι' ι'' : Type*} [Unique ι'] [Unique ι'']

theorem frameRatio_smul (b : Basis ι R M) (c : Basis ι' R M) :
    (frameRatio b c : R) • b default = c default :=
  lineCoeff_smul_frame b _

/-- The ratio is determined by the equation between the two frames. -/
theorem frameRatio_eq_of_smul (b : Basis ι R M) (c : Basis ι' R M) {u : R}
    (h : c default = u • b default) : (frameRatio b c : R) = u := by
  change lineCoeff b (c default) = u
  rw [h, map_smul, lineCoeff_frame, smul_eq_mul, mul_one]

@[simp]
theorem frameRatio_self (b : Basis ι R M) : frameRatio b b = 1 :=
  Units.ext (lineCoeff_frame b)

theorem frameRatio_inv (b : Basis ι R M) (c : Basis ι' R M) :
    (frameRatio b c)⁻¹ = frameRatio c b :=
  Units.ext rfl

/-- Coefficients change by the ratio of the frames. -/
theorem lineCoeff_change (b : Basis ι R M) (c : Basis ι' R M) (x : M) :
    lineCoeff b x = frameRatio b c * lineCoeff c x := by
  conv_lhs => rw [← lineCoeff_smul_frame c x, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The cocycle identity for three frames. -/
theorem frameRatio_mul (b : Basis ι R M) (c : Basis ι' R M) (e : Basis ι'' R M) :
    frameRatio b c * frameRatio c e = frameRatio b e :=
  Units.ext (lineCoeff_change b c (e default)).symm

/-- The frame of a tensor power obtained from a frame of the line. -/
noncomputable def tensorBasis (b : Basis ι R M) (j : ℕ) : Basis ι R (⨂[R]^j M) :=
  (Basis.piTensorProduct fun _ : Fin j => b).reindex (Equiv.ofUnique (Fin j → ι) ι)

@[simp]
theorem tensorBasis_apply (b : Basis ι R M) (j : ℕ) (i : ι) :
    tensorBasis b j i = tprod R fun _ : Fin j => b default := by
  rw [tensorBasis, Basis.reindex_apply, Basis.piTensorProduct_apply]
  exact congrArg (tprod R) (funext fun k => congrArg b (Subsingleton.elim _ _))

/-- The coefficient isomorphism of a tensor power. -/
noncomputable def tensorCoeff (b : Basis ι R M) (j : ℕ) : ⨂[R]^j M ≃ₗ[R] R :=
  lineCoeff (tensorBasis b j)

@[simp]
theorem tensorCoeff_tprod (b : Basis ι R M) (j : ℕ) (x : Fin j → M) :
    tensorCoeff b j (tprod R x) = ∏ k, lineCoeff b (x k) := by
  rw [tensorCoeff, lineCoeff_apply, tensorBasis, Basis.repr_reindex_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [lineCoeff_apply]
  exact congrArg _ (Subsingleton.elim _ _)

theorem tensorCoeff_symm_apply (b : Basis ι R M) (j : ℕ) (r : R) :
    (tensorCoeff b j).symm r = r • tprod R fun _ : Fin j => b default := by
  rw [tensorCoeff, lineCoeff_symm_apply, tensorBasis_apply]

/-- Every tensor is its coefficient times the power of the frame. -/
theorem tensorCoeff_smul_frame (b : Basis ι R M) (j : ℕ) (x : ⨂[R]^j M) :
    tensorCoeff b j x • (tprod R fun _ : Fin j => b default) = x := by
  rw [← tensorCoeff_symm_apply, LinearEquiv.symm_apply_apply]

/-- The ratio of the tensor frames is the power of the ratio of the frames. -/
theorem frameRatio_tensorBasis (b : Basis ι R M) (c : Basis ι' R M) (j : ℕ) :
    frameRatio (tensorBasis b j) (tensorBasis c j) = frameRatio b c ^ j := by
  apply Units.ext
  change tensorCoeff b j (tensorBasis c j default) = _
  rw [tensorBasis_apply, tensorCoeff_tprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Units.val_pow_eq_pow_val]
  rfl

/-- Coefficients in exponent `j` change by the power of the ratio of the frames. -/
theorem tensorCoeff_change (b : Basis ι R M) (c : Basis ι' R M) (j : ℕ) (x : ⨂[R]^j M) :
    tensorCoeff b j x = (frameRatio b c : R) ^ j * tensorCoeff c j x := by
  rw [← Units.val_pow_eq_pow_val, ← frameRatio_tensorBasis]
  exact lineCoeff_change _ _ x

/-- The change formula stated with a given scalar between the frames. -/
theorem tensorCoeff_change_of_smul (b : Basis ι R M) (c : Basis ι' R M) {u : R}
    (h : c default = u • b default) (j : ℕ) (x : ⨂[R]^j M) :
    tensorCoeff b j x = u ^ j * tensorCoeff c j x := by
  rw [tensorCoeff_change b c, frameRatio_eq_of_smul b c h]

/-- Scalars factor out of both arguments of the concatenation product. -/
theorem tensorMul_smul_smul {i j : ℕ} (r s : R) (x : ⨂[R]^i M) (y : ⨂[R]^j M) :
    (r • x) ₜ* (s • y) = (r * s) • (x ₜ* y) := by
  rw [TensorPower.gMul_def, TensorPower.gMul_def, TensorProduct.smul_tmul_smul, map_smul]

theorem tensorMul_add {i j : ℕ} (x : ⨂[R]^i M) (y z : ⨂[R]^j M) :
    x ₜ* (y + z) = x ₜ* y + x ₜ* z := by
  simp only [TensorPower.gMul_def, TensorProduct.tmul_add, map_add]

theorem tensorAdd_mul {i j : ℕ} (x y : ⨂[R]^i M) (z : ⨂[R]^j M) :
    (x + y) ₜ* z = x ₜ* z + y ₜ* z := by
  simp only [TensorPower.gMul_def, TensorProduct.add_tmul, map_add]

/-- The coefficient of a product is the product of the coefficients. -/
@[simp]
theorem tensorCoeff_mul (b : Basis ι R M) {i j : ℕ} (x : ⨂[R]^i M) (y : ⨂[R]^j M) :
    tensorCoeff b (i + j) (x ₜ* y) = tensorCoeff b i x * tensorCoeff b j y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s y =>
      rw [tensorMul_smul_smul, TensorPower.tprod_mul_tprod]
      simp only [map_smul, tensorCoeff_tprod, smul_eq_mul, Fin.prod_univ_add, Fin.append_left,
        Fin.append_right]
      ring
    | add y z hy hz => rw [tensorMul_add, map_add, map_add, hy, hz, mul_add]
  | add x z hx hz => rw [tensorAdd_mul, map_add, map_add, hx, hz, add_mul]

@[simp]
theorem tensorCoeff_one (b : Basis ι R M) : tensorCoeff b 0 ₜ1 = 1 := by
  rw [TensorPower.gOne_def, tensorCoeff_tprod, Fin.prod_univ_zero]

@[simp]
theorem tensorCoeff_algebraMap₀ (b : Basis ι R M) (r : R) :
    tensorCoeff b 0 (TensorPower.algebraMap₀ r) = r := by
  rw [TensorPower.algebraMap₀_eq_smul_one, map_smul, tensorCoeff_one, smul_eq_mul, mul_one]

/-- Exponent zero is identified with the ring independently of the frame. -/
theorem tensorCoeff_zero (b : Basis ι R M) :
    tensorCoeff b 0 = (TensorPower.algebraMap₀ (R := R) (M := M)).symm := by
  ext x
  obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := R) (M := M)).surjective x
  rw [tensorCoeff_algebraMap₀, LinearEquiv.symm_apply_apply]

/-- In exponent one the coefficient is that of the line. -/
theorem tensorCoeff_one_eq (b : Basis ι R M) :
    tensorCoeff b 1 = subsingletonEquiv (0 : Fin 1) ≪≫ₗ lineCoeff b := by
  ext x
  obtain ⟨m, rfl⟩ := (subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).symm.surjective x
  simp

theorem tensorCoeff_one_tprod (b : Basis ι R M) (x : M) :
    tensorCoeff b 1 (tprod R fun _ => x) = lineCoeff b x := by
  simp

/-- Coefficients are unchanged by the identification of equal exponents. -/
@[simp]
theorem tensorCoeff_cast (b : Basis ι R M) {i j : ℕ} (h : i = j) (x : ⨂[R]^i M) :
    tensorCoeff b j (TensorPower.cast R M h x) = tensorCoeff b i x := by
  subst h
  rw [TensorPower.cast_refl, LinearEquiv.refl_apply]

end Coefficients

section Restriction

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module S N] [Module T P]
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

/-- The additive map underlying `tensorMap`. -/
noncomputable def tensorMapAux (f : M →ₛₗ[σ] N) (j : ℕ) : ⨂[R]^j M →+ ⨂[S]^j N :=
  liftAddHom (fun p : R × (Fin j → M) => σ p.1 • tprod S fun k => f (p.2 k))
    (fun r x i hx => by
      have h : f (x i) = 0 := by rw [hx, map_zero]
      change σ r • tprod S (fun k => f (x k)) = 0
      rw [(tprod S).map_coord_zero i h, smul_zero])
    (fun x => by simp only [map_zero, zero_smul])
    (fun r x i y z => by
      have h (w : M) : (fun k => f (Function.update x i w k)) =
          Function.update (fun k => f (x k)) i (f w) := by
        funext k
        exact Function.apply_update (fun _ => f) x i w k
      simp only [h, map_add, (tprod S).map_update_add, smul_add])
    (fun r s x => by simp only [map_add, add_smul])
    (fun r x i s => by
      have h : (fun k => f (Function.update x i (s • x i) k)) =
          Function.update (fun k => f (x k)) i (σ s • f (x i)) := by
        funext k
        rw [← map_smulₛₗ]
        exact Function.apply_update (fun _ => f) x i _ k
      simp only [h, (tprod S).map_update_smul, Function.update_eq_self, smul_smul, map_mul,
        RingHom.id_apply]
      rw [mul_comm])

theorem tensorMapAux_tprodCoeff (f : M →ₛₗ[σ] N) (j : ℕ) (r : R) (x : Fin j → M) :
    tensorMapAux f j (tprodCoeff R r x) = σ r • tprod S fun k => f (x k) := rfl

/-- The tensor power of a map semilinear over a homomorphism of commutative rings. The target
tensor power is taken over the target ring. -/
noncomputable def tensorMap (f : M →ₛₗ[σ] N) (j : ℕ) : ⨂[R]^j M →ₛₗ[σ] ⨂[S]^j N :=
  { tensorMapAux f j with
    map_smul' := fun r x => by
      change tensorMapAux f j (r • x) = σ r • tensorMapAux f j x
      induction x using PiTensorProduct.induction_on' with
      | tprodCoeff s x =>
        rw [smul_tprodCoeff', tensorMapAux_tprodCoeff, tensorMapAux_tprodCoeff, smul_eq_mul,
          map_mul, mul_smul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

@[simp]
theorem tensorMap_tprod (f : M →ₛₗ[σ] N) (j : ℕ) (x : Fin j → M) :
    tensorMap f j (tprod R x) = tprod S fun k => f (x k) := by
  change tensorMapAux f j (tprodCoeff R 1 x) = _
  rw [tensorMapAux_tprodCoeff, map_one, one_smul]

/-- A semilinear map from a tensor power is determined on pure tensors. -/
theorem tensorPower_semilinear_ext {j : ℕ} {Q : Type*} [AddCommGroup Q] [Module S Q]
    {f g : ⨂[R]^j M →ₛₗ[σ] Q} (h : ∀ x : Fin j → M, f (tprod R x) = g (tprod R x)) : f = g := by
  ext x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [map_smulₛₗ, map_smulₛₗ, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp]
theorem tensorMap_id (j : ℕ) :
    tensorMap (LinearMap.id : M →ₗ[R] M) j = LinearMap.id :=
  tensorPower_semilinear_ext fun x => by simp

/-- Successive restrictions agree with the restriction along the composite. -/
theorem tensorMap_comp [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (j : ℕ) :
    tensorMap (g.comp f) j = (tensorMap g j).comp (tensorMap f j) :=
  tensorPower_semilinear_ext fun x => by simp

theorem tensorMap_tensorMap [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (j : ℕ)
    (x : ⨂[R]^j M) : tensorMap g j (tensorMap f j x) = tensorMap (g.comp f) j x := by
  rw [tensorMap_comp, LinearMap.comp_apply]

/-- Restriction is compatible with concatenation. -/
theorem tensorMap_mul (f : M →ₛₗ[σ] N) {i j : ℕ} (x : ⨂[R]^i M) (y : ⨂[R]^j M) :
    tensorMap f (i + j) (x ₜ* y) = tensorMap f i x ₜ* tensorMap f j y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s y =>
      rw [tensorMul_smul_smul, TensorPower.tprod_mul_tprod, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ,
        tensorMul_smul_smul, map_mul, tensorMap_tprod, tensorMap_tprod, tensorMap_tprod,
        TensorPower.tprod_mul_tprod]
      refine congrArg (fun z => (σ r * σ s) • tprod S z) (funext fun k => ?_)
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
    | add y z hy hz => rw [tensorMul_add, map_add, map_add, hy, hz, tensorMul_add]
  | add x z hx hz => rw [tensorAdd_mul, map_add, map_add, hx, hz, tensorAdd_mul]

@[simp]
theorem tensorMap_one (f : M →ₛₗ[σ] N) : tensorMap f 0 ₜ1 = ₜ1 := by
  rw [TensorPower.gOne_def, TensorPower.gOne_def, tensorMap_tprod]
  congr 1
  exact Subsingleton.elim _ _

/-- In exponent zero restriction is the ring homomorphism. -/
@[simp]
theorem tensorMap_algebraMap₀ (f : M →ₛₗ[σ] N) (r : R) :
    tensorMap f 0 (TensorPower.algebraMap₀ r) = TensorPower.algebraMap₀ (σ r) := by
  rw [TensorPower.algebraMap₀_eq_smul_one, TensorPower.algebraMap₀_eq_smul_one, map_smulₛₗ,
    tensorMap_one]

/-- In exponent one restriction is the given map. -/
theorem subsingletonEquiv_tensorMap (f : M →ₛₗ[σ] N) (x : ⨂[R]^1 M) :
    subsingletonEquiv (0 : Fin 1) (tensorMap f 1 x) = f (subsingletonEquiv (0 : Fin 1) x) := by
  obtain ⟨m, rfl⟩ := (subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).symm.surjective x
  simp

theorem tensorMap_cast (f : M →ₛₗ[σ] N) {i j : ℕ} (h : i = j) (x : ⨂[R]^i M) :
    tensorMap f j (TensorPower.cast R M h x) = TensorPower.cast S N h (tensorMap f i x) := by
  subst h
  simp

variable {ι ι' : Type*} [Unique ι] [Unique ι']

theorem lineCoeff_map (b : Basis ι R M) (c : Basis ι' S N) (f : M →ₛₗ[σ] N) {u : S}
    (h : f (b default) = u • c default) (x : M) :
    lineCoeff c (f x) = u * σ (lineCoeff b x) := by
  conv_lhs => rw [← lineCoeff_smul_frame b x, map_smulₛₗ, h, map_smul, map_smul, lineCoeff_frame]
  simp only [smul_eq_mul, mul_one, mul_comm]

/-- If restriction multiplies the frame by `u`, coefficients in exponent `j` are restricted and
multiplied by `u ^ j`. -/
theorem tensorCoeff_map (b : Basis ι R M) (c : Basis ι' S N) (f : M →ₛₗ[σ] N) {u : S}
    (h : f (b default) = u • c default) (j : ℕ) (x : ⨂[R]^j M) :
    tensorCoeff c j (tensorMap f j x) = u ^ j * σ (tensorCoeff b j x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smulₛₗ, tensorMap_tprod, tensorCoeff_tprod, lineCoeff_map b c f h,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, map_mul, map_prod, RingHom.id_apply]
    ring
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- Restriction between frames that correspond acts on coefficients by the ring homomorphism. -/
theorem tensorCoeff_map_of_frame (b : Basis ι R M) (c : Basis ι' S N) (f : M →ₛₗ[σ] N)
    (h : f (b default) = c default) (j : ℕ) (x : ⨂[R]^j M) :
    tensorCoeff c j (tensorMap f j x) = σ (tensorCoeff b j x) := by
  rw [tensorCoeff_map b c f (u := 1) (by rw [h, one_smul]), one_pow, one_mul]

/-- Restriction is injective on every tensor power when it is injective on coefficients and
multiplies the frame by a unit. -/
theorem tensorMap_injective (b : Basis ι R M) (c : Basis ι' S N) (f : M →ₛₗ[σ] N) {u : S}
    (h : f (b default) = u • c default) (hu : IsUnit u) (hσ : Function.Injective σ) (j : ℕ) :
    Function.Injective (tensorMap f j) := by
  intro x y hxy
  have H := congrArg (tensorCoeff c j) hxy
  rw [tensorCoeff_map b c f h, tensorCoeff_map b c f h] at H
  exact (tensorCoeff b j).injective (hσ ((hu.pow j).mul_left_cancel H))

/-- A tensor lies in the image of restriction exactly when its coefficient, multiplied by the
power of the inverse frame factor, lies in the image of the ring homomorphism. -/
theorem mem_range_tensorMap_iff (b : Basis ι R M) (c : Basis ι' S N) (f : M →ₛₗ[σ] N) {u v : S}
    (h : f (b default) = u • c default) (huv : v * u = 1) (j : ℕ) (t : ⨂[S]^j N) :
    t ∈ Set.range (tensorMap f j) ↔ v ^ j * tensorCoeff c j t ∈ Set.range σ := by
  have hj : v ^ j * u ^ j = 1 := by rw [← mul_pow, huv, one_pow]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨tensorCoeff b j x, by rw [tensorCoeff_map b c f h, ← mul_assoc, hj, one_mul]⟩
  · rintro ⟨r, hr⟩
    refine ⟨(tensorCoeff b j).symm r, (tensorCoeff c j).injective ?_⟩
    rw [tensorCoeff_map b c f h, LinearEquiv.apply_symm_apply, hr, ← mul_assoc,
      mul_comm (u ^ j), hj, one_mul]

/-- Restrictions from two charts to a common line agree exactly when their coefficients satisfy
the transition equation. The two ring homomorphisms are independent. -/
theorem tensorMap_eq_iff {R' M' ι'' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    [Unique ι''] {σ' : R' →+* S} (b : Basis ι R M) (b' : Basis ι'' R' M') (c : Basis ι' S N)
    (f : M →ₛₗ[σ] N) (f' : M' →ₛₗ[σ'] N) {u u' : S} (h : f (b default) = u • c default)
    (h' : f' (b' default) = u' • c default) (j : ℕ) (x : ⨂[R]^j M) (y : ⨂[R']^j M') :
    tensorMap f j x = tensorMap f' j y ↔
      u ^ j * σ (tensorCoeff b j x) = u' ^ j * σ' (tensorCoeff b' j y) := by
  rw [← (tensorCoeff c j).injective.eq_iff, tensorCoeff_map b c f h, tensorCoeff_map b' c f' h']

end Restriction

end LaurentCancellation
