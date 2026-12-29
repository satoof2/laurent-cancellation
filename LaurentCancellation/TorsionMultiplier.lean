module

public import LaurentCancellation.BundleProducts
public import LaurentCancellation.CrtMatrix

/-!
# Bundle isomorphisms from trivializations of powers

Let `L j` and `Q j` be two finite families of schemes over `U`, trivialized over one open cover,
with transition units `u a b j` and `u a b j ^ r j`. Suppose that units `t a j` on the members of
the cover satisfy `t b j = u a b j ^ m j * t a j` on overlaps, as the local expressions of a
trivialization of the `m j`-th power of a line bundle do. If `M i j = r i δ i j + m j * b i j`,
then `∏ j, t a j ^ b i j` is a multiplier for `M`. When the `m j` are pairwise coprime and `r j` is
prime to `m j`, a matrix `M` of determinant one with this property exists, and the fibre products
of the two families are isomorphic over `U`.

The local trivializations, their transition units and the units `t` are hypotheses here.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentCancellation

open CategoryTheory Limits AlgebraicGeometry

variable {J : Type} [Fintype J] [DecidableEq J]

/-! ### Exponents -/

/-- If `M` is `r` on the diagonal plus `b` with column `j` multiplied by `m j`, the monomials with
exponents `b` absorb the part of `M` divisible by the `m j`. -/
theorem monomialVec_mul_of_eq_diagonal_add {G : Type*} [CommGroup G] {m : J → ℕ} {r : J → ℤ}
    {M b : Matrix J J ℤ} (hM : ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) (t u : J → G) :
    monomialVec b t * monomialVec M u =
      (fun i => u i ^ r i) * monomialVec b fun j => u j ^ m j * t j := by
  funext i
  have hd : ∏ j, u j ^ Matrix.diagonal r i j = u i ^ r i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' r hj, zpow_zero])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
  have hb : ∀ j, u j ^ ((m j : ℤ) * b i j) = (u j ^ m j) ^ b i j := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp only [Pi.mul_apply, monomialVec_apply, hM, zpow_add, mul_zpow, Finset.prod_mul_distrib, hd,
    hb]
  rw [mul_left_comm, mul_comm (∏ j, t j ^ b i j)]

/-- The matrix of `crtMatrixCoeffs` together with the quotients of its congruences. -/
theorem exists_crtMatrix_quotient [Nontrivial J] {m : J → ℕ} {r : J → ℤ}
    (hm : Pairwise fun i j => (m i).Coprime (m j)) (hr : ∀ i, IsCoprime (r i) (m i : ℤ)) :
    ∃ M b : Matrix J J ℤ, M.det = 1 ∧ ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j := by
  obtain ⟨M, hdet, hM⟩ := crtMatrixCoeffs hm hr
  choose b hb using hM
  exact ⟨M, b, hdet, fun i j => by rw [← hb i j, add_sub_cancel]⟩

/-! ### Multipliers -/

variable {U : Scheme.{u}} {𝒰 : Scheme.OpenCover.{v} U}

/-- The units `t a` are the local expressions of trivializations of the `m j`-th powers: on
overlaps `t b j = w a b j ^ m j * t a j`. -/
def IsPowerTrivialization (m : J → ℕ) (w : OverlapUnits 𝒰 J) (t : ∀ a, J → Γ(𝒰.X a, ⊤)ˣ) : Prop :=
  ∀ a b j, unitsMap (pullback.snd (𝒰.f a) (𝒰.f b)) (t b j) =
    w a b j ^ m j * unitsMap (pullback.fst (𝒰.f a) (𝒰.f b)) (t a j)

variable {m : J → ℕ} {r : J → ℤ} {M b : Matrix J J ℤ} {w : OverlapUnits 𝒰 J}
  {t : ∀ a, J → Γ(𝒰.X a, ⊤)ˣ}

/-- The monomials `∏ j, t a j ^ b i j` are multipliers for `M`, from the transition units `w` to
their powers with exponents `r`. -/
theorem isMultiplier_torsion (ht : IsPowerTrivialization m w t)
    (hM : ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) :
    IsMultiplier M w (fun a b i => w a b i ^ r i) fun a => monomialVec b (t a) := by
  intro a c
  have h : unitsPull (pullback.snd (𝒰.f a) (𝒰.f c)) (t c) =
      fun j => w a c j ^ m j * unitsPull (pullback.fst (𝒰.f a) (𝒰.f c)) (t a) j :=
    funext (ht a c)
  rw [unitsPull_monomialVec, unitsPull_monomialVec, h]
  exact monomialVec_mul_of_eq_diagonal_add hM _ _

/-! ### Isomorphisms of fibre products -/

variable {L Q : J → Over U} {eL : ∀ j, LineTrivialization 𝒰 (L j)}
  {eQ : ∀ j, LineTrivialization 𝒰 (Q j)}

/-- The isomorphism of fibre products over `U` given in every frame by
`∏ j, t a j ^ b i j * ∏ j, z j ^ M i j`. -/
def torsionBundleIso (hL : ∀ j, IsLineTransition (eL j) fun a b => w a b j)
    (hQ : ∀ j, IsLineTransition (eQ j) fun a b => w a b j ^ r j)
    (ht : IsPowerTrivialization m w t) (hdet : M.det = 1)
    (hM : ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) : ∏ᶜ L ≅ ∏ᶜ Q :=
  bundleIsoOfDet (product_isTransition hL)
    (product_isTransition (r := fun a b j => w a b j ^ r j) hQ) (isMultiplier_torsion ht hM)
    (hdet ▸ isUnit_one)

/-- The local formula of `torsionBundleIso`. -/
theorem localCoord_torsionBundleIso (hL : ∀ j, IsLineTransition (eL j) fun a b => w a b j)
    (hQ : ∀ j, IsLineTransition (eQ j) fun a b => w a b j ^ r j)
    (ht : IsPowerTrivialization m w t) (hdet : M.det = 1)
    (hM : ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ (∏ᶜ L).left) (s : W ⟶ 𝒰.X a) (hp : p ≫ (∏ᶜ L).hom = s ≫ 𝒰.f a)
    (hq : (p ≫ (torsionBundleIso hL hQ ht hdet hM).hom.left) ≫ (∏ᶜ Q).hom = s ≫ 𝒰.f a) :
    localCoord (productTrivialization eQ a).hom
        (p ≫ (torsionBundleIso hL hQ ht hdet hM).hom.left) s hq =
      unitsPull s (monomialVec b (t a)) *
        monomialVec M (localCoord (productTrivialization eL a).hom p s hp) :=
  localCoord_bundleMap (product_isTransition hL)
    (product_isTransition (r := fun a b j => w a b j ^ r j) hQ) (isMultiplier_torsion ht hM)
    a p s hp hq

/-- The local formula of `torsionBundleIso` in the coordinates of the factors. -/
theorem lineCoord_torsionBundleIso (hL : ∀ j, IsLineTransition (eL j) fun a b => w a b j)
    (hQ : ∀ j, IsLineTransition (eQ j) fun a b => w a b j ^ r j)
    (ht : IsPowerTrivialization m w t) (hdet : M.det = 1)
    (hM : ∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) (a : 𝒰.I₀) {W : Scheme.{u}}
    (p : W ⟶ (∏ᶜ L).left) (s : W ⟶ 𝒰.X a) (hp : p ≫ (∏ᶜ L).hom = s ≫ 𝒰.f a)
    (hpj : ∀ j, (p ≫ (Pi.π L j).left) ≫ (L j).hom = s ≫ 𝒰.f a) (i : J)
    (hqi : ((p ≫ (torsionBundleIso hL hQ ht hdet hM).hom.left) ≫ (Pi.π Q i).left) ≫ (Q i).hom =
      s ≫ 𝒰.f a) :
    lineCoord (eQ i a).hom
        ((p ≫ (torsionBundleIso hL hQ ht hdet hM).hom.left) ≫ (Pi.π Q i).left) s hqi =
      (∏ j, unitsMap s (t a j) ^ b i j) *
        ∏ j, lineCoord (eL j a).hom (p ≫ (Pi.π L j).left) s (hpj j) ^ M i j := by
  have hq : (p ≫ (torsionBundleIso hL hQ ht hdet hM).hom.left) ≫ (∏ᶜ Q).hom = s ≫ 𝒰.f a := by
    rw [Category.assoc, Over.w, hp]
  have h := congrFun (localCoord_torsionBundleIso hL hQ ht hdet hM a p s hp hq) i
  rw [localCoord_product eQ a _ s hq i hqi, unitsPull_monomialVec, Pi.mul_apply,
    monomialVec_apply, monomialVec_apply] at h
  simpa only [unitsPull_apply, localCoord_product eL a p s hp _ (hpj _)] using h

/-- For pairwise coprime `m j` and `r j` prime to `m j`, trivializations of the `m j`-th powers
give an isomorphism over `U` of the fibre products of the two families. It is monomial in every
frame, with one integer matrix of determinant one for all frames. -/
theorem exists_torsionBundleIso [Nontrivial J]
    (hm : Pairwise fun i j => (m i).Coprime (m j)) (hr : ∀ i, IsCoprime (r i) (m i : ℤ))
    (hL : ∀ j, IsLineTransition (eL j) fun a b => w a b j)
    (hQ : ∀ j, IsLineTransition (eQ j) fun a b => w a b j ^ r j)
    (ht : IsPowerTrivialization m w t) :
    ∃ (M b : Matrix J J ℤ) (Φ : ∏ᶜ L ≅ ∏ᶜ Q), M.det = 1 ∧
      (∀ i j, M i j = Matrix.diagonal r i j + m j * b i j) ∧
      ∀ (a : 𝒰.I₀) {W : Scheme.{u}} (p : W ⟶ (∏ᶜ L).left) (s : W ⟶ 𝒰.X a)
        (hp : p ≫ (∏ᶜ L).hom = s ≫ 𝒰.f a)
        (hq : (p ≫ Φ.hom.left) ≫ (∏ᶜ Q).hom = s ≫ 𝒰.f a),
        localCoord (productTrivialization eQ a).hom (p ≫ Φ.hom.left) s hq =
          unitsPull s (monomialVec b (t a)) *
            monomialVec M (localCoord (productTrivialization eL a).hom p s hp) := by
  obtain ⟨M, b, hdet, hM⟩ := exists_crtMatrix_quotient hm hr
  exact ⟨M, b, torsionBundleIso hL hQ ht hdet hM, hdet, hM,
    fun a _ p s hp hq => localCoord_torsionBundleIso hL hQ ht hdet hM a p s hp hq⟩

end LaurentCancellation
