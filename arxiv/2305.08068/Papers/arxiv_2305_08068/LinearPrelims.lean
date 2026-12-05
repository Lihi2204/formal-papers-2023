module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredric D. Ancel, "A Pythagorean Theorem for Volume", arXiv:2305.08068,
https://arxiv.org/abs/2305.08068. Original paper copyright (c) 2023 Fredric D. Ancel, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Linear Algebraic Preliminaries for the Pythagorean Theorem for Volume

This module formalizes the linear algebraic foundations from Sections 1 and 2 of Fredric D. Ancel,
*A Pythagorean Theorem for Volume* (`arXiv:2305.08068`), including the product formula for inner
products, translations and parallel affine subspaces, coordinate subspaces and orthogonal
projections in Euclidean space, the bilinear lifting lemma for exterior powers, the Gram
determinant inner product on exterior powers, and coordinate matrices of tuples and linear maps.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2305.08068»`:

- `inner_eq_sum_orthonormalBasis`: Product formula for inner products with respect to an
  orthonormal basis.
- `translation`, `translation_comp`, `translation_inv`, `isometry_translation`: Translations on an
  additive group / normed group and their composition, inverse, and isometry properties.
- `parallel_iff_exists_translation`, `parallel_iff_direction_eq`, `translation_submodule_eq_iff`:
  Parallel affine subspaces (`AffineSubspace.Parallel`) via translations and direction submodules,
  and translates of vector subspaces.
- `linearMap_comp_translation`: Equivariance of linear maps under translations.
- `coordSubspace`, `coordProj`, `coordProjAmbient`, `coordProj_eq_orthogonalProjectionOnto`,
  `coordProjAmbient_eq_starProjection`, `coordSubspaceBasis`, `coordSubspace_finrank`,
  `inner_coordSubspaceBasis_eq`: Coordinate subspaces, orthogonal coordinate projections and their
  identification with Mathlib's orthogonal projection API, and standard orthonormal bases in
  Euclidean space.
- `span_range_ιMulti_eq_top`, `liftBilinExteriorPower`, `existsUnique_bilin_exteriorPower`,
  `inner_exteriorPower_ιMulti`, `basis_exteriorPower_apply`, `orthonormalBasis_exteriorPower_apply`,
  `finrank_exteriorPower_eq_choose`: Spanning by decomposable `k`-vectors, bilinear universal
  property of exterior powers, Gram determinant inner product, induced bases, and dimension formula.
- `coordMatrixTuple`, `coordMatrixLinear`, `coordMatrixTuple_map`, `coordMatrixTuple_map_self`,
  `det_coordMatrixLinear_eq_det_linearMap`: Coordinate matrices of tuples and linear maps and their
  functoriality.

## Source correspondence

- Section 1 (Introduction, Product Formula for Inner Products):
  `inner_eq_sum_orthonormalBasis`.
- Abstract & Section 2 (Translations, affine subspaces, coordinate projections):
  `translation`, `translation_comp`, `translation_inv`, `isometry_translation`,
  `parallel_iff_exists_translation`, `parallel_iff_direction_eq`, `translation_submodule_eq_iff`,
  `coordSubspace`, `coordProj`, `coordProjAmbient`, `coordProj_eq_orthogonalProjectionOnto`,
  `coordProjAmbient_eq_starProjection`, `coordSubspaceBasis`.
- Section 2, Proposition 2.1: `linearMap_comp_translation`.
- Section 2, Remark 1: `span_range_ιMulti_eq_top`.
- Section 2, Remark 2: `finrank_exteriorPower_eq_choose`, `basis_exteriorPower_apply`,
  `orthonormalBasis_exteriorPower_apply`.
- Section 2, Lemma 2.2: `liftBilinExteriorPower`, `existsUnique_bilin_exteriorPower`,
  `inner_exteriorPower_ιMulti`.
- Section 2, Proposition 2.3: `coordMatrixTuple`, `coordMatrixLinear`, `coordMatrixTuple_map`,
  `coordMatrixTuple_map_self`, `det_coordMatrixLinear_eq_det_linearMap`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08068

open scoped Affine InnerProductSpace Matrix

/-! ### Product Formula for Inner Products -/

section InnerProduct

/-- The product formula for inner products: with respect to any finite orthonormal basis `u` of a
real inner product space `V`, the inner product `⟪x, y⟫_ℝ` equals the sum of products
`∑ i, ⟪x, u i⟫_ℝ * ⟪y, u i⟫_ℝ`. -/
theorem inner_eq_sum_orthonormalBasis {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] (u : OrthonormalBasis ι ℝ V) (x y : V) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪x, u i⟫_ℝ * ⟪y, u i⟫_ℝ := by
  rw [← u.sum_inner_mul_inner x y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (u i) y]

end InnerProduct

/-! ### Translations and Parallel Affine Subspaces -/

section Translations

/-- Translation by `p` on an additive commutative group `V`, sending `x` to `x + p`. -/
def translation {V : Type*} [AddCommGroup V] (p : V) : V → V :=
  fun x ↦ x + p

@[simp]
theorem translation_apply {V : Type*} [AddCommGroup V] (p x : V) :
    translation p x = x + p :=
  rfl

@[simp]
theorem translation_zero {V : Type*} [AddCommGroup V] :
    translation (0 : V) = id := by
  ext x
  simp

@[simp]
theorem translation_comp {V : Type*} [AddCommGroup V] (p q : V) :
    translation q ∘ translation p = translation (p + q) := by
  ext x
  simp [add_assoc]

/-- Every translation is bijective. -/
theorem translation_bijective {V : Type*} [AddCommGroup V] (p : V) :
    Function.Bijective (translation p) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨translation (-p), fun x ↦ by simp, fun x ↦ by simp⟩

/-- The inverse of translation by `p` is translation by `-p`. -/
@[simp]
theorem translation_inv {V : Type*} [AddCommGroup V] (p : V) :
    Function.invFun (translation p) = translation (-p) := by
  ext y
  have hy : translation p (Function.invFun (translation p) y) = y :=
    Function.invFun_eq ⟨translation (-p) y, by simp⟩
  exact (translation_bijective p).1 (by simpa using hy)

/-- Every translation on a normed additive commutative group is an isometry. -/
theorem isometry_translation {V : Type*} [NormedAddCommGroup V] (p : V) :
    Isometry (translation p) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp [dist_eq_norm]

/-- Two affine subspaces `W` and `W'` of a real vector space `V` are parallel (`W ∥ W'`) if and
only if `W'` is the image of `W` under some translation. -/
theorem parallel_iff_exists_translation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W W' : AffineSubspace ℝ V) :
    W ∥ W' ↔ ∃ q : V, (W' : Set V) = translation q '' (W : Set V) := by
  have himg (q : V) :
      ((W.map (AffineEquiv.constVAdd ℝ V q) : AffineSubspace ℝ V) : Set V) =
        translation q '' (W : Set V) := by
    rw [AffineSubspace.coe_map]
    exact Set.image_congr' fun x ↦ add_comm q x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, himg q⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, SetLike.coe_injective (hq.trans (himg q).symm)⟩

/-- Two nonempty affine subspaces of a real vector space are parallel if and only if they have
the same direction submodule. -/
theorem parallel_iff_direction_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W W' : AffineSubspace ℝ V} (hW : (W : Set V).Nonempty) (hW' : (W' : Set V).Nonempty) :
    W ∥ W' ↔ W.direction = W'.direction := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  have hW_ne : W ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot W).mp hW
  have hW'_ne : W' ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot W').mp hW'
  simp [hW_ne, hW'_ne]

/-- Two translates `translation p '' W₀` and `translation q '' W₀` of a real vector subspace `W₀`
coincide if and only if `p - q ∈ W₀`. -/
theorem translation_submodule_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W₀ : Submodule ℝ V) (p q : V) :
    translation p '' (W₀ : Set V) = translation q '' (W₀ : Set V) ↔ p - q ∈ W₀ := by
  constructor
  · intro h
    have hp : p ∈ translation q '' (W₀ : Set V) := by
      rw [← h]
      exact ⟨0, W₀.zero_mem, by simp⟩
    obtain ⟨x, hx, hxq⟩ := hp
    have hsub : p - q = x := by
      rw [← hxq]
      simp
    rwa [hsub]
  · intro hpq
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x + (p - q), W₀.add_mem hx hpq, ?_⟩
      simp [add_assoc]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - (p - q), W₀.sub_mem hx hpq, ?_⟩
      simp [sub_eq_add_neg, add_assoc]

/-- Any linear map `L : V →ₗ[ℝ] V'` intertwines translation by `p` on `V` with translation by
`L p` on `V'`. -/
theorem linearMap_comp_translation {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (L : V →ₗ[ℝ] V') (p : V) :
    L ∘ translation p = translation (L p) ∘ L := by
  ext x
  simp

end Translations

/-! ### Coordinate Subspaces and Projections in Euclidean Space -/

section CoordinateSubspaces

/-- For a `k`-element subset `J` of `Fin n`, `coordSubspace J` is the coordinate subspace of
`EuclideanSpace ℝ (Fin n)` consisting of all vectors whose `i`-th coordinate vanishes for
every `i ∉ J.val`. -/
def coordSubspace {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, i ∉ J.val → x i = 0}
  add_mem' {x y} hx hy i hi := by
    simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' r {x} hx i hi := by
    simp [hx i hi]

@[simp]
theorem mem_coordSubspace_iff {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ coordSubspace J ↔ ∀ i, i ∉ J.val → x i = 0 :=
  Iff.rfl

/-- The orthogonal coordinate projection from `EuclideanSpace ℝ (Fin n)` onto `coordSubspace J`,
retaining coordinates in `J.val` and zeroing all others. -/
def coordProj {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] coordSubspace J where
  toFun x := ⟨WithLp.toLp 2 fun i ↦ if i ∈ J.val then x i else 0, fun i hi ↦ by simp [hi]⟩
  map_add' x y := by
    ext i
    by_cases hi : i ∈ J.val <;> simp [hi]
  map_smul' r x := by
    ext i
    by_cases hi : i ∈ J.val <;> simp [hi]

@[simp]
theorem coordProj_apply_val_apply {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (coordProj J x : EuclideanSpace ℝ (Fin n)) i = if i ∈ J.val then x i else 0 :=
  rfl

/-- The orthogonal coordinate projection onto `coordSubspace J` viewed as an endomorphism of
`EuclideanSpace ℝ (Fin n)`. -/
def coordProjAmbient {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (coordSubspace J).subtype.comp (coordProj J)

@[simp]
theorem coordProjAmbient_apply {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordProjAmbient J x i = if i ∈ J.val then x i else 0 :=
  rfl

/-- `coordProjAmbient J x` equals the ambient coercion of `coordProj J x`. -/
theorem coordProjAmbient_eq_coe_coordProj {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordProjAmbient J x = (coordProj J x : EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The coordinate projection restricts to the identity on `coordSubspace J`. -/
@[simp]
theorem coordProj_coe_self {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : coordSubspace J) :
    coordProj J (x : EuclideanSpace ℝ (Fin n)) = x := by
  ext i
  by_cases hi : i ∈ J.val
  · simp [hi]
  · simp [hi, x.2 i hi]

/-- The ambient coordinate projection `coordProjAmbient J` agrees with Mathlib's orthogonal
projection `Submodule.starProjection` onto `coordSubspace J`. -/
theorem coordProjAmbient_eq_starProjection {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordProjAmbient J x = (coordSubspace J).starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (coordProj J x).2 fun w hw ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ J.val
  · simp [hi]
  · simp [hw i hi]

/-- The coordinate projection `coordProj J` agrees with Mathlib's orthogonal projection
`Submodule.orthogonalProjectionOnto` onto `coordSubspace J`. -/
theorem coordProj_eq_orthogonalProjectionOnto {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordProj J x = (coordSubspace J).orthogonalProjectionOnto x :=
  Subtype.ext (coordProjAmbient_eq_starProjection J x)

private lemma ofFinEmbEquiv_symm_mem {n k : ℕ} (J : Set.powersetCard (Fin n) k) (t : Fin k) :
    Set.powersetCard.ofFinEmbEquiv.symm J t ∈ J.val :=
  Finset.orderEmbOfFin_mem J.val J.prop t

private noncomputable def coordSubspaceBasisVec {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (t : Fin k) : coordSubspace J :=
  ⟨EuclideanSpace.basisFun (Fin n) ℝ (Set.powersetCard.ofFinEmbEquiv.symm J t), by
    intro i hi
    have hne : i ≠ Set.powersetCard.ofFinEmbEquiv.symm J t := by
      intro heq
      exact hi (heq ▸ ofFinEmbEquiv_symm_mem J t)
    simp [EuclideanSpace.basisFun_apply, hne]⟩

private lemma orthonormal_coordSubspaceBasisVec {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    Orthonormal ℝ (coordSubspaceBasisVec J) := by
  rw [orthonormal_iff_ite]
  intro t₁ t₂
  change ⟪EuclideanSpace.basisFun (Fin n) ℝ (Set.powersetCard.ofFinEmbEquiv.symm J t₁),
    EuclideanSpace.basisFun (Fin n) ℝ (Set.powersetCard.ofFinEmbEquiv.symm J t₂)⟫_ℝ =
      if t₁ = t₂ then 1 else 0
  rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal]
  simp [(Set.powersetCard.ofFinEmbEquiv.symm J).injective.eq_iff]

private lemma top_le_span_coordSubspaceBasisVec {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    ⊤ ≤ Submodule.span ℝ (Set.range (coordSubspaceBasisVec J)) := by
  intro x _
  have hx : x = ∑ t : Fin k, x.1 (Set.powersetCard.ofFinEmbEquiv.symm J t) •
      coordSubspaceBasisVec J t := by
    ext i
    rw [Submodule.coe_sum, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul,
      coordSubspaceBasisVec, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hi : i ∈ J.val
    · have hi' : i ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm J) :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J i).mpr hi
      obtain ⟨t₀, ht₀⟩ := hi'
      rw [Finset.sum_eq_single t₀]
      · simp [ht₀]
      · intro t _ hne
        have hne' : i ≠ Set.powersetCard.ofFinEmbEquiv.symm J t := by
          rw [← ht₀]
          exact fun h ↦ hne ((Set.powersetCard.ofFinEmbEquiv.symm J).injective h).symm
        simp [hne']
      · intro ht₀'
        exact absurd (Finset.mem_univ t₀) ht₀'
    · rw [x.2 i hi]
      symm
      apply Finset.sum_eq_zero
      intro t _
      have hne : i ≠ Set.powersetCard.ofFinEmbEquiv.symm J t := by
        intro heq
        exact hi (heq ▸ ofFinEmbEquiv_symm_mem J t)
      simp [hne]
  rw [hx]
  exact Submodule.sum_mem _ fun t _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- The standard ordered orthonormal basis of `coordSubspace J`, indexed by `Fin k` via the
strictly increasing enumeration `Set.powersetCard.ofFinEmbEquiv.symm J` of `J.val`. -/
@[no_expose] noncomputable def coordSubspaceBasis {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    OrthonormalBasis (Fin k) ℝ (coordSubspace J) :=
  OrthonormalBasis.mk (orthonormal_coordSubspaceBasisVec J)
    (top_le_span_coordSubspaceBasisVec J)

/-- Each basis vector of `coordSubspaceBasis J` coerces to the corresponding standard basis vector
of `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem coordSubspaceBasis_apply_val {n k : ℕ} (J : Set.powersetCard (Fin n) k) (t : Fin k) :
    (coordSubspaceBasis J t : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.basisFun (Fin n) ℝ (Set.powersetCard.ofFinEmbEquiv.symm J t) := by
  rw [coordSubspaceBasis, OrthonormalBasis.coe_mk]
  rfl

/-- The coordinate subspace associated to a `k`-element subset of `Fin n` has dimension `k`. -/
theorem coordSubspace_finrank {n k : ℕ} (J : Set.powersetCard (Fin n) k) :
    Module.finrank ℝ (coordSubspace J) = k := by
  rw [Module.finrank_eq_card_basis (coordSubspaceBasis J).toBasis, Fintype.card_fin]

/-- The inner product of a vector `x` with the `t`-th basis vector of `coordSubspace J` equals
the corresponding coordinate of `x`. -/
theorem inner_coordSubspaceBasis_eq_apply {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) (t : Fin k) :
    ⟪x, (coordSubspaceBasis J t : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      x (Set.powersetCard.ofFinEmbEquiv.symm J t) := by
  rw [coordSubspaceBasis_apply_val, EuclideanSpace.inner_basisFun_real]

/-- The inner product of `x` with each basis vector of `coordSubspace J` agrees with the inner
product of its coordinate projection `coordProj J x` with that basis vector. -/
theorem inner_coordSubspaceBasis_eq {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (x : EuclideanSpace ℝ (Fin n)) (t : Fin k) :
    ⟪x, (coordSubspaceBasis J t : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪(coordProj J x : EuclideanSpace ℝ (Fin n)),
        (coordSubspaceBasis J t : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rw [inner_coordSubspaceBasis_eq_apply, inner_coordSubspaceBasis_eq_apply,
    coordProj_apply_val_apply]
  simp [ofFinEmbEquiv_symm_mem]

end CoordinateSubspaces

/-! ### Bilinear Lifting and Inner Product on Exterior Powers -/

section ExteriorPowers

/-- The decomposable `k`-vectors `exteriorPower.ιMulti ℝ k v` span the `k`-th exterior power
`⋀[ℝ]^k V`. -/
theorem span_range_ιMulti_eq_top {V : Type*} {k : ℕ} [AddCommGroup V] [Module ℝ V] :
    Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k : (Fin k → V) → ⋀[ℝ]^k V)) = ⊤ :=
  exteriorPower.ιMulti_span ℝ k V

/-- Lift a bi-alternating map `α : V [⋀^Fin k]→ₗ[ℝ] (V [⋀^Fin k]→ₗ[ℝ] W)` to a bilinear map
`⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V →ₗ[ℝ] W` via the universal property of the `k`-th exterior power. -/
noncomputable def liftBilinExteriorPower {V W : Type*} {k : ℕ}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (α : V [⋀^Fin k]→ₗ[ℝ] (V [⋀^Fin k]→ₗ[ℝ] W)) :
    ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V →ₗ[ℝ] W :=
  exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := k) (M := V) (N := W)).toLinearMap
      |>.compAlternatingMap α)

@[simp]
theorem liftBilinExteriorPower_ιMulti {V W : Type*} {k : ℕ}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (α : V [⋀^Fin k]→ₗ[ℝ] (V [⋀^Fin k]→ₗ[ℝ] W)) (v w : Fin k → V) :
    liftBilinExteriorPower α (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ k w) = α v w := by
  simp [liftBilinExteriorPower]

/-- Bilinear lifting lemma for exterior powers: every bi-alternating map
`α : V [⋀^Fin k]→ₗ[ℝ] (V [⋀^Fin k]→ₗ[ℝ] W)` extends uniquely to a bilinear map on `⋀[ℝ]^k V`
intertwining `exteriorPower.ιMulti ℝ k` in both arguments. -/
theorem existsUnique_bilin_exteriorPower {V W : Type*} {k : ℕ}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (α : V [⋀^Fin k]→ₗ[ℝ] (V [⋀^Fin k]→ₗ[ℝ] W)) :
    ∃! β : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V →ₗ[ℝ] W,
      ∀ v w : Fin k → V,
        β (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ k w) = α v w := by
  refine ⟨liftBilinExteriorPower α, fun v w ↦ liftBilinExteriorPower_ιMulti α v w, ?_⟩
  intro β hβ
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  change β (exteriorPower.ιMulti ℝ k v) = liftBilinExteriorPower α (exteriorPower.ιMulti ℝ k v)
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
  simpa using hβ v w

/-- The inner product of two decomposable `k`-vectors in `⋀[ℝ]^k V` equals the determinant of the
matrix of pairwise inner products `(⟪v i, w j⟫_ℝ)_{i, j}`. -/
theorem inner_exteriorPower_ιMulti {V : Type*} {k : ℕ} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v w : Fin k → V) :
    ⟪exteriorPower.ιMulti ℝ k v, exteriorPower.ιMulti ℝ k w⟫_ℝ =
      (Matrix.of fun i j ↦ ⟪v i, w j⟫_ℝ).det := by
  rw [exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

/-- Explicit evaluation of the induced exterior-power basis `u.exteriorPower k` on a `k`-element
subset `J` of the ordered index type `I` for any ordered basis `u` of `V`. -/
theorem basis_exteriorPower_apply {V I : Type*} {k : ℕ} [AddCommGroup V] [Module ℝ V]
    [LinearOrder I] (u : Module.Basis I ℝ V) (J : Set.powersetCard I k) :
    u.exteriorPower k J =
      exteriorPower.ιMulti ℝ k (fun t ↦ u (Set.powersetCard.ofFinEmbEquiv.symm J t)) := by
  rw [exteriorPower.basis_apply]
  rfl

/-- Explicit evaluation of the induced orthonormal basis `u.exteriorPower k` on a `k`-element
subset `J` of the ordered index type `I`. -/
theorem orthonormalBasis_exteriorPower_apply {V I : Type*} {k : ℕ} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype I] [LinearOrder I]
    (u : OrthonormalBasis I ℝ V) (J : Set.powersetCard I k) :
    u.exteriorPower k J =
      exteriorPower.ιMulti ℝ k (fun t ↦ u (Set.powersetCard.ofFinEmbEquiv.symm J t)) := by
  change (u.exteriorPower k).toBasis J = _
  rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
  rfl

/-- The dimension of the `k`-th exterior power of a finite-dimensional real vector space `V` is
`Nat.choose (Module.finrank ℝ V) k`. -/
theorem finrank_exteriorPower_eq_choose {V : Type*} {k : ℕ} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ (⋀[ℝ]^k V) = (Module.finrank ℝ V).choose k :=
  exteriorPower.finrank_eq (n := k) ℝ V

end ExteriorPowers

/-! ### Coordinate Matrices of Tuples and Linear Maps -/

section CoordinateMatrices

/-- The `m × k` coordinate matrix `C_u(v)` of an `m`-tuple `v` of vectors in `V` with respect to
an ordered basis `u` of `V`: its `i`-th row lists the coordinates of `v i` in the basis `u`. -/
noncomputable def coordMatrixTuple {V : Type*} {k m : ℕ} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ V) (v : Fin m → V) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ u.repr (v i) j

@[simp]
theorem coordMatrixTuple_apply {V : Type*} {k m : ℕ} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ V) (v : Fin m → V) (i : Fin m) (j : Fin k) :
    coordMatrixTuple u v i j = u.repr (v i) j :=
  rfl

/-- Each vector `v i` is reconstructed from the `i`-th row of `coordMatrixTuple u v`. -/
theorem sum_coordMatrixTuple_smul {V : Type*} {k m : ℕ} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ V) (v : Fin m → V) (i : Fin m) :
    ∑ j : Fin k, coordMatrixTuple u v i j • u j = v i :=
  u.sum_repr (v i)

/-- The coordinate matrix `coordMatrixTuple u v` is uniquely characterized by the linear
combination equations `v i = ∑ j, C i j • u j`. -/
theorem coordMatrixTuple_unique {V : Type*} {k m : ℕ} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ V) (v : Fin m → V) (C : Matrix (Fin m) (Fin k) ℝ)
    (hC : ∀ i : Fin m, v i = ∑ j : Fin k, C i j • u j) :
    C = coordMatrixTuple u v := by
  ext i j
  rw [coordMatrixTuple_apply, hC i, map_sum]
  simp [Finset.sum_apply', Finsupp.single_apply]

/-- The coordinate matrix of a basis `u` with respect to itself is the identity matrix. -/
@[simp]
theorem coordMatrixTuple_self {V : Type*} {k : ℕ} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ V) :
    coordMatrixTuple u u = 1 := by
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply]

/-- The `k × m` coordinate matrix `C_{u, v}(L)` of a linear map `L : U →ₗ[ℝ] V` with respect to
ordered bases `u` of `U` and `v` of `V`: its `i`-th row lists the coordinates of `L (u i)` in
the basis `v`. -/
noncomputable def coordMatrixLinear {U V : Type*} {k m : ℕ} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (u : Module.Basis (Fin k) ℝ U) (v : Module.Basis (Fin m) ℝ V)
    (L : U →ₗ[ℝ] V) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ v.repr (L (u i)) j

@[simp]
theorem coordMatrixLinear_apply {U V : Type*} {k m : ℕ} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (u : Module.Basis (Fin k) ℝ U) (v : Module.Basis (Fin m) ℝ V)
    (L : U →ₗ[ℝ] V) (i : Fin k) (j : Fin m) :
    coordMatrixLinear u v L i j = v.repr (L (u i)) j :=
  rfl

/-- `coordMatrixLinear u v L` is the transpose of Mathlib's column-convention matrix
`LinearMap.toMatrix u v L`. -/
theorem coordMatrixLinear_eq_toMatrix_transpose {U V : Type*} {k m : ℕ}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis (Fin k) ℝ U) (v : Module.Basis (Fin m) ℝ V) (L : U →ₗ[ℝ] V) :
    coordMatrixLinear u v L = (LinearMap.toMatrix u v L)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- For an endomorphism `L : U →ₗ[ℝ] U` and ordered basis `u` of `U`, the determinant of
`coordMatrixLinear u u L` equals `LinearMap.det L`. -/
theorem det_coordMatrixLinear_eq_det_linearMap {U : Type*} {k : ℕ}
    [AddCommGroup U] [Module ℝ U] (u : Module.Basis (Fin k) ℝ U) (L : U →ₗ[ℝ] U) :
    (coordMatrixLinear u u L).det = LinearMap.det L := by
  rw [coordMatrixLinear_eq_toMatrix_transpose, Matrix.det_transpose, LinearMap.det_toMatrix]

/-- Functoriality of coordinate matrices under a linear map: the coordinate matrix of `L ∘ w`
with respect to `v` equals the product of the coordinate matrix of `w` with respect to `u` and
the coordinate matrix of `L` with respect to `u` and `v`. -/
theorem coordMatrixTuple_map {U V : Type*} {k m r : ℕ} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (u : Module.Basis (Fin k) ℝ U) (v : Module.Basis (Fin m) ℝ V)
    (L : U →ₗ[ℝ] V) (w : Fin r → U) :
    coordMatrixTuple v (fun i ↦ L (w i)) =
      coordMatrixTuple u w * coordMatrixLinear u v L := by
  ext i j
  rw [coordMatrixTuple_apply, Matrix.mul_apply]
  conv_lhs => rw [← sum_coordMatrixTuple_smul u w i]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp

/-- In particular, for an endomorphism `L : U →ₗ[ℝ] U` and ordered basis `u`, the coordinate
matrix of the image tuple `L ∘ u` with respect to `u` coincides with `coordMatrixLinear u u L`. -/
theorem coordMatrixTuple_map_self {U : Type*} {k : ℕ} [AddCommGroup U] [Module ℝ U]
    (u : Module.Basis (Fin k) ℝ U) (L : U →ₗ[ℝ] U) :
    coordMatrixTuple u (fun i ↦ L (u i)) = coordMatrixLinear u u L := by
  rw [coordMatrixTuple_map u u L u, coordMatrixTuple_self, Matrix.one_mul]

end CoordinateMatrices

end Papers.arxiv_2305_08068
