module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredric D. Ancel, "A Pythagorean Theorem for Volume", arXiv:2305.08068,
https://arxiv.org/abs/2305.08068. Original paper copyright (c) 2023 Fredric D. Ancel, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2305_08068.LinearPrelims
public import Papers.arxiv_2305_08068.MeasurePrelims

/-!
# The Product Formula for Volume on Parallelepipeds

This module formalizes Section 4 of Fredric D. Ancel, *A Pythagorean Theorem for Volume*
(`arXiv:2305.08068`), proving the coordinate-determinant formula for the $k$-dimensional volume of
a parallelepiped, the Gram determinant formula for the inner product of $k$-vectors in
$\Lambda_k(\mathbb{E}^n)$ and its relation to parallelepiped volumes, the corresponding coordinate
projection formulas, and the Product Formula for Volume on $k$-dimensional parallelepipeds lying in
a $k$-dimensional vector subspace of $\mathbb{E}^n$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2305.08068»`:

* `volume_image_linearMap_eq_abs_det_coordMatrix`,
  `volume_real_image_linearMap_eq_abs_det_coordMatrix`: linear-map volume scaling expressed via
  `coordMatrixLinear`.
* `volume_parallelepiped_eq_abs_det`, `volume_real_parallelepiped_eq_abs_det`,
  `volume_parallelepiped_lt_top`, `nullMeasurableSet_parallelepiped`,
  `affineVol_parallelepiped_eq`, `euclideanHausdorffMeasure_parallelepiped_eq`,
  `affineVol_parallelepiped_eq_euclideanHausdorffMeasure`: parallelepiped volume in terms of
  $|\det C_{\mathbf{u}}(\mathbf{x})|$, finiteness, null-measurability, and agreement with intrinsic
  affine volume and $k$-dimensional Euclidean Hausdorff measure.
* `inner_exteriorPower_parallelepiped`: Gram determinant product formula for the exterior-power
  inner product of two $k$-tuples in a $k$-dimensional subspace.
* `exists_swap_det_mul_nonneg`, `exists_neg_zero_det_mul_nonneg`,
  `inner_exteriorPower_eq_volume_parallelepiped_of_det_mul_nonneg`,
  `abs_inner_exteriorPower_eq_volume_parallelepiped`: sign alignment and the exterior-power inner
  product as a product of parallelepiped volumes.
* `inner_exteriorPower_coordSubspaceBasis`, `coordMatrixTuple_coordProj_eq_mul`,
  `inner_exteriorPower_coordSubspaceBasis_mul_eq`,
  `inner_exteriorPower_coordSubspaceBasis_mul_nonneg_of_det_mul_nonneg`,
  `inner_exteriorPower_coordSubspaceBasis_mul_eq_volume_of_det_mul_nonneg`,
  `abs_inner_exteriorPower_coordSubspaceBasis_mul_eq_volume`: coordinate projection determinant
  identities and projected parallelepiped volume products.
* `volume_real_parallelepiped_mul_eq_sum`, `volume_parallelepiped_mul_eq_sum`,
  `affineVol_parallelepiped_mul_eq_sum`, `euclideanHausdorffMeasure_parallelepiped_mul_eq_sum`:
  the Product Formula for Volume on $k$-dimensional parallelepipeds in real, extended-nonnegative,
  intrinsic affine, and Euclidean Hausdorff forms.

## Source correspondence

* Section 4 (`\section{The Proof of the Product Formula for Volume - for parallelopipeds}`,
  lines 628–748 of `Pythag-volume.tex`):
  - Equation ($\alpha$): `volume_parallelepiped_eq_abs_det`,
    `volume_real_parallelepiped_eq_abs_det`, `volume_parallelepiped_lt_top`,
    `nullMeasurableSet_parallelepiped`, `affineVol_parallelepiped_eq`.
  - Equation ($\gamma$): `inner_exteriorPower_parallelepiped`.
  - Equations ($\delta$) and ($\beta$) with sign alignment: `exists_swap_det_mul_nonneg`,
    `exists_neg_zero_det_mul_nonneg`,
    `inner_exteriorPower_eq_volume_parallelepiped_of_det_mul_nonneg`,
    `abs_inner_exteriorPower_eq_volume_parallelepiped`.
  - Coordinate projection equations ($\epsilon$) and ($\zeta$):
    `inner_exteriorPower_coordSubspaceBasis`, `coordMatrixTuple_coordProj_eq_mul`,
    `inner_exteriorPower_coordSubspaceBasis_mul_eq`,
    `inner_exteriorPower_coordSubspaceBasis_mul_nonneg_of_det_mul_nonneg`,
    `inner_exteriorPower_coordSubspaceBasis_mul_eq_volume_of_det_mul_nonneg`,
    `abs_inner_exteriorPower_coordSubspaceBasis_mul_eq_volume`.
  - Equation ($\eta$): `volume_real_parallelepiped_mul_eq_sum`, `volume_parallelepiped_mul_eq_sum`,
    `affineVol_parallelepiped_mul_eq_sum`,
    `euclideanHausdorffMeasure_parallelepiped_mul_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08068

open MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal InnerProductSpace Matrix Pointwise

/-! ### 1. Linear-Map Volume Scaling via Coordinate Matrices -/

section LinearMapCoordVolume

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Under a linear map `L : V →ₗ[ℝ] W` between finite-dimensional real inner product spaces with
ordered orthonormal bases `v` and `w`, the Lebesgue volume of `L '' A` scales by
`|(coordMatrixLinear v.toBasis w.toBasis L).det|`. -/
theorem volume_image_linearMap_eq_abs_det_coordMatrix {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    (L : V →ₗ[ℝ] W) (A : Set V) :
    (volume : Measure W) (L '' A) =
      ENNReal.ofReal |(coordMatrixLinear v.toBasis w.toBasis L).det| *
        (volume : Measure V) A := by
  rw [volume_image_linearMap_eq_abs_det v w L A, coordMatrixLinear_eq_toMatrix_transpose,
    Matrix.det_transpose]

/-- Real-valued linear-map volume scaling in terms of `coordMatrixLinear` for finite-volume
subsets `A`. -/
theorem volume_real_image_linearMap_eq_abs_det_coordMatrix {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    (L : V →ₗ[ℝ] W) {A : Set V} (hA : (volume : Measure V) A ≠ ⊤) :
    (volume : Measure W).real (L '' A) =
      |(coordMatrixLinear v.toBasis w.toBasis L).det| * (volume : Measure V).real A := by
  rw [Measure.real, volume_image_linearMap_eq_abs_det_coordMatrix v w L A,
    ← MeasureTheory.ofReal_measureReal hA, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) MeasureTheory.measureReal_nonneg)]

end LinearMapCoordVolume

/-! ### 2. Parallelepiped Volume, Measurability, and Affine Volume Agreement -/

section ParallelepipedVolume

private lemma isCompact_parallelepiped {V : Type*} {k : ℕ}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (x : Fin k → V) :
    IsCompact (parallelepiped x) := by
  refine isCompact_Icc.image ?_
  exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Every parallelepiped spanned by a finite family of vectors in a finite-dimensional real inner
product space has finite Lebesgue volume. -/
theorem volume_parallelepiped_lt_top {k : ℕ} (x : Fin k → V) :
    (volume : Measure V) (parallelepiped x) ≠ ⊤ :=
  (isCompact_parallelepiped x).measure_lt_top.ne

/-- Every parallelepiped spanned by a finite family of vectors in a finite-dimensional real inner
product space is Lebesgue null-measurable. -/
theorem nullMeasurableSet_parallelepiped {k : ℕ} (x : Fin k → V) :
    NullMeasurableSet (parallelepiped x) (volume : Measure V) :=
  (isCompact_parallelepiped x).isClosed.measurableSet.nullMeasurableSet

/-- The Lebesgue volume of the parallelepiped spanned by `x : Fin k → V` equals
`ENNReal.ofReal |(coordMatrixTuple u.toBasis x).det|` for any ordered orthonormal basis `u` of `V`.
-/
theorem volume_parallelepiped_eq_abs_det {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V) (x : Fin k → V) :
    (volume : Measure V) (parallelepiped x) =
      ENNReal.ofReal |(coordMatrixTuple u.toBasis x).det| := by
  let L : V →ₗ[ℝ] V := u.toBasis.constr ℝ x
  have hL : (fun i ↦ L (u i)) = x := funext fun i ↦ u.toBasis.constr_basis ℝ x i
  have himg : L '' parallelepiped u = parallelepiped x := by
    rw [image_parallelepiped L u]
    exact congrArg parallelepiped hL
  have hmat : coordMatrixLinear u.toBasis u.toBasis L = coordMatrixTuple u.toBasis x := by
    rw [← coordMatrixTuple_map_self u.toBasis L]
    exact congrArg (coordMatrixTuple u.toBasis) hL
  rw [← himg, volume_image_linearMap_eq_abs_det_coordMatrix u u L (parallelepiped u), hmat,
    u.volume_parallelepiped, mul_one]

/-- Real-valued Lebesgue volume of the parallelepiped spanned by `x : Fin k → V` with respect to an
ordered orthonormal basis `u` of `V`. -/
theorem volume_real_parallelepiped_eq_abs_det {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V) (x : Fin k → V) :
    (volume : Measure V).real (parallelepiped x) = |(coordMatrixTuple u.toBasis x).det| := by
  rw [Measure.real, volume_parallelepiped_eq_abs_det u x, ENNReal.toReal_ofReal (abs_nonneg _)]

end ParallelepipedVolume

section AffineParallelepiped

/-- For a vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and any `x : Fin k → V`, the
intrinsic affine volume of the embedded parallelepiped along `V.toAffineSubspace` equals the
intrinsic `volume` of `parallelepiped x` in `V`. -/
theorem affineVol_parallelepiped_eq {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (x : Fin k → V) :
    affineVol V.toAffineSubspace (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      (volume : Measure V) (parallelepiped x) := by
  have himg : V.subtype '' parallelepiped x =
      parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) :=
    image_parallelepiped V.subtype x
  have hsub : parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) ⊆
      (V.toAffineSubspace : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← himg, Submodule.coe_toAffineSubspace]
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  rw [affineVol_eq_euclideanHausdorffMeasure V.toAffineSubspace hsub,
    Submodule.toAffineSubspace_direction, ← himg]
  change μHE[Module.finrank ℝ V] (Subtype.val '' parallelepiped x) = _
  rw [isometry_subtype_coe.euclideanHausdorffMeasure_image,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- For a `k`-dimensional vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and `x : Fin k → V`,
the `k`-dimensional Euclidean Hausdorff measure of the embedded parallelepiped agrees with the
intrinsic `volume` of `parallelepiped x` in `V`. -/
theorem euclideanHausdorffMeasure_parallelepiped_eq {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x : Fin k → V) :
    μHE[k] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      (volume : Measure V) (parallelepiped x) := by
  have himg : V.subtype '' parallelepiped x =
      parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) :=
    image_parallelepiped V.subtype x
  have hrank : μHE[k] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      μHE[Module.finrank ℝ V] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) :=
    congrArg (fun d ↦ μHE[d] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))))) hk.symm
  rw [hrank, ← himg]
  change μHE[Module.finrank ℝ V] (Subtype.val '' parallelepiped x) = _
  rw [isometry_subtype_coe.euclideanHausdorffMeasure_image,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- For a `k`-dimensional vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and `x : Fin k → V`,
the intrinsic affine volume of the embedded parallelepiped equals its `k`-dimensional Euclidean
Hausdorff measure. -/
theorem affineVol_parallelepiped_eq_euclideanHausdorffMeasure {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x : Fin k → V) :
    affineVol V.toAffineSubspace (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      μHE[k] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) :=
  (affineVol_parallelepiped_eq x).trans (euclideanHausdorffMeasure_parallelepiped_eq hk x).symm

end AffineParallelepiped

/-! ### 3. Exterior-Power Inner Product, Sign Alignment, and Volume Products -/

section ExteriorPowerParallelepiped

private lemma inner_matrix_eq_coordMatrixTuple_mul_transpose {V : Type*} {k m : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : OrthonormalBasis (Fin k) ℝ V) (x y : Fin m → V) :
    Matrix.of (fun i j ↦ ⟪x i, y j⟫_ℝ) =
      coordMatrixTuple u.toBasis x * (coordMatrixTuple u.toBasis y)ᵀ := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, inner_eq_sum_orthonormalBasis u (x i) (y j)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, coordMatrixTuple_apply, coordMatrixTuple_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    real_inner_comm (x i) (u r), real_inner_comm (y j) (u r)]

/-- The inner product in $\Lambda_k(\mathbb{E}^n)$ of the decomposable $k$-vectors spanned by two
$k$-tuples `x, y : Fin k → V` in a subspace `V` with ordered orthonormal basis `u` equals the
product of their coordinate determinants. -/
theorem inner_exteriorPower_parallelepiped {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    (x y : Fin k → V) :
    ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))⟫_ℝ =
      (coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det := by
  rw [inner_exteriorPower_ιMulti]
  have hmat :
      (Matrix.of fun i j ↦
          ⟪(x i : EuclideanSpace ℝ (Fin n)), (y j : EuclideanSpace ℝ (Fin n))⟫_ℝ) =
        coordMatrixTuple u.toBasis x * (coordMatrixTuple u.toBasis y)ᵀ := by
    simpa [Submodule.coe_inner] using inner_matrix_eq_coordMatrixTuple_mul_transpose u x y
  rw [hmat, Matrix.det_mul, Matrix.det_transpose]

/-- When `det (coordMatrixTuple u.toBasis x)` and `det (coordMatrixTuple u.toBasis y)` have
nonnegative product, the exterior-power inner product of the embedded tuples equals the product of
the real parallelepiped volumes. -/
theorem inner_exteriorPower_eq_volume_parallelepiped_of_det_mul_nonneg {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    {x y : Fin k → V}
    (hdet : 0 ≤ (coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det) :
    ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))⟫_ℝ =
      (volume : Measure V).real (parallelepiped x) *
        (volume : Measure V).real (parallelepiped y) := by
  rw [inner_exteriorPower_parallelepiped u x y, ← abs_of_nonneg hdet, abs_mul,
    volume_real_parallelepiped_eq_abs_det u x, volume_real_parallelepiped_eq_abs_det u y]

/-- For any $k$-dimensional vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and any
`x, y : Fin k → V`, the absolute value of the exterior-power inner product equals the product of
the real parallelepiped volumes. -/
theorem abs_inner_exteriorPower_eq_volume_parallelepiped {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x y : Fin k → V) :
    |⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))⟫_ℝ| =
      (volume : Measure V).real (parallelepiped x) *
        (volume : Measure V).real (parallelepiped y) := by
  let u : OrthonormalBasis (Fin k) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hk)
  rw [inner_exteriorPower_parallelepiped u x y, abs_mul,
    volume_real_parallelepiped_eq_abs_det u x, volume_real_parallelepiped_eq_abs_det u y]

/-- Sign alignment for `2 ≤ k`: swapping indices `0` and `1` of `y` if necessary yields a tuple
`y'` spanning the exact same parallelepiped whose coordinate determinant has the same sign as that
of `x`. -/
theorem exists_swap_det_mul_nonneg {V : Type*} {k : ℕ}
    [AddCommGroup V] [Module ℝ V] (hk : 2 ≤ k)
    (u : Module.Basis (Fin k) ℝ V) (x y : Fin k → V) :
    ∃ y' : Fin k → V,
      0 ≤ (coordMatrixTuple u x).det * (coordMatrixTuple u y').det ∧
      parallelepiped y' = parallelepiped y := by
  rcases le_total 0 ((coordMatrixTuple u x).det * (coordMatrixTuple u y).det) with hpos | hneg
  · exact ⟨y, hpos, rfl⟩
  · let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    let σ : Equiv.Perm (Fin k) := Equiv.swap i₀ i₁
    refine ⟨y ∘ σ, ?_, parallelepiped_comp_equiv y σ⟩
    have hsub : coordMatrixTuple u (y ∘ σ) = (coordMatrixTuple u y).submatrix σ id := by
      ext i j
      rfl
    have hdet : (coordMatrixTuple u (y ∘ σ)).det = -(coordMatrixTuple u y).det := by
      rw [hsub, Matrix.det_permute σ (coordMatrixTuple u y), Equiv.Perm.sign_swap hi]
      simp
    rw [hdet, mul_neg]
    linarith

/-- Sign alignment for `k = 1`: negating `y` if necessary yields a tuple `y'` with the same
parallelepiped volume whose coordinate determinant has the same sign as that of `x`. -/
theorem exists_neg_zero_det_mul_nonneg {V : Type*} {k : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hk : k = 1) (u : Module.Basis (Fin k) ℝ V) (x y : Fin k → V) :
    ∃ y' : Fin k → V,
      0 ≤ (coordMatrixTuple u x).det * (coordMatrixTuple u y').det ∧
      (volume : Measure V) (parallelepiped y') = (volume : Measure V) (parallelepiped y) := by
  rcases le_total 0 ((coordMatrixTuple u x).det * (coordMatrixTuple u y).det) with hpos | hneg
  · exact ⟨y, hpos, rfl⟩
  · refine ⟨fun i ↦ -y i, ?_, ?_⟩
    · have hmat : coordMatrixTuple u (fun i ↦ -y i) = -coordMatrixTuple u y := by
        ext i j
        simp [coordMatrixTuple_apply]
      have hpow : (-1 : ℝ) ^ k = -1 := by rw [hk, pow_one]
      have hdet : (coordMatrixTuple u (fun i ↦ -y i)).det = -(coordMatrixTuple u y).det := by
        rw [hmat, Matrix.det_neg, Fintype.card_fin, hpow, neg_one_mul]
      rw [hdet, mul_neg]
      linarith
    · have himg : (-LinearMap.id : V →ₗ[ℝ] V) '' parallelepiped y =
          parallelepiped (fun i ↦ -y i) := by
        rw [image_parallelepiped]
        rfl
      have hnegset : (-LinearMap.id : V →ₗ[ℝ] V) '' parallelepiped y = -parallelepiped y := by
        ext z
        simp [Set.mem_neg]
      rw [← himg, hnegset, measure_neg]

end ExteriorPowerParallelepiped

/-! ### 4. Coordinate Projections and the Product Formula for Parallelepipeds -/

section CoordinateProjections

private lemma image_coordProj_subtype_parallelepiped {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin k → V)
    (J : Set.powersetCard (Fin n) k) :
    coordProj J '' (V.subtype '' parallelepiped x) =
      parallelepiped (fun i ↦ coordProj J (x i : EuclideanSpace ℝ (Fin n))) := by
  rw [image_parallelepiped, image_parallelepiped]
  rfl

/-- The inner product of the exterior wedge of `x : Fin k → V` with the `J`-th standard exterior
orthonormal basis vector equals the coordinate determinant of the projected tuple `coordProj J ∘ x`
with respect to `coordSubspaceBasis J`. -/
theorem inner_exteriorPower_coordSubspaceBasis {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (x : Fin k → V)
    (J : Set.powersetCard (Fin n) k) :
    ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ =
      (coordMatrixTuple (coordSubspaceBasis J).toBasis
        (fun i ↦ coordProj J (x i : EuclideanSpace ℝ (Fin n)))).det := by
  rw [orthonormalBasis_exteriorPower_apply, inner_exteriorPower_ιMulti]
  congr 1
  ext i t
  rw [Matrix.of_apply, ← coordSubspaceBasis_apply_val J t, inner_coordSubspaceBasis_eq,
    ← Submodule.coe_inner, coordMatrixTuple_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- Coordinate matrix of the projected tuple `coordProj J ∘ x` factored through `u` and the
coordinate matrix of `(coordProj J).comp V.subtype`. -/
theorem coordMatrixTuple_coordProj_eq_mul {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    (x : Fin k → V) (J : Set.powersetCard (Fin n) k) :
    coordMatrixTuple (coordSubspaceBasis J).toBasis
        (fun i ↦ coordProj J (x i : EuclideanSpace ℝ (Fin n))) =
      coordMatrixTuple u.toBasis x *
        coordMatrixLinear u.toBasis (coordSubspaceBasis J).toBasis
          ((coordProj J).comp V.subtype) :=
  coordMatrixTuple_map u.toBasis (coordSubspaceBasis J).toBasis
    ((coordProj J).comp V.subtype) x

/-- Product of two exterior-power coordinates along the `J`-th standard basis vector factored as the
product of the subspace coordinate determinants times the square of the projection determinant. -/
theorem inner_exteriorPower_coordSubspaceBasis_mul_eq {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    (x y : Fin k → V) (J : Set.powersetCard (Fin n) k) :
    ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
      ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ =
      (coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det *
        ((coordMatrixLinear u.toBasis (coordSubspaceBasis J).toBasis
          ((coordProj J).comp V.subtype)).det) ^ 2 := by
  rw [inner_exteriorPower_coordSubspaceBasis x J, inner_exteriorPower_coordSubspaceBasis y J,
    coordMatrixTuple_coordProj_eq_mul u x J, coordMatrixTuple_coordProj_eq_mul u y J,
    Matrix.det_mul, Matrix.det_mul]
  ring

/-- Nonnegativity of the `J`-th exterior coordinate product when the subspace coordinate
determinants of `x` and `y` have nonnegative product. -/
theorem inner_exteriorPower_coordSubspaceBasis_mul_nonneg_of_det_mul_nonneg {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    {x y : Fin k → V}
    (hdet : 0 ≤ (coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det)
    (J : Set.powersetCard (Fin n) k) :
    0 ≤ ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
        ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ := by
  rw [inner_exteriorPower_coordSubspaceBasis_mul_eq u x y J]
  exact mul_nonneg hdet (sq_nonneg _)

/-- Absolute value of the `J`-th exterior coordinate product equals the product of the real
volumes of the projected parallelepipeds in `coordSubspace J`. -/
theorem abs_inner_exteriorPower_coordSubspaceBasis_mul_eq_volume {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (x y : Fin k → V)
    (J : Set.powersetCard (Fin n) k) :
    |⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
        ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ| =
      (volume : Measure (coordSubspace J)).real
          (coordProj J '' (V.subtype '' parallelepiped x)) *
        (volume : Measure (coordSubspace J)).real
          (coordProj J '' (V.subtype '' parallelepiped y)) := by
  rw [inner_exteriorPower_coordSubspaceBasis x J, inner_exteriorPower_coordSubspaceBasis y J,
    abs_mul, image_coordProj_subtype_parallelepiped V x J,
    image_coordProj_subtype_parallelepiped V y J,
    volume_real_parallelepiped_eq_abs_det (coordSubspaceBasis J),
    volume_real_parallelepiped_eq_abs_det (coordSubspaceBasis J)]

/-- Under nonnegative determinant product, the `J`-th exterior coordinate product equals the
product of the real volumes of the projected parallelepipeds in `coordSubspace J`. -/
theorem inner_exteriorPower_coordSubspaceBasis_mul_eq_volume_of_det_mul_nonneg {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V)
    {x y : Fin k → V}
    (hdet : 0 ≤ (coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det)
    (J : Set.powersetCard (Fin n) k) :
    ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
        (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
      ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))),
          (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ =
      (volume : Measure (coordSubspace J)).real
          (coordProj J '' (V.subtype '' parallelepiped x)) *
        (volume : Measure (coordSubspace J)).real
          (coordProj J '' (V.subtype '' parallelepiped y)) := by
  rw [← abs_of_nonneg
      (inner_exteriorPower_coordSubspaceBasis_mul_nonneg_of_det_mul_nonneg u hdet J),
    abs_inner_exteriorPower_coordSubspaceBasis_mul_eq_volume]

/-- **The Product Formula for Volume on Parallelepipeds (real-valued)**: for any $k$-dimensional
vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and any `x, y : Fin k → V`, the product of the
volumes of `parallelepiped x` and `parallelepiped y` equals the sum over all $k$-element
coordinate subsets `J` of the products of the volumes of their coordinate projections into
`coordSubspace J`. -/
theorem volume_real_parallelepiped_mul_eq_sum {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x y : Fin k → V) :
    (volume : Measure V).real (parallelepiped x) * (volume : Measure V).real (parallelepiped y) =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real
            (coordProj J '' (V.subtype '' parallelepiped x)) *
          (volume : Measure (coordSubspace J)).real
            (coordProj J '' (V.subtype '' parallelepiped y)) := by
  let u : OrthonormalBasis (Fin k) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hk)
  have hexp := inner_eq_sum_orthonormalBasis ((EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k)
    (exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))))
    (exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))))
  rcases le_total 0 ((coordMatrixTuple u.toBasis x).det * (coordMatrixTuple u.toBasis y).det) with
      hnonneg | hnonpos
  · rw [← inner_exteriorPower_eq_volume_parallelepiped_of_det_mul_nonneg u hnonneg, hexp]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    exact inner_exteriorPower_coordSubspaceBasis_mul_eq_volume_of_det_mul_nonneg u hnonneg J
  · have hlhs : (volume : Measure V).real (parallelepiped x) *
        (volume : Measure V).real (parallelepiped y) =
        -⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
            exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
      rw [← abs_inner_exteriorPower_eq_volume_parallelepiped hk x y,
        inner_exteriorPower_parallelepiped u x y, abs_of_nonpos hnonpos]
    rw [hlhs, hexp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hterm :
        ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))),
            (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ *
          ⟪exteriorPower.ιMulti ℝ k (fun i ↦ (y i : EuclideanSpace ℝ (Fin n))),
            (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k J⟫_ℝ ≤ 0 := by
      rw [inner_exteriorPower_coordSubspaceBasis_mul_eq u x y J]
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos (sq_nonneg _)
    rw [← abs_inner_exteriorPower_coordSubspaceBasis_mul_eq_volume x y J, abs_of_nonpos hterm]

/-- **The Product Formula for Volume on Parallelepipeds (`ℝ≥0∞`-valued)**: extended-nonnegative
version of `volume_real_parallelepiped_mul_eq_sum`. -/
theorem volume_parallelepiped_mul_eq_sum {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x y : Fin k → V) :
    (volume : Measure V) (parallelepiped x) * (volume : Measure V) (parallelepiped y) =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J))
            (coordProj J '' (V.subtype '' parallelepiped x)) *
          (volume : Measure (coordSubspace J))
            (coordProj J '' (V.subtype '' parallelepiped y)) := by
  have hreal := congrArg ENNReal.ofReal (volume_real_parallelepiped_mul_eq_sum hk x y)
  have hlt_x : (volume : Measure V) (parallelepiped x) ≠ ⊤ := volume_parallelepiped_lt_top x
  have hlt_y : (volume : Measure V) (parallelepiped y) ≠ ⊤ := volume_parallelepiped_lt_top y
  have hlt_px : ∀ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)) (coordProj J '' (V.subtype '' parallelepiped x)) ≠ ⊤ :=
    fun J ↦ by
      rw [image_coordProj_subtype_parallelepiped]
      exact volume_parallelepiped_lt_top _
  have hlt_py : ∀ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)) (coordProj J '' (V.subtype '' parallelepiped y)) ≠ ⊤ :=
    fun J ↦ by
      rw [image_coordProj_subtype_parallelepiped]
      exact volume_parallelepiped_lt_top _
  rw [ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg,
    MeasureTheory.ofReal_measureReal hlt_x, MeasureTheory.ofReal_measureReal hlt_y,
    ENNReal.ofReal_sum_of_nonneg (fun J _ ↦
      mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)] at hreal
  refine hreal.trans (Finset.sum_congr rfl fun J _ ↦ ?_)
  rw [ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg,
    MeasureTheory.ofReal_measureReal (hlt_px J), MeasureTheory.ofReal_measureReal (hlt_py J)]

private lemma affineVol_coordProjAmbient_parallelepiped {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin k → V)
    (J : Set.powersetCard (Fin n) k) :
    affineVol (coordSubspace J).toAffineSubspace
        (coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      (volume : Measure (coordSubspace J))
        (coordProj J '' (V.subtype '' parallelepiped x)) := by
  have himg : coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) =
      parallelepiped (fun i ↦ (coordProj J (x i : EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n))) :=
    image_parallelepiped (coordProjAmbient J) _
  rw [himg, affineVol_parallelepiped_eq (fun i ↦ coordProj J (x i : EuclideanSpace ℝ (Fin n))),
    image_coordProj_subtype_parallelepiped]

/-- **The Product Formula for Volume on Parallelepipeds (intrinsic affine volume)**: for any
`k`-dimensional vector subspace `V` of `EuclideanSpace ℝ (Fin n)` and `x, y : Fin k → V`, the
product of the intrinsic affine volumes of the embedded parallelepipeds equals the sum over
`J : Set.powersetCard (Fin n) k` of the products of the intrinsic affine volumes of their ambient
coordinate projections `coordProjAmbient J`. -/
theorem affineVol_parallelepiped_mul_eq_sum {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x y : Fin k → V) :
    affineVol V.toAffineSubspace (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) *
        affineVol V.toAffineSubspace (parallelepiped (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))) =
      ∑ J : Set.powersetCard (Fin n) k,
        affineVol (coordSubspace J).toAffineSubspace
            (coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) *
          affineVol (coordSubspace J).toAffineSubspace
            (coordProjAmbient J '' parallelepiped (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))) := by
  rw [affineVol_parallelepiped_eq x, affineVol_parallelepiped_eq y,
    volume_parallelepiped_mul_eq_sum hk x y]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [affineVol_coordProjAmbient_parallelepiped V x J,
    affineVol_coordProjAmbient_parallelepiped V y J]

private lemma euclideanHausdorffMeasure_coordProjAmbient_parallelepiped {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin k → V)
    (J : Set.powersetCard (Fin n) k) :
    μHE[k] (coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) =
      (volume : Measure (coordSubspace J))
        (coordProj J '' (V.subtype '' parallelepiped x)) := by
  have himg : coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) =
      parallelepiped (fun i ↦ (coordProj J (x i : EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n))) :=
    image_parallelepiped (coordProjAmbient J) _
  rw [himg, euclideanHausdorffMeasure_parallelepiped_eq (coordSubspace_finrank J),
    image_coordProj_subtype_parallelepiped]

/-- **The Product Formula for Volume on Parallelepipeds (Euclidean Hausdorff measure)**: ambient
`μHE[k]` formulation of `affineVol_parallelepiped_mul_eq_sum`. -/
theorem euclideanHausdorffMeasure_parallelepiped_mul_eq_sum {n k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V = k)
    (x y : Fin k → V) :
    μHE[k] (parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) *
        μHE[k] (parallelepiped (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))) =
      ∑ J : Set.powersetCard (Fin n) k,
        μHE[k] (coordProjAmbient J '' parallelepiped (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))) *
          μHE[k]
            (coordProjAmbient J '' parallelepiped (fun i ↦ (y i : EuclideanSpace ℝ (Fin n)))) := by
  rw [euclideanHausdorffMeasure_parallelepiped_eq hk x,
    euclideanHausdorffMeasure_parallelepiped_eq hk y,
    volume_parallelepiped_mul_eq_sum hk x y]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [euclideanHausdorffMeasure_coordProjAmbient_parallelepiped V x J,
    euclideanHausdorffMeasure_coordProjAmbient_parallelepiped V y J]

end CoordinateProjections

end Papers.arxiv_2305_08068
