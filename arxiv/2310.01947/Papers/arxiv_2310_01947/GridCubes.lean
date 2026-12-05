module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic-Style Grid Subdivision and Hyperplane-Thickening Cube Counts

Formalization of the nested axis-aligned grid cube partition of $[0, 1]^d$ with base split $t$ and
per-coordinate factor $M$ ($N = M^d$, level-$n$ side length $t^{-1} M^{-n(d+1)}$), cube-center
sup-norm ball characterizations, Lebesgue measure additivity over finite unions of grid cubes,
boundary subcube counts, and hyperplane-thickening subcube intersection bounds.

## Main declarations

- `Papers.«arxiv-2310.01947».exists_pow_eq_pow_succ_iff`,
  `Papers.«arxiv-2310.01947».not_exists_sq_eq_two_cube`: arithmetic characterization showing that
  congruent cube subdivision into $N^{d+1}$ subcubes requires $N = M^d$, with the $d = 2, N = 2$
  counterexample.
- `Papers.«arxiv-2310.01947».gridCount`, `Papers.«arxiv-2310.01947».gridSide`,
  `Papers.«arxiv-2310.01947».gridCube`, `Papers.«arxiv-2310.01947».gridOpenCube`,
  `Papers.«arxiv-2310.01947».gridCenter`: level-$n$ grid parameters, closed/open cubes, and cube
  centers.
- `Papers.«arxiv-2310.01947».gridCube_eq_closedBall`,
  `Papers.«arxiv-2310.01947».gridOpenCube_eq_ball`: identification of grid cubes and open grid
  cubes with sup-norm closed and open balls around `Papers.«arxiv-2310.01947».gridCenter`.
- `Papers.«arxiv-2310.01947».volume_inter_biUnion_gridCube`,
  `Papers.«arxiv-2310.01947».volume_biUnion_gridCube`: exact Lebesgue measure additivity over
  finite unions of grid cubes via disjoint open interiors.
- `Papers.«arxiv-2310.01947».subcubes`, `Papers.«arxiv-2310.01947».gridCube_subset_gridCube_iff`,
  `Papers.«arxiv-2310.01947».card_subcubes`,
  `Papers.«arxiv-2310.01947».biUnion_subcubes_eq_gridCube`, `Papers.«arxiv-2310.01947».parentIdx`:
  exact nesting characterization, subcube count, partition identity, and parent map across
  refinement levels $j \le n$.
- `Papers.«arxiv-2310.01947».boundarySubcubes`,
  `Papers.«arxiv-2310.01947».card_boundarySubcubes_le`,
  `Papers.«arxiv-2310.01947».mem_boundarySubcubes_of_subset_inter_ne`: boundary subcube
  classification and upper bound across refinement levels.
- `Papers.«arxiv-2310.01947».exists_linear_eq_of_affineSubspace_ne_top`,
  `Papers.«arxiv-2310.01947».card_subcubes_inter_thickenedLinear_le`,
  `Papers.«arxiv-2310.01947».card_subcubes_inter_thickenedAffine_le`: linear defining equation for
  proper affine subspaces and $(3d + 1) M^{(m - j)(d + 1)(d - 1)}$ bound on subcubes intersecting
  a $\delta$-thickened hyperplane with $\delta \le \mathrm{gridSide}\,d\,t\,M\,m$.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Section `\label{cC(N)}`
(Steps 1 and 3) and Subsection `\label{cC(N)_measure}`:
- Grid cubes $C_n$, subcubes $C_n(I)$, and side lengths $t^{-1} N^{-n(d+1)/d}$:
  `Papers.«arxiv-2310.01947».exists_pow_eq_pow_succ_iff`,
  `Papers.«arxiv-2310.01947».not_exists_sq_eq_two_cube`,
  `Papers.«arxiv-2310.01947».gridCount`, `Papers.«arxiv-2310.01947».gridSide`,
  `Papers.«arxiv-2310.01947».gridCube`, `Papers.«arxiv-2310.01947».gridOpenCube`,
  `Papers.«arxiv-2310.01947».gridCenter`, `Papers.«arxiv-2310.01947».subcubes`,
  `Papers.«arxiv-2310.01947».parentIdx`.
- Cube-center / sup-norm ball identification and Lebesgue measure additivity:
  `Papers.«arxiv-2310.01947».gridCube_eq_closedBall`,
  `Papers.«arxiv-2310.01947».gridOpenCube_eq_ball`,
  `Papers.«arxiv-2310.01947».volume_inter_biUnion_gridCube`,
  `Papers.«arxiv-2310.01947».volume_biUnion_gridCube`.
- Boundary subcubes and hyperplane-thickening subcube intersection bounds (used in the proofs of
  `\label{measure_cC}` and `\label{measure_cC_cubes}`):
  `Papers.«arxiv-2310.01947».boundarySubcubes`,
  `Papers.«arxiv-2310.01947».card_boundarySubcubes_le`,
  `Papers.«arxiv-2310.01947».mem_boundarySubcubes_of_subset_inter_ne`,
  `Papers.«arxiv-2310.01947».exists_linear_eq_of_affineSubspace_ne_top`,
  `Papers.«arxiv-2310.01947».card_subcubes_inter_thickenedLinear_le`,
  `Papers.«arxiv-2310.01947».card_subcubes_inter_thickenedAffine_le`.

## Formalization notes

In `compiler.tex` (`arXiv:2310.01947v1`), lines 496–510 fix an
arbitrary $N \in \mathbb{N}$ and subdivide cubes into $N^{d+1}$ congruent subcubes;
`Papers.«arxiv-2310.01947».exists_pow_eq_pow_succ_iff` and
`Papers.«arxiv-2310.01947».not_exists_sq_eq_two_cube` show this holds if and only if $N = M^d$.
Lines 654–658 and 705–710 state the upper bound on level-$m$ subcubes intersecting a thickened
hyperplane with leading factor `3`; for general non-axis-aligned hyperplanes under the sup-norm
metric with $\delta \le \mathrm{gridSide}\,d\,t\,M\,m$,
`Papers.«arxiv-2310.01947».card_subcubes_inter_thickenedAffine_le` establishes the bound with
leading factor `3 * d + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal Function Topology

/-! ### 1. Grid Subdivision of the Unit Cube -/

section GridSubdivision

/-- Number of grid intervals per coordinate at refinement level `n`, for base split `t` and
per-coordinate subdivision factor `M` (so `N = M ^ d` and each step splits into `N ^ (d + 1)`
subcubes). -/
def gridCount (d t M n : ℕ) : ℕ :=
  t * M ^ (n * (d + 1))

/-- Explicit formula for `gridCount`. -/
theorem gridCount_def (d t M n : ℕ) : gridCount d t M n = t * M ^ (n * (d + 1)) :=
  rfl

@[simp]
theorem gridCount_zero (d t M : ℕ) : gridCount d t M 0 = t := by
  simp [gridCount]

/-- Positivity of `gridCount` when `0 < t` and `0 < M`. -/
theorem gridCount_pos {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ) :
    0 < gridCount d t M n :=
  Nat.mul_pos ht (pow_pos hM _)

/-- Exact multiplicative refinement identity `gridCount d t M n = gridCount d t M j * K` for
`j ≤ n`, where `K = M ^ ((n - j) * (d + 1))`. -/
theorem gridCount_eq_mul_of_le (d t M : ℕ) {j n : ℕ} (hjn : j ≤ n) :
    gridCount d t M n = gridCount d t M j * M ^ ((n - j) * (d + 1)) := by
  rw [gridCount, gridCount, mul_assoc, ← pow_add, ← add_mul, Nat.add_sub_of_le hjn]

/-- Side length `t⁻¹ * M ^ (-(n * (d + 1)))` of a level-`n` grid cube. -/
noncomputable def gridSide (d t M n : ℕ) : ℝ :=
  (gridCount d t M n : ℝ)⁻¹

/-- Explicit formula for `gridSide`. -/
theorem gridSide_def (d t M n : ℕ) : gridSide d t M n = (gridCount d t M n : ℝ)⁻¹ :=
  rfl

@[simp]
theorem gridSide_zero (d t M : ℕ) : gridSide d t M 0 = (t : ℝ)⁻¹ := by
  simp [gridSide]

/-- Nonnegativity of `gridSide`. -/
theorem gridSide_nonneg (d t M n : ℕ) : 0 ≤ gridSide d t M n :=
  inv_nonneg.2 (Nat.cast_nonneg _)

/-- Positivity of `gridSide` when `0 < t` and `0 < M`. -/
theorem gridSide_pos {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ) :
    0 < gridSide d t M n :=
  inv_pos.2 (Nat.cast_pos.2 (gridCount_pos ht hM n))

/-- Integer-power representation of `gridSide` in terms of `t` and `M`. -/
theorem gridSide_eq_zpow (d t M n : ℕ) :
    gridSide d t M n = (t : ℝ)⁻¹ * (M : ℝ) ^ (-((n * (d + 1) : ℕ) : ℤ)) := by
  rw [gridSide, gridCount, Nat.cast_mul, Nat.cast_pow, mul_inv, zpow_neg, zpow_natCast]

/-- Real-power representation of `gridSide` in terms of `N = M ^ d` when `0 < d` and `0 < M`. -/
theorem gridSide_eq_rpow {d t M : ℕ} (hd : 0 < d) (hM : 0 < M) (n : ℕ) :
    gridSide d t M n =
      (t : ℝ)⁻¹ * ((M ^ d : ℕ) : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1) / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [gridSide_eq_zpow, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) d,
    ← Real.rpow_mul hMR.le, ← Real.rpow_intCast (M : ℝ)]
  congr 2
  rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hdR.ne']

/-- Scaling identity relating `gridSide` across levels `j ≤ n`. -/
theorem gridSide_eq_mul_of_le {d t M : ℕ} (hM : 0 < M) {j n : ℕ} (hjn : j ≤ n) :
    gridSide d t M j = (M ^ ((n - j) * (d + 1)) : ℝ) * gridSide d t M n := by
  have hK : (M ^ ((n - j) * (d + 1)) : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM.ne')
  rw [gridSide, gridSide, gridCount_eq_mul_of_le d t M hjn, Nat.cast_mul, Nat.cast_pow, mul_inv,
    mul_left_comm, mul_inv_cancel₀ hK, mul_one]

/-- Closed level-`n` grid cube indexed by `idx : Fin d → Fin (gridCount d t M n)`. -/
noncomputable def gridCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : Set (Fin d → ℝ) :=
  Set.Icc (fun i ↦ ((idx i : ℕ) : ℝ) * gridSide d t M n)
    (fun i ↦ (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n)

/-- Explicit formula for `gridCube`. -/
theorem gridCube_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    gridCube t M n idx =
      Set.Icc (fun i ↦ ((idx i : ℕ) : ℝ) * gridSide d t M n)
        (fun i ↦ (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n) :=
  rfl

@[simp, grind =]
theorem mem_gridCube_iff {d : ℕ} {t M n : ℕ} {idx : Fin d → Fin (gridCount d t M n)}
    {x : Fin d → ℝ} :
    x ∈ gridCube t M n idx ↔
      ∀ i, ((idx i : ℕ) : ℝ) * gridSide d t M n ≤ x i ∧
        x i ≤ (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n :=
  by simp only [gridCube, Set.mem_Icc, Pi.le_def, forall_and]

/-- Center of the level-`n` grid cube `gridCube t M n idx`. -/
noncomputable def gridCenter {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : Fin d → ℝ :=
  fun i ↦ (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n

/-- Explicit formula for `gridCenter`. -/
theorem gridCenter_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    gridCenter t M n idx = fun i ↦ (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n :=
  rfl

@[simp, grind =]
theorem gridCenter_apply {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n))
    (i : Fin d) :
    gridCenter t M n idx i = (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n :=
  rfl

/-- Every `gridCube` equals the closed sup-norm ball centered at `gridCenter t M n idx` of
radius `gridSide d t M n / 2`. -/
theorem gridCube_eq_closedBall {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    gridCube t M n idx = Metric.closedBall (gridCenter t M n idx) (gridSide d t M n / 2) := by
  ext x
  rw [mem_gridCube_iff, Metric.mem_closedBall,
    dist_pi_le_iff (div_nonneg (gridSide_nonneg d t M n) (by norm_num))]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le, gridCenter_apply]
  have hlo : (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n - gridSide d t M n / 2 =
      ((idx i : ℕ) : ℝ) * gridSide d t M n := by ring
  have hhi : (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n + gridSide d t M n / 2 =
      (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n := by push_cast; ring
  constructor <;> intro hi <;> constructor <;> linarith

/-- Every `gridCube` is closed. -/
theorem isClosed_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    IsClosed (gridCube t M n idx) :=
  isClosed_Icc

/-- Every `gridCube` is compact. -/
theorem isCompact_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    IsCompact (gridCube t M n idx) :=
  isCompact_Icc

/-- Every `gridCube` is convex. -/
theorem convex_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    Convex ℝ (gridCube t M n idx) :=
  convex_Icc _ _

/-- Every `gridCube` is measurable. -/
theorem measurableSet_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    MeasurableSet (gridCube t M n idx) :=
  measurableSet_Icc

/-- Every `gridCube` is nonempty. -/
theorem nonempty_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    (gridCube t M n idx).Nonempty :=
  ⟨fun i ↦ ((idx i : ℕ) : ℝ) * gridSide d t M n, mem_gridCube_iff.2 fun _ ↦
    ⟨le_rfl, mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _))
      (gridSide_nonneg d t M n)⟩⟩

/-- Every `gridCube` lies inside `[0, 1]^d` when `0 < t` and `0 < M`. -/
theorem gridCube_subset_unitCube {d t M n : ℕ} (ht : 0 < t) (hM : 0 < M)
    (idx : Fin d → Fin (gridCount d t M n)) :
    gridCube t M n idx ⊆ Icc (0 : Fin d → ℝ) 1 := by
  intro x hx
  rw [mem_gridCube_iff] at hx
  have hs := gridSide_pos (d := d) ht hM n
  refine ⟨fun i ↦ le_trans (mul_nonneg (Nat.cast_nonneg _) hs.le) (hx i).1, fun i ↦ ?_⟩
  have hle : (((idx i : ℕ) + 1 : ℕ) : ℝ) ≤ (gridCount d t M n : ℝ) := Nat.cast_le.2 (idx i).isLt
  exact (hx i).2.trans ((mul_le_mul_of_nonneg_right hle hs.le).trans_eq
    (mul_inv_cancel₀ (Nat.cast_ne_zero.2 (gridCount_pos ht hM n).ne')))

/-- Any two points in the same `gridCube` have sup-norm distance at most `gridSide`. -/
theorem dist_le_gridSide_of_mem_gridCube {d t M n : ℕ}
    {idx : Fin d → Fin (gridCount d t M n)} {x y : Fin d → ℝ}
    (hx : x ∈ gridCube t M n idx) (hy : y ∈ gridCube t M n idx) :
    dist x y ≤ gridSide d t M n := by
  rw [dist_pi_le_iff (gridSide_nonneg d t M n)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hx' := mem_gridCube_iff.1 hx i
  have hy' := mem_gridCube_iff.1 hy i
  have hs : (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n -
      ((idx i : ℕ) : ℝ) * gridSide d t M n = gridSide d t M n := by push_cast; ring
  constructor <;> linarith

/-- A `gridCube` containing `x` lies inside `Metric.ball x r` whenever `gridSide < r`. -/
theorem gridCube_subset_ball_of_mem {d t M n : ℕ}
    {idx : Fin d → Fin (gridCount d t M n)} {x : Fin d → ℝ} {r : ℝ}
    (hx : x ∈ gridCube t M n idx) (hr : gridSide d t M n < r) :
    gridCube t M n idx ⊆ Metric.ball x r :=
  fun _ hy ↦ (dist_le_gridSide_of_mem_gridCube hy hx).trans_lt hr

/-- Exact Lebesgue measure of a `gridCube` as `(gridSide d t M n) ^ d`. -/
theorem volume_gridCube_eq_pow {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    volume (gridCube t M n idx) = ENNReal.ofReal ((gridSide d t M n) ^ d) := by
  rw [gridCube_def, Real.volume_Icc_pi]
  have hterm : ∀ i : Fin d,
      ENNReal.ofReal ((((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n -
        ((idx i : ℕ) : ℝ) * gridSide d t M n) = ENNReal.ofReal (gridSide d t M n) := fun i ↦ by
    congr 1; push_cast; ring
  simp only [hterm, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (gridSide_nonneg d t M n)]

/-- Exact Lebesgue measure of a `gridCube` in terms of `t` and `N = M ^ d`. -/
theorem volume_gridCube {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    volume (gridCube t M n idx) =
      ENNReal.ofReal
        ((t : ℝ) ^ (-(d : ℤ)) * ((M ^ d : ℕ) : ℝ) ^ (-((n * (d + 1) : ℕ) : ℤ))) := by
  rw [volume_gridCube_eq_pow, gridSide_eq_zpow, mul_pow]
  congr 1
  rw [← zpow_neg_one (t : ℝ), ← zpow_natCast ((t : ℝ) ^ (-1 : ℤ)), ← zpow_mul, neg_one_mul,
    ← zpow_natCast ((M : ℝ) ^ _), ← zpow_mul, Nat.cast_pow, ← zpow_natCast (M : ℝ), ← zpow_mul]
  congr 2; ring

/-- Positivity of `volume (gridCube t M n idx)` when `0 < t` and `0 < M`. -/
theorem volume_gridCube_pos {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    0 < volume (gridCube t M n idx) := by
  rw [volume_gridCube_eq_pow, ENNReal.ofReal_pos]
  exact pow_pos (gridSide_pos ht hM n) d

/-- Every `gridCube` has finite Lebesgue measure. -/
theorem volume_gridCube_ne_top {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    volume (gridCube t M n idx) ≠ ⊤ := by
  rw [volume_gridCube_eq_pow]
  exact ENNReal.ofReal_ne_top

/-- Exact covering of `[0, 1]^d` by level-`n` grid cubes when `0 < t` and `0 < M`. -/
theorem iUnion_gridCube_eq_unitCube {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ) :
    (⋃ idx : Fin d → Fin (gridCount d t M n), gridCube t M n idx) = Icc (0 : Fin d → ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun idx ↦ gridCube_subset_unitCube ht hM idx) ?_
  intro x hx
  set K : ℕ := gridCount d t M n
  have hKpos : 0 < K := gridCount_pos ht hM n
  have hKR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
  let idx : Fin d → Fin K := fun i ↦
    ⟨min ⌊(K : ℝ) * x i⌋₊ (K - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hKpos Nat.zero_lt_one)⟩
  refine mem_iUnion.2 ⟨idx, mem_gridCube_iff.2 fun i ↦ ?_⟩
  have hxi0 : 0 ≤ x i := hx.1 i
  have hxi1 : x i ≤ 1 := hx.2 i
  have hmul_le : (K : ℝ) * x i ≤ (K : ℝ) := mul_le_of_le_one_right hKR.le hxi1
  change ((min ⌊(K : ℝ) * x i⌋₊ (K - 1) : ℕ) : ℝ) * (K : ℝ)⁻¹ ≤ x i ∧
    x i ≤ (((min ⌊(K : ℝ) * x i⌋₊ (K - 1) + 1 : ℕ) : ℝ)) * (K : ℝ)⁻¹
  by_cases hle : ⌊(K : ℝ) * x i⌋₊ ≤ K - 1
  · rw [min_eq_left hle]
    have hfl1 : (⌊(K : ℝ) * x i⌋₊ : ℝ) ≤ (K : ℝ) * x i :=
      Nat.floor_le (mul_nonneg hKR.le hxi0)
    have hfl2 : (K : ℝ) * x i < ((⌊(K : ℝ) * x i⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((K : ℝ) * x i)
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_iff₀ hKR]
      linarith
    · calc x i = ((K : ℝ) * x i) * (K : ℝ)⁻¹ := by
            rw [mul_comm (K : ℝ), mul_assoc, mul_inv_cancel₀ hKR.ne', mul_one]
        _ ≤ ((⌊(K : ℝ) * x i⌋₊ + 1 : ℕ) : ℝ) * (K : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hfl2.le (inv_nonneg.2 hKR.le)
  · rw [not_le] at hle
    have hfl_eq : ⌊(K : ℝ) * x i⌋₊ = K :=
      le_antisymm (Nat.floor_le_of_le hmul_le) (by omega)
    have hK_le_mul : (K : ℝ) ≤ (K : ℝ) * x i := by
      calc (K : ℝ) = (⌊(K : ℝ) * x i⌋₊ : ℝ) := by rw [hfl_eq]
        _ ≤ (K : ℝ) * x i := Nat.floor_le (mul_nonneg hKR.le hxi0)
    have hx_eq : x i = 1 :=
      le_antisymm hxi1 (le_of_mul_le_mul_left (by linarith : (K : ℝ) * 1 ≤ (K : ℝ) * x i) hKR)
    rw [min_eq_right (Nat.le_of_lt hle), hx_eq]
    refine ⟨?_, by rw [Nat.sub_add_cancel hKpos, mul_inv_cancel₀ hKR.ne']⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le K 1))
      (inv_nonneg.2 hKR.le)).trans_eq (mul_inv_cancel₀ hKR.ne')

/-- Open interior of a level-`n` grid cube. -/
noncomputable def gridOpenCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦
    Set.Ioo (((idx i : ℕ) : ℝ) * gridSide d t M n)
      ((((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n)

/-- Explicit formula for `gridOpenCube`. -/
theorem gridOpenCube_def {d : ℕ} (t M n : ℕ) (idx : Fin d → Fin (gridCount d t M n)) :
    gridOpenCube t M n idx =
      Set.pi Set.univ fun i ↦
        Set.Ioo (((idx i : ℕ) : ℝ) * gridSide d t M n)
          ((((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n) :=
  rfl

/-- Under `0 < t` and `0 < M`, every `gridOpenCube` equals the open sup-norm ball centered at
`gridCenter t M n idx` of radius `gridSide d t M n / 2`. -/
theorem gridOpenCube_eq_ball {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    gridOpenCube t M n idx = Metric.ball (gridCenter t M n idx) (gridSide d t M n / 2) := by
  ext x
  have hhalf : 0 < gridSide d t M n / 2 := half_pos (gridSide_pos ht hM n)
  rw [gridOpenCube_def, Set.mem_univ_pi, Metric.mem_ball, dist_pi_lt_iff hhalf]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_Ioo, Real.dist_eq, abs_lt, gridCenter_apply]
  have hlo : (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n - gridSide d t M n / 2 =
      ((idx i : ℕ) : ℝ) * gridSide d t M n := by ring
  have hhi : (((idx i : ℕ) : ℝ) + 1 / 2) * gridSide d t M n + gridSide d t M n / 2 =
      (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n := by push_cast; ring
  constructor <;> intro hi <;> constructor <;> linarith

/-- Every `gridOpenCube` is measurable. -/
theorem measurableSet_gridOpenCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    MeasurableSet (gridOpenCube t M n idx) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Every `gridOpenCube` is contained in its corresponding closed `gridCube`. -/
theorem gridOpenCube_subset_gridCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    gridOpenCube t M n idx ⊆ gridCube t M n idx := by
  intro x hx
  rw [mem_gridCube_iff]
  exact fun i ↦ ⟨(hx i (mem_univ i)).1.le, (hx i (mem_univ i)).2.le⟩

/-- Distinct open grid cubes at the same level are pairwise disjoint. -/
theorem pairwiseDisjoint_gridOpenCube (d t M n : ℕ) :
    Pairwise (Disjoint on gridOpenCube (d := d) t M n) := by
  intro idx₁ idx₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i, idx₁ i ≠ idx₂ i := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 := hx₁ i (mem_univ i)
  have h2 := hx₂ i (mem_univ i)
  have hs := gridSide_nonneg d t M n
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlt) hs
    push_cast at h1 h2 hle; linarith [h1.2, h2.1]
  · have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlt) hs
    push_cast at h1 h2 hle; linarith [h2.2, h1.1]

/-- Open grid cubes agree `volume`-almost everywhere with closed grid cubes. -/
theorem gridOpenCube_ae_eq_gridCube {d : ℕ} (t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    gridOpenCube t M n idx =ᵐ[volume] gridCube t M n idx := by
  rw [gridOpenCube_def, gridCube_def]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

private lemma measure_inter_biUnion_finset_of_pairwiseDisjoint {α ι : Type*}
    [MeasurableSpace α] (μ : Measure α) (A : Set α) (F : Finset ι)
    (B : ι → Set α) (hmeas : ∀ i ∈ F, MeasurableSet (B i))
    (hdisj : (F : Set ι).PairwiseDisjoint B) :
    μ (A ∩ ⋃ i ∈ F, B i) = ∑ i ∈ F, μ (A ∩ B i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hdisj_a : Disjoint (B a) (⋃ i ∈ F, B i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
      hdisj (mem_insert_self a F) (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hset : A ∩ ⋃ i ∈ insert a F, B i = (A ∩ B a) ∪ (A ∩ ⋃ i ∈ F, B i) := by
      rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left]
    have hinter_a : (A ∩ ⋃ i ∈ insert a F, B i) ∩ B a = A ∩ B a := by
      rw [hset, Set.union_inter_distrib_right, Set.inter_assoc, Set.inter_self,
        Set.inter_assoc, hdisj_a.symm.inter_eq, Set.inter_empty, Set.union_empty]
    have hsdiff_a : (A ∩ ⋃ i ∈ insert a F, B i) \ B a = A ∩ ⋃ i ∈ F, B i := by
      rw [hset, Set.union_sdiff_distrib, Set.sdiff_eq_empty.2 Set.inter_subset_right,
        Set.empty_union, Set.inter_sdiff_assoc, hdisj_a.symm.sdiff_eq_left]
    rw [← measure_inter_add_sdiff _ (hmeas a (mem_insert_self a F)), hinter_a, hsdiff_a,
      ih (fun i hi ↦ hmeas i (mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.2 (subset_insert a F))), Finset.sum_insert ha]

/-- Exact additivity of Lebesgue measure on any set `A` intersected with a finite union of
level-`n` grid cubes. -/
theorem volume_inter_biUnion_gridCube {d : ℕ} (t M n : ℕ) (A : Set (Fin d → ℝ))
    (F : Finset (Fin d → Fin (gridCount d t M n))) :
    volume (A ∩ ⋃ idx ∈ F, gridCube t M n idx) =
      ∑ idx ∈ F, volume (A ∩ gridCube t M n idx) := by
  have hbi : (⋃ idx ∈ F, gridOpenCube t M n idx) =ᵐ[volume]
      (⋃ idx ∈ F, gridCube t M n idx) :=
    MeasureTheory.ae_eq_set_biUnion F.countable_toSet fun idx _ ↦
      gridOpenCube_ae_eq_gridCube t M n idx
  rw [← measure_congr (MeasureTheory.ae_eq_set_inter (by rfl : A =ᵐ[volume] A) hbi),
    measure_inter_biUnion_finset_of_pairwiseDisjoint volume A F (gridOpenCube t M n)
      (fun idx _ ↦ measurableSet_gridOpenCube t M n idx)
      ((pairwiseDisjoint_gridOpenCube d t M n).set_pairwise _)]
  exact Finset.sum_congr rfl fun idx _ ↦
    measure_congr (MeasureTheory.ae_eq_set_inter (by rfl : A =ᵐ[volume] A)
      (gridOpenCube_ae_eq_gridCube t M n idx))

/-- Exact Lebesgue measure of a finite union of level-`n` grid cubes. -/
theorem volume_biUnion_gridCube {d : ℕ} (t M n : ℕ)
    (F : Finset (Fin d → Fin (gridCount d t M n))) :
    volume (⋃ idx ∈ F, gridCube t M n idx) =
      (F.card : ℝ≥0∞) * ENNReal.ofReal ((gridSide d t M n) ^ d) := by
  have h := volume_inter_biUnion_gridCube t M n univ F
  simp only [Set.univ_inter, volume_gridCube_eq_pow, Finset.sum_const, nsmul_eq_mul] at h
  exact h

/-- Upper bound on the Lebesgue measure of a finite union of level-`n` grid cubes. -/
theorem volume_biUnion_gridCube_le {d : ℕ} (t M n : ℕ)
    (F : Finset (Fin d → Fin (gridCount d t M n))) :
    volume (⋃ idx ∈ F, gridCube t M n idx) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal ((gridSide d t M n) ^ d) :=
  (volume_biUnion_gridCube t M n F).le

/-- Level-`n` grid cube indices contained in a level-`j` grid cube `idx`. -/
def subcubes {d : ℕ} (t M j n : ℕ) (idx : Fin d → Fin (gridCount d t M j)) :
    Finset (Fin d → Fin (gridCount d t M n)) :=
  Finset.univ.filter fun idx' ↦ ∀ i, (idx' i : ℕ) / M ^ ((n - j) * (d + 1)) = (idx i : ℕ)

@[simp, grind =]
theorem mem_subcubes_iff {d : ℕ} {t M j n : ℕ} {idx : Fin d → Fin (gridCount d t M j)}
    {idx' : Fin d → Fin (gridCount d t M n)} :
    idx' ∈ subcubes t M j n idx ↔
      ∀ i, (idx' i : ℕ) / M ^ ((n - j) * (d + 1)) = (idx i : ℕ) := by
  simp [subcubes]

private lemma interval_subset_nat_mul_iff {a b K : ℕ} (hK : 0 < K) :
    (b * K ≤ a ∧ a + 1 ≤ (b + 1) * K) ↔ a / K = b := by
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : a < (b + 1) * K := by omega
    exact le_antisymm (Nat.div_lt_iff_lt_mul hK |>.2 hlt |> Nat.le_of_lt_succ)
      ((Nat.le_div_iff_mul_le hK).2 h1)
  · rintro rfl
    have hmod : a % K < K := Nat.mod_lt a hK
    have hdiv := Nat.div_add_mod a K
    have hmul : a / K * K ≤ a := by rw [Nat.mul_comm]; omega
    have hmul2 : a + 1 ≤ (a / K + 1) * K := by
      rw [add_mul, one_mul, Nat.mul_comm (a / K) K]
      omega
    exact ⟨hmul, hmul2⟩

private lemma card_coordDivFilter {d t M : ℕ} (hM : 0 < M) {j n : ℕ} (hjn : j ≤ n)
    (q : Fin (gridCount d t M j)) :
    (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
      (a : ℕ) / M ^ ((n - j) * (d + 1)) = (q : ℕ)).card = M ^ ((n - j) * (d + 1)) := by
  let K : ℕ := M ^ ((n - j) * (d + 1))
  have hKpos : 0 < K := pow_pos hM _
  calc (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
        (a : ℕ) / M ^ ((n - j) * (d + 1)) = (q : ℕ)).card
      = (Finset.univ : Finset (Fin K)).card := by
        refine Finset.card_bij
          (fun a _ ↦ ⟨(a : ℕ) % K, Nat.mod_lt _ hKpos⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          have hmod : (a₁ : ℕ) % K = (a₂ : ℕ) % K := congrArg Fin.val heq
          exact Fin.ext (by
            rw [← Nat.div_add_mod (a₁ : ℕ) K, ← Nat.div_add_mod (a₂ : ℕ) K, ha₁, ha₂, hmod])
        · intro m _
          have hlt : (q : ℕ) * K + (m : ℕ) < gridCount d t M n := by
            rw [gridCount_eq_mul_of_le d t M hjn, show M ^ ((n - j) * (d + 1)) = K from rfl]
            have hq : (q : ℕ) + 1 ≤ gridCount d t M j := q.isLt
            have hm : (m : ℕ) < K := m.isLt
            nlinarith
          refine ⟨⟨(q : ℕ) * K + (m : ℕ), hlt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show M ^ ((n - j) * (d + 1)) = K from rfl, mul_comm (q : ℕ) K,
              Nat.mul_add_div hKpos, Nat.div_eq_of_lt m.isLt, add_zero]
          · ext
            simp [Nat.mod_eq_of_lt m.isLt]
    _ = K := Finset.card_fin K

/-- Exact nesting characterization: for `j ≤ n` and `0 < t, 0 < M`, a level-`n` grid cube lies
inside a level-`j` grid cube iff its coordinate indices project to the level-`j` indices under
division by `M ^ ((n - j) * (d + 1))`. -/
theorem gridCube_subset_gridCube_iff {d t M : ℕ} (ht : 0 < t) (hM : 0 < M)
    {j n : ℕ} (hjn : j ≤ n) {idx : Fin d → Fin (gridCount d t M j)}
    {idx' : Fin d → Fin (gridCount d t M n)} :
    gridCube t M n idx' ⊆ gridCube t M j idx ↔ idx' ∈ subcubes t M j n idx := by
  let K : ℕ := M ^ ((n - j) * (d + 1))
  have hKpos : 0 < K := pow_pos hM _
  have hsn : 0 < gridSide d t M n := gridSide_pos ht hM n
  have hsj : gridSide d t M j = (K : ℝ) * gridSide d t M n := by
    simpa [K] using gridSide_eq_mul_of_le (d := d) (t := t) hM hjn
  rw [mem_subcubes_iff]
  constructor
  · intro hsub i
    obtain ⟨x₀, hx₀⟩ := nonempty_gridCube t M n idx'
    let xLo : Fin d → ℝ := Function.update x₀ i (((idx' i : ℕ) : ℝ) * gridSide d t M n)
    let xHi : Fin d → ℝ := Function.update x₀ i ((((idx' i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n)
    have hxLo : xLo ∈ gridCube t M n idx' := mem_gridCube_iff.2 fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [xLo, Function.update_self]; exact ⟨le_rfl,
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _)) hsn.le⟩
      · simpa [xLo, hk] using mem_gridCube_iff.1 hx₀ k
    have hxHi : xHi ∈ gridCube t M n idx' := mem_gridCube_iff.2 fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [xHi, Function.update_self]; exact ⟨
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ _)) hsn.le, le_rfl⟩
      · simpa [xHi, hk] using mem_gridCube_iff.1 hx₀ k
    have hLo := mem_gridCube_iff.1 (hsub hxLo) i
    have hHi := mem_gridCube_iff.1 (hsub hxHi) i
    simp only [xLo, xHi, Function.update_self, hsj] at hLo hHi
    have h1 : ((idx i : ℕ) * K : ℕ) ≤ (idx' i : ℕ) := Nat.cast_le.1 (le_of_mul_le_mul_right
      (by simpa [Nat.cast_mul, mul_assoc] using hLo.1) hsn)
    have h2 : (idx' i : ℕ) + 1 ≤ ((idx i : ℕ) + 1) * K := Nat.cast_le.1 (le_of_mul_le_mul_right
      (by simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using hHi.2) hsn)
    exact (interval_subset_nat_mul_iff hKpos).1 ⟨h1, h2⟩
  · intro hdiv x hx
    rw [mem_gridCube_iff] at hx ⊢
    intro i
    obtain ⟨h1, h2⟩ := (interval_subset_nat_mul_iff hKpos).2 (hdiv i)
    have h1R := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) hsn.le
    have h2R := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h2) hsn.le
    rw [hsj]
    push_cast at hx h1R h2R ⊢
    simp_rw [← mul_assoc]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Exact cardinality of `subcubes t M j n idx` for `j ≤ n` when `0 < M`. -/
theorem card_subcubes {d t M : ℕ} (hM : 0 < M) {j n : ℕ} (hjn : j ≤ n)
    (idx : Fin d → Fin (gridCount d t M j)) :
    (subcubes t M j n idx).card = (M ^ d) ^ ((n - j) * (d + 1)) := by
  set K : ℕ := M ^ ((n - j) * (d + 1))
  let coordFilter : Fin d → Finset (Fin (gridCount d t M n)) :=
    fun i ↦ Finset.univ.filter fun a : Fin (gridCount d t M n) ↦ (a : ℕ) / K = (idx i : ℕ)
  have hsub_eq : subcubes t M j n idx = Fintype.piFinset coordFilter := by
    ext idx'
    simp only [mem_subcubes_iff, Fintype.mem_piFinset, coordFilter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  rw [hsub_eq, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (coordFilter i).card = K := fun i ↦ card_coordDivFilter hM hjn (idx i)
  simp only [hcard, Finset.prod_const, Finset.card_fin]
  rw [← pow_mul, ← pow_mul, mul_comm d ((n - j) * (d + 1))]

/-- The level-`n` subcubes inside a level-`j` grid cube partition it completely. -/
theorem biUnion_subcubes_eq_gridCube {d t M : ℕ} (ht : 0 < t) (hM : 0 < M)
    {j n : ℕ} (hjn : j ≤ n) (idx : Fin d → Fin (gridCount d t M j)) :
    (⋃ idx' ∈ subcubes t M j n idx, gridCube t M n idx') = gridCube t M j idx := by
  refine Subset.antisymm (iUnion₂_subset fun idx' hidx' ↦
    (gridCube_subset_gridCube_iff ht hM hjn).2 hidx') ?_
  intro x hx
  let K : ℕ := M ^ ((n - j) * (d + 1))
  have hKpos : 0 < K := pow_pos hM _
  have hsn : 0 < gridSide d t M n := gridSide_pos ht hM n
  have hsj : gridSide d t M j = (K : ℝ) * gridSide d t M n := by
    simpa [K] using gridSide_eq_mul_of_le (d := d) (t := t) hM hjn
  have hx' := mem_gridCube_iff.1 hx
  let coord : Fin d → ℕ := fun i ↦
    (idx i : ℕ) * K +
      min ⌊(x i - ((idx i : ℕ) : ℝ) * gridSide d t M j) / gridSide d t M n⌋₊ (K - 1)
  have hmin_lt : ∀ i, min ⌊(x i - ((idx i : ℕ) : ℝ) * gridSide d t M j) / gridSide d t M n⌋₊
      (K - 1) < K := fun _ ↦
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hKpos Nat.zero_lt_one)
  have hcoord_lt : ∀ i, coord i < gridCount d t M n := fun i ↦ by
    rw [gridCount_eq_mul_of_le d t M hjn, show M ^ ((n - j) * (d + 1)) = K from rfl]
    have hi : (idx i : ℕ) + 1 ≤ gridCount d t M j := (idx i).isLt
    have hm := hmin_lt i
    dsimp only [coord]; nlinarith
  let idx' : Fin d → Fin (gridCount d t M n) := fun i ↦ ⟨coord i, hcoord_lt i⟩
  refine mem_iUnion₂.2 ⟨idx', ?_, mem_gridCube_iff.2 fun i ↦ ?_⟩
  · rw [mem_subcubes_iff]
    intro i
    change coord i / K = (idx i : ℕ)
    rw [show coord i = (idx i : ℕ) * K + _ from rfl, mul_comm (idx i : ℕ) K,
      Nat.mul_add_div hKpos, Nat.div_eq_of_lt (hmin_lt i), add_zero]
  · change ((coord i : ℕ) : ℝ) * gridSide d t M n ≤ x i ∧
      x i ≤ (((coord i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M n
    set u : ℝ := (x i - ((idx i : ℕ) : ℝ) * gridSide d t M j) / gridSide d t M n
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 (hx' i).1) hsn.le
    have huK : u ≤ (K : ℝ) := by
      rw [div_le_iff₀ hsn]; have hup := (hx' i).2; rw [hsj] at hup ⊢; push_cast at hup ⊢; linarith
    have hx_eq : x i = (((idx i : ℕ) * K : ℕ) : ℝ) * gridSide d t M n + u * gridSide d t M n := by
      rw [div_mul_cancel₀ _ hsn.ne', hsj]; push_cast; ring
    by_cases hle : ⌊u⌋₊ ≤ K - 1
    · have hc : coord i = (idx i : ℕ) * K + ⌊u⌋₊ := by simp [coord, u, min_eq_left hle]
      have hfl1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
      have hfl2 : u < (⌊u⌋₊ : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
      rw [hc, hx_eq]; push_cast; exact ⟨by nlinarith [hsn.le], by nlinarith [hsn.le]⟩
    · rw [not_le] at hle
      have hfl_eq : ⌊u⌋₊ = K := le_antisymm (Nat.floor_le_of_le huK) (by omega)
      have hu_eq : u = (K : ℝ) := le_antisymm huK (hfl_eq ▸ Nat.floor_le hu0)
      have hc : coord i = (idx i : ℕ) * K + (K - 1) := by
        simp [coord, u, min_eq_right (Nat.le_of_lt hle)]
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hKpos), Nat.cast_one]
      have hsub : (K - 1 : ℕ) + 1 = K := Nat.sub_add_cancel hKpos
      rw [hc, hx_eq, hu_eq]; push_cast; rw [hKsub]
      exact ⟨by nlinarith [hsn.le], by nlinarith [hsn.le]⟩

/-- Volume scaling identity across refinement levels `j ≤ n`. -/
theorem volume_gridCube_eq_mul_of_le {d t M : ℕ} (ht : 0 < t) (hM : 0 < M)
    {j n : ℕ} (hjn : j ≤ n) (idx : Fin d → Fin (gridCount d t M j))
    (idx' : Fin d → Fin (gridCount d t M n)) :
    volume (gridCube t M j idx) =
      (((M ^ d) ^ ((n - j) * (d + 1)) : ℕ) : ℝ≥0∞) * volume (gridCube t M n idx') := by
  rw [← biUnion_subcubes_eq_gridCube ht hM hjn idx, volume_biUnion_gridCube,
    card_subcubes hM hjn idx, volume_gridCube_eq_pow]

/-- Unique parent grid-cube index at level `j ≤ n` for a level-`n` grid cube. -/
def parentIdx {d : ℕ} (t M j n : ℕ) (hM : 0 < M) (hjn : j ≤ n)
    (idx' : Fin d → Fin (gridCount d t M n)) :
    Fin d → Fin (gridCount d t M j) :=
  fun i ↦
    ⟨(idx' i : ℕ) / M ^ ((n - j) * (d + 1)), by
      have hKpos : 0 < M ^ ((n - j) * (d + 1)) := pow_pos hM _
      have hlt : (idx' i : ℕ) < M ^ ((n - j) * (d + 1)) * gridCount d t M j := by
        rw [mul_comm, ← gridCount_eq_mul_of_le d t M hjn]
        exact (idx' i).isLt
      exact Nat.div_lt_of_lt_mul hlt⟩

@[simp, grind =]
theorem parentIdx_apply {d : ℕ} {t M j n : ℕ} (hM : 0 < M) (hjn : j ≤ n)
    (idx' : Fin d → Fin (gridCount d t M n)) (i : Fin d) :
    (parentIdx t M j n hM hjn idx' i : ℕ) = (idx' i : ℕ) / M ^ ((n - j) * (d + 1)) :=
  rfl

/-- Every level-`n` grid cube belongs to `subcubes` of its `parentIdx` at level `j ≤ n`. -/
theorem mem_subcubes_parentIdx {d : ℕ} {t M j n : ℕ} (hM : 0 < M) (hjn : j ≤ n)
    (idx' : Fin d → Fin (gridCount d t M n)) :
    idx' ∈ subcubes t M j n (parentIdx t M j n hM hjn idx') :=
  mem_subcubes_iff.2 fun _ ↦ rfl

/-- Uniqueness of the parent grid cube: any `idx` containing `idx'` equals `parentIdx idx'`. -/
theorem eq_parentIdx_of_mem_subcubes {d : ℕ} {t M j n : ℕ} (hM : 0 < M) (hjn : j ≤ n)
    {idx : Fin d → Fin (gridCount d t M j)} {idx' : Fin d → Fin (gridCount d t M n)}
    (hmem : idx' ∈ subcubes t M j n idx) :
    parentIdx t M j n hM hjn idx' = idx :=
  funext fun i ↦ Fin.ext (mem_subcubes_iff.1 hmem i)

/-- Transitivity of `parentIdx` across three refinement levels `j ≤ k ≤ n`. -/
theorem parentIdx_trans {d : ℕ} {t M j k n : ℕ} (hM : 0 < M)
    (hjk : j ≤ k) (hkn : k ≤ n) (idx' : Fin d → Fin (gridCount d t M n)) :
    parentIdx t M j k hM hjk (parentIdx t M k n hM hkn idx') =
      parentIdx t M j n hM (hjk.trans hkn) idx' := by
  ext i
  simp only [parentIdx_apply, Nat.div_div_eq_div_mul, ← pow_add, ← add_mul]
  congr 3; omega

/-- Subcubes of `gridCube t M j idx` at level `n` that touch a boundary facet of
`gridCube t M j idx`. -/
def boundarySubcubes {d : ℕ} (t M j n : ℕ) (idx : Fin d → Fin (gridCount d t M j)) :
    Finset (Fin d → Fin (gridCount d t M n)) :=
  (subcubes t M j n idx).filter fun idx' ↦
    ∃ i : Fin d,
      (idx' i : ℕ) = (idx i : ℕ) * M ^ ((n - j) * (d + 1)) ∨
        (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * M ^ ((n - j) * (d + 1))

@[simp, grind =]
theorem mem_boundarySubcubes_iff {d : ℕ} {t M j n : ℕ} {idx : Fin d → Fin (gridCount d t M j)}
    {idx' : Fin d → Fin (gridCount d t M n)} :
    idx' ∈ boundarySubcubes t M j n idx ↔
      idx' ∈ subcubes t M j n idx ∧
        ∃ i : Fin d,
          (idx' i : ℕ) = (idx i : ℕ) * M ^ ((n - j) * (d + 1)) ∨
            (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * M ^ ((n - j) * (d + 1)) := by
  simp [boundarySubcubes]

private lemma card_piFinset_coord_le {d m : ℕ} (i₀ : Fin d) (B K : ℕ)
    (coordFilt : Fin d → Finset (Fin m)) (hB : (coordFilt i₀).card ≤ B)
    (hK : ∀ r ≠ i₀, (coordFilt r).card = K) :
    (Fintype.piFinset coordFilt).card ≤ B * K ^ (d - 1) := by
  calc (Fintype.piFinset coordFilt).card
      = ∏ r : Fin d, (coordFilt r).card := Fintype.card_piFinset coordFilt
    _ = (coordFilt i₀).card * ∏ r ∈ Finset.univ.erase i₀, (coordFilt r).card := by
          rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (coordFilt r).card)
            (Finset.mem_univ i₀)]
    _ = (coordFilt i₀).card * K ^ (d - 1) := by
          congr 1
          have hprod : ∏ r ∈ Finset.univ.erase i₀, (coordFilt r).card =
              ∏ _r ∈ Finset.univ.erase i₀, K :=
            Finset.prod_congr rfl fun r hr ↦ hK r (Finset.ne_of_mem_erase hr)
          rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_fin]
    _ ≤ B * K ^ (d - 1) := Nat.mul_le_mul_right _ hB

/-- Cardinality bound on boundary subcubes of a level-`j` grid cube at level `n ≥ j`. -/
theorem card_boundarySubcubes_le {d t M : ℕ} (hM : 0 < M) {j n : ℕ} (hjn : j ≤ n)
    (idx : Fin d → Fin (gridCount d t M j)) :
    (boundarySubcubes t M j n idx).card ≤ 2 * d * (M ^ ((n - j) * (d + 1))) ^ (d - 1) := by
  set K : ℕ := M ^ ((n - j) * (d + 1))
  have hcov : boundarySubcubes t M j n idx ⊆
      Finset.univ.biUnion fun i : Fin d ↦
        (subcubes t M j n idx).filter fun idx' ↦
          (idx' i : ℕ) = (idx i : ℕ) * K ∨
            (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * K := by
    intro idx' hmem
    obtain ⟨hsub, i, hi⟩ := mem_boundarySubcubes_iff.1 hmem
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hsub, hi⟩⟩
  have hslice : ∀ i : Fin d,
      ((subcubes t M j n idx).filter fun idx' ↦
        (idx' i : ℕ) = (idx i : ℕ) * K ∨
          (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * K).card ≤ 2 * K ^ (d - 1) := by
    intro i
    let coordFilt : Fin d → Finset (Fin (gridCount d t M n)) := fun r ↦
      if r = i then
        Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
          (a : ℕ) = (idx i : ℕ) * K ∨ (a : ℕ) + 1 = ((idx i : ℕ) + 1) * K
      else
        Finset.univ.filter fun a : Fin (gridCount d t M n) ↦ (a : ℕ) / K = (idx r : ℕ)
    have hsub_pi : ((subcubes t M j n idx).filter fun idx' ↦
        (idx' i : ℕ) = (idx i : ℕ) * K ∨
          (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * K) ⊆ Fintype.piFinset coordFilt := by
      intro idx' hmem
      simp only [Finset.mem_filter, mem_subcubes_iff] at hmem
      rw [Fintype.mem_piFinset]
      intro r
      by_cases hri : r = i
      · subst hri; simp [coordFilt, hmem.2]
      · simp only [coordFilt, hri, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmem.1 r
    have hcard_i : (coordFilt i).card ≤ 2 := by
      have hc1 : (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
          (a : ℕ) = (idx i : ℕ) * K).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.trans hb.symm)
      have hc2 : (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
          (a : ℕ) + 1 = ((idx i : ℕ) + 1) * K).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
      have hsub2 : coordFilt i ⊆
          (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
            (a : ℕ) = (idx i : ℕ) * K) ∪
          (Finset.univ.filter fun a : Fin (gridCount d t M n) ↦
            (a : ℕ) + 1 = ((idx i : ℕ) + 1) * K) := fun a ha ↦ by
        simpa [coordFilt] using ha
      exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
    have hcard_r : ∀ r ≠ i, (coordFilt r).card = K := fun r hri ↦ by
      simp only [coordFilt, hri, ↓reduceIte]; exact card_coordDivFilter hM hjn (idx r)
    exact (Finset.card_le_card hsub_pi).trans
      (card_piFinset_coord_le i 2 K coordFilt hcard_i hcard_r)
  calc (boundarySubcubes t M j n idx).card
      ≤ (Finset.univ.biUnion fun i : Fin d ↦
          (subcubes t M j n idx).filter fun idx' ↦
            (idx' i : ℕ) = (idx i : ℕ) * K ∨
              (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * K).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin d, ((subcubes t M j n idx).filter fun idx' ↦
          (idx' i : ℕ) = (idx i : ℕ) * K ∨
            (idx' i : ℕ) + 1 = ((idx i : ℕ) + 1) * K).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 * K ^ (d - 1) := Finset.sum_le_sum fun i _ ↦ hslice i
    _ = 2 * d * K ^ (d - 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

/-- If a subcube of `gridCube t M j idx` (inside a level-`k` cube `pidx` with `k ≤ j ≤ n`)
intersects a distinct level-`k` cube `idx₀ ≠ pidx`, it must lie in
`boundarySubcubes t M j n idx`. -/
theorem mem_boundarySubcubes_of_subset_inter_ne {d t M k j n : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hkj : k ≤ j) (hjn : j ≤ n) {pidx idx₀ : Fin d → Fin (gridCount d t M k)}
    {idx : Fin d → Fin (gridCount d t M j)} {idx' : Fin d → Fin (gridCount d t M n)}
    (hidx : idx ∈ subcubes t M k j pidx) (hidx' : idx' ∈ subcubes t M j n idx)
    (hne : idx₀ ≠ pidx) (hinter : (gridCube t M n idx' ∩ gridCube t M k idx₀).Nonempty) :
    idx' ∈ boundarySubcubes t M j n idx := by
  obtain ⟨x, hx', hx₀⟩ := hinter
  have hex : ∃ i, idx₀ i ≠ pidx i := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  set K₀ : ℕ := M ^ ((j - k) * (d + 1))
  set K₁ : ℕ := M ^ ((n - j) * (d + 1))
  have hK₀pos : 0 < K₀ := pow_pos hM _
  have hK₁pos : 0 < K₁ := pow_pos hM _
  have hK_mul : K₀ * K₁ = M ^ ((n - k) * (d + 1)) := by
    rw [← pow_add, ← add_mul]; congr 2; omega
  have hsn : 0 < gridSide d t M n := gridSide_pos ht hM n
  have hsk : gridSide d t M k = ((K₀ * K₁ : ℕ) : ℝ) * gridSide d t M n := by
    rw [hK_mul]; simpa using gridSide_eq_mul_of_le hM (hkj.trans hjn)
  obtain ⟨hp1, hp2⟩ := (interval_subset_nat_mul_iff hK₀pos).2 (mem_subcubes_iff.1 hidx i)
  obtain ⟨hq1, hq2⟩ := (interval_subset_nat_mul_iff hK₁pos).2 (mem_subcubes_iff.1 hidx' i)
  have hx'i := mem_gridCube_iff.1 hx' i
  have hx₀i := mem_gridCube_iff.1 hx₀ i
  rw [hsk] at hx₀i
  have hc1 : (idx' i : ℕ) ≤ ((idx₀ i : ℕ) + 1) * (K₀ * K₁) :=
    Nat.cast_le.1 (le_of_mul_le_mul_right
      (by simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using hx'i.1.trans hx₀i.2) hsn)
  have hc2 : (idx₀ i : ℕ) * (K₀ * K₁) ≤ (idx' i : ℕ) + 1 :=
    Nat.cast_le.1 (le_of_mul_le_mul_right
      (by simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using hx₀i.1.trans hx'i.2) hsn)
  have hK₁_eq : M ^ ((n - j) * (d + 1)) = K₁ := rfl
  rw [mem_boundarySubcubes_iff, hK₁_eq]
  refine ⟨hidx', i, ?_⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · left
    have hm1 : ((idx₀ i : ℕ) + 1) * (K₀ * K₁) ≤ (pidx i : ℕ) * (K₀ * K₁) :=
      Nat.mul_le_mul_right _ hlt
    have hm2 : (pidx i : ℕ) * (K₀ * K₁) ≤ (idx i : ℕ) * K₁ := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp1
    omega
  · right
    have hm1 : ((pidx i : ℕ) + 1) * (K₀ * K₁) ≤ (idx₀ i : ℕ) * (K₀ * K₁) :=
      Nat.mul_le_mul_right _ hlt
    have hm2 : ((idx i : ℕ) + 1) * K₁ ≤ ((pidx i : ℕ) + 1) * (K₀ * K₁) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp2
    omega

/-- Specialization of `mem_boundarySubcubes_of_subset_inter_ne` at `k = j`. -/
theorem mem_boundarySubcubes_of_inter_ne {d t M j n : ℕ} (ht : 0 < t) (hM : 0 < M)
    (hjn : j ≤ n) {idx idx₀ : Fin d → Fin (gridCount d t M j)}
    {idx' : Fin d → Fin (gridCount d t M n)}
    (hidx' : idx' ∈ subcubes t M j n idx) (hne : idx₀ ≠ idx)
    (hinter : (gridCube t M n idx' ∩ gridCube t M j idx₀).Nonempty) :
    idx' ∈ boundarySubcubes t M j n idx :=
  mem_boundarySubcubes_of_subset_inter_ne ht hM le_rfl hjn
    (mem_subcubes_iff.2 fun _ ↦ by simp) hidx' hne hinter

end GridSubdivision

/-! ### 2. Hyperplane-Thickening Subcube Intersection Bounds -/

section HyperplaneThickening

/-- Every proper affine subspace `H ≠ ⊤` of `Fin d → ℝ` (`1 ≤ d`) is contained in a hyperplane
`{x | ∑ i, v i * x i = c}` for some nonzero normal vector `v ≠ 0` and scalar `c : ℝ`. -/
theorem exists_linear_eq_of_affineSubspace_ne_top {d : ℕ} (hd : 1 ≤ d)
    {H : AffineSubspace ℝ (Fin d → ℝ)} (hH : H ≠ ⊤) :
    ∃ (v : Fin d → ℝ) (c : ℝ), v ≠ 0 ∧ ∀ x ∈ H, ∑ i : Fin d, v i * x i = c := by
  rcases (H : Set (Fin d → ℝ)).eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨Pi.single i₀ 1, 0, fun hv ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i₀ = 0 := by rw [hv]; rfl
      simp at h1
    · have hmem : x ∈ (H : Set (Fin d → ℝ)) := hx; rw [hEmpty] at hmem; exact hmem.elim
  · have hdir_lt : H.direction < ⊤ := lt_top_iff_ne_top.2 fun htop ↦
      hH ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, hx₀⟩).1 htop)
    obtain ⟨f, hf_ne, hle_ker⟩ := Submodule.exists_le_ker_of_lt_top H.direction hdir_lt
    let v : Fin d → ℝ := fun i ↦ f (Pi.single i 1)
    have hf_eq : ∀ x : Fin d → ℝ, f x = ∑ i : Fin d, v i * x i := fun x ↦ by
      have hx : x = ∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨v, f x₀, fun hv ↦ hf_ne (DFunLike.ext f 0 fun x ↦ by rw [hf_eq x, hv]; simp),
      fun x hx ↦ ?_⟩
    have hker : f (x - x₀) = 0 :=
      LinearMap.mem_ker.1 (hle_ker (AffineSubspace.vsub_mem_direction hx hx₀))
    rw [map_sub, sub_eq_zero] at hker
    rw [← hf_eq x, hker]

private lemma abs_coord_sub_target_le_of_thickened {d t M m : ℕ}
    (hs : 0 < gridSide d t M m) {v : Fin d → ℝ} {i₀ : Fin d}
    (hv_pos : 0 < |v i₀|) (hmax : ∀ i : Fin d, |v i| ≤ |v i₀|) {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ gridSide d t M m) (idx' : Fin d → Fin (gridCount d t M m))
    {x a : Fin d → ℝ} (hx : x ∈ gridCube t M m idx') (ha : ∑ i, v i * a i = c)
    (hxa : dist x a ≤ δ) :
    |((idx' i₀ : ℕ) : ℝ) -
        ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
          (v i₀ * gridSide d t M m) - 1 / 2)| ≤ 3 * (d : ℝ) / 2 := by
  let s : ℝ := gridSide d t M m
  have hxc : dist x (gridCenter t M m idx') ≤ s / 2 := by
    rwa [← Metric.mem_closedBall, ← gridCube_eq_closedBall]
  have hy_diff : ∀ i : Fin d, |gridCenter t M m idx' i - a i| ≤ (3 / 2 : ℝ) * s := fun i ↦ by
    have h1 : |gridCenter t M m idx' i - x i| ≤ s / 2 := by
      rw [← Real.dist_eq, dist_comm]
      exact (dist_le_pi_dist x (gridCenter t M m idx') i).trans hxc
    have h2 : |x i - a i| ≤ δ := by
      rw [← Real.dist_eq]; exact (dist_pi_le_iff hδ0).1 hxa i
    calc |gridCenter t M m idx' i - a i|
        = |(gridCenter t M m idx' i - x i) + (x i - a i)| := by ring_nf
      _ ≤ |gridCenter t M m idx' i - x i| + |x i - a i| := abs_add_le _ _
      _ ≤ s / 2 + s := add_le_add h1 (h2.trans hδ)
      _ = (3 / 2 : ℝ) * s := by ring
  have hsum_bound : |∑ i : Fin d, v i * gridCenter t M m idx' i - c| ≤
      (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
    have hdiff : ∑ i : Fin d, v i * gridCenter t M m idx' i - c =
        ∑ i : Fin d, v i * (gridCenter t M m idx' i - a i) := by
      rw [← ha, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : Fin d, v i * (gridCenter t M m idx' i - a i)|
        ≤ ∑ i : Fin d, |v i * (gridCenter t M m idx' i - a i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |v i| * |gridCenter t M m idx' i - a i| :=
            Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin d, |v i₀| * ((3 / 2 : ℝ) * s) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (hmax i) (hy_diff i) (abs_nonneg _) hv_pos.le
      _ = (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hmul_eq : (v i₀ * s) * (((idx' i₀ : ℕ) : ℝ) -
      ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
        (v i₀ * s) - 1 / 2)) =
      ∑ i : Fin d, v i * gridCenter t M m idx' i - c := by
    have hvs : v i₀ * s ≠ 0 := mul_ne_zero (abs_pos.1 hv_pos) hs.ne'
    have hsplit : ∑ i : Fin d, v i * gridCenter t M m idx' i =
        v i₀ * gridCenter t M m idx' i₀ +
          ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ v i * gridCenter t M m idx' i)
        (Finset.mem_univ i₀)).symm
    rw [hsplit, gridCenter_apply, mul_sub, mul_sub, mul_div_cancel₀ _ hvs]
    change v i₀ * s * ((idx' i₀ : ℕ) : ℝ) -
        ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) -
          v i₀ * s * (1 / 2)) =
      v i₀ * ((((idx' i₀ : ℕ) : ℝ) + 1 / 2) * s) +
        ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i - c
    ring
  have habs_vs : |v i₀ * s| = |v i₀| * s := by rw [abs_mul, abs_of_pos hs]
  have hprod_bound : |((idx' i₀ : ℕ) : ℝ) -
      ((c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m idx' i) /
        (v i₀ * s) - 1 / 2)| * (|v i₀| * s) ≤ (3 * (d : ℝ) / 2) * (|v i₀| * s) := by
    rw [mul_comm _ (|v i₀| * s), ← habs_vs, ← abs_mul, hmul_eq, habs_vs]
    exact hsum_bound
  exact le_of_mul_le_mul_right hprod_bound (mul_pos hv_pos hs)

/-- For `1 ≤ d`, `0 < t`, `0 < M`, `j ≤ m`, and any nonzero linear functional `v ≠ 0`, the number
of level-`m` subcubes of a level-`j` cube `gridCube t M j idx` that intersect the
`δ`-thickening of `{a | ∑ i, v i * a i = c}` (`0 ≤ δ ≤ gridSide d t M m`) is at most
`(3 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1)`. -/
theorem card_subcubes_inter_thickenedLinear_le {d t M : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (hM : 0 < M) {j m : ℕ} (hjm : j ≤ m) (idx : Fin d → Fin (gridCount d t M j))
    {v : Fin d → ℝ} (hv : v ≠ 0) (c : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact ((subcubes t M j m idx).filter fun idx' ↦
          ∃ x ∈ gridCube t M m idx',
            ∃ a : Fin d → ℝ, (∑ i, v i * a i = c) ∧ dist x a ≤ δ) :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤
      (3 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1) := by
  classical
  set K : ℕ := M ^ ((m - j) * (d + 1))
  have hs : 0 < gridSide d t M m := gridSide_pos ht hM m
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d)) (fun i ↦ |v i|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hv_i₀_pos : 0 < |v i₀| := by
    have hex : ∃ i₁ : Fin d, v i₁ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₁, hi₁⟩ := hex
    exact lt_of_lt_of_le (abs_pos.2 hi₁) (hi₀_max i₁ (Finset.mem_univ _))
  let F : Finset (Fin d → Fin (gridCount d t M m)) :=
    (subcubes t M j m idx).filter fun idx' ↦
      ∃ x ∈ gridCube t M m idx', ∃ a : Fin d → ℝ, (∑ i, v i * a i = c) ∧ dist x a ≤ δ
  let target : (Fin d → Fin (gridCount d t M m)) → ℝ := fun p ↦
    (c - ∑ i ∈ Finset.univ.erase i₀, v i * gridCenter t M m p i) /
      (v i₀ * gridSide d t M m) - 1 / 2
  let proj : (Fin d → Fin (gridCount d t M m)) → (Fin d → Fin (gridCount d t M m)) :=
    fun idx' ↦ Function.update idx' i₀ ⟨0, gridCount_pos ht hM m⟩
  let coordFilt : Fin d → Finset (Fin (gridCount d t M m)) := fun r ↦
    if r = i₀ then {⟨0, gridCount_pos ht hM m⟩}
    else Finset.univ.filter fun a : Fin (gridCount d t M m) ↦ (a : ℕ) / K = (idx r : ℕ)
  let P : Finset (Fin d → Fin (gridCount d t M m)) := Fintype.piFinset coordFilt
  have hmaps : (F : Set (Fin d → Fin (gridCount d t M m))).MapsTo proj P := by
    intro idx' hidx'
    dsimp only [F] at hidx'
    have hsub := (Finset.mem_filter.1 hidx').1
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    by_cases hr : r = i₀
    · subst hr; simp [proj, coordFilt]
    · simp only [proj, coordFilt, hr, ↓reduceIte, Function.update_of_ne hr,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_subcubes_iff.1 hsub r
  have hfiber : ∀ p ∈ P, (F.filter fun idx' ↦ proj idx' = p).card ≤ 3 * d + 1 := by
    intro p _
    let Fp := F.filter fun idx' ↦ proj idx' = p
    let S : Finset ℕ := Fp.image fun idx' ↦ (idx' i₀ : ℕ)
    have hinj : Set.InjOn (fun idx' : Fin d → Fin (gridCount d t M m) ↦ (idx' i₀ : ℕ))
        (Fp : Set (Fin d → Fin (gridCount d t M m))) := by
      intro a ha b hb hab
      funext r
      by_cases hr : r = i₀
      · subst hr; exact Fin.ext hab
      · rw [← Function.update_of_ne hr _ a, ← Function.update_of_ne hr _ b]
        exact congrFun ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) r
    have hS_bound : ∀ k ∈ S, |(k : ℝ) - target p| ≤ 3 * (d : ℝ) / 2 := by
      intro k hk
      obtain ⟨idx', hidx', rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨_, x, hx, a, ha, hxa⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hidx').1
      have hproj : proj idx' = p := (Finset.mem_filter.1 hidx').2
      have ht_eq : target idx' = target p := by
        dsimp only [target]
        congr 3
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hip : idx' i = p i := by simpa [proj, hne_i] using congrFun hproj i
        simp only [gridCenter_apply, hip]
      rw [← ht_eq]
      exact abs_coord_sub_target_le_of_thickened hs hv_i₀_pos
        (fun i ↦ hi₀_max i (Finset.mem_univ _)) hδ0 hδ idx' hx ha hxa
    have hS_card : S.card ≤ 3 * d + 1 := by
      rcases S.eq_empty_or_nonempty with hEmpty | hS_ne
      · simp [hEmpty]
      · let k₀ := S.min' hS_ne
        have hS_sub : S ⊆ Finset.Icc k₀ (k₀ + 3 * d) := fun k hk ↦ by
          have hreal : (k : ℝ) ≤ ((k₀ + 3 * d : ℕ) : ℝ) := by
            push_cast
            linarith [(abs_le.1 (hS_bound k hk)).2,
              (abs_le.1 (hS_bound k₀ (Finset.min'_mem S hS_ne))).1]
          exact Finset.mem_Icc.2 ⟨Finset.min'_le S k hk, Nat.cast_le.1 hreal⟩
        exact (Finset.card_le_card hS_sub).trans (by rw [Nat.card_Icc]; omega)
    exact (Finset.card_image_of_injOn hinj).symm.trans_le hS_card
  have hP_card : P.card ≤ 1 * K ^ (d - 1) :=
    card_piFinset_coord_le i₀ 1 K coordFilt (by simp [coordFilt]) fun r hr ↦ by
      simp only [coordFilt, hr, ↓reduceIte]; exact card_coordDivFilter hM hjm (idx r)
  calc F.card = ∑ p ∈ P, (F.filter fun idx' ↦ proj idx' = p).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _p ∈ P, (3 * d + 1) := Finset.sum_le_sum hfiber
    _ = (3 * d + 1) * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (3 * d + 1) * K ^ (d - 1) :=
        Nat.mul_le_mul_left _ (hP_card.trans_eq (one_mul _))

/-- For `1 ≤ d`, `0 < t`, `0 < M`, `j ≤ m`, and any proper affine subspace `H ≠ ⊤` of
`Fin d → ℝ`, the number of level-`m` subcubes of a level-`j` cube `gridCube t M j idx` that
intersect the `δ`-thickening of `H` (`0 ≤ δ ≤ gridSide d t M m`) is at most
`(3 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1)`. -/
theorem card_subcubes_inter_thickenedAffine_le {d t M : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (hM : 0 < M) {j m : ℕ} (hjm : j ≤ m) (idx : Fin d → Fin (gridCount d t M j))
    {H : AffineSubspace ℝ (Fin d → ℝ)} (hH : H ≠ ⊤) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ gridSide d t M m) :
    ((by
        classical
        exact ((subcubes t M j m idx).filter fun idx' ↦
          ∃ x ∈ gridCube t M m idx', ∃ a ∈ H, dist x a ≤ δ) :
          Finset (Fin d → Fin (gridCount d t M m)))).card ≤
      (3 * d + 1) * (M ^ ((m - j) * (d + 1))) ^ (d - 1) := by
  classical
  obtain ⟨v, c, hv, hH_eq⟩ := exists_linear_eq_of_affineSubspace_ne_top hd hH
  have hsub : ((subcubes t M j m idx).filter fun idx' ↦
        ∃ x ∈ gridCube t M m idx', ∃ a ∈ H, dist x a ≤ δ) ⊆
      (subcubes t M j m idx).filter fun idx' ↦
        ∃ x ∈ gridCube t M m idx', ∃ a : Fin d → ℝ, (∑ i, v i * a i = c) ∧ dist x a ≤ δ := by
    intro idx' hmem
    rw [Finset.mem_filter] at hmem ⊢
    rcases hmem with ⟨hsub_mem, x, hx, a, ha, hdist⟩
    exact ⟨hsub_mem, x, hx, a, hH_eq a ha, hdist⟩
  exact (Finset.card_le_card hsub).trans
    (card_subcubes_inter_thickenedLinear_le hd ht hM hjm idx hv c hδ0 hδ)

end HyperplaneThickening

/-! ### 5. Necessary and Sufficient Arithmetic Condition for Congruent Subdivisions -/

section CongruentSubdivisionCondition

/-- **Compiled-source discrepancy characterization (`N = M^d` necessity)**: partitioning a
$d$-dimensional cube into $K^d = N^{d+1}$ congruent axis-aligned subcubes is possible for $d \ge 1$
if and only if $N = M^d$ for some $M \in \mathbb{N}$. -/
theorem exists_pow_eq_pow_succ_iff {d N : ℕ} (hd : 1 ≤ d) :
    (∃ K : ℕ, K ^ d = N ^ (d + 1)) ↔ ∃ M : ℕ, N = M ^ d := by
  constructor
  · rintro ⟨K, hK⟩
    by_cases hN : N = 0
    · exact ⟨0, by rw [hN, zero_pow (by omega)]⟩
    · have hdvd_pow : N ^ d ∣ K ^ d := ⟨N, by rw [hK, pow_succ]⟩
      have hdvd : N ∣ K := (Nat.pow_dvd_pow_iff (by omega : d ≠ 0)).1 hdvd_pow
      obtain ⟨M, rfl⟩ := hdvd
      have hmul : N ^ d * M ^ d = N ^ d * N := by rw [← mul_pow, hK, pow_succ]
      exact ⟨M, (Nat.mul_left_cancel (pow_pos (Nat.pos_of_ne_zero hN) d) hmul).symm⟩
  · rintro ⟨M, rfl⟩
    refine ⟨M ^ (d + 1), ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Compiled-source discrepancy counterexample ($d = 2, N = 2$)**: $2^3 = 8$ is not a perfect
square, so congruent cube subdivision into $N^{d+1}$ subcubes fails for $d = 2, N = 2$. -/
theorem not_exists_sq_eq_two_cube : ¬ ∃ K : ℕ, K ^ 2 = 2 ^ 3 := by
  rintro ⟨K, hK⟩
  have hlt : K < 3 := by nlinarith
  interval_cases K <;> norm_num at hK

end CongruentSubdivisionCondition

end Papers.arxiv_2310_01947
