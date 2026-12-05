module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Dienstbier, F. Liers, J. Rolfes, "A
   Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
   Determined by Simple Functions", arXiv:2310.05612, https://arxiv.org/abs/2310.05612. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Grid Box-Jump Characterization, Hausdorff Approximators, and Quadratic Matrix Lipschitz Bounds

This module formalizes under standard Lean axioms four analytical and combinatorial components of
J. Dienstbier, F. Liers, and J. Rolfes, *A Positive Semidefinite Safe Approximation of Multivariate
Distributionally Robust Constraints Determined by Simple Functions* (`arXiv:2310.05612`):

1. **Multidimensional grid and binary box-jump system**: `gridStepFinset`, `cubeGridSet`,
   `cubeGridFinset`, `gridBoundaryFinset`, `SatisfiesBoxJumpMIP`, hypercube-indicator equivalence
   `bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP`, full-cube witness
   `satisfiesBoxJumpMIP_fullCube`, and `δ √m` grid density `exists_cubeGrid_same_box_indicator_le`.
2. **Continuous Urysohn / point-to-set distance hypercube upper approximators**: comparison of
   `Metric.hausdorffDist` and `Metric.infDist`, `hausdorffIntervalApprox`, and `hausdorffBoxApprox`.
3. **Quadratic matrix polynomial Lipschitz bounds and counterexample**: `paperQuadPoly`,
   `dualQuadPoly`, `norm_le_trace_of_mem_psdCone`, `erratum_prop1_lipschitz_counterexample`,
   `lipschitzOnWith_quadPoly_general`, `lipschitzOnWith_paperQuadPoly`, and
   `lipschitzOnWith_dualQuadPoly`.
4. **Bin-creating covariance matrix**: `binSigma`, `isSymm_binSigma`, `posDef_binSigma`,
   `rayleigh_binSigma_ge`, and `binSigmaMinEigenvector`.

## Main declarations

- `Papers.arxiv_2310_05612.gridStepFinset`, `Papers.arxiv_2310_05612.cubeGridSet`,
  `Papers.arxiv_2310_05612.cubeGridFinset`, `Papers.arxiv_2310_05612.gridBoundaryFinset`,
  `Papers.arxiv_2310_05612.SatisfiesBoxJumpMIP`,
  `Papers.arxiv_2310_05612.bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP`,
  `Papers.arxiv_2310_05612.exists_cubeGrid_same_box_indicator_le`.
- `Papers.arxiv_2310_05612.hausdorffIntervalApprox`,
  `Papers.arxiv_2310_05612.hausdorffBoxApprox`.
- `Papers.arxiv_2310_05612.paperQuadPoly`, `Papers.arxiv_2310_05612.dualQuadPoly`,
  `Papers.arxiv_2310_05612.prop1LipConst`, `Papers.arxiv_2310_05612.generalQuadLipConst`,
  `Papers.arxiv_2310_05612.erratum_prop1_lipschitz_counterexample`,
  `Papers.arxiv_2310_05612.lipschitzOnWith_paperQuadPoly`,
  `Papers.arxiv_2310_05612.lipschitzOnWith_dualQuadPoly`.
- `Papers.arxiv_2310_05612.binSigma`, `Papers.arxiv_2310_05612.posDef_binSigma`,
  `Papers.arxiv_2310_05612.rayleigh_binSigma_ge`,
  `Papers.arxiv_2310_05612.binSigmaMinEigenvector`.

## Source correspondence

- `dist-rob-indicator-functions.tex`, Theorem 3: `gridStepFinset`,
  `cubeGridSet`, `cubeGridFinset`, `gridBoundaryFinset`, `SatisfiesBoxJumpMIP`,
  `satisfiesBoxJumpMIP_iff_gridStepFinset`, `bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP`,
  `satisfiesBoxJumpMIP_fullCube`, `exists_cubeGrid_same_box_indicator_le`.
- `computational_results.tex`, Example 1 and Urysohn approximators:
  `binSigma`, `isSymm_binSigma`, `posDef_binSigma`, `rayleigh_binSigma_ge`,
  `hausdorffDist_singleton_eq_infDist`, `directedHausdorffDist_singleton_eq_infDist`,
  `hausdorffIntervalApprox`, `hausdorffBoxApprox`.
- `dist-rob-indicator-functions.tex` (`p_Y`, `f^c`) and `computational_results.tex`, Proposition 1:
  `paperQuadPoly`, `dualQuadPoly`, `prop1LipConst`, `erratum_prop1_lipschitz_counterexample`,
  `lipschitzOnWith_paperQuadPoly`, `lipschitzOnWith_dualQuadPoly`,
  `lipschitzOnWith_paperQuadPoly_of_subsingleton_or_const`,
  `lipschitzOnWith_dualQuadPoly_of_subsingleton_or_const`, `lipschitzOnWith_quadPoly_general`.

## Formalization Notes

- **Proposition 1 (`computational_results.tex`, lines 61–96)**: For `m ≥ 2`, `μ_min ≤ M / 2` bounds
  `t_j - μ_j ≤ M - μ_min` on `[0, M]^m`, whereas bounding `μ_j - t_j ≤ μ_max` by `M - μ_min` at
  `t_j = 0` requires `μ_min + μ_max ≤ M` (equivalent to `μ_min ≤ M / 2` when `m = 1` or `μ` is
  constant). See `erratum_prop1_lipschitz_counterexample`, `forall_abs_sub_le_sub_inf_iff`,
  `lipschitzOnWith_paperQuadPoly`, and `lipschitzOnWith_dualQuadPoly`.
- **Urysohn distance notation (`computational_results.tex`, lines 28–31)**: Symmetric Hausdorff
  distance `d_H({s}, Y)` on unbounded `Y = (-∞, a - δ] ∪ [b + δ, ∞)` equals `⊤`
  (`hausdorffEDist_singleton_outer_eq_top`) and on `[a, b]` (`a < b`) is strictly positive
  (`hausdorffDist_singleton_Icc_pos_of_lt`); point-to-set distance `Metric.infDist` in
  `hausdorffIntervalApprox` satisfies all stated properties.
-/

@[expose] public section

open scoped NNReal Matrix

namespace Papers.arxiv_2310_05612

/-! ### Section 1: Multidimensional grid discretization and binary box-jump system -/

/-- The finite step set $\{0, \delta, 2\delta, \dots, N\delta\} \subset \mathbb{R}$. -/
noncomputable def gridStepFinset (N : ℕ) (δ : ℝ) : Finset ℝ :=
  (Finset.range (N + 1)).image fun r : ℕ ↦ (r : ℝ) * δ

/-- Definitional formula for `gridStepFinset`. -/
lemma gridStepFinset_def (N : ℕ) (δ : ℝ) :
    gridStepFinset N δ = (Finset.range (N + 1)).image fun r : ℕ ↦ (r : ℝ) * δ := rfl

/-- Membership in `gridStepFinset N δ` means being `r * δ` for some `r ≤ N`. -/
@[simp, grind =] lemma mem_gridStepFinset_iff {N : ℕ} {δ x : ℝ} :
    x ∈ gridStepFinset N δ ↔ ∃ r ≤ N, (r : ℝ) * δ = x := by
  simp only [gridStepFinset, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- When `0 < δ`, summing over `gridStepFinset N δ` equals summing over `Finset.range (N + 1)`. -/
theorem sum_gridStepFinset {β : Type*} [AddCommMonoid β] (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (f : ℝ → β) :
    ∑ l ∈ gridStepFinset N δ, f l = ∑ r ∈ Finset.range (N + 1), f ((r : ℝ) * δ) := by
  rw [gridStepFinset, Finset.sum_image]
  exact fun _ _ _ _ h ↦ Nat.cast_inj.mp (mul_right_cancel₀ hδ.ne' h)

/-- When `0 < δ`, `gridStepFinset N δ` has cardinality `N + 1`. -/
theorem card_gridStepFinset (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (gridStepFinset N δ).card = N + 1 := by
  rw [gridStepFinset, Finset.card_image_of_injective, Finset.card_range]
  exact fun _ _ h ↦ Nat.cast_inj.mp (mul_right_cancel₀ hδ.ne' h)

/-- When `0 < δ`, `(gridStepFinset N δ : Set ℝ)` equals `δ ℤ ∩ [0, N * δ]`. -/
theorem coe_gridStepFinset_eq {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (gridStepFinset N δ : Set ℝ) =
      ((fun z : ℤ ↦ δ * (z : ℝ)) '' Set.univ) ∩ Set.Icc 0 ((N : ℝ) * δ) := by
  ext x
  simp only [Finset.mem_coe, mem_gridStepFinset_iff, Set.mem_inter_iff, Set.mem_image,
    Set.mem_univ, true_and, Set.mem_Icc]
  refine ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨⟨(r : ℤ), by rw [← hrx]; push_cast; ring⟩,
    hrx ▸ mul_nonneg (Nat.cast_nonneg r) hδ.le,
    hrx ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hδ.le⟩, ?_⟩
  rintro ⟨⟨z, rfl⟩, hx0, hxN⟩
  have hz0 : 0 ≤ z := by exact_mod_cast (nonneg_of_mul_nonneg_right hx0 hδ)
  have hzN : z ≤ (N : ℤ) := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith : (z : ℝ) * δ ≤ (N : ℝ) * δ) hδ)
  refine ⟨z.toNat, by omega, ?_⟩
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
  rw [hcast, mul_comm]

/-- The `j`-th standard Euclidean basis vector $e_j \in \mathbb{R}^m$. -/
noncomputable def eBasis (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single j 1

/-- Coordinate evaluation of `eBasis m j` at `j'`. -/
@[simp, grind =] lemma ofLp_eBasis (m : ℕ) (j j' : Fin m) :
    (eBasis m j).ofLp j' = if j' = j then 1 else 0 := by simp [eBasis]

/-- Grid point in `[0, N δ]^m` indexed by discrete coordinates `idx : Fin m → Fin (N + 1)`. -/
def gridPoint (m N : ℕ) (δ : ℝ) (idx : Fin m → Fin (N + 1)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ ((idx j : ℕ) : ℝ) * δ

/-- Coordinate `j` of `gridPoint m N δ idx` equals `(idx j) * δ`. -/
@[simp, grind =] lemma ofLp_gridPoint (m N : ℕ) (δ : ℝ) (idx : Fin m → Fin (N + 1)) (j : Fin m) :
    (gridPoint m N δ idx).ofLp j = ((idx j : ℕ) : ℝ) * δ := rfl

/-- The lattice subset $\delta \mathbb{Z}^m \cap [0, M]^m$ of `EuclideanSpace ℝ (Fin m)`. -/
def cubeGridSet (m : ℕ) (δ M : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {t | (∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M) ∧ ∀ j, ∃ z : ℤ, t.ofLp j = δ * (z : ℝ)}

/-- Membership characterization for `cubeGridSet`. -/
@[simp, grind =] lemma mem_cubeGridSet_iff {m : ℕ} {δ M : ℝ} {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ cubeGridSet m δ M ↔
      (∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M) ∧ ∀ j, ∃ z : ℤ, t.ofLp j = δ * (z : ℝ) := .rfl

/-- Finite lattice `Finset` discretizing `[0, N δ]^m` via `gridPoint m N δ`. -/
noncomputable def cubeGridFinset (m N : ℕ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin m)) := by
  classical exact Finset.univ.image (gridPoint m N δ)

/-- Membership in `cubeGridFinset m N δ` means being `gridPoint m N δ idx` for some `idx`. -/
lemma mem_cubeGridFinset_iff_exists_gridPoint {m N : ℕ} {δ : ℝ} {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ cubeGridFinset m N δ ↔ ∃ idx : Fin m → Fin (N + 1), gridPoint m N δ idx = t := by
  classical simp [cubeGridFinset]

/-- When `0 < δ`, `(cubeGridFinset m N δ : Set _) = cubeGridSet m δ ((N : ℝ) * δ)`. -/
theorem coe_cubeGridFinset_eq_cubeGridSet (m N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (cubeGridFinset m N δ : Set (EuclideanSpace ℝ (Fin m))) =
      cubeGridSet m δ ((N : ℝ) * δ) := by
  ext t
  rw [Finset.mem_coe, mem_cubeGridFinset_iff_exists_gridPoint, mem_cubeGridSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨idx, rfl⟩
    exact ⟨fun j ↦ ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (idx j).isLt)) hδ.le⟩,
      fun j ↦ ⟨(idx j : ℕ), by simp [mul_comm]⟩⟩
  · rintro ⟨hbnd, hlat⟩
    have hex : ∀ j : Fin m, ∃ r : Fin (N + 1), ((r : ℕ) : ℝ) * δ = t.ofLp j := fun j ↦ by
      have hmem : t.ofLp j ∈
          ((fun z : ℤ ↦ δ * (z : ℝ)) '' Set.univ) ∩ Set.Icc 0 ((N : ℝ) * δ) :=
        let ⟨z, hz⟩ := hlat j; ⟨⟨z, trivial, hz.symm⟩, hbnd j⟩
      rw [← coe_gridStepFinset_eq hδ, Finset.mem_coe, mem_gridStepFinset_iff] at hmem
      obtain ⟨r, hr, hr_eq⟩ := hmem
      exact ⟨⟨r, Nat.lt_succ_of_le hr⟩, hr_eq⟩
    choose idx hidx using hex
    exact ⟨idx, by ext j; exact hidx j⟩

/-- When `0 < δ`, `t ∈ cubeGridFinset m N δ` iff `t ∈ cubeGridSet m δ ((N : ℝ) * δ)`. -/
theorem mem_cubeGridFinset_iff_mem_cubeGridSet {m N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ cubeGridFinset m N δ ↔ t ∈ cubeGridSet m δ ((N : ℝ) * δ) := by
  rw [← Finset.mem_coe, coe_cubeGridFinset_eq_cubeGridSet m N hδ]

/-- When `0 < δ`, `cubeGridFinset m N δ` has `(N + 1) ^ m` points. -/
theorem card_cubeGridFinset (m N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (cubeGridFinset m N δ).card = (N + 1) ^ m := by
  classical
  rw [cubeGridFinset, Finset.card_image_of_injective]
  · simp
  · intro _ _ h
    exact funext fun j ↦ Fin.ext
      (Nat.cast_inj.mp (mul_right_cancel₀ hδ.ne' (congrFun (congrArg WithLp.ofLp h) j)))

/-- Boundary slice $\{\bar{t} \in T_N : \bar{t}_j = 0\}$ of `cubeGridFinset m N δ`. -/
noncomputable def gridBoundaryFinset (m N : ℕ) (δ : ℝ) (j : Fin m) :
    Finset (EuclideanSpace ℝ (Fin m)) := by
  classical exact (cubeGridFinset m N δ).filter fun t ↦ t.ofLp j = 0

/-- Membership characterization for `gridBoundaryFinset`. -/
@[simp, grind =] lemma mem_gridBoundaryFinset_iff {m N : ℕ} {δ : ℝ} {j : Fin m}
    {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ gridBoundaryFinset m N δ j ↔ t ∈ cubeGridFinset m N δ ∧ t.ofLp j = 0 := by
  classical simp [gridBoundaryFinset]

/-- Mixed-integer binary box-jump constraint system modeling hypercube indicators
$\mathbb{1}_{[x_i^-, x_i^+]}$ on `cubeGridFinset m N δ`. -/
structure SatisfiesBoxJumpMIP {m k : ℕ} (N : ℕ) (δ : ℝ)
    (xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m))
    (bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ)
    (deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  /-- Binary domain `{0, 1}` for `bTilde`. -/
  bTilde_mem : ∀ i t, bTilde i t ∈ ({0, 1} : Set ℝ)
  /-- Zero boundary convention outside `cubeGridFinset m N δ`. -/
  bTilde_eq_zero_of_notMem : ∀ i t, t ∉ cubeGridFinset m N δ → bTilde i t = 0
  /-- Binary domain `{0, 1}` for `deltaMinus`. -/
  deltaMinus_mem : ∀ i j t, deltaMinus i j t ∈ ({0, 1} : Set ℝ)
  /-- Binary domain `{0, 1}` for `deltaPlus`. -/
  deltaPlus_mem : ∀ i j t, deltaPlus i j t ∈ ({0, 1} : Set ℝ)
  /-- Directional finite-difference jump relation along `δ • eBasis m j`. -/
  jump_def : ∀ t ∈ cubeGridFinset m N δ, ∀ i j,
    bTilde i (t + δ • eBasis m j) - bTilde i t = deltaMinus i j t - deltaPlus i j t
  /-- Total jump budget at most `2` along each coordinate line from `gridBoundaryFinset`. -/
  sum_delta_bound : ∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
    (∑ r ∈ Finset.range (N + 1), (deltaMinus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) +
      deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j))) ≤ 2
  /-- Lower bound on `xMinus` from upward jumps `deltaMinus`. -/
  aMinus_lower_bound : ∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
    (∑ r ∈ Finset.range (N + 1),
      ((r : ℝ) * δ + δ) * deltaMinus i j (t₀ + ((r : ℝ) * δ) • eBasis m j)) ≤ (xMinus i).ofLp j
  /-- Upper bound on `xPlus` from downward jumps `deltaPlus`. -/
  aPlus_upper_bound : ∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
    (xPlus i).ofLp j ≤ (N : ℝ) * δ - ∑ r ∈ Finset.range (N + 1),
      ((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j)
  /-- Lower bound on box width `xPlus - xMinus` from `deltaPlus` and `deltaMinus`. -/
  adiff_lower_bound : ∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
    (N : ℝ) * δ * (∑ r ∈ Finset.range (N + 1), deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j)) -
      (∑ r ∈ Finset.range (N + 1),
        (((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) -
          ((r : ℝ) * δ + δ) * deltaMinus i j (t₀ + ((r : ℝ) * δ) • eBasis m j))) ≤
      (xPlus i).ofLp j - (xMinus i).ofLp j
  /-- Nonnegativity and active-grid-point count upper bound on box width `xPlus - xMinus`. -/
  address_empty_set : ∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
    0 ≤ (xPlus i).ofLp j - (xMinus i).ofLp j ∧ (xPlus i).ofLp j - (xMinus i).ofLp j ≤
      δ * ((∑ r ∈ Finset.range (N + 1), bTilde i (t₀ + ((r : ℝ) * δ) • eBasis m j)) - 1)

/-- Equivalence of `SatisfiesBoxJumpMIP` sums over `range (N + 1)` and `gridStepFinset N δ`. -/
theorem satisfiesBoxJumpMIP_iff_gridStepFinset {m k : ℕ} (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} :
    SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus ↔
      (∀ i t, bTilde i t ∈ ({0, 1} : Set ℝ)) ∧
      (∀ i t, t ∉ cubeGridFinset m N δ → bTilde i t = 0) ∧
      (∀ i j t, deltaMinus i j t ∈ ({0, 1} : Set ℝ)) ∧
      (∀ i j t, deltaPlus i j t ∈ ({0, 1} : Set ℝ)) ∧
      (∀ t ∈ cubeGridFinset m N δ, ∀ i j,
        bTilde i (t + δ • eBasis m j) - bTilde i t = deltaMinus i j t - deltaPlus i j t) ∧
      (∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j, (∑ l ∈ gridStepFinset N δ,
        (deltaMinus i j (t₀ + l • eBasis m j) + deltaPlus i j (t₀ + l • eBasis m j))) ≤ 2) ∧
      (∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
        (∑ l ∈ gridStepFinset N δ, (l + δ) * deltaMinus i j (t₀ + l • eBasis m j)) ≤
          (xMinus i).ofLp j) ∧
      (∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j, (xPlus i).ofLp j ≤ (N : ℝ) * δ -
        ∑ l ∈ gridStepFinset N δ, ((N : ℝ) * δ - l) * deltaPlus i j (t₀ + l • eBasis m j)) ∧
      (∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j,
        (N : ℝ) * δ * (∑ l ∈ gridStepFinset N δ, deltaPlus i j (t₀ + l • eBasis m j)) -
          (∑ l ∈ gridStepFinset N δ, (((N : ℝ) * δ - l) * deltaPlus i j (t₀ + l • eBasis m j) -
            (l + δ) * deltaMinus i j (t₀ + l • eBasis m j))) ≤
          (xPlus i).ofLp j - (xMinus i).ofLp j) ∧
      (∀ i j, ∀ t₀ ∈ gridBoundaryFinset m N δ j, 0 ≤ (xPlus i).ofLp j - (xMinus i).ofLp j ∧
        (xPlus i).ofLp j - (xMinus i).ofLp j ≤
          δ * ((∑ l ∈ gridStepFinset N δ, bTilde i (t₀ + l • eBasis m j)) - 1)) := by
  simp only [sum_gridStepFinset N hδ]
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

private lemma zero_mem_gridBoundaryFinset (m N : ℕ) (δ : ℝ) (j : Fin m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ gridBoundaryFinset m N δ j :=
  mem_gridBoundaryFinset_iff.mpr
    ⟨mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨fun _ ↦ 0, by ext; simp⟩, rfl⟩

private lemma line_point_mem_cubeGridFinset {m N : ℕ} {δ : ℝ} {j : Fin m}
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ gridBoundaryFinset m N δ j) {r : ℕ} (hr : r ≤ N) :
    t₀ + ((r : ℝ) * δ) • eBasis m j ∈ cubeGridFinset m N δ := by
  classical
  obtain ⟨ht₀_mem, ht₀_zero⟩ := mem_gridBoundaryFinset_iff.mp ht₀
  obtain ⟨idx₀, hidx₀⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp ht₀_mem
  refine mem_cubeGridFinset_iff_exists_gridPoint.mpr
    ⟨Function.update idx₀ j ⟨r, Nat.lt_succ_of_le hr⟩, ?_⟩
  ext j'
  simp only [ofLp_gridPoint, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ofLp_eBasis]
  by_cases hjj : j' = j
  · subst hjj; simp [ht₀_zero]
  · have hj' : ((idx₀ j' : ℕ) : ℝ) * δ = t₀.ofLp j' := by rw [← hidx₀, ofLp_gridPoint]
    simp [hjj, hj']

private lemma line_point_succ_notMem_cubeGridFinset {m N : ℕ} {δ : ℝ} (hδ : 0 < δ) {j : Fin m}
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ gridBoundaryFinset m N δ j) :
    t₀ + (((N + 1 : ℕ) : ℝ) * δ) • eBasis m j ∉ cubeGridFinset m N δ := by
  rw [mem_cubeGridFinset_iff_mem_cubeGridSet hδ, mem_cubeGridSet_iff]; rintro ⟨hbnd, -⟩
  have hj := (hbnd j).2
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofLp_eBasis, ↓reduceIte, mul_one, (mem_gridBoundaryFinset_iff.mp ht₀).2, zero_add,
    Nat.cast_add, Nat.cast_one] at hj; linarith

private lemma mem_zero_one_iff {x : ℝ} : x ∈ ({0, 1} : Set ℝ) ↔ x = 0 ∨ x = 1 := by simp
private lemma nonneg_of_mem_zero_one {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) : 0 ≤ x := by
  rcases mem_zero_one_iff.mp hx with rfl | rfl <;> norm_num
private lemma le_one_of_mem_zero_one {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) : x ≤ 1 := by
  rcases mem_zero_one_iff.mp hx with rfl | rfl <;> norm_num

private lemma line_profile_of_satisfiesBoxJumpMIP {m k N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus)
    (i : Fin k) (j : Fin m) {t₀ : EuclideanSpace ℝ (Fin m)}
    (ht₀ : t₀ ∈ gridBoundaryFinset m N δ j) :
    (xMinus i).ofLp j = 0 ∧ ∃ r₂ ≤ N, (xPlus i).ofLp j = (r₂ : ℝ) * δ ∧
      ∀ r ≤ N, bTilde i (t₀ + ((r : ℝ) * δ) • eBasis m j) = if r ≤ r₂ then 1 else 0 := by
  let p : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦ t₀ + ((r : ℝ) * δ) • eBasis m j
  have hp_succ : ∀ r : ℕ, p r + δ • eBasis m j = p (r + 1) := fun r ↦ by
    ext j'; simp only [p, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofLp_eBasis, Nat.cast_add, Nat.cast_one]; ring
  have hb_end : bTilde i (p (N + 1)) = 0 :=
    h.bTilde_eq_zero_of_notMem i (p (N + 1)) (line_point_succ_notMem_cubeGridFinset hδ ht₀)
  have hjump : ∀ r ≤ N, bTilde i (p (r + 1)) - bTilde i (p r) =
      deltaMinus i j (p r) - deltaPlus i j (p r) := fun r hr ↦ by
    rw [← hp_succ r]; exact h.jump_def (p r) (line_point_mem_cubeGridFinset ht₀ hr) i j
  have hadiff : ∑ r ∈ Finset.range (N + 1),
      ((r : ℝ) * δ * deltaPlus i j (p r) + ((r : ℝ) * δ + δ) * deltaMinus i j (p r)) ≤
      (xPlus i).ofLp j - (xMinus i).ofLp j := by
    have heq : (N : ℝ) * δ * (∑ r ∈ Finset.range (N + 1), deltaPlus i j (p r)) -
        ∑ r ∈ Finset.range (N + 1), (((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (p r) -
          ((r : ℝ) * δ + δ) * deltaMinus i j (p r)) =
        ∑ r ∈ Finset.range (N + 1),
          ((r : ℝ) * δ * deltaPlus i j (p r) + ((r : ℝ) * δ + δ) * deltaMinus i j (p r)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [h.adiff_lower_bound i j t₀ ht₀]
  have hdm_term_nn : ∀ r ∈ Finset.range (N + 1),
      0 ≤ ((r : ℝ) * δ + δ) * deltaMinus i j (p r) := fun r _ ↦
    mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg r) hδ.le) hδ.le)
      (nonneg_of_mem_zero_one (h.deltaMinus_mem i j (p r)))
  have hdp_ub_nn : ∀ r ∈ Finset.range (N + 1),
      0 ≤ ((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (p r) := fun r hr ↦
    mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hδ.le))
      (nonneg_of_mem_zero_one (h.deltaPlus_mem i j (p r)))
  have hdp_lb_nn : ∀ r ∈ Finset.range (N + 1), 0 ≤ (r : ℝ) * δ * deltaPlus i j (p r) := fun r _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hδ.le)
      (nonneg_of_mem_zero_one (h.deltaPlus_mem i j (p r)))
  have hno_both : ∀ r₁ ≤ N, ∀ r₂ ≤ N,
      deltaMinus i j (p r₁) = 1 → deltaPlus i j (p r₂) = 1 → False := by
    intro r₁ hr₁ r₂ hr₂ hdm₁ hdp₂
    have hle_m := Finset.single_le_sum hdm_term_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₁))
    have hle_p := Finset.single_le_sum hdp_ub_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₂))
    have hle₁ := Finset.single_le_sum hdp_lb_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₂))
    rw [hdm₁, mul_one] at hle_m; rw [hdp₂, mul_one] at hle_p hle₁
    linarith [h.aMinus_lower_bound i j t₀ ht₀, h.aPlus_upper_bound i j t₀ ht₀,
      Finset.sum_add_distrib (s := Finset.range (N + 1))
        (f := fun r ↦ (r : ℝ) * δ * deltaPlus i j (p r))
        (g := fun r ↦ ((r : ℝ) * δ + δ) * deltaMinus i j (p r)),
      mul_nonneg (Nat.cast_nonneg r₁) hδ.le]
  obtain ⟨hwidth_nn, hwidth_ub⟩ := h.address_empty_set i j t₀ ht₀
  have hsum_b_ge_one : 1 ≤ ∑ r ∈ Finset.range (N + 1), bTilde i (p r) := by
    linarith [nonneg_of_mul_nonneg_right (hwidth_nn.trans hwidth_ub) hδ]
  have hex_b1 : ∃ r₀ ≤ N, bTilde i (p r₀) = 1 := by
    by_contra! hall
    linarith [Finset.sum_eq_zero (s := Finset.range (N + 1)) (f := fun r ↦ bTilde i (p r))
      fun r hr ↦ (mem_zero_one_iff.mp (h.bTilde_mem i (p r))).resolve_right
        (hall r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))]
  obtain ⟨r₀, hr₀, hbr₀⟩ := hex_b1
  have hex_dp1 : ∃ r₂ ≤ N, deltaPlus i j (p r₂) = 1 := by
    by_contra! hall
    have hdp0 : ∀ r ≤ N, deltaPlus i j (p r) = 0 := fun r hr ↦
      (mem_zero_one_iff.mp (h.deltaPlus_mem i j (p r))).resolve_right (hall r hr)
    have hmono : ∀ d : ℕ, r₀ + d ≤ N + 1 → 1 ≤ bTilde i (p (r₀ + d)) := by
      intro d; induction d with
      | zero => intro _; simp [hbr₀]
      | succ d ih =>
        intro hd; have hrd : r₀ + d ≤ N := by omega
        have hj_eq := hjump (r₀ + d) hrd; rw [hdp0 (r₀ + d) hrd, sub_zero] at hj_eq
        have hstep : r₀ + (d + 1) = r₀ + d + 1 := by omega
        rw [hstep]
        linarith [ih (by omega), nonneg_of_mem_zero_one (h.deltaMinus_mem i j (p (r₀ + d)))]
    have h1_le_end := hmono (N + 1 - r₀) (by omega)
    have hidx : r₀ + (N + 1 - r₀) = N + 1 := by omega
    rw [hidx, hb_end] at h1_le_end; linarith
  obtain ⟨r₂, hr₂, hdpr₂⟩ := hex_dp1
  have hdm0 : ∀ r ≤ N, deltaMinus i j (p r) = 0 := fun r hr ↦
    (mem_zero_one_iff.mp (h.deltaMinus_mem i j (p r))).resolve_right
      fun h1 ↦ hno_both r hr r₂ hr₂ h1 hdpr₂
  have htele : ∀ k ≤ N + 1,
      bTilde i (p k) = bTilde i (p 0) - ∑ r ∈ Finset.range k, deltaPlus i j (p r) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hkN : k ≤ N := by omega
      have hj_eq := hjump k hkN; rw [hdm0 k hkN, zero_sub] at hj_eq
      rw [Finset.sum_range_succ]; linarith [ih (by omega)]
  have hsum_dp_eq_b0 : ∑ r ∈ Finset.range (N + 1), deltaPlus i j (p r) = bTilde i (p 0) := by
    have ht := htele (N + 1) le_rfl; rw [hb_end] at ht; linarith
  have hsum_dp_ge_one : 1 ≤ ∑ r ∈ Finset.range (N + 1), deltaPlus i j (p r) := by
    have hle := Finset.single_le_sum (f := fun r ↦ deltaPlus i j (p r))
      (fun r _ ↦ nonneg_of_mem_zero_one (h.deltaPlus_mem i j (p r)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₂))
    rwa [hdpr₂] at hle
  have hb0 : bTilde i (p 0) = 1 :=
    le_antisymm (le_one_of_mem_zero_one (h.bTilde_mem i (p 0))) (hsum_dp_eq_b0 ▸ hsum_dp_ge_one)
  have hsum_dp_one : ∑ r ∈ Finset.range (N + 1), deltaPlus i j (p r) = 1 := hsum_dp_eq_b0.trans hb0
  have hdp_eq_ite : ∀ r ≤ N, deltaPlus i j (p r) = if r = r₂ then 1 else 0 := fun r hr ↦ by
    by_cases hrr₂ : r = r₂
    · simp [hrr₂, hdpr₂]
    · simp only [hrr₂, ↓reduceIte]
      rcases mem_zero_one_iff.mp (h.deltaPlus_mem i j (p r)) with h0 | h1
      · exact h0
      · exfalso
        have hsub : ({r, r₂} : Finset ℕ) ⊆ Finset.range (N + 1) := fun s hs ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> exact Finset.mem_range.mpr (Nat.lt_succ_of_le ‹_›)
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun s _ _ ↦ nonneg_of_mem_zero_one (h.deltaPlus_mem i j (p s)))
        rw [Finset.sum_pair hrr₂, h1, hdpr₂] at hpair; linarith
  have hb_formula : ∀ r ≤ N, bTilde i (p r) = if r ≤ r₂ then 1 else 0 := fun r hr ↦ by
    rw [htele r (by omega), hb0, Finset.sum_congr rfl fun s hs ↦
      hdp_eq_ite s (by have := Finset.mem_range.mp hs; omega)]
    split_ifs with hle
    · rw [Finset.sum_eq_zero fun s hs ↦ by
        have hne : s ≠ r₂ := by have := Finset.mem_range.mp hs; omega
        simp [hne]]; norm_num
    · rw [Finset.sum_eq_single r₂ (fun _ _ hne ↦ by simp [hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]; simp
  have hxm_nn : 0 ≤ (xMinus i).ofLp j := by
    have hsum0 : ∑ r ∈ Finset.range (N + 1), ((r : ℝ) * δ + δ) * deltaMinus i j (p r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hdm0 r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), mul_zero]
    linarith [h.aMinus_lower_bound i j t₀ ht₀]
  have hxp_ub : (xPlus i).ofLp j ≤ (r₂ : ℝ) * δ := by
    have hsum_ub : ∑ r ∈ Finset.range (N + 1),
        ((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (p r) = (N : ℝ) * δ - (r₂ : ℝ) * δ := by
      rw [Finset.sum_eq_single r₂ (fun r hr hne ↦ by
          rw [hdp_eq_ite r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; simp [hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₂))))]
      simp [hdpr₂]
    linarith [h.aPlus_upper_bound i j t₀ ht₀]
  have hadiff_lb : (r₂ : ℝ) * δ ≤ (xPlus i).ofLp j - (xMinus i).ofLp j := by
    have hsum_lb : ∑ r ∈ Finset.range (N + 1),
        ((r : ℝ) * δ * deltaPlus i j (p r) + ((r : ℝ) * δ + δ) * deltaMinus i j (p r)) =
        (r₂ : ℝ) * δ := by
      rw [Finset.sum_eq_single r₂ (fun r hr hne ↦ by
          have hrN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [hdp_eq_ite r hrN, hdm0 r hrN]; simp [hne])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₂))))]
      simp [hdpr₂, hdm0 r₂ hr₂]
    linarith
  exact ⟨by linarith, r₂, hr₂, by linarith, hb_formula⟩

private lemma decompose_gridPoint_along {m N : ℕ} {δ : ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (ht : t ∈ cubeGridFinset m N δ) (j : Fin m) :
    ∃ t₀ ∈ gridBoundaryFinset m N δ j, ∃ r ≤ N,
      t.ofLp j = (r : ℝ) * δ ∧ t = t₀ + ((r : ℝ) * δ) • eBasis m j := by
  classical
  obtain ⟨idx, rfl⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp ht
  let idx₀ : Fin m → Fin (N + 1) := Function.update idx j 0
  refine ⟨gridPoint m N δ idx₀, mem_gridBoundaryFinset_iff.mpr
    ⟨mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨idx₀, rfl⟩, by simp [idx₀]⟩,
    (idx j : ℕ), Nat.lt_succ_iff.mp (idx j).isLt, rfl, ?_⟩
  ext j'
  simp only [ofLp_gridPoint, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ofLp_eBasis, idx₀]
  by_cases hjj : j' = j <;> [subst hjj; skip] <;> simp [*]

/-- Every feasible solution of `SatisfiesBoxJumpMIP` (`[NeZero m]`, `0 < δ`) represents the
hypercube indicator $\mathbb{1}_{[x_i^-, x_i^+]}$ at every grid point `t ∈ cubeGridFinset m N δ`. -/
theorem bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP {m k N : ℕ} [NeZero m] {δ : ℝ} (hδ : 0 < δ)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus)
    (i : Fin k) {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ cubeGridFinset m N δ) :
    bTilde i t = ({s : EuclideanSpace ℝ (Fin m) |
      ∀ j, (xMinus i).ofLp j ≤ s.ofLp j ∧ s.ofLp j ≤ (xPlus i).ofLp j}).indicator 1 t := by
  have hcoord : ∀ j : Fin m,
      (bTilde i t = 1 ↔ (xMinus i).ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ (xPlus i).ofLp j) := fun j ↦ by
    obtain ⟨t₀, ht₀, r, hr, htj, ht_eq⟩ := decompose_gridPoint_along ht j
    obtain ⟨hxm, r₂, _, hxp, hb_line⟩ := line_profile_of_satisfiesBoxJumpMIP hδ h i j ht₀
    have hb_val : bTilde i t = if r ≤ r₂ then 1 else 0 := by rw [ht_eq]; exact hb_line r hr
    rw [hb_val, hxm, hxp, htj]
    split_ifs with hle
    · exact ⟨fun _ ↦ ⟨mul_nonneg (Nat.cast_nonneg r) hδ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hδ.le⟩, fun _ ↦ rfl⟩
    · refine ⟨fun h01 ↦ False.elim (zero_ne_one h01), fun ⟨_, hub⟩ ↦ False.elim ?_⟩
      linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega : r₂ < r)) hδ]
  classical
  rw [Set.indicator_apply]; split_ifs with hmem
  · exact (hcoord ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩).mpr
      (hmem ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)
  · simp only [Set.mem_ofPred_eq, not_forall] at hmem; obtain ⟨j₀, hj₀⟩ := hmem
    exact (mem_zero_one_iff.mp (h.bTilde_mem i t)).resolve_right fun hb1 ↦ hj₀ ((hcoord j₀).mp hb1)

/-- Canonical full-cube feasible witness for `SatisfiesBoxJumpMIP` on `[0, N δ]^m`. -/
theorem satisfiesBoxJumpMIP_fullCube (m k N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ := by
      classical exact fun _ t ↦ if t ∈ cubeGridFinset m N δ then 1 else 0
    let deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ := by
      classical
      exact fun _ j t ↦ if t ∈ cubeGridFinset m N δ ∧ t.ofLp j = (N : ℝ) * δ then 1 else 0
    SatisfiesBoxJumpMIP N δ (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ (N : ℝ) * δ)
      bTilde (fun _ _ _ ↦ 0) deltaPlus := by
  classical
  let bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun _ t ↦ if t ∈ cubeGridFinset m N δ then 1 else 0
  let deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun _ j t ↦ if t ∈ cubeGridFinset m N δ ∧ t.ofLp j = (N : ℝ) * δ then 1 else 0
  change SatisfiesBoxJumpMIP N δ (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ (N : ℝ) * δ)
    bTilde (fun _ _ _ ↦ 0) deltaPlus
  have hdp_line : ∀ (i : Fin k) (j : Fin m) {t₀ : EuclideanSpace ℝ (Fin m)},
      t₀ ∈ gridBoundaryFinset m N δ j → ∀ r ≤ N,
        deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) = if r = N then 1 else 0 := by
    intro i j t₀ ht₀ r hr
    have hmem := line_point_mem_cubeGridFinset ht₀ hr
    have hcoord : (t₀ + ((r : ℝ) * δ) • eBasis m j).ofLp j = (r : ℝ) * δ := by
      simp [(mem_gridBoundaryFinset_iff.mp ht₀).2]
    simp only [deltaPlus, hmem, true_and, hcoord]; by_cases hrN : r = N <;> simp [hrN, hδ.ne']
  have hsum_dp1 : ∀ (i : Fin k) (j : Fin m) {t₀ : EuclideanSpace ℝ (Fin m)},
      t₀ ∈ gridBoundaryFinset m N δ j →
        ∑ r ∈ Finset.range (N + 1), deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) = 1 := by
    intro i j t₀ ht₀
    rw [Finset.sum_eq_single N (fun r hr hne ↦ by
        rw [hdp_line i j ht₀ r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; simp [hne])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))))]
    rw [hdp_line i j ht₀ N le_rfl]; simp
  have hsum_dp_wt : ∀ (i : Fin k) (j : Fin m) {t₀ : EuclideanSpace ℝ (Fin m)},
      t₀ ∈ gridBoundaryFinset m N δ j → ∑ r ∈ Finset.range (N + 1),
        ((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) = 0 := by
    intro i j t₀ ht₀; refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [hdp_line i j ht₀ r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    split_ifs with hrN <;> [subst hrN; skip] <;> ring
  refine ⟨fun _ _ ↦ by dsimp only [bTilde]; split_ifs <;> simp,
    fun _ _ ht ↦ by simp [bTilde, ht], fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by dsimp only [deltaPlus]; split_ifs <;> simp, ?_,
    fun i j t₀ ht₀ ↦ by simpa only [zero_add] using (hsum_dp1 i j ht₀).le.trans (by norm_num),
    fun _ _ _ _ ↦ by simp, fun i j t₀ ht₀ ↦ by rw [hsum_dp_wt i j ht₀]; simp, ?_, ?_⟩
  · intro t ht i j; dsimp only [bTilde, deltaPlus]
    have ht_ite : (if t ∈ cubeGridFinset m N δ then (1 : ℝ) else 0) = 1 := by simp [ht]
    rw [ht_ite, zero_sub]
    obtain ⟨idx, hidx⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp ht
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (idx j).isLt) with hr_eq | hr_lt
    · have htj : t.ofLp j = (N : ℝ) * δ := by rw [← hidx, ofLp_gridPoint, hr_eq]
      have hnot : t + δ • eBasis m j ∉ cubeGridFinset m N δ := by
        rw [mem_cubeGridFinset_iff_mem_cubeGridSet hδ, mem_cubeGridSet_iff]; rintro ⟨hbnd, -⟩
        have hj := (hbnd j).2
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ofLp_eBasis, ↓reduceIte, mul_one, htj] at hj; linarith
      simp [hnot, ht, htj]
    · have htj : t.ofLp j ≠ (N : ℝ) * δ := by
        rw [← hidx, ofLp_gridPoint]; linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hr_lt) hδ]
      have hmem_next : t + δ • eBasis m j ∈ cubeGridFinset m N δ := by
        rw [← hidx, mem_cubeGridFinset_iff_exists_gridPoint]
        refine ⟨Function.update idx j ⟨(idx j : ℕ) + 1, by omega⟩, ?_⟩
        ext j'
        simp only [ofLp_gridPoint, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ofLp_eBasis]
        by_cases hjj : j' = j
        · subst hjj; simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte]; ring
        · simp [hjj]
      simp [hmem_next, htj]
  · intro i j t₀ ht₀
    have h2 : ∑ r ∈ Finset.range (N + 1),
        (((N : ℝ) * δ - (r : ℝ) * δ) * deltaPlus i j (t₀ + ((r : ℝ) * δ) • eBasis m j) -
          ((r : ℝ) * δ + δ) * 0) = 0 := by
      simpa only [mul_zero, sub_zero] using hsum_dp_wt i j ht₀
    rw [hsum_dp1 i j ht₀, h2]; simp
  · intro i j t₀ ht₀
    have hsum_b : ∑ r ∈ Finset.range (N + 1), bTilde i (t₀ + ((r : ℝ) * δ) • eBasis m j) =
        (N : ℝ) + 1 := by
      have hcongr : ∑ r ∈ Finset.range (N + 1), bTilde i (t₀ + ((r : ℝ) * δ) • eBasis m j) =
          ∑ _r ∈ Finset.range (N + 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hmem :=
            line_point_mem_cubeGridFinset ht₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          simp [bTilde, hmem]
      rw [hcongr]; simp
    rw [hsum_b]; simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
    exact ⟨mul_nonneg (Nat.cast_nonneg N) hδ.le, by linarith⟩

private lemma xPlus_eq_fullCube_of_two_le {m k N : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus)
    (i : Fin k) (j : Fin m) :
    (xMinus i).ofLp j = 0 ∧ (xPlus i).ofLp j = (N : ℝ) * δ := by
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨hxm, r₂, hr₂, hxp, -⟩ :=
    line_profile_of_satisfiesBoxJumpMIP hδ h i j (zero_mem_gridBoundaryFinset m N δ j)
  have hxp_le : (xPlus i).ofLp j ≤ (N : ℝ) * δ :=
    hxp ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr₂) hδ.le
  let j' : Fin m := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hjj' : j' ≠ j := fun heq ↦ by
    have hval := congrArg Fin.val heq
    by_cases h0 : j.val = 0
    · simp [j', h0] at hval
    · simp only [j', h0, ↓reduceIte] at hval; exact h0 hval.symm
  let tCorner : EuclideanSpace ℝ (Fin m) := ((N : ℝ) * δ) • eBasis m j
  have htCorner_mem : tCorner ∈ cubeGridFinset m N δ := by
    simpa [tCorner] using
      line_point_mem_cubeGridFinset (zero_mem_gridBoundaryFinset m N δ j) (le_refl N)
  have htCorner_bdry : tCorner ∈ gridBoundaryFinset m N δ j' :=
    mem_gridBoundaryFinset_iff.mpr ⟨htCorner_mem, by simp [tCorner, hjj']⟩
  obtain ⟨-, _, _, -, hb_line'⟩ := line_profile_of_satisfiesBoxJumpMIP hδ h i j' htCorner_bdry
  have hb_corner : bTilde i tCorner = 1 := by simpa [tCorner] using hb_line' 0 (Nat.zero_le N)
  have hind := bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP hδ h i htCorner_mem
  rw [hb_corner] at hind
  have hmem_box : ∀ l, (xMinus i).ofLp l ≤ tCorner.ofLp l ∧ tCorner.ofLp l ≤ (xPlus i).ofLp l := by
    by_contra hnot; rw [Set.indicator_of_notMem hnot] at hind; norm_num at hind
  exact ⟨hxm, le_antisymm hxp_le (by simpa [tCorner] using (hmem_box j).2)⟩

/-- Automatic `δ * √m` level-set grid density: whenever `SatisfiesBoxJumpMIP` holds (`0 < δ`),
every point `t` in `[0, N δ]^m` admits `t̄ ∈ cubeGridFinset m N δ` within Euclidean distance
`δ * √m` having identical membership in all `k` hypercubes `[xMinus i, xPlus i]`. -/
theorem exists_cubeGrid_same_box_indicator_le {m k N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus)
    {t : EuclideanSpace ℝ (Fin m)}
    (ht : t ∈ {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ (N : ℝ) * δ}) :
    ∃ tBar ∈ cubeGridFinset m N δ,
      ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
        ∀ i : Fin k,
          (t ∈ {s : EuclideanSpace ℝ (Fin m) |
              ∀ j, (xMinus i).ofLp j ≤ s.ofLp j ∧ s.ofLp j ≤ (xPlus i).ofLp j} ↔
            tBar ∈ {s : EuclideanSpace ℝ (Fin m) |
              ∀ j, (xMinus i).ofLp j ≤ s.ofLp j ∧ s.ofLp j ≤ (xPlus i).ofLp j}) := by
  simp only [Set.mem_ofPred_eq] at ht ⊢
  have hceil_le : ∀ j : Fin m, ⌈t.ofLp j / δ⌉₊ ≤ N := fun j ↦
    Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr (ht j).2)
  let idx : Fin m → Fin (N + 1) := fun j ↦ ⟨⌈t.ofLp j / δ⌉₊, Nat.lt_succ_of_le (hceil_le j)⟩
  let tBar : EuclideanSpace ℝ (Fin m) := gridPoint m N δ idx
  have hcoord_dist : ∀ j : Fin m, |t.ofLp j - tBar.ofLp j| ≤ δ := fun j ↦ by
    have hle1 : t.ofLp j ≤ tBar.ofLp j := (div_le_iff₀ hδ).mp (Nat.le_ceil (t.ofLp j / δ))
    have hlt2 : tBar.ofLp j < t.ofLp j + δ := by
      have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (ht j).1 hδ.le)) hδ
      simp only [tBar, ofLp_gridPoint, idx]; linarith [div_mul_cancel₀ (t.ofLp j) hδ.ne']
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm : ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) := by
    have hsq : ‖t - tBar‖ ^ 2 ≤ (δ * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin m, ‖(t - tBar).ofLp j‖ ^ 2
        _ = ∑ j : Fin m, |t.ofLp j - tBar.ofLp j| ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin m, δ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord_dist j) 2
        _ = (δ * Real.sqrt (m : ℝ)) ^ 2 := by
            simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (Real.sqrt_nonneg _))).mp hsq
  refine ⟨tBar, mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨idx, rfl⟩, hnorm, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
    · subst hm1
      have _ : NeZero 1 := inferInstance
      obtain ⟨hxm0, r₂, _, hxp0, -⟩ :=
        line_profile_of_satisfiesBoxJumpMIP hδ h i 0 (zero_mem_gridBoundaryFinset 1 N δ 0)
      have hiff0 : (xMinus i).ofLp 0 ≤ t.ofLp 0 ∧ t.ofLp 0 ≤ (xPlus i).ofLp 0 ↔
          (xMinus i).ofLp 0 ≤ tBar.ofLp 0 ∧ tBar.ofLp 0 ≤ (xPlus i).ofLp 0 := by
        rw [hxm0, hxp0]
        simp only [tBar, ofLp_gridPoint, idx, (ht 0).1, true_and,
          mul_nonneg (Nat.cast_nonneg _) hδ.le]
        exact (div_le_iff₀ hδ).symm.trans <| Nat.ceil_le.symm.trans <|
          Nat.cast_le.symm.trans (mul_le_mul_iff_left₀ hδ).symm
      exact ⟨fun hall j ↦ by rw [Fin.eq_zero j]; exact hiff0.mp (hall 0),
        fun hall j ↦ by rw [Fin.eq_zero j]; exact hiff0.mpr (hall 0)⟩
    · have hfull := xPlus_eq_fullCube_of_two_le (Nat.succ_le_of_lt hm2) hδ h i
      exact ⟨fun _ j ↦ by
          rw [(hfull j).1, (hfull j).2]
          exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hceil_le j)) hδ.le⟩,
        fun _ j ↦ by rw [(hfull j).1, (hfull j).2]; exact ht j⟩

/-! ### Section 2: Continuous Hausdorff / `infDist` hypercube upper approximators -/

/-- For any nonempty subsingleton set `Y` in a metric space (such as `Set.Icc a a`),
`Metric.hausdorffDist {s} Y` equals `Metric.infDist s Y`. -/
theorem hausdorffDist_singleton_eq_infDist {α : Type*} [PseudoMetricSpace α] (s : α) {Y : Set α}
    (hne : Y.Nonempty) (hsub : Y.Subsingleton) :
    Metric.hausdorffDist {s} Y = Metric.infDist s Y := by
  obtain ⟨y, hy⟩ := hne
  have hY : Y = {y} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨y, hy⟩, fun _ hz ↦ hsub hz hy⟩
  rw [hY, Metric.hausdorffDist_singleton, Metric.infDist_singleton]

/-- The directed Hausdorff distance $\sup_{x \in \{s\}} \inf_{y \in Y} d(x, y)$ from `{s}` to any
set `Y` equals `Metric.infDist s Y`. -/
theorem directedHausdorffDist_singleton_eq_infDist {α : Type*} [PseudoMetricSpace α]
    (s : α) (Y : Set α) :
    ENNReal.toReal (⨆ x ∈ ({s} : Set α), Metric.infEDist x Y) = Metric.infDist s Y := by
  rw [iSup_singleton, Metric.infDist]

/-- On any nonempty bounded set `Y`, `Metric.infDist s Y ≤ Metric.hausdorffDist {s} Y`. -/
theorem infDist_le_hausdorffDist_singleton {α : Type*} [PseudoMetricSpace α] (s : α) {Y : Set α}
    (hne : Y.Nonempty) (hbdd : Bornology.IsBounded Y) :
    Metric.infDist s Y ≤ Metric.hausdorffDist {s} Y :=
  Metric.infDist_le_hausdorffDist_of_mem (Set.mem_singleton s)
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.singleton_nonempty s) hne
      Bornology.isBounded_singleton hbdd)

/-- On the unbounded outer complement `(-∞, a - δ] ∪ [b + δ, ∞)`, the symmetric extended Hausdorff
distance from `{s}` is `⊤` (`+∞`). -/
theorem hausdorffEDist_singleton_outer_eq_top (a b δ s : ℝ) :
    Metric.hausdorffEDist {s} (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let y : ℝ := max (b + δ) (s + (r : ℝ))
  have hdist : (r : ℝ) ≤ dist y s := by
    have hys : s + (r : ℝ) ≤ y := le_max_right _ _
    have hr0 : 0 ≤ (r : ℝ) := r.coe_nonneg
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  calc (r : ENNReal)
    _ ≤ edist y s := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hdist
    _ = Metric.infEDist y {s} := Metric.infEDist_singleton.symm
    _ ≤ Metric.hausdorffEDist (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) {s} :=
        Metric.infEDist_le_hausdorffEDist_of_mem (Or.inr (le_max_left _ _))
    _ = Metric.hausdorffEDist {s} (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) :=
        Metric.hausdorffEDist_comm

/-- On any non-degenerate interval `[a, b]` (`a < b`), `Metric.hausdorffDist {s} (Set.Icc a b)` is
strictly positive even when `s ∈ Set.Icc a b`. -/
theorem hausdorffDist_singleton_Icc_pos_of_lt {a b : ℝ} (hab : a < b) (s : ℝ) :
    0 < Metric.hausdorffDist {s} (Set.Icc a b) := by
  have hfin : Metric.hausdorffEDist ({s} : Set ℝ) (Set.Icc a b) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.singleton_nonempty s)
      (Set.nonempty_Icc.mpr hab.le) Bornology.isBounded_singleton (Metric.isBounded_Icc a b)
  have hne : ({s} : Set ℝ) ≠ Set.Icc a b := fun heq ↦ by
    have ha : a ∈ ({s} : Set ℝ) := heq.symm ▸ Set.left_mem_Icc.mpr hab.le
    have hb : b ∈ ({s} : Set ℝ) := heq.symm ▸ Set.right_mem_Icc.mpr hab.le
    simp only [Set.mem_singleton_iff] at ha hb; linarith
  exact lt_of_le_of_ne Metric.hausdorffDist_nonneg
    (Ne.symm ((isClosed_singleton.hausdorffDist_zero_iff_eq isClosed_Icc hfin).not.mpr hne))

/-- Continuous univariate Urysohn upper approximator for $\mathbb{1}_{[a, b]}(s)$ with transition
margin $\delta > 0$, defined via `Metric.infDist` to `(-∞, a - δ] ∪ [b + δ, ∞)` and `[a, b]`. -/
noncomputable def hausdorffIntervalApprox (a b δ s : ℝ) : ℝ :=
  Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) /
    (Metric.infDist s (Set.Icc a b) + Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)))

/-- Definitional formula for `hausdorffIntervalApprox`. -/
lemma hausdorffIntervalApprox_def (a b δ s : ℝ) :
    hausdorffIntervalApprox a b δ s =
      Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) /
        (Metric.infDist s (Set.Icc a b) +
          Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ))) := rfl

/-- When `a ≤ b`, `infDist s [a, b] + infDist s ((-∞, a - δ] ∪ [b + δ, ∞)) ≥ δ` for all `s : ℝ`. -/
theorem infDist_Icc_add_infDist_outer_ge {a b δ : ℝ} (hab : a ≤ b) (s : ℝ) :
    δ ≤ Metric.infDist s (Set.Icc a b) +
      Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) := by
  obtain ⟨x, hx, hdx⟩ := isClosed_Icc.exists_infDist_eq_dist (Set.nonempty_Icc.mpr hab) s
  obtain ⟨y, hy, hdy⟩ :=
    (isClosed_Iic.union isClosed_Ici).exists_infDist_eq_dist ⟨a - δ, Or.inl le_rfl⟩ s
  rw [hdx, hdy, Real.dist_eq, Real.dist_eq]
  rcases hy with hyL | hyR
  · have hyL' : y ≤ a - δ := hyL
    have h1 : x - s ≤ |s - x| := abs_sub_comm s x ▸ le_abs_self (x - s)
    linarith [hx.1, le_abs_self (s - y)]
  · have hyR' : b + δ ≤ y := hyR
    have h2 : y - s ≤ |s - y| := abs_sub_comm s y ▸ le_abs_self (y - s)
    linarith [hx.2, le_abs_self (s - x)]

/-- Continuity of `s ↦ hausdorffIntervalApprox a b δ s` when `a ≤ b` and `0 < δ`. -/
theorem continuous_hausdorffIntervalApprox {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    Continuous (hausdorffIntervalApprox a b δ) :=
  (Metric.continuous_infDist_pt _).div
    ((Metric.continuous_infDist_pt _).add (Metric.continuous_infDist_pt _)) fun s ↦
      ne_of_gt (hδ.trans_le (infDist_Icc_add_infDist_outer_ge hab s))

/-- `hausdorffIntervalApprox a b δ s` always lies in `[0, 1]`. -/
theorem hausdorffIntervalApprox_mem_Icc (a b δ s : ℝ) :
    hausdorffIntervalApprox a b δ s ∈ Set.Icc 0 1 := by
  rw [hausdorffIntervalApprox_def, Set.mem_Icc]
  have hdA : 0 ≤ Metric.infDist s (Set.Icc a b) := Metric.infDist_nonneg
  have hdB : 0 ≤ Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) := Metric.infDist_nonneg
  refine ⟨div_nonneg hdB (add_nonneg hdA hdB), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hdA hdB) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_left hdA)

/-- On `[a, b]` (`0 < δ`), `hausdorffIntervalApprox a b δ s` equals `1`. -/
theorem hausdorffIntervalApprox_eq_one_of_mem {a b δ s : ℝ} (hδ : 0 < δ) (hs : s ∈ Set.Icc a b) :
    hausdorffIntervalApprox a b δ s = 1 := by
  have hdA : Metric.infDist s (Set.Icc a b) = 0 := Metric.infDist_zero_of_mem hs
  have hsum := infDist_Icc_add_infDist_outer_ge (hs.1.trans hs.2) (δ := δ) s
  have hdB_ne : Metric.infDist s (Set.Iic (a - δ) ∪ Set.Ici (b + δ)) ≠ 0 := by linarith
  rw [hausdorffIntervalApprox_def, hdA, zero_add, div_self hdB_ne]

/-- Outside `(a - δ, b + δ)`, `hausdorffIntervalApprox a b δ s` vanishes. -/
theorem hausdorffIntervalApprox_eq_zero_of_notMem {a b δ s : ℝ}
    (hs : s ∈ Set.Iic (a - δ) ∪ Set.Ici (b + δ)) :
    hausdorffIntervalApprox a b δ s = 0 := by
  rw [hausdorffIntervalApprox_def, Metric.infDist_zero_of_mem hs, zero_div]

/-- `hausdorffIntervalApprox a b δ` pointwise dominates `(Set.Icc a b).indicator 1` (`0 < δ`). -/
theorem indicator_le_hausdorffIntervalApprox {a b δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    (Set.Icc a b).indicator 1 s ≤ hausdorffIntervalApprox a b δ s := by
  classical
  rw [Set.indicator_apply]; split_ifs with hs
  · rw [Pi.one_apply, hausdorffIntervalApprox_eq_one_of_mem hδ hs]
  · exact (hausdorffIntervalApprox_mem_Icc a b δ s).1

private lemma continuous_finset_prod_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Set.Icc 0 1) : (∏ i ∈ s, f i) ∈ Set.Icc 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Set.mem_Icc]
    have ha_mem := hf a (Finset.mem_insert_self a s)
    have hs_mem := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨mul_nonneg ha_mem.1 hs_mem.1,
      (mul_le_mul_of_nonneg_right ha_mem.2 hs_mem.1).trans (by linarith [hs_mem.2])⟩

/-- Bundled continuous multivariate hypercube upper approximator on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def hausdorffBoxApprox {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) {δ : ℝ}
    (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) : C(EuclideanSpace ℝ (Fin m), ℝ) where
  toFun t := ∏ j : Fin m, hausdorffIntervalApprox (xMinus.ofLp j) (xPlus.ofLp j) δ (t.ofLp j)
  continuous_toFun := by
    exact continuous_finset_prod_real Finset.univ fun j _ ↦
      (continuous_hausdorffIntervalApprox (hle j) hδ).comp (PiLp.continuous_apply 2 _ j)

/-- Evaluation formula for `hausdorffBoxApprox`. -/
@[simp, grind =] lemma hausdorffBoxApprox_apply {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m))
    {δ : ℝ} (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) (t : EuclideanSpace ℝ (Fin m)) :
    hausdorffBoxApprox xMinus xPlus hle hδ t =
      ∏ j : Fin m, hausdorffIntervalApprox (xMinus.ofLp j) (xPlus.ofLp j) δ (t.ofLp j) := rfl

/-- `hausdorffBoxApprox` takes values in `[0, 1]` everywhere on `EuclideanSpace ℝ (Fin m)`. -/
theorem hausdorffBoxApprox_mem_Icc {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) {δ : ℝ}
    (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) (t : EuclideanSpace ℝ (Fin m)) :
    hausdorffBoxApprox xMinus xPlus hle hδ t ∈ Set.Icc 0 1 := by
  rw [hausdorffBoxApprox_apply]; exact finset_prod_mem_Icc_zero_one Finset.univ fun j _ ↦
    hausdorffIntervalApprox_mem_Icc (xMinus.ofLp j) (xPlus.ofLp j) δ (t.ofLp j)

/-- On the hypercube `[xMinus, xPlus]`, `hausdorffBoxApprox` evaluates to `1`. -/
theorem hausdorffBoxApprox_eq_one_of_mem {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) {δ : ℝ}
    (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) {t : EuclideanSpace ℝ (Fin m)}
    (ht : ∀ j, xMinus.ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ xPlus.ofLp j) :
    hausdorffBoxApprox xMinus xPlus hle hδ t = 1 := by
  rw [hausdorffBoxApprox_apply]
  exact Finset.prod_eq_one fun j _ ↦ hausdorffIntervalApprox_eq_one_of_mem hδ (ht j)

/-- Whenever some coordinate `t_j` lies in `(-∞, xMinus_j - δ] ∪ [xPlus_j + δ, ∞)`,
`hausdorffBoxApprox` vanishes at `t`. -/
theorem hausdorffBoxApprox_eq_zero_of_exists_outer {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m))
    {δ : ℝ} (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) {t : EuclideanSpace ℝ (Fin m)}
    (ht : ∃ j, t.ofLp j ∈ Set.Iic (xMinus.ofLp j - δ) ∪ Set.Ici (xPlus.ofLp j + δ)) :
    hausdorffBoxApprox xMinus xPlus hle hδ t = 0 := by
  obtain ⟨j, hj⟩ := ht; rw [hausdorffBoxApprox_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hausdorffIntervalApprox_eq_zero_of_notMem hj)

/-- `hausdorffBoxApprox` pointwise dominates the indicator of `[xMinus, xPlus]`. -/
theorem indicator_le_hausdorffBoxApprox {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) {δ : ℝ}
    (hle : ∀ j, xMinus.ofLp j ≤ xPlus.ofLp j) (hδ : 0 < δ) (t : EuclideanSpace ℝ (Fin m)) :
    ({s : EuclideanSpace ℝ (Fin m) |
      ∀ j, xMinus.ofLp j ≤ s.ofLp j ∧ s.ofLp j ≤ xPlus.ofLp j}).indicator 1 t ≤
      hausdorffBoxApprox xMinus xPlus hle hδ t := by
  classical
  rw [Set.indicator_apply]; split_ifs with ht
  · rw [Pi.one_apply, hausdorffBoxApprox_eq_one_of_mem xMinus xPlus hle hδ ht]
  · exact (hausdorffBoxApprox_mem_Icc xMinus xPlus hle hδ t).1

/-! ### Section 3: Quadratic matrix polynomial Lipschitz bounds and counterexample -/

/-- Symmetric `(m + 1) × (m + 1)` block matrix
$\begin{bmatrix} \Sigma & t - \mu \\ (t - \mu)^\top & \varepsilon_\mu \end{bmatrix}$ in
`Matrix.SymmFrobenius (Fin m ⊕ Unit)`. -/
noncomputable def quadBlockSymm {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin m ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ match a, b with
      | .inl i, .inl j => SigmaMat.toMatrix i j
      | .inl i, .inr () => (t - μ).ofLp i
      | .inr (), .inl j => (t - μ).ofLp j
      | .inr (), .inr () => epsMu)
    (by
      ext a b; rcases a with i | ⟨⟨⟩⟩ <;> rcases b with j | ⟨⟨⟩⟩
      · exact SigmaMat.toMatrix_apply_comm j i
      · rfl
      · rfl
      · rfl)

/-- Top-left `(inl i, inl j)` block entry of `quadBlockSymm`. -/
@[simp, grind =] lemma toMatrix_quadBlockSymm_inl_inl {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (e : ℝ) (t : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (quadBlockSymm S μ e t).toMatrix (.inl i) (.inl j) = S.toMatrix i j := rfl

/-- Top-right `(inl i, inr ())` border entry of `quadBlockSymm`. -/
@[simp, grind =] lemma toMatrix_quadBlockSymm_inl_inr {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (e : ℝ) (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (quadBlockSymm S μ e t).toMatrix (.inl i) (.inr ()) = (t - μ).ofLp i := rfl

/-- Bottom-left `(inr (), inl j)` border entry of `quadBlockSymm`. -/
@[simp, grind =] lemma toMatrix_quadBlockSymm_inr_inl {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (e : ℝ) (t : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (quadBlockSymm S μ e t).toMatrix (.inr ()) (.inl j) = (t - μ).ofLp j := rfl

/-- Bottom-right `(inr (), inr ())` scalar entry of `quadBlockSymm`. -/
@[simp, grind =] lemma toMatrix_quadBlockSymm_inr_inr {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (e : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    (quadBlockSymm S μ e t).toMatrix (.inr ()) (.inr ()) = e := rfl

/-- Quadratic matrix polynomial
$p_Y(t) = \langle \mathrm{block}(\Sigma, t - \mu, \varepsilon_\mu), Y_1 \rangle_F +
\langle (t - \mu)(t - \mu)^\top, Y_2 \rangle_F$. -/
noncomputable def paperQuadPoly {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
    inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂

/-- Definitional formula for `paperQuadPoly`. -/
lemma paperQuadPoly_def {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    paperQuadPoly SigmaMat μ epsMu Y₁ Y₂ t = inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
      inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂ := rfl

/-- Dual-constraint quadratic matrix polynomial
$-\langle \mathrm{block}(\Sigma, t - \mu, \varepsilon_\mu), Y_1 \rangle_F +
\langle (t - \mu)(t - \mu)^\top, Y_2 \rangle_F$. -/
noncomputable def dualQuadPoly {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
    inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂

/-- Definitional formula for `dualQuadPoly`. -/
lemma dualQuadPoly_def {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    dualQuadPoly SigmaMat μ epsMu Y₁ Y₂ t = -inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
      inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂ := rfl

/-- Explicit Lipschitz constant candidate
$L = 2\,\mathrm{tr}(Y_1) + (M - \mu_{\min})\,\mathrm{tr}(Y_2)\,2\sqrt{m}$. -/
noncomputable def prop1LipConst {m : ℕ} [NeZero m] (M : ℝ) (μ : EuclideanSpace ℝ (Fin m))
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : ℝ :=
  2 * Y₁.toMatrix.trace + (M - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ μ.ofLp j)) *
    Y₂.toMatrix.trace * (2 * Real.sqrt (m : ℝ))

/-- Definitional formula for `prop1LipConst`. -/
lemma prop1LipConst_def {m : ℕ} [NeZero m] (M : ℝ) (μ : EuclideanSpace ℝ (Fin m))
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    prop1LipConst M μ Y₁ Y₂ = 2 * Y₁.toMatrix.trace +
      (M - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ μ.ofLp j)) *
        Y₂.toMatrix.trace * (2 * Real.sqrt (m : ℝ)) := rfl

/-- General coordinate-bound Lipschitz constant
$2\,\mathrm{tr}(Y_1) + B\,\mathrm{tr}(Y_2)\,2\sqrt{m}$. -/
noncomputable def generalQuadLipConst {m : ℕ} (B : ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : ℝ :=
  2 * Y₁.toMatrix.trace + B * Y₂.toMatrix.trace * (2 * Real.sqrt (m : ℝ))

/-- Definitional formula for `generalQuadLipConst`. -/
lemma generalQuadLipConst_def {m : ℕ} (B : ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    generalQuadLipConst B Y₁ Y₂ =
      2 * Y₁.toMatrix.trace + B * Y₂.toMatrix.trace * (2 * Real.sqrt (m : ℝ)) := rfl

/-- For `Y ∈ ProperCone.psdCone n`, `0 ≤ Y.toMatrix.trace` and `‖Y‖ ≤ Y.toMatrix.trace`. -/
theorem norm_le_trace_of_mem_psdCone {n : Type*} [Fintype n] {Y : Matrix.SymmFrobenius n}
    (hY : Y ∈ ProperCone.psdCone n) :
    0 ≤ Y.toMatrix.trace ∧ ‖Y‖ ≤ Y.toMatrix.trace := by
  have hdiag : ∀ i : n, 0 ≤ Y.toMatrix i i := fun i ↦ by
    rw [← Matrix.SymmFrobenius.inner_symmSingle_self_left i Y]
    exact ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone i) hY
  have htr_nn : 0 ≤ Y.toMatrix.trace := Finset.sum_nonneg fun i _ ↦ hdiag i
  have hentry_sq : ∀ i j : n, Y.toMatrix i j ^ 2 ≤ Y.toMatrix i i * Y.toMatrix j j := by
    classical
    intro i j; by_cases hij : i = j
    · subst hij; exact le_of_eq (sq _)
    · have hquad : ∀ a b : ℝ,
          0 ≤ a ^ 2 * Y.toMatrix i i + 2 * a * b * Y.toMatrix i j + b ^ 2 * Y.toMatrix j j := by
        intro a b
        let x : EuclideanSpace ℝ n :=
          WithLp.toLp 2 fun k ↦ (if k = i then a else 0) + (if k = j then b else 0)
        have hx : 0 ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf x) Y :=
          ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.outerSelf_mem_psdCone x) hY
        have hdecomp : Matrix.SymmFrobenius.outerSelf x =
            (a ^ 2) • Matrix.SymmFrobenius.symmSingle i i +
              (b ^ 2) • Matrix.SymmFrobenius.symmSingle j j +
              (a * b) • Matrix.SymmFrobenius.symmSingle i j := by
          ext k l
          simp only [x, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
            smul_eq_mul]
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            by_cases hli : l = i <;> by_cases hlj : l = j <;> simp_all <;> ring
        rw [hdecomp, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
          inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
          Matrix.SymmFrobenius.inner_symmSingle_self_left,
          Matrix.SymmFrobenius.inner_symmSingle_self_left,
          Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij] at hx; linarith
      rcases eq_or_lt_of_le (hdiag i) with hii0 | hiipos
      · have hij0 : Y.toMatrix i j = 0 := by
          by_contra hne
          have hq := hquad (-(Y.toMatrix j j + 1) / (2 * Y.toMatrix i j)) 1
          rw [← hii0] at hq
          have hsimp : (-(Y.toMatrix j j + 1) / (2 * Y.toMatrix i j)) ^ 2 * 0 +
              2 * (-(Y.toMatrix j j + 1) / (2 * Y.toMatrix i j)) * 1 * Y.toMatrix i j +
              1 ^ 2 * Y.toMatrix j j = -1 := by field_simp [hne]; ring
          linarith
        rw [hij0, ← hii0]; norm_num
      · nlinarith [hquad (-Y.toMatrix i j) (Y.toMatrix i i)]
  have hnorm_sq : ‖Y‖ ^ 2 ≤ Y.toMatrix.trace ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.trace]
    calc ∑ i : n, ∑ j : n, Y.toMatrix i j ^ 2
      _ ≤ ∑ i : n, ∑ j : n, Y.toMatrix i i * Y.toMatrix j j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
      _ = (∑ i : n, Y.toMatrix i i) * ∑ j : n, Y.toMatrix j j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : n, Y.toMatrix.diag i) ^ 2 := by simp [sq]
  exact ⟨htr_nn, (sq_le_sq₀ (norm_nonneg Y) htr_nn).mp hnorm_sq⟩

private lemma norm_quadBlockSymm_sub {m : ℕ} (SigmaMat : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t t' : EuclideanSpace ℝ (Fin m)) :
    ‖quadBlockSymm SigmaMat μ epsMu t - quadBlockSymm SigmaMat μ epsMu t'‖ =
      Real.sqrt 2 * ‖t - t'‖ := by
  have hsq : ‖quadBlockSymm SigmaMat μ epsMu t - quadBlockSymm SigmaMat μ epsMu t'‖ ^ 2 =
      (Real.sqrt 2 * ‖t - t'‖) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, map_sub, Matrix.sub_apply, toMatrix_quadBlockSymm_inl_inl,
      toMatrix_quadBlockSymm_inl_inr, toMatrix_quadBlockSymm_inr_inl,
      toMatrix_quadBlockSymm_inr_inr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_add, add_zero, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun x _ ↦ by
      change ((t - μ).ofLp x - (t' - μ).ofLp x) ^ 2 = (t - t').ofLp x ^ 2
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring, two_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp hsq

private lemma norm_outerSelf_sub_le {m : ℕ} {μ t t' : EuclideanSpace ℝ (Fin m)} {B : ℝ}
    (hB : 0 ≤ B) (ht : ∀ j, |t.ofLp j - μ.ofLp j| ≤ B) (ht' : ∀ j, |t'.ofLp j - μ.ofLp j| ≤ B) :
    ‖Matrix.SymmFrobenius.outerSelf (t - μ) - Matrix.SymmFrobenius.outerSelf (t' - μ)‖ ≤
      B * (2 * Real.sqrt (m : ℝ)) * ‖t - t'‖ := by
  have hsq :
      ‖Matrix.SymmFrobenius.outerSelf (t - μ) - Matrix.SymmFrobenius.outerSelf (t' - μ)‖ ^ 2 ≤
        (B * (2 * Real.sqrt (m : ℝ)) * ‖t - t'‖) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    have hentry : ∀ i j : Fin m, ((Matrix.SymmFrobenius.outerSelf (t - μ) -
        Matrix.SymmFrobenius.outerSelf (t' - μ)).toMatrix i j) ^ 2 ≤
        B ^ 2 * (2 * ((t - t').ofLp i ^ 2 + (t - t').ofLp j ^ 2)) := fun i j ↦ by
      simp only [map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        WithLp.ofLp_sub, Pi.sub_apply]
      have hid : (t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) -
          (t'.ofLp i - μ.ofLp i) * (t'.ofLp j - μ.ofLp j) =
          (t.ofLp j - μ.ofLp j) * (t.ofLp i - t'.ofLp i) +
            (t'.ofLp i - μ.ofLp i) * (t.ofLp j - t'.ofLp j) := by ring
      have habs : |(t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) -
          (t'.ofLp i - μ.ofLp i) * (t'.ofLp j - μ.ofLp j)| ≤
          B * (|t.ofLp i - t'.ofLp i| + |t.ofLp j - t'.ofLp j|) := by
        rw [hid]
        have htri := (abs_add_le ((t.ofLp j - μ.ofLp j) * (t.ofLp i - t'.ofLp i))
          ((t'.ofLp i - μ.ofLp i) * (t.ofLp j - t'.ofLp j))).trans_eq (by rw [abs_mul, abs_mul])
        linarith [mul_le_mul_of_nonneg_right (ht j) (abs_nonneg (t.ofLp i - t'.ofLp i)),
          mul_le_mul_of_nonneg_right (ht' i) (abs_nonneg (t.ofLp j - t'.ofLp j))]
      have hsq1 : ((t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) -
          (t'.ofLp i - μ.ofLp i) * (t'.ofLp j - μ.ofLp j)) ^ 2 ≤
          B ^ 2 * (|t.ofLp i - t'.ofLp i| + |t.ofLp j - t'.ofLp j|) ^ 2 := by
        rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg _) habs 2,
          mul_pow B (|t.ofLp i - t'.ofLp i| + |t.ofLp j - t'.ofLp j|) 2]
      have hsq2 : (|t.ofLp i - t'.ofLp i| + |t.ofLp j - t'.ofLp j|) ^ 2 ≤
          2 * ((t.ofLp i - t'.ofLp i) ^ 2 + (t.ofLp j - t'.ofLp j) ^ 2) := by
        nlinarith [sq_nonneg (|t.ofLp i - t'.ofLp i| - |t.ofLp j - t'.ofLp j|),
          sq_abs (t.ofLp i - t'.ofLp i), sq_abs (t.ofLp j - t'.ofLp j)]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg B))
    calc ∑ i : Fin m, ∑ j : Fin m, ((Matrix.SymmFrobenius.outerSelf (t - μ) -
          Matrix.SymmFrobenius.outerSelf (t' - μ)).toMatrix i j) ^ 2
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, B ^ 2 * (2 * ((t - t').ofLp i ^ 2 + (t - t').ofLp j ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = B ^ 2 * (4 * (m : ℝ) * ∑ i : Fin m, ‖(t - t').ofLp i‖ ^ 2) := by
          simp only [Real.norm_eq_abs, sq_abs]
          have hsum_ij :
              ∑ i : Fin m, ∑ j : Fin m, B ^ 2 * (2 * ((t - t').ofLp i ^ 2 + (t - t').ofLp j ^ 2)) =
                2 * B ^ 2 * ((∑ i : Fin m, ∑ _j : Fin m, (t - t').ofLp i ^ 2) +
                  ∑ _i : Fin m, ∑ j : Fin m, (t - t').ofLp j ^ 2) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_ij]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
      _ = (B * (2 * Real.sqrt (m : ℝ)) * ‖t - t'‖) ^ 2 := by
          rw [mul_pow (B * (2 * Real.sqrt (m : ℝ))), EuclideanSpace.norm_sq_eq, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  have hrhs_nn : 0 ≤ B * (2 * Real.sqrt (m : ℝ)) * ‖t - t'‖ :=
    mul_nonneg (mul_nonneg hB (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- General unconditional Lipschitz theorem on `[0, M]^m`: for *every* mean vector `μ`, whenever
`Y₁, Y₂` lie in `ProperCone.psdCone` and `|t_j - μ_j| ≤ B` holds on `[0, M]^m`, both `paperQuadPoly`
and `dualQuadPoly` are Lipschitz on `[0, M]^m` with constant `generalQuadLipConst B Y₁ Y₂`. -/
theorem lipschitzOnWith_quadPoly_general {m : ℕ} (M B : ℝ)
    (SigmaMat : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hbound : ∀ t ∈ {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ M},
      ∀ j, |t.ofLp j - μ.ofLp j| ≤ B) :
    LipschitzOnWith (Real.toNNReal (generalQuadLipConst B Y₁ Y₂))
        (paperQuadPoly SigmaMat μ epsMu Y₁ Y₂)
        {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ M} ∧
      LipschitzOnWith (Real.toNNReal (generalQuadLipConst B Y₁ Y₂))
        (dualQuadPoly SigmaMat μ epsMu Y₁ Y₂)
        {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ M} := by
  obtain ⟨htr₁_nn, hnorm₁⟩ := norm_le_trace_of_mem_psdCone hY₁
  obtain ⟨htr₂_nn, hnorm₂⟩ := norm_le_trace_of_mem_psdCone hY₂
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmain : ∀ sgn : ℝ, |sgn| = 1 →
      LipschitzOnWith (Real.toNNReal (generalQuadLipConst B Y₁ Y₂))
        (fun t ↦ sgn * inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
          inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂)
        {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ M} := by
    intro sgn hsgn; refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have htt' : t = t' := Subsingleton.elim t t'; rw [htt']; simp
    · have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hbound t ht ⟨0, hm_pos⟩)
      have hL_nn : 0 ≤ generalQuadLipConst B Y₁ Y₂ := by rw [generalQuadLipConst_def]; positivity
      rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq, dist_eq_norm]
      have hdiff : (sgn * inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
            inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂) -
          (sgn * inner ℝ (quadBlockSymm SigmaMat μ epsMu t') Y₁ +
            inner ℝ (Matrix.SymmFrobenius.outerSelf (t' - μ)) Y₂) =
          sgn * inner ℝ (quadBlockSymm SigmaMat μ epsMu t - quadBlockSymm SigmaMat μ epsMu t') Y₁ +
            inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ) -
              Matrix.SymmFrobenius.outerSelf (t' - μ)) Y₂ := by
        rw [inner_sub_left, inner_sub_left]; ring
      rw [hdiff]
      have hterm1 : |sgn * inner ℝ (quadBlockSymm SigmaMat μ epsMu t -
          quadBlockSymm SigmaMat μ epsMu t') Y₁| ≤ 2 * Y₁.toMatrix.trace * ‖t - t'‖ := by
        rw [abs_mul, hsgn, one_mul]
        exact (abs_real_inner_le_norm _ _).trans <| by
          rw [norm_quadBlockSymm_sub]
          linarith [mul_le_mul (mul_le_mul_of_nonneg_right hsqrt2_le (norm_nonneg (t - t')))
            hnorm₁ (norm_nonneg Y₁) (by positivity)]
      have hterm2 : |inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ) -
          Matrix.SymmFrobenius.outerSelf (t' - μ)) Y₂| ≤
          B * Y₂.toMatrix.trace * (2 * Real.sqrt (m : ℝ)) * ‖t - t'‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          linarith [mul_le_mul (norm_outerSelf_sub_le hB_nn (hbound t ht) (hbound t' ht'))
            hnorm₂ (norm_nonneg Y₂) (by positivity)]
      exact (abs_add_le _ _).trans <| by
        rw [generalQuadLipConst_def]; linarith [add_le_add hterm1 hterm2]
  refine ⟨?_, ?_⟩
  · have h1 := hmain 1 (by norm_num)
    have hfn : (fun t ↦ 1 * inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
        inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂) =
        paperQuadPoly SigmaMat μ epsMu Y₁ Y₂ := by ext t; rw [paperQuadPoly_def, one_mul]
    rwa [hfn] at h1
  · have h2 := hmain (-1) (by norm_num)
    have hfn : (fun t ↦ (-1 : ℝ) * inner ℝ (quadBlockSymm SigmaMat μ epsMu t) Y₁ +
        inner ℝ (Matrix.SymmFrobenius.outerSelf (t - μ)) Y₂) =
        dualQuadPoly SigmaMat μ epsMu Y₁ Y₂ := by ext t; rw [dualQuadPoly_def, neg_one_mul]
    rwa [hfn] at h2

/-- Sharpness characterization: when `0 ≤ M`, `|t_j - μ_j| ≤ M - μ_min` holds for all `t ∈ [0, M]^m`
and `j : Fin m` if and only if `μ_min + μ_max ≤ M`. -/
theorem forall_abs_sub_le_sub_inf_iff {m : ℕ} [NeZero m] {M : ℝ} (hM : 0 ≤ M)
    (μ : EuclideanSpace ℝ (Fin m)) :
    (∀ t ∈ {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ M},
      ∀ j, |t.ofLp j - μ.ofLp j| ≤
        M - Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ.ofLp k)) ↔
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) +
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M := by
  set μMin := Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j
  set μMax := Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j
  refine ⟨fun hall ↦ ?_, fun hsum t ht j ↦ ?_⟩
  · have hsup_le : μMax ≤ M - μMin := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      have hj := hall 0 (fun _ ↦ ⟨le_rfl, hM⟩) j
      simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_sub, abs_neg] at hj
      exact (le_abs_self _).trans hj
    linarith
  · simp only [Set.mem_ofPred_eq] at ht
    have hmin_le : μMin ≤ μ.ofLp j := Finset.inf'_le (fun k ↦ μ.ofLp k) (Finset.mem_univ j)
    have hle_max : μ.ofLp j ≤ μMax := Finset.le_sup' (fun k ↦ μ.ofLp k) (Finset.mem_univ j)
    exact abs_le.mpr ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩

/-- Nonnegativity of `prop1LipConst M μ Y₁ Y₂` when `0 ≤ M`, `Y₁, Y₂` are positive semidefinite,
and `μ_min + μ_max ≤ M`. -/
theorem prop1LipConst_nonneg {m : ℕ} [NeZero m] {M : ℝ} (hM : 0 ≤ M) {μ : EuclideanSpace ℝ (Fin m)}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M) :
    0 ≤ prop1LipConst M μ Y₁ Y₂ := by
  obtain ⟨htr₁_nn, -⟩ := norm_le_trace_of_mem_psdCone hY₁
  obtain ⟨htr₂_nn, -⟩ := norm_le_trace_of_mem_psdCone hY₂
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hmin_le_max := (Finset.inf'_le (fun j ↦ μ.ofLp j) (Finset.mem_univ j₀)).trans
    (Finset.le_sup' (fun j ↦ μ.ofLp j) (Finset.mem_univ j₀))
  have hsub_nn : 0 ≤ M - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ μ.ofLp j) := by linarith
  rw [prop1LipConst_def]; positivity

/-- Sharp repaired Lipschitz bound for `paperQuadPoly` on `[0, M]^m` under `μ_min + μ_max ≤ M`. -/
theorem lipschitzOnWith_paperQuadPoly {m : ℕ} [NeZero m] (M : ℝ)
    (SigmaMat : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M) :
    LipschitzOnWith (Real.toNNReal (prop1LipConst M μ Y₁ Y₂))
      (paperQuadPoly SigmaMat μ epsMu Y₁ Y₂)
      {t : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M} := by
  by_cases hM : 0 ≤ M
  · exact (lipschitzOnWith_quadPoly_general M
      (M - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ μ.ofLp j))
      SigmaMat μ epsMu hY₁ hY₂ ((forall_abs_sub_le_sub_inf_iff hM μ).mpr hμ)).1
  · refine LipschitzOnWith.of_dist_le_mul fun t ht _ _ ↦ ?_
    let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    exact False.elim (hM ((ht j₀).1.trans (ht j₀).2))

/-- Sharp repaired Lipschitz bound for `dualQuadPoly` on `[0, M]^m` under `μ_min + μ_max ≤ M`. -/
theorem lipschitzOnWith_dualQuadPoly {m : ℕ} [NeZero m] (M : ℝ)
    (SigmaMat : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M) :
    LipschitzOnWith (Real.toNNReal (prop1LipConst M μ Y₁ Y₂))
      (dualQuadPoly SigmaMat μ epsMu Y₁ Y₂)
      {t : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M} := by
  by_cases hM : 0 ≤ M
  · exact (lipschitzOnWith_quadPoly_general M
      (M - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ μ.ofLp j))
      SigmaMat μ epsMu hY₁ hY₂ ((forall_abs_sub_le_sub_inf_iff hM μ).mpr hμ)).2
  · refine LipschitzOnWith.of_dist_le_mul fun t ht _ _ ↦ ?_
    let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    exact False.elim (hM ((ht j₀).1.trans (ht j₀).2))

private lemma inf_add_sup_le_of_subsingleton_or_const {m : ℕ} [NeZero m] {M : ℝ}
    {μ : EuclideanSpace ℝ (Fin m)}
    (hcond : Subsingleton (Fin m) ∨ ∃ c : ℝ, ∀ j : Fin m, μ.ofLp j = c)
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M / 2) :
    (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M := by
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j := by
    rcases hcond with hsub | ⟨c, hc⟩
    · refine le_antisymm ?_ ((Finset.inf'_le (fun k ↦ μ.ofLp k) (Finset.mem_univ j₀)).trans
        (Finset.le_sup' (fun j ↦ μ.ofLp j) (Finset.mem_univ j₀)))
      refine Finset.sup'_le Finset.univ_nonempty (fun j ↦ μ.ofLp j) fun j _ ↦ ?_
      exact Finset.le_inf' Finset.univ_nonempty (fun k ↦ μ.ofLp k) fun k _ ↦ by
        rw [Subsingleton.elim j k]
    · have h1 : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ μ.ofLp j) = c :=
        le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (hc j).le)
          ((hc j₀).symm.le.trans (Finset.le_sup' (fun j ↦ μ.ofLp j) (Finset.mem_univ j₀)))
      have h2 : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) = c :=
        le_antisymm ((Finset.inf'_le (fun k ↦ μ.ofLp k) (Finset.mem_univ j₀)).trans (hc j₀).le)
          (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ (hc j).ge)
      rw [h1, h2]
  linarith

/-- When `m = 1` (`Subsingleton (Fin m)`) or `μ` has equal coordinates, `μ_min ≤ M / 2` suffices
for `paperQuadPoly` to be Lipschitz with constant `prop1LipConst M μ Y₁ Y₂` on `[0, M]^m`. -/
theorem lipschitzOnWith_paperQuadPoly_of_subsingleton_or_const {m : ℕ} [NeZero m] (M : ℝ)
    (SigmaMat : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hcond : Subsingleton (Fin m) ∨ ∃ c : ℝ, ∀ j : Fin m, μ.ofLp j = c)
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M / 2) :
    LipschitzOnWith (Real.toNNReal (prop1LipConst M μ Y₁ Y₂))
      (paperQuadPoly SigmaMat μ epsMu Y₁ Y₂)
      {t : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M} :=
  lipschitzOnWith_paperQuadPoly M SigmaMat μ epsMu hY₁ hY₂
    (inf_add_sup_le_of_subsingleton_or_const hcond hμ)

/-- When `m = 1` (`Subsingleton (Fin m)`) or `μ` has equal coordinates, `μ_min ≤ M / 2` suffices
for `dualQuadPoly` to be Lipschitz with constant `prop1LipConst M μ Y₁ Y₂` on `[0, M]^m`. -/
theorem lipschitzOnWith_dualQuadPoly_of_subsingleton_or_const {m : ℕ} [NeZero m] (M : ℝ)
    (SigmaMat : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hcond : Subsingleton (Fin m) ∨ ∃ c : ℝ, ∀ j : Fin m, μ.ofLp j = c)
    (hμ : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ μ.ofLp j) ≤ M / 2) :
    LipschitzOnWith (Real.toNNReal (prop1LipConst M μ Y₁ Y₂))
      (dualQuadPoly SigmaMat μ epsMu Y₁ Y₂)
      {t : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M} :=
  lipschitzOnWith_dualQuadPoly M SigmaMat μ epsMu hY₁ hY₂
    (inf_add_sup_le_of_subsingleton_or_const hcond hμ)

/-- Counterexample in dimension `m = 2` on `[0, 1]^2`: there exist `μ ∈ [0, 1]^2` satisfying
`μ_min = 1 / 2 ≤ M / 2` and positive definite symmetric matrices `Y₁, Y₂` such that, for every
`SigmaMat` and `epsMu`, neither `paperQuadPoly` nor `dualQuadPoly` is Lipschitz on `[0, 1]^2` with
constant `prop1LipConst 1 μ Y₁ Y₂`. -/
theorem erratum_prop1_lipschitz_counterexample :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (Y₁ : Matrix.SymmFrobenius (Fin 2 ⊕ Unit))
      (Y₂ : Matrix.SymmFrobenius (Fin 2)),
      (∀ j : Fin 2, 0 ≤ μ.ofLp j ∧ μ.ofLp j ≤ 1) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ μ.ofLp j) ≤ (1 : ℝ) / 2 ∧
      Y₁.toMatrix.PosDef ∧ Y₂.toMatrix.PosDef ∧
      ∀ (SigmaMat : Matrix.SymmFrobenius (Fin 2)) (epsMu : ℝ),
        ¬ LipschitzOnWith (Real.toNNReal (prop1LipConst 1 μ Y₁ Y₂))
            (paperQuadPoly SigmaMat μ epsMu Y₁ Y₂)
            {t : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ 1} ∧
          ¬ LipschitzOnWith (Real.toNNReal (prop1LipConst 1 μ Y₁ Y₂))
              (dualQuadPoly SigmaMat μ epsMu Y₁ Y₂)
              {t : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ 1} := by
  classical
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  let Y₁ : Matrix.SymmFrobenius (Fin 2 ⊕ Unit) :=
    Matrix.SymmFrobenius.ofIsSymm ((1 / 100 : ℝ) • (1 : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ))
      (Matrix.isSymm_one.smul (1 / 100))
  let Y₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![1 / 100, 1]) (Matrix.isSymm_diagonal _)
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ μ.ofLp j) = 1 / 2 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      (Fin.forall_fin_two (p := fun k ↦ (1 / 2 : ℝ) ≤ μ.ofLp k)).mpr
        ⟨le_rfl, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩ j)
    have h0 := Finset.inf'_le (fun j : Fin 2 ↦ μ.ofLp j) (Finset.mem_univ (0 : Fin 2))
    have hμ0 : μ.ofLp 0 = 1 / 2 := rfl; rwa [hμ0] at h0
  refine ⟨μ, Y₁, Y₂, fun j ↦ by fin_cases j <;> simp [μ]; norm_num, by linarith, ?_, ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos Y₁.isHermitian_toMatrix fun x hx ↦ ?_
    rw [star_trivial]
    have hex : ∃ a : Fin 2 ⊕ Unit, x a ≠ 0 := by by_contra! hall; exact hx (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have hcalc : x ⬝ᵥ (Y₁.toMatrix *ᵥ x) = (1 / 100 : ℝ) * ∑ a : Fin 2 ⊕ Unit, x a ^ 2 := by
      change x ⬝ᵥ (((1 / 100 : ℝ) • (1 : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ)) *ᵥ x) = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    rw [hcalc]; exact mul_pos (by norm_num)
      (Finset.sum_pos' (fun a _ ↦ sq_nonneg (x a)) ⟨a₀, Finset.mem_univ a₀, sq_pos_of_ne_zero ha₀⟩)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos Y₂.isHermitian_toMatrix fun x hx ↦ ?_
    rw [star_trivial]
    have hcalc : x ⬝ᵥ (Y₂.toMatrix *ᵥ x) = (1 / 100 : ℝ) * x 0 ^ 2 + x 1 ^ 2 := by
      simp [Y₂, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.diagonal]; ring
    rw [hcalc]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (funext fun j ↦ by fin_cases j <;> assumption)
      nlinarith [sq_pos_of_ne_zero hx1]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 1)]
  · intro SigmaMat epsMu
    have htr₁ : Y₁.toMatrix.trace = 3 / 100 := by simp [Y₁, Matrix.trace]; norm_num
    have htr₂ : Y₂.toMatrix.trace = 101 / 100 := by
      simp [Y₂, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hsqrt2_lt : Real.sqrt 2 < 142 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hL_nn : 0 ≤ prop1LipConst 1 μ Y₁ Y₂ := by
      rw [prop1LipConst_def, hinf, htr₁, htr₂]; positivity
    have hL_lt : prop1LipConst 1 μ Y₁ Y₂ < 3 / 2 := by
      rw [prop1LipConst_def, hinf, htr₁, htr₂]
      have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast]; linarith
    let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let t₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 4]
    have ht₀ : t₀ ∈ {t : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ 1} :=
      fun j ↦ by fin_cases j <;> simp [t₀]
    have ht₁ : t₁ ∈ {t : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ 1} :=
      fun j ↦ by fin_cases j <;> simp [t₁]; norm_num
    have hdist_tt : dist t₀ t₁ = 1 / 4 := by
      rw [dist_eq_norm]
      have hsq : ‖t₀ - t₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [t₀, t₁]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hinner₁_eq : inner ℝ (quadBlockSymm SigmaMat μ epsMu t₀) Y₁ =
        inner ℝ (quadBlockSymm SigmaMat μ epsMu t₁) Y₁ := by
      rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
      simp [Y₁, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
    have hinner₂_diff : inner ℝ (Matrix.SymmFrobenius.outerSelf (t₀ - μ)) Y₂ -
        inner ℝ (Matrix.SymmFrobenius.outerSelf (t₁ - μ)) Y₂ = 7 / 16 := by
      rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
      simp [Y₂, t₀, t₁, μ, Fin.sum_univ_two, Matrix.diagonal]; norm_num
    have hrefute : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, f t₀ - f t₁ = 7 / 16 →
        ¬ LipschitzOnWith (Real.toNNReal (prop1LipConst 1 μ Y₁ Y₂)) f
            {t : EuclideanSpace ℝ (Fin 2) | ∀ j, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ 1} := by
      intro f hdiff hlip; have hd := hlip.dist_le_mul t₀ ht₀ t₁ ht₁
      rw [Real.coe_toNNReal _ hL_nn, hdist_tt, Real.dist_eq, hdiff] at hd; norm_num at hd; linarith
    exact ⟨hrefute (by rw [paperQuadPoly_def, paperQuadPoly_def, hinner₁_eq]; linarith),
      hrefute (by rw [dualQuadPoly_def, dualQuadPoly_def, hinner₁_eq]; linarith)⟩

/-! ### Section 4: Bin-creating covariance matrix -/

/-- Nominal `2 × 2` covariance matrix $\Sigma = \begin{pmatrix} 2 & 1/2 \\ 1/2 & 1 \end{pmatrix}$
for the bin-creating benchmark problem. -/
noncomputable def binSigma : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1

/-- `binSigma` is symmetric (`binSigmaᵀ = binSigma`). -/
theorem isSymm_binSigma : binSigma.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact sum-of-squares Rayleigh identity for `binSigma`:
`v ⬝ᵥ (binSigma *ᵥ v) - ((3 - √2) / 2) * (v ⬝ᵥ v) = ((√2 + 1) / 2) * (v 0 + (√2 - 1) * v 1) ^ 2`. -/
theorem rayleigh_binSigma_sub_eq_sq (v : Fin 2 → ℝ) :
    v ⬝ᵥ (binSigma *ᵥ v) - ((3 - Real.sqrt 2) / 2) * (v ⬝ᵥ v) =
      ((Real.sqrt 2 + 1) / 2) * (v 0 + (Real.sqrt 2 - 1) * v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, binSigma, Matrix.of_apply]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have halg : ∀ s x y : ℝ, x * (2 * x + 1 / 2 * y) + y * (1 / 2 * x + 1 * y) -
      (3 - s) / 2 * (x * x + y * y) - (s + 1) / 2 * (x + (s - 1) * y) ^ 2 =
      -(x * y + (s - 1) / 2 * y ^ 2) * (s ^ 2 - 2) := fun _ _ _ ↦ by ring
  have hz := halg (Real.sqrt 2) (v 0) (v 1); rw [hsq2] at hz; linarith

/-- Sharp spectral lower bound `((3 - √2) / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (binSigma *ᵥ v)` for all
`v : Fin 2 → ℝ`. -/
theorem rayleigh_binSigma_ge (v : Fin 2 → ℝ) :
    ((3 - Real.sqrt 2) / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (binSigma *ᵥ v) := by
  linarith [rayleigh_binSigma_sub_eq_sq v,
    mul_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2 + 1) / 2)
      (sq_nonneg (v 0 + (Real.sqrt 2 - 1) * v 1))]

/-- `binSigma` is strictly positive definite (`binSigma.PosDef`). -/
theorem posDef_binSigma : binSigma.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_binSigma) fun v hv ↦ ?_
  rw [star_trivial]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hvv_pos : 0 < v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_two, ← sq]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
      nlinarith [sq_pos_of_ne_zero hv1]
    · nlinarith [sq_pos_of_ne_zero hv0, sq_nonneg (v 1)]
  exact (mul_pos (by linarith) hvv_pos).trans_le (rayleigh_binSigma_ge v)

/-- Explicit nonzero eigenvector `(1 - √2, 1)` attaining the minimal eigenvalue `(3 - √2) / 2` of
`binSigma`. -/
noncomputable def binSigmaMinEigenvector : Fin 2 → ℝ := ![1 - Real.sqrt 2, 1]

/-- `binSigmaMinEigenvector` is nonzero. -/
theorem binSigmaMinEigenvector_ne_zero : binSigmaMinEigenvector ≠ 0 := by
  intro h0; have h1 := congrFun h0 1; simp [binSigmaMinEigenvector] at h1

/-- `binSigmaMinEigenvector` is an eigenvector of `binSigma` with eigenvalue `(3 - √2) / 2`. -/
theorem mulVec_binSigmaMinEigenvector :
    binSigma *ᵥ binSigmaMinEigenvector = ((3 - Real.sqrt 2) / 2) • binSigmaMinEigenvector := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, binSigma, Matrix.of_apply,
      binSigmaMinEigenvector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    have h0 : ∀ s : ℝ, 2 * (1 - s) + 1 / 2 * 1 - (3 - s) / 2 * (1 - s) = -(s ^ 2 - 2) / 2 :=
      fun _ ↦ by ring
    have hz := h0 (Real.sqrt 2); rw [hsq2] at hz; linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, binSigma, Matrix.of_apply,
      binSigmaMinEigenvector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- Equality in `rayleigh_binSigma_ge` is attained at `binSigmaMinEigenvector`. -/
theorem rayleigh_binSigmaMinEigenvector_eq :
    binSigmaMinEigenvector ⬝ᵥ (binSigma *ᵥ binSigmaMinEigenvector) =
      ((3 - Real.sqrt 2) / 2) * (binSigmaMinEigenvector ⬝ᵥ binSigmaMinEigenvector) := by
  rw [mulVec_binSigmaMinEigenvector, dotProduct_smul, smul_eq_mul]

end Papers.arxiv_2310_05612
