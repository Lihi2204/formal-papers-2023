module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.Basic
public import Papers.arxiv_2303_13171.WienerIntegral
public import PaperLib.Probability.BrownianMotion.Bridge

/-!
# Grid Wiener Evaluations, Piecewise-Frozen Euler Diffusion, and Brownian Bridge Decomposition

This module formalizes the finite-dimensional grid Wiener evaluation vector
$\mathcal{N}_{M, k}(W)$, the piecewise-constant-coefficient truncated Euler diffusion process, its
piecewise-linear conditional expectation given $\mathcal{N}_{M, k}(W)$, and the Brownian bridge
residual identity of Łukasz Stępień, *Adaptive step-size control
for global approximation of SDEs driven by countably dimensional Wiener process*
(`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms:

1. **Grid Wiener information vector (`gridWienerVec`)**: defines
   $\mathcal{N}_{M, k}(W) = (W_m(t_{j+1}))_{m < M, j < k}$ in $\mathbb{R}^{M \times k}$.
2. **Euler diffusion process and conditional interpolant (`gridEulerDiff`, `gridCondEulerDiff`)**:
   defines the truncated Euler diffusion integral with coefficients frozen at grid left endpoints
   and its conditional expectation given $\mathcal{N}_{M, k}(W)$, deriving subinterval expansions
   and increment formulas.
3. **Brownian bridge decomposition (`gridEulerDiff_sub_gridCondEulerDiff_eq_bridge`)**: proves that
   on each subinterval $[t_j, t_{j+1}]$, `gridEulerDiff - gridCondEulerDiff` equals the
   $\sigma^M(t_j)$-weighted sum of coordinate Brownian bridges.

## Main declarations

* `Papers.arxiv_2303_13171.gridWienerVec`,
  `Papers.arxiv_2303_13171.gridWienerVec_def`,
  `Papers.arxiv_2303_13171.gridWienerVec_apply`,
  `Papers.arxiv_2303_13171.gridEulerDiff`,
  `Papers.arxiv_2303_13171.gridEulerDiff_def`,
  `Papers.arxiv_2303_13171.gridCondEulerDiff`,
  `Papers.arxiv_2303_13171.gridCondEulerDiff_def`,
  `Papers.arxiv_2303_13171.gridEulerDiff_eq_sum_of_mem_Icc`,
  `Papers.arxiv_2303_13171.gridEulerDiff_grid_eq_sum`,
  `Papers.arxiv_2303_13171.gridEulerDiff_sub_grid_eq_of_mem_Icc`,
  `Papers.arxiv_2303_13171.gridCondEulerDiff_eq_sum_of_mem_Icc`,
  `Papers.arxiv_2303_13171.gridEulerDiff_sub_gridCondEulerDiff_eq_bridge`,
  `Papers.arxiv_2303_13171.existsUnique_grid_Ioc`,
  `Papers.arxiv_2303_13171.measurable_eval_cylindricalBrownian`,
  `Papers.arxiv_2303_13171.measurable_brownianBridge_eval`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Section 2 and Section 3 (`\mathcal{N}_{M_n, \bar{k}_n}`): `gridWienerVec`, `gridEulerDiff`,
    `gridCondEulerDiff`, `gridEulerDiff_sub_gridCondEulerDiff_eq_bridge`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

section GridEulerBridge

/-- Finite-dimensional grid Wiener evaluation vector
$\mathcal{N}_{M, k}(W) = (W_m(t_{j+1}))_{m < M, j < k}$ in $\mathbb{R}^{M \times k}$. -/
noncomputable def gridWienerVec {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (ω : Ω) : Fin M × Fin k → ℝ :=
  fun p ↦ W p.1.1 (t_grid (p.2.1 + 1)).toNNReal ω

/-- Definitional expansion of `gridWienerVec`. -/
theorem gridWienerVec_def {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (ω : Ω) :
    gridWienerVec W M k t_grid ω = fun p ↦ W p.1.1 (t_grid (p.2.1 + 1)).toNNReal ω := by
  rfl

/-- Coordinate evaluation of `gridWienerVec`. -/
@[simp, grind =]
theorem gridWienerVec_apply {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (ω : Ω) (p : Fin M × Fin k) :
    gridWienerVec W M k t_grid ω p = W p.1.1 (t_grid (p.2.1 + 1)).toNNReal ω := by
  rfl

/-- Piecewise-constant-coefficient truncated Euler diffusion integral on the grid `t_grid`:
on `[t_j, t_{j+1}]`, this equals the prefix grid sum up to `j` plus
`∑ m < M, σ (t_j) m * (W_m(t) - W_m(t_j))`. -/
noncomputable def gridEulerDiff {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (σ : ℝ → SeqL2) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ range k,
    if t_grid (j + 1) ≤ t then
      ∑ m ∈ range M, σ (t_grid j) m *
        (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
    else if t_grid j < t then
      ∑ m ∈ range M, σ (t_grid j) m *
        (W m t.toNNReal ω - W m (t_grid j).toNNReal ω)
    else
      0

/-- Definitional expansion of `gridEulerDiff`. -/
theorem gridEulerDiff_def {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (σ : ℝ → SeqL2) (t : ℝ) (ω : Ω) :
    gridEulerDiff W M k t_grid σ t ω =
      ∑ j ∈ range k,
        if t_grid (j + 1) ≤ t then
          ∑ m ∈ range M, σ (t_grid j) m *
            (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
        else if t_grid j < t then
          ∑ m ∈ range M, σ (t_grid j) m *
            (W m t.toNNReal ω - W m (t_grid j).toNNReal ω)
        else
          0 := by
  rfl

/-- Piecewise-linear conditional expectation of `gridEulerDiff` given `gridWienerVec`, replacing
`W_m(t) - W_m(t_j)` on `[t_j, t_{j+1}]` by
`((t - t_j) / (t_{j+1} - t_j)) * (W_m(t_{j+1}) - W_m(t_j))`. -/
noncomputable def gridCondEulerDiff {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (σ : ℝ → SeqL2) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ range k,
    if t_grid (j + 1) ≤ t then
      ∑ m ∈ range M, σ (t_grid j) m *
        (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
    else if t_grid j < t then
      ∑ m ∈ range M, σ (t_grid j) m *
        (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
          (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω))
    else
      0

/-- Definitional expansion of `gridCondEulerDiff`. -/
theorem gridCondEulerDiff_def {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (t_grid : ℕ → ℝ) (σ : ℝ → SeqL2) (t : ℝ) (ω : Ω) :
    gridCondEulerDiff W M k t_grid σ t ω =
      ∑ j ∈ range k,
        if t_grid (j + 1) ≤ t then
          ∑ m ∈ range M, σ (t_grid j) m *
            (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
        else if t_grid j < t then
          ∑ m ∈ range M, σ (t_grid j) m *
            (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
              (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω))
        else
          0 := by
  rfl

/-- Explicit subinterval expansion of `gridEulerDiff` for `t ∈ [t_grid j, t_grid (j + 1)]`. -/
theorem gridEulerDiff_eq_sum_of_mem_Icc {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    {t_grid : ℕ → ℝ} (ht_strict : StrictMonoOn t_grid (Set.Iic k))
    (σ : ℝ → SeqL2) {j : ℕ} (hj : j < k) {t : ℝ}
    (ht : t ∈ Icc (t_grid j) (t_grid (j + 1))) (ω : Ω) :
    gridEulerDiff W M k t_grid σ t ω =
      (∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
        (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)) +
      ∑ m ∈ range M, σ (t_grid j) m *
        (W m t.toNNReal ω - W m (t_grid j).toNNReal ω) := by
  rw [gridEulerDiff_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj),
    Finset.sum_range_succ]
  have hprefix : ∑ i ∈ range j,
      (if t_grid (i + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)
      else if t_grid i < t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m t.toNNReal ω - W m (t_grid i).toNNReal ω)
      else 0) =
      ∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
        (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := mem_range.mp hi
    have hle : t_grid (i + 1) ≤ t :=
      (ht_strict.monotoneOn (Nat.succ_le_of_lt (hij.trans hj)) hj.le
        (Nat.succ_le_of_lt hij)).trans ht.1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  have hcur :
      (if t_grid (j + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
      else if t_grid j < t then
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m t.toNNReal ω - W m (t_grid j).toNNReal ω)
      else 0) =
      ∑ m ∈ range M, σ (t_grid j) m *
        (W m t.toNNReal ω - W m (t_grid j).toNNReal ω) := by
    rcases lt_or_eq_of_le ht.2 with hlt_top | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt_top (not_lt.mpr h)]
      rcases lt_or_eq_of_le ht.1 with hgt_bot | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt_bot h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
        simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have htail : ∑ i ∈ Finset.Ico (j + 1) k,
      (if t_grid (i + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)
      else if t_grid i < t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m t.toNNReal ω - W m (t_grid i).toNNReal ω)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hti : t ≤ t_grid i :=
      ht.2.trans (ht_strict.monotoneOn (Nat.succ_le_of_lt hj) hi.2.le hi.1)
    have hti1 : t < t_grid (i + 1) :=
      hti.trans_lt (ht_strict hi.2.le (Nat.succ_le_of_lt hi.2) (Nat.lt_succ_self i))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hti1 (not_lt.mpr h),
      ite_eq_right_iff.mpr fun h ↦ absurd hti (not_le.mpr h)]
  rw [hprefix, hcur, htail, add_zero]

/-- Grid-node expansion of `gridEulerDiff` for any `j ≤ k`. -/
theorem gridEulerDiff_grid_eq_sum {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    (hk : 0 < k) {t_grid : ℕ → ℝ} (ht_strict : StrictMonoOn t_grid (Set.Iic k))
    (σ : ℝ → SeqL2) {j : ℕ} (hj : j ≤ k) (ω : Ω) :
    gridEulerDiff W M k t_grid σ (t_grid j) ω =
      ∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
        (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω) := by
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · have hmem : t_grid j ∈ Icc (t_grid j) (t_grid (j + 1)) :=
      ⟨le_rfl, ht_strict.monotoneOn hlt.le (Nat.succ_le_of_lt hlt) (Nat.le_succ j)⟩
    rw [gridEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ hlt hmem ω]
    simp
  · subst heq
    let j' := j - 1
    have hj'_lt : j' < j := by omega
    have hj'_succ : j' + 1 = j := by omega
    have hmem : t_grid j ∈ Icc (t_grid j') (t_grid (j' + 1)) := by
      rw [hj'_succ]
      exact ⟨ht_strict.monotoneOn hj'_lt.le (Set.mem_Iic.mpr le_rfl) (by omega), le_rfl⟩
    rw [gridEulerDiff_eq_sum_of_mem_Icc W M j ht_strict σ hj'_lt hmem ω, ← hj'_succ,
      Finset.sum_range_succ]

/-- Subinterval increment identity for `gridEulerDiff` when `j < k` and
`t ∈ [t_grid j, t_grid (j + 1)]`. -/
theorem gridEulerDiff_sub_grid_eq_of_mem_Icc {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    {t_grid : ℕ → ℝ} (ht_strict : StrictMonoOn t_grid (Set.Iic k))
    (σ : ℝ → SeqL2) {j : ℕ} (hj : j < k) {t : ℝ}
    (ht : t ∈ Icc (t_grid j) (t_grid (j + 1))) (ω : Ω) :
    gridEulerDiff W M k t_grid σ t ω - gridEulerDiff W M k t_grid σ (t_grid j) ω =
      ∑ m ∈ range M, σ (t_grid j) m * (W m t.toNNReal ω - W m (t_grid j).toNNReal ω) := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  rw [gridEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ hj ht ω,
    gridEulerDiff_grid_eq_sum W M k hk ht_strict σ hj.le ω, add_sub_cancel_left]

/-- Explicit subinterval expansion of `gridCondEulerDiff` for `t ∈ [t_grid j, t_grid (j + 1)]`. -/
theorem gridCondEulerDiff_eq_sum_of_mem_Icc {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ)
    {t_grid : ℕ → ℝ} (ht_strict : StrictMonoOn t_grid (Set.Iic k))
    (σ : ℝ → SeqL2) {j : ℕ} (hj : j < k) {t : ℝ}
    (ht : t ∈ Icc (t_grid j) (t_grid (j + 1))) (ω : Ω) :
    gridCondEulerDiff W M k t_grid σ t ω =
      (∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
        (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)) +
      ∑ m ∈ range M, σ (t_grid j) m *
        (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
          (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)) := by
  rw [gridCondEulerDiff_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj),
    Finset.sum_range_succ]
  have hprefix : ∑ i ∈ range j,
      (if t_grid (i + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)
      else if t_grid i < t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (((t - t_grid i) / (t_grid (i + 1) - t_grid i)) *
            (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω))
      else 0) =
      ∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
        (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := mem_range.mp hi
    have hle : t_grid (i + 1) ≤ t :=
      (ht_strict.monotoneOn (Nat.succ_le_of_lt (hij.trans hj)) hj.le
        (Nat.succ_le_of_lt hij)).trans ht.1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  have hcur :
      (if t_grid (j + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)
      else if t_grid j < t then
        ∑ m ∈ range M, σ (t_grid j) m *
          (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
            (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω))
      else 0) =
      ∑ m ∈ range M, σ (t_grid j) m *
        (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
          (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)) := by
    have hdt_ne : t_grid (j + 1) - t_grid j ≠ 0 :=
      sub_ne_zero.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j)).ne'
    rcases lt_or_eq_of_le ht.2 with hlt_top | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt_top (not_lt.mpr h)]
      rcases lt_or_eq_of_le ht.1 with hgt_bot | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt_bot h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
        simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [div_self hdt_ne, one_mul]
  have htail : ∑ i ∈ Finset.Ico (j + 1) k,
      (if t_grid (i + 1) ≤ t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω)
      else if t_grid i < t then
        ∑ m ∈ range M, σ (t_grid i) m *
          (((t - t_grid i) / (t_grid (i + 1) - t_grid i)) *
            (W m (t_grid (i + 1)).toNNReal ω - W m (t_grid i).toNNReal ω))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hti : t ≤ t_grid i :=
      ht.2.trans (ht_strict.monotoneOn (Nat.succ_le_of_lt hj) hi.2.le hi.1)
    have hti1 : t < t_grid (i + 1) :=
      hti.trans_lt (ht_strict hi.2.le (Nat.succ_le_of_lt hi.2) (Nat.lt_succ_self i))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hti1 (not_lt.mpr h),
      ite_eq_right_iff.mpr fun h ↦ absurd hti (not_le.mpr h)]
  rw [hprefix, hcur, htail, add_zero]

/-- **Brownian bridge decomposition on `[t_j, t_{j+1}]`**: the residual
`gridEulerDiff - gridCondEulerDiff` equals the `σ^M(t_j)`-weighted sum of independent shifted
Brownian bridges `brownianBridge (t_{j+1} - t_j) (s ↦ W_m(t_j + s) - W_m(t_j)) (t - t_j)`. -/
theorem gridEulerDiff_sub_gridCondEulerDiff_eq_bridge {Ω : Type*}
    (W : ℕ → ℝ≥0 → Ω → ℝ) (M k : ℕ) {t_grid : ℕ → ℝ}
    (ht0 : 0 ≤ t_grid 0) (ht_strict : StrictMonoOn t_grid (Set.Iic k))
    (σ : ℝ → SeqL2) {j : ℕ} (hj : j < k) {t : ℝ}
    (ht : t ∈ Icc (t_grid j) (t_grid (j + 1))) (ω : Ω) :
    gridEulerDiff W M k t_grid σ t ω - gridCondEulerDiff W M k t_grid σ t ω =
      ∑ m ∈ range M, σ (t_grid j) m *
        brownianBridge
          (⟨t_grid (j + 1) - t_grid j,
            sub_nonneg.mpr
              (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))⟩ : ℝ≥0)
          (fun s ω' ↦ W m ((t_grid j).toNNReal + s) ω' - W m (t_grid j).toNNReal ω')
          (t - t_grid j).toNNReal ω := by
  have hdt_pos : 0 < t_grid (j + 1) - t_grid j :=
    sub_pos.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j))
  let h_j : ℝ≥0 := ⟨t_grid (j + 1) - t_grid j, hdt_pos.le⟩
  have ht_ge0 : 0 ≤ t_grid j :=
    ht0.trans (ht_strict.monotoneOn (Nat.zero_le k) hj.le (Nat.zero_le j))
  have hts_nn : 0 ≤ t - t_grid j := sub_nonneg.mpr ht.1
  have hs_le_h : (t - t_grid j).toNNReal ≤ h_j := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hts_nn]
    exact sub_le_sub_right ht.2 _
  have h_add_s : (t_grid j).toNNReal + (t - t_grid j).toNNReal = t.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ ht_ge0, Real.coe_toNNReal _ hts_nn,
      Real.coe_toNNReal _ (ht_ge0.trans ht.1)]
    ring
  have h_add_h : (t_grid j).toNNReal + h_j = (t_grid (j + 1)).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ ht_ge0,
      Real.coe_toNNReal _ (ht_ge0.trans (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj)
        (Nat.le_succ j)))]
    change t_grid j + (t_grid (j + 1) - t_grid j) = t_grid (j + 1)
    ring
  rw [gridEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ hj ht ω,
    gridCondEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ hj ht ω,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change σ (t_grid j) m * (W m t.toNNReal ω - W m (t_grid j).toNNReal ω) -
      σ (t_grid j) m * (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
        (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)) =
    σ (t_grid j) m * brownianBridge h_j
      (fun s ω' ↦ W m ((t_grid j).toNNReal + s) ω' - W m (t_grid j).toNNReal ω')
      (t - t_grid j).toNNReal ω
  have hh_pos : 0 < h_j := NNReal.coe_pos.mp (show 0 < (h_j : ℝ) from hdt_pos)
  rw [brownianBridge_of_le hh_pos hs_le_h, Real.coe_toNNReal _ hts_nn, h_add_s, h_add_h]
  change σ (t_grid j) m * (W m t.toNNReal ω - W m (t_grid j).toNNReal ω) -
      σ (t_grid j) m * (((t - t_grid j) / (t_grid (j + 1) - t_grid j)) *
        (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω)) =
    σ (t_grid j) m * ((W m t.toNNReal ω - W m (t_grid j).toNNReal ω) -
      (t - t_grid j) / (t_grid (j + 1) - t_grid j) *
        (W m (t_grid (j + 1)).toNNReal ω - W m (t_grid j).toNNReal ω))
  ring

/-- Every `t ∈ (t_grid 0, t_grid k]` lies in a unique half-open subinterval
`(t_grid j₀, t_grid (j₀ + 1)]` with `j₀ < k`. -/
theorem existsUnique_grid_Ioc {k : ℕ} {t_grid : ℕ → ℝ}
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) {t : ℝ}
    (ht : t ∈ Ioc (t_grid 0) (t_grid k)) :
    ∃ j₀ ∈ range k, t ∈ Ioc (t_grid j₀) (t_grid (j₀ + 1)) ∧
      ∀ j ∈ range k, j ≠ j₀ → t ∉ Ioc (t_grid j) (t_grid (j + 1)) := by
  have hex : ∃ j ∈ range k, t ∈ Ioc (t_grid j) (t_grid (j + 1)) := by
    by_contra hnone
    push Not at hnone
    have hle_all : ∀ j ≤ k, t_grid j < t := by
      intro j
      induction j with
      | zero => intro _; exact ht.1
      | succ j ih =>
        intro hj
        have h1 := ih (Nat.le_of_succ_le hj)
        have h2 := hnone j (mem_range.mpr (Nat.lt_of_succ_le hj))
        by_contra hle
        push Not at hle
        exact h2 ⟨h1, hle⟩
    exact not_lt_of_ge ht.2 (hle_all k le_rfl)
  obtain ⟨j₀, hj₀_mem, hj₀_in⟩ := hex
  refine ⟨j₀, hj₀_mem, hj₀_in, fun j hj hjj₀ hj_in ↦ ?_⟩
  rcases lt_trichotomy j j₀ with hlt | rfl | hgt
  · have hle : t_grid (j + 1) ≤ t_grid j₀ :=
      ht_strict.monotoneOn (Nat.succ_le_of_lt (mem_range.mp hj))
        (mem_range.mp hj₀_mem).le (Nat.succ_le_of_lt hlt)
    linarith [hj_in.2, hj₀_in.1]
  · exact absurd rfl hjj₀
  · have hle : t_grid (j₀ + 1) ≤ t_grid j :=
      ht_strict.monotoneOn (Nat.succ_le_of_lt (mem_range.mp hj₀_mem))
        (mem_range.mp hj).le (Nat.succ_le_of_lt hgt)
    linarith [hj_in.1, hj₀_in.2]

/-- Ambient measurability of coordinate evaluations `W m t` of a normal cylindrical Brownian
motion. -/
theorem measurable_eval_cylindricalBrownian {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (m : κ) (t : ℝ≥0) :
    Measurable (W m t) :=
  (hW.isCylindricalPreBrownian.adapted m t).mono (ℱ.le t) le_rfl

/-- Ambient measurability of `brownianBridge T W t` whenever `W u` is measurable for all `u`. -/
theorem measurable_brownianBridge_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW_meas : ∀ u, Measurable (W u)) (T t : ℝ≥0) :
    Measurable (brownianBridge T W t) := by
  by_cases ht : t < T
  · have heq : brownianBridge T W t = fun ω ↦ W t ω - (t : ℝ) / (T : ℝ) * W T ω :=
      funext (brownianBridge_of_lt ht W)
    rw [heq]
    exact (hW_meas t).sub ((hW_meas T).const_mul _)
  · have heq : brownianBridge T W t = fun _ ↦ (0 : ℝ) :=
      funext (brownianBridge_of_ge (le_of_not_gt ht) W)
    rw [heq]
    exact measurable_const

end GridEulerBridge

end Papers.arxiv_2303_13171
