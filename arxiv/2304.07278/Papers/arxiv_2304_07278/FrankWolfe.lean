module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.LogDesign

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Frank–Wolfe Exploration Subroutines, Iteration Complexity, and Lower Sample Thresholds

This module formalizes the Frank–Wolfe reward-agnostic exploration subroutines, iteration
complexity bounds, and active-triple lower sample thresholds from `arXiv:2304.07278`,
building on the regularized log-design functionals in `Papers.arxiv_2304_07278.LogDesign`:

1. **Step-size algebra and log-superadditivity**:
   `Papers.arxiv_2304_07278.frankWolfeStepSize`, its
   exact half-open interval `[1 / (2 D - 1), 1 / D)`, finite-sum log-superadditivity
   `fin_sum_log_one_add_mul_sub_one_ge`, the `9 / 100` endpoint bounds
   `nine_div_hundred_le_log_two_add_mul_log` and
   `nine_div_hundred_le_log_three_sub_inv_add_mul_log`, and concave interpolation on
   `[1 / (2 x - 1), 1 / x]`.
2. **Executable Frank–Wolfe subroutine and general iteration complexity**:
   `Papers.arxiv_2304_07278.frankWolfeGreedyPolicy`, `Papers.arxiv_2304_07278.frankWolfeMixPMF`,
   `Papers.arxiv_2304_07278.IsFrankWolfeStopped`, `Papers.arxiv_2304_07278.frankWolfeStep`,
   `Papers.arxiv_2304_07278.frankWolfeState`, `Papers.arxiv_2304_07278.frankWolfeRun`,
   concave per-iteration
   progress `≥ 9 / 100`, and termination within
   `⌊(100 / 9) * |ℐ| * (Real.log (1 / ε) + Real.log (ε + M / |ℐ|))⌋₊` steps.
3. **Concrete MDP exploration subroutines (Algorithms 2 & 3)**: step-wise (`algSubroutineStep`,
   `algSubroutineStepTmax`) and full-horizon (`algSubroutineBehavior`,
   `algSubroutineBehaviorTmax`) subroutines with guaranteed termination and both `g ≤ 2 |ℐ|` and
   `δf ≤ 2 |ℐ|` near-optimality bounds.
4. **Lower sample count thresholds and nontrivial witnesses**: `lowerSampleBoundReal`,
   `lowerSampleBoundNat`, the active-triple cardinality bound `≤ K * H / 4`, minimum episode-count
   thresholds `9 ≤ K` and `12 ≤ K`, and `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

- `Papers.arxiv_2304_07278.frankWolfeStepSize`,
  `Papers.arxiv_2304_07278.frankWolfeStepSize_mem_Ico`,
  `Papers.arxiv_2304_07278.fin_sum_log_one_add_mul_sub_one_ge`,
  `Papers.arxiv_2304_07278.nine_div_hundred_le_log_two_add_mul_log`,
  `Papers.arxiv_2304_07278.nine_div_hundred_le_log_three_sub_inv_add_mul_log`,
  `Papers.arxiv_2304_07278.nine_div_hundred_le_log_one_add_mul_add_mul_log`.
- `Papers.arxiv_2304_07278.frankWolfeGreedyPolicy`, `Papers.arxiv_2304_07278.frankWolfeMixPMF`,
  `Papers.arxiv_2304_07278.IsFrankWolfeStopped`, `Papers.arxiv_2304_07278.frankWolfeStep`,
  `Papers.arxiv_2304_07278.frankWolfeState`, `Papers.arxiv_2304_07278.frankWolfeRun`,
  `Papers.arxiv_2304_07278.nine_div_hundred_le_logDesignObjPMF_frankWolfeStep_sub`,
  `Papers.arxiv_2304_07278.exists_le_isFrankWolfeStopped_frankWolfeState`,
  `Papers.arxiv_2304_07278.isFrankWolfeStopped_frankWolfeRun`.
- `Papers.arxiv_2304_07278.algSubroutineStepTmax`, `Papers.arxiv_2304_07278.algSubroutineStep`,
  `Papers.arxiv_2304_07278.algSubroutineStep_terminates`,
  `Papers.arxiv_2304_07278.algSubroutineStep_ratio_le`,
  `Papers.arxiv_2304_07278.algSubroutineStep_firstVar_le`,
  `Papers.arxiv_2304_07278.algSubroutineBehaviorTmax`,
  `Papers.arxiv_2304_07278.algSubroutineBehavior`,
  `Papers.arxiv_2304_07278.algSubroutineBehavior_terminates`,
  `Papers.arxiv_2304_07278.algSubroutineBehavior_ratio_le`,
  `Papers.arxiv_2304_07278.algSubroutineBehavior_firstVar_le`.
- `Papers.arxiv_2304_07278.lowerSampleBoundReal`, `Papers.arxiv_2304_07278.lowerSampleBoundNat`,
  `Papers.arxiv_2304_07278.card_activeTriples_le`,
  `Papers.arxiv_2304_07278.card_activeTriples_le_mul`,
  `Papers.arxiv_2304_07278.nine_le_of_lowerSampleBoundReal_pos`,
  `Papers.arxiv_2304_07278.twelve_le_of_one_le_lowerSampleBoundNat`,
  `Papers.arxiv_2304_07278.exists_nontrivial_isFrankWolfeStopped_and_not`,
  `Papers.arxiv_2304_07278.exists_nontrivial_lowerSampleBoundNat_witness`.

## Source correspondence

Source files in `arXiv:2304.07278v2`:

- `algorithm.tex` (Section 3.2 learning rate, Algorithm 2,
  Lemma 1): `frankWolfeStepSize`, `IsFrankWolfeStopped`,
  `frankWolfeRun`, `algSubroutineStep`, `algSubroutineStep_terminates`, `algSubroutineBehavior`,
  `algSubroutineBehavior_terminates`.
- `proof-iteration-complexity.tex`:
  `frankWolfeStepSize_mem_Ico`, `fin_sum_log_one_add_mul_sub_one_ge`,
  `nine_div_hundred_le_log_two_add_mul_log`, `nine_div_hundred_le_log_three_sub_inv_add_mul_log`,
  `nine_div_hundred_le_logDesignObjPMF_frankWolfeStep_sub`,
  `exists_le_isFrankWolfeStopped_frankWolfeState`.
- `analysis.tex`: `algSubroutineStep_ratio_le`,
  `algSubroutineStep_firstVar_le`, `algSubroutineBehavior_ratio_le`,
  `algSubroutineBehavior_firstVar_le`.
- `algorithm.tex`: `lowerSampleBoundReal`, `lowerSampleBoundNat`,
  `card_activeTriples_le`, `card_activeTriples_le_mul`, `nine_le_of_lowerSampleBoundReal_pos`,
  `twelve_le_of_one_le_lowerSampleBoundNat`.

## Formalization Notes

None (note that `analysis.tex` line 82 writes equality between the unshifted first variation and
`g`, whereas `δf(μ)(π) ≤ g(π, dHat, μ) ≤ 2 H S A` holds with inequality; both `g ≤ 2 |ℐ|` and the
implied `δf ≤ 2 |ℐ|` bound are proved here).
-/

public section

open Finset PaperLib.Optimization.SimplexMixture
open scoped BigOperators

open ProbabilityTheory

namespace Papers.arxiv_2304_07278

/-! ### 1. Frank–Wolfe step-size algebra, log-superadditivity, and `9 / 100` bounds -/

section FrankWolfeInequalities

/-- Adaptive Frank–Wolfe step size `((1 / D) * g - 1) / (g - 1)`. -/
noncomputable def frankWolfeStepSize (D : ℕ) (g : ℝ) : ℝ :=
  ((1 / (D : ℝ)) * g - 1) / (g - 1)

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeStepSize`. -/
lemma frankWolfeStepSize_def (D : ℕ) (g : ℝ) :
    frankWolfeStepSize D g = ((1 / (D : ℝ)) * g - 1) / (g - 1) := by
  rfl

@[simp, grind =]
lemma frankWolfeStepSize_natCast {D : ℕ} (hD : D ≠ 0) :
    frankWolfeStepSize D (D : ℝ) = 0 := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [frankWolfeStepSize_def, one_div, inv_mul_cancel₀ hD', sub_self, zero_div]

/-- Lower bound `1 / (2 * D - 1) ≤ frankWolfeStepSize D g` when `2 ≤ D` and `2 * D ≤ g`. -/
theorem one_div_two_mul_sub_one_le_frankWolfeStepSize {D : ℕ} {g : ℝ}
    (hD : 2 ≤ D) (hg : 2 * (D : ℝ) ≤ g) :
    1 / (2 * (D : ℝ) - 1) ≤ frankWolfeStepSize D g := by
  have hDr : (2 : ℝ) ≤ D := Nat.ofNat_le_cast.mpr hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have h2D1 : 0 < 2 * (D : ℝ) - 1 := by linarith
  have hg1 : 0 < g - 1 := by linarith
  rw [frankWolfeStepSize_def, div_le_div_iff₀ h2D1 hg1]
  have hsub : 0 ≤ (g - 2 * (D : ℝ)) * (1 - 1 / (D : ℝ)) := by
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_one hD_pos]
    linarith
  have hident : ((1 / (D : ℝ)) * g - 1) * (2 * (D : ℝ) - 1) - 1 * (g - 1) =
      (g - 2 * (D : ℝ)) * (1 - 1 / (D : ℝ)) := by
    field_simp [hD_pos.ne']
    ring
  linarith

/-- Strict upper bound `frankWolfeStepSize D g < 1 / D` when `2 ≤ D` and `2 * D ≤ g`. -/
theorem frankWolfeStepSize_lt_one_div {D : ℕ} {g : ℝ}
    (hD : 2 ≤ D) (hg : 2 * (D : ℝ) ≤ g) :
    frankWolfeStepSize D g < 1 / (D : ℝ) := by
  have hDr : (2 : ℝ) ≤ D := Nat.ofNat_le_cast.mpr hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have hg1 : 0 < g - 1 := by linarith
  rw [frankWolfeStepSize_def, div_lt_div_iff₀ hg1 hD_pos]
  have hlhs : ((1 / (D : ℝ)) * g - 1) * (D : ℝ) = g - (D : ℝ) := by
    field_simp [hD_pos.ne']
  linarith

/-- Exact half-open interval containment `frankWolfeStepSize D g ∈ [1 / (2 * D - 1), 1 / D)` when
`2 ≤ D` and `2 * D ≤ g`. -/
theorem frankWolfeStepSize_mem_Ico {D : ℕ} {g : ℝ}
    (hD : 2 ≤ D) (hg : 2 * (D : ℝ) ≤ g) :
    frankWolfeStepSize D g ∈ Set.Ico (1 / (2 * (D : ℝ) - 1)) (1 / (D : ℝ)) :=
  ⟨one_div_two_mul_sub_one_le_frankWolfeStepSize hD hg, frankWolfeStepSize_lt_one_div hD hg⟩

/-- Strict unit-interval containment `0 < frankWolfeStepSize D g ∧ frankWolfeStepSize D g < 1` when
`2 ≤ D` and `2 * D ≤ g`. -/
theorem frankWolfeStepSize_mem_Ioo {D : ℕ} {g : ℝ}
    (hD : 2 ≤ D) (hg : 2 * (D : ℝ) ≤ g) :
    frankWolfeStepSize D g ∈ Set.Ioo 0 1 := by
  have hDr : (2 : ℝ) ≤ D := Nat.ofNat_le_cast.mpr hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have h2D1_pos : (0 : ℝ) < 2 * (D : ℝ) - 1 := by linarith
  have hlo := one_div_two_mul_sub_one_le_frankWolfeStepSize hD hg
  have hhi := frankWolfeStepSize_lt_one_div hD hg
  refine ⟨lt_of_lt_of_le (one_div_pos.mpr h2D1_pos) hlo, hhi.trans ((div_lt_one hD_pos).mpr ?_)⟩
  linarith

private lemma log_add_sub_one_two_le {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + α * (a + b - 1)) + Real.log (1 - α) ≤
      Real.log (1 + α * (a - 1)) + Real.log (1 + α * (b - 1)) := by
  have h1α : 0 < 1 - α := by linarith
  have ha' : 0 < 1 + α * (a - 1) := by nlinarith
  have hb' : 0 < 1 + α * (b - 1) := by nlinarith
  have hab' : 0 < 1 + α * (a + b - 1) := by nlinarith
  rw [← Real.log_mul hab'.ne' h1α.ne', ← Real.log_mul ha'.ne' hb'.ne']
  refine Real.log_le_log (mul_pos hab' h1α) ?_
  nlinarith [mul_nonneg ha hb, sq_nonneg α]

/-- **Log-superadditivity on nonempty finite sets**: for `0 < α < 1` and nonnegative `x i` on a
nonempty finset `s`,
`Real.log (1 + α * ((∑ i ∈ s, x i) - 1)) + (s.card - 1) * Real.log (1 - α) ≤
  ∑ i ∈ s, Real.log (1 + α * (x i - 1))`. -/
theorem log_sum_sub_one_add_mul_log_le_sum_log {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    Real.log (1 + α * ((∑ i ∈ s, x i) - 1)) + ((s.card : ℝ) - 1) * Real.log (1 - α) ≤
      ∑ i ∈ s, Real.log (1 + α * (x i - 1)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    have hxa : 0 ≤ x a := hx a (Finset.mem_cons_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    have hsum_t : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg hxt
    have hstep := ih hxt
    have htwo := log_add_sub_one_two_le hα0 hα1 hxa hsum_t
    linarith

/-- **Log-superadditivity over `Fin n`** (`1 ≤ n`, `0 < α < 1`, `∀ k, 0 ≤ x k`):
`Real.log (1 + α * ((∑ k : Fin n, x k) - 1)) + (n - 1) * Real.log (1 - α) ≤
  ∑ k : Fin n, Real.log (1 + α * (x k - 1))`. -/
theorem fin_sum_log_one_add_mul_sub_one_ge {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    Real.log (1 + α * ((∑ k : Fin n, x k) - 1)) + ((n : ℝ) - 1) * Real.log (1 - α) ≤
      ∑ k : Fin n, Real.log (1 + α * (x k - 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using log_sum_sub_one_add_mul_log_le_sum_log (s := (Finset.univ : Finset (Fin n)))
    Finset.univ_nonempty hα0 hα1 fun k _ ↦ hx k

/-- Analytical left-endpoint bound: for every real `x ≥ 2`,
`9 / 100 ≤ Real.log 2 + (x - 1) * Real.log (1 - 1 / (2 * x - 1))`. -/
theorem nine_div_hundred_le_log_two_add_mul_log {x : ℝ} (hx : 2 ≤ x) :
    9 / 100 ≤ Real.log 2 + (x - 1) * Real.log (1 - 1 / (2 * x - 1)) := by
  have hx1 : 0 < x - 1 := by linarith
  have h2x1 : 0 < 2 * x - 1 := by linarith
  have hy_eq : 1 - 1 / (2 * x - 1) = (2 * x - 2) / (2 * x - 1) := by
    field_simp [h2x1.ne']
    ring
  have hy_pos : 0 < (2 * x - 2) / (2 * x - 1) := div_pos (by linarith) h2x1
  have hlog := Real.one_sub_inv_le_log_of_pos hy_pos
  have hmul : -1 / 2 ≤ (x - 1) * Real.log (1 - 1 / (2 * x - 1)) := by
    rw [hy_eq]
    have hcalc : (x - 1) * (1 - ((2 * x - 2) / (2 * x - 1))⁻¹) = -1 / 2 := by
      have h2x2 : 2 * x - 2 ≠ 0 := by linarith
      field_simp [h2x1.ne', h2x2]
      ring
    calc
      -1 / 2 = (x - 1) * (1 - ((2 * x - 2) / (2 * x - 1))⁻¹) := hcalc.symm
      _ ≤ (x - 1) * Real.log ((2 * x - 2) / (2 * x - 1)) :=
          mul_le_mul_of_nonneg_left hlog hx1.le
  linarith [Real.log_two_gt_d9]

/-- Analytical right-endpoint bound: for every real `x ≥ 2`,
`9 / 100 ≤ Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - 1 / x)`. -/
theorem nine_div_hundred_le_log_three_sub_inv_add_mul_log {x : ℝ} (hx : 2 ≤ x) :
    9 / 100 ≤ Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - 1 / x) := by
  have hx_pos : 0 < x := by linarith
  let u : ℝ := 1 / x
  have hu_pos : 0 < u := one_div_pos.mpr hx_pos
  have hu_half : u ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hx
  have hu_abs : |u| < 1 := by rw [abs_of_pos hu_pos]; linarith
  have h1u : 0 < 1 - u := by linarith
  have h3u : 5 / 2 ≤ 3 - u := by linarith
  have h3u_pos : 0 < 3 - u := by linarith
  have htaylor := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hu_abs 3)).1
  rw [abs_of_pos hu_pos] at htaylor
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, pow_one] at htaylor
  have hlog1u : -(u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / (1 - u)) ≤ Real.log (1 - u) := by
    linarith
  have hx1_eq : x - 1 = (1 - u) / u := by
    simp only [u]
    field_simp [hx_pos.ne']
  have hterm2 : -1 + u / 2 + u ^ 2 / 6 - 2 * u ^ 3 / 3 ≤ (x - 1) * Real.log (1 - u) := by
    rw [hx1_eq]
    have hpoly : ((1 - u) / u) * (-(u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / (1 - u))) =
        -1 + u / 2 + u ^ 2 / 6 - 2 * u ^ 3 / 3 := by
      field_simp [hu_pos.ne', h1u.ne']
      ring
    calc
      -1 + u / 2 + u ^ 2 / 6 - 2 * u ^ 3 / 3
          = ((1 - u) / u) * (-(u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / (1 - u))) := hpoly.symm
      _ ≤ ((1 - u) / u) * Real.log (1 - u) :=
          mul_le_mul_of_nonneg_left hlog1u (div_nonneg h1u.le hu_pos.le)
  have hlog3u : Real.log 3 - 2 * u / 5 ≤ Real.log (3 - u) := by
    have hsplit : 3 - u = 3 * ((3 - u) / 3) := by ring
    have hq_pos : 0 < (3 - u) / 3 := div_pos h3u_pos (by norm_num)
    have h1 := Real.one_sub_inv_le_log_of_pos hq_pos
    have hinv : 1 - ((3 - u) / 3)⁻¹ = -(u / (3 - u)) := by
      field_simp [h3u_pos.ne']
      ring
    have hdiv : u / (3 - u) ≤ 2 * u / 5 := by
      rw [div_le_div_iff₀ h3u_pos (by norm_num)]
      nlinarith
    rw [hsplit, Real.log_mul (by norm_num) hq_pos.ne']
    linarith
  have hrem_nn : 0 ≤ u / 10 + u ^ 2 / 6 - 2 * u ^ 3 / 3 := by
    have h12u : 0 ≤ 1 - 2 * u := by linarith
    nlinarith [mul_nonneg hu_pos.le h12u, mul_nonneg (sq_nonneg u) h12u]
  change 9 / 100 ≤ Real.log (3 - u) + (x - 1) * Real.log (1 - u)
  linarith [Real.log_three_gt_d9]

/-- Concavity endpoint bound for
`α ↦ Real.log (1 + α * (2 * x - 1)) + (x - 1) * Real.log (1 - α)` across
`[1 / (2 * x - 1), 1 / x]` for `x ≥ 2`. -/
theorem min_endpoint_le_log_one_add_mul_add_mul_log {x α : ℝ} (hx : 2 ≤ x)
    (hα_lo : 1 / (2 * x - 1) ≤ α) (hα_hi : α ≤ 1 / x) :
    min (Real.log 2 + (x - 1) * Real.log (1 - 1 / (2 * x - 1)))
        (Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - 1 / x)) ≤
      Real.log (1 + α * (2 * x - 1)) + (x - 1) * Real.log (1 - α) := by
  let α₀ : ℝ := 1 / (2 * x - 1)
  let α₁ : ℝ := 1 / x
  have hx_pos : 0 < x := by linarith
  have h2x1 : 0 < 2 * x - 1 := by linarith
  have hlt : α₀ < α₁ := by
    simp only [α₀, α₁]
    rw [one_div_lt_one_div h2x1 hx_pos]
    linarith
  let θ : ℝ := (α - α₀) / (α₁ - α₀)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hα_lo) (sub_nonneg.mpr hlt.le)
  have hθ1 : 0 ≤ 1 - θ := by
    have hle : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hα_hi α₀)
    linarith
  have hcomb : (1 - θ) * α₀ + θ * α₁ = α := by
    simp only [θ]
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  have hconc := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
  have ha₀ : (0 : ℝ) < 2 := zero_lt_two
  have ha₁ : 0 < 3 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hx
    linarith
  have hlogA := hconc.2 ha₀ ha₁ hθ1 hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hlogA
  have hA_arg : (1 - θ) * 2 + θ * (3 - 1 / x) = 1 + α * (2 * x - 1) := by
    have h₀ : 1 + α₀ * (2 * x - 1) = 2 := by
      simp only [α₀]; field_simp [h2x1.ne']; ring
    have h₁ : 1 + α₁ * (2 * x - 1) = 3 - 1 / x := by
      simp only [α₁]; field_simp [hx_pos.ne']; ring
    calc
      (1 - θ) * 2 + θ * (3 - 1 / x)
          = (1 - θ) * (1 + α₀ * (2 * x - 1)) + θ * (1 + α₁ * (2 * x - 1)) := by rw [h₀, h₁]
      _ = (1 - θ + θ) * 1 + ((1 - θ) * α₀ + θ * α₁) * (2 * x - 1) := by ring
      _ = 1 + α * (2 * x - 1) := by rw [sub_add_cancel, one_mul, hcomb]
  rw [hA_arg] at hlogA
  have hb₀ : 0 < 1 - α₀ := by
    have : α₀ < 1 := (div_lt_one h2x1).mpr (by linarith)
    linarith
  have hb₁ : 0 < 1 - α₁ := by
    have : α₁ < 1 := (div_lt_one hx_pos).mpr (by linarith)
    linarith
  have hlogB := hconc.2 hb₀ hb₁ hθ1 hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hlogB
  have hB_arg : (1 - θ) * (1 - α₀) + θ * (1 - α₁) = 1 - α := by
    calc
      (1 - θ) * (1 - α₀) + θ * (1 - α₁) = (1 - θ + θ) - ((1 - θ) * α₀ + θ * α₁) := by ring
      _ = 1 - α := by rw [sub_add_cancel, hcomb]
  rw [hB_arg] at hlogB
  have hB_mul := mul_le_mul_of_nonneg_left hlogB (show 0 ≤ x - 1 by linarith)
  let m := min (Real.log 2 + (x - 1) * Real.log (1 - α₀))
    (Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - α₁))
  have hm₀ : m ≤ Real.log 2 + (x - 1) * Real.log (1 - α₀) := min_le_left _ _
  have hm₁ : m ≤ Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - α₁) := min_le_right _ _
  have hm_comb : m ≤ (1 - θ) * (Real.log 2 + (x - 1) * Real.log (1 - α₀)) +
      θ * (Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - α₁)) := by
    calc
      m = (1 - θ) * m + θ * m := by ring
      _ ≤ (1 - θ) * (Real.log 2 + (x - 1) * Real.log (1 - α₀)) +
            θ * (Real.log (3 - 1 / x) + (x - 1) * Real.log (1 - α₁)) :=
          add_le_add (mul_le_mul_of_nonneg_left hm₀ hθ1) (mul_le_mul_of_nonneg_left hm₁ hθ0)
  linarith

/-- Uniform `9 / 100` lower bound on `Real.log (1 + α * (2 * x - 1)) + (x - 1) * Real.log (1 - α)`
for all `x ≥ 2` and `α ∈ [1 / (2 * x - 1), 1 / x]`. -/
theorem nine_div_hundred_le_log_one_add_mul_add_mul_log {x α : ℝ} (hx : 2 ≤ x)
    (hα_lo : 1 / (2 * x - 1) ≤ α) (hα_hi : α ≤ 1 / x) :
    9 / 100 ≤ Real.log (1 + α * (2 * x - 1)) + (x - 1) * Real.log (1 - α) :=
  (le_min (nine_div_hundred_le_log_two_add_mul_log hx)
    (nine_div_hundred_le_log_three_sub_inv_add_mul_log hx)).trans
    (min_endpoint_le_log_one_add_mul_add_mul_log hx hα_lo hα_hi)

end FrankWolfeInequalities

/-! ### 2. Executable Frank–Wolfe procedure and general iteration complexity -/

section FrankWolfeProcedure

variable {Pol ℐ : Type*} [Fintype Pol] [Fintype ℐ]

/-- Greedy Frank–Wolfe direction `π_t ∈ argmax_{π ∈ Pol} logDesignFirstVar ε dHat μ π`. -/
noncomputable def frankWolfeGreedyPolicy [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : Pol → ℝ) : Pol :=
  (Finset.exists_max_image Finset.univ (logDesignFirstVar ε dHat μ) Finset.univ_nonempty).choose

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeGreedyPolicy`. -/
lemma frankWolfeGreedyPolicy_def [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : Pol → ℝ) :
    frankWolfeGreedyPolicy ε dHat μ =
      (Finset.exists_max_image Finset.univ (logDesignFirstVar ε dHat μ)
        Finset.univ_nonempty).choose := by
  rfl

/-- `frankWolfeGreedyPolicy` maximizes `logDesignFirstVar ε dHat μ` over all `π : Pol`. -/
theorem le_logDesignFirstVar_frankWolfeGreedyPolicy [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : Pol → ℝ) (π : Pol) :
    logDesignFirstVar ε dHat μ π ≤
      logDesignFirstVar ε dHat μ (frankWolfeGreedyPolicy ε dHat μ) :=
  (Finset.exists_max_image Finset.univ (logDesignFirstVar ε dHat μ)
    Finset.univ_nonempty).choose_spec.2 π (Finset.mem_univ π)

/-- `frankWolfeGreedyPolicy` simultaneously maximizes `logDesignRatio ε dHat μ` over all
`π : Pol`. -/
theorem le_logDesignRatio_frankWolfeGreedyPolicy [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : Pol → ℝ) (π : Pol) :
    logDesignRatio ε dHat μ π ≤
      logDesignRatio ε dHat μ (frankWolfeGreedyPolicy ε dHat μ) :=
  (logDesignRatio_le_logDesignRatio_iff ε dHat μ π _).mpr
    (le_logDesignFirstVar_frankWolfeGreedyPolicy ε dHat μ π)

/-- Clamped convex mixture `(1 - β) μ + β δ_{π_t}` as a `PMF Pol`, where `β = max 0 (min 1 α)`. -/
noncomputable def frankWolfeMixPMF (α : ℝ) (μ : PMF Pol) (π_t : Pol) : PMF Pol :=
  (convex_isProbDist μ.isProbDist_toProbDist (PMF.pure π_t).isProbDist_toProbDist
    (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 α)))
    (le_max_left 0 (min 1 α))
    (sub_add_cancel 1 (max 0 (min 1 α)))).toPMF

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeMixPMF`. -/
lemma frankWolfeMixPMF_def (α : ℝ) (μ : PMF Pol) (π_t : Pol) :
    frankWolfeMixPMF α μ π_t =
      (convex_isProbDist μ.isProbDist_toProbDist (PMF.pure π_t).isProbDist_toProbDist
        (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 α)))
        (le_max_left 0 (min 1 α))
        (sub_add_cancel 1 (max 0 (min 1 α)))).toPMF := by
  rfl

/-- When `0 ≤ α ≤ 1`, `frankWolfeMixPMF α μ π_t` has probability weights
`(1 - α) • μ.toProbDist + α • (PMF.pure π_t).toProbDist`. -/
theorem toProbDist_frankWolfeMixPMF_of_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ : PMF Pol) (π_t : Pol) :
    (frankWolfeMixPMF α μ π_t).toProbDist =
      (1 - α) • μ.toProbDist + α • (PMF.pure π_t).toProbDist := by
  rw [frankWolfeMixPMF_def, IsProbDist.toProbDist_toPMF, min_eq_right hα1, max_eq_right hα0]

/-- Expectation of `f : Pol → ℝ` under `frankWolfeMixPMF α μ π_t` for `0 ≤ α ≤ 1`. -/
theorem sum_toReal_frankWolfeMixPMF_mul {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ : PMF Pol) (π_t : Pol) (f : Pol → ℝ) :
    (∑ π : Pol, ((frankWolfeMixPMF α μ π_t) π).toReal * f π) =
      (1 - α) * (∑ π : Pol, (μ π).toReal * f π) + α * f π_t := by
  classical
  have hprob := congr_fun (toProbDist_frankWolfeMixPMF_of_mem_Icc hα0 hα1 μ π_t)
  have hfun : ∀ π : Pol, ((frankWolfeMixPMF α μ π_t) π).toReal * f π =
      (1 - α) * ((μ π).toReal * f π) + α * (if π = π_t then f π else 0) := fun π ↦ by
    have hπ := hprob π
    simp only [PMF.toProbDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PMF.pure_apply] at hπ
    rw [hπ]
    split_ifs <;> simp <;> ring
  simp [hfun, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Stopping predicate `g(greedy μ, dHat, μ) ≤ 2 |ℐ|` for a Frank–Wolfe subroutine with greedy
oracle `greedy`. -/
def IsFrankWolfeStoppedWith (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : PMF Pol) : Prop :=
  logDesignRatio ε dHat μ.toProbDist (greedy μ) ≤ 2 * (Fintype.card ℐ : ℝ)

/-- Unfolding formula for `Papers.arxiv_2304_07278.IsFrankWolfeStoppedWith`. -/
lemma isFrankWolfeStoppedWith_def (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : PMF Pol) :
    IsFrankWolfeStoppedWith greedy ε dHat μ =
      (logDesignRatio ε dHat μ.toProbDist (greedy μ) ≤ 2 * (Fintype.card ℐ : ℝ)) := by
  rfl

/-- `IsFrankWolfeStoppedWith greedy ε dHat μ` holds iff every policy `π : Pol` has shifted ratio
at most `2 * Fintype.card ℐ`, whenever `greedy μ` maximizes `logDesignFirstVar ε dHat μ`. -/
lemma isFrankWolfeStoppedWith_iff_forall_le {greedy : PMF Pol → Pol} {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {μ : PMF Pol}
    (hgreedy : ∀ π : Pol,
      logDesignFirstVar ε dHat μ.toProbDist π ≤
        logDesignFirstVar ε dHat μ.toProbDist (greedy μ)) :
    IsFrankWolfeStoppedWith greedy ε dHat μ ↔
      ∀ π : Pol, logDesignRatioPMF ε dHat μ π ≤ 2 * (Fintype.card ℐ : ℝ) := by
  rw [isFrankWolfeStoppedWith_def]
  refine ⟨fun h π ↦ ?_, fun h ↦ by simpa [logDesignRatioPMF_def] using h (greedy μ)⟩
  rw [logDesignRatioPMF_def]
  exact ((logDesignRatio_le_logDesignRatio_iff ε dHat μ.toProbDist π _).mpr (hgreedy π)).trans h

/-- Stopping predicate `g(π_t, dHat, μ) ≤ 2 |ℐ|` for the Frank–Wolfe subroutine. -/
def IsFrankWolfeStopped [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) : Prop :=
  IsFrankWolfeStoppedWith (fun μ' ↦ frankWolfeGreedyPolicy ε dHat μ'.toProbDist) ε dHat μ

/-- Unfolding formula for `Papers.arxiv_2304_07278.IsFrankWolfeStopped`. -/
lemma isFrankWolfeStopped_def [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    IsFrankWolfeStopped ε dHat μ =
      (logDesignRatio ε dHat μ.toProbDist (frankWolfeGreedyPolicy ε dHat μ.toProbDist) ≤
        2 * (Fintype.card ℐ : ℝ)) := by
  rfl

/-- `IsFrankWolfeStopped ε dHat μ` holds iff every policy `π : Pol` has shifted ratio at most
`2 * Fintype.card ℐ`. -/
@[simp, grind =]
lemma isFrankWolfeStopped_iff_forall_le [Nonempty Pol] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ : PMF Pol} :
    IsFrankWolfeStopped ε dHat μ ↔
      ∀ π : Pol, logDesignRatioPMF ε dHat μ π ≤ 2 * (Fintype.card ℐ : ℝ) :=
  isFrankWolfeStoppedWith_iff_forall_le (le_logDesignFirstVar_frankWolfeGreedyPolicy ε dHat _)

/-- One guarded Frank–Wolfe step with greedy oracle `greedy`: exits (returns `μ`) if
`IsFrankWolfeStoppedWith greedy ε dHat μ`, and otherwise updates `(1 - α_t) μ + α_t δ_{π_t}`
with `α_t = frankWolfeStepSize |ℐ| g`. -/
noncomputable def frankWolfeStepWith (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : PMF Pol) : PMF Pol :=
  let π_t := greedy μ
  let g := logDesignRatio ε dHat μ.toProbDist π_t
  if g ≤ 2 * (Fintype.card ℐ : ℝ) then μ
  else frankWolfeMixPMF (frankWolfeStepSize (Fintype.card ℐ) g) μ π_t

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeStepWith`. -/
lemma frankWolfeStepWith_def (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (μ : PMF Pol) :
    frankWolfeStepWith greedy ε dHat μ =
      let π_t := greedy μ
      let g := logDesignRatio ε dHat μ.toProbDist π_t
      if g ≤ 2 * (Fintype.card ℐ : ℝ) then μ
      else frankWolfeMixPMF (frankWolfeStepSize (Fintype.card ℐ) g) μ π_t := by
  rfl

/-- One guarded Frank–Wolfe step: exits (returns `μ`) if `IsFrankWolfeStopped ε dHat μ`, and
otherwise updates `(1 - α_t) μ + α_t δ_{π_t}` with `α_t = frankWolfeStepSize |ℐ| g`. -/
noncomputable def frankWolfeStep [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    PMF Pol :=
  frankWolfeStepWith (fun μ' ↦ frankWolfeGreedyPolicy ε dHat μ'.toProbDist) ε dHat μ

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeStep`. -/
lemma frankWolfeStep_def [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μ : PMF Pol) :
    frankWolfeStep ε dHat μ =
      let π_t := frankWolfeGreedyPolicy ε dHat μ.toProbDist
      let g := logDesignRatio ε dHat μ.toProbDist π_t
      if g ≤ 2 * (Fintype.card ℐ : ℝ) then μ
      else frankWolfeMixPMF (frankWolfeStepSize (Fintype.card ℐ) g) μ π_t := by
  rfl

/-- Once `IsFrankWolfeStoppedWith greedy ε dHat μ` holds, `frankWolfeStepWith` leaves `μ`
unchanged. -/
theorem frankWolfeStepWith_eq_self_of_stopped {greedy : PMF Pol → Pol} {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {μ : PMF Pol} (hstop : IsFrankWolfeStoppedWith greedy ε dHat μ) :
    frankWolfeStepWith greedy ε dHat μ = μ := by
  rw [frankWolfeStepWith_def]
  dsimp only
  split_ifs with hle
  · rfl
  · exact False.elim (hle hstop)

/-- Once `IsFrankWolfeStopped ε dHat μ` holds, `frankWolfeStep` leaves `μ` unchanged. -/
theorem frankWolfeStep_eq_self_of_stopped [Nonempty Pol] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {μ : PMF Pol} (hstop : IsFrankWolfeStopped ε dHat μ) :
    frankWolfeStep ε dHat μ = μ :=
  frankWolfeStepWith_eq_self_of_stopped hstop

/-- **Per-iteration Frank–Wolfe progress** for `frankWolfeStepWith`: whenever
`2 ≤ Fintype.card ℐ`, `0 < ε`, `0 ≤ dHat`, and `¬ IsFrankWolfeStoppedWith greedy ε dHat μ`,
a single step increases `logDesignObjPMF` by at least `9 / 100`. -/
theorem nine_div_hundred_le_logDesignObjPMF_frankWolfeStepWith_sub
    (greedy : PMF Pol → Pol) (hD : 2 ≤ Fintype.card ℐ) {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) {μ : PMF Pol}
    (hnot : ¬ IsFrankWolfeStoppedWith greedy ε dHat μ) :
    9 / 100 ≤
      logDesignObjPMF ε dHat (frankWolfeStepWith greedy ε dHat μ) - logDesignObjPMF ε dHat μ := by
  let π_t := greedy μ
  let D := Fintype.card ℐ
  let g := logDesignRatio ε dHat μ.toProbDist π_t
  have hg_gt : 2 * (D : ℝ) < g := not_le.mp hnot
  have hStep :
      frankWolfeStepWith greedy ε dHat μ = frankWolfeMixPMF (frankWolfeStepSize D g) μ π_t := by
    rw [frankWolfeStepWith_def]
    dsimp only
    split_ifs with hle
    · exact False.elim (hnot hle)
    · rfl
  let α := frankWolfeStepSize D g
  have hα_Ico := frankWolfeStepSize_mem_Ico hD hg_gt.le
  have hα_Ioo := frankWolfeStepSize_mem_Ioo hD hg_gt.le
  have : Nonempty ℐ := Fintype.card_pos_iff.mp (by omega)
  let x : ℐ → ℝ := fun i ↦ (ε + dHat π_t i) / (ε + ∑ π : Pol, (μ π).toReal * dHat π i)
  have hx_nn : ∀ i : ℐ, 0 ≤ x i := fun i ↦
    div_nonneg (add_nonneg hε.le (hd π_t i))
      (add_sum_mul_pos hε μ.toProbDist_nonneg hd i).le
  have hdiff : logDesignObjPMF ε dHat (frankWolfeStepWith greedy ε dHat μ) -
      logDesignObjPMF ε dHat μ = ∑ i : ℐ, Real.log (1 + α * (x i - 1)) := by
    rw [hStep, logDesignObjPMF_apply, logDesignObjPMF_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_toReal_frankWolfeMixPMF_mul hα_Ioo.1.le hα_Ioo.2.le]
    have hden_pos : 0 < ε + ∑ π : Pol, (μ π).toReal * dHat π i :=
      add_sum_mul_pos hε μ.toProbDist_nonneg hd i
    have hnum_eq : ε + ((1 - α) * ∑ π : Pol, (μ π).toReal * dHat π i + α * dHat π_t i) =
        (ε + ∑ π : Pol, (μ π).toReal * dHat π i) * (1 + α * (x i - 1)) := by
      simp only [x]
      field_simp [hden_pos.ne']
      ring
    have hfactor_pos : 0 < 1 + α * (x i - 1) := by nlinarith [hx_nn i, hα_Ioo.1, hα_Ioo.2]
    rw [hnum_eq, Real.log_mul hden_pos.ne' hfactor_pos.ne']
    ring
  rw [hdiff]
  have hsum_x : (∑ i : ℐ, x i) = g := by
    simp only [g, logDesignRatio_apply, PMF.toProbDist_apply, x]
  have hsuper := log_sum_sub_one_add_mul_log_le_sum_log (s := (Finset.univ : Finset ℐ))
    Finset.univ_nonempty hα_Ioo.1 hα_Ioo.2 fun i _ ↦ hx_nn i
  simp only [Finset.card_univ, hsum_x] at hsuper
  have hDr : (2 : ℝ) ≤ D := Nat.ofNat_le_cast.mpr hD
  have hmono : Real.log (1 + α * (2 * (D : ℝ) - 1)) ≤ Real.log (1 + α * (g - 1)) := by
    refine Real.log_le_log (by nlinarith [hα_Ioo.1]) ?_
    nlinarith [hα_Ioo.1, hg_gt]
  have h9 := nine_div_hundred_le_log_one_add_mul_add_mul_log hDr hα_Ico.1 hα_Ico.2.le
  change 9 / 100 ≤ ∑ i : ℐ, Real.log (1 + α * (x i - 1))
  linarith

/-- **Per-iteration Frank–Wolfe progress**: whenever `2 ≤ Fintype.card ℐ`, `0 < ε`, `0 ≤ dHat`,
and `¬ IsFrankWolfeStopped ε dHat μ`, a single step increases `logDesignObjPMF` by at least
`9 / 100`. -/
theorem nine_div_hundred_le_logDesignObjPMF_frankWolfeStep_sub [Nonempty Pol]
    (hD : 2 ≤ Fintype.card ℐ) {ε : ℝ} {dHat : Pol → ℐ → ℝ} (hε : 0 < ε)
    (hd : ∀ π i, 0 ≤ dHat π i) {μ : PMF Pol} (hnot : ¬ IsFrankWolfeStopped ε dHat μ) :
    9 / 100 ≤ logDesignObjPMF ε dHat (frankWolfeStep ε dHat μ) - logDesignObjPMF ε dHat μ :=
  nine_div_hundred_le_logDesignObjPMF_frankWolfeStepWith_sub _ hD hε hd hnot

/-- Iterated Frank–Wolfe trajectory with greedy oracle `greedy`, starting from `PMF.pure πInit`. -/
noncomputable def frankWolfeStateWith (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (πInit : Pol) : ℕ → PMF Pol
  | 0 => PMF.pure πInit
  | t + 1 => frankWolfeStepWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t)

@[simp, grind =]
lemma frankWolfeStateWith_zero (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (πInit : Pol) : frankWolfeStateWith greedy ε dHat πInit 0 = PMF.pure πInit := by rfl

@[simp, grind =]
lemma frankWolfeStateWith_succ (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (πInit : Pol) (t : ℕ) :
    frankWolfeStateWith greedy ε dHat πInit (t + 1) =
      frankWolfeStepWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t) := by rfl

/-- Iterated Frank–Wolfe trajectory starting from `PMF.pure πInit`. -/
noncomputable def frankWolfeState [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (πInit : Pol) :
    ℕ → PMF Pol :=
  frankWolfeStateWith (fun μ' ↦ frankWolfeGreedyPolicy ε dHat μ'.toProbDist) ε dHat πInit

@[simp, grind =]
lemma frankWolfeState_zero [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (πInit : Pol) :
    frankWolfeState ε dHat πInit 0 = PMF.pure πInit := by rfl

@[simp, grind =]
lemma frankWolfeState_succ [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (πInit : Pol) (t : ℕ) :
    frankWolfeState ε dHat πInit (t + 1) =
      frankWolfeStep ε dHat (frankWolfeState ε dHat πInit t) := by rfl

/-- Output of running the Frank–Wolfe subroutine with greedy oracle `greedy` for up to `Tmax`
iterations from `πInit`. -/
noncomputable def frankWolfeRunWith (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ)
    (Tmax : ℕ) (πInit : Pol) : PMF Pol :=
  frankWolfeStateWith greedy ε dHat πInit Tmax

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeRunWith`. -/
lemma frankWolfeRunWith_def (greedy : PMF Pol → Pol) (ε : ℝ) (dHat : Pol → ℐ → ℝ) (Tmax : ℕ)
    (πInit : Pol) :
    frankWolfeRunWith greedy ε dHat Tmax πInit =
      frankWolfeStateWith greedy ε dHat πInit Tmax := by rfl

/-- Output of running the Frank–Wolfe subroutine for up to `Tmax` iterations from `πInit`. -/
noncomputable def frankWolfeRun [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (Tmax : ℕ)
    (πInit : Pol) : PMF Pol :=
  frankWolfeState ε dHat πInit Tmax

/-- Unfolding formula for `Papers.arxiv_2304_07278.frankWolfeRun`. -/
lemma frankWolfeRun_def [Nonempty Pol] (ε : ℝ) (dHat : Pol → ℐ → ℝ) (Tmax : ℕ) (πInit : Pol) :
    frankWolfeRun ε dHat Tmax πInit = frankWolfeState ε dHat πInit Tmax := by rfl

/-- Once `frankWolfeStateWith` satisfies `IsFrankWolfeStoppedWith` at step `t₀`, it remains
identical (and stopped) at all steps `t ≥ t₀`. -/
theorem frankWolfeStateWith_eq_of_stopped_of_le {greedy : PMF Pol → Pol} {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {πInit : Pol} {t₀ t : ℕ}
    (hstop : IsFrankWolfeStoppedWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t₀))
    (hle : t₀ ≤ t) :
    frankWolfeStateWith greedy ε dHat πInit t = frankWolfeStateWith greedy ε dHat πInit t₀ := by
  induction t, hle using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [frankWolfeStateWith_succ, ih, frankWolfeStepWith_eq_self_of_stopped hstop]

/-- Once `frankWolfeState` satisfies `IsFrankWolfeStopped` at step `t₀`, it remains identical (and
stopped) at all steps `t ≥ t₀`. -/
theorem frankWolfeState_eq_of_stopped_of_le [Nonempty Pol] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {πInit : Pol} {t₀ t : ℕ}
    (hstop : IsFrankWolfeStopped ε dHat (frankWolfeState ε dHat πInit t₀)) (hle : t₀ ≤ t) :
    frankWolfeState ε dHat πInit t = frankWolfeState ε dHat πInit t₀ :=
  frankWolfeStateWith_eq_of_stopped_of_le hstop hle

/-- Stopping persists to all subsequent iterations `t ≥ t₀` for `frankWolfeStateWith`. -/
theorem isFrankWolfeStoppedWith_frankWolfeStateWith_of_le {greedy : PMF Pol → Pol} {ε : ℝ}
    {dHat : Pol → ℐ → ℝ} {πInit : Pol} {t₀ t : ℕ}
    (hstop : IsFrankWolfeStoppedWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t₀))
    (hle : t₀ ≤ t) :
    IsFrankWolfeStoppedWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t) := by
  rwa [frankWolfeStateWith_eq_of_stopped_of_le hstop hle]

/-- Stopping persists to all subsequent iterations `t ≥ t₀`. -/
theorem isFrankWolfeStopped_frankWolfeState_of_le [Nonempty Pol] {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    {πInit : Pol} {t₀ t : ℕ}
    (hstop : IsFrankWolfeStopped ε dHat (frankWolfeState ε dHat πInit t₀)) (hle : t₀ ≤ t) :
    IsFrankWolfeStopped ε dHat (frankWolfeState ε dHat πInit t) :=
  isFrankWolfeStoppedWith_frankWolfeStateWith_of_le hstop hle

/-- Global lower bound `(Fintype.card ℐ : ℝ) * Real.log ε ≤ logDesignObjPMF ε dHat μ` when
`0 < ε` and `0 ≤ dHat`. -/
theorem card_mul_log_le_logDesignObjPMF {ε : ℝ} {dHat : Pol → ℐ → ℝ}
    (hε : 0 < ε) (hd : ∀ π i, 0 ≤ dHat π i) (μ : PMF Pol) :
    (Fintype.card ℐ : ℝ) * Real.log ε ≤ logDesignObjPMF ε dHat μ := by
  rw [logDesignObjPMF_apply]
  calc (Fintype.card ℐ : ℝ) * Real.log ε = ∑ _i : ℐ, Real.log ε := by simp
    _ ≤ ∑ i : ℐ, Real.log (ε + ∑ π : Pol, (μ π).toReal * dHat π i) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_log hε <|
          le_add_of_nonneg_right <| Finset.sum_nonneg fun π _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hd π i)

/-- Concave upper bound `logDesignObjPMF ε dHat μ ≤ |ℐ| * Real.log (ε + M / |ℐ|)` whenever
`0 < ε`, `0 ≤ dHat`, `0 ≤ M`, and `∀ π, ∑ i, dHat π i ≤ M`. -/
theorem logDesignObjPMF_le_card_mul_log {ε M : ℝ} {dHat : Pol → ℐ → ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hd : ∀ π i, 0 ≤ dHat π i)
    (hd_sum : ∀ π, (∑ i : ℐ, dHat π i) ≤ M) (μ : PMF Pol) :
    logDesignObjPMF ε dHat μ ≤
      (Fintype.card ℐ : ℝ) * Real.log (ε + M / (Fintype.card ℐ : ℝ)) := by
  by_cases hℐ : Nonempty ℐ
  · have hD_pos : (0 : ℝ) < Fintype.card ℐ := Nat.cast_pos.mpr Fintype.card_pos
    let c : ℝ := ε + M / (Fintype.card ℐ : ℝ)
    have hc_pos : 0 < c := add_pos_of_pos_of_nonneg hε (div_nonneg hM hD_pos.le)
    let y : ℐ → ℝ := fun i ↦ ε + ∑ π : Pol, (μ π).toReal * dHat π i
    have hsum_y : (∑ i : ℐ, y i) ≤ (Fintype.card ℐ : ℝ) * c := by
      have hswap : (∑ i : ℐ, ∑ π : Pol, (μ π).toReal * dHat π i) =
          ∑ π : Pol, (μ π).toReal * ∑ i : ℐ, dHat π i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun π _ ↦ (Finset.mul_sum _ _ _).symm
      have hle_M : (∑ π : Pol, (μ π).toReal * ∑ i : ℐ, dHat π i) ≤ M := by
        calc (∑ π : Pol, (μ π).toReal * ∑ i : ℐ, dHat π i)
            ≤ ∑ π : Pol, (μ π).toReal * M :=
              Finset.sum_le_sum fun π _ ↦
                mul_le_mul_of_nonneg_left (hd_sum π) ENNReal.toReal_nonneg
          _ = M := by
              rw [← Finset.sum_mul]
              simp_rw [← PMF.toProbDist_apply]
              rw [μ.isProbDist_toProbDist.sum_eq_one, one_mul]
      calc (∑ i : ℐ, y i) =
          (Fintype.card ℐ : ℝ) * ε + ∑ i : ℐ, ∑ π : Pol, (μ π).toReal * dHat π i := by
            simp [y, Finset.sum_add_distrib]
        _ ≤ (Fintype.card ℐ : ℝ) * ε + M := by rw [hswap]; linarith
        _ = (Fintype.card ℐ : ℝ) * c := by simp only [c]; field_simp [hD_pos.ne']
    have hterm : ∀ i : ℐ, Real.log (y i) ≤ Real.log c + y i / c - 1 := fun i ↦ by
      have hy_pos : 0 < y i := add_sum_mul_pos hε μ.toProbDist_nonneg hd i
      have h := Real.log_le_sub_one_of_pos (div_pos hy_pos hc_pos)
      rw [Real.log_div hy_pos.ne' hc_pos.ne'] at h; linarith
    calc logDesignObjPMF ε dHat μ = ∑ i : ℐ, Real.log (y i) := logDesignObjPMF_apply ε dHat μ
      _ ≤ ∑ i : ℐ, (Real.log c + y i / c - 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card ℐ : ℝ) * Real.log c + (∑ i : ℐ, y i) / c - (Fintype.card ℐ : ℝ) := by
          simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      _ ≤ (Fintype.card ℐ : ℝ) * Real.log c + ((Fintype.card ℐ : ℝ) * c) / c -
            (Fintype.card ℐ : ℝ) := by gcongr
      _ = (Fintype.card ℐ : ℝ) * Real.log c := by
          rw [mul_div_cancel_right₀ _ hc_pos.ne', add_sub_cancel_right]
  · have : IsEmpty ℐ := not_nonempty_iff.mp hℐ; simp

/-- **Frank–Wolfe iteration complexity bound** (`2 ≤ Fintype.card ℐ`) for `frankWolfeStateWith`.
-/
theorem exists_le_isFrankWolfeStoppedWith_frankWolfeStateWith (greedy : PMF Pol → Pol)
    (hD : 2 ≤ Fintype.card ℐ) {ε M : ℝ} {dHat : Pol → ℐ → ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hd : ∀ π i, 0 ≤ dHat π i) (hd_sum : ∀ π, (∑ i : ℐ, dHat π i) ≤ M) (πInit : Pol) :
    ∃ t ≤ ⌊(100 / 9 : ℝ) * (Fintype.card ℐ : ℝ) *
        (Real.log (1 / ε) + Real.log (ε + M / (Fintype.card ℐ : ℝ)))⌋₊,
      IsFrankWolfeStoppedWith greedy ε dHat (frankWolfeStateWith greedy ε dHat πInit t) := by
  let B : ℝ := (100 / 9 : ℝ) * (Fintype.card ℐ : ℝ) *
    (Real.log (1 / ε) + Real.log (ε + M / (Fintype.card ℐ : ℝ)))
  let T : ℕ := ⌊B⌋₊
  by_contra! hnone
  have hgain : ∀ k ≤ T + 1,
      (k : ℝ) * (9 / 100) ≤
        logDesignObjPMF ε dHat (frankWolfeStateWith greedy ε dHat πInit k) -
          logDesignObjPMF ε dHat (frankWolfeStateWith greedy ε dHat πInit 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ T := Nat.lt_succ_iff.mp hk
      have hm_ih := ih (Nat.le_of_succ_le hk)
      have hstep := nine_div_hundred_le_logDesignObjPMF_frankWolfeStepWith_sub greedy hD hε hd
        (hnone m hm_le)
      rw [frankWolfeStateWith_succ, Nat.cast_add, Nat.cast_one]
      linarith
  have hT1 := hgain (T + 1) le_rfl
  have hlo := card_mul_log_le_logDesignObjPMF hε hd (frankWolfeStateWith greedy ε dHat πInit 0)
  have hhi := logDesignObjPMF_le_card_mul_log hε hM hd hd_sum
    (frankWolfeStateWith greedy ε dHat πInit (T + 1))
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hle_B : (T : ℝ) + 1 ≤ B := by
    rw [Nat.cast_add, Nat.cast_one] at hT1
    simp only [B, hlog_inv]
    linarith
  linarith [Nat.lt_floor_add_one B]

/-- **Frank–Wolfe iteration complexity bound** (`2 ≤ Fintype.card ℐ`): for any `0 < ε`,
`0 ≤ dHat`, and `∀ π, ∑ i, dHat π i ≤ M` (`0 ≤ M`), the stopping condition triggers at some
iteration `t ≤ ⌊(100 / 9) * |ℐ| * (Real.log (1 / ε) + Real.log (ε + M / |ℐ|))⌋₊`. -/
theorem exists_le_isFrankWolfeStopped_frankWolfeState [Nonempty Pol] (hD : 2 ≤ Fintype.card ℐ)
    {ε M : ℝ} {dHat : Pol → ℐ → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hd : ∀ π i, 0 ≤ dHat π i)
    (hd_sum : ∀ π, (∑ i : ℐ, dHat π i) ≤ M) (πInit : Pol) :
    ∃ t ≤ ⌊(100 / 9 : ℝ) * (Fintype.card ℐ : ℝ) *
        (Real.log (1 / ε) + Real.log (ε + M / (Fintype.card ℐ : ℝ)))⌋₊,
      IsFrankWolfeStopped ε dHat (frankWolfeState ε dHat πInit t) :=
  exists_le_isFrankWolfeStoppedWith_frankWolfeStateWith _ hD hε hM hd hd_sum πInit

/-- Corollary of `exists_le_isFrankWolfeStopped_frankWolfeState`: for any `Tmax` at least the
iteration-complexity threshold, `frankWolfeRun ε dHat Tmax πInit` satisfies
`IsFrankWolfeStopped`. -/
theorem isFrankWolfeStopped_frankWolfeRun [Nonempty Pol] (hD : 2 ≤ Fintype.card ℐ)
    {ε M : ℝ} {dHat : Pol → ℐ → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hd : ∀ π i, 0 ≤ dHat π i)
    (hd_sum : ∀ π, (∑ i : ℐ, dHat π i) ≤ M) {Tmax : ℕ}
    (hTmax : ⌊(100 / 9 : ℝ) * (Fintype.card ℐ : ℝ) *
        (Real.log (1 / ε) + Real.log (ε + M / (Fintype.card ℐ : ℝ)))⌋₊ ≤ Tmax)
    (πInit : Pol) :
    IsFrankWolfeStopped ε dHat (frankWolfeRun ε dHat Tmax πInit) := by
  obtain ⟨t, ht, hstop⟩ := exists_le_isFrankWolfeStopped_frankWolfeState hD hε hM hd hd_sum πInit
  exact isFrankWolfeStopped_frankWolfeState_of_le hstop (ht.trans hTmax)

private lemma isFrankWolfeStoppedWith_pure_of_subsingleton [Subsingleton Pol]
    {greedy : PMF Pol → Pol} {ε : ℝ} {dHat : Pol → ℐ → ℝ} (hε : 0 < ε)
    (hd : ∀ π i, 0 ≤ dHat π i) (πInit : Pol) :
    IsFrankWolfeStoppedWith greedy ε dHat (PMF.pure πInit) := by
  rw [isFrankWolfeStoppedWith_def, logDesignRatio_apply]
  have hterm : ∀ i : ℐ,
      (ε + dHat (greedy (PMF.pure πInit)) i) /
        (ε + ∑ π' : Pol, ((PMF.pure πInit).toProbDist π') * dHat π' i) = 1 := fun i ↦ by
    classical
    have hsum : (∑ π' : Pol, ((PMF.pure πInit).toProbDist π') * dHat π' i) =
        dHat (greedy (PMF.pure πInit)) i := by
      rw [Fintype.sum_subsingleton _ πInit, PMF.toProbDist_apply, PMF.pure_apply_self,
        ENNReal.toReal_one, one_mul, Subsingleton.elim (greedy (PMF.pure πInit)) πInit]
    rw [hsum, div_self (by linarith [hd (greedy (PMF.pure πInit)) i])]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ℐ)]

private lemma isFrankWolfeStoppedWith_of_eps_eq_one {greedy : PMF Pol → Pol} {dHat : Pol → ℐ → ℝ}
    (hd : ∀ π i, 0 ≤ dHat π i) (hd_sum : ∀ π, (∑ i : ℐ, dHat π i) ≤ (Fintype.card ℐ : ℝ))
    (μ : PMF Pol) :
    IsFrankWolfeStoppedWith greedy 1 dHat μ := by
  rw [isFrankWolfeStoppedWith_def, logDesignRatio_apply]
  calc
    (∑ i : ℐ, (1 + dHat (greedy μ) i) / (1 + ∑ π' : Pol, (μ.toProbDist π') * dHat π' i))
        ≤ ∑ i : ℐ, (1 + dHat (greedy μ) i) := by
          refine Finset.sum_le_sum fun i _ ↦ div_le_self (by linarith [hd (greedy μ) i]) ?_
          have hnn : 0 ≤ ∑ π' : Pol, (μ.toProbDist π') * dHat π' i :=
            Finset.sum_nonneg fun π' _ ↦ mul_nonneg (μ.toProbDist_nonneg π') (hd π' i)
          linarith
    _ = (Fintype.card ℐ : ℝ) + ∑ i : ℐ, dHat (greedy μ) i := by simp [Finset.sum_add_distrib]
    _ ≤ 2 * (Fintype.card ℐ : ℝ) := by linarith [hd_sum (greedy μ)]

end FrankWolfeProcedure

/-! ### 3. Concrete MDP Frank–Wolfe exploration subroutines (Algorithms 2 & 3) -/

section MDPSubroutines

/-- Iteration budget `⌊50 * |S| * |A| * Real.log (K * H)⌋₊` of the step-wise exploration
subroutine. -/
noncomputable def algSubroutineStepTmax (K H : ℕ) (S A : Type*) [Fintype S] [Fintype A] : ℕ :=
  ⌊50 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) * Real.log ((K : ℝ) * (H : ℝ))⌋₊

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineStepTmax`. -/
lemma algSubroutineStepTmax_def (K H : ℕ) (S A : Type*) [Fintype S] [Fintype A] :
    algSubroutineStepTmax K H S A =
      ⌊50 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) * Real.log ((K : ℝ) * (H : ℝ))⌋₊ := by
  rfl

/-- Iteration budget `⌊50 * |S| * |A| * H * Real.log (K * H)⌋₊` of the full-horizon behavior
policy subroutine. -/
noncomputable def algSubroutineBehaviorTmax (K H : ℕ) (S A : Type*) [Fintype S] [Fintype A] :
    ℕ :=
  ⌊50 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ)) *
    Real.log ((K : ℝ) * (H : ℝ))⌋₊

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineBehaviorTmax`. -/
lemma algSubroutineBehaviorTmax_def (K H : ℕ) (S A : Type*) [Fintype S] [Fintype A] :
    algSubroutineBehaviorTmax K H S A =
      ⌊50 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ)) *
        Real.log ((K : ℝ) * (H : ℝ))⌋₊ := by
  rfl

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Step-wise Frank–Wolfe exploration subroutine parameterized by a greedy policy oracle
`greedy`, returning `μ̂^h : PMF (Fin H → S → A)`. -/
noncomputable def algSubroutineStepWith [Nonempty A] (K H : ℕ)
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (dHatStep : (Fin H → S → A) → S → A → ℝ) : PMF (Fin H → S → A) :=
  frankWolfeRunWith greedy (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
    (algSubroutineStepTmax K H S A) (Classical.arbitrary (Fin H → S → A))

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineStepWith`. -/
lemma algSubroutineStepWith_def [Nonempty A] (K H : ℕ)
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (dHatStep : (Fin H → S → A) → S → A → ℝ) :
    algSubroutineStepWith K H greedy dHatStep =
      frankWolfeRunWith greedy (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (algSubroutineStepTmax K H S A) (Classical.arbitrary (Fin H → S → A)) := by
  rfl

/-- Executable step-wise Frank–Wolfe exploration subroutine returning
`μ̂^h : PMF (Fin H → S → A)`. -/
noncomputable def algSubroutineStep [Nonempty A] (K H : ℕ)
    (dHatStep : (Fin H → S → A) → S → A → ℝ) : PMF (Fin H → S → A) :=
  algSubroutineStepWith K H
    (fun μ ↦ frankWolfeGreedyPolicy (1 / ((K : ℝ) * (H : ℝ)))
      (stepOccupancyPair dHatStep) μ.toProbDist)
    dHatStep

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineStep`. -/
lemma algSubroutineStep_def [Nonempty A] (K H : ℕ)
    (dHatStep : (Fin H → S → A) → S → A → ℝ) :
    algSubroutineStep K H dHatStep =
      frankWolfeRun (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (algSubroutineStepTmax K H S A) (Classical.arbitrary (Fin H → S → A)) := by
  rfl

/-- Full-horizon Frank–Wolfe behavior-policy subroutine parameterized by a greedy policy oracle
`greedy`, returning `μ̂_b : PMF (Fin H → S → A)`. -/
noncomputable def algSubroutineBehaviorWith [Nonempty A] (K H : ℕ)
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) : PMF (Fin H → S → A) :=
  frankWolfeRunWith greedy (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
    (algSubroutineBehaviorTmax K H S A) (Classical.arbitrary (Fin H → S → A))

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineBehaviorWith`. -/
lemma algSubroutineBehaviorWith_def [Nonempty A] (K H : ℕ)
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) :
    algSubroutineBehaviorWith K H greedy dHat =
      frankWolfeRunWith greedy (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (algSubroutineBehaviorTmax K H S A) (Classical.arbitrary (Fin H → S → A)) := by
  rfl

/-- Executable full-horizon Frank–Wolfe behavior-policy subroutine returning
`μ̂_b : PMF (Fin H → S → A)`. -/
noncomputable def algSubroutineBehavior [Nonempty A] (K H : ℕ)
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) : PMF (Fin H → S → A) :=
  algSubroutineBehaviorWith K H
    (fun μ ↦ frankWolfeGreedyPolicy (1 / ((K : ℝ) * (H : ℝ)))
      (mdpOccupancyTriple dHat) μ.toProbDist)
    dHat

/-- Unfolding formula for `Papers.arxiv_2304_07278.algSubroutineBehavior`. -/
lemma algSubroutineBehavior_def [Nonempty A] (K H : ℕ)
    (dHat : Fin H → (Fin H → S → A) → S → A → ℝ) :
    algSubroutineBehavior K H dHat =
      frankWolfeRun (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (algSubroutineBehaviorTmax K H S A) (Classical.arbitrary (Fin H → S → A)) := by
  rfl

/-- **Termination of `algSubroutineStepWith`** within `algSubroutineStepTmax K H S A`
iterations, together with `IsFrankWolfeStoppedWith` at its returned mixture. -/
private lemma fw_tmax_bound {D M K H : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hMD : 2 * M ≤ D)
    (hKH : 2 ≤ K * H) :
    (100 / 9 : ℝ) * D * (Real.log (1 / (1 / (K * H))) + Real.log (1 / (K * H) + M / D)) ≤
      50 * D * Real.log (K * H) := by
  have hε : 1 / (K * H) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hKH
  have hMD' : M / D ≤ 1 / 2 := (div_le_iff₀ hD).mpr (by linarith)
  have hlog1 : Real.log (1 / (K * H) + M / D) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith)
  have hlog2 : 0 ≤ Real.log (K * H) := Real.log_nonneg (by linarith)
  rw [one_div_one_div]
  calc (100 / 9 : ℝ) * D * (Real.log (K * H) + Real.log (1 / (K * H) + M / D))
      ≤ (100 / 9 : ℝ) * D * Real.log (K * H) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 50 * D * Real.log (K * H) := mul_le_mul_of_nonneg_right (by linarith) hlog2

/-- **Termination of `algSubroutineStepWith`** within `algSubroutineStepTmax K H S A`
iterations, together with `IsFrankWolfeStoppedWith` at its returned mixture. -/
theorem algSubroutineStepWith_terminates [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1) :
    (∃ t ≤ algSubroutineStepTmax K H S A,
      IsFrankWolfeStoppedWith greedy (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (frankWolfeStateWith greedy (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (Classical.arbitrary (Fin H → S → A)) t)) ∧
      IsFrankWolfeStoppedWith greedy (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (algSubroutineStepWith K H greedy dHatStep) := by
  let ε := 1 / ((K : ℝ) * (H : ℝ))
  let π₀ := Classical.arbitrary (Fin H → S → A)
  have hε : 0 < ε := by positivity
  have hd' : ∀ π p, 0 ≤ stepOccupancyPair dHatStep π p := fun π p ↦ by simp [hd]
  have hsuff : ∃ t ≤ algSubroutineStepTmax K H S A,
      IsFrankWolfeStoppedWith greedy ε (stepOccupancyPair dHatStep)
        (frankWolfeStateWith greedy ε (stepOccupancyPair dHatStep) π₀ t) := by
    by_cases hA2 : 2 ≤ Fintype.card A
    · have hS1 : 1 ≤ Fintype.card S := Fintype.card_pos
      have hSA2 : 2 ≤ Fintype.card (S × A) := by rw [Fintype.card_prod]; nlinarith
      by_cases hKH2 : 2 ≤ K * H
      · have hsum' : ∀ π, (∑ p : S × A, stepOccupancyPair dHatStep π p) ≤ 1 := fun π ↦ by
          simp [Fintype.sum_prod_type, hd_sum]
        obtain ⟨t, ht, hstop⟩ := exists_le_isFrankWolfeStoppedWith_frankWolfeStateWith greedy
          hSA2 hε zero_le_one hd' hsum' π₀
        refine ⟨t, ht.trans (Nat.floor_mono ?_), hstop⟩
        have hSA_cast : (2 : ℝ) ≤ Fintype.card (S × A) := Nat.ofNat_le_cast.mpr hSA2
        have hKH_cast : (2 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by exact_mod_cast hKH2
        simpa [ε, Fintype.card_prod] using
          fw_tmax_bound (D := (Fintype.card (S × A) : ℝ)) (by positivity) zero_le_one
            (by linarith) hKH_cast
      · have hKH1 : K * H = 1 := by nlinarith
        have hε1 : ε = 1 := by simp [ε, (show (K : ℝ) * H = 1 by exact_mod_cast hKH1)]
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [frankWolfeStateWith_zero, hε1]
        refine isFrankWolfeStoppedWith_of_eps_eq_one hd' (fun π ↦ ?_) (PMF.pure π₀)
        simp only [Fintype.sum_prod_type, stepOccupancyPair_apply]
        exact (hd_sum π).trans (by exact_mod_cast (show 1 ≤ Fintype.card (S × A) by omega))
    · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [frankWolfeStateWith_zero]
      exact isFrankWolfeStoppedWith_pure_of_subsingleton hε hd' π₀
  obtain ⟨t, ht, hstop⟩ := hsuff
  exact ⟨⟨t, ht, hstop⟩, isFrankWolfeStoppedWith_frankWolfeStateWith_of_le hstop ht⟩

/-- **Termination of the step-wise Frank–Wolfe subroutine** within `algSubroutineStepTmax K H S A`
iterations, together with `IsFrankWolfeStopped` at its returned mixture. -/
theorem algSubroutineStep_terminates [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1) :
    (∃ t ≤ algSubroutineStepTmax K H S A,
      IsFrankWolfeStopped (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (frankWolfeState (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (Classical.arbitrary (Fin H → S → A)) t)) ∧
      IsFrankWolfeStopped (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
        (algSubroutineStep K H dHatStep) :=
  algSubroutineStepWith_terminates _ hK hH hd hd_sum

/-- **Step-wise near-optimality ratio bound** for `algSubroutineStepWith`: whenever `greedy`
attains the maximum of `logDesignFirstVar` at the returned mixture, `g(π, dHatStep, μ̂^h) ≤ 2|S||A|`
for every deterministic policy `π`. -/
theorem algSubroutineStepWith_ratio_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1)
    (hgreedy : ∀ π : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (algSubroutineStepWith K H greedy dHatStep).toProbDist π ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (algSubroutineStepWith K H greedy dHatStep).toProbDist
          (greedy (algSubroutineStepWith K H greedy dHatStep)))
    (π : Fin H → S → A) :
    (∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + dHatStep π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineStepWith K H greedy dHatStep) π').toReal * dHatStep π' s a)) ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hstop := (algSubroutineStepWith_terminates greedy hK hH hd hd_sum).2
  have hle := (isFrankWolfeStoppedWith_iff_forall_le hgreedy |>.mp hstop) π
  rw [logDesignRatioPMF_stepOccupancyPair, Fintype.card_prod, Nat.cast_mul, ← mul_assoc] at hle
  exact hle

/-- **Step-wise near-optimality ratio bound**: the exploration distribution
`μ̂^h = algSubroutineStep K H dHatStep` satisfies `g(π, dHatStep, μ̂^h) ≤ 2 * |S| * |A|` for every
deterministic policy `π`. -/
theorem algSubroutineStep_ratio_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1)
    (π : Fin H → S → A) :
    (∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + dHatStep π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineStep K H dHatStep) π').toReal * dHatStep π' s a)) ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  algSubroutineStepWith_ratio_le _ hK hH hd hd_sum
    (le_logDesignFirstVar_frankWolfeGreedyPolicy _ _ _) π

/-- **Step-wise first-variation bound** for `algSubroutineStepWith`:
`δf(μ̂^h)(π) ≤ 2 * |S| * |A|` for every deterministic policy `π`. -/
theorem algSubroutineStepWith_firstVar_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1)
    (hgreedy : ∀ π : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (algSubroutineStepWith K H greedy dHatStep).toProbDist π ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (stepOccupancyPair dHatStep)
          (algSubroutineStepWith K H greedy dHatStep).toProbDist
          (greedy (algSubroutineStepWith K H greedy dHatStep)))
    (π : Fin H → S → A) :
    (∑ s : S, ∑ a : A,
      dHatStep π s a /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineStepWith K H greedy dHatStep) π').toReal * dHatStep π' s a)) ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hε : 0 ≤ 1 / ((K : ℝ) * (H : ℝ)) := by positivity
  have hle := logDesignFirstVar_le_logDesignRatio hε
    (algSubroutineStepWith K H greedy dHatStep).toProbDist_nonneg
    (dHat := stepOccupancyPair dHatStep) (fun π' p ↦ by simp [hd]) π
  rw [← logDesignFirstVarPMF_def, ← logDesignRatioPMF_def,
    logDesignFirstVarPMF_stepOccupancyPair, logDesignRatioPMF_stepOccupancyPair] at hle
  exact hle.trans (algSubroutineStepWith_ratio_le greedy hK hH hd hd_sum hgreedy π)

/-- **Step-wise first-variation bound**: `μ̂^h = algSubroutineStep K H dHatStep` satisfies
`δf(μ̂^h)(π) ≤ 2 * |S| * |A|` for every deterministic policy `π`. -/
theorem algSubroutineStep_firstVar_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHatStep : (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ π s a, 0 ≤ dHatStep π s a)
    (hd_sum : ∀ π, (∑ s : S, ∑ a : A, dHatStep π s a) ≤ 1)
    (π : Fin H → S → A) :
    (∑ s : S, ∑ a : A,
      dHatStep π s a /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineStep K H dHatStep) π').toReal * dHatStep π' s a)) ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  algSubroutineStepWith_firstVar_le _ hK hH hd hd_sum
    (le_logDesignFirstVar_frankWolfeGreedyPolicy _ _ _) π

/-- **Termination of `algSubroutineBehaviorWith`** within `algSubroutineBehaviorTmax K H S A`
iterations, together with `IsFrankWolfeStoppedWith` at its returned behavior policy mixture. -/
theorem algSubroutineBehaviorWith_terminates [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1) :
    (∃ t ≤ algSubroutineBehaviorTmax K H S A,
      IsFrankWolfeStoppedWith greedy (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (frankWolfeStateWith greedy (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (Classical.arbitrary (Fin H → S → A)) t)) ∧
      IsFrankWolfeStoppedWith greedy (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (algSubroutineBehaviorWith K H greedy dHat) := by
  let ε := 1 / ((K : ℝ) * (H : ℝ))
  let π₀ := Classical.arbitrary (Fin H → S → A)
  have hε : 0 < ε := by positivity
  have hd' : ∀ π (x : Fin H × S × A), 0 ≤ mdpOccupancyTriple dHat π x :=
    fun π x ↦ by simp [hd]
  have hsum_H : ∀ π, (∑ x : Fin H × S × A, mdpOccupancyTriple dHat π x) ≤ (H : ℝ) := fun π ↦ by
    simp only [Fintype.sum_prod_type, mdpOccupancyTriple_apply]
    calc (∑ h : Fin H, ∑ s : S, ∑ a : A, dHat h π s a) ≤ ∑ _h : Fin H, (1 : ℝ) :=
          Finset.sum_le_sum fun h _ ↦ hd_sum h π
      _ = (H : ℝ) := by simp
  have hsuff : ∃ t ≤ algSubroutineBehaviorTmax K H S A,
      IsFrankWolfeStoppedWith greedy ε (mdpOccupancyTriple dHat)
        (frankWolfeStateWith greedy ε (mdpOccupancyTriple dHat) π₀ t) := by
    by_cases hA2 : 2 ≤ Fintype.card A
    · have hS1 : 1 ≤ Fintype.card S := Fintype.card_pos
      have hSA2 : 2 ≤ Fintype.card (S × A) := by rw [Fintype.card_prod]; nlinarith
      have hHSA2 : 2 ≤ Fintype.card (Fin H × S × A) := by
        rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
      by_cases hKH2 : 2 ≤ K * H
      · obtain ⟨t, ht, hstop⟩ := exists_le_isFrankWolfeStoppedWith_frankWolfeStateWith greedy
          hHSA2 hε (Nat.cast_nonneg H) hd' hsum_H π₀
        refine ⟨t, ht.trans (Nat.floor_mono ?_), hstop⟩
        have hSA_cast : (2 : ℝ) ≤ Fintype.card (S × A) := Nat.ofNat_le_cast.mpr hSA2
        have hcard : (Fintype.card (Fin H × S × A) : ℝ) =
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) := by
          simp [Fintype.card_prod]; ring
        have h2H : 2 * (H : ℝ) ≤ (Fintype.card (Fin H × S × A) : ℝ) := by
          rw [hcard, show (Fintype.card S : ℝ) * (Fintype.card A : ℝ) =
              (Fintype.card (S × A) : ℝ) by simp [Fintype.card_prod]]
          exact mul_le_mul_of_nonneg_right hSA_cast (Nat.cast_nonneg H)
        have hbw := fw_tmax_bound (D := (Fintype.card (Fin H × S × A) : ℝ))
          (by positivity) (Nat.cast_nonneg H) h2H
          (by exact_mod_cast hKH2 : (2 : ℝ) ≤ (K : ℝ) * (H : ℝ))
        simpa [ε] using hbw.trans_eq (by rw [hcard])
      · have hKH1 : K * H = 1 := by nlinarith
        have hK1 : K = 1 := by nlinarith
        have hH1 : H = 1 := by nlinarith
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [frankWolfeStateWith_zero, show ε = 1 by simp [ε, hK1, hH1]]
        refine isFrankWolfeStoppedWith_of_eps_eq_one hd' (fun π ↦ ?_) (PMF.pure π₀)
        calc (∑ x : Fin H × S × A, mdpOccupancyTriple dHat π x) ≤ (H : ℝ) := hsum_H π
          _ = 1 := by simp [hH1]
          _ ≤ (Fintype.card (Fin H × S × A) : ℝ) := by
              exact_mod_cast (show 1 ≤ Fintype.card (Fin H × S × A) by omega)
    · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [frankWolfeStateWith_zero]
      exact isFrankWolfeStoppedWith_pure_of_subsingleton hε hd' π₀
  obtain ⟨t, ht, hstop⟩ := hsuff
  exact ⟨⟨t, ht, hstop⟩, isFrankWolfeStoppedWith_frankWolfeStateWith_of_le hstop ht⟩

/-- **Termination of the full-horizon Frank–Wolfe subroutine** within
`algSubroutineBehaviorTmax K H S A` iterations, together with `IsFrankWolfeStopped` at its
returned behavior policy mixture. -/
theorem algSubroutineBehavior_terminates [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1) :
    (∃ t ≤ algSubroutineBehaviorTmax K H S A,
      IsFrankWolfeStopped (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (frankWolfeState (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (Classical.arbitrary (Fin H → S → A)) t)) ∧
      IsFrankWolfeStopped (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
        (algSubroutineBehavior K H dHat) :=
  algSubroutineBehaviorWith_terminates _ hK hH hd hd_sum

/-- **Full-horizon near-optimality ratio bound** for `algSubroutineBehaviorWith`: whenever
`greedy` attains the maximum of `logDesignFirstVar` at the returned mixture,
`g(π, dHat, μ̂_b) ≤ 2 * H * |S| * |A|` for every deterministic policy `π`. -/
theorem algSubroutineBehaviorWith_ratio_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1)
    (hgreedy : ∀ π : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (algSubroutineBehaviorWith K H greedy dHat).toProbDist π ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (algSubroutineBehaviorWith K H greedy dHat).toProbDist
          (greedy (algSubroutineBehaviorWith K H greedy dHat)))
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + dHat h π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineBehaviorWith K H greedy dHat) π').toReal * dHat h π' s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hstop := (algSubroutineBehaviorWith_terminates greedy hK hH hd hd_sum).2
  have hle := (isFrankWolfeStoppedWith_iff_forall_le hgreedy |>.mp hstop) π
  rw [logDesignRatioPMF_mdpOccupancyTriple, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_mul] at hle
  linarith

/-- **Full-horizon near-optimality ratio bound**: the behavior distribution
`μ̂_b = algSubroutineBehavior K H dHat` satisfies `g(π, dHat, μ̂_b) ≤ 2 * H * |S| * |A|` for every
deterministic policy `π`. -/
theorem algSubroutineBehavior_ratio_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1)
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      (1 / ((K : ℝ) * (H : ℝ)) + dHat h π s a) /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineBehavior K H dHat) π').toReal * dHat h π' s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  algSubroutineBehaviorWith_ratio_le _ hK hH hd hd_sum
    (le_logDesignFirstVar_frankWolfeGreedyPolicy _ _ _) π

/-- **Full-horizon first-variation bound** for `algSubroutineBehaviorWith`:
`δf(μ̂_b)(π) ≤ 2 * H * |S| * |A|` for every deterministic policy `π`. -/
theorem algSubroutineBehaviorWith_firstVar_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (greedy : PMF (Fin H → S → A) → (Fin H → S → A))
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1)
    (hgreedy : ∀ π : Fin H → S → A,
      logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (algSubroutineBehaviorWith K H greedy dHat).toProbDist π ≤
        logDesignFirstVar (1 / ((K : ℝ) * (H : ℝ))) (mdpOccupancyTriple dHat)
          (algSubroutineBehaviorWith K H greedy dHat).toProbDist
          (greedy (algSubroutineBehaviorWith K H greedy dHat)))
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      dHat h π s a /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineBehaviorWith K H greedy dHat) π').toReal * dHat h π' s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  have hε : 0 ≤ 1 / ((K : ℝ) * (H : ℝ)) := by positivity
  have hle := logDesignFirstVar_le_logDesignRatio hε
    (algSubroutineBehaviorWith K H greedy dHat).toProbDist_nonneg
    (dHat := mdpOccupancyTriple dHat) (fun π' x ↦ by simp [hd]) π
  rw [← logDesignFirstVarPMF_def, ← logDesignRatioPMF_def,
    logDesignFirstVarPMF_mdpOccupancyTriple, logDesignRatioPMF_mdpOccupancyTriple] at hle
  exact hle.trans (algSubroutineBehaviorWith_ratio_le greedy hK hH hd hd_sum hgreedy π)

/-- **Full-horizon first-variation bound**: `μ̂_b = algSubroutineBehavior K H dHat` satisfies
`δf(μ̂_b)(π) ≤ 2 * H * |S| * |A|` for every deterministic policy `π`. -/
theorem algSubroutineBehavior_firstVar_le [Nonempty S] [Nonempty A] {K H : ℕ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) {dHat : Fin H → (Fin H → S → A) → S → A → ℝ}
    (hd : ∀ h π s a, 0 ≤ dHat h π s a)
    (hd_sum : ∀ h π, (∑ s : S, ∑ a : A, dHat h π s a) ≤ 1)
    (π : Fin H → S → A) :
    (∑ h : Fin H, ∑ s : S, ∑ a : A,
      dHat h π s a /
        (1 / ((K : ℝ) * (H : ℝ)) +
          ∑ π' : Fin H → S → A,
            ((algSubroutineBehavior K H dHat) π').toReal * dHat h π' s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
  algSubroutineBehaviorWith_firstVar_le _ hK hH hd hd_sum
    (le_logDesignFirstVar_frankWolfeGreedyPolicy _ _ _) π

end MDPSubroutines

/-! ### 4. Lower sample count threshold formulas, active-triple bounds, and witnesses -/

section LowerSampleBounds

/-- Real-valued lower sample count threshold:
`max ((K / 4) * meanDHat - K * ξ / (8 * N) - 3 * Real.log (H * S * A / δ)) 0`. -/
noncomputable def lowerSampleBoundReal (K N : ℕ) (ξ δ : ℝ) (H S A : ℕ)
    (meanDHat : ℝ) : ℝ :=
  max ((K : ℝ) / 4 * meanDHat - (K : ℝ) * ξ / (8 * (N : ℝ)) -
    3 * Real.log ((H * S * A : ℝ) / δ)) 0

/-- Unfolding formula for `Papers.arxiv_2304_07278.lowerSampleBoundReal`. -/
lemma lowerSampleBoundReal_def (K N : ℕ) (ξ δ : ℝ) (H S A : ℕ) (meanDHat : ℝ) :
    lowerSampleBoundReal K N ξ δ H S A meanDHat =
      max ((K : ℝ) / 4 * meanDHat - (K : ℝ) * ξ / (8 * (N : ℝ)) -
        3 * Real.log ((H * S * A : ℝ) / δ)) 0 := by rfl

/-- Natural-number floor of `Papers.arxiv_2304_07278.lowerSampleBoundReal`. -/
noncomputable def lowerSampleBoundNat (K N : ℕ) (ξ δ : ℝ) (H S A : ℕ) (meanDHat : ℝ) : ℕ :=
  ⌊lowerSampleBoundReal K N ξ δ H S A meanDHat⌋₊

/-- Unfolding formula for `Papers.arxiv_2304_07278.lowerSampleBoundNat`. -/
lemma lowerSampleBoundNat_def (K N : ℕ) (ξ δ : ℝ) (H S A : ℕ) (meanDHat : ℝ) :
    lowerSampleBoundNat K N ξ δ H S A meanDHat =
      ⌊lowerSampleBoundReal K N ξ δ H S A meanDHat⌋₊ := by rfl

lemma lowerSampleBoundReal_nonneg (K N : ℕ) (ξ δ : ℝ) (H S A : ℕ) (meanDHat : ℝ) :
    0 ≤ lowerSampleBoundReal K N ξ δ H S A meanDHat := le_max_right _ _

/-- Monotonicity of `lowerSampleBoundReal` in `meanDHat`. -/
theorem lowerSampleBoundReal_mono {K N : ℕ} {ξ δ : ℝ} {H S A : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    lowerSampleBoundReal K N ξ δ H S A x ≤ lowerSampleBoundReal K N ξ δ H S A y :=
  max_le_max_right 0 (by gcongr)

/-- Monotonicity of `lowerSampleBoundNat` in `meanDHat`. -/
theorem lowerSampleBoundNat_mono {K N : ℕ} {ξ δ : ℝ} {H S A : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    lowerSampleBoundNat K N ξ δ H S A x ≤ lowerSampleBoundNat K N ξ δ H S A y :=
  Nat.floor_mono (lowerSampleBoundReal_mono hxy)

/-- Upper bound `lowerSampleBoundReal K N ξ δ H S A meanDHat ≤ (K / 4) * meanDHat` whenever
`0 ≤ ξ`, `0 < δ ≤ 1`, and `1 ≤ H * S * A`. -/
theorem lowerSampleBoundReal_le_mul {K N : ℕ} {ξ δ : ℝ} {H S A : ℕ}
    (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hHSA : 1 ≤ H * S * A) (meanDHat : ℝ) :
    lowerSampleBoundReal K N ξ δ H S A meanDHat ≤ max ((K : ℝ) / 4 * meanDHat) 0 := by
  have h1_le_HSA : (1 : ℝ) ≤ H * S * A := by exact_mod_cast hHSA
  have hlog_nn : 0 ≤ Real.log ((H * S * A : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans h1_le_HSA))
  have hxi_nn : 0 ≤ (K : ℝ) * ξ / (8 * (N : ℝ)) := by positivity
  exact max_le_max_right 0 (by linarith)

/-- If `1 ≤ lowerSampleBoundNat K N ξ δ H S A meanDHat` (under `0 ≤ ξ`, `0 < δ ≤ 1`,
`1 ≤ H * S * A`), then `1 ≤ (K / 4) * meanDHat`. -/
theorem one_le_quarter_mul_of_one_le_lowerSampleBoundNat {K N : ℕ} {ξ δ : ℝ} {H S A : ℕ}
    (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hHSA : 1 ≤ H * S * A) {meanDHat : ℝ}
    (h1 : 1 ≤ lowerSampleBoundNat K N ξ δ H S A meanDHat) :
    1 ≤ (K : ℝ) / 4 * meanDHat := by
  have hreal : (1 : ℝ) ≤ lowerSampleBoundReal K N ξ δ H S A meanDHat := by
    exact_mod_cast (Nat.le_floor_iff (lowerSampleBoundReal_nonneg K N ξ δ H S A meanDHat)).mp h1
  have hle := hreal.trans (lowerSampleBoundReal_le_mul hξ hδ0 hδ1 hHSA meanDHat)
  rcases max_choice ((K : ℝ) / 4 * meanDHat) 0 with hmax | hmax <;> linarith

/-- **Active-triple cardinality bound**: under `0 ≤ ξ`, `0 < δ ≤ 1`, `1 ≤ H * S * A`,
`0 ≤ meanDHat`, and `∀ h, ∑ s, ∑ a, meanDHat h s a ≤ 1`, the number of triples `(h, s, a)` with
`1 ≤ lowerSampleBoundNat K N ξ δ H S A (meanDHat h s a)` is at most `K * H / 4`. -/
theorem card_activeTriples_le {K N H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hHSA : 1 ≤ H * Fintype.card S * Fintype.card A)
    {meanDHat : Fin H → S → A → ℝ} (hnn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hsum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1) :
    (Finset.univ.filter (fun x : Fin H × S × A ↦
      1 ≤ lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
        (meanDHat x.1 x.2.1 x.2.2))).card ≤ K * H / 4 := by
  classical
  let sAct := Finset.univ.filter (fun x : Fin H × S × A ↦
    1 ≤ lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
      (meanDHat x.1 x.2.1 x.2.2))
  have hcard_le : (sAct.card : ℝ) ≤ (K : ℝ) / 4 * (H : ℝ) := by
    calc (sAct.card : ℝ) = ∑ _x ∈ sAct, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ sAct, (K : ℝ) / 4 * meanDHat x.1 x.2.1 x.2.2 := Finset.sum_le_sum fun x hx ↦
          one_le_quarter_mul_of_one_le_lowerSampleBoundNat hξ hδ0 hδ1 hHSA
            (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : Fin H × S × A, (K : ℝ) / 4 * meanDHat x.1 x.2.1 x.2.2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (by positivity) (hnn x.1 x.2.1 x.2.2)
      _ = (K : ℝ) / 4 * ∑ h : Fin H, ∑ s : S, ∑ a : A, meanDHat h s a := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          exact congr_arg _ (Finset.sum_congr rfl fun h _ ↦ Fintype.sum_prod_type _)
      _ ≤ (K : ℝ) / 4 * (H : ℝ) := mul_le_mul_of_nonneg_left
          (calc (∑ h : Fin H, ∑ s : S, ∑ a : A, meanDHat h s a) ≤ ∑ _h : Fin H, (1 : ℝ) :=
              Finset.sum_le_sum fun h _ ↦ hsum h
            _ = (H : ℝ) := by simp) (by positivity)
  have h4 : 4 * sAct.card ≤ K * H := by
    exact_mod_cast (show ((4 * sAct.card : ℕ) : ℝ) ≤ ((K * H : ℕ) : ℝ) by push_cast; linarith)
  exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by rw [mul_comm]; exact h4)

/-- Corollary of `card_activeTriples_le`: the number of active triples is at most `K * H`. -/
theorem card_activeTriples_le_mul {K N H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hHSA : 1 ≤ H * Fintype.card S * Fintype.card A)
    {meanDHat : Fin H → S → A → ℝ} (hnn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hsum : ∀ h : Fin H, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1) :
    (Finset.univ.filter (fun x : Fin H × S × A ↦
      1 ≤ lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
        (meanDHat x.1 x.2.1 x.2.2))).card ≤ K * H :=
  (card_activeTriples_le hξ hδ0 hδ1 hHSA hnn hsum).trans (Nat.div_le_self _ _)

/-- **Episode threshold `9 ≤ K`** when `lowerSampleBoundReal > 0`, `2 ≤ H * S * A`, `0 < δ < 1`,
`0 ≤ ξ`, and `meanDHat ≤ 1`. -/
theorem nine_le_of_lowerSampleBoundReal_pos {K N H S A : ℕ} {ξ δ meanDHat : ℝ}
    (hHSA : 2 ≤ H * S * A) (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : meanDHat ≤ 1) (hpos : 0 < lowerSampleBoundReal K N ξ δ H S A meanDHat) :
    9 ≤ K := by
  have h2_le : (2 : ℝ) ≤ H * S * A := by exact_mod_cast hHSA
  have hlog_gt : 3 * Real.log 2 < 3 * Real.log ((H * S * A : ℝ) / δ) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
      (by norm_num)
  have hxi_nn : 0 ≤ (K : ℝ) * ξ / (8 * (N : ℝ)) := by positivity
  rcases lt_max_iff.mp hpos with hpos | h0
  · have hK4 : (K : ℝ) / 4 * meanDHat ≤ (K : ℝ) / 4 := mul_le_of_le_one_right (by positivity) hm
    have hK_gt : (8 : ℝ) < K := by linarith [Real.log_two_gt_d9]
    by_contra! hle
    have hK8 : (K : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp hle
    linarith
  · exact False.elim (lt_irrefl (0 : ℝ) h0)

/-- **Episode threshold `12 ≤ K`** when `1 ≤ lowerSampleBoundNat`, `2 ≤ H * S * A`, `0 < δ < 1`,
`0 ≤ ξ`, and `meanDHat ≤ 1`. -/
theorem twelve_le_of_one_le_lowerSampleBoundNat {K N H S A : ℕ} {ξ δ meanDHat : ℝ}
    (hHSA : 2 ≤ H * S * A) (hξ : 0 ≤ ξ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : meanDHat ≤ 1) (h1 : 1 ≤ lowerSampleBoundNat K N ξ δ H S A meanDHat) :
    12 ≤ K := by
  have hreal : (1 : ℝ) ≤ lowerSampleBoundReal K N ξ δ H S A meanDHat := by
    exact_mod_cast (Nat.le_floor_iff (lowerSampleBoundReal_nonneg K N ξ δ H S A meanDHat)).mp h1
  have h2_le : (2 : ℝ) ≤ H * S * A := by exact_mod_cast hHSA
  have hlog_gt : 3 * Real.log 2 < 3 * Real.log ((H * S * A : ℝ) / δ) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
      (by norm_num)
  have hxi_nn : 0 ≤ (K : ℝ) * ξ / (8 * (N : ℝ)) := by positivity
  rcases le_max_iff.mp hreal with hreal | h0
  · have hK4 : (K : ℝ) / 4 * meanDHat ≤ (K : ℝ) / 4 := mul_le_of_le_one_right (by positivity) hm
    have hK_gt : (11 : ℝ) < K := by linarith [Real.log_two_gt_d9]
    by_contra! hle
    have hK11 : (K : ℝ) ≤ 11 := by exact_mod_cast Nat.lt_succ_iff.mp hle
    linarith
  · norm_num at h0

/-! ### Nontrivial `Fin 2` witnesses -/

/-- Nontrivial witness on `Fin 2`: positive and negative examples of `IsFrankWolfeStopped` on
`Pol = Fin 2`, `ℐ = Fin 2`, with `ε = 1 / 4`, diagonal occupancy features, and `PMF.pure 0` vs
`binaryPrior (1 / 2)`. -/
theorem exists_nontrivial_isFrankWolfeStopped_and_not :
    ∃ (Pol ℐ : Type) (_ : Fintype Pol) (_ : Fintype ℐ) (_ : Nontrivial Pol) (_ : Nonempty Pol)
      (ε : ℝ) (dHat : Pol → ℐ → ℝ) (μGood μBad : PMF Pol),
      0 < ε ∧ (∀ π i, 0 ≤ dHat π i) ∧
        IsFrankWolfeStopped ε dHat μGood ∧ ¬ IsFrankWolfeStopped ε dHat μBad := by
  let d : Fin 2 → Fin 2 → ℝ := fun π i ↦ if π = i then 1 else 0
  let μGood : PMF (Fin 2) := (isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  let μBad : PMF (Fin 2) := PMF.pure 0
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    1 / 4, d, μGood, μBad, by norm_num, fun π i ↦ by dsimp [d]; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [isFrankWolfeStopped_iff_forall_le]
    intro π; fin_cases π <;>
    · simp only [logDesignRatioPMF_apply, d, μGood, IsProbDist.toPMF_apply,
        Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]; norm_num
  · rw [isFrankWolfeStopped_iff_forall_le]; push Not
    refine ⟨1, ?_⟩
    simp only [logDesignRatioPMF_apply, d, μBad, PMF.pure_apply, Fin.sum_univ_two]; norm_num

/-- Nontrivial witness for active and inactive lower sample bounds (`1 ≤ lowerSampleBoundNat` vs
`lowerSampleBoundNat = 0`) on `Fin 2` state and action spaces. -/
theorem exists_nontrivial_lowerSampleBoundNat_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (K N H : ℕ) (ξ δ : ℝ) (meanDHat : Fin H → S → A → ℝ) (s₀ s₁ : S) (a₀ a₁ : A)
      (h₀ : Fin H),
      1 ≤ K ∧ 1 ≤ H ∧ 0 ≤ ξ ∧ 0 < δ ∧ δ < 1 ∧
        (∀ h s a, 0 ≤ meanDHat h s a) ∧ (∀ h, (∑ s : S, ∑ a : A, meanDHat h s a) ≤ 1) ∧
        1 ≤ lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
          (meanDHat h₀ s₀ a₀) ∧
        lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
          (meanDHat h₀ s₁ a₁) = 0 := by
  let m : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ s a ↦ if s = 0 ∧ a = 0 then 1 else 0
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    80, 100, 1, 1, 1 / 2, m, 0, 1, 0, 1, ⟨0, by decide⟩,
    by decide, by decide, zero_le_one, by norm_num, by norm_num,
    fun h s a ↦ by dsimp [m]; split_ifs <;> norm_num,
    fun h ↦ by simp only [m, Fin.sum_univ_two, Fin.isValue]; norm_num, ?_, ?_⟩
  · rw [lowerSampleBoundNat_def,
      Nat.le_floor_iff (lowerSampleBoundReal_nonneg _ _ _ _ _ _ _ _),
      lowerSampleBoundReal_def, le_max_iff]
    left
    have hlog8 : Real.log 8 < 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    have hm0 : m ⟨0, by decide⟩ 0 0 = 1 := rfl
    simp only [Fintype.card_fin, hm0, Nat.cast_ofNat, Nat.cast_one,
      show ((1 : ℝ) * 2 * 2) / (1 / 2 : ℝ) = 8 by norm_num]
    norm_num; linarith
  · rw [lowerSampleBoundNat_def, Nat.floor_eq_zero, lowerSampleBoundReal_def]
    have hlog8 : 0 ≤ Real.log ((1 * 2 * 2 : ℝ) / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    have hm1 : m ⟨0, by decide⟩ 1 1 = 0 := by simp [m]
    simp only [Fintype.card_fin, hm1, Nat.cast_ofNat, Nat.cast_one]
    rw [max_eq_right (by linarith)]; exact zero_lt_one

end LowerSampleBounds

end Papers.arxiv_2304_07278
