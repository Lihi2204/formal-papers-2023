module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mark Edelman, Avigayil B. Helman, and Rasa Smidtaite, "Bifurcations and transition to chaos in
generalized fractional maps of the orders 0 < α < 1", arXiv:2303.02501 (v1), DOI
10.1063/5.0151812, https://arxiv.org/abs/2303.02501v1. Original paper copyright (c) 2023 Mark
Edelman, Avigayil B. Helman, and Rasa Smidtaite, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_02501.AsymptoticCycles

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Explicit Cycle-Coefficient Evaluations and Analytic Kernel Bounds

Formalizes closed-form period-$2$ cycle-coefficient evaluations and certified numerical bounds
supporting Sections 2 and 4 (Tables 1 and 2) of `arXiv:2303.02501v1`:

* `cycleCoeff_two_one_pos_of_strictAnti`: strict positivity of $S_{2, 2}$ for any strictly
  decreasing kernel in $\mathbb{D}^0(\mathbb{N}_1)$.
* `cesaroKernel_alternating_tsum`, `cycleCoeff_fallingFactorialKernel_two_one`,
  `cycleCoeff_fallingFactorialKernel_two_zero`,
  `cycleCoeff_fallingFactorialKernel_one_half_two_one`: exact alternating series
  $\sum_{k=0}^\infty (k^\alpha(2k) - k^\alpha(2k+1)) = 2^{-\alpha}$ and exact evaluations
  $S_{2, 2} = \Gamma(\alpha) 2^{-\alpha}$, $S_{1, 2} = -\Gamma(\alpha) 2^{-\alpha}$ for the
  falling-factorial kernel ($0 < \alpha < 1$), specializing at $\alpha = 1/2$ to
  $\sqrt{\pi} / \sqrt{2}$.
* `cycleCoeff_powerLawKernel_two_one`, `cycleCoeff_powerLawKernel_two_zero`,
  `powerLawKernel_pair_strict_anti`, `cycleCoeff_powerLawKernel_two_one_bounds`: series form,
  positivity, step-convexity via the mean value theorem, and rigorous tail brackets
  $P_N + \frac{1}{2}(2N+1)^{\alpha-1} < S_{2, 2} < P_N + \frac{1}{2}(2N)^{\alpha-1}$ for the
  power-law kernel ($0 < \alpha < 1$, $N \ge 1$).
* `cycleCoeff_powerLawKernel_one_half_two_one_bounds`,
  `powerLaw_one_half_bifurcation_param_bounds`: certified interval bounds
  $S_{2, 2} \in [12063/20000, 24269/40000]$ and $1 + \Gamma(1/2)/S_{2, 2} \in (3.92, 3.94)$ at
  $\alpha = 1/2$, covering the $n = 1$ entry of Table 2.

## Source correspondence

* `BifurcationsCSMar.tex` (, ,
  `arXiv:2303.02501v1`):
  - , : `cycleCoeff_fallingFactorialKernel_two_one`,
    `cycleCoeff_fallingFactorialKernel_two_zero`.
  - , , :
    `cycleCoeff_powerLawKernel_two_one`, `cycleCoeff_powerLawKernel_two_one_bounds`,
    `powerLaw_one_half_bifurcation_param_bounds`.

## Formalization Notes

None for these kernel evaluations (`fallingFactorialKernel` and `powerLawKernel` satisfy
$U(k) = 0$ for $k \le 0$ and $\lim_{k \to \infty} U(k) = 0$ when $0 < \alpha < 1$).
-/

public section

open Filter Topology

namespace Papers.arxiv_2303_02501

/-! ### General Positivity of S_{2, 2} -/

/-- For any kernel `U ∈ \mathbb{D}^0(\mathbb{N}_1)` that is strictly decreasing on positive
integers, `cycleCoeff U 2 1` is strictly positive. -/
theorem cycleCoeff_two_one_pos_of_strictAnti {U : ℤ → ℝ}
    (hU_diff : isDivergentDiffSpace 0 U)
    (hU_anti : ∀ m n : ℤ, 0 < m → m < n → U n < U m) :
    0 < cycleCoeff U 2 1 := by
  have hsum0 := summable_cycleCoeff_of_isDivergentDiffSpace hU_diff (l := 2) (by norm_num) 1
  have hsum : Summable (fun k : ℕ ↦
      U ((2 : ℤ) * (k : ℤ) + 1) - U ((2 : ℤ) * (k : ℤ) + 2)) := by
    refine hsum0.congr fun k ↦ ?_
    simp only [Nat.cast_ofNat, Nat.cast_one]
    ring_nf
  have hnonneg : ∀ k : ℕ, 0 ≤ U ((2 : ℤ) * (k : ℤ) + 1) - U ((2 : ℤ) * (k : ℤ) + 2) := fun k ↦
    sub_nonneg.mpr (hU_anti ((2 : ℤ) * (k : ℤ) + 1) ((2 : ℤ) * (k : ℤ) + 2)
      (by omega) (by omega)).le
  have h0_pos : 0 < U ((2 : ℤ) * (0 : ℤ) + 1) - U ((2 : ℤ) * (0 : ℤ) + 2) :=
    sub_pos.mpr (hU_anti 1 2 zero_lt_one (by norm_num))
  have htsum_eq : cycleCoeff U 2 1 =
      ∑' k : ℕ, (U ((2 : ℤ) * (k : ℤ) + 1) - U ((2 : ℤ) * (k : ℤ) + 2)) := by
    rw [cycleCoeff_def]
    refine tsum_congr fun k ↦ ?_
    simp only [Nat.cast_ofNat, Nat.cast_one]
    ring_nf
  have hle : U ((2 : ℤ) * (0 : ℤ) + 1) - U ((2 : ℤ) * (0 : ℤ) + 2) ≤ cycleCoeff U 2 1 := by
    rw [htsum_eq]
    simpa using hsum.le_tsum 0 fun k _ ↦ hnonneg k
  exact lt_of_lt_of_le h0_pos hle

/-! ### Falling-Factorial Kernel Cycle Coefficients -/

private lemma cesaroKernel_alternating_summable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun k : ℕ ↦
      DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1) := fun k ↦
    sub_nonneg.mpr (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le (2 * k))
  refine summable_of_sum_range_le hnonneg (c := 1) fun N ↦ ?_
  have hle_tel : ∀ k : ℕ,
      DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1) ≤
      DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * (k + 1)) := fun k ↦ by
    have h2 : DiscreteFractional.cesaroKernel α (2 * k + 2) ≤
        DiscreteFractional.cesaroKernel α (2 * k + 1) :=
      DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le (2 * k + 1)
    have heq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [heq]
    linarith
  calc
    ∑ k ∈ Finset.range N, (DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) ≤
        ∑ k ∈ Finset.range N, (DiscreteFractional.cesaroKernel α (2 * k) -
          DiscreteFractional.cesaroKernel α (2 * (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hle_tel k
    _ = DiscreteFractional.cesaroKernel α 0 - DiscreteFractional.cesaroKernel α (2 * N) := by
      simpa using Finset.sum_range_sub' (fun k ↦ DiscreteFractional.cesaroKernel α (2 * k)) N
    _ ≤ 1 := by
      have hc0 : DiscreteFractional.cesaroKernel α 0 = 1 :=
        DiscreteFractional.cesaroKernel_zero_right α
      have hcN : 0 ≤ DiscreteFractional.cesaroKernel α (2 * N) :=
        DiscreteFractional.cesaroKernel_nonneg hα0.le (2 * N)
      linarith

private lemma hasSum_one_add_rpow_cesaroKernel {α r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * DiscreteFractional.cesaroKernel α n * r ^ n)
      ((1 + r) ^ (-α)) := by
  have heball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
    exact ENNReal.ofReal_lt_one.mpr hr.2
  have hpow := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -α)).hasSum heball
  rw [zero_add] at hpow
  refine hpow.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hneg := Ring.choose_neg' α n
  have hz : (Int.negOnePow n • Ring.multichoose α n : ℝ) =
      (-1 : ℝ) ^ n * DiscreteFractional.cesaroKernel α n := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
      DiscreteFractional.cesaroKernel_apply]
  rw [← hz, ← hneg]

private lemma hasSum_one_sub_rpow_cesaroKernel {α r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ DiscreteFractional.cesaroKernel α n * r ^ n) ((1 - r) ^ (-α)) := by
  have heball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
    exact ENNReal.ofReal_lt_one.mpr hr.2
  have hpow := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero α).hasSum heball
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith [hr.2] : 0 ≤ 1 - r)] at hpow
  refine hpow.congr_fun fun n ↦ ?_
  rw [DiscreteFractional.cesaroKernel_apply, Ring.multichoose_eq]
  simp [smul_eq_mul, mul_comm]

private lemma cesaroKernel_gap_bound {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (1 + r) ^ (-α) - ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) * r ^ (2 * k) ∧
      (1 + r) ^ (-α) - ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) * r ^ (2 * k) ≤
        (1 - r) ^ (1 - α) := by
  have hsum_alt := hasSum_one_add_rpow_cesaroKernel (α := α) hr
  have hsum_pos := hasSum_one_sub_rpow_cesaroKernel (α := α) hr
  have h_even_alt : Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ (2 * k) * DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) :=
    hsum_alt.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have h_odd_alt : Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ (2 * k + 1) * DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1)) :=
    hsum_alt.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have h_even_pos :
      Summable (fun k : ℕ ↦ DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) :=
    hsum_pos.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have h_odd_pos : Summable (fun k : ℕ ↦
      DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1)) :=
    hsum_pos.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have h_odd_r2k : Summable (fun k : ℕ ↦
      DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k)) := by
    refine h_even_pos.of_nonneg_of_le (fun k ↦ mul_nonneg
        (DiscreteFractional.cesaroKernel_nonneg hα0.le _) (pow_nonneg hr.1.le _)) fun k ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le (2 * k))
      (pow_nonneg hr.1.le _)
  have hG_eq : (1 + r) ^ (-α) =
      (∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) -
        ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1) := by
    rw [← hsum_alt.tsum_eq,
      ← tsum_even_add_odd (f := fun n ↦ (-1 : ℝ) ^ n * DiscreteFractional.cesaroKernel α n * r ^ n)
        h_even_alt h_odd_alt]
    have h1 : (∑' k : ℕ,
        (-1 : ℝ) ^ (2 * k) * DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) =
        ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k) := by
      refine tsum_congr fun k ↦ ?_
      rw [pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) *
        DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1)) =
        -∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      ring
    rw [h1, h2, sub_eq_add_neg]
  have hF_eq : (∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1)) * r ^ (2 * k)) =
      (∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) -
        ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k) := by
    rw [← h_even_pos.tsum_sub h_odd_r2k]
    refine tsum_congr fun k ↦ ?_
    ring
  have hmul_r : (∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1)) =
      r * ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ']
    ring
  have hgap_eq :
      (1 + r) ^ (-α) - ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) * r ^ (2 * k) =
      (1 - r) * ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k) := by
    let E : ℝ := ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)
    let O : ℝ := ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k)
    rw [hG_eq, hF_eq, hmul_r]
    change (E - r * O) - (E - O) = (1 - r) * O
    ring
  have heven_le_all :
      ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k) ≤ (1 - r) ^ (-α) := by
    rw [← hsum_pos.tsum_eq]
    have hsub_eq :
        (∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k)) +
          (∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1)) =
          ∑' n : ℕ, DiscreteFractional.cesaroKernel α n * r ^ n :=
      tsum_even_add_odd (f := fun n ↦ DiscreteFractional.cesaroKernel α n * r ^ n)
        h_even_pos h_odd_pos
    have hodd_nonneg :
        0 ≤ ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k + 1) :=
      tsum_nonneg fun k ↦ mul_nonneg (DiscreteFractional.cesaroKernel_nonneg hα0.le _)
        (pow_nonneg hr.1.le _)
    linarith
  have hodd_le_even :
      ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k) ≤
        ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k) * r ^ (2 * k) :=
    h_odd_r2k.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le (2 * k))
      (pow_nonneg hr.1.le _)) h_even_pos
  have hodd_nonneg :
      0 ≤ ∑' k : ℕ, DiscreteFractional.cesaroKernel α (2 * k + 1) * r ^ (2 * k) :=
    tsum_nonneg fun k ↦ mul_nonneg (DiscreteFractional.cesaroKernel_nonneg hα0.le _)
      (pow_nonneg hr.1.le _)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hpow_eq : (1 - r) * (1 - r) ^ (-α) = (1 - r) ^ (1 - α) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (1 - r)]
    rw [← Real.rpow_add h1mr_pos]
    simp only [sub_eq_add_neg]
  rw [hgap_eq]
  refine ⟨mul_nonneg h1mr_pos.le hodd_nonneg, ?_⟩
  rw [← hpow_eq]
  exact mul_le_mul_of_nonneg_left (hodd_le_even.trans heven_le_all) h1mr_pos.le

/-- **Alternating Cesàro-kernel identity**: for $0 < \alpha < 1$,
$\sum_{k=0}^\infty \bigl(k^\alpha(2k) - k^\alpha(2k+1)\bigr) = 2^{-\alpha}$. -/
theorem cesaroKernel_alternating_tsum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1)) = (2 : ℝ) ^ (-α) := by
  have hsum_lim : Summable (fun k : ℕ ↦
      DiscreteFractional.cesaroKernel α (2 * k) -
        DiscreteFractional.cesaroKernel α (2 * k + 1)) :=
    cesaroKernel_alternating_summable hα0 hα1
  let F : ℝ → ℝ := fun r ↦ ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1)) * r ^ (2 * k)
  let G : ℝ → ℝ := fun r ↦ (1 + r) ^ (-α)
  have hF_tend : Tendsto F (𝓝[<] 1) (𝓝 (∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_lim (fun k ↦ ?_) ?_
    · have h1 : Tendsto (fun r : ℝ ↦ r ^ (2 * k)) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (2 * k))) :=
        ((continuous_pow (2 * k)).tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul h1)
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hmem] with r hr k
      have hc_nonneg : 0 ≤ DiscreteFractional.cesaroKernel α (2 * k) -
          DiscreteFractional.cesaroKernel α (2 * k + 1) :=
        sub_nonneg.mpr (DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0.le hα1.le (2 * k))
      have hr_pow_nonneg : 0 ≤ r ^ (2 * k) := pow_nonneg hr.1.le (2 * k)
      have hr_pow_le : r ^ (2 * k) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hr_pow_nonneg]
      exact mul_le_of_le_one_right hc_nonneg hr_pow_le
  have hG_tend : Tendsto G (𝓝[<] 1) (𝓝 ((2 : ℝ) ^ (-α))) := by
    have hcont : ContinuousAt G 1 := by
      refine ContinuousAt.rpow (continuous_const.add continuous_id).continuousAt
        continuousAt_const (Or.inl (by norm_num))
    simpa [G, one_add_one_eq_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1mr_tend : Tendsto (fun r : ℝ ↦ (1 - r) ^ (1 - α)) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      simpa [sub_self] using this.mono_left nhdsWithin_le_nhds
    have hpow0 : Tendsto (fun y : ℝ ↦ y ^ (1 - α)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ y ^ (1 - α)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα1).le
      simpa [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] using hc.continuousAt.tendsto (x := 0)
    exact hpow0.comp hsub
  have hgap_tend : Tendsto (fun r : ℝ ↦ G r - F r) (𝓝[<] 1) (𝓝 0) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1mr_tend
      (by filter_upwards [hmem] with r hr; exact (cesaroKernel_gap_bound hα0 hα1 hr).1)
      (by filter_upwards [hmem] with r hr; exact (cesaroKernel_gap_bound hα0 hα1 hr).2)
  have hsub_eq : (2 : ℝ) ^ (-α) - ∑' k : ℕ, (DiscreteFractional.cesaroKernel α (2 * k) -
      DiscreteFractional.cesaroKernel α (2 * k + 1)) = 0 :=
    tendsto_nhds_unique (hG_tend.sub hF_tend) hgap_tend
  exact (sub_eq_zero.mp hsub_eq).symm

/-- **Exact period-2 falling-factorial cycle coefficient** $S_{2, 2}$: for $0 < \alpha < 1$,
`cycleCoeff (fallingFactorialKernel α) 2 1 = Real.Gamma α * (2 : ℝ) ^ (-α)`. -/
theorem cycleCoeff_fallingFactorialKernel_two_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cycleCoeff (fallingFactorialKernel α) 2 1 = Real.Gamma α * (2 : ℝ) ^ (-α) := by
  rw [cycleCoeff_def, ← cesaroKernel_alternating_tsum hα0 hα1, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h1 : ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 1 := by
    push_cast; ring
  have h2 : (((2 * k : ℕ) : ℤ) + 1) + 1 = ((2 * k + 1 : ℕ) : ℤ) + 1 := by
    push_cast; ring
  rw [h1, h2, fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 (2 * k),
    fallingFactorialKernel_eq_gamma_mul_cesaroKernel hα0 (2 * k + 1), mul_sub]

/-- **Exact period-2 falling-factorial cycle coefficient** $S_{1, 2}$: for $0 < \alpha < 1$,
`cycleCoeff (fallingFactorialKernel α) 2 0 = -(Real.Gamma α * (2 : ℝ) ^ (-α))`. -/
theorem cycleCoeff_fallingFactorialKernel_two_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cycleCoeff (fallingFactorialKernel α) 2 0 = -(Real.Gamma α * (2 : ℝ) ^ (-α)) := by
  have hU_abs := abs_fwdDiff_summable_of_isDivergentDiffSpace
    (fallingFactorialKernel_mem_divergentDiffSpace hα0 hα1)
  have hsum := sum_cycleCoeff_eq_zero_of_tendsto_zero hU_abs (l := 2) (by norm_num)
    (fallingFactorialKernel_of_nonpos le_rfl) (tendsto_fallingFactorialKernel_zero hα0 hα1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, cycleCoeff_fallingFactorialKernel_two_one hα0 hα1]

/-- Positivity of `cycleCoeff (fallingFactorialKernel α) 2 1` for $0 < \alpha < 1$. -/
theorem cycleCoeff_fallingFactorialKernel_two_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < cycleCoeff (fallingFactorialKernel α) 2 1 := by
  rw [cycleCoeff_fallingFactorialKernel_two_one hα0 hα1]
  exact mul_pos (Real.Gamma_pos_of_pos hα0) (Real.rpow_pos_of_pos zero_lt_two _)

/-- Exact half-order evaluation at $\alpha = 1/2$:
`cycleCoeff (fallingFactorialKernel (1 / 2)) 2 1 = √π / √2`. -/
theorem cycleCoeff_fallingFactorialKernel_one_half_two_one :
    cycleCoeff (fallingFactorialKernel (1 / 2)) 2 1 = Real.sqrt Real.pi / Real.sqrt 2 := by
  rw [cycleCoeff_fallingFactorialKernel_two_one (by norm_num) (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-! ### Power-Law Kernel Cycle Coefficients and Table 2 Bounds -/

/-- Explicit alternating series representation of $S_{2, 2}$ for the power-law kernel. -/
theorem cycleCoeff_powerLawKernel_two_one {α : ℝ} :
    cycleCoeff (powerLawKernel α) 2 1 =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * k + 2 : ℕ) : ℝ) ^ (α - 1)) := by
  rw [cycleCoeff_def]
  refine tsum_congr fun k ↦ ?_
  have h1 : ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 1 := by
    push_cast; ring
  have h2 : (((2 * k : ℕ) : ℤ) + 1) + 1 = ((2 * k + 1 : ℕ) : ℤ) + 1 := by
    push_cast; ring
  rw [h1, h2, powerLawKernel_natCast_succ, powerLawKernel_natCast_succ]
  congr 1 <;> norm_cast

/-- Exact sum cancellation $S_{1, 2} = -S_{2, 2}$ for the power-law kernel when
$0 < \alpha < 1$. -/
theorem cycleCoeff_powerLawKernel_two_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cycleCoeff (powerLawKernel α) 2 0 = -cycleCoeff (powerLawKernel α) 2 1 := by
  have hU_abs := abs_fwdDiff_summable_of_isDivergentDiffSpace
    (powerLawKernel_mem_divergentDiffSpace hα0 hα1)
  have hsum := sum_cycleCoeff_eq_zero_of_tendsto_zero hU_abs (l := 2) (by norm_num)
    (powerLawKernel_of_nonpos le_rfl) (tendsto_powerLawKernel_zero hα1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Strict positivity of `cycleCoeff (powerLawKernel α) 2 1` for $0 < \alpha < 1$. -/
theorem cycleCoeff_powerLawKernel_two_one_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < cycleCoeff (powerLawKernel α) 2 1 :=
  cycleCoeff_two_one_pos_of_strictAnti (powerLawKernel_mem_divergentDiffSpace hα0 hα1)
    fun _ _ hm hmn ↦ powerLawKernel_strictAnti hα1 hm hmn

/-- Strict convexity of differences for $t \mapsto t^{\alpha - 1}$ when $0 < \alpha < 1$ and
$0 < x$: $(x + 1)^{\alpha - 1} - (x + 2)^{\alpha - 1} < x^{\alpha - 1} - (x + 1)^{\alpha - 1}$. -/
theorem powerLawKernel_pair_strict_anti {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    (x + 1) ^ (α - 1) - (x + 2) ^ (α - 1) < x ^ (α - 1) - (x + 1) ^ (α - 1) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (α - 1)
  let g' : ℝ → ℝ := fun t ↦ (α - 1) * t ^ (α - 1 - 1)
  have hcont1 : ContinuousOn g (Set.Icc x (x + 1)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt.continuousWithinAt
  have hderiv1 : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt g (g' t) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  have hcont2 : ContinuousOn g (Set.Icc (x + 1) (x + 2)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt.continuousWithinAt
  have hderiv2 : ∀ t ∈ Set.Ioo (x + 1) (x + 2), HasDerivAt g (g' t) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith) hcont1 hderiv1
  obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith) hcont2 hderiv2
  rw [add_sub_cancel_left, div_one] at hslope1
  rw [show x + 2 - (x + 1) = (1 : ℝ) by ring, div_one] at hslope2
  have hξ₁_pos : 0 < ξ₁ := by linarith [hξ₁.1]
  have hξ_lt : ξ₁ < ξ₂ := by linarith [hξ₁.2, hξ₂.1]
  have hexp_neg : 0 < -(α - 1 - 1) := by linarith
  have hrpow_gt : ξ₂ ^ (α - 1 - 1) < ξ₁ ^ (α - 1 - 1) := by
    rw [show α - 1 - 1 = -(-(α - 1 - 1)) by ring, Real.rpow_neg hξ₁_pos.le,
      Real.rpow_neg (hξ₁_pos.trans hξ_lt).le, ← one_div, ← one_div]
    refine (one_div_lt_one_div (Real.rpow_pos_of_pos (hξ₁_pos.trans hξ_lt) _)
      (Real.rpow_pos_of_pos hξ₁_pos _)).mpr ?_
    exact Real.rpow_lt_rpow hξ₁_pos.le hξ_lt hexp_neg
  have hg'_lt : g' ξ₁ < g' ξ₂ := by
    dsimp only [g']
    have hcoeff : α - 1 < 0 := sub_neg.mpr hα1
    exact mul_lt_mul_of_neg_left hrpow_gt hcoeff
  change g' ξ₁ = g (x + 1) - g x at hslope1
  change g' ξ₂ = g (x + 2) - g (x + 1) at hslope2
  have h1 : g (x + 1) - g x < g (x + 2) - g (x + 1) := by linarith
  dsimp only [g] at h1
  linarith

private lemma hasSum_powerLaw_tail_odd {α : ℝ} (hα1 : α < 1) (N : ℕ) :
    HasSum (fun k : ℕ ↦
      ((2 * (N + k) + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + k + 1) + 1 : ℕ) : ℝ) ^ (α - 1))
      (((2 * N + 1 : ℕ) : ℝ) ^ (α - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, (((2 * (N + k) + 1 : ℕ) : ℝ) ^ (α - 1) -
          ((2 * (N + k + 1) + 1 : ℕ) : ℝ) ^ (α - 1))) =
        ((2 * N + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + M) + 1 : ℕ) : ℝ) ^ (α - 1) := by
      intro M
      simpa [Nat.add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ ↦ ((2 * (N + k) + 1 : ℕ) : ℝ) ^ (α - 1)) M
    simp_rw [hpart]
    have htend : Tendsto (fun M : ℕ ↦ ((2 * (N + M) + 1 : ℕ) : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun M : ℕ ↦ ((2 * (N + M) + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩)
      simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hcast
    simpa using tendsto_const_nhds.sub htend
  · intro k
    refine sub_nonneg.mpr ?_
    have hpos : (0 : ℝ) < ((2 * (N + k) + 1 : ℕ) : ℝ) := by positivity
    have hle : ((2 * (N + k) + 1 : ℕ) : ℝ) ≤ ((2 * (N + k + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (N + k) + 1 ≤ 2 * (N + k + 1) + 1)
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hpos.le,
      Real.rpow_neg (hpos.trans_le hle).le, ← one_div, ← one_div]
    refine (one_div_le_one_div (Real.rpow_pos_of_pos (hpos.trans_le hle) _)
      (Real.rpow_pos_of_pos hpos _)).mpr ?_
    exact Real.rpow_le_rpow hpos.le hle (sub_nonneg.mpr hα1.le)

private lemma hasSum_powerLaw_tail_even {α : ℝ} (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦
      ((2 * (N + k) : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + k + 1) : ℕ) : ℝ) ^ (α - 1))
      (((2 * N : ℕ) : ℝ) ^ (α - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, (((2 * (N + k) : ℕ) : ℝ) ^ (α - 1) -
          ((2 * (N + k + 1) : ℕ) : ℝ) ^ (α - 1))) =
        ((2 * N : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + M) : ℕ) : ℝ) ^ (α - 1) := by
      intro M
      simpa [Nat.add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ ↦ ((2 * (N + k) : ℕ) : ℝ) ^ (α - 1)) M
    simp_rw [hpart]
    have htend : Tendsto (fun M : ℕ ↦ ((2 * (N + M) : ℕ) : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun M : ℕ ↦ ((2 * (N + M) : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩)
      simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hcast
    simpa using tendsto_const_nhds.sub htend
  · intro k
    refine sub_nonneg.mpr ?_
    have hpos : (0 : ℝ) < ((2 * (N + k) : ℕ) : ℝ) := by positivity [hN]
    have hle : ((2 * (N + k) : ℕ) : ℝ) ≤ ((2 * (N + k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (N + k) ≤ 2 * (N + k + 1))
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hpos.le,
      Real.rpow_neg (hpos.trans_le hle).le, ← one_div, ← one_div]
    refine (one_div_le_one_div (Real.rpow_pos_of_pos (hpos.trans_le hle) _)
      (Real.rpow_pos_of_pos hpos _)).mpr ?_
    exact Real.rpow_le_rpow hpos.le hle (sub_nonneg.mpr hα1.le)

/-- **Certified convex bracketing of `cycleCoeff (powerLawKernel α) 2 1`**: for $0 < \alpha < 1$
and every truncation $N \ge 1$,
$$P_N + \tfrac{1}{2}(2N+1)^{\alpha-1} < S_{2, 2} < P_N + \tfrac{1}{2}(2N)^{\alpha-1},$$
where $P_N = \sum_{k=0}^{N-1} \bigl((2k+1)^{\alpha-1} - (2k+2)^{\alpha-1}\bigr)$. -/
theorem cycleCoeff_powerLawKernel_two_one_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N,
        (((2 * k + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * k + 2 : ℕ) : ℝ) ^ (α - 1))) +
        (1 / 2 : ℝ) * ((2 * N + 1 : ℕ) : ℝ) ^ (α - 1) <
      cycleCoeff (powerLawKernel α) 2 1 ∧
    cycleCoeff (powerLawKernel α) 2 1 <
      (∑ k ∈ Finset.range N,
        (((2 * k + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * k + 2 : ℕ) : ℝ) ^ (α - 1))) +
        (1 / 2 : ℝ) * ((2 * N : ℕ) : ℝ) ^ (α - 1) := by
  let a : ℕ → ℝ := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * k + 2 : ℕ) : ℝ) ^ (α - 1)
  have hsum_all : Summable a := by
    have hs := summable_cycleCoeff_of_isDivergentDiffSpace
      (powerLawKernel_mem_divergentDiffSpace hα0 hα1) (l := 2) (by norm_num) 1
    refine hs.congr fun k ↦ ?_
    have h1 : ((2 : ℕ) : ℤ) * (k : ℤ) + ((1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 1 := by
      push_cast; ring
    have h2 : (((2 * k : ℕ) : ℤ) + 1) + 1 = ((2 * k + 1 : ℕ) : ℤ) + 1 := by
      push_cast; ring
    dsimp only [a]
    rw [h1, h2, powerLawKernel_natCast_succ, powerLawKernel_natCast_succ]
    congr 1 <;> norm_cast
  have hsplit : cycleCoeff (powerLawKernel α) 2 1 =
      ∑ k ∈ Finset.range N, a k + ∑' k : ℕ, a (N + k) := by
    have hadd := (hsum_all.sum_add_tsum_nat_add N).symm
    simp_rw [Nat.add_comm _ N] at hadd
    rw [cycleCoeff_powerLawKernel_two_one]
    exact hadd
  have htail_sum : Summable (fun k : ℕ ↦ a (N + k)) :=
    hsum_all.comp_injective (add_right_injective N)
  have hodd_sum := hasSum_powerLaw_tail_odd hα1 N
  have heven_sum := hasSum_powerLaw_tail_even hα1 hN
  have hodd_lt : ∀ k : ℕ,
      ((2 * (N + k) + 1 : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + k + 1) + 1 : ℕ) : ℝ) ^ (α - 1) <
        2 * a (N + k) := by
    intro k
    have hx := powerLawKernel_pair_strict_anti hα0 hα1
      (by positivity : (0 : ℝ) < ((2 * (N + k) + 1 : ℕ) : ℝ))
    have h1 : ((2 * (N + k) + 1 : ℕ) : ℝ) + 1 = ((2 * (N + k) + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have h2 : ((2 * (N + k) + 1 : ℕ) : ℝ) + 2 = ((2 * (N + k + 1) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1, h2] at hx
    dsimp only [a]
    linarith
  have heven_gt : ∀ k : ℕ,
      2 * a (N + k) <
        ((2 * (N + k) : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + k + 1) : ℕ) : ℝ) ^ (α - 1) := by
    intro k
    have hx := powerLawKernel_pair_strict_anti hα0 hα1
      (by positivity [hN] : (0 : ℝ) < ((2 * (N + k) : ℕ) : ℝ))
    have h1 : ((2 * (N + k) : ℕ) : ℝ) + 1 = ((2 * (N + k) + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * (N + k) : ℕ) : ℝ) + 2 = ((2 * (N + k) + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2] at hx
    have h0 : 2 * a (N + k) <
        2 * (((2 * (N + k) : ℕ) : ℝ) ^ (α - 1) - ((2 * (N + k) + 1 : ℕ) : ℝ) ^ (α - 1)) -
          0 := by
      dsimp only [a]; linarith
    have heq : ((2 * (N + k + 1) : ℕ) : ℝ) = ((2 * (N + k) + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]
    dsimp only [a] at h0 ⊢
    linarith
  have h2_tail_gt : ((2 * N + 1 : ℕ) : ℝ) ^ (α - 1) < 2 * ∑' k : ℕ, a (N + k) := by
    rw [← hodd_sum.tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_lt_tsum (fun k ↦ (hodd_lt k).le) (hodd_lt 0) hodd_sum.summable
      (htail_sum.mul_left 2)
  have h2_tail_lt : 2 * ∑' k : ℕ, a (N + k) < ((2 * N : ℕ) : ℝ) ^ (α - 1) := by
    rw [← heven_sum.tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_lt_tsum (fun k ↦ (heven_gt k).le) (heven_gt 0) (htail_sum.mul_left 2)
      heven_sum.summable
  rw [hsplit]
  exact ⟨by linarith, by linarith⟩

private lemma rpow_neg_half_between {m : ℕ} (hm : 0 < m) {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hla : (m : ℝ) * a ^ 2 ≤ 1) (hlb : 1 ≤ (m : ℝ) * b ^ 2) :
    a ≤ (m : ℝ) ^ ((1 / 2 : ℝ) - 1) ∧ (m : ℝ) ^ ((1 / 2 : ℝ) - 1) ≤ b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrpow_eq : (m : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt (m : ℝ) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hm_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow_eq]
  constructor
  · rw [le_div_iff₀ hsqrt_pos]
    have hsq : (a * Real.sqrt (m : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le, one_pow]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · rw [div_le_iff₀ hsqrt_pos]
    have hsq : 1 ^ 2 ≤ (b * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le, one_pow]
      linarith
    exact (le_of_sq_le_sq hsq (by positivity))

private lemma pair_rpow_neg_half_between (m : ℕ) (hm : 0 < m) (p1 q1 p2 q2 : ℕ)
    (h1a : m * p1 ^ 2 ≤ 20000 ^ 2) (h1b : 20000 ^ 2 ≤ m * q1 ^ 2)
    (h2a : (m + 1) * p2 ^ 2 ≤ 20000 ^ 2) (h2b : 20000 ^ 2 ≤ (m + 1) * q2 ^ 2) :
    ((p1 : ℝ) - (q2 : ℝ)) / 20000 ≤
        ((m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) - ((m + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) ∧
      ((m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) - ((m + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) ≤
        ((q1 : ℝ) - (p2 : ℝ)) / 20000 := by
  have hm_real : ∀ (k p q : ℕ), 0 < k → k * p ^ 2 ≤ 20000 ^ 2 → 20000 ^ 2 ≤ k * q ^ 2 →
      (p : ℝ) / 20000 ≤ (k : ℝ) ^ ((1 / 2 : ℝ) - 1) ∧
        (k : ℝ) ^ ((1 / 2 : ℝ) - 1) ≤ (q : ℝ) / 20000 := by
    intro k p q hk hka hkb
    refine rpow_neg_half_between hk (by positivity) (by positivity) ?_ ?_
    · rw [div_pow]
      rw [mul_div_assoc', div_le_one (by norm_num)]
      exact_mod_cast hka
    · rw [div_pow]
      rw [mul_div_assoc', le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast hkb
  have h1 := hm_real m p1 q1 hm h1a h1b
  have h2 := hm_real (m + 1) p2 q2 (by omega) h2a h2b
  push_cast at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Certified Table 2 coefficient bounds at $\alpha = 1/2$**:
$12063 / 20000 \le S_{2, 2}^{\mathrm{pow}}(1/2) \le 24269 / 40000$ (so in particular
$0.603 < S_{2, 2}^{\mathrm{pow}}(1/2) < 0.607$). -/
theorem cycleCoeff_powerLawKernel_one_half_two_one_bounds :
    (12063 / 20000 : ℝ) ≤ cycleCoeff (powerLawKernel (1 / 2)) 2 1 ∧
      cycleCoeff (powerLawKernel (1 / 2)) 2 1 ≤ (24269 / 40000 : ℝ) := by
  have hgen := cycleCoeff_powerLawKernel_two_one_bounds (α := 1 / 2)
    (by norm_num) (by norm_num) (N := 10) (by norm_num)
  have h0 := pair_rpow_neg_half_between 1 (by norm_num) 20000 20000 14142 14143
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := pair_rpow_neg_half_between 3 (by norm_num) 11547 11548 10000 10000
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := pair_rpow_neg_half_between 5 (by norm_num) 8944 8945 8164 8165
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := pair_rpow_neg_half_between 7 (by norm_num) 7559 7560 7071 7072
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := pair_rpow_neg_half_between 9 (by norm_num) 6666 6667 6324 6325
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := pair_rpow_neg_half_between 11 (by norm_num) 6030 6031 5773 5774
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := pair_rpow_neg_half_between 13 (by norm_num) 5547 5548 5345 5346
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := pair_rpow_neg_half_between 15 (by norm_num) 5163 5164 5000 5000
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := pair_rpow_neg_half_between 17 (by norm_num) 4850 4851 4714 4715
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := pair_rpow_neg_half_between 19 (by norm_num) 4588 4589 4472 4473
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : (4364 / 20000 : ℝ) ≤ ((21 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
    refine (rpow_neg_half_between (m := 21) (by norm_num) (a := 4364 / 20000)
      (b := 1) (by norm_num) (by norm_num) ?_ (by norm_num)).1
    norm_num
  have h20 : ((20 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) ≤ (4473 / 20000 : ℝ) := by
    refine (rpow_neg_half_between (m := 20) (by norm_num) (a := 0)
      (b := 4473 / 20000) (by norm_num) (by norm_num) (by norm_num) ?_).2
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hgen
  norm_num at hgen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h20 ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Certified Table 2 bifurcation threshold bounds at $\alpha = 1/2$** (,
$n = 1$ entry $3.93016668194129$):
$3.92 < 1 + \Gamma(1/2) / S_{2, 2}^{\mathrm{pow}}(1/2) < 3.94$. -/
theorem powerLaw_one_half_bifurcation_param_bounds :
    1 + Real.Gamma (1 / 2) / cycleCoeff (powerLawKernel (1 / 2)) 2 1 ∈ Set.Ioo (3.92 : ℝ) 3.94 := by
  have hS := cycleCoeff_powerLawKernel_one_half_two_one_bounds
  have hS_pos : 0 < cycleCoeff (powerLawKernel (1 / 2)) 2 1 := by linarith
  have hpi_lo : (1.7724 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4]
  have hpi_hi : Real.sqrt Real.pi < (1.7725 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  rw [Real.Gamma_one_half_eq, Set.mem_Ioo]
  constructor
  · have hlt : (3.92 : ℝ) - 1 < Real.sqrt Real.pi / cycleCoeff (powerLawKernel (1 / 2)) 2 1 := by
      rw [lt_div_iff₀ hS_pos]
      nlinarith
    linarith
  · have hlt : Real.sqrt Real.pi / cycleCoeff (powerLawKernel (1 / 2)) 2 1 < (3.94 : ℝ) - 1 := by
      rw [div_lt_iff₀ hS_pos]
      nlinarith
    linarith

end Papers.arxiv_2303_02501
