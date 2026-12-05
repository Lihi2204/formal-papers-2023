module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278, https://arxiv.org/abs/2304.07278, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.CategoricalWeights

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform $\ell_\infty$ Concentration, Visit-Count Tails, and Categorical Concentration Witnesses

Standard-axiom probability concentration results building on `CategoricalWeights`:

1. **Uniform `‖V‖_∞ ≤ H` concentration with exact constants `48, 64, 8, 10`**:
   - `Papers.arxiv_2304_07278.iIndepFun.measureReal_uniform_linf_concentration_le`.
2. **Upper-variance-proxy Bernstein and Bernoulli / `[0, 1]` visit-count concentration**:
   - `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le`,
     `Papers.arxiv_2304_07278.iIndepFun.measureReal_abs_sum_gt_bernstein_le`,
     `Papers.arxiv_2304_07278.iIndepFun.measureReal_abs_sum_sub_mean_gt_le`,
     `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_lt_lower_bernstein_le`,
     `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_lt_half_mean_sub_le`.
3. **Non-vacuity `[Nontrivial]` witnesses**:
   - `Papers.arxiv_2304_07278.exists_nontrivial_categoricalConcentration_witness`.

## Main declarations

- `Papers.arxiv_2304_07278.iIndepFun.measureReal_uniform_linf_concentration_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_abs_sum_gt_bernstein_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_abs_sum_sub_mean_gt_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_lt_lower_bernstein_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_sum_lt_half_mean_sub_le`
- `Papers.arxiv_2304_07278.exists_nontrivial_categoricalConcentration_witness`

## Source correspondence

- `analysis.tex`: eq. (203)–(206) (ll. 190–212), ll. 464–490,
  and ll. 800–940: `measureReal_abs_sum_gt_bernstein_le`, `measureReal_abs_sum_sub_mean_gt_le`,
  `measureReal_sum_lt_lower_bernstein_le`, `measureReal_sum_lt_half_mean_sub_le`.
- `analysis_free.tex`: Lemma
  `\label{lemma:reward-free-concentration}` (ll. 10–24, 58–120):
  `measureReal_uniform_linf_concentration_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Uniform `‖V‖_∞ ≤ H` concentration over categorical samples -/

section UniformLinfConcentration

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  calc a + b ≤ a + 2 * (√a * √b) + b := by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    _ = (√a + √b) ^ 2 := by rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring

private lemma log_nine_gt_two : (2.079 : ℝ) < Real.log 9 := by
  have h2 : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

private lemma log_four_lt_one_point_four : Real.log 4 < (1.4 : ℝ) := by
  have h2_lt : Real.log 2 < (0.7 : ℝ) := by
    have hexp : (2 : ℝ) < Real.exp (0.7 : ℝ) := by
      have h1 : (Real.exp (0.7 : ℝ)) ^ 10 = Real.exp 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp_7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have h7_gt : (1024 : ℝ) < Real.exp 7 := by
        have h1_gt : (2.718281828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h7_pow : (1024 : ℝ) < (2.718281828 : ℝ) ^ 7 := by norm_num
        rw [hexp_7]
        exact h7_pow.trans (pow_lt_pow_left₀ h1_gt (by norm_num) (by norm_num))
      by_contra hle
      push Not at hle
      have hpow : (Real.exp (0.7 : ℝ)) ^ 10 ≤ (2 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hle 10
      norm_num at hpow
      linarith
    rwa [Real.log_lt_iff_lt_exp (by norm_num)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma uniform_linf_pointwise_transfer {S : Type*} [Fintype S]
    {w w' : S → ℝ} (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    (hw' : ∀ s', 0 ≤ w' s') (hw'_sum : ∑ s' : S, w' s' = 1)
    {m_real H L ε : ℝ} (hm : 0 < m_real) (hH : 0 ≤ H) (hL : 0 < L)
    (hε0 : 0 ≤ ε) (hε_ub : ε ≤ H * (Fintype.card S : ℝ) * L / (2 * m_real))
    (h_ratio : (Fintype.card S : ℝ) * L / m_real < 1 / 10)
    {W Wtilde : S → ℝ} (hWdiff : ∀ s', |W s' - Wtilde s'| ≤ ε)
    (hmean_tilde : |weightMean w Wtilde - weightMean w' Wtilde| ≤
      √(4 * weightVariance w Wtilde * (2 * (Fintype.card S : ℝ) * L) / m_real) +
        5 * H * (2 * (Fintype.card S : ℝ) * L) / m_real)
    (hvar_tilde : weightVariance w Wtilde ≤
      3 * weightVariance w' Wtilde +
        (7 / 12 : ℝ) * H ^ 2 * ((3 / 2 : ℝ) * (Fintype.card S : ℝ) * L) / m_real) :
    |weightMean w W - weightMean w' W| ≤
        √(48 * (Fintype.card S : ℝ) / m_real * weightVariance w W * L) +
          32 * H * (Fintype.card S : ℝ) / m_real * L ∧
      weightVariance w W ≤
        8 * weightVariance w' W + (5 / 2 : ℝ) * H ^ 2 * (Fintype.card S : ℝ) / m_real * L := by
  set S_card : ℝ := (Fintype.card S : ℝ)
  let Δ : S → ℝ := fun s' ↦ W s' - Wtilde s'
  have hΔ_mem : ∀ s', -ε ≤ Δ s' ∧ Δ s' ≤ ε := fun s' ↦ abs_le.mp (hWdiff s')
  have hΔ_var_w : weightVariance w Δ ≤ ε ^ 2 := by
    refine (weightVariance_le_sq_div_four hw hw_sum hΔ_mem).trans_eq ?_; ring
  have hΔ_var_w' : weightVariance w' Δ ≤ ε ^ 2 := by
    refine (weightVariance_le_sq_div_four hw' hw'_sum hΔ_mem).trans_eq ?_; ring
  have hW_split : W = Wtilde + Δ := by ext s'; dsimp only [Pi.add_apply, Δ]; ring
  have hWtilde_split : Wtilde = W + (-Δ) := by
    ext s'; dsimp only [Pi.add_apply, Pi.neg_apply, Δ]; ring
  have hnegΔ_var_w' : weightVariance w' (-Δ) ≤ ε ^ 2 := by
    have hfun : (-Δ) = fun s' ↦ (-1 : ℝ) * Δ s' + 0 := by ext s'; simp
    rw [hfun, weightVariance_affine hw'_sum Δ (-1) 0]
    simpa using hΔ_var_w'
  have hvar_w_W : weightVariance w W ≤ (4 / 3 : ℝ) * weightVariance w Wtilde + 4 * ε ^ 2 := by
    rw [hW_split]
    have hy := weightVariance_add_le_young hw Wtilde Δ (η := (1 / 3 : ℝ)) (by norm_num)
    norm_num at hy
    linarith
  have hvar_w'_tilde : weightVariance w' Wtilde ≤
      (4 / 3 : ℝ) * weightVariance w' W + 4 * ε ^ 2 := by
    rw [hWtilde_split]
    have hy := weightVariance_add_le_young hw' W (-Δ) (η := (1 / 3 : ℝ)) (by norm_num)
    norm_num at hy
    linarith
  have hε_sq_bound : ε ^ 2 ≤ H ^ 2 * S_card * L / (40 * m_real) := by
    have hSL_nn : 0 ≤ H ^ 2 * S_card * L / (4 * m_real) := by positivity
    calc ε ^ 2 ≤ (H * S_card * L / (2 * m_real)) ^ 2 := pow_le_pow_left₀ hε0 hε_ub 2
      _ = (H ^ 2 * S_card * L / (4 * m_real)) * (S_card * L / m_real) := by
          field_simp [hm.ne']; ring
      _ ≤ (H ^ 2 * S_card * L / (4 * m_real)) * (1 / 10) :=
          mul_le_mul_of_nonneg_left h_ratio.le hSL_nn
      _ = H ^ 2 * S_card * L / (40 * m_real) := by ring
  have hvar_final : weightVariance w W ≤
      8 * weightVariance w' W + (5 / 2 : ℝ) * H ^ 2 * S_card / m_real * L := by
    have hmul : (4 / 3 : ℝ) * ((7 / 12 : ℝ) * H ^ 2 * ((3 / 2 : ℝ) * S_card * L) / m_real) =
        (7 / 6 : ℝ) * (H ^ 2 * S_card * L / m_real) := by ring
    have hstep1 : weightVariance w W ≤
        4 * weightVariance w' Wtilde + (7 / 6 : ℝ) * (H ^ 2 * S_card * L / m_real) +
          4 * ε ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hvar_tilde (by norm_num : (0 : ℝ) ≤ 4 / 3)
      linarith
    have hstep2 : 4 * weightVariance w' Wtilde ≤
        (16 / 3 : ℝ) * weightVariance w' W + 16 * ε ^ 2 := by linarith
    have hstep3 : 20 * ε ^ 2 ≤ (1 / 2 : ℝ) * (H ^ 2 * S_card * L / m_real) := by
      calc 20 * ε ^ 2 ≤ 20 * (H ^ 2 * S_card * L / (40 * m_real)) := by linarith
        _ = (1 / 2 : ℝ) * (H ^ 2 * S_card * L / m_real) := by ring
    have hvar'_nn : 0 ≤ weightVariance w' W := weightVariance_nonneg hw' W
    have hHSL_nn : 0 ≤ H ^ 2 * S_card * L / m_real := by positivity
    have hcomb : weightVariance w W ≤
        (16 / 3 : ℝ) * weightVariance w' W + (5 / 3 : ℝ) * (H ^ 2 * S_card * L / m_real) := by
      linarith
    have hcoeff1 : (16 / 3 : ℝ) * weightVariance w' W ≤ 8 * weightVariance w' W := by linarith
    have hcoeff2 : (5 / 3 : ℝ) * (H ^ 2 * S_card * L / m_real) ≤
        (5 / 2 : ℝ) * H ^ 2 * S_card / m_real * L := by
      rw [show (5 / 2 : ℝ) * H ^ 2 * S_card / m_real * L =
        (5 / 2 : ℝ) * (H ^ 2 * S_card * L / m_real) by ring]
      linarith
    linarith
  have hmean_diff : |weightMean w W - weightMean w' W| ≤
      |weightMean w Wtilde - weightMean w' Wtilde| + 2 * ε := by
    have hΔ_mean : |weightMean w Δ - weightMean w' Δ| ≤ 2 * ε :=
      abs_weightMean_sub_le_two_mul hw hw_sum hw' hw'_sum hWdiff
    have hrew : weightMean w W - weightMean w' W =
        (weightMean w Wtilde - weightMean w' Wtilde) + (weightMean w Δ - weightMean w' Δ) := by
      rw [hW_split, weightMean_add, weightMean_add]; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith)
  have hvar_w_tilde : weightVariance w Wtilde ≤ 2 * weightVariance w W + 2 * ε ^ 2 := by
    rw [hWtilde_split]
    have hnegΔ_var_w : weightVariance w (-Δ) ≤ ε ^ 2 := by
      have hfun : (-Δ) = fun s' ↦ (-1 : ℝ) * Δ s' + 0 := by ext s'; simp
      rw [hfun, weightVariance_affine hw_sum Δ (-1) 0]
      simpa using hΔ_var_w
    linarith [weightVariance_add_le hw W (-Δ)]
  have hsqrt_split : √(4 * weightVariance w Wtilde * (2 * S_card * L) / m_real) ≤
      √(48 * S_card / m_real * weightVariance w W * L) + √(16 * S_card * L / m_real) * ε := by
    have h1 : 4 * weightVariance w Wtilde * (2 * S_card * L) / m_real ≤
        16 * S_card / m_real * weightVariance w W * L + 16 * S_card * L / m_real * ε ^ 2 := by
      have hmul : 4 * (2 * weightVariance w W + 2 * ε ^ 2) * (2 * S_card * L) / m_real =
          16 * S_card / m_real * weightVariance w W * L + 16 * S_card * L / m_real * ε ^ 2 := by
        ring
      calc 4 * weightVariance w Wtilde * (2 * S_card * L) / m_real
          ≤ 4 * (2 * weightVariance w W + 2 * ε ^ 2) * (2 * S_card * L) / m_real := by
            gcongr
        _ = _ := hmul
    have hvar_w_nn : 0 ≤ weightVariance w W := weightVariance_nonneg hw W
    have h2 : √(16 * S_card / m_real * weightVariance w W * L +
          16 * S_card * L / m_real * ε ^ 2) ≤
        √(16 * S_card / m_real * weightVariance w W * L) +
          √(16 * S_card * L / m_real * ε ^ 2) :=
      sqrt_add_le_add_sqrt (by positivity) (by positivity)
    have h3 : √(16 * S_card / m_real * weightVariance w W * L) ≤
        √(48 * S_card / m_real * weightVariance w W * L) := by
      refine Real.sqrt_le_sqrt ?_
      have hterm_nn : 0 ≤ S_card / m_real * weightVariance w W * L := by positivity
      calc 16 * S_card / m_real * weightVariance w W * L
          = 16 * (S_card / m_real * weightVariance w W * L) := by ring
        _ ≤ 48 * (S_card / m_real * weightVariance w W * L) := by linarith
        _ = 48 * S_card / m_real * weightVariance w W * L := by ring
    have h4 : √(16 * S_card * L / m_real * ε ^ 2) = √(16 * S_card * L / m_real) * ε := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε0]
    exact ((Real.sqrt_le_sqrt h1).trans h2).trans (by linarith)
  have hsqrt_eps : √(16 * S_card * L / m_real) * ε + 2 * ε ≤
      2 * H * S_card / m_real * L := by
    have hlt2 : √(16 * S_card * L / m_real) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have h16 : 16 * S_card * L / m_real = 16 * (S_card * L / m_real) := by ring
      linarith
    calc √(16 * S_card * L / m_real) * ε + 2 * ε
        ≤ 4 * ε := by nlinarith
      _ ≤ 4 * (H * S_card * L / (2 * m_real)) := by linarith
      _ = 2 * H * S_card / m_real * L := by ring
  have h5_eq : 5 * H * (2 * S_card * L) / m_real = 10 * H * S_card / m_real * L := by ring
  have hHSL_nn : 0 ≤ H * S_card / m_real * L := by positivity
  have h32_eq : 32 * H * S_card / m_real * L = 32 * (H * S_card / m_real * L) := by ring
  have h10_eq : 10 * H * S_card / m_real * L = 10 * (H * S_card / m_real * L) := by ring
  have h2_eq : 2 * H * S_card / m_real * L = 2 * (H * S_card / m_real * L) := by ring
  refine ⟨?_, hvar_final⟩
  linarith

private lemma uniform_linf_scale_from_unit {S : Type*} [Fintype S]
    {ew pw : S → ℝ} (hew_sum : ∑ s' : S, ew s' = 1) (hpw_sum : ∑ s' : S, pw s' = 1)
    {m_real H S_card L : ℝ} {V W : S → ℝ} (hW_def : W = fun s ↦ (V s + H) / 2)
    (hW_mean : |weightMean ew W - weightMean pw W| ≤
      √(48 * S_card / m_real * weightVariance ew W * L) + 32 * H * S_card / m_real * L)
    (hW_var : weightVariance ew W ≤ 8 * weightVariance pw W +
      (5 / 2 : ℝ) * H ^ 2 * S_card / m_real * L) :
    |weightMean ew V - weightMean pw V| ≤
        √(48 * S_card / m_real * weightVariance ew V * L) + 64 * H * S_card / m_real * L ∧
      weightVariance ew V ≤
        8 * weightVariance pw V + 10 * H ^ 2 * S_card / m_real * L := by
  have hV_eq : V = fun s ↦ 2 * W s + (-H) := funext fun s ↦ by rw [hW_def]; ring
  have hV_mean : weightMean ew V - weightMean pw V = 2 * (weightMean ew W - weightMean pw W) := by
    rw [hV_eq, weightMean_affine hew_sum W 2 (-H), weightMean_affine hpw_sum W 2 (-H)]; ring
  have hV_var_e : weightVariance ew V = 4 * weightVariance ew W := by
    rw [hV_eq, weightVariance_affine hew_sum W 2 (-H)]; norm_num
  have hV_var_p : weightVariance pw V = 4 * weightVariance pw W := by
    rw [hV_eq, weightVariance_affine hpw_sum W 2 (-H)]; norm_num
  constructor
  · rw [hV_mean, abs_mul, abs_of_pos two_pos, hV_var_e]
    have hsqrt2 : √(48 * S_card / m_real * (4 * weightVariance ew W) * L) =
        2 * √(48 * S_card / m_real * weightVariance ew W * L) := by
      have h_eq : 48 * S_card / m_real * (4 * weightVariance ew W) * L =
          2 ^ 2 * (48 * S_card / m_real * weightVariance ew W * L) := by ring
      rw [h_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt2]
    calc 2 * |weightMean ew W - weightMean pw W|
        ≤ 2 * (√(48 * S_card / m_real * weightVariance ew W * L) +
            32 * H * S_card / m_real * L) := by linarith
      _ = 2 * √(48 * S_card / m_real * weightVariance ew W * L) +
            64 * H * S_card / m_real * L := by ring
  · rw [hV_var_e, hV_var_p]
    calc 4 * weightVariance ew W
        ≤ 4 * (8 * weightVariance pw W + (5 / 2 : ℝ) * H ^ 2 * S_card / m_real * L) := by
          linarith
      _ = 8 * (4 * weightVariance pw W) + 10 * H ^ 2 * S_card / m_real * L := by ring

/-- **Uniform `‖V‖_∞ ≤ H` concentration with exact constants `48, 64, 8, 10`**:
for i.i.d. categorical variables `(X i)_{i : Fin m}` (`1 ≤ m ≤ K`) with law `p : PMF S`,
`H_nat ≥ 1` with `9 ≤ K * H_nat` when `2 ≤ |S|`, `0 ≤ H`, `0 < δ < 1`, and
`L := Real.log ((K * H_nat : ℝ) / δ)`:
outside an event of probability at most `2 * δ / (K * H_nat)`, every `V : S → ℝ` with
`∀ s, |V s| ≤ H` simultaneously satisfies:
- `|weightMean P̂ V - weightMean p V| ≤ √(48 * |S| / m * weightVariance P̂ V * L) +
    64 * H * |S| / m * L`
- `weightVariance P̂ V ≤ 8 * weightVariance p V + 10 * H ^ 2 * |S| / m * L`. -/
theorem iIndepFun.measureReal_uniform_linf_concentration_le
    {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq S] {m K H_nat : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) (hH_nat : 1 ≤ H_nat)
    (hKH9 : 2 ≤ Fintype.card S → 9 ≤ K * H_nat)
    {p : PMF S} {X : Fin m → Ω → S}
    (hX_meas : ∀ i : Fin m, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hp : ∀ i : Fin m, ∀ s' : S, μ.real {ω | X i ω = s'} = (p s').toReal)
    {H δ : ℝ} (hH : 0 ≤ H) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L : ℝ := Real.log ((K * H_nat : ℝ) / δ)
    μ.real {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ H) →
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V -
          weightMean (fun s' ↦ (p s').toReal) V| ≤
            √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) +
            64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
          8 * weightVariance (fun s' ↦ (p s').toReal) V +
            10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L)} ≤
      2 * δ / (K * H_nat : ℝ) := by
  intro L
  set pw : S → ℝ := fun s' ↦ (p s').toReal
  have hpw_nn : ∀ s', 0 ≤ pw s' := fun _ ↦ ENNReal.toReal_nonneg
  have hpw_sum : ∑ s' : S, pw s' = 1 := PMF.sum_toReal_eq_one p
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega) hmK
  have hKH_pos : (0 : ℝ) < (K * H_nat : ℝ) := by exact_mod_cast Nat.mul_pos hK_pos hH_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Case `H = 0` or `|S| = 1`: every bounded `V` is constant, so failure event is empty.
  by_cases hdeg : H = 0 ∨ Fintype.card S = 1
  · have hL_nn : 0 ≤ L := by
      apply Real.log_nonneg
      rw [one_le_div hδ0]
      have hKH1 : (1 : ℝ) ≤ (K * H_nat : ℝ) := by exact_mod_cast Nat.mul_pos hK_pos hH_nat
      linarith
    have hempty : {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ H) →
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V - weightMean pw V| ≤
            √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) +
            64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
          8 * weightVariance pw V + 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro V hV
      have hconst : ∃ c : ℝ, V = fun _ ↦ c := by
        rcases hdeg with rfl | hS1
        · exact ⟨0, funext fun s ↦ abs_nonpos_iff.mp (hV s)⟩
        · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          obtain ⟨s₀⟩ := ‹Nonempty S›
          exact ⟨V s₀, funext fun s ↦ congrArg V (Subsingleton.elim s s₀)⟩
      rcases hconst with ⟨c, rfl⟩
      have hew_sum := sum_empiricalCatWeight hm (fun i ↦ X i ω)
      have hmean_diff0 :
          weightMean (empiricalCatWeight (fun i ↦ X i ω)) (fun _ ↦ c) -
            weightMean pw (fun _ ↦ c) = 0 := by
        simp [weightMean_def, ← Finset.sum_mul, hew_sum, hpw_sum]
      have hvar_e0 : weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (fun _ ↦ c) = 0 :=
        weightVariance_const _ c hew_sum
      have hvar_p0 : weightVariance pw (fun _ ↦ c) = 0 := weightVariance_const _ c hpw_sum
      rw [hmean_diff0, abs_zero, hvar_e0, hvar_p0]
      constructor <;> positivity
    rw [hempty, measureReal_empty]
    positivity
  -- Non-degenerate case: `0 < H` and `2 ≤ |S|` (hence `9 ≤ K * H_nat`).
  push Not at hdeg
  have hH_pos : 0 < H := lt_of_le_of_ne hH hdeg.1.symm
  have hS2 : 2 ≤ Fintype.card S := by
    have := Fintype.card_pos (α := S); omega
  have hS2_real : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS2
  have hKH9_val : 9 ≤ K * H_nat := hKH9 hS2
  have hKH9_real : (9 : ℝ) ≤ (K * H_nat : ℝ) := by exact_mod_cast hKH9_val
  have hL_gt : (2.079 : ℝ) < L := by
    have h9_le : (9 : ℝ) ≤ (K * H_nat : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
    exact log_nine_gt_two.trans_le (Real.log_le_log (by norm_num) h9_le)
  have hL_pos : 0 < L := by linarith
  -- Subcase `(m : ℝ) ≤ 10 * |S| * L`: both bounds hold deterministically.
  by_cases hm_small : (m : ℝ) ≤ 10 * (Fintype.card S : ℝ) * L
  · have hempty : {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ H) →
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V - weightMean pw V| ≤
            √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) +
            64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
          8 * weightVariance pw V + 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro V hV
      have hew_nn : ∀ s', 0 ≤ empiricalCatWeight (fun i ↦ X i ω) s' :=
        fun s' ↦ empiricalCatWeight_nonneg _ s'
      have hew_sum := sum_empiricalCatWeight hm (fun i ↦ X i ω)
      have h10 : 1 ≤ 10 * (Fintype.card S : ℝ) * L / (m : ℝ) :=
        (one_le_div hm_pos).mpr hm_small
      constructor
      · have hmean_det : |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V - weightMean pw V| ≤
            2 * H := abs_weightMean_sub_le_two_mul hew_nn hew_sum hpw_nn hpw_sum hV
        have hsqrt_nn : 0 ≤ √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
            weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) := Real.sqrt_nonneg _
        have h64 : 2 * H ≤ 64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L := by
          have hmul := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 6.4 * H)
          calc 2 * H ≤ 6.4 * H * 1 := by linarith
            _ ≤ 6.4 * H * (10 * (Fintype.card S : ℝ) * L / (m : ℝ)) := hmul
            _ = 64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L := by ring
        linarith
      · have hvar_det : weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤ H ^ 2 := by
          have hmem : ∀ s', -H ≤ V s' ∧ V s' ≤ H := fun s' ↦ abs_le.mp (hV s')
          refine (weightVariance_le_sq_div_four hew_nn hew_sum hmem).trans_eq ?_
          ring
        have hvar_p_nn : 0 ≤ weightVariance pw V := weightVariance_nonneg hpw_nn V
        have h10H : H ^ 2 ≤ 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L := by
          have hmul := mul_le_mul_of_nonneg_left h10 (sq_nonneg H)
          calc H ^ 2 = H ^ 2 * 1 := by ring
            _ ≤ H ^ 2 * (10 * (Fintype.card S : ℝ) * L / (m : ℝ)) := hmul
            _ = 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L := by ring
        linarith
    rw [hempty, measureReal_empty]
    positivity
  -- Main subcase `10 * |S| * L < (m : ℝ)` via finite `ε`-net on `[0, H]^S`.
  push Not at hm_small
  have hratio : (Fintype.card S : ℝ) * L / (m : ℝ) < 1 / 10 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    linarith
  set B : ℕ := Nat.ceil ((m : ℝ) / ((Fintype.card S : ℝ) * L))
  have hSL_pos : 0 < (Fintype.card S : ℝ) * L := mul_pos hS_pos hL_pos
  have hB_ge_10 : 10 < (B : ℝ) := by
    have hm_small' : 10 * ((Fintype.card S : ℝ) * L) < (m : ℝ) := by linarith
    have h1 : 10 < (m : ℝ) / ((Fintype.card S : ℝ) * L) := (lt_div_iff₀ hSL_pos).mpr hm_small'
    exact h1.trans_le (Nat.le_ceil _)
  have hB_ge_1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_ge_1
  have hB_le_K : (B : ℝ) ≤ (K : ℝ) := by
    have hSL_ge_1 : 1 ≤ (Fintype.card S : ℝ) * L := by nlinarith
    have hdiv_le_m : (m : ℝ) / ((Fintype.card S : ℝ) * L) ≤ (m : ℝ) :=
      div_le_self hm_pos.le hSL_ge_1
    have hceil_le : B ≤ m := Nat.ceil_le.mpr hdiv_le_m
    exact_mod_cast hceil_le.trans hmK
  let netVec : (S → Fin B) → (S → ℝ) :=
    fun g s ↦ (((g s).val : ℝ) + 1 / 2) * (H / (B : ℝ))
  have hnet_mem : ∀ (g : S → Fin B) (s : S), 0 ≤ netVec g s ∧ netVec g s ≤ H := fun g s ↦ by
    have hg0 : (0 : ℝ) ≤ ((g s).val : ℝ) := Nat.cast_nonneg _
    have hg1 : ((g s).val : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast (g s).isLt
    constructor
    · dsimp only [netVec]; positivity
    · dsimp only [netVec]
      calc (((g s).val : ℝ) + 1 / 2) * (H / (B : ℝ))
          ≤ (B : ℝ) * (H / (B : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hH_pos.le hB_pos.le)
        _ = H := mul_div_cancel₀ H hB_pos.ne'
  set ε : ℝ := H / (2 * (B : ℝ))
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_ub : ε ≤ H * (Fintype.card S : ℝ) * L / (2 * (m : ℝ)) := by
    have h_m_div : (m : ℝ) / ((Fintype.card S : ℝ) * L) ≤ (B : ℝ) := Nat.le_ceil _
    have h_inv : 1 / (B : ℝ) ≤ ((Fintype.card S : ℝ) * L) / (m : ℝ) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hB_pos]
      rw [div_le_iff₀ hSL_pos] at h_m_div
      have hdiv : ((Fintype.card S : ℝ) * L) / (m : ℝ) * (B : ℝ) =
          ((Fintype.card S : ℝ) * L * (B : ℝ)) / (m : ℝ) := by ring
      rw [hdiv, le_div_iff₀ hm_pos]
      linarith
    calc ε = (H / 2) * (1 / (B : ℝ)) := by dsimp [ε]; ring
      _ ≤ (H / 2) * (((Fintype.card S : ℝ) * L) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_inv (by positivity)
      _ = H * (Fintype.card S : ℝ) * L / (2 * (m : ℝ)) := by ring
  set G_card : ℕ := Fintype.card (S → Fin B)
  have hG_card : G_card = B ^ Fintype.card S := by simp [G_card]
  have hG_pos : (0 : ℝ) < (G_card : ℝ) := by
    rw [hG_card]; positivity
  set δg : ℝ := (2 * δ / (K * H_nat : ℝ)) / (G_card : ℝ)
  have hδg_pos : 0 < δg := by positivity
  set δmean : ℝ := δg / 2
  set δvar : ℝ := δg / 2
  have hδmean_pos : 0 < δmean := half_pos hδg_pos
  have hδvar_pos : 0 < δvar := half_pos hδg_pos
  have hG_ge_one : (1 : ℝ) ≤ (G_card : ℝ) := by
    rw [hG_card]; exact_mod_cast Nat.one_le_pow (Fintype.card S) B hB_ge_1
  have hδmean_le_one : δmean ≤ 1 := by
    dsimp only [δmean, δg]
    have h1 : 2 * δ / (K * H_nat : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hKH_pos]; nlinarith
    rw [div_le_one (by positivity)]
    calc 2 * δ / (K * H_nat : ℝ) / (G_card : ℝ) ≤ 2 / (G_card : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hG_ge_one
      _ = 2 := by norm_num
  have hδvar_le_one : δvar ≤ 1 := hδmean_le_one
  have hlog_B : Real.log (B : ℝ) ≤ L := by
    refine Real.log_le_log hB_pos ?_
    have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_nat
    have hK_le : (K : ℝ) ≤ (K * H_nat : ℝ) := by nlinarith
    have hKH_le : (K * H_nat : ℝ) ≤ (K * H_nat : ℝ) / δ :=
      le_div_self hKH_pos.le hδ0 hδ1.le
    linarith
  have hlog_mean : Real.log (4 / δmean) ≤ 2 * (Fintype.card S : ℝ) * L := by
    have h4_eq : 4 / δmean = 4 * ((K * H_nat : ℝ) / δ) * (B : ℝ) ^ Fintype.card S := by
      dsimp only [δmean, δg]
      rw [hG_card]; push_cast
      field_simp [hKH_pos.ne', hδ0.ne', hB_pos.ne']
    have hB_pow_pos : 0 < (B : ℝ) ^ Fintype.card S := pow_pos hB_pos _
    rw [h4_eq, Real.log_mul (mul_pos (by norm_num) (div_pos hKH_pos hδ0)).ne' hB_pow_pos.ne',
      Real.log_mul (by norm_num) (div_pos hKH_pos hδ0).ne', Real.log_pow]
    have hlog4 : Real.log 4 < L := log_four_lt_one_point_four.trans (by linarith)
    nlinarith
  have hlog_var : Real.log (1 / δvar) ≤ (3 / 2 : ℝ) * (Fintype.card S : ℝ) * L := by
    have h1_eq : 1 / δvar = ((K * H_nat : ℝ) / δ) * (B : ℝ) ^ Fintype.card S := by
      dsimp only [δvar, δg]
      rw [hG_card]; push_cast
      field_simp [hKH_pos.ne', hδ0.ne', hB_pos.ne']
    have hB_pow_pos : 0 < (B : ℝ) ^ Fintype.card S := pow_pos hB_pos _
    rw [h1_eq, Real.log_mul (div_pos hKH_pos hδ0).ne' hB_pow_pos.ne', Real.log_pow]
    have hle : (Fintype.card S : ℝ) + 1 ≤ (3 / 2 : ℝ) * (Fintype.card S : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hL_pos.le]
  let BadMean : (S → Fin B) → Set Ω := fun g ↦
    {ω | √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) *
          (2 * (Fintype.card S : ℝ) * L) / (m : ℝ)) +
          5 * H * (2 * (Fintype.card S : ℝ) * L) / (m : ℝ) <
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) -
          weightMean pw (netVec g)|}
  let BadVar : (S → Fin B) → Set Ω := fun g ↦
    {ω | 3 * weightVariance pw (netVec g) +
          (7 / 12 : ℝ) * H ^ 2 * ((3 / 2 : ℝ) * (Fintype.card S : ℝ) * L) / (m : ℝ) <
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g)}
  have hBadMean_le : ∀ g, μ.real (BadMean g) ≤ δmean := fun g ↦ by
    refine (measureReal_mono (s₂ := {ω | √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω))
        (netVec g) * Real.log (4 / δmean) / (m : ℝ)) + 5 * H * Real.log (4 / δmean) / (m : ℝ) <
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) -
          weightMean (fun s' ↦ (p s').toReal) (netVec g)|}) fun ω hω ↦ ?_).trans
      (iIndepFun.measureReal_abs_weightMean_sub_gt_empiricalBernstein_le hm hX_meas h_indep hp hH
        (hnet_mem g) hδmean_pos hδmean_le_one)
    simp only [BadMean, Set.mem_ofPred_eq] at hω ⊢
    have hew_nn : 0 ≤ weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) :=
      weightVariance_nonneg (fun s' ↦ empiricalCatWeight_nonneg _ s') _
    have hsqrt : √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) *
          Real.log (4 / δmean) / (m : ℝ)) ≤
        √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g) *
          (2 * (Fintype.card S : ℝ) * L) / (m : ℝ)) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hm_pos.le)
      exact mul_le_mul_of_nonneg_left hlog_mean (by positivity)
    have hlin : 5 * H * Real.log (4 / δmean) / (m : ℝ) ≤
        5 * H * (2 * (Fintype.card S : ℝ) * L) / (m : ℝ) := by
      gcongr
    linarith
  have hBadVar_le : ∀ g, μ.real (BadVar g) ≤ δvar := fun g ↦ by
    have h_eb := iIndepFun.measureReal_weightVariance_gt_le_of_ge_one
      hm hX_meas h_indep hp hH (hnet_mem g)
      (c := 2) (t := Real.log (1 / δvar)) (by norm_num)
      (Real.log_nonneg ((one_le_div hδvar_pos).mpr hδvar_le_one))
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδvar_pos), inv_div, div_one] at h_eb
    have h_eb' : μ.real {ω | (1 + (2 : ℝ)) *
        weightVariance (fun s' ↦ (p s').toReal) (netVec g) +
        (1 / (2 * 2) + 1 / 3) * H ^ 2 * Real.log (1 / δvar) / (m : ℝ) <
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g)} ≤ δvar := by
      simpa only [one_div] using h_eb
    refine (measureReal_mono (s₂ := {ω | (1 + (2 : ℝ)) *
        weightVariance (fun s' ↦ (p s').toReal) (netVec g) +
        (1 / (2 * 2) + 1 / 3) * H ^ 2 * Real.log (1 / δvar) / (m : ℝ) <
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) (netVec g)}) fun ω hω ↦ ?_).trans
      h_eb'
    simp only [BadVar, Set.mem_ofPred_eq] at hω ⊢
    have h1 : (1 + (2 : ℝ)) * weightVariance pw (netVec g) +
        (1 / (2 * 2) + 1 / 3) * H ^ 2 * Real.log (1 / δvar) / (m : ℝ) ≤
        3 * weightVariance pw (netVec g) +
          (7 / 12 : ℝ) * H ^ 2 * ((3 / 2 : ℝ) * (Fintype.card S : ℝ) * L) / (m : ℝ) := by
      have h712 : (1 / (2 * 2) + 1 / 3 : ℝ) = 7 / 12 := by norm_num
      rw [show (1 + (2 : ℝ)) = 3 by norm_num, h712]
      gcongr
    linarith
  have hcover : {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ H) →
      |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V - weightMean pw V| ≤
          √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
            weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) +
          64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L ∧
      weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
        8 * weightVariance pw V + 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L)} ⊆
      ⋃ g : S → Fin B, (BadMean g ∪ BadVar g) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_forall, not_and] at hω
    obtain ⟨V, hV, hfail⟩ := hω
    let W : S → ℝ := fun s ↦ (V s + H) / 2
    have hW_mem : ∀ s, 0 ≤ W s ∧ W s ≤ H := fun s ↦ by
      have hab := abs_le.mp (hV s)
      dsimp only [W]; constructor <;> linarith
    let g : S → Fin B := fun s ↦ ⟨min ⌊W s * (B : ℝ) / H⌋₊ (B - 1), by omega⟩
    have hW_close : ∀ s, |W s - netVec g s| ≤ ε := fun s ↦ by
      set k : ℕ := min ⌊W s * (B : ℝ) / H⌋₊ (B - 1)
      have hk_def : (g s).val = k := rfl
      have hfloor_nn : 0 ≤ W s * (B : ℝ) / H := by
        have := (hW_mem s).1; positivity
      have hk_lo : (k : ℝ) ≤ W s * (B : ℝ) / H := by
        rcases min_cases ⌊W s * (B : ℝ) / H⌋₊ (B - 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · dsimp only [k]; rw [hmin]; exact Nat.floor_le hfloor_nn
        · dsimp only [k]
          exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hfloor_nn)
      have hk_hi : W s * (B : ℝ) / H ≤ (k : ℝ) + 1 := by
        rcases le_or_gt ⌊W s * (B : ℝ) / H⌋₊ (B - 1) with hle | hlt
        · have hk_eq : k = ⌊W s * (B : ℝ) / H⌋₊ := min_eq_left hle
          rw [hk_eq]
          exact (Nat.lt_floor_add_one _).le
        · have hk_eq : k = B - 1 := min_eq_right (Nat.le_of_lt hlt)
          have hB_eq : ((k : ℝ) + 1) = (B : ℝ) := by
            rw [hk_eq, Nat.cast_sub hB_ge_1, Nat.cast_one]; ring
          rw [hB_eq, div_le_iff₀ hH_pos]
          linarith [mul_le_mul_of_nonneg_right (hW_mem s).2 hB_pos.le]
      have hW_mul_diff : |W s * (B : ℝ) / H - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hscale : W s - netVec g s = (H / (B : ℝ)) * (W s * (B : ℝ) / H - ((k : ℝ) + 1 / 2)) := by
        dsimp only [netVec]; rw [hk_def]; field_simp [hB_pos.ne', hH_pos.ne']
      rw [hscale, abs_mul, abs_of_nonneg (div_nonneg hH_pos.le hB_pos.le)]
      calc (H / (B : ℝ)) * |W s * (B : ℝ) / H - ((k : ℝ) + 1 / 2)|
          ≤ (H / (B : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hW_mul_diff (by positivity)
        _ = ε := by dsimp [ε]; ring
    obtain ⟨hgm, hgv⟩ := hnot g
    simp only [BadMean, BadVar, Set.mem_ofPred_eq, not_lt] at hgm hgv
    have hew_nn : ∀ s', 0 ≤ empiricalCatWeight (fun i ↦ X i ω) s' :=
      fun s' ↦ empiricalCatWeight_nonneg _ s'
    have hew_sum := sum_empiricalCatWeight hm (fun i ↦ X i ω)
    obtain ⟨hW_mean, hW_var⟩ := uniform_linf_pointwise_transfer hew_nn hew_sum hpw_nn hpw_sum
      hm_pos hH hL_pos hε0 hε_ub hratio hW_close hgm hgv
    obtain ⟨hV_good_mean, hV_good_var⟩ := uniform_linf_scale_from_unit hew_sum hpw_sum
      (rfl : W = fun s ↦ (V s + H) / 2) hW_mean hW_var
    exact absurd hV_good_var (hfail hV_good_mean)
  calc μ.real {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ H) →
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V - weightMean pw V| ≤
            √(48 * (Fintype.card S : ℝ) / (m : ℝ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V * L) +
            64 * H * (Fintype.card S : ℝ) / (m : ℝ) * L ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
          8 * weightVariance pw V + 10 * H ^ 2 * (Fintype.card S : ℝ) / (m : ℝ) * L)}
      ≤ μ.real (⋃ g : S → Fin B, (BadMean g ∪ BadVar g)) := measureReal_mono hcover
    _ ≤ ∑ g : S → Fin B, μ.real (BadMean g ∪ BadVar g) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ g : S → Fin B, (μ.real (BadMean g) + μ.real (BadVar g)) :=
        Finset.sum_le_sum fun g _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _g : S → Fin B, (δmean + δvar) :=
        Finset.sum_le_sum fun g _ ↦ add_le_add (hBadMean_le g) (hBadVar_le g)
    _ = 2 * δ / (K * H_nat : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (G_card : ℝ) * (δmean + δvar) = _
        dsimp only [δmean, δvar, δg]
        field_simp [hG_pos.ne']
        ring

end UniformLinfConcentration

/-! ### 2. Upper-variance-proxy Bernstein and Bernoulli / `[0, 1]` visit-count concentration -/

section BernoulliAndSumConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Upper-variance-proxy Bernstein upper-tail inequality**: if `(X i)_{i ∈ s}` are mutually
independent centered variables with `X i ≤ b` a.e. (`0 ≤ b`) and total variance bounded above by
`∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v` (`0 ≤ v`), then for every `t ≥ 0`:
`μ.real {ω | √(2 * v * t) + (1 / 3) * b * t < ∑ i ∈ s, X i ω} ≤ Real.exp (-t)`. -/
theorem iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v t : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_nn : 0 ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) (hv_nn : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | √(2 * v * t) + (1 / 3) * b * t < ∑ i ∈ s, X i ω} ≤ Real.exp (-t) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v₀ : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv₀_nn : 0 ≤ v₀ := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  set ε : ℝ := √(2 * v * t) + (1 / 3) * b * t
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  rcases eq_or_lt_of_le hv₀_nn with hv₀_zero | hv₀_pos
  · have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
      TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero hX hv₀_zero.symm
    rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
    · have hnull : μ.real {ω | ε < ∑ i ∈ s, X i ω} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hzero)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [hnull]
      exact Real.exp_nonneg _
    · have hsub : {ω | ε < ∑ i ∈ s, X i ω} ⊆ {ω | ε ≤ ∑ i ∈ s, X i ω} :=
        fun ω (hω : ε < ∑ i ∈ s, X i ω) ↦ hω.le
      refine (measureReal_mono hsub).trans ?_
      rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX hv₀_zero.symm hε_pos]
      exact Real.exp_nonneg _
  · rcases eq_or_lt_of_le hb_nn with rfl | hb_pos
    · have hsub : {ω | ε < ∑ i ∈ s, X i ω} ⊆ {ω | ε ≤ ∑ i ∈ s, X i ω} :=
        fun ω (hω : ε < ∑ i ∈ s, X i ω) ↦ hω.le
      refine (measureReal_mono hsub).trans ?_
      refine (h_indep.measureReal_sum_ge_le_of_ae_le hX hmean hb hε_nn).trans
        (Real.exp_le_exp.mpr ?_)
      have hden_pos : 0 < v₀ + 0 * ε / 3 := by linarith
      have h1 : -ε ^ 2 / (2 * (v₀ + 0 * ε / 3)) ≤ -ε ^ 2 / (2 * v) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)
      refine h1.trans ?_
      have hε2 : ε ^ 2 = 2 * v * t := by
        dsimp only [ε]; rw [mul_zero, zero_mul, add_zero, Real.sq_sqrt (by positivity)]
      have hv_pos : 0 < v := hv₀_pos.trans_le hv
      rw [hε2, neg_div, neg_le_neg_iff]
      field_simp [hv_pos.ne']
      exact le_rfl
    have hv_pos : 0 < v := hv₀_pos.trans_le hv
    have hsub : {ω | ε < ∑ i ∈ s, X i ω} ⊆ {ω | ε ≤ ∑ i ∈ s, X i ω} :=
      fun ω (hω : ε < ∑ i ∈ s, X i ω) ↦ hω.le
    refine (measureReal_mono hsub).trans ?_
    refine (h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos hv₀_pos hε_nn).trans
      (Real.exp_le_exp.mpr ?_)
    have h_v_mono : ∀ {v₁ v₂ : ℝ}, 0 < v₁ → v₁ ≤ v₂ →
        (v₂ / b ^ 2) * bennettRate (b * ε / v₂) ≤ (v₁ / b ^ 2) * bennettRate (b * ε / v₁) := by
      intro v₁ v₂ hv₁ h12
      have hv₂ : 0 < v₂ := hv₁.trans_le h12
      rcases hε_nn.eq_or_lt with hε0 | hε_pos
      · simp [← hε0]
      · have h_div_mono : ∀ {a₁ a₂ : ℝ}, 0 < a₁ → a₁ ≤ a₂ →
            bennettRate a₁ / a₁ ≤ bennettRate a₂ / a₂ := by
          intro a₁ a₂ ha₁ ha12
          let G : ℝ → ℝ := fun r ↦ bennettRate r / r
          have hG_deriv : ∀ r : ℝ, 0 < r →
              HasDerivAt G ((r - Real.log (1 + r)) / r ^ 2) r := fun r hr ↦ by
            have h1r : 0 < 1 + r := by linarith
            have hbr : HasDerivAt bennettRate (Real.log (1 + r)) r := by
              have h1 := (hasDerivAt_id r).const_add 1
              have hlog := h1.log h1r.ne'
              have hsub := (h1.mul hlog).sub (hasDerivAt_id r)
              have hsub' : HasDerivAt bennettRate
                  (1 * Real.log (1 + r) + (1 + r) * (1 / (1 + r)) - 1) r :=
                hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ bennettRate_def x)
              refine hsub'.congr_deriv ?_
              field_simp [h1r.ne']
              ring
            have hq := hbr.div (hasDerivAt_id r) hr.ne'
            refine hq.congr_deriv ?_
            rw [bennettRate_def]
            simp only [id_eq]
            field_simp [hr.ne']
            ring
          have hG_cont : ContinuousOn G (Ici a₁) := fun r hr ↦
            (hG_deriv r (ha₁.trans_le hr)).continuousAt.continuousWithinAt
          have hG_mono : MonotoneOn G (Ici a₁) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici a₁) hG_cont (fun r hr ↦ ?_) ?_
            · rw [interior_Ici] at hr
              exact (hG_deriv r (ha₁.trans hr)).differentiableAt.differentiableWithinAt
            · rw [interior_Ici]
              intro r hr
              have hr_pos : 0 < r := ha₁.trans hr
              rw [(hG_deriv r hr_pos).deriv]
              have hlog : Real.log (1 + r) ≤ r := by
                linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
              exact div_nonneg (by linarith) (sq_nonneg r)
          exact hG_mono (le_rfl : a₁ ∈ Ici a₁) ha12 ha12
        set u₁ : ℝ := b * ε / v₁
        set u₂ : ℝ := b * ε / v₂
        have hu₂ : 0 < u₂ := by dsimp [u₂]; positivity
        have hu21 : u₂ ≤ u₁ := div_le_div_of_nonneg_left (by positivity) hv₁ h12
        have hdm := h_div_mono hu₂ hu21
        have heq₁ : (v₁ / b ^ 2) * bennettRate u₁ = (ε / b) * (bennettRate u₁ / u₁) := by
          dsimp only [u₁]; field_simp [hb_pos.ne', hv₁.ne', hε_pos.ne']
        have heq₂ : (v₂ / b ^ 2) * bennettRate u₂ = (ε / b) * (bennettRate u₂ / u₂) := by
          dsimp only [u₂]; field_simp [hb_pos.ne', hv₂.ne', hε_pos.ne']
        rw [heq₁, heq₂]
        exact mul_le_mul_of_nonneg_left hdm (by positivity)
    have hstep_neg : -(v₀ / b ^ 2) * bennettRate (b * ε / v₀) ≤
        -(v / b ^ 2) * bennettRate (b * ε / v) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact h_v_mono hv₀_pos hv
    refine hstep_neg.trans ?_
    rw [neg_mul, neg_le_neg_iff]
    set x : ℝ := √(2 * b ^ 2 * t / v)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 / 2 = b ^ 2 * t / v := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have harg : b * ε / v = x + x ^ 2 / 6 := by
      dsimp only [ε]
      have h_lhs : b * (√(2 * v * t) + 1 / 3 * b * t) / v =
          b * √(2 * v * t) / v + b ^ 2 * t / (3 * v) := by
        ring
      have hx_eq : b * √(2 * v * t) / v = x := by
        rw [← Real.sqrt_sq hb_pos.le, ← Real.sqrt_sq hv_pos.le, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [hv_pos.ne']
        rw [Real.sqrt_sq hv_pos.le]
      have h3_eq : b ^ 2 * t / (3 * v) = x ^ 2 / 6 := by
        rw [show b ^ 2 * t / (3 * v) = (b ^ 2 * t / v) / 3 by ring, ← hx_sq]
        ring
      rw [h_lhs, hx_eq, h3_eq]
    have hcoef : (v / b ^ 2) * (x ^ 2 / 2) = t := by
      rw [hx_sq]; field_simp [hb_pos.ne', hv_pos.ne']
    rw [harg]
    calc t = (v / b ^ 2) * (x ^ 2 / 2) := hcoef.symm
      _ ≤ (v / b ^ 2) * bennettRate (x + x ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_add_sq_div_six hx_nn) (by positivity)

/-- **Two-sided upper-variance-proxy Bernstein quantile inequality**:
for mutually independent centered variables `(X i)_{i ∈ s}` with `|X i| ≤ b` a.e. (`0 ≤ b`),
`∑ i ∈ s, ∫ X i ^ 2 ≤ v` (`0 ≤ v`), and `t ≥ 0`:
`μ.real {ω | √(2 * v * t) + (2 / 3) * b * t < |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t)`. -/
theorem iIndepFun.measureReal_abs_sum_gt_bernstein_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hb_nn : 0 ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) (hv_nn : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | √(2 * v * t) + (2 / 3) * b * t < |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦
    (hb i hi).mono fun _ hω ↦ (le_abs_self _).trans hω
  have hlo : ∀ i ∈ s, ∀ᵐ ω ∂μ, -X i ω ≤ b := fun i hi ↦
    (hb i hi).mono fun _ hω ↦ (neg_le_abs _).trans hω
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hupper :=
    iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le h_indep hL2 hmean hup hb_nn hv hv_nn ht
  have hlower := iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le hneg_indep
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    hlo hb_nn (by simpa only [neg_sq] using hv) hv_nn ht
  simp only [Finset.sum_neg_distrib] at hlower
  set q : ℝ := √(2 * v * t) + (1 / 3) * b * t
  set q2 : ℝ := √(2 * v * t) + (2 / 3) * b * t
  have hq_le : q ≤ q2 := by dsimp [q, q2]; nlinarith
  have hsub : {ω | q2 < |∑ i ∈ s, X i ω|} ⊆
      {ω | q < ∑ i ∈ s, X i ω} ∪ {ω | q < -∑ i ∈ s, X i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc μ.real {ω | q2 < |∑ i ∈ s, X i ω|}
      ≤ μ.real ({ω | q < ∑ i ∈ s, X i ω} ∪ {ω | q < -∑ i ∈ s, X i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | q < ∑ i ∈ s, X i ω} + μ.real {ω | q < -∑ i ∈ s, X i ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hupper hlower
    _ = 2 * Real.exp (-t) := by ring

private lemma bernoulli_unit_variance_bound [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z μ) (hmem : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ 1) {q : ℝ}
    (hq_mean : μ[Z] = q) :
    0 ≤ q ∧ q ≤ 1 ∧ (∀ᵐ ω ∂μ, |Z ω - q| ≤ 1) ∧ ∫ ω, (Z ω - q) ^ 2 ∂μ ≤ q := by
  have hZ_L2 : MemLp Z 2 μ :=
    MemLp.of_bound hZ.aestronglyMeasurable 1 (hmem.mono fun _ hω ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
  have hZ_int : Integrable Z μ := hZ_L2.integrable one_le_two
  have hq0 : 0 ≤ q := by
    simpa [hq_mean] using integral_mono_ae (integrable_const (0 : ℝ)) hZ_int
      (hmem.mono fun _ hω ↦ hω.1)
  have hq1 : q ≤ 1 := by
    simpa [hq_mean] using integral_mono_ae hZ_int (integrable_const (1 : ℝ))
      (hmem.mono fun _ hω ↦ hω.2)
  have hbd : ∀ᵐ ω ∂μ, |Z ω - q| ≤ 1 := hmem.mono fun _ hω ↦
    abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hvar : ∫ ω, (Z ω - q) ^ 2 ∂μ ≤ q := by
    have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ := hZ_L2.integrable_sq
    have hsq_le : ∀ᵐ ω ∂μ, Z ω ^ 2 ≤ Z ω := hmem.mono fun _ hω ↦ by nlinarith
    have h1 : ∫ ω, Z ω ^ 2 ∂μ ≤ q := by
      simpa [hq_mean] using integral_mono_ae hZ2_int hZ_int hsq_le
    have heq : ∫ ω, (Z ω - q) ^ 2 ∂μ = (∫ ω, Z ω ^ 2 ∂μ) - q ^ 2 := by
      have h_sub_int : Integrable (fun ω ↦ Z ω ^ 2 - 2 * q * Z ω) μ :=
        hZ2_int.sub (hZ_int.const_mul _)
      calc ∫ ω, (Z ω - q) ^ 2 ∂μ
          = ∫ ω, ((Z ω ^ 2 - 2 * q * Z ω) + q ^ 2) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              ring
        _ = (∫ ω, (Z ω ^ 2 - 2 * q * Z ω) ∂μ) + ∫ _ω, q ^ 2 ∂μ :=
              integral_add h_sub_int (integrable_const _)
        _ = ((∫ ω, Z ω ^ 2 ∂μ) - ∫ ω, 2 * q * Z ω ∂μ) + q ^ 2 := by
              rw [integral_sub hZ2_int (hZ_int.const_mul _), integral_const, probReal_univ,
                smul_eq_mul, one_mul]
        _ = (∫ ω, Z ω ^ 2 ∂μ) - 2 * q * q + q ^ 2 := by
              rw [integral_const_mul, hq_mean]
        _ = (∫ ω, Z ω ^ 2 ∂μ) - q ^ 2 := by ring
    linarith [sq_nonneg q]
  exact ⟨hq0, hq1, hbd, hvar⟩

/-- **Two-sided Bernoulli / `[0, 1]` sum concentration**:
for mutually independent `[0, 1]`-valued variables `(Z n)_{n : Fin N}` with common mean `q`:
`μ.real {ω | √(2 * N * q * t) + (2 / 3) * t < |(∑ n, Z n ω) - N * q|} ≤ 2 * exp (-t)`. -/
theorem iIndepFun.measureReal_abs_sum_sub_mean_gt_le {N : ℕ} {Z : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ n : Fin N, AEMeasurable (Z n) μ)
    (hmem : ∀ n : Fin N, ∀ᵐ ω ∂μ, 0 ≤ Z n ω ∧ Z n ω ≤ 1)
    {q t : ℝ} (hq : ∀ n : Fin N, μ[Z n] = q) (ht : 0 ≤ t) :
    μ.real {ω | √(2 * (N : ℝ) * q * t) + (2 / 3) * t <
        |(∑ n : Fin N, Z n ω) - (N : ℝ) * q|} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : {ω | √(2 * ((0 : ℕ) : ℝ) * q * t) + (2 / 3) * t <
        |(∑ n : Fin 0, Z n ω) - ((0 : ℕ) : ℝ) * q|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add, Finset.univ_eq_empty,
        Finset.sum_empty, sub_self, abs_zero]
      have h23 : (0 : ℝ) ≤ (2 / 3 : ℝ) * t := by positivity
      linarith
    rw [hempty, measureReal_empty]
    positivity
  let n₀ : Fin N := ⟨0, hN⟩
  have h0 := bernoulli_unit_variance_bound (hZ n₀) (hmem n₀) (hq n₀)
  have hq0 : 0 ≤ q := h0.1
  let X : Fin N → Ω → ℝ := fun n ω ↦ Z n ω - q
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun _ y ↦ y - q) (fun _ ↦ measurable_id.sub measurable_const)
  have hX_meas : ∀ n : Fin N, AEMeasurable (X n) μ :=
    fun n ↦ (hZ n).sub measurable_const.aemeasurable
  have hX_mean : ∀ n : Fin N, μ[X n] = 0 := fun n ↦ by
    have hL2 : MemLp (Z n) 2 μ :=
      MemLp.of_bound (hZ n).aestronglyMeasurable 1 ((hmem n).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
    dsimp only [X]
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const q), hq n, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hX_bd : ∀ n : Fin N, ∀ᵐ ω ∂μ, |X n ω| ≤ 1 := fun n ↦
    (bernoulli_unit_variance_bound (hZ n) (hmem n) (hq n)).2.2.1
  have hX_var : ∑ n : Fin N, ∫ ω, X n ω ^ 2 ∂μ ≤ (N : ℝ) * q := by
    calc ∑ n : Fin N, ∫ ω, X n ω ^ 2 ∂μ
        ≤ ∑ _n : Fin N, q := Finset.sum_le_sum fun n _ ↦
          (bernoulli_unit_variance_bound (hZ n) (hmem n) (hq n)).2.2.2
      _ = (N : ℝ) * q := by simp
  have hsum_eq : ∀ ω, ∑ n : Fin N, X n ω = (∑ n : Fin N, Z n ω) - (N : ℝ) * q := fun ω ↦ by
    dsimp only [X]; simp [Finset.sum_sub_distrib]
  have hbound := iIndepFun.measureReal_abs_sum_gt_bernstein_le hX_indep
    (s := Finset.univ) (b := 1) (v := (N : ℝ) * q)
    (fun n _ ↦ hX_meas n) (fun n _ ↦ hX_mean n) (fun n _ ↦ hX_bd n) zero_le_one hX_var
    (mul_nonneg (Nat.cast_nonneg N) hq0) ht
  simpa only [hsum_eq, mul_one, mul_assoc] using hbound

/-- **One-sided lower-tail concentration for `[0, 1]` sums / visit counts**:
`μ.real {ω | ∑ n, Z n ω < max (N * q - √(2 * N * q * t) - (2 / 3) * t) 0} ≤ Real.exp (-t)`. -/
theorem iIndepFun.measureReal_sum_lt_lower_bernstein_le {N : ℕ} {Z : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ n : Fin N, AEMeasurable (Z n) μ)
    (hmem : ∀ n : Fin N, ∀ᵐ ω ∂μ, 0 ≤ Z n ω ∧ Z n ω ≤ 1)
    {q t : ℝ} (hq : ∀ n : Fin N, μ[Z n] = q) (ht : 0 ≤ t) :
    μ.real {ω | (∑ n : Fin N, Z n ω) <
        max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} ≤ Real.exp (-t) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : {ω | (∑ n : Fin 0, Z n ω) <
        max (((0 : ℕ) : ℝ) * q - √(2 * ((0 : ℕ) : ℝ) * q * t) - (2 / 3) * t) 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, mul_zero,
        Real.sqrt_zero, sub_zero]
      exact max_le (by linarith) le_rfl
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  let n₀ : Fin N := ⟨0, hN⟩
  have h0 := bernoulli_unit_variance_bound (hZ n₀) (hmem n₀) (hq n₀)
  have hq0 : 0 ≤ q := h0.1
  let X : Fin N → Ω → ℝ := fun n ω ↦ q - Z n ω
  have hX_indep : iIndepFun X μ :=
    h_indep.comp (fun _ y ↦ q - y) (fun _ ↦ measurable_const.sub measurable_id)
  have hX_mem : ∀ n : Fin N, MemLp (X n) 2 μ := fun n ↦
    MemLp.of_bound ((measurable_const.aemeasurable.sub (hZ n)).aestronglyMeasurable) 1
      ((bernoulli_unit_variance_bound (hZ n) (hmem n) (hq n)).2.2.1.mono fun _ hω ↦ by
        dsimp only [X]; rwa [Real.norm_eq_abs, abs_sub_comm])
  have hX_mean : ∀ n : Fin N, μ[X n] = 0 := fun n ↦ by
    have hL2 : MemLp (Z n) 2 μ :=
      MemLp.of_bound (hZ n).aestronglyMeasurable 1 ((hmem n).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
    dsimp only [X]
    rw [integral_sub (integrable_const q) (hL2.integrable one_le_two), hq n, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hX_le : ∀ n : Fin N, ∀ᵐ ω ∂μ, X n ω ≤ 1 := fun n ↦
    (bernoulli_unit_variance_bound (hZ n) (hmem n) (hq n)).2.2.1.mono fun _ hω ↦ by
      dsimp only [X]; linarith [(abs_le.mp hω).1]
  have hX_var : ∑ n : Fin N, ∫ ω, X n ω ^ 2 ∂μ ≤ (N : ℝ) * q := by
    calc ∑ n : Fin N, ∫ ω, X n ω ^ 2 ∂μ
        ≤ ∑ _n : Fin N, q := Finset.sum_le_sum fun n _ ↦ by
          simpa only [X, sub_sq_comm] using
            (bernoulli_unit_variance_bound (hZ n) (hmem n) (hq n)).2.2.2
      _ = (N : ℝ) * q := by simp
  have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ n : Fin N, Z n ω := by
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun n _ ↦ hmem n] with ω hω
    exact Finset.sum_nonneg fun n hn ↦ (hω n hn).1
  have hcongr : μ.real {ω | (∑ n : Fin N, Z n ω) <
        max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} ≤
      μ.real {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω} := by
    have hae_sub : μ.real ({ω | (∑ n : Fin N, Z n ω) <
          max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} \
        {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω}) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_nn)
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      intro hnn
      rcases lt_max_iff.mp hω.1 with h1 | h2
      · have hsum_eq : ∑ n : Fin N, X n ω = (N : ℝ) * q - ∑ n : Fin N, Z n ω := by
          dsimp only [X]; simp [Finset.sum_sub_distrib]
        linarith [hω.2]
      · linarith
    have hunion : {ω | (∑ n : Fin N, Z n ω) <
          max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} ⊆
        {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω} ∪
          ({ω | (∑ n : Fin N, Z n ω) <
            max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} \
          {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω}) := by
      intro x hx
      by_cases hy : √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n x
      · exact Or.inl hy
      · exact Or.inr ⟨hx, hy⟩
    calc μ.real {ω | (∑ n : Fin N, Z n ω) <
            max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0}
        ≤ μ.real ({ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω} ∪
            ({ω | (∑ n : Fin N, Z n ω) <
              max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} \
            {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω})) :=
          measureReal_mono hunion
      _ ≤ μ.real {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω} +
            μ.real ({ω | (∑ n : Fin N, Z n ω) <
              max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} \
            {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω}) :=
          measureReal_union_le _ _
      _ = μ.real {ω | √(2 * (N : ℝ) * q * t) + (1 / 3) * (1 : ℝ) * t < ∑ n : Fin N, X n ω} := by
          rw [hae_sub, add_zero]
  have hbound := iIndepFun.measureReal_sum_gt_bernstein_le_of_sum_sq_le hX_indep
    (fun n _ ↦ hX_mem n) (fun n _ ↦ hX_mean n) (fun n _ ↦ hX_le n) zero_le_one hX_var
    (mul_nonneg (Nat.cast_nonneg N) hq0) ht
  rw [show 2 * ((N : ℝ) * q) * t = 2 * (N : ℝ) * q * t by ring] at hbound
  exact hcongr.trans hbound

/-- **Visit-count half-mean lower-tail corollary (`analysis.tex:203–206`)**:
`μ.real {ω | (∑ n, Z n ω) < max ((1 / 2) * N * q - 2 * t) 0} ≤ Real.exp (-t)`. -/
theorem iIndepFun.measureReal_sum_lt_half_mean_sub_le {N : ℕ} {Z : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ n : Fin N, AEMeasurable (Z n) μ)
    (hmem : ∀ n : Fin N, ∀ᵐ ω ∂μ, 0 ≤ Z n ω ∧ Z n ω ≤ 1)
    {q t : ℝ} (hq : ∀ n : Fin N, μ[Z n] = q) (ht : 0 ≤ t) :
    μ.real {ω | (∑ n : Fin N, Z n ω) < max ((1 / 2) * (N : ℝ) * q - 2 * t) 0} ≤
      Real.exp (-t) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : {ω | (∑ n : Fin 0, Z n ω) < max ((1 / 2) * ((0 : ℕ) : ℝ) * q - 2 * t) 0} =
        ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul,
        zero_sub]
      exact max_le (by linarith) le_rfl
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  have hq0 : 0 ≤ q := (bernoulli_unit_variance_bound (hZ ⟨0, hN⟩) (hmem ⟨0, hN⟩) (hq ⟨0, hN⟩)).1
  have hsqrt : √(2 * (N : ℝ) * q * t) ≤ (1 / 2) * (N : ℝ) * q + t := by
    have hsq : 0 ≤ (√((N : ℝ) * q) - √(2 * t)) ^ 2 := sq_nonneg _
    have hprod : √((N : ℝ) * q) * √(2 * t) = √(2 * (N : ℝ) * q * t) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsq_exp : (√((N : ℝ) * q) - √(2 * t)) ^ 2 =
        (N : ℝ) * q + 2 * t - 2 * (√((N : ℝ) * q) * √(2 * t)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    linarith
  have hsub : {ω | (∑ n : Fin N, Z n ω) < max ((1 / 2) * (N : ℝ) * q - 2 * t) 0} ⊆
      {ω | (∑ n : Fin N, Z n ω) <
        max ((N : ℝ) * q - √(2 * (N : ℝ) * q * t) - (2 / 3) * t) 0} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans_le (max_le_max_right 0 (by linarith))
  exact (measureReal_mono hsub).trans
    (iIndepFun.measureReal_sum_lt_lower_bernstein_le h_indep hZ hmem hq ht)

end BernoulliAndSumConcentration

/-! ### 3. Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness on `Fin 10 → Bool` under the uniform product measure
demonstrating non-vacuity of the categorical empirical Bernstein, empirical variance, uniform
`‖V‖_∞ ≤ H` concentration, and `[0, 1]` visit-count lower-tail bounds. -/
theorem exists_nontrivial_categoricalConcentration_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S) (_ : DecidableEq S)
      (p : PMF S) (X : Fin 10 → Ω → S) (Z : Fin 10 → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ i s', μ.real {ω | X i ω = s'} = (p s').toReal) ∧
      (∀ n, AEMeasurable (Z n) μ) ∧ iIndepFun Z μ ∧
      (∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω ∧ Z n ω ≤ 1) ∧
      (∀ n, μ[Z n] = (1 / 2 : ℝ)) ∧
      μ.real {ω | ¬ (∀ V : S → ℝ, (∀ s, |V s| ≤ 1) →
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V -
          weightMean (fun s' ↦ (p s').toReal) V| ≤
            √(48 * (Fintype.card S : ℝ) / (10 : ℕ) *
              weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V *
              Real.log (((10 : ℕ) * (1 : ℕ) : ℝ) / (1 / 2 : ℝ))) +
            64 * 1 * (Fintype.card S : ℝ) / (10 : ℕ) *
              Real.log (((10 : ℕ) * (1 : ℕ) : ℝ) / (1 / 2 : ℝ)) ∧
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
          8 * weightVariance (fun s' ↦ (p s').toReal) V +
            10 * 1 ^ 2 * (Fintype.card S : ℝ) / (10 : ℕ) *
              Real.log (((10 : ℕ) * (1 : ℕ) : ℝ) / (1 / 2 : ℝ)))} ≤
        2 * (1 / 2 : ℝ) / ((10 : ℕ) * (1 : ℕ) : ℝ) ∧
      μ.real {ω | (∑ n : Fin 10, Z n ω) <
        max ((1 / 2 : ℝ) * (10 : ℕ) * (1 / 2 : ℝ) - 2 * (1 : ℝ)) 0} ≤ Real.exp (-1) := by
  let p : PMF Bool := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, one_div]
    norm_num [ENNReal.inv_two_add_inv_two])
  let Q : Measure Bool := p.toMeasure
  have : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure p
  let P : Measure (Fin 10 → Bool) := Measure.pi fun _ : Fin 10 ↦ Q
  let X : Fin 10 → (Fin 10 → Bool) → Bool := fun i ω ↦ ω i
  let Z : Fin 10 → (Fin 10 → Bool) → ℝ := fun n ω ↦ if ω n then 1 else 0
  have hX_meas : ∀ i : Fin 10, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX_p : ∀ i : Fin 10, ∀ s' : Bool, P.real {ω | X i ω = s'} = (p s').toReal := fun i s' ↦
    measureReal_eq_pmf_toReal_of_map_eq (hX_meas i)
      (measurePreserving_eval (fun _ : Fin 10 ↦ Q) i).map_eq s'
  have hZ_meas : ∀ n : Fin 10, AEMeasurable (Z n) P := fun n ↦
    ((Measurable.of_discrete (α := Bool) (f := fun b ↦ if b then (1 : ℝ) else 0)).comp
      (hX_meas n)).aemeasurable
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hZ_mem : ∀ n : Fin 10, ∀ᵐ ω ∂P, 0 ≤ Z n ω ∧ Z n ω ≤ 1 := fun n ↦
    ae_of_all _ fun ω ↦ by dsimp only [Z]; split_ifs <;> norm_num
  have hZ_mean : ∀ n : Fin 10, P[Z n] = (1 / 2 : ℝ) := fun n ↦ by
    have hmean_eq := prob_weightMean_eq_integral (hX_meas n) (hX_p n)
      (fun b ↦ if b then (1 : ℝ) else 0)
    rw [weightMean_def] at hmean_eq
    have hp_val : ∀ b : Bool, (p b).toReal = (1 / 2 : ℝ) := fun b ↦ by
      dsimp only [p]; simp [PMF.ofFintype_apply]
    simpa [Z, hp_val, Fintype.sum_bool] using hmean_eq
  have h_unif := iIndepFun.measureReal_uniform_linf_concentration_le (K := 10) (H_nat := 1)
    (by omega) le_rfl le_rfl (fun _ ↦ by norm_num) hX_meas hX_indep hX_p
    (H := 1) (δ := 1 / 2) zero_le_one (by norm_num) (by norm_num)
  have h_visit := iIndepFun.measureReal_sum_lt_half_mean_sub_le hZ_indep hZ_meas hZ_mem hZ_mean
    (t := 1) zero_le_one
  exact ⟨Fin 10 → Bool, inferInstance, inferInstance, P, inferInstance, Bool,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    p, X, Z, hX_meas, hX_indep, hX_p, hZ_meas, hZ_indep, hZ_mem, hZ_mean,
    h_unif, h_visit⟩

end Witnesses

end Papers.arxiv_2304_07278
