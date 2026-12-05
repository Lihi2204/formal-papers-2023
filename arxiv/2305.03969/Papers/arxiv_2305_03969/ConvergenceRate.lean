module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiminishingStepsize
public import Papers.arxiv_2305_03969.CompressionAggregation
public import Papers.arxiv_2305_03969.CompressionOptimization
public import Papers.arxiv_2305_03969.PerRoundConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Multi-Round Convergence Rate, Remaining-Horizon Bounds, and Problem Reductions

Formalization of Proposition 1 (`\label{prop: convergence analysis}`, Section 3.2, Appendix B),
Remark 2 (`\label{remark: convergence analysis}`, expanded in v2), problems $\mathscr{P}_1,
\mathscr{P}_2$, Assumption 5, Lemma 3
(`\label{lemma: remaining communication rounds}`, Section 4.1, Appendix C), positive-linear scaling
to $\mathscr{P}_3$, statement-discrepancy counterexamples, and multi-device stochastic non-vacuity
from Zhang, Li, Liu, Jin, Zhu, Zhong, and Quek, *Joint Compression and Deadline Optimization for
Wireless Federated Learning* (`arXiv:2305.03969v2`), under standard Lean axioms.

## Main declarations

- `rateCoeff`, `horizonCommNoise`, `horizonCommNoise_nonneg`,
  `horizonCommNoise_eq_zero_of_uncompressed_no_outage`, `horizonCommNoise_mono`:
  diminishing-stepsize rate coefficient and communication-outage noise term with vanishing and
  monotonicity properties.
- `prop1_sq_dist_bound`, `prop1_convergence_rate`, `prop1_convergence_rate_unclipped`,
  `prop1_convergence_rate_unweighted_c`, `prop1_convergence_rate_uncompressed_no_outage`:
  multi-round expected squared-distance and suboptimality bounds (Proposition 1).
- `remark2_convergence_rate_mono`, `remark2_convergence_rate_unclipped_mono`: Remark 2 comparative
  statics showing larger compression error `δ` (or smaller sparse ratio `r`) and smaller
  transmission success probability `q` widen the Proposition 1 suboptimality bound.
- `achievesEpsAccuracy`, `problemP1TotalTime`, `problemP1Feasible`, `problemP2RemainingTime`,
  `problemP2Feasible`, `lemma3RhsBound`, `lemma3_remaining_rounds_sufficient`,
  `lemma3_min_rounds_le_ceil`, `problemP3Obj_scale_eq`: optimization problems $\mathscr{P}_1,
  \mathscr{P}_2$, remaining-round sufficiency/ceiling bounds (Lemma 3), and $\mathscr{P}_3$ scaling.
- `prop1_literal_unclipped_counterexample`, `lemma3_unrounded_counterexample`,
  `canonicalStochasticFEEL_nonvacuous`: genuine-carrier counterexamples and multi-device witness.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 3.2: Proposition 1 (`\label{prop: convergence analysis}`, lines 679--695) and Remark 2
    (`\label{remark: convergence analysis}`, lines 696--716, expanded in v2).
  - Section 4.1: Problems $\mathscr{P}_1, \mathscr{P}_2$ (lines 745--798), Assumption 5
    (`\label{assumption: gradient norm bounded}`, lines 813--815), Lemma 3
    (`\label{lemma: remaining communication rounds}`, lines 820--829), and Problem $\mathscr{P}_3$
    scaling equivalence (lines 837--845).
  - Appendix B (`\label{subsec: proof of proposition 1}`, lines 1465--1513) & Appendix C
    (`\label{appendix: proof of remaining communicaiton rounds}`, lines 1514--1525).

## Formalization notes

- Proposition 1 (`JCDO_formal_paper_final.tex`, lines 679--695) omits the squared device weights
  $(d_m / d)^2$ in term `(c)` that appear in Appendix B (`\Xi_t`, line 1486) and Lemma 3
  (line 824), and uses the unclipped Cauchy--Schwarz ratio $a_m^{(n)} / (r_m^{(n)} q_m^{(n)}) - 1$
  rather than $(1 + \delta_m^{(n)}) / q_m^{(n)} - 1$, which becomes negative when
  $a_m^{(n)} < r_m^{(n)} q_m^{(n)}$; `prop1_literal_unclipped_counterexample` constructs a witness
  whose literal unclipped RHS is negative while expected suboptimality is positive, whereas
  `prop1_convergence_rate`, `prop1_convergence_rate_unclipped`, and
  `prop1_convergence_rate_unweighted_c` formalize the sharp bound, the unclipped regime, and the
  unweighted corollary.
- Lemma 3 (lines 820--829) and Appendix C (lines 1514--1525) equate the continuous upper bound to
  $\epsilon$ over $\mathbb{R}$ without an integer ceiling $\lceil \cdot \rceil_+$ on
  $N_\epsilon^{(t)} \in \mathbb{N}$; `lemma3_unrounded_counterexample` exhibits a witness with
  $0 < \mathrm{lemma3RhsBound} < 1$ and $N_\epsilon^{(0)} = 1$, while
  `lemma3_remaining_rounds_sufficient` and `lemma3_min_rounds_le_ceil` establish the ceiling
  bound.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_03969
private abbrev Euc (S : ℕ) := EuclideanSpace ℝ (Fin S)

/-! ### 1. Proposition 1: Multi-Round Convergence Rate -/
/-- Asymptotic diminishing-stepsize variance coefficient `A = ℓ * χ ^ 2 / (3 * μ * χ - 2)`. -/
def rateCoeff (ℓ χ μ : ℝ) : ℝ := ℓ * χ ^ 2 / (3 * μ * χ - 2)
/-- Definitional equality for `rateCoeff`. -/
theorem rateCoeff_def (ℓ χ μ : ℝ) : rateCoeff ℓ χ μ = ℓ * χ ^ 2 / (3 * μ * χ - 2) := by rfl
/-- Strict positivity of `rateCoeff ℓ χ μ` when `0 < ℓ` and `2 < 3 * μ * χ`. -/
theorem rateCoeff_pos {ℓ χ μ : ℝ} (hℓ : 0 < ℓ) (hμχ : 2 < 3 * μ * χ) : 0 < rateCoeff ℓ χ μ := by
  have hχ : χ ≠ 0 := fun h0 ↦ (by simp [h0] at hμχ; linarith)
  rw [rateCoeff_def]; exact div_pos (mul_pos hℓ (sq_pos_of_ne_zero hχ)) (sub_pos.mpr hμχ)
/-- Worst-case communication and compression noise over rounds `t, ..., t + l`. -/
def horizonCommNoise (M : ℕ) (weight : Fin M → ℝ) (G : ℝ) (δ q : ℕ → Fin M → ℝ) (t l : ℕ) : ℝ :=
  G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ (1 + δ n m) / q n m) - 1)
/-- Definitional equality for `horizonCommNoise`. -/
theorem horizonCommNoise_def (M : ℕ) (weight : Fin M → ℝ) (G : ℝ) (δ q : ℕ → Fin M → ℝ) (t l : ℕ) :
    horizonCommNoise M weight G δ q t l = G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦
    (1 + δ n m) / q n m) - 1) := by rfl
/-- Nonnegativity of `horizonCommNoise` under `0 ≤ G`, `0 ≤ δ n m`, and `0 < q n m ≤ 1`. -/
theorem horizonCommNoise_nonneg {M : ℕ} (weight : Fin M → ℝ) {G : ℝ} (hG : 0 ≤ G)
    {δ q : ℕ → Fin M → ℝ} (hδ : ∀ n m, 0 ≤ δ n m) (hq0 : ∀ n m, 0 < q n m)
    (hq1 : ∀ n m, q n m ≤ 1) (t l : ℕ) : 0 ≤ horizonCommNoise M weight G δ q t l := by
  rw [horizonCommNoise_def]; exact mul_nonneg hG (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg
    _) (sub_nonneg.mpr <| ((one_le_div (hq0 t m)).mpr (by linarith [hq1 t m, hδ t m])).trans
    (le_maxRange le_rfl (Nat.le_add_right t l) (fun n ↦ (1 + δ n m) / q n m))))
/-- Vanishing of the communication-outage noise term `(c)` when local updates are uncompressed
(`δ = 0`) and transmission is outage-free (`q = 1`) over rounds `t, ..., t + l`. -/
theorem horizonCommNoise_eq_zero_of_uncompressed_no_outage {M : ℕ} (weight : Fin M → ℝ) (G : ℝ)
    {δ q : ℕ → Fin M → ℝ} {t l : ℕ}
    (h : ∀ n m, t ≤ n → n ≤ t + l → δ n m = 0 ∧ q n m = 1) :
    horizonCommNoise M weight G δ q t l = 0 := by
  rw [horizonCommNoise_def]
  have hsum : ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ (1 + δ n m) / q n m) - 1) =
      0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hmax : maxRange t l (fun n ↦ (1 + δ n m) / q n m) = 1 := by
      rw [maxRange_def]
      refine (Finset.sup'_congr _ rfl fun n hn ↦ ?_).trans (Finset.sup'_const _ 1)
      rcases h n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 with ⟨hδ, hq⟩
      simp [hδ, hq]
    simp [hmax]
  rw [hsum, mul_zero]
/-- Monotonicity of `horizonCommNoise` in compression error `δ` (nondecreasing) and successful
transmission probability `q` (nonincreasing) over rounds `t, ..., t + l`. -/
theorem horizonCommNoise_mono {M : ℕ} (weight : Fin M → ℝ) {G : ℝ} (hG : 0 ≤ G)
    {δ₁ δ₂ q₁ q₂ : ℕ → Fin M → ℝ} {t l : ℕ}
    (hδ₁ : ∀ n m, t ≤ n → n ≤ t + l → 0 ≤ δ₁ n m)
    (hδ : ∀ n m, t ≤ n → n ≤ t + l → δ₁ n m ≤ δ₂ n m)
    (hq₂ : ∀ n m, t ≤ n → n ≤ t + l → 0 < q₂ n m)
    (hq : ∀ n m, t ≤ n → n ≤ t + l → q₂ n m ≤ q₁ n m) :
    horizonCommNoise M weight G δ₁ q₁ t l ≤ horizonCommNoise M weight G δ₂ q₂ t l := by
  rw [horizonCommNoise_def, horizonCommNoise_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hG
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right (maxRange_le fun n htn hnl ↦ ?_) 1)
    (sq_nonneg _)
  have hterm : (1 + δ₁ n m) / q₁ n m ≤ (1 + δ₂ n m) / q₂ n m :=
    div_le_div₀ (by linarith [hδ₁ n m htn hnl, hδ n m htn hnl]) (by linarith [hδ n m htn hnl])
      (hq₂ n m htn hnl) (hq n m htn hnl)
  exact hterm.trans (le_maxRange htn hnl (fun k ↦ (1 + δ₂ k m) / q₂ k m))
private lemma nontrivial_euc_of_pos {S : ℕ} (hS : 0 < S) : Nontrivial (Euc S) :=
  ⟨0, EuclideanSpace.single ⟨0, hS⟩ (1 : ℝ),
    fun h ↦ by simpa using congrArg (fun v : Euc S ↦ v ⟨0, hS⟩) h⟩
section Prop1
variable {M S : ℕ} {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
/-- Multi-round expected squared-distance bound under diminishing stepsize `η n = χ / (n + ν)`. -/
theorem prop1_sq_dist_bound (P : StochasticFEELProcess M S Ω) (hS : 0 < S) {t l : ℕ} {χ ν : ℝ} (htν
    : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ) (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ)) (hη : ∀
    n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν)) : ∫ ω, ‖P.w (t + l) ω - P.wStar‖ ^ 2 ∂(ℙ :
    Measure Ω) ≤ (((t : ℝ) + ν) * ∫ ω, ‖P.w t ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) + (2 * χ ^ 2 / (3 *
    P.μ * χ - 2)) * (horizonCommNoise M P.weight P.G P.δ P.q t l + ∑ m : Fin M, (P.weight m) ^ 2 *
    P.σ ^ 2)) / ((t : ℝ) + ν + l) := by
  have _ : Nontrivial (Euc S) := nontrivial_euc_of_pos hS
  have hμℓ : P.μ ≤ P.ℓ := P.strongConvex_globalL.le_of_hasLipschitzGrad P.smooth_globalL
  have hχ_pos : 0 < χ := by by_contra hle; push Not at hle; nlinarith [P.μ_pos]
  let Δ : ℕ → ℝ := fun n ↦ ∫ ω, ‖P.w n ω - P.wStar‖ ^ 2 ∂ℙ
  let D : ℕ → ℝ := fun n ↦ perRoundNoise P.G P.σ P.weight P.δ P.q n
  let Ξ : ℝ := horizonCommNoise M P.weight P.G P.δ P.q t l + ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^
    2
  have hγ_step : ((3 / 2) * P.μ * χ) / ((t : ℝ) + ν) ≤ 1 := by
    have h3 : (3 / 2) * P.ℓ * (1 / (2 * P.ℓ)) = 3 / 4 := by field_simp [P.ℓ_pos.ne']; ring
    linarith [mul_le_mul (by linarith : (3 / 2) * P.μ ≤ (3 / 2) * P.ℓ) hstep (div_pos hχ_pos htν).le
      (by linarith [P.ℓ_pos]),
      show ((3 / 2) * P.μ * χ) / ((t : ℝ) + ν) = (3 / 2) * P.μ * (χ / ((t : ℝ) + ν)) by ring]
  have hΞ_nn : 0 ≤ Ξ := add_nonneg (horizonCommNoise_nonneg P.weight P.G_nonneg P.δ_nonneg P.q_pos
    P.q_le_one t l) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hΔ_nn : ∀ n, 0 ≤ Δ n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_le : ∀ n, t ≤ n → n < t + l → D n ≤ Ξ := fun n htn hnl ↦ by
    dsimp only [D, Ξ]; rw [perRoundNoise_def, horizonCommNoise_def]
    linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right (le_maxRange htn hnl.le (fun k ↦ (1 + P.δ k m) /
      P.q k m)) 1) (sq_nonneg (P.weight m))) P.G_nonneg]
  have hrec : ∀ n, t ≤ n → n < t + l → Δ (n + 1) ≤ (1 - ((3 / 2) * P.μ * χ) / ((n : ℝ) + ν)) * Δ n
    + χ ^ 2 / ((n : ℝ) + ν) ^ 2 * D n := fun n htn hnl ↦ by
    have h5 := lemma5_per_round_improvement P ((hη n htn hnl).trans_le <|
      (div_le_div_of_nonneg_left hχ_pos.le htν (by linarith [Nat.cast_le (α := ℝ).mpr htn])).trans
      hstep)
    rw [hη n htn hnl, div_pow] at h5; exact h5.trans_eq (by dsimp only [Δ, D]; ring)
  refine (Optimization.noisySublinearRecurrence_le_add htν (by linarith) (sq_nonneg χ) hγ_step
    hΞ_nn (hΔ_nn t) (fun n _ _ ↦ hΔ_nn n) hD_le hrec).trans_eq ?_
  congr 2; field_simp [show (3 / 2 : ℝ) * P.μ * χ - 1 ≠ 0 by linarith,
    show 3 * P.μ * χ - 2 ≠ 0 by linarith]; ring
/-- Multi-round expected objective suboptimality bound under diminishing stepsizes. -/
theorem prop1_convergence_rate (P : StochasticFEELProcess M S Ω) (hS : 0 < S) {t l : ℕ} {χ ν : ℝ}
    (htν : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ) (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ)) (hη
    : ∀ n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν)) : ∫ ω, (P.globalL (P.w (t + l) ω) -
    P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ((P.ℓ * ((t : ℝ) + ν) / P.μ) * ∫ ω, (P.globalL (P.w t ω)
    - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ P.μ * ∑ m : Fin M, (P.weight m) ^ 2 *
    P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * horizonCommNoise M P.weight P.G P.δ P.q t l) / ((t : ℝ) + ν +
    l) := by
  have hsmooth_int := (integral_mono (P.integrable_globalL_sub_wStar (t + l))
    ((P.integrable_norm_w_sub_wStar_sq (t + l)).const_mul (P.ℓ / 2)) fun ω ↦
    P.smooth_globalL.sub_le_half_mul_norm_sub_sq_of_isMin P.isMin_wStar (P.w (t + l) ω)).trans_eq
    (integral_const_mul (P.ℓ / 2) _)
  have hconv_int := (integral_const_mul (P.μ / 2) _).symm.trans_le (integral_mono
    ((P.integrable_norm_w_sub_wStar_sq t).const_mul (P.μ / 2)) (P.integrable_globalL_sub_wStar t)
    fun ω ↦ P.strongConvex_globalL.half_mul_norm_sub_sq_le_of_isMin P.isMin_wStar (P.w t ω))
  have hterm_a := (show (P.ℓ / 2) * (((t : ℝ) + ν) * ∫ ω, ‖P.w t ω - P.wStar‖ ^ 2 ∂ℙ) = (P.ℓ * ((t
    : ℝ) + ν) / P.μ) * ((P.μ / 2) * ∫ ω, ‖P.w t ω - P.wStar‖ ^ 2 ∂ℙ) by
      field_simp [P.μ_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hconv_int (div_nonneg
        (mul_nonneg P.ℓ_pos.le htν.le) P.μ_pos.le))
  have hterm_bc : (P.ℓ / 2) * ((2 * χ ^ 2 / (3 * P.μ * χ - 2)) * (horizonCommNoise M P.weight P.G
    P.δ P.q t l + ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2)) = rateCoeff P.ℓ χ P.μ * ∑ m : Fin M,
    (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * horizonCommNoise M P.weight P.G P.δ P.q t l
    := by
    rw [rateCoeff_def]; generalize ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2 = S_var
    field_simp [show 3 * P.μ * χ - 2 ≠ 0 by linarith]; ring
  refine (hsmooth_int.trans (mul_le_mul_of_nonneg_left (prop1_sq_dist_bound P hS htν hμχ hstep hη)
    (by positivity [P.ℓ_pos]))).trans ?_
  rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) l])
/-- Unclipped specialization of `prop1_convergence_rate` when `1 + P.δ n m = a n m / r n m`. -/
theorem prop1_convergence_rate_unclipped (P : StochasticFEELProcess M S Ω) (hS : 0 < S) {t l : ℕ}
    {χ ν : ℝ} {a r : ℕ → Fin M → ℝ} (htν : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ)
    (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ))
    (hη : ∀ n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν))
    (hunclip : ∀ n m, t ≤ n → n ≤ t + l → 1 + P.δ n m = a n m / r n m) :
    ∫ ω, (P.globalL (P.w (t + l) ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ((P.ℓ * ((t : ℝ) + ν) /
      P.μ) * ∫ ω, (P.globalL (P.w t ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ P.μ
      * ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * (P.G * ∑ m : Fin M,
      (P.weight m) ^ 2 * (maxRange t l (fun n ↦ a n m / (r n m * P.q n m)) - 1))) / ((t : ℝ) + ν +
      l) := by
  refine (prop1_convergence_rate P hS htν hμχ hstep hη).trans_eq ?_
  rw [horizonCommNoise_def]; congr 4; refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; rw [maxRange_def, maxRange_def]; exact Finset.sup'_congr _ rfl fun n hn ↦ by
    rw [hunclip n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2, div_div]
/-- Looser corollary of `prop1_convergence_rate` dropping `(P.weight m) ^ 2` in comm noise. -/
theorem prop1_convergence_rate_unweighted_c (P : StochasticFEELProcess M S Ω) (hS : 0 < S)
    {t l : ℕ} {χ ν : ℝ} (htν : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ)
    (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ))
    (hη : ∀ n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν)) :
    ∫ ω, (P.globalL (P.w (t + l) ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ((P.ℓ * ((t : ℝ) + ν) /
      P.μ) * ∫ ω, (P.globalL (P.w t ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ P.μ
      * ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * (P.G * ∑ m : Fin M,
      (maxRange t l (fun n ↦ (1 + P.δ n m) / P.q n m) - 1))) / ((t : ℝ) + ν + l) := by
  have hc_le : horizonCommNoise M P.weight P.G P.δ P.q t l ≤ P.G * ∑ m : Fin M, (maxRange t l (fun
    n ↦ (1 + P.δ n m) / P.q n m) - 1) := by
    rw [horizonCommNoise_def]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
      P.G_nonneg
    have hw1 : P.weight m ≤ 1 := P.sum_weight_eq_one ▸ Finset.single_le_sum (fun k _ ↦
      P.weight_nonneg k) (Finset.mem_univ m)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by nlinarith [P.weight_nonneg m] : (P.weight m) ^ 2 ≤ 1) (sub_nonneg.mpr <| ((one_le_div
      (P.q_pos t m)).mpr (by linarith [P.q_le_one t m, P.δ_nonneg t m])).trans (le_maxRange le_rfl
      (Nat.le_add_right t l) (fun n ↦ (1 + P.δ n m) / P.q n m)))
  exact (prop1_convergence_rate P hS htν hμχ hstep hη).trans (div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hc_le (rateCoeff_pos P.ℓ_pos hμχ).le])
    (by linarith [Nat.cast_nonneg (α := ℝ) l]))
/-- Specialization of `prop1_convergence_rate` in the uncompressed, outage-free regime (`δ = 0`,
`q = 1`), where the communication-outage noise term `(c)` vanishes. -/
theorem prop1_convergence_rate_uncompressed_no_outage (P : StochasticFEELProcess M S Ω)
    (hS : 0 < S) {t l : ℕ} {χ ν : ℝ} (htν : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ)
    (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ))
    (hη : ∀ n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν))
    (hno : ∀ n m, t ≤ n → n ≤ t + l → P.δ n m = 0 ∧ P.q n m = 1) :
    ∫ ω, (P.globalL (P.w (t + l) ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ((P.ℓ * ((t : ℝ) + ν) /
      P.μ) * ∫ ω, (P.globalL (P.w t ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ P.μ
      * ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2) / ((t : ℝ) + ν + l) := by
  have h := prop1_convergence_rate P hS htν hμχ hstep hη
  rwa [horizonCommNoise_eq_zero_of_uncompressed_no_outage P.weight P.G hno, mul_zero, add_zero] at h
end Prop1
/-- Remark 2 comparative statics for Proposition 1: larger compression error (`δ₁ ≤ δ₂`) and
smaller successful transmission probability (`0 < q₂ ≤ q₁`, in particular `0 < q₂ ≤ q₁ ≤ 1`)
increase the mixed term `(1 + δ) / q` and widen the Proposition 1 suboptimality bound. -/
theorem remark2_convergence_rate_mono {M : ℕ} (weight : Fin M → ℝ) {ℓ χ μ ν σ G lossGap : ℝ}
    {δ₁ δ₂ q₁ q₂ : ℕ → Fin M → ℝ} {t l : ℕ} (htν : 0 < (t : ℝ) + ν) (hℓ : 0 < ℓ)
    (hμχ : 2 < 3 * μ * χ) (hG : 0 ≤ G)
    (hδ₁ : ∀ n m, t ≤ n → n ≤ t + l → 0 ≤ δ₁ n m)
    (hδ : ∀ n m, t ≤ n → n ≤ t + l → δ₁ n m ≤ δ₂ n m)
    (hq₂ : ∀ n m, t ≤ n → n ≤ t + l → 0 < q₂ n m)
    (hq : ∀ n m, t ≤ n → n ≤ t + l → q₂ n m ≤ q₁ n m) :
    ((ℓ * ((t : ℝ) + ν) / μ) * lossGap + rateCoeff ℓ χ μ * ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2 +
      rateCoeff ℓ χ μ * horizonCommNoise M weight G δ₁ q₁ t l) / ((t : ℝ) + ν + l) ≤
    ((ℓ * ((t : ℝ) + ν) / μ) * lossGap + rateCoeff ℓ χ μ * ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2 +
      rateCoeff ℓ χ μ * horizonCommNoise M weight G δ₂ q₂ t l) / ((t : ℝ) + ν + l) := by
  have hnoise := horizonCommNoise_mono weight hG hδ₁ hδ hq₂ hq
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hnoise (rateCoeff_pos hℓ hμχ).le])
    (by linarith [Nat.cast_nonneg (α := ℝ) l])
/-- Remark 2 comparative statics in the unclipped regime `1 + δ = a / r`: smaller sparse ratios
`0 < r₂ ≤ r₁` (larger compression error) or smaller successful transmission probabilities
`0 < q₂ ≤ q₁` increase the mixed term `a / (r * q)` and widen the unclipped Proposition 1
suboptimality bound. -/
theorem remark2_convergence_rate_unclipped_mono {M : ℕ} (weight : Fin M → ℝ)
    {ℓ χ μ ν σ G lossGap : ℝ} {a r₁ r₂ q₁ q₂ : ℕ → Fin M → ℝ} {t l : ℕ}
    (htν : 0 < (t : ℝ) + ν) (hℓ : 0 < ℓ) (hμχ : 2 < 3 * μ * χ) (hG : 0 ≤ G)
    (ha : ∀ n m, t ≤ n → n ≤ t + l → 0 ≤ a n m)
    (hr₂ : ∀ n m, t ≤ n → n ≤ t + l → 0 < r₂ n m)
    (hr : ∀ n m, t ≤ n → n ≤ t + l → r₂ n m ≤ r₁ n m)
    (hq₂ : ∀ n m, t ≤ n → n ≤ t + l → 0 < q₂ n m)
    (hq : ∀ n m, t ≤ n → n ≤ t + l → q₂ n m ≤ q₁ n m) :
    ((ℓ * ((t : ℝ) + ν) / μ) * lossGap + rateCoeff ℓ χ μ * ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2 +
      rateCoeff ℓ χ μ * (G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ a n m / (r₁ n m
      * q₁ n m)) - 1))) / ((t : ℝ) + ν + l) ≤
    ((ℓ * ((t : ℝ) + ν) / μ) * lossGap + rateCoeff ℓ χ μ * ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2 +
      rateCoeff ℓ χ μ * (G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ a n m / (r₂ n m
      * q₂ n m)) - 1))) / ((t : ℝ) + ν + l) := by
  have hmax : ∀ m : Fin M, maxRange t l (fun n ↦ a n m / (r₁ n m * q₁ n m)) ≤
      maxRange t l (fun n ↦ a n m / (r₂ n m * q₂ n m)) := fun m ↦ maxRange_le fun n htn hnl ↦ by
    have hterm : a n m / (r₁ n m * q₁ n m) ≤ a n m / (r₂ n m * q₂ n m) :=
      div_le_div_of_nonneg_left (ha n m htn hnl) (mul_pos (hr₂ n m htn hnl) (hq₂ n m htn hnl))
        (mul_le_mul (hr n m htn hnl) (hq n m htn hnl) (hq₂ n m htn hnl).le
          (lt_of_lt_of_le (hr₂ n m htn hnl) (hr n m htn hnl)).le)
    exact hterm.trans (le_maxRange htn hnl (fun k ↦ a k m / (r₂ k m * q₂ k m)))
  have hc : G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ a n m / (r₁ n m * q₁ n m))
      - 1) ≤ G * ∑ m : Fin M, (weight m) ^ 2 * (maxRange t l (fun n ↦ a n m / (r₂ n m * q₂ n m))
      - 1) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hmax m) 1) (sq_nonneg _)) hG
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hc (rateCoeff_pos hℓ hμχ).le])
    (by linarith [Nat.cast_nonneg (α := ℝ) l])

/-! ### 2. Problems $\mathscr{P}_1, \mathscr{P}_2$, Lemma 3, & Surrogate $\mathscr{P}_3$ -/
section Problems
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
/-- Expected global objective suboptimality `𝔼[L(w^{(n)}) - L(w^*)] ≤ ε` at round `n`. -/
def achievesEpsAccuracy {M S : ℕ} (P : StochasticFEELProcess M S Ω) (ε : ℝ) (n : ℕ) : Prop :=
  ∫ ω, (P.globalL (P.w n ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ε
/-- Definitional iff for `achievesEpsAccuracy`. -/
@[simp, grind =] theorem achievesEpsAccuracy_iff {M S : ℕ} (P : StochasticFEELProcess M S Ω) (ε :
    ℝ) (n : ℕ) : achievesEpsAccuracy P ε n ↔ ∫ ω, (P.globalL (P.w n ω) - P.globalL P.wStar) ∂(ℙ :
    Measure Ω) ≤ ε := Iff.rfl
/-- Total training deadline latency `∑_{n=0}^{N-1} T_D^{(n)}` over `N` rounds. -/
def problemP1TotalTime (N : ℕ) (T_D : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.range N, T_D n
/-- Definitional equality for `problemP1TotalTime`. -/
theorem problemP1TotalTime_def (N : ℕ) (T_D : ℕ → ℝ) : problemP1TotalTime N T_D = ∑ n ∈
    Finset.range N, T_D n := by rfl
/-- Feasibility predicate for offline joint compression-deadline optimization over `N` rounds. -/
def problemP1Feasible (sys : FeelSystem) (P : StochasticFEELProcess sys.M sys.S Ω) (ε : ℝ) (N : ℕ)
    (r : ℕ → Fin sys.M → ℝ) (T_D : ℕ → ℝ) : Prop :=
  achievesEpsAccuracy P ε N ∧ (∀ n < N, ∀ m : Fin sys.M, compTime sys m ≤ T_D n) ∧
  (∀ n < N, ∀ m : Fin sys.M, r n m ∈ Set.Ioc 0 1) ∧
  (∀ n < N, ∀ m : Fin sys.M, P.q n m = llnSuccessProb sys m (r n m) (T_D n))
/-- Definitional iff for `problemP1Feasible`. -/
@[simp, grind =] theorem problemP1Feasible_iff (sys : FeelSystem) (P : StochasticFEELProcess sys.M
    sys.S Ω) (ε : ℝ) (N : ℕ) (r : ℕ → Fin sys.M → ℝ) (T_D : ℕ → ℝ) : problemP1Feasible sys P ε N r
    T_D ↔ achievesEpsAccuracy P ε N ∧ (∀ n < N, ∀ m : Fin sys.M, compTime sys m ≤ T_D n) ∧ (∀ n <
    N, ∀ m : Fin sys.M, r n m ∈ Set.Ioc 0 1) ∧ (∀ n < N, ∀ m : Fin sys.M, P.q n m = llnSuccessProb
    sys m (r n m) (T_D n)) := Iff.rfl
/-- Remaining training latency `∑_{n=t}^{t+l-1} T_D^{(n)}` from round `t` over `l` rounds. -/
def problemP2RemainingTime (t l : ℕ) (T_D : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Ico t (t + l), T_D n
/-- Definitional equality for `problemP2RemainingTime`. -/
theorem problemP2RemainingTime_def (t l : ℕ) (T_D : ℕ → ℝ) : problemP2RemainingTime t l T_D = ∑ n ∈
    Finset.Ico t (t + l), T_D n := by rfl
/-- At `t = 0`, `problemP2RemainingTime 0 N T_D` coincides with `problemP1TotalTime N T_D`. -/
@[simp] theorem problemP2RemainingTime_zero_left (N : ℕ) (T_D : ℕ → ℝ) : problemP2RemainingTime 0 N
    T_D = problemP1TotalTime N T_D := by
  rw [problemP2RemainingTime_def, problemP1TotalTime_def, zero_add, Nat.Ico_zero_eq_range]
/-- Under stationary deadline `T_D n = T_D_t` on `[t, t + l)`, remaining latency is `l * T_D_t`. -/
theorem problemP2RemainingTime_eq_mul_of_const {t l : ℕ} {T_D : ℕ → ℝ} {T_D_t : ℝ} (hTD : ∀ n, t ≤
    n → n < t + l → T_D n = T_D_t) : problemP2RemainingTime t l T_D = (l : ℝ) * T_D_t := by
  rw [problemP2RemainingTime_def, Finset.sum_congr rfl fun n hn ↦ hTD n (Finset.mem_Ico.mp hn).1
    (Finset.mem_Ico.mp hn).2, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
    nsmul_eq_mul]
/-- Feasibility predicate for online stationary-tail optimization starting at round `t`. -/
def problemP2Feasible (sys : FeelSystem) (P : StochasticFEELProcess sys.M sys.S Ω) (ε : ℝ)
    (t l : ℕ) (r : ℕ → Fin sys.M → ℝ) (T_D : ℕ → ℝ) : Prop :=
  achievesEpsAccuracy P ε (t + l) ∧ (∀ m : Fin sys.M, compTime sys m ≤ T_D t) ∧
  (∀ n, t ≤ n → T_D n = T_D t) ∧ (∀ m : Fin sys.M, r t m ∈ Set.Ioc 0 1) ∧
  (∀ n, t ≤ n → ∀ m : Fin sys.M, r n m = r t m) ∧
  (∀ n, t ≤ n → ∀ m : Fin sys.M, P.q n m = llnSuccessProb sys m (r n m) (T_D n))
/-- Definitional iff for `problemP2Feasible`. -/
@[simp, grind =] theorem problemP2Feasible_iff (sys : FeelSystem) (P : StochasticFEELProcess sys.M
    sys.S Ω) (ε : ℝ) (t l : ℕ) (r : ℕ → Fin sys.M → ℝ) (T_D : ℕ → ℝ) : problemP2Feasible sys P ε t
    l r T_D ↔ achievesEpsAccuracy P ε (t + l) ∧ (∀ m : Fin sys.M, compTime sys m ≤ T_D t) ∧ (∀ n, t
    ≤ n → T_D n = T_D t) ∧ (∀ m : Fin sys.M, r t m ∈ Set.Ioc 0 1) ∧ (∀ n, t ≤ n → ∀ m : Fin sys.M,
    r n m = r t m) ∧ (∀ n, t ≤ n → ∀ m : Fin sys.M, P.q n m = llnSuccessProb sys m (r n m) (T_D n))
    := Iff.rfl
/-- Stationary-tail feasibility at `t = 0` implies offline feasibility over `N` rounds. -/
theorem problemP2Feasible_zero_imp_problemP1Feasible {sys : FeelSystem}
    {P : StochasticFEELProcess sys.M sys.S Ω} {ε : ℝ} {N : ℕ} {r : ℕ → Fin sys.M → ℝ}
    {T_D : ℕ → ℝ} (h : problemP2Feasible sys P ε 0 N r T_D) :
    problemP1Feasible sys P ε N r T_D := by
  rcases h with ⟨hacc, hcomp, hTD, hr, hr_eq, hq⟩; rw [zero_add] at hacc
  exact ⟨hacc, fun n _ m ↦ hTD n (Nat.zero_le n) ▸ hcomp m, fun n _ m ↦ hr_eq n (Nat.zero_le n) m ▸
    hr m, fun n _ m ↦ hq n (Nat.zero_le n) m⟩
/-- Continuous upper-bound expression for remaining communication rounds to reach `ε`-accuracy. -/
def lemma3RhsBound (sys : FeelSystem) (t : ℕ) (ν χ ℓ μ ε σ G lossGap : ℝ)
    (α r : Fin sys.M → ℝ) (T_D : ℝ) : ℝ :=
  (ℓ * ((t : ℝ) + ν) / (μ * ε)) * lossGap - (t : ℝ) - ν + (rateCoeff ℓ χ μ / ε) * ∑ m : Fin sys.M,
    (deviceWeight sys.d m) ^ 2 * σ ^ 2 + (rateCoeff ℓ χ μ * G / ε) * ∑ m : Fin sys.M, (deviceWeight
    sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1)
/-- Definitional equality for `lemma3RhsBound`. -/
theorem lemma3RhsBound_def (sys : FeelSystem) (t : ℕ) (ν χ ℓ μ ε σ G lossGap : ℝ) (α r : Fin sys.M
    → ℝ) (T_D : ℝ) : lemma3RhsBound sys t ν χ ℓ μ ε σ G lossGap α r T_D = (ℓ * ((t : ℝ) + ν) / (μ *
    ε)) * lossGap - (t : ℝ) - ν + (rateCoeff ℓ χ μ / ε) * ∑ m : Fin sys.M, (deviceWeight sys.d m) ^
    2 * σ ^ 2 + (rateCoeff ℓ χ μ * G / ε) * ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / (r
    m * llnSuccessProb sys m (r m) T_D) - 1) := by rfl
/-- Under a stationary tail and `1 + P.δ n m ≤ α m / r m`, any integer round count `l` satisfying
`lemma3RhsBound ... ≤ l` achieves `ε`-accuracy at round `t + l`. -/
theorem lemma3_remaining_rounds_sufficient (sys : FeelSystem)
    (P : StochasticFEELProcess sys.M sys.S Ω) (hweight : ∀ m, P.weight m = deviceWeight sys.d m)
    {t l : ℕ} {ν χ ε T_D : ℝ} {α r : Fin sys.M → ℝ} (htν : 0 < (t : ℝ) + ν)
    (hμχ : 2 < 3 * P.μ * χ) (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ))
    (hη : ∀ n, t ≤ n → n < t + l → P.η n = χ / ((n : ℝ) + ν))
    (hq : ∀ n m, t ≤ n → n ≤ t + l → P.q n m = llnSuccessProb sys m (r m) T_D)
    (hδ : ∀ n m, t ≤ n → n ≤ t + l → 1 + P.δ n m ≤ α m / r m) (hε : 0 < ε)
    (hl : lemma3RhsBound sys t ν χ P.ℓ P.μ ε P.σ P.G (∫ ω, (P.globalL (P.w t ω) - P.globalL
      P.wStar) ∂(ℙ : Measure Ω)) α r T_D ≤ (l : ℝ)) :
    achievesEpsAccuracy P ε (t + l) := by
  rw [achievesEpsAccuracy_iff]
  have hcomm_le : horizonCommNoise sys.M P.weight P.G P.δ P.q t l ≤ P.G * ∑ m : Fin sys.M,
    (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1) := by
    rw [horizonCommNoise_def]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
      P.G_nonneg
    rw [hweight m]; refine mul_le_mul_of_nonneg_left (sub_le_sub_right (maxRange_le ?_) 1)
      (sq_nonneg _)
    intro n htn hnl; rw [hq n m htn hnl, ← div_div]
    exact div_le_div_of_nonneg_right (hδ n m htn hnl) (llnSuccessProb_pos sys m (r m) T_D).le
  let gap0 : ℝ := ∫ ω, (P.globalL (P.w t ω) - P.globalL P.wStar) ∂ℙ
  have hrhs_eq : ((P.ℓ * ((t : ℝ) + ν) / P.μ) * gap0 + rateCoeff P.ℓ χ P.μ * ∑ m, (deviceWeight
    sys.d m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * (P.G * ∑ m, (deviceWeight sys.d m) ^ 2 * (α m /
    (r m * llnSuccessProb sys m (r m) T_D) - 1))) / ε - ((t : ℝ) + ν) = lemma3RhsBound sys t ν χ
    P.ℓ P.μ ε P.σ P.G gap0 α r T_D := by
    rw [lemma3RhsBound_def]; generalize ∑ m, (deviceWeight sys.d m) ^ 2 * P.σ ^ 2 = S_var
    field_simp [P.μ_pos.ne', hε.ne']; ring
  exact ((prop1_convergence_rate P sys.hS htν hμχ hstep hη).trans (div_le_div_of_nonneg_right
    (by rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ by rw [hweight m]]
        linarith [mul_le_mul_of_nonneg_left hcomm_le (rateCoeff_pos P.ℓ_pos hμχ).le])
    (by linarith [Nat.cast_nonneg (α := ℝ) l]))).trans
    (Optimization.horizonRounds_sufficient hε htν (hrhs_eq ▸ hl))
/-- Minimum remaining round count bound via natural-number ceiling `⌈lemma3RhsBound ...⌉₊`. -/
theorem lemma3_min_rounds_le_ceil (sys : FeelSystem) (P : StochasticFEELProcess sys.M sys.S Ω)
    (hweight : ∀ m, P.weight m = deviceWeight sys.d m) {t : ℕ} {ν χ ε T_D : ℝ}
    {α r : Fin sys.M → ℝ} (htν : 0 < (t : ℝ) + ν) (hμχ : 2 < 3 * P.μ * χ)
    (hstep : χ / ((t : ℝ) + ν) ≤ 1 / (2 * P.ℓ)) (hη : ∀ n, t ≤ n → P.η n = χ / ((n : ℝ) + ν))
    (hq : ∀ n m, t ≤ n → P.q n m = llnSuccessProb sys m (r m) T_D)
    (hδ : ∀ n m, t ≤ n → 1 + P.δ n m ≤ α m / r m) (hε : 0 < ε) :
    let B := lemma3RhsBound sys t ν χ P.ℓ P.μ ε P.σ P.G (∫ ω, (P.globalL (P.w t ω) - P.globalL
      P.wStar) ∂(ℙ : Measure Ω)) α r T_D;
    {l : ℕ | achievesEpsAccuracy P ε (t + l)}.Nonempty ∧ sInf {l : ℕ | achievesEpsAccuracy P ε (t +
      l)} ≤ ⌈B⌉₊ := by
  intro B; have hceil := lemma3_remaining_rounds_sufficient sys P hweight htν hμχ hstep (fun n htn
    _ ↦ hη n htn) (fun n m htn _ ↦ hq n m htn) (fun n m htn _ ↦ hδ n m htn) hε (Nat.le_ceil B)
  exact ⟨⟨⌈B⌉₊, hceil⟩, Nat.sInf_le hceil⟩
end Problems
/-- Exact positive-linear scaling equivalence between `problemP3Obj` and `T_D * lemma3RhsBound`. -/
theorem problemP3Obj_scale_eq (sys : FeelSystem) (t : ℕ) {ν χ ℓ μ ε σ G lossGap : ℝ} (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hμχ : 2 < 3 * μ * χ) (hε : 0 < ε) (hG : 0 < G) (α r : Fin sys.M → ℝ) (T_D : ℝ) :
    (rateCoeff ℓ χ μ * G / ε) * problemP3Obj sys (trainingStateCoeff sys t ν χ μ ℓ ε σ G lossGap) α
    r T_D = T_D * lemma3RhsBound sys t ν χ ℓ μ ε σ G lossGap α r T_D := by
  have hχ : χ ≠ 0 := fun h0 ↦ (by simp [h0] at hμχ; linarith)
  have hsub : 3 * μ * χ - 2 ≠ 0 := (sub_pos.mpr hμχ).ne'
  rw [problemP3Obj_def, trainingStateCoeff_def, lemma3RhsBound_def, rateCoeff_def, show ∑ m : Fin
    sys.M, (deviceWeight sys.d m) ^ 2 * (σ ^ 2 / G) = (∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2
    * σ ^ 2) / G by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm]
  generalize 3 * μ * χ - 2 = D at hsub ⊢
  generalize ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * σ ^ 2 = S_var
  generalize ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m)
    T_D) - 1) = S_comm
  field_simp [hsub, hℓ.ne', hμ.ne', hχ, hε.ne', hG.ne']; ring

/-! ### 3. Stochastic FEEL Trajectory Builder, Counterexamples & Multi-Device Witness -/
private abbrev TrajIdx (M : ℕ) := ℕ × Fin M × Bool
private def TrajSpace (M : ℕ) (_ : Fin M → unitInterval) : Type := TrajIdx M → Bool
private def trajBit {M : ℕ} {q : Fin M → unitInterval} (k : TrajIdx M) (ω : TrajSpace M q) : Bool :=
  ω k
private def trajCoord {M : ℕ} (q : Fin M → unitInterval) (k : TrajIdx M) : Measure Bool :=
  if k.2.2 then bernoulliMeasure true false (q k.2.1)
  else bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
private instance instIsProbTrajCoord {M : ℕ} (q : Fin M → unitInterval) (k : TrajIdx M) :
    IsProbabilityMeasure (trajCoord q k) := by unfold trajCoord; split_ifs <;> infer_instance
private instance instMeasureSpaceTrajSpace (M : ℕ) (q : Fin M → unitInterval) :
    MeasureSpace (TrajSpace M q) :=
  { toMeasurableSpace := (inferInstance : MeasurableSpace (TrajIdx M → Bool)), volume :=
    Measure.infinitePi (trajCoord q) }
private instance instIsProbTrajSpace (M : ℕ) (q : Fin M → unitInterval) : IsProbabilityMeasure (ℙ :
    Measure (TrajSpace M q)) := by
  change IsProbabilityMeasure (Measure.infinitePi (trajCoord q)); infer_instance
private lemma sigmaFinite_trim_prob {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {m : MeasurableSpace Ω}
    (hm : m ≤ MeasureSpace.toMeasurableSpace) : SigmaFinite ((ℙ).trim hm) :=
  have : IsFiniteMeasure ((ℙ).trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top _ _⟩
  inferInstance
section Traj
variable {M S : ℕ} {q : Fin M → unitInterval}
private lemma mp_trajBit (k : TrajIdx M) :
    MeasurePreserving (trajBit (q := q) k) (ℙ : Measure (TrajSpace M q)) (trajCoord q k) :=
  measurePreserving_eval_infinitePi (μ := trajCoord q) k
@[instance_reducible] private def mTrajSet (A : Set (TrajIdx M)) :
    MeasurableSpace (TrajSpace M q) := ⨆ k ∈ A, MeasurableSpace.comap (trajBit k) inferInstance
private lemma mTrajSet_le (A : Set (TrajIdx M)) :
    mTrajSet (q := q) A ≤ MeasureSpace.toMeasurableSpace :=
  iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le
private lemma mTrajSet_mono {A B : Set (TrajIdx M)} (h : A ⊆ B) :
    mTrajSet (q := q) A ≤ mTrajSet (q := q) B := biSup_mono h
private lemma meas_trajBit_set {A : Set (TrajIdx M)} {k : TrajIdx M} (hk : k ∈ A) :
    Measurable[mTrajSet (q := q) A] (trajBit (q := q) k) :=
  (measurable_iff_comap_le.mpr le_rfl).mono (le_biSup (fun i ↦ MeasurableSpace.comap (trajBit i)
    inferInstance) hk) le_rfl
private lemma indep_mTrajSet {A B : Set (TrajIdx M)} (hAB : Disjoint A B) :
    Indep (mTrajSet (q := q) A) (mTrajSet (q := q) B) (ℙ : Measure (TrajSpace M q)) :=
  indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) (iIndepFun_infinitePi (P :=
    trajCoord q) fun _ ↦ measurable_id) hAB
private def trajRx (n : ℕ) (m : Fin M) (ω : TrajSpace M q) : ℝ :=
  if trajBit (n, m, true) ω then 1 else 0
private lemma trajRx_bdd (n : ℕ) (m : Fin M) (ω : TrajSpace M q) : 0 ≤ trajRx n m ω ∧ trajRx n m ω
    ≤ 1 := by
  dsimp [trajRx]; cases trajBit (n, m, true) ω <;> constructor <;> norm_num
private def trajNoise (hS : 0 < S) (σ : ℝ) (n : ℕ) (m : Fin M) (ω : TrajSpace M q) : Euc S :=
  (if trajBit (n, m, false) ω then σ else -σ) • EuclideanSpace.single ⟨0, hS⟩ (1 : ℝ)
private lemma trajNoise_zero (hS : 0 < S) (n : ℕ) (m : Fin M) (ω : TrajSpace M q) : trajNoise (q :=
    q) hS 0 n m ω = 0 := by
  dsimp [trajNoise]; cases trajBit (n, m, false) ω <;> simp
private def trajW (hS : 0 < S) (weight : Fin M → ℝ) (q : Fin M → unitInterval) (σ : ℝ) (η : ℕ → ℝ)
    (w₀ : Euc S) : ℕ → TrajSpace M q → Euc S
  | 0 => fun _ ↦ w₀
  | n + 1 => fun ω ↦ let wn := trajW hS weight q σ η w₀ n ω
      wn - η n • ∑ m : Fin M, (weight m / (q m : ℝ)) • (trajRx n m ω • (wn + trajNoise hS σ n m ω))
private lemma meas_trajRx {A : Set (TrajIdx M)} {n : ℕ} {m : Fin M} (hmem : (n, m, true) ∈ A) :
    Measurable[mTrajSet (q := q) A] (trajRx (q := q) n m) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (meas_trajBit_set hmem)
private lemma meas_trajNoise (hS : 0 < S) (σ : ℝ) {A : Set (TrajIdx M)} {n : ℕ} {m : Fin M}
    (hmem : (n, m, false) ∈ A) : Measurable[mTrajSet (q := q) A] (trajNoise (q := q) hS σ n m) :=
  (measurable_of_finite (fun b : Bool ↦ (if b then σ else -σ) • EuclideanSpace.single (⟨0, hS⟩ :
    Fin S) (1 : ℝ))).comp (meas_trajBit_set hmem)
private lemma norm_trajNoise_eq (hS : 0 < S) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) (m : Fin M) (ω :
    TrajSpace M q) : ‖trajNoise (q := q) hS σ n m ω‖ = σ := by
  dsimp [trajNoise]; rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  cases trajBit (n, m, false) ω <;> simp [abs_of_nonneg hσ]
private lemma integral_trajNoise_sq (hS : 0 < S) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) (m : Fin M) : ∫ ω,
    ‖trajNoise (q := q) hS σ n m ω‖ ^ 2 ∂(ℙ : Measure (TrajSpace M q)) = σ ^ 2 := by
  simp_rw [norm_trajNoise_eq hS hσ n m, integral_const]; simp
private lemma integral_trajNoise_zero (hS : 0 < S) (σ : ℝ) (n : ℕ) (m : Fin M) : ∫ ω, trajNoise (q
    := q) hS σ n m ω ∂(ℙ : Measure (TrajSpace M q)) = 0 := by
  let f : Bool → Euc S := fun b ↦ (if b then σ else -σ) • EuclideanSpace.single ⟨0, hS⟩ (1 : ℝ)
  have hmp := mp_trajBit (q := q) (n, m, false)
  change ∫ ω : TrajSpace M q, f (trajBit (n, m, false) ω) ∂ℙ = 0
  rw [← integral_map hmp.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hmp.map_eq]; change ∫ b, f b ∂bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ = 0
  rw [integral_bernoulliMeasure]; dsimp [f]; simp only [neg_smul, smul_neg, smul_smul]; norm_num
private lemma trajRx_prob_one (q : Fin M → unitInterval) (n : ℕ) (m : Fin M) : (ℙ : Measure
    (TrajSpace M q)).real {ω | trajRx n m ω = 1} = (q m : ℝ) := by
  have hmp := mp_trajBit (q := q) (n, m, true)
  rw [show {ω : TrajSpace M q | trajRx n m ω = 1} = trajBit (q := q) (n, m, true) ⁻¹' {true} by
      ext ω; cases h : trajBit (n, m, true) ω <;> simp [trajRx, h],
    hmp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem (q m) (measurableSet_singleton true) (by simp)
    (by simp)
private lemma trajW_bdd (hS : 0 < S) (weight : Fin M → ℝ) (hw0 : ∀ m, 0 ≤ weight m)
    (hw1 : ∑ m, weight m = 1) (q : Fin M → unitInterval) (hq_half : ∀ m, (1 / 2 : ℝ) ≤ (q m : ℝ))
    {σ : ℝ} (hσ : 0 ≤ σ) (η : ℕ → ℝ) (hη0 : ∀ n, 0 ≤ η n) (hη_half : ∀ n, η n ≤ 1 / 2)
    (w₀ : Euc S) (n : ℕ) :
    Measurable[mTrajSet (q := q) {k : TrajIdx M | k.1 < n}] (trajW hS weight q σ η w₀ n) ∧
    ∀ ω, ‖trajW hS weight q σ η w₀ n ω‖ ≤ ‖w₀‖ + σ := by
  induction n with
  | zero => exact ⟨measurable_const, fun _ ↦ by dsimp [trajW]; linarith⟩
  | succ n ih =>
    rcases ih with ⟨hm_n, hbdd_n⟩
    have hm_n' := hm_n.mono (mTrajSet_mono (B := {k : TrajIdx M | k.1 < n + 1}) fun _ hk ↦
      Nat.lt_succ_of_lt hk) le_rfl
    refine ⟨hm_n'.sub ((Finset.measurable_sum Finset.univ fun m _ ↦ ((meas_trajRx (Nat.lt_succ_self
      n)).smul (hm_n'.add (meas_trajNoise hS σ (Nat.lt_succ_self n)))).const_smul (weight m / (q m
      : ℝ))).const_smul (η n)), fun ω ↦ ?_⟩
    let wn := trajW hS weight q σ η w₀ n ω
    let R := ∑ m : Fin M, (weight m / (q m : ℝ)) * trajRx n m ω
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun m _ ↦ mul_nonneg (div_nonneg (hw0 m) (q m).2.1)
      (trajRx_bdd n m ω).1
    have hR2 : R ≤ 2 := (Finset.sum_le_sum fun m _ ↦ mul_le_mul (div_le_div_of_nonneg_left (hw0 m)
      (by norm_num) (hq_half m)) (trajRx_bdd n m ω).2 (trajRx_bdd n m ω).1 (div_nonneg (hw0 m)
      (by norm_num))).trans_eq <| by
        rw [show ∑ m : Fin M, (weight m / (1 / 2 : ℝ)) * 1 = (∑ m, weight m) * 2 by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hw1, one_mul]
    have hsplit : trajW hS weight q σ η w₀ (n + 1) ω = (1 - η n * R) • wn - η n • ∑ m : Fin M,
      (weight m / (q m : ℝ) * trajRx n m ω) • trajNoise hS σ n m ω := by
      simp only [trajW, wn, R, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, smul_smul,
        sub_add_eq_sub_sub, sub_smul, one_smul]
    have h1 : ‖(1 - η n * R) • wn‖ ≤ (1 - η n * R) * (‖w₀‖ + σ) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hη0 n, hη_half n])]
      exact mul_le_mul_of_nonneg_left (hbdd_n ω) (by nlinarith [hη0 n, hη_half n])
    have h2 : ‖η n • ∑ m : Fin M, (weight m / (q m : ℝ) * trajRx n m ω) • trajNoise hS σ n m ω‖ ≤ η
      n * R * (‖w₀‖ + σ) := by
      rw [norm_smul, Real.norm_of_nonneg (hη0 n), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (hη0 n)
      dsimp only [R]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (div_nonneg (hw0 m) (q m).2.1) (trajRx_bdd n m
        ω).1), norm_trajNoise_eq hS hσ n m ω]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w₀]) (mul_nonneg (div_nonneg (hw0
        m) (q m).2.1) (trajRx_bdd n m ω).1)
    have hstep := (norm_sub_le _ _).trans (add_le_add h1 h2); rw [← hsplit] at hstep; linarith
private lemma condExp_add_trajNoise (hS : 0 < S) {W : TrajSpace M q → Euc S} {σ : ℝ} (hσ : 0 ≤ σ)
    {n : ℕ} {m : Fin M} {A : Set (TrajIdx M)} {mF : MeasurableSpace (TrajSpace M q)}
    (hnot : (n, m, false) ∉ A) (hle : mF ≤ mTrajSet (q := q) A) (hW_m : Measurable[mF] W)
    (hW_lp : MemLp W 2 ℙ) : ℙ[fun ω ↦ W ω + trajNoise hS σ n m ω | mF] =ᵐ[ℙ] W := by
  have hmF_le : mF ≤ MeasureSpace.toMeasurableSpace := hle.trans (mTrajSet_le A)
  have : SigmaFinite ((ℙ).trim hmF_le) := sigmaFinite_trim_prob hmF_le
  have hN_lp : MemLp (trajNoise (q := q) hS σ n m) 2 ℙ := MemLp.of_bound ((meas_trajNoise hS σ (A
    := univ) (mem_univ _)).mono (mTrajSet_le _) le_rfl).aestronglyMeasurable σ
    (Filter.Eventually.of_forall fun ω ↦ (norm_trajNoise_eq hS hσ n m ω).le)
  have hw_ce := condExp_of_stronglyMeasurable hmF_le hW_m.stronglyMeasurable (hW_lp.integrable
    one_le_two)
  have hn_ce : ℙ[trajNoise hS σ n m | mF] =ᵐ[ℙ] 0 := (condExp_indep_eq (mTrajSet_le _) hmF_le
    (meas_trajNoise hS σ (A := {(n, m, false)}) (mem_singleton _)).stronglyMeasurable
    (indep_of_indep_of_le_right (indep_mTrajSet (disjoint_singleton_left.mpr hnot)) hle)).trans
    (by rw [integral_trajNoise_zero hS σ n m]; rfl)
  change ℙ[W + trajNoise hS σ n m | mF] =ᵐ[ℙ] W
  exact (condExp_add (hW_lp.integrable one_le_two) (hN_lp.integrable one_le_two) mF).trans
    (((Filter.EventuallyEq.of_eq hw_ce).add hn_ce).trans (Filter.EventuallyEq.of_eq (add_zero _)))
private lemma condExp_self_traj {mF : MeasurableSpace (TrajSpace M q)} (hmF : mF ≤
    MeasureSpace.toMeasurableSpace) {f : TrajSpace M q → Euc S} (hf_m : Measurable[mF] f) (hf_lp :
    MemLp f 2 ℙ) : ℙ[f | mF] =ᵐ[ℙ] f := by
  have : SigmaFinite ((ℙ).trim hmF) := sigmaFinite_trim_prob hmF
  have hsm : @StronglyMeasurable (TrajSpace M q) (Euc S)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace mF _ := hf_m.stronglyMeasurable
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmF hsm (hf_lp.integrable
    one_le_two))
end Traj
private abbrev WGSet (M n : ℕ) : Set (TrajIdx M) := {k | k.1 < n ∨ (k.1 = n ∧ k.2.2 = false)}
private lemma trajG_bdd (sys : FeelSystem) (q : Fin sys.M → unitInterval)
    (hq_half : ∀ m, (1 / 2 : ℝ) ≤ (q m : ℝ)) {σ : ℝ} (hσ : 0 ≤ σ) (η : ℕ → ℝ)
    (hη0 : ∀ n, 0 ≤ η n) (hη_half : ∀ n, η n ≤ 1 / 2) (w₀ : Euc sys.S) (n : ℕ) (m : Fin sys.M) :
    let W := trajW sys.hS (deviceWeight sys.d) q σ η w₀ n;
    let Gfn := fun ω ↦ W ω + trajNoise sys.hS σ n m ω;
    Measurable[mTrajSet (q := q) {k | k.1 < n}] W ∧
    Measurable[mTrajSet (q := q) (WGSet sys.M n)] Gfn ∧
    (∀ ω, ‖Gfn ω‖ ≤ ‖w₀‖ + 2 * σ) ∧ MemLp W 2 ℙ ∧ MemLp Gfn 2 ℙ := by
  intro W Gfn; have hmb := trajW_bdd sys.hS (deviceWeight sys.d) (deviceWeight_nonneg sys.d)
    sys.sum_deviceWeight_eq_one q hq_half hσ η hη0 hη_half w₀ n
  have hgm := (hmb.1.mono (mTrajSet_mono (B := WGSet sys.M n) fun _ hk ↦ Or.inl hk) le_rfl).add
    (meas_trajNoise sys.hS σ (m := m) (A := WGSet sys.M n) (Or.inr ⟨rfl, rfl⟩))
  have hgb : ∀ ω, ‖Gfn ω‖ ≤ ‖w₀‖ + 2 * σ := fun ω ↦ (norm_add_le _ _).trans
    (by linarith [hmb.2 ω, norm_trajNoise_eq sys.hS hσ n m ω])
  exact ⟨hmb.1, hgm, hgb, MemLp.of_bound (hmb.1.mono (mTrajSet_le _) le_rfl).aestronglyMeasurable _
    (Filter.Eventually.of_forall hmb.2), MemLp.of_bound (hgm.mono (mTrajSet_le _)
    le_rfl).aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)⟩
private lemma quadLoss_eq (sys : FeelSystem) (hsample : ∀ m j w, sys.sampleLoss m j w = (1 / 2) *
    ‖w‖ ^ 2) : (∀ m w, localLoss sys m w = (1 / 2) * ‖w‖ ^ 2) ∧ (∀ w, globalLoss sys w = (1 / 2) *
    ‖w‖ ^ 2) := by
  have hloc : ∀ m w, localLoss sys m w = (1 / 2) * ‖w‖ ^ 2 := fun m w ↦ by
    rw [localLoss_def, Finset.sum_congr rfl fun j _ ↦ hsample m j w, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (sys.hd_pos
      m).ne')]
  refine ⟨hloc, fun w ↦ ?_⟩; rw [globalLoss_eq_weighted_sum,
    Finset.sum_congr rfl fun m _ ↦ by rw [hloc m], ← Finset.sum_mul, sys.sum_deviceWeight_eq_one,
    one_mul]
private lemma quadLoss_props {S : ℕ} : TauCeti.HasLipschitzGrad 1 (fun w : Euc S ↦ (1 / 2 : ℝ) *
    ‖w‖ ^ 2) id ∧ StrongConvexOn Set.univ 1 (fun w : Euc S ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) ∧ IsMinOn (fun
    w : Euc S ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ 0 := by
  refine ⟨by rw [show (fun w : Euc S ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) = fun w ↦ ‖w‖ ^ 2 / 2 from
      funext fun _ ↦ by ring]; exact TauCeti.hasLipschitzGrad_half_norm_sq, ?_,
    fun x _ ↦ by dsimp; rw [norm_zero]; nlinarith [sq_nonneg ‖x‖]⟩
  rw [strongConvexOn_iff_convex, show (fun x : Euc S ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) =
    fun _ ↦ 0 from funext fun _ ↦ by ring]; exact convexOn_const 0 convex_univ
@[reducible] private def mkQuadFEELProcess (sys : FeelSystem)
    (hsample : ∀ m j w, sys.sampleLoss m j w = (1 / 2) * ‖w‖ ^ 2) (q : Fin sys.M → unitInterval)
    (hq_half : ∀ m, (1 / 2 : ℝ) ≤ (q m : ℝ)) (σ G : ℝ) (hσ : 0 ≤ σ) (η : ℕ → ℝ)
    (hη0 : ∀ n, 0 ≤ η n) (hη_half : ∀ n, η n ≤ 1 / 2) (w₀ : Euc sys.S)
    (hG_le : (‖w₀‖ + 2 * σ) ^ 2 ≤ G) : StochasticFEELProcess sys.M sys.S (TrajSpace sys.M q) :=
  let h := trajG_bdd sys q hq_half hσ η hη0 hη_half w₀; let m0 : Fin sys.M := ⟨0, sys.hM⟩
  let hq_eq := funext (quadLoss_eq sys hsample).2
  let W := trajW sys.hS (deviceWeight sys.d) q σ η w₀
  let Gfn := fun n m ω ↦ W n ω + trajNoise sys.hS σ n m ω
  { localL := localLoss sys, gradLocalL := fun _ w ↦ w, globalL := globalLoss sys, gradGlobalL :=
    id, weight := deviceWeight sys.d, weight_nonneg := deviceWeight_nonneg sys.d, sum_weight_eq_one
    := sys.sum_deviceWeight_eq_one, globalL_eq := globalLoss_eq_weighted_sum sys,
    gradGlobalL_eq := fun _ ↦ (by
      simp_rw [← Finset.sum_smul, sys.sum_deviceWeight_eq_one, one_smul]; rfl),
    wStar := 0, ℓ := 1, ℓ_pos := zero_lt_one, μ := 1, μ_pos := zero_lt_one, isMin_wStar := hq_eq ▸
    quadLoss_props.2.2, smooth_globalL := hq_eq ▸ quadLoss_props.1, strongConvex_globalL := hq_eq ▸
    quadLoss_props.2.1, w := W, g := Gfn, compG := Gfn, rx := trajRx, q := fun _ m ↦ (q m : ℝ),
    q_pos := fun _ m ↦ (by linarith [hq_half m]), q_le_one := fun _ m ↦ (q m).2.2, δ := fun _ _ ↦
    0, δ_nonneg := fun _ _ ↦ le_rfl, σ := σ, σ_nonneg := hσ, G := G, G_nonneg := (sq_nonneg
    _).trans hG_le, η := η, η_nonneg := hη0, update_eq := fun _ _ ↦ rfl, mW := fun n ↦ mTrajSet (q
    := q) {k | k.1 < n}, mWG := fun n ↦ mTrajSet (q := q) (WGSet sys.M n), mW_le := fun _ ↦
    mTrajSet_le _, mWG_le := fun _ ↦ mTrajSet_le _, mW_le_mWG := fun _ ↦ biSup_mono fun _ hk ↦
    Or.inl hk, stronglyMeasurable_w_mW := fun n ↦ (h n m0).1.stronglyMeasurable,
    stronglyMeasurable_g_mWG := fun n m ↦ (h n m).2.1.stronglyMeasurable,
    stronglyMeasurable_compG := fun n m ↦ ((h n m).2.1.mono (mTrajSet_le _)
      le_rfl).stronglyMeasurable,
    measurable_rx := fun _ _ ↦ (meas_trajRx (A := univ) (mem_univ _)).mono (mTrajSet_le _) le_rfl,
    memLp_w := fun n ↦ (h n m0).2.2.2.1, memLp_g := fun n m ↦ (h n m).2.2.2.2, memLp_compG := fun n
    m ↦ (h n m).2.2.2.2, memLp_gradLocalL := fun n _ ↦ (h n m0).2.2.2.1,
    rx_zero_or_one := fun n m ↦ Filter.Eventually.of_forall fun ω ↦ (by
      dsimp [trajRx]; cases trajBit (n, m, true) ω <;> simp), rx_prob_one := trajRx_prob_one q,
    rx_pairwise_indep := fun n m₁ m₂ hm₁₂ ↦ indep_of_indep_of_le (indep_mTrajSet
      (disjoint_singleton.mpr fun heq ↦ hm₁₂ (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1))
      (meas_trajRx (A := {(n, m₁, true)}) (mem_singleton _)).comap_le (meas_trajRx (A := {(n, m₂,
      true)}) (mem_singleton _)).comap_le,
    rx_indep_state := fun n ↦ (by
      have hdisj : Disjoint {k : TrajIdx sys.M | k.1 = n ∧ k.2.2 = true} (WGSet sys.M n) :=
        disjoint_left.mpr fun _ ⟨rfl, ht⟩ hc ↦ hc.elim (Nat.lt_irrefl _) fun ⟨_, hf⟩ ↦
        Bool.false_ne_true (hf.symm.trans ht)
      have hrx_m := @measurable_pi_iff _ _ _ (mTrajSet (q := q) {k | k.1 = n ∧ k.2.2 = true}) _
        |>.mpr fun (m : Fin sys.M) ↦ meas_trajRx (m := m) ⟨rfl, rfl⟩
      have hg_m := @measurable_pi_iff _ _ _ (mTrajSet (q := q) (WGSet sys.M n)) _ |>.mpr fun m ↦ (h
        n m).2.1
      exact indep_of_indep_of_le (indep_mTrajSet hdisj) hrx_m.comap_le (((h n m0).1.mono
        (biSup_mono fun _ hk ↦ Or.inl hk) le_rfl).prodMk (hg_m.prodMk hg_m)).comap_le),
    sgd_condExp := fun n m ↦ condExp_add_trajNoise sys.hS hσ (by simp) le_rfl (h n m).1 (h n
      m).2.2.2.1,
    sgd_condExp_other := fun n m₁ m₂ hm₁₂ ↦ (by
      let A : Set (TrajIdx sys.M) := {k | k.1 < n ∨ k = (n, m₂, false)}
      have hg₂ := ((h n m₁).1.mono (mTrajSet_mono (B := A) fun _ hk ↦ Or.inl hk) le_rfl).add
        (meas_trajNoise sys.hS σ (m := m₂) (A := A) (Or.inr rfl))
      exact condExp_add_trajNoise sys.hS hσ (A := A) (fun hmem ↦ hmem.elim (Nat.lt_irrefl _) fun
        heq ↦ hm₁₂ (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1) (sup_le (biSup_mono fun _ hk ↦
        Or.inl hk) hg₂.comap_le) ((h n m₁).1.mono le_sup_left le_rfl) (h n m₁).2.2.2.1),
    sgd_var_le := fun n m ↦ (by
      simp_rw [Gfn, add_sub_cancel_left]; exact (integral_trajNoise_sq sys.hS hσ n m).le),
    comp_condExp := fun n m ↦ condExp_self_traj (mTrajSet_le _) (h n m).2.1 (h n m).2.2.2.2,
    comp_condExp_other := fun n m₁ m₂ _ ↦ condExp_self_traj (sup_le (mTrajSet_le _) ((h n
      m₂).2.1.mono (mTrajSet_le _) le_rfl).comap_le) ((h n m₁).2.1.mono le_sup_left le_rfl) (h n
      m₁).2.2.2.2, comp_var_le := fun _ _ ↦ (by simp),
    grad_second_moment_le := fun n m ↦ (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _
      ↦ sq_nonneg _) (integrable_const G) (Filter.Eventually.of_forall fun ω ↦ (pow_le_pow_left₀
      (norm_nonneg _) ((h n m).2.2.1 ω) 2).trans hG_le)).trans_eq (by simp) }
private lemma exp_neg_tenth_bounds : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) ∧ Real.exp (-1 / 10) ≤ 10 /
    11 ∧ Real.exp (-1 / 10) < 1 := by
  have hup_pos : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  refine
    ⟨by linarith [Real.add_one_le_exp (-1 / 10 : ℝ)], ?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg, inv_eq_one_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
private lemma gradientShapeFactor_pos_smul {S : ℕ} {g : Euc S} {c : ℝ} (hc : 0 < c) :
    gradientShapeFactor (c • g) = gradientShapeFactor g := by
  by_cases hg0 : g = 0; · simp [hg0]
  rw [gradientShapeFactor_def, gradientShapeFactor_def, Optimization.sparsifyShapeFactor_def,
    Optimization.sparsifyShapeFactor_def, show ∑ i : Fin S, |(c • g) i| = c * ∑ i : Fin S, |g i| by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [abs_mul, abs_of_pos hc],
    show ∑ i : Fin S, ((c • g) i) ^ 2 = c ^ 2 * ∑ i : Fin S, (g i) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_pow], mul_pow]
  generalize ∑ i : Fin S, |g i| = s₁; generalize ∑ i : Fin S, (g i) ^ 2 = s₂
  field_simp [pow_ne_zero 2 hc.ne']
@[reducible] private def sEta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
private lemma sEta_bdd (n : ℕ) : 0 ≤ sEta n ∧ sEta n ≤ 1 / 2 :=
  ⟨by dsimp [sEta]; positivity,
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
@[reducible] private def w2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]
private lemma w2_props {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ‖w2 a b‖ ^ 2 = a ^ 2 + b ^ 2 ∧
    gradientShapeFactor (w2 a b) = (a + b) ^ 2 / (2 * (a ^ 2 + b ^ 2)) ∧ ∀ i, w2 a b i ≠ 0 :=
  ⟨by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp,
    by rw [gradientShapeFactor_def, Optimization.sparsifyShapeFactor_def]
       simp [Fintype.card_fin, Fin.sum_univ_two, abs_of_pos ha, abs_of_pos hb],
    fun i ↦ by fin_cases i <;> simp [ha.ne', hb.ne']⟩
@[reducible] private def mkSimpleSys {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (d : Fin M → ℕ)
    (hd : ∀ m, 0 < d m) (P : Fin M → ℝ) (hP : ∀ m, 0 < P m) : FeelSystem :=
  { S := S, hS := hS, M := M, hM := hM, B := 1, hB := zero_lt_one, N₀ := 1, hN₀ := zero_lt_one, κ
    := 1, hκ := zero_le_one, b := 1, hb := zero_lt_one, d := d, hd_pos := hd, P := P, hP := hP, σSq
    := fun _ ↦ 1, hσSq := fun _ ↦ zero_lt_one, f := fun _ ↦ 1, hf := fun _ ↦ zero_lt_one,
    sampleLoss := fun _ _ w ↦ (1 / 2) * ‖w‖ ^ 2 }
@[reducible] private def sSys : FeelSystem :=
  mkSimpleSys (S := 2) (M := 1) (by norm_num) (by norm_num) ![1] (fun m ↦ by fin_cases m; norm_num)
    ![10] (fun m ↦ by fin_cases m; norm_num)
private lemma sSys_props : (∀ m : Fin sSys.M, compTime sSys m < 3) ∧
    (∀ m : Fin sSys.M, llnSuccessProb sSys m 1 3 = Real.exp (-1 / 10)) ∧
    deviceWeight sSys.d 0 = 1 :=
  ⟨fun m ↦ by rw [compTime_def]; fin_cases m; norm_num [sSys, mkSimpleSys],
    fun m ↦ by rw [llnSuccessProb_def, compTime_def]; fin_cases m; norm_num [sSys, mkSimpleSys],
    by rw [sSys.deviceWeight_eq, totalSamples_def, Fin.sum_univ_one]; norm_num [sSys, mkSimpleSys]⟩
@[reducible] private def sQ : Fin sSys.M → unitInterval := fun m ↦
  ⟨llnSuccessProb sSys m 1 3, (llnSuccessProb_pos _ m 1 3).le, (sSys_props.2.1 m).trans_le
    exp_neg_tenth_bounds.2.2.le⟩
private lemma sDev_collinear (w₀ : Euc sSys.S) (n : ℕ) (ω : TrajSpace 1 sQ) : ∃ c : ℝ, (4 / 9 : ℝ)
    ^ n ≤ c ∧ c ≤ 1 ∧ trajW sSys.hS (deviceWeight sSys.d) sQ 0 sEta w₀ n ω = c • w₀ := by
  induction n with
  | zero => exact ⟨1, by norm_num, le_rfl, (one_smul ℝ w₀).symm⟩
  | succ n ih =>
    rcases ih with ⟨c, hc_low, hc1, hcn⟩; let r0 := trajRx n (0 : Fin 1) ω / Real.exp (-1 / 10)
    have hr0_nn : 0 ≤ r0 := div_nonneg (trajRx_bdd n 0 ω).1 (Real.exp_pos _).le
    have hr0_le : r0 ≤ 10 / 9 := (div_le_div₀ zero_le_one (trajRx_bdd n 0 ω).2 (by norm_num)
      exp_neg_tenth_bounds.1).trans_eq (by norm_num)
    have hc0 : 0 ≤ c := (by positivity : (0 : ℝ) ≤ (4 / 9) ^ n).trans hc_low
    refine ⟨(1 - sEta n * r0) * c, ?_, (mul_le_mul_of_nonneg_right
      (by nlinarith [(sEta_bdd n).1] : 1 - sEta n * r0 ≤ 1) hc0).trans (by linarith), ?_⟩
    · rw [pow_succ']; exact mul_le_mul (by nlinarith [(sEta_bdd n).2]) hc_low (by positivity)
        (by nlinarith [(sEta_bdd n).2])
    · dsimp [trajW]; rw [Fin.sum_univ_one, trajNoise_zero sSys.hS n 0 ω, add_zero, hcn,
        sSys_props.2.2]
      change c • w₀ - sEta n • ((1 / llnSuccessProb sSys 0 1 3) • (trajRx n 0 ω • (c • w₀))) = ((1
        - sEta n * r0) * c) • w₀
      rw [sSys_props.2.1 0, smul_smul, smul_smul, smul_smul, ← sub_smul]; congr 1; dsimp [r0]; ring
@[reducible] private def mkSDev (w₀ : Euc 2) (G : ℝ) (hG : ‖w₀‖ ^ 2 ≤ G) :
    StochasticFEELProcess sSys.M sSys.S (TrajSpace 1 sQ) :=
  mkQuadFEELProcess sSys (fun _ _ _ ↦ rfl) sQ
    (fun m ↦ by dsimp [sQ]; linarith [sSys_props.2.1 m, exp_neg_tenth_bounds.1])
    0 G le_rfl sEta (fun n ↦ (sEta_bdd n).1) (fun n ↦ (sEta_bdd n).2) w₀ (by simpa using hG)
private lemma mkSDev_props (w₀ : Euc 2) (G : ℝ) (hG : ‖w₀‖ ^ 2 ≤ G) (hnz : ∀ i, w₀ i ≠ 0) :
    let P := mkSDev w₀ G hG; (∫ ω, (P.globalL (P.w 0 ω) - P.globalL P.wStar) ∂(ℙ : Measure
      (TrajSpace 1 sQ)) = (1 / 2) * ‖w₀‖ ^ 2) ∧ (∀ n m, P.q n m = llnSuccessProb sSys m 1 3 ∧
      0 < P.q n m ∧ P.q n m < 1) ∧ (∀ n m ω i, P.g n m ω i ≠ 0) ∧
      (∀ n m ω, gradientShapeFactor (P.g n m ω) = gradientShapeFactor w₀) := by
  intro P; have hloss := (quadLoss_eq sSys (fun _ _ _ ↦ rfl)).2
  have hg_col : ∀ n m ω, ∃ c : ℝ, 0 < c ∧ P.g n m ω = c • w₀ := fun n m ω ↦ by
    rcases sDev_collinear w₀ n ω with ⟨c, hc_low, _, hcw⟩
    refine ⟨c, lt_of_lt_of_le (by positivity) hc_low, ?_⟩
    change trajW sSys.hS (deviceWeight sSys.d) sQ 0 sEta w₀ n ω + trajNoise sSys.hS 0 n m ω = c • w₀
    rw [trajNoise_zero sSys.hS n m ω, add_zero, hcw]
  refine ⟨?_, fun _ m ↦ ⟨rfl, llnSuccessProb_pos _ m 1 3, by
      change llnSuccessProb sSys m 1 3 < 1; rw [sSys_props.2.1 m]; exact exp_neg_tenth_bounds.2.2⟩,
    fun n m ω i ↦ (hg_col n m ω).elim fun c hc ↦ hc.2 ▸ mul_ne_zero hc.1.ne' (hnz i),
    fun n m ω ↦ (hg_col n m ω).elim fun c hc ↦ by rw [hc.2, gradientShapeFactor_pos_smul hc.1]⟩
  change ∫ _ : TrajSpace 1 sQ, (globalLoss sSys w₀ - globalLoss sSys 0) ∂ℙ = (1 / 2) * ‖w₀‖ ^ 2
  rw [integral_const, hloss w₀, hloss 0, norm_zero]; simp
/-- Genuine-carrier counterexample to the literal unclipped multi-round convergence-rate bound: on
an explicit wireless FEEL system (`S = 2`, `M = 1`) with finite deadline `T_D = 3`, `r = 1`,
quadratic loss, and full-support `w_0 = ![3 / 10, 1 / 10]`, both unweighted and weighted literal
unclipped right-hand sides are `< 0 < 𝔼[L(w^{(1)}) - L(w^*)]`. -/
theorem prop1_literal_unclipped_counterexample :
    ∃ (sys : FeelSystem) (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (P : StochasticFEELProcess sys.M sys.S Ω), let T_D : ℝ := 3; let χ : ℝ := 1; let ν : ℝ := 2;
      2 ≤ sys.S ∧ 1 ≤ sys.M ∧ (∀ m, P.weight m = deviceWeight sys.d m) ∧ (∀ m, compTime sys m <
      T_D) ∧ (∀ n m, P.q n m = llnSuccessProb sys m 1 T_D ∧ 0 < P.q n m ∧ P.q n m < 1) ∧ (∀ n m,
      P.δ n m = 0) ∧ (∀ n, P.η n = χ / ((n : ℝ) + ν)) ∧ 2 < 3 * P.μ * χ ∧ χ / ν ≤ 1 / (2 * P.ℓ) ∧
      (∀ n m ω i, P.g n m ω i ≠ 0) ∧ (∀ n m ω, gradientShapeFactor (P.g n m ω) = 4 / 5) ∧ (((P.ℓ *
      ν / P.μ) * ∫ ω, (P.globalL (P.w 0 ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ
      P.μ * ∑ m : Fin sys.M, (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * (P.G * ∑ m : Fin
      sys.M, (maxRange 0 1 (fun n ↦ (4 / 5 : ℝ) / (1 * P.q n m)) - 1))) / (ν + 1) < 0) ∧ (((P.ℓ * ν
      / P.μ) * ∫ ω, (P.globalL (P.w 0 ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ χ
      P.μ * ∑ m : Fin sys.M, (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ χ P.μ * (P.G * ∑ m : Fin
      sys.M, (P.weight m) ^ 2 * (maxRange 0 1 (fun n ↦ (4 / 5 : ℝ) / (1 * P.q n m)) - 1))) / (ν +
      1) < 0) ∧ (0 < ∫ ω, (P.globalL (P.w 1 ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω)) := by
  rcases sSys_props with ⟨hcomp, hq_eq, hw_eq⟩; let w₀ := w2 (3 / 10) (1 / 10)
  rcases w2_props (a := 3 / 10) (b := 1 / 10) (by norm_num) (by norm_num) with ⟨hw0_s, hw0_g, hnz⟩
  have hw₀_sq : ‖w₀‖ ^ 2 = 1 / 10 := hw0_s.trans (by norm_num); let P := mkSDev w₀ 1 (by linarith)
  rcases mkSDev_props w₀ 1 (by linarith) hnz with ⟨hgap0, hqP, hgnz, hgshape⟩
  have hmax : maxRange 0 1 (fun n ↦ (4 / 5 : ℝ) / (1 * P.q n 0)) =
      (4 / 5 : ℝ) / Real.exp (-1 / 10) := by
    rw [show (fun n ↦ (4 / 5 : ℝ) / (1 * P.q n 0)) = fun _ ↦ (4 / 5 : ℝ) / Real.exp (-1 / 10) from
      funext fun _ ↦ by change _ / (1 * llnSuccessProb sSys 0 1 3) = _; rw [one_mul, hq_eq 0],
      maxRange_const]
  have hfrac_le : (4 / 5 : ℝ) / Real.exp (-1 / 10) ≤ 8 / 9 := (div_le_div_of_nonneg_left
    (by norm_num) (by norm_num) exp_neg_tenth_bounds.1).trans_eq (by norm_num)
  refine ⟨sSys, TrajSpace 1 sQ, inferInstance, inferInstance, P, le_rfl, le_rfl, fun _ ↦ rfl,
    hcomp, hqP, fun _ _ ↦ rfl, fun _ ↦ rfl, by norm_num, by norm_num, hgnz,
    fun n m ω ↦ (hgshape n m ω).trans (hw0_g.trans (by norm_num)), ?_, ?_, ?_⟩
  · dsimp only; rw [hgap0, hw₀_sq, rateCoeff_def, Fin.sum_univ_one, Fin.sum_univ_one, hmax]
    dsimp [P, mkSDev, mkQuadFEELProcess]; nlinarith
  · dsimp only; rw [hgap0, hw₀_sq, rateCoeff_def, Fin.sum_univ_one, Fin.sum_univ_one,
      show P.weight 0 = 1 from hw_eq, hmax]; dsimp [P, mkSDev, mkQuadFEELProcess]; nlinarith
  · have hloss := (quadLoss_eq sSys (fun _ _ _ ↦ rfl)).2
    have hint := integral_mono (integrable_const (4 / 405 : ℝ)) (P.integrable_globalL_sub_wStar 1)
      fun ω ↦ by
        rcases sDev_collinear w₀ 1 ω with ⟨c, hc_low, _, hcw⟩; rw [pow_one] at hc_low
        change (4 / 405 : ℝ) ≤ globalLoss sSys (P.w 1 ω) - globalLoss sSys 0
        rw [hloss _, hloss 0, show P.w 1 ω = c • w₀ from hcw, norm_smul, Real.norm_of_nonneg
          (by linarith), mul_pow, hw₀_sq, norm_zero]; nlinarith
    rw [integral_const] at hint; simp at hint; linarith
/-- Genuine-carrier counterexample to unrounded remaining-round bounds: with `M = 1, S = 2`,
uniform-magnitude full-support gradient (`gradientShapeFactor = α = 1`), `r = 1`, `δ = 0`, `T_D =
3`, `χ = 1, ν = 2`, and `ε = 9 / 10`, `sInf {l | achievesEpsAccuracy P ε l} = 1` while
`lemma3RhsBound` lies strictly in `(0, 1)`. -/
theorem lemma3_unrounded_counterexample :
    ∃ (sys : FeelSystem) (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (P : StochasticFEELProcess sys.M sys.S Ω), let T_D : ℝ := 3; let χ : ℝ := 1; let ν : ℝ := 2;
      let ε : ℝ := 9 / 10; let α : Fin sys.M → ℝ := fun _ ↦ 1; let r : Fin sys.M → ℝ := fun _ ↦ 1;
      let B := lemma3RhsBound sys 0 ν χ P.ℓ P.μ ε P.σ P.G (∫ ω, (P.globalL (P.w 0 ω) - P.globalL
      P.wStar) ∂(ℙ : Measure Ω)) α r T_D; (∀ m, P.weight m = deviceWeight sys.d m) ∧ (∀ m, compTime
      sys m < T_D) ∧ (∀ n m, P.q n m = llnSuccessProb sys m (r m) T_D ∧ 0 < P.q n m ∧ P.q n m < 1)
      ∧ (∀ n m, P.δ n m = 0 ∧ 1 + P.δ n m ≤ α m / r m) ∧ (∀ n m ω i, P.g n m ω i ≠ 0) ∧ (∀ n m ω,
      gradientShapeFactor (P.g n m ω) = α m) ∧ (∀ n, P.η n = χ / ((n : ℝ) + ν)) ∧ 2 < 3 * P.μ * χ ∧
      χ / ν ≤ 1 / (2 * P.ℓ) ∧ ¬ achievesEpsAccuracy P ε 0 ∧ achievesEpsAccuracy P ε 1 ∧ sInf {l : ℕ
      | achievesEpsAccuracy P ε l} = 1 ∧ 0 < B ∧ B < 1 := by
  rcases sSys_props with ⟨hcomp, hq_eq, hw_eq⟩; rcases exp_neg_tenth_bounds with ⟨hq_low, hq_up, _⟩
  let w₀ := w2 1 1; rcases w2_props zero_lt_one zero_lt_one with ⟨hw0_s, hw0_g, hw₀_nz⟩
  have hw₀_sq : ‖w₀‖ ^ 2 = 2 := hw0_s.trans (by norm_num); let P := mkSDev w₀ 2 hw₀_sq.le
  rcases mkSDev_props w₀ 2 hw₀_sq.le hw₀_nz with ⟨hgap0_raw, hqP, hgnz, hgshape⟩
  have hgap0 : ∫ ω, (P.globalL (P.w 0 ω) - P.globalL P.wStar) ∂ℙ = 1 :=
    hgap0_raw.trans (by linarith)
  let B := lemma3RhsBound sSys 0 2 1 1 1 (9 / 10) 0 2 (∫ ω, (P.globalL (P.w 0 ω) - P.globalL
    P.wStar) ∂ℙ) (fun _ ↦ 1) (fun _ ↦ 1) 3
  have hB_eq : B = (20 / 9 : ℝ) / Real.exp (-1 / 10) - 2 := by
    dsimp [B]; rw [hgap0, lemma3RhsBound_def, rateCoeff_def, Fin.sum_univ_one, Fin.sum_univ_one,
      hw_eq, hq_eq 0]; norm_num; field_simp [(Real.exp_pos (-1 / 10 : ℝ)).ne']; ring
  have hB_pos : 0 < B := by
    rw [hB_eq]; linarith [(by norm_num : (22 / 9 : ℝ) = (20 / 9) / (10 / 11)).trans_le
      (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hq_up)]
  have hB_lt1 : B < 1 := by
    rw [hB_eq]; linarith [(div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 20 / 9) (by norm_num)
      hq_low).trans_eq (by norm_num : (20 / 9 : ℝ) / (9 / 10) = 200 / 81)]
  have hnot0 : ¬ achievesEpsAccuracy P (9 / 10) 0 := by
    rw [achievesEpsAccuracy_iff, hgap0]; norm_num
  have hacc1 : achievesEpsAccuracy P (9 / 10) 1 := by
    simpa using lemma3_remaining_rounds_sufficient sSys P (fun _ ↦ rfl) (t := 0) (l := 1) (ν := 2)
      (χ := 1) (ε := 9 / 10) (T_D := 3) (α := fun _ ↦ 1) (r := fun _ ↦ 1) (by norm_num)
      (by norm_num) (by norm_num) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ by change (1 : ℝ) + 0 ≤ 1 / 1; norm_num) (by norm_num)
      (by simpa [B] using hB_lt1.le)
  exact ⟨sSys, TrajSpace 1 sQ, inferInstance, inferInstance, P, fun _ ↦ rfl, hcomp, hqP,
    fun _ _ ↦ ⟨rfl, by change (1 : ℝ) + 0 ≤ 1 / 1; norm_num⟩, hgnz,
    fun n m ω ↦ (hgshape n m ω).trans (hw0_g.trans (by norm_num)), fun _ ↦ rfl, by norm_num,
    by norm_num, hnot0, hacc1, le_antisymm (Nat.sInf_le hacc1) (le_csInf ⟨1, hacc1⟩ fun l hl ↦
      (Nat.eq_zero_or_pos l).elim (fun h0 ↦ False.elim (hnot0 (h0 ▸ hl))) id), hB_pos, hB_lt1⟩
/-- Multi-device stochastic non-vacuity witness for `StochasticFEELProcess` (`M = 2`, `S = 3`). -/
theorem canonicalStochasticFEEL_nonvacuous : ∃ (sys : FeelSystem) (Ω : Type) (_ : MeasureSpace Ω)
    (_ : IsProbabilityMeasure (ℙ : Measure Ω)) (P : StochasticFEELProcess sys.M sys.S Ω) (hM2 :
    sys.M = 2), sys.S = 3 ∧ P.weight ⟨0, sys.hM⟩ = 2 / 3 ∧ P.weight ⟨1, by omega⟩ = 1 / 3 ∧ (∀ n m,
    P.q n m = llnSuccessProb sys m 1 4 ∧ 0 < P.q n m ∧ P.q n m < 1) ∧ P.q 0 ⟨0, sys.hM⟩ ≠ P.q 0 ⟨1,
    by omega⟩ ∧ 0 < P.σ ∧ (∀ m, ∫ ω, ‖P.g 0 m ω - P.gradLocalL m (P.w 0 ω)‖ ^ 2 ∂(ℙ : Measure Ω) =
    1) ∧ (∀ l : ℕ, ∫ ω, (P.globalL (P.w l ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) ≤ ((P.ℓ * 2 /
    P.μ) * ∫ ω, (P.globalL (P.w 0 ω) - P.globalL P.wStar) ∂(ℙ : Measure Ω) + rateCoeff P.ℓ 1 P.μ *
    ∑ m : Fin sys.M, (P.weight m) ^ 2 * P.σ ^ 2 + rateCoeff P.ℓ 1 P.μ * horizonCommNoise sys.M
    P.weight P.G P.δ P.q 0 l) / (2 + (l : ℝ))) := by
  let sys := mkSimpleSys (S := 3) (M := 2) (by norm_num) (by norm_num) ![2, 1]
    (fun m ↦ by fin_cases m <;> norm_num) ![2, 4] (fun m ↦ by fin_cases m <;> norm_num)
  have hq0_eq : llnSuccessProb sys ⟨0, sys.hM⟩ 1 4 = Real.exp (-1 / 2) := by
    rw [llnSuccessProb_def, compTime_def]; norm_num [sys, mkSimpleSys]
  have hq1_eq : llnSuccessProb sys ⟨1, by decide⟩ 1 4 = Real.exp (-1 / 4) := by
    rw [llnSuccessProb_def, compTime_def]; norm_num [sys, mkSimpleSys]
  have hq_bounds : ∀ m : Fin sys.M, (1 / 2 : ℝ) ≤ llnSuccessProb sys m 1 4 ∧ llnSuccessProb sys m 1
    4 < 1 := fun m ↦ by
    fin_cases m
    · change 1 / 2 ≤ llnSuccessProb sys ⟨0, sys.hM⟩ 1 4 ∧ _; rw [hq0_eq]
      exact ⟨by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)], Real.exp_lt_one_iff.mpr (by norm_num)⟩
    · change 1 / 2 ≤ llnSuccessProb sys ⟨1, by decide⟩ 1 4 ∧ _; rw [hq1_eq]
      exact ⟨by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)], Real.exp_lt_one_iff.mpr (by norm_num)⟩
  let qUnit : Fin sys.M → unitInterval := fun m ↦ ⟨llnSuccessProb sys m 1 4, (llnSuccessProb_pos
    sys m 1 4).le, (hq_bounds m).2.le⟩
  let w₀ : Euc sys.S := WithLp.toLp 2 ![2, 1, 2]
  have hw₀_norm : ‖w₀‖ = 3 := by
    nlinarith [norm_nonneg w₀, show ‖w₀‖ ^ 2 = 9 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [w₀]]
  let P := mkQuadFEELProcess sys (fun _ _ _ ↦ rfl) qUnit (fun m ↦ (hq_bounds m).1) 1 25 zero_le_one
    sEta (fun n ↦ (sEta_bdd n).1) (fun n ↦ (sEta_bdd n).2) w₀ (by rw [hw₀_norm]; norm_num)
  have hdw (m : Fin sys.M) : P.weight m = (sys.d m : ℝ) / 3 := by
    rw [show P.weight m = deviceWeight sys.d m from rfl, sys.deviceWeight_eq, totalSamples_def,
      Fin.sum_univ_two]; norm_num [sys, mkSimpleSys]
  refine ⟨sys, TrajSpace sys.M qUnit, inferInstance, inferInstance, P, rfl, rfl,
    by rw [hdw]; norm_num [sys, mkSimpleSys], by rw [hdw]; norm_num [sys, mkSimpleSys],
    fun _ m ↦ ⟨rfl, llnSuccessProb_pos sys m 1 4, (hq_bounds m).2⟩, fun h ↦ by
      have := Real.exp_injective (hq0_eq.symm.trans (h.trans hq1_eq)); norm_num at this,
    zero_lt_one, fun m ↦ ?_, fun l ↦ ?_⟩
  · change ∫ ω : TrajSpace sys.M qUnit, ‖(P.w 0 ω + trajNoise sys.hS 1 0 m ω) - P.w 0 ω‖ ^ 2 ∂ℙ = 1
    simp_rw [add_sub_cancel_left]; simpa using integral_trajNoise_sq sys.hS zero_le_one 0 m
  · simpa using prop1_convergence_rate P sys.hS (t := 0) (l := l) (χ := 1) (ν := 2)
      (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ ↦ rfl)
end Papers.arxiv_2305_03969
end
