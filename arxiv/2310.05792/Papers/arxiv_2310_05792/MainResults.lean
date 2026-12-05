module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.RateBounds
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm
public import Papers.arxiv_2310_05792.TermBounds
public import Papers.arxiv_2310_05792.SmoothTermBounds

import Papers.arxiv_2310_05792.ModelAndExamples

/-!
# Main Convergence, Stationarity, Sample Complexity, and Trade-Off Theorems

This module proves the main smooth-regime results of Haitong Liu, Qiang Li, and Hoi-To Wai,
*Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data*
(`arXiv:2310.05792v1`), all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Epoch-length schedule (`dfoTheoremTau`)**: formalizes
  `τ_k = max 1 ⌈(2 / log (1 / max ρ lam)) * log (1 + k)⌉₊` and establishes its logarithmic
  lower bounds and growth upper bounds.
* **Theorem 3.1 (`dfo_convergence_of_lipschitzLoss`, `dfo_min_grad_norm_sq_le_of_lipschitzLoss`,
  `dfo_convergence_lam_zero`, `dfo_convergence_wasserstein_lam_zero`)**: proves the `O(d ^ (2 / 3)
  * (1 + T) ^ (-(1 / 3)))` average and minimal expected squared gradient norm rates for the
  two-timescale choices `α = 2 / 3`, `β = 1 / 6`, `η₀ = d ^ (-(2 / 3))`, `δ₀ = d ^ (1 / 3)`,
  both in the `0 ≤ λ < 1` Lipschitz-loss regime and in the `λ = 0` (`DFO(0)`) total-variation and
  `1`-Wasserstein regimes without `HasLipschitzLoss`.
* **Corollary 3.1 (`dfo_eps_stationarity_of_lipschitzLoss`, `dfo_eps_stationarity_lam_zero`,
  `dfo_uniform_stop_eps_stationary`, `dfo_sample_complexity_eps`,
  `dfo_sample_complexity_eps_lam_zero`)**: proves iteration complexity
  `T ≥ (12 * forgetObj c₅ c₆ c₇ lam) ^ 3 * d ^ 2 / ε ^ 3`, uniform random stopping guarantees,
  and total inner-sample complexity `O((d ^ 2 / ε ^ 3) * log (1 / ε))`.
* **Optimal forgetting factor trade-off (`dfo_optimal_lam_tradeoff`)**: characterizes the global
  minimizers of the Theorem 3.1 convergence prefactor over `λ ∈ [0, 1)` in all parameter regimes.
* **Intended-domain non-vacuity (`dfo_convergence_intendedDomain`,
  `dfo_convergence_wasserstein_lam_zero_intendedDomain`)**: instantiates the main convergence
  theorems on the non-convex smooth bounded-loss Markovian model from `ModelAndExamples.lean`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `main_results.tex`, Theorem 3.1 (`\label{thm1}`, lines 45–66) and `appendix.tex` line 393:
  `dfoTheoremTau`, `dfo_convergence_of_lipschitzLoss`, `dfo_min_grad_norm_sq_le_of_lipschitzLoss`,
  `dfo_convergence_lam_zero`.
* `main_results.tex`, Corollary 3.1 (lines 68–77): `dfo_eps_stationarity_of_lipschitzLoss`,
  `dfo_eps_stationarity_lam_zero`, `dfo_uniform_stop_eps_stationary`, `dfo_sample_complexity_eps`,
  `dfo_sample_complexity_eps_lam_zero`.
* `main_results.tex`, lines 82: `dfo_optimal_lam_tradeoff`.
* `appendix.tex`, lines 750–796 (Lemma F.7): `dfo_convergence_wasserstein_lam_zero`.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Performative Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Theorem 3.1 Epoch-Length Schedule and Logarithmic Bounds -/

section EpochSchedule

/-- Epoch-length schedule `τ_k = max 1 ⌈(2 / log (1 / max ρ lam)) * log (1 + k)⌉₊` from
Theorem 3.1 (evaluating to `1` when `max ρ lam = 0` or `k = 0`). -/
def dfoTheoremTau (ρ lam : ℝ) (k : ℕ) : ℕ :=
  max 1 ⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊

/-- Definitional unfolding of `dfoTheoremTau`. -/
theorem dfoTheoremTau_def (ρ lam : ℝ) :
    dfoTheoremTau ρ lam = fun (k : ℕ) ↦
      max 1 ⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊ := by rfl

/-- Evaluation formula for `dfoTheoremTau`. -/
@[simp, grind =]
theorem dfoTheoremTau_apply (ρ lam : ℝ) (k : ℕ) :
    dfoTheoremTau ρ lam k =
      max 1 ⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊ := by rfl

/-- Every epoch length `dfoTheoremTau ρ lam k` is at least `1`. -/
theorem one_le_dfoTheoremTau (ρ lam : ℝ) (k : ℕ) : 1 ≤ dfoTheoremTau ρ lam k :=
  le_max_left 1 _

/-- Lower bound `dfoTheoremTau ρ lam k ≥ (2 / log (1 / max ρ lam)) * log (1 + k)`. -/
theorem dfoTheoremTau_ge_two_mul_log (ρ lam : ℝ) (k : ℕ) :
    (2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ)) ≤
      (dfoTheoremTau ρ lam k : ℝ) := by
  have hceil : (2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ)) ≤
      (⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊ : ℝ) :=
    Nat.le_ceil _
  refine hceil.trans ?_
  rw [dfoTheoremTau_apply]
  exact_mod_cast le_max_right 1 _

/-- Base logarithmic mixing threshold `1 ≤ τ k` and `log (1 + k) / log (1 / max ρ lam) ≤ τ k` for
`dfoTheoremTau ρ lam`. -/
theorem dfoTheoremTau_ge_log_inv {ρ lam : ℝ} (hρ₁ : ρ < 1) (hlam₁ : lam < 1) (k : ℕ) :
    1 ≤ dfoTheoremTau ρ lam k ∧
      (0 < max ρ lam →
        Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (dfoTheoremTau ρ lam k : ℝ)) := by
  refine ⟨one_le_dfoTheoremTau ρ lam k, fun hpos ↦ ?_⟩
  have hmax_lt : max ρ lam < 1 := max_lt hρ₁ hlam₁
  have hlog_pos : 0 < Real.log (1 / max ρ lam) := Real.log_pos (one_lt_one_div hpos hmax_lt)
  have hk_ge : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_k : 0 ≤ Real.log (1 + (k : ℝ)) := Real.log_nonneg hk_ge
  have hle : Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤
      (2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog_pos]
    linarith
  exact hle.trans (dfoTheoremTau_ge_two_mul_log ρ lam k)

/-- Eventual `(log (1 + k) + log (d / d ^ (1 / 3)))` mixing threshold for `dfoTheoremTau ρ lam`:
holds for all `k ≥ d`. -/
theorem dfoTheoremTau_ge_log_div {d : ℕ} (hd : 0 < d) {ρ lam : ℝ}
    (hρ₁ : ρ < 1) (hlam₁ : lam < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < max ρ lam →
      (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / ((d : ℝ) ^ (1 / 3 : ℝ)))) /
        Real.log (1 / max ρ lam) ≤ (dfoTheoremTau ρ lam k : ℝ) := by
  refine ⟨d, fun k hk hpos ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hmax_lt : max ρ lam < 1 := max_lt hρ₁ hlam₁
  have hlog_pos : 0 < Real.log (1 / max ρ lam) := Real.log_pos (one_lt_one_div hpos hmax_lt)
  have hd13_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
  have hdiv_pos : 0 < (d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hdiv_le : (d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) ≤ 1 + (k : ℝ) := by
    have hle_d : (d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) ≤ (d : ℝ) :=
      div_le_self hd_pos.le hd13_ge1
    have hd_le_k : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hlog_le : Real.log ((d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤ Real.log (1 + (k : ℝ)) :=
    Real.log_le_log hdiv_pos hdiv_le
  have hdiv : (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))) /
        Real.log (1 / max ρ lam) ≤
      (2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog_pos]
    linarith
  exact hdiv.trans (dfoTheoremTau_ge_two_mul_log ρ lam k)

/-- Affine-logarithmic upper bound `dfoTheoremTau ρ lam k ≤ C_τ * log (1 + k) + 1` with
`C_τ = if 0 < max ρ lam then 2 / log (1 / max ρ lam) else 0`. -/
theorem dfoTheoremTau_le_add_one {ρ lam : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hlam₁ : lam < 1) :
    ∃ C_τ ≥ 0, ∀ k, (dfoTheoremTau ρ lam k : ℝ) ≤ C_τ * Real.log (1 + (k : ℝ)) + 1 := by
  rcases eq_or_lt_of_le (le_trans hρ₀ (le_max_left ρ lam)) with hzero | hpos
  · refine ⟨0, le_rfl, fun k ↦ ?_⟩
    rw [dfoTheoremTau_apply, ← hzero]
    simp
  · have hmax_lt : max ρ lam < 1 := max_lt hρ₁ hlam₁
    have hlog_pos : 0 < Real.log (1 / max ρ lam) := Real.log_pos (one_lt_one_div hpos hmax_lt)
    let C_τ : ℝ := 2 / Real.log (1 / max ρ lam)
    have hC_nn : 0 ≤ C_τ := by dsimp [C_τ]; positivity
    refine ⟨C_τ, hC_nn, fun k ↦ ?_⟩
    have hk_ge : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog_k : 0 ≤ Real.log (1 + (k : ℝ)) := Real.log_nonneg hk_ge
    have hprod_nn : 0 ≤ C_τ * Real.log (1 + (k : ℝ)) := mul_nonneg hC_nn hlog_k
    rw [dfoTheoremTau_apply, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hprod_nn).le

/-- Pure `max 1 (C_τ * log (1 + k))` upper bound on `dfoTheoremTau ρ lam k` for sample complexity
estimation via `sum_tau_sample_complexity_le`. -/
theorem dfoTheoremTau_le_max {ρ lam : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hlam₁ : lam < 1) :
    ∃ C_τ ≥ 0, ∀ k : ℕ,
      (dfoTheoremTau ρ lam k : ℝ) ≤ max 1 (C_τ * Real.log (1 + (k : ℝ))) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := dfoTheoremTau_le_add_one hρ₀ hρ₁ hlam₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_τ : ℝ := C₀ + 1 / Real.log 2
  have hC_τ_nn : 0 ≤ C_τ := by dsimp [C_τ]; positivity
  refine ⟨C_τ, hC_τ_nn, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dfoTheoremTau_apply]
    norm_num
  · have hk_ge2 : (2 : ℝ) ≤ 1 + (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have hlog_ge : Real.log 2 ≤ Real.log (1 + (k : ℝ)) := Real.log_le_log (by norm_num) hk_ge2
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log (1 + (k : ℝ)) := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_ge
    refine (hC₀ k).trans ((?_) : C₀ * Real.log (1 + (k : ℝ)) + 1 ≤
      max 1 (C_τ * Real.log (1 + (k : ℝ))))
    have hlin : C₀ * Real.log (1 + (k : ℝ)) + 1 ≤ C_τ * Real.log (1 + (k : ℝ)) := by
      dsimp [C_τ]
      linarith
    exact hlin.trans (le_max_right _ _)

end EpochSchedule

/-! ### 2. Main Convergence Theorems (Theorem 3.1 and `λ = 0` / Wasserstein Regimes) -/

section MainConvergence

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Theorem 3.1 forgetting-factor prefactor
`forgetObj (2 * G) (max (L ^ 2) (G ^ 2 * (1 - 1 / 6)) / (1 - 2 * (1 / 6)))
(L * G ^ 2 / (2 * (1 / 6) - 2 / 3 + 1)) lam`. -/
def dfoSmoothRateConst (L G lam : ℝ) : ℝ :=
  forgetObj (2 * G) (max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ)))
    (L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)) lam

/-- Definitional unfolding of `dfoSmoothRateConst`. -/
theorem dfoSmoothRateConst_def :
    dfoSmoothRateConst = fun L G lam ↦
      forgetObj (2 * G) (max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ)))
        (L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)) lam := by rfl

/-- Evaluation formula for `dfoSmoothRateConst`. -/
@[simp, grind =]
theorem dfoSmoothRateConst_apply (L G lam : ℝ) :
    dfoSmoothRateConst L G lam =
      forgetObj (2 * G) (max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ)))
        (L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)) lam := by rfl

/-- Positivity of `dfoSmoothRateConst L G lam` whenever `0 < L`. -/
theorem dfoSmoothRateConst_pos {L : ℝ} (hL : 0 < L) (G lam : ℝ) :
    0 < dfoSmoothRateConst L G lam := by
  have hc₆_pos : 0 < max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ)) := by
    have hm : 0 < max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) :=
      lt_of_lt_of_le (sq_pos_of_pos hL) (le_max_left _ _)
    positivity
  rw [dfoSmoothRateConst_apply, forgetObj_apply]
  exact lt_of_lt_of_le hc₆_pos ((le_max_left _ _).trans (le_max_right _ _))

/-- Minimal-iterate extraction (`appendix.tex`, line 393): there always exists an outer epoch
`k ∈ Finset.range (T_hor + 1)` whose expected squared gradient norm is at most
`avgGradNormSq P ℓ D δ η lam τ T_hor`. -/
theorem exists_epoch_gradNormSq_le_avgGradNormSq
    {P : Measure (Π n, OuterX d Z n)} {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ}
    (T_hor : ℕ) :
    ∃ k ∈ Finset.range (T_hor + 1),
      ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P ≤
        avgGradNormSq P ℓ D δ η lam τ T_hor := by
  by_contra hnone
  push Not at hnone
  have ht_pos : (0 : ℝ) < 1 + (T_hor : ℝ) := by positivity
  have hstrict : (T_hor + 1 : ℝ) * avgGradNormSq P ℓ D δ η lam τ T_hor <
      gradNormSqSum P ℓ D δ η lam τ T_hor := by
    rw [gradNormSqSum_def]
    calc
      (T_hor + 1 : ℝ) * avgGradNormSq P ℓ D δ η lam τ T_hor
          = ∑ _k ∈ Finset.range (T_hor + 1), avgGradNormSq P ℓ D δ η lam τ T_hor := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ < ∑ k ∈ Finset.range (T_hor + 1),
            ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos T_hor)⟩
            fun k hk ↦ hnone k hk
  have heq : (T_hor + 1 : ℝ) * avgGradNormSq P ℓ D δ η lam τ T_hor =
      gradNormSqSum P ℓ D δ η lam τ T_hor := by
    rw [avgGradNormSq_def, one_div_mul_eq_div]
    have hne : 1 + (T_hor : ℝ) ≠ 0 := ht_pos.ne'
    calc
      (T_hor + 1 : ℝ) * (gradNormSqSum P ℓ D δ η lam τ T_hor / (1 + (T_hor : ℝ)))
          = (1 + (T_hor : ℝ)) * (gradNormSqSum P ℓ D δ η lam τ T_hor / (1 + (T_hor : ℝ))) := by
            ring
      _ = gradNormSqSum P ℓ D δ η lam τ T_hor := mul_div_cancel₀ _ hne
  linarith

/-- **Theorem 3.1 (`\label{thm1}`, Lipschitz-loss regime)**: under `IsSmoothPerfRisk`,
`HasBoundedLoss`, `HasGeometricMixing`, `HasSmoothKernel`, and `HasLipschitzLoss`, with
`η_k = d ^ (-(2 / 3)) * (1 + k) ^ (-(2 / 3))`, `δ_k = d ^ (1 / 3) * (1 + k) ^ (-(1 / 6))`,
`τ_k = dfoTheoremTau ρ lam k`, and `0 ≤ lam < 1`, there exists `t₀ : ℕ` such that for all
`T_hor ≥ t₀`, `avgGradNormSq ... T_hor ≤ 12 * forgetObj c₅ c₆ c₇ lam * d ^ (2 / 3) *
(1 + T_hor) ^ (-(1 / 3))`. -/
theorem dfo_convergence_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ lam
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ))
    let c₇ := L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)
    ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
      avgGradNormSq P ℓ D δ η lam τ T_hor ≤
        12 * forgetObj c₅ c₆ c₇ lam * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hmaj := lem_major_bound_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss
    (α := 2 / 3) (β := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlam₀ hlam₁
    (fun k ↦ dfoTheoremTau_ge_log_inv hMix.rho_lt_one hlam₁ k)
    (dfoTheoremTau_ge_log_div hd_pos hMix.rho_lt_one hlam₁)
    (dfoTheoremTau_le_add_one hMix.rho_nonneg hMix.rho_lt_one hlam₁)
  have hmin : -min (2 * (1 / 6 : ℝ)) (min (1 - 2 / 3) (2 / 3 - 2 * (1 / 6 : ℝ))) =
      -(1 / 3 : ℝ) := by norm_num
  simpa only [hmin] using hmaj

/-- **Minimal-iterate guarantee (`appendix.tex`, line 393)**: under the hypotheses of Theorem 3.1,
for every `T_hor ≥ t₀` there exists an outer epoch `k ∈ range (T_hor + 1)` attaining
`∫ ω, ‖∇𝓛(θ_k(ω))‖ ^ 2 ∂P ≤ 12 * dfoSmoothRateConst L G lam * d ^ (2 / 3) *
(1 + T_hor) ^ (-(1 / 3))`. -/
theorem dfo_min_grad_norm_sq_le_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ lam
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ t₀ : ℕ, ∀ T_hor ≥ t₀, ∃ k ∈ Finset.range (T_hor + 1),
      ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P ≤
        12 * dfoSmoothRateConst L G lam * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  intro δ η τ P
  obtain ⟨t₀, ht₀⟩ :=
    dfo_convergence_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss hlam₀ hlam₁
  refine ⟨t₀, fun T_hor hT_hor ↦ ?_⟩
  obtain ⟨k, hk_mem, hk_le⟩ := exists_epoch_gradNormSq_le_avgGradNormSq
    (P := P) (ℓ := ℓ) (D := D) (δ := δ) (η := η) (lam := lam) (τ := τ) T_hor
  rw [dfoSmoothRateConst_apply]
  exact ⟨k, hk_mem, hk_le.trans (ht₀ T_hor hT_hor)⟩

private lemma dfoTheoremTau_zero_ge_log_inv {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    1 ≤ dfoTheoremTau ρ 0 k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (dfoTheoremTau ρ 0 k : ℝ)) := by
  simpa [max_eq_left hρ₀] using dfoTheoremTau_ge_log_inv hρ₁ zero_lt_one k

/-- **Theorem 3.1 at `λ = 0` (`DFO(0)`)**: convergence holds without `HasLipschitzLoss` or
`HasLipschitzDistMap`. -/
theorem dfo_convergence_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ 0
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
      avgGradNormSq P ℓ D δ η 0 τ T_hor ≤
        12 * dfoSmoothRateConst L G 0 * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  have hmaj := lem_major_bound_lam_zero μ₀ hT hLip hG hMix
    (α := 2 / 3) (β := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (dfoTheoremTau_zero_ge_log_inv hMix.rho_nonneg hMix.rho_lt_one)
  have hmin : -min (2 * (1 / 6 : ℝ)) (min (1 - 2 / 3) (2 / 3 - 2 * (1 / 6 : ℝ))) =
      -(1 / 3 : ℝ) := by norm_num
  simpa only [hmin, dfoSmoothRateConst_apply] using hmaj

/-- **Theorem 3.1 under `1`-Wasserstein sensitivity at `λ = 0` (`appendix.tex`, Lemma F.7)**:
derived from `lem_major_bound_wasserstein_lam_zero` without `HasLipschitzLoss` or
`HasLipschitzDistMap`. -/
theorem dfo_convergence_wasserstein_lam_zero [NeZero d] [PseudoMetricSpace Z]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₀ L₁ ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hW : HasWassersteinSensitivity ℓ D L₀ L₁) (hMix : HasGeometricMixing T D ρ M) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ 0
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
      avgGradNormSq P ℓ D δ η 0 τ T_hor ≤
        12 * dfoSmoothRateConst L G 0 * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  have hmaj := lem_major_bound_wasserstein_lam_zero μ₀ hT hLip hG hW hMix
    (α := 2 / 3) (β := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (dfoTheoremTau_zero_ge_log_inv hMix.rho_nonneg hMix.rho_lt_one)
  have hmin : -min (2 * (1 / 6 : ℝ)) (min (1 - 2 / 3) (2 / 3 - 2 * (1 / 6 : ℝ))) =
      -(1 / 3 : ℝ) := by norm_num
  simpa only [hmin, dfoSmoothRateConst_apply] using hmaj

end MainConvergence

/-! ### 3. Corollary 3.1: `ε`-Stationarity, Random Stopping, and Sample Complexity -/

section CorollaryAndComplexity

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma rate_bound_le_eps {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (hd : 0 < d) (T_hor : ℕ)
    (hT : A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ)) :
    A * (d : ℝ) ^ (2 / 3 : ℝ) * (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1T_pos : (0 : ℝ) < 1 + (T_hor : ℝ) := by positivity
  have hpow3 : (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 ≤ 1 + (T_hor : ℝ) := by
    have hd_pow : ((d : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (d : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hd_pos.le]
      push_cast
      rw [show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3
          = A ^ 3 * ((d : ℝ) ^ (2 / 3 : ℝ)) ^ 3 / ε ^ 3 := by ring
      _ = A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 := by rw [hd_pow]
      _ ≤ (T_hor : ℝ) := hT
      _ ≤ 1 + (T_hor : ℝ) := by linarith
  have hdiv_le : A * (d : ℝ) ^ (2 / 3 : ℝ) / ε ≤ (1 + (T_hor : ℝ)) ^ (1 / 3 : ℝ) := by
    have h0 : 0 ≤ (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 := by positivity
    calc
      A * (d : ℝ) ^ (2 / 3 : ℝ) / ε
          = ((A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = ((A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3) ^ (1 / 3 : ℝ) := by norm_cast
      _ ≤ (1 + (T_hor : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow h0 hpow3 (by norm_num)
  rw [Real.rpow_neg h1T_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos h1T_pos _)]
  simpa [mul_assoc, mul_comm] using (div_le_iff₀ hε).mp hdiv_le

/-- **Corollary 3.1 (`ε`-stationarity iteration complexity, Lipschitz-loss regime)**:
for any `ε > 0`, `avgGradNormSq ... T_hor ≤ ε` whenever `T_hor ≥ t₀` and
`T_hor ≥ (12 * forgetObj c₅ c₆ c₇ lam) ^ 3 * d ^ 2 / ε ^ 3`. -/
theorem dfo_eps_stationarity_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ lam
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ))
    let c₇ := L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)
    ∃ t₀ : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ T_hor : ℕ,
      t₀ ≤ T_hor →
      (12 * forgetObj c₅ c₆ c₇ lam) ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ) →
      avgGradNormSq P ℓ D δ η lam τ T_hor ≤ ε := by
  intro δ η τ P c₅ c₆ c₇
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hobj_pos : 0 < forgetObj c₅ c₆ c₇ lam := by
    simpa only [dfoSmoothRateConst_apply] using dfoSmoothRateConst_pos hLip.pos G lam
  obtain ⟨t₀, ht₀⟩ :=
    dfo_convergence_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss hlam₀ hlam₁
  refine ⟨t₀, fun {ε} hε T_hor hT₀ hT_eps ↦ ?_⟩
  exact (ht₀ T_hor hT₀).trans
    (rate_bound_le_eps (by positivity) hε hd_pos T_hor hT_eps)

/-- **Corollary 3.1 at `λ = 0` (`DFO(0)`)**: `ε`-stationarity iteration complexity without
`HasLipschitzLoss` or `HasLipschitzDistMap`. -/
theorem dfo_eps_stationarity_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ 0
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ T_hor : ℕ,
      t₀ ≤ T_hor →
      (12 * dfoSmoothRateConst L G 0) ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ) →
      avgGradNormSq P ℓ D δ η 0 τ T_hor ≤ ε := by
  intro δ η τ P
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hobj_pos : 0 < dfoSmoothRateConst L G 0 := dfoSmoothRateConst_pos hLip.pos G 0
  obtain ⟨t₀, ht₀⟩ := dfo_convergence_lam_zero μ₀ hT hLip hG hMix
  refine ⟨t₀, fun {ε} hε T_hor hT₀ hT_eps ↦ ?_⟩
  exact (ht₀ T_hor hT₀).trans
    (rate_bound_le_eps (by positivity) hε hd_pos T_hor hT_eps)

private lemma exists_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) {ε : ℝ}
    (h : ∫ ω, f ω ∂P ≤ ε) : ∃ ω, f ω ≤ ε := by
  by_contra hnone
  push Not at hnone
  have hdiff_int : Integrable (fun ω ↦ f ω - ε) P := hf.sub (integrable_const ε)
  have hdiff_nn : 0 ≤ᵐ[P] fun ω ↦ f ω - ε :=
    Filter.Eventually.of_forall fun ω ↦ le_of_lt (sub_pos.mpr (hnone ω))
  have hpos : 0 < ∫ ω, (f ω - ε) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    have hsup : Function.support (fun ω ↦ f ω - ε) = Set.univ := by
      ext ω
      simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_univ, iff_true]
      exact ne_of_gt (hnone ω)
    rw [hsup, measure_univ]
    exact one_pos
  rw [integral_sub hf (integrable_const ε), integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- **Uniform random stopping `ε`-stationarity (Corollary 3.1)**: drawing
`s ~ Unif {0, ..., T_hor}` independently of `ω ~ P` yields expected squared gradient norm `≤ ε`
(in iterated and product-measure form) and exhibits an epoch `s` and trajectory `ω` satisfying
`IsEpsStationary (perfRisk ℓ D) ε (dfoTheta ... s ω)`. -/
theorem dfo_uniform_stop_eps_stationary [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ lam
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ t₀ : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ T_hor : ℕ,
      t₀ ≤ T_hor →
      (12 * dfoSmoothRateConst L G lam) ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ) →
      let ν := Measure.uniformOfFinset (Finset.univ : Finset (Fin (T_hor + 1)))
      (∫ s : Fin (T_hor + 1),
        (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ s ω)‖ ^ 2 ∂P) ∂ν ≤ ε) ∧
      (∫ p : (Π n, OuterX d Z n) × Fin (T_hor + 1),
        ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ p.2 p.1)‖ ^ 2 ∂(P.prod ν) ≤ ε) ∧
      (∃ (ω : Π n, OuterX d Z n) (s : Fin (T_hor + 1)),
        IsEpsStationary (perfRisk ℓ D) ε (dfoTheta ℓ δ η lam τ s ω)) := by
  intro δ η τ P
  obtain ⟨t₀, ht₀⟩ :=
    dfo_eps_stationarity_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss hlam₀ hlam₁
  refine ⟨t₀, fun {ε} hε T_hor hT₀ hT_eps ↦ ?_⟩
  intro ν
  rw [dfoSmoothRateConst_apply] at hT_eps
  have havg := ht₀ hε T_hor hT₀ hT_eps
  have hiter : ∫ s : Fin (T_hor + 1),
      (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ s ω)‖ ^ 2 ∂P) ∂ν ≤ ε := by
    rwa [dfo_uniform_stop_expectation_eq_avgGradNormSq]
  have hint (k : Fin (T_hor + 1)) :
      Integrable (fun ω ↦ ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2) P := by
    have hm : Measurable fun ω : Π n, OuterX d Z n ↦
        ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 :=
      ((hLip.lipschitzWith_gradient.continuous.measurable.comp
        (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)).norm).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * Real.sqrt (L * G)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_perfRisk_le hLip hG _) 2
  have hprod : ∫ p : (Π n, OuterX d Z n) × Fin (T_hor + 1),
      ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ p.2 p.1)‖ ^ 2 ∂(P.prod ν) ≤ ε := by
    rw [dfo_uniform_stop_expectation_prod P ℓ D δ η lam τ T_hor hint, ← gradNormSqSum_def,
      ← avgGradNormSq_def]
    exact havg
  obtain ⟨k, hk_mem, hk_le⟩ := exists_epoch_gradNormSq_le_avgGradNormSq
    (P := P) (ℓ := ℓ) (D := D) (δ := δ) (η := η) (lam := lam) (τ := τ) T_hor
  let s : Fin (T_hor + 1) := ⟨k, Finset.mem_range.mp hk_mem⟩
  obtain ⟨ω, hω⟩ := exists_le_of_integral_le P (hint s) (hk_le.trans havg)
  exact ⟨hiter, hprod, ω, s, isEpsStationary_iff.mpr hω⟩

private lemma sample_complexity_schedule_bound
    {d : ℕ} (hd : 0 < d) {A C_τ : ℝ} (hA : 0 < A) (hC_τ : 0 ≤ C_τ)
    {τ : ℕ → ℕ} (hτ_ub : ∀ k : ℕ, (τ k : ℝ) ≤ max 1 (C_τ * Real.log (1 + (k : ℝ))))
    (t₀ : ℕ) :
    ∃ ε₀ > 0, ∃ C_S > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let T_hor := Nat.ceil (A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)
      t₀ ≤ T_hor ∧
      A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 T_hor, (τ k : ℝ) ≤
        C_S * ((d : ℝ) ^ 2 / ε ^ 3) * Real.log (1 / ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := max 1 (max (t₀ : ℝ) (4 * A ^ 3 * (d : ℝ) ^ 2))
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let ε₀ : ℝ := min (1 / 2) (min (1 / B) (A * (d : ℝ) ^ (2 / 3 : ℝ) / B))
  have hε₀_pos : 0 < ε₀ := by
    refine lt_min (by norm_num) (lt_min (div_pos zero_lt_one hB_pos) ?_)
    positivity
  let C_S : ℝ := 2 * A ^ 3 * (1 / Real.log 2 + 4 * C_τ)
  have hC_S_pos : 0 < C_S := by dsimp [C_S]; positivity
  refine ⟨ε₀, hε₀_pos, C_S, hC_S_pos, fun ε hε ↦ ?_⟩
  intro T_hor
  have hε_pos : 0 < ε := hε.1
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_B1 : ε < 1 / B := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hε_B2 : ε < A * (d : ℝ) ^ (2 / 3 : ℝ) / B :=
    lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have h1eps_gt2 : 2 < 1 / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
  have hlog_eps_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) h1eps_gt2.le
  have hlog_eps_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog2_pos hlog_eps_ge
  have hB_lt_1eps : B < 1 / ε := (lt_div_iff₀ hε_pos).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hB_pos).mp hε_B1)
  have hB_lt_ratio : B < A * (d : ℝ) ^ (2 / 3 : ℝ) / ε :=
    (lt_div_iff₀ hε_pos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hB_pos).mp hε_B2)
  have hd_pow : (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 = A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 := by
    have hp : ((d : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (d : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hd_pos.le]
      push_cast; rw [show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 = A ^ 3 * ((d : ℝ) ^ (2 / 3 : ℝ)) ^ 3 / ε ^ 3 := by
        ring
      _ = A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 := by rw [hp]
  have h1_le_ratio : 1 ≤ A * (d : ℝ) ^ (2 / 3 : ℝ) / ε := le_trans hB_ge1 hB_lt_ratio.le
  have h1_le_thresh : 1 ≤ A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 := by
    rw [← hd_pow]
    exact one_le_pow₀ h1_le_ratio
  have hT_ge : A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 ≤ (T_hor : ℝ) := Nat.le_ceil _
  have ht₀_le_T : t₀ ≤ T_hor := by
    have ht₀_le_B : (t₀ : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hpow3 : A * (d : ℝ) ^ (2 / 3 : ℝ) / ε ≤ (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 := by
      calc
        A * (d : ℝ) ^ (2 / 3 : ℝ) / ε
            = (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) * 1 ^ 2 := by ring
        _ ≤ (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) * (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le_ratio 2)
                (by positivity)
        _ = (A * (d : ℝ) ^ (2 / 3 : ℝ) / ε) ^ 3 := by ring
    have hB_le_T : B ≤ (T_hor : ℝ) :=
      hB_lt_ratio.le.trans ((hpow3.trans_eq hd_pow).trans hT_ge)
    exact_mod_cast ht₀_le_B.trans hB_le_T
  refine ⟨ht₀_le_T, hT_ge, ?_⟩
  have hT_le : (T_hor : ℝ) ≤ 2 * (A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)
    have : (T_hor : ℝ) ≤ A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3 + 1 := hlt.le
    linarith
  have h1T_le : 1 + (T_hor : ℝ) ≤ (1 / ε) ^ 4 := by
    have h4Ad : 4 * A ^ 3 * (d : ℝ) ^ 2 ≤ 1 / ε :=
      ((le_max_right (t₀ : ℝ) _).trans (le_max_right 1 _)).trans hB_lt_1eps.le
    have h1T_le' : 1 + (T_hor : ℝ) ≤ (4 * A ^ 3 * (d : ℝ) ^ 2) / ε ^ 3 :=
      (by linarith : 1 + (T_hor : ℝ) ≤ 4 * (A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)).trans_eq (by ring)
    calc
      1 + (T_hor : ℝ) ≤ (4 * A ^ 3 * (d : ℝ) ^ 2) / ε ^ 3 := h1T_le'
      _ ≤ (1 / ε) / ε ^ 3 := div_le_div_of_nonneg_right h4Ad (by positivity)
      _ = (1 / ε) ^ 4 := by ring
  have hlog_T : Real.log (1 + (T_hor : ℝ)) ≤ 4 * Real.log (1 / ε) := by
    have hpos1 : (0 : ℝ) < 1 + (T_hor : ℝ) := by positivity
    calc
      Real.log (1 + (T_hor : ℝ)) ≤ Real.log ((1 / ε) ^ 4) := Real.log_le_log hpos1 h1T_le
      _ = 4 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
  have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log (1 / ε) := by
    rw [one_div_mul_eq_div, one_le_div hlog2_pos]
    exact hlog_eps_ge
  have hsum := sum_tau_sample_complexity_le hC_τ hτ_ub T_hor
  have hfac_le : 1 + C_τ * Real.log (1 + (T_hor : ℝ)) ≤
      (1 / Real.log 2 + 4 * C_τ) * Real.log (1 / ε) := by
    have h2 : C_τ * Real.log (1 + (T_hor : ℝ)) ≤ C_τ * (4 * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog_T hC_τ
    linarith
  have hT_nn : 0 ≤ (T_hor : ℝ) := Nat.cast_nonneg T_hor
  have hfac_nn : 0 ≤ 1 + C_τ * Real.log (1 + (T_hor : ℝ)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (T_hor : ℝ))
    positivity
  calc
    ∑ k ∈ Finset.Icc 1 T_hor, (τ k : ℝ)
        ≤ (T_hor : ℝ) * (1 + C_τ * Real.log (1 + (T_hor : ℝ))) := hsum
    _ ≤ (2 * (A ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)) *
          ((1 / Real.log 2 + 4 * C_τ) * Real.log (1 / ε)) :=
        mul_le_mul hT_le hfac_le hfac_nn (by positivity)
    _ = C_S * ((d : ℝ) ^ 2 / ε ^ 3) * Real.log (1 / ε) := by dsimp [C_S]; ring

/-- **Sample complexity `O((d ^ 2 / ε ^ 3) * log (1 / ε))` (`\eqref{eq:sample-complex}`)**:
under the assumptions of Theorem 3.1, there exist `ε₀ > 0` and `C_S > 0` such that for every
`ε ∈ (0, ε₀)`, choosing `T_hor = ⌈(12 * dfoSmoothRateConst L G lam) ^ 3 * d ^ 2 / ε ^ 3⌉₊`
gives `avgGradNormSq ... T_hor ≤ ε` and total inner-loop evaluations `∑ k ∈ Icc 1 T_hor, τ k ≤
C_S * (d ^ 2 / ε ^ 3) * log (1 / ε)`. -/
theorem dfo_sample_complexity_eps [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ lam
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ ε₀ > 0, ∃ C_S > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ T_hor : ℕ,
      avgGradNormSq P ℓ D δ η lam τ T_hor ≤ ε ∧
      ∑ k ∈ Finset.Icc 1 T_hor, (τ k : ℝ) ≤
        C_S * ((d : ℝ) ^ 2 / ε ^ 3) * Real.log (1 / ε) := by
  intro δ η τ P
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hobj_pos : 0 < dfoSmoothRateConst L G lam := dfoSmoothRateConst_pos hLip.pos G lam
  obtain ⟨t₀, ht₀⟩ :=
    dfo_eps_stationarity_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss hlam₀ hlam₁
  obtain ⟨C_τ, hC_τ_nn, hτ_ub⟩ :=
    dfoTheoremTau_le_max hMix.rho_nonneg hMix.rho_lt_one hlam₁
  obtain ⟨ε₀, hε₀_pos, C_S, hC_S_pos, hbd⟩ :=
    sample_complexity_schedule_bound hd_pos (A := 12 * dfoSmoothRateConst L G lam)
      (by positivity) hC_τ_nn hτ_ub t₀
  refine ⟨ε₀, hε₀_pos, C_S, hC_S_pos, fun ε hε ↦ ?_⟩
  let T_hor := Nat.ceil ((12 * dfoSmoothRateConst L G lam) ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)
  obtain ⟨ht₀_T, hT_eps, hsum_le⟩ := hbd ε hε
  rw [dfoSmoothRateConst_apply] at hT_eps
  exact ⟨T_hor, ht₀ hε.1 T_hor ht₀_T hT_eps, hsum_le⟩

/-- **Sample complexity at `λ = 0` (`DFO(0)`)**: `O((d ^ 2 / ε ^ 3) * log (1 / ε))` sample
complexity without `HasLipschitzLoss` or `HasLipschitzDistMap`. -/
theorem dfo_sample_complexity_eps_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let τ := dfoTheoremTau ρ 0
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ ε₀ > 0, ∃ C_S > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ T_hor : ℕ,
      avgGradNormSq P ℓ D δ η 0 τ T_hor ≤ ε ∧
      ∑ k ∈ Finset.Icc 1 T_hor, (τ k : ℝ) ≤
        C_S * ((d : ℝ) ^ 2 / ε ^ 3) * Real.log (1 / ε) := by
  intro δ η τ P
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hobj_pos : 0 < dfoSmoothRateConst L G 0 := dfoSmoothRateConst_pos hLip.pos G 0
  obtain ⟨t₀, ht₀⟩ := dfo_eps_stationarity_lam_zero μ₀ hT hLip hG hMix
  obtain ⟨C_τ, hC_τ_nn, hτ_ub⟩ :=
    dfoTheoremTau_le_max hMix.rho_nonneg hMix.rho_lt_one zero_lt_one
  obtain ⟨ε₀, hε₀_pos, C_S, hC_S_pos, hbd⟩ :=
    sample_complexity_schedule_bound hd_pos (A := 12 * dfoSmoothRateConst L G 0)
      (by positivity) hC_τ_nn hτ_ub t₀
  refine ⟨ε₀, hε₀_pos, C_S, hC_S_pos, fun ε hε ↦ ?_⟩
  let T_hor := Nat.ceil ((12 * dfoSmoothRateConst L G 0) ^ 3 * (d : ℝ) ^ 2 / ε ^ 3)
  obtain ⟨ht₀_T, hT_eps, hsum_le⟩ := hbd ε hε
  rw [dfoSmoothRateConst_apply] at hT_eps
  exact ⟨T_hor, ht₀ hε.1 T_hor ht₀_T hT_eps, hsum_le⟩

end CorollaryAndComplexity

/-! ### 4. Optimal Forgetting Factor Trade-Off (`main_results.tex`, line 82) -/

section OptimalTradeoff

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- **Optimal forgetting factor trade-off (`main_results.tex`, line 82)**: characterizes the
global minimizer(s) `λ* ∈ [0, 1)` of the Theorem 3.1 convergence prefactor
`prefactor lam = 12 * forgetObj c₅ c₆ c₇ lam * d ^ (2 / 3)` across all three parameter regimes,
and verifies that Theorem 3.1 achieves that optimal prefactor at `λ*`:
1. If `c₇ < c₅` and `c₆ ≤ c₅`, then `λ* = 1 - √(c₇ / c₅)` minimizes `prefactor` on `[0, 1)`.
2. If `¬(c₇ < c₅ ∧ c₆ ≤ c₅)` and `c₇ ≤ c₆`, every `λ* ∈ [0, 1 - c₇ / c₆]` minimizes `prefactor`
   on `[0, 1)`.
3. Otherwise (`¬(c₇ < c₅ ∧ c₆ ≤ c₅)` and `c₆ < c₇`, forcing `c₅ ≤ c₇`), `λ* = 0` minimizes
   `prefactor` on `[0, 1)` (correcting the empty-interval boundary case of `main_results.tex:82`).
-/
theorem dfo_optimal_lam_tradeoff [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6)
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ))
    let c₇ := L * G ^ 2 / (2 * (1 / 6 : ℝ) - 2 / 3 + 1)
    let prefactor := fun lam : ℝ ↦ 12 * forgetObj c₅ c₆ c₇ lam * (d : ℝ) ^ (2 / 3 : ℝ)
    let convBound := fun lam : ℝ ↦
      let τ := dfoTheoremTau ρ lam
      let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
      ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
        avgGradNormSq P ℓ D δ η lam τ T_hor ≤ prefactor lam * (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ))
    (c₇ < c₅ ∧ c₆ ≤ c₅ →
      let lamStar := 1 - Real.sqrt (c₇ / c₅)
      lamStar ∈ Set.Ico (0 : ℝ) 1 ∧
        (∀ lam ∈ Set.Ico (0 : ℝ) 1, prefactor lamStar ≤ prefactor lam) ∧
        convBound lamStar) ∧
    (¬(c₇ < c₅ ∧ c₆ ≤ c₅) → c₇ ≤ c₆ →
      ∀ lamStar ∈ Set.Icc (0 : ℝ) (1 - c₇ / c₆),
        lamStar ∈ Set.Ico (0 : ℝ) 1 ∧
          (∀ lam ∈ Set.Ico (0 : ℝ) 1, prefactor lamStar ≤ prefactor lam) ∧
          convBound lamStar) ∧
    (¬(c₇ < c₅ ∧ c₆ ≤ c₅) → c₆ < c₇ →
      (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
        (∀ lam ∈ Set.Ico (0 : ℝ) 1, prefactor 0 ≤ prefactor lam) ∧
        convBound 0) := by
  intro δ η c₅ c₆ c₇ prefactor convBound
  have hc₅ : 0 < c₅ := by have := hG.pos; dsimp [c₅]; positivity
  have hc₆ : 0 < c₆ := by
    have hm : 0 < max (L ^ 2) (G ^ 2 * (1 - (1 / 6 : ℝ))) :=
      lt_of_lt_of_le (sq_pos_of_pos hLip.pos) (le_max_left _ _)
    dsimp [c₆]; positivity
  have hc₇ : 0 < c₇ := by have := hLip.pos; have := hG.pos; dsimp [c₇]; positivity
  have hscale : ∀ {a b : ℝ}, forgetObj c₅ c₆ c₇ a ≤ forgetObj c₅ c₆ c₇ b →
      prefactor a ≤ prefactor b := fun hab ↦ by
    dsimp [prefactor]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) (by positivity)
  have hconv : ∀ lam ∈ Set.Ico (0 : ℝ) 1, convBound lam := fun lam hlam ↦
    dfo_convergence_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss hlam.1 hlam.2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h75, _⟩
    obtain ⟨hmem, hmin⟩ := forgetObj_minimizer_of_gt hc₅ hc₇ h75
    exact ⟨hmem, fun lam hlam ↦ hscale (hmin lam hlam), hconv _ hmem⟩
  · intro hnot h76 lamStar hmem_cc
    have hnot' : ¬(c₅ > c₇ ∧ c₅ ≥ c₆) := by simpa [gt_iff_lt, ge_iff_le] using hnot
    obtain ⟨hmem, hmin⟩ := forgetObj_minimizer_of_le_max hc₆ hc₇ h76 hnot' lamStar hmem_cc
    exact ⟨hmem, fun lam hlam ↦ hscale (hmin lam hlam), hconv _ hmem⟩
  · intro hnot h67
    have h57 : c₅ ≤ c₇ := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨hlt, (h67.trans hlt).le⟩
    obtain ⟨hmem, hmin⟩ := forgetObj_minimizer_of_le hc₇ h57
    exact ⟨hmem, fun lam hlam ↦ hscale (hmin lam hlam), hconv 0 hmem⟩

end OptimalTradeoff

/-! ### 5. Intended-Domain Non-Vacuity Instantiation -/

section IntendedDomainVerification

/-- **Non-vacuity instantiation of Theorem 3.1**: for every dimension `d ≥ 1`, there exists an
explicit non-convex smooth bounded-loss Markovian performative prediction model jointly satisfying
all standing hypotheses and attaining the `O(d ^ (2 / 3) * (1 + T) ^ (-(1 / 3)))` rate of
`dfo_convergence_of_lipschitzLoss`. -/
theorem dfo_convergence_intendedDomain (d : ℕ) [NeZero d] :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (_ : IsProbabilityMeasure μ₀)
      (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ) (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ) (_ : ∀ θ, IsMarkovKernel (T θ))
      (L L₀ G ρ M L₂ lam : ℝ)
      (_ : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G) (_ : HasGeometricMixing T D ρ M)
      (hT : HasSmoothKernel T L₂) (_ : HasLipschitzLoss ℓ L₀),
      0 ≤ lam ∧ lam < 1 ∧
      ¬ ConvexOn ℝ univ (perfRisk ℓ D) ∧
      (∃ θ, gradient (perfRisk ℓ D) θ ≠ 0) ∧
      ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
        avgGradNormSq
          (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
            (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6))
            (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)) lam (dfoTheoremTau ρ lam))
          ℓ D (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6))
          (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)) lam (dfoTheoremTau ρ lam) T_hor ≤
          12 * dfoSmoothRateConst L G lam * (d : ℝ) ^ (2 / 3 : ℝ) *
            (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := Measure.dirac (0, 0)
  have hLip := isSmoothPerfRisk_intended d
  have hG := hasBoundedLoss_intended d
  have hMix := hasGeometricMixing_intended d
  have hT := hasSmoothKernel_intended d
  have hLipLoss := hasLipschitzLoss_intended d
  refine ⟨μ₀, inferInstance, intendedLoss d, intendedDistMap d, inferInstance,
    intendedKernel d, inferInstance, 5 / 4, 1, 2, 1 / 2, 1, 1 / 8, 1 / 2,
    hLip, hG, hMix, hT, hLipLoss, by norm_num, by norm_num,
    not_convexOn_perfRisk_intended d, ⟨0, gradient_perfRisk_intended_zero_ne_zero d⟩, ?_⟩
  simpa only [dfoSmoothRateConst_apply] using
    dfo_convergence_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss (by norm_num) (by norm_num)

/-- **Non-vacuity instantiation of the `1`-Wasserstein `λ = 0` Theorem 3.1**: for every dimension
`d ≥ 1`, `(intendedLoss d, intendedDistMap d, intendedKernel d)` jointly satisfies all hypotheses
of `dfo_convergence_wasserstein_lam_zero` while being non-convex with non-zero gradient. -/
theorem dfo_convergence_wasserstein_lam_zero_intendedDomain (d : ℕ) [NeZero d] :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (_ : IsProbabilityMeasure μ₀)
      (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ) (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ) (_ : ∀ θ, IsMarkovKernel (T θ))
      (L G L₀ L₁ ρ M L₂ : ℝ)
      (_ : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
      (_ : HasWassersteinSensitivity ℓ D L₀ L₁) (_ : HasGeometricMixing T D ρ M)
      (hT : HasSmoothKernel T L₂),
      ¬ ConvexOn ℝ univ (perfRisk ℓ D) ∧
      (∃ θ, gradient (perfRisk ℓ D) θ ≠ 0) ∧
      ∃ t₀ : ℕ, ∀ T_hor ≥ t₀,
        avgGradNormSq
          (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
            (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6))
            (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)) 0 (dfoTheoremTau ρ 0))
          ℓ D (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) (1 / 6))
          (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) (2 / 3)) 0 (dfoTheoremTau ρ 0) T_hor ≤
          12 * dfoSmoothRateConst L G 0 * (d : ℝ) ^ (2 / 3 : ℝ) *
            (1 + (T_hor : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := Measure.dirac (0, 0)
  have hLip := isSmoothPerfRisk_intended d
  have hG := hasBoundedLoss_intended d
  have hW := hasWassersteinSensitivity_intended d
  have hMix := hasGeometricMixing_intended d
  have hT := hasSmoothKernel_intended d
  refine ⟨μ₀, inferInstance, intendedLoss d, intendedDistMap d, inferInstance,
    intendedKernel d, inferInstance, 5 / 4, 2, 1, 1 / 4, 1 / 2, 1, 1 / 8,
    hLip, hG, hW, hMix, hT,
    not_convexOn_perfRisk_intended d, ⟨0, gradient_perfRisk_intended_zero_ne_zero d⟩, ?_⟩
  exact dfo_convergence_wasserstein_lam_zero μ₀ hT hLip hG hW hMix

end IntendedDomainVerification

end Papers.arxiv_2310_05792
