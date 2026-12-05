module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Propagate &
   Distill: Towards Effective Graph Learners Using Propagation-Embracing MLPs", arXiv:2311.17781
   (v1), https://arxiv.org/abs/2311.17781v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17781.HomophilyPropagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Correction Threshold Identities and Error Tolerance (`arXiv:2311.17781v1`)

This module establishes the algebraic identities and comparison inequalities relating the exact
self-correction constant $C_{\mathrm{exact}}$ to the paper's approximate threshold constant $C$,
the imperfect-teacher margin $C - b(\epsilon)$, and the maximum tolerable teacher error rate
$(|\mathcal{Y}| h - 1) / ((|\mathcal{Y}| + 1) h - 1)$ from Appendix H of Yong-Min Shin and
Won-Yong Shin, *Propagate & Distill: Towards Effective Graph Learners Using Propagation-Embracing
MLPs* (`arXiv:2311.17781v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_17781.correctionConstExact`,
  `Papers.arxiv_2311_17781.correction_margin_with_error_eq`,
  `Papers.arxiv_2311_17781.correctionConstExact_sub_correctionConst`,
  `Papers.arxiv_2311_17781.exact_correction_sub_approx_correction_with_error`:
  exact self-correction constant $C_{\mathrm{exact}}$ and exact algebraic residuals.
* `Papers.arxiv_2311_17781.betaQ_sub_betaPrimeQ_eq`,
  `Papers.arxiv_2311_17781.betaQEps_sub_betaPrimeQEps_eq`,
  `Papers.arxiv_2311_17781.betaQ_gt_betaPrimeQ_iff_intermediate`,
  `Papers.arxiv_2311_17781.betaQ_gt_betaPrimeQ_iff`,
  `Papers.arxiv_2311_17781.betaQEps_gt_betaPrimeQEps_iff`:
  closed-form propagated score differences, Equation (22) intermediate form, and
  necessary/sufficient threshold equivalences.
* `Papers.arxiv_2311_17781.correctionConst_le_exact`,
  `Papers.arxiv_2311_17781.correctionConst_lt_exact`,
  `Papers.arxiv_2311_17781.correctionConst_sub_errorPenalty_le_exact`,
  `Papers.arxiv_2311_17781.correctionConst_sub_errorPenalty_lt_exact`:
  conservative approximation inequalities justifying the paper's $(K - 2) / (K - 1) \approx 1$
  reduction and characterizing when strict margin buffers hold.
* `Papers.arxiv_2311_17781.strictAnti_correctionConst_sub_errorPenalty`,
  `Papers.arxiv_2311_17781.strictMono_lowerThreshold_with_error`,
  `Papers.arxiv_2311_17781.strictMono_exactLowerThreshold_with_error`,
  `Papers.arxiv_2311_17781.eps_lt_errorToleranceBound_of_correctionConst_gt_errorPenalty`,
  `Papers.arxiv_2311_17781.correctionConst_gt_errorPenalty_iff_of_p_eq_one`,
  `Papers.arxiv_2311_17781.errorToleranceBound_le_exact_error_limit`,
  `Papers.arxiv_2311_17781.strictMonoOn_errorToleranceBound`:
  monotonicity of self-correction thresholds in the teacher error rate $\epsilon$, upper bound
  $\epsilon < (K h - 1) / ((K + 1) h - 1)$ on tolerable teacher error, and its strict monotonicity
  in homophily $h \in (1 / K, 1]$.

## Source correspondence

* Appendix H, lines 939–985 of `main.tex`:
  * Imperfect-teacher threshold derivation, Equation (18) (lines 939–945):
    `betaQEps_sub_betaPrimeQEps_eq`, `betaQEps_gt_betaPrimeQEps_iff`,
    `correction_margin_with_error_eq`, `correctionConst_sub_errorPenalty_le_exact`,
    `correctionConst_sub_errorPenalty_lt_exact`.
  * Error-rate shrinking of the correction interval, error tolerance bound, and homophily
    monotonicity, Equation (19) (lines 947–952):
    `strictAnti_correctionConst_sub_errorPenalty`, `strictMono_lowerThreshold_with_error`,
    `strictMono_exactLowerThreshold_with_error`,
    `eps_lt_errorToleranceBound_of_correctionConst_gt_errorPenalty`,
    `correctionConst_gt_errorPenalty_iff_of_p_eq_one`,
    `errorToleranceBound_le_exact_error_limit`, `strictMonoOn_errorToleranceBound`.
  * Single-node threshold derivation, Equations (22)–(23) (`\label{eq:intermediate}`, lines
    973–985): `betaQ_gt_betaPrimeQ_iff_intermediate`,
    `betaQ_sub_betaPrimeQ_eq`, `betaQ_gt_betaPrimeQ_iff`, `correctionConst_le_exact`,
    `correctionConst_lt_exact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_17781

noncomputable section

/-! ### 1. Exact vs. Approximate Self-Correction Constants and Score Differences -/

/-- Exact self-correction constant $C_{\mathrm{exact}} = (K h - 1)(K p - 1) / (K (K - 1))$ prior to
replacing $(K - 2) / (K - 1)$ by `1`. -/
def correctionConstExact (K h p : ℝ) : ℝ := (K * h - 1) * (K * p - 1) / (K * (K - 1))

/-- Definitional unfolding of `correctionConstExact`. -/
theorem correctionConstExact_def (K h p : ℝ) :
    correctionConstExact K h p = (K * h - 1) * (K * p - 1) / (K * (K - 1)) := by rfl

/-- Algebraic identity rewriting the $\epsilon$-perturbed self-correction term as `C - b(ε)`. -/
theorem correction_margin_with_error_eq (K h p ε : ℝ) :
    ((1 - ε) + (1 - 2 * ε) / K) * h * p - (1 - ε) * ((h + p) / K) =
      correctionConst K h p - errorPenalty K h p ε := by
  rw [errorPenalty_def, correctionConst_def]; ring

/-- Gap `(1 - h)(1 - p) / (K (K - 1))` between `correctionConstExact` and `correctionConst`. -/
theorem correctionConstExact_sub_correctionConst (K h p : ℝ) (hK₀ : K ≠ 0) (hK₁ : K - 1 ≠ 0) :
    correctionConstExact K h p - correctionConst K h p = (1 - h) * (1 - p) / (K * (K - 1)) := by
  rw [correctionConstExact_def, correctionConst_def]; field_simp [hK₀, hK₁]; ring

/-- Decomposition of `correctionConst K h p - errorPenalty K h p ε` via `1 - K ε / (K - 1)`. -/
theorem correctionConst_sub_errorPenalty_eq (K h p ε : ℝ) (hK₀ : K ≠ 0) (hK₁ : K - 1 ≠ 0) :
    correctionConst K h p - errorPenalty K h p ε =
      (1 - K * ε / (K - 1)) * correctionConst K h p -
        ε * ((h * (1 - p) + p * (1 - h)) / (K * (K - 1))) := by
  rw [errorPenalty_def, correctionConst_def]; field_simp [hK₀, hK₁]; ring

/-- Exact residual between `(1 - K ε / (K - 1)) * correctionConstExact K h p` and `C - b(ε)`. -/
theorem exact_correction_sub_approx_correction_with_error (K h p ε : ℝ)
    (hK₀ : K ≠ 0) (hK₁ : K - 1 ≠ 0) :
    (1 - K * ε / (K - 1)) * correctionConstExact K h p -
        (correctionConst K h p - errorPenalty K h p ε) =
      (1 - K * ε / (K - 1)) * ((1 - h) * (1 - p) / (K * (K - 1))) +
        ε * ((h * (1 - p) + p * (1 - h)) / (K * (K - 1))) := by
  rw [correctionConstExact_def, errorPenalty_def, correctionConst_def]; field_simp [hK₀, hK₁]; ring

/-- Closed-form expression for `betaQ - betaPrimeQ` in terms of `correctionConstExact`. -/
theorem betaQ_sub_betaPrimeQ_eq (γ K h p q : ℝ) (hK₀ : K ≠ 0) (hK₁ : K - 1 ≠ 0) :
    betaQ γ K h p q - betaPrimeQ γ K h p q =
      (K / (K - 1)) * ((1 - γ) * (q - 1 / K) + γ * correctionConstExact K h p) := by
  rw [betaQ_def, betaPrimeQ_def, correctionConstExact_def]; field_simp [hK₀, hK₁]; ring

/-- Closed-form expression for `betaQEps - betaPrimeQEps` in terms of `correctionConstExact`. -/
theorem betaQEps_sub_betaPrimeQEps_eq (γ K h p q ε : ℝ) (hK₀ : K ≠ 0) (hK₁ : K - 1 ≠ 0) :
    betaQEps γ K h p q ε - betaPrimeQEps γ K h p q ε =
      (K / (K - 1)) * ((1 - γ) * (q - 1 / K) +
        γ * ((1 - K * ε / (K - 1)) * correctionConstExact K h p)) := by
  rw [betaQEps_def, betaPrimeQEps_def, correctionConstExact_def]; field_simp [hK₀, hK₁]; ring

private theorem linear_threshold_lt_iff {γ K q A : ℝ} (hK : 1 < K) (hγ₁ : γ < 1) :
    0 < (K / (K - 1)) * ((1 - γ) * (q - 1 / K) + γ * A) ↔ 1 / K - (γ / (1 - γ)) * A < q := by
  have hγ_sub : 0 < 1 - γ := by linarith
  rw [mul_pos_iff_of_pos_left (div_pos (by linarith) (by linarith))]; constructor <;> intro h0
  · have hdiv : -(γ * A) / (1 - γ) < q - 1 / K := by rw [div_lt_iff₀ hγ_sub]; linarith
    linarith [show -(γ * A) / (1 - γ) = -(γ / (1 - γ)) * A by ring]
  · have hdiv : -(γ * A) / (1 - γ) < q - 1 / K := by
      linarith [show -(γ * A) / (1 - γ) = -(γ / (1 - γ)) * A by ring]
    rw [div_lt_iff₀ hγ_sub] at hdiv; linarith

/-- Intermediate rearrangement of `betaPrimeQ < betaQ` separating the self-propagation term
`(1 - γ) * (q - (1 - q) / (K - 1))` from the neighbor-aggregation terms. -/
theorem betaQ_gt_betaPrimeQ_iff_intermediate (γ K h p q : ℝ) :
    betaPrimeQ γ K h p q < betaQ γ K h p q ↔
      -γ * h * p - γ * ((1 - h) / (K - 1)) * (1 - p) +
          γ * (h / (K - 1)) * (1 - p) + γ * ((1 - h) / (K - 1)) * p +
          γ * (1 - h) * ((K - 2) / (K - 1) ^ 2) * (1 - p) <
        (1 - γ) * (q - (1 - q) / (K - 1)) := by
  rw [betaQ_def, betaPrimeQ_def]
  constructor <;> intro hlt <;> linarith

/-- Necessary and sufficient threshold inequality for `betaPrimeQ < betaQ`. -/
theorem betaQ_gt_betaPrimeQ_iff {γ K h p q : ℝ} (hK : 1 < K) (hγ₁ : γ < 1) :
    betaPrimeQ γ K h p q < betaQ γ K h p q ↔
      1 / K - (γ / (1 - γ)) * correctionConstExact K h p < q := by
  rw [← sub_pos, betaQ_sub_betaPrimeQ_eq γ K h p q (by linarith) (by linarith),
    linear_threshold_lt_iff hK hγ₁]

/-- Necessary and sufficient threshold inequality for `betaPrimeQEps < betaQEps`. -/
theorem betaQEps_gt_betaPrimeQEps_iff {γ K h p q ε : ℝ} (hK : 1 < K) (hγ₁ : γ < 1) :
    betaPrimeQEps γ K h p q ε < betaQEps γ K h p q ε ↔
      1 / K - (γ / (1 - γ)) * ((1 - K * ε / (K - 1)) * correctionConstExact K h p) < q := by
  rw [← sub_pos, betaQEps_sub_betaPrimeQEps_eq γ K h p q ε (by linarith) (by linarith),
    linear_threshold_lt_iff hK hγ₁]

/-- For `1 < K`, `h ≤ 1`, and `p ≤ 1`, `correctionConst K h p ≤ correctionConstExact K h p`. -/
theorem correctionConst_le_exact {K h p : ℝ} (hK : 1 < K) (hh₁ : h ≤ 1) (hp₁ : p ≤ 1) :
    correctionConst K h p ≤ correctionConstExact K h p := by
  linarith [correctionConstExact_sub_correctionConst K h p (by linarith) (by linarith),
    div_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - h) (by linarith : 0 ≤ 1 - p))
      (mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ K - 1))]

/-- For `1 < K`, `h < 1`, and `p < 1`, `correctionConst K h p < correctionConstExact K h p`. -/
theorem correctionConst_lt_exact {K h p : ℝ} (hK : 1 < K) (hh₁ : h < 1) (hp₁ : p < 1) :
    correctionConst K h p < correctionConstExact K h p := by
  linarith [correctionConstExact_sub_correctionConst K h p (by linarith) (by linarith),
    div_pos (mul_pos (by linarith : 0 < 1 - h) (by linarith : 0 < 1 - p))
      (mul_pos (by linarith : 0 < K) (by linarith : 0 < K - 1))]

private theorem pos_h_and_atten_nonneg {K h p ε : ℝ}
    (hK : 1 < K) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp₀ : 1 / K < p) (hp₁ : p ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hpos : 0 ≤ correctionConst K h p - errorPenalty K h p ε) :
    0 < h ∧ 0 < p ∧ 0 < K * (K - 1) ∧ 0 ≤ 1 - K * ε / (K - 1) ∧
      (1 - K * ε / (K - 1)) * correctionConstExact K h p -
          (correctionConst K h p - errorPenalty K h p ε) =
        (1 - K * ε / (K - 1)) * ((1 - h) * (1 - p) / (K * (K - 1))) +
          ε * ((h * (1 - p) + p * (1 - h)) / (K * (K - 1))) := by
  have hK_pos : 0 < K := by linarith
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hK_pos) hp₀
  have h_one_sub_eps : 0 < 1 - ε := by linarith
  have hC_decomp : correctionConst K h p - errorPenalty K h p ε =
      (1 - ε) * correctionConst K h p - ε * (h * p / K) := by rw [errorPenalty_def]; ring
  have hC_nonneg : 0 ≤ correctionConst K h p :=
    nonneg_of_mul_nonneg_right (by linarith [
      show 0 ≤ ε * (h * p / K) from mul_nonneg hε₀ (div_nonneg (mul_nonneg hh₀ hp_pos.le)
        hK_pos.le)]) h_one_sub_eps
  have hh_pos : 0 < h := by
    by_contra hh_le
    have hh_zero : h = 0 := le_antisymm (not_lt.mp hh_le) hh₀
    have hC_neg : correctionConst K 0 p < 0 := by
      rw [correctionConst_def]
      linarith [div_pos hp_pos hK_pos, show (1 + 1 / K) * 0 * p - (0 + p) / K = -(p / K) by ring]
    linarith [hh_zero ▸ hC_nonneg]
  refine ⟨hh_pos, hp_pos, mul_pos hK_pos (by linarith), ?_,
    exact_correction_sub_approx_correction_with_error K h p ε (by linarith) (by linarith)⟩
  rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
  · simp
  · have hC_pos : 0 < correctionConst K h p :=
      pos_of_mul_pos_right (by linarith [mul_pos hε_pos (div_pos (mul_pos hh_pos hp_pos) hK_pos)])
        (le_of_lt h_one_sub_eps)
    exact nonneg_of_mul_nonneg_left (by
      linarith [correctionConst_sub_errorPenalty_eq K h p ε (by linarith) (by linarith),
        show 0 ≤ ε * ((h * (1 - p) + p * (1 - h)) / (K * (K - 1))) from
          mul_nonneg hε₀ (div_nonneg (add_nonneg (mul_nonneg hh₀ (by linarith))
            (mul_nonneg hp_pos.le (by linarith))) (mul_nonneg hK_pos.le (by linarith)))]) hC_pos

/-- Whenever `0 ≤ correctionConst K h p - errorPenalty K h p ε` with `1 < K`, `0 ≤ h ≤ 1`,
`1 / K < p ≤ 1`, and `0 ≤ ε < 1`, `C - b(ε) ≤ (1 - K ε / (K - 1)) * correctionConstExact K h p`. -/
theorem correctionConst_sub_errorPenalty_le_exact {K h p ε : ℝ}
    (hK : 1 < K) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp₀ : 1 / K < p) (hp₁ : p ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hpos : 0 ≤ correctionConst K h p - errorPenalty K h p ε) :
    correctionConst K h p - errorPenalty K h p ε ≤
      (1 - K * ε / (K - 1)) * correctionConstExact K h p := by
  obtain ⟨_, hp_pos, hKKm1_pos, h_atten_nonneg, hid⟩ :=
    pos_h_and_atten_nonneg hK hh₀ hh₁ hp₀ hp₁ hε₀ hε₁ hpos
  linarith [mul_nonneg h_atten_nonneg
      (div_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - h) (by linarith : 0 ≤ 1 - p)) hKKm1_pos.le),
    mul_nonneg hε₀ (div_nonneg (add_nonneg (mul_nonneg hh₀ (by linarith : 0 ≤ 1 - p))
      (mul_nonneg hp_pos.le (by linarith : 0 ≤ 1 - h))) hKKm1_pos.le)]

/-- Strict inequality strengthening of `correctionConst_sub_errorPenalty_le_exact` when `0 < ε` and
`h < 1 ∨ p < 1`. -/
theorem correctionConst_sub_errorPenalty_lt_exact {K h p ε : ℝ}
    (hK : 1 < K) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hp₀ : 1 / K < p) (hp₁ : p ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlt : h < 1 ∨ p < 1)
    (hpos : 0 ≤ correctionConst K h p - errorPenalty K h p ε) :
    correctionConst K h p - errorPenalty K h p ε <
      (1 - K * ε / (K - 1)) * correctionConstExact K h p := by
  obtain ⟨hh_pos, hp_pos, hKKm1_pos, h_atten_nonneg, hid⟩ :=
    pos_h_and_atten_nonneg hK hh₀ hh₁ hp₀ hp₁ (le_of_lt hε₀) hε₁ hpos
  have hnum_pos : 0 < h * (1 - p) + p * (1 - h) := by
    rcases hlt with hh_lt | hp_lt
    · linarith [mul_pos hp_pos (by linarith : 0 < 1 - h),
        mul_nonneg hh₀ (by linarith : 0 ≤ 1 - p)]
    · linarith [mul_pos hh_pos (by linarith : 0 < 1 - p),
        mul_nonneg hp_pos.le (by linarith : 0 ≤ 1 - h)]
  linarith [mul_nonneg h_atten_nonneg
      (div_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - h) (by linarith : 0 ≤ 1 - p)) hKKm1_pos.le),
    mul_pos hε₀ (div_pos hnum_pos hKKm1_pos)]

/-! ### 2. Error-Rate Monotonicity, Error Tolerance Bound, and Homophily Monotonicity -/

/-- Whenever `0 < correctionConst K h p + h * p / K`, increasing the error rate `ε` strictly
decreases the approximate self-correction margin `correctionConst K h p - errorPenalty K h p ε`. -/
theorem strictAnti_correctionConst_sub_errorPenalty {K h p : ℝ}
    (hcoef : 0 < correctionConst K h p + h * p / K) :
    StrictAnti fun ε ↦ correctionConst K h p - errorPenalty K h p ε := by
  intro ε₁ ε₂ hlt
  dsimp only
  rw [errorPenalty_def, errorPenalty_def]
  nlinarith

/-- Whenever `γ ∈ (0, 1)` and `0 < correctionConst K h p + h * p / K`, increasing the teacher error
rate `ε` strictly increases the lower bound `1 / K - (γ / (1 - γ)) * (C - b(ε))` on `q`, strictly
shrinking the admissible self-correction interval below `1 / K`. -/
theorem strictMono_lowerThreshold_with_error {K h p γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hcoef : 0 < correctionConst K h p + h * p / K) :
    StrictMono fun ε ↦
      1 / K - (γ / (1 - γ)) * (correctionConst K h p - errorPenalty K h p ε) := by
  intro ε₁ ε₂ hlt
  dsimp only
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  have hanti := strictAnti_correctionConst_sub_errorPenalty hcoef hlt
  dsimp only at hanti
  nlinarith

/-- For `1 < K`, `1 / K < h`, `1 / K < p`, and `γ ∈ (0, 1)`, increasing the teacher error rate `ε`
strictly increases the exact self-correction lower threshold on `q`. -/
theorem strictMono_exactLowerThreshold_with_error {K h p γ : ℝ}
    (hK : 1 < K) (hh : 1 / K < h) (hp : 1 / K < p) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictMono fun ε ↦
      1 / K - (γ / (1 - γ)) * ((1 - K * ε / (K - 1)) * correctionConstExact K h p) := by
  intro ε₁ ε₂ hlt
  dsimp only
  have hK_pos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  have hKh : 1 < K * h := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hh
  have hKp : 1 < K * p := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hp
  have hCex : 0 < correctionConstExact K h p := by
    rw [correctionConstExact_def]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hK_pos hKm1)
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  have hdiv : K * ε₁ / (K - 1) < K * ε₂ / (K - 1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hK_pos) hKm1
  have hmul : (1 - K * ε₂ / (K - 1)) * correctionConstExact K h p <
      (1 - K * ε₁ / (K - 1)) * correctionConstExact K h p :=
    mul_lt_mul_of_pos_right (by linarith) hCex
  nlinarith

/-- Whenever `0 < correctionConst K h p - errorPenalty K h p ε` with `1 < K`, `1 / K < h`,
`1 / K < p ≤ 1`, and `ε ≤ 1`, `ε < errorToleranceBound K h`. -/
theorem eps_lt_errorToleranceBound_of_correctionConst_gt_errorPenalty {K h p ε : ℝ}
    (hK : 1 < K) (hh₀ : 1 / K < h) (hp₀ : 1 / K < p) (hp₁ : p ≤ 1) (hε₁ : ε ≤ 1)
    (hpos : 0 < correctionConst K h p - errorPenalty K h p ε) :
    ε < errorToleranceBound K h := by
  have hK_pos : 0 < K := by linarith
  have hh_pos : 0 < h := lt_trans (one_div_pos.mpr hK_pos) hh₀
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hK_pos) hp₀
  have hKh : 1 < K * h := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hh₀
  have hdenom_pos : 0 < (K + 1) * h - 1 := by linarith
  have hid : p * (((K * h - 1) - ((K + 1) * h - 1) * ε) / K) =
      (correctionConst K h p - errorPenalty K h p ε) + (1 - ε) * (1 - p) * (h / K) := by
    rw [errorPenalty_def, correctionConst_def]; field_simp [ne_of_gt hK_pos]; ring
  have hrem_nonneg : 0 ≤ (1 - ε) * (1 - p) * (h / K) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (div_nonneg hh_pos.le hK_pos.le)
  have hquot_pos : 0 < ((K * h - 1) - ((K + 1) * h - 1) * ε) / K :=
    pos_of_mul_pos_right (by linarith) (le_of_lt hp_pos)
  have hnum_pos : 0 < (K * h - 1) - ((K + 1) * h - 1) * ε :=
    (div_pos_iff_of_pos_right hK_pos).mp hquot_pos
  rw [errorToleranceBound_def, lt_div_iff₀ hdenom_pos]; linarith

/-- At ideal teacher confidence `p = 1` (with `1 < K` and `1 / K < h`), positivity of
`correctionConst K h 1 - errorPenalty K h 1 ε` is equivalent to `ε < errorToleranceBound K h`. -/
theorem correctionConst_gt_errorPenalty_iff_of_p_eq_one {K h ε : ℝ}
    (hK : 1 < K) (hh₀ : 1 / K < h) :
    0 < correctionConst K h 1 - errorPenalty K h 1 ε ↔ ε < errorToleranceBound K h := by
  have hK_pos : 0 < K := by linarith
  have hh_pos : 0 < h := lt_trans (one_div_pos.mpr hK_pos) hh₀
  have hKh : 1 < K * h := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hh₀
  have hdenom_pos : 0 < (K + 1) * h - 1 := by linarith
  have hid : correctionConst K h 1 - errorPenalty K h 1 ε =
      ((K * h - 1) - ((K + 1) * h - 1) * ε) / K := by
    rw [errorPenalty_def, correctionConst_def]; field_simp [ne_of_gt hK_pos]; ring
  rw [hid, div_pos_iff_of_pos_right hK_pos, errorToleranceBound_def, lt_div_iff₀ hdenom_pos]
  constructor <;> intro hlt <;> linarith

/-- For `1 < K` and `h ∈ (1 / K, 1]`, the approximate bound `errorToleranceBound K h` is bounded
above by the exact error tolerance limit `(K - 1) / K` (attained at `h = 1`). -/
theorem errorToleranceBound_le_exact_error_limit {K h : ℝ}
    (hK : 1 < K) (hh₀ : 1 / K < h) (hh₁ : h ≤ 1) :
    errorToleranceBound K h ≤ (K - 1) / K := by
  have hK_pos : 0 < K := by linarith
  have hh_pos : 0 < h := lt_trans (one_div_pos.mpr hK_pos) hh₀
  have hKh : 1 < K * h := by rwa [div_lt_iff₀ hK_pos, mul_comm] at hh₀
  have hdenom_pos : 0 < (K + 1) * h - 1 := by linarith
  rw [errorToleranceBound_def, div_le_div_iff₀ hdenom_pos hK_pos]
  nlinarith

/-- For `1 < K`, `errorToleranceBound K` is strictly increasing on `Set.Ioc (1 / K) 1`. -/
theorem strictMonoOn_errorToleranceBound {K : ℝ} (hK : 1 < K) :
    StrictMonoOn (errorToleranceBound K) (Set.Ioc (1 / K) 1) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hK_pos : 0 < K := by linarith
  have hh₁_pos : 0 < h₁ := lt_trans (one_div_pos.mpr hK_pos) hh₁.1
  have hh₂_pos : 0 < h₂ := lt_trans (one_div_pos.mpr hK_pos) hh₂.1
  have hKh₁ : 1 < K * h₁ := by have h1 := hh₁.1; rwa [div_lt_iff₀ hK_pos, mul_comm] at h1
  have hKh₂ : 1 < K * h₂ := by have h2 := hh₂.1; rwa [div_lt_iff₀ hK_pos, mul_comm] at h2
  have hd₁ : 0 < (K + 1) * h₁ - 1 := by linarith
  have hd₂ : 0 < (K + 1) * h₂ - 1 := by linarith
  rw [← sub_pos]
  have hid : errorToleranceBound K h₂ - errorToleranceBound K h₁ =
      (h₂ - h₁) / (((K + 1) * h₂ - 1) * ((K + 1) * h₁ - 1)) := by
    rw [errorToleranceBound_def, errorToleranceBound_def, div_sub_div _ _ (ne_of_gt hd₂)
      (ne_of_gt hd₁)]; ring
  rw [hid]; exact div_pos (sub_pos.mpr hlt) (mul_pos hd₂ hd₁)

end

end Papers.arxiv_2311_17781
