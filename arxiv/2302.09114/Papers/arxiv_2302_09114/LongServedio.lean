module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.AlphaLoss
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Long–Servedio Datasets, Noisy Alpha-Loss Landscape, and $B_N^\alpha$ Properties

This module formalizes the two-dimensional and $21$-dimensional Long–Servedio datasets, the
symmetric label-noise $\alpha$-loss risk landscape, its partial derivatives, and the analytic
properties of the auxiliary function $B_N^\alpha$ from Section 3.2, Appendix A.1, and
Appendix B.1.1 of Sypherd, Stromberg, Nock, Berisha, and Sankar (`arXiv:2302.09114v1`).

## Main declarations

- **2D Long–Servedio dataset and linear hypothesis class**:
  `Papers.arxiv_2302_09114.lsExample`, `Papers.arxiv_2302_09114.lsExample_def`,
  `Papers.arxiv_2302_09114.lsExample_zero`, `Papers.arxiv_2302_09114.lsExample_one`,
  `Papers.arxiv_2302_09114.lsExample_two`, `Papers.arxiv_2302_09114.lsExample_three`,
  `Papers.arxiv_2302_09114.lsExample_mem_closedBall`,
  `Papers.arxiv_2302_09114.lsLinearScore`, `Papers.arxiv_2302_09114.lsLinearScore_def`,
  `Papers.arxiv_2302_09114.lsLinearScore_eq`,
  `Papers.arxiv_2302_09114.lsLinearScore_lsExample_zero`,
  `Papers.arxiv_2302_09114.lsLinearScore_lsExample_one`,
  `Papers.arxiv_2302_09114.lsLinearScore_lsExample_two`,
  `Papers.arxiv_2302_09114.lsLinearScore_lsExample_three`,
  `Papers.arxiv_2302_09114.lsCleanAccuracy`, `Papers.arxiv_2302_09114.lsCleanAccuracy_def`,
  `Papers.arxiv_2302_09114.IsGoodLSSolution`, `Papers.arxiv_2302_09114.isGoodLSSolution_def`,
  `Papers.arxiv_2302_09114.isGoodLSSolution_iff_cleanAccuracy_eq_one`,
  `Papers.arxiv_2302_09114.cleanAccuracy_eq_half_of_penalizer_fail`.
- **Noisy risk landscape, partial derivatives, and reduced stationary equation**:
  `Papers.arxiv_2302_09114.lsNoisyRisk`, `Papers.arxiv_2302_09114.lsNoisyRisk_def`,
  `Papers.arxiv_2302_09114.lsScaledRisk`, `Papers.arxiv_2302_09114.lsScaledRisk_def`,
  `Papers.arxiv_2302_09114.four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk`,
  `Papers.arxiv_2302_09114.lsPartial1`, `Papers.arxiv_2302_09114.lsPartial1_def`,
  `Papers.arxiv_2302_09114.lsPartial2`, `Papers.arxiv_2302_09114.lsPartial2_def`,
  `Papers.arxiv_2302_09114.hasDerivAt_lsScaledRisk_fst`,
  `Papers.arxiv_2302_09114.hasDerivAt_lsScaledRisk_snd`,
  `Papers.arxiv_2302_09114.lsPartial1_add_lsPartial2`,
  `Papers.arxiv_2302_09114.lsPartial2_eq_lsBN`,
  `Papers.arxiv_2302_09114.lsBN_eq_of_partials_eq_zero`, `Papers.arxiv_2302_09114.lsBN_top`,
  `Papers.arxiv_2302_09114.not_exists_lsBN_sol_top`.
- **Properties of $B_N^\alpha$**:
  `Papers.arxiv_2302_09114.lsBN`, `Papers.arxiv_2302_09114.lsBN_def`,
  `Papers.arxiv_2302_09114.lsBN_eq_deriv_marginAlphaLoss`,
  `Papers.arxiv_2302_09114.hasDerivAt_lsBN`, `Papers.arxiv_2302_09114.continuous_lsBN`,
  `Papers.arxiv_2302_09114.strictMono_lsBN_of_le_one`,
  `Papers.arxiv_2302_09114.monotone_lsBN_of_le_one`,
  `Papers.arxiv_2302_09114.lsBN_ofReal_eq_exp_factor`,
  `Papers.arxiv_2302_09114.lsBN_ofReal_eq_w_mul`,
  `Papers.arxiv_2302_09114.lsBN_one_eq_exp_div`,
  `Papers.arxiv_2302_09114.lsBN_pos_iff`, `Papers.arxiv_2302_09114.lsBN_neg_iff`,
  `Papers.arxiv_2302_09114.lsBN_eq_zero_iff`,
  `Papers.arxiv_2302_09114.tendsto_lsBN_top`, `Papers.arxiv_2302_09114.tendsto_lsBN_atTop`,
  `Papers.arxiv_2302_09114.tendsto_lsBN_atBot`,
  `Papers.arxiv_2302_09114.tendsto_neg_lsBN_atTop`,
  `Papers.arxiv_2302_09114.tendsto_neg_lsBN_atBot`,
  `Papers.arxiv_2302_09114.not_monotone_lsBN_of_one_lt`.
- **21D experimental Long–Servedio dataset**:
  `Papers.arxiv_2302_09114.ls21LargeMargin`, `Papers.arxiv_2302_09114.ls21LargeMargin_def`,
  `Papers.arxiv_2302_09114.ls21LargeMargin_apply`,
  `Papers.arxiv_2302_09114.ls21Puller`, `Papers.arxiv_2302_09114.ls21Puller_def`,
  `Papers.arxiv_2302_09114.ls21Puller_apply`,
  `Papers.arxiv_2302_09114.ls21PenalizerIndex`,
  `Papers.arxiv_2302_09114.ls21PenalizerIndex_def`,
  `Papers.arxiv_2302_09114.card_ls21PenalizerIndex`,
  `Papers.arxiv_2302_09114.ls21Penalizer`, `Papers.arxiv_2302_09114.ls21Penalizer_def`,
  `Papers.arxiv_2302_09114.ls21Penalizer_apply`,
  `Papers.arxiv_2302_09114.ls21_coords_binary`, `Papers.arxiv_2302_09114.ls21MixtureProbSum`,
  `Papers.arxiv_2302_09114.ls21MajorityScore`, `Papers.arxiv_2302_09114.ls21MajorityScore_def`,
  `Papers.arxiv_2302_09114.ls21MajorityScore_positive_margin`,
  `Papers.arxiv_2302_09114.ls21StumpCorrelation`,
  `Papers.arxiv_2302_09114.ls21StumpCorrelation_def`,
  `Papers.arxiv_2302_09114.ls21StumpCorrelation_eq`,
  `Papers.arxiv_2302_09114.ls21StumpCorrelation_pos`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 3.2, `\eqref{eq:lsclassifcationfunction}`: `lsExample`,
  `lsExample_mem_closedBall`, `lsLinearScore`, `lsCleanAccuracy`.
- Appendix A.1, `\eqref{eq:LSgoodsolutions}`:
  `IsGoodLSSolution`, `isGoodLSSolution_iff_cleanAccuracy_eq_one`,
  `cleanAccuracy_eq_half_of_penalizer_fail`.
- Appendix A.1, `\eqref{eq:LSlandscape}`–`\eqref{eq:LSmarimportante}` and `\eqref{eq:LSinftyBn}`:
  `lsNoisyRisk`, `lsScaledRisk`, `four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk`, `lsPartial1`,
  `lsPartial2`, `hasDerivAt_lsScaledRisk_fst`, `hasDerivAt_lsScaledRisk_snd`,
  `lsPartial1_add_lsPartial2`, `lsPartial2_eq_lsBN`, `lsBN_eq_of_partials_eq_zero`,
  `not_exists_lsBN_sol_top`.
- Appendix A.1, `Lemma \ref{lem:BNalpha}`: `lsBN`, `lsBN_eq_deriv_marginAlphaLoss`,
  `strictMono_lsBN_of_le_one`, `not_monotone_lsBN_of_one_lt`, `tendsto_lsBN_top`,
  `tendsto_lsBN_atTop`, `tendsto_lsBN_atBot`, `tendsto_neg_lsBN_atTop`,
  `tendsto_neg_lsBN_atBot`, `lsBN_pos_iff`.
- Appendix B.1.1: `ls21LargeMargin`, `ls21Puller`,
  `ls21Penalizer`, `ls21PenalizerIndex`, `card_ls21PenalizerIndex`, `ls21MixtureProbSum`,
  `ls21MajorityScore`, `ls21MajorityScore_positive_margin`, `ls21StumpCorrelation`,
  `ls21StumpCorrelation_eq`, `ls21StumpCorrelation_pos`.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09114

/-! ### 2D Long–Servedio dataset and linear hypothesis class -/

section Dataset2D

/-- The four feature vectors of the two-dimensional Long–Servedio dataset $\mathcal{S}$ with
margin parameter $\gamma \in \mathbb{R}$, all carrying positive label $+1$:
- index `0`: large-margin example $(1, 0)$;
- indices `1` and `2`: two copies of the penalizer $(\gamma, -\gamma)$;
- index `3`: puller example $(\gamma, 5\gamma)$. -/
noncomputable def lsExample (γ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![γ, -γ]
  | ⟨2, _⟩ => WithLp.toLp 2 ![γ, -γ]
  | ⟨3, _⟩ => WithLp.toLp 2 ![γ, 5 * γ]

/-- Definitional expansion of `lsExample`. -/
theorem lsExample_def (γ : ℝ) (i : Fin 4) :
    lsExample γ i =
      match i with
      | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
      | ⟨1, _⟩ => WithLp.toLp 2 ![γ, -γ]
      | ⟨2, _⟩ => WithLp.toLp 2 ![γ, -γ]
      | ⟨3, _⟩ => WithLp.toLp 2 ![γ, 5 * γ] := by
  rfl

/-- Evaluation of `lsExample` at index `0` (large-margin point $(1, 0)$). -/
@[simp, grind =]
theorem lsExample_zero (γ : ℝ) : lsExample γ 0 = WithLp.toLp 2 ![1, 0] := by
  rfl

/-- Evaluation of `lsExample` at index `1` (first penalizer $(\gamma, -\gamma)$). -/
@[simp, grind =]
theorem lsExample_one (γ : ℝ) : lsExample γ 1 = WithLp.toLp 2 ![γ, -γ] := by
  rfl

/-- Evaluation of `lsExample` at index `2` (second penalizer $(\gamma, -\gamma)$). -/
@[simp, grind =]
theorem lsExample_two (γ : ℝ) : lsExample γ 2 = WithLp.toLp 2 ![γ, -γ] := by
  rfl

/-- Evaluation of `lsExample` at index `3` (puller $(\gamma, 5\gamma)$). -/
@[simp, grind =]
theorem lsExample_three (γ : ℝ) : lsExample γ 3 = WithLp.toLp 2 ![γ, 5 * γ] := by
  rfl

private lemma norm_toLp2_le_one_of_sq_le {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    WithLp.toLp 2 ![a, b] ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

/-- For $0 < \gamma < 1/6$, every point of the 2D Long–Servedio dataset lies in the closed unit
Euclidean ball `Metric.closedBall 0 1`. -/
theorem lsExample_mem_closedBall {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 1 / 6) (i : Fin 4) :
    lsExample γ i ∈ Metric.closedBall 0 1 := by
  fin_cases i
  · exact norm_toLp2_le_one_of_sq_le (by norm_num)
  · exact norm_toLp2_le_one_of_sq_le (by nlinarith)
  · exact norm_toLp2_le_one_of_sq_le (by nlinarith)
  · exact norm_toLp2_le_one_of_sq_le (by nlinarith)

/-- Linear score $H(x) = \langle \theta, x \rangle = \theta_1 x_1 + \theta_2 x_2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lsLinearScore (θ x : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ θ x

/-- Definitional expansion of `lsLinearScore`. -/
theorem lsLinearScore_def (θ x : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ x = inner ℝ θ x := by
  rfl

/-- Coordinate expansion of `lsLinearScore`. -/
@[simp, grind =]
theorem lsLinearScore_eq (θ x : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ x = θ.ofLp 0 * x.ofLp 0 + θ.ofLp 1 * x.ofLp 1 := by
  rw [lsLinearScore_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Linear score of `θ` on the large-margin example `lsExample γ 0`. -/
theorem lsLinearScore_lsExample_zero (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ (lsExample γ 0) = θ.ofLp 0 := by
  rw [lsLinearScore_eq, lsExample_zero]; change θ.ofLp 0 * 1 + θ.ofLp 1 * 0 = θ.ofLp 0; ring

/-- Linear score of `θ` on the first penalizer `lsExample γ 1`. -/
theorem lsLinearScore_lsExample_one (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ (lsExample γ 1) = γ * (θ.ofLp 0 - θ.ofLp 1) := by
  rw [lsLinearScore_eq, lsExample_one]
  change θ.ofLp 0 * γ + θ.ofLp 1 * (-γ) = γ * (θ.ofLp 0 - θ.ofLp 1); ring

/-- Linear score of `θ` on the second penalizer `lsExample γ 2`. -/
theorem lsLinearScore_lsExample_two (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ (lsExample γ 2) = γ * (θ.ofLp 0 - θ.ofLp 1) := by
  rw [lsLinearScore_eq, lsExample_two]
  change θ.ofLp 0 * γ + θ.ofLp 1 * (-γ) = γ * (θ.ofLp 0 - θ.ofLp 1); ring

/-- Linear score of `θ` on the puller example `lsExample γ 3`. -/
theorem lsLinearScore_lsExample_three (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsLinearScore θ (lsExample γ 3) = γ * (θ.ofLp 0 + 5 * θ.ofLp 1) := by
  rw [lsLinearScore_eq, lsExample_three]
  change θ.ofLp 0 * γ + θ.ofLp 1 * (5 * γ) = γ * (θ.ofLp 0 + 5 * θ.ofLp 1); ring

/-- Clean classification accuracy of linear weights `θ` on the 2D Long–Servedio dataset:
fraction of the four positive-label examples receiving strictly positive score. -/
noncomputable def lsCleanAccuracy (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((Finset.univ.filter fun i : Fin 4 ↦ 0 < lsLinearScore θ (lsExample γ i)).card : ℝ) / 4

/-- Definitional expansion of `lsCleanAccuracy`. -/
theorem lsCleanAccuracy_def (γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsCleanAccuracy γ θ =
      ((Finset.univ.filter fun i : Fin 4 ↦ 0 < lsLinearScore θ (lsExample γ i)).card : ℝ) / 4 := by
  rfl

/-- Perfect-classification cone on the 2D Long–Servedio dataset:
$\theta_1 > 0$, $\theta_1 > \theta_2$, and $\theta_1 > -5\theta_2$. -/
def IsGoodLSSolution (θ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < θ.ofLp 0 ∧ θ.ofLp 1 < θ.ofLp 0 ∧ -5 * θ.ofLp 1 < θ.ofLp 0

/-- Definitional expansion of `IsGoodLSSolution`. -/
theorem isGoodLSSolution_def (θ : EuclideanSpace ℝ (Fin 2)) :
    IsGoodLSSolution θ ↔ 0 < θ.ofLp 0 ∧ θ.ofLp 1 < θ.ofLp 0 ∧ -5 * θ.ofLp 1 < θ.ofLp 0 := by
  rfl

/-- Characterization of `IsGoodLSSolution` as achieving $100\%$ clean classification accuracy on
the 2D Long–Servedio dataset for any $\gamma > 0$. -/
theorem isGoodLSSolution_iff_cleanAccuracy_eq_one {γ : ℝ} (hγ : 0 < γ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    IsGoodLSSolution θ ↔ lsCleanAccuracy γ θ = 1 := by
  rw [isGoodLSSolution_def, lsCleanAccuracy_def]
  have hcard :
      ((Finset.univ.filter fun i : Fin 4 ↦ 0 < lsLinearScore θ (lsExample γ i)).card : ℝ) / 4 =
        1 ↔
        (Finset.univ.filter fun i : Fin 4 ↦ 0 < lsLinearScore θ (lsExample γ i)) = Finset.univ := by
    rw [div_eq_one_iff_eq (by norm_num : (4 : ℝ) ≠ 0)]; norm_cast
    exact Finset.card_eq_iff_eq_univ _
  rw [hcard, Finset.eq_univ_iff_forall]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · change 0 < lsLinearScore θ (lsExample γ 0); rw [lsLinearScore_lsExample_zero]; exact h0
    · change 0 < lsLinearScore θ (lsExample γ 1); rw [lsLinearScore_lsExample_one]
      exact mul_pos hγ (sub_pos.mpr h1)
    · change 0 < lsLinearScore θ (lsExample γ 2); rw [lsLinearScore_lsExample_two]
      exact mul_pos hγ (sub_pos.mpr h1)
    · change 0 < lsLinearScore θ (lsExample γ 3); rw [lsLinearScore_lsExample_three]
      exact mul_pos hγ (by linarith)
  · intro hall
    have s0 : 0 < lsLinearScore θ (lsExample γ 0) := hall 0
    have s1 : 0 < lsLinearScore θ (lsExample γ 1) := hall 1
    have s3 : 0 < lsLinearScore θ (lsExample γ 3) := hall 3
    rw [lsLinearScore_lsExample_zero] at s0
    rw [lsLinearScore_lsExample_one] at s1
    rw [lsLinearScore_lsExample_three] at s3
    exact ⟨s0, by linarith [pos_of_mul_pos_right s1 hγ.le],
      by linarith [pos_of_mul_pos_right s3 hγ.le]⟩

/-- When $\theta_1 > 0$ and $-5\theta_2 < \theta_1 < \theta_2$, the linear classifier correctly
classifies the large-margin and puller examples while misclassifying both penalizers, yielding
clean accuracy $1/2$. -/
theorem cleanAccuracy_eq_half_of_penalizer_fail {γ : ℝ} (hγ : 0 < γ)
    {θ : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < θ.ofLp 0) (h1 : θ.ofLp 0 < θ.ofLp 1)
    (h2 : -5 * θ.ofLp 1 < θ.ofLp 0) :
    lsCleanAccuracy γ θ = 1 / 2 := by
  have hfilt :
      (Finset.univ.filter fun i : Fin 4 ↦ 0 < lsLinearScore θ (lsExample γ i)) = {0, 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · change 0 < lsLinearScore θ (lsExample γ 0) ↔ (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 3
      rw [lsLinearScore_lsExample_zero]; exact iff_of_true h0 (Or.inl rfl)
    · change 0 < lsLinearScore θ (lsExample γ 1) ↔ (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3
      rw [lsLinearScore_lsExample_one]
      exact iff_of_false
        (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith))) (by decide)
    · change 0 < lsLinearScore θ (lsExample γ 2) ↔ (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3
      rw [lsLinearScore_lsExample_two]
      exact iff_of_false
        (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith))) (by decide)
    · change 0 < lsLinearScore θ (lsExample γ 3) ↔ (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 3
      rw [lsLinearScore_lsExample_three]
      have h5 : 0 < θ.ofLp 0 + 5 * θ.ofLp 1 := by
        have hlt : -5 * θ.ofLp 1 < θ.ofLp 1 := lt_trans h2 h1
        linarith
      exact iff_of_true (mul_pos hγ h5) (Or.inr rfl)
  rw [lsCleanAccuracy_def, hfilt]; norm_num

end Dataset2D

/-! ### Noisy Long–Servedio risk, partial derivatives, and reduced equation -/

section NoisyRisk

/-- Expected margin $\alpha$-loss risk $R_\alpha^p(\theta)$ on the 2D Long–Servedio dataset under
symmetric label noise rate $p \in \mathbb{R}$. -/
noncomputable def lsNoisyRisk (α : ℝ≥0∞) (p γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4) * ∑ i : Fin 4,
    ((1 - p) * ProbabilityTheory.marginAlphaLoss α (lsLinearScore θ (lsExample γ i)) +
      p * ProbabilityTheory.marginAlphaLoss α (-lsLinearScore θ (lsExample γ i)))

/-- Definitional expansion of `lsNoisyRisk`. -/
theorem lsNoisyRisk_def (α : ℝ≥0∞) (p γ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lsNoisyRisk α p γ θ =
      (1 / 4) * ∑ i : Fin 4,
        ((1 - p) * ProbabilityTheory.marginAlphaLoss α (lsLinearScore θ (lsExample γ i)) +
          p * ProbabilityTheory.marginAlphaLoss α (-lsLinearScore θ (lsExample γ i))) := by
  rfl

/-- Rescaled noisy risk $4(N+1) R_\alpha^p(\theta_1, \theta_2)$ for noise parameter
$N = p^{-1} - 1$. -/
noncomputable def lsScaledRisk (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) : ℝ :=
  N * ProbabilityTheory.marginAlphaLoss α θ₁ +
    ProbabilityTheory.marginAlphaLoss α (-θ₁) +
    2 * N * ProbabilityTheory.marginAlphaLoss α (γ * (θ₁ - θ₂)) +
    2 * ProbabilityTheory.marginAlphaLoss α (-γ * (θ₁ - θ₂)) +
    N * ProbabilityTheory.marginAlphaLoss α (γ * (θ₁ + 5 * θ₂)) +
    ProbabilityTheory.marginAlphaLoss α (-γ * (θ₁ + 5 * θ₂))

/-- Definitional expansion of `lsScaledRisk`. -/
theorem lsScaledRisk_def (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) :
    lsScaledRisk N α γ θ₁ θ₂ =
      N * ProbabilityTheory.marginAlphaLoss α θ₁ +
        ProbabilityTheory.marginAlphaLoss α (-θ₁) +
        2 * N * ProbabilityTheory.marginAlphaLoss α (γ * (θ₁ - θ₂)) +
        2 * ProbabilityTheory.marginAlphaLoss α (-γ * (θ₁ - θ₂)) +
        N * ProbabilityTheory.marginAlphaLoss α (γ * (θ₁ + 5 * θ₂)) +
        ProbabilityTheory.marginAlphaLoss α (-γ * (θ₁ + 5 * θ₂)) := by
  rfl

/-- Exact identity $4(N+1) R_\alpha^{1/(N+1)}(\theta) = \mathrm{lsScaledRisk}\,N\,\alpha\,\gamma\,
\theta_1\,\theta_2$ for $N > 1$. -/
theorem four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk {N : ℝ} (hN : 1 < N) (α : ℝ≥0∞) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    4 * (N + 1) * lsNoisyRisk α (1 / (N + 1)) γ θ =
      lsScaledRisk N α γ (θ.ofLp 0) (θ.ofLp 1) := by
  have hN1 : N + 1 ≠ 0 := by linarith
  rw [lsNoisyRisk_def, lsScaledRisk_def, Fin.sum_univ_four]
  simp only [Fin.isValue, lsLinearScore_lsExample_zero, lsLinearScore_lsExample_one,
    lsLinearScore_lsExample_two, lsLinearScore_lsExample_three]
  rw [show -(γ * (θ.ofLp 0 - θ.ofLp 1)) = -γ * (θ.ofLp 0 - θ.ofLp 1) by ring,
    show -(γ * (θ.ofLp 0 + 5 * θ.ofLp 1)) = -γ * (θ.ofLp 0 + 5 * θ.ofLp 1) by ring]
  field_simp [hN1]; ring

/-- First partial derivative $P_1^\alpha(\theta_1, \theta_2) = \frac{\partial}{\partial \theta_1}
4(N+1) R_\alpha^p(\theta_1, \theta_2)$ of the rescaled noisy risk. -/
noncomputable def lsPartial1 (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) : ℝ :=
  N * ProbabilityTheory.marginAlphaLossDeriv α θ₁ -
    ProbabilityTheory.marginAlphaLossDeriv α (-θ₁) +
    2 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ - θ₂)) -
    2 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ - θ₂)) +
    N * γ * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ + 5 * θ₂)) -
    γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ + 5 * θ₂))

/-- Definitional expansion of `lsPartial1`. -/
theorem lsPartial1_def (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) :
    lsPartial1 N α γ θ₁ θ₂ =
      N * ProbabilityTheory.marginAlphaLossDeriv α θ₁ -
        ProbabilityTheory.marginAlphaLossDeriv α (-θ₁) +
        2 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ - θ₂)) -
        2 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ - θ₂)) +
        N * γ * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ + 5 * θ₂)) -
        γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ + 5 * θ₂)) := by
  rfl

/-- Second partial derivative $P_2^\alpha(\theta_1, \theta_2) = \frac{\partial}{\partial \theta_2}
4(N+1) R_\alpha^p(\theta_1, \theta_2)$ of the rescaled noisy risk. -/
noncomputable def lsPartial2 (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) : ℝ :=
  -2 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ - θ₂)) +
    2 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ - θ₂)) +
    5 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ + 5 * θ₂)) -
    5 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ + 5 * θ₂))

/-- Definitional expansion of `lsPartial2`. -/
theorem lsPartial2_def (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) :
    lsPartial2 N α γ θ₁ θ₂ =
      -2 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ - θ₂)) +
        2 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ - θ₂)) +
        5 * γ * N * ProbabilityTheory.marginAlphaLossDeriv α (γ * (θ₁ + 5 * θ₂)) -
        5 * γ * ProbabilityTheory.marginAlphaLossDeriv α (-γ * (θ₁ + 5 * θ₂)) := by
  rfl

private lemma hasDerivAt_marginAlphaLoss_affine {α : ℝ≥0∞} (hα : 0 < α) (a b t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.marginAlphaLoss α (a * x + b))
      (a * ProbabilityTheory.marginAlphaLossDeriv α (a * t + b)) t := by
  have haff : HasDerivAt (fun x : ℝ ↦ a * x + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  change HasDerivAt (ProbabilityTheory.marginAlphaLoss α ∘ fun x : ℝ ↦ a * x + b) _ t
  simpa [mul_comm] using
    (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (a * t + b)).comp t haff

/-- Partial derivative of `lsScaledRisk N α γ` with respect to the first coordinate $\theta_1$. -/
theorem hasDerivAt_lsScaledRisk_fst {α : ℝ≥0∞} (hα : 0 < α) (N γ θ₁ θ₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lsScaledRisk N α γ t θ₂) (lsPartial1 N α γ θ₁ θ₂) θ₁ := by
  have h1 := (hasDerivAt_marginAlphaLoss_affine hα 1 0 θ₁).const_mul N
  have h2 := hasDerivAt_marginAlphaLoss_affine hα (-1) 0 θ₁
  have h3 := (hasDerivAt_marginAlphaLoss_affine hα γ (-γ * θ₂) θ₁).const_mul (2 * N)
  have h4 := (hasDerivAt_marginAlphaLoss_affine hα (-γ) (γ * θ₂) θ₁).const_mul 2
  have h5 := (hasDerivAt_marginAlphaLoss_affine hα γ (5 * γ * θ₂) θ₁).const_mul N
  have h6 := hasDerivAt_marginAlphaLoss_affine hα (-γ) (-5 * γ * θ₂) θ₁
  refine ((((((h1.add h2).add h3).add h4).add h5).add h6).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, lsScaledRisk_def]
    rw [show 1 * t + 0 = t by ring, show -1 * t + 0 = -t by ring,
      show γ * t + -γ * θ₂ = γ * (t - θ₂) by ring,
      show -γ * t + γ * θ₂ = -γ * (t - θ₂) by ring,
      show γ * t + 5 * γ * θ₂ = γ * (t + 5 * θ₂) by ring,
      show -γ * t + -5 * γ * θ₂ = -γ * (t + 5 * θ₂) by ring]
  · rw [lsPartial1_def]
    rw [show 1 * θ₁ + 0 = θ₁ by ring, show -1 * θ₁ + 0 = -θ₁ by ring,
      show γ * θ₁ + -γ * θ₂ = γ * (θ₁ - θ₂) by ring,
      show -γ * θ₁ + γ * θ₂ = -γ * (θ₁ - θ₂) by ring,
      show γ * θ₁ + 5 * γ * θ₂ = γ * (θ₁ + 5 * θ₂) by ring,
      show -γ * θ₁ + -5 * γ * θ₂ = -γ * (θ₁ + 5 * θ₂) by ring]
    ring

/-- Partial derivative of `lsScaledRisk N α γ` with respect to the second coordinate $\theta_2$. -/
theorem hasDerivAt_lsScaledRisk_snd {α : ℝ≥0∞} (hα : 0 < α) (N γ θ₁ θ₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lsScaledRisk N α γ θ₁ t) (lsPartial2 N α γ θ₁ θ₂) θ₂ := by
  have h1 := hasDerivAt_const θ₂ (N * ProbabilityTheory.marginAlphaLoss α θ₁)
  have h2 := hasDerivAt_const θ₂ (ProbabilityTheory.marginAlphaLoss α (-θ₁))
  have h3 := (hasDerivAt_marginAlphaLoss_affine hα (-γ) (γ * θ₁) θ₂).const_mul (2 * N)
  have h4 := (hasDerivAt_marginAlphaLoss_affine hα γ (-γ * θ₁) θ₂).const_mul 2
  have h5 := (hasDerivAt_marginAlphaLoss_affine hα (5 * γ) (γ * θ₁) θ₂).const_mul N
  have h6 := hasDerivAt_marginAlphaLoss_affine hα (-5 * γ) (-γ * θ₁) θ₂
  refine ((((((h1.add h2).add h3).add h4).add h5).add h6).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, lsScaledRisk_def]
    rw [show -γ * t + γ * θ₁ = γ * (θ₁ - t) by ring,
      show γ * t + -γ * θ₁ = -γ * (θ₁ - t) by ring,
      show 5 * γ * t + γ * θ₁ = γ * (θ₁ + 5 * t) by ring,
      show -5 * γ * t + -γ * θ₁ = -γ * (θ₁ + 5 * t) by ring]
  · rw [lsPartial2_def]
    rw [show -γ * θ₂ + γ * θ₁ = γ * (θ₁ - θ₂) by ring,
      show γ * θ₂ + -γ * θ₁ = -γ * (θ₁ - θ₂) by ring,
      show 5 * γ * θ₂ + γ * θ₁ = γ * (θ₁ + 5 * θ₂) by ring,
      show -5 * γ * θ₂ + -γ * θ₁ = -γ * (θ₁ + 5 * θ₂) by ring]
    ring

/-- Auxiliary function
$B_N^\alpha(x) := \sigma'(x) (\sigma(-x)^{-1/\alpha} - N \sigma(x)^{-1/\alpha})$ governing
critical points of the noisy Long–Servedio risk landscape. -/
noncomputable def lsBN (N : ℝ) (α : ℝ≥0∞) (x : ℝ) : ℝ :=
  deriv Real.sigmoid x *
    (Real.sigmoid (-x) ^ (-α⁻¹.toReal) - N * Real.sigmoid x ^ (-α⁻¹.toReal))

/-- Definitional expansion of `lsBN`. -/
theorem lsBN_def (N : ℝ) (α : ℝ≥0∞) (x : ℝ) :
    lsBN N α x =
      deriv Real.sigmoid x *
        (Real.sigmoid (-x) ^ (-α⁻¹.toReal) - N * Real.sigmoid x ^ (-α⁻¹.toReal)) := by
  rfl

private lemma deriv_sigmoid_eq (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * Real.sigmoid (-x) := by
  rw [(Real.hasDerivAt_sigmoid x).deriv, Real.sigmoid_neg]

/-- Expression of $B_N^\alpha(x)$ in terms of the first derivative of the margin $\alpha$-loss:
$B_N^\alpha(x) = N \ell_\alpha'(x) - \ell_\alpha'(-x)$. -/
theorem lsBN_eq_deriv_marginAlphaLoss (N : ℝ) (α : ℝ≥0∞) (x : ℝ) :
    lsBN N α x =
      N * ProbabilityTheory.marginAlphaLossDeriv α x -
        ProbabilityTheory.marginAlphaLossDeriv α (-x) := by
  have hp1 : Real.sigmoid x * Real.sigmoid x ^ (-α⁻¹.toReal) =
      Real.sigmoid x ^ (1 - α⁻¹.toReal) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.sigmoid x)]
    rw [← Real.rpow_add (Real.sigmoid_pos x), sub_eq_add_neg]
  have hp2 : Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-α⁻¹.toReal) =
      Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.sigmoid (-x))]
    rw [← Real.rpow_add (Real.sigmoid_pos (-x)), sub_eq_add_neg]
  rw [lsBN_def, deriv_sigmoid_eq, ProbabilityTheory.marginAlphaLossDeriv_def,
    ProbabilityTheory.marginAlphaLossDeriv_def, neg_neg]
  calc
    Real.sigmoid x * Real.sigmoid (-x) *
        (Real.sigmoid (-x) ^ (-α⁻¹.toReal) - N * Real.sigmoid x ^ (-α⁻¹.toReal))
      = (Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-α⁻¹.toReal)) * Real.sigmoid x -
          N * ((Real.sigmoid x * Real.sigmoid x ^ (-α⁻¹.toReal)) * Real.sigmoid (-x)) := by ring
    _ = Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid x -
          N * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x)) := by rw [hp1, hp2]
    _ = N * (-Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x)) -
          -Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid x := by ring

/-- Sum identity relating $P_1^\alpha$ and $P_2^\alpha$ to $B_N^\alpha$. -/
theorem lsPartial1_add_lsPartial2 (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) :
    lsPartial1 N α γ θ₁ θ₂ + lsPartial2 N α γ θ₁ θ₂ =
      lsBN N α θ₁ + 6 * γ * lsBN N α (γ * (θ₁ + 5 * θ₂)) := by
  rw [lsPartial1_def, lsPartial2_def, lsBN_eq_deriv_marginAlphaLoss,
    lsBN_eq_deriv_marginAlphaLoss, show -(γ * (θ₁ + 5 * θ₂)) = -γ * (θ₁ + 5 * θ₂) by ring]
  ring

/-- Expression of $P_2^\alpha$ as a difference of $B_N^\alpha$ values. -/
theorem lsPartial2_eq_lsBN (N : ℝ) (α : ℝ≥0∞) (γ θ₁ θ₂ : ℝ) :
    lsPartial2 N α γ θ₁ θ₂ =
      γ * (5 * lsBN N α (γ * (θ₁ + 5 * θ₂)) - 2 * lsBN N α (γ * (θ₁ - θ₂))) := by
  rw [lsPartial2_def, lsBN_eq_deriv_marginAlphaLoss, lsBN_eq_deriv_marginAlphaLoss,
    show -(γ * (θ₁ - θ₂)) = -γ * (θ₁ - θ₂) by ring,
    show -(γ * (θ₁ + 5 * θ₂)) = -γ * (θ₁ + 5 * θ₂) by ring]
  ring

/-- Exact cancellation identity at stationary points: whenever both partial derivatives
$P_1^\alpha$ and $P_2^\alpha$ vanish at $(\theta_1, \theta_2)$ with $\gamma \neq 0$, we have
$B_N^\alpha(\theta_1) = -6\gamma B_N^\alpha(\gamma(\theta_1 + 5\theta_2))$ and
$2 B_N^\alpha(\gamma(\theta_1 - \theta_2)) = 5 B_N^\alpha(\gamma(\theta_1 + 5\theta_2))$. -/
theorem lsBN_eq_of_partials_eq_zero {N : ℝ} {α : ℝ≥0∞} {γ θ₁ θ₂ : ℝ} (hγ : γ ≠ 0)
    (h1 : lsPartial1 N α γ θ₁ θ₂ = 0) (h2 : lsPartial2 N α γ θ₁ θ₂ = 0) :
    lsBN N α θ₁ = -6 * γ * lsBN N α (γ * (θ₁ + 5 * θ₂)) ∧
      2 * lsBN N α (γ * (θ₁ - θ₂)) = 5 * lsBN N α (γ * (θ₁ + 5 * θ₂)) := by
  refine ⟨?_, ?_⟩
  · have hsum := lsPartial1_add_lsPartial2 N α γ θ₁ θ₂
    rw [h1, h2, zero_add] at hsum; linarith
  · have hp2 := lsPartial2_eq_lsBN N α γ θ₁ θ₂
    rw [h2] at hp2
    linarith [(mul_eq_zero.mp hp2.symm).resolve_left hγ]

/-- Evaluation of $B_N^\alpha(x)$ at $\alpha = \top$: $B_N^\top(x) = \sigma'(x)(1 - N)$. -/
@[simp, grind =]
theorem lsBN_top (N x : ℝ) : lsBN N ⊤ x = deriv Real.sigmoid x * (1 - N) := by simp [lsBN_def]

/-- Impossibility at $\alpha = \top$: for $N > 1$ and $\gamma > 0$, no pair
$(\theta_1, \theta_2)$ satisfies
$B_N^\top(\theta_1) = -6\gamma B_N^\top(\gamma(\theta_1 + 5\theta_2))$. -/
theorem not_exists_lsBN_sol_top {N γ : ℝ} (hN : 1 < N) (hγ : 0 < γ) :
    ¬∃ θ₁ θ₂ : ℝ, lsBN N ⊤ θ₁ = -6 * γ * lsBN N ⊤ (γ * (θ₁ + 5 * θ₂)) := by
  rintro ⟨θ₁, θ₂, heq⟩
  have hsig1 : 0 < deriv Real.sigmoid θ₁ := by
    rw [deriv_sigmoid_eq]; exact mul_pos (Real.sigmoid_pos θ₁) (Real.sigmoid_pos (-θ₁))
  have hsig2 : 0 < deriv Real.sigmoid (γ * (θ₁ + 5 * θ₂)) := by
    rw [deriv_sigmoid_eq]; exact mul_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _)
  have h1N : 1 - N < 0 := sub_neg.mpr hN
  rw [lsBN_top, lsBN_top] at heq
  have hlhs : deriv Real.sigmoid θ₁ * (1 - N) < 0 := mul_neg_of_pos_of_neg hsig1 h1N
  have hneg : deriv Real.sigmoid (γ * (θ₁ + 5 * θ₂)) * (1 - N) < 0 :=
    mul_neg_of_pos_of_neg hsig2 h1N
  nlinarith

end NoisyRisk

/-! ### Properties of $B_N^\alpha$ (Lemma 2) -/

section BNProperties

/-- Derivative of $B_N^\alpha(x)$ with respect to $x$:
$(B_N^\alpha)'(x) = N \ell_\alpha''(x) + \ell_\alpha''(-x)$. -/
theorem hasDerivAt_lsBN (N : ℝ) (α : ℝ≥0∞) (x : ℝ) :
    HasDerivAt (lsBN N α)
      (N * ProbabilityTheory.marginAlphaLossDeriv2 α x +
        ProbabilityTheory.marginAlphaLossDeriv2 α (-x)) x := by
  have heq : lsBN N α = fun t : ℝ ↦
      N * ProbabilityTheory.marginAlphaLossDeriv α t -
        ProbabilityTheory.marginAlphaLossDeriv α (-t) :=
    funext (lsBN_eq_deriv_marginAlphaLoss N α)
  rw [heq]
  have h1 := (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α x).const_mul N
  have h2 : HasDerivAt (fun t : ℝ ↦ ProbabilityTheory.marginAlphaLossDeriv α (-t))
      (-ProbabilityTheory.marginAlphaLossDeriv2 α (-x)) x := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLossDeriv α ∘ Neg.neg) _ x
    simpa using (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α (-x)).comp x (hasDerivAt_neg x)
  refine (h1.sub h2).congr_deriv ?_; ring

/-- Continuity of $B_N^\alpha$ on $\mathbb{R}$ for all $N \in \mathbb{R}$ and
$\alpha \in \mathbb{R}_{\ge 0}^\infty$. -/
theorem continuous_lsBN (N : ℝ) (α : ℝ≥0∞) : Continuous (lsBN N α) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_lsBN N α x).continuousAt

/-- For $N > 1$ and $0 < \alpha \le 1$, $B_N^\alpha$ is strictly increasing (and hence
non-decreasing) on $\mathbb{R}$. -/
theorem strictMono_lsBN_of_le_one {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMono (lsBN N α) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_lsBN N α x).deriv]
  have hd1 := ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 x
  have hd2 := ProbabilityTheory.marginAlphaLossDeriv2_pos_of_le_one hα0 hα1 (-x)
  nlinarith

/-- For $N > 1$ and $0 < \alpha \le 1$, `lsBN N α` is monotone non-decreasing on $\mathbb{R}$. -/
theorem monotone_lsBN_of_le_one {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Monotone (lsBN N α) :=
  (strictMono_lsBN_of_le_one hN hα0 hα1).monotone

/-- Exponential factorization of $B_N^{\mathrm{ofReal}\,a}(x)$ for any $a > 0$:
$B_N^a(x) = \sigma'(x) \sigma(-x)^{-1/a} (1 - N e^{-x/a})$. -/
theorem lsBN_ofReal_eq_exp_factor (N : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    lsBN N (ENNReal.ofReal a) x =
      deriv Real.sigmoid x * Real.sigmoid (-x) ^ (-a⁻¹) * (1 - N * Real.exp (-x / a)) := by
  have hinv : (ENNReal.ofReal a)⁻¹.toReal = a⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
  have hsig : Real.sigmoid x = Real.sigmoid (-x) * Real.exp x := by
    calc
      Real.sigmoid x = Real.sigmoid x * (Real.exp (-x) * Real.exp x) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.sigmoid (-x) * Real.exp x := by
        rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]
  have hrpow :
      Real.sigmoid x ^ (-a⁻¹) = Real.sigmoid (-x) ^ (-a⁻¹) * Real.exp (-x / a) := by
    rw [hsig, Real.mul_rpow (Real.sigmoid_pos (-x)).le (Real.exp_pos x).le, ← Real.exp_mul]
    congr 2; ring
  rw [lsBN_def, hinv, hrpow]; ring

private lemma lsBN_factor_pos (N : ℝ) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤)
    (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ lsBN N α x = c * (1 - N * Real.exp (-x / α.toReal)) := by
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  refine ⟨deriv Real.sigmoid x * Real.sigmoid (-x) ^ (-α.toReal⁻¹), ?_, ?_⟩
  · have hsig : 0 < deriv Real.sigmoid x := by
      rw [deriv_sigmoid_eq]; exact mul_pos (Real.sigmoid_pos x) (Real.sigmoid_pos (-x))
    exact mul_pos hsig (Real.rpow_pos_of_pos (Real.sigmoid_pos (-x)) _)
  · conv_lhs => rw [← ENNReal.ofReal_toReal hα_top.ne, lsBN_ofReal_eq_exp_factor N ha0 x]

/-- For $N > 1$ and $1 < \alpha < \top$, $B_N^\alpha(x) > 0$ if and only if
$x > \alpha.\mathrm{toReal} \cdot \log N$. -/
theorem lsBN_pos_iff {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) (x : ℝ) :
    0 < lsBN N α x ↔ α.toReal * Real.log N < x := by
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  have hN0 : 0 < N := zero_lt_one.trans hN
  obtain ⟨c, hc, hfac⟩ := lsBN_factor_pos N hα1 hα_top x
  rw [hfac, mul_pos_iff_of_pos_left hc, sub_pos, ← lt_div_iff₀' hN0, one_div]
  constructor
  · intro hexp_lt
    have hlog : -x / α.toReal < Real.log (N⁻¹) := by
      rw [← Real.exp_log (inv_pos.mpr hN0)] at hexp_lt; exact Real.exp_lt_exp.mp hexp_lt
    rw [Real.log_inv] at hlog; linarith [(div_lt_iff₀ ha0).mp hlog]
  · intro hgt
    have hlog : -x / α.toReal < -Real.log N := by rw [div_lt_iff₀ ha0]; linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_neg, Real.exp_log hN0] at hexp

/-- Strict negativity characterization for $B_N^\alpha$: for $N > 1$ and $1 < \alpha < \top$,
$B_N^\alpha(x) < 0$ if and only if $x < \alpha.\mathrm{toReal} \cdot \log N$. -/
theorem lsBN_neg_iff {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) (x : ℝ) :
    lsBN N α x < 0 ↔ x < α.toReal * Real.log N := by
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  have hN0 : 0 < N := zero_lt_one.trans hN
  obtain ⟨c, hc, hfac⟩ := lsBN_factor_pos N hα1 hα_top x
  have hmul_neg : ∀ y : ℝ, c * y < 0 ↔ y < 0 :=
    fun y ↦ ⟨fun h ↦ neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
  rw [hfac, hmul_neg, sub_neg, ← div_lt_iff₀' hN0, one_div]
  constructor
  · intro hexp_gt
    have hlog : Real.log (N⁻¹) < -x / α.toReal := by
      rw [← Real.exp_log (inv_pos.mpr hN0)] at hexp_gt; exact Real.exp_lt_exp.mp hexp_gt
    rw [Real.log_inv] at hlog; linarith [(lt_div_iff₀ ha0).mp hlog]
  · intro hlt
    have hlog : -Real.log N < -x / α.toReal := by rw [lt_div_iff₀ ha0]; linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_neg, Real.exp_log hN0] at hexp

/-- Zero characterization for $B_N^\alpha$: for $N > 1$ and $1 < \alpha < \top$,
$B_N^\alpha(x) = 0$ if and only if $x = \alpha.\mathrm{toReal} \cdot \log N$. -/
theorem lsBN_eq_zero_iff {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤)
    (x : ℝ) :
    lsBN N α x = 0 ↔ x = α.toReal * Real.log N := by
  rcases lt_trichotomy x (α.toReal * Real.log N) with hlt | heq | hgt
  · have hneg := (lsBN_neg_iff hN hα1 hα_top x).mpr hlt
    exact ⟨fun h ↦ absurd h hneg.ne, fun h ↦ absurd h hlt.ne⟩
  · refine ⟨fun _ ↦ heq, fun _ ↦ ?_⟩
    have hnotpos : ¬0 < lsBN N α x := by rw [lsBN_pos_iff hN hα1 hα_top x]; exact not_lt.mpr heq.le
    have hnotneg : ¬lsBN N α x < 0 := by rw [lsBN_neg_iff hN hα1 hα_top x]; exact not_lt.mpr heq.ge
    linarith
  · have hpos := (lsBN_pos_iff hN hα1 hα_top x).mpr hgt
    exact ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hgt.ne'⟩

/-- As $\alpha \to \top$ in `ℝ≥0∞`, $B_N^\alpha(x)$ converges to $\sigma'(x)(1 - N)$. -/
theorem tendsto_lsBN_top (N x : ℝ) :
    Tendsto (fun α : ℝ≥0∞ ↦ lsBN N α x) (𝓝 ⊤) (𝓝 (deriv Real.sigmoid x * (1 - N))) := by
  have hinv : Tendsto (fun α : ℝ≥0∞ ↦ α⁻¹) (𝓝 ⊤) (𝓝 0) :=
    ENNReal.inv_top ▸ tendsto_inv_iff.2 tendsto_id
  have hq : Tendsto (fun α : ℝ≥0∞ ↦ -α⁻¹.toReal) (𝓝 ⊤) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hinv).neg
  have h1 : Tendsto (fun α : ℝ≥0∞ ↦ Real.sigmoid (-x) ^ (-α⁻¹.toReal)) (𝓝 ⊤) (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (Real.sigmoid_pos (-x)).ne').tendsto.comp hq
  have h2 : Tendsto (fun α : ℝ≥0∞ ↦ Real.sigmoid x ^ (-α⁻¹.toReal)) (𝓝 ⊤) (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (Real.sigmoid_pos x).ne').tendsto.comp hq
  simpa [lsBN_def] using tendsto_const_nhds.mul (h1.sub (tendsto_const_nhds.mul h2))

/-- Upper tail limit: for $1 < \alpha < \top$, $B_N^\alpha(x) \to 0$ as $x \to +\infty$. -/
theorem tendsto_lsBN_atTop (N : ℝ) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) :
    Tendsto (lsBN N α) atTop (𝓝 0) := by
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα1).ne' hα_top.ne
  have ha1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top.ne).mpr hα1
  have hexp_pos : 0 < 1 - α.toReal⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha1)
  have hfun :
      lsBN N α = fun x : ℝ ↦
        Real.sigmoid x * (1 + Real.exp x) ^ (-(1 - α.toReal⁻¹)) *
          (1 - N * Real.exp (-x / α.toReal)) := by
    ext x
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hα_top.ne, lsBN_ofReal_eq_exp_factor N ha0 x, deriv_sigmoid_eq]
    have h1e : 0 < 1 + Real.exp x := by positivity
    have hrpow :
        Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-α.toReal⁻¹) =
          (1 + Real.exp x) ^ (-(1 - α.toReal⁻¹)) := by
      rw [show Real.sigmoid (-x) = (1 + Real.exp x)⁻¹ by rw [Real.sigmoid_def, neg_neg],
        Real.inv_rpow h1e.le, ← Real.rpow_neg h1e.le, neg_neg, ← Real.rpow_neg_one,
        ← Real.rpow_add h1e]
      congr 1; ring
    calc
      Real.sigmoid x * Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-α.toReal⁻¹) *
          (1 - N * Real.exp (-x / α.toReal))
        = Real.sigmoid x * (Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-α.toReal⁻¹)) *
            (1 - N * Real.exp (-x / α.toReal)) := by ring
      _ = _ := by rw [hrpow]
  rw [hfun]
  have hsig_lim : Tendsto Real.sigmoid atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have heq_sig : Real.sigmoid = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ := by
      ext x; rw [Real.sigmoid_def]
    rw [heq_sig]; simpa using h1.inv₀ one_ne_zero
  have hpow_lim : Tendsto (fun x : ℝ ↦ (1 + Real.exp x) ^ (-(1 - α.toReal⁻¹))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp
      (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)
  have htail_lim : Tendsto (fun x : ℝ ↦ 1 - N * Real.exp (-x / α.toReal)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ -x / α.toReal) atTop atBot := by
      simpa [div_eq_mul_inv] using tendsto_neg_atTop_atBot.atBot_mul_const (inv_pos.mpr ha0)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hdiv))
  simpa using (hsig_lim.mul hpow_lim).mul htail_lim

private lemma lsBN_neg_arg {N : ℝ} (hN : N ≠ 0) (α : ℝ≥0∞) (x : ℝ) :
    lsBN N α (-x) = -N * lsBN N⁻¹ α x := by
  rw [lsBN_def, lsBN_def, neg_neg, deriv_sigmoid_eq, deriv_sigmoid_eq, neg_neg]
  have hNN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN
  calc
    Real.sigmoid (-x) * Real.sigmoid x *
        (Real.sigmoid x ^ (-α⁻¹.toReal) - N * Real.sigmoid (-x) ^ (-α⁻¹.toReal))
      = Real.sigmoid x * Real.sigmoid (-x) *
          (-N * Real.sigmoid (-x) ^ (-α⁻¹.toReal) +
            (N * N⁻¹) * Real.sigmoid x ^ (-α⁻¹.toReal)) := by rw [hNN]; ring
    _ = -N * (Real.sigmoid x * Real.sigmoid (-x) *
          (Real.sigmoid (-x) ^ (-α⁻¹.toReal) - N⁻¹ * Real.sigmoid x ^ (-α⁻¹.toReal))) := by ring

/-- Lower tail limit: for $N > 1$ and $1 < \alpha < \top$, $B_N^\alpha(x) \to 0$ as
$x \to -\infty$. -/
theorem tendsto_lsBN_atBot {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) :
    Tendsto (lsBN N α) atBot (𝓝 0) := by
  have hfun : lsBN N α = fun x : ℝ ↦ (-N) * lsBN N⁻¹ α (-x) := by
    ext x; rw [← lsBN_neg_arg (zero_lt_one.trans hN).ne' α (-x), neg_neg]
  rw [hfun]
  simpa using (tendsto_const_nhds (x := -N)).mul
    ((tendsto_lsBN_atTop N⁻¹ hα1 hα_top).comp tendsto_neg_atBot_atTop)

/-- Upper tail limit for $-B_N^\alpha$: for $1 < \alpha < \top$, $-B_N^\alpha(x) \to 0$ as
$x \to +\infty$. -/
theorem tendsto_neg_lsBN_atTop (N : ℝ) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) :
    Tendsto (fun x : ℝ ↦ -lsBN N α x) atTop (𝓝 0) := by
  simpa using (tendsto_lsBN_atTop N hα1 hα_top).neg

/-- Lower tail limit for $-B_N^\alpha$: for $N > 1$ and $1 < \alpha < \top$,
$-B_N^\alpha(x) \to 0$ as $x \to -\infty$. -/
theorem tendsto_neg_lsBN_atBot {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) (hα_top : α < ⊤) :
    Tendsto (fun x : ℝ ↦ -lsBN N α x) atBot (𝓝 0) := by
  simpa using (tendsto_lsBN_atBot hN hα1 hα_top).neg

/-- Non-monotonicity in the quasi-convex regime: for $N > 1$ and $\alpha > 1$ (including
$\alpha = \top$), $B_N^\alpha$ is not monotone on $\mathbb{R}$. -/
theorem not_monotone_lsBN_of_one_lt {N : ℝ} (hN : 1 < N) {α : ℝ≥0∞} (hα1 : 1 < α) :
    ¬Monotone (lsBN N α) := by
  intro hmono
  by_cases htop : α = ⊤
  · subst htop
    have hle : lsBN N ⊤ (-1) ≤ lsBN N ⊤ 0 := hmono (by norm_num : (-1 : ℝ) ≤ 0)
    rw [lsBN_top, lsBN_top, deriv_sigmoid_eq, deriv_sigmoid_eq, neg_neg, neg_zero,
      Real.sigmoid_zero] at hle
    have hsig_gt : (1 : ℝ) / 2 < Real.sigmoid 1 := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_lt (zero_lt_one' ℝ)
    have hsum : Real.sigmoid (-1) + Real.sigmoid 1 = 1 := by rw [Real.sigmoid_neg]; ring
    have hprod_lt : Real.sigmoid (-1) * Real.sigmoid 1 < (1 / 2) * (1 / 2) := by nlinarith
    have h1N : 1 - N < 0 := sub_neg.mpr hN
    nlinarith
  · have hα_top : α < ⊤ := lt_top_iff_ne_top.mpr htop
    let x₀ := α.toReal * Real.log N + 1
    have hx₀_pos : 0 < lsBN N α x₀ :=
      (lsBN_pos_iff hN hα1 hα_top x₀).mpr (by simp [x₀])
    have hev : ∀ᶠ x : ℝ in atTop, lsBN N α x < lsBN N α x₀ :=
      (tendsto_lsBN_atTop N hα1 hα_top).eventually (gt_mem_nhds hx₀_pos)
    obtain ⟨y, hy_lt, hy_ge⟩ := (hev.and (eventually_ge_atTop x₀)).exists
    exact not_lt_of_ge (hmono hy_ge) hy_lt


/-- Factorization of $B_N^a(x)$ for finite $a > 0$ into a positive sigmoid weight and an
exponential threshold factor around $a \log N$. -/
theorem lsBN_ofReal_eq_w_mul {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (x : ℝ) :
    lsBN N (ENNReal.ofReal a) x =
      (Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹)) *
        (1 - Real.exp (-(x - a * Real.log N) / a)) := by
  rw [lsBN_ofReal_eq_exp_factor N ha x, deriv_sigmoid_eq]
  have h1e : 0 < 1 + Real.exp x := by positivity
  have hsig_neg : Real.sigmoid (-x) = (1 + Real.exp x)⁻¹ := by rw [Real.sigmoid_def, neg_neg]
  have hsig_pos : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
    calc
      Real.sigmoid x = Real.sigmoid x * (Real.exp (-x) * Real.exp x) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.sigmoid (-x) * Real.exp x := by rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]
      _ = Real.exp x / (1 + Real.exp x) := by rw [hsig_neg, div_eq_inv_mul]
  have hfac :
      Real.sigmoid x * Real.sigmoid (-x) * Real.sigmoid (-x) ^ (-a⁻¹) =
        Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹) := by
    rw [hsig_pos, hsig_neg, Real.inv_rpow h1e.le, ← Real.rpow_neg h1e.le, neg_neg]
    have hden : (1 + Real.exp x) * (1 + Real.exp x) / (1 + Real.exp x) ^ a⁻¹ =
        (1 + Real.exp x) ^ (2 - a⁻¹) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 + Real.exp x)]
      rw [← Real.rpow_add h1e, ← Real.rpow_sub h1e]; congr 1; ring
    calc
      Real.exp x / (1 + Real.exp x) * (1 + Real.exp x)⁻¹ * (1 + Real.exp x) ^ a⁻¹
        = Real.exp x / ((1 + Real.exp x) * (1 + Real.exp x) / (1 + Real.exp x) ^ a⁻¹) := by
          field_simp [h1e.ne']
      _ = Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹) := by rw [hden]
  have hexp_z : N * Real.exp (-x / a) = Real.exp (-(x - a * Real.log N) / a) := by
    have hN_eq : N = Real.exp (a * Real.log N / a) := by
      have : a * Real.log N / a = Real.log N := by field_simp [ha.ne']
      rw [this, Real.exp_log hN]
    conv_lhs => rw [hN_eq]
    rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
  rw [hfac, hexp_z]

/-- Closed-form logistic formula $B_N^1(x) = (e^x - N) / (1 + e^x)$ at $\alpha = 1$. -/
theorem lsBN_one_eq_exp_div (N x : ℝ) :
    lsBN N 1 x = (Real.exp x - N) / (1 + Real.exp x) := by
  have h1e : 0 < 1 + Real.exp x := by positivity
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hsig_neg : Real.sigmoid (-x) = (1 + Real.exp x)⁻¹ := by rw [Real.sigmoid_def, neg_neg]
  have hsig_pos : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
    calc
      Real.sigmoid x = Real.sigmoid x * (Real.exp (-x) * Real.exp x) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.sigmoid (-x) * Real.exp x := by rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]
      _ = Real.exp x / (1 + Real.exp x) := by rw [hsig_neg, div_eq_inv_mul]
  rw [lsBN_def, inv_one, ENNReal.toReal_one, deriv_sigmoid_eq, hsig_pos, hsig_neg,
    Real.rpow_neg_one, Real.rpow_neg_one, inv_inv]
  field_simp [h1e.ne', hexp_ne]

end BNProperties

/-! ### 21D Experimental Long–Servedio Dataset (Appendix B.1.1) -/

section Dataset21D

/-- The positive-label large-margin example $x = (1, 1, \dots, 1) \in \{-1, +1\}^{21}$ in the
21D Long–Servedio benchmark dataset. -/
noncomputable def ls21LargeMargin : EuclideanSpace ℝ (Fin 21) :=
  WithLp.toLp 2 (fun _ : Fin 21 ↦ 1)

/-- Definitional expansion of `ls21LargeMargin`. -/
theorem ls21LargeMargin_def :
    ls21LargeMargin = WithLp.toLp 2 (fun _ : Fin 21 ↦ 1) := by
  rfl

/-- Coordinate evaluation of `ls21LargeMargin`. -/
@[simp, grind =]
theorem ls21LargeMargin_apply (i : Fin 21) : ls21LargeMargin.ofLp i = 1 := by
  rfl

/-- The positive-label puller example $x \in \{-1, +1\}^{21}$ with $+1$ in the first $11$
coordinates and $-1$ in the last $10$ coordinates. -/
noncomputable def ls21Puller : EuclideanSpace ℝ (Fin 21) :=
  WithLp.toLp 2 (fun i : Fin 21 ↦ if i.val < 11 then 1 else -1)

/-- Definitional expansion of `ls21Puller`. -/
theorem ls21Puller_def :
    ls21Puller = WithLp.toLp 2 (fun i : Fin 21 ↦ if i.val < 11 then 1 else -1) := by
  rfl

/-- Coordinate evaluation of `ls21Puller`. -/
@[simp, grind =]
theorem ls21Puller_apply (i : Fin 21) :
    ls21Puller.ofLp i = if i.val < 11 then 1 else -1 := by
  rfl

/-- Index set of the $\binom{11}{5} \binom{10}{6} = 97020$ penalizer patterns in $\{-1, +1\}^{21}$:
pairs $(S, T)$ of a $5$-element subset $S \subseteq \mathrm{Fin}\,11$ and a $6$-element subset
$T \subseteq \mathrm{Fin}\,10$. -/
def ls21PenalizerIndex : Finset (Finset (Fin 11) × Finset (Fin 10)) :=
  Finset.powersetCard 5 Finset.univ ×ˢ Finset.powersetCard 6 Finset.univ

/-- Definitional expansion of `ls21PenalizerIndex`. -/
theorem ls21PenalizerIndex_def :
    ls21PenalizerIndex =
      Finset.powersetCard 5 Finset.univ ×ˢ Finset.powersetCard 6 Finset.univ := by
  rfl

attribute [irreducible] ls21PenalizerIndex

/-- Exact combinatorial count of the 21D penalizer patterns:
$\binom{11}{5} \cdot \binom{10}{6} = 462 \cdot 210 = 97020$. -/
theorem card_ls21PenalizerIndex :
    ls21PenalizerIndex.card = Nat.choose 11 5 * Nat.choose 10 6 ∧
      ls21PenalizerIndex.card = 97020 := by
  have hcard : ls21PenalizerIndex.card = Nat.choose 11 5 * Nat.choose 10 6 := by
    rw [ls21PenalizerIndex_def, Finset.card_product, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  exact ⟨hcard, by rw [hcard]; decide⟩

/-- The positive-label penalizer pattern in $\{-1, +1\}^{21}$ indexed by $(S, T)$: $+1$ on the
$5$ chosen coordinates in the first $11$ and $6$ chosen coordinates in the last $10$, and $-1$
elsewhere. -/
noncomputable def ls21Penalizer (idx : Finset (Fin 11) × Finset (Fin 10)) :
    EuclideanSpace ℝ (Fin 21) :=
  WithLp.toLp 2 (fun i : Fin 21 ↦
    if i.val < 11 then
      if (⟨i.val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ idx.1 then 1 else -1
    else
      if (⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ∈ idx.2 then 1 else -1)

/-- Definitional expansion of `ls21Penalizer`. -/
theorem ls21Penalizer_def (idx : Finset (Fin 11) × Finset (Fin 10)) :
    ls21Penalizer idx =
      WithLp.toLp 2 (fun i : Fin 21 ↦
        if i.val < 11 then
          if (⟨i.val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ idx.1 then 1 else -1
        else
          if (⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ∈ idx.2 then 1 else -1) := by
  rfl

/-- Coordinate evaluation of `ls21Penalizer`. -/
@[simp, grind =]
theorem ls21Penalizer_apply (idx : Finset (Fin 11) × Finset (Fin 10)) (i : Fin 21) :
    (ls21Penalizer idx).ofLp i =
      if i.val < 11 then
        if (⟨i.val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ idx.1 then 1 else -1
      else
        if (⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ∈ idx.2 then 1 else -1 := by
  rfl

/-- All coordinates of `ls21LargeMargin`, `ls21Puller`, and `ls21Penalizer` lie in $\{-1, +1\}$. -/
theorem ls21_coords_binary (idx : Finset (Fin 11) × Finset (Fin 10)) (i : Fin 21) :
    (ls21LargeMargin.ofLp i = 1 ∨ ls21LargeMargin.ofLp i = -1) ∧
      (ls21Puller.ofLp i = 1 ∨ ls21Puller.ofLp i = -1) ∧
      ((ls21Penalizer idx).ofLp i = 1 ∨ (ls21Penalizer idx).ofLp i = -1) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rw [ls21Puller_apply]
    by_cases h1 : i.val < 11 <;> simp [h1]
  · rw [ls21Penalizer_apply]
    by_cases h1 : i.val < 11
    · by_cases h2 : (⟨i.val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ idx.1 <;> simp [h1, h2]
    · by_cases h2 : (⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ∈ idx.2 <;>
        simp [h1, h2]

/-- The mixture weights $(1/4, 1/4, 1/2)$ over the large-margin, puller, and penalizer components
(and $(1/8, 1/8, 1/4)$ across each of the two equally likely labels $y \in \{-1, +1\}$) sum to $1$.
-/
theorem ls21MixtureProbSum :
    (1 : ℝ) / 4 + 1 / 4 + 1 / 2 = 1 ∧
      2 * ((1 : ℝ) / 8 + 1 / 8 +
        (ls21PenalizerIndex.card : ℝ) * (1 / (4 * ls21PenalizerIndex.card))) = 1 := by
  refine ⟨by norm_num, ?_⟩
  have hcard : (ls21PenalizerIndex.card : ℝ) ≠ 0 := by rw [card_ls21PenalizerIndex.2]; norm_num
  field_simp [hcard]; norm_num

/-- Uniform majority vote score $\sum_{i=1}^{21} x_i$ on $\mathbb{R}^{21}$. -/
noncomputable def ls21MajorityScore (x : EuclideanSpace ℝ (Fin 21)) : ℝ :=
  ∑ i : Fin 21, x.ofLp i

/-- Definitional expansion of `ls21MajorityScore`. -/
theorem ls21MajorityScore_def (x : EuclideanSpace ℝ (Fin 21)) :
    ls21MajorityScore x = ∑ i : Fin 21, x.ofLp i := by
  rfl

private lemma sum_fin21_split (f : Fin 21 → ℝ) :
    ∑ i : Fin 21, f i =
      ∑ j : Fin 11, f (Fin.castAdd 10 j) + ∑ k : Fin 10, f (Fin.natAdd 11 k) := by
  change ∑ i : Fin (11 + 10), f i = _
  rw [Fin.sum_univ_add]

private lemma sum_ite_mem_sign (n : ℕ) (S : Finset (Fin n)) :
    ∑ j : Fin n, (if j ∈ S then (1 : ℝ) else -1) = 2 * (S.card : ℝ) - n := by
  have hterm : ∀ j : Fin n,
      (if j ∈ S then (1 : ℝ) else -1) = (if j ∈ S then (2 : ℝ) else 0) - 1 := by
    intro j; split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma ls21MajorityScore_puller : ls21MajorityScore ls21Puller = 1 := by
  rw [ls21MajorityScore_def, sum_fin21_split]
  have h1 : ∑ j : Fin 11, ls21Puller.ofLp (Fin.castAdd 10 j) = 11 := by
    have hterm : ∀ j : Fin 11, ls21Puller.ofLp (Fin.castAdd 10 j) = 1 := fun j ↦ by
      simp [ls21Puller_apply, j.isLt]
    simp_rw [hterm]; simp
  have h2 : ∑ k : Fin 10, ls21Puller.ofLp (Fin.natAdd 11 k) = -10 := by
    have hterm : ∀ k : Fin 10, ls21Puller.ofLp (Fin.natAdd 11 k) = -1 := fun k ↦ by
      simp [ls21Puller_apply]
    simp_rw [hterm]; simp
  rw [h1, h2]; norm_num

private lemma ls21MajorityScore_penalizer {idx : Finset (Fin 11) × Finset (Fin 10)}
    (hidx : idx ∈ ls21PenalizerIndex) : ls21MajorityScore (ls21Penalizer idx) = 1 := by
  rw [ls21PenalizerIndex_def, Finset.mem_product, Finset.mem_powersetCard,
    Finset.mem_powersetCard] at hidx
  rw [ls21MajorityScore_def, sum_fin21_split]
  have h1 : ∑ j : Fin 11, (ls21Penalizer idx).ofLp (Fin.castAdd 10 j) =
      ∑ j : Fin 11, (if j ∈ idx.1 then (1 : ℝ) else -1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (Fin.castAdd 10 j).val < 11 := j.isLt
    have hj : (⟨(Fin.castAdd 10 j).val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [ls21Penalizer_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hj]
  have h2 : ∑ k : Fin 10, (ls21Penalizer idx).ofLp (Fin.natAdd 11 k) =
      ∑ k : Fin 10, (if k ∈ idx.2 then (1 : ℝ) else -1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hge : ¬(Fin.natAdd 11 k).val < 11 := by simp
    have hk : (⟨((Fin.natAdd 11 k).val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = k :=
      Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
    rw [ls21Penalizer_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hge, hk]
  rw [h1, h2, sum_ite_mem_sign 11 idx.1, sum_ite_mem_sign 10 idx.2, hidx.1.2, hidx.2.2]
  norm_num

/-- The uniform majority classifier achieves margin $21 \ge 1$ on `ls21LargeMargin`, margin
$1 \ge 1$ on `ls21Puller`, and margin $1 \ge 1$ on every penalizer pattern in
`ls21PenalizerIndex`. -/
theorem ls21MajorityScore_positive_margin :
    ls21MajorityScore ls21LargeMargin = 21 ∧
      ls21MajorityScore ls21Puller = 1 ∧
      (∀ idx ∈ ls21PenalizerIndex, ls21MajorityScore (ls21Penalizer idx) = 1) :=
  ⟨by rw [ls21MajorityScore_def]; simp [ls21LargeMargin_apply],
    ls21MajorityScore_puller, fun _ hidx ↦ ls21MajorityScore_penalizer hidx⟩

/-- Expected label-feature correlation $\mathbb{E}[y \cdot x_i]$ of the $i$-th coordinate stump on
the 21D Long–Servedio distribution (by symmetry of $y \in \{-1, +1\}$ with $x \mapsto -x$ when
$y = -1$, $y \cdot x_i$ has identical distribution to the positive-label feature $x_i^+$). -/
noncomputable def ls21StumpCorrelation (i : Fin 21) : ℝ :=
  (1 / 4) * ls21LargeMargin.ofLp i +
    (1 / 4) * ls21Puller.ofLp i +
    (1 / (2 * (ls21PenalizerIndex.card : ℝ))) *
      ∑ idx ∈ ls21PenalizerIndex, (ls21Penalizer idx).ofLp i

/-- Definitional expansion of `ls21StumpCorrelation`. -/
theorem ls21StumpCorrelation_def (i : Fin 21) :
    ls21StumpCorrelation i =
      (1 / 4) * ls21LargeMargin.ofLp i +
        (1 / 4) * ls21Puller.ofLp i +
        (1 / (2 * (ls21PenalizerIndex.card : ℝ))) *
          ∑ idx ∈ ls21PenalizerIndex, (ls21Penalizer idx).ofLp i := by
  rfl

private lemma sum_powersetCard_mem_sign (n k : ℕ) [NeZero n] (j : Fin n) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (if j ∈ S then (1 : ℝ) else -1) =
        (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) / n := by
  let f : Fin n → ℝ := fun x ↦
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (if x ∈ S then (1 : ℝ) else -1)
  have hf_const : ∀ x : Fin n, f x = f 0 := by
    intro x
    let e := Equiv.swap (0 : Fin n) x
    let emb : Finset (Fin n) ↪ Finset (Fin n) :=
      ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
    have hmap :
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).map emb =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S
      rw [Finset.mem_map]
      refine ⟨?_, fun hS ↦ ⟨S.map e.symm.toEmbedding, ?_, ?_⟩⟩
      · rintro ⟨T, hT, rfl⟩
        rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hT.2⟩
      · rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hS.2⟩
      · ext y
        change y ∈ (S.map e.symm.toEmbedding).map e.toEmbedding ↔ y ∈ S
        rw [Finset.mem_map]
        refine ⟨?_, fun hy ↦ ⟨e.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
        rintro ⟨z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        change e (e.symm w) ∈ S
        rwa [e.apply_symm_apply]
    have hmem : ∀ S : Finset (Fin n), x ∈ emb S ↔ 0 ∈ S := by
      intro S
      change x ∈ S.map e.toEmbedding ↔ 0 ∈ S
      have h0 : x = e 0 := (Equiv.swap_apply_left (0 : Fin n) x).symm
      conv_lhs => rw [h0]
      exact Finset.mem_map' e.toEmbedding
    dsimp only [f]
    conv_lhs => rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [hmem S]
  have hsum_all : ∑ x : Fin n, f x = (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) := by
    dsimp only [f]; rw [Finset.sum_comm]
    have hinner : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ x : Fin n, (if x ∈ S then (1 : ℝ) else -1) = 2 * (k : ℝ) - n := by
      intro S hS; rw [Finset.mem_powersetCard] at hS
      rw [sum_ite_mem_sign n S, hS.2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmul : (n : ℝ) * f 0 = (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) := by
    have : ∑ x : Fin n, f x = (n : ℝ) * f 0 := by
      rw [Finset.sum_congr rfl fun x _ ↦ hf_const x, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  change f j = _; rw [hf_const j, eq_div_iff hn_pos.ne', mul_comm]; exact hmul

private lemma sum_product_const_left {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α × β → ℝ) (f : α → ℝ) (h : ∀ a ∈ s, ∀ b ∈ t, g (a, b) = f a) :
    ∑ p ∈ s ×ˢ t, g p = (t.card : ℝ) * ∑ a ∈ s, f a := by
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_congr rfl (h a ha), Finset.sum_const, nsmul_eq_mul]

private lemma sum_product_const_right {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α × β → ℝ) (f : β → ℝ) (h : ∀ a ∈ s, ∀ b ∈ t, g (a, b) = f b) :
    ∑ p ∈ s ×ˢ t, g p = (s.card : ℝ) * ∑ b ∈ t, f b := by
  rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ h a ha b hb, Finset.sum_const, nsmul_eq_mul]

/-- Exact evaluation and strict positivity of every coordinate stump's correlation on the 21D
Long–Servedio dataset: $\mathbb{E}[y x_i] = 5/11 > 0$ for the first $11$ coordinates and
$\mathbb{E}[y x_i] = 1/10 > 0$ for the last $10$ coordinates. -/
theorem ls21StumpCorrelation_eq (i : Fin 21) :
    ls21StumpCorrelation i = if i.val < 11 then 5 / 11 else 1 / 10 := by
  rw [ls21StumpCorrelation_def, ls21LargeMargin_apply, ls21Puller_apply]
  have hcard_eq :
      (ls21PenalizerIndex.card : ℝ) = (Nat.choose 11 5 : ℝ) * (Nat.choose 10 6 : ℝ) := by
    exact_mod_cast card_ls21PenalizerIndex.1
  have hc1 : (Nat.choose 11 5 : ℝ) ≠ 0 := by exact_mod_cast (by decide : Nat.choose 11 5 ≠ 0)
  have hc2 : (Nat.choose 10 6 : ℝ) ≠ 0 := by exact_mod_cast (by decide : Nat.choose 10 6 ≠ 0)
  by_cases hi : i.val < 11
  · simp only [hi, ↓reduceIte]
    have hsum_idx :
        ∑ idx ∈ ls21PenalizerIndex, (ls21Penalizer idx).ofLp i =
          (Nat.choose 10 6 : ℝ) *
            ∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 11)),
              (if (⟨i.val % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) ∈ S then (1 : ℝ) else -1) := by
      rw [ls21PenalizerIndex_def]
      have hcard6 : ((Finset.powersetCard 6 (Finset.univ : Finset (Fin 10))).card : ℝ) =
          (Nat.choose 10 6 : ℝ) := by simp
      rw [← hcard6]
      refine sum_product_const_left _ _ _ _ fun S _ T _ ↦ ?_
      simp [ls21Penalizer_apply, hi]
    rw [hsum_idx, sum_powersetCard_mem_sign 11 5 ⟨i.val % 11, Nat.mod_lt _ (by decide)⟩, hcard_eq]
    push_cast; field_simp [hc1, hc2]; ring
  · simp only [hi, ↓reduceIte]
    have hsum_idx :
        ∑ idx ∈ ls21PenalizerIndex, (ls21Penalizer idx).ofLp i =
          (Nat.choose 11 5 : ℝ) *
            ∑ T ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 10)),
              (if (⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ∈ T then
                (1 : ℝ) else -1) := by
      rw [ls21PenalizerIndex_def]
      have hcard5 : ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 11))).card : ℝ) =
          (Nat.choose 11 5 : ℝ) := by simp
      rw [← hcard5]
      refine sum_product_const_right _ _ _ _ fun S _ T _ ↦ ?_
      simp [ls21Penalizer_apply, hi]
    rw [hsum_idx, sum_powersetCard_mem_sign 10 6 ⟨(i.val - 11) % 10, Nat.mod_lt _ (by decide)⟩,
      hcard_eq]
    push_cast; field_simp [hc1, hc2]; ring

/-- Every coordinate stump has strictly positive clean label correlation on the 21D
Long–Servedio dataset. -/
theorem ls21StumpCorrelation_pos (i : Fin 21) : 0 < ls21StumpCorrelation i := by
  rw [ls21StumpCorrelation_eq]
  split_ifs <;> norm_num

end Dataset21D

end Papers.arxiv_2302_09114
