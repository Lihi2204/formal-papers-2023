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

public import Papers.arxiv_2311_17781.SelfCorrectionThresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Correction Theorems and Concrete Witnesses (`arXiv:2311.17781v1`)

This module proves the main one-step label-propagation self-correction theorems on homophilous
$d$-regular graphs (in expected-matrix, i.i.d. random-prediction expectation, and deterministic
neighbor-balanced formulations), the single-node ($\epsilon = 0$) self-correction corollary,
concrete multi-class ($|\mathcal{Y}| = 3$) non-vacuity witnesses, and sharp boundary/placement
counterexamples from Yong-Min Shin and Won-Yong Shin, *Propagate & Distill: Towards Effective Graph
Learners Using Propagation-Embracing MLPs* (`arXiv:2311.17781v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error_strict`,
  `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error_expected_strict`,
  `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error_discrete_strict`,
  `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error`,
  `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error_expected`,
  `Papers.arxiv_2311_17781.theorem_smoothing_correction_with_error_discrete`:
  imperfect-teacher ($\epsilon \in (0, 1)$) self-correction under strict and closed-interval bounds
  on `q`, in expected-row, i.i.d. product-distribution expectation, and deterministic
  neighbor-balanced realizations.
* `Papers.arxiv_2311_17781.corollary_appendix_strict`,
  `Papers.arxiv_2311_17781.corollary_appendix`:
  single-node ($\epsilon = 0$) self-correction under strict and closed-interval bounds on `q`.
* `Papers.arxiv_2311_17781.benchmarkHomophilousGraph`,
  `Papers.arxiv_2311_17781.benchmarkUnitHomophilyGraph`,
  `Papers.arxiv_2311_17781.benchmarkUnitHomophilyDiscreteGraph`,
  `Papers.arxiv_2311_17781.benchmarkDiscreteGraph`:
  concrete 3-class regular simple graphs instantiating all structural hypotheses and exhibiting
  left-endpoint ties (`corollary_appendix_left_endpoint_tie`,
  `corollary_appendix_left_endpoint_tie_of_homophily_one`,
  `theorem_smoothing_correction_left_endpoint_tie`,
  `theorem_smoothing_correction_discrete_left_endpoint_tie`) as well as adversarial deterministic
  error concentration (`theorem_smoothing_correction_adversarial_global_error`).

## Source correspondence

* Appendix H, lines 789–985 of `main.tex`:
  * Theorem H.1 and Equation (8)
    (`\label{equation:smoothingcorrectionwitherror}`, lines 789–797, 919–945):
    `theorem_smoothing_correction_with_error_strict`,
    `theorem_smoothing_correction_with_error_expected_strict`,
    `theorem_smoothing_correction_with_error_discrete_strict`,
    `theorem_smoothing_correction_with_error`,
    `theorem_smoothing_correction_with_error_expected`,
    `theorem_smoothing_correction_with_error_discrete`,
    `theorem_smoothing_correction_left_endpoint_tie`,
    `theorem_smoothing_correction_discrete_left_endpoint_tie`,
    `theorem_smoothing_correction_adversarial_global_error`.
  * Corollary H.2 and Equation (20) (lines 954–985):
    `corollary_appendix_strict`, `corollary_appendix`, `corollary_appendix_left_endpoint_tie`,
    `corollary_appendix_left_endpoint_tie_of_homophily_one`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on closed-interval left-endpoint
ties in Equations (8) and (20) (`theorem_smoothing_correction_left_endpoint_tie`,
`theorem_smoothing_correction_discrete_left_endpoint_tie`, `corollary_appendix_left_endpoint_tie`,
`corollary_appendix_left_endpoint_tie_of_homophily_one`) and expected vs. deterministic neighbor
errors in Theorem H.1 (`theorem_smoothing_correction_adversarial_global_error`).
-/

public section

namespace Papers.arxiv_2311_17781

open Finset Matrix SimpleGraph

/-! ### 1. Main Self-Correction Theorems and Single-Node Corollary -/

private theorem one_lt_card_real {Y : Type*} [Fintype Y] (hY : 2 ≤ Fintype.card Y) :
    (1 : ℝ) < (Fintype.card Y : ℝ) := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  linarith

private theorem betaPrimeQ_le_betaQ_of_le {γ K h p q : ℝ} (hK : 1 < K) (hγ₁ : γ < 1)
    (hq : 1 / K - (γ / (1 - γ)) * correctionConstExact K h p ≤ q) :
    betaPrimeQ γ K h p q ≤ betaQ γ K h p q := by
  rw [← sub_nonneg, betaQ_sub_betaPrimeQ_eq γ K h p q (by linarith) (by linarith)]
  refine mul_nonneg (div_nonneg (by linarith) (by linarith)) ?_
  have hdiv : -(γ * correctionConstExact K h p) / (1 - γ) ≤ q - 1 / K := by
    linarith [show -(γ * correctionConstExact K h p) / (1 - γ) =
      -(γ / (1 - γ)) * correctionConstExact K h p by ring]
  rw [div_le_iff₀ (by linarith : 0 < 1 - γ)] at hdiv; linarith

private theorem betaPrimeQEps_le_betaQEps_of_le {γ K h p q ε : ℝ} (hK : 1 < K) (hγ₁ : γ < 1)
    (hq : 1 / K - (γ / (1 - γ)) * ((1 - K * ε / (K - 1)) * correctionConstExact K h p) ≤ q) :
    betaPrimeQEps γ K h p q ε ≤ betaQEps γ K h p q ε := by
  rw [← sub_nonneg, betaQEps_sub_betaPrimeQEps_eq γ K h p q ε (by linarith) (by linarith)]
  refine mul_nonneg (div_nonneg (by linarith) (by linarith)) ?_
  have hdiv :
      -(γ * ((1 - K * ε / (K - 1)) * correctionConstExact K h p)) / (1 - γ) ≤ q - 1 / K := by
    linarith [show -(γ * ((1 - K * ε / (K - 1)) * correctionConstExact K h p)) / (1 - γ) =
      -(γ / (1 - γ)) * ((1 - K * ε / (K - 1)) * correctionConstExact K h p) by ring]
  rw [div_le_iff₀ (by linarith : 0 < 1 - γ)] at hdiv; linarith

section MainTheorems

variable {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
  {G : SimpleGraph V} [DecidableRel G.Adj] {y : V → Y} {d : ℕ} {h γ p q : ℝ}

/-- Strict-threshold self-correction with imperfect teacher predictions: if
`1 / |Y| - (γ / (1 - γ)) (C - b(ε)) < q < 1 / |Y|`, then after one step of symmetrically normalized
label propagation on `epsPerturbedTeacherMatrix`, vertex `v_star` achieves a strictly larger score
on its ground-truth class `y v_star` than on any other class `c ≠ y v_star`. -/
theorem theorem_smoothing_correction_with_error_strict {ε : ℝ}
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq₁ : q < 1 / (Fintype.card Y : ℝ))
    (hq₀ : 1 / (Fintype.card Y : ℝ) -
      (γ / (1 - γ)) *
        (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε) < q)
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (epsPerturbedTeacherMatrix y v_star p q ε) v_star c <
      pndStep γ G.symNormAdjMatrix
        (epsPerturbedTeacherMatrix y v_star p q ε) v_star (y v_star) := by
  have : Nonempty V := ⟨v_star⟩
  have hK : (1 : ℝ) < (Fintype.card Y : ℝ) := one_lt_card_real hY
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  have hC_pos : 0 ≤ correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε :=
    le_of_lt (pos_of_mul_pos_right (by linarith) (le_of_lt hγ_ratio))
  have hle := correctionConst_sub_errorPenalty_le_exact hK (hg.homophily_nonneg hd)
    (hg.homophily_le_one hd) hp₀ hp₁ (le_of_lt hε₀) hε₁ hC_pos
  rw [gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε c,
    gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε (y v_star)]
  simp only [hc, ↓reduceIte]
  exact (betaQEps_gt_betaPrimeQEps_iff hK hγ₁).mpr
    (by linarith [mul_le_mul_of_nonneg_left hle (le_of_lt hγ_ratio)])

/-- Expected-value self-correction over the i.i.d. uniform teacher error distribution
`corruptedLabelWeight` (whose expected number of misclassified vertices outside `v_star` equals
`ε (|V| - 1)`): if `1 / |Y| - (γ / (1 - γ)) (C - b(ε)) < q < 1 / |Y|`, then the expected propagated
score of `v_star` on `y v_star` strictly exceeds that on every class `c ≠ y v_star`. -/
theorem theorem_smoothing_correction_with_error_expected_strict {ε : ℝ}
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq₁ : q < 1 / (Fintype.card Y : ℝ))
    (hq₀ : 1 / (Fintype.card Y : ℝ) -
      (γ / (1 - γ)) *
        (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε) < q)
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    (∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c) <
      ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        pndStep γ G.symNormAdjMatrix
          (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star) := by
  rw [expected_pndStep_discreteTeacherMatrix_eq G.symNormAdjMatrix y v_star γ p q ε hY v_star c,
    expected_pndStep_discreteTeacherMatrix_eq G.symNormAdjMatrix y v_star γ p q ε hY v_star
      (y v_star)]
  exact theorem_smoothing_correction_with_error_strict hg hd hY hp₀ hp₁ hγ₀ hγ₁ hε₀ hε₁
    hq₁ hq₀ v_star hc

/-- Discrete neighbor-error self-correction: under `IsUniformNeighborError`, if
`1 / |Y| - (γ / (1 - γ)) (C - b(ε)) < q < 1 / |Y|`, then one step of symmetrically normalized label
propagation on `discreteTeacherMatrix` gives `v_star` a strictly higher score on `y v_star` than on
any class `c ≠ y v_star`. -/
theorem theorem_smoothing_correction_with_error_discrete_strict {y_hat : V → Y} {ε : ℝ} {v_star : V}
    (hg : IsHomophilousRegularGraph G y d h)
    (herr : IsUniformNeighborError G y y_hat v_star d h ε)
    (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq₁ : q < 1 / (Fintype.card Y : ℝ))
    (hq₀ : 1 / (Fintype.card Y : ℝ) -
      (γ / (1 - γ)) *
        (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε) < q)
    {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c <
      pndStep γ G.symNormAdjMatrix
        (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star) := by
  rw [gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply hg herr hd hY γ p q c,
    gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply hg herr hd hY γ p q (y v_star),
    ← gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε c,
    ← gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε (y v_star)]
  exact theorem_smoothing_correction_with_error_strict hg hd hY hp₀ hp₁ hγ₀ hγ₁ hε₀ hε₁
    hq₁ hq₀ v_star hc

/-- Closed-interval self-correction with imperfect teacher predictions: for every `q` in
`[max(0, 1 / |Y| - (γ / (1 - γ)) (C - b(ε))), 1 / |Y|]`, the propagated score of `v_star` on
`y v_star` is at least its score on every class `c ≠ y v_star`, and strictly greater whenever
`h < 1 ∨ p < 1`. -/
theorem theorem_smoothing_correction_with_error {ε : ℝ}
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq : q ∈ Set.Icc
      (max 0 (1 / (Fintype.card Y : ℝ) -
        (γ / (1 - γ)) *
          (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε)))
      (1 / (Fintype.card Y : ℝ)))
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (epsPerturbedTeacherMatrix y v_star p q ε) v_star c ≤
      pndStep γ G.symNormAdjMatrix (epsPerturbedTeacherMatrix y v_star p q ε) v_star (y v_star) ∧
      ((h < 1 ∨ p < 1) →
        pndStep γ G.symNormAdjMatrix (epsPerturbedTeacherMatrix y v_star p q ε) v_star c <
          pndStep γ G.symNormAdjMatrix
            (epsPerturbedTeacherMatrix y v_star p q ε) v_star (y v_star)) := by
  have : Nonempty V := ⟨v_star⟩
  have hh₀ : 0 ≤ h := hg.homophily_nonneg hd
  have hh₁ : h ≤ 1 := hg.homophily_le_one hd
  have hK : (1 : ℝ) < (Fintype.card Y : ℝ) := one_lt_card_real hY
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  have hq_low := le_trans (le_max_right 0 _) hq.1
  have hC_pos : 0 ≤ correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε :=
    nonneg_of_mul_nonneg_right (by linarith [hq.2]) hγ_ratio
  rw [gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε c,
    gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε (y v_star)]
  simp only [hc, ↓reduceIte]; constructor
  · have hle := correctionConst_sub_errorPenalty_le_exact hK hh₀ hh₁ hp₀ hp₁
      (le_of_lt hε₀) hε₁ hC_pos
    exact betaPrimeQEps_le_betaQEps_of_le hK hγ₁
      (by linarith [mul_le_mul_of_nonneg_left hle (le_of_lt hγ_ratio)])
  · intro hlt_hp
    have hlt := correctionConst_sub_errorPenalty_lt_exact hK hh₀ hh₁ hp₀ hp₁
      hε₀ hε₁ hlt_hp hC_pos
    exact (betaQEps_gt_betaPrimeQEps_iff hK hγ₁).mpr
      (by linarith [mul_lt_mul_of_pos_left hlt hγ_ratio])

/-- Closed-interval self-correction in expectation over the i.i.d. uniform teacher error
distribution `corruptedLabelWeight`: for every `q` in
`[max(0, 1 / |Y| - (γ / (1 - γ)) (C - b(ε))), 1 / |Y|]`, the expected propagated score of `v_star`
on `y v_star` is at least its expected score on every class `c ≠ y v_star`, and strictly greater
whenever `h < 1 ∨ p < 1`. -/
theorem theorem_smoothing_correction_with_error_expected {ε : ℝ}
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq : q ∈ Set.Icc
      (max 0 (1 / (Fintype.card Y : ℝ) -
        (γ / (1 - γ)) *
          (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε)))
      (1 / (Fintype.card Y : ℝ)))
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    (∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c) ≤
      (∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        pndStep γ G.symNormAdjMatrix
          (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star)) ∧
      ((h < 1 ∨ p < 1) →
        (∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
          pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c) <
        ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
          pndStep γ G.symNormAdjMatrix
            (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star)) := by
  rw [expected_pndStep_discreteTeacherMatrix_eq G.symNormAdjMatrix y v_star γ p q ε hY v_star c,
    expected_pndStep_discreteTeacherMatrix_eq G.symNormAdjMatrix y v_star γ p q ε hY v_star
      (y v_star)]
  exact theorem_smoothing_correction_with_error hg hd hY hp₀ hp₁ hγ₀ hγ₁ hε₀ hε₁ hq v_star hc

/-- Discrete closed-interval self-correction under `IsUniformNeighborError`: for every `q` in
`[max(0, 1 / |Y| - (γ / (1 - γ)) (C - b(ε))), 1 / |Y|]`, the propagated score of `v_star` on
`y v_star` is at least its score on every class `c ≠ y v_star`, and strictly greater whenever
`h < 1 ∨ p < 1`. -/
theorem theorem_smoothing_correction_with_error_discrete {y_hat : V → Y} {ε : ℝ} {v_star : V}
    (hg : IsHomophilousRegularGraph G y d h)
    (herr : IsUniformNeighborError G y y_hat v_star d h ε)
    (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hq : q ∈ Set.Icc
      (max 0 (1 / (Fintype.card Y : ℝ) -
        (γ / (1 - γ)) *
          (correctionConst (Fintype.card Y) h p - errorPenalty (Fintype.card Y) h p ε)))
      (1 / (Fintype.card Y : ℝ)))
    {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c ≤
      pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star) ∧
      ((h < 1 ∨ p < 1) →
        pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c <
          pndStep γ G.symNormAdjMatrix
            (discreteTeacherMatrix y y_hat v_star p q) v_star (y v_star)) := by
  rw [gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply hg herr hd hY γ p q c,
    gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply hg herr hd hY γ p q (y v_star),
    ← gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε c,
    ← gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε (y v_star)]
  exact theorem_smoothing_correction_with_error hg hd hY hp₀ hp₁ hγ₀ hγ₁ hε₀ hε₁ hq v_star hc

/-- Single-node ($\epsilon = 0$) strict-threshold self-correction: if
`1 / |Y| - (γ / (1 - γ)) C < q`, then after one step of symmetrically normalized label propagation
on `singleNodePerturbedTeacherMatrix`, vertex `v_star` achieves a strictly larger score on
`y v_star` than on any class `c ≠ y v_star`. -/
theorem corollary_appendix_strict
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d)
    (hY : 2 ≤ Fintype.card Y) (hp₁ : p ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hq₀ : 1 / (Fintype.card Y : ℝ) - (γ / (1 - γ)) * correctionConst (Fintype.card Y) h p < q)
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (singleNodePerturbedTeacherMatrix y v_star p q) v_star c <
      pndStep γ G.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix y v_star p q) v_star (y v_star) := by
  have : Nonempty V := ⟨v_star⟩
  have hK : (1 : ℝ) < (Fintype.card Y : ℝ) := one_lt_card_real hY
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  rw [gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply hg hd hY v_star γ p q c,
    gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply hg hd hY v_star γ p q
      (y v_star)]
  simp only [hc, ↓reduceIte]
  exact (betaQ_gt_betaPrimeQ_iff hK hγ₁).mpr (by
    linarith [mul_le_mul_of_nonneg_left
      (correctionConst_le_exact hK (hg.homophily_le_one hd) hp₁) (le_of_lt hγ_ratio)])

/-- Single-node ($\epsilon = 0$) closed-interval self-correction: for every `q` in
`[max(0, 1 / |Y| - (γ / (1 - γ)) C), 1 / |Y|]`, the propagated score of `v_star` on `y v_star` is
at least its score on every class `c ≠ y v_star`, and strictly greater whenever `h < 1` and
`p < 1`. -/
theorem corollary_appendix
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d)
    (hY : 2 ≤ Fintype.card Y) (hp₁ : p ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hq : q ∈ Set.Icc
      (max 0 (1 / (Fintype.card Y : ℝ) - (γ / (1 - γ)) * correctionConst (Fintype.card Y) h p))
      (1 / (Fintype.card Y : ℝ)))
    (v_star : V) {c : Y} (hc : c ≠ y v_star) :
    pndStep γ G.symNormAdjMatrix (singleNodePerturbedTeacherMatrix y v_star p q) v_star c ≤
      pndStep γ G.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix y v_star p q) v_star (y v_star) ∧
      (h < 1 → p < 1 →
        pndStep γ G.symNormAdjMatrix (singleNodePerturbedTeacherMatrix y v_star p q) v_star c <
          pndStep γ G.symNormAdjMatrix
            (singleNodePerturbedTeacherMatrix y v_star p q) v_star (y v_star)) := by
  have : Nonempty V := ⟨v_star⟩
  have hK : (1 : ℝ) < (Fintype.card Y : ℝ) := one_lt_card_real hY
  have hγ_ratio : 0 < γ / (1 - γ) := div_pos hγ₀ (by linarith)
  have hq_low := le_trans (le_max_right 0 _) hq.1
  rw [gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply hg hd hY v_star γ p q c,
    gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply hg hd hY v_star γ p q
      (y v_star)]
  simp only [hc, ↓reduceIte]; constructor
  · exact betaPrimeQ_le_betaQ_of_le hK hγ₁ (by
      linarith [mul_le_mul_of_nonneg_left
        (correctionConst_le_exact hK (hg.homophily_le_one hd) hp₁) (le_of_lt hγ_ratio)])
  · intro hh_lt hp_lt
    exact (betaQ_gt_betaPrimeQ_iff hK hγ₁).mpr (by
      linarith [mul_lt_mul_of_pos_left (correctionConst_lt_exact hK hh_lt hp_lt) hγ_ratio])

end MainTheorems

/-! ### 2. Concrete Multi-Class Witnesses and Counterexamples -/

/-- Concrete 12-vertex, 3-class, 5-regular simple graph with homophily `h = 3 / 5`, having
within-class `K₄` edges plus matching-index cross-class edges. -/
def benchmarkHomophilousGraph : SimpleGraph (Fin 3 × Fin 4) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨by rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inl ⟨h1.symm, h2.symm⟩;
    exact Or.inr ⟨h1.symm, h2.symm⟩]⟩
  loopless := ⟨by rintro v (⟨_, h2⟩ | ⟨h1, _⟩) <;> exact absurd rfl ‹_›⟩

/-- Decidability of adjacency in `benchmarkHomophilousGraph`. -/
instance instDecidableRelBenchmarkHomophilousGraphAdj :
    DecidableRel benchmarkHomophilousGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)))

/-- `benchmarkHomophilousGraph` satisfies `IsHomophilousRegularGraph` (`d = 5`, `h = 3 / 5`). -/
theorem isHomophilousRegularGraph_benchmarkHomophilousGraph :
    IsHomophilousRegularGraph benchmarkHomophilousGraph Prod.fst 5 (3 / 5 : ℝ) where
  isRegular := by intro v; revert v; decide
  card_same_label v := by
    have hcard :
        ((benchmarkHomophilousGraph.neighborFinset v).filter (fun u ↦ u.1 = v.1)).card = 3 := by
      revert v; decide
    rw [hcard]; norm_num
  card_other_label v c hc := by
    have hcard :
        ((benchmarkHomophilousGraph.neighborFinset v).filter (fun u ↦ u.1 = c)).card = 1 := by
      revert v c hc; decide
    rw [hcard, Fintype.card_fin]; norm_num

/-- All three classes in `Fin 3` are inhabited by vertices of `benchmarkHomophilousGraph`. -/
theorem surjective_benchmarkHomophilousLabel :
    Function.Surjective (Prod.fst : Fin 3 × Fin 4 → Fin 3) := fun c ↦ ⟨(c, 0), rfl⟩

/-- Concrete instantiation of `theorem_smoothing_correction_with_error_strict` on
`benchmarkHomophilousGraph` (`|Y| = 3`, `d = 5`, `h = 3 / 5`, `p = 4 / 5`, `γ = 4 / 5`,
`ε = 1 / 10`, `q = 1 / 5 < 1 / 3`). -/
theorem benchmarkHomophilousGraph_self_correction_with_error
    (v_star : Fin 3 × Fin 4) {c : Fin 3} (hc : c ≠ v_star.1) :
    pndStep (4 / 5 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
        (epsPerturbedTeacherMatrix Prod.fst v_star (4 / 5) (1 / 5) (1 / 10)) v_star c <
      pndStep (4 / 5 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
        (epsPerturbedTeacherMatrix Prod.fst v_star (4 / 5) (1 / 5) (1 / 10)) v_star v_star.1 := by
  refine theorem_smoothing_correction_with_error_strict
    isHomophilousRegularGraph_benchmarkHomophilousGraph (by decide) (by decide)
    (by rw [Fintype.card_fin]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [Fintype.card_fin]; norm_num) ?_ v_star hc
  rw [Fintype.card_fin, errorPenalty_def, correctionConst_def]; norm_num

/-- Concrete instantiation of `corollary_appendix_strict` on `benchmarkHomophilousGraph`
`(|Y| = 3, d = 5, h = 3 / 5, p = 4 / 5, γ = 4 / 5, q = 1 / 5 < 1 / 3)`. -/
theorem benchmarkHomophilousGraph_self_correction_single_node
    (v_star : Fin 3 × Fin 4) {c : Fin 3} (hc : c ≠ v_star.1) :
    pndStep (4 / 5 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix Prod.fst v_star (4 / 5) (1 / 5)) v_star c <
      pndStep (4 / 5 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix Prod.fst v_star (4 / 5) (1 / 5)) v_star v_star.1 := by
  refine corollary_appendix_strict isHomophilousRegularGraph_benchmarkHomophilousGraph
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) ?_ v_star hc
  rw [Fintype.card_fin, correctionConst_def]; norm_num

/-- Left-endpoint tie on `benchmarkHomophilousGraph` for the single-node ($\epsilon = 0$) closed
interval: at `p = 1`, `γ = 1 / 2`, and `q = 1 / 15`, `q` equals the closed interval's left endpoint,
yet every class receives score `1 / 3`, precluding strict dominance. -/
theorem corollary_appendix_left_endpoint_tie (v_star : Fin 3 × Fin 4) :
    (0 < (1 / 15 : ℝ) ∧ (1 / 15 : ℝ) < 1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (1 / 15 : ℝ) ∈ Set.Icc
        (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
          ((1 / 2 : ℝ) / (1 - 1 / 2)) * correctionConst (Fintype.card (Fin 3)) (3 / 5) 1))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (∀ c : Fin 3,
        pndStep (1 / 2 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
          (singleNodePerturbedTeacherMatrix Prod.fst v_star 1 (1 / 15)) v_star c = 1 / 3) ∧
      (∀ c : Fin 3, c ≠ v_star.1 →
        ¬ (pndStep (1 / 2 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
            (singleNodePerturbedTeacherMatrix Prod.fst v_star 1 (1 / 15)) v_star c <
          pndStep (1 / 2 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
            (singleNodePerturbedTeacherMatrix Prod.fst v_star 1 (1 / 15)) v_star v_star.1)) := by
  have hall : ∀ c : Fin 3,
      pndStep (1 / 2 : ℝ) benchmarkHomophilousGraph.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix Prod.fst v_star 1 (1 / 15)) v_star c = 1 / 3 := fun c ↦ by
    rw [gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply
      isHomophilousRegularGraph_benchmarkHomophilousGraph (by decide) (by decide)
      v_star (1 / 2) 1 (1 / 15) c]
    split_ifs <;> rw [Fintype.card_fin] <;> [rw [betaQ_def]; rw [betaPrimeQ_def]] <;> norm_num
  refine ⟨by rw [Fintype.card_fin]; norm_num, ?_, hall,
    fun c _ ↦ by rw [hall c, hall v_star.1]; exact lt_irrefl _⟩
  rw [Set.mem_Icc, Fintype.card_fin, correctionConst_def]; norm_num

/-- Concrete 12-vertex, 3-class, 3-regular simple graph with pure homophily `h = 1`, formed by
within-class `K₄` cliques. -/
def benchmarkUnitHomophilyGraph : SimpleGraph (Fin 3 × Fin 4) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨by rintro u v ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by rintro v ⟨_, h2⟩; exact h2 rfl⟩

/-- Decidability of adjacency in `benchmarkUnitHomophilyGraph`. -/
instance instDecidableRelBenchmarkUnitHomophilyGraphAdj :
    DecidableRel benchmarkUnitHomophilyGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- `benchmarkUnitHomophilyGraph` satisfies `IsHomophilousRegularGraph` (`d = 3`, `h = 1`). -/
theorem isHomophilousRegularGraph_benchmarkUnitHomophilyGraph :
    IsHomophilousRegularGraph benchmarkUnitHomophilyGraph Prod.fst 3 1 where
  isRegular := by intro v; revert v; decide
  card_same_label v := by
    have hcard :
        ((benchmarkUnitHomophilyGraph.neighborFinset v).filter (fun u ↦ u.1 = v.1)).card = 3 := by
      revert v; decide
    rw [hcard]; norm_num
  card_other_label v c hc := by
    have hcard :
        ((benchmarkUnitHomophilyGraph.neighborFinset v).filter (fun u ↦ u.1 = c)).card = 0 := by
      revert v c hc; decide
    rw [hcard, Fintype.card_fin]; norm_num

/-- Left-endpoint tie on `benchmarkUnitHomophilyGraph` for the single-node ($\epsilon = 0$) closed
interval with strict confidence `p = 2 / 3 < 1`: at `h = 1`, `γ = 1 / 3`, and `q = 1 / 6`, `q`
equals the closed interval's left endpoint, yet every class receives score `1 / 3`. -/
theorem corollary_appendix_left_endpoint_tie_of_homophily_one (v_star : Fin 3 × Fin 4) :
    (0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < 1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (1 / 6 : ℝ) ∈ Set.Icc
        (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
          ((1 / 3 : ℝ) / (1 - 1 / 3)) * correctionConst (Fintype.card (Fin 3)) 1 (2 / 3)))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (∀ c : Fin 3,
        pndStep (1 / 3 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
          (singleNodePerturbedTeacherMatrix Prod.fst v_star (2 / 3) (1 / 6)) v_star c = 1 / 3) ∧
      (∀ c : Fin 3, c ≠ v_star.1 →
        ¬ (pndStep (1 / 3 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
            (singleNodePerturbedTeacherMatrix Prod.fst v_star (2 / 3) (1 / 6)) v_star c <
          pndStep (1 / 3 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
            (singleNodePerturbedTeacherMatrix Prod.fst v_star (2 / 3) (1 / 6)) v_star
              v_star.1)) := by
  have hall : ∀ c : Fin 3,
      pndStep (1 / 3 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
        (singleNodePerturbedTeacherMatrix Prod.fst v_star (2 / 3) (1 / 6)) v_star c = 1 / 3 :=
    fun c ↦ by
      rw [gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply
        isHomophilousRegularGraph_benchmarkUnitHomophilyGraph (by decide) (by decide)
        v_star (1 / 3) (2 / 3) (1 / 6) c]
      split_ifs <;> rw [Fintype.card_fin] <;> [rw [betaQ_def]; rw [betaPrimeQ_def]] <;> norm_num
  refine ⟨by rw [Fintype.card_fin]; norm_num, ?_, hall,
    fun c _ ↦ by rw [hall c, hall v_star.1]; exact lt_irrefl _⟩
  rw [Set.mem_Icc, Fintype.card_fin, correctionConst_def]; norm_num

/-- Left-endpoint tie on `benchmarkUnitHomophilyGraph` for the imperfect-teacher ($\epsilon > 0$)
closed interval: at `h = 1`, `p = 1`, `γ = 2 / 7`, `ε = 1 / 4`, and `q = 1 / 6`, `q` equals the
left endpoint, yet every class receives score `1 / 3`, precluding strict dominance. -/
theorem theorem_smoothing_correction_left_endpoint_tie (v_star : Fin 3 × Fin 4) :
    (0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < 1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (1 / 6 : ℝ) ∈ Set.Icc
        (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
          ((2 / 7 : ℝ) / (1 - 2 / 7)) *
            (correctionConst (Fintype.card (Fin 3)) 1 1 -
              errorPenalty (Fintype.card (Fin 3)) 1 1 (1 / 4))))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (∀ c : Fin 3,
        pndStep (2 / 7 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
          (epsPerturbedTeacherMatrix Prod.fst v_star 1 (1 / 6) (1 / 4)) v_star c = 1 / 3) ∧
      (∀ c : Fin 3, c ≠ v_star.1 →
        ¬ (pndStep (2 / 7 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
            (epsPerturbedTeacherMatrix Prod.fst v_star 1 (1 / 6) (1 / 4)) v_star c <
          pndStep (2 / 7 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
            (epsPerturbedTeacherMatrix Prod.fst v_star 1 (1 / 6) (1 / 4)) v_star v_star.1)) := by
  have hall : ∀ c : Fin 3,
      pndStep (2 / 7 : ℝ) benchmarkUnitHomophilyGraph.symNormAdjMatrix
        (epsPerturbedTeacherMatrix Prod.fst v_star 1 (1 / 6) (1 / 4)) v_star c = 1 / 3 := fun c ↦ by
    rw [gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply
      isHomophilousRegularGraph_benchmarkUnitHomophilyGraph (by decide) (by decide)
      v_star (2 / 7) 1 (1 / 6) (1 / 4) c]
    split_ifs <;> rw [Fintype.card_fin] <;> [rw [betaQEps_def]; rw [betaPrimeQEps_def]] <;> norm_num
  refine ⟨by rw [Fintype.card_fin]; norm_num, ?_, hall,
    fun c _ ↦ by rw [hall c, hall v_star.1]; exact lt_irrefl _⟩
  rw [Set.mem_Icc, Fintype.card_fin, errorPenalty_def, correctionConst_def]; norm_num

/-- Concrete 15-vertex, 3-class, 4-regular simple graph with pure homophily `h = 1`, formed by
three disjoint `K₅` cliques. -/
def benchmarkUnitHomophilyDiscreteGraph : SimpleGraph (Fin 3 × Fin 5) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨by rintro u v ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by rintro v ⟨_, h2⟩; exact h2 rfl⟩

/-- Decidability of adjacency in `benchmarkUnitHomophilyDiscreteGraph`. -/
instance instDecidableRelBenchmarkUnitHomophilyDiscreteGraphAdj :
    DecidableRel benchmarkUnitHomophilyDiscreteGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Deterministic teacher predictions on `Fin 3 × Fin 5` with global error rate `ε = 1 / 2`
(`7 = (1 / 2) * (15 - 1)` errors outside `(0, 0)`) and balanced neighbor errors around `(0, 0)`. -/
def benchmarkUnitHomophilyDiscretePred (u : Fin 3 × Fin 5) : Fin 3 :=
  if u.1 = 0 then if u.2.val ≤ 2 then 0 else if u.2.val = 3 then 1 else 2
  else if u.1 = 1 then if u.2.val ≤ 2 then 2 else 1
  else if u.2.val ≤ 1 then 0 else 2

/-- Discrete left-endpoint tie on `benchmarkUnitHomophilyDiscreteGraph`: at `d = 4`, `h = 1`,
`ε = 1 / 2`, `p = 1`, `γ = 1 / 2`, and `q = 1 / 6`, `benchmarkUnitHomophilyDiscretePred` satisfies
`IsHomophilousRegularGraph`, `IsGlobalErrorRate`, and `IsUniformNeighborError` simultaneously, `q`
equals the closed interval's left endpoint, yet every class receives score `1 / 3`. -/
theorem theorem_smoothing_correction_discrete_left_endpoint_tie :
    IsHomophilousRegularGraph benchmarkUnitHomophilyDiscreteGraph Prod.fst 4 1 ∧
      IsGlobalErrorRate Prod.fst benchmarkUnitHomophilyDiscretePred (0, 0) (1 / 2 : ℝ) ∧
      IsUniformNeighborError benchmarkUnitHomophilyDiscreteGraph Prod.fst
        benchmarkUnitHomophilyDiscretePred (0, 0) 4 1 (1 / 2 : ℝ) ∧
      (0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < 1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (1 / 6 : ℝ) ∈ Set.Icc
        (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
          ((1 / 2 : ℝ) / (1 - 1 / 2)) *
            (correctionConst (Fintype.card (Fin 3)) 1 1 -
              errorPenalty (Fintype.card (Fin 3)) 1 1 (1 / 2))))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (∀ c : Fin 3,
        pndStep (1 / 2 : ℝ) benchmarkUnitHomophilyDiscreteGraph.symNormAdjMatrix
          (discreteTeacherMatrix Prod.fst benchmarkUnitHomophilyDiscretePred (0, 0) 1 (1 / 6))
          (0, 0) c = 1 / 3) := by
  have hg : IsHomophilousRegularGraph benchmarkUnitHomophilyDiscreteGraph Prod.fst 4 1 :=
    { isRegular := by intro v; revert v; decide
      card_same_label := fun v ↦ by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset v).filter
            (fun u ↦ u.1 = v.1)).card = 4 := by revert v; decide
        rw [hcard]; norm_num
      card_other_label := fun v c hc ↦ by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset v).filter
            (fun u ↦ u.1 = c)).card = 0 := by revert v c hc; decide
        rw [hcard, Fintype.card_fin]; norm_num }
  have hglob :
      IsGlobalErrorRate Prod.fst benchmarkUnitHomophilyDiscretePred (0, 0) (1 / 2 : ℝ) := by
    have hcard : ((Finset.univ.erase ((0 : Fin 3), (0 : Fin 5))).filter
        (fun u ↦ benchmarkUnitHomophilyDiscretePred u ≠ u.1)).card = 7 := by decide
    rw [isGlobalErrorRate_iff, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have herr : IsUniformNeighborError benchmarkUnitHomophilyDiscreteGraph Prod.fst
      benchmarkUnitHomophilyDiscretePred (0, 0) 4 1 (1 / 2 : ℝ) :=
    { card_same_pred_same := by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset (0, 0)).filter
            (fun u ↦ u.1 = (0 : Fin 3) ∧ benchmarkUnitHomophilyDiscretePred u = 0)).card = 2 := by
          decide
        rw [hcard]; norm_num
      card_same_pred_other := fun c hc ↦ by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset (0, 0)).filter
            (fun u ↦ u.1 = (0 : Fin 3) ∧ benchmarkUnitHomophilyDiscretePred u = c)).card = 1 := by
          revert c hc; decide
        rw [hcard, Fintype.card_fin]; norm_num
      card_other_pred_same := fun c₁ hc₁ ↦ by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset (0, 0)).filter
            (fun u ↦ u.1 = c₁ ∧ benchmarkUnitHomophilyDiscretePred u = c₁)).card = 0 := by
          revert c₁ hc₁; decide
        rw [hcard, Fintype.card_fin]; norm_num
      card_other_pred_other := fun c₁ c₂ hc₁ hc₂ ↦ by
        have hcard : ((benchmarkUnitHomophilyDiscreteGraph.neighborFinset (0, 0)).filter
            (fun u ↦ u.1 = c₁ ∧ benchmarkUnitHomophilyDiscretePred u = c₂)).card = 0 := by
          revert c₁ c₂ hc₁ hc₂; decide
        rw [hcard, Fintype.card_fin]; norm_num }
  refine ⟨hg, hglob, herr, by rw [Fintype.card_fin]; norm_num, ?_, fun c ↦ ?_⟩
  · rw [Set.mem_Icc, Fintype.card_fin, errorPenalty_def, correctionConst_def]; norm_num
  · rw [gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply hg herr (by decide) (by decide)
      (1 / 2) 1 (1 / 6) c]
    split_ifs <;> rw [Fintype.card_fin] <;>
      [rw [betaQEps_def]; rw [betaPrimeQEps_def]] <;> norm_num

/-- Concrete 39-vertex, 3-class, 20-regular simple graph with homophily `h = 3 / 5`, combining
within-class `K₁₃` cliques (`12` same-class neighbors) and `±1`/`±2` circulant cross-class edges
(`4` neighbors per other class). -/
def benchmarkDiscreteGraph : SimpleGraph (Fin 3 × Fin 13) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1 ≠ v.1 ∧ (v.2 - u.2 = 1 ∨ u.2 - v.2 = 1 ∨ v.2 - u.2 = 2 ∨ u.2 - v.2 = 2))
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2 | h2 | h2 | h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr (Or.inl h2)⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr (Or.inr (Or.inr h2))⟩
    · exact Or.inr ⟨h1.symm, Or.inr (Or.inr (Or.inl h2))⟩⟩
  loopless := ⟨by rintro v (⟨_, h2⟩ | ⟨h1, _⟩) <;> exact absurd rfl ‹_›⟩

/-- Decidability of adjacency in `benchmarkDiscreteGraph`. -/
instance instDecidableRelBenchmarkDiscreteGraphAdj :
    DecidableRel benchmarkDiscreteGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1 ≠ v.1 ∧ (v.2 - u.2 = 1 ∨ u.2 - v.2 = 1 ∨ v.2 - u.2 = 2 ∨ u.2 - v.2 = 2))))

/-- All three classes in `Fin 3` are inhabited by vertices of `benchmarkDiscreteGraph`. -/
theorem surjective_benchmarkDiscreteLabel :
    Function.Surjective (Prod.fst : Fin 3 × Fin 13 → Fin 3) := fun c ↦ ⟨(c, 0), rfl⟩

/-- Deterministic corrupted teacher predictions on `Fin 3 × Fin 13` realizing both global error rate
`ε = 1 / 2` outside `(0, 0)` and balanced neighbor errors around `(0, 0)`. -/
def benchmarkDiscretePred (u : Fin 3 × Fin 13) : Fin 3 :=
  if u.1 = 0 then if u.2.val ≤ 6 then 0 else if u.2.val ≤ 9 then 1 else 2
  else if u.1 = 1 then if u.2.val ≤ 5 then 1 else if u.2.val ≤ 11 then 2 else 0
  else if u.2.val ≤ 6 then 2 else if u.2.val ≤ 11 then 0 else 1

/-- `benchmarkDiscreteGraph` satisfies `IsHomophilousRegularGraph` (`d = 20`, `h = 3 / 5`). -/
theorem isHomophilousRegularGraph_benchmarkDiscreteGraph :
    IsHomophilousRegularGraph benchmarkDiscreteGraph Prod.fst 20 (3 / 5 : ℝ) where
  isRegular := by intro v; revert v; decide
  card_same_label v := by
    have hcard :
        ((benchmarkDiscreteGraph.neighborFinset v).filter (fun u ↦ u.1 = v.1)).card = 12 := by
      revert v; decide
    rw [hcard]; norm_num
  card_other_label v c hc := by
    have hcard :
        ((benchmarkDiscreteGraph.neighborFinset v).filter (fun u ↦ u.1 = c)).card = 4 := by
      revert v c hc; decide
    rw [hcard, Fintype.card_fin]; norm_num

/-- Outside `v_star = (0, 0)`, `benchmarkDiscretePred` errs on `19 = (1 / 2) * (39 - 1)` vertices.
-/
theorem isGlobalErrorRate_benchmarkDiscreteGraph :
    IsGlobalErrorRate Prod.fst benchmarkDiscretePred (0, 0) (1 / 2 : ℝ) := by
  have hcard : ((Finset.univ.erase ((0 : Fin 3), (0 : Fin 13))).filter
      (fun u ↦ benchmarkDiscretePred u ≠ u.1)).card = 19 := by decide
  rw [isGlobalErrorRate_iff, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- Around `v_star = (0, 0)`, `benchmarkDiscretePred` satisfies `IsUniformNeighborError` with
`d = 20`, `h = 3 / 5`, and `ε = 1 / 2`. -/
theorem isUniformNeighborError_benchmarkDiscreteGraph :
    IsUniformNeighborError benchmarkDiscreteGraph Prod.fst benchmarkDiscretePred
      (0, 0) 20 (3 / 5 : ℝ) (1 / 2 : ℝ) where
  card_same_pred_same := by
    have hcard : ((benchmarkDiscreteGraph.neighborFinset (0, 0)).filter
        (fun u ↦ u.1 = (0 : Fin 3) ∧ benchmarkDiscretePred u = 0)).card = 6 := by decide
    rw [hcard]; norm_num
  card_same_pred_other c hc := by
    have hcard : ((benchmarkDiscreteGraph.neighborFinset (0, 0)).filter
        (fun u ↦ u.1 = (0 : Fin 3) ∧ benchmarkDiscretePred u = c)).card = 3 := by
      revert c hc; decide
    rw [hcard, Fintype.card_fin]; norm_num
  card_other_pred_same c₁ hc₁ := by
    have hcard : ((benchmarkDiscreteGraph.neighborFinset (0, 0)).filter
        (fun u ↦ u.1 = c₁ ∧ benchmarkDiscretePred u = c₁)).card = 2 := by
      revert c₁ hc₁; decide
    rw [hcard, Fintype.card_fin]; norm_num
  card_other_pred_other c₁ c₂ hc₁ hc₂ := by
    have hcard : ((benchmarkDiscreteGraph.neighborFinset (0, 0)).filter
        (fun u ↦ u.1 = c₁ ∧ benchmarkDiscretePred u = c₂)).card = 1 := by
      revert c₁ c₂ hc₁ hc₂; decide
    rw [hcard, Fintype.card_fin]; norm_num

/-- Joint concrete instantiation of `theorem_smoothing_correction_with_error_discrete_strict` on
`benchmarkDiscreteGraph` at `v_star = (0, 0)` (`|Y| = 3`, `d = 20`, `h = 3 / 5`, `p = 9 / 10`,
`γ = 9 / 10`, `ε = 1 / 2`, `q = 1 / 4 < 1 / 3`) satisfying `IsHomophilousRegularGraph`,
`IsGlobalErrorRate`, `IsUniformNeighborError`, and strict post-propagation self-correction. -/
theorem benchmarkDiscreteGraph_self_correction_with_error :
    IsHomophilousRegularGraph benchmarkDiscreteGraph Prod.fst 20 (3 / 5 : ℝ) ∧
      IsGlobalErrorRate Prod.fst benchmarkDiscretePred (0, 0) (1 / 2 : ℝ) ∧
      IsUniformNeighborError benchmarkDiscreteGraph Prod.fst benchmarkDiscretePred
        (0, 0) 20 (3 / 5 : ℝ) (1 / 2 : ℝ) ∧
      ∀ c : Fin 3, c ≠ 0 →
        pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
            (discreteTeacherMatrix Prod.fst benchmarkDiscretePred (0, 0) (9 / 10) (1 / 4))
            (0, 0) c <
          pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
            (discreteTeacherMatrix Prod.fst benchmarkDiscretePred (0, 0) (9 / 10) (1 / 4))
            (0, 0) 0 := by
  refine ⟨isHomophilousRegularGraph_benchmarkDiscreteGraph,
    isGlobalErrorRate_benchmarkDiscreteGraph,
    isUniformNeighborError_benchmarkDiscreteGraph, fun c hc ↦ ?_⟩
  refine theorem_smoothing_correction_with_error_discrete_strict
    isHomophilousRegularGraph_benchmarkDiscreteGraph isUniformNeighborError_benchmarkDiscreteGraph
    (by decide) (by decide) (by rw [Fintype.card_fin]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin]; norm_num) ?_ hc
  rw [Fintype.card_fin, errorPenalty_def, correctionConst_def]; norm_num

/-- Deterministic corrupted teacher predictions on `Fin 3 × Fin 13` with global error rate
`ε = 1 / 2` (`19` corrupted vertices outside `(0, 0)`) whose errors concentrate around `(0, 0)` so
every neighbor of `(0, 0)` predicts class `1`. -/
def benchmarkAdversarialPred (u : Fin 3 × Fin 13) : Fin 3 :=
  if u.1 = 0 then if u.2 = 0 then 0 else 1
  else if u.1 = 1 then if 3 ≤ u.2.val ∧ u.2.val ≤ 5 then 2 else 1
  else if u.2 = 1 ∨ u.2 = 2 ∨ u.2 = 11 ∨ u.2 = 12 then 1 else 2

/-- Outside `v_star = (0, 0)`, `benchmarkAdversarialPred` errs on `19 = (1 / 2) * (39 - 1)`
vertices, satisfying `IsGlobalErrorRate` with `ε = 1 / 2`. -/
theorem isGlobalErrorRate_benchmarkAdversarialPred :
    IsGlobalErrorRate Prod.fst benchmarkAdversarialPred (0, 0) (1 / 2 : ℝ) := by
  have hcard : ((Finset.univ.erase ((0 : Fin 3), (0 : Fin 13))).filter
      (fun u ↦ benchmarkAdversarialPred u ≠ u.1)).card = 19 := by decide
  rw [isGlobalErrorRate_iff, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- Counterexample showing that deterministic `IsGlobalErrorRate` alone (without either expectation
over `corruptedLabelWeight` or neighbor-balanced `IsUniformNeighborError`) does not guarantee
one-step self-correction: at the exact parameters of
`benchmarkDiscreteGraph_self_correction_with_error` (`|Y| = 3`, `d = 20`, `h = 3 / 5`, `p = 9 / 10`,
`γ = 9 / 10`, `ε = 1 / 2`, `q = 1 / 4`), `benchmarkAdversarialPred` satisfies `IsGlobalErrorRate`
yet wrong class `1` strictly beats ground-truth class `0` after propagation. -/
theorem theorem_smoothing_correction_adversarial_global_error :
    IsGlobalErrorRate Prod.fst benchmarkAdversarialPred (0, 0) (1 / 2 : ℝ) ∧
      ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / (Fintype.card (Fin 3) : ℝ)) ∧
      (1 / (Fintype.card (Fin 3) : ℝ) -
        ((9 / 10 : ℝ) / (1 - 9 / 10)) *
          (correctionConst (Fintype.card (Fin 3)) (3 / 5) (9 / 10) -
            errorPenalty (Fintype.card (Fin 3)) (3 / 5) (9 / 10) (1 / 2)) < (1 / 4 : ℝ)) ∧
      pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
          (discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4))
          (0, 0) 0 <
        pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
          (discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4))
          (0, 0) 1 := by
  have hpred : ∀ u ∈ benchmarkDiscreteGraph.neighborFinset (0, 0),
      benchmarkAdversarialPred u = 1 := by
    intro u hu; revert u hu; decide
  have hcardN : (benchmarkDiscreteGraph.neighborFinset (0, 0)).card = 20 := by decide
  have hval0 :
      pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
        (discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4))
        (0, 0) 0 = 7 / 100 := by
    rw [pndStep_symNormAdj_regular_apply isHomophilousRegularGraph_benchmarkDiscreteGraph.isRegular]
    have hsum : (∑ u ∈ benchmarkDiscreteGraph.neighborFinset (0, 0),
        discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4) u 0) =
        20 * (1 / 20 : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 20 : ℝ)) fun u hu ↦ by
          have hne : u ≠ (0, 0) :=
            fun h0 ↦ benchmarkDiscreteGraph.notMem_neighborFinset_self (0, 0) (by rwa [h0] at hu)
          simp only [discreteTeacherMatrix_apply, hne, ↓reduceIte, hpred u hu, Fintype.card_fin]
          norm_num,
        Finset.sum_const, hcardN, nsmul_eq_mul]; norm_num
    rw [hsum, discreteTeacherMatrix_apply]; norm_num
  have hval1 :
      pndStep (9 / 10 : ℝ) benchmarkDiscreteGraph.symNormAdjMatrix
        (discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4))
        (0, 0) 1 = 339 / 400 := by
    rw [pndStep_symNormAdj_regular_apply isHomophilousRegularGraph_benchmarkDiscreteGraph.isRegular]
    have hsum : (∑ u ∈ benchmarkDiscreteGraph.neighborFinset (0, 0),
        discreteTeacherMatrix Prod.fst benchmarkAdversarialPred (0, 0) (9 / 10) (1 / 4) u 1) =
        20 * (9 / 10 : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (9 / 10 : ℝ)) fun u hu ↦ by
          have hne : u ≠ (0, 0) :=
            fun h0 ↦ benchmarkDiscreteGraph.notMem_neighborFinset_self (0, 0) (by rwa [h0] at hu)
          simp only [discreteTeacherMatrix_apply, hne, ↓reduceIte, hpred u hu],
        Finset.sum_const, hcardN, nsmul_eq_mul]; norm_num
    rw [hsum, discreteTeacherMatrix_apply, Fintype.card_fin]; norm_num
  refine ⟨isGlobalErrorRate_benchmarkAdversarialPred, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; norm_num
  · rw [Fintype.card_fin, errorPenalty_def, correctionConst_def]; norm_num
  · rw [hval0, hval1]; norm_num

end Papers.arxiv_2311_17781
