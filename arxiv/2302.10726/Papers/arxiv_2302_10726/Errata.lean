module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.Examples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Counterexamples and Source Discrepancies for `arXiv:2302.10726v2`

This module formalizes machine-checked counterexamples on canonical carriers (under standard Lean
axioms only) to three mathematical claims in Puchkin and Zhivotovskiy (2023), *Exploring Local
Norms in Exp-concave Statistical Learning* (`arXiv:2302.10726v2`, COLT 2023):

1. **Logistic regression strong convexity and `HasLocalNormCondition` (`ex:logreg`,
   lines 221–225)**:
   The map $u \mapsto \log(1 + e^u)$ is not $e^{-1}$-strongly convex on $[-1, 1]$, and for
   $d = n = 1$ with $B = R = 1$ and $X_1 = 1, Y_1 = 1$, the logistic loss `logregLoss` with
   $\mathsf{H}(S) = X_1 X_1^\top$ (`sampleCovMatrix`) fails `HasLocalNormCondition` with
   $\sigma = e^{-1}$ and $L = 1$
   (`erratum_logreg_strongConvex_false`, `erratum_logreg_hasLocalNormCondition_false`).
2. **Boundary regimes of Corollary `co:strongly_convex` (lines 240–246)**:
   The $\min\{d + \log(1/\delta), \log n \log(1/\delta)\}$ excess risk bound fails when $n = 1$
   (`erratum_strongly_convex_min_n_one_false`, since $\log 1 = 0$) and also fails for $n \ge 2$
   when $\delta \in (0, 1)$ is sufficiently close to $1$
   (`erratum_strongly_convex_min_delta_near_one_false`, since $\log(1/\delta) \to 0$ as
   $\delta \to 1^-$ while ERM incurs constant excess risk with positive probability).
3. **Fixed-$\mathsf{H}$ ghost-sample swap in Appendix `app:offset_symmetrization_proof`
   (lines 754–767)**:
   Even under `HasLocalNormCondition` with compact convex $\mathcal{W}$ and population minimizer
   $w^*$, the shifted ghost-sample difference
   $(P_n' - P_n) \varepsilon (f(w, Z) - f(w^*, Z)) - \frac{\sigma}{8} (\|w - w^*\|_{\mathsf{H}'}^2
   + \|w - w^*\|_{\mathsf{H}}^2)$ (and its supremum over $\mathcal{W}$) need not have the same
   distribution as for $\varepsilon \equiv 1$ (`erratum_offset_symmetrization_fixed_H_swap_false`,
   `erratum_offset_symmetrization_fixed_H_sup_swap_false`), because a general sample-dependent
   matrix $\mathsf{H}(S)$ is not invariant under coordinatewise swaps between $S$ and $S'$.

## Main declarations

* `Papers.arxiv_2302_10726.erratum_logreg_strongConvex_false`,
  `Papers.arxiv_2302_10726.erratum_logreg_witness_assumptions`,
  `Papers.arxiv_2302_10726.erratum_logreg_hasLocalNormCondition_false`:
  refutations of the claimed strong convexity constant $\sigma = e^{-BR}$ and Assumption `as:sc` in
  Example `ex:logreg` using `logregLoss` and `sampleCovMatrix`.
* `Papers.arxiv_2302_10726.erratum_strongly_convex_min_n_one_false`,
  `Papers.arxiv_2302_10726.erratum_strongly_convex_min_delta_near_one_false`:
  refutations of Corollary `co:strongly_convex` at $n = 1$ and for $n \ge 2$ as $\delta \to 1^-$.
* `Papers.arxiv_2302_10726.offsetGhostDiff`, `Papers.arxiv_2302_10726.offsetGhostDiffSup`:
  signed ghost-sample offset empirical process and its supremum over $\mathcal{W}$.
* `Papers.arxiv_2302_10726.erratum_offset_symmetrization_fixed_H_swap_false`,
  `Papers.arxiv_2302_10726.erratum_offset_symmetrization_fixed_H_sup_swap_false`:
  counterexamples to the fixed-$\mathsf{H}$ distributional invariance step in Appendix
  `app:offset_symmetrization_proof`.

## Source correspondence

* `main.tex`:
  -  (lines 215–225): `erratum_logreg_strongConvex_false`,
    `erratum_logreg_witness_assumptions`, `erratum_logreg_hasLocalNormCondition_false`.
  -  (lines 240–246): `erratum_strongly_convex_min_n_one_false`,
    `erratum_strongly_convex_min_delta_near_one_false`.
  -  (lines 754–767):
    `erratum_offset_symmetrization_fixed_H_swap_false`,
    `erratum_offset_symmetrization_fixed_H_sup_swap_false`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Counterexamples for Logistic Regression (Example `ex:logreg`, lines 221–225) -/

section LogisticRegressionErratum

private lemma log_one_add_exp_midpoint_ineq_false
    (h : Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-1)) +
      (1 / 2 : ℝ) * Real.log (1 + Real.exp 1) - Real.exp (-1) / 2) : False := by
  have hpos1 : 0 < 1 + Real.exp (-1) := by positivity
  have hpos2 : 0 < 1 + Real.exp 1 := by positivity
  have hexp_prod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; simp
  have hsum : Real.log (1 + Real.exp (-1)) + Real.log (1 + Real.exp 1) =
      Real.log (2 + Real.exp 1 + Real.exp (-1)) := by
    rw [← Real.log_mul hpos1.ne' hpos2.ne']
    congr 1
    linear_combination hexp_prod
  have hlog_le : Real.log ((2 + Real.exp 1 + Real.exp (-1)) / 4) ≤
      (2 + Real.exp 1 + Real.exp (-1)) / 4 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by positivity) (by norm_num))
  have hdiv : Real.log ((2 + Real.exp 1 + Real.exp (-1)) / 4) =
      Real.log (2 + Real.exp 1 + Real.exp (-1)) - 2 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_four_eq]
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_neg1_lt : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have he_neg1_gt : 0.36787944116 < Real.exp (-1) := Real.exp_neg_one_gt_d9
  linarith

/-- **Erratum (`ex:logreg`, lines 221–225)**: $u \mapsto \log(1 + e^u)$ is not $e^{-1}$-strongly
convex on $[-1, 1]$ (counterexample at $u = -1, v = 1, \alpha = 1/2$). -/
theorem erratum_logreg_strongConvex_false :
    ¬ StrongConvexOn (Set.Icc (-1 : ℝ) 1) (Real.exp (-1))
      (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  intro hsc
  have hmid := hsc.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hmid
  have hnorm : ‖(-1 : ℝ) - 1‖ = 2 := by norm_num
  have harg : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [harg, Real.exp_zero, hnorm] at hmid
  norm_num [smul_eq_mul] at hmid
  exact log_one_add_exp_midpoint_ineq_false (by linarith)

/-- Standing assumptions of Example `ex:logreg` ($d = n = B = R = 1$, deterministic observation
$X_1 = 1, Y_1 = 1$) hold for the counterexample witness. -/
theorem erratum_logreg_witness_assumptions :
    let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      Measure.dirac (EuclideanSpace.single 0 1, (1 : ℝ))
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    IsProbabilityMeasure P ∧
      P {z | ‖z.1‖ ≤ 1 ∧ (z.2 = -1 ∨ z.2 = 1)} = 1 ∧
      IsCompact W ∧ Convex ℝ W ∧ W.Nonempty := by
  refine ⟨inferInstance, ?_, isCompact_closedBall 0 1,
    convex_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  rw [Measure.dirac_apply']
  · simp
  · exact (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const).inter
      ((measurable_snd (measurableSet_singleton (-1))).union
        (measurable_snd (measurableSet_singleton 1)))

/-- **Erratum (`ex:logreg`, lines 221–225)**: With $d = n = 1$, $B = R = 1$,
$W = \overline{B}(0,1)$, $P = \delta_{(e_0, 1)}$, logistic loss `logregLoss`, and
$\mathsf{H}(S) = X_1 X_1^\top$ (`sampleCovMatrix`),
`HasLocalNormCondition P W f H (Real.exp (-1)) 1` is false. -/
theorem erratum_logreg_hasLocalNormCondition_false :
    ¬ HasLocalNormCondition
      (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (1 : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      logregLoss
      (fun S : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ ↦ sampleCovMatrix (fun i ↦ (S i).1))
      (Real.exp (-1)) 1 := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hae⟩ := hasLocalNormCondition_iff.mp h
  let x₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (EuclideanSpace.single 0 1, (1 : ℝ))
  let S₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ ↦ x₀
  let H₀ : (Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun S ↦ sampleCovMatrix (fun i ↦ (S i).1)
  let μ : Measure (Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Measure.pi fun _ : Fin 1 ↦ Measure.dirac x₀
  have hS₀_meas : μ {S₀} = 1 := by
    rw [Measure.pi_singleton]
    simp [S₀, Measure.dirac_apply' x₀ (measurableSet_singleton x₀)]
  have hsc₀ : StrongConvexWithSeminorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (H₀ S₀) (Real.exp (-1)) (empiricalRisk logregLoss S₀) := by
    by_contra hnot
    have hsub : {S₀} ⊆ {S | ¬ (StrongConvexWithSeminorm
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (H₀ S) (Real.exp (-1)) (empiricalRisk logregLoss S) ∧
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
            ProbabilityTheory.empiricalExpectation S (fun z ↦ (logregLoss u z -
              logregLoss v z) ^ 2) ≤
              (1 : ℝ) ^ 2 * psdSeminormSq (H₀ S) (u - v))} := by
      intro S hS hgood
      rw [Set.mem_singleton_iff.mp hS] at hgood
      exact hnot hgood.1
    have hzero : μ {S₀} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [hS₀_meas] at hzero
    exact one_ne_zero hzero
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [u, Metric.mem_closedBall, dist_zero_right]
  have hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [v, Metric.mem_closedBall, dist_zero_right]
  have hineq := hsc₀ u hu v hv (1 / 2) (by norm_num) (by norm_num)
  have hmid_zero : (1 / 2 : ℝ) • u + (1 - 1 / 2 : ℝ) • v = 0 := by
    ext i
    fin_cases i
    simp [u, v]
    norm_num
  have hinner_u : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ u x₀.1 = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, x₀, dotProduct]
  have hinner_v : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v x₀.1 = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, x₀, dotProduct]
  have hinner_0 : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
      (0 : EuclideanSpace ℝ (Fin 1)) x₀.1 = 0 := inner_zero_left _
  have hH0 : H₀ S₀ 0 0 = 1 := by
    simp [H₀, sampleCovMatrix_apply, S₀, x₀]
  have hquad : psdSeminormSq (H₀ S₀) (u - v) = 4 := by
    rw [psdSeminormSq_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hH0]
    simp [u, v]
    norm_num
  have h0_val : empiricalRisk logregLoss S₀ 0 = Real.log 2 := by
    simp [empiricalRisk_apply, logregLoss_apply, S₀, hinner_0, one_add_one_eq_two]
  have hu_val : empiricalRisk logregLoss S₀ u = Real.log (1 + Real.exp 1) := by
    simp [empiricalRisk_apply, logregLoss_apply, S₀, hinner_u, x₀]
  have hv_val : empiricalRisk logregLoss S₀ v = Real.log (1 + Real.exp (-1)) := by
    simp [empiricalRisk_apply, logregLoss_apply, S₀, hinner_v, x₀]
  rw [hmid_zero, h0_val, hu_val, hv_val, hquad] at hineq
  exact log_one_add_exp_midpoint_ineq_false (by linarith)

end LogisticRegressionErratum

/-! ### 2. Counterexamples for Corollary `co:strongly_convex` (lines 240–246) -/

section StronglyConvexCorollaryErratum

private noncomputable def clampedSqLoss (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (w 0 - max (-1) (min 1 z)) ^ 2 / 2

private lemma clampedSqLoss_eq_of_mem_Icc {w : EuclideanSpace ℝ (Fin 1)} {z : ℝ}
    (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    clampedSqLoss w z = (w 0 - z) ^ 2 / 2 := by
  simp [clampedSqLoss, min_eq_right hz2, max_eq_right hz1]

private lemma strongConvexLipCondition_clampedSqLoss {P : Measure ℝ} [IsProbabilityMeasure P] :
    StrongConvexLipCondition P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      clampedSqLoss 1 2 := by
  refine strongConvexLipCondition_iff.mpr ⟨‹_›, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    convex_closedBall 0 1, one_pos, two_pos, ?_, ?_, ?_, ?_⟩
  · intro w _
    have hcont : Continuous (fun z : ℝ ↦ clampedSqLoss w z) :=
      ((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).pow
        2).div_const 2
    exact hcont.measurable
  · intro w hw
    have hw0 : |w 0| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (PiLp.norm_apply_le w 0).trans hw
    refine Integrable.of_bound ?_ (2 : ℝ) (ae_of_all _ fun z ↦ ?_)
    · have hcont : Continuous (fun z : ℝ ↦ clampedSqLoss w z) :=
        ((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).pow
          2).div_const 2
      exact hcont.aestronglyMeasurable
    · have hz_abs : |max (-1 : ℝ) (min 1 z)| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, by
        exact max_le (by norm_num) (min_le_left _ _)⟩
      have hsub : |w 0 - max (-1 : ℝ) (min 1 z)| ≤ 2 := by
        linarith [abs_sub (w 0) (max (-1 : ℝ) (min 1 z))]
      have hsq : (w 0 - max (-1 : ℝ) (min 1 z)) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (w 0 - max (-1 : ℝ) (min 1 z))]
      simp only [clampedSqLoss]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
  · intro z
    rw [strongConvexWithSeminorm_iff]
    intro u _ v _ α _ _
    simp only [clampedSqLoss, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      psdSeminormSq_one]
    have hnorm : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [hnorm]
    ring_nf
    exact le_rfl
  · intro z u hu v hv
    have hu0 : |u 0| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      exact (PiLp.norm_apply_le u 0).trans hu
    have hv0 : |v 0| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      exact (PiLp.norm_apply_le v 0).trans hv
    have hz_abs : |max (-1 : ℝ) (min 1 z)| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, by
      exact max_le (by norm_num) (min_le_left _ _)⟩
    let c : ℝ := max (-1 : ℝ) (min 1 z)
    have hmid : |(u 0 + v 0) / 2 - c| ≤ 2 := by
      have h1 : |(u 0 + v 0) / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le (u 0) (v 0)]
      linarith [abs_sub ((u 0 + v 0) / 2) c]
    have hdiff : clampedSqLoss u z - clampedSqLoss v z =
        ((u 0 + v 0) / 2 - c) * (u 0 - v 0) := by
      simp only [clampedSqLoss, c]
      ring
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa using PiLp.norm_apply_le (u - v) 0
    rw [hdiff, abs_mul]
    calc
      |(u 0 + v 0) / 2 - c| * |u 0 - v 0| ≤ 2 * |u 0 - v 0| :=
        mul_le_mul_of_nonneg_right hmid (abs_nonneg _)
      _ ≤ 2 * ‖u - v‖ := mul_le_mul_of_nonneg_left huv (by norm_num)

private lemma integral_two_dirac {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ z, g z ∂((ENNReal.ofReal a) • Measure.dirac x + (ENNReal.ofReal b) • Measure.dirac y) =
      a * g x + b * g y := by
  have hint_x : Integrable g ((ENNReal.ofReal a) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint_y : Integrable g ((ENNReal.ofReal b) • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure hint_x hint_y, integral_smul_measure, integral_smul_measure,
    integral_dirac' g x hg.stronglyMeasurable, integral_dirac' g y hg.stronglyMeasurable,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private lemma isProbabilityMeasure_two_dirac {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    IsProbabilityMeasure
      ((ENNReal.ofReal a) • Measure.dirac x + (ENNReal.ofReal b) • Measure.dirac y) := by
  refine ⟨?_⟩
  simp [← ENNReal.ofReal_add ha hb, hab]

private lemma ae_mem_two_point_of_two_dirac {a b x y : ℝ} :
    ∀ᵐ z ∂((ENNReal.ofReal a) • Measure.dirac x + (ENNReal.ofReal b) • Measure.dirac y),
      z = x ∨ z = y := by
  rw [ae_iff]
  simp

private lemma ae_pi_mem_two_point {n : ℕ} {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦
        (ENNReal.ofReal a) • Measure.dirac x + (ENNReal.ofReal b) • Measure.dirac y),
      ∀ i : Fin n, S i = x ∨ S i = y := by
  let P : Measure ℝ :=
    (ENNReal.ofReal a) • Measure.dirac x + (ENNReal.ofReal b) • Measure.dirac y
  have : IsProbabilityMeasure P := isProbabilityMeasure_two_dirac ha hb hab
  rw [eventually_all]
  intro i
  have heval := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
  exact heval.tendsto_ae ae_mem_two_point_of_two_dirac

/-- **Erratum (`co:strongly_convex`, lines 240–246, $n = 1$)**: the claimed bound with
$\min\{d + \log(1/\delta), \log n \log(1/\delta)\}$ fails at $n = 1$ because $\log 1 = 0$ makes the
right-hand side vanish while ERM still incurs positive excess risk with positive probability. -/
theorem erratum_strongly_convex_min_n_one_false :
    ¬ ∃ C > 0, ∀ (d n : ℕ) (_ : 1 ≤ n) (𝒵 : Type) [MeasurableSpace 𝒵] (P : Measure 𝒵)
      (W : Set (EuclideanSpace ℝ (Fin d))) (_ : IsCompact W)
      (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (σ L : ℝ),
      StrongConvexLipCondition P W f σ L →
      ∀ wStar, IsPopMinimizer P f W wStar →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
          1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
          ∀ S ∈ E, ∀ wHat, IsERM f W S wHat →
            ProbabilityTheory.populationRisk P f wHat -
                ProbabilityTheory.populationRisk P f wStar ≤
              C * L ^ 2 * min ((d : ℝ) + Real.log (1 / δ))
                (Real.log n * Real.log (1 / δ)) / (σ * n) := by
  rintro ⟨C, _, hbound⟩
  let P : Measure ℝ :=
    (ENNReal.ofReal (1 / 2)) • Measure.dirac (-1) + (ENNReal.ofReal (1 / 2)) • Measure.dirac 1
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hcond : StrongConvexLipCondition P W clampedSqLoss 1 2 :=
    strongConvexLipCondition_clampedSqLoss
  have hpop : ∀ w : EuclideanSpace ℝ (Fin 1),
      ProbabilityTheory.populationRisk P clampedSqLoss w = (w 0 ^ 2 + 1) / 2 := by
    intro w
    rw [ProbabilityTheory.populationRisk_apply]
    have hm : Measurable (fun z : ℝ ↦ clampedSqLoss w z) :=
      (((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).pow
        2).div_const 2).measurable
    rw [integral_two_dirac (by norm_num) (by norm_num) hm,
      clampedSqLoss_eq_of_mem_Icc (by norm_num) (by norm_num),
      clampedSqLoss_eq_of_mem_Icc (by norm_num) (by norm_num)]
    ring
  have hwStar : IsPopMinimizer P clampedSqLoss W 0 := by
    refine isPopMinimizer_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun w _ ↦ ?_⟩
    rw [hpop, hpop]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    linarith [sq_nonneg (w 0)]
  obtain ⟨E, _, hE_ge, hE_bd⟩ := hbound 1 1 le_rfl ℝ P W (isCompact_closedBall 0 1)
    clampedSqLoss 1 2 hcond 0 hwStar (1 / 2) ⟨by norm_num, by norm_num⟩
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ P
  let A : Set (Fin 1 → ℝ) := {S | ∀ i : Fin 1, S i = -1 ∨ S i = 1}
  have hA_compl : μ Aᶜ = 0 :=
    ae_iff.mp (ae_pi_mem_two_point (by norm_num) (by norm_num) (by norm_num))
  have hEA_ne : (E ∩ A).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : E ⊆ Aᶜ := fun S hSE hSA ↦ Set.eq_empty_iff_forall_notMem.mp h_empty S ⟨hSE, hSA⟩
    have hE_zero : μ E = 0 := measure_mono_null hsub hA_compl
    have hpos : (0 : ℝ≥0∞) < μ E := by
      have h1_lt : ENNReal.ofReal (1 / 2) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact lt_of_lt_of_le (tsub_pos_iff_lt.mpr h1_lt) hE_ge
    rw [hE_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨S, hSE, hSA⟩ := hEA_ne
  let wHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (S 0)
  have hwHat_mem : wHat ∈ W := by
    have hS0_abs : |S 0| ≤ 1 := by
      rcases hSA 0 with h1 | h1 <;> simp [h1]
    simpa [wHat, W, Metric.mem_closedBall, dist_zero_right] using hS0_abs
  have hwHat_erm : IsERM clampedSqLoss W S wHat := by
    refine isERM_iff.mpr ⟨hwHat_mem, fun w _ ↦ ?_⟩
    simp only [empiricalRisk_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
    have hS0_Icc : -1 ≤ S 0 ∧ S 0 ≤ 1 := by
      rcases hSA 0 with h1 | h1 <;> rw [h1] <;> norm_num
    rw [clampedSqLoss_eq_of_mem_Icc hS0_Icc.1 hS0_Icc.2,
      clampedSqLoss_eq_of_mem_Icc hS0_Icc.1 hS0_Icc.2]
    have hwHat0 : wHat 0 = S 0 := by simp [wHat]
    rw [hwHat0, sub_self]
    norm_num
    positivity
  have h_ineq := hE_bd S hSE wHat hwHat_erm
  rw [hpop wHat, hpop 0] at h_ineq
  have hwHat0_sq : wHat 0 ^ 2 = 1 := by
    have hwHat0 : wHat 0 = S 0 := by simp [wHat]
    rw [hwHat0]
    rcases hSA 0 with h1 | h1 <;> simp [h1]
  rw [hwHat0_sq, PiLp.zero_apply] at h_ineq
  have hlog2 : (0 : ℝ) ≤ 1 + Real.log (1 / (1 / 2)) := by
    have : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    linarith
  simp only [Nat.cast_one, Real.log_one, zero_mul, min_eq_right hlog2] at h_ineq
  norm_num at h_ineq

/-- **Erratum (`co:strongly_convex`, lines 240–246, $n \ge 2$, $\delta \to 1^-$)**: the claimed
bound with $\min\{d + \log(1/\delta), \log n \log(1/\delta)\}$ still fails for $n \ge 2$ when
$\delta \in (0, 1)$ is close to $1$. -/
theorem erratum_strongly_convex_min_delta_near_one_false :
    ¬ ∃ C > 0, ∀ (d n : ℕ) (_ : 2 ≤ n) (𝒵 : Type) [MeasurableSpace 𝒵] (P : Measure 𝒵)
      (W : Set (EuclideanSpace ℝ (Fin d))) (_ : IsCompact W)
      (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (σ L : ℝ),
      StrongConvexLipCondition P W f σ L →
      ∀ wStar, IsPopMinimizer P f W wStar →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
          1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
          ∀ S ∈ E, ∀ wHat, IsERM f W S wHat →
            ProbabilityTheory.populationRisk P f wHat -
                ProbabilityTheory.populationRisk P f wStar ≤
              C * L ^ 2 * min ((d : ℝ) + Real.log (1 / δ))
                (Real.log n * Real.log (1 / δ)) / (σ * n) := by
  rintro ⟨C, hC, hbound⟩
  let P : Measure ℝ :=
    (ENNReal.ofReal (1 / 3)) • Measure.dirac 1 + (ENNReal.ofReal (2 / 3)) • Measure.dirac (-1)
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hcond : StrongConvexLipCondition P W clampedSqLoss 1 2 :=
    strongConvexLipCondition_clampedSqLoss
  have hpop : ∀ w : EuclideanSpace ℝ (Fin 1),
      ProbabilityTheory.populationRisk P clampedSqLoss w =
        (w 0 + 1 / 3) ^ 2 / 2 + 4 / 9 := by
    intro w
    rw [ProbabilityTheory.populationRisk_apply]
    have hm : Measurable (fun z : ℝ ↦ clampedSqLoss w z) :=
      (((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).pow
        2).div_const 2).measurable
    rw [integral_two_dirac (by norm_num) (by norm_num) hm,
      clampedSqLoss_eq_of_mem_Icc (by norm_num) (by norm_num),
      clampedSqLoss_eq_of_mem_Icc (by norm_num) (by norm_num)]
    ring
  let wStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 3 : ℝ)
  have hwStar_mem : wStar ∈ W := by
    simp [wStar, W, Metric.mem_closedBall, dist_zero_right]
    norm_num
  have hwStar : IsPopMinimizer P clampedSqLoss W wStar := by
    refine isPopMinimizer_iff.mpr ⟨hwStar_mem, fun w _ ↦ ?_⟩
    rw [hpop, hpop]
    have hw0 : wStar 0 = -1 / 3 := by simp [wStar]
    rw [hw0]
    linarith [sq_nonneg (w 0 + 1 / 3)]
  let t : ℝ := 1 / (100 * C)
  have ht_pos : 0 < t := by positivity
  let δ : ℝ := Real.exp (-t)
  have hδ0 : 0 < δ := Real.exp_pos (-t)
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht_pos)
  obtain ⟨E, _, hE_ge, hE_bd⟩ := hbound 1 2 le_rfl ℝ P W (isCompact_closedBall 0 1)
    clampedSqLoss 1 2 hcond wStar hwStar δ ⟨hδ0, hδ1⟩
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ P
  let A : Set (Fin 2 → ℝ) := {S | ∀ i : Fin 2, S i = 1 ∨ S i = -1}
  have hA_compl : μ Aᶜ = 0 :=
    ae_iff.mp (ae_pi_mem_two_point (by norm_num) (by norm_num) (by norm_num))
  have hEA_ne : (E ∩ A).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : E ⊆ Aᶜ := fun S hSE hSA ↦ Set.eq_empty_iff_forall_notMem.mp h_empty S ⟨hSE, hSA⟩
    have hE_zero : μ E = 0 := measure_mono_null hsub hA_compl
    have hpos : (0 : ℝ≥0∞) < μ E := by
      have h1_lt : ENNReal.ofReal δ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ1
      exact lt_of_lt_of_le (tsub_pos_iff_lt.mpr h1_lt) hE_ge
    rw [hE_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨S, hSE, hSA⟩ := hEA_ne
  let wHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((S 0 + S 1) / 2)
  have hwHat_mem : wHat ∈ W := by
    have h0 : |S 0| ≤ 1 := by rcases hSA 0 with h | h <;> simp [h]
    have h1 : |S 1| ≤ 1 := by rcases hSA 1 with h | h <;> simp [h]
    have havg : |(S 0 + S 1) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (S 0) (S 1)]
    simpa [wHat, W, Metric.mem_closedBall, dist_zero_right, abs_div] using havg
  have hwHat_erm : IsERM clampedSqLoss W S wHat := by
    refine isERM_iff.mpr ⟨hwHat_mem, fun w _ ↦ ?_⟩
    simp only [empiricalRisk_apply, Fin.sum_univ_two]
    have hIcc0 : -1 ≤ S 0 ∧ S 0 ≤ 1 := by rcases hSA 0 with h | h <;> rw [h] <;> norm_num
    have hIcc1 : -1 ≤ S 1 ∧ S 1 ≤ 1 := by rcases hSA 1 with h | h <;> rw [h] <;> norm_num
    rw [clampedSqLoss_eq_of_mem_Icc hIcc0.1 hIcc0.2,
      clampedSqLoss_eq_of_mem_Icc hIcc1.1 hIcc1.2,
      clampedSqLoss_eq_of_mem_Icc hIcc0.1 hIcc0.2,
      clampedSqLoss_eq_of_mem_Icc hIcc1.1 hIcc1.2]
    have hwHat0 : wHat 0 = (S 0 + S 1) / 2 := by simp [wHat]
    rw [hwHat0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hid : ((w 0 - S 0) ^ 2 / 2 + (w 0 - S 1) ^ 2 / 2) -
        (((S 0 + S 1) / 2 - S 0) ^ 2 / 2 + ((S 0 + S 1) / 2 - S 1) ^ 2 / 2) =
        (w 0 - (S 0 + S 1) / 2) ^ 2 := by ring
    linarith [sq_nonneg (w 0 - (S 0 + S 1) / 2)]
  have h_ineq := hE_bd S hSE wHat hwHat_erm
  rw [hpop wHat, hpop wStar] at h_ineq
  have hwStar0 : wStar 0 = -1 / 3 := by simp [wStar]
  have hwHat0 : wHat 0 = (S 0 + S 1) / 2 := by simp [wHat]
  have h_lhs : 1 / 18 ≤ ((wHat 0 + 1 / 3) ^ 2 / 2 + 4 / 9) -
      ((wStar 0 + 1 / 3) ^ 2 / 2 + 4 / 9) := by
    rw [hwStar0, hwHat0]
    rcases hSA 0 with h0 | h0 <;> rcases hSA 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hlog_inv : Real.log (1 / δ) = t := by
    rw [one_div, show δ⁻¹ = Real.exp t by simp [δ, Real.exp_neg], Real.log_exp]
  have h_rhs : C * (2 : ℝ) ^ 2 * min ((1 : ℝ) + Real.log (1 / δ))
      (Real.log ((2 : ℕ) : ℝ) * Real.log (1 / δ)) / (1 * ((2 : ℕ) : ℝ)) < 1 / 18 := by
    have hmin_le : min ((1 : ℝ) + Real.log (1 / δ))
        (Real.log ((2 : ℕ) : ℝ) * Real.log (1 / δ)) ≤ Real.log 2 * t := by
      rw [hlog_inv, Nat.cast_ofNat]
      exact min_le_right _ _
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc
      C * (2 : ℝ) ^ 2 * min ((1 : ℝ) + Real.log (1 / δ))
          (Real.log ((2 : ℕ) : ℝ) * Real.log (1 / δ)) / (1 * ((2 : ℕ) : ℝ))
          = 2 * C * min ((1 : ℝ) + Real.log (1 / δ))
              (Real.log ((2 : ℕ) : ℝ) * Real.log (1 / δ)) := by
            norm_num; ring
      _ ≤ 2 * C * (Real.log 2 * t) := by
            gcongr
      _ = 2 * Real.log 2 / 100 := by
          dsimp [t]
          have hC_ne : C ≠ 0 := hC.ne'
          field_simp
      _ < 1 / 18 := by linarith
  linarith

end StronglyConvexCorollaryErratum

/-! ### 3. Counterexample for Fixed-`H` Symmetrization Swap -/
/-! Appendix `app:offset_symmetrization_proof`, lines 754–767 -/

section OffsetSymmetrizationSwapErratum

/-- Signed ghost-sample offset process
$(P_n' - P_n)\varepsilon(f(w, Z) - f(w^*, Z)) - \frac{\sigma}{8}(\|w - w^*\|_{\mathsf{H}'}^2 +
\|w - w^*\|_{\mathsf{H}}^2)$ from Appendix `app:offset_symmetrization_proof` (lines 754–761). -/
noncomputable def offsetGhostDiff {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) : ℝ :=
  (rademacherMultiplierAvg p.2 ε (fun z ↦ f w z - f wStar z) -
    rademacherMultiplierAvg p.1 ε (fun z ↦ f w z - f wStar z)) -
    (σ / 8) * (psdSeminormSq (H p.2) (w - wStar) + psdSeminormSq (H p.1) (w - wStar))

/-- Definitional expansion of `offsetGhostDiff`. -/
theorem offsetGhostDiff_def {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ) :
    offsetGhostDiff f H wStar w σ ε = fun p ↦
      (rademacherMultiplierAvg p.2 ε (fun z ↦ f w z - f wStar z) -
        rademacherMultiplierAvg p.1 ε (fun z ↦ f w z - f wStar z)) -
        (σ / 8) * (psdSeminormSq (H p.2) (w - wStar) + psdSeminormSq (H p.1) (w - wStar)) := by
  rfl

/-- Evaluation of `offsetGhostDiff`. -/
@[simp]
theorem offsetGhostDiff_apply {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
    offsetGhostDiff f H wStar w σ ε p =
      (rademacherMultiplierAvg p.2 ε (fun z ↦ f w z - f wStar z) -
        rademacherMultiplierAvg p.1 ε (fun z ↦ f w z - f wStar z)) -
        (σ / 8) * (psdSeminormSq (H p.2) (w - wStar) + psdSeminormSq (H p.1) (w - wStar)) := by
  rfl

/-- Supremum of `offsetGhostDiff` over `w ∈ W`, appearing in lines 765–767 of Appendix
`app:offset_symmetrization_proof`. -/
noncomputable def offsetGhostDiffSup {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) : ℝ :=
  sSup ((fun w ↦ offsetGhostDiff f H wStar w σ ε p) '' W)

/-- Definitional expansion of `offsetGhostDiffSup`. -/
theorem offsetGhostDiffSup_def {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ) :
    offsetGhostDiffSup f W H wStar σ ε = fun p ↦
      sSup ((fun w ↦ offsetGhostDiff f H wStar w σ ε p) '' W) := by
  rfl

/-- Evaluation of `offsetGhostDiffSup`. -/
@[simp]
theorem offsetGhostDiffSup_apply {d n : ℕ} {𝒵 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (ε : Fin n → ℝ)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
    offsetGhostDiffSup f W H wStar σ ε p =
      sSup ((fun w ↦ offsetGhostDiff f H wStar w σ ε p) '' W) := by
  rfl

private noncomputable def quadSqLoss (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (w 0 - z) ^ 2 / 2

private noncomputable def invDiffSqMatrix (S : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / (1 + (S 0 - S 1) ^ 2)

private noncomputable def symSwapCounterMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac (-1) + (ENNReal.ofReal (1 / 2)) • Measure.dirac 1

private lemma invDiffSqMatrix_entry (S : Fin 2 → ℝ) :
    invDiffSqMatrix S 0 0 = 1 / (1 + (S 0 - S 1) ^ 2) := by
  simp [invDiffSqMatrix]

private lemma invDiffSqMatrix_pos (S : Fin 2 → ℝ) : 0 < invDiffSqMatrix S 0 0 := by
  rw [invDiffSqMatrix_entry]
  positivity

private lemma invDiffSqMatrix_le_one (S : Fin 2 → ℝ) : invDiffSqMatrix S 0 0 ≤ 1 := by
  rw [invDiffSqMatrix_entry]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (S 0 - S 1)]) (by positivity)

private lemma invDiffSqMatrix_posSemidef (S : Fin 2 → ℝ) :
    (invDiffSqMatrix S).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, star_trivial]
    have hpos := (invDiffSqMatrix_pos S).le
    nlinarith [sq_nonneg (x 0)]

private lemma continuous_invDiffSqMatrix_entry :
    Continuous (fun S : Fin 2 → ℝ ↦ invDiffSqMatrix S 0 0) := by
  simp_rw [invDiffSqMatrix_entry]
  refine continuous_const.div (continuous_const.add (((continuous_apply 0).sub
    (continuous_apply 1)).pow 2)) fun S ↦ ?_
  positivity

private lemma symSwapCounter_hasLocalNormCondition :
    HasLocalNormCondition symSwapCounterMeasure
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      quadSqLoss invDiffSqMatrix 1 5 := by
  have : IsProbabilityMeasure symSwapCounterMeasure :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure
  refine hasLocalNormCondition_iff.mpr ⟨inferInstance, by norm_num,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall 0 1,
    one_pos, by norm_num, ?_, ?_, ?_, ?_, invDiffSqMatrix_posSemidef, ?_⟩
  · intro w _
    exact (((continuous_const.sub continuous_id).pow 2).div_const 2).measurable
  · intro w _
    have hint1 : Integrable (fun z ↦ quadSqLoss w z)
        ((ENNReal.ofReal (1 / 2)) • Measure.dirac (-1)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable (fun z ↦ quadSqLoss w z)
        ((ENNReal.ofReal (1 / 2)) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    exact hint1.add_measure hint2
  · change Measurable (fun S (i j : Fin 1) ↦ invDiffSqMatrix S i j)
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    fin_cases i; fin_cases j
    exact continuous_invDiffSqMatrix_entry.measurable
  · intro i j
    fin_cases i; fin_cases j
    change Integrable (fun S : Fin 2 → ℝ ↦ invDiffSqMatrix S 0 0) μ
    refine Integrable.of_bound continuous_invDiffSqMatrix_entry.aestronglyMeasurable
      (1 : ℝ) (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (invDiffSqMatrix_pos S).le]
    exact invDiffSqMatrix_le_one S
  · have hae_S : ∀ᵐ S ∂μ, ∀ i : Fin 2, S i = -1 ∨ S i = 1 :=
      ae_pi_mem_two_point (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [hae_S] with S hS
    refine ⟨?_, ?_⟩
    · rw [strongConvexWithSeminorm_iff]
      intro u _ v _ α hα0 hα1
      have hquad_S : psdSeminormSq (invDiffSqMatrix S) (u - v) ≤ (u 0 - v 0) ^ 2 := by
        rw [psdSeminormSq_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          PiLp.sub_apply]
        have hle1 := invDiffSqMatrix_le_one S
        have hsq_nn : 0 ≤ (u 0 - v 0) ^ 2 := sq_nonneg _
        nlinarith
      have hsc_1 : empiricalRisk quadSqLoss S (α • u + (1 - α) • v) =
          α * empiricalRisk quadSqLoss S u + (1 - α) * empiricalRisk quadSqLoss S v -
            1 * α * (1 - α) / 2 * (u 0 - v 0) ^ 2 := by
        simp only [empiricalRisk_apply, quadSqLoss, Fin.sum_univ_two, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      have hcoef : 0 ≤ 1 * α * (1 - α) / 2 := by positivity
      nlinarith
    · intro u hu v hv
      have hu0 : |u 0| ≤ 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        exact (PiLp.norm_apply_le u 0).trans hu
      have hv0 : |v 0| ≤ 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact (PiLp.norm_apply_le v 0).trans hv
      have hH_ge : (1 / 5 : ℝ) ≤ invDiffSqMatrix S 0 0 := by
        rw [invDiffSqMatrix_entry]
        have h0 : |S 0| ≤ 1 := by rcases hS 0 with h | h <;> simp [h]
        have h1 : |S 1| ≤ 1 := by rcases hS 1 with h | h <;> simp [h]
        have hdiff_abs : |S 0 - S 1| ≤ 2 := by linarith [abs_sub (S 0) (S 1)]
        have hdiff_sq : (S 0 - S 1) ^ 2 ≤ 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (S 0 - S 1)]
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hterm : ∀ i : Fin 2, (quadSqLoss u (S i) - quadSqLoss v (S i)) ^ 2 ≤
          4 * (u 0 - v 0) ^ 2 := fun i ↦ by
        have hi_abs : |S i| ≤ 1 := by rcases hS i with h | h <;> simp [h]
        have hmid : |(u 0 + v 0) / 2 - S i| ≤ 2 := by
          have h1 : |(u 0 + v 0) / 2| ≤ 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (u 0) (v 0)]
          linarith [abs_sub ((u 0 + v 0) / 2) (S i)]
        have hmid_sq : ((u 0 + v 0) / 2 - S i) ^ 2 ≤ 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((u 0 + v 0) / 2 - S i)]
        have hdiff : quadSqLoss u (S i) - quadSqLoss v (S i) =
            ((u 0 + v 0) / 2 - S i) * (u 0 - v 0) := by
          simp only [quadSqLoss]; ring
        rw [hdiff, mul_pow]
        exact mul_le_mul_of_nonneg_right hmid_sq (sq_nonneg _)
      have hemp_le : ProbabilityTheory.empiricalExpectation S
          (fun z ↦ (quadSqLoss u z - quadSqLoss v z) ^ 2) ≤ 4 * (u 0 - v 0) ^ 2 := by
        rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_two]
        linarith [hterm 0, hterm 1]
      have hrhs_ge : 5 * (u 0 - v 0) ^ 2 ≤
          (5 : ℝ) ^ 2 * psdSeminormSq (invDiffSqMatrix S) (u - v) := by
        rw [psdSeminormSq_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          PiLp.sub_apply]
        nlinarith [sq_nonneg (u 0 - v 0)]
      linarith [sq_nonneg (u 0 - v 0)]

private lemma symSwapCounter_isPopMinimizer :
    IsPopMinimizer symSwapCounterMeasure quadSqLoss
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) 0 := by
  refine isPopMinimizer_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun w _ ↦ ?_⟩
  simp only [ProbabilityTheory.populationRisk_apply]
  have hm : ∀ u : EuclideanSpace ℝ (Fin 1), Measurable (fun z : ℝ ↦ quadSqLoss u z) := fun u ↦
    (((continuous_const.sub continuous_id).pow 2).div_const 2).measurable
  change (∫ z, quadSqLoss 0 z ∂((ENNReal.ofReal (1 / 2)) • Measure.dirac (-1) +
      (ENNReal.ofReal (1 / 2)) • Measure.dirac 1)) ≤
    ∫ z, quadSqLoss w z ∂((ENNReal.ofReal (1 / 2)) • Measure.dirac (-1) +
      (ENNReal.ofReal (1 / 2)) • Measure.dirac 1)
  rw [integral_two_dirac (by norm_num) (by norm_num) (hm 0),
    integral_two_dirac (by norm_num) (by norm_num) (hm w)]
  simp only [quadSqLoss, PiLp.zero_apply]
  nlinarith [sq_nonneg (w 0)]

private lemma offsetGhostDiff_quadSqLoss_formula (ε : Fin 2 → ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : EuclideanSpace ℝ (Fin 1)) :
    offsetGhostDiff quadSqLoss invDiffSqMatrix 0 u 1 ε p =
      ((1 / 2 : ℝ) * (ε 0 * (p.1 0 - p.2 0) + ε 1 * (p.1 1 - p.2 1))) * u 0 -
        ((1 / 8 : ℝ) * (invDiffSqMatrix p.2 0 0 + invDiffSqMatrix p.1 0 0)) * u 0 ^ 2 := by
  simp only [offsetGhostDiff_apply, rademacherMultiplierAvg_apply, quadSqLoss, Fin.sum_univ_two,
    PiLp.zero_apply, sub_zero, psdSeminormSq_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton]
  norm_num
  ring

private lemma offsetGhostDiff_quadSqLoss_ones_le_seven_fourths
    {S S' : Fin 2 → ℝ} (hS : ∀ i : Fin 2, S i = -1 ∨ S i = 1)
    (hS' : ∀ i : Fin 2, S' i = -1 ∨ S' i = 1)
    {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    offsetGhostDiff quadSqLoss invDiffSqMatrix 0 u 1 (fun _ ↦ 1) (S, S') ≤ 7 / 4 := by
  rw [offsetGhostDiff_quadSqLoss_formula]
  have hu0_abs : |u 0| ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact (PiLp.norm_apply_le u 0).trans hu
  obtain ⟨hu_ge, hu_le⟩ := abs_le.mp hu0_abs
  have hS0 := hS 0
  have hS1 := hS 1
  have hS'0 := hS' 0
  have hS'1 := hS' 1
  rcases hS0 with h | h <;> rcases hS1 with h' | h' <;> rcases hS'0 with k | k <;>
    rcases hS'1 with k' | k' <;>
    simp only [h, h', k, k', invDiffSqMatrix_entry] <;>
    norm_num <;>
    nlinarith [sq_nonneg (u 0),
      mul_nonneg (sub_nonneg.mpr hu_le) (by linarith : 0 ≤ 7 / 4 - u 0 / 4),
      mul_nonneg (by linarith : 0 ≤ 1 + u 0) (by linarith : 0 ≤ 7 / 4 + u 0 / 4)]

private lemma symSwapCounter_prod_singleton_pos :
    0 < ((Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure).prod
      (Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure))
        {(![-1, 1], ![1, -1])} := by
  have : IsProbabilityMeasure symSwapCounterMeasure :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure
  have hsing : ({(![-1, 1], ![1, -1])} : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
      {![-1, 1]} ×ˢ {![1, -1]} := by
    ext p
    simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod]
  have hm1 : μ {![-1, 1]} = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [Measure.pi_singleton, Fin.prod_univ_two]
    simp [symSwapCounterMeasure, Measure.dirac_apply']
    norm_num
  have hm2 : μ {![1, -1]} = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [Measure.pi_singleton, Fin.prod_univ_two]
    simp [symSwapCounterMeasure, Measure.dirac_apply']
    norm_num
  rw [hm1, hm2]
  positivity

private lemma measurable_offsetGhostDiff_quadSqLoss (ε : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    Measurable (offsetGhostDiff quadSqLoss invDiffSqMatrix 0 u 1 ε) := by
  have heq : offsetGhostDiff quadSqLoss invDiffSqMatrix 0 u 1 ε = fun p ↦
      ((1 / 2 : ℝ) * (ε 0 * (p.1 0 - p.2 0) + ε 1 * (p.1 1 - p.2 1))) * u 0 -
        ((1 / 8 : ℝ) * (invDiffSqMatrix p.2 0 0 + invDiffSqMatrix p.1 0 0)) * u 0 ^ 2 :=
    funext (offsetGhostDiff_quadSqLoss_formula ε · u)
  rw [heq]
  have hcont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      ((1 / 2 : ℝ) * (ε 0 * (p.1 0 - p.2 0) + ε 1 * (p.1 1 - p.2 1))) * u 0 -
        ((1 / 8 : ℝ) * (invDiffSqMatrix p.2 0 0 + invDiffSqMatrix p.1 0 0)) * u 0 ^ 2) := by
    refine Continuous.sub ?_ ?_
    · exact (continuous_const.mul ((continuous_const.mul ((continuous_apply 0).comp
        continuous_fst |>.sub ((continuous_apply 0).comp continuous_snd))).add
        (continuous_const.mul ((continuous_apply 1).comp continuous_fst |>.sub
        ((continuous_apply 1).comp continuous_snd))))).mul continuous_const
    · exact (continuous_const.mul ((continuous_invDiffSqMatrix_entry.comp continuous_snd).add
        (continuous_invDiffSqMatrix_entry.comp continuous_fst))).mul continuous_const
  exact hcont.measurable

private lemma offsetGhostDiffSup_quadSqLoss_eq (ε : Fin 2 → ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let a : ℝ := (1 / 2 : ℝ) * (ε 0 * (p.1 0 - p.2 0) + ε 1 * (p.1 1 - p.2 1))
    let c : ℝ := (1 / 8 : ℝ) * (invDiffSqMatrix p.2 0 0 + invDiffSqMatrix p.1 0 0)
    offsetGhostDiffSup quadSqLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      invDiffSqMatrix 0 1 ε p =
      if |a| ≤ 2 * c then a ^ 2 / (4 * c) else |a| - c := by
  intro a c
  have hc_pos : 0 < c := by
    have h1 := invDiffSqMatrix_pos p.1
    have h2 := invDiffSqMatrix_pos p.2
    dsimp [c]
    positivity
  rw [offsetGhostDiffSup_apply]
  have himg_ne : ((fun w ↦ offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε p) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le himg_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [offsetGhostDiff_quadSqLoss_formula]
    change a * w 0 - c * w 0 ^ 2 ≤ if |a| ≤ 2 * c then a ^ 2 / (4 * c) else |a| - c
    have hw0_abs : |w 0| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (PiLp.norm_apply_le w 0).trans hw
    obtain ⟨hw_ge, hw_le⟩ := abs_le.mp hw0_abs
    split_ifs with hle
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * c * w 0 - a)]
    · rw [not_le] at hle
      rcases lt_or_ge a 0 with ha_neg | ha_nn
      · rw [abs_of_neg ha_neg] at hle ⊢
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + w 0) (by linarith : 0 ≤ -a - 2 * c),
          mul_nonneg hc_pos.le (sq_nonneg (1 + w 0))]
      · rw [abs_of_nonneg ha_nn] at hle ⊢
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - w 0) (by linarith : 0 ≤ a - 2 * c),
          mul_nonneg hc_pos.le (sq_nonneg (1 - w 0))]
  · split_ifs with hle
    · let t : ℝ := a / (2 * c)
      have ht_mem : EuclideanSpace.single (0 : Fin 1) t ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        have ht_abs : |t| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * c)]
          exact (div_le_one (by positivity)).mpr hle
        simpa [Metric.mem_closedBall, dist_zero_right] using ht_abs
      have hbdd : BddAbove ((fun w ↦ offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε p) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
        refine ⟨a ^ 2 / (4 * c), ?_⟩
        rintro _ ⟨w, _, rfl⟩
        dsimp only
        rw [offsetGhostDiff_quadSqLoss_formula]
        change a * w 0 - c * w 0 ^ 2 ≤ a ^ 2 / (4 * c)
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * c * w 0 - a)]
      refine (le_csSup hbdd ⟨EuclideanSpace.single 0 t, ht_mem, rfl⟩).trans_eq' ?_
      dsimp only
      rw [offsetGhostDiff_quadSqLoss_formula]
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]
      dsimp [t]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp
      ring
    · rw [not_le] at hle
      let t : ℝ := if 0 ≤ a then 1 else -1
      have ht_mem : EuclideanSpace.single (0 : Fin 1) t ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        have ht_abs : |t| ≤ 1 := by
          by_cases ha : 0 ≤ a <;> simp [t, ha]
        simpa [Metric.mem_closedBall, dist_zero_right] using ht_abs
      have hbdd : BddAbove ((fun w ↦ offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε p) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
        refine ⟨|a| - c, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        dsimp only
        rw [offsetGhostDiff_quadSqLoss_formula]
        change a * w 0 - c * w 0 ^ 2 ≤ |a| - c
        have hw0_abs : |w 0| ≤ 1 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hw
          exact (PiLp.norm_apply_le w 0).trans hw
        obtain ⟨hw_ge, hw_le⟩ := abs_le.mp hw0_abs
        rcases lt_or_ge a 0 with ha_neg | ha_nn
        · rw [abs_of_neg ha_neg] at hle ⊢
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + w 0) (by linarith : 0 ≤ -a - 2 * c),
            mul_nonneg hc_pos.le (sq_nonneg (1 + w 0))]
        · rw [abs_of_nonneg ha_nn] at hle ⊢
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - w 0) (by linarith : 0 ≤ a - 2 * c),
            mul_nonneg hc_pos.le (sq_nonneg (1 - w 0))]
      refine (le_csSup hbdd ⟨EuclideanSpace.single 0 t, ht_mem, rfl⟩).trans_eq' ?_
      dsimp only
      rw [offsetGhostDiff_quadSqLoss_formula]
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]
      by_cases ha : 0 ≤ a
      · simp only [t, ha, ↓reduceIte, abs_of_nonneg ha]
        dsimp [a, c]
        ring
      · simp only [t, ha, ↓reduceIte, abs_of_neg (lt_of_not_ge ha)]
        dsimp [a, c]
        ring

private lemma measurable_offsetGhostDiffSup_quadSqLoss (ε : Fin 2 → ℝ) :
    Measurable (offsetGhostDiffSup quadSqLoss
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) invDiffSqMatrix 0 1 ε) := by
  let a : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun p ↦
    (1 / 2 : ℝ) * (ε 0 * (p.1 0 - p.2 0) + ε 1 * (p.1 1 - p.2 1))
  let c : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun p ↦
    (1 / 8 : ℝ) * (invDiffSqMatrix p.2 0 0 + invDiffSqMatrix p.1 0 0)
  have heq : offsetGhostDiffSup quadSqLoss
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) invDiffSqMatrix 0 1 ε = fun p ↦
      if |a p| ≤ 2 * c p then a p ^ 2 / (4 * c p) else |a p| - c p :=
    funext (offsetGhostDiffSup_quadSqLoss_eq ε)
  rw [heq]
  have ha_cont : Continuous a :=
    continuous_const.mul ((continuous_const.mul ((continuous_apply 0).comp continuous_fst |>.sub
      ((continuous_apply 0).comp continuous_snd))).add
      (continuous_const.mul ((continuous_apply 1).comp continuous_fst |>.sub
      ((continuous_apply 1).comp continuous_snd))))
  have hc_cont : Continuous c :=
    continuous_const.mul ((continuous_invDiffSqMatrix_entry.comp continuous_snd).add
      (continuous_invDiffSqMatrix_entry.comp continuous_fst))
  have ha_meas : Measurable a := ha_cont.measurable
  have hc_meas : Measurable c := hc_cont.measurable
  have habs_meas : Measurable (fun p ↦ |a p|) := ha_cont.abs.measurable
  refine Measurable.ite ?_ ((ha_meas.pow_const 2).div (hc_meas.const_mul 4))
    (habs_meas.sub hc_meas)
  exact measurableSet_le habs_meas (hc_meas.const_mul 2)

private lemma symSwapCounter_prod_compl_null :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure
    let G : Set (Fin 2 → ℝ) := {S | ∀ i : Fin 2, S i = -1 ∨ S i = 1}
    (μ.prod μ) (G ×ˢ G)ᶜ = 0 := by
  have : IsProbabilityMeasure symSwapCounterMeasure :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  intro μ G
  have hG_compl : μ Gᶜ = 0 :=
    ae_iff.mp (ae_pi_mem_two_point (by norm_num) (by norm_num) (by norm_num))
  have hsub : (G ×ˢ G)ᶜ ⊆ (Prod.fst ⁻¹' Gᶜ) ∪ (Prod.snd ⁻¹' Gᶜ) := by
    intro p hp
    by_cases h1 : p.1 ∈ G
    · right; intro h2; exact hp ⟨h1, h2⟩
    · left; exact h1
  have hG_meas : MeasurableSet Gᶜ := by
    have hG_eq : G = ⋂ i : Fin 2, Function.eval i ⁻¹' ({-1} ∪ {1}) := by
      ext S
      simp only [G, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_iInter,
        Set.mem_preimage, Function.eval, Set.mem_union, Set.mem_singleton_iff, or_comm]
    rw [hG_eq]
    exact (MeasurableSet.iInter fun i ↦ (measurable_pi_apply i)
      ((measurableSet_singleton (-1)).union (measurableSet_singleton 1))).compl
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [(measurePreserving_fst (μ := μ) (ν := μ)).measure_preimage
      hG_meas.nullMeasurableSet]
    exact hG_compl
  · rw [(measurePreserving_snd (μ := μ) (ν := μ)).measure_preimage
      hG_meas.nullMeasurableSet]
    exact hG_compl

/-- **Erratum (`app:offset_symmetrization_proof`, lines 754–761)**: Even under
`HasLocalNormCondition` on a compact convex set $\mathcal{W}$ with population minimizer $w^*$,
the signed shifted ghost-sample difference
$(P_n' - P_n) \varepsilon (f(w, Z) - f(w^*, Z)) - \frac{\sigma}{8}(\|w - w^*\|_{\mathsf{H}'}^2 +
\|w - w^*\|_{\mathsf{H}}^2)$ need not have the same distribution as for $\varepsilon \equiv 1$. -/
theorem erratum_offset_symmetrization_fixed_H_swap_false :
    ¬ ∀ {d n : ℕ} {𝒵 : Type} [MeasurableSpace 𝒵] {P : Measure 𝒵}
      {W : Set (EuclideanSpace ℝ (Fin d))} (_ : IsCompact W)
      {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
      {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ},
      HasLocalNormCondition P W f H σ L →
      ∀ {wStar : EuclideanSpace ℝ (Fin d)}, IsPopMinimizer P f W wStar →
      ∀ {w : EuclideanSpace ℝ (Fin d)}, w ∈ W →
      ∀ (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
        Measure.map (offsetGhostDiff f H wStar w σ ε)
          ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) =
        Measure.map (offsetGhostDiff f H wStar w σ (fun _ ↦ 1))
          ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  intro hclaim
  have : IsProbabilityMeasure symSwapCounterMeasure :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hw : w ∈ W := by
    simp [w, W, Metric.mem_closedBall, dist_zero_right]
  let ε : Fin 2 → ℝ := ![-1, 1]
  have hε : ∀ i : Fin 2, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    fin_cases i <;> simp [ε]
  have heq := hclaim (isCompact_closedBall 0 1) symSwapCounter_hasLocalNormCondition
    symSwapCounter_isPopMinimizer hw ε hε
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure
  let ν : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := μ.prod μ
  have heval := congrArg (fun m : Measure ℝ ↦ m (Set.Ioi (7 / 4 : ℝ))) heq
  rw [Measure.map_apply (measurable_offsetGhostDiff_quadSqLoss ε w) measurableSet_Ioi,
    Measure.map_apply (measurable_offsetGhostDiff_quadSqLoss (fun _ ↦ 1) w) measurableSet_Ioi]
    at heval
  have h_rhs_zero : ν ((offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 (fun _ ↦ 1)) ⁻¹'
      Set.Ioi (7 / 4 : ℝ)) = 0 := by
    let G : Set (Fin 2 → ℝ) := {S | ∀ i : Fin 2, S i = -1 ∨ S i = 1}
    have hGG_compl : ν (G ×ˢ G)ᶜ = 0 := symSwapCounter_prod_compl_null
    have hsub_pre : (offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 (fun _ ↦ 1)) ⁻¹'
        Set.Ioi (7 / 4 : ℝ) ⊆ (G ×ˢ G)ᶜ := by
      intro p hp hGG
      have hle := offsetGhostDiff_quadSqLoss_ones_le_seven_fourths hGG.1 hGG.2 hw
      exact not_lt_of_ge hle hp
    exact measure_mono_null hsub_pre hGG_compl
  have h_lhs_pos : 0 < ν ((offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε) ⁻¹'
      Set.Ioi (7 / 4 : ℝ)) := by
    have hsub : {(![-1, 1], ![1, -1])} ⊆
        (offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε) ⁻¹' Set.Ioi (7 / 4 : ℝ) := by
      intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      change (7 / 4 : ℝ) < offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε (![-1, 1], ![1, -1])
      rw [offsetGhostDiff_quadSqLoss_formula]
      simp [ε, w, invDiffSqMatrix_entry]
      norm_num
    exact lt_of_lt_of_le symSwapCounter_prod_singleton_pos (measure_mono hsub)
  rw [heval, h_rhs_zero] at h_lhs_pos
  exact lt_irrefl _ h_lhs_pos

/-- **Erratum (`app:offset_symmetrization_proof`, lines 765–767)**: Taking the supremum over
$\mathcal{W}$ does not repair the fixed-$\mathsf{H}$ distributional invariance step. -/
theorem erratum_offset_symmetrization_fixed_H_sup_swap_false :
    ¬ ∀ {d n : ℕ} {𝒵 : Type} [MeasurableSpace 𝒵] {P : Measure 𝒵}
      {W : Set (EuclideanSpace ℝ (Fin d))} (_ : IsCompact W)
      {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
      {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ},
      HasLocalNormCondition P W f H σ L →
      ∀ {wStar : EuclideanSpace ℝ (Fin d)}, IsPopMinimizer P f W wStar →
      ∀ (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
        Measure.map (offsetGhostDiffSup f W H wStar σ ε)
          ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) =
        Measure.map (offsetGhostDiffSup f W H wStar σ (fun _ ↦ 1))
          ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  intro hclaim
  have : IsProbabilityMeasure symSwapCounterMeasure :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hw : w ∈ W := by
    simp [w, W, Metric.mem_closedBall, dist_zero_right]
  let ε : Fin 2 → ℝ := ![-1, 1]
  have hε : ∀ i : Fin 2, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    fin_cases i <;> simp [ε]
  have heq := hclaim (isCompact_closedBall 0 1) symSwapCounter_hasLocalNormCondition
    symSwapCounter_isPopMinimizer ε hε
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ symSwapCounterMeasure
  let ν : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := μ.prod μ
  have heval := congrArg (fun m : Measure ℝ ↦ m (Set.Ioi (7 / 4 : ℝ))) heq
  rw [Measure.map_apply (measurable_offsetGhostDiffSup_quadSqLoss ε) measurableSet_Ioi,
    Measure.map_apply (measurable_offsetGhostDiffSup_quadSqLoss (fun _ ↦ 1)) measurableSet_Ioi]
    at heval
  have h_rhs_zero : ν ((offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 (fun _ ↦ 1)) ⁻¹'
      Set.Ioi (7 / 4 : ℝ)) = 0 := by
    let G : Set (Fin 2 → ℝ) := {S | ∀ i : Fin 2, S i = -1 ∨ S i = 1}
    have hGG_compl : ν (G ×ˢ G)ᶜ = 0 := symSwapCounter_prod_compl_null
    have hsub_pre : (offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 (fun _ ↦ 1)) ⁻¹'
        Set.Ioi (7 / 4 : ℝ) ⊆ (G ×ˢ G)ᶜ := by
      intro p hp hGG
      have hle : offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 (fun _ ↦ 1) p ≤ 7 / 4 := by
        rw [offsetGhostDiffSup_apply]
        refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        exact offsetGhostDiff_quadSqLoss_ones_le_seven_fourths hGG.1 hGG.2 hu
      exact not_lt_of_ge hle hp
    exact measure_mono_null hsub_pre hGG_compl
  have h_lhs_pos : 0 < ν ((offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 ε) ⁻¹'
      Set.Ioi (7 / 4 : ℝ)) := by
    have hsub : {(![-1, 1], ![1, -1])} ⊆
        (offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 ε) ⁻¹' Set.Ioi (7 / 4 : ℝ) := by
      intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      change (7 / 4 : ℝ) <
        offsetGhostDiffSup quadSqLoss W invDiffSqMatrix 0 1 ε (![-1, 1], ![1, -1])
      rw [offsetGhostDiffSup_apply]
      have hbdd : BddAbove ((fun u ↦ offsetGhostDiff quadSqLoss invDiffSqMatrix 0 u 1 ε
          (![-1, 1], ![1, -1])) '' W) := by
        let a : ℝ := (1 / 2 : ℝ) * (ε 0 * ((-1 : ℝ) - 1) + ε 1 * (1 - (-1 : ℝ)))
        let c : ℝ := (1 / 8 : ℝ) * (invDiffSqMatrix ![1, -1] 0 0 + invDiffSqMatrix ![-1, 1] 0 0)
        refine ⟨a ^ 2 / (4 * c), ?_⟩
        rintro _ ⟨u, _, rfl⟩
        dsimp only
        rw [offsetGhostDiff_quadSqLoss_formula]
        have hc : 0 < c := by
          have h1 := invDiffSqMatrix_pos ![-1, 1]
          have h2 := invDiffSqMatrix_pos ![1, -1]
          dsimp [c]
          positivity
        change a * u 0 - c * u 0 ^ 2 ≤ a ^ 2 / (4 * c)
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * c * u 0 - a)]
      have hval : offsetGhostDiff quadSqLoss invDiffSqMatrix 0 w 1 ε (![-1, 1], ![1, -1]) =
          39 / 20 := by
        rw [offsetGhostDiff_quadSqLoss_formula]
        simp [ε, w, invDiffSqMatrix_entry]
        norm_num
      have hle := le_csSup hbdd ⟨w, hw, rfl⟩
      linarith
    exact lt_of_lt_of_le symSwapCounter_prod_singleton_pos (measure_mono hsub)
  rw [heval, h_rhs_zero] at h_lhs_pos
  exact lt_irrefl _ h_lhs_pos

end OffsetSymmetrizationSwapErratum

end Papers.arxiv_2302_10726

end
