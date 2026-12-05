module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.SamplingMoments
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.FedAvgOneStep

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Noisy-FedAvg` Ergodic Convergence Analysis

This module formalizes the Bounded Client Dissimilarity predicate and its univariate quadratic
counterexample, the geometric round-sampling distribution via
`ProbabilityTheory.stepWeightedMeasure`, and the full non-convex ergodic convergence proof chain
for `Noisy-FedAvg` (`arXiv:2307.07406v1`, Section III-B) in a real Hilbert space `H` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.HasBoundedClientDissimilarity`,
  `Papers.arxiv_2307_07406.remark1LocalObj`, `Papers.arxiv_2307_07406.remark1LocalGrad`,
  `Papers.arxiv_2307_07406.remark1_hasLipschitzGrad`,
  `Papers.arxiv_2307_07406.remark1_globalObj_eq`,
  `Papers.arxiv_2307_07406.remark1_client_grad_diff_sq_eq`,
  `Papers.arxiv_2307_07406.remark1_not_hasBoundedClientDissimilarity`: Bounded Client
  Dissimilarity (`BCD`) condition and quadratic heterogeneous family violating `BCD` for every
  finite bound `G`.
* `Papers.arxiv_2307_07406.fedAvgRoundWeight_nonneg`,
  `Papers.arxiv_2307_07406.sum_fedAvgRoundWeight_eq_one`,
  `Papers.arxiv_2307_07406.fedAvgRoundMeasure`,
  `Papers.arxiv_2307_07406.fedAvgJointMeasure`,
  `Papers.arxiv_2307_07406.integral_grad_sq_fedAvgJointMeasure_eq`: geometric round-sampling
  probability distribution on `Fin K` and joint product-measure expectation identity.
* `Papers.arxiv_2307_07406.client_grad_avg_le_two_L_obj_sub_sInf`,
  `Papers.arxiv_2307_07406.client_grad_avg_le_two_L_obj`: client-averaged squared gradient bound
  via `L`-smoothness and non-negativity without Bounded Client Dissimilarity.
* `Papers.arxiv_2307_07406.noisyFedAvg_recursion_unfold`,
  `Papers.arxiv_2307_07406.noisyFedAvg_ergodic_step_bound_of_scale`,
  `Papers.arxiv_2307_07406.noisyFedAvg_convergence_of_scale`: multi-round geometric unfolding and
  scale-parametric ergodic convergence bounds.
* `Papers.arxiv_2307_07406.noisyFedAvg_convergence`,
  `Papers.arxiv_2307_07406.noisyFedAvg_convergence_jointMeasure`,
  `Papers.arxiv_2307_07406.noisyFedAvg_convergence_uniform_round_var`,
  `Papers.arxiv_2307_07406.noisyFedAvg_convergence_alg1`: main non-convex convergence theorems
  for step-size-scaled (`c = η`) and unscaled (`c = 1`) uplink noise aggregation.

## Source correspondence

* Section III, and Remark 1 (`\label{eq:f_n}`, `root_one_column.tex`, lines 287–290, 479–506):
  `HasBoundedClientDissimilarity`, `remark1LocalObj`, `remark1LocalGrad`,
  `remark1_hasLipschitzGrad`, `remark1_globalObj_eq`, `remark1_client_grad_diff_sq_eq`,
  `remark1_not_hasBoundedClientDissimilarity`.
* Section III-B, `\label{thm-noisy-fedavg}` (`root_one_column.tex`, lines 460–476, 511–625):
  `fedAvgRoundMeasure`, `fedAvgJointMeasure`, `integral_grad_sq_fedAvgJointMeasure_eq`,
  `client_grad_avg_le_two_L_obj_sub_sInf`, `client_grad_avg_le_two_L_obj`,
  `noisyFedAvg_recursion_unfold`, `noisyFedAvg_ergodic_step_bound_of_scale`,
  `noisyFedAvg_convergence_of_scale`, `noisyFedAvg_convergence`,
  `noisyFedAvg_convergence_jointMeasure`, `noisyFedAvg_convergence_uniform_round_var`,
  `noisyFedAvg_convergence_alg1`.

## Formalization Notes

* In `arXiv:2307.07406v1`, `\label{alg:noisy-fed-avg}`
  aggregates unscaled uplink noise `e_k^{(i)}` (`c = 1`), whereas Appendix equation
  `\label{eq:feb28-1}` scales `e_k^{(i)}` by `η_k` (`c = η`). Both models are formalized via
  `noisyFedAvg_convergence_of_scale`: `noisyFedAvg_convergence` (`c = η`) yields the exact
  right-hand side of `\label{thm-noisy-fedavg}`, and `noisyFedAvg_convergence_alg1` (`c = 1`)
  establishes the corresponding bound for `NoisyFedAvgSystem.globalIterate` with uplink prefactor
  `4 * γ * L ^ 2 / (r * √(r * K))`.
* In `root_one_column.tex`, line 563, the proof invokes `η (E - 1) / 2 > η E / 4`, which does not
  hold at `E = 1` (or with strict inequality at `E = 2`). Retaining the full `- η E / 2` descent
  rate from `noisyFedAvg_oneStep_bound_of_scale` gives `η E / 4 ≤ η E / 2` unconditionally for all
  `E ≥ 1`.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped BigOperators RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

/-! ### Bounded client dissimilarity and univariate quadratic counterexample -/

section BoundedClientDissimilarity

/-- Bounded Client Dissimilarity predicate requiring `‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ G ^ 2`
uniformly across all clients `i : Fin n` and parameters `w : H`. -/
def HasBoundedClientDissimilarity {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (gradF : Fin n → H → H) (G : ℝ) : Prop :=
  ∀ (i : Fin n) (w : H), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ G ^ 2

/-- Definitional expansion of `HasBoundedClientDissimilarity`. -/
theorem hasBoundedClientDissimilarity_def {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (gradF : Fin n → H → H) (G : ℝ) :
    HasBoundedClientDissimilarity gradF G =
      (∀ (i : Fin n) (w : H), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ G ^ 2) := by rfl

/-- Pointwise characterization of `HasBoundedClientDissimilarity`. -/
@[simp, grind =]
theorem hasBoundedClientDissimilarity_iff {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (gradF : Fin n → H → H) (G : ℝ) :
    HasBoundedClientDissimilarity gradF G ↔
      ∀ (i : Fin n) (w : H), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ G ^ 2 := by rfl

/-- Heterogeneous univariate quadratic client objective assigning `(1 / 2) * w ^ 2` to clients
`i.1 + 1 < n` and `w ^ 2` to the final client. -/
noncomputable def remark1LocalObj (n : ℕ) (i : Fin n) (w : ℝ) : ℝ :=
  if i.1 + 1 < n then (1 / 2 : ℝ) * w ^ 2 else w ^ 2

/-- Definitional expansion of `remark1LocalObj`. -/
theorem remark1LocalObj_def (n : ℕ) (i : Fin n) (w : ℝ) :
    remark1LocalObj n i w = if i.1 + 1 < n then (1 / 2 : ℝ) * w ^ 2 else w ^ 2 := by rfl

/-- Evaluation of `remark1LocalObj` at `w`. -/
@[simp, grind =]
theorem remark1LocalObj_apply (n : ℕ) (i : Fin n) (w : ℝ) :
    remark1LocalObj n i w = if i.1 + 1 < n then (1 / 2 : ℝ) * w ^ 2 else w ^ 2 := by rfl

/-- Gradient of `remark1LocalObj n i`, equal to `w` for `i.1 + 1 < n` and `2 * w` otherwise. -/
noncomputable def remark1LocalGrad (n : ℕ) (i : Fin n) (w : ℝ) : ℝ :=
  if i.1 + 1 < n then w else 2 * w

/-- Definitional expansion of `remark1LocalGrad`. -/
theorem remark1LocalGrad_def (n : ℕ) (i : Fin n) (w : ℝ) :
    remark1LocalGrad n i w = if i.1 + 1 < n then w else 2 * w := by rfl

/-- Evaluation of `remark1LocalGrad` at `w`. -/
@[simp, grind =]
theorem remark1LocalGrad_apply (n : ℕ) (i : Fin n) (w : ℝ) :
    remark1LocalGrad n i w = if i.1 + 1 < n then w else 2 * w := by rfl

/-- Every client objective `remark1LocalObj n i` is `2`-smooth with gradient
`remark1LocalGrad n i`. -/
theorem remark1_hasLipschitzGrad (n : ℕ) (i : Fin n) :
    TauCeti.HasLipschitzGrad 2 (remark1LocalObj n i) (remark1LocalGrad n i) := by
  refine ⟨by norm_num, fun w ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hi : i.1 + 1 < n
    · have hfn : remark1LocalObj n i = fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 := by
        ext z; simp [hi]
      rw [hfn]
      simp only [remark1LocalGrad_apply, hi, ↓reduceIte]
      have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) w w := by
        simpa using ((hasDerivAt_pow 2 w).const_mul (1 / 2 : ℝ))
      have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w = innerSL ℝ w := by
        ext; simp
      rw [← hclm]
      exact hd.hasFDerivAt
    · have hfn : remark1LocalObj n i = fun z : ℝ ↦ z ^ 2 := by
        ext z; simp [hi]
      rw [hfn]
      simp only [remark1LocalGrad_apply, hi, ↓reduceIte]
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * w) w := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 w
      have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * w) = innerSL ℝ (2 * w) := by
        ext; simp [mul_comm]
      rw [← hclm]
      exact hd.hasFDerivAt
  · by_cases hi : i.1 + 1 < n
    · simp only [remark1LocalGrad_apply, hi, ↓reduceIte]
      linarith [norm_nonneg (x - y)]
    · simp only [remark1LocalGrad_apply, hi, ↓reduceIte]
      have hsub : 2 * x - 2 * y = (2 : ℝ) • (x - y) := by simp [smul_eq_mul]; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sum_ite_lt_pred {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    (∑ i : Fin n, if i.1 + 1 < n then a else b) = ((n : ℝ) - 1) * a + b := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hinit : ∀ j : Fin m, (if (Fin.castSucc j).1 + 1 < m + 1 then a else b) = a := by
      intro j
      have hj : (Fin.castSucc j).1 + 1 < m + 1 := by
        rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt
      simp only [hj, ↓reduceIte]
    simp only [hinit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.val_last, Nat.lt_irrefl, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- For `2 ≤ n`, the empirical global objective of `remark1LocalObj n` equals
`((n + 1) / (2 * n)) * w ^ 2`. -/
theorem remark1_globalObj_eq {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    globalObj (remark1LocalObj n) w = ((n : ℝ) + 1) / (2 * (n : ℝ)) * w ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [globalObj_apply]
  simp only [remark1LocalObj_apply]
  rw [sum_ite_lt_pred hn]
  field_simp [hn_pos.ne']
  ring

private lemma remark1_globalGrad_eq {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    globalGrad (remark1LocalGrad n) w = ((n : ℝ) + 1) / (n : ℝ) * w := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [globalGrad_apply, smul_eq_mul]
  simp only [remark1LocalGrad_apply]
  rw [sum_ite_lt_pred hn]
  field_simp [hn_pos.ne']
  ring

/-- For `2 ≤ n`, the squared gradient discrepancy of the final client `⟨n - 1, _⟩` equals
`‖w‖ ^ 2 * ‖1 - 1 / n‖ ^ 2`. -/
theorem remark1_client_grad_diff_sq_eq {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    ‖remark1LocalGrad n ⟨n - 1, by omega⟩ w - globalGrad (remark1LocalGrad n) w‖ ^ 2 =
      ‖w‖ ^ 2 * ‖1 - 1 / (n : ℝ)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlast : ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) := by simp; omega
  simp only [remark1LocalGrad_apply, hlast, ↓reduceIte, remark1_globalGrad_eq hn w]
  have hdiff : 2 * w - ((n : ℝ) + 1) / (n : ℝ) * w = w * (1 - 1 / (n : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  rw [hdiff, norm_mul, mul_pow]

/-- For `2 ≤ n`, `remark1LocalGrad n` violates `HasBoundedClientDissimilarity` for every constant
`G : ℝ`. -/
theorem remark1_not_hasBoundedClientDissimilarity {n : ℕ} (hn : 2 ≤ n) (G : ℝ) :
    ¬ HasBoundedClientDissimilarity (remark1LocalGrad n) G := by
  intro hbcd
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc_pos : 0 < 1 - 1 / (n : ℝ) := by
    have hdiv : 1 / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn_ge
    linarith
  have hnorm_pos : 0 < ‖1 - 1 / (n : ℝ)‖ := norm_pos_iff.mpr hc_pos.ne'
  let w : ℝ := (|G| + 1) / ‖1 - 1 / (n : ℝ)‖
  have hw := hbcd ⟨n - 1, by omega⟩ w
  rw [remark1_client_grad_diff_sq_eq hn w] at hw
  have hw_nn : 0 ≤ |G| + 1 := by positivity
  have hw_norm : ‖w‖ * ‖1 - 1 / (n : ℝ)‖ = |G| + 1 := by
    dsimp only [w]
    rw [Real.norm_of_nonneg (div_nonneg hw_nn hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
  have hsq : ‖w‖ ^ 2 * ‖1 - 1 / (n : ℝ)‖ ^ 2 = (|G| + 1) ^ 2 := by
    calc ‖w‖ ^ 2 * ‖1 - 1 / (n : ℝ)‖ ^ 2
        = (‖w‖ * ‖1 - 1 / (n : ℝ)‖) ^ 2 := (mul_pow _ _ 2).symm
      _ = (|G| + 1) ^ 2 := by rw [hw_norm]
  rw [hsq] at hw
  have hG2 : G ^ 2 = |G| ^ 2 := (sq_abs G).symm
  nlinarith [abs_nonneg G]

end BoundedClientDissimilarity

/-! ### Geometric round-sampling distribution via `ProbabilityTheory.stepWeightedMeasure` -/

section RoundSamplingDistribution

private lemma geom_sum_one_add_pos {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    0 < ∑ j ∈ Finset.range K, (1 + ζ) ^ j := by
  have hmem : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  calc (0 : ℝ) < (1 + ζ) ^ 0 := by simp
    _ ≤ ∑ j ∈ Finset.range K, (1 + ζ) ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg (by linarith) j) hmem

private lemma reflect_geom_sum_eq (ζ : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) = ∑ j ∈ Finset.range K, (1 + ζ) ^ j :=
  Finset.sum_range_reflect (fun j ↦ (1 + ζ) ^ j) K

/-- Non-negativity of `fedAvgRoundWeight ζ K k` whenever `0 ≤ ζ`. -/
theorem fedAvgRoundWeight_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) (K k : ℕ) :
    0 ≤ fedAvgRoundWeight ζ K k := by
  rw [fedAvgRoundWeight_apply]
  exact div_nonneg (pow_nonneg (by linarith) _)
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (by linarith) j)

/-- The geometric round weights `fedAvgRoundWeight ζ K k` sum to `1` over `k ∈ Finset.range K`
whenever `0 ≤ ζ` and `1 ≤ K`. -/
theorem sum_fedAvgRoundWeight_eq_one {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, fedAvgRoundWeight ζ K k = 1 := by
  simp only [fedAvgRoundWeight_apply]
  rw [← Finset.sum_div, reflect_geom_sum_eq, div_self (geom_sum_one_add_pos hζ hK).ne']

/-- Probability measure on `Fin K` assigning mass `fedAvgRoundWeight ζ K k` to round `k`,
constructed via `ProbabilityTheory.stepWeightedMeasure`. -/
noncomputable def fedAvgRoundMeasure {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    Measure (Fin K) :=
  ProbabilityTheory.stepWeightedMeasure (fun k ↦ (1 + ζ) ^ (K - 1 - k)) K
    (fun k _ ↦ pow_nonneg (by linarith) _)
    (by rw [reflect_geom_sum_eq]; exact geom_sum_one_add_pos hζ hK)

/-- Definitional expansion of `fedAvgRoundMeasure`. -/
theorem fedAvgRoundMeasure_def {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    fedAvgRoundMeasure hζ hK =
      ProbabilityTheory.stepWeightedMeasure (fun k ↦ (1 + ζ) ^ (K - 1 - k)) K
        (fun k _ ↦ pow_nonneg (by linarith) _)
        (by rw [reflect_geom_sum_eq]; exact geom_sum_one_add_pos hζ hK) := by rfl

/-- `fedAvgRoundMeasure hζ hK` is a probability measure on `Fin K`. -/
instance instIsProbabilityMeasureFedAvgRoundMeasure {ζ : ℝ} (hζ : 0 ≤ ζ)
    {K : ℕ} (hK : 1 ≤ K) : IsProbabilityMeasure (fedAvgRoundMeasure hζ hK) := by
  rw [fedAvgRoundMeasure_def]
  infer_instance

/-- Singleton mass of `fedAvgRoundMeasure` at round `k : Fin K`. -/
@[simp, grind =]
theorem fedAvgRoundMeasure_apply_singleton {ζ : ℝ} (hζ : 0 ≤ ζ)
    {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    fedAvgRoundMeasure hζ hK {k} = ENNReal.ofReal (fedAvgRoundWeight ζ K k.1) := by
  rw [fedAvgRoundMeasure_def, ProbabilityTheory.stepWeightedMeasure_apply_singleton,
    reflect_geom_sum_eq, ← fedAvgRoundWeight_apply]

/-- Real singleton mass of `fedAvgRoundMeasure` at round `k : Fin K`. -/
@[simp, grind =]
theorem fedAvgRoundMeasure_real_singleton {ζ : ℝ} (hζ : 0 ≤ ζ)
    {K : ℕ} (hK : 1 ≤ K) (k : Fin K) :
    (fedAvgRoundMeasure hζ hK).real {k} = fedAvgRoundWeight ζ K k.1 := by
  rw [fedAvgRoundMeasure_def, ProbabilityTheory.stepWeightedMeasure_real_singleton,
    reflect_geom_sum_eq, ← fedAvgRoundWeight_apply]

/-- Joint product measure `μ.prod (fedAvgRoundMeasure hζ hK)` on `Ω × Fin K` coupling system
execution randomness with independent round index selection `k*`. -/
noncomputable def fedAvgJointMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) : Measure (Ω × Fin K) :=
  μ.prod (fedAvgRoundMeasure hζ hK)

/-- Definitional expansion of `fedAvgJointMeasure`. -/
theorem fedAvgJointMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    fedAvgJointMeasure μ hζ hK = μ.prod (fedAvgRoundMeasure hζ hK) := by rfl

/-- `fedAvgJointMeasure μ hζ hK` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureFedAvgJointMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    IsProbabilityMeasure (fedAvgJointMeasure μ hζ hK) := by
  rw [fedAvgJointMeasure_def]
  infer_instance

/-- Expectation of the squared global gradient norm at the sampled round `p.2` under
`fedAvgJointMeasure` equals the `fedAvgRoundWeight`-weighted ergodic sum across rounds. -/
theorem integral_grad_sq_fedAvgJointMeasure_eq
    {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    ∫ p, ‖sys.grad (sys.globalIterateOfScale η c p.2.1 p.1)‖ ^ 2
        ∂(fedAvgJointMeasure μ hζ hK) =
      ∑ k ∈ Finset.range K,
        fedAvgRoundWeight ζ K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ := by
  have hV : ∀ k < K, Integrable
      (fun ω ↦ ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2) μ :=
    fun k _ ↦ (sys.grad_globalIterateOfScale_memLp_two η c k).integrable_norm_pow (by norm_num)
  rw [fedAvgJointMeasure_def, fedAvgRoundMeasure_def,
    ProbabilityTheory.integral_prod_stepWeightedMeasure _ _
      (V := fun k ω ↦ ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2) hV,
    reflect_geom_sum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_right_comm, ← fedAvgRoundWeight_apply]

end RoundSamplingDistribution

/-! ### Client gradient-average bound and geometric recursion unfolding -/

section ConvergenceProofChain

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_client_f_of_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {w : Ω → H} (hw_meas : Measurable w) (hw_L2 : MemLp w 2 μ) (i : Fin sys.n) :
    Integrable (fun ω ↦ sys.f i (w ω)) μ := by
  have hS := sys.hSmooth i
  have hdom : Integrable (fun ω ↦
      |sys.f i 0| + ‖sys.gradF i 0‖ * ‖w ω‖ + (sys.L / 2) * ‖w ω‖ ^ 2) μ :=
    ((integrable_const |sys.f i 0|).add
      ((hw_L2.integrable one_le_two).norm.const_mul ‖sys.gradF i 0‖)).add
      ((hw_L2.integrable_norm_pow (by norm_num)).const_mul (sys.L / 2))
  refine hdom.mono' (hS.continuous.comp_aestronglyMeasurable hw_meas.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hsand := abs_sub_le_iff.mp (hS.abs_sub_sub_inner_le 0 (w ω))
  rw [sub_zero] at hsand
  have hcs : |⟪sys.gradF i 0, w ω⟫| ≤ ‖sys.gradF i 0‖ * ‖w ω‖ := abs_real_inner_le_norm _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hsand.2, le_abs_self ⟪sys.gradF i 0, w ω⟫, neg_le_abs ⟪sys.gradF i 0, w ω⟫,
      le_abs_self (sys.f i 0), neg_abs_le (sys.f i 0)]
  · linarith [hsand.1, le_abs_self ⟪sys.gradF i 0, w ω⟫, le_abs_self (sys.f i 0)]

private lemma integrable_client_grad_sq_of_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {w : Ω → H} (hw_meas : Measurable w) (hw_L2 : MemLp w 2 μ) (i : Fin sys.n) :
    Integrable (fun ω ↦ ‖sys.gradF i (w ω)‖ ^ 2) μ := by
  have hS := sys.hSmooth i
  have hmem : MemLp (fun ω ↦ sys.gradF i (w ω)) 2 μ := by
    have hbd : MemLp (fun ω ↦ ‖sys.gradF i 0‖ + sys.L * ‖w ω‖) 2 μ :=
      (memLp_const ‖sys.gradF i 0‖).add (hw_L2.norm.const_mul sys.L)
    refine hbd.mono' (hS.continuous_grad.comp_aestronglyMeasurable hw_meas.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have hlip := hS.lipschitz (w ω) 0
    rw [sub_zero] at hlip
    linarith [norm_le_insert' (sys.gradF i (w ω)) (sys.gradF i 0)]
  exact hmem.integrable_norm_pow (by norm_num)

/-- Client-averaged expected squared gradient bound retaining the local infima `sInf (range f_i)`:
for any measurable `L²(μ)` random parameter `w`,
`n⁻¹ * ∑ i, E[‖∇f_i(w)‖²] ≤ 2 * L * E[f(w)] - 2 * L * (n⁻¹ * ∑ i, inf f_i)`. -/
theorem client_grad_avg_le_two_L_obj_sub_sInf (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {w : Ω → H} (hw_meas : Measurable w) (hw_L2 : MemLp w 2 μ) :
    (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, ‖sys.gradF i (w ω)‖ ^ 2 ∂μ ≤
      2 * sys.L * ∫ ω, sys.obj (w ω) ∂μ -
        2 * sys.L * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sInf (Set.range (sys.f i))) := by
  have hn_nn : 0 ≤ (sys.n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg sys.n)
  have hf_int : ∀ i : Fin sys.n, Integrable (fun ω ↦ sys.f i (w ω)) μ :=
    integrable_client_f_of_memLp_two sys hw_meas hw_L2
  have hg_int : ∀ i : Fin sys.n, Integrable (fun ω ↦ ‖sys.gradF i (w ω)‖ ^ 2) μ :=
    integrable_client_grad_sq_of_memLp_two sys hw_meas hw_L2
  have hi_le : ∀ i : Fin sys.n,
      ∫ ω, ‖sys.gradF i (w ω)‖ ^ 2 ∂μ ≤
        2 * sys.L * ∫ ω, sys.f i (w ω) ∂μ - 2 * sys.L * sInf (Set.range (sys.f i)) := by
    intro i
    have hlb : ∀ z : H, sInf (Set.range (sys.f i)) ≤ sys.f i z :=
      fun z ↦ csInf_le (sys.sInf_range_f_nonneg i).1 ⟨z, rfl⟩
    have hpt : ∀ ω, ‖sys.gradF i (w ω)‖ ^ 2 ≤
        2 * sys.L * (sys.f i (w ω) - sInf (Set.range (sys.f i))) :=
      fun ω ↦ norm_grad_sq_le_two_mul_sub_of_forall_le (sys.hSmooth i) hlb (w ω)
    have hrhs_int : Integrable
        (fun ω ↦ 2 * sys.L * (sys.f i (w ω) - sInf (Set.range (sys.f i)))) μ :=
      ((hf_int i).sub (integrable_const _)).const_mul (2 * sys.L)
    have hm := integral_mono (hg_int i) hrhs_int hpt
    rw [integral_const_mul, integral_sub (hf_int i) (integrable_const _),
      integral_const, probReal_univ, one_smul] at hm
    linarith
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_le i) hn_nn
  have hobj_eq : (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, sys.f i (w ω) ∂μ =
      ∫ ω, sys.obj (w ω) ∂μ := by
    simp_rw [NoisyFedAvgSystem.obj_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hf_int i)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrhs_eq : (sys.n : ℝ)⁻¹ *
        (2 * sys.L * ∑ i : Fin sys.n, ∫ ω, sys.f i (w ω) ∂μ -
          2 * sys.L * ∑ i : Fin sys.n, sInf (Set.range (sys.f i))) =
      2 * sys.L * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, sys.f i (w ω) ∂μ) -
        2 * sys.L * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sInf (Set.range (sys.f i))) := by ring
  rw [hrhs_eq, hobj_eq] at hsum
  exact hsum

/-- Client-averaged expected squared gradient bound via `L`-smoothness and non-negativity:
`n⁻¹ * ∑ i, E[‖∇f_i(w)‖²] ≤ 2 * L * E[f(w)]`. -/
theorem client_grad_avg_le_two_L_obj (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {w : Ω → H} (hw_meas : Measurable w) (hw_L2 : MemLp w 2 μ) :
    (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, ‖sys.gradF i (w ω)‖ ^ 2 ∂μ ≤
      2 * sys.L * ∫ ω, sys.obj (w ω) ∂μ := by
  have hsub := client_grad_avg_le_two_L_obj_sub_sInf sys hw_meas hw_L2
  have hinf_nn : 0 ≤ 2 * sys.L *
      ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sInf (Set.range (sys.f i))) :=
    mul_nonneg (by linarith [sys.hL])
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg sys.n))
        (Finset.sum_nonneg fun i _ ↦ (sys.sInf_range_f_nonneg i).2))
  linarith

private lemma unfold_linear_recursion {F A : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ 1 + α)
    (hstep : ∀ k, F (k + 1) ≤ (1 + α) * F k + A k) :
    ∀ K : ℕ, F K ≤ (1 + α) ^ K * F 0 + ∑ k ∈ Finset.range K, (1 + α) ^ (K - 1 - k) * A k
  | 0 => by simp
  | K + 1 => by
    have ih := unfold_linear_recursion hα hstep K
    have hmul := mul_le_mul_of_nonneg_left ih hα
    have hstepK := hstep K
    have hsum_eq : (1 + α) * (∑ k ∈ Finset.range K, (1 + α) ^ (K - 1 - k) * A k) + A K =
        ∑ k ∈ Finset.range (K + 1), (1 + α) ^ (K + 1 - 1 - k) * A k := by
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hexp : K - k = K - 1 - k + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hpow : (1 + α) * ((1 + α) ^ K * F 0) = (1 + α) ^ (K + 1) * F 0 := by
      rw [pow_succ']; ring
    linarith

private lemma zetaParam_nonneg_of_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη : 0 ≤ η) : 0 ≤ zetaParam η sys.L sys.E sys.n sys.r := by
  have hL_nn : 0 ≤ sys.L := sys.hL.le
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
    linarith
  have hnr_nn : 0 ≤ (sys.n : ℝ) - (sys.r : ℝ) := by
    have : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
    linarith
  rw [zetaParam_apply]
  exact mul_nonneg (by positivity)
    (add_nonneg (div_nonneg hnr_nn (mul_pos hr_pos hn1_pos).le) (by positivity))

/-- Multi-round geometric unfolding of the per-round `Noisy-FedAvg` progress inequality across `K`
communication rounds for any `0 ≤ η` with `η * L * E ≤ 1 / 2` and uplink scale `c`. -/
theorem noisyFedAvg_recursion_unfold (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η c : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2) (K : ℕ) :
    ∫ ω, sys.obj (sys.globalIterateOfScale η c K ω) ∂μ ≤
      (1 + zetaParam η sys.L sys.E sys.n sys.r) ^ K * sys.obj sys.w0 -
        (η * (sys.E : ℝ) / 2) * ∑ k ∈ Finset.range K,
          (1 + zetaParam η sys.L sys.E sys.n sys.r) ^ (K - 1 - k) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            (sys.r : ℝ)⁻¹ +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 *
          ∑ k ∈ Finset.range K, (1 + zetaParam η sys.L sys.E sys.n sys.r) ^ (K - 1 - k) +
        (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) * ∑ k ∈ Finset.range K,
          (1 + zetaParam η sys.L sys.E sys.n sys.r) ^ (K - 1 - k) * sys.uplinkRoundVar k +
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          ∑ k ∈ Finset.range K,
            (1 + zetaParam η sys.L sys.E sys.n sys.r) ^ (K - 1 - k) * sys.downlinkRoundVar k := by
  let ζ := zetaParam η sys.L sys.E sys.n sys.r
  let Bσ := η ^ 2 * sys.L * (sys.E : ℝ) *
    ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
        (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
      (sys.r : ℝ)⁻¹ +
      ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2
  let BU := c ^ 2 * sys.L / (2 * (sys.r : ℝ))
  let BN := (η * sys.L ^ 2 / 2) *
    (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
      2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
        ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
          ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))
  have hζ_nn : 0 ≤ ζ := zetaParam_nonneg_of_nonneg sys hη_nn
  have hstep : ∀ k, ∫ ω, sys.obj (sys.globalIterateOfScale η c (k + 1) ω) ∂μ ≤
      (1 + ζ) * ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ +
        (-(η * (sys.E : ℝ) / 2) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
          Bσ + BU * sys.uplinkRoundVar k + BN * sys.downlinkRoundVar k) := by
    intro k
    have hone := noisyFedAvg_oneStep_bound_of_scale (c := c) sys hη_nn hηLE k
    have hcl := client_grad_avg_le_two_L_obj sys
      (sys.globalIterateOfScale_meas η c k) (sys.globalIterateOfScale_memLp_two η c k)
    have hc_nn : 0 ≤ 4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
        (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
          (2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ)) := by
      have hL_pos : 0 < sys.L := sys.hL
      have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
      have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
        linarith
      have hnr_nn : 0 ≤ (sys.n : ℝ) - (sys.r : ℝ) := by
        have : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
        linarith
      exact mul_nonneg (by positivity)
        (add_nonneg (div_nonneg hnr_nn (mul_pos hr_pos hn1_pos).le) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hcl hc_nn
    have hzeta_id : 4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
            (2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ)) *
          (2 * sys.L * ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ) =
        ζ * ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ := by
      dsimp only [ζ]; rw [zetaParam_apply]; ring
    simp only [← NoisyFedAvgSystem.uplinkRoundVar_apply,
      ← NoisyFedAvgSystem.downlinkRoundVar_apply] at hone
    dsimp only [Bσ, BU, BN]
    linarith
  have hunf := unfold_linear_recursion
    (F := fun k ↦ ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ)
    (A := fun k ↦ -(η * (sys.E : ℝ) / 2) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
      Bσ + BU * sys.uplinkRoundVar k + BN * sys.downlinkRoundVar k)
    (by linarith : 0 ≤ 1 + ζ) hstep K
  have hf0 : ∫ _ω, sys.obj (sys.globalIterateOfScale η c 0 _ω) ∂μ = sys.obj sys.w0 := by
    simp [integral_const]
  rw [hf0] at hunf
  have hsum_split : ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
        (-(η * (sys.E : ℝ) / 2) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
          Bσ + BU * sys.uplinkRoundVar k + BN * sys.downlinkRoundVar k) =
      -(η * (sys.E : ℝ) / 2) * ∑ k ∈ Finset.range K,
          (1 + ζ) ^ (K - 1 - k) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        Bσ * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) +
        BU * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.uplinkRoundVar k +
        BN * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.downlinkRoundVar k := by
    trans ∑ k ∈ Finset.range K,
      (-(η * (sys.E : ℝ) / 2) * ((1 + ζ) ^ (K - 1 - k) *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
        Bσ * (1 + ζ) ^ (K - 1 - k) +
        BU * ((1 + ζ) ^ (K - 1 - k) * sys.uplinkRoundVar k) +
        BN * ((1 + ζ) ^ (K - 1 - k) * sys.downlinkRoundVar k))
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_split] at hunf
  dsimp only [ζ, Bσ, BU, BN] at hunf
  linarith

private lemma pow_div_geom_sum_le {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K)
    (hζK : ζ * (K : ℝ) < 1) :
    (1 + ζ) ^ K / (∑ j ∈ Finset.range K, (1 + ζ) ^ j) ≤
      ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ := by
  have hK_ne : K ≠ 0 := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rcases hζ.eq_or_lt with rfl | hζ_pos
  · simp
  · have h1ζ : 1 < 1 + ζ := by linarith
    have hden_pos : 0 < ζ * (K : ℝ) * (1 - ζ * (K : ℝ)) :=
      mul_pos (mul_pos hζ_pos hK_pos) (by linarith)
    have htrick1 := mul_one_sub_mul_le_one_sub_inv_one_add_pow hζ hK
    have hgeom : ∑ j ∈ Finset.range K, (1 + ζ) ^ j = ((1 + ζ) ^ K - 1) / ζ := by
      rw [geom_sum_eq h1ζ.ne' K, add_sub_cancel_left]
    have hpow_pos : 0 < (1 + ζ) ^ K := pow_pos (by linarith) K
    have hrew : (1 + ζ) ^ K / (((1 + ζ) ^ K - 1) / ζ) = ζ / (1 - (1 + ζ)⁻¹ ^ K) := by
      have h1 : 1 - (1 + ζ)⁻¹ ^ K = ((1 + ζ) ^ K - 1) / (1 + ζ) ^ K := by
        rw [inv_pow, sub_div, div_self hpow_pos.ne', one_div]
      rw [h1]
      field_simp [hζ_pos.ne', hpow_pos.ne', (sub_pos.mpr (one_lt_pow₀ h1ζ hK_ne)).ne']
    rw [hgeom, hrew]
    calc ζ / (1 - (1 + ζ)⁻¹ ^ K)
        ≤ ζ / (ζ * (K : ℝ) * (1 - ζ * (K : ℝ))) :=
          div_le_div_of_nonneg_left hζ hden_pos htrick1
      _ = ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ := by
          field_simp [hζ_pos.ne', hK_pos.ne', (show 1 - ζ * (K : ℝ) ≠ 0 by linarith)]

private lemma weighted_noise_sum_div_geom_sum_le {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K)
    (hζK : ζ * (K : ℝ) < 1) {A : ℕ → ℝ} (hA : ∀ k < K, 0 ≤ A k) :
    (∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * A k) /
        (∑ j ∈ Finset.range K, (1 + ζ) ^ j) ≤
      (∑ k ∈ Finset.range K, A k) / ((K : ℝ) * (1 - ζ * (K : ℝ))) := by
  have hK_ne : K ≠ 0 := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hS_pos : 0 < ∑ j ∈ Finset.range K, (1 + ζ) ^ j := geom_sum_one_add_pos hζ hK
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, A k :=
    Finset.sum_nonneg fun k hk ↦ hA k (Finset.mem_range.mp hk)
  have hholder : ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * A k ≤
      (1 + ζ) ^ (K - 1) * ∑ k ∈ Finset.range K, A k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le (K - 1) k))
      (hA k (Finset.mem_range.mp hk))
  have hratio : (1 + ζ) ^ (K - 1) / (∑ j ∈ Finset.range K, (1 + ζ) ^ j) ≤
      ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ := by
    rcases hζ.eq_or_lt with rfl | hζ_pos
    · simp
    · have h1ζ : 1 < 1 + ζ := by linarith
      have hden_pos : 0 < ζ * (K : ℝ) * (1 - ζ * (K : ℝ)) :=
        mul_pos (mul_pos hζ_pos hK_pos) (by linarith)
      have htrick2 := mul_one_sub_mul_le_one_add_sub_inv_one_add_pow hζ hK
      have hgeom : ∑ j ∈ Finset.range K, (1 + ζ) ^ j = ((1 + ζ) ^ K - 1) / ζ := by
        rw [geom_sum_eq h1ζ.ne' K, add_sub_cancel_left]
      have hpow_pos : 0 < (1 + ζ) ^ (K - 1) := pow_pos (by linarith) (K - 1)
      have hpowK : (1 + ζ) ^ K = (1 + ζ) * (1 + ζ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      have hrew : (1 + ζ) ^ (K - 1) / (((1 + ζ) ^ K - 1) / ζ) =
          ζ / ((1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1)) := by
        have h1 : (1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1) =
            ((1 + ζ) ^ K - 1) / (1 + ζ) ^ (K - 1) := by
          rw [inv_pow, sub_div, hpowK, mul_div_cancel_right₀ _ hpow_pos.ne', one_div]
        rw [h1]
        field_simp [hζ_pos.ne', hpow_pos.ne',
          (sub_pos.mpr (one_lt_pow₀ h1ζ hK_ne)).ne']
      rw [hgeom, hrew]
      calc ζ / ((1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1))
          ≤ ζ / (ζ * (K : ℝ) * (1 - ζ * (K : ℝ))) :=
            div_le_div_of_nonneg_left hζ hden_pos htrick2
        _ = ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ := by
            field_simp [hζ_pos.ne', hK_pos.ne', (show 1 - ζ * (K : ℝ) ≠ 0 by linarith)]
  calc (∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * A k) /
          (∑ j ∈ Finset.range K, (1 + ζ) ^ j)
      ≤ ((1 + ζ) ^ (K - 1) * ∑ k ∈ Finset.range K, A k) /
          (∑ j ∈ Finset.range K, (1 + ζ) ^ j) :=
        div_le_div_of_nonneg_right hholder hS_pos.le
    _ = ((1 + ζ) ^ (K - 1) / (∑ j ∈ Finset.range K, (1 + ζ) ^ j)) *
          ∑ k ∈ Finset.range K, A k := by ring
    _ ≤ ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ * ∑ k ∈ Finset.range K, A k :=
        mul_le_mul_of_nonneg_right hratio hsum_nn
    _ = (∑ k ∈ Finset.range K, A k) / ((K : ℝ) * (1 - ζ * (K : ℝ))) := by
        rw [inv_mul_eq_div]

/-- Step-size-parametric ergodic gradient bound for `Noisy-FedAvg` with uplink noise scale `c`:
for `0 < η`, `η * L * E ≤ 1 / 2`, `1 ≤ K`, and `zetaParam η L E n r * K < 1`, bounds the
`fedAvgRoundWeight`-weighted expected squared global gradient norm over `K` rounds. -/
theorem noisyFedAvg_ergodic_step_bound_of_scale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η c : ℝ} (hη_pos : 0 < η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    {K : ℕ} (hK : 1 ≤ K) (hζK : zetaParam η sys.L sys.E sys.n sys.r * (K : ℝ) < 1) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight (zetaParam η sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ ≤
      4 * sys.obj sys.w0 /
          (η * (sys.E : ℝ) * (K : ℝ) *
            (1 - zetaParam η sys.L sys.E sys.n sys.r * (K : ℝ))) +
        4 * η * sys.L *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            (sys.r : ℝ)⁻¹ +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ))) *
          ((∑ k ∈ Finset.range K, sys.uplinkRoundVar k) /
            ((K : ℝ) * (1 - zetaParam η sys.L sys.E sys.n sys.r * (K : ℝ)))) +
        (2 * sys.L ^ 2 /
            ((sys.E : ℝ) * (K : ℝ) *
              (1 - zetaParam η sys.L sys.E sys.n sys.r * (K : ℝ)))) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
  let ζ := zetaParam η sys.L sys.E sys.n sys.r
  let S := ∑ j ∈ Finset.range K, (1 + ζ) ^ j
  have hζ_nn : 0 ≤ ζ := zetaParam_nonneg_of_nonneg sys hη_pos.le
  have hS_pos : 0 < S := geom_sum_one_add_pos hζ_nn hK
  have hE_pos : (0 : ℝ) < sys.E := Nat.cast_pos.mpr sys.hE
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hL_pos : 0 < sys.L := sys.hL
  have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
    linarith
  have hnr_nn : 0 ≤ (sys.n : ℝ) - (sys.r : ℝ) := by
    have : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
    linarith
  have hunf := noisyFedAvg_recursion_unfold (c := c) sys hη_pos.le hηLE K
  have hfK_nn : 0 ≤ ∫ ω, sys.obj (sys.globalIterateOfScale η c K ω) ∂μ :=
    integral_nonneg fun ω ↦ sys.obj_nonneg _
  have hG_nn : 0 ≤ ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
      ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg (by linarith) _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hquarter_le : (η * (sys.E : ℝ) / 4) * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ ≤
      (η * (sys.E : ℝ) / 2) * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_right (by linarith [mul_pos hη_pos hE_pos]) hG_nn
  rw [reflect_geom_sum_eq] at hunf
  have hdiv_pos : 0 < (η * (sys.E : ℝ) / 4) * S := mul_pos (by positivity) hS_pos
  let ζ₂ := (η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
      (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
    (sys.r : ℝ)⁻¹ + ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))
  let ζ₃ := 1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
    2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
      ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
        ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))
  have hζ₃_nn : 0 ≤ ζ₃ := by
    dsimp only [ζ₃]
    have hp_nn : 0 ≤ ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) :=
      div_nonneg hnr_nn (mul_pos hr_pos hn1_pos).le
    positivity
  have hrearr : (η * (sys.E : ℝ) / 4) * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ ≤
      (1 + ζ) ^ K * sys.obj sys.w0 +
        η ^ 2 * sys.L * (sys.E : ℝ) * ζ₂ * sys.σ ^ 2 * S +
        (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) *
          ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.uplinkRoundVar k +
        (η * sys.L ^ 2 / 2) * ζ₃ *
          ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.downlinkRoundVar k := by
    dsimp only [ζ, S, ζ₂, ζ₃]; linarith
  have hdiv := div_le_div_of_nonneg_right hrearr hdiv_pos.le
  have hlhs : ((η * (sys.E : ℝ) / 4) * ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) /
        ((η * (sys.E : ℝ) / 4) * S) =
      ∑ k ∈ Finset.range K, fedAvgRoundWeight ζ K k *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ := by
    rw [mul_div_mul_left _ _ (by positivity : η * (sys.E : ℝ) / 4 ≠ 0), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_right_comm, ← fedAvgRoundWeight_apply]
  rw [hlhs] at hdiv
  have hrhs_split : ((1 + ζ) ^ K * sys.obj sys.w0 +
        η ^ 2 * sys.L * (sys.E : ℝ) * ζ₂ * sys.σ ^ 2 * S +
        (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) *
          ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.uplinkRoundVar k +
        (η * sys.L ^ 2 / 2) * ζ₃ *
          ∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.downlinkRoundVar k) /
        ((η * (sys.E : ℝ) / 4) * S) =
      (4 * sys.obj sys.w0 / (η * (sys.E : ℝ))) * ((1 + ζ) ^ K / S) +
        4 * η * sys.L * ζ₂ * sys.σ ^ 2 +
        (2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ))) *
          ((∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.uplinkRoundVar k) / S) +
        (2 * sys.L ^ 2 * ζ₃ / (sys.E : ℝ)) *
          ((∑ k ∈ Finset.range K, (1 + ζ) ^ (K - 1 - k) * sys.downlinkRoundVar k) / S) := by
    field_simp [hη_pos.ne', hE_pos.ne', hr_pos.ne', hS_pos.ne']
    ring
  rw [hrhs_split] at hdiv
  have ht0 : (4 * sys.obj sys.w0 / (η * (sys.E : ℝ))) * ((1 + ζ) ^ K / S) ≤
        (4 * sys.obj sys.w0 / (η * (sys.E : ℝ))) * ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ :=
    mul_le_mul_of_nonneg_left (pow_div_geom_sum_le hζ_nn hK hζK)
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sys.obj_nonneg sys.w0)) (by positivity))
  have htU := mul_le_mul_of_nonneg_left
    (weighted_noise_sum_div_geom_sum_le hζ_nn hK hζK fun k _ ↦ sys.uplinkRoundVar_nonneg k)
    (by positivity : 0 ≤ 2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ)))
  have htN := mul_le_mul_of_nonneg_left
    (weighted_noise_sum_div_geom_sum_le hζ_nn hK hζK fun k _ ↦ sys.downlinkRoundVar_nonneg k)
    (by positivity : 0 ≤ 2 * sys.L ^ 2 * ζ₃ / (sys.E : ℝ))
  have ht0_eq : (4 * sys.obj sys.w0 / (η * (sys.E : ℝ))) *
        ((K : ℝ) * (1 - ζ * (K : ℝ)))⁻¹ =
      4 * sys.obj sys.w0 / (η * (sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ))) := by
    rw [← div_eq_mul_inv, div_div]
    ring
  have htN_eq : (2 * sys.L ^ 2 * ζ₃ / (sys.E : ℝ)) *
        ((∑ k ∈ Finset.range K, sys.downlinkRoundVar k) /
          ((K : ℝ) * (1 - ζ * (K : ℝ)))) =
      (2 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ)))) * ζ₃ *
        ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
    field_simp [hE_pos.ne', (Nat.cast_pos.mpr hK).ne', (show 1 - ζ * (K : ℝ) ≠ 0 by linarith)]
  rw [ht0_eq] at ht0
  rw [htN_eq] at htN
  dsimp only [ζ, ζ₂, ζ₃] at hdiv ht0 htU htN ⊢
  linarith

/-! ### Main non-convex `Noisy-FedAvg` convergence theorems -/

private lemma sqrt_div_mul_self {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    Real.sqrt (r / K) * K = Real.sqrt (r * K) := by
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  rw [Real.sqrt_div hr, Real.sqrt_mul hr, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  nth_rw 1 [← Real.mul_self_sqrt hK.le]
  exact mul_div_cancel_right₀ _ hsqrtK_pos.ne'

private lemma zeta3_fedAvgStepSize_eq {γ L : ℝ} (hγ : γ ≠ 0) (hL : 0 < L)
    {E n r K : ℕ} (hE : 1 ≤ E) (hK : 1 ≤ K) :
    1 + 2 * fedAvgStepSize γ L E r K * L +
      4 * (E : ℝ) * (1 + 3 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2 +
        2 * fedAvgStepSize γ L E r K * L * (E : ℝ) *
          (2 + 3 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2) *
          ((2 / 3 : ℝ) * fedAvgStepSize γ L E r K * L * (E : ℝ) +
            ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)))) =
      1 + 4 * (E : ℝ) + (2 / (γ * (E : ℝ))) * Real.sqrt ((r : ℝ) / (K : ℝ)) *
        (1 + 2 * (E : ℝ) ^ 2 *
          ((3 / (γ * (E : ℝ) ^ 2)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
            2 * (2 + (3 / (γ ^ 2 * (E : ℝ) ^ 2)) * ((r : ℝ) / (K : ℝ))) *
              ((2 / (3 * γ)) * Real.sqrt ((r : ℝ) / (K : ℝ)) +
                ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))))) := by
  have hE_ne : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hηL : fedAvgStepSize γ L E r K * L =
      (γ * (E : ℝ))⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) := by
    rw [fedAvgStepSize_apply]
    field_simp [hγ, hL.ne', hE_ne]
  have hη2L2 : (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2 =
      ((r : ℝ) / (K : ℝ)) / (γ ^ 2 * (E : ℝ) ^ 2) := by
    calc (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2
        = (fedAvgStepSize γ L E r K * L) ^ 2 := (mul_pow _ _ 2).symm
      _ = ((γ * (E : ℝ))⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 := by rw [hηL]
      _ = (γ * (E : ℝ))⁻¹ ^ 2 * (Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 := mul_pow _ _ 2
      _ = ((r : ℝ) / (K : ℝ)) / (γ ^ 2 * (E : ℝ) ^ 2) := by
          rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg r) hK_pos.le)]
          field_simp [hγ, hE_ne]
  have hrew : 1 + 2 * fedAvgStepSize γ L E r K * L +
        4 * (E : ℝ) * (1 + 3 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2 +
          2 * fedAvgStepSize γ L E r K * L * (E : ℝ) *
            (2 + 3 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2) *
            ((2 / 3 : ℝ) * fedAvgStepSize γ L E r K * L * (E : ℝ) +
              ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)))) =
      1 + 2 * (fedAvgStepSize γ L E r K * L) +
        4 * (E : ℝ) * (1 + 3 * ((fedAvgStepSize γ L E r K) ^ 2 * L ^ 2) +
          2 * (fedAvgStepSize γ L E r K * L) * (E : ℝ) *
            (2 + 3 * ((fedAvgStepSize γ L E r K) ^ 2 * L ^ 2)) *
            ((2 / 3 : ℝ) * (fedAvgStepSize γ L E r K * L) * (E : ℝ) +
              ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)))) := by ring
  rw [hrew, hηL, hη2L2]
  set s := Real.sqrt ((r : ℝ) / (K : ℝ))
  have hs2 : s ^ 2 = (r : ℝ) / (K : ℝ) := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg r) hK_pos.le)
  rw [← hs2]
  field_simp [hγ, hE_ne]
  ring

/-- Non-convex convergence rate for `Noisy-FedAvg` with constant step size
`fedAvgStepSize γ sys.L sys.E sys.r K` and general uplink noise scale `c`, valid for all
`4 < γ`, `1 ≤ K`, and `fedAvgMinRounds γ sys.r ≤ K`. -/
theorem noisyFedAvg_convergence_of_scale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (c : ℝ) {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ)) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad
              (sys.globalIterateOfScale (fedAvgStepSize γ sys.L sys.E sys.r K) c k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 * c ^ 2 * γ * sys.L ^ 2 /
            ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ∑ k ∈ Finset.range K, sys.uplinkRoundVar k +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) /
                        ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
  let η := fedAvgStepSize γ sys.L sys.E sys.r K
  let ζ := zetaParam η sys.L sys.E sys.n sys.r
  have hγ_pos : 0 < γ := by linarith
  have hL_pos : 0 < sys.L := sys.hL
  have hE_pos : (0 : ℝ) < sys.E := Nat.cast_pos.mpr sys.hE
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hη_pos : 0 < η := fedAvgStepSize_pos hγ_pos hL_pos sys.hE sys.hr1 hK
  have hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2 :=
    fedAvgStepSize_mul_L_mul_E_le_half hγ hL_pos sys.hE hK hK_min
  have hζK_half : ζ * (K : ℝ) ≤ 1 / 2 :=
    zetaParam_fedAvgStepSize_mul_le_half hγ hL_pos sys.hE sys.hn sys.hr1 sys.hrn hK hK_min
  have hstep := noisyFedAvg_ergodic_step_bound_of_scale (c := c) sys hη_pos hηLE hK (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((sys.r : ℝ) * (K : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hr_pos hK_pos)
  have hηEK : η * (sys.E : ℝ) * (K : ℝ) =
      (γ * sys.L)⁻¹ * Real.sqrt ((sys.r : ℝ) * (K : ℝ)) := by
    dsimp only [η]
    rw [fedAvgStepSize_apply]
    have hmul : (γ * sys.L * (sys.E : ℝ))⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
        (sys.E : ℝ) * (K : ℝ) =
      (γ * sys.L)⁻¹ * (Real.sqrt ((sys.r : ℝ) / (K : ℝ)) * (K : ℝ)) := by
      field_simp [hγ_pos.ne', hL_pos.ne', hE_pos.ne']
    rw [hmul, sqrt_div_mul_self hr_pos.le hK_pos]
  have ht0 : 4 * sys.obj sys.w0 / (η * (sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ))) ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) := by
    calc 4 * sys.obj sys.w0 / (η * (sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ)))
        ≤ 4 * sys.obj sys.w0 / (η * (sys.E : ℝ) * (K : ℝ) * (1 / 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sys.obj_nonneg sys.w0))
            (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) := by
          rw [hηEK]
          field_simp [hγ_pos.ne', hL_pos.ne', hsqrt_pos.ne']
          ring
  have htII : 4 * η * sys.L *
        ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
          (sys.r : ℝ)⁻¹ +
          ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 =
      (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
        ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
          1 / (sys.r : ℝ) +
          ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 := by
    have hηL : η * sys.L = (γ * (sys.E : ℝ))⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) := by
      dsimp only [η]; rw [fedAvgStepSize_apply]
      field_simp [hγ_pos.ne', hL_pos.ne', hE_pos.ne']
    have hηLE_eq : η * sys.L * (sys.E : ℝ) = γ⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) :=
      fedAvgStepSize_mul_L_mul_E hγ_pos.ne' hL_pos.ne' (by have := sys.hE; omega) sys.r K
    rw [show 4 * η * sys.L = 4 * (η * sys.L) by ring, hηLE_eq, hηL]
    field_simp [hγ_pos.ne', hE_pos.ne', hn_pos.ne', hr_pos.ne']
  have hsumU_nn : 0 ≤ ∑ k ∈ Finset.range K, sys.uplinkRoundVar k :=
    Finset.sum_nonneg fun k _ ↦ sys.uplinkRoundVar_nonneg k
  have htI : (2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ))) *
        ((∑ k ∈ Finset.range K, sys.uplinkRoundVar k) /
          ((K : ℝ) * (1 - ζ * (K : ℝ)))) ≤
      (4 * c ^ 2 * γ * sys.L ^ 2 /
          ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
        ∑ k ∈ Finset.range K, sys.uplinkRoundVar k := by
    have hdU : (∑ k ∈ Finset.range K, sys.uplinkRoundVar k) / ((K : ℝ) * (1 - ζ * (K : ℝ))) ≤
        (∑ k ∈ Finset.range K, sys.uplinkRoundVar k) / ((K : ℝ) * (1 / 2)) :=
      div_le_div_of_nonneg_left hsumU_nn (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)
    calc (2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ))) *
            ((∑ k ∈ Finset.range K, sys.uplinkRoundVar k) /
              ((K : ℝ) * (1 - ζ * (K : ℝ))))
        ≤ (2 * c ^ 2 * sys.L / (η * (sys.r : ℝ) * (sys.E : ℝ))) *
            ((∑ k ∈ Finset.range K, sys.uplinkRoundVar k) / ((K : ℝ) * (1 / 2))) :=
          mul_le_mul_of_nonneg_left hdU (by positivity)
      _ = (4 * c ^ 2 * sys.L / ((sys.r : ℝ) * (η * (sys.E : ℝ) * (K : ℝ)))) *
            ∑ k ∈ Finset.range K, sys.uplinkRoundVar k := by
          field_simp [hη_pos.ne', hr_pos.ne', hE_pos.ne', hK_pos.ne']
          ring
      _ = (4 * c ^ 2 * γ * sys.L ^ 2 /
            ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
            ∑ k ∈ Finset.range K, sys.uplinkRoundVar k := by
          rw [hηEK]
          field_simp [hγ_pos.ne', hL_pos.ne', hr_pos.ne', hsqrt_pos.ne']
  have hsumN_nn : 0 ≤ ∑ k ∈ Finset.range K, sys.downlinkRoundVar k :=
    Finset.sum_nonneg fun k _ ↦ sys.downlinkRoundVar_nonneg k
  let ζ₃ := 1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
    2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
      ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
        ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))
  have hζ₃_nn : 0 ≤ ζ₃ := by
    dsimp only [ζ₃]
    have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
      linarith
    have hnr_nn : 0 ≤ (sys.n : ℝ) - (sys.r : ℝ) := by
      have : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
      linarith
    have hp_nn : 0 ≤ ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) :=
      div_nonneg hnr_nn (mul_pos hr_pos hn1_pos).le
    positivity
  have htIII : (2 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ)))) * ζ₃ *
        ∑ k ∈ Finset.range K, sys.downlinkRoundVar k ≤
      (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) * ζ₃ *
        ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
    have hdN : 2 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ) * (1 - ζ * (K : ℝ))) ≤
        2 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ) * (1 / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hrew : 2 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ) * (1 / 2)) =
        4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ)) := by
      field_simp [hE_pos.ne', hK_pos.ne']; ring
    rw [← hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdN hζ₃_nn) hsumN_nn
  have hζ₃_eq := zeta3_fedAvgStepSize_eq hγ_pos.ne' hL_pos sys.hE hK (n := sys.n) (r := sys.r)
  dsimp only [η, ζ] at hstep ht0 htII htI htIII
  dsimp only [ζ₃] at htIII
  rw [hζ₃_eq] at hstep htIII
  linarith

/-- Non-convex ergodic convergence bound for `Noisy-FedAvg` with step-size-scaled uplink noise
(`c = η`, `η = fedAvgStepSize γ sys.L sys.E sys.r K`), stated in terms of `sys.uplinkRoundVar`
and `sys.downlinkRoundVar` for `4 < γ`, `1 ≤ K`, and `fedAvgMinRounds γ sys.r ≤ K`. -/
theorem noisyFedAvg_convergence (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ)) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ∑ k ∈ Finset.range K, sys.uplinkRoundVar k +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) /
                        ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
  let η := fedAvgStepSize γ sys.L sys.E sys.r K
  have hmain := noisyFedAvg_convergence_of_scale sys η hγ hK hK_min
  have hγ_ne : γ ≠ 0 := by linarith
  have hL_ne : sys.L ≠ 0 := sys.hL.ne'
  have hE_ne : (sys.E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := sys.hE; omega)
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrt_pos : 0 < Real.sqrt ((sys.r : ℝ) * (K : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hr_pos hK_pos)
  have hcoef : 4 * η ^ 2 * γ * sys.L ^ 2 /
        ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ))) =
      4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ))) := by
    dsimp only [η]
    rw [fedAvgStepSize_apply, mul_pow,
      Real.sq_sqrt (div_nonneg hr_pos.le hK_pos.le)]
    field_simp [hγ_ne, hL_ne, hE_ne, hr_pos.ne', hK_pos.ne', hsqrt_pos.ne']
  dsimp only [η] at hcoef hmain
  rwa [hcoef] at hmain

/-- Joint product-measure formulation of `noisyFedAvg_convergence` over `(ω, k*)` distributed
according to `fedAvgJointMeasure μ hζ hK`. -/
theorem noisyFedAvg_convergence_jointMeasure (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    (hζ : 0 ≤ zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) :
    ∫ p, ‖sys.grad (sys.globalIterateOfScale
        (fedAvgStepSize γ sys.L sys.E sys.r K)
        (fedAvgStepSize γ sys.L sys.E sys.r K) p.2.1 p.1)‖ ^ 2
        ∂(fedAvgJointMeasure μ hζ hK) ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ∑ k ∈ Finset.range K, sys.uplinkRoundVar k +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) /
                        ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
  rw [integral_grad_sq_fedAvgJointMeasure_eq sys _ _ hζ hK]
  exact noisyFedAvg_convergence sys hγ hK hK_min

/-- Specialization of `noisyFedAvg_convergence` when all clients share common per-round uplink
variance bound `U_k_sq k` and downlink variance bound `N_k_sq k`. -/
theorem noisyFedAvg_convergence_uniform_round_var (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ))
    {U_k_sq N_k_sq : ℕ → ℝ}
    (hU : ∀ k < K, ∀ i : Fin sys.n, sys.U_sq k i = U_k_sq k)
    (hN : ∀ k < K, ∀ i : Fin sys.n, sys.N_sq k i = N_k_sq k) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale
              (fedAvgStepSize γ sys.L sys.E sys.r K)
              (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ∑ k ∈ Finset.range K, U_k_sq k +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) /
                        ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          ∑ k ∈ Finset.range K, N_k_sq k := by
  have hn_ne : (sys.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := sys.hn; omega)
  have hsumU : ∑ k ∈ Finset.range K, sys.uplinkRoundVar k = ∑ k ∈ Finset.range K, U_k_sq k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [NoisyFedAvgSystem.uplinkRoundVar_apply,
      Finset.sum_congr rfl fun i _ ↦ hU k (Finset.mem_range.mp hk) i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_ne]
  have hsumN : ∑ k ∈ Finset.range K, sys.downlinkRoundVar k = ∑ k ∈ Finset.range K, N_k_sq k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [NoisyFedAvgSystem.downlinkRoundVar_apply,
      Finset.sum_congr rfl fun i _ ↦ hN k (Finset.mem_range.mp hk) i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_ne]
  have hmain := noisyFedAvg_convergence sys hγ hK hK_min
  rwa [hsumU, hsumN] at hmain

/-- Non-convex ergodic convergence bound for `Noisy-FedAvg` with unscaled uplink channel
aggregation (`sys.globalIterate`, `c = 1`), where the uplink variance sum carries prefactor
`4 * γ * L ^ 2 / (r * √(r * K))`. -/
theorem noisyFedAvg_convergence_alg1 (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {γ : ℝ} (hγ : 4 < γ) {K : ℕ} (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ sys.r ≤ (K : ℝ)) :
    ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
            (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad
              (sys.globalIterate (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ ≤
      8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 * γ * sys.L ^ 2 / ((sys.r : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          ∑ k ∈ Finset.range K, sys.uplinkRoundVar k +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) /
                        ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          ∑ k ∈ Finset.range K, sys.downlinkRoundVar k := by
  have hmain := noisyFedAvg_convergence_of_scale sys 1 hγ hK hK_min
  simp only [NoisyFedAvgSystem.globalIterate_apply]
  simpa only [one_pow, mul_one] using hmain

end ConvergenceProofChain

end

end Papers.arxiv_2307_07406
