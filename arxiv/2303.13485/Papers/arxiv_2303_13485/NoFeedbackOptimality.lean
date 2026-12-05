module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13485.NoFeedbackDinkelbach
public import Papers.arxiv_2303_13485.FeedbackOptimality
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Optimal Waiting Threshold and Minimum Sum MSE Without Erasure Feedback

This module formalizes Section 5 (`Theorem 2`, `Remark 6`, `Remark 7`, `Algorithm 1`,
Problem (71), and equations (72)–(108)) together with the zero-erasure coincidence (`Remark 4`,
Section 3.2; revisited in Section 6.1) of Banawan, Arafa, and Seddik (`arXiv:2303.13485v2`),
under standard Lean axioms.

The declarations `rrPolicyRoundLaplace`, `rrPolicyEpochLaplace`, `rrPolicySumMSE`, and
`theorem_2_rr_optimal_threshold` formalize the paper's explicit closed-form equations
(87)–(89)/(103)–(106) Round-Robin functional (used in Theorem 2 equations (72)–(78), Algorithm 1,
and Section 6). In the single-process case (`K = 1`, for all `ε ∈ [0, 1)`),
`ErrataCounterexamples.lean` shows that this functional coincides identically with the exact
unapproximated Problem (71) cycle MSE integral (`rrExactSingleProcessSumMSE_eq_rrPolicySumMSE`,
`theorem_2_rr_exact_single_process_optimal`), while documenting the standalone equations
(87)–(89) vs. equation (81) epoch Laplace-transform step.

## Main declarations

* `Papers.«arxiv-2303.13485».rrPolicyExpectedWait`,
  `Papers.«arxiv-2303.13485».rrPolicyRoundLaplace`,
  `Papers.«arxiv-2303.13485».rrPolicyEpochLaplace`,
  `Papers.«arxiv-2303.13485».rrPolicyEpochLen`,
  `Papers.«arxiv-2303.13485».rrPolicyTotalMSE`,
  `Papers.«arxiv-2303.13485».rrPolicySumMSE`, and
  `Papers.«arxiv-2303.13485».rrPolicyDinkelbach`: Round-Robin (RR) policy functionals for general
  round-waiting policies $w : \mathbb{R} \to \mathbb{R}$ under the eqs. (87)–(89)/(103)–(106)
  formulation.
* `Papers.«arxiv-2303.13485».theorem_2_rr_optimal_threshold`: global variational optimality of
  $w^*(z) = \max(\tau^*_{\mathrm{RR}} - z, 0)$ for `rrPolicySumMSE` over all measurable
  nonnegative round-waiting policies satisfying the per-process sampling frequency constraint
  (`Theorem 2`).
* `Papers.«arxiv-2303.13485».rrConstraintThreshold_zero_erasure`,
  `Papers.«arxiv-2303.13485».rrOptimalThreshold_zero_erasure`,
  `Papers.«arxiv-2303.13485».rrDinkelbachAux_zero_erasure`,
  `Papers.«arxiv-2303.13485».rrDinkelbachOptimal_zero_erasure`, and
  `Papers.«arxiv-2303.13485».remark_4_rr_zero_erasure_coincidence`: coincidence of the RR and
  MAF threshold curves, constraint and optimal thresholds, and Dinkelbach objectives at
  $\epsilon = 0$ (`Remark 4`, Section 3.2; revisited in Section 6.1).
* `Papers.«arxiv-2303.13485».remark_6_rrThresholdCurve_erasure_behavior`: strict anti-monotonicity
  in $\epsilon \in [0, 1)$ of both the numerator and denominator of $\tilde{G}$, strict
  monotonicity of $\epsilon \mapsto \tilde{G}(x)$ on $[0, 1)$, and antitonicity of the
  unconstrained inverse branch $\epsilon \mapsto \tilde{G}^{-1}(\beta)$ (`Remark 6`).
* `Papers.«arxiv-2303.13485».bisectStep`, `Papers.«arxiv-2303.13485».bisectIter`,
  `Papers.«arxiv-2303.13485».bisectIter_bracket`, `Papers.«arxiv-2303.13485».bisectIter_width`,
  `Papers.«arxiv-2303.13485».alg1ThresholdEval`,
  `Papers.«arxiv-2303.13485».alg1ThresholdEval_bracket_and_width`,
  `Papers.«arxiv-2303.13485».alg1Outer_bracket_and_width`, and
  `Papers.«arxiv-2303.13485».alg1Outer_maf_bracket_and_width`: bracket invariants and
  interval-halving convergence guarantees for the nested bisection method (`Algorithm 1` and
  `Remark 7`).

## Source correspondence

* Section 5, Problem (71) (`\label{sumMSE_absence}`), equations (72)–(78), (81)–(108),
  `Theorem 2` (`\label{thm2}`): `rrPolicyExpectedWait`, `rrPolicyRoundLaplace`,
  `rrPolicyEpochLaplace`, `rrPolicyEpochLen`, `rrPolicyTotalMSE`, `rrPolicySumMSE`,
  `rrPolicyDinkelbach`, and `theorem_2_rr_optimal_threshold`.
* Section 3.2, `Remark 4` (revisited in Section 6.1), zero-erasure coincidence:
  `rrConstraintThreshold_zero_erasure`, `rrOptimalThreshold_zero_erasure`,
  `rrDinkelbachAux_zero_erasure`, `rrDinkelbachOptimal_zero_erasure`, and
  `remark_4_rr_zero_erasure_coincidence`.
* Section 5, `Remark 6` (`\label{remark_thm2}`):
  `remark_6_rrThresholdCurve_erasure_behavior`.
* Section 5, `Algorithm 1` (`\label{alg:Thm2}`) and `Remark 7`:
  `bisectStep`, `bisectIter`, `bisectIter_bracket`, `bisectIter_width`, `alg1ThresholdEval`,
  `alg1ThresholdEval_bracket_and_width`, `alg1Outer_bracket_and_width`, and
  `alg1Outer_maf_bracket_and_width`.

## Formalization Notes

See `Papers/arxiv-2303.13485/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2303.13485/ErrataCounterexamples.lean` regarding the standalone equations
(87)–(89) vs. equation (81) epoch Laplace-transform step, its exact cancellation with equations
(43)/(86) for $K = 1$, and Algorithm 1's inverted $\mathcal{O}_\beta > 0$ outer bisection
branch sign.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter BigOperators
open scoped Topology

private lemma integrableOn_sum_finset_rr {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_rr {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_finset_rr s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. RR surrogate functional and global optimality (Problem (71), eqs. (72)–(108)) -/

section Theorem2Optimality

/-- Expected round waiting time $\mathbb{E}[w(\tilde{Y})]$ under Erlang$(K, \mu)$ round service
times for a round-waiting policy $w : \mathbb{R} \to \mathbb{R}$ (Problem (71), eq. (85)). -/
def rrPolicyExpectedWait {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), w z * ProbabilityTheory.gammaPDFReal K sys.μ z

/-- Single-round Laplace factor $A_k(w) = \mathbb{E}[e^{-2\theta_k(w(\tilde{Y}) + \tilde{Y})}]$
for process $k$ under round-waiting policy $w$ (eqs. (87)–(89)). -/
def rrPolicyRoundLaplace {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-2 * sys.θ k * (w z + z)) * ProbabilityTheory.gammaPDFReal K sys.μ z

/-- Geometric-sum epoch Laplace transform $\tilde{F}_k(w) = \frac{(1 - \epsilon) A_k(w)}
{1 - \epsilon A_k(w)}$ across i.i.d. transmission rounds (eqs. (87)–(89)). -/
def rrPolicyEpochLaplace {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) : ℝ :=
  ((1 - sys.ε) * rrPolicyRoundLaplace sys w k) /
    (1 - sys.ε * rrPolicyRoundLaplace sys w k)

/-- Expected epoch duration $\mathbb{E}[\Gamma(K, \epsilon, w)] =
\frac{\mathbb{E}[w(\tilde{Y})] + K/\mu}{1 - \epsilon}$ under policy $w$ (eq. (85)). -/
def rrPolicyEpochLen {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  (rrPolicyExpectedWait sys w + (K : ℝ) / sys.μ) / (1 - sys.ε)

/-- Expected single-epoch cumulative sum MSE across all $K$ processes under policy $w$
(eq. (86), eq. (106)). -/
def rrPolicyTotalMSE {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (rrPolicyEpochLen sys w -
      (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - rrPolicyEpochLaplace sys w k))

/-- Long-term average sum MSE $\sum_{k=1}^K \overline{\mathrm{mse}_{\mathrm{RR}}^{[k]}}(w)$
under policy $w$ (Problem (71), eqs. (103)–(105)). -/
def rrPolicySumMSE {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  rrPolicyTotalMSE sys w / rrPolicyEpochLen sys w

/-- RR Dinkelbach objective $\mathrm{rrPolicyTotalMSE}\,\mathrm{sys}\,w -
\beta \cdot \mathrm{rrPolicyEpochLen}\,\mathrm{sys}\,w$ for general round-waiting policy $w$
(eq. (76), eq. (79), eq. (106)). -/
def rrPolicyDinkelbach {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) (w : ℝ → ℝ) : ℝ :=
  rrPolicyTotalMSE sys w - β * rrPolicyEpochLen sys w

/-- For threshold policy $w_\tau(z) = \max(\tau - z, 0)$ with $\tau \ge 0$,
`rrPolicyExpectedWait` equals `erlangTailWait K sys.μ τ` (eq. (77), eqs. (98)–(101)). -/
theorem rrPolicyExpectedWait_threshold {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    rrPolicyExpectedWait sys (rrThresholdPolicy τ) = erlangTailWait K sys.μ τ :=
  integral_Ioi_rrThresholdPolicy_mul_gammaPDFReal sys.hK sys.hμ hτ

/-- For threshold policy $w_\tau(z) = \max(\tau - z, 0)$ with $\tau \ge 0$,
`rrPolicyRoundLaplace` equals `erlangLaplaceThreshold K sys.μ (sys.θ k) τ`
(eq. (75), eqs. (94)–(96)). -/
theorem rrPolicyRoundLaplace_threshold {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin K) :
    rrPolicyRoundLaplace sys (rrThresholdPolicy τ) k =
      erlangLaplaceThreshold K sys.μ (sys.θ k) τ :=
  integral_Ioi_exp_rrThresholdPolicy_mul_gammaPDFReal sys.hK sys.hμ (sys.hθ k) hτ

/-- For threshold policy $w_\tau(z) = \max(\tau - z, 0)$ with $\tau \ge 0$,
`rrPolicyEpochLaplace` equals `rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ`
(eq. (78), eq. (102)). -/
theorem rrPolicyEpochLaplace_threshold {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin K) :
    rrPolicyEpochLaplace sys (rrThresholdPolicy τ) k =
      rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ := by
  rw [rrPolicyEpochLaplace, rrThresholdEpochLaplace_def, rrPolicyRoundLaplace_threshold sys hτ k]

/-- For threshold policy $w_\tau(z) = \max(\tau - z, 0)$ with $\tau \ge 0$, the long-term
average sum MSE equals `rrThresholdTotalMSE sys τ / rrThresholdEpochLen sys τ`
(eqs. (103)–(106)). -/
theorem rrPolicySumMSE_threshold {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    rrPolicySumMSE sys (rrThresholdPolicy τ) =
      rrThresholdTotalMSE sys τ / rrThresholdEpochLen sys τ := by
  simp only [rrPolicySumMSE, rrPolicyTotalMSE, rrPolicyEpochLen,
    rrThresholdTotalMSE_def, rrThresholdEpochLen_def,
    rrPolicyExpectedWait_threshold sys hτ, rrPolicyEpochLaplace_threshold sys hτ]

private lemma rrPolicyRoundLaplace_mem_Ico {K : ℕ} (sys : MultiProcessOUSystem K)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) (k : Fin K) :
    0 ≤ rrPolicyRoundLaplace sys w k ∧ rrPolicyRoundLaplace sys w k < 1 := by
  have hK := sys.hK; have hμ := sys.hμ; have hθ := sys.hθ k
  have hint_w := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr hK hμ hθ hw_meas hw_nonneg
  have hint_0 := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr hK hμ hθ measurable_const
    (fun _ _ ↦ le_rfl)
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun z _ ↦
    mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hμ z), ?_⟩
  have hle : rrPolicyRoundLaplace sys w k ≤ rrPolicyRoundLaplace sys (fun _ ↦ 0) k := by
    refine setIntegral_mono_on hint_w hint_0 measurableSet_Ioi fun z hz ↦ ?_
    have hpdf0 := ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ)) (r := sys.μ)
      (by positivity) hμ z
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpdf0
    have hwz := hw_nonneg z hz.out.le; nlinarith
  have h0_eq : rrPolicyRoundLaplace sys (fun _ ↦ 0) k =
      erlangLaplaceThreshold K sys.μ (sys.θ k) 0 := by
    have hcongr : EqOn (fun z ↦ Real.exp (-2 * sys.θ k * ((0 : ℝ) + z)) *
          ProbabilityTheory.gammaPDFReal K sys.μ z)
        (fun z ↦ Real.exp (-2 * sys.θ k * (rrThresholdPolicy 0 z + z)) *
          ProbabilityTheory.gammaPDFReal K sys.μ z) (Set.Ioi 0) := fun z hz ↦ by
      simp [show rrThresholdPolicy 0 z = 0 from max_eq_right (by linarith [hz.out])]
    unfold rrPolicyRoundLaplace
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_exp_rrThresholdPolicy_mul_gammaPDFReal hK hμ hθ le_rfl]
  rw [h0_eq] at hle
  exact lt_of_le_of_lt hle (erlangLaplaceThreshold_lt_one hK hμ hθ le_rfl)

private lemma frac_convex_tangent {ε L A : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdenA : 0 < 1 - ε * A) (hdenL : 0 < 1 - ε * L) :
    ((1 - ε) / (1 - ε * L) ^ 2) * (A - L) ≤
      ((1 - ε) * A) / (1 - ε * A) - ((1 - ε) * L) / (1 - ε * L) := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  have hrem : 0 ≤ (ε * (1 - ε) * (A - L) ^ 2) / ((1 - ε * A) * (1 - ε * L) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hε0 h1ε) (sq_nonneg _)) (mul_nonneg hdenA.le (sq_nonneg _))
  have hid : ((1 - ε) * A) / (1 - ε * A) - ((1 - ε) * L) / (1 - ε * L) -
      ((1 - ε) / (1 - ε * L) ^ 2) * (A - L) =
      (ε * (1 - ε) * (A - L) ^ 2) / ((1 - ε * A) * (1 - ε * L) ^ 2) := by
    field_simp [hdenA.ne', hdenL.ne']; ring
  linarith

/-- Global variational optimality for the paper's explicit closed-form equations
(87)–(89)/(103)–(106) Round-Robin functional (`Theorem 2`, equations (72)–(78), Algorithm 1, and
Section 6): if $\beta^* \in [0, \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$ is the unique root of
$\tilde{p}(\beta^*) = 0$ and
$\tau^*_{\mathrm{RR}} = \mathrm{rrOptimalThreshold}\,\mathrm{sys}\,\beta^*$,
then for every measurable nonnegative round-waiting policy $w : \mathbb{R} \to \mathbb{R}$
satisfying the per-process sampling frequency constraint
$\mathbb{E}[w(\tilde{Y})] \ge K / f_{\max} - K / \mu$:
1. $w^*(z) = \max(\tau^*_{\mathrm{RR}} - z, 0)$ globally minimizes the RR Dinkelbach
   functional $\mathrm{rrPolicyDinkelbach}\,\mathrm{sys}\,\beta^*$, and
2. $w^*$ globally minimizes the long-term average sum MSE $\mathrm{rrPolicySumMSE}\,\mathrm{sys}$
   with optimal value $\beta^*$.

For $K = 1$ and all $\epsilon \in [0, 1)$, `ErrataCounterexamples.lean` proves that
`rrPolicySumMSE` coincides identically with the exact unapproximated Problem (71) cycle MSE
(`rrExactSingleProcessSumMSE_eq_rrPolicySumMSE`, `theorem_2_rr_exact_single_process_optimal`). -/
theorem theorem_2_rr_optimal_threshold {K : ℕ} (sys : MultiProcessOUSystem K)
    {β_star : ℝ} (hβ_mem : β_star ∈ Set.Ico 0 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)))
    (hβ_root : rrDinkelbachOptimal sys β_star = 0)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z)
    (hw_int : IntegrableOn (fun z ↦ w z * ProbabilityTheory.gammaPDFReal K sys.μ z) (Set.Ioi 0))
    (hw_con : (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤ rrPolicyExpectedWait sys w) :
    rrPolicyDinkelbach sys β_star (rrThresholdPolicy (rrOptimalThreshold sys β_star)) ≤
      rrPolicyDinkelbach sys β_star w ∧
    rrPolicySumMSE sys (rrThresholdPolicy (rrOptimalThreshold sys β_star)) ≤
      rrPolicySumMSE sys w ∧
    rrPolicySumMSE sys (rrThresholdPolicy (rrOptimalThreshold sys β_star)) = β_star := by
  set τ_star := rrOptimalThreshold sys β_star
  set w_star := rrThresholdPolicy τ_star
  set V := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
  set dW := rrPolicyExpectedWait sys w - rrPolicyExpectedWait sys w_star
  have hτ_star : 0 ≤ τ_star := rrOptimalThreshold_nonneg sys β_star
  have h1ε_pos := sys.one_sub_eps_pos
  have h1ε_ne := h1ε_pos.ne'
  have hdink_star_eq : rrPolicyDinkelbach sys β_star w_star = 0 := by
    have hF_eq : ∀ k, rrPolicyEpochLaplace sys w_star k =
        rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ_star :=
      fun k ↦ rrPolicyEpochLaplace_threshold sys hτ_star k
    unfold rrPolicyDinkelbach rrPolicyTotalMSE rrPolicyEpochLen
    rw [rrPolicyExpectedWait_threshold sys hτ_star]
    simp_rw [hF_eq]
    exact hβ_root
  have hsum_star_eq : rrPolicySumMSE sys w_star = β_star := by
    rw [rrPolicySumMSE_threshold sys hτ_star, div_eq_iff (rrThresholdEpochLen_pos sys hτ_star).ne']
    have := hβ_root; rw [rrDinkelbachOptimal_def, rrDinkelbachAux_def] at this; linarith
  set ζ_star := (rrThresholdCurve sys τ_star - β_star) / (1 - sys.ε)
  have hζ_nonneg : 0 ≤ ζ_star := by
    obtain ⟨hinv0, hG_inv⟩ := thresholdInv_rrThresholdCurve_spec sys hβ_mem.2
    have hG_ge : β_star ≤ rrThresholdCurve sys τ_star := le_trans hG_inv
      ((strictMonoOn_rrThresholdCurve sys).monotoneOn hinv0 hτ_star (le_max_left _ _))
    exact div_nonneg (sub_nonneg.mpr hG_ge) h1ε_pos.le
  have h_comp_slack : 0 ≤ ζ_star * dW := by
    dsimp only [dW]; rw [rrPolicyExpectedWait_threshold sys hτ_star]
    rcases le_or_gt (rrConstraintThreshold sys) (thresholdInv (rrThresholdCurve sys) β_star) with
      hle_con | hgt_con
    · have hstar_eq : τ_star = thresholdInv (rrThresholdCurve sys) β_star := max_eq_left hle_con
      rcases le_or_gt β_star (rrThresholdCurve sys 0) with hβ0 | hβ0
      · rw [show τ_star = 0 by rw [hstar_eq, thresholdInv_eq_zero_of_le hβ0],
          erlangTailWait_zero, sub_zero]
        have hK := sys.hK
        have hEw_nonneg : 0 ≤ rrPolicyExpectedWait sys w := setIntegral_nonneg measurableSet_Ioi
          fun z hz ↦ mul_nonneg (hw_nonneg z hz.out.le)
            (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) sys.hμ z)
        exact mul_nonneg hζ_nonneg hEw_nonneg
      · have hG_eq : rrThresholdCurve sys τ_star = β_star := by
          rw [hstar_eq]
          exact (apply_thresholdInv_eq (continuousOn_rrThresholdCurve sys)
            (strictMonoOn_rrThresholdCurve sys) hβ0.le
            (exists_ge_rrThresholdCurve sys hβ_mem.2)).2
        simp [ζ_star, hG_eq]
    · have hstar_eq : τ_star = rrConstraintThreshold sys := max_eq_right hgt_con.le
      have hcon_pos : 0 < rrConstraintThreshold sys :=
        lt_of_le_of_lt (thresholdInv_rrThresholdCurve_spec sys hβ_mem.2).1 hgt_con
      rw [hstar_eq, erlangTailWait_rrConstraintThreshold_eq_of_pos sys hcon_pos]
      exact mul_nonneg hζ_nonneg (sub_nonneg.mpr hw_con)
  let c : Fin K → ℝ := fun k ↦
    ouStationaryVar (sys.θ k) (sys.σ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
      ((1 - sys.ε) ^ 2 / (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ_star) ^ 2)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
    have hden := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hτ_star
    dsimp only [c]; positivity
  have hw_star_int := integrableOn_Ioi_rrThresholdPolicy_mul_gammaPDFReal sys.hK sys.hμ hτ_star
  have hw_star_meas : Measurable w_star := measurable_rrThresholdPolicy τ_star
  let term_k : Fin K → ℝ → ℝ := fun k z ↦ c k *
    (Real.exp (-2 * sys.θ k * τ_star) * (w z - w_star z) +
      (Real.exp (-2 * sys.θ k * (w z + z)) - Real.exp (-2 * sys.θ k * (w_star z + z))) /
        (2 * sys.θ k))
  have h_ptwise : 0 ≤ ∫ z in Set.Ioi (0 : ℝ),
      (∑ k : Fin K, term_k k z) * ProbabilityTheory.gammaPDFReal K sys.μ z := by
    have hK := sys.hK
    refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ mul_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_pos k).le ?_)
      (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) sys.hμ z)
    have hθ := sys.hθ k; have h2θ : 0 < 2 * sys.θ k := by linarith
    have hexp_conv := Real.add_one_le_exp (-2 * sys.θ k * (w z - w_star z))
    have hexp_pos := Real.exp_pos (-2 * sys.θ k * (w_star z + z))
    have hexp_mul : Real.exp (-2 * sys.θ k * (w z + z)) =
        Real.exp (-2 * sys.θ k * (w_star z + z)) * Real.exp (-2 * sys.θ k * (w z - w_star z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1d : (Real.exp (-2 * sys.θ k * τ_star) - Real.exp (-2 * sys.θ k * (w_star z + z))) *
        (w z - w_star z) ≤ Real.exp (-2 * sys.θ k * τ_star) * (w z - w_star z) +
          (Real.exp (-2 * sys.θ k * (w z + z)) - Real.exp (-2 * sys.θ k * (w_star z + z))) /
            (2 * sys.θ k) := by
      rw [sub_mul, ← sub_le_iff_le_add', le_div_iff₀ h2θ, hexp_mul]; nlinarith
    have hprod_nonneg : 0 ≤ (Real.exp (-2 * sys.θ k * τ_star) -
        Real.exp (-2 * sys.θ k * (w_star z + z))) * (w z - w_star z) := by
      rcases le_or_gt z τ_star with hle | hgt
      · have hws : w_star z = τ_star - z := by
          simp only [w_star, rrThresholdPolicy_def]; exact max_eq_left (sub_nonneg.mpr hle)
        simp [show w_star z + z = τ_star by linarith]
      · have hws : w_star z = 0 := by
          simp only [w_star, rrThresholdPolicy_def]; exact max_eq_right (sub_nonpos.mpr hgt.le)
        rw [hws, zero_add, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
          (hw_nonneg z hz.out.le)
    linarith
  have hdink_diff : 0 ≤ rrPolicyDinkelbach sys β_star w - rrPolicyDinkelbach sys β_star w_star := by
    have h_int_expand : (∫ z in Set.Ioi (0 : ℝ),
        (∑ k : Fin K, term_k k z) * ProbabilityTheory.gammaPDFReal K sys.μ z) =
        (V - rrThresholdCurve sys τ_star) * dW + ∑ k : Fin K, c k *
          ((rrPolicyRoundLaplace sys w k - rrPolicyRoundLaplace sys w_star k) / (2 * sys.θ k)) := by
      let fk : Fin K → ℝ → ℝ := fun k z ↦
        (c k * Real.exp (-2 * sys.θ k * τ_star)) *
          (w z * ProbabilityTheory.gammaPDFReal K sys.μ z -
            w_star z * ProbabilityTheory.gammaPDFReal K sys.μ z) +
        (c k / (2 * sys.θ k)) *
          (Real.exp (-2 * sys.θ k * (w z + z)) * ProbabilityTheory.gammaPDFReal K sys.μ z -
            Real.exp (-2 * sys.θ k * (w_star z + z)) * ProbabilityTheory.gammaPDFReal K sys.μ z)
      have hsum_fn : (fun z : ℝ ↦ (∑ k : Fin K, term_k k z) *
          ProbabilityTheory.gammaPDFReal K sys.μ z) = fun z : ℝ ↦ ∑ k : Fin K, fk k z := by
        funext z; dsimp only [term_k, fk]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hint_k : ∀ k : Fin K, IntegrableOn (fk k) (Set.Ioi 0) := fun k ↦
        ((hw_int.sub hw_star_int).const_mul _).add
          (((integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr sys.hK sys.hμ (sys.hθ k) hw_meas
            hw_nonneg).sub
            (integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr sys.hK sys.hμ (sys.hθ k) hw_star_meas
              (fun _ _ ↦ le_max_right _ _))).const_mul _)
      rw [hsum_fn, integral_sum_finset_rr Finset.univ (fun k _ ↦ hint_k k)]
      have hterm_eq : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          (∫ z in Set.Ioi (0 : ℝ), fk k z) = (ouStationaryVar (sys.θ k) (sys.σ k) -
            ouStationaryVar (sys.θ k) (sys.σ k) * (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) *
              (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * τ_star)) /
                (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ_star) ^ 2))) * dW +
          c k * ((rrPolicyRoundLaplace sys w k - rrPolicyRoundLaplace sys w_star k) /
            (2 * sys.θ k)) := by
        intro k _
        have hexp_w := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr sys.hK sys.hμ (sys.hθ k)
          hw_meas hw_nonneg
        have hexp_ws := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr sys.hK sys.hμ (sys.hθ k)
          hw_star_meas (fun _ _ ↦ le_max_right _ _)
        have hadd := integral_add
          ((hw_int.sub hw_star_int).const_mul (c k * Real.exp (-2 * sys.θ k * τ_star)))
          ((hexp_w.sub hexp_ws).const_mul (c k / (2 * sys.θ k)))
        dsimp only [Pi.add_apply, Pi.sub_apply, fk] at hadd ⊢
        rw [hadd, integral_const_mul, integral_const_mul,
          integral_sub hw_int hw_star_int, integral_sub hexp_w hexp_ws]
        dsimp only [dW, c]; unfold rrPolicyExpectedWait rrPolicyRoundLaplace; ring
      have hsum_sub : (∑ i : Fin K, (ouStationaryVar (sys.θ i) (sys.σ i) -
          ouStationaryVar (sys.θ i) (sys.σ i) * (1 - (sys.μ / (sys.μ + 2 * sys.θ i)) *
            (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ i * τ_star)) /
              (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ i) τ_star) ^ 2)))) =
          V - rrThresholdCurve sys τ_star := by
        dsimp only [V]; rw [rrThresholdCurve_def, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_sub]
    let ep_term : Fin K → ℝ := fun k ↦
      ouStationaryVar (sys.θ k) (sys.σ k) * ((1 - sys.ε) / (2 * sys.θ k)) *
        (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (rrPolicyEpochLaplace sys w k - rrPolicyEpochLaplace sys w_star k)
    have h_convex_sum : ∑ k : Fin K, c k *
        ((rrPolicyRoundLaplace sys w k - rrPolicyRoundLaplace sys w_star k) / (2 * sys.θ k)) ≤
        ∑ k : Fin K, ep_term k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
      have hL_star : rrPolicyRoundLaplace sys w_star k =
          erlangLaplaceThreshold K sys.μ (sys.θ k) τ_star :=
        rrPolicyRoundLaplace_threshold sys hτ_star k
      have hden_star := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hτ_star
      obtain ⟨hA_nonneg, hA_lt⟩ := rrPolicyRoundLaplace_mem_Ico sys hw_meas hw_nonneg k
      have hden_w : 0 < 1 - sys.ε * rrPolicyRoundLaplace sys w k := by
        have : sys.ε * rrPolicyRoundLaplace sys w k < 1 := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right sys.hε_lt_one.le hA_nonneg) (by simpa using hA_lt)
        linarith
      have h_tan := frac_convex_tangent sys.hε_nonneg sys.hε_lt_one hden_w hden_star
      rw [← hL_star] at h_tan
      have hscale : 0 ≤ ouStationaryVar (sys.θ k) (sys.σ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
          ((1 - sys.ε) / (2 * sys.θ k)) := by positivity
      calc
        c k * ((rrPolicyRoundLaplace sys w k - rrPolicyRoundLaplace sys w_star k) / (2 * sys.θ k))
          = ouStationaryVar (sys.θ k) (sys.σ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
              ((1 - sys.ε) / (2 * sys.θ k)) *
              ((1 - sys.ε) / (1 - sys.ε * rrPolicyRoundLaplace sys w_star k) ^ 2 *
                (rrPolicyRoundLaplace sys w k - rrPolicyRoundLaplace sys w_star k)) := by
            rw [hL_star]; dsimp only [c]; ring
        _ ≤ ouStationaryVar (sys.θ k) (sys.σ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
              ((1 - sys.ε) / (2 * sys.θ k)) *
              (rrPolicyEpochLaplace sys w k - rrPolicyEpochLaplace sys w_star k) :=
            mul_le_mul_of_nonneg_left h_tan hscale
        _ = ep_term k := by dsimp only [ep_term]; ring
    have hdink_alg : rrPolicyDinkelbach sys β_star w - rrPolicyDinkelbach sys β_star w_star =
        (1 / (1 - sys.ε)) * ((V - β_star) * dW + ∑ k : Fin K, ep_term k) := by
      unfold rrPolicyDinkelbach rrPolicyTotalMSE rrPolicyEpochLen
      have hsplit : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
          ((rrPolicyExpectedWait sys w + (K : ℝ) / sys.μ) / (1 - sys.ε) -
            (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
              (1 - rrPolicyEpochLaplace sys w k))) -
          (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
            ((rrPolicyExpectedWait sys w_star + (K : ℝ) / sys.μ) / (1 - sys.ε) -
              (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
                (1 - rrPolicyEpochLaplace sys w_star k))) =
          (1 / (1 - sys.ε)) * (V * dW + ∑ k : Fin K, ep_term k) := by
        have h1 : (1 / (1 - sys.ε)) * (V * dW) =
            ∑ k : Fin K, (1 / (1 - sys.ε)) * (ouStationaryVar (sys.θ k) (sys.σ k) * dW) := by
          dsimp only [V]; rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, mul_add, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [dW, ep_term]; field_simp [h1ε_ne]; ring
      have h_lin : ∀ A B : ℝ,
          (A - β_star * ((rrPolicyExpectedWait sys w + (K : ℝ) / sys.μ) / (1 - sys.ε))) -
          (B - β_star * ((rrPolicyExpectedWait sys w_star + (K : ℝ) / sys.μ) / (1 - sys.ε))) =
          (A - B) - (1 / (1 - sys.ε)) * (β_star * dW) := by
        intro A B; dsimp only [dW]; field_simp [h1ε_ne]; ring
      rw [h_lin, hsplit]; ring
    have hζ_decomp : (V - β_star) * dW =
        (V - rrThresholdCurve sys τ_star) * dW + (1 - sys.ε) * (ζ_star * dW) := by
      have hG_sub : rrThresholdCurve sys τ_star - β_star = (1 - sys.ε) * ζ_star := by
        simp [ζ_star, mul_div_cancel₀ _ h1ε_ne]
      calc (V - β_star) * dW = (V - rrThresholdCurve sys τ_star + (1 - sys.ε) * ζ_star) * dW := by
            congr 1; linarith
        _ = (V - rrThresholdCurve sys τ_star) * dW + (1 - sys.ε) * (ζ_star * dW) := by ring
    have h_inner_nonneg : 0 ≤ (V - rrThresholdCurve sys τ_star) * dW +
        (1 - sys.ε) * (ζ_star * dW) + ∑ k : Fin K, ep_term k := by
      have h_slack_scaled := mul_nonneg h1ε_pos.le h_comp_slack
      linarith [h_ptwise, h_int_expand, h_convex_sum]
    rw [hdink_alg, hζ_decomp]
    exact mul_nonneg (one_div_nonneg.mpr h1ε_pos.le) h_inner_nonneg
  have hlen_w_pos : 0 < rrPolicyEpochLen sys w := by
    unfold rrPolicyEpochLen
    have hK := sys.hK
    have hEw_nonneg : 0 ≤ rrPolicyExpectedWait sys w := setIntegral_nonneg measurableSet_Ioi
      fun z hz ↦ mul_nonneg (hw_nonneg z hz.out.le)
        (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) sys.hμ z)
    have hK_pos : 0 < (K : ℝ) / sys.μ := div_pos (Nat.cast_pos.mpr sys.hK) sys.hμ
    exact div_pos (by linarith) h1ε_pos
  have hdink_w_nonneg : 0 ≤ rrPolicyDinkelbach sys β_star w := by linarith
  have hsum_le : β_star ≤ rrPolicySumMSE sys w := by
    unfold rrPolicySumMSE; rw [le_div_iff₀ hlen_w_pos]
    unfold rrPolicyDinkelbach at hdink_w_nonneg; linarith
  exact ⟨by linarith, hsum_star_eq ▸ hsum_le, hsum_star_eq⟩

end Theorem2Optimality

/-! ### 2. Zero-erasure coincidence with MAF (Remark 4) and nested bisection (Algorithm 1) -/

section Remark4AndAlgorithm1

/-- At zero erasure probability $\epsilon = 0$, the RR sampling-constraint threshold coincides
with the MAF sampling-constraint threshold (`Remark 4`). -/
theorem rrConstraintThreshold_zero_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) :
    rrConstraintThreshold sys = mafConstraintThreshold sys := by
  have hH : mafExpectedWait K sys.ε sys.μ = erlangTailWait K sys.μ :=
    funext fun τ ↦ hε ▸ mafExpectedWait_zero_erasure K sys.μ τ
  rw [rrConstraintThreshold_def, mafConstraintThreshold_def, hH, hε]
  simp only [sub_zero, div_one, one_mul]
  rcases le_total 0 ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h,
      thresholdInv_eq_zero_of_le (by rwa [erlangTailWait_zero]),
      thresholdInv_eq_zero_of_le (by rw [erlangTailWait_zero])]

/-- At zero erasure probability $\epsilon = 0$, the optimal RR threshold coincides with the
optimal MAF threshold (`Remark 4`). -/
theorem rrOptimalThreshold_zero_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) (β : ℝ) :
    rrOptimalThreshold sys β = mafOptimalThreshold sys β := by
  have hG : rrThresholdCurve sys = mafThresholdCurve sys :=
    funext fun x ↦ by rw [rrThresholdCurve_zero_erasure sys hε x, mafThresholdCurve_def]
  rw [rrOptimalThreshold_def, mafOptimalThreshold_def, hG,
    rrConstraintThreshold_zero_erasure sys hε]

/-- At zero erasure probability $\epsilon = 0$, the RR Dinkelbach objective coincides with the
MAF Dinkelbach objective for every threshold $\tau$ (`Remark 4`). -/
theorem rrDinkelbachAux_zero_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) (β τ : ℝ) :
    rrDinkelbachAux sys β τ = mafDinkelbachAux sys β τ := by
  have hlen : rrThresholdEpochLen sys τ = mafThresholdEpochLen sys τ := by
    rw [rrThresholdEpochLen_def, mafThresholdEpochLen_def, hε, mafExpectedWait_zero_erasure]
    ring
  rw [rrDinkelbachAux_def, mafDinkelbachAux_def, rrThresholdTotalMSE_def,
    mafThresholdTotalMSE_def, hlen, mafThresholdEpochLen_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hF_eq : rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ =
      mafEpochLaplace K sys.ε sys.μ (sys.θ k) τ := by
    rw [hε, mafEpochLaplace_zero_erasure, rrThresholdEpochLaplace_def, rrEpochLaplace_def]
  rw [hF_eq]

/-- At zero erasure probability $\epsilon = 0$, `rrDinkelbachOptimal` coincides identically with
`mafDinkelbachOptimal` (`Remark 4`). -/
theorem rrDinkelbachOptimal_zero_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) (β : ℝ) :
    rrDinkelbachOptimal sys β = mafDinkelbachOptimal sys β := by
  rw [rrDinkelbachOptimal_def, mafDinkelbachOptimal_def,
    rrOptimalThreshold_zero_erasure sys hε β, rrDinkelbachAux_zero_erasure sys hε]

/-- Zero-erasure coincidence between Round-Robin and Maximum-Age-First scheduling (`Remark 4`,
Section 3.2; revisited in Section 6.1): when $\epsilon = 0$, the RR threshold curve, optimal
threshold, and Dinkelbach objective coincide identically with the MAF characterization, and
`mafEpochLaplace K 0 μ θ τ = rrEpochLaplace K 0 μ θ τ`. -/
theorem remark_4_rr_zero_erasure_coincidence {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) :
    rrThresholdCurve sys = mafThresholdCurve sys ∧
      (∀ β, rrOptimalThreshold sys β = mafOptimalThreshold sys β) ∧
      (∀ β τ, rrDinkelbachAux sys β τ = mafDinkelbachAux sys β τ) ∧
      (∀ β, rrDinkelbachOptimal sys β = mafDinkelbachOptimal sys β) ∧
      (∀ k τ, mafEpochLaplace K 0 sys.μ (sys.θ k) τ = rrEpochLaplace K 0 sys.μ (sys.θ k) τ) :=
  ⟨funext fun x ↦ by rw [rrThresholdCurve_zero_erasure sys hε x, mafThresholdCurve_def],
    rrOptimalThreshold_zero_erasure sys hε,
    rrDinkelbachAux_zero_erasure sys hε,
    rrDinkelbachOptimal_zero_erasure sys hε,
    fun k τ ↦ mafEpochLaplace_zero_erasure K sys.μ (sys.θ k) τ⟩

/-- Erasure-probability behavior of the RR threshold characterization curve $\tilde{G}$
(`Remark 6`, `\label{remark_thm2}`): for `K ≥ 1`, `μ > 0`, `θ > 0`, and `x ≥ 0`, both the
numerator $\epsilon \mapsto (1 - \epsilon)^2 e^{-2\theta x}$ and the denominator
$\epsilon \mapsto (1 - \epsilon L_k(x))^2$ are strictly decreasing on $[0, 1)$. Moreover, since
$0 < L_k(x) < 1$, for fixed `x ≥ 0` the curve
$\epsilon \mapsto \tilde{G}_{\boldsymbol{\theta},\boldsymbol{\sigma}^2,\epsilon}(x)$ is
strictly increasing on $[0, 1)$, and for fixed `β : ℝ` the unconstrained inverse branch
$\epsilon \mapsto \tilde{G}^{-1}_{\boldsymbol{\theta},\boldsymbol{\sigma}^2,\epsilon}(\beta)$ is
antitone on $[0, 1)$. -/
theorem remark_6_rrThresholdCurve_erasure_behavior {K : ℕ} (sys : MultiProcessOUSystem K) :
    let sysAt : ℝ → MultiProcessOUSystem K := fun ε ↦
      if hε : ε ∈ Set.Ico (0 : ℝ) 1 then
        { sys with ε := ε, hε_nonneg := hε.1, hε_lt_one := hε.2 }
      else sys
    (∀ θ > 0, ∀ x ≥ 0,
      StrictAntiOn (fun ε : ℝ ↦ (1 - ε) ^ 2 * Real.exp (-2 * θ * x)) (Set.Ico 0 1) ∧
      StrictAntiOn (fun ε : ℝ ↦ (1 - ε * erlangLaplaceThreshold K sys.μ θ x) ^ 2)
        (Set.Ico 0 1)) ∧
    (∀ x ≥ 0, StrictMonoOn (fun ε : ℝ ↦ rrThresholdCurve (sysAt ε) x) (Set.Ico 0 1)) ∧
    (∀ β : ℝ, AntitoneOn (fun ε : ℝ ↦ thresholdInv (rrThresholdCurve (sysAt ε)) β)
      (Set.Ico 0 1)) := by
  dsimp only
  let sysAt : ℝ → MultiProcessOUSystem K := fun ε ↦
    if hε : ε ∈ Set.Ico (0 : ℝ) 1 then
      { sys with ε := ε, hε_nonneg := hε.1, hε_lt_one := hε.2 }
    else sys
  have hmono : ∀ x ≥ 0, StrictMonoOn (fun ε : ℝ ↦ rrThresholdCurve (sysAt ε) x) (Set.Ico 0 1) := by
    intro x hx ε₁ hε₁ ε₂ hε₂ hlt
    dsimp only
    have hs₁ : sysAt ε₁ = { sys with ε := ε₁, hε_nonneg := hε₁.1, hε_lt_one := hε₁.2 } := by
      dsimp only [sysAt]; split_ifs; rfl
    have hs₂ : sysAt ε₂ = { sys with ε := ε₂, hε_nonneg := hε₂.1, hε_lt_one := hε₂.2 } := by
      dsimp only [sysAt]; split_ifs; rfl
    rw [hs₁, hs₂, rrThresholdCurve_def, rrThresholdCurve_def]
    dsimp only
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_
    have hμ := sys.hμ
    have hθ := sys.hθ k
    have hvar := ouStationaryVar_pos hθ (sys.hσ k)
    have hfac : 0 < sys.μ / (sys.μ + 2 * sys.θ k) := div_pos hμ (by linarith)
    set L := erlangLaplaceThreshold K sys.μ (sys.θ k) x
    have hL_pos : 0 < L := erlangLaplaceThreshold_pos K hμ hθ x
    have hL_lt : L < 1 := erlangLaplaceThreshold_lt_one sys.hK hμ hθ hx
    have hden₁ : 0 < 1 - ε₁ * L := by nlinarith [hε₁.1, hε₁.2]
    have hden₂ : 0 < 1 - ε₂ * L := by nlinarith [hε₂.1, hε₂.2]
    have hq_pos : 0 < (1 - ε₂) / (1 - ε₂ * L) := div_pos (sub_pos.mpr hε₂.2) hden₂
    have hq_lt : (1 - ε₂) / (1 - ε₂ * L) < (1 - ε₁) / (1 - ε₁ * L) := by
      rw [div_lt_div_iff₀ hden₂ hden₁]
      nlinarith
    have hsq_lt : ((1 - ε₂) ^ 2) / (1 - ε₂ * L) ^ 2 < ((1 - ε₁) ^ 2) / (1 - ε₁ * L) ^ 2 := by
      rw [← div_pow, ← div_pow]
      nlinarith
    have hexp : 0 < Real.exp (-2 * sys.θ k * x) := Real.exp_pos _
    have hratio_lt :
        ((1 - ε₂) ^ 2 * Real.exp (-2 * sys.θ k * x)) / (1 - ε₂ * L) ^ 2 <
        ((1 - ε₁) ^ 2 * Real.exp (-2 * sys.θ k * x)) / (1 - ε₁ * L) ^ 2 := by
      rw [mul_div_right_comm, mul_div_right_comm]
      exact mul_lt_mul_of_pos_right hsq_lt hexp
    have hmul_lt := mul_lt_mul_of_pos_left hratio_lt hfac
    nlinarith
  refine ⟨fun θ hθ x hx ↦ ⟨?_, ?_⟩, hmono, ?_⟩
  · intro ε₁ hε₁ ε₂ hε₂ hlt
    have hexp : 0 < Real.exp (-2 * θ * x) := Real.exp_pos _
    have hsq : (1 - ε₂) ^ 2 < (1 - ε₁) ^ 2 := by nlinarith [hε₁.1, hε₁.2, hε₂.1, hε₂.2]
    exact mul_lt_mul_of_pos_right hsq hexp
  · intro ε₁ hε₁ ε₂ hε₂ hlt
    set L := erlangLaplaceThreshold K sys.μ θ x
    have hL_pos : 0 < L := erlangLaplaceThreshold_pos K sys.hμ hθ x
    have hL_lt : L < 1 := erlangLaplaceThreshold_lt_one sys.hK sys.hμ hθ hx
    have hden₁ : 0 < 1 - ε₁ * L := by nlinarith [hε₁.1, hε₁.2]
    have hden₂ : 0 < 1 - ε₂ * L := by nlinarith [hε₂.1, hε₂.2]
    have hlt_den : 1 - ε₂ * L < 1 - ε₁ * L := by nlinarith
    nlinarith
  · intro β ε₁ hε₁ ε₂ hε₂ hle
    dsimp only
    let S₁ : Set ℝ := {x : ℝ | 0 ≤ x ∧ β ≤ rrThresholdCurve (sysAt ε₁) x}
    let S₂ : Set ℝ := {x : ℝ | 0 ≤ x ∧ β ≤ rrThresholdCurve (sysAt ε₂) x}
    have hsub : S₁ ⊆ S₂ := fun x hx ↦
      ⟨hx.1, le_trans hx.2 ((hmono x hx.1).monotoneOn hε₁ hε₂ hle)⟩
    have hsum : ∀ ε, (∑ k : Fin K, ouStationaryVar ((sysAt ε).θ k) ((sysAt ε).σ k)) =
        ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) := by
      intro ε; dsimp only [sysAt]; split_ifs <;> rfl
    rcases lt_or_ge β (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) with hβ_lt | hβ_ge
    · obtain ⟨x₀, hx₀, hβx₀⟩ := exists_ge_rrThresholdCurve (sysAt ε₁) (by rw [hsum]; exact hβ_lt)
      exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ ⟨x₀, hx₀, hβx₀⟩ hsub
    · have hS₁_empty : S₁ = ∅ := by
        ext x
        simp only [S₁, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx
        have hlt := rrThresholdCurve_lt_sum_stationaryVar (sysAt ε₁) hx
        linarith [hsum ε₁]
      have hS₂_empty : S₂ = ∅ := by
        ext x
        simp only [S₂, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx
        have hlt := rrThresholdCurve_lt_sum_stationaryVar (sysAt ε₂) hx
        linarith [hsum ε₂]
      change sInf S₂ ≤ sInf S₁
      rw [hS₁_empty, hS₂_empty]

/-- Single bisection update step on bracket `(a, b)` for root-finding of `f`. -/
def bisectStep (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if 0 < f mid then (ab.1, mid) else (mid, ab.2)

/-- `N`-step iterated bisection on initial bracket `ab`. -/
def bisectIter (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  (bisectStep f)^[N] ab

private lemma bisectStep_bracket (f : ℝ → ℝ) (ab : ℝ × ℝ)
    (hab : ab.1 ≤ ab.2) (hlo : f ab.1 ≤ 0) (hhi : 0 ≤ f ab.2) :
    (bisectStep f ab).1 ≤ (bisectStep f ab).2 ∧
      f (bisectStep f ab).1 ≤ 0 ∧ 0 ≤ f (bisectStep f ab).2 := by
  dsimp only [bisectStep]; split_ifs with hmid
  · exact ⟨by linarith, hlo, hmid.le⟩
  · exact ⟨by linarith, not_lt.mp hmid, hhi⟩

private lemma bisectStep_width (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    (bisectStep f ab).2 - (bisectStep f ab).1 = (ab.2 - ab.1) / 2 := by
  dsimp only [bisectStep]; split_ifs <;> ring

private lemma bisectStep_subinterval (f : ℝ → ℝ) (ab : ℝ × ℝ) (hab : ab.1 ≤ ab.2) :
    ab.1 ≤ (bisectStep f ab).1 ∧ (bisectStep f ab).1 ≤ (bisectStep f ab).2 ∧
      (bisectStep f ab).2 ≤ ab.2 := by
  dsimp only [bisectStep]; split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma bisectIter_subinterval (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ) (hab : ab.1 ≤ ab.2) :
    ab.1 ≤ (bisectIter f N ab).1 ∧ (bisectIter f N ab).1 ≤ (bisectIter f N ab).2 ∧
      (bisectIter f N ab).2 ≤ ab.2 := by
  induction N with
  | zero => exact ⟨le_rfl, hab, le_rfl⟩
  | succ n ih =>
    rw [bisectIter, Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := bisectStep_subinterval f (bisectIter f n ab) ih.2.1
    exact ⟨le_trans ih.1 h1, h2, le_trans h3 ih.2.2⟩

/-- Bracket invariant for iterated bisection: if `ab.1 ≤ ab.2`, `f ab.1 ≤ 0`, and `0 ≤ f ab.2`,
then after `N` bisection steps the bracket endpoints remain ordered and straddle a root
(`f lo ≤ 0 ≤ f hi`). -/
theorem bisectIter_bracket (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ)
    (hab : ab.1 ≤ ab.2) (hlo : f ab.1 ≤ 0) (hhi : 0 ≤ f ab.2) :
    (bisectIter f N ab).1 ≤ (bisectIter f N ab).2 ∧
      f (bisectIter f N ab).1 ≤ 0 ∧ 0 ≤ f (bisectIter f N ab).2 := by
  induction N with
  | zero => exact ⟨hab, hlo, hhi⟩
  | succ n ih =>
    rw [bisectIter, Function.iterate_succ_apply']
    exact bisectStep_bracket f (bisectIter f n ab) ih.1 ih.2.1 ih.2.2

/-- Interval-halving guarantee for iterated bisection: after `N` bisection steps, the bracket
width is `(ab.2 - ab.1) / 2 ^ N`. -/
theorem bisectIter_width (f : ℝ → ℝ) (N : ℕ) (ab : ℝ × ℝ) :
    (bisectIter f N ab).2 - (bisectIter f N ab).1 = (ab.2 - ab.1) / 2 ^ N := by
  induction N with
  | zero => simp [bisectIter]
  | succ n ih =>
    rw [bisectIter, Function.iterate_succ_apply', bisectStep_width]
    change ((bisectIter f n ab).2 - (bisectIter f n ab).1) / 2 = (ab.2 - ab.1) / 2 ^ (n + 1)
    rw [ih, pow_succ]; ring

/-- Inner nested bisection threshold evaluation for candidate MSE value `β`, upper threshold
bound `τ_max`, and `N` inner iterations (`Algorithm 1`, `\label{alg:Thm2}`). -/
def alg1ThresholdEval {K : ℕ} (sys : MultiProcessOUSystem K)
    (N : ℕ) (τ_max β : ℝ) : ℝ :=
  let ab₀ := bisectIter (fun τ ↦ rrThresholdCurve sys τ - β) N (0, τ_max)
  let τ₀ := (ab₀.1 + ab₀.2) / 2
  if erlangTailWait K sys.μ τ₀ < (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ then
    let ab₁ := bisectIter
      (fun τ ↦ erlangTailWait K sys.μ τ - ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)) N (τ₀, τ_max)
    (ab₁.1 + ab₁.2) / 2
  else
    τ₀

/-- Inner bisection verification for `alg1ThresholdEval` (`Algorithm 1`, `\label{alg:Thm2}`):
when `0 ≤ τ_max`, `rrThresholdCurve sys 0 ≤ β ≤ rrThresholdCurve sys τ_max`, and
`K / fmax - K / μ ≤ erlangTailWait K sys.μ τ_max`, the unconstrained bisection bracket `ab₀`
preserves root straddling and shrinks to width `τ_max / 2 ^ N`; if the sampling constraint is
active at `τ₀`, the constrained bisection bracket `ab₁` also preserves root straddling and shrinks
to width `(τ_max - τ₀) / 2 ^ N`; and the returned threshold lies in `[0, τ_max]`. -/
theorem alg1ThresholdEval_bracket_and_width {K : ℕ} (sys : MultiProcessOUSystem K)
    (N : ℕ) {τ_max β : ℝ} (hτ_max : 0 ≤ τ_max)
    (hβ_lo : rrThresholdCurve sys 0 ≤ β) (hβ_hi : β ≤ rrThresholdCurve sys τ_max)
    (hH_hi : (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤ erlangTailWait K sys.μ τ_max) :
    let f₀ := fun τ : ℝ ↦ rrThresholdCurve sys τ - β
    let ab₀ := bisectIter f₀ N (0, τ_max)
    let τ₀ := (ab₀.1 + ab₀.2) / 2
    let f₁ := fun τ : ℝ ↦ erlangTailWait K sys.μ τ - ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)
    let ab₁ := bisectIter f₁ N (τ₀, τ_max)
    (ab₀.1 ≤ ab₀.2 ∧ f₀ ab₀.1 ≤ 0 ∧ 0 ≤ f₀ ab₀.2 ∧ ab₀.2 - ab₀.1 = τ_max / 2 ^ N) ∧
    (erlangTailWait K sys.μ τ₀ < (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ →
      ab₁.1 ≤ ab₁.2 ∧ f₁ ab₁.1 ≤ 0 ∧ 0 ≤ f₁ ab₁.2 ∧
        ab₁.2 - ab₁.1 = (τ_max - τ₀) / 2 ^ N) ∧
    (0 ≤ alg1ThresholdEval sys N τ_max β ∧ alg1ThresholdEval sys N τ_max β ≤ τ_max) := by
  dsimp only
  set f₀ := fun τ : ℝ ↦ rrThresholdCurve sys τ - β
  set ab₀ := bisectIter f₀ N (0, τ_max)
  set τ₀ := (ab₀.1 + ab₀.2) / 2
  set f₁ := fun τ : ℝ ↦ erlangTailWait K sys.μ τ - ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)
  set ab₁ := bisectIter f₁ N (τ₀, τ_max)
  have hbr₀ := bisectIter_bracket f₀ N (0, τ_max) hτ_max (sub_nonpos.mpr hβ_lo)
    (sub_nonneg.mpr hβ_hi)
  have hw₀ := bisectIter_width f₀ N (0, τ_max)
  rw [sub_zero] at hw₀
  have hsub₀ := bisectIter_subinterval f₀ N (0, τ_max) hτ_max
  have hτ₀_lo : 0 ≤ τ₀ := by dsimp only [τ₀]; linarith [hsub₀.1, hsub₀.2.1]
  have hτ₀_hi : τ₀ ≤ τ_max := by dsimp only [τ₀]; linarith [hsub₀.2.1, hsub₀.2.2]
  have hbr₁_imp : erlangTailWait K sys.μ τ₀ < (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ →
      ab₁.1 ≤ ab₁.2 ∧ f₁ ab₁.1 ≤ 0 ∧ 0 ≤ f₁ ab₁.2 ∧
        ab₁.2 - ab₁.1 = (τ_max - τ₀) / 2 ^ N := by
    intro hlt
    obtain ⟨h1, h2, h3⟩ := bisectIter_bracket f₁ N (τ₀, τ_max) hτ₀_hi (sub_nonpos.mpr hlt.le)
      (sub_nonneg.mpr hH_hi)
    exact ⟨h1, h2, h3, bisectIter_width f₁ N (τ₀, τ_max)⟩
  refine ⟨⟨hbr₀.1, hbr₀.2.1, hbr₀.2.2, hw₀⟩, hbr₁_imp, ?_⟩
  unfold alg1ThresholdEval
  dsimp only
  split_ifs with hlt
  · have hsub₁ := bisectIter_subinterval f₁ N (τ₀, τ_max) hτ₀_hi
    change 0 ≤ (ab₁.1 + ab₁.2) / 2 ∧ (ab₁.1 + ab₁.2) / 2 ≤ τ_max
    constructor <;> linarith [hsub₁.1, hsub₁.2.1, hsub₁.2.2]
  · exact ⟨hτ₀_lo, hτ₀_hi⟩

/-- On the initial outer bisection bracket `(0, ∑ k, ouStationaryVar (sys.θ k) (sys.σ k))`, `N`
outer bisection steps on `β ↦ -rrDinkelbachOptimal sys β` maintain a valid root-straddling
bracket of width `(∑ k, ouStationaryVar (sys.θ k) (sys.σ k)) / 2 ^ N` (`Algorithm 1`,
`\label{alg:Thm2}`). Negating the strictly decreasing Dinkelbach objective repairs Algorithm 1's
inverted $\mathcal{O}_\beta > 0$ branch sign (refuted in `ErrataCounterexamples.lean`). -/
theorem alg1Outer_bracket_and_width {K : ℕ} (sys : MultiProcessOUSystem K) (N : ℕ) :
    let V_max := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
    let f := fun β : ℝ ↦ -rrDinkelbachOptimal sys β
    let res := bisectIter f N (0, V_max)
    res.1 ≤ res.2 ∧ f res.1 ≤ 0 ∧ 0 ≤ f res.2 ∧ res.2 - res.1 = V_max / 2 ^ N := by
  dsimp only
  set V_max := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
  have hV_pos : 0 < V_max := Finset.sum_pos
    (fun k _ ↦ ouStationaryVar_pos (sys.hθ k) (sys.hσ k)) ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  have hf0 : -rrDinkelbachOptimal sys 0 ≤ 0 := by
    rw [neg_nonpos, rrDinkelbachOptimal_def, rrDinkelbachAux_def]
    simpa using (rrThresholdTotalMSE_bounds sys (rrOptimalThreshold_nonneg sys 0)).1.le
  have hfV : 0 ≤ -rrDinkelbachOptimal sys V_max := by
    rw [neg_nonneg, rrDinkelbachOptimal_def, rrDinkelbachAux_def]
    exact sub_nonpos.mpr
      (rrThresholdTotalMSE_bounds sys (rrOptimalThreshold_nonneg sys V_max)).2.le
  obtain ⟨h1, h2, h3⟩ := bisectIter_bracket (fun β ↦ -rrDinkelbachOptimal sys β) N (0, V_max)
    hV_pos.le hf0 hfV
  have hw := bisectIter_width (fun β ↦ -rrDinkelbachOptimal sys β) N (0, V_max)
  rw [sub_zero] at hw
  exact ⟨h1, h2, h3, hw⟩

/-- Extension of Algorithm 1's outer bisection to Theorem 1 / MAF scheduling (`Remark 7`):
on the initial outer bracket `(0, ∑ k, ouStationaryVar (sys.θ k) (sys.σ k))`, `N` outer bisection
steps on `β ↦ -mafDinkelbachOptimal sys β` maintain a valid root-straddling bracket of width
`(∑ k, ouStationaryVar (sys.θ k) (sys.σ k)) / 2 ^ N`. As in `alg1Outer_bracket_and_width`,
negating the strictly decreasing Dinkelbach objective repairs Algorithm 1's inverted
$\mathcal{O}_\beta > 0$ branch sign (refuted in `ErrataCounterexamples.lean`). -/
theorem alg1Outer_maf_bracket_and_width {K : ℕ} (sys : MultiProcessOUSystem K) (N : ℕ) :
    let V_max := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
    let f := fun β : ℝ ↦ -mafDinkelbachOptimal sys β
    let res := bisectIter f N (0, V_max)
    res.1 ≤ res.2 ∧ f res.1 ≤ 0 ∧ 0 ≤ f res.2 ∧ res.2 - res.1 = V_max / 2 ^ N := by
  dsimp only
  set V_max := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
  have hV_pos : 0 < V_max := Finset.sum_pos
    (fun k _ ↦ ouStationaryVar_pos (sys.hθ k) (sys.hσ k)) ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  have hf0 : -mafDinkelbachOptimal sys 0 ≤ 0 := by
    rw [neg_nonpos]
    set β₀ := mafThresholdCurve sys 0
    have hβ₀_pos : 0 < β₀ := mafThresholdCurve_zero_pos sys
    have hinv₀ : thresholdInv (mafThresholdCurve sys) 0 = 0 :=
      thresholdInv_eq_zero_of_le hβ₀_pos.le
    have hinvβ₀ : thresholdInv (mafThresholdCurve sys) β₀ = 0 :=
      thresholdInv_eq_zero_of_le le_rfl
    have hτ_eq : mafOptimalThreshold sys 0 = mafOptimalThreshold sys β₀ := by
      rw [mafOptimalThreshold_def, mafOptimalThreshold_def, hinv₀, hinvβ₀]
    have hpos_β₀ : 0 < mafDinkelbachOptimal sys β₀ := mafDinkelbachOptimal_zero_curve_pos sys
    have hlen_pos : 0 < mafThresholdEpochLen sys (mafOptimalThreshold sys β₀) :=
      mafThresholdEpochLen_pos sys (mafOptimalThreshold_nonneg sys β₀)
    have hdiff : mafDinkelbachOptimal sys 0 =
        mafDinkelbachOptimal sys β₀ +
          β₀ * mafThresholdEpochLen sys (mafOptimalThreshold sys β₀) := by
      rw [mafDinkelbachOptimal_def, mafDinkelbachAux_def, hτ_eq,
        mafDinkelbachOptimal_def, mafDinkelbachAux_def]
      ring
    linarith [mul_pos hβ₀_pos hlen_pos]
  have hfV : 0 ≤ -mafDinkelbachOptimal sys V_max := by
    rw [neg_nonneg, mafDinkelbachOptimal_def, mafDinkelbachAux_def, sub_nonpos]
    set τ := mafOptimalThreshold sys V_max
    have hτ : 0 ≤ τ := mafOptimalThreshold_nonneg sys V_max
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
    rw [mafThresholdTotalMSE_def]
    dsimp only [V_max]
    rw [Finset.sum_mul]
    refine (Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_).le
    have hθ := sys.hθ k
    have hvar := ouStationaryVar_pos hθ (sys.hσ k)
    have hF_lt := mafEpochLaplace_lt_one sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ hθ hτ
    have hcorr : 0 < (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) τ) := by
      have hμ := sys.hμ; positivity
    rw [mafThresholdEpochLen_def]
    nlinarith
  obtain ⟨h1, h2, h3⟩ := bisectIter_bracket (fun β ↦ -mafDinkelbachOptimal sys β) N (0, V_max)
    hV_pos.le hf0 hfV
  have hw := bisectIter_width (fun β ↦ -mafDinkelbachOptimal sys β) N (0, V_max)
  rw [sub_zero] at hw
  exact ⟨h1, h2, h3, hw⟩

end Remark4AndAlgorithm1

end Papers.arxiv_2303_13485
