module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid, Stephen Senn,
   "Personalised Decision-Making without Counterfactuals", arXiv:2301.11976 (v1),
   https://arxiv.org/abs/2301.11976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11976.FrechetBounds

/-!
# Intention to Treat, Combination of Experimental and Observational Data, and Examples

This module formalizes Sections 5.3, 5.4, 5.5, 6, and 7.2 of A. Philip Dawid and Stephen Senn,
*Personalised Decision-Making without Counterfactuals* (`arXiv:2301.11976v1`):

- **Section 5.3 & Section 5.3.1**: The binary
  intention-to-treat (ITT) covariate $X^*$, intervention invariance
  $\Pr(X^* = x^* \mid X \leftarrow x) = \Pr(X^* = x^*)$, observational
  realization $X = X^*$, distributional consistency
  $\Pr(Y = y \mid X^* = x, X = x) = \Pr(Y = y \mid X^* = x, X \leftarrow x)$, and its extension to
  all $(x^*, x)$.
- **Section 5.4**: Failure of observational positivity `\eqref{pos}` for
  $x^* \neq x$; **Theorem 1** (`\label{thm:dawid}`, Equations `\label{eq:11}`, and
  `\label{eq:follow}`) identifying
  $\Pr(Y = y \mid X^* = x^*, X \leftarrow x)$ for arbitrary outcome types by combining experimental
  and observational distributions; **Corollary 1** identifying the joint
  interventional distribution of $(X^*, Y)$; **Remark 3** deriving the
  consistency constraint $\Pr(Y = y \mid X \leftarrow x) \ge \Pr(Y = y, X = x)$; and Section 7.2
  showing failure of identification when experimental and observational ITT marginals differ.
- **Section 5.5**: Explicit formulas for $\Pr(X^* = x^*)\tau(x^*)$,
  $\Pr(X^* = x^*)\rho(x^*)$, $K = \Pr(Y = 1, X = 1) + \Pr(Y = 0, X = 0)$, $L$, $1 - U$, resulting
  interval bounds on $\mathrm{PB}$ and $\mathrm{PH}$, and the point-identification conditions.
- **Section 6**: Complete formalization of Example 2 (Females,
  Table 2 `\label{tab:f}`, including `README.md#formalization-notes` item 2 on
  $0.3\rho(0) = 0.21 \neq 0.11$),
  Example 3 (Males, Table 3 `\label{tab:m}`, including the $\mathrm{PB} > \lambda
  \mathrm{PH}$ rule with $\lambda = 3$ yielding a $21\%$ recovery rate vs. $49\%$ under DT), and
  Example 4 (`\label{ex:x}`, Table 4 `\label{tab:x}`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2301_11976

@[expose] public section

/-! ### 1. Intention to treat and distributional consistency (Section 5.3) -/

section IntentionToTreatSetup

variable {Ω β : Type*} [MeasurableSpace Ω]

/-- Standing conditions for combining observational and experimental data via the binary
intention-to-treat (ITT) variable `X_star : Ω → Bool` (Sections 5.3–5.4,
`analysis.tex:253-298, 315-322`):
1. Observational realization (`analysis.tex:259-263`): in the observational regime, the received
   treatment `X_obs` coincides with the desired treatment `X_star` (`∀ ω, X_obs ω = X_star ω`).
2. Equation (10) (`\label{eq:xint}`, `analysis.tex:254`): $X^*$ exists prior to treatment
   application and its distribution is invariant under intervention $X \leftarrow x$ and shared with
   the observational regime (`∀ x x_star, (μ_int x) {ω | X_star ω = x_star} =
   μ_obs {ω | X_star ω = x_star}`).
3. Equation (11) (`\label{eq:distcons}`, `analysis.tex:284`): distributional consistency
   $\Pr(Y = y \mid X^* = x, X = x) = \Pr(Y = y \mid X^* = x, X \leftarrow x)$ for all
   $x \in \{0, 1\}$ and outcome values $y$. -/
structure IsITTCombinedModel (μ_obs : Measure Ω) (X_obs X_star : Ω → Bool)
    (Y : Ω → β) (μ_int : Bool → Measure Ω) : Prop where
  obs_eq_itt : ∀ ω, X_obs ω = X_star ω
  itt_intervention_invariant : ∀ x x_star : Bool,
    (μ_int x) {ω | X_star ω = x_star} = μ_obs {ω | X_star ω = x_star}
  dist_consistency : ∀ (x : Bool) (y : β),
    (μ_obs[|{ω | X_star ω = x} ∩ {ω | X_obs ω = x}]).real {ω | Y ω = y} =
      condInterventionalProb μ_int Y X_star x x y

/-- In the observational regime where $X = X^*$, the event $\{X^* = x, X = x\}$ reduces to
$\{X = x\}$ (and to $\{X^* = x\}$). -/
theorem IsITTCombinedModel.inter_obs_eq_self {μ_obs : Measure Ω} {X_obs X_star : Ω → Bool}
    {Y : Ω → β} {μ_int : Bool → Measure Ω}
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (x : Bool) :
    {ω | X_star ω = x} ∩ {ω | X_obs ω = x} = {ω | X_obs ω = x} ∧
      {ω | X_obs ω = x} = {ω | X_star ω = x} := by
  refine ⟨?_, ?_⟩
  · ext ω; simp [h.obs_eq_itt ω]
  · ext ω; simp [h.obs_eq_itt ω]

/-- Section 5.4 (`analysis.tex:286-288, 304-307`): in the observational setting where $X = X^*$,
for $x^* \neq x$ the event $(X^* = x^*, X = x)$ does not occur (has probability $0$), so the
observational positivity condition Equation (9) fails. -/
theorem IsITTCombinedModel.obs_offDiagonal_prob_eq_zero {μ_obs : Measure Ω}
    {X_obs X_star : Ω → Bool} {Y : Ω → β} {μ_int : Bool → Measure Ω}
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) {x_star x : Bool}
    (hne : x_star ≠ x) :
    μ_obs.real ({ω | X_star ω = x_star} ∩ {ω | X_obs ω = x}) = 0 := by
  have hempty : {ω | X_star ω = x_star} ∩ {ω | X_obs ω = x} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    rw [h.obs_eq_itt ω, h1] at h2
    exact hne h2
  rw [hempty, measureReal_empty]

/-- Section 5.3.1 (`\label{sec:ittsuff}`, Equations (11)–(12) `\label{eq:distcons}`,
`analysis.tex:282-298`): interpreting the unobserved off-diagonal
conditional probability $Q(y \mid x^*, x)$ for $x^* \neq x$ as
$\Pr(Y = y \mid X^* = x^*, X \leftarrow x)$ while keeping the observed diagonal $Q(y \mid x, x) =
\Pr_{\mathrm{obs}}(Y = y \mid X^* = x, X = x)$, distributional consistency `\eqref{distcons}`
implies that $Q(y \mid x^*, x) = \Pr(Y = y \mid X^* = x^*, X \leftarrow x)$ holds for all
$x, x^* \in \{0, 1\}$. -/
theorem IsITTCombinedModel.extended_dist_consistency {μ_obs : Measure Ω}
    {X_obs X_star : Ω → Bool} {Y : Ω → β} {μ_int : Bool → Measure Ω}
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (x_star x : Bool) (y : β) :
    (if x_star = x then
      (μ_obs[|{ω | X_star ω = x_star} ∩ {ω | X_obs ω = x}]).real {ω | Y ω = y}
    else
      condInterventionalProb μ_int Y X_star x_star x y) =
      condInterventionalProb μ_int Y X_star x_star x y := by
  split_ifs with heq
  · subst heq
    exact h.dist_consistency x_star y
  · rfl

end IntentionToTreatSetup

/-! ### 2. Dawid's Theorem 1, Corollary 1, and Remark 3 (Section 5.4) -/

section DawidIdentificationTheorem

variable {Ω β : Type*} [MeasurableSpace Ω]

/-- **Theorem 1, Equations (13) and (14) (`\label{thm:dawid}`,
`analysis.tex:324-327, 336`)**: under distributional consistency `\eqref{distcons}` and
observational realization $X = X^*$,
- $\Pr(Y = y \mid X^* = 1, X \leftarrow 1) = \Pr(Y = y \mid X = 1)$,
- $\Pr(Y = y \mid X^* = 0, X \leftarrow 0) = \Pr(Y = y \mid X = 0)$. -/
theorem dawid_theorem1_diagonal {μ_obs : Measure Ω} {X_obs X_star : Ω → Bool}
    {Y : Ω → β} {μ_int : Bool → Measure Ω}
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β) :
    condInterventionalProb μ_int Y X_star true true y =
      (μ_obs[|{ω | X_obs ω = true}]).real {ω | Y ω = y} ∧
    condInterventionalProb μ_int Y X_star false false y =
      (μ_obs[|{ω | X_obs ω = false}]).real {ω | Y ω = y} := by
  have h1 := (h.dist_consistency true y).symm
  have h0 := (h.dist_consistency false y).symm
  rw [(h.inter_obs_eq_self true).1] at h1
  rw [(h.inter_obs_eq_self false).1] at h0
  exact ⟨h1, h0⟩

/-- **Equation (17) (`\label{eq:follow}`, `analysis.tex:340-345`)**: in the proof of Theorem 1,
expanding $\Pr(Y = y \mid X \leftarrow 0)$ over $X^* \in \{0, 1\}$ and applying `\eqref{xint}` and
`\eqref{distcons}` gives
$$\Pr(Y = y \mid X \leftarrow 0) = \Pr(Y = y \mid X = 0)\Pr(X = 0)
  + \Pr(Y = y \mid X^* = 1, X \leftarrow 0)\Pr(X = 1).$$ -/
theorem dawid_theorem1_law_of_total_prob_zero {μ_obs : Measure Ω} {X_obs X_star : Ω → Bool}
    {Y : Ω → β} {μ_int : Bool → Measure Ω} [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : MeasurableSet {ω | Y ω = y}) :
    interventionalProb μ_int Y false y =
      (μ_obs[|{ω | X_obs ω = false}]).real {ω | Y ω = y} *
        μ_obs.real {ω | X_obs ω = false} +
      condInterventionalProb μ_int Y X_star true false y *
        μ_obs.real {ω | X_obs ω = true} := by
  have htot := sum_condInterventionalProb_mul_marginal μ_int Y X_star false y hX_star hY
  rw [Fintype.sum_bool] at htot
  have h_diag := (dawid_theorem1_diagonal h y).2
  have h_inv1 : (μ_int false).real {ω | X_star ω = true} = μ_obs.real {ω | X_obs ω = true} := by
    rw [Measure.real, Measure.real, h.itt_intervention_invariant false true,
      (h.inter_obs_eq_self true).2]
  have h_inv0 : (μ_int false).real {ω | X_star ω = false} = μ_obs.real {ω | X_obs ω = false} := by
    rw [Measure.real, Measure.real, h.itt_intervention_invariant false false,
      (h.inter_obs_eq_self false).2]
  rw [h_diag, h_inv1, h_inv0] at htot
  linarith

/-- Symmetric expansion of $\Pr(Y = y \mid X \leftarrow 1)$ over $X^* \in \{0, 1\}$ in the proof of
Theorem 1 (`analysis.tex:351`). -/
theorem dawid_theorem1_law_of_total_prob_one {μ_obs : Measure Ω} {X_obs X_star : Ω → Bool}
    {Y : Ω → β} {μ_int : Bool → Measure Ω} [IsFiniteMeasure (μ_int true)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : MeasurableSet {ω | Y ω = y}) :
    interventionalProb μ_int Y true y =
      (μ_obs[|{ω | X_obs ω = true}]).real {ω | Y ω = y} *
        μ_obs.real {ω | X_obs ω = true} +
      condInterventionalProb μ_int Y X_star false true y *
        μ_obs.real {ω | X_obs ω = false} := by
  have htot := sum_condInterventionalProb_mul_marginal μ_int Y X_star true y hX_star hY
  rw [Fintype.sum_bool] at htot
  have h_diag := (dawid_theorem1_diagonal h y).1
  have h_inv1 : (μ_int true).real {ω | X_star ω = true} = μ_obs.real {ω | X_obs ω = true} := by
    rw [Measure.real, Measure.real, h.itt_intervention_invariant true true,
      (h.inter_obs_eq_self true).2]
  have h_inv0 : (μ_int true).real {ω | X_star ω = false} = μ_obs.real {ω | X_obs ω = false} := by
    rw [Measure.real, Measure.real, h.itt_intervention_invariant true false,
      (h.inter_obs_eq_self false).2]
  rw [h_diag, h_inv1, h_inv0] at htot
  linarith

/-- **Theorem 1 (`\label{thm:dawid}`, Equations (13)–(16) `\label{eq:11}`,
`analysis.tex:315-352`)**: suppose we can identify the joint
distribution of $X$ and $Y$ in the observational context with $0 < \Pr(X = 1) < 1$ (so
$\Pr(X = 1) > 0$ and $\Pr(X = 0) > 0$), and can also identify the distribution of $Y$ under either
intervention $X \leftarrow x$ ($x \in \{0, 1\}$). Then, under conditions `\eqref{xint}` and
`\eqref{distcons}`, all four conditional probabilities $\Pr(Y = y \mid X^* = x^*, X \leftarrow x)$
are identified by:
- $\Pr(Y = y \mid X^* = 1, X \leftarrow 1) = \Pr(Y = y \mid X = 1)$ (`\eqref{11}`),
- $\Pr(Y = y \mid X^* = 0, X \leftarrow 0) = \Pr(Y = y \mid X = 0)$ (`\eqref{00}`),
- $\Pr(Y = y \mid X^* = 1, X \leftarrow 0)
    = \frac{\Pr(Y = y \mid X \leftarrow 0) - \Pr(Y = y, X = 0)}{\Pr(X = 1)}$ (`\eqref{10}`),
- $\Pr(Y = y \mid X^* = 0, X \leftarrow 1)
    = \frac{\Pr(Y = y \mid X \leftarrow 1) - \Pr(Y = y, X = 1)}{\Pr(X = 0)}$ (`\eqref{01}`). -/
theorem dawid_theorem1_identification {μ_obs : Measure Ω} [IsFiniteMeasure μ_obs]
    {X_obs X_star : Ω → Bool} {Y : Ω → β} {μ_int : Bool → Measure Ω}
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : MeasurableSet {ω | Y ω = y})
    (hX1_pos : 0 < μ_obs.real {ω | X_obs ω = true})
    (hX0_pos : 0 < μ_obs.real {ω | X_obs ω = false}) :
    condInterventionalProb μ_int Y X_star true true y =
      (μ_obs[|{ω | X_obs ω = true}]).real {ω | Y ω = y} ∧
    condInterventionalProb μ_int Y X_star false false y =
      (μ_obs[|{ω | X_obs ω = false}]).real {ω | Y ω = y} ∧
    condInterventionalProb μ_int Y X_star true false y =
      (interventionalProb μ_int Y false y -
        μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y})) /
        μ_obs.real {ω | X_obs ω = true} ∧
    condInterventionalProb μ_int Y X_star false true y =
      (interventionalProb μ_int Y true y -
        μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y})) /
        μ_obs.real {ω | X_obs ω = false} := by
  have hdiag := dawid_theorem1_diagonal h y
  have hX_obs : ∀ x, MeasurableSet {ω | X_obs ω = x} := fun x ↦ by
    rw [(h.inter_obs_eq_self x).2]; exact hX_star x
  have hmul0 : (μ_obs[|{ω | X_obs ω = false}]).real {ω | Y ω = y} *
      μ_obs.real {ω | X_obs ω = false} =
      μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y}) := by
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (hX_obs false)]
  have hmul1 : (μ_obs[|{ω | X_obs ω = true}]).real {ω | Y ω = y} *
      μ_obs.real {ω | X_obs ω = true} =
      μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y}) := by
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (hX_obs true)]
  have htot0 := dawid_theorem1_law_of_total_prob_zero h y hX_star hY
  have htot1 := dawid_theorem1_law_of_total_prob_one h y hX_star hY
  rw [hmul0] at htot0
  rw [hmul1] at htot1
  refine ⟨hdiag.1, hdiag.2, ?_, ?_⟩
  · rw [eq_div_iff (ne_of_gt hX1_pos)]
    linarith
  · rw [eq_div_iff (ne_of_gt hX0_pos)]
    linarith

/-- **Corollary 1 (`\label{cor:joint}`, `analysis.tex:357-366`)**: the joint distribution of
$(X^*, Y)$ under the intervention $X \leftarrow x$ is completely identified from the combined
experimental and observational distributions:
- $\Pr(X^* = x, Y = y \mid X \leftarrow x) = \Pr_{\mathrm{obs}}(X = x, Y = y)$,
- $\Pr(X^* = \bar{x}, Y = y \mid X \leftarrow x)
    = \Pr(Y = y \mid X \leftarrow x) - \Pr_{\mathrm{obs}}(X = x, Y = y)$. -/
theorem dawid_corollary1_joint_identification {μ_obs : Measure Ω} [IsFiniteMeasure μ_obs]
    {X_obs X_star : Ω → Bool} {Y : Ω → β} {μ_int : Bool → Measure Ω}
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : MeasurableSet {ω | Y ω = y}) :
    (μ_int true).real ({ω | X_star ω = true} ∩ {ω | Y ω = y}) =
      μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y}) ∧
    (μ_int false).real ({ω | X_star ω = false} ∩ {ω | Y ω = y}) =
      μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y}) ∧
    (μ_int false).real ({ω | X_star ω = true} ∩ {ω | Y ω = y}) =
      interventionalProb μ_int Y false y -
        μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y}) ∧
    (μ_int true).real ({ω | X_star ω = false} ∩ {ω | Y ω = y}) =
      interventionalProb μ_int Y true y -
        μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y}) := by
  have hX_obs : ∀ x, MeasurableSet {ω | X_obs ω = x} := fun x ↦ by
    rw [(h.inter_obs_eq_self x).2]; exact hX_star x
  have h_joint_int : ∀ x x_star : Bool,
      (μ_int x).real ({ω | X_star ω = x_star} ∩ {ω | Y ω = y}) =
        condInterventionalProb μ_int Y X_star x_star x y *
          μ_obs.real {ω | X_obs ω = x_star} := by
    intro x x_star
    have : IsFiniteMeasure (μ_int x) := by cases x <;> infer_instance
    rw [condInterventionalProb_def, Measure.real, Measure.real, Measure.real,
      (h.inter_obs_eq_self x_star).2, ← h.itt_intervention_invariant x x_star,
      ← ENNReal.toReal_mul, cond_mul_eq_inter (hX_star x_star)]
  have h_joint_obs : ∀ x : Bool,
      (μ_obs[|{ω | X_obs ω = x}]).real {ω | Y ω = y} * μ_obs.real {ω | X_obs ω = x} =
        μ_obs.real ({ω | X_obs ω = x} ∩ {ω | Y ω = y}) := by
    intro x
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (hX_obs x)]
  have hdiag := dawid_theorem1_diagonal h y
  have h11 : (μ_int true).real ({ω | X_star ω = true} ∩ {ω | Y ω = y}) =
      μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y}) := by
    rw [h_joint_int true true, hdiag.1, h_joint_obs true]
  have h00 : (μ_int false).real ({ω | X_star ω = false} ∩ {ω | Y ω = y}) =
      μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y}) := by
    rw [h_joint_int false false, hdiag.2, h_joint_obs false]
  have htot0 := dawid_theorem1_law_of_total_prob_zero h y hX_star hY
  have htot1 := dawid_theorem1_law_of_total_prob_one h y hX_star hY
  rw [h_joint_obs false, ← h_joint_int false true] at htot0
  rw [h_joint_obs true, ← h_joint_int true false] at htot1
  exact ⟨h11, h00, by linarith, by linarith⟩

/-- **Remark 3 (`\label{rem:constraint}`, `analysis.tex:368-377`)**: since the conditional
interventional probabilities $\Pr(Y = y \mid X^* = \bar{x}, X \leftarrow x)$ (and joint
interventional probabilities) are non-negative, Equations (15) and (16) imply the testable
consistency constraint $\Pr(Y = y \mid X \leftarrow x) \ge \Pr_{\mathrm{obs}}(Y = y, X = x)$ for all
$x, y$. -/
theorem dawid_remark3_consistency_constraint {μ_obs : Measure Ω} [IsFiniteMeasure μ_obs]
    {X_obs X_star : Ω → Bool} {Y : Ω → β} {μ_int : Bool → Measure Ω}
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int) (y : β)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : MeasurableSet {ω | Y ω = y}) (x : Bool) :
    μ_obs.real ({ω | X_obs ω = x} ∩ {ω | Y ω = y}) ≤ interventionalProb μ_int Y x y := by
  have hcor := dawid_corollary1_joint_identification h y hX_star hY
  cases x
  · have hnonneg : 0 ≤ (μ_int false).real ({ω | X_star ω = true} ∩ {ω | Y ω = y}) :=
      measureReal_nonneg
    linarith [hcor.2.2.1]
  · have hnonneg : 0 ≤ (μ_int true).real ({ω | X_star ω = false} ∩ {ω | Y ω = y}) :=
      measureReal_nonneg
    linarith [hcor.2.2.2]

/-- Section 7.2 (`\label{sec:comb}`, `prag.tex:64-76`): if the experimental population and the
observational population have different marginal distributions for the desired treatment $X^*$
($p_{\mathrm{exp}} \neq p_{\mathrm{obs}}$), then whenever
$\Pr(Y = y \mid X^* = 1, X \leftarrow 0) \neq \Pr(Y = y \mid X^* = 0, X \leftarrow 0)$, the formula
of Equation (15) using the observational marginal fails to equal the true
conditional interventional probability $\Pr(Y = y \mid X^* = 1, X \leftarrow 0)$. -/
theorem section7_2_itt_marginal_mismatch_breaks_eq10
    (p_exp p_obs q10 q00 : ℝ) (hp_obs : p_obs ≠ 0)
    (hmismatch : p_exp ≠ p_obs) (hdiff : q10 ≠ q00) :
    let pr_Y_do0 := q00 * (1 - p_exp) + q10 * p_exp
    let pr_Y_X0_obs := q00 * (1 - p_obs)
    (pr_Y_do0 - pr_Y_X0_obs) / p_obs ≠ q10 := by
  dsimp only
  intro heq
  rw [div_eq_iff hp_obs] at heq
  have hprod : (q10 - q00) * (p_exp - p_obs) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hdiff (sub_eq_zero.mp h1)
  · exact hmismatch (sub_eq_zero.mp h2)

end DawidIdentificationTheorem

/-! ### 3. Benefit and harm bounds using ITT as sufficient covariate (Section 5.5) -/

section BenefitAndHarmITT

/-- Section 5.5 (`\label{sec:app}`, `analysis.tex:383-397`): given observational joint probabilities
`P_obs : Matrix Bool Bool ℝ` (`P_obs x y = Pr_obs(X = x, Y = y)`) and interventional response
probabilities `p_int1 = Pr(Y = 1 | X ← 1)` and `p_int0 = Pr(Y = 1 | X ← 0)`, define the concordance
quantity $K := \Pr(Y = 1, X = 1) + \Pr(Y = 0, X = 0)$. -/
def ittConcordanceK (P_obs : Matrix Bool Bool ℝ) : ℝ :=
  P_obs true true + P_obs false false

@[simp]
theorem ittConcordanceK_def (P_obs : Matrix Bool Bool ℝ) :
    ittConcordanceK P_obs = P_obs true true + P_obs false false := rfl

/-- Lower bound $L = |\Pr(Y = 1) - \Pr(Y = 1 \mid X \leftarrow 0)|
  + |\Pr(Y = 1) - \Pr(Y = 1 \mid X \leftarrow 1)|$ on $\xi$ in Section 5.5 (`analysis.tex:400`). -/
noncomputable def ittLowerBoundL (pr_Y1 p_int1 p_int0 : ℝ) : ℝ :=
  |pr_Y1 - p_int0| + |pr_Y1 - p_int1|

@[simp]
theorem ittLowerBoundL_def (pr_Y1 p_int1 p_int0 : ℝ) :
    ittLowerBoundL pr_Y1 p_int1 p_int0 = |pr_Y1 - p_int0| + |pr_Y1 - p_int1| := rfl

/-- Upper bound $U = 1 - (|\Pr(Y = 0 \mid X \leftarrow 0) - K|
  + |\Pr(Y = 1 \mid X \leftarrow 1) - K|)$ on $\xi$ in Section 5.5 (`analysis.tex:401`). -/
noncomputable def ittUpperBoundU (K p_int1 q_int0 : ℝ) : ℝ :=
  1 - (|q_int0 - K| + |p_int1 - K|)

@[simp]
theorem ittUpperBoundU_def (K p_int1 q_int0 : ℝ) :
    ittUpperBoundU K p_int1 q_int0 = 1 - (|q_int0 - K| + |p_int1 - K|) := rfl

/-- **Section 5.5 weighted stratum formulas (`\label{sec:app}`, `analysis.tex:390-402`)**: taking
$X^*$ as the sufficient covariate $L$ and applying Equations (13)–(16) (`\eqref{11}`–`\eqref{01}`):
- $\Pr(X^* = 1) \times \tau(1) = \Pr(Y = 1) - \Pr(Y = 1 \mid X \leftarrow 0)$,
- $\Pr(X^* = 0) \times \tau(0) = \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 1)$,
- $\Pr(X^* = 1) \times \rho(1) = K - \Pr(Y = 0 \mid X \leftarrow 0)$,
- $\Pr(X^* = 0) \times \rho(0) = \Pr(Y = 1 \mid X \leftarrow 1) - K$,
and the covariate bounds of Equation (8) (`\eqref{impb}`) simplify to `ittLowerBoundL` and
`ittUpperBoundU`. -/
theorem section5_5_itt_stratum_tau_rho_and_bounds
    (p11 p10 p01 p00 p_int1 p_int0 : ℝ)
    (hw1 : 0 < p11 + p10) (hw0 : 0 < p01 + p00) :
    let w : Bool → ℝ | true => p11 + p10 | false => p01 + p00
    let pr_Y1 := p11 + p01
    let K := p11 + p00
    let q_int0 := 1 - p_int0
    let pr_Y1_given_Xstar1_do1 := p11 / w true
    let pr_Y1_given_Xstar1_do0 := (p_int0 - p01) / w true
    let pr_Y0_given_Xstar1_do0 := (q_int0 - p00) / w true
    let pr_Y1_given_Xstar0_do1 := (p_int1 - p11) / w false
    let pr_Y1_given_Xstar0_do0 := p01 / w false
    let pr_Y0_given_Xstar0_do0 := p00 / w false
    let τ_cov : Bool → ℝ
      | true => pr_Y1_given_Xstar1_do1 - pr_Y1_given_Xstar1_do0
      | false => pr_Y1_given_Xstar0_do1 - pr_Y1_given_Xstar0_do0
    let ρ_cov : Bool → ℝ
      | true => pr_Y1_given_Xstar1_do1 - pr_Y0_given_Xstar1_do0
      | false => pr_Y1_given_Xstar0_do1 - pr_Y0_given_Xstar0_do0
    w true * τ_cov true = pr_Y1 - p_int0 ∧
      w false * τ_cov false = p_int1 - pr_Y1 ∧
      w true * ρ_cov true = K - q_int0 ∧
      w false * ρ_cov false = p_int1 - K ∧
      covLowerBound τ_cov w = ittLowerBoundL pr_Y1 p_int1 p_int0 ∧
      1 - covUpperBound ρ_cov w = |q_int0 - K| + |p_int1 - K| ∧
      covUpperBound ρ_cov w = ittUpperBoundU K p_int1 q_int0 := by
  dsimp only
  have hw1_ne : p11 + p10 ≠ 0 := ne_of_gt hw1
  have hw0_ne : p01 + p00 ≠ 0 := ne_of_gt hw0
  have hτ1 : (p11 + p10) * (p11 / (p11 + p10) - (p_int0 - p01) / (p11 + p10)) =
      (p11 + p01) - p_int0 := by
    rw [← sub_div, mul_div_cancel₀ _ hw1_ne]; ring
  have hτ0 : (p01 + p00) * ((p_int1 - p11) / (p01 + p00) - p01 / (p01 + p00)) =
      p_int1 - (p11 + p01) := by
    rw [← sub_div, mul_div_cancel₀ _ hw0_ne]; ring
  have hρ1 : (p11 + p10) * (p11 / (p11 + p10) - (1 - p_int0 - p00) / (p11 + p10)) =
      (p11 + p00) - (1 - p_int0) := by
    rw [← sub_div, mul_div_cancel₀ _ hw1_ne]; ring
  have hρ0 : (p01 + p00) * ((p_int1 - p11) / (p01 + p00) - p00 / (p01 + p00)) =
      p_int1 - (p11 + p00) := by
    rw [← sub_div, mul_div_cancel₀ _ hw0_ne]; ring
  have habs_τ1 :
      |p11 / (p11 + p10) - (p_int0 - p01) / (p11 + p10)| * (p11 + p10) =
        |(p11 + p01) - p_int0| := by
    calc
      |p11 / (p11 + p10) - (p_int0 - p01) / (p11 + p10)| * (p11 + p10)
          = |(p11 + p10) * (p11 / (p11 + p10) - (p_int0 - p01) / (p11 + p10))| := by
            rw [abs_mul, abs_of_pos hw1, mul_comm]
      _ = |(p11 + p01) - p_int0| := by rw [hτ1]
  have habs_τ0 :
      |(p_int1 - p11) / (p01 + p00) - p01 / (p01 + p00)| * (p01 + p00) =
        |(p11 + p01) - p_int1| := by
    calc
      |(p_int1 - p11) / (p01 + p00) - p01 / (p01 + p00)| * (p01 + p00)
          = |(p01 + p00) * ((p_int1 - p11) / (p01 + p00) - p01 / (p01 + p00))| := by
            rw [abs_mul, abs_of_pos hw0, mul_comm]
      _ = |(p11 + p01) - p_int1| := by rw [hτ0, abs_sub_comm]
  have habs_ρ1 :
      |p11 / (p11 + p10) - (1 - p_int0 - p00) / (p11 + p10)| * (p11 + p10) =
        |(1 - p_int0) - (p11 + p00)| := by
    calc
      |p11 / (p11 + p10) - (1 - p_int0 - p00) / (p11 + p10)| * (p11 + p10)
          = |(p11 + p10) * (p11 / (p11 + p10) - (1 - p_int0 - p00) / (p11 + p10))| := by
            rw [abs_mul, abs_of_pos hw1, mul_comm]
      _ = |(1 - p_int0) - (p11 + p00)| := by rw [hρ1, abs_sub_comm]
  have habs_ρ0 :
      |(p_int1 - p11) / (p01 + p00) - p00 / (p01 + p00)| * (p01 + p00) =
        |p_int1 - (p11 + p00)| := by
    calc
      |(p_int1 - p11) / (p01 + p00) - p00 / (p01 + p00)| * (p01 + p00)
          = |(p01 + p00) * ((p_int1 - p11) / (p01 + p00) - p00 / (p01 + p00))| := by
            rw [abs_mul, abs_of_pos hw0, mul_comm]
      _ = |p_int1 - (p11 + p00)| := by rw [hρ0]
  refine ⟨hτ1, hτ0, hρ1, hρ0, ?_, ?_, ?_⟩
  · rw [covLowerBound_def, ittLowerBoundL_def, Fintype.sum_bool]
    dsimp only
    rw [habs_τ1, habs_τ0]
  · rw [covUpperBound_def, Fintype.sum_bool]
    dsimp only
    rw [habs_ρ1, habs_ρ0]
    ring
  · rw [covUpperBound_def, ittUpperBoundU_def, Fintype.sum_bool]
    dsimp only
    rw [habs_ρ1, habs_ρ0]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Section 5.5 point-identification characterization (`analysis.tex:408-424`, Equations (18)–(19)
`\label{eq:a10}`)**: when the observational conditional probabilities
$\Pr(Y = y \mid X = x)$ are non-zero (so $\Pr(Y = y, X = x) \neq 0$), point identification of the
ITT-adjusted bounds holds if and only if:
- $\Pr(Y = y \mid X \leftarrow 0) = \Pr(Y = y, X = 0)$ for either $y = 1$ or $y = 0$
  (`\eqref{a10}`), so that $\Pr(Y = y \mid X^* = 1, X \leftarrow 0) = 0$; and
- $\Pr(Y = y \mid X \leftarrow 1) = \Pr(Y = y, X = 1)$ for either $y = 1$ or $y = 0$
  (`\eqref{a01}`), so that $\Pr(Y = y \mid X^* = 0, X \leftarrow 1) = 0$. -/
theorem section5_5_point_identification_iff_eq18_and_eq19
    {μ_obs : Measure Ω} [IsFiniteMeasure μ_obs]
    {X_obs X_star Y : Ω → Bool} {μ_int : Bool → Measure Ω}
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : ∀ y, MeasurableSet {ω | Y ω = y})
    (hX1_pos : 0 < μ_obs.real {ω | X_obs ω = true})
    (hX0_pos : 0 < μ_obs.real {ω | X_obs ω = false})
    (h_obs_nondeg : ∀ x y : Bool,
      (μ_obs[|{ω | X_obs ω = x}]).real {ω | Y ω = y} ≠ 0) :
    (∀ x_star : Bool, ∃ x y : Bool, condInterventionalProb μ_int Y X_star x_star x y = 0) ↔
      (∃ y : Bool, interventionalProb μ_int Y false y =
        μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y})) ∧
      (∃ y : Bool, interventionalProb μ_int Y true y =
        μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y})) := by
  have hid := fun y ↦ dawid_theorem1_identification h y hX_star (hY y) hX1_pos hX0_pos
  have h1_iff : (∃ x y : Bool, condInterventionalProb μ_int Y X_star true x y = 0) ↔
      ∃ y : Bool, interventionalProb μ_int Y false y =
        μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = y}) := by
    constructor
    · rintro ⟨x, y, hzero⟩
      cases x
      · refine ⟨y, ?_⟩
        rw [(hid y).2.2.1, div_eq_zero_iff] at hzero
        rcases hzero with hsub | hbot
        · exact sub_eq_zero.mp hsub
        · exfalso; exact (ne_of_gt hX1_pos) hbot
      · exfalso
        rw [(hid y).1] at hzero
        exact h_obs_nondeg true y hzero
    · rintro ⟨y, heq⟩
      refine ⟨false, y, ?_⟩
      rw [(hid y).2.2.1, heq, sub_self, zero_div]
  have h0_iff : (∃ x y : Bool, condInterventionalProb μ_int Y X_star false x y = 0) ↔
      ∃ y : Bool, interventionalProb μ_int Y true y =
        μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = y}) := by
    constructor
    · rintro ⟨x, y, hzero⟩
      cases x
      · exfalso
        rw [(hid y).2.1] at hzero
        exact h_obs_nondeg false y hzero
      · refine ⟨y, ?_⟩
        rw [(hid y).2.2.2, div_eq_zero_iff] at hzero
        rcases hzero with hsub | hbot
        · exact sub_eq_zero.mp hsub
        · exfalso; exact (ne_of_gt hX0_pos) hbot
    · rintro ⟨y, heq⟩
      refine ⟨true, y, ?_⟩
      rw [(hid y).2.2.2, heq, sub_self, zero_div]
  rw [Bool.forall_bool, and_comm, h1_iff, h0_iff]

/-- Measure-theoretic formulation of the four Section 5.5 identities (`analysis.tex:390-396`)
directly on `(μ_obs : Measure Ω)` and `(μ_int : Bool → Measure Ω)` under `IsITTCombinedModel`. -/
theorem measure_section5_5_itt_stratum_identities
    {μ_obs : Measure Ω} [IsFiniteMeasure μ_obs]
    {X_obs X_star Y : Ω → Bool} {μ_int : Bool → Measure Ω}
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (h : IsITTCombinedModel μ_obs X_obs X_star Y μ_int)
    (hX_star : ∀ x_star, MeasurableSet {ω | X_star ω = x_star})
    (hY : ∀ y, MeasurableSet {ω | Y ω = y}) :
    let K := μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = true}) +
      μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = false})
    μ_obs.real {ω | X_obs ω = true} * cate μ_int Y X_star true =
      μ_obs.real {ω | Y ω = true} - interventionalProb μ_int Y false true ∧
    μ_obs.real {ω | X_obs ω = false} * cate μ_int Y X_star false =
      interventionalProb μ_int Y true true - μ_obs.real {ω | Y ω = true} ∧
    μ_obs.real {ω | X_obs ω = true} *
        (condInterventionalProb μ_int Y X_star true true true -
          condInterventionalProb μ_int Y X_star true false false) =
      K - interventionalProb μ_int Y false false ∧
    μ_obs.real {ω | X_obs ω = false} *
        (condInterventionalProb μ_int Y X_star false true true -
          condInterventionalProb μ_int Y X_star false false false) =
      interventionalProb μ_int Y true true - K := by
  dsimp only
  have hX_obs : ∀ x, MeasurableSet {ω | X_obs ω = x} := fun x ↦ by
    rw [(h.inter_obs_eq_self x).2]; exact hX_star x
  have h_joint_obs : ∀ x y : Bool,
      (μ_obs[|{ω | X_obs ω = x}]).real {ω | Y ω = y} * μ_obs.real {ω | X_obs ω = x} =
        μ_obs.real ({ω | X_obs ω = x} ∩ {ω | Y ω = y}) := by
    intro x y
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (hX_obs x)]
  have h_Y1_split : μ_obs.real {ω | Y ω = true} =
      μ_obs.real ({ω | X_obs ω = true} ∩ {ω | Y ω = true}) +
        μ_obs.real ({ω | X_obs ω = false} ∩ {ω | Y ω = true}) := by
    have hpart : {ω | Y ω = true} =
        ({ω | X_obs ω = true} ∩ {ω | Y ω = true}) ∪
          ({ω | X_obs ω = false} ∩ {ω | Y ω = true}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      cases X_obs ω <;> simp
    have hdisj : Disjoint ({ω | X_obs ω = true} ∩ {ω | Y ω = true})
        ({ω | X_obs ω = false} ∩ {ω | Y ω = true}) :=
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h₁ h₂
        rw [h₁.1] at h₂; exact Bool.false_ne_true h₂.1.symm
    conv_lhs => rw [hpart]
    rw [measureReal_union hdisj ((hX_obs false).inter (hY true))]
  have hdiag_t := dawid_theorem1_diagonal h true
  have hdiag_f := dawid_theorem1_diagonal h false
  have htot0_t := dawid_theorem1_law_of_total_prob_zero h true hX_star (hY true)
  have htot1_t := dawid_theorem1_law_of_total_prob_one h true hX_star (hY true)
  have htot0_f := dawid_theorem1_law_of_total_prob_zero h false hX_star (hY false)
  rw [h_joint_obs false true] at htot0_t
  rw [h_joint_obs true true] at htot1_t
  rw [h_joint_obs false false] at htot0_f
  have h11_t := h_joint_obs true true
  have h00_t := h_joint_obs false true
  have h00_f := h_joint_obs false false
  rw [← hdiag_t.1] at h11_t
  rw [← hdiag_t.2] at h00_t
  rw [← hdiag_f.2] at h00_f
  simp only [cate_def, condRecoveryProb_def, ← condInterventionalProb_def]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end BenefitAndHarmITT

/-! ### 4. Examples 2, 3, and 4 (Section 6) -/

section ExamplesSection6

/-- **Example 2 (Females, Table 2 `\label{tab:f}`, `ex.tex:7-54`)**:
With interventional recovery probabilities $\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$,
$\Pr(Y = 1 \mid X \leftarrow 0) = 0.21$ ($\tau = 0.28$, $\rho = -0.30$) and observational Table 2
($\Pr(X = 1, Y = 1) = 0.19$, $\Pr(X = 1, Y = 0) = 0.51$, $\Pr(X = 0, Y = 1) = 0.21$,
$\Pr(X = 0, Y = 0) = 0.09$), the formulas of Section 5.5 yield:
- $0.7 \times \tau(1) = 0.19$, $0.3 \times \tau(0) = 0.09$, $0.7 \times \rho(1) = -0.51$,
  $0.3 \times \rho(0) = 0.21$ (and $0.3 \times \rho(0) \neq 0.11$; see
  `README.md#formalization-notes` item 2),
- $\mathrm{PB}_-(1) = \mathrm{PB}_+(1) = 19/70$ and $\Pr(Y = 1 \mid X^* = 1, X \leftarrow 0) = 0$,
- $\mathrm{PB}_-(0) = \mathrm{PB}_+(0) = 3/10$ and $\Pr(Y = 0 \mid X^* = 0, X \leftarrow 1) = 0$,
- exact marginal identification $L = U = 0.28$, $\mathrm{PB} = 0.28$, and $\mathrm{PH} = 0$,
- both strata and the marginal DT rule recommend treating ($\tau(1) > 0$, $\tau(0) > 0$,
  $\mathrm{ATE} = 0.28 > 0$). -/
theorem example2_females_complete_analysis :
    let (p11, p10, p01, p00) : ℝ × ℝ × ℝ × ℝ := (19 / 100, 51 / 100, 21 / 100, 9 / 100)
    let (p_int1, p_int0) : ℝ × ℝ := (49 / 100, 21 / 100)
    let τ1 : ℝ := ((p11 + p01) - p_int0) / (p11 + p10)
    let τ0 : ℝ := (p_int1 - (p11 + p01)) / (p01 + p00)
    let ρ1 : ℝ := ((p11 + p00) - (1 - p_int0)) / (p11 + p10)
    let ρ0 : ℝ := (p_int1 - (p11 + p00)) / (p01 + p00)
    let L := ittLowerBoundL (p11 + p01) p_int1 p_int0
    let U := ittUpperBoundU (p11 + p00) p_int1 (1 - p_int0)
    p11 + p10 = 70 / 100 ∧ p01 + p00 = 30 / 100 ∧
      p11 + p01 = 40 / 100 ∧ p11 + p00 = 28 / 100 ∧
      (p11 + p10) * τ1 = 19 / 100 ∧
      (p01 + p00) * τ0 = 9 / 100 ∧
      (p11 + p10) * ρ1 = -51 / 100 ∧
      (p01 + p00) * ρ0 = 21 / 100 ∧
      (p01 + p00) * ρ0 ≠ 11 / 100 ∧
      pbLower τ1 = 19 / 70 ∧ pbUpper τ1 ρ1 = 19 / 70 ∧
      (p_int0 - p01) / (p11 + p10) = 0 ∧
      pbLower τ0 = 3 / 10 ∧ pbUpper τ0 ρ0 = 3 / 10 ∧
      ((1 - p_int1) - p10) / (p01 + p00) = 0 ∧
      L = 28 / 100 ∧ U = 28 / 100 ∧
      (L + (p_int1 - p_int0)) / 2 = 28 / 100 ∧ (U + (p_int1 - p_int0)) / 2 = 28 / 100 ∧
      (L - (p_int1 - p_int0)) / 2 = 0 ∧ (U - (p_int1 - p_int0)) / 2 = 0 ∧
      τ1 > 0 ∧ τ0 > 0 ∧ p_int1 - p_int0 > 0 := by
  dsimp only
  simp only [pbLower_def, pbUpper_def, ittLowerBoundL_def, ittUpperBoundU_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Example 3 (Males, Table 3 `\label{tab:m}`, `ex.tex:56-99`)**:
With the same interventional probabilities ($\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$,
$\Pr(Y = 1 \mid X \leftarrow 0) = 0.21$, $\tau = 0.28$) and observational Table 3
($\Pr(X = 1, Y = 1) = 0.49$, $\Pr(X = 1, Y = 0) = 0.21$, $\Pr(X = 0, Y = 1) = 0.21$,
$\Pr(X = 0, Y = 0) = 0.09$):
- $0.7 \times \tau(1) = 0.49$ ($\tau(1) = 0.7$), $0.3 \times \tau(0) = -0.21$ ($\tau(0) = -0.7$),
  $0.7 \times \rho(1) = -0.21$, $0.3 \times \rho(0) = -0.09$,
- $\Pr(Y = 1 \mid X^* = 0, X \leftarrow 1) = 0$ (a male who does not desire treatment never recovers
  if treated) and $\Pr(Y = 1 \mid X^* = 1, X \leftarrow 0) = 0$ (a male who desires treatment never
  recovers if untreated),
- exact marginal identification $L = U = 0.70$, $\mathrm{PB} = 0.49$, and $\mathrm{PH} = 0.21$,
- when $X^*$ is unobserved for the target male, the rule "treat when $\mathrm{PB} > \lambda
  \mathrm{PH}$" with $\lambda = 3$ evaluates to $0.49 > 3 \times 0.21 = 0.63$ (false), deciding not
  to treat and yielding only a $21\%$ recovery rate, whereas the DT rule ($\mathrm{ATE} = 0.28 > 0$)
  decides to treat and achieves the maximum possible $49\%$ recovery rate. -/
theorem example3_males_complete_analysis :
    let (m11, m10, m01, m00) : ℝ × ℝ × ℝ × ℝ := (49 / 100, 21 / 100, 21 / 100, 9 / 100)
    let (m_int1, m_int0) : ℝ × ℝ := (49 / 100, 21 / 100)
    let τ1_m : ℝ := ((m11 + m01) - m_int0) / (m11 + m10)
    let τ0_m : ℝ := (m_int1 - (m11 + m01)) / (m01 + m00)
    let ρ1_m : ℝ := ((m11 + m00) - (1 - m_int0)) / (m11 + m10)
    let ρ0_m : ℝ := (m_int1 - (m11 + m00)) / (m01 + m00)
    let L_m := ittLowerBoundL (m11 + m01) m_int1 m_int0
    let U_m := ittUpperBoundU (m11 + m00) m_int1 (1 - m_int0)
    let pb_m := (L_m + (m_int1 - m_int0)) / 2
    let ph_m := (L_m - (m_int1 - m_int0)) / 2
    m11 + m10 = 70 / 100 ∧ m01 + m00 = 30 / 100 ∧
      m11 + m01 = 70 / 100 ∧ m11 + m00 = 58 / 100 ∧
      (m11 + m10) * τ1_m = 49 / 100 ∧ τ1_m = 7 / 10 ∧
      (m01 + m00) * τ0_m = -21 / 100 ∧ τ0_m = -7 / 10 ∧
      (m11 + m10) * ρ1_m = -21 / 100 ∧ (m01 + m00) * ρ0_m = -9 / 100 ∧
      (m_int1 - m11) / (m01 + m00) = 0 ∧ (m_int0 - m01) / (m11 + m10) = 0 ∧
      L_m = 70 / 100 ∧ U_m = 70 / 100 ∧
      pb_m = 49 / 100 ∧ ph_m = 21 / 100 ∧
      ¬(pb_m > (3 : ℝ) * ph_m) ∧
      m_int1 - m_int0 > 0 ∧ m_int0 < m_int1 := by
  dsimp only
  simp only [ittLowerBoundL_def, ittUpperBoundU_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- **Example 4 (`\label{ex:x}`, Table 4 `\label{tab:x}`, `ex.tex:101-136`)**:
With interventional probabilities $\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$,
$\Pr(Y = 1 \mid X \leftarrow 0) = 0.21$ ($\tau = 0.28$) and observational Table 4
($\Pr(X = 1, Y = 1) = 0.2$, $\Pr(X = 1, Y = 0) = 0.5$, $\Pr(X = 0, Y = 1) = 0.1$,
$\Pr(X = 0, Y = 0) = 0.2$):
- $0.7 \times \tau(1) = 0.09$, $0.3 \times \tau(0) = 0.19$, $0.7 \times \rho(1) = -0.39$,
  $0.3 \times \rho(0) = 0.09$,
- $L = 0.28$ and $U = 0.52$, so $0.28 \le \xi \le 0.52$,
- $\mathrm{PB}$ is bounded between $0.28$ and $0.40$, and $\mathrm{PH} = \mathrm{PB} - \tau$ is
  bounded between $0$ and $0.12$ (not point-identified: $0.28 < 0.40$ and $0 < 0.12$). -/
theorem example4_non_point_identified_analysis :
    let (x11, x10, x01, x00) : ℝ × ℝ × ℝ × ℝ := (2 / 10, 5 / 10, 1 / 10, 2 / 10)
    let (x_int1, x_int0) : ℝ × ℝ := (49 / 100, 21 / 100)
    let L_x := ittLowerBoundL (x11 + x01) x_int1 x_int0
    let U_x := ittUpperBoundU (x11 + x00) x_int1 (1 - x_int0)
    let pb_min_x := (L_x + (x_int1 - x_int0)) / 2
    let pb_max_x := (U_x + (x_int1 - x_int0)) / 2
    let ph_min_x := (L_x - (x_int1 - x_int0)) / 2
    let ph_max_x := (U_x - (x_int1 - x_int0)) / 2
    x11 + x10 = 7 / 10 ∧ x01 + x00 = 3 / 10 ∧
      x11 + x01 = 3 / 10 ∧ x11 + x00 = 4 / 10 ∧
      (x11 + x10) * (((x11 + x01) - x_int0) / (x11 + x10)) = 9 / 100 ∧
      (x01 + x00) * ((x_int1 - (x11 + x01)) / (x01 + x00)) = 19 / 100 ∧
      (x11 + x10) * (((x11 + x00) - (1 - x_int0)) / (x11 + x10)) = -39 / 100 ∧
      (x01 + x00) * ((x_int1 - (x11 + x00)) / (x01 + x00)) = 9 / 100 ∧
      L_x = 28 / 100 ∧ U_x = 52 / 100 ∧
      pb_min_x = 28 / 100 ∧ pb_max_x = 40 / 100 ∧
      ph_min_x = 0 ∧ ph_max_x = 12 / 100 ∧
      pb_min_x < pb_max_x ∧ ph_min_x < ph_max_x := by
  dsimp only
  simp only [ittLowerBoundL_def, ittUpperBoundU_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Joint intended-domain non-vacuity witness for `IsITTCombinedModel` and Theorem 1 on the
concrete measurable space `Bool × Bool` (where the first coordinate is
$X^* = X_{\mathrm{obs}}$ and the second coordinate is $Y$), realizing Example 2's observational and
interventional distributions with $0 < \Pr_{\mathrm{obs}}(X = 1) < 1$. -/
theorem exists_isITTCombinedModel_example2_witness :
    ∃ (μ_obs : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ_obs)
      (μ_int : Bool → Measure (Bool × Bool))
      (_ : IsProbabilityMeasure (μ_int true)) (_ : IsProbabilityMeasure (μ_int false)),
      let X_obs : Bool × Bool → Bool := Prod.fst
      let X_star : Bool × Bool → Bool := Prod.fst
      let Y : Bool × Bool → Bool := Prod.snd
      IsITTCombinedModel μ_obs X_obs X_star Y μ_int ∧
        μ_obs.real {ω | X_obs ω = true} = 70 / 100 ∧
        μ_obs.real {ω | X_obs ω = false} = 30 / 100 ∧
        interventionalProb μ_int Y true true = 49 / 100 ∧
        interventionalProb μ_int Y false true = 21 / 100 := by
  let μ_obs : Measure (Bool × Bool) :=
    (19 / 100 : ℝ≥0∞) • Measure.dirac (true, true) +
    (51 / 100 : ℝ≥0∞) • Measure.dirac (true, false) +
    (21 / 100 : ℝ≥0∞) • Measure.dirac (false, true) +
    (9 / 100 : ℝ≥0∞) • Measure.dirac (false, false)
  let μ_int1 : Measure (Bool × Bool) :=
    (19 / 100 : ℝ≥0∞) • Measure.dirac (true, true) +
    (51 / 100 : ℝ≥0∞) • Measure.dirac (true, false) +
    (30 / 100 : ℝ≥0∞) • Measure.dirac (false, true)
  let μ_int0 : Measure (Bool × Bool) :=
    (70 / 100 : ℝ≥0∞) • Measure.dirac (true, false) +
    (21 / 100 : ℝ≥0∞) • Measure.dirac (false, true) +
    (9 / 100 : ℝ≥0∞) • Measure.dirac (false, false)
  let μ_int : Bool → Measure (Bool × Bool) | true => μ_int1 | false => μ_int0
  have h100_div : (100 : ℝ≥0∞) / 100 = 1 :=
    ENNReal.div_self (by norm_num) (by norm_num)
  have hprob_obs : IsProbabilityMeasure μ_obs := by
    constructor
    simp only [μ_obs, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h100_div]
  have hprob_int1 : IsProbabilityMeasure (μ_int true) := by
    constructor
    simp only [μ_int, μ_int1, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h100_div]
  have hprob_int0 : IsProbabilityMeasure (μ_int false) := by
    constructor
    simp only [μ_int, μ_int0, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h100_div]
  have hmeas_fst : ∀ x : Bool, MeasurableSet {ω : Bool × Bool | ω.1 = x} :=
    fun x ↦ measurable_fst (measurableSet_singleton x)
  refine ⟨μ_obs, hprob_obs, μ_int, hprob_int1, hprob_int0, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ rfl, ?_, ?_⟩
    · intro x x_star
      cases x <;> cases x_star <;>
        simp only [μ_int, μ_int1, μ_int0, μ_obs, add_apply, smul_apply,
          Measure.dirac_apply, Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem,
          Pi.one_apply, not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true, smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_add, ← ENNReal.add_div] <;> norm_num
    · intro x y
      rw [Set.inter_self, condInterventionalProb_def, Measure.real, Measure.real,
        cond_apply (hmeas_fst x), cond_apply (hmeas_fst x)]
      cases x <;> cases y <;>
        simp only [μ_int, μ_int1, μ_int0, μ_obs, add_apply, smul_apply,
          Measure.dirac_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_of_mem,
          Set.indicator_of_notMem, Pi.one_apply, not_false_eq_true, and_self, and_false,
          false_and, Bool.true_eq_false, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero,
          add_zero, zero_add]
  · simp only [Measure.real, μ_obs, add_apply, smul_apply, Measure.dirac_apply,
      Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
      not_false_eq_true, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero,
      ← ENNReal.add_div, ENNReal.toReal_div]
    norm_num
  · simp only [Measure.real, μ_obs, add_apply, smul_apply, Measure.dirac_apply,
      Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
      not_false_eq_true, Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← ENNReal.add_div, ENNReal.toReal_div]
    norm_num
  · simp only [interventionalProb_def, Measure.real, μ_int, μ_int1, add_apply,
      smul_apply, Measure.dirac_apply, Set.mem_ofPred_eq, Set.indicator_of_mem,
      Set.indicator_of_notMem, Pi.one_apply, not_false_eq_true, Bool.false_eq_true,
      smul_eq_mul, mul_one, mul_zero, add_zero, ← ENNReal.add_div, ENNReal.toReal_div]
    norm_num
  · simp only [interventionalProb_def, Measure.real, μ_int, μ_int0, add_apply,
      smul_apply, Measure.dirac_apply, Set.mem_ofPred_eq, Set.indicator_of_mem,
      Set.indicator_of_notMem, Pi.one_apply, not_false_eq_true, Bool.false_eq_true,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_div]
    norm_num

end ExamplesSection6

end
end Papers.arxiv_2301_11976
