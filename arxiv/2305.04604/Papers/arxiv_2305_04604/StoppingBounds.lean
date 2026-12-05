module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.Defs
public import Papers.arxiv_2305_04604.FDivergenceAndRDPF
public import Papers.arxiv_2305_04604.Minimization

/-!
# Algorithm 1 Stopping Criterion and Dual Lower Bounds for `arXiv:2305.04604v1`

This module formalizes Section IV (Algorithm 1, Lemma 3, and Theorem 4) of Giuseppe Serra,
Photios A. Stavrou, and Marios Kountouris, *Computation of Rate-Distortion-Perception Function
under $f$-Divergence Perception Constraints* (`arXiv:2305.04604v1`), on canonical `PMF X` and
discrete transition kernels `X → PMF X` under standard Lean axioms.

## Main declarations

- **Section 1 (Algorithm 1, `man_v7_ISIT.tex:341-371`)**: `algOneStepQ`, `maxScalingFactor`,
  `stoppingOmega`, `sum_scalingFactor_log_eq_discreteKLDiv`, `stoppingOmega_nonneg`,
  `stoppingOmega_eq_zero_iff`.
- **Section 2 (Lemma 3, `man_v7_ISIT.tex:374-386`)**: `dualMultiplierSet`, `dualLowerBoundVal`,
  `dualLowerBoundVal_le_mutualInfo`, `dualLowerBoundVal_le_fRdpf_of_achieves`,
  `dualLowerBound_universal_add_fBregmanDiv_le_mutualInfo`,
  `dualLowerBound_universal_le_mutualInfo`, `dualLowerBound_universal_le_fRdpf`, `bernoulli015`,
  and `lemma3_counterexample_suboptimal_Q`.
- **Section 3 (Theorem 4, `man_v7_ISIT.tex:390-410`)**: `wTildeLiteral`, `wTilde`,
  `wTildeLiteral_sub_wTilde`, `wTilde_eq_sub_sum_perceptionGradTerm`,
  `wTilde_eq_dualReducedObj_add_fBregmanDiv`, `wTilde_eq_dualReducedObj_of_v_eq_algOneStepQ`,
  `mutualInfo_tiltedChannel_eq_wTilde`, `fRdpf_le_wTilde_upperBound`, `canonicalDualLambda`,
  `canonicalDualLambda_mem_dualMultiplierSet`, `wTilde_lowerBound_le_mutualInfo`,
  `dualReducedObj_lowerBound_le_fRdpf`, `wTilde_lowerBound_le_fRdpf_of_v_eq_algOneStepQ`,
  `wTilde_upperBound_sub_lowerBound_eq_stoppingOmega`,
  `wTilde_upperBound_sub_dualReducedObj_lowerBound`, `thm4_counterexample_wTildeLiteral`, and
  `thm4_counterexample_wTilde_general_v`.

## Formalization notes

- Section IV, Lemma 3 (`arXiv:2305.04604v1`, `man_v7_ISIT.tex:374-386`): the printed inequality
  places $R(D, P)$ on the left-hand side for an arbitrary feasible channel
  $Q_{\hat{x}|x} \in \mathcal{L}_{(D, P)}$ appearing on the right-hand side. The inequality holds
  with $I(p_x, Q_{\hat{x}|x})$ on the left-hand side (`dualLowerBoundVal_le_mutualInfo`), holds
  for $R(D, P)$ at an optimal channel $Q^*$ (`dualLowerBoundVal_le_fRdpf_of_achieves`), and yields
  a universal $Q$-independent lower bound on $R(D, P)$ via the $f$-divergence Bregman inequality
  (`dualLowerBound_universal_le_fRdpf`), whereas evaluating `dualLowerBoundVal` at a suboptimal
  feasible channel can exceed $R(D, P)$ (`lemma3_counterexample_suboptimal_Q`).
- Section IV, Theorem 4 (`arXiv:2305.04604v1`, `man_v7_ISIT.tex:390-410`): two discrepancies occur
  in equations (12)–(14):
  1. Equation (14) (`man_v7_ISIT.tex:404`) prints the second sum of $\tilde{W}[\tilde{q}^{(n)}]$
     with outer weight $p_x(\hat{x})$ (`wTildeLiteral`) rather than $\tilde{q}^{(n+1)}(\hat{x})$
     (`wTilde`). With outer weight $p_x(\hat{x})$ the lower bound can exceed $R(D, P)$
     (`thm4_counterexample_wTildeLiteral`), while outer weight $\tilde{q}^{(n+1)}(\hat{x})$ restores
     the exact mutual information identity (`mutualInfo_tiltedChannel_eq_wTilde`) and upper bound
     (`fRdpf_le_wTilde_upperBound`).
  2. Even with the repaired `wTilde`, the lower bound of equation (12)
     (`-s₁ * D - s₂ * P + wTilde - Real.log c_max ≤ R(D, P)`) can strictly fail for a general
     auxiliary distribution $v \ne \tilde{q}^{(n+1)}$ (`thm4_counterexample_wTilde_general_v`),
     because `wTilde = dualReducedObj + s₂ * fBregmanDiv` exceeds the universal dual lower bound by
     the Bregman residual $s_2 B_f(p_x; \tilde{q}^{(n+1)}, v) \ge 0$. For general $v$, the universal
     lower bound holds with `dualReducedObj` (`dualReducedObj_lowerBound_le_fRdpf`) and sandwich gap
     $\omega + s_2 B_f(p_x; \tilde{q}^{(n+1)}, v)$
     (`wTilde_upperBound_sub_dualReducedObj_lowerBound`); under exact alternating minimization
     $v = \tilde{q}^{(n+1)}$, the Bregman residual vanishes and the `wTilde` lower bound holds with
     gap $\omega$ (`wTilde_lowerBound_le_fRdpf_of_v_eq_algOneStepQ`,
     `wTilde_upperBound_sub_lowerBound_eq_stoppingOmega`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory
open scoped BigOperators ENNReal NNReal Topology

variable {X : Type*} [Fintype X]

/-! ### Private Helpers -/

private lemma toReal_inducedMarginal_pos_of_joint_pos {Y : Type*} [Finite Y] {p : PMF Y}
    {Q : Y → PMF Y} {x xh : Y} (h : 0 < (p x).toReal * (Q x xh).toReal) :
    0 < (inducedMarginal p Q xh).toReal := by
  have : Fintype Y := Fintype.ofFinite Y
  rw [toReal_inducedMarginal_apply]
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (Q x' xh).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private lemma exp_neg_le_inv_add_one {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 / (1 + u) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])

private lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) :
    Real.exp u ≤ 1 / (1 - u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 := inv_anti₀ (by linarith) h1
  rwa [Real.exp_neg, inv_inv, ← one_div] at h2

private lemma tendsto_chiSq_zero :
    Tendsto (fun t : ℝ ↦ (t - 1) ^ 2) (𝓝[>] 0) (𝓝 (((0 : ℝ) - 1) ^ 2)) :=
  ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Section 1: Algorithm 1 One-Step Update, Maximum Scaling Factor, and Stopping Quantity -/

section AlgorithmOne

/-- One-step probability distribution update $q^{(n+1)}(\hat{x}) = q^{(n)}(\hat{x})
c^{(n)}(\hat{x})$ of Algorithm 1, defined as the output marginal induced by the tilted channel
`tiltedChannel f df p q v d s₁ s₂`. -/
def algOneStepQ (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) : PMF X :=
  inducedMarginal p (tiltedChannel f df p q v d s₁ s₂)

theorem algOneStepQ_def (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    algOneStepQ f df p q v d s₁ s₂ =
      inducedMarginal p (tiltedChannel f df p q v d s₁ s₂) := by rfl

@[simp, grind =]
theorem toReal_algOneStepQ_apply (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (xh : X) :
    (algOneStepQ f df p q v d s₁ s₂ xh).toReal =
      (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh :=
  toReal_inducedMarginal_tiltedChannel f df p q v d s₁ s₂ xh

/-- If `q` is strictly positive, then the one-step update `algOneStepQ f df p q v d s₁ s₂` is
strictly positive. -/
theorem algOneStepQ_isStrictlyPositive (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    IsStrictlyPositive (algOneStepQ f df p q v d s₁ s₂) :=
  inducedMarginal_tiltedChannel_isStrictlyPositive f df p q v hq d s₁ s₂

/-- Maximum scaling factor $c_{\max} = \max_{\hat{x} \in \mathcal{X}} c(\hat{x})$ across the
reconstruction alphabet. -/
def maxScalingFactor [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (scalingFactor f df p q v d s₁ s₂)

theorem maxScalingFactor_def [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) :
    maxScalingFactor f df p q v d s₁ s₂ =
      Finset.univ.sup' Finset.univ_nonempty (scalingFactor f df p q v d s₁ s₂) := by rfl

/-- Every coordinate scaling factor $c(\hat{x})$ is bounded above by $c_{\max}$. -/
theorem scalingFactor_le_maxScalingFactor [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (xh : X) :
    scalingFactor f df p q v d s₁ s₂ xh ≤ maxScalingFactor f df p q v d s₁ s₂ :=
  Finset.le_sup' (scalingFactor f df p q v d s₁ s₂) (Finset.mem_univ xh)

@[simp]
theorem maxScalingFactor_le_iff [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ B : ℝ) :
    maxScalingFactor f df p q v d s₁ s₂ ≤ B ↔
      ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ B := by
  rw [maxScalingFactor_def, Finset.sup'_le_iff]
  exact ⟨fun h xh ↦ h xh (Finset.mem_univ xh), fun h xh _ ↦ h xh⟩

/-- The maximum scaling factor $c_{\max}$ is always at least $1$, since
$\sum_{\hat{x}} q(\hat{x}) c(\hat{x}) = 1$. -/
theorem one_le_maxScalingFactor [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    1 ≤ maxScalingFactor f df p q v d s₁ s₂ := by
  calc (1 : ℝ) = ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh :=
        (sum_mul_scalingFactor f df p q v d s₁ s₂).symm
    _ ≤ ∑ xh : X, (q xh).toReal * maxScalingFactor f df p q v d s₁ s₂ :=
        Finset.sum_le_sum fun xh _ ↦ mul_le_mul_of_nonneg_left
          (scalingFactor_le_maxScalingFactor f df p q v d s₁ s₂ xh) ENNReal.toReal_nonneg
    _ = (∑ xh : X, (q xh).toReal) * maxScalingFactor f df p q v d s₁ s₂ :=
        (Finset.sum_mul _ _ _).symm
    _ = maxScalingFactor f df p q v d s₁ s₂ := by rw [PMF.sum_toReal_eq_one q, one_mul]

/-- The maximum scaling factor $c_{\max}$ is strictly positive. -/
theorem maxScalingFactor_pos [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    0 < maxScalingFactor f df p q v d s₁ s₂ :=
  lt_of_lt_of_le zero_lt_one (one_le_maxScalingFactor f df p q v d s₁ s₂)

/-- Non-negativity of $\log c_{\max}$. -/
theorem log_maxScalingFactor_nonneg [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    0 ≤ Real.log (maxScalingFactor f df p q v d s₁ s₂) :=
  Real.log_nonneg (one_le_maxScalingFactor f df p q v d s₁ s₂)

/-- The maximum scaling factor $c_{\max}$ equals $1$ if and only if $c(\hat{x}) \le 1$ for every
$\hat{x} \in \mathcal{X}$. -/
theorem maxScalingFactor_eq_one_iff [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    maxScalingFactor f df p q v d s₁ s₂ = 1 ↔
      ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1 := by
  rw [← maxScalingFactor_le_iff]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (one_le_maxScalingFactor f df p q v d s₁ s₂)⟩

/-- Stopping criterion quantity
$\omega = \log c_{\max} - \sum_{\hat{x} \in \mathcal{X}} q(\hat{x}) c(\hat{x}) \log c(\hat{x})$. -/
def stoppingOmega [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) : ℝ :=
  Real.log (maxScalingFactor f df p q v d s₁ s₂) -
    ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
      Real.log (scalingFactor f df p q v d s₁ s₂ xh)

theorem stoppingOmega_def [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) :
    stoppingOmega f df p q v d s₁ s₂ =
      Real.log (maxScalingFactor f df p q v d s₁ s₂) -
        ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
          Real.log (scalingFactor f df p q v d s₁ s₂ xh) := by rfl

/-- The second term $\sum_{\hat{x}} q(\hat{x}) c(\hat{x}) \log c(\hat{x})$ in $\omega$ equals the
discrete Kullback–Leibler divergence $D_{\mathrm{KL}}(q^{(n+1)} \Vert q^{(n)})$. -/
theorem sum_scalingFactor_log_eq_discreteKLDiv (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    (∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
        Real.log (scalingFactor f df p q v d s₁ s₂ xh)) =
      discreteKLDiv (fun xh ↦ (algOneStepQ f df p q v d s₁ s₂ xh).toReal)
        (fun xh ↦ (q xh).toReal) := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun xh _ ↦ ?_
  rw [toReal_algOneStepQ_apply]
  by_cases hqx : (q xh).toReal = 0
  · simp [hqx]
  · rw [mul_div_cancel_left₀ _ hqx]

/-- Non-negativity of $\sum_{\hat{x}} q(\hat{x}) c(\hat{x}) \log c(\hat{x})$. -/
theorem sum_scalingFactor_log_nonneg (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    0 ≤ ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
      Real.log (scalingFactor f df p q v d s₁ s₂ xh) := by
  rw [sum_scalingFactor_log_eq_discreteKLDiv]
  exact discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one _) (PMF.sum_toReal_eq_one _) fun xh hqx ↦ by
      rw [toReal_algOneStepQ_apply, hqx, zero_mul]

/-- Exact sum representation of $\omega$:
$\omega = \sum_{\hat{x} \in \mathcal{X}} q(\hat{x}) c(\hat{x})
(\log c_{\max} - \log c(\hat{x}))$. -/
theorem stoppingOmega_eq_sum [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    stoppingOmega f df p q v d s₁ s₂ =
      ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
        (Real.log (maxScalingFactor f df p q v d s₁ s₂) -
          Real.log (scalingFactor f df p q v d s₁ s₂ xh)) := by
  rw [stoppingOmega_def]
  have h1 : Real.log (maxScalingFactor f df p q v d s₁ s₂) =
      ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
        Real.log (maxScalingFactor f df p q v d s₁ s₂) := by
    rw [← Finset.sum_mul, sum_mul_scalingFactor, one_mul]
  nth_rw 1 [h1]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Non-negativity of the stopping criterion quantity $\omega \ge 0$. -/
theorem stoppingOmega_nonneg [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    0 ≤ stoppingOmega f df p q v d s₁ s₂ := by
  rw [stoppingOmega_eq_sum]
  refine Finset.sum_nonneg fun xh _ ↦ ?_
  have hc_pos := scalingFactor_pos f df p q v d s₁ s₂ xh
  have hlog : Real.log (scalingFactor f df p q v d s₁ s₂ xh) ≤
      Real.log (maxScalingFactor f df p q v d s₁ s₂) :=
    Real.log_le_log hc_pos (scalingFactor_le_maxScalingFactor f df p q v d s₁ s₂ xh)
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hc_pos.le) (sub_nonneg.mpr hlog)

/-- If $c(\hat{x}) \le 1$ for all $\hat{x} \in \mathcal{X}$, then $\omega = 0$. -/
theorem stoppingOmega_eq_zero_of_scalingFactor_le_one [Nonempty X] {f df : ℝ → ℝ}
    {p q v : PMF X} {d : X → X → ℝ} {s₁ s₂ : ℝ}
    (hc : ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1) :
    stoppingOmega f df p q v d s₁ s₂ = 0 := by
  rw [stoppingOmega_def, (maxScalingFactor_eq_one_iff f df p q v d s₁ s₂).mpr hc,
    Real.log_one, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun xh _ ↦ ?_
  by_cases hqx : q xh = 0
  · simp [hqx]
  · rw [scalingFactor_eq_one_of_le_one hc hqx, Real.log_one, mul_zero]

/-- For a strictly positive distribution $q$, the stopping quantity $\omega$ vanishes if and only
if the Karush–Kuhn–Tucker condition $c(\hat{x}) \le 1$ holds for every $\hat{x} \in \mathcal{X}$. -/
theorem stoppingOmega_eq_zero_iff [Nonempty X] (f df : ℝ → ℝ) (p q v : PMF X)
    (hq : IsStrictlyPositive q) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    stoppingOmega f df p q v d s₁ s₂ = 0 ↔
      ∀ xh : X, scalingFactor f df p q v d s₁ s₂ xh ≤ 1 := by
  constructor
  · intro h0
    rw [stoppingOmega_eq_sum] at h0
    have hnonneg : ∀ xh ∈ (Finset.univ : Finset X),
        0 ≤ (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh *
          (Real.log (maxScalingFactor f df p q v d s₁ s₂) -
            Real.log (scalingFactor f df p q v d s₁ s₂ xh)) := fun xh _ ↦ by
      have hc_pos := scalingFactor_pos f df p q v d s₁ s₂ xh
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hc_pos.le)
        (sub_nonneg.mpr (Real.log_le_log hc_pos
          (scalingFactor_le_maxScalingFactor f df p q v d s₁ s₂ xh)))
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0
    have hc_eq_max : ∀ xh : X,
        scalingFactor f df p q v d s₁ s₂ xh = maxScalingFactor f df p q v d s₁ s₂ := by
      intro xh
      have hterm := hpt xh (Finset.mem_univ xh)
      have hc_pos := scalingFactor_pos f df p q v d s₁ s₂ xh
      have hqc_ne : (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh ≠ 0 :=
        mul_ne_zero (hq.toReal_ne_zero xh) hc_pos.ne'
      have hlog_eq : Real.log (scalingFactor f df p q v d s₁ s₂ xh) =
          Real.log (maxScalingFactor f df p q v d s₁ s₂) := by
        linarith [(mul_eq_zero.mp hterm).resolve_left hqc_ne]
      have hexp := congrArg Real.exp hlog_eq
      rwa [Real.exp_log hc_pos,
        Real.exp_log (maxScalingFactor_pos f df p q v d s₁ s₂)] at hexp
    have hmax_eq_one : maxScalingFactor f df p q v d s₁ s₂ = 1 := by
      calc maxScalingFactor f df p q v d s₁ s₂
          = (∑ xh : X, (q xh).toReal) * maxScalingFactor f df p q v d s₁ s₂ := by
            rw [PMF.sum_toReal_eq_one q, one_mul]
        _ = ∑ xh : X, (q xh).toReal * scalingFactor f df p q v d s₁ s₂ xh := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun xh _ ↦ by rw [hc_eq_max xh]
        _ = 1 := sum_mul_scalingFactor f df p q v d s₁ s₂
    exact (maxScalingFactor_eq_one_iff f df p q v d s₁ s₂).mp hmax_eq_one
  · exact stoppingOmega_eq_zero_of_scalingFactor_le_one

end AlgorithmOne

/-! ### Section 2: Dual Lower Bounds on $R(D, P)$ (Lemma 3) and Suboptimal-$Q$ Counterexample -/

section LemmaThree

/-- Dual multiplier constraint set
$\Lambda_{s, v} = \{\lambda : \mathcal{X} \to \mathbb{R} \mid (\forall x, \lambda(x) \ge 0) \land
\forall \hat{x}, \sum_x p_x(x) \lambda(x) A(x, \hat{x}, s) \le 1\}$. -/
def dualMultiplierSet (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    Set (X → ℝ) :=
  {lam | (∀ x, 0 ≤ lam x) ∧
    ∀ xh : X, ∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh ≤ 1}

theorem dualMultiplierSet_def (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    dualMultiplierSet f df p v d s₁ s₂ =
      {lam | (∀ x, 0 ≤ lam x) ∧
        ∀ xh : X, ∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_dualMultiplierSet_iff (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (lam : X → ℝ) :
    lam ∈ dualMultiplierSet f df p v d s₁ s₂ ↔
      (∀ x, 0 ≤ lam x) ∧
        ∀ xh : X, ∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh ≤ 1 := by
  rfl

/-- Dual lower-bound functional
$-\sum_x p_x(x) \log(1 / \lambda(x)) - s_1 D - s_2 \sum_{x, \hat{x}} p_x(x) Q(\hat{x}|x)
g(p_x, v, \hat{x})$. -/
def dualLowerBoundVal (f df : ℝ → ℝ) (p v : PMF X) (s₁ s₂ D : ℝ)
    (Q : X → PMF X) (lam : X → ℝ) : ℝ :=
  - (∑ x : X, (p x).toReal * Real.log (1 / lam x)) - s₁ * D -
    s₂ * ∑ x : X, ∑ xh : X, (p x).toReal * (Q x xh).toReal * perceptionGradTerm f df p v xh

theorem dualLowerBoundVal_def (f df : ℝ → ℝ) (p v : PMF X) (s₁ s₂ D : ℝ)
    (Q : X → PMF X) (lam : X → ℝ) :
    dualLowerBoundVal f df p v s₁ s₂ D Q lam =
      - (∑ x : X, (p x).toReal * Real.log (1 / lam x)) - s₁ * D -
        s₂ * ∑ x : X, ∑ xh : X,
          (p x).toReal * (Q x xh).toReal * perceptionGradTerm f df p v xh := by rfl

/-- Rewrite of the double sum $\sum_{x, \hat{x}} p_x(x) Q(\hat{x}|x) g(p_x, v, \hat{x})$ in terms
of the induced marginal $Q_{\hat{x}}$. -/
theorem sum_joint_perceptionGradTerm_eq_inducedMarginal (f df : ℝ → ℝ) (p v : PMF X)
    (Q : X → PMF X) :
    (∑ x : X, ∑ xh : X, (p x).toReal * (Q x xh).toReal * perceptionGradTerm f df p v xh) =
      ∑ xh : X, (inducedMarginal p Q xh).toReal * perceptionGradTerm f df p v xh := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun xh _ ↦ by rw [toReal_inducedMarginal_apply, Finset.sum_mul]

/-- Channel-level dual lower bound (Lemma 3): for any feasible channel
$Q \in \mathcal{L}_{(D, P)}$ and any strictly positive dual multiplier vector
$\lambda \in \Lambda_{s, v}$ with $s_1 \ge 0$,
$\mathrm{dualLowerBoundVal}(Q, \lambda) \le I(p_x, Q)$. -/
theorem dualLowerBoundVal_le_mutualInfo {f df : ℝ → ℝ} {p v : PMF X} {d : X → X → ℝ}
    {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) {Q : X → PMF X}
    (hQ : Q ∈ fFeasibleSet p d f D P) {lam : X → ℝ}
    (hlam : lam ∈ dualMultiplierSet f df p v d s₁ s₂) (hlamPos : ∀ x, 0 < lam x) :
    dualLowerBoundVal f df p v s₁ s₂ D Q lam ≤ mutualInfo p Q := by
  rw [mem_fFeasibleSet_iff] at hQ
  rw [mem_dualMultiplierSet_iff] at hlam
  have hpt : ∀ x xh : X,
      (p x).toReal * (Q x xh).toReal -
          (p x).toReal * (inducedMarginal p Q xh).toReal * lam x *
            boltzmannKernel f df p v d s₁ s₂ x xh ≤
        (p x).toReal * (Q x xh).toReal *
            Real.log ((Q x xh).toReal / (inducedMarginal p Q xh).toReal) +
          (p x).toReal * (Q x xh).toReal * Real.log (1 / lam x) +
          (p x).toReal * (Q x xh).toReal * (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh) := by
    intro x xh
    by_cases hj : (p x).toReal * (Q x xh).toReal = 0
    · have hnonneg : 0 ≤ (p x).toReal * (inducedMarginal p Q xh).toReal * lam x *
          boltzmannKernel f df p v d s₁ s₂ x xh :=
        mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (hlam.1 x)) (boltzmannKernel_pos f df p v d s₁ s₂ x xh).le
      rw [hj]; linarith
    · have hjpos : 0 < (p x).toReal * (Q x xh).toReal :=
        lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hj)
      have hQpos : 0 < (Q x xh).toReal := by
        by_contra h0
        exact hj (by simp [le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg])
      have hindPos : 0 < (inducedMarginal p Q xh).toReal :=
        toReal_inducedMarginal_pos_of_joint_pos hjpos
      have hApos := boltzmannKernel_pos f df p v d s₁ s₂ x xh
      have hlpos := hlamPos x
      set r := ((inducedMarginal p Q xh).toReal * lam x *
        boltzmannKernel f df p v d s₁ s₂ x xh) / (Q x xh).toReal
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos (mul_pos hindPos hlpos) hApos) hQpos)
      have hlog_eq : Real.log r =
          -Real.log ((Q x xh).toReal / (inducedMarginal p Q xh).toReal) - Real.log (1 / lam x) -
            (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh) := by
        dsimp [r]
        have hrew : ((inducedMarginal p Q xh).toReal * lam x *
              boltzmannKernel f df p v d s₁ s₂ x xh) / (Q x xh).toReal =
            (lam x * boltzmannKernel f df p v d s₁ s₂ x xh) /
              ((Q x xh).toReal / (inducedMarginal p Q xh).toReal) := by
          field_simp [hindPos.ne', hQpos.ne']
        rw [hrew, Real.log_div (mul_ne_zero hlpos.ne' hApos.ne')
            (div_ne_zero hQpos.ne' hindPos.ne'),
          Real.log_mul hlpos.ne' hApos.ne', one_div, Real.log_inv, log_boltzmannKernel]
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hjpos.le
      have hrhs : (p x).toReal * (Q x xh).toReal * (r - 1) =
          (p x).toReal * (inducedMarginal p Q xh).toReal * lam x *
            boltzmannKernel f df p v d s₁ s₂ x xh - (p x).toReal * (Q x xh).toReal := by
        dsimp [r]; field_simp [hQpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun xh (_ : xh ∈ Finset.univ) ↦ hpt x xh
  have hlhs_ge : 0 ≤ ∑ x : X, ∑ xh : X,
      ((p x).toReal * (Q x xh).toReal -
        (p x).toReal * (inducedMarginal p Q xh).toReal * lam x *
          boltzmannKernel f df p v d s₁ s₂ x xh) := by
    simp only [Finset.sum_sub_distrib]
    have h1 : (∑ x : X, ∑ xh : X, (p x).toReal * (Q x xh).toReal) = 1 := by
      simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
    have h2 : (∑ x : X, ∑ xh : X, (p x).toReal * (inducedMarginal p Q xh).toReal * lam x *
        boltzmannKernel f df p v d s₁ s₂ x xh) =
        ∑ xh : X, (inducedMarginal p Q xh).toReal *
          (∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xh _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ xh : X, (inducedMarginal p Q xh).toReal *
        (∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh)) ≤ 1 := by
      calc ∑ xh : X, (inducedMarginal p Q xh).toReal *
            (∑ x : X, (p x).toReal * lam x * boltzmannKernel f df p v d s₁ s₂ x xh)
          ≤ ∑ xh : X, (inducedMarginal p Q xh).toReal * 1 :=
            Finset.sum_le_sum fun xh _ ↦
              mul_le_mul_of_nonneg_left (hlam.2 xh) ENNReal.toReal_nonneg
        _ = 1 := by simp only [mul_one]; exact PMF.sum_toReal_eq_one (inducedMarginal p Q)
    linarith
  have hrhs_eq : (∑ x : X, ∑ xh : X,
      ((p x).toReal * (Q x xh).toReal *
          Real.log ((Q x xh).toReal / (inducedMarginal p Q xh).toReal) +
        (p x).toReal * (Q x xh).toReal * Real.log (1 / lam x) +
        (p x).toReal * (Q x xh).toReal * (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh))) =
      mutualInfo p Q + (∑ x : X, (p x).toReal * Real.log (1 / lam x)) +
        s₁ * expectedDistortion p Q d +
        s₂ * (∑ x : X, ∑ xh : X,
          (p x).toReal * (Q x xh).toReal * perceptionGradTerm f df p v xh) := by
    simp only [Finset.sum_add_distrib, ← mutualInfo_def]
    have hlam_sum : (∑ x : X, ∑ xh : X, (p x).toReal * (Q x xh).toReal * Real.log (1 / lam x)) =
        ∑ x : X, (p x).toReal * Real.log (1 / lam x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrew : ∀ xh : X, (p x).toReal * (Q x xh).toReal * Real.log (1 / lam x) =
          (Q x xh).toReal * ((p x).toReal * Real.log (1 / lam x)) := fun _ ↦ by ring
      simp_rw [hrew, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hdg_sum : (∑ x : X, ∑ xh : X,
        (p x).toReal * (Q x xh).toReal * (s₁ * d x xh + s₂ * perceptionGradTerm f df p v xh)) =
        s₁ * expectedDistortion p Q d +
          s₂ * (∑ x : X, ∑ xh : X,
            (p x).toReal * (Q x xh).toReal * perceptionGradTerm f df p v xh) := by
      rw [expectedDistortion_def, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlam_sum, hdg_sum]; ring
  have hD_le : s₁ * expectedDistortion p Q d ≤ s₁ * D :=
    mul_le_mul_of_nonneg_left hQ.1 hs₁
  rw [dualLowerBoundVal_def]; linarith

/-- Optimal-channel dual lower bound: if $Q^* \in \mathcal{L}_{(D, P)}$ achieves
$R(D, P) = I(p_x, Q^*)$, then for every strictly positive $\lambda \in \Lambda_{s, v}$ with
$s_1 \ge 0$, $\mathrm{dualLowerBoundVal}(Q^*, \lambda) \le R(D, P)$. -/
theorem dualLowerBoundVal_le_fRdpf_of_achieves {f df : ℝ → ℝ} {p v : PMF X}
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) {QStar : X → PMF X}
    (hQStar : QStar ∈ fFeasibleSet p d f D P) (hAch : fRdpf p d f D P = mutualInfo p QStar)
    {lam : X → ℝ} (hlam : lam ∈ dualMultiplierSet f df p v d s₁ s₂)
    (hlamPos : ∀ x, 0 < lam x) :
    dualLowerBoundVal f df p v s₁ s₂ D QStar lam ≤ fRdpf p d f D P := by
  rw [hAch]; exact dualLowerBoundVal_le_mutualInfo hs₁ hQStar hlam hlamPos

/-- Exact universal dual lower bound on $I(p_x, Q)$ isolating the Bregman residual:
for any $s_1 \ge 0$, $s_2 \ge 0$, $P \ge 0$, strictly positive $v$, and strictly positive
$\lambda \in \Lambda_{s, v}$, every $Q \in \mathcal{L}_{(D, P)}$ satisfies
$-\sum_x p_x(x) \log(1 / \lambda(x)) - s_1 D - s_2 P + s_2 \sum_{\hat{x}} p_x(\hat{x})
f'(p_x(\hat{x}) / v(\hat{x})) + s_2 \cdot \mathrm{fBregmanDiv}(p_x, Q_{\hat{x}}, v) \le I(p_x, Q)$.
-/
theorem dualLowerBound_universal_add_fBregmanDiv_le_mutualInfo {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p v : PMF X} (hv : IsStrictlyPositive v)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    {lam : X → ℝ} (hlam : lam ∈ dualMultiplierSet f df p v d s₁ s₂)
    (hlamPos : ∀ x, 0 < lam x) {Q : X → PMF X}
    (hQ : Q ∈ fFeasibleSet p d f D P) :
    - (∑ x : X, (p x).toReal * Real.log (1 / lam x)) - s₁ * D - s₂ * P +
        s₂ * (∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal)) +
        s₂ * fBregmanDiv f df p (inducedMarginal p Q) v ≤
      mutualInfo p Q := by
  have h1 := dualLowerBoundVal_le_mutualInfo hs₁ hQ hlam hlamPos
  rw [dualLowerBoundVal_def, sum_joint_perceptionGradTerm_eq_inducedMarginal] at h1
  have hbreg := fBregmanDiv_eq_fDivergence_sub (df := df) hf hf1 hcont0 p (inducedMarginal p Q) v hv
  have hdiv : (pmfCsiszarFDiv f p (inducedMarginal p Q)).toReal ≤ P := by
    simpa only [ENNReal.toReal_ofReal hP] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ).2
  have hmulP := mul_le_mul_of_nonneg_left hdiv hs₂
  have hmulBreg := congrArg (fun t ↦ s₂ * t) hbreg
  linarith

/-- Universal lower bound on $I(p_x, Q)$ independent of $Q \in \mathcal{L}_{(D, P)}$, requiring no
positivity assumption on the induced marginal $Q_{\hat{x}}$. -/
theorem dualLowerBound_universal_le_mutualInfo {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p v : PMF X} (hp : IsStrictlyPositive p) (hv : IsStrictlyPositive v)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    {lam : X → ℝ} (hlam : lam ∈ dualMultiplierSet f df p v d s₁ s₂)
    (hlamPos : ∀ x, 0 < lam x) {Q : X → PMF X}
    (hQ : Q ∈ fFeasibleSet p d f D P) :
    - (∑ x : X, (p x).toReal * Real.log (1 / lam x)) - s₁ * D - s₂ * P +
        s₂ * (∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal)) ≤
      mutualInfo p Q := by
  have hf := convexOn_Ioi_of_isGeneratorSubgrad hsub
  have h1 := dualLowerBound_universal_add_fBregmanDiv_le_mutualInfo hf hf1 hcont0 hv hs₁ hs₂ hP
    hlam hlamPos hQ
  have hfin : pmfCsiszarFDiv f p (inducedMarginal p Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((mem_fFeasibleSet_iff ..).mp hQ).2
  have hbreg := mul_nonneg hs₂ (fBregmanDiv_nonneg hsub hf1 hcont0 p (inducedMarginal p Q) v hp hv
    hfin)
  linarith

/-- Universal lower bound on $R(D, P)$ over any nonempty feasible set $\mathcal{L}_{(D, P)}$,
requiring neither attainment of the infimum nor strict positivity of any feasible marginal. -/
theorem dualLowerBound_universal_le_fRdpf {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p v : PMF X} (hp : IsStrictlyPositive p) (hv : IsStrictlyPositive v)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    {lam : X → ℝ} (hlam : lam ∈ dualMultiplierSet f df p v d s₁ s₂)
    (hlamPos : ∀ x, 0 < lam x) (hne : (fFeasibleSet p d f D P).Nonempty) :
    - (∑ x : X, (p x).toReal * Real.log (1 / lam x)) - s₁ * D - s₂ * P +
        s₂ * (∑ xh : X, (p xh).toReal * df ((p xh).toReal / (v xh).toReal)) ≤
      fRdpf p d f D P := by
  rw [fRdpf_def, rdpf_def, ← fFeasibleSet_def]
  refine le_csInf (hne.image (mutualInfo p)) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact dualLowerBound_universal_le_mutualInfo hsub hf1 hcont0 hp hv hs₁ hs₂ hP hlam hlamPos hQ

/-- Benchmark Bernoulli($0.15$) source distribution $p_x \sim \mathrm{Ber}(0.15)$ on `Bool` from
Section V (`(bernoulli015 true).toReal = 3 / 20`, `(bernoulli015 false).toReal = 17 / 20`). -/
def bernoulli015 : PMF Bool :=
  bernoulliPMF (3 / 20) (by norm_num) (by norm_num)

theorem bernoulli015_def :
    bernoulli015 = bernoulliPMF (3 / 20) (by norm_num) (by norm_num) := by rfl

@[simp, grind =]
theorem toReal_bernoulli015_true : (bernoulli015 true).toReal = 3 / 20 := by
  rw [bernoulli015_def, toReal_bernoulliPMF_true]

@[simp, grind =]
theorem toReal_bernoulli015_false : (bernoulli015 false).toReal = 17 / 20 := by
  rw [bernoulli015_def, toReal_bernoulliPMF_false]; norm_num

theorem bernoulli015_isStrictlyPositive : IsStrictlyPositive bernoulli015 :=
  bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)

/-- Suboptimal feasible channel on `Bool` for `bernoulli015` at $D = 1 / 4, P = 1$, mapping `true`
deterministically to `true` and `false` to `true` with probability $5 / 17$. -/
private def lemma3CounterexampleQ : Bool → PMF Bool
  | true => PMF.pure true
  | false => bernoulliPMF (5 / 17) (by norm_num) (by norm_num)

/-- Counterexample showing that if $Q \in \mathcal{L}_{(D, P)}$ is an arbitrary feasible channel
rather than an optimal channel achieving $R(D, P)$, then `dualLowerBoundVal` evaluated at $Q$
can strictly exceed $R(D, P)$. -/
theorem lemma3_counterexample_suboptimal_Q :
    let p : PMF Bool := bernoulli015
    let v : PMF Bool := bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let d := @hammingDistortion Bool _
    ∃ Q ∈ fFeasibleSet p d f (1 / 4) 1,
      ∃ lam ∈ dualMultiplierSet f df p v d 2 1,
        (∀ x, 0 < lam x) ∧ fRdpf p d f (1 / 4) 1 = 0 ∧
          fRdpf p d f (1 / 4) 1 < dualLowerBoundVal f df p v 2 1 (1 / 4) Q lam := by
  intro p v f df d
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    convexOn_Ioi_of_isGeneratorSubgrad isGeneratorSubgrad_chiSq
  have hf1 : f 1 = 0 := by norm_num [f]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := tendsto_chiSq_zero
  have hvPos : IsStrictlyPositive v := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hrdpf0 : fRdpf p d f (1 / 4) 1 = 0 := by
    refine le_antisymm ?_ (by rw [fRdpf_def]; exact rdpf_nonneg _ _ _ _ _)
    have hmem : (fun _ : Bool ↦ v) ∈ feasibleSet p d (pmfCsiszarFDiv f) (1 / 4) 1 := by
      rw [mem_feasibleSet_iff, inducedMarginal_constChannel]
      refine ⟨?_, ?_⟩
      · simp [expectedDistortion_def, p, v, d, hammingDistortion_apply]; norm_num
      · rw [pmfCsiszarFDiv_eq_ofReal_sum_of_support hf_cvx hf1 hcont0
          (fun b _ ↦ (v.mem_support_iff b).2 (hvPos.ne_zero b))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Fintype.sum_bool]
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (hvPos.ne_zero true)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hvPos.ne_zero false)),
          p, v, f, toReal_bernoulli015_true, toReal_bernoulli015_false,
          toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]
        norm_num
    simpa [fRdpf_def, mutualInfo_constChannel] using rdpf_le_of_mem_feasibleSet hmem
  let lam : Bool → ℝ := fun x ↦
    if x then Real.exp (4 / 5 - 5 / 4) else Real.exp (3 / 40 + 35 / 324)
  have hlamPos : ∀ x : Bool, 0 < lam x := fun x ↦ by dsimp [lam]; split_ifs <;> exact Real.exp_pos _
  have hg_true : perceptionGradTerm f df p v true = -5 / 4 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  have hg_false : perceptionGradTerm f df p v false = 35 / 324 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  have hQ_toReal_tt : (lemma3CounterexampleQ true true).toReal = 1 := by
    simp [lemma3CounterexampleQ]
  have hQ_toReal_tf : (lemma3CounterexampleQ true false).toReal = 0 := by
    simp [lemma3CounterexampleQ]
  have hQ_toReal_ft : (lemma3CounterexampleQ false true).toReal = 5 / 17 := by
    simp [lemma3CounterexampleQ]
  have hQ_toReal_ff : (lemma3CounterexampleQ false false).toReal = 12 / 17 := by
    simp [lemma3CounterexampleQ]; norm_num
  have hmarg_t : (inducedMarginal p lemma3CounterexampleQ true).toReal = 2 / 5 := by
    rw [toReal_inducedMarginal_apply, Fintype.sum_bool, hQ_toReal_tt, hQ_toReal_ft]
    simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false]; norm_num
  have hmarg_f : (inducedMarginal p lemma3CounterexampleQ false).toReal = 3 / 5 := by
    rw [toReal_inducedMarginal_apply, Fintype.sum_bool, hQ_toReal_tf, hQ_toReal_ff]
    simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false]; norm_num
  have hmargPos : IsStrictlyPositive (inducedMarginal p lemma3CounterexampleQ) :=
    (isStrictlyPositive_iff _).mpr fun b ↦ by
      cases b
      · exact (ENNReal.toReal_pos_iff.mp (by rw [hmarg_f]; norm_num)).1
      · exact (ENNReal.toReal_pos_iff.mp (by rw [hmarg_t]; norm_num)).1
  have hQ_mem : lemma3CounterexampleQ ∈ fFeasibleSet p d f (1 / 4) 1 := by
    rw [mem_fFeasibleSet_iff]
    refine ⟨?_, ?_⟩
    · rw [expectedDistortion_def, Fintype.sum_bool]
      simp only [Fintype.sum_bool, p, d, hammingDistortion_apply, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true, toReal_bernoulli015_true, toReal_bernoulli015_false,
        hQ_toReal_tt, hQ_toReal_tf, hQ_toReal_ft, hQ_toReal_ff]
      norm_num
    · rw [pmfCsiszarFDiv_eq_ofReal_sum_of_support hf_cvx hf1 hcont0
        (fun b _ ↦ ((inducedMarginal p lemma3CounterexampleQ).mem_support_iff b).2
          (hmargPos.ne_zero b))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Fintype.sum_bool]
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (hmargPos.ne_zero true)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hmargPos.ne_zero false)),
        hmarg_t, hmarg_f, p, f, toReal_bernoulli015_true, toReal_bernoulli015_false]
      norm_num
  have hlam_mem : lam ∈ dualMultiplierSet f df p v d 2 1 := by
    rw [mem_dualMultiplierSet_iff]
    refine ⟨fun x ↦ (hlamPos x).le, fun xh ↦ ?_⟩
    cases xh
    · simp only [Fintype.sum_bool, p, toReal_bernoulli015_true, toReal_bernoulli015_false, lam,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, boltzmannKernel_def, d,
        hammingDistortion_apply, hg_false]
      have h1 : Real.exp (4 / 5 - 5 / 4) * Real.exp (-2 * 1 - 1 * (35 / 324)) =
          Real.exp (-1036 / 405) := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (3 / 40 + 35 / 324) * Real.exp (-2 * 0 - 1 * (35 / 324)) =
          Real.exp (3 / 40) := by rw [← Real.exp_add]; ring_nf
      rw [mul_assoc (3 / 20 : ℝ), h1, mul_assoc (17 / 20 : ℝ), h2]
      have hb1 : Real.exp (-1036 / 405) ≤ 1 / 3 :=
        le_trans (Real.exp_le_exp.mpr (by norm_num : (-1036 / 405 : ℝ) ≤ -2))
          (le_trans (exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num))
      have hb2 : Real.exp (3 / 40) ≤ 40 / 37 :=
        le_trans (exp_le_inv_one_sub (by norm_num : (3 / 40 : ℝ) < 1)) (by norm_num)
      linarith
    · simp only [Fintype.sum_bool, p, toReal_bernoulli015_true, toReal_bernoulli015_false, lam,
        ↓reduceIte, Bool.false_eq_true, boltzmannKernel_def, d, hammingDistortion_apply, hg_true]
      have h1 : Real.exp (4 / 5 - 5 / 4) * Real.exp (-2 * 0 - 1 * (-5 / 4)) =
          Real.exp (4 / 5) := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (3 / 40 + 35 / 324) * Real.exp (-2 * 1 - 1 * (-5 / 4)) =
          Real.exp (-1837 / 3240) := by rw [← Real.exp_add]; ring_nf
      rw [mul_assoc (3 / 20 : ℝ), h1, mul_assoc (17 / 20 : ℝ), h2]
      have hb1 : Real.exp (4 / 5) ≤ 625 / 256 := by
        have hstep : Real.exp (1 / 5) ≤ 5 / 4 :=
          le_trans (exp_le_inv_one_sub (by norm_num : (1 / 5 : ℝ) < 1)) (by norm_num)
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
        have hexp4 : (Real.exp (1 / 5)) ^ 4 = Real.exp (4 / 5) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hexp4] at hpow; exact le_trans hpow (by norm_num)
      have hb2 : Real.exp (-1837 / 3240) ≤ 2 / 3 :=
        le_trans (Real.exp_le_exp.mpr (by norm_num : (-1837 / 3240 : ℝ) ≤ -(1 / 2)))
          (le_trans (exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by norm_num))
      linarith
  have hval : dualLowerBoundVal f df p v 2 1 (1 / 4) lemma3CounterexampleQ lam =
      1507 / 64800 := by
    rw [dualLowerBoundVal_def]
    simp only [Fintype.sum_bool, p, toReal_bernoulli015_true, toReal_bernoulli015_false, lam,
      ↓reduceIte, Bool.false_eq_true, one_div, Real.log_inv, Real.log_exp, hg_true, hg_false,
      hQ_toReal_tt, hQ_toReal_tf, hQ_toReal_ft, hQ_toReal_ff]
    norm_num
  refine ⟨lemma3CounterexampleQ, hQ_mem, lam, hlam_mem, hlamPos, hrdpf0, ?_⟩
  rw [hrdpf0, hval]; norm_num

end LemmaThree

/-! ### Section 3: Stopping Sandwich Bounds (Theorem 4) and Literal-$\tilde{W}$ Counterexample -/

section TheoremFour

/-- Literal stopping functional $\tilde{W}_{\mathrm{lit}}[\tilde{q}^{(n)}]$ from the paper's
printed equation (with outer weight $p_x(\hat{x})$ in the second sum):
$-\sum_x p_x(x) \log Z(x) + s_2 \sum_{\hat{x}} p_x(\hat{x}) \frac{p_x(\hat{x})}{v(\hat{x})}
f'(\frac{p_x(\hat{x})}{v(\hat{x})}) + s_2 \sum_{\hat{x}} \tilde{q}^{(n+1)}(\hat{x})
(f(\frac{p_x(\hat{x})}{\tilde{q}^{(n+1)}(\hat{x})}) - f(\frac{p_x(\hat{x})}{v(\hat{x})}))$. -/
def wTildeLiteral (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) +
    s₂ * (∑ xh : X, (p xh).toReal * ((p xh).toReal / (v xh).toReal) *
      df ((p xh).toReal / (v xh).toReal)) +
    s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
      (f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) -
        f ((p xh).toReal / (v xh).toReal)))

theorem wTildeLiteral_def (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    wTildeLiteral f df p tq v d s₁ s₂ =
      - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) +
        s₂ * (∑ xh : X, (p xh).toReal * ((p xh).toReal / (v xh).toReal) *
          df ((p xh).toReal / (v xh).toReal)) +
        s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
          (f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) -
            f ((p xh).toReal / (v xh).toReal))) := by rfl

/-- Repaired stopping functional $\tilde{W}[\tilde{q}^{(n)}]$ (with outer weight
$\tilde{q}^{(n+1)}(\hat{x}) = \mathrm{algOneStepQ}(\hat{x})$ in the second sum):
$-\sum_x p_x(x) \log Z(x) + s_2 \sum_{\hat{x}} \tilde{q}^{(n+1)}(\hat{x})
\frac{p_x(\hat{x})}{v(\hat{x})} f'(\frac{p_x(\hat{x})}{v(\hat{x})}) +
s_2 \sum_{\hat{x}} \tilde{q}^{(n+1)}(\hat{x})
(f(\frac{p_x(\hat{x})}{\tilde{q}^{(n+1)}(\hat{x})}) - f(\frac{p_x(\hat{x})}{v(\hat{x})}))$. -/
def wTilde (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) +
    s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
      ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal)) +
    s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
      (f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) -
        f ((p xh).toReal / (v xh).toReal)))

theorem wTilde_def (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    wTilde f df p tq v d s₁ s₂ =
      - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) +
        s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
          ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal)) +
        s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
          (f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) -
            f ((p xh).toReal / (v xh).toReal))) := by rfl

/-- Exact discrepancy between `wTildeLiteral` and `wTilde`:
$\tilde{W}_{\mathrm{lit}}[\tilde{q}] - \tilde{W}[\tilde{q}] = s_2 \sum_{\hat{x}}
(p_x(\hat{x}) - \tilde{q}^{(n+1)}(\hat{x})) \frac{p_x(\hat{x})}{v(\hat{x})}
f'(\frac{p_x(\hat{x})}{v(\hat{x})})$. -/
theorem wTildeLiteral_sub_wTilde (f df : ℝ → ℝ) (p tq v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    wTildeLiteral f df p tq v d s₁ s₂ - wTilde f df p tq v d s₁ s₂ =
      s₂ * ∑ xh : X, ((p xh).toReal - (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) *
        ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal) := by
  rw [wTildeLiteral_def, wTilde_def]
  have h : (∑ xh : X, (p xh).toReal * ((p xh).toReal / (v xh).toReal) *
        df ((p xh).toReal / (v xh).toReal)) -
      (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal)) =
      ∑ xh : X, ((p xh).toReal - (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) *
        ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [congrArg (fun t ↦ s₂ * t) h]

/-- Exact algebraic decomposition of `wTilde` in terms of $P = D_f(p_x \Vert \tilde{q}^{(n+1)})$
and `perceptionGradTerm`:
$\tilde{W}[\tilde{q}] = -\sum_x p_x(x) \log Z(x) + s_2 P - s_2 \sum_{\hat{x}}
\tilde{q}^{(n+1)}(\hat{x}) g(p_x, v, \hat{x})$. -/
theorem wTilde_eq_sub_sum_perceptionGradTerm {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    wTilde f df p tq v d s₁ s₂ =
      - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) +
        s₂ * (pmfCsiszarFDiv f p (algOneStepQ f df p tq v d s₁ s₂)).toReal -
        s₂ * ∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
          perceptionGradTerm f df p v xh := by
  have hnextPos : IsStrictlyPositive (algOneStepQ f df p tq v d s₁ s₂) :=
    algOneStepQ_isStrictlyPositive f df p tq v hq d s₁ s₂
  rw [wTilde_def, toReal_pmfCsiszarFDiv_of_pos hf hf1 hcont0 hnextPos]
  have hsum : (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        ((p xh).toReal / (v xh).toReal) * df ((p xh).toReal / (v xh).toReal)) +
      (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        (f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal) -
          f ((p xh).toReal / (v xh).toReal))) =
      (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        f ((p xh).toReal / (algOneStepQ f df p tq v d s₁ s₂ xh).toReal)) -
      (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        perceptionGradTerm f df p v xh) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xh _ ↦ ?_
    rw [perceptionGradTerm_def]; ring
  linarith [congrArg (fun t ↦ s₂ * t) hsum]

/-- Relation between `wTilde` and `dualReducedObj`: for strictly positive $\tilde{q}$ and $v$,
$\tilde{W}[\tilde{q}] = \mathrm{dualReducedObj}(\tilde{q}, v) + s_2 \cdot
\mathrm{fBregmanDiv}(p_x, \tilde{q}^{(n+1)}, v)$. -/
theorem wTilde_eq_dualReducedObj_add_fBregmanDiv {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (hv : IsStrictlyPositive v)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    wTilde f df p tq v d s₁ s₂ =
      dualReducedObj f df p tq v d s₁ s₂ +
        s₂ * fBregmanDiv f df p (algOneStepQ f df p tq v d s₁ s₂) v := by
  rw [wTilde_eq_sub_sum_perceptionGradTerm df hf hf1 hcont0 p tq v hq d s₁ s₂,
    dualReducedObj_def,
    fBregmanDiv_eq_fDivergence_sub hf hf1 hcont0 p (algOneStepQ f df p tq v d s₁ s₂) v hv]
  ring

/-- When $v = \tilde{q}^{(n+1)}$ (exact alternating minimization), `wTilde` coincides with
`dualReducedObj`. -/
theorem wTilde_eq_dualReducedObj_of_v_eq_algOneStepQ {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (hveq : v = algOneStepQ f df p tq v d s₁ s₂) :
    wTilde f df p tq v d s₁ s₂ = dualReducedObj f df p tq v d s₁ s₂ := by
  have hv : IsStrictlyPositive v :=
    hveq ▸ algOneStepQ_isStrictlyPositive f df p tq v hq d s₁ s₂
  rw [wTilde_eq_dualReducedObj_add_fBregmanDiv df hf hf1 hcont0 p tq v hq hv d s₁ s₂, ← hveq,
    fBregmanDiv_self, mul_zero, add_zero]

/-- Exact mutual information identity for the tilted channel
$\tilde{Q} = \mathrm{tiltedChannel}(\tilde{q}, v)$ at $D = \mathbb{E}_{\tilde{Q}}[d]$ and
$P = D_f(p_x \Vert \tilde{q}^{(n+1)})$:
$I(p_x, \tilde{Q}) = -s_1 D - s_2 P + \tilde{W}[\tilde{q}] - \sum_{\hat{x}} \tilde{q}(\hat{x})
c(\hat{x}) \log c(\hat{x})$. -/
theorem mutualInfo_tiltedChannel_eq_wTilde {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    let tQ := tiltedChannel f df p tq v d s₁ s₂
    let D := expectedDistortion p tQ d
    let P := (pmfCsiszarFDiv f p (algOneStepQ f df p tq v d s₁ s₂)).toReal
    mutualInfo p tQ =
      -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        ∑ xh : X, (tq xh).toReal * scalingFactor f df p tq v d s₁ s₂ xh *
          Real.log (scalingFactor f df p tq v d s₁ s₂ xh) := by
  intro tQ D P
  have hkg := jointKLDivergence_eq_mutualInfo_add_discreteKLDiv_of_pos p tQ tq hq
  have hkl := sum_scalingFactor_log_eq_discreteKLDiv f df p tq v d s₁ s₂
  rw [← algOneStepQ_def, ← hkl] at hkg
  have hjkl : jointKLDivergence p tQ tq =
      -s₁ * D - s₂ * (∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        perceptionGradTerm f df p v xh) -
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x) := by
    rw [jointKLDivergence_def]
    have hlog : ∀ x xh : X,
        Real.log ((tQ x xh).toReal / (tq xh).toReal) =
          -s₁ * d x xh - s₂ * perceptionGradTerm f df p v xh -
            Real.log (partitionSum f df p tq v d s₁ s₂ x) := fun x xh ↦ by
      dsimp [tQ]
      rw [toReal_tiltedChannel_apply, div_right_comm, mul_div_cancel_left₀ _ (hq.toReal_ne_zero xh),
        Real.log_div (boltzmannKernel_ne_zero f df p v d s₁ s₂ x xh)
          (partitionSum_ne_zero f df p tq v d s₁ s₂ x), log_boltzmannKernel]
    simp_rw [hlog]
    have hsplit : (∑ x : X, ∑ xh : X, (p x).toReal * (tQ x xh).toReal *
        (-s₁ * d x xh - s₂ * perceptionGradTerm f df p v xh -
          Real.log (partitionSum f df p tq v d s₁ s₂ x))) =
        -s₁ * (∑ x : X, ∑ xh : X, (p x).toReal * (tQ x xh).toReal * d x xh) -
          s₂ * (∑ x : X, ∑ xh : X,
            (p x).toReal * (tQ x xh).toReal * perceptionGradTerm f df p v xh) -
          ∑ x : X, (∑ xh : X, (tQ x xh).toReal) *
            ((p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have hD_eq : (∑ x : X, ∑ xh : X, (p x).toReal * (tQ x xh).toReal * d x xh) = D :=
      (expectedDistortion_def p tQ d).symm
    have hG_eq := sum_joint_perceptionGradTerm_eq_inducedMarginal f df p v tQ
    rw [← algOneStepQ_def] at hG_eq
    have hZ_eq : (∑ x : X, (∑ xh : X, (tQ x xh).toReal) *
        ((p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x))) =
        ∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [PMF.sum_toReal_eq_one (tQ x), one_mul]
    rw [hD_eq, hG_eq, hZ_eq]
  have hw := wTilde_eq_sub_sum_perceptionGradTerm df hf hf1 hcont0 p tq v hq d s₁ s₂
  change wTilde f df p tq v d s₁ s₂ =
    - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) + s₂ * P -
      s₂ * ∑ xh : X, (algOneStepQ f df p tq v d s₁ s₂ xh).toReal *
        perceptionGradTerm f df p v xh at hw
  linarith

/-- Stopping criterion upper bound on $R(D, P)$ at $D = \mathbb{E}_{\tilde{Q}}[d]$ and
$P = D_f(p_x \Vert \tilde{q}^{(n+1)})$:
$R(D, P) \le -s_1 D - s_2 P + \tilde{W}[\tilde{q}] - \sum_{\hat{x}} \tilde{q}(\hat{x})
c(\hat{x}) \log c(\hat{x})$. -/
theorem fRdpf_le_wTilde_upperBound {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    let tQ := tiltedChannel f df p tq v d s₁ s₂
    let D := expectedDistortion p tQ d
    let P := (pmfCsiszarFDiv f p (algOneStepQ f df p tq v d s₁ s₂)).toReal
    fRdpf p d f D P ≤
      -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        ∑ xh : X, (tq xh).toReal * scalingFactor f df p tq v d s₁ s₂ xh *
          Real.log (scalingFactor f df p tq v d s₁ s₂ xh) := by
  intro tQ D P
  have hnextPos : IsStrictlyPositive (algOneStepQ f df p tq v d s₁ s₂) :=
    algOneStepQ_isStrictlyPositive f df p tq v hq d s₁ s₂
  have hfin : pmfCsiszarFDiv f p (algOneStepQ f df p tq v d s₁ s₂) ≠ ⊤ :=
    pmfCsiszarFDiv_ne_top_of_pos hf hf1 hcont0 hnextPos
  have hmem : tQ ∈ feasibleSet p d (pmfCsiszarFDiv f) D P := by
    rw [mem_feasibleSet_iff, ← algOneStepQ_def]
    exact ⟨le_rfl, (ENNReal.ofReal_toReal hfin).symm.le⟩
  have hle : fRdpf p d f D P ≤ mutualInfo p tQ := by
    rw [fRdpf_def]; exact rdpf_le_of_mem_feasibleSet hmem
  rw [mutualInfo_tiltedChannel_eq_wTilde df hf hf1 hcont0 p tq v hq d s₁ s₂] at hle
  exact hle

/-- Canonical dual multiplier $\lambda(x) = \frac{1}{c_{\max} \sum_i \tilde{q}(i) A(x, i, s)}$ used
to derive the stopping criterion lower bound. -/
def canonicalDualLambda [Nonempty X] (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (x : X) : ℝ :=
  1 / (maxScalingFactor f df p tq v d s₁ s₂ * partitionSum f df p tq v d s₁ s₂ x)

theorem canonicalDualLambda_def [Nonempty X] (f df : ℝ → ℝ) (p tq v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) :
    canonicalDualLambda f df p tq v d s₁ s₂ =
      fun x ↦ 1 / (maxScalingFactor f df p tq v d s₁ s₂ *
        partitionSum f df p tq v d s₁ s₂ x) := by rfl

@[simp, grind =]
theorem canonicalDualLambda_apply [Nonempty X] (f df : ℝ → ℝ) (p tq v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    canonicalDualLambda f df p tq v d s₁ s₂ x =
      1 / (maxScalingFactor f df p tq v d s₁ s₂ * partitionSum f df p tq v d s₁ s₂ x) := by rfl

/-- Strict positivity of `canonicalDualLambda`. -/
theorem canonicalDualLambda_pos [Nonempty X] (f df : ℝ → ℝ) (p tq v : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (x : X) :
    0 < canonicalDualLambda f df p tq v d s₁ s₂ x :=
  one_div_pos.mpr (mul_pos (maxScalingFactor_pos f df p tq v d s₁ s₂)
    (partitionSum_pos f df p tq v d s₁ s₂ x))

/-- The canonical dual multiplier `canonicalDualLambda` belongs to $\Lambda_{s, v}$. -/
theorem canonicalDualLambda_mem_dualMultiplierSet [Nonempty X] (f df : ℝ → ℝ)
    (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    canonicalDualLambda f df p tq v d s₁ s₂ ∈ dualMultiplierSet f df p v d s₁ s₂ := by
  rw [mem_dualMultiplierSet_iff]
  refine ⟨fun x ↦ (canonicalDualLambda_pos f df p tq v d s₁ s₂ x).le, fun xh ↦ ?_⟩
  have hmax_pos := maxScalingFactor_pos f df p tq v d s₁ s₂
  have hsum : (∑ x : X, (p x).toReal * canonicalDualLambda f df p tq v d s₁ s₂ x *
      boltzmannKernel f df p v d s₁ s₂ x xh) =
      scalingFactor f df p tq v d s₁ s₂ xh / maxScalingFactor f df p tq v d s₁ s₂ := by
    rw [scalingFactor_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [canonicalDualLambda_apply]; ring
  rw [hsum, div_le_one hmax_pos]
  exact scalingFactor_le_maxScalingFactor f df p tq v d s₁ s₂ xh

/-- Evaluation of $-\sum_x p_x(x) \log(1 / \lambda(x))$ at `canonicalDualLambda`. -/
theorem sum_log_inv_canonicalDualLambda [Nonempty X] (f df : ℝ → ℝ)
    (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) :
    - (∑ x : X, (p x).toReal * Real.log (1 / canonicalDualLambda f df p tq v d s₁ s₂ x)) =
      - (∑ x : X, (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x)) -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂) := by
  have hmax_ne := (maxScalingFactor_pos f df p tq v d s₁ s₂).ne'
  have hpt : ∀ x : X,
      (p x).toReal * Real.log (1 / canonicalDualLambda f df p tq v d s₁ s₂ x) =
        (p x).toReal * Real.log (partitionSum f df p tq v d s₁ s₂ x) +
          (p x).toReal * Real.log (maxScalingFactor f df p tq v d s₁ s₂) := fun x ↦ by
    rw [canonicalDualLambda_apply, one_div_one_div,
      Real.log_mul hmax_ne (partitionSum_ne_zero f df p tq v d s₁ s₂ x)]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  ring

/-- Stopping criterion lower bound for general auxiliary distribution $v$: for any $s_1 \ge 0$,
$s_2 \ge 0$, $P \ge 0$, `IsGeneratorSubgrad f df`, strictly positive $p_x, \tilde{q}, v$, and any
feasible channel $Q \in \mathcal{L}_{(D, P)}$,
$-s_1 D - s_2 P + \tilde{W}[\tilde{q}] - s_2 \cdot \mathrm{fBregmanDiv}(p_x, \tilde{q}^{(n+1)}, v) -
\log c_{\max} \le I(p_x, Q)$. -/
theorem wTilde_lowerBound_le_mutualInfo [Nonempty X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p tq v : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive tq)
    (hv : IsStrictlyPositive v)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    {Q : X → PMF X} (hQ : Q ∈ fFeasibleSet p d f D P) :
    -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        s₂ * fBregmanDiv f df p (algOneStepQ f df p tq v d s₁ s₂) v -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂) ≤
      mutualInfo p Q := by
  have hlow := dualLowerBound_universal_le_mutualInfo hsub hf1 hcont0 hp hv hs₁ hs₂ hP
    (canonicalDualLambda_mem_dualMultiplierSet f df p tq v d s₁ s₂)
    (canonicalDualLambda_pos f df p tq v d s₁ s₂) hQ
  rw [sum_log_inv_canonicalDualLambda] at hlow
  have hw := wTilde_eq_dualReducedObj_add_fBregmanDiv df (convexOn_Ioi_of_isGeneratorSubgrad hsub)
    hf1 hcont0 p tq v hq hv d s₁ s₂
  rw [dualReducedObj_def] at hw
  linarith

/-- Universal stopping criterion lower bound on $R(D, P)$ in terms of `dualReducedObj` for any
strictly positive auxiliary distribution $v$:
$-s_1 D - s_2 P + \mathrm{dualReducedObj}(\tilde{q}, v) - \log c_{\max} \le R(D, P)$. -/
theorem dualReducedObj_lowerBound_le_fRdpf [Nonempty X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p tq v : PMF X} (hp : IsStrictlyPositive p) (hv : IsStrictlyPositive v)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    (hne : (fFeasibleSet p d f D P).Nonempty) :
    -s₁ * D - s₂ * P + dualReducedObj f df p tq v d s₁ s₂ -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂) ≤
      fRdpf p d f D P := by
  have hlow := dualLowerBound_universal_le_fRdpf hsub hf1 hcont0 hp hv hs₁ hs₂ hP
    (canonicalDualLambda_mem_dualMultiplierSet f df p tq v d s₁ s₂)
    (canonicalDualLambda_pos f df p tq v d s₁ s₂) hne
  rw [sum_log_inv_canonicalDualLambda] at hlow
  rw [dualReducedObj_def]
  linarith

/-- Stopping criterion lower bound on $R(D, P)$ under exact alternating minimization
($v = \tilde{q}^{(n+1)}$): for any nonempty feasible set $\mathcal{L}_{(D, P)}$,
$-s_1 D - s_2 P + \tilde{W}[\tilde{q}] - \log c_{\max} \le R(D, P)$. -/
theorem wTilde_lowerBound_le_fRdpf_of_v_eq_algOneStepQ [Nonempty X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p tq v : PMF X} (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive tq)
    {d : X → X → ℝ} {s₁ s₂ D P : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hP : 0 ≤ P)
    (hveq : v = algOneStepQ f df p tq v d s₁ s₂)
    (hne : (fFeasibleSet p d f D P).Nonempty) :
    -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂) ≤
      fRdpf p d f D P := by
  have hv : IsStrictlyPositive v :=
    hveq ▸ algOneStepQ_isStrictlyPositive f df p tq v hq d s₁ s₂
  have h := dualReducedObj_lowerBound_le_fRdpf (tq := tq) hsub hf1 hcont0 hp hv hs₁ hs₂ hP hne
  rw [← wTilde_eq_dualReducedObj_of_v_eq_algOneStepQ df (convexOn_Ioi_of_isGeneratorSubgrad hsub)
    hf1 hcont0 p tq v hq d s₁ s₂ hveq] at h
  exact h

/-- The gap between the stopping criterion upper bound and lower bound equals the stopping
quantity $\omega$ of Algorithm 1. -/
theorem wTilde_upperBound_sub_lowerBound_eq_stoppingOmega [Nonempty X] (f df : ℝ → ℝ)
    (p tq v : PMF X) (d : X → X → ℝ) (s₁ s₂ D P : ℝ) :
    (-s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        ∑ xh : X, (tq xh).toReal * scalingFactor f df p tq v d s₁ s₂ xh *
          Real.log (scalingFactor f df p tq v d s₁ s₂ xh)) -
      (-s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂)) =
      stoppingOmega f df p tq v d s₁ s₂ := by
  rw [stoppingOmega_def]; ring

/-- For a general strictly positive auxiliary distribution $v$, the gap between the Theorem 4
upper bound and the universal `dualReducedObj` lower bound equals
$\omega + s_2 \cdot B_f(p_x; \tilde{q}^{(n+1)}, v)$. -/
theorem wTilde_upperBound_sub_dualReducedObj_lowerBound [Nonempty X] {f df : ℝ → ℝ}
    (hsub : IsGeneratorSubgrad f df) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p tq v : PMF X) (hq : IsStrictlyPositive tq) (hv : IsStrictlyPositive v)
    (d : X → X → ℝ) (s₁ s₂ D P : ℝ) :
    (-s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
        ∑ xh : X, (tq xh).toReal * scalingFactor f df p tq v d s₁ s₂ xh *
          Real.log (scalingFactor f df p tq v d s₁ s₂ xh)) -
      (-s₁ * D - s₂ * P + dualReducedObj f df p tq v d s₁ s₂ -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂)) =
      stoppingOmega f df p tq v d s₁ s₂ +
        s₂ * fBregmanDiv f df p (algOneStepQ f df p tq v d s₁ s₂) v := by
  rw [wTilde_eq_dualReducedObj_add_fBregmanDiv df (convexOn_Ioi_of_isGeneratorSubgrad hsub)
    hf1 hcont0 p tq v hq hv d s₁ s₂, stoppingOmega_def]
  ring

/-- Counterexample showing that if the literal functional `wTildeLiteral` (with outer weight
$p_x(\hat{x})$ in the second sum instead of $\tilde{q}^{(n+1)}(\hat{x})$) is used in the stopping
criterion lower bound, the resulting lower bound can strictly exceed $R(D, P)$. -/
theorem thm4_counterexample_wTildeLiteral :
    let p : PMF Bool := bernoulli015
    let tq : PMF Bool := bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
    let v : PMF Bool := bernoulliPMF (19 / 20) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let d := @hammingDistortion Bool _
    let s₁ : ℝ := 0
    let s₂ : ℝ := 1 / 3000
    let tQ := tiltedChannel f df p tq v d s₁ s₂
    let tqNext := algOneStepQ f df p tq v d s₁ s₂
    let D := expectedDistortion p tQ d
    let P := (pmfCsiszarFDiv f p tqNext).toReal
    fRdpf p d f D P <
      -s₁ * D - s₂ * P + wTildeLiteral f df p tq v d s₁ s₂ -
        Real.log (maxScalingFactor f df p tq v d s₁ s₂) := by
  intro p tq v f df d s₁ s₂ tQ tqNext D P
  have htqPos : IsStrictlyPositive tq := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    convexOn_Ioi_of_isGeneratorSubgrad isGeneratorSubgrad_chiSq
  have hup := fRdpf_le_wTilde_upperBound df hf_cvx (by norm_num [f]) tendsto_chiSq_zero
    p tq v htqPos d s₁ s₂
  dsimp only at hup
  have hkl_nonneg := sum_scalingFactor_log_nonneg f df p tq v d s₁ s₂
  have hlog_max : Real.log (maxScalingFactor f df p tq v d s₁ s₂) ≤
      maxScalingFactor f df p tq v d s₁ s₂ - 1 :=
    Real.log_le_sub_one_of_pos (maxScalingFactor_pos f df p tq v d s₁ s₂)
  have hg_true : perceptionGradTerm f df p v true = 352 / 361 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  have hg_false : perceptionGradTerm f df p v false = -288 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  set A1 := Real.exp (-352 / 1083000)
  set A0 := Real.exp (12 / 125)
  have hA0_pos : 0 < A0 := Real.exp_pos _
  have hA1_pos : 0 < A1 := Real.exp_pos _
  have hA1_le_A0 : A1 ≤ A0 := Real.exp_le_exp.mpr (by norm_num)
  have hA0_le : A0 ≤ 125 / 113 :=
    le_trans (exp_le_inv_one_sub (by norm_num : (12 / 125 : ℝ) < 1)) (by norm_num)
  have hA1_ge : 2999 / 3000 ≤ A1 := by
    have h1 := Real.add_one_le_exp (-352 / 1083000)
    dsimp [A1]; linarith
  have hA_true : ∀ x : Bool, boltzmannKernel f df p v d s₁ s₂ x true = A1 := fun x ↦ by
    rw [boltzmannKernel_def, hg_true]; dsimp [s₁, s₂, A1]; ring_nf
  have hA_false : ∀ x : Bool, boltzmannKernel f df p v d s₁ s₂ x false = A0 := fun x ↦ by
    rw [boltzmannKernel_def, hg_false]; dsimp [s₁, s₂, A0]; ring_nf
  set Z := (1 / 2 : ℝ) * A1 + (1 / 2 : ℝ) * A0
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  have hZ_eq : ∀ x : Bool, partitionSum f df p tq v d s₁ s₂ x = Z := fun x ↦ by
    rw [partitionSum_def, Fintype.sum_bool, hA_true, hA_false]
    simp only [tq, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false, Z]; ring
  have hc_true : scalingFactor f df p tq v d s₁ s₂ true = A1 / Z := by
    rw [scalingFactor_def, Fintype.sum_bool]
    simp only [hA_true, hZ_eq, p, toReal_bernoulli015_true, toReal_bernoulli015_false]; ring
  have hc_false : scalingFactor f df p tq v d s₁ s₂ false = A0 / Z := by
    rw [scalingFactor_def, Fintype.sum_bool]
    simp only [hA_false, hZ_eq, p, toReal_bernoulli015_true, toReal_bernoulli015_false]; ring
  have hc_true_le_false :
      scalingFactor f df p tq v d s₁ s₂ true ≤ scalingFactor f df p tq v d s₁ s₂ false := by
    rw [hc_true, hc_false]; exact div_le_div_of_nonneg_right hA1_le_A0 hZ_pos.le
  have hc_false_le : scalingFactor f df p tq v d s₁ s₂ false ≤ 750000 / 713887 := by
    rw [hc_false, div_le_iff₀ hZ_pos]; dsimp [Z]; linarith
  have hmax_le : maxScalingFactor f df p tq v d s₁ s₂ ≤ 750000 / 713887 := by
    rw [maxScalingFactor_le_iff]; intro xh; cases xh
    · exact hc_false_le
    · exact le_trans hc_true_le_false hc_false_le
  have htqNext_false : (tqNext false).toReal ≤ 375000 / 713887 := by
    change (algOneStepQ f df p tq v d s₁ s₂ false).toReal ≤ 375000 / 713887
    rw [toReal_algOneStepQ_apply]
    have htq_false : (tq false).toReal = 1 / 2 := by simp [tq]; norm_num
    rw [htq_false]; linarith
  have htqNext_true : (tqNext true).toReal = 1 - (tqNext false).toReal := by
    have hsum := PMF.sum_toReal_eq_one tqNext
    rw [Fintype.sum_bool] at hsum; linarith
  have hdiff_eq : wTildeLiteral f df p tq v d s₁ s₂ - wTilde f df p tq v d s₁ s₂ =
      (19648 / 108300 : ℝ) * (17 / 20 - (tqNext false).toReal) := by
    rw [wTildeLiteral_sub_wTilde, Fintype.sum_bool]
    change (1 / 3000 : ℝ) * (((p true).toReal - (tqNext true).toReal) *
        ((p true).toReal / (v true).toReal) * df ((p true).toReal / (v true).toReal) +
      ((p false).toReal - (tqNext false).toReal) *
        ((p false).toReal / (v false).toReal) * df ((p false).toReal / (v false).toReal)) = _
    rw [htqNext_true]
    simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false, v,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false, df]
    ring
  have hdiff_gt : 36113 / 713887 <
      wTildeLiteral f df p tq v d s₁ s₂ - wTilde f df p tq v d s₁ s₂ := by
    rw [hdiff_eq]; linarith
  linarith

private lemma gibbs_term_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hmul := mul_le_mul_of_nonneg_left h ha.le
  rw [Real.log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
  rw [Real.log_div ha.ne' hb.ne']; linarith

private lemma gibbs_term_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have hne' : b / a ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq ha.ne').mp h).symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne'
  have hmul := mul_lt_mul_of_pos_left h ha
  rw [Real.log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
  rw [Real.log_div ha.ne' hb.ne']; linarith

/-- Counterexample showing that even with the repaired functional `wTilde` (outer weight
$\tilde{q}^{(n+1)}(\hat{x})$ in eq. (14)), the Theorem 4 lower bound eq. (12)
(`-s₁ * D - s₂ * P + wTilde - Real.log c_max ≤ R(D, P)`) can strictly fail for a general auxiliary
distribution $v \ne \tilde{q}^{(n+1)}$, even at an exact fixed point where $c \equiv 1$ and
$\omega = 0$. -/
theorem thm4_counterexample_wTilde_general_v :
    let p : PMF Bool := bernoulli015
    let d := @hammingDistortion Bool _
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let s₁ : ℝ := Real.log 20
    let s₂ : ℝ := (5 / 14 : ℝ) * Real.log 2
    let v : PMF Bool := bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
    let tq : PMF Bool := bernoulliPMF (139 / 2340) (by norm_num) (by norm_num)
    let tQ := tiltedChannel f df p tq v d s₁ s₂
    let D := expectedDistortion p tQ d
    let P := (pmfCsiszarFDiv f p (inducedMarginal p tQ)).toReal
    0 < s₁ ∧ 0 < s₂ ∧ 0 < D ∧ 0 < P ∧
      IsStrictlyPositive p ∧ IsStrictlyPositive tq ∧ IsStrictlyPositive v ∧
      (∀ xh : Bool, scalingFactor f df p tq v d s₁ s₂ xh = 1) ∧
      maxScalingFactor f df p tq v d s₁ s₂ = 1 ∧
      stoppingOmega f df p tq v d s₁ s₂ = 0 ∧
      algOneStepQ f df p tq v d s₁ s₂ = tq ∧
      algOneStepQ f df p tq v d s₁ s₂ ≠ v ∧
      fRdpf p d f D P <
        -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
          Real.log (maxScalingFactor f df p tq v d s₁ s₂) := by
  intro p d f df s₁ s₂ v tq tQ D P
  have hs₁_pos : 0 < s₁ := Real.log_pos (by norm_num)
  have hs₂_pos : 0 < s₂ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hpPos : IsStrictlyPositive p := bernoulli015_isStrictlyPositive
  have htqPos : IsStrictlyPositive tq := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hvPos : IsStrictlyPositive v := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hg_true : perceptionGradTerm f df p v true = 91 / 100 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  have hg_false : perceptionGradTerm f df p v false = -189 / 100 := by
    simp [perceptionGradTerm_def, p, v, f, df]; norm_num
  set a := Real.exp (-s₂ * (91 / 100))
  have ha_pos : 0 < a := Real.exp_pos _
  have hexp_false : Real.exp (-s₂ * (-189 / 100)) = 2 * a := by
    rw [show -s₂ * (-189 / 100 : ℝ) = Real.log 2 + (-s₂ * (91 / 100)) by dsimp [s₂]; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hexp_s1 : Real.exp (-s₁) = 1 / 20 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hA_tt : boltzmannKernel f df p v d s₁ s₂ true true = a := by
    rw [boltzmannKernel_def, hg_true]; simp [d, hammingDistortion_apply, a]
  have hA_tf : boltzmannKernel f df p v d s₁ s₂ true false = (1 / 10) * a := by
    rw [boltzmannKernel_def, hg_false]
    simp only [d, hammingDistortion_apply, Bool.true_eq_false, ↓reduceIte, mul_one, sub_eq_add_neg,
      Real.exp_add, hexp_s1, ← neg_mul, hexp_false]
    ring
  have hA_ft : boltzmannKernel f df p v d s₁ s₂ false true = (1 / 20) * a := by
    rw [boltzmannKernel_def, hg_true]
    simp only [d, hammingDistortion_apply, Bool.false_eq_true, ↓reduceIte, mul_one, sub_eq_add_neg,
      Real.exp_add, hexp_s1, ← neg_mul]
    rfl
  have hA_ff : boltzmannKernel f df p v d s₁ s₂ false false = 2 * a := by
    rw [boltzmannKernel_def, hg_false]
    simp only [d, hammingDistortion_apply, ↓reduceIte, mul_zero, zero_sub, ← neg_mul, hexp_false]
  have hZ_t : partitionSum f df p tq v d s₁ s₂ true = (399 / 2600) * a := by
    rw [partitionSum_def, Fintype.sum_bool, hA_tt, hA_tf]
    simp only [tq, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; ring
  have hZ_f : partitionSum f df p tq v d s₁ s₂ false = (2261 / 1200) * a := by
    rw [partitionSum_def, Fintype.sum_bool, hA_ft, hA_ff]
    simp only [tq, toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]; ring
  have hc : ∀ xh : Bool, scalingFactor f df p tq v d s₁ s₂ xh = 1 := fun xh ↦ by
    cases xh
    · rw [scalingFactor_def, Fintype.sum_bool, hA_tf, hA_ff, hZ_t, hZ_f]
      simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false]
      field_simp [ha_pos.ne']; ring
    · rw [scalingFactor_def, Fintype.sum_bool, hA_tt, hA_ft, hZ_t, hZ_f]
      simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false]
      field_simp [ha_pos.ne']; ring
  have hc_le : ∀ xh : Bool, scalingFactor f df p tq v d s₁ s₂ xh ≤ 1 := fun xh ↦ (hc xh).le
  have hmax : maxScalingFactor f df p tq v d s₁ s₂ = 1 :=
    (maxScalingFactor_eq_one_iff f df p tq v d s₁ s₂).mpr hc_le
  have homega : stoppingOmega f df p tq v d s₁ s₂ = 0 :=
    stoppingOmega_eq_zero_of_scalingFactor_le_one hc_le
  have hnext : algOneStepQ f df p tq v d s₁ s₂ = tq := by
    rw [algOneStepQ_def]; exact inducedMarginal_tiltedChannel_eq_self_of_le_one hc_le
  have hmarg : inducedMarginal p tQ = tq := by rw [← algOneStepQ_def]; exact hnext
  have hne_v : algOneStepQ f df p tq v d s₁ s₂ ≠ v := fun h ↦ by
    rw [hnext] at h
    have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
    simp only [tq, v, toReal_bernoulliPMF_true] at h1
    norm_num at h1
  have htQ_tt : (tQ true true).toReal = 1390 / 3591 := by
    dsimp [tQ]; rw [toReal_tiltedChannel_apply, hA_tt, hZ_t]
    simp only [tq, toReal_bernoulliPMF_true]; field_simp [ha_pos.ne']; ring
  have htQ_tf : (tQ true false).toReal = 2201 / 3591 := by
    dsimp [tQ]; rw [toReal_tiltedChannel_apply, hA_tf, hZ_t]
    simp only [tq, toReal_bernoulliPMF_false]; field_simp [ha_pos.ne']; ring
  have htQ_ft : (tQ false true).toReal = 139 / 88179 := by
    dsimp [tQ]; rw [toReal_tiltedChannel_apply, hA_ft, hZ_f]
    simp only [tq, toReal_bernoulliPMF_true]; field_simp [ha_pos.ne']; ring
  have htQ_ff : (tQ false false).toReal = 88040 / 88179 := by
    dsimp [tQ]; rw [toReal_tiltedChannel_apply, hA_ff, hZ_f]
    simp only [tq, toReal_bernoulliPMF_false]; field_simp [ha_pos.ne']; ring
  have hD_eq : D = 2903 / 31122 := by
    dsimp [D]
    rw [expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false, htQ_tt, htQ_tf, htQ_ft,
      htQ_ff, d, hammingDistortion_apply, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    norm_num
  have hD_pos : 0 < D := by rw [hD_eq]; norm_num
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    convexOn_Ioi_of_isGeneratorSubgrad isGeneratorSubgrad_chiSq
  have hP_eq : P = 44944 / 305939 := by
    dsimp [P]
    rw [hmarg, toReal_pmfCsiszarFDiv_of_pos hf_cvx (by norm_num [f]) tendsto_chiSq_zero htqPos,
      Fintype.sum_bool]
    simp only [p, tq, f, toReal_bernoulli015_true, toReal_bernoulli015_false,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]
    norm_num
  have hP_pos : 0 < P := by rw [hP_eq]; norm_num
  have hMI_tQ := mutualInfo_tiltedChannel_eq_wTilde df hf_cvx (by norm_num [f]) tendsto_chiSq_zero
    p tq v htqPos d s₁ s₂
  dsimp only at hMI_tQ
  have hrhs : -s₁ * D - s₂ * P + wTilde f df p tq v d s₁ s₂ -
      Real.log (maxScalingFactor f df p tq v d s₁ s₂) = mutualInfo p tQ := by
    have hsum0 : (∑ xh : Bool, (tq xh).toReal * scalingFactor f df p tq v d s₁ s₂ xh *
        Real.log (scalingFactor f df p tq v d s₁ s₂ xh)) = 0 :=
      Finset.sum_eq_zero fun xh _ ↦ by rw [hc xh, Real.log_one, mul_zero]
    rw [hsum0, sub_zero, algOneStepQ_def] at hMI_tQ
    rw [hmax, Real.log_one, sub_zero]
    exact hMI_tQ.symm
  -- Construct the unconstrained RD-optimal channel Q_alt at distortion D and verify feasibility.
  let q1 : ℝ := 17653 / 253160
  let qStar : PMF Bool := bernoulliPMF q1 (by dsimp [q1]; norm_num) (by dsimp [q1]; norm_num)
  let Q_alt : Bool → PMF Bool := fun x ↦
    match x with
    | true => bernoulliPMF ((1 - D) * q1 / (3 / 20))
        (by rw [hD_eq]; dsimp [q1]; norm_num) (by rw [hD_eq]; dsimp [q1]; norm_num)
    | false => bernoulliPMF (D * q1 / (17 / 20))
        (by rw [hD_eq]; dsimp [q1]; norm_num) (by rw [hD_eq]; dsimp [q1]; norm_num)
  have hQ_alt_tf : (Q_alt true false).toReal = D * (1 - q1) / (3 / 20) := by
    simp only [Q_alt, toReal_bernoulliPMF_false]; rw [hD_eq]; dsimp [q1]; norm_num
  have hQ_alt_ff : (Q_alt false false).toReal = (1 - D) * (1 - q1) / (17 / 20) := by
    simp only [Q_alt, toReal_bernoulliPMF_false]; rw [hD_eq]; dsimp [q1]; norm_num
  have hQ_alt_marg : inducedMarginal p Q_alt = qStar := by
    refine PMF.ext fun xh ↦ ?_
    have hfin1 : inducedMarginal p Q_alt xh ≠ ⊤ := PMF.apply_ne_top _ _
    have hfin2 : qStar xh ≠ ⊤ := PMF.apply_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
    congr 1
    rw [toReal_inducedMarginal_apply, Fintype.sum_bool]
    cases xh
    · simp only [p, qStar, toReal_bernoulli015_true, toReal_bernoulli015_false,
        toReal_bernoulliPMF_false, hQ_alt_tf, hQ_alt_ff]; ring
    · simp only [p, qStar, Q_alt, toReal_bernoulli015_true, toReal_bernoulli015_false,
        toReal_bernoulliPMF_true]; ring
  have hQ_alt_dist : expectedDistortion p Q_alt d = D := by
    rw [expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [p, Q_alt, toReal_bernoulli015_true, toReal_bernoulli015_false,
      toReal_bernoulliPMF_true, hQ_alt_tf, d, hammingDistortion_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    ring
  have hqStarPos : IsStrictlyPositive qStar :=
    bernoulliPMF_isStrictlyPositive (by dsimp [q1]; norm_num) (by dsimp [q1]; norm_num)
  have hQ_alt_perc : pmfCsiszarFDiv f p (inducedMarginal p Q_alt) ≤ ENNReal.ofReal P := by
    rw [hQ_alt_marg, ← ENNReal.ofReal_toReal (pmfCsiszarFDiv_ne_top_of_pos hf_cvx (by norm_num [f])
      tendsto_chiSq_zero hqStarPos)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_pmfCsiszarFDiv_of_pos hf_cvx (by norm_num [f]) tendsto_chiSq_zero hqStarPos,
      Fintype.sum_bool, hP_eq]
    simp only [p, qStar, q1, f, toReal_bernoulli015_true, toReal_bernoulli015_false,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false]
    norm_num
  have hQ_alt_mem : Q_alt ∈ feasibleSet p d (pmfCsiszarFDiv f) D P := by
    rw [mem_feasibleSet_iff]; exact ⟨hQ_alt_dist.le, hQ_alt_perc⟩
  have hle_alt : fRdpf p d f D P ≤ mutualInfo p Q_alt := by
    rw [fRdpf_def]; exact rdpf_le_of_mem_feasibleSet hQ_alt_mem
  -- Exact mutual information of Q_alt and Gibbs inequality comparing tQ against Q_alt.
  have h1D_pos : 0 < 1 - D := by rw [hD_eq]; norm_num
  have hMI_alt : mutualInfo p Q_alt =
      (1 - D) * Real.log (1 - D) + D * Real.log D -
        (3 / 20 : ℝ) * Real.log (3 / 20) - (17 / 20 : ℝ) * Real.log (17 / 20) := by
    have hq1_ne : q1 ≠ 0 := by dsimp [q1]; norm_num
    have h1q1_ne : 1 - q1 ≠ 0 := by dsimp [q1]; norm_num
    rw [mutualInfo_def, hQ_alt_marg, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [p, qStar, toReal_bernoulli015_true, toReal_bernoulli015_false,
      toReal_bernoulliPMF_true, toReal_bernoulliPMF_false, hQ_alt_tf, hQ_alt_ff]
    have hrat_tt : (Q_alt true true).toReal / q1 = (1 - D) / (3 / 20) := by
      simp only [Q_alt, toReal_bernoulliPMF_true]; field_simp [hq1_ne]
    have hrat_tf : D * (1 - q1) / (3 / 20) / (1 - q1) = D / (3 / 20) := by
      field_simp [h1q1_ne]
    have hrat_ft : (Q_alt false true).toReal / q1 = D / (17 / 20) := by
      simp only [Q_alt, toReal_bernoulliPMF_true]; field_simp [hq1_ne]
    have hrat_ff : (1 - D) * (1 - q1) / (17 / 20) / (1 - q1) = (1 - D) / (17 / 20) := by
      field_simp [h1q1_ne]
    rw [hrat_tt, hrat_tf, hrat_ft, hrat_ff,
      Real.log_div h1D_pos.ne' (by norm_num), Real.log_div hD_pos.ne' (by norm_num),
      Real.log_div hD_pos.ne' (by norm_num), Real.log_div h1D_pos.ne' (by norm_num)]
    simp only [Q_alt, toReal_bernoulliPMF_true]
    rw [hD_eq]; dsimp [q1]; ring
  have hMI_lt : mutualInfo p Q_alt < mutualInfo p tQ := by
    let R : Bool → Bool → ℝ := fun x xh ↦ (tq xh).toReal * (if x = xh then 1 - D else D)
    have hR_pos : ∀ x xh, 0 < R x xh := fun x xh ↦ by
      dsimp [R]; split_ifs <;> exact mul_pos (htqPos.toReal_pos xh) (by assumption)
    have hJ_pos : ∀ x xh, 0 < (p x).toReal * (tQ x xh).toReal := fun x xh ↦ by
      cases x <;> cases xh <;>
        simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false,
          htQ_tt, htQ_tf, htQ_ft, htQ_ff] <;> norm_num
    have hne_tt : (p true).toReal * (tQ true true).toReal ≠ R true true := by
      simp only [R, p, tq, toReal_bernoulli015_true, toReal_bernoulliPMF_true, htQ_tt, hD_eq,
        ↓reduceIte]
      norm_num
    have hdiff_kl : mutualInfo p tQ - mutualInfo p Q_alt =
        ∑ x : Bool, ∑ xh : Bool,
          (p x).toReal * (tQ x xh).toReal *
            Real.log (((p x).toReal * (tQ x xh).toReal) / R x xh) := by
      have hlog_eq : ∀ x xh : Bool,
          Real.log (((p x).toReal * (tQ x xh).toReal) / R x xh) =
            Real.log ((tQ x xh).toReal / (tq xh).toReal) + Real.log (p x).toReal -
              Real.log (if x = xh then 1 - D else D) := fun x xh ↦ by
        have hpx : (p x).toReal ≠ 0 := (hpPos.toReal_pos x).ne'
        have htqx : (tQ x xh).toReal ≠ 0 := by
          cases x <;> cases xh <;> simp only [htQ_tt, htQ_tf, htQ_ft, htQ_ff] <;> norm_num
        have hqne : (tq xh).toReal ≠ 0 := (htqPos.toReal_pos xh).ne'
        have hwne : (if x = xh then 1 - D else D) ≠ 0 := by
          split_ifs
          · exact h1D_pos.ne'
          · exact hD_pos.ne'
        dsimp [R]
        rw [Real.log_div (mul_ne_zero hpx htqx) (mul_ne_zero hqne hwne),
          Real.log_mul hpx htqx, Real.log_mul hqne hwne, Real.log_div htqx hqne]
        ring
      simp_rw [hlog_eq]
      rw [mutualInfo_def, hmarg, hMI_alt, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [p, toReal_bernoulli015_true, toReal_bernoulli015_false,
        htQ_tt, htQ_tf, htQ_ft, htQ_ff, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hD_eq]; ring
    have hgt_tt := gibbs_term_lt (hJ_pos true true) (hR_pos true true) hne_tt
    have hge_tf := gibbs_term_le (hJ_pos true false) (hR_pos true false)
    have hge_ft := gibbs_term_le (hJ_pos false true) (hR_pos false true)
    have hge_ff := gibbs_term_le (hJ_pos false false) (hR_pos false false)
    have hsum_zero : ((p true).toReal * (tQ true true).toReal - R true true) +
        ((p true).toReal * (tQ true false).toReal - R true false) +
        ((p false).toReal * (tQ false true).toReal - R false true) +
        ((p false).toReal * (tQ false false).toReal - R false false) = 0 := by
      simp only [R, p, tq, toReal_bernoulli015_true, toReal_bernoulli015_false,
        toReal_bernoulliPMF_true, toReal_bernoulliPMF_false, htQ_tt, htQ_tf, htQ_ft, htQ_ff,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hdiff_kl
    linarith
  refine ⟨hs₁_pos, hs₂_pos, hD_pos, hP_pos, hpPos, htqPos, hvPos, hc, hmax, homega, hnext, hne_v,
    ?_⟩
  rw [hrhs]
  exact lt_of_le_of_lt hle_alt hMI_lt

end TheoremFour

end Papers.arxiv_2305_04604
end
