module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v4), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13093.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.StrongLaw

/-!
# Rank-1 Linearized SGD Dynamics, Exact Lyapunov Threshold, and SNR Condition

This module formalizes Section 4.2 (Eqs. (5)–(7)) and Appendix B.1 of Ziyin, Li, Galanti, and Ueda,
*Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v4`):

- **Rank-1 Hessian operator and 1D projection reduction (Eq. (5))**: when the random step Hessian
  has rank-1 symmetry $\hat{H}_t(\omega) = h_t(\omega)\, n n^\top$ along a fixed unit direction
  $n \in E$ ($\|n\| = 1$), the projected deviation $z_t(\omega) = \langle n, \theta_t(\omega) -
  \theta^* \rangle$ evolves via the exact scalar recursion
  $z_{t+1}(\omega) = (1 - \lambda h_t(\omega)) z_t(\omega)$ and closed-form product
  $z_t(\omega) = \bigl(\prod_{k=0}^{t-1} (1 - \lambda h_k(\omega))\bigr) z_0$.
- **Exact rank-1 probabilistic stability threshold (Theorem 1)**:
  1. *Zero-step absorption*: if $\mathbb{P}(1 - \lambda h_0 = 0) > 0$, then $z_t \to_p 0$
     unconditionally for every initialization $\theta_0$.
  2. *Non-degenerate SLLN dichotomy*: when $1 - \lambda h_0 \neq 0$ a.s.,
     $\log|1 - \lambda h_0| \in L^1(\mathbb{P})$, $\langle n, \theta_0 - \theta^* \rangle \neq 0$,
     and $\mathbb{E}[\log|1 - \lambda h_0|] \neq 0$, we have $z_t \to_p 0 \iff
     \mathbb{E}[\log|1 - \lambda h_0|] < 0$ (`rankOne_probabilisticStability_iff`).
  3. *Unified extended formulation* (`rankOneLogExpectation`,
     `rankOne_probabilisticStability_iff_extended`): assuming only
     $\log_+|1 - \lambda h_0| \in L^1(\mathbb{P})$, $\langle n, \theta_0 - \theta^* \rangle \neq 0$,
     and `rankOneLogExpectation P lam (h 0) ≠ 0`, zero-step absorption
     ($\mathbb{P}(1 - \lambda h_0 = 0) > 0$) and $-\infty$ negative log-parts both correspond to
     `rankOneLogExpectation = ⊥ < 0` and yield $z_t \to_p 0 \iff$ `rankOneLogExpectation < 0`.
  4. *Boundary sharpness*: when $\log|1 - \lambda h_0|$ is symmetric (in particular mean zero),
     probabilistic stability fails for every nonzero initial projection
     (`not_rankOne_probabilisticStability_of_symm_mean_zero`); conversely when
     $\langle n, \theta_0 - \theta^* \rangle = 0$, $z_t \equiv 0$ is trivially stable regardless of
     the Lyapunov exponent (`errata_rankOne_zero_proj_counterexample`).
- **Second-order SNR learning-rate threshold (Eq. (7))**:
  1. Algebraic equivalence
     $-\lambda \mathbb{E}[h] - \tfrac{1}{2}\lambda^2 \mathbb{E}[h^2] < 0 \iff
     \lambda > 2(-\mathbb{E}[h])/\mathbb{E}[h^2]$ for $\lambda > 0$ and $\mathbb{E}[h^2] > 0$,
     with strictly positive threshold whenever $\mathbb{E}[h] < 0$.
  2. Explicit cubic Taylor remainder bound
     $\bigl|\mathbb{E}[\log|1 - \lambda h|] + \lambda \mathbb{E}[h] +
     \tfrac{1}{2}\lambda^2 \mathbb{E}[h^2]\bigr| \le \tfrac{2}{3}(|\lambda| M)^3$ whenever
     $|h| \le M$ a.s. and $|\lambda| M \le 1/2$.

## Main declarations

- `Papers.arxiv_2303_13093.rankOneOp`: rank-1 operator $c\, n n^\top$.
- `Papers.arxiv_2303_13093.scalarSGDIterate`: 1D scalar SGD iterate $z_t$.
- `Papers.arxiv_2303_13093.inner_linearizedSGDIterate_rankOne_succ`: one-step 1D projection
  recursion (Eq. (5)).
- `Papers.arxiv_2303_13093.inner_linearizedSGDIterate_rankOne`: closed-form product formula for
  $z_t$.
- `Papers.arxiv_2303_13093.rankOneLogExpectation`: extended $[-\infty, \infty]$-valued rank-1
  Lyapunov exponent.
- `Papers.arxiv_2303_13093.rankOne_probabilisticStability_of_zero_step_pos`: absorption stability
  when $\mathbb{P}(1 - \lambda h_0 = 0) > 0$.
- `Papers.arxiv_2303_13093.rankOne_probabilisticStability_iff`,
  `Papers.arxiv_2303_13093.rankOne_probabilisticStability_iff_extended`: Theorem 1 (finite-$L^1$
  and unified extended versions).
- `Papers.arxiv_2303_13093.not_rankOne_probabilisticStability_of_symm_mean_zero`: boundary
  instability at the zero-Lyapunov threshold.
- `Papers.arxiv_2303_13093.secondOrderExpansion_neg_iff`: Eq. (7) second-order SNR threshold.
- `Papers.arxiv_2303_13093.secondOrderThreshold_pos_of_neg_mean`: positivity of the SNR threshold
  at a strict saddle ($\mathbb{E}[h] < 0$).
- `Papers.arxiv_2303_13093.abs_integral_log_abs_one_sub_add_secondOrder_le`: explicit
  $O(\lambda^3)$ remainder bound for $\mathbb{E}[\log|1 - \lambda h|]$.
- `Papers.arxiv_2303_13093.errata_rankOne_m_between_zero_and_one_counterexample`: counterexample
  refuting the Appendix B.1 (`line 709`) piecewise typo $m > 1$ (instead of $m > 0$).
- `Papers.arxiv_2303_13093.errata_rankOne_zero_proj_counterexample`: sharpness of
  $\langle n, \theta_0 - \theta^* \rangle \neq 0$ in Theorem 1.
- `Papers.arxiv_2303_13093.exists_rankOne_strictSaddle_probabilisticallyStable`: unconditional
  joint-hypothesis witness for Theorem 1 demonstrating probabilistic stability at a strict saddle
  ($\mathbb{E}[h_0] < 0$, $\mathbb{E}[\log|1 - \lambda h_0|] < 0$).

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v4`):
- Eq. (5) (`lines 221–225`, `lines 686–699`): `rankOneOp`, `rankOneOp_def`, `rankOneOp_apply`,
  `inner_rankOneOp_left`, `scalarSGDIterate`, `scalarSGDIterate_zero`, `scalarSGDIterate_succ`,
  `scalarSGDIterate_eq_prod`, `inner_linearizedSGDIterate_rankOne_succ`,
  `inner_linearizedSGDIterate_rankOne_eq_scalar`, `inner_linearizedSGDIterate_rankOne`.
- Theorem 1 (`lines 227–232`, Appendix B.1
  `lines 673–713`): `rankOneLogExpectation`, `rankOne_probabilisticStability_of_zero_step_pos`,
  `rankOne_probabilisticStability_iff`, `rankOne_probabilisticStability_iff_extended`,
  `not_rankOne_probabilisticStability_of_symm_mean_zero`,
  `errata_rankOne_m_between_zero_and_one_counterexample`,
  `errata_rankOne_zero_proj_counterexample`, `exists_rankOne_strictSaddle_probabilisticallyStable`.
- Eq. (7) (`lines 238–247`): `secondOrderExpansion_neg_iff`,
  `secondOrderThreshold_pos_of_neg_mean`, `abs_integral_log_abs_one_sub_add_secondOrder_le`.

## Formalization Notes

- Appendix B.1 (`line 709`): the piecewise limit writes $m > 1$ instead of $m > 0$; formalized and
  refuted in `errata_rankOne_m_between_zero_and_one_counterexample`.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory RealInnerProductSpace

/-! ### 1. Rank-1 Hessian Operator and 1D Projection Dynamics (Eq. (5)) -/

section RankOneDynamics

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rank-1 symmetric operator $c \, n n^\top$** acting on `v : E` as `c • (⟪n, v⟫ • n)`. -/
@[expose] noncomputable def rankOneOp (n : E) (c : ℝ) : E →L[ℝ] E :=
  c • ContinuousLinearMap.smulRight (innerSL ℝ n) n

/-- Definitional expansion of `rankOneOp`. -/
lemma rankOneOp_def (n : E) (c : ℝ) :
    rankOneOp n c = c • ContinuousLinearMap.smulRight (innerSL ℝ n) n := rfl

/-- Evaluation of `rankOneOp n c` on a vector `v : E`. -/
@[simp, grind =]
lemma rankOneOp_apply (n : E) (c : ℝ) (v : E) :
    rankOneOp n c v = c • (⟪n, v⟫ • n) := by
  simp [rankOneOp, innerSL_apply_apply]

/-- Inner product of a unit vector `n` (`‖n‖ = 1`) with `rankOneOp n c v`. -/
lemma inner_rankOneOp_left {n : E} (hn : ‖n‖ = 1) (c : ℝ) (v : E) :
    ⟪n, rankOneOp n c v⟫ = c * ⟪n, v⟫ := by
  rw [rankOneOp_apply, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

/-- **One-dimensional linearized SGD scalar iterate (Eq. (5))**:
`z_0(ω) = z₀` and `z_{t+1}(ω) = (1 - λ h_t(ω)) z_t(ω)`. -/
@[expose] def scalarSGDIterate (lam : ℝ) (h : ℕ → Ω → ℝ) (z₀ : ℝ) : ℕ → Ω → ℝ
  | 0, _ => z₀
  | t + 1, ω => (1 - lam * h t ω) * scalarSGDIterate lam h z₀ t ω

/-- At `t = 0`, `scalarSGDIterate` equals `z₀`. -/
@[simp, grind =]
lemma scalarSGDIterate_zero (lam : ℝ) (h : ℕ → Ω → ℝ) (z₀ : ℝ) (ω : Ω) :
    scalarSGDIterate lam h z₀ 0 ω = z₀ := rfl

/-- One-step recursion for `scalarSGDIterate`. -/
@[simp, grind =]
lemma scalarSGDIterate_succ (lam : ℝ) (h : ℕ → Ω → ℝ) (z₀ : ℝ) (t : ℕ) (ω : Ω) :
    scalarSGDIterate lam h z₀ (t + 1) ω =
      (1 - lam * h t ω) * scalarSGDIterate lam h z₀ t ω := rfl

/-- Closed-form product representation of `scalarSGDIterate`. -/
theorem scalarSGDIterate_eq_prod (lam : ℝ) (h : ℕ → Ω → ℝ) (z₀ : ℝ) (t : ℕ) (ω : Ω) :
    scalarSGDIterate lam h z₀ t ω =
      (∏ k ∈ Finset.range t, (1 - lam * h k ω)) * z₀ := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [scalarSGDIterate_succ, ih, Finset.prod_range_succ]
    ring

/-- **One-step 1D projection recursion (Eq. (5))**: when `H_hat t ω = rankOneOp n (h t ω)` for a
unit vector `n`, the scalar projection `z_t = ⟪n, θ_t - θ_star⟫` satisfies
`z_{t+1}(ω) = (1 - λ h_t(ω)) z_t(ω)`. -/
theorem inner_linearizedSGDIterate_rankOne_succ (lam : ℝ) (h : ℕ → Ω → ℝ)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω - θ_star⟫ =
      (1 - lam * h t ω) *
        ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫ := by
  rw [linearizedSGDIterate_succ, hH t ω]
  have hsub :
      linearizedSGDIterate lam H_hat θ_star θ₀ t ω -
          lam • rankOneOp n (h t ω)
            (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) - θ_star =
        (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) -
          lam • rankOneOp n (h t ω)
            (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) :=
    sub_right_comm _ _ _
  rw [hsub, inner_sub_right, inner_smul_right, inner_rankOneOp_left hn]
  ring

/-- Identification of the projected rank-1 dynamics with `scalarSGDIterate`. -/
theorem inner_linearizedSGDIterate_rankOne_eq_scalar (lam : ℝ) (h : ℕ → Ω → ℝ)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫ =
      scalarSGDIterate lam h ⟪n, θ₀ - θ_star⟫ t ω := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [inner_linearizedSGDIterate_rankOne_succ lam h hn hH, ih, scalarSGDIterate_succ]

/-- **Closed-form product formula for rank-1 projected linearized SGD (Eq. (5))**:
`⟪n, θ_t(ω) - θ_star⟫ = (∏ k ∈ Finset.range t, (1 - λ h_k(ω))) * ⟪n, θ₀ - θ_star⟫`. -/
theorem inner_linearizedSGDIterate_rankOne (lam : ℝ) (h : ℕ → Ω → ℝ)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫ =
      (∏ k ∈ Finset.range t, (1 - lam * h k ω)) * ⟪n, θ₀ - θ_star⟫ := by
  rw [inner_linearizedSGDIterate_rankOne_eq_scalar lam h hn hH, scalarSGDIterate_eq_prod]

end RankOneDynamics

/-! ### 2. Theorem 1: Exact Lyapunov Condition for Rank-1 Probabilistic Stability -/

section RankOneLyapunovTheorem

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma measurable_stepFactor (lam : ℝ) : Measurable fun x : ℝ ↦ 1 - lam * x :=
  measurable_const.sub (measurable_const.mul measurable_id)

private lemma measurable_logAbsStepFactor (lam : ℝ) :
    Measurable fun x : ℝ ↦ Real.log |1 - lam * x| :=
  Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_stepFactor lam))

private lemma aestronglyMeasurable_scalarProj {P : Measure Ω}
    {lam : ℝ} {h : ℕ → Ω → ℝ} (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) (t : ℕ) :
    AEStronglyMeasurable
      (fun ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) P := by
  have h_eq :
      (fun ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) =
        fun ω ↦ (∏ k ∈ Finset.range t, (1 - lam * h k ω)) * ⟪n, θ₀ - θ_star⟫ := by
    ext ω
    exact inner_linearizedSGDIterate_rankOne lam h hn hH θ_star θ₀ t ω
  rw [h_eq]
  have hprod : AEMeasurable (fun ω ↦ ∏ k ∈ Finset.range t, (1 - lam * h k ω)) P := by
    convert Finset.aemeasurable_prod (Finset.range t) fun k _ ↦
      (measurable_stepFactor lam).comp_aemeasurable (hident k).aemeasurable_fst using 1
    ext ω
    simp
  exact (hprod.mul_const _).aestronglyMeasurable

private lemma ae_all_stepFactor_ne_zero {P : Measure Ω}
    {lam : ℝ} {h : ℕ → Ω → ℝ} (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, 1 - lam * h t ω ≠ 0 := by
  rw [ae_all_iff]
  intro t
  have hmeas : MeasurableSet {x : ℝ | 1 - lam * x ≠ 0} :=
    (measurable_stepFactor lam) (measurableSet_singleton 0).compl
  exact (hident t).symm.ae_snd hmeas hnonzero

omit [MeasurableSpace Ω] in
private lemma norm_scalarProj_eq_exp_sum_of_ne_zero
    {lam : ℝ} {h : ℕ → Ω → ℝ} {n : E} (hn : ‖n‖ = 1)
    {H_hat : ℕ → Ω → E →L[ℝ] E} (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) {ω : Ω} (hω : ∀ k : ℕ, 1 - lam * h k ω ≠ 0) (t : ℕ) :
    ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖ =
      Real.exp (∑ k ∈ Finset.range t, Real.log |1 - lam * h k ω|) *
        |⟪n, θ₀ - θ_star⟫| := by
  rw [inner_linearizedSGDIterate_rankOne lam h hn hH, Real.norm_eq_abs, abs_mul,
    Finset.abs_prod, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Real.exp_log (abs_pos.mpr (hω k))]

/-- **Degenerate / zero-step absorption stability (Theorem 1, zero-factor case)**:
if `P {ω | 1 - λ h_0(ω) = 0} > 0`, then `⟪n, θ_t - θ_star⟫` is probabilistically stable at `0`
for every initialization `θ₀ : E`, since `P (∀ k < t, 1 - λ h_k ≠ 0) = (1 - p₀)^t → 0`. -/
theorem rankOne_probabilisticStability_of_zero_step_pos
    {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (hzero : 0 < P {ω | 1 - lam * h 0 ω = 0})
    (θ_star θ₀ : E) :
    IsProbabilisticallyStable P
      (fun t ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) 0 := by
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  let s₀ : Set ℝ := {x : ℝ | 1 - lam * x ≠ 0}
  have hs₀ : MeasurableSet s₀ :=
    (measurable_stepFactor lam) (measurableSet_singleton 0).compl
  have hsub : ∀ t : ℕ,
      {ω | ε ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫ - 0‖} ⊆
        ⋂ k ∈ Finset.range t, (h k) ⁻¹' s₀ := by
    intro t ω hω
    simp only [sub_zero, mem_ofPred_eq, inner_linearizedSGDIterate_rankOne lam h hn hH,
      Real.norm_eq_abs, abs_mul] at hω
    simp only [mem_iInter, mem_preimage, s₀, mem_ofPred_eq]
    intro k hk hzero_k
    have hprod_zero : ∏ j ∈ Finset.range t, (1 - lam * h j ω) = 0 :=
      Finset.prod_eq_zero hk hzero_k
    simp [hprod_zero] at hω
    linarith
  have hmeas_inter : ∀ t : ℕ,
      P (⋂ k ∈ Finset.range t, (h k) ⁻¹' s₀) = (P ((h 0) ⁻¹' s₀)) ^ t := by
    intro t
    have h1 := hindep.meas_biInter (S := Finset.range t)
      (s := fun k ↦ (h k) ⁻¹' s₀) fun k _ ↦ ⟨s₀, hs₀, rfl⟩
    rw [h1]
    have h2 : ∀ k ∈ Finset.range t, P ((h k) ⁻¹' s₀) = P ((h 0) ⁻¹' s₀) := fun k _ ↦
      (hident k).measure_mem_eq hs₀
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range]
  have hlt_one : P ((h 0) ⁻¹' s₀) < 1 := by
    have hnull : NullMeasurableSet {ω | 1 - lam * h 0 ω = 0} P :=
      ((measurable_stepFactor lam).comp_aemeasurable (hident 0).aemeasurable_fst).nullMeasurable
        (measurableSet_singleton 0)
    have hcompl : ((h 0) ⁻¹' s₀) = {ω | 1 - lam * h 0 ω = 0}ᶜ := by
      ext ω
      simp [s₀]
    rw [hcompl, prob_compl_eq_one_sub₀ hnull]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hzero.ne'
  have htend_pow : Tendsto (fun t : ℕ ↦ (P ((h 0) ⁻¹' s₀)) ^ t) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_pow
    (fun _ ↦ zero_le) (fun t ↦ ?_)
  calc
    P {ω | ε ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫ - 0‖}
        ≤ P (⋂ k ∈ Finset.range t, (h k) ⁻¹' s₀) := measure_mono (hsub t)
    _ = (P ((h 0) ⁻¹' s₀)) ^ t := hmeas_inter t

/-- **Theorem 1: Exact rank-1 probabilistic
stability criterion.** For i.i.d. rank-1 step Hessians $\hat{H}_t = h_t n n^\top$ with $\|n\| = 1$,
non-degenerate step factors $1 - \lambda h_0 \neq 0$ a.s., integrable log-modulus
$\log|1 - \lambda h_0| \in L^1(\mathbb{P})$, nonzero initial projection
$\langle n, \theta_0 - \theta^* \rangle \neq 0$, and nonzero Lyapunov exponent
$\mathbb{E}[\log|1 - \lambda h_0|] \neq 0$, the projected iterate $\langle n, \theta_t - \theta^*
\rangle$ converges to $0$ in probability if and only if
$\mathbb{E}[\log|1 - \lambda h_0|] < 0$. -/
theorem rankOne_probabilisticStability_iff
    {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - lam * h 0 ω|) P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    {θ_star θ₀ : E} (hz₀ : ⟪n, θ₀ - θ_star⟫ ≠ 0)
    (hmean_ne : ∫ ω, Real.log |1 - lam * h 0 ω| ∂P ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) 0 ↔
      ∫ ω, Real.log |1 - lam * h 0 ω| ∂P < 0 := by
  let φ : ℝ → ℝ := fun x ↦ Real.log |1 - lam * x|
  have hφ : Measurable φ := measurable_logAbsStepFactor lam
  let Y : ℕ → Ω → ℝ := fun t ω ↦ Real.log |1 - lam * h t ω|
  let μ : ℝ := ∫ ω, Y 0 ω ∂P
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun i j hij ↦
    (hindep.indepFun hij).comp hφ hφ
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t ↦
    (hident t).comp hφ
  have hSLLN : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (∑ k ∈ Finset.range t, Y k ω) / t) atTop (𝓝 μ) :=
    strong_law_ae_real Y hint hY_indep hY_ident
  have hall_nz : ∀ᵐ ω ∂P, ∀ t : ℕ, 1 - lam * h t ω ≠ 0 :=
    ae_all_stepFactor_ne_zero hident hnonzero
  constructor
  · intro hstab
    by_contra hnot_neg
    have hμ_pos : 0 < μ := lt_of_le_of_ne (not_lt.mp hnot_neg) (Ne.symm hmean_ne)
    have hz₀_pos : 0 < |⟪n, θ₀ - θ_star⟫| := abs_pos.mpr hz₀
    have hae_atTop : ∀ᵐ ω ∂P,
        Tendsto (fun t : ℕ ↦
          ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖) atTop atTop := by
      filter_upwards [hSLLN, hall_nz] with ω hω_avg hω_nz
      have hsum_atTop : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, Y k ω) atTop atTop := by
        have hmul := Filter.Tendsto.pos_mul_atTop hμ_pos hω_avg tendsto_natCast_atTop_atTop
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
        exact div_mul_cancel₀ _ ht0
      have hexp_atTop :
          Tendsto (fun t : ℕ ↦ Real.exp (∑ k ∈ Finset.range t, Y k ω) * |⟪n, θ₀ - θ_star⟫|)
            atTop atTop :=
        (Real.tendsto_exp_atTop.comp hsum_atTop).atTop_mul_const hz₀_pos
      refine hexp_atTop.congr fun t ↦ ?_
      exact (norm_scalarProj_eq_exp_sum_of_ne_zero hn hH θ_star θ₀ hω_nz t).symm
    let f : ℕ → Ω → ℝ := fun t ω ↦
      min 1 ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖
    have hf_meas : ∀ t, AEStronglyMeasurable (f t) P := fun t ↦
      (continuous_const.min continuous_norm).comp_aestronglyMeasurable
        (aestronglyMeasurable_scalarProj hident hn hH θ_star θ₀ t)
    have hf_bound : ∀ t : ℕ, ∀ᵐ ω ∂P, ‖f t ω‖ ≤ (1 : ℝ) := fun t ↦
      Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
        exact min_le_left _ _
    have hf_ae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun t ↦ f t ω) atTop (𝓝 (1 : ℝ)) := by
      filter_upwards [hae_atTop] with ω hω
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hω.eventually_ge_atTop 1] with t ht
      exact min_eq_left ht
    have hf_int_one : Tendsto (fun t ↦ ∫ ω, f t ω ∂P) atTop (𝓝 (∫ _ : Ω, (1 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hf_meas
        (integrable_const 1) hf_bound hf_ae_tendsto
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hf_int_one
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have htail_zero :=
      (isProbabilisticallyStable_iff_measureReal_norm.mp hstab) (1 / 2) hhalf_pos
    simp only [sub_zero] at htail_zero
    have hupper : ∀ t : ℕ,
        ∫ ω, f t ω ∂P ≤
          1 / 2 + P.real {ω | 1 / 2 ≤
            ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖} := by
      intro t
      let A : Set Ω :=
        {ω | 1 / 2 ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖}
      have hA_null : NullMeasurableSet A P :=
        nullMeasurableSet_le aemeasurable_const
          (aestronglyMeasurable_scalarProj hident hn hH θ_star θ₀ t).norm.aemeasurable
      obtain ⟨B, hAB, hB_meas, hAB_ae⟩ := hA_null.exists_measurable_superset_ae_eq
      have hdom : ∀ ω : Ω, f t ω ≤ (1 / 2 : ℝ) + B.indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω
        by_cases hωB : ω ∈ B
        · rw [indicator_of_mem hωB]
          have : f t ω ≤ 1 := min_le_left _ _
          linarith
        · rw [indicator_of_notMem hωB]
          have hωA : ω ∉ A := fun hmem ↦ hωB (hAB hmem)
          have hlt : ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖ < 1 / 2 :=
            not_le.mp hωA
          have : f t ω ≤ 1 / 2 := (min_le_right _ _).trans hlt.le
          linarith
      have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      calc
        ∫ ω, f t ω ∂P
            ≤ ∫ ω, ((1 / 2 : ℝ) + B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
              integral_mono ((integrable_const (1 : ℝ)).mono' (hf_meas t) (hf_bound t))
                ((integrable_const (1 / 2 : ℝ)).add hint_ind) hdom
        _ = (∫ _ : Ω, (1 / 2 : ℝ) ∂P) + ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
              integral_add (integrable_const _) hint_ind
        _ = 1 / 2 + P.real B := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
                integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one]
        _ = 1 / 2 + P.real A := by
              rw [measureReal_congr hAB_ae.symm]
    have hlim_le : (1 : ℝ) ≤ 1 / 2 + 0 :=
      le_of_tendsto_of_tendsto hf_int_one (tendsto_const_nhds.add htail_zero)
        (Eventually.of_forall hupper)
    linarith
  · intro hμ_neg
    refine tendstoInMeasure_of_tendsto_ae
      (fun t ↦ aestronglyMeasurable_scalarProj hident hn hH θ_star θ₀ t) ?_
    filter_upwards [hSLLN, hall_nz] with ω hω_avg hω_nz
    have hsum_atBot : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, Y k ω) atTop atBot := by
      have hmul := Filter.Tendsto.neg_mul_atTop hμ_neg hω_avg tendsto_natCast_atTop_atTop
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      exact div_mul_cancel₀ _ ht0
    have hexp_zero :
        Tendsto (fun t : ℕ ↦ Real.exp (∑ k ∈ Finset.range t, Y k ω) * |⟪n, θ₀ - θ_star⟫|)
          atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hsum_atBot).mul_const |⟪n, θ₀ - θ_star⟫|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hexp_zero.congr fun t ↦ ?_
    exact (norm_scalarProj_eq_exp_sum_of_ne_zero hn hH θ_star θ₀ hω_nz t).symm

/-- **Extended rank-1 Lyapunov exponent** $\mathbb{E}[\log|1 - \lambda h_0|] \in [-\infty, \infty]$:
- equals `⊥` ($-\infty$) when `P {ω | 1 - lam * h ω = 0} > 0` (zero-step absorption),
- equals `((∫ ω, Real.log |1 - lam * h ω| ∂P : ℝ) : EReal)` when `P {ω | 1 - lam * h ω = 0} = 0`
  and `Real.log |1 - lam * h ·|` is `P`-integrable,
- equals `⊥` ($-\infty$) when `P {ω | 1 - lam * h ω = 0} = 0`, `Real.posLog |1 - lam * h ·|` is
  `P`-integrable, and `Real.log |1 - lam * h ·|` fails to be `P`-integrable
  ($\mathbb{E}[\log_-|1 - \lambda h_0|] = +\infty$),
- equals `⊤` ($+\infty$) when `P {ω | 1 - lam * h ω = 0} = 0`, `Real.posLog |1 - lam * h ·|` is
  not `P`-integrable, and `max 0 (-Real.log |1 - lam * h ·|)` is `P`-integrable
  ($\mathbb{E}[\log_+|1 - \lambda h_0|] = +\infty$),
- equals `0` in the indeterminate case where both positive and negative parts fail to be
  integrable. -/
@[expose] noncomputable def rankOneLogExpectation (P : Measure Ω) (lam : ℝ) (h : Ω → ℝ) :
    EReal := by
  classical
  exact if P {ω | 1 - lam * h ω = 0} = 0 then
    if Integrable (fun ω ↦ Real.log |1 - lam * h ω|) P then
      ((∫ ω, Real.log |1 - lam * h ω| ∂P : ℝ) : EReal)
    else if Integrable (fun ω ↦ Real.posLog |1 - lam * h ω|) P then
      ⊥
    else if Integrable (fun ω ↦ max 0 (-Real.log |1 - lam * h ω|)) P then
      ⊤
    else 0
  else ⊥

omit [InnerProductSpace ℝ E] in
/-- On non-vanishing integrable log-factors, `rankOneLogExpectation` equals the real integral
`∫ ω, Real.log |1 - lam * h ω| ∂P`. -/
lemma rankOneLogExpectation_eq_coe {P : Measure Ω} {lam : ℝ} {h : Ω → ℝ}
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - lam * h ω|) P) :
    rankOneLogExpectation P lam h = ((∫ ω, Real.log |1 - lam * h ω| ∂P : ℝ) : EReal) := by
  have hp0 : P {ω | 1 - lam * h ω = 0} = 0 := by
    simpa [ae_iff] using hnonzero
  unfold rankOneLogExpectation
  simp only [hp0, hint, ↓reduceIte]

omit [InnerProductSpace ℝ E] in
/-- When `0 < P {ω | 1 - lam * h ω = 0}`, `rankOneLogExpectation P lam h = ⊥`. -/
lemma rankOneLogExpectation_eq_bot_of_zero_pos {P : Measure Ω} {lam : ℝ} {h : Ω → ℝ}
    (hzero : 0 < P {ω | 1 - lam * h ω = 0}) :
    rankOneLogExpectation P lam h = ⊥ := by
  unfold rankOneLogExpectation
  simp only [hzero.ne', ↓reduceIte]

omit [InnerProductSpace ℝ E] in
/-- Congruence of `rankOneLogExpectation` under pointwise equality of `1 - lam * h ω`. -/
lemma rankOneLogExpectation_congr {P : Measure Ω} {lam₁ lam₂ : ℝ} {h₁ h₂ : Ω → ℝ}
    (heq : ∀ ω, 1 - lam₁ * h₁ ω = 1 - lam₂ * h₂ ω) :
    rankOneLogExpectation P lam₁ h₁ = rankOneLogExpectation P lam₂ h₂ := by
  have hset : {ω : Ω | 1 - lam₁ * h₁ ω = 0} = {ω : Ω | 1 - lam₂ * h₂ ω = 0} := by
    ext ω; simp [heq ω]
  have hlog : (fun ω ↦ Real.log |1 - lam₁ * h₁ ω|) = (fun ω ↦ Real.log |1 - lam₂ * h₂ ω|) := by
    ext ω; simp [heq ω]
  have hpos : (fun ω ↦ Real.posLog |1 - lam₁ * h₁ ω|) =
      (fun ω ↦ Real.posLog |1 - lam₂ * h₂ ω|) := by
    ext ω; simp [heq ω]
  have hneg : (fun ω ↦ max 0 (-Real.log |1 - lam₁ * h₁ ω|)) =
      (fun ω ↦ max 0 (-Real.log |1 - lam₂ * h₂ ω|)) := by
    ext ω; simp [heq ω]
  unfold rankOneLogExpectation
  rw [hset, hlog, hpos, hneg]

omit [InnerProductSpace ℝ E] in
/-- When `Real.posLog |1 - lam * h ·|` is `P`-integrable but `Real.log |1 - lam * h ·|` fails
to be `P`-integrable, `rankOneLogExpectation P lam h = ⊥`. -/
lemma rankOneLogExpectation_eq_bot_of_not_integrable {P : Measure Ω} {lam : ℝ} {h : Ω → ℝ}
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 - lam * h ω|) P)
    (hnot : ¬ Integrable (fun ω ↦ Real.log |1 - lam * h ω|) P) :
    rankOneLogExpectation P lam h = ⊥ := by
  unfold rankOneLogExpectation
  split_ifs <;> simp_all

omit [InnerProductSpace ℝ E] in
private lemma not_integrable_log_of_not_integrable_posLog {P : Measure Ω} {lam : ℝ} {h : Ω → ℝ}
    (hnot_pos : ¬ Integrable (fun ω ↦ Real.posLog |1 - lam * h ω|) P) :
    ¬ Integrable (fun ω ↦ Real.log |1 - lam * h ω|) P := by
  intro hint
  apply hnot_pos
  have h_eq : (fun ω ↦ Real.posLog |1 - lam * h ω|) =
      fun ω ↦ max 0 (Real.log |1 - lam * h ω|) := by
    ext ω; exact congrFun Real.posLog_def _
  rw [h_eq]
  refine hint.norm.mono'
    (AEStronglyMeasurable.sup aestronglyMeasurable_const hint.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

omit [InnerProductSpace ℝ E] in
/-- When `1 - lam * h ≠ 0` a.s., `Real.posLog |1 - lam * h ·|` fails to be `P`-integrable, and
`max 0 (-Real.log |1 - lam * h ·|)` is `P`-integrable, `rankOneLogExpectation P lam h = ⊤`. -/
lemma rankOneLogExpectation_eq_top_of_not_integrable_posLog {P : Measure Ω} {lam : ℝ}
    {h : Ω → ℝ}
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h ω ≠ 0)
    (hnot_pos : ¬ Integrable (fun ω ↦ Real.posLog |1 - lam * h ω|) P)
    (hint_neg : Integrable (fun ω ↦ max 0 (-Real.log |1 - lam * h ω|)) P) :
    rankOneLogExpectation P lam h = ⊤ := by
  have hp0 : P {ω | 1 - lam * h ω = 0} = 0 := by simpa [ae_iff] using hnonzero
  have hnot := not_integrable_log_of_not_integrable_posLog hnot_pos
  unfold rankOneLogExpectation
  simp only [hp0, hnot, hnot_pos, hint_neg, ↓reduceIte]

omit [InnerProductSpace ℝ E] in
/-- When `1 - lam * h ≠ 0` a.s. and `Real.posLog |1 - lam * h ·|` fails to be `P`-integrable,
`rankOneLogExpectation P lam h` never collapses to `⊥`. -/
lemma rankOneLogExpectation_ne_bot_of_not_integrable_posLog {P : Measure Ω} {lam : ℝ}
    {h : Ω → ℝ}
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h ω ≠ 0)
    (hnot_pos : ¬ Integrable (fun ω ↦ Real.posLog |1 - lam * h ω|) P) :
    rankOneLogExpectation P lam h ≠ ⊥ := by
  have hp0 : P {ω | 1 - lam * h ω = 0} = 0 := by simpa [ae_iff] using hnonzero
  have hnot := not_integrable_log_of_not_integrable_posLog hnot_pos
  unfold rankOneLogExpectation
  simp only [hp0, hnot, hnot_pos, ↓reduceIte]
  split_ifs <;> simp

private lemma rankOne_probabilisticStability_of_not_integrable_log
    {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0)
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 - lam * h 0 ω|) P)
    (hnot_int : ¬ Integrable (fun ω ↦ Real.log |1 - lam * h 0 ω|) P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    (θ_star θ₀ : E) :
    IsProbabilisticallyStable P
      (fun t ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) 0 := by
  let ψ : ℕ → ℝ → ℝ := fun M x ↦ max (Real.log |1 - lam * x|) (-(M : ℝ))
  have hψ_meas : ∀ M : ℕ, Measurable (ψ M) := fun M ↦
    (measurable_logAbsStepFactor lam).max measurable_const
  have hlog_le_posLog : ∀ y : ℝ, Real.log y ≤ Real.posLog y := fun y ↦ by
    rw [Real.posLog_def]
    exact le_max_right 0 (Real.log y)
  have hψ_bounds : ∀ (M : ℕ) (ω : Ω),
      -(M : ℝ) ≤ ψ M (h 0 ω) ∧ ψ M (h 0 ω) ≤ Real.posLog |1 - lam * h 0 ω| := by
    intro M ω
    refine ⟨le_max_right _ _, max_le (hlog_le_posLog _) ?_⟩
    exact (by linarith : -(M : ℝ) ≤ 0).trans Real.posLog_nonneg
  have hψ_int : ∀ M : ℕ, Integrable (fun ω ↦ ψ M (h 0 ω)) P := by
    intro M
    have h_ae : AEStronglyMeasurable (fun ω ↦ ψ M (h 0 ω)) P :=
      ((hψ_meas M).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
    refine Integrable.mono' (hint_pos.add (integrable_const (M : ℝ))) h_ae
      (Eventually.of_forall fun ω ↦ ?_)
    have hb := hψ_bounds M ω
    have hpos_nn : 0 ≤ Real.posLog |1 - lam * h 0 ω| := Real.posLog_nonneg
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [Pi.add_apply]
    exact ⟨by linarith, hb.2.trans (by linarith)⟩
  let g : Ω → ℝ := fun ω ↦ Real.posLog |1 - lam * h 0 ω| - Real.log |1 - lam * h 0 ω|
  let gM : ℕ → Ω → ℝ := fun M ω ↦ Real.posLog |1 - lam * h 0 ω| - ψ M (h 0 ω)
  have hg_aem : AEStronglyMeasurable g P :=
    hint_pos.aestronglyMeasurable.sub
      (((measurable_logAbsStepFactor lam).comp_aemeasurable
        (hident 0).aemeasurable_fst).aestronglyMeasurable)
  have hg_not_int : ¬ Integrable g P := by
    intro hg_int
    apply hnot_int
    have heq : (fun ω ↦ Real.log |1 - lam * h 0 ω|) =
        fun ω ↦ Real.posLog |1 - lam * h 0 ω| - g ω := by
      ext ω; simp [g]
    rw [heq]
    exact hint_pos.sub hg_int
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ sub_nonneg.mpr (hlog_le_posLog _)
  have hg_top : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P = ⊤ := by
    by_contra hne_top
    apply hg_not_int
    refine ⟨hg_aem, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ (‖g ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (g ω) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg ω)]
    rw [heq]
    exact lt_top_iff_ne_top.mpr hne_top
  have hgM_mono : ∀ ω, Monotone fun M : ℕ ↦ ENNReal.ofReal (gM M ω) := by
    intro ω m n hmn
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)
    exact max_le_max_left _ (neg_le_neg (Nat.cast_le.mpr hmn))
  have hgM_tend : ∀ ω, Tendsto (fun M : ℕ ↦ ENNReal.ofReal (gM M ω)) atTop
      (𝓝 (ENNReal.ofReal (g ω))) := by
    intro ω
    have hpt : ∀ᶠ M : ℕ in atTop, gM M ω = g ω := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-Real.log |1 - lam * h 0 ω|)
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have hle : -(M : ℝ) ≤ Real.log |1 - lam * h 0 ω| := by
        have h1 : (M₀ : ℝ) ≤ M := Nat.cast_le.mpr hM
        linarith
      simp only [gM, g, ψ]
      rw [max_eq_left hle]
    exact tendsto_const_nhds.congr' (hpt.mono fun M h ↦ by simp [h])
  have hlint_tend : Tendsto (fun M : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (gM M ω) ∂P) atTop (𝓝 ⊤) := by
    rw [← hg_top]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun M ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hint_pos.aestronglyMeasurable.sub (hψ_int M).aestronglyMeasurable).aemeasurable)
      (Eventually.of_forall hgM_mono) (Eventually.of_forall hgM_tend)
  have hM_exists : ∃ M : ℕ, ∫ ω, ψ M (h 0 ω) ∂P < -1 := by
    let C : ℝ := (∫ ω, Real.posLog |1 - lam * h 0 ω| ∂P) + 1
    have hlt_ev : ∀ᶠ M : ℕ in atTop, ENNReal.ofReal C < ∫⁻ ω, ENNReal.ofReal (gM M ω) ∂P :=
      hlint_tend.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)
    obtain ⟨M, hM⟩ := hlt_ev.exists
    refine ⟨M, ?_⟩
    have hgM_int : Integrable (gM M) P := hint_pos.sub (hψ_int M)
    have hgM_nn : ∀ ω, 0 ≤ gM M ω := fun ω ↦ sub_nonneg.mpr (hψ_bounds M ω).2
    rw [← ofReal_integral_eq_lintegral_ofReal hgM_int (Eventually.of_forall hgM_nn)] at hM
    have hpos : 0 < ∫ ω, gM M ω ∂P := ENNReal.ofReal_pos.mp (bot_le.trans_lt hM)
    rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hM
    have hsub_eq : ∫ ω, gM M ω ∂P =
        (∫ ω, Real.posLog |1 - lam * h 0 ω| ∂P) - ∫ ω, ψ M (h 0 ω) ∂P :=
      integral_sub hint_pos (hψ_int M)
    linarith
  rcases hM_exists with ⟨M, hμ_neg⟩
  let Y : ℕ → Ω → ℝ := fun t ω ↦ ψ M (h t ω)
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun i j hij ↦
    (hindep.indepFun hij).comp (hψ_meas M) (hψ_meas M)
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t ↦
    (hident t).comp (hψ_meas M)
  have hSLLN : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (∑ k ∈ Finset.range t, Y k ω) / t) atTop
      (𝓝 (∫ ω', Y 0 ω' ∂P)) :=
    strong_law_ae_real Y (hψ_int M) hY_indep hY_ident
  have hall_nz : ∀ᵐ ω ∂P, ∀ t : ℕ, 1 - lam * h t ω ≠ 0 :=
    ae_all_stepFactor_ne_zero hident hnonzero
  refine tendstoInMeasure_of_tendsto_ae
    (fun t ↦ aestronglyMeasurable_scalarProj hident hn hH θ_star θ₀ t) ?_
  filter_upwards [hSLLN, hall_nz] with ω hω_avg hω_nz
  have hμ_lt : (∫ ω', Y 0 ω' ∂P) < 0 := by linarith
  have hsum_atBot : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, Y k ω) atTop atBot := by
    have hmul := Filter.Tendsto.neg_mul_atTop hμ_lt hω_avg tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht.ne')
  have hexp_zero :
      Tendsto (fun t : ℕ ↦ Real.exp (∑ k ∈ Finset.range t, Y k ω) * |⟪n, θ₀ - θ_star⟫|)
        atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsum_atBot).mul_const |⟪n, θ₀ - θ_star⟫|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hexp_zero
  rw [norm_scalarProj_eq_exp_sum_of_ne_zero hn hH θ_star θ₀ hω_nz t]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  exact Finset.sum_le_sum fun k _ ↦ le_max_left _ _

/-- **Theorem 1 (Generalized, absorbing zero-step factors and $-\infty$ log-integrals)**:
for i.i.d. rank-1 step Hessians $\hat{H}_t = h_t n n^\top$ with $\|n\| = 1$, integrable positive
log-part $\log_+|1 - \lambda h_0| \in L^1(\mathbb{P})$, nonzero initial projection
$\langle n, \theta_0 - \theta^* \rangle \neq 0$, and nonzero extended Lyapunov exponent
`rankOneLogExpectation P lam (h 0) ≠ 0`, the projected iterate $\langle n, \theta_t - \theta^*
\rangle$ converges to $0$ in probability if and only if `rankOneLogExpectation P lam (h 0) < 0`. -/
theorem rankOne_probabilisticStability_iff_extended
    {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 - lam * h 0 ω|) P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    {θ_star θ₀ : E} (hz₀ : ⟪n, θ₀ - θ_star⟫ ≠ 0)
    (hmean_ne : rankOneLogExpectation P lam (h 0) ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) 0 ↔
      rankOneLogExpectation P lam (h 0) < 0 := by
  by_cases hzero : P {ω | 1 - lam * h 0 ω = 0} = 0
  · have hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0 := by
      simpa [ae_iff] using hzero
    by_cases hint : Integrable (fun ω ↦ Real.log |1 - lam * h 0 ω|) P
    · rw [rankOneLogExpectation_eq_coe hnonzero hint] at hmean_ne ⊢
      have hne_real : ∫ ω, Real.log |1 - lam * h 0 ω| ∂P ≠ 0 := by
        intro h0; apply hmean_ne; simp only [h0, EReal.coe_zero]
      rw [rankOne_probabilisticStability_iff hindep hident hnonzero hint hn hH hz₀ hne_real]
      exact ⟨fun h ↦ EReal.coe_lt_coe_iff.mpr h, fun h ↦ EReal.coe_lt_coe_iff.mp h⟩
    · rw [rankOneLogExpectation_eq_bot_of_not_integrable hint_pos hint]
      exact ⟨fun _ ↦ EReal.bot_lt_coe 0, fun _ ↦
        rankOne_probabilisticStability_of_not_integrable_log hindep hident hnonzero hint_pos hint
          hn hH θ_star θ₀⟩
  · have hzero_pos : 0 < P {ω | 1 - lam * h 0 ω = 0} := pos_iff_ne_zero.mpr hzero
    rw [rankOneLogExpectation_eq_bot_of_zero_pos hzero_pos]
    exact ⟨fun _ ↦ EReal.bot_lt_coe 0, fun _ ↦
      rankOne_probabilisticStability_of_zero_step_pos hindep hident hn hH hzero_pos θ_star θ₀⟩

/-- **Boundary sharpness at the zero-Lyapunov threshold**: when `1 - λ h_0 ≠ 0` a.s.,
`⟪n, θ_0 - θ_star⟫ ≠ 0`, and `Y_t = log|1 - λ h_t|` is i.i.d. symmetric (`IdentDistrib Y_0 (-Y_0)
P P`, so $\mathbb{E}[Y_0] = 0$ when integrable), the partial sums satisfy
`P.real {ω | 0 ≤ ∑ k ∈ Finset.range t, Y_k(ω)} ≥ 1 / 2` for every `t : ℕ`, so the rank-1
projected iterate is **not** probabilistically stable at `0`. -/
theorem not_rankOne_probabilisticStability_of_symm_mean_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0)
    (hsymm : IdentDistrib (fun ω ↦ Real.log |1 - lam * h 0 ω|)
      (fun ω ↦ -Real.log |1 - lam * h 0 ω|) P P)
    {n : E} (hn : ‖n‖ = 1) {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hH : ∀ t ω, H_hat t ω = rankOneOp n (h t ω))
    {θ_star θ₀ : E} (hz₀ : ⟪n, θ₀ - θ_star⟫ ≠ 0) :
    ¬ IsProbabilisticallyStable P
        (fun t ω ↦ ⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫) 0 := by
  intro hstab
  let φ : ℝ → ℝ := fun x ↦ Real.log |1 - lam * x|
  have hφ : Measurable φ := measurable_logAbsStepFactor lam
  let Y : ℕ → Ω → ℝ := fun t ω ↦ Real.log |1 - lam * h t ω|
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t ↦ (hident t).comp hφ
  have hY_meas : ∀ t, AEMeasurable (Y t) P := fun t ↦ (hY_ident t).aemeasurable_fst
  have hall_nz : ∀ᵐ ω ∂P, ∀ t : ℕ, 1 - lam * h t ω ≠ 0 :=
    ae_all_stepFactor_ne_zero hident hnonzero
  have hS_symm : ∀ t : ℕ,
      IdentDistrib (fun ω ↦ ∑ k ∈ Finset.range t, Y k ω)
        (fun ω ↦ -(∑ k ∈ Finset.range t, Y k ω)) P P := by
    intro t
    have hmap_pos :
        P.map (fun ω (i : Fin t) ↦ Y i ω) = Measure.pi (fun i : Fin t ↦ P.map (Y i)) :=
      (hY_indep.precomp Fin.val_injective).map_fun_eq_pi_map fun i ↦ hY_meas i
    have hneg_indep : iIndepFun (fun k ω ↦ -Y k ω) P :=
      hY_indep.comp (fun _ ↦ (-·)) (fun _ ↦ measurable_neg)
    have hmap_neg :
        P.map (fun ω (i : Fin t) ↦ -Y i ω) =
          Measure.pi (fun i : Fin t ↦ P.map (fun ω ↦ -Y i ω)) :=
      (hneg_indep.precomp Fin.val_injective).map_fun_eq_pi_map fun i ↦ (hY_meas i).neg
    have hpi_eq :
        Measure.pi (fun i : Fin t ↦ P.map (Y i)) =
          Measure.pi (fun i : Fin t ↦ P.map (fun ω ↦ -Y i ω)) := by
      congr 1
      ext i : 1
      have hi_symm : IdentDistrib (Y i) (fun ω ↦ -Y i ω) P P :=
        (hY_ident i).trans (hsymm.trans (hY_ident i).neg.symm)
      exact hi_symm.map_eq
    have hvec_ident :
        IdentDistrib (fun ω (i : Fin t) ↦ Y i ω) (fun ω (i : Fin t) ↦ -Y i ω) P P :=
      { aemeasurable_fst := .of_eval fun i ↦ hY_meas i
        aemeasurable_snd := .of_eval fun i ↦ (hY_meas i).neg
        map_eq := by rw [hmap_pos, hmap_neg, hpi_eq] }
    have hsum_meas : Measurable (fun v : Fin t → ℝ ↦ ∑ i : Fin t, v i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have h1 : (fun ω ↦ ∑ k ∈ Finset.range t, Y k ω) =
        (fun v : Fin t → ℝ ↦ ∑ i : Fin t, v i) ∘ (fun ω (i : Fin t) ↦ Y i ω) := by
      ext ω
      simp only [Function.comp_apply]
      exact (Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) t).symm
    have h2 : (fun ω ↦ -(∑ k ∈ Finset.range t, Y k ω)) =
        (fun v : Fin t → ℝ ↦ ∑ i : Fin t, v i) ∘ (fun ω (i : Fin t) ↦ -Y i ω) := by
      ext ω
      simp only [Function.comp_apply, Finset.sum_neg_distrib, neg_inj]
      exact (Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) t).symm
    rw [h1, h2]
    exact hvec_ident.comp hsum_meas
  let ε : ℝ := |⟪n, θ₀ - θ_star⟫|
  have hε : 0 < ε := abs_pos.mpr hz₀
  have htail_zero := (isProbabilisticallyStable_iff_measureReal_norm.mp hstab) ε hε
  simp only [sub_zero] at htail_zero
  let E_nz : Set Ω := {ω | ∀ k : ℕ, 1 - lam * h k ω ≠ 0}
  have hEnz_compl : P E_nzᶜ = 0 := ae_iff.mp hall_nz
  have hlower : ∀ t : ℕ,
      1 / 2 ≤ P.real {ω | ε ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖} := by
    intro t
    let S_pos : Set Ω := {ω | 0 ≤ ∑ k ∈ Finset.range t, Y k ω}
    let S_neg : Set Ω := {ω | 0 ≤ -(∑ k ∈ Finset.range t, Y k ω)}
    have huniv : S_pos ∪ S_neg = Set.univ := by
      ext ω
      simp only [S_pos, S_neg, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases le_total 0 (∑ k ∈ Finset.range t, Y k ω) with h | h
      · exact Or.inl h
      · exact Or.inr (neg_nonneg.mpr h)
    have hmeas_eq : P.real S_pos = P.real S_neg := by
      simp only [Measure.real, S_pos, S_neg]
      congr 1
      exact (hS_symm t).measure_mem_eq measurableSet_Ici
    have hhalf : 1 / 2 ≤ P.real S_pos := by
      have h1 : P.real Set.univ ≤ P.real S_pos + P.real S_neg := by
        rw [← huniv]
        exact measureReal_union_le S_pos S_neg
      rw [probReal_univ, hmeas_eq] at h1
      linarith
    have hsub_union :
        S_pos ⊆
          {ω | ε ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖} ∪ E_nzᶜ := by
      intro ω hω_pos
      by_cases hω_nz : ω ∈ E_nz
      · left
        rw [mem_ofPred_eq, norm_scalarProj_eq_exp_sum_of_ne_zero hn hH θ_star θ₀ hω_nz t]
        have hexp_ge : 1 ≤ Real.exp (∑ k ∈ Finset.range t, Y k ω) :=
          Real.one_le_exp hω_pos
        calc
          ε = 1 * ε := (one_mul ε).symm
          _ ≤ Real.exp (∑ k ∈ Finset.range t, Y k ω) * ε :=
                mul_le_mul_of_nonneg_right hexp_ge hε.le
      · exact Or.inr hω_nz
    have hmono :
        P.real S_pos ≤
          P.real {ω | ε ≤ ‖⟪n, linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star⟫‖} := by
      have hu := (measureReal_mono (μ := P) hsub_union).trans (measureReal_union_le _ _)
      have hzero_real : P.real E_nzᶜ = 0 := by simp [Measure.real, hEnz_compl]
      linarith
    exact hhalf.trans hmono
  have hlim_ge : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto' htail_zero hlower
  linarith

end RankOneLyapunovTheorem

/-! ### 3. Second-Order SNR Learning-Rate Threshold (Eq. (7)) -/

section SecondOrderSNRThreshold

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma continuousOn_log_one_sub {a b : ℝ} (hb : b < 1) :
    ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Icc a b) := by
  refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
  intro t ht
  simp only [mem_Icc] at ht
  change 1 - t ≠ 0
  linarith

private lemma scalar_log_secondOrder_bound_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ (2 / 3) * u ^ 3 := by
  rw [abs_le]
  constructor
  · let φ : ℝ → ℝ := fun t ↦ (2 / 3) * t ^ 3 + (Real.log (1 - t) + t + t ^ 2 / 2)
    have hcont : ContinuousOn φ (Icc 0 (1 / 2)) :=
      ((continuous_const.mul (continuous_pow 3)).continuousOn).add
        (((continuousOn_log_one_sub (by norm_num)).add continuous_id.continuousOn).add
          ((continuous_pow 2).div_const 2).continuousOn)
    have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)),
        HasDerivAt φ (t ^ 2 * (1 - 2 * t) / (1 - t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (2 / 3) * x ^ 3) ((2 / 3) * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 3 t).const_mul (2 / 3)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log ht1
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t) / 2) t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      refine ((hd1.add ((hd2.add (hasDerivAt_id t)).add hd3)).congr_deriv ?_)
      field_simp [ht1]
      ring
    have hmono : MonotoneOn φ (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have hnum : 0 ≤ t ^ 2 * (1 - 2 * t) :=
        mul_nonneg (sq_nonneg t) (by linarith [ht.2])
      have hden : 0 < 1 - t := by linarith [ht.2]
      exact div_nonneg hnum hden.le
    have h0 : φ 0 ≤ φ u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.log_one, add_zero, zero_div] at h0
    linarith
  · let ψ : ℝ → ℝ := fun t ↦ (2 / 3) * t ^ 3 - (Real.log (1 - t) + t + t ^ 2 / 2)
    have hcont : ContinuousOn ψ (Icc 0 (1 / 2)) :=
      ((continuous_const.mul (continuous_pow 3)).continuousOn).sub
        (((continuousOn_log_one_sub (by norm_num)).add continuous_id.continuousOn).add
          ((continuous_pow 2).div_const 2).continuousOn)
    have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)),
        HasDerivAt ψ (2 * t ^ 2 + t ^ 2 / (1 - t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (2 / 3) * x ^ 3) ((2 / 3) * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 3 t).const_mul (2 / 3)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log ht1
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t) / 2) t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      refine ((hd1.sub ((hd2.add (hasDerivAt_id t)).add hd3)).congr_deriv ?_)
      field_simp [ht1]
      ring
    have hmono : MonotoneOn ψ (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      exact add_nonneg (mul_nonneg zero_le_two (sq_nonneg t))
        (div_nonneg (sq_nonneg t) (by linarith [ht.2]))
    have h0 : ψ 0 ≤ ψ u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.log_one, add_zero, zero_div] at h0
    linarith

private lemma scalar_log_secondOrder_bound_nonpos {u : ℝ} (hu0 : -(1 / 2) ≤ u) (hu1 : u ≤ 0) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ (2 / 3) * (-u) ^ 3 := by
  rw [abs_le]
  constructor
  · let φ : ℝ → ℝ := fun t ↦ -(2 / 3) * t ^ 3 + (Real.log (1 - t) + t + t ^ 2 / 2)
    have hcont : ContinuousOn φ (Icc (-(1 / 2)) 0) :=
      ((continuous_const.mul (continuous_pow 3)).continuousOn).add
        (((continuousOn_log_one_sub (by norm_num)).add continuous_id.continuousOn).add
          ((continuous_pow 2).div_const 2).continuousOn)
    have hderiv : ∀ t ∈ interior (Icc (-(1 / 2 : ℝ)) 0),
        HasDerivAt φ (-2 * t ^ 2 - t ^ 2 / (1 - t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(2 / 3) * x ^ 3) (-(2 / 3) * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 3 t).const_mul (-(2 / 3))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log ht1
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t) / 2) t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      refine ((hd1.add ((hd2.add (hasDerivAt_id t)).add hd3)).congr_deriv ?_)
      field_simp [ht1]
      ring
    have hanti : AntitoneOn φ (Icc (-(1 / 2)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0) hcont
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have h1 : -2 * t ^ 2 ≤ 0 := by nlinarith [sq_nonneg t]
      have h2 : 0 ≤ t ^ 2 / (1 - t) := div_nonneg (sq_nonneg t) (by linarith [ht.2])
      linarith
    have h0 : φ 0 ≤ φ u := hanti ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.log_one, add_zero, zero_div] at h0
    have hcube : -(2 / 3) * u ^ 3 = (2 / 3) * (-u) ^ 3 := by ring
    linarith
  · let ψ : ℝ → ℝ := fun t ↦ -(2 / 3) * t ^ 3 - (Real.log (1 - t) + t + t ^ 2 / 2)
    have hcont : ContinuousOn ψ (Icc (-(1 / 2)) 0) :=
      ((continuous_const.mul (continuous_pow 3)).continuousOn).sub
        (((continuousOn_log_one_sub (by norm_num)).add continuous_id.continuousOn).add
          ((continuous_pow 2).div_const 2).continuousOn)
    have hderiv : ∀ t ∈ interior (Icc (-(1 / 2 : ℝ)) 0),
        HasDerivAt ψ (t ^ 2 * (2 * t - 1) / (1 - t)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(2 / 3) * x ^ 3) (-(2 / 3) * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 3 t).const_mul (-(2 / 3))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log ht1
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t) / 2) t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      refine ((hd1.sub ((hd2.add (hasDerivAt_id t)).add hd3)).congr_deriv ?_)
      field_simp [ht1]
      ring
    have hanti : AntitoneOn ψ (Icc (-(1 / 2)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0) hcont
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have hnum : t ^ 2 * (2 * t - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith [ht.2])
      have hden : 0 < 1 - t := by linarith [ht.2]
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have h0 : ψ 0 ≤ ψ u := hanti ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.log_one, add_zero, zero_div] at h0
    have hcube : -(2 / 3) * u ^ 3 = (2 / 3) * (-u) ^ 3 := by ring
    linarith

private lemma scalar_log_secondOrder_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ (2 / 3) * |u| ^ 3 := by
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢
    exact scalar_log_secondOrder_bound_nonneg hu0 hu
  · rw [abs_of_nonpos hu0] at hu ⊢
    exact scalar_log_secondOrder_bound_nonpos (by linarith) hu0

/-- **Second-order SNR learning-rate threshold (Eq. (7))**:
for $\lambda > 0$ and $\mathbb{E}[h^2] > 0$, the second-order expansion of the Lyapunov exponent is
strictly negative if and only if $\lambda > 2(-\mathbb{E}[h])/\mathbb{E}[h^2]$. -/
theorem secondOrderExpansion_neg_iff {P : Measure Ω} {h : Ω → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hh2 : 0 < ∫ ω, h ω ^ 2 ∂P) :
    -lam * (∫ ω, h ω ∂P) - (1 / 2) * lam ^ 2 * (∫ ω, h ω ^ 2 ∂P) < 0 ↔
      2 * (-(∫ ω, h ω ∂P)) / (∫ ω, h ω ^ 2 ∂P) < lam := by
  rw [div_lt_iff₀ hh2]
  constructor
  · intro hlt
    have h1 : 0 < lam * ((∫ ω, h ω ∂P) + (1 / 2) * lam * (∫ ω, h ω ^ 2 ∂P)) := by linarith
    have h2 : 0 < (∫ ω, h ω ∂P) + (1 / 2) * lam * (∫ ω, h ω ^ 2 ∂P) :=
      (mul_pos_iff_of_pos_left hlam).mp h1
    linarith
  · intro hlt
    have h1 : 0 < (∫ ω, h ω ∂P) + (1 / 2) * lam * (∫ ω, h ω ^ 2 ∂P) := by linarith
    have h2 : 0 < lam * ((∫ ω, h ω ∂P) + (1 / 2) * lam * (∫ ω, h ω ^ 2 ∂P)) :=
      mul_pos hlam h1
    linarith

/-- **Strict saddle attractiveness threshold positivity (Eq. (7))**: whenever $\mathbb{E}[h] < 0$
(a strict saddle direction in expectation) and $\mathbb{E}[h^2] > 0$, the critical SNR learning
rate $2(-\mathbb{E}[h])/\mathbb{E}[h^2]$ is strictly positive. -/
theorem secondOrderThreshold_pos_of_neg_mean {P : Measure Ω} {h : Ω → ℝ}
    (hh1 : ∫ ω, h ω ∂P < 0) (hh2 : 0 < ∫ ω, h ω ^ 2 ∂P) :
    0 < 2 * (-(∫ ω, h ω ∂P)) / (∫ ω, h ω ^ 2 ∂P) :=
  div_pos (mul_pos two_pos (neg_pos.mpr hh1)) hh2

/-- **Explicit $O(\lambda^3)$ remainder bound for the expected log-modulus**: when
`AEStronglyMeasurable h P`, $|h(\omega)| \le M$ for `P`-a.e. `ω` (`0 ≤ M`), and $|\lambda| M \le
1/2$, we have
$$\bigl|\mathbb{E}[\log|1 - \lambda h|] + \lambda\mathbb{E}[h] + \tfrac{1}{2}\lambda^2
\mathbb{E}[h^2]\bigr| \le \frac{2}{3}(|\lambda| M)^3.$$ -/
theorem abs_integral_log_abs_one_sub_add_secondOrder_le
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → ℝ}
    (hh_meas : AEStronglyMeasurable h P)
    {M lam : ℝ} (hM_nonneg : 0 ≤ M)
    (hh_bound : ∀ᵐ ω ∂P, |h ω| ≤ M)
    (hlamM : |lam| * M ≤ 1 / 2) :
    |(∫ ω, Real.log |1 - lam * h ω| ∂P) + lam * (∫ ω, h ω ∂P) +
        (1 / 2) * lam ^ 2 * (∫ ω, h ω ^ 2 ∂P)| ≤
      (2 / 3) * (|lam| * M) ^ 3 := by
  have hint_h : Integrable h P := by
    refine (integrable_const M).mono' hh_meas ?_
    filter_upwards [hh_bound] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hint_h2 : Integrable (fun ω ↦ h ω ^ 2) P := by
    refine (integrable_const (M ^ 2)).mono' (hh_meas.pow 2) ?_
    filter_upwards [hh_bound] with ω hω
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nonneg])
  have hint_log : Integrable (fun ω ↦ Real.log |1 - lam * h ω|) P := by
    refine (integrable_const (Real.log 2)).mono'
      (((measurable_logAbsStepFactor lam).comp_aemeasurable
        hh_meas.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hh_bound] with ω hω
    have hu : |lam * h ω| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg lam)).trans hlamM
    have hlow : (1 : ℝ) / 2 ≤ |1 - lam * h ω| := by
      have h1 : 1 / 2 ≤ 1 - lam * h ω := by linarith [(abs_le.mp hu).2]
      exact h1.trans (le_abs_self _)
    have hhigh : |1 - lam * h ω| ≤ 2 := by
      have h1 : 1 - lam * h ω ≤ 2 := by linarith [(abs_le.mp hu).1]
      have h2 : -(1 - lam * h ω) ≤ 2 := by linarith [(abs_le.mp hu).2]
      exact abs_le.mpr ⟨by linarith, h1⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) hlow
      have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    · exact Real.log_le_log (by linarith) hhigh
  have hlin :
      (∫ ω, Real.log |1 - lam * h ω| ∂P) + lam * (∫ ω, h ω ∂P) +
          (1 / 2) * lam ^ 2 * (∫ ω, h ω ^ 2 ∂P) =
        ∫ ω, (Real.log |1 - lam * h ω| + lam * h ω + (1 / 2) * lam ^ 2 * h ω ^ 2) ∂P := by
    have h12 :
        (∫ ω, Real.log |1 - lam * h ω| ∂P) + lam * (∫ ω, h ω ∂P) =
          ∫ ω, (Real.log |1 - lam * h ω| + lam * h ω) ∂P := by
      rw [← integral_const_mul lam h]
      exact (integral_add hint_log (hint_h.const_mul lam)).symm
    rw [h12, ← integral_const_mul ((1 / 2) * lam ^ 2) (fun ω ↦ h ω ^ 2)]
    exact (integral_add (hint_log.add (hint_h.const_mul lam))
      (hint_h2.const_mul ((1 / 2) * lam ^ 2))).symm
  rw [hlin, ← Real.norm_eq_abs]
  have hae_rem : ∀ᵐ ω ∂P,
      ‖Real.log |1 - lam * h ω| + lam * h ω + (1 / 2) * lam ^ 2 * h ω ^ 2‖ ≤
        (2 / 3) * (|lam| * M) ^ 3 := by
    filter_upwards [hh_bound] with ω hω
    have hu_le : |lam * h ω| ≤ |lam| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg lam)
    have hu_half : |lam * h ω| ≤ 1 / 2 := hu_le.trans hlamM
    have hpos : 0 < 1 - lam * h ω := by linarith [(abs_le.mp hu_half).2]
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    have hrem := scalar_log_secondOrder_bound hu_half
    have hcube : |lam * h ω| ^ 3 ≤ (|lam| * M) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_le 3
    have halg :
        Real.log (1 - lam * h ω) + lam * h ω + (1 / 2) * lam ^ 2 * h ω ^ 2 =
          Real.log (1 - lam * h ω) + lam * h ω + (lam * h ω) ^ 2 / 2 := by ring
    rw [halg]
    exact hrem.trans (mul_le_mul_of_nonneg_left hcube (by norm_num))
  calc
    ‖∫ ω, (Real.log |1 - lam * h ω| + lam * h ω + (1 / 2) * lam ^ 2 * h ω ^ 2) ∂P‖
        ≤ (2 / 3) * (|lam| * M) ^ 3 * P.real univ :=
          norm_integral_le_of_norm_le_const hae_rem
    _ = (2 / 3) * (|lam| * M) ^ 3 := by
          rw [probReal_univ, mul_one]

end SecondOrderSNRThreshold

/-! ### 4. Erratum Counterexample and Unconditional Strict-Saddle Witness -/

section ErrataAndWitnesses

/-- **Erratum counterexample (`version5_arxiv.tex`, Appendix B.1, line 709)**: the piecewise limit
formula writes $\lim_{t \to \infty} \mathbb{P}(|n^\top w_t| < \epsilon) = 0$ if $m > 1$ instead
of $m > 0$. Taking $E = \mathbb{R}$, $n = 1$, $\lambda = 1$, constant step Hessian
$h_t(\omega) = -1$, $\theta^* = 0$, and $\theta_0 = 1$ yields Lyapunov exponent
$\mathbb{E}[\log|1 - \lambda h_0|] = \log 2 \in (0, 1)$, yet the process is not
probabilistically stable and $\mathbb{P}(|\langle n, \theta_t - \theta^* \rangle| < \varepsilon)
= 0 \to 0$ for every $\varepsilon > 0$. -/
theorem errata_rankOne_m_between_zero_and_one_counterexample :
    let h : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ -1
    (0 < ∫ ω, Real.log |1 - (1 : ℝ) * h 0 ω| ∂bernoulliProductMeasure ∧
      ∫ ω, Real.log |1 - (1 : ℝ) * h 0 ω| ∂bernoulliProductMeasure < 1) ∧
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ ⟪(1 : ℝ), linearizedSGDIterate 1
        (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫) 0 ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t ↦ bernoulliProductMeasure.real
        {ω | |⟪(1 : ℝ), linearizedSGDIterate 1
          (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫| < ε})
        atTop (𝓝 0) := by
  intro h
  have hproj : ∀ t ω,
      ⟪(1 : ℝ), linearizedSGDIterate 1
        (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫ = (2 : ℝ) ^ t := by
    intro t ω
    rw [inner_linearizedSGDIterate_rankOne 1 h (by norm_num : ‖(1 : ℝ)‖ = 1)
      (fun _ _ ↦ rfl) 0 1 t ω]
    simp [h]
    norm_num
  have hint_eq :
      (∫ ω, Real.log |1 - (1 : ℝ) * h 0 ω| ∂bernoulliProductMeasure) = Real.log 2 := by
    have hfun : (fun ω : ℕ → Bool ↦ Real.log |1 - (1 : ℝ) * h 0 ω|) = fun _ ↦ Real.log 2 := by
      ext ω
      simp only [h]
      norm_num
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  refine ⟨⟨hint_eq ▸ hlog_pos, hint_eq ▸ hlog_lt_one⟩, ?_, ?_⟩
  · intro hstab
    rw [isProbabilisticallyStable_iff_measureReal_norm] at hstab
    have h1 := hstab 1 zero_lt_one
    have heq :
        (fun t : ℕ ↦ bernoulliProductMeasure.real
          {ω | 1 ≤ ‖⟪(1 : ℝ), linearizedSGDIterate 1
            (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫ - 0‖}) =
          fun _ ↦ (1 : ℝ) := by
      ext t
      have hset :
          {ω : ℕ → Bool | 1 ≤ ‖⟪(1 : ℝ), linearizedSGDIterate 1
            (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫ - 0‖} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        rw [sub_zero, hproj t ω, Real.norm_eq_abs, abs_of_pos (pow_pos zero_lt_two t)]
        exact one_le_pow₀ one_le_two
      rw [hset, probReal_univ]
    rw [heq] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  · intro ε _hε
    have htend_atTop : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend_atTop.eventually_ge_atTop ε] with t ht
    have hset :
        {ω : ℕ → Bool | |⟪(1 : ℝ), linearizedSGDIterate 1
          (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫| < ε} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [hproj t ω, abs_of_pos (pow_pos zero_lt_two t)]
      exact ht
    rw [hset, measureReal_empty]

/-- **Sharpness counterexample (`version5_arxiv.tex`, Theorem 1, lines 227–232)**:
if the initial projection vanishes ($\langle n, \theta_0 - \theta^* \rangle = 0$), then
$\langle n, \theta_t - \theta^* \rangle \equiv 0$ is probabilistically stable even when
$\mathbb{E}[\log|1 - \lambda h_0|] = \log 2 > 0$. -/
theorem errata_rankOne_zero_proj_counterexample :
    let h : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ -1
    (0 < ∫ ω, Real.log |1 - (1 : ℝ) * h 0 ω| ∂bernoulliProductMeasure) ∧
    (⟪(1 : ℝ), (0 : ℝ) - 0⟫ = 0) ∧
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ ⟪(1 : ℝ), linearizedSGDIterate 1
        (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 0 t ω - 0⟫) 0 := by
  intro h
  have hint_eq :
      (∫ ω, Real.log |1 - (1 : ℝ) * h 0 ω| ∂bernoulliProductMeasure) = Real.log 2 := by
    have hfun : (fun ω : ℕ → Bool ↦ Real.log |1 - (1 : ℝ) * h 0 ω|) = fun _ ↦ Real.log 2 := by
      ext ω; simp only [h]; norm_num
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hint_eq ▸ Real.log_pos (by norm_num), by simp, ?_⟩
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  have heq : (fun t : ℕ ↦ bernoulliProductMeasure
      {ω | ε ≤ ‖⟪(1 : ℝ), linearizedSGDIterate 1
        (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 0 t ω - 0⟫ - 0‖}) = fun _ ↦ 0 := by
    ext t
    have hset : {ω : ℕ → Bool | ε ≤ ‖⟪(1 : ℝ), linearizedSGDIterate 1
        (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 0 t ω - 0⟫ - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [inner_linearizedSGDIterate_rankOne 1 h (by norm_num : ‖(1 : ℝ)‖ = 1)
        (fun _ _ ↦ rfl) 0 0 t ω]
      simpa using hε
    rw [hset, measure_empty]
  rw [heq]
  exact tendsto_const_nhds

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1
(`rankOne_probabilisticStability_iff`)**: on $E = \mathbb{R}$, $n = 1$, $\lambda = 1/2$,
$\theta^* = 0$, $\theta_0 = 1$, and i.i.d. Bernoulli step Hessians $h_t(\omega) \in \{1, -3/2\}$
under `bernoulliProductMeasure`, the expected Hessian $\mathbb{E}[h_0] = -1/4 < 0$ is a strict
saddle while the expected log-modulus $\mathbb{E}[\log|1 - \lambda h_0|] = \tfrac{1}{2}\log(7/8)
< 0$ yields probabilistic stability at $0$. -/
theorem exists_rankOne_strictSaddle_probabilisticallyStable :
    let h : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦ if ω t then (1 : ℝ) else (-3 / 2)
    iIndepFun h bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (h t) (h 0) bernoulliProductMeasure bernoulliProductMeasure) ∧
      (∀ᵐ ω ∂bernoulliProductMeasure, 1 - (1 / 2 : ℝ) * h 0 ω ≠ 0) ∧
      Integrable (fun ω ↦ Real.log |1 - (1 / 2 : ℝ) * h 0 ω|) bernoulliProductMeasure ∧
      (∫ ω, h 0 ω ∂bernoulliProductMeasure < 0) ∧
      (∫ ω, Real.log |1 - (1 / 2 : ℝ) * h 0 ω| ∂bernoulliProductMeasure < 0) ∧
      IsProbabilisticallyStable bernoulliProductMeasure
        (fun t ω ↦ ⟪(1 : ℝ), linearizedSGDIterate (1 / 2)
          (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫) 0 := by
  intro h
  let g : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else (-3 / 2)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hindep : iIndepFun h bernoulliProductMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ g)
      fun _ ↦ hg_meas
  have hmp : ∀ t : ℕ,
      MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
    fun t ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
  have hident : ∀ t, IdentDistrib (h t) (h 0) bernoulliProductMeasure bernoulliProductMeasure := by
    intro t
    refine ⟨(hg_meas.comp (measurable_pi_apply t)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (g ∘ Function.eval t) bernoulliProductMeasure =
      Measure.map (g ∘ Function.eval 0) bernoulliProductMeasure
    rw [← Measure.map_map hg_meas (hmp t).measurable,
      ← Measure.map_map hg_meas (hmp 0).measurable,
      (hmp t).map_eq, (hmp 0).map_eq]
  have hnonzero : ∀ᵐ ω ∂bernoulliProductMeasure, 1 - (1 / 2 : ℝ) * h 0 ω ≠ 0 :=
    Eventually.of_forall fun ω ↦ by cases hω : ω 0 <;> simp only [h, hω] <;> norm_num
  let φ : Bool → ℝ := fun b ↦ Real.log |1 - (1 / 2 : ℝ) * g b|
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hint :
      Integrable (fun ω ↦ Real.log |1 - (1 / 2 : ℝ) * h 0 ω|) bernoulliProductMeasure := by
    refine Integrable.of_bound
      ((hφ_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable)
      (|Real.log (1 / 2)| + |Real.log (7 / 4)|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    cases hω : ω 0
    · have hval : |1 - (1 / 2 : ℝ) * h 0 ω| = 7 / 4 := by
        simp only [h, hω]
        norm_num
      rw [hval]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · have hval : |1 - (1 / 2 : ℝ) * h 0 ω| = 1 / 2 := by
        simp only [h, hω]
        norm_num
      rw [hval]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have hmean_neg : ∫ ω, h 0 ω ∂bernoulliProductMeasure < 0 := by
    change (∫ ω, g (Function.eval 0 ω) ∂bernoulliProductMeasure) < 0
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply 0) hg_meas.stronglyMeasurable,
      (hmp 0).map_eq, integral_uniformBoolMeasure]
    norm_num [g]
  have hlog_neg : ∫ ω, Real.log |1 - (1 / 2 : ℝ) * h 0 ω| ∂bernoulliProductMeasure < 0 := by
    change (∫ ω, φ (Function.eval 0 ω) ∂bernoulliProductMeasure) < 0
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply 0) hφ_meas.stronglyMeasurable,
      (hmp 0).map_eq, integral_uniformBoolMeasure]
    have htrue : φ true = Real.log (1 / 2) := by
      simp only [φ, g]
      norm_num
    have hfalse : φ false = Real.log (7 / 4) := by
      simp only [φ, g]
      norm_num
    rw [htrue, hfalse, ← Real.log_mul (by norm_num) (by norm_num)]
    have hmul : (1 / 2 : ℝ) * (7 / 4) = 7 / 8 := by norm_num
    rw [hmul]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  have hstab :
      IsProbabilisticallyStable bernoulliProductMeasure
        (fun t ω ↦ ⟪(1 : ℝ), linearizedSGDIterate (1 / 2)
          (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω')) 0 1 t ω - 0⟫) 0 :=
    (rankOne_probabilisticStability_iff hindep hident hnonzero hint
      (by norm_num : ‖(1 : ℝ)‖ = 1) (fun _ _ ↦ rfl)
      (by simp : ⟪(1 : ℝ), (1 : ℝ) - 0⟫ ≠ 0) hlog_neg.ne).mpr hlog_neg
  exact ⟨hindep, hident, hnonzero, hint, hmean_neg, hlog_neg, hstab⟩

end ErrataAndWitnesses

end Papers.arxiv_2303_13093
