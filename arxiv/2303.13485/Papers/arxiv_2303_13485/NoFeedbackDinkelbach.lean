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

public import Papers.arxiv_2303_13485.SystemModel
public import Papers.arxiv_2303_13485.IncompleteGammaErlang
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Round-Robin Threshold Curve and Dinkelbach Auxiliary Objective Without Feedback

This module formalizes the threshold characterization curve, optimal waiting threshold,
and Dinkelbach root-finding analysis for Round-Robin (RR) scheduling without erasure status
feedback from Section 5 (equations (72)–(85), (102)–(108)) of Banawan, Arafa, and Seddik
(`arXiv:2303.13485v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13485.rrThresholdCurve`: Round-Robin threshold characterization curve
  $\tilde{G}_{\boldsymbol{\theta},\boldsymbol{\sigma}^2,\epsilon}(x)$ (eq. (74)), together
  with continuity, strict monotonicity on $[0, \infty)$, convergence to the stationary variance
  sum, and zero-erasure specialization.
* `Papers.arxiv_2303_13485.rrConstraintThreshold`,
  `Papers.arxiv_2303_13485.rrOptimalThreshold`, and
  `Papers.arxiv_2303_13485.rrThresholdPolicy`: optimal RR waiting threshold
  $\tau^*_{\mathrm{RR}}$ (eq. (73)), its independence from $\epsilon$, vanishing when
  $\mu \le f_{\max}$, and threshold waiting rule $w^*(z) = \max(\tau^*_{\mathrm{RR}} - z, 0)$
  (eq. (72)).
* `Papers.arxiv_2303_13485.rrThresholdEpochLaplace`,
  `Papers.arxiv_2303_13485.rrThresholdEpochLen`,
  `Papers.arxiv_2303_13485.rrThresholdTotalMSE`,
  `Papers.arxiv_2303_13485.rrDinkelbachAux`,
  `Papers.arxiv_2303_13485.rrDinkelbachOptimal`, and
  `Papers.arxiv_2303_13485.existsUnique_rrDinkelbachRoot`: RR Dinkelbach auxiliary objective
  $\tilde{p}(\beta)$ (eqs. (76), (79), (106)) and existence and uniqueness of its root $\beta^*$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter BigOperators
open scoped Topology

/-! ### 1. RR threshold characterization curve `G̃` (eq. (74)) -/

section RRThresholdCurve

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Round-Robin threshold characterization curve
$\tilde{G}_{\boldsymbol{\theta},\boldsymbol{\sigma}^2,\epsilon}(x)$ from eq. (74). -/
def rrThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) *
      (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2))

/-- Definitional expansion of `rrThresholdCurve`. -/
theorem rrThresholdCurve_def {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) :
    rrThresholdCurve sys x =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) *
          (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x)) /
            (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2)) := rfl

/-- Denominator positivity `0 < 1 - ε * L_k(x)` for `x ≥ 0`. -/
theorem one_sub_eps_mul_erlangLaplace_pos {K : ℕ} (sys : MultiProcessOUSystem K)
    {k : Fin K} {x : ℝ} (hx : 0 ≤ x) :
    0 < 1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x := by
  have hL_pos := erlangLaplaceThreshold_pos K sys.hμ (sys.hθ k) x
  have hL_lt := erlangLaplaceThreshold_lt_one sys.hK sys.hμ (sys.hθ k) hx
  have hεL : sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right sys.hε_lt_one.le hL_pos.le) (by simpa using hL_lt)
  linarith

/-- `rrThresholdCurve sys` is continuous on `[0, ∞)`. -/
theorem continuousOn_rrThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) :
    ContinuousOn (rrThresholdCurve sys) (Set.Ici 0) := by
  unfold rrThresholdCurve
  refine continuousOn_sum_finset Finset.univ fun k _ ↦ ?_
  refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
  refine ContinuousOn.div ?_ ?_ fun x hx ↦
    pow_ne_zero 2 (one_sub_eps_mul_erlangLaplace_pos sys hx).ne'
  · exact continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · exact ((continuous_const.sub
      (continuous_const.mul (continuous_erlangLaplaceThreshold K sys.μ (sys.θ k)))).pow 2)
      |>.continuousOn

/-- `rrThresholdCurve sys` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_rrThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictMonoOn (rrThresholdCurve sys) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_
  have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
  have hfac : 0 < sys.μ / (sys.μ + 2 * sys.θ k) := div_pos hμ (by linarith)
  have hnum_pos : 0 < (1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x₂) :=
    mul_pos (sq_pos_of_pos sys.one_sub_eps_pos) (Real.exp_pos _)
  have hnum_lt : (1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x₂) <
      (1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x₁) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith))
      (sq_pos_of_pos sys.one_sub_eps_pos)
  have hL_anti := (strictAntiOn_erlangLaplaceThreshold sys.hK hμ hθ).antitoneOn hx₁ hx₂ hlt.le
  have hden1_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hx₁
  have hden_le : 1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₁ ≤
      1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₂ := by
    have := mul_le_mul_of_nonneg_left hL_anti sys.hε_nonneg; linarith
  have hsq1_pos : 0 < (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₁) ^ 2 :=
    sq_pos_of_pos hden1_pos
  have hsq_le : (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₁) ^ 2 ≤
      (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₂) ^ 2 := by nlinarith
  have hdiv_lt :
      ((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x₂)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₂) ^ 2 <
      ((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x₁)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x₁) ^ 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hnum_pos.le hsq1_pos hsq_le)
      (div_lt_div_of_pos_right hnum_lt hsq1_pos)
  have := mul_lt_mul_of_pos_left hdiv_lt hfac
  nlinarith

/-- At `x = 0`, `rrThresholdCurve sys 0` is strictly positive. -/
theorem rrThresholdCurve_zero_pos {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 < rrThresholdCurve sys 0 := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun k _ ↦ ?_) hne
  have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
  have hfac_lt : sys.μ / (sys.μ + 2 * sys.θ k) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hL_le := (erlangLaplaceThreshold_lt_one sys.hK hμ hθ le_rfl).le
  have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) le_rfl
  have h1e_le : 1 - sys.ε ≤ 1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) 0 := by
    have := mul_le_mul_of_nonneg_left hL_le sys.hε_nonneg; linarith
  have hratio_le : ((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * 0)) /
      (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) 0) ^ 2 ≤ 1 := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [div_le_one (sq_pos_of_pos hden_pos)]; nlinarith [sys.one_sub_eps_pos]
  have hprod_lt : (sys.μ / (sys.μ + 2 * sys.θ k)) *
      (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * 0)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) 0) ^ 2) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hratio_le (div_nonneg hμ.le (by linarith)))
      (by simpa using hfac_lt)
  exact mul_pos hvar (sub_pos.mpr hprod_lt)

/-- For every `x ≥ 0`, `rrThresholdCurve sys x` is strictly bounded above by the sum of the
stationary OU variances $\sum_{k=1}^K \sigma_k^2 / (2\theta_k)$. -/
theorem rrThresholdCurve_lt_sum_stationaryVar {K : ℕ} (sys : MultiProcessOUSystem K)
    {x : ℝ} (hx : 0 ≤ x) :
    rrThresholdCurve sys x < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_
  have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
  have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hx
  have hterm_pos : 0 < (sys.μ / (sys.μ + 2 * sys.θ k)) *
      (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2) :=
    mul_pos (div_pos hμ (by linarith))
      (div_pos (mul_pos (sq_pos_of_pos sys.one_sub_eps_pos) (Real.exp_pos _))
        (sq_pos_of_pos hden_pos))
  nlinarith

/-- As $x \to \infty$, `rrThresholdCurve sys x` converges to $\sum_{k=1}^K \sigma_k^2 / (2\theta_k)$
(eq. (74)). -/
theorem tendsto_rrThresholdCurve_atTop {K : ℕ} (sys : MultiProcessOUSystem K) :
    Tendsto (rrThresholdCurve sys) atTop
      (𝓝 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  unfold rrThresholdCurve
  refine tendsto_sum_finset Finset.univ fun k _ ↦ ?_
  have hθ := sys.hθ k
  have hratio_zero :
      Tendsto (fun x : ℝ ↦ ((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x)) /
        (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2) atTop (𝓝 0) := by
    have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-2 * sys.θ k * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
      exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hx
      have hL_le := (erlangLaplaceThreshold_lt_one sys.hK sys.hμ hθ hx).le
      have h1e_le : 1 - sys.ε ≤ 1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x := by
        have := mul_le_mul_of_nonneg_left hL_le sys.hε_nonneg; linarith
      have hsq_le : (1 - sys.ε) ^ 2 ≤
          (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2 := by
        nlinarith [sys.one_sub_eps_pos]
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos), mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hsq_le (Real.exp_nonneg _)
  have hterm : Tendsto (fun x : ℝ ↦ ouStationaryVar (sys.θ k) (sys.σ k) *
      (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * x)) /
          (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) x) ^ 2)))
      atTop (𝓝 (ouStationaryVar (sys.θ k) (sys.σ k) *
        (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio_zero))
  simpa using hterm

/-- At zero erasure probability $\epsilon = 0$, `rrThresholdCurve` simplifies to the exponential
curve $\sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}(1 - \frac{\mu}{\mu + 2\theta_k} e^{-2\theta_k x})$.
-/
theorem rrThresholdCurve_zero_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    (hε : sys.ε = 0) (x : ℝ) :
    rrThresholdCurve sys x =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) * Real.exp (-2 * sys.θ k * x)) := by
  simp [rrThresholdCurve, hε]

end RRThresholdCurve

/-! ### 2. Optimal RR threshold and threshold policy (eqs. (72)–(73)) -/

section OptimalThresholdAndPolicy

/-- Sampling-constraint threshold $\tilde{H}^{-1}(K / f_{\max} - K / \mu)$ for Round-Robin
scheduling without erasure feedback (eq. (73)). -/
def rrConstraintThreshold {K : ℕ} (sys : MultiProcessOUSystem K) : ℝ :=
  thresholdInv (erlangTailWait K sys.μ) ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)

/-- Definitional expansion of `rrConstraintThreshold`. -/
theorem rrConstraintThreshold_def {K : ℕ} (sys : MultiProcessOUSystem K) :
    rrConstraintThreshold sys =
      thresholdInv (erlangTailWait K sys.μ) ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) := rfl

/-- Optimal Round-Robin waiting threshold $\tau^*_{\mathrm{RR}}(\beta) =
\max\{\tilde{G}_{\boldsymbol{\theta},\boldsymbol{\sigma}^2,\epsilon}^{-1}(\beta),\,
\tilde{H}^{-1}(K / f_{\max} - K / \mu)\}$ (eq. (73)). -/
def rrOptimalThreshold {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) : ℝ :=
  max (thresholdInv (rrThresholdCurve sys) β) (rrConstraintThreshold sys)

/-- Definitional expansion of `rrOptimalThreshold`. -/
theorem rrOptimalThreshold_def {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    rrOptimalThreshold sys β =
      max (thresholdInv (rrThresholdCurve sys) β) (rrConstraintThreshold sys) := rfl

/-- Threshold round-waiting policy $w_\tau(z) = \max(\tau - z, 0)$ (eq. (72)). -/
def rrThresholdPolicy (τ z : ℝ) : ℝ :=
  max (τ - z) 0

/-- Definitional expansion of `rrThresholdPolicy`. -/
theorem rrThresholdPolicy_def (τ z : ℝ) : rrThresholdPolicy τ z = max (τ - z) 0 := rfl

/-- `rrThresholdPolicy τ` is measurable for every `τ : ℝ`. -/
theorem measurable_rrThresholdPolicy (τ : ℝ) : Measurable (rrThresholdPolicy τ) := by
  unfold rrThresholdPolicy; fun_prop

/-- The sampling-constraint threshold $\tilde{H}^{-1}(K / f_{\max} - K / \mu)$ is independent of
the channel erasure probability $\epsilon$ (Section 6.1). -/
theorem rrConstraintThreshold_indep_eps {K : ℕ} (sys₁ sys₂ : MultiProcessOUSystem K)
    (hμ : sys₁.μ = sys₂.μ) (hfmax : sys₁.fmax = sys₂.fmax) :
    rrConstraintThreshold sys₁ = rrConstraintThreshold sys₂ := by
  simp [rrConstraintThreshold, hμ, hfmax]

/-- When $\mu \le f_{\max}$, the sampling frequency constraint is inactive and
`rrConstraintThreshold sys = 0`. -/
theorem rrConstraintThreshold_eq_zero_of_le {K : ℕ} (sys : MultiProcessOUSystem K)
    (hle : sys.μ ≤ sys.fmax) :
    rrConstraintThreshold sys = 0 := by
  refine thresholdInv_eq_zero_of_le ?_
  rw [erlangTailWait_zero, sub_nonpos]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) sys.hμ hle

/-- Existence of an upper threshold realizing the Round-Robin sampling constraint RHS. -/
theorem exists_ge_erlangTailWait {K : ℕ} (sys : MultiProcessOUSystem K) :
    ∃ x ≥ 0, (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤ erlangTailWait K sys.μ x := by
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    (((tendsto_erlangTailWait_atTop sys.hK sys.hμ).eventually_ge_atTop
      ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)).and (eventually_ge_atTop (0 : ℝ)))
  exact ⟨x, (hx x le_rfl).2, (hx x le_rfl).1⟩

/-- `rrConstraintThreshold sys` is always nonnegative. -/
theorem rrConstraintThreshold_nonneg {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 ≤ rrConstraintThreshold sys := by
  rcases le_or_gt sys.μ sys.fmax with hle | hlt
  · exact (rrConstraintThreshold_eq_zero_of_le sys hle).ge
  · have hrhs : 0 ≤ (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg K) sys.hfmax hlt.le)
    exact (apply_thresholdInv_eq (continuous_erlangTailWait K sys.μ).continuousOn
      (strictMonoOn_erlangTailWait sys.hK sys.hμ)
      (by rwa [erlangTailWait_zero]) (exists_ge_erlangTailWait sys)).1

/-- When `rrConstraintThreshold sys > 0`, `erlangTailWait K sys.μ` attains
$K / f_{\max} - K / \mu$ at `rrConstraintThreshold sys`. -/
theorem erlangTailWait_rrConstraintThreshold_eq_of_pos {K : ℕ} (sys : MultiProcessOUSystem K)
    (hpos : 0 < rrConstraintThreshold sys) :
    erlangTailWait K sys.μ (rrConstraintThreshold sys) = (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ := by
  have hlt : sys.fmax < sys.μ := by
    by_contra hle
    push Not at hle
    linarith [rrConstraintThreshold_eq_zero_of_le sys hle]
  have hrhs : 0 ≤ (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg K) sys.hfmax hlt.le)
  exact (apply_thresholdInv_eq (continuous_erlangTailWait K sys.μ).continuousOn
    (strictMonoOn_erlangTailWait sys.hK sys.hμ)
    (by rwa [erlangTailWait_zero]) (exists_ge_erlangTailWait sys)).2

/-- `rrOptimalThreshold sys β` is nonnegative for every `β : ℝ`. -/
theorem rrOptimalThreshold_nonneg {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    0 ≤ rrOptimalThreshold sys β :=
  le_trans (rrConstraintThreshold_nonneg sys) (le_max_right _ _)

/-- Existence of an upper threshold achieving `β` on `rrThresholdCurve sys`. -/
theorem exists_ge_rrThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K)
    {β : ℝ} (hβ : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    ∃ x ≥ 0, β ≤ rrThresholdCurve sys x := by
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    (((tendsto_rrThresholdCurve_atTop sys).eventually (Ioi_mem_nhds hβ)).and
      (eventually_ge_atTop (0 : ℝ)))
  exact ⟨x, (hx x le_rfl).2, (hx x le_rfl).1.le⟩

/-- Lower-bound specification of `thresholdInv (rrThresholdCurve sys) β`. -/
theorem thresholdInv_rrThresholdCurve_spec {K : ℕ} (sys : MultiProcessOUSystem K)
    {β : ℝ} (hβ : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    0 ≤ thresholdInv (rrThresholdCurve sys) β ∧
      β ≤ rrThresholdCurve sys (thresholdInv (rrThresholdCurve sys) β) := by
  rcases le_or_gt β (rrThresholdCurve sys 0) with hle | hgt
  · rw [thresholdInv_eq_zero_of_le hle]
    exact ⟨le_rfl, hle⟩
  · obtain ⟨hx0, heq⟩ := apply_thresholdInv_eq (continuousOn_rrThresholdCurve sys)
      (strictMonoOn_rrThresholdCurve sys) hgt.le (exists_ge_rrThresholdCurve sys hβ)
    exact ⟨hx0, heq.ge⟩

end OptimalThresholdAndPolicy

/-! ### 3. Erlang density integrals and RR Dinkelbach objective (eqs. (76), (79), (106)) -/

section DinkelbachObjective

private lemma integral_Ioi_gammaPDFReal_eq_one_rr {M : ℕ} (hM : 1 ≤ M) {μ : ℝ} (hμ : 0 < μ) :
    ∫ y in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ y = 1 := by
  have hpdf_int := TauCeti.Probability.integrable_gammaPDFReal (a := (M : ℝ)) (r := μ)
    (by positivity) hμ
  have hfull : ∫ y, ProbabilityTheory.gammaPDFReal M μ y = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hμ))
      (ProbabilityTheory.measurable_gammaPDFReal _ _).aestronglyMeasurable]
    have hlin := ProbabilityTheory.lintegral_gammaPDF_eq_one (a := (M : ℝ)) (r := μ)
      (by positivity) hμ
    simp only [ProbabilityTheory.gammaPDF] at hlin; rw [hlin, ENNReal.toReal_one]
  have hnonpos : ∫ y in Set.Iic (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ y = 0 := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [ProbabilityTheory.gammaPDFReal, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (not_le.mpr hy)]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hpdf_int
  rw [Set.compl_Iic, hnonpos, zero_add] at hsplit; exact hsplit.trans hfull

private lemma mul_gammaPDFReal_eq_rr {K : ℕ} (hK : 1 ≤ K) {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) :
    y * ProbabilityTheory.gammaPDFReal K μ y =
      ((K : ℝ) / μ) * ProbabilityTheory.gammaPDFReal (K + 1) μ y := by
  have hpdfK := TauCeti.Probability.gammaPDFReal_nat_eq (r := μ) hK hy
  have hpdfK1 := TauCeti.Probability.gammaPDFReal_nat_eq (k := K + 1) (r := μ) (by omega) hy
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hpdfK1; rw [hpdfK, hpdfK1]
  have hfacK : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (Nat.lt_of_lt_of_le Nat.zero_lt_one hK).ne').symm
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((K - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_y : y ^ K = y * y ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
  rw [hfacK, pow_succ' μ K, hpow_y]; field_simp [hμ.ne', hK0, hfac0]

/-- Integrability of `y ↦ y * gammaPDFReal K μ y` on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_gammaPDFReal_rr {K : ℕ} (hK : 1 ≤ K) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun y ↦ y * ProbabilityTheory.gammaPDFReal K μ y) (Set.Ioi 0) := by
  have hcongr : EqOn (fun y ↦ y * ProbabilityTheory.gammaPDFReal K μ y)
      (fun y ↦ ((K : ℝ) / μ) * ProbabilityTheory.gammaPDFReal (K + 1) μ y) (Set.Ioi 0) :=
    fun _ hy ↦ mul_gammaPDFReal_eq_rr hK hμ hy.out.le
  have hint1 : IntegrableOn
      (fun y ↦ ((K : ℝ) / μ) * ProbabilityTheory.gammaPDFReal ((K + 1 : ℕ) : ℝ) μ y) (Set.Ioi 0) :=
    ((TauCeti.Probability.integrable_gammaPDFReal (a := ((K + 1 : ℕ) : ℝ)) (r := μ)
      (by positivity) hμ).const_mul ((K : ℝ) / μ)).integrableOn
  have hint2 : IntegrableOn
      (fun y ↦ ((K : ℝ) / μ) * ProbabilityTheory.gammaPDFReal ((K : ℝ) + 1) μ y) (Set.Ioi 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hint1
  exact hint2.congr_fun hcongr.symm measurableSet_Ioi

/-- Integral evaluation `∫ y in Ioi 0, y * gammaPDFReal K μ y = K / μ`. -/
theorem integral_Ioi_mul_gammaPDFReal_rr {K : ℕ} (hK : 1 ≤ K) {μ : ℝ} (hμ : 0 < μ) :
    ∫ y in Set.Ioi (0 : ℝ), y * ProbabilityTheory.gammaPDFReal K μ y = (K : ℝ) / μ := by
  have hcongr : EqOn (fun y ↦ y * ProbabilityTheory.gammaPDFReal K μ y)
      (fun y ↦ ((K : ℝ) / μ) * ProbabilityTheory.gammaPDFReal (K + 1) μ y) (Set.Ioi 0) :=
    fun _ hy ↦ mul_gammaPDFReal_eq_rr hK hμ hy.out.le
  have h1 : ∫ y in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal (K + 1) μ y = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      integral_Ioi_gammaPDFReal_eq_one_rr (M := K + 1) (by omega) hμ
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h1, mul_one]

/-- Integrability of `y ↦ rrThresholdPolicy τ y * gammaPDFReal K μ y` on `(0, ∞)`. -/
theorem integrableOn_Ioi_rrThresholdPolicy_mul_gammaPDFReal {K : ℕ} (hK : 1 ≤ K)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    IntegrableOn (fun y ↦ rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K μ y)
      (Set.Ioi 0) := by
  have hpdf_int := TauCeti.Probability.integrable_gammaPDFReal (a := (K : ℝ)) (r := μ)
    (by positivity) hμ
  refine (hpdf_int.const_mul τ).integrableOn.mono' ?_ ?_
  · refine (((continuous_const.sub continuous_id).max continuous_const).measurable.mul
      (ProbabilityTheory.measurable_gammaPDFReal _ _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hw0 : 0 ≤ rrThresholdPolicy τ y := le_max_right _ _
    have hw_le : rrThresholdPolicy τ y ≤ τ := max_le (by linarith [hy.out]) hτ
    have hpdf0 := ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ)) (r := μ) (by positivity) hμ y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hpdf0)]
    exact mul_le_mul_of_nonneg_right hw_le hpdf0

/-- Integral evaluation `∫ y in Ioi 0, rrThresholdPolicy τ y * gammaPDFReal K μ y =
erlangTailWait K μ τ`. -/
theorem integral_Ioi_rrThresholdPolicy_mul_gammaPDFReal {K : ℕ} (hK : 1 ≤ K)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    ∫ y in Set.Ioi (0 : ℝ), rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K μ y =
      erlangTailWait K μ τ := by
  have hint := integrableOn_Ioi_rrThresholdPolicy_mul_gammaPDFReal hK hμ hτ
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ))]
  have h_hi :
      ∫ y in Set.Ioi τ, rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K μ y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    simp [show rrThresholdPolicy τ y = 0 from max_eq_right (sub_nonpos.mpr hy.out.le)]
  have h_lo : ∫ y in Set.Ioc 0 τ, rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K μ y =
      erlangTailWait K μ τ := by
    rw [← intervalIntegral.integral_of_le hτ, erlangTailWait_eq_integral hK hμ hτ]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hyτ : y ≤ τ := (Set.uIcc_of_le hτ ▸ hy : y ∈ Set.Icc 0 τ).2
    rw [show rrThresholdPolicy τ y = τ - y from max_eq_left (sub_nonneg.mpr hyτ)]
  rw [h_lo, h_hi, add_zero]

/-- Integrability of `y ↦ exp (-2 * θ * (w y + y)) * gammaPDFReal K μ y` on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr {K : ℕ} (hK : 1 ≤ K)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) :
    IntegrableOn (fun y ↦ Real.exp (-2 * θ * (w y + y)) * ProbabilityTheory.gammaPDFReal K μ y)
      (Set.Ioi 0) := by
  have hpdf_int := TauCeti.Probability.integrable_gammaPDFReal (a := (K : ℝ)) (r := μ)
    (by positivity) hμ
  refine hpdf_int.integrableOn.mono' ?_ ?_
  · exact ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (hw_meas.add measurable_id))).mul
      (ProbabilityTheory.measurable_gammaPDFReal _ _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hpdf0 := ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ)) (r := μ) (by positivity) hμ y
    have hexp_le : Real.exp (-2 * θ * (w y + y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := hw_nonneg y hy.out.le; nlinarith [hy.out])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpdf0)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le hpdf0

/-- Integral evaluation `∫ y in Ioi 0, exp (-2 * θ * (rrThresholdPolicy τ y + y)) *
gammaPDFReal K μ y = erlangLaplaceThreshold K μ θ τ`. -/
theorem integral_Ioi_exp_rrThresholdPolicy_mul_gammaPDFReal {K : ℕ} (hK : 1 ≤ K)
    {μ θ τ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-2 * θ * (rrThresholdPolicy τ y + y)) * ProbabilityTheory.gammaPDFReal K μ y =
      erlangLaplaceThreshold K μ θ τ := by
  have hw_meas : Measurable (rrThresholdPolicy τ) :=
    ((continuous_const.sub continuous_id).max continuous_const).measurable
  have hint := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr hK hμ hθ hw_meas
    (fun _ _ ↦ le_max_right _ _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ)),
    erlangLaplaceThreshold_eq_integral hK hμ hθ hτ]
  congr 1
  · rw [← intervalIntegral.integral_of_le hτ]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hyτ : y ≤ τ := (Set.uIcc_of_le hτ ▸ hy : y ∈ Set.Icc 0 τ).2
    simp [show rrThresholdPolicy τ y = τ - y from max_eq_left (sub_nonneg.mpr hyτ)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp [show rrThresholdPolicy τ y = 0 from max_eq_right (sub_nonpos.mpr hy.out.le)]

private lemma one_sub_erlangLaplaceThreshold_le {K : ℕ} (sys : MultiProcessOUSystem K)
    {k : Fin K} {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - erlangLaplaceThreshold K sys.μ (sys.θ k) τ ≤
      2 * sys.θ k * (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ) := by
  have hK := sys.hK; have hμ := sys.hμ; have hθ := sys.hθ k
  have hpdf_int : IntegrableOn (ProbabilityTheory.gammaPDFReal K sys.μ) (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal (a := (K : ℝ)) (r := sys.μ)
      (by positivity) hμ).integrableOn
  have hw_meas : Measurable (rrThresholdPolicy τ) :=
    ((continuous_const.sub continuous_id).max continuous_const).measurable
  have hexp_int := integrableOn_Ioi_exp_policy_mul_gammaPDFReal_rr hK hμ hθ hw_meas
    (fun _ _ ↦ le_max_right _ _)
  have hw_int := integrableOn_Ioi_rrThresholdPolicy_mul_gammaPDFReal hK hμ hτ
  have hy_int := integrableOn_Ioi_mul_gammaPDFReal_rr hK hμ
  have h_lhs : 1 - erlangLaplaceThreshold K sys.μ (sys.θ k) τ =
      ∫ y in Set.Ioi (0 : ℝ), (ProbabilityTheory.gammaPDFReal K sys.μ y -
        Real.exp (-2 * sys.θ k * (rrThresholdPolicy τ y + y)) *
          ProbabilityTheory.gammaPDFReal K sys.μ y) := by
    rw [integral_sub hpdf_int hexp_int, integral_Ioi_gammaPDFReal_eq_one_rr hK hμ,
      integral_Ioi_exp_rrThresholdPolicy_mul_gammaPDFReal hK hμ hθ hτ]
  have h_rhs : 2 * sys.θ k * (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ) =
      ∫ y in Set.Ioi (0 : ℝ), (2 * sys.θ k) *
        (rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K sys.μ y +
          y * ProbabilityTheory.gammaPDFReal K sys.μ y) := by
    rw [integral_const_mul, integral_add hw_int hy_int,
      integral_Ioi_rrThresholdPolicy_mul_gammaPDFReal hK hμ hτ,
      integral_Ioi_mul_gammaPDFReal_rr hK hμ]
  rw [h_lhs, h_rhs]
  refine setIntegral_mono_on (hpdf_int.sub hexp_int)
    ((hw_int.add hy_int).const_mul (2 * sys.θ k)) measurableSet_Ioi fun y _ ↦ ?_
  have hpdf0 := ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ)) (r := sys.μ)
    (by positivity) hμ y
  have h1e : 1 - Real.exp (-2 * sys.θ k * (rrThresholdPolicy τ y + y)) ≤
      2 * sys.θ k * (rrThresholdPolicy τ y + y) := by
    linarith [Real.add_one_le_exp (-2 * sys.θ k * (rrThresholdPolicy τ y + y))]
  calc ProbabilityTheory.gammaPDFReal K sys.μ y -
        Real.exp (-2 * sys.θ k * (rrThresholdPolicy τ y + y)) *
          ProbabilityTheory.gammaPDFReal K sys.μ y
      = (1 - Real.exp (-2 * sys.θ k * (rrThresholdPolicy τ y + y))) *
          ProbabilityTheory.gammaPDFReal K sys.μ y := by ring
    _ ≤ (2 * sys.θ k * (rrThresholdPolicy τ y + y)) *
          ProbabilityTheory.gammaPDFReal K sys.μ y := mul_le_mul_of_nonneg_right h1e hpdf0
    _ = 2 * sys.θ k * (rrThresholdPolicy τ y * ProbabilityTheory.gammaPDFReal K sys.μ y +
          y * ProbabilityTheory.gammaPDFReal K sys.μ y) := by ring

/-- Geometric-sum epoch Laplace transform
$\tilde{F}_k(\tau) = \frac{(1 - \epsilon) L_k(\tau)}{1 - \epsilon L_k(\tau)}$ under Round-Robin
scheduling without erasure feedback (eq. (78)). -/
def rrThresholdEpochLaplace (K : ℕ) (ε μ θ τ : ℝ) : ℝ :=
  ((1 - ε) * erlangLaplaceThreshold K μ θ τ) / (1 - ε * erlangLaplaceThreshold K μ θ τ)

/-- Definitional expansion of `rrThresholdEpochLaplace`. -/
theorem rrThresholdEpochLaplace_def (K : ℕ) (ε μ θ τ : ℝ) :
    rrThresholdEpochLaplace K ε μ θ τ =
      ((1 - ε) * erlangLaplaceThreshold K μ θ τ) /
        (1 - ε * erlangLaplaceThreshold K μ θ τ) := rfl

/-- Expected epoch length $\mathbb{E}[\Gamma] = (\tilde{H}(\tau) + K / \mu) / (1 - \epsilon)$
under RR threshold waiting (eq. (85)). -/
def rrThresholdEpochLen {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) : ℝ :=
  (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ) / (1 - sys.ε)

/-- Definitional expansion of `rrThresholdEpochLen`. -/
theorem rrThresholdEpochLen_def {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) :
    rrThresholdEpochLen sys τ =
      (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ) / (1 - sys.ε) := rfl

/-- Expected single-epoch sum MSE under RR threshold waiting (eq. (106)). -/
def rrThresholdTotalMSE {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (rrThresholdEpochLen sys τ -
      (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ))

/-- Definitional expansion of `rrThresholdTotalMSE`. -/
theorem rrThresholdTotalMSE_def {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) :
    rrThresholdTotalMSE sys τ =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (rrThresholdEpochLen sys τ -
          (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ)) := rfl

/-- RR Dinkelbach auxiliary function $\tilde{p}(\beta, \tau)$ evaluated at threshold $\tau$
(eqs. (76), (79), (106)). -/
def rrDinkelbachAux {K : ℕ} (sys : MultiProcessOUSystem K) (β τ : ℝ) : ℝ :=
  rrThresholdTotalMSE sys τ - β * rrThresholdEpochLen sys τ

/-- Definitional expansion of `rrDinkelbachAux`. -/
theorem rrDinkelbachAux_def {K : ℕ} (sys : MultiProcessOUSystem K) (β τ : ℝ) :
    rrDinkelbachAux sys β τ = rrThresholdTotalMSE sys τ - β * rrThresholdEpochLen sys τ := rfl

/-- Optimal RR Dinkelbach auxiliary value
$\tilde{p}(\beta) = \tilde{p}(\beta, \tau^*_{\mathrm{RR}})$ (eqs. (76), (79), (106)). -/
def rrDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) : ℝ :=
  rrDinkelbachAux sys β (rrOptimalThreshold sys β)

/-- Definitional expansion of `rrDinkelbachOptimal`. -/
theorem rrDinkelbachOptimal_def {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    rrDinkelbachOptimal sys β = rrDinkelbachAux sys β (rrOptimalThreshold sys β) := rfl

/-- `rrThresholdEpochLen sys τ` is strictly positive for every `τ ≥ 0`. -/
theorem rrThresholdEpochLen_pos {K : ℕ} (sys : MultiProcessOUSystem K) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < rrThresholdEpochLen sys τ := by
  unfold rrThresholdEpochLen
  have hH := erlangTailWait_nonneg sys.hK sys.hμ hτ
  have hK_pos : 0 < (K : ℝ) / sys.μ := div_pos (Nat.cast_pos.mpr sys.hK) sys.hμ
  exact div_pos (by linarith) sys.one_sub_eps_pos

/-- For every `τ ≥ 0`, `rrThresholdTotalMSE sys τ` is strictly positive and strictly bounded above
by $(\sum_{k=1}^K \sigma_k^2 / (2\theta_k)) \cdot \mathrm{rrThresholdEpochLen}\,\mathrm{sys}\,\tau$.
-/
theorem rrThresholdTotalMSE_bounds {K : ℕ} (sys : MultiProcessOUSystem K) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < rrThresholdTotalMSE sys τ ∧
      rrThresholdTotalMSE sys τ <
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) * rrThresholdEpochLen sys τ := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, sys.hK⟩, Finset.mem_univ _⟩
  rw [Finset.sum_mul]
  refine ⟨Finset.sum_pos (fun k _ ↦ ?_) hne, Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ ?_⟩
  · have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
    have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hτ
    have h1F_eq : 1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ =
        (1 - erlangLaplaceThreshold K sys.μ (sys.θ k) τ) /
          (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ) := by
      unfold rrThresholdEpochLaplace; field_simp [hden_pos.ne']; ring
    have h1F_le : 1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ ≤
        (2 * sys.θ k * (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ)) / (1 - sys.ε) := by
      rw [h1F_eq]
      have h1L_nonneg : 0 ≤ 1 - erlangLaplaceThreshold K sys.μ (sys.θ k) τ :=
        sub_nonneg.mpr (erlangLaplaceThreshold_lt_one sys.hK hμ hθ hτ).le
      have hden_ge : 1 - sys.ε ≤ 1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ := by
        have := mul_le_mul_of_nonneg_left
          (erlangLaplaceThreshold_lt_one sys.hK hμ hθ hτ).le sys.hε_nonneg; linarith
      exact le_trans (div_le_div_of_nonneg_left h1L_nonneg sys.one_sub_eps_pos hden_ge)
        (div_le_div_of_nonneg_right (one_sub_erlangLaplaceThreshold_le sys hτ)
          sys.one_sub_eps_pos.le)
    have hfac_lt : sys.μ / (sys.μ + 2 * sys.θ k) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsub_le : (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ) ≤
        (sys.μ / (sys.μ + 2 * sys.θ k)) * rrThresholdEpochLen sys τ := by
      have hnonneg : 0 ≤ (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) := by positivity
      calc (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ)
          ≤ (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
              ((2 * sys.θ k * (erlangTailWait K sys.μ τ + (K : ℝ) / sys.μ)) / (1 - sys.ε)) :=
            mul_le_mul_of_nonneg_left h1F_le hnonneg
        _ = (sys.μ / (sys.μ + 2 * sys.θ k)) * rrThresholdEpochLen sys τ := by
            unfold rrThresholdEpochLen; field_simp [hθ.ne']
    have hlen_pos := rrThresholdEpochLen_pos sys hτ
    exact mul_pos hvar (by nlinarith)
  · have hμ := sys.hμ; have hθ := sys.hθ k; have hvar := ouStationaryVar_pos hθ (sys.hσ k)
    have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hτ
    have h1F_pos : 0 < 1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ := by
      unfold rrThresholdEpochLaplace; rw [sub_pos, div_lt_one hden_pos]
      have h1L := sub_pos.mpr (erlangLaplaceThreshold_lt_one sys.hK hμ hθ hτ); linarith
    have hcorr_pos : 0 < (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) τ) := by positivity
    nlinarith

/-- Derivative of `rrDinkelbachAux sys β` at `τ > 0`:
$\frac{\partial}{\partial \tau} \tilde{p}(\beta, \tau) =
\frac{\gamma(\mu\tau, K)}{1 - \epsilon}(\tilde{G}(\tau) - \beta)$. -/
theorem hasDerivAt_rrDinkelbachAux {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (rrDinkelbachAux sys β)
      ((normIncompleteGamma (sys.μ * τ) K / (1 - sys.ε)) * (rrThresholdCurve sys τ - β)) τ := by
  have hd_H := hasDerivAt_erlangTailWait sys.hK sys.hμ hτ
  have hd_len : HasDerivAt (rrThresholdEpochLen sys)
      (normIncompleteGamma (sys.μ * τ) K / (1 - sys.ε)) τ := by
    unfold rrThresholdEpochLen; exact (hd_H.add_const ((K : ℝ) / sys.μ)).div_const (1 - sys.ε)
  have hd_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun t ↦ ouStationaryVar (sys.θ k) (sys.σ k) *
        (rrThresholdEpochLen sys t -
          (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k) t)))
        (ouStationaryVar (sys.θ k) (sys.σ k) *
          (normIncompleteGamma (sys.μ * τ) K / (1 - sys.ε)) *
          (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (((1 - sys.ε) ^ 2 * Real.exp (-2 * sys.θ k * τ)) /
              (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ) ^ 2))) τ := by
    intro k _
    have hθ := sys.hθ k
    have hden_pos := one_sub_eps_mul_erlangLaplace_pos sys (k := k) hτ.le
    have hd_L := hasDerivAt_erlangLaplaceThreshold sys.hK sys.hμ hθ hτ
    have hd_F : HasDerivAt (rrThresholdEpochLaplace K sys.ε sys.μ (sys.θ k))
        ((1 - sys.ε) * (-2 * sys.θ k * Real.exp (-2 * sys.θ k * τ) *
          normIncompleteGamma (sys.μ * τ) K) /
          (1 - sys.ε * erlangLaplaceThreshold K sys.μ (sys.θ k) τ) ^ 2) τ := by
      unfold rrThresholdEpochLaplace
      convert (hd_L.const_mul (1 - sys.ε)).div ((hd_L.const_mul sys.ε).const_sub 1)
        hden_pos.ne' using 1
      field_simp [hden_pos.ne']; ring
    have hd_sub := hd_len.sub ((hd_F.const_sub 1).const_mul
      ((1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k))))
    convert hd_sub.const_mul (ouStationaryVar (sys.θ k) (sys.σ k)) using 1
    have h1ε := sys.one_sub_eps_pos.ne'
    have h2θ : 2 * sys.θ k ≠ 0 := by positivity
    field_simp [h1ε, h2θ, hden_pos.ne']
  convert (HasDerivAt.sum hd_term).sub (hd_len.const_mul β) using 1
  · ext t; simp [rrDinkelbachAux, rrThresholdTotalMSE]
  · unfold rrThresholdCurve
    rw [mul_sub, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · ring

private lemma continuous_rrThresholdTotalMSE {K : ℕ} (sys : MultiProcessOUSystem K) :
    ContinuousOn (rrThresholdTotalMSE sys) (Set.Ici 0) := by
  unfold rrThresholdTotalMSE rrThresholdEpochLen rrThresholdEpochLaplace
  refine continuousOn_sum_finset Finset.univ fun k _ ↦ ?_
  refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
  · exact (((continuous_erlangTailWait K sys.μ).add continuous_const).div_const
      (1 - sys.ε)).continuousOn
  · refine continuousOn_const.mul (continuousOn_const.sub ?_)
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ (one_sub_eps_mul_erlangLaplace_pos sys hx).ne'
    · exact (continuous_const.mul
        (continuous_erlangLaplaceThreshold K sys.μ (sys.θ k))).continuousOn
    · exact (continuous_const.sub
        (continuous_const.mul (continuous_erlangLaplaceThreshold K sys.μ (sys.θ k)))).continuousOn

/-- For every $\beta < \sum_{k=1}^K \sigma_k^2 / (2\theta_k)$, `rrOptimalThreshold sys β`
minimizes $\tau \mapsto \mathrm{rrDinkelbachAux}\,\mathrm{sys}\,\beta\,\tau$ over all
$\tau \ge \mathrm{rrConstraintThreshold}\,\mathrm{sys}$. -/
theorem rrOptimalThreshold_isMinOn_rrDinkelbachAux {K : ℕ} (sys : MultiProcessOUSystem K)
    {β : ℝ} (hβ : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    {τ : ℝ} (hτ : rrConstraintThreshold sys ≤ τ) :
    rrDinkelbachOptimal sys β ≤ rrDinkelbachAux sys β τ := by
  set τ_star := rrOptimalThreshold sys β
  have hτ_star_nonneg : 0 ≤ τ_star := rrOptimalThreshold_nonneg sys β
  have hτ_nonneg : 0 ≤ τ := le_trans (rrConstraintThreshold_nonneg sys) hτ
  have hcont : ContinuousOn (rrDinkelbachAux sys β) (Set.Ici 0) := by
    unfold rrDinkelbachAux rrThresholdEpochLen
    exact (continuous_rrThresholdTotalMSE sys).sub (continuousOn_const.mul
      (((continuous_erlangTailWait K sys.μ).add continuous_const).div_const
        (1 - sys.ε)).continuousOn)
  rcases lt_trichotomy τ τ_star with hlt | rfl | hgt
  · have h_inv_gt : rrConstraintThreshold sys < thresholdInv (rrThresholdCurve sys) β := by
      by_contra hle; push Not at hle
      have hstar_eq : τ_star = rrConstraintThreshold sys := max_eq_right hle; linarith
    have h_inv_pos : 0 < thresholdInv (rrThresholdCurve sys) β :=
      lt_of_le_of_lt (rrConstraintThreshold_nonneg sys) h_inv_gt
    have hβ_gt_G0 : rrThresholdCurve sys 0 < β := by
      by_contra hle; push Not at hle; rw [thresholdInv_eq_zero_of_le hle] at h_inv_pos
      exact lt_irrefl 0 h_inv_pos
    have hG_star : rrThresholdCurve sys τ_star = β := by
      rw [show τ_star = thresholdInv (rrThresholdCurve sys) β from max_eq_left h_inv_gt.le]
      exact (apply_thresholdInv_eq (continuousOn_rrThresholdCurve sys)
        (strictMonoOn_rrThresholdCurve sys) hβ_gt_G0.le (exists_ge_rrThresholdCurve sys hβ)).2
    have hanti : AntitoneOn (rrDinkelbachAux sys β) (Set.Icc 0 τ_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ_star) (hcont.mono Set.Icc_subset_Ici_self)
        (fun x hx ↦ (hasDerivAt_rrDinkelbachAux sys β
          (by rw [interior_Icc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [(hasDerivAt_rrDinkelbachAux sys β hx.1).deriv]
      have hγ : 0 ≤ normIncompleteGamma (sys.μ * x) K / (1 - sys.ε) :=
        div_nonneg (normIncompleteGamma_nonneg _ _) sys.one_sub_eps_pos.le
      have hG_lt : rrThresholdCurve sys x < β := by
        rw [← hG_star]; exact strictMonoOn_rrThresholdCurve sys hx.1.le hτ_star_nonneg hx.2
      exact mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.mpr hG_lt.le)
    exact hanti ⟨hτ_nonneg, hlt.le⟩ ⟨hτ_star_nonneg, le_rfl⟩ hlt.le
  · exact le_rfl
  · have hG_ge : β ≤ rrThresholdCurve sys τ_star := by
      obtain ⟨hinv0, hG_inv⟩ := thresholdInv_rrThresholdCurve_spec sys hβ
      exact le_trans hG_inv
        ((strictMonoOn_rrThresholdCurve sys).monotoneOn hinv0 hτ_star_nonneg (le_max_left _ _))
    have hmono : MonotoneOn (rrDinkelbachAux sys β) (Set.Icc τ_star τ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ_star τ)
        (hcont.mono fun _ hx ↦ le_trans hτ_star_nonneg hx.1)
        (fun x hx ↦ (hasDerivAt_rrDinkelbachAux sys β (by
          rw [interior_Icc] at hx; exact lt_of_le_of_lt hτ_star_nonneg hx.1)).differentiableAt
          |>.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_of_le_of_lt hτ_star_nonneg hx.1
      rw [(hasDerivAt_rrDinkelbachAux sys β hx_pos).deriv]
      have hγ : 0 ≤ normIncompleteGamma (sys.μ * x) K / (1 - sys.ε) :=
        div_nonneg (normIncompleteGamma_nonneg _ _) sys.one_sub_eps_pos.le
      have hG_gt : β < rrThresholdCurve sys x :=
        lt_of_le_of_lt hG_ge (strictMonoOn_rrThresholdCurve sys hτ_star_nonneg hx_pos.le hx.1)
      exact mul_nonneg hγ (sub_nonneg.mpr hG_gt.le)
    exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le

/-- `rrDinkelbachOptimal sys` is strictly decreasing on
$[0, \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem strictAntiOn_rrDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictAntiOn (rrDinkelbachOptimal sys)
      (Set.Ico 0 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hmin : rrDinkelbachOptimal sys β₂ ≤ rrDinkelbachAux sys β₂ (rrOptimalThreshold sys β₁) :=
    rrOptimalThreshold_isMinOn_rrDinkelbachAux sys hβ₂.2 (le_max_right _ _)
  have hlen_pos := rrThresholdEpochLen_pos sys (rrOptimalThreshold_nonneg sys β₁)
  refine lt_of_le_of_lt hmin ?_; unfold rrDinkelbachOptimal rrDinkelbachAux; nlinarith

private lemma continuousOn_thresholdInv_Ico {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf0_nonneg : 0 ≤ f 0) (hf0_lt : f 0 < M) (hf_top : Tendsto f atTop (𝓝 M)) :
    ContinuousOn (thresholdInv f) (Set.Ico 0 M) := by
  have h_left : ContinuousOn (thresholdInv f) (Set.Icc 0 (f 0)) :=
    continuousOn_const.congr fun _ hy ↦ thresholdInv_eq_zero_of_le hy.2
  have h_right : ContinuousOn (thresholdInv f) (Set.Ico (f 0) M) := by
    intro y₀ hy₀; set y₁ := (y₀ + M) / 2
    have hy₀_lt : y₀ < y₁ := by dsimp only [y₁]; linarith [hy₀.2]
    have hy₁_lt : y₁ < M := by dsimp only [y₁]; linarith [hy₀.2]
    have htop_y₁ : ∃ x ≥ 0, y₁ ≤ f x := by
      obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
        ((hf_top.eventually (Ioi_mem_nhds hy₁_lt)).and (eventually_ge_atTop (0 : ℝ)))
      exact ⟨x, (hx x le_rfl).2, (hx x le_rfl).1.le⟩
    obtain ⟨hx₁, hfx₁⟩ := apply_thresholdInv_eq hf_cont hf_mono (by linarith [hy₀.1]) htop_y₁
    set x₁ := thresholdInv f y₁
    have hinv_mem : ∀ y ∈ Set.Icc (f 0) y₁,
        thresholdInv f y ∈ Set.Icc 0 x₁ ∧ f (thresholdInv f y) = y := by
      intro y hy
      obtain ⟨hx0, hfx⟩ := apply_thresholdInv_eq hf_cont hf_mono hy.1 ⟨x₁, hx₁, hy.2.trans hfx₁.ge⟩
      refine ⟨⟨hx0, ?_⟩, hfx⟩
      by_contra hgt; push Not at hgt; have := hf_mono hx₁ hx0 hgt; linarith [hy.2]
    have hcont_Icc : ContinuousWithinAt (thresholdInv f) (Set.Icc (f 0) y₁) y₀ := by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      let K_set := Set.Icc (0 : ℝ) x₁
      have hK_comp : CompactSpace K_set := isCompact_iff_compactSpace.mp isCompact_Icc
      let g : K_set → ℝ := fun u ↦ f u.1
      have hg_cont : Continuous g :=
        continuousOn_iff_continuous_domRestrict.mp (hf_cont.mono Set.Icc_subset_Ici_self)
      have hg_inj : Function.Injective g :=
        fun u v huv ↦ Subtype.ext (hf_mono.injOn u.2.1 v.2.1 huv)
      let x₀_sub : K_set := ⟨thresholdInv f y₀, (hinv_mem y₀ ⟨hy₀.1, hy₀_lt.le⟩).1⟩
      let C : Set K_set := {u | ε ≤ dist u.1 x₀_sub.1}
      have hC_closed : IsClosed C :=
        isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
      have hFC_closed : IsClosed (g '' C) := (hC_closed.isCompact.image hg_cont).isClosed
      have hy₀_not : y₀ ∉ g '' C := by
        rintro ⟨u, huC, hgu⟩
        have hu_eq : u = x₀_sub := hg_inj (hgu.trans (hinv_mem y₀ ⟨hy₀.1, hy₀_lt.le⟩).2.symm)
        rw [hu_eq] at huC; simp [C, dist_self] at huC; linarith
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hFC_closed.isOpen_compl y₀ hy₀_not
      refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
      by_contra hge; push Not at hge
      have hmemC : (⟨thresholdInv f y, (hinv_mem y hy).1⟩ : K_set) ∈ C := by simpa [C] using hge
      exact hδ_ball hdist ⟨⟨thresholdInv f y, (hinv_mem y hy).1⟩, hmemC, (hinv_mem y hy).2⟩
    exact hcont_Icc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ico (f 0) M) (Iio_mem_nhds hy₀_lt))
        fun y hy ↦ ⟨hy.1.1, hy.2.le⟩)
  intro y hy
  rcases lt_trichotomy y (f 0) with hlt | rfl | hgt
  · exact (h_left.continuousWithinAt ⟨hy.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ico 0 M) (Iio_mem_nhds hlt))
        fun z hz ↦ ⟨hz.1.1, hz.2.le⟩)
  · rw [← Set.Icc_union_Ico_eq_Ico hf0_nonneg hf0_lt]
    exact (h_left.continuousWithinAt ⟨hf0_nonneg, le_rfl⟩).union
      (h_right.continuousWithinAt ⟨le_rfl, hf0_lt⟩)
  · exact (h_right.continuousWithinAt ⟨hgt.le, hy.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ico 0 M) (Ioi_mem_nhds hgt))
        fun z hz ↦ ⟨hz.2.le, hz.1.2⟩)

/-- `rrDinkelbachOptimal sys` is continuous on $[0, \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem continuousOn_rrDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) :
    ContinuousOn (rrDinkelbachOptimal sys)
      (Set.Ico 0 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  set M := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
  have hinv_cont : ContinuousOn (thresholdInv (rrThresholdCurve sys)) (Set.Ico 0 M) :=
    continuousOn_thresholdInv_Ico (continuousOn_rrThresholdCurve sys)
      (strictMonoOn_rrThresholdCurve sys) (rrThresholdCurve_zero_pos sys).le
      (rrThresholdCurve_lt_sum_stationaryVar sys le_rfl) (tendsto_rrThresholdCurve_atTop sys)
  have hopt_cont : ContinuousOn (rrOptimalThreshold sys) (Set.Ico 0 M) :=
    hinv_cont.sup continuousOn_const
  have hopt_maps : MapsTo (rrOptimalThreshold sys) (Set.Ico 0 M) (Set.Ici 0) :=
    fun β _ ↦ rrOptimalThreshold_nonneg sys β
  have hlen_cont : ContinuousOn (rrThresholdEpochLen sys) (Set.Ici 0) := by
    unfold rrThresholdEpochLen
    exact (((continuous_erlangTailWait K sys.μ).add continuous_const).div_const
      (1 - sys.ε)).continuousOn
  unfold rrDinkelbachOptimal rrDinkelbachAux
  exact ((continuous_rrThresholdTotalMSE sys).comp hopt_cont hopt_maps).sub
    (continuousOn_id.mul (hlen_cont.comp hopt_cont hopt_maps))

/-- Existence and uniqueness of the optimal long-term average sum MSE root
$\beta^* \in [0, \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$ solving $\tilde{p}(\beta^*) = 0$
(eqs. (76), (106)). -/
theorem existsUnique_rrDinkelbachRoot {K : ℕ} (sys : MultiProcessOUSystem K) :
    ∃! β_star ∈ Set.Ico 0 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)),
      rrDinkelbachOptimal sys β_star = 0 := by
  set M := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
  set τ₀ := rrConstraintThreshold sys
  have hτ₀_nonneg : 0 ≤ τ₀ := rrConstraintThreshold_nonneg sys
  have hlen₀_pos := rrThresholdEpochLen_pos sys hτ₀_nonneg
  obtain ⟨hmse₀_pos, hmse₀_lt⟩ := rrThresholdTotalMSE_bounds sys hτ₀_nonneg
  set β_hi := rrThresholdTotalMSE sys τ₀ / rrThresholdEpochLen sys τ₀
  have hβ_hi_pos : 0 < β_hi := div_pos hmse₀_pos hlen₀_pos
  have hβ_hi_lt : β_hi < M := (div_lt_iff₀ hlen₀_pos).mpr hmse₀_lt
  have hp_zero_pos : 0 < rrDinkelbachOptimal sys 0 := by
    unfold rrDinkelbachOptimal rrDinkelbachAux
    simpa using (rrThresholdTotalMSE_bounds sys (rrOptimalThreshold_nonneg sys 0)).1
  have hp_hi_nonpos : rrDinkelbachOptimal sys β_hi ≤ 0 := by
    have hmin := rrOptimalThreshold_isMinOn_rrDinkelbachAux sys hβ_hi_lt le_rfl
    have heq₀ : rrDinkelbachAux sys β_hi τ₀ = 0 := by
      unfold rrDinkelbachAux; rw [div_mul_cancel₀ _ hlen₀_pos.ne', sub_self]
    linarith
  have hcont_Icc : ContinuousOn (rrDinkelbachOptimal sys) (Set.Icc 0 β_hi) :=
    (continuousOn_rrDinkelbachOptimal sys).mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hβ_hi_lt⟩
  obtain ⟨β_star, hmem_Icc, hp_root⟩ :=
    intermediate_value_Icc' hβ_hi_pos.le hcont_Icc ⟨hp_hi_nonpos, hp_zero_pos.le⟩
  refine ⟨β_star, ⟨⟨hmem_Icc.1, lt_of_le_of_lt hmem_Icc.2 hβ_hi_lt⟩, hp_root⟩, ?_⟩
  intro β' ⟨hmem', hp'⟩
  rcases lt_trichotomy β' β_star with hlt | rfl | hgt
  · have := strictAntiOn_rrDinkelbachOptimal sys hmem'
      ⟨hmem_Icc.1, lt_of_le_of_lt hmem_Icc.2 hβ_hi_lt⟩ hlt; linarith
  · rfl
  · have := strictAntiOn_rrDinkelbachOptimal sys
      ⟨hmem_Icc.1, lt_of_le_of_lt hmem_Icc.2 hβ_hi_lt⟩ hmem' hgt; linarith

end DinkelbachObjective

end Papers.arxiv_2303_13485
