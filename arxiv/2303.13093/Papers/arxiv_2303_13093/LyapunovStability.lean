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

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2303_13093.Defs

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Lyapunov Exponent Characterization and Spectral Stability Bounds for Linearized SGD

This module formalizes Section 4.4 and Appendix B.3 of Ziyin, Li, Galanti, and Ueda,
*Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v4`), establishing the exact Furstenberg--Kesten Lyapunov exponent
characterization of probabilistic stability for linearized SGD (for general, possibly singular
step operators $I - \lambda \hat{H}_t$) and its spectral interval bounds (small-learning-rate
stability at positive-definite expected Hessians, `version5_arxiv.tex:298–305`, is formalized in
`Papers.arxiv_2303_13093.SmallLearningRateStability`):

- **Furstenberg--Kesten convergence for general i.i.d. step operators
  (`ae_tendsto_erealLog_norm_clmCocycle_div`, `stepCocycle`,
  `ae_tendsto_log_norm_stepCocycle_div`, `tendsto_integral_log_norm_stepCocycle_div`, Eq. (9) /
  Eq. (43))**:
  for any i.i.d. sequence of (possibly singular) random step operators $B_t = I - \lambda \hat{H}_t$
  on a nontrivial finite-dimensional real normed space $E$ with
  $\mathbb{E}[\log_+ \|B_0\|] < \infty$, the normalized log operator norm $\frac{1}{t}\log \|F_t\|$
  converges almost surely in $[-\infty, \infty)$ to the maximal Lyapunov exponent $\Lambda$. When
  $B_t$ is invertible with integrable $\log \|B_0\|$ and $\log \|B_0^{-1}\|$, this coincides with
  the real-valued invertible cocycle limit.
- **Exact stability criterion (`probabilisticStability_forall_iff_maximalLyapunovExponent_neg`,
  `exists_lyapunov_probabilisticallyStable_witness`,
  `exists_singular_lyapunov_probabilisticallyStable_witness`, Theorem 3)**:
  assuming $\Lambda \neq 0$ (and $\mathbb{E}[\log_+ \|I - \lambda \hat{H}_0\|] < \infty$),
  linearized SGD is probabilistically stable at $\theta^*$ for every initialization $\theta_0 \in E$
  if and only if $\Lambda < 0$ (covering both invertible and singular step operators, including
  $\Lambda = -\infty$).
- **Spectral interval bounds (`log_le_maximalLyapunovExponent_le_log`,
  `log_lt_maximalLyapunovExponent_lt_log`, Eq. (10))**: weak and strict two-sided bounds
  $\log r_{\min} < \Lambda < \log r_{\max}$ from uniform lower and upper operator-norm bounds on
  invertible step operators and their inverses.
- **Largest-eigenvalue sufficient condition and counterexample
  (`probabilisticStability_of_expectation_log_norm_le_neg`,
  `errata_largest_eigenvalue_counterexample`)**: if
  $\|I - \lambda \hat{H}_0\| \le |1 - \lambda h^*|$ almost surely and
  $\mathbb{E}[\log |1 - \lambda h^*|] < 0$, then $\Lambda < 0$ and linearized SGD
  is probabilistically stable for every initialization; conversely, controlling only the largest
  eigenvalue $h^*$ without controlling negative eigenvalues fails even when $1 - h^* > 0$.

## Main declarations

- `Papers.arxiv_2303_13093.ae_tendsto_erealLog_norm_clmCocycle_div`: general (possibly singular)
  almost-sure Furstenberg--Kesten convergence to $\Lambda \in [-\infty, \infty)$.
- `Papers.arxiv_2303_13093.stepCocycle`, `ae_tendsto_log_norm_stepCocycle_div`,
  `tendsto_integral_log_norm_stepCocycle_div`: invertible-step specialization.
- `Papers.arxiv_2303_13093.probabilisticStability_forall_iff_maximalLyapunovExponent_neg`:
  Theorem 3 for general (possibly singular) step operators.
- `Papers.arxiv_2303_13093.exists_lyapunov_probabilisticallyStable_witness`,
  `Papers.arxiv_2303_13093.exists_singular_lyapunov_probabilisticallyStable_witness`:
  unconditional non-degenerate joint-hypothesis witnesses for Theorem 3 (invertible and singular).
- `Papers.arxiv_2303_13093.log_le_maximalLyapunovExponent_le_log`,
  `Papers.arxiv_2303_13093.log_lt_maximalLyapunovExponent_lt_log`: spectral norm bounds (Eq. (10)).
- `Papers.arxiv_2303_13093.probabilisticStability_of_expectation_log_norm_le_neg`:
  spectral-dominance sufficient condition for probabilistic stability.
- `Papers.arxiv_2303_13093.errata_largest_eigenvalue_counterexample`: counterexample to the
  Section 4.4 largest-eigenvalue stability claim (`line 296`).

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v4`):
- Eqs. (8)–(9) (`lines 273--280`) & Appendix B.3 (`lines 773--803`, Eq. (43)):
  `ae_tendsto_erealLog_norm_clmCocycle_div`, `stepCocycle`, `stepCocycle_def`,
  `stepCocycle_zero`, `stepCocycle_succ`, `linearizedSGDIterate_sub_eq_stepCocycle`,
  `ae_tendsto_log_norm_stepCocycle_div`, `tendsto_integral_log_norm_stepCocycle_div`.
- Theorem 3 (`lines 282--284`) & Appendix B.3 (`lines 785--809`):
  `isProbabilisticallyStable_of_maximalLyapunovExponent_neg`,
  `maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable`,
  `probabilisticStability_forall_iff_maximalLyapunovExponent_neg`,
  `exists_lyapunov_probabilisticallyStable_witness`,
  `exists_singular_lyapunov_probabilisticallyStable_witness`.
- Eq. (10) (`lines 289--292`): `log_le_maximalLyapunovExponent_le_log`,
  `log_lt_maximalLyapunovExponent_lt_log`.
- Largest-eigenvalue stability condition & counterexample (`lines 296--297`):
  `probabilisticStability_of_expectation_log_norm_le_neg`,
  `errata_largest_eigenvalue_counterexample`.

## Formalization Notes

- **Largest-eigenvalue stability claim in Section 4.4 (`version5_arxiv.tex:296`)**: the text
  asserts that if $h^*(x)$ is the largest eigenvalue of $\hat{H}(x)$ with $1 - h^*(x) > 0$ for all
  $x$ and $\mathbb{E}_x[\log|1 - \lambda h^*(x)|] < 0$, then $\theta_t \to_p 0$. This fails when
  $\hat{H}(x)$ has a negative eigenvalue $h_-(x)$ with $|1 - \lambda h_-(x)| > 1$, as verified by
  `errata_largest_eigenvalue_counterexample` on $\mathbb{R}^2$ with $\hat{H} = \mathrm{diag}(1/2,
  -1)$ ($h^* = 1/2$) and $\lambda = 1$; the true sufficient condition $\|I - \lambda \hat{H}_0\|
  \le |1 - \lambda h^*|$ a.s. is proved in
  `probabilisticStability_of_expectation_log_norm_le_neg`.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

/-! ### 1. Furstenberg--Kesten Convergence for General I.I.D. Step Operators (Eqs. (9), (43)) -/

section FurstenbergKestenIID

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward product cocycle $F_t(\omega) = A_{t-1}(\omega) \cdots A_0(\omega)$ associated with a
sequence of invertible step operators `A : ℕ → Ω → E ≃L[ℝ] E`, realized as `operatorCocycle` along
the one-sided path shift `TauCeti.Probability.shift`. -/
@[expose] noncomputable def stepCocycle (A : ℕ → Ω → E ≃L[ℝ] E) (t : ℕ) (ω : Ω) : E →L[ℝ] E :=
  operatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0) t (fun k ↦ A k ω)

/-- Definitional expansion of `stepCocycle`. -/
lemma stepCocycle_def (A : ℕ → Ω → E ≃L[ℝ] E) (t : ℕ) (ω : Ω) :
    stepCocycle A t ω =
      operatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0) t (fun k ↦ A k ω) :=
  rfl

private lemma shift_iterate_apply {α : Type*} (x : ℕ → α) (t k : ℕ) :
    ((TauCeti.Probability.shift α)^[t] x) k = x (k + t) := by
  induction t generalizing x k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, TauCeti.Probability.shift_apply, ← add_assoc]

/-- At horizon `t = 0`, `stepCocycle A 0 ω` is the identity operator
`ContinuousLinearMap.id ℝ E`. -/
@[simp, grind =]
lemma stepCocycle_zero (A : ℕ → Ω → E ≃L[ℝ] E) (ω : Ω) :
    stepCocycle A 0 ω = ContinuousLinearMap.id ℝ E := rfl

/-- One-step forward multiplication `stepCocycle A (t + 1) ω = (A t ω) ∘ (stepCocycle A t ω)`. -/
@[simp, grind =]
lemma stepCocycle_succ (A : ℕ → Ω → E ≃L[ℝ] E) (t : ℕ) (ω : Ω) :
    stepCocycle A (t + 1) ω = (A t ω : E →L[ℝ] E).comp (stepCocycle A t ω) := by
  rw [stepCocycle_def, operatorCocycle_succ, stepCocycle_def]
  have h0 : ((TauCeti.Probability.shift (E ≃L[ℝ] E))^[t] (fun k ↦ A k ω)) 0 = A t ω := by
    simpa only [zero_add] using shift_iterate_apply (fun k ↦ A k ω) t 0
  rw [h0]

/-- Centered deviation identity `θ_t(ω) - θ_star = stepCocycle A t ω (θ₀ - θ_star)` whenever
`(A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω`. -/
theorem linearizedSGDIterate_sub_eq_stepCocycle (A : ℕ → Ω → E ≃L[ℝ] E)
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star =
      stepCocycle A t ω (θ₀ - θ_star) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [linearizedSGDIterate_sub_succ, ih, stepCocycle_succ, ContinuousLinearMap.comp_apply,
      hstep k ω]

private lemma measurable_posLog : Measurable Real.posLog :=
  measurable_const.sup Real.measurable_log

private lemma clmCocycle_path_eval (B : ℕ → Ω → E →L[ℝ] E) (t : ℕ) (ω : Ω) :
    clmCocycle (fun k z ↦ z k) t (fun j ↦ B j ω) = clmCocycle B t ω := by
  induction t with
  | zero => rfl
  | succ m ih => simp only [clmCocycle_succ, ih]

private lemma measurable_clmCocycle_path [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] (n : ℕ) :
    Measurable (fun y : ℕ → E →L[ℝ] E ↦ clmCocycle (fun t z ↦ z t) n y) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have hcomp : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp.measurable.comp ((measurable_pi_apply k).prodMk ih)

private lemma clmCocycle_path_add (m n : ℕ) (y : ℕ → E →L[ℝ] E) :
    clmCocycle (fun t z ↦ z t) (m + n) y =
      (clmCocycle (fun t z ↦ z t) n ((TauCeti.Probability.shift (E →L[ℝ] E))^[m] y)).comp
        (clmCocycle (fun t z ↦ z t) m y) := by
  rw [clmCocycle_add]
  congr 1
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [clmCocycle_succ]
    rw [ih, shift_iterate_apply, add_comm k m]

private lemma max_erealLog_norm_toReal_zero (M : E →L[ℝ] E) :
    max (erealLog ‖M‖).toReal 0 = Real.posLog ‖M‖ := by
  by_cases h0 : ‖M‖ = 0
  · simp [h0, Real.posLog_def]
  · have hpos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm h0)
    rw [erealLog_of_pos hpos, EReal.toReal_coe]
    simp [Real.posLog_def, max_comm]

private lemma isExtendedSubadditiveCocycle_erealLog_clmPath [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    {Q : Measure (E →L[ℝ] E)} [IsProbabilityMeasure Q]
    (hint : Integrable (fun M : E →L[ℝ] E ↦ Real.posLog ‖M‖) Q) :
    IsExtendedSubadditiveCocycle (TauCeti.Probability.shift (E →L[ℝ] E))
      (fun n (y : ℕ → E →L[ℝ] E) ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖)
      (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  refine IsExtendedSubadditiveCocycle.of_forall_le ?_ ?_ ?_ ?_
  · intro n _; exact measurable_erealLog.comp (measurable_clmCocycle_path n).norm
  · intro n _ y; exact erealLog_ne_top _
  · have heq : (fun y : ℕ → E →L[ℝ] E ↦
        max (erealLog ‖clmCocycle (fun t z ↦ z t) 1 y‖).toReal 0) =
        fun y ↦ Real.posLog ‖y 0‖ := by
      ext y; exact max_erealLog_norm_toReal_zero (y 0)
    rw [heq]
    have hmap0 : (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun y : ℕ → E →L[ℝ] E ↦ y 0) = Q :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) 0
    have hsm : StronglyMeasurable (fun M : E →L[ℝ] E ↦ Real.posLog ‖M‖) :=
      (measurable_posLog.comp continuous_norm.measurable).stronglyMeasurable
    rw [← hmap0] at hint
    exact (integrable_map_measure hsm.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint
  · intro m n _ _ y
    rw [clmCocycle_path_add]
    let fm := clmCocycle (fun t z ↦ z t) m y
    let fn := clmCocycle (fun t z ↦ z t) n ((TauCeti.Probability.shift (E →L[ℝ] E))^[m] y)
    have hnorm : ‖fn.comp fm‖ ≤ ‖fn‖ * ‖fm‖ := ContinuousLinearMap.opNorm_comp_le _ _
    calc erealLog ‖fn.comp fm‖
        ≤ erealLog (‖fn‖ * ‖fm‖) := erealLog_mono hnorm
      _ = erealLog ‖fn‖ + erealLog ‖fm‖ := erealLog_mul (norm_nonneg _) (norm_nonneg _)
      _ = erealLog ‖fm‖ + erealLog ‖fn‖ := add_comm _ _

private lemma maximalLyapunovExponent_lt_top_and_ae_eq
    [MeasurableSpace (E →L[ℝ] E)] {Q : Measure (E →L[ℝ] E)} [IsProbabilityMeasure Q] :
    maximalLyapunovExponent Q < ⊤ ∧
      extendedSubadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E))
        (fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖)
        (Measure.infinitePi fun _ : ℕ ↦ Q) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ Q]
        fun _ ↦ maximalLyapunovExponent Q := by
  let μ_path : Measure (ℕ → E →L[ℝ] E) := Measure.infinitePi fun _ : ℕ ↦ Q
  let F : ℕ → (ℕ → E →L[ℝ] E) → EReal :=
    fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖
  let L : (ℕ → E →L[ℝ] E) → EReal :=
    extendedSubadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E)) F μ_path
  let Λ : EReal := maximalLyapunovExponent Q
  have herg : Ergodic (TauCeti.Probability.shift (E →L[ℝ] E)) μ_path :=
    Measure.ergodic_shift_infinitePi_const Q
  have hL_meas : Measurable L := measurable_extendedSubadditiveLimit _ _ _
  have hset_prob : ∀ c : EReal, μ_path {x | L x ≤ c} = 0 ∨ μ_path {x | L x ≤ c} = 1 := by
    intro c
    have hs : MeasurableSet {x | L x ≤ c} := hL_meas measurableSet_Iic
    have hpre : (TauCeti.Probability.shift (E →L[ℝ] E)) ⁻¹' {x | L x ≤ c} = {x | L x ≤ c} := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, L, extendedSubadditiveLimit_comp_apply]
    exact herg.toPreErgodic.prob_eq_zero_or_one hs.nullMeasurableSet (by rw [hpre])
  have hΛ_lt_top : Λ < ⊤ := by
    have huniv : (⋃ k : ℕ, {x | L x ≤ (k : EReal)}) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      have hlt := extendedSubadditiveLimit_lt_top (TauCeti.Probability.shift (E →L[ℝ] E)) F μ_path x
      by_cases hbot : L x = ⊥
      · exact ⟨0, by rw [hbot]; exact bot_le⟩
      · have hr : ((L x).toReal : EReal) = L x := EReal.coe_toReal hlt.ne hbot
        refine ⟨Int.toNat ⌈(L x).toReal⌉, ?_⟩
        rw [← hr]
        exact EReal.coe_le_coe_iff.mpr
          ((Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat ⌈(L x).toReal⌉))
    have hne0 : ∃ k : ℕ, μ_path {x | L x ≤ (k : EReal)} ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero := measure_iUnion_null hall
      rw [huniv, measure_univ] at hzero; exact one_ne_zero hzero
    rcases hne0 with ⟨k, hk⟩
    exact (sInf_le ((hset_prob (k : EReal)).resolve_left hk) : Λ ≤ (k : EReal)).trans_lt
      (EReal.coe_lt_top k)
  refine ⟨hΛ_lt_top, ?_⟩
  have hae_le : ∀ᵐ x ∂μ_path, L x ≤ Λ := by
    have hrat : ∀ q : ℚ, Λ < ((q : ℝ) : EReal) → ∀ᵐ x ∂μ_path, L x ≤ ((q : ℝ) : EReal) := by
      intro q hq
      obtain ⟨c, hc1, hcq⟩ := sInf_lt_iff.mp hq
      have h1 : μ_path (L ⁻¹' Iic ((q : ℝ) : EReal)) = 1 :=
        le_antisymm prob_le_one
          (hc1.symm.trans_le (measure_mono fun x (hx : L x ≤ c) ↦ hx.trans hcq.le))
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (hL_meas measurableSet_Iic)).mpr h1
    have hall_le : ∀ q : ℚ, ∀ᵐ x ∂μ_path, Λ < ((q : ℝ) : EReal) → L x ≤ ((q : ℝ) : EReal) :=
      fun q ↦ if hq : Λ < ((q : ℝ) : EReal)
        then (hrat q hq).mono fun _ hx _ ↦ hx
        else Eventually.of_forall fun _ h ↦ absurd h hq
    refine (ae_all_iff.mpr hall_le).mono fun x hx ↦ ?_
    by_contra hnot
    have hgt : Λ < L x := lt_of_not_ge hnot
    have hlt_top :=
      extendedSubadditiveLimit_lt_top (TauCeti.Probability.shift (E →L[ℝ] E)) F μ_path x
    have hr : ((L x).toReal : EReal) = L x := EReal.coe_toReal hlt_top.ne (bot_le.trans_lt hgt).ne'
    rcases (lt_or_eq_of_le (bot_le : ⊥ ≤ Λ)) with hΛ_gt_bot | hΛ_bot
    · have ha : (Λ.toReal : EReal) = Λ := EReal.coe_toReal hΛ_lt_top.ne hΛ_gt_bot.ne'
      rw [← ha, ← hr, EReal.coe_lt_coe_iff] at hgt
      obtain ⟨q, haq, hqr⟩ := exists_rat_btwn hgt
      have hxq := hx q (by rw [← ha, EReal.coe_lt_coe_iff]; exact haq)
      rw [← hr, EReal.coe_le_coe_iff] at hxq; linarith
    · obtain ⟨q, hqr⟩ := exists_rat_lt (L x).toReal
      have hxq := hx q (by rw [← hΛ_bot]; exact EReal.bot_lt_coe _)
      rw [← hr, EReal.coe_le_coe_iff] at hxq; linarith
  have hae_ge : ∀ᵐ x ∂μ_path, Λ ≤ L x := by
    have hrat : ∀ q : ℚ, ((q : ℝ) : EReal) < Λ → ∀ᵐ x ∂μ_path, ((q : ℝ) : EReal) < L x := by
      intro q hq
      have h0 := (hset_prob ((q : ℝ) : EReal)).resolve_right fun h1 ↦ not_le_of_gt hq (sInf_le h1)
      rw [ae_iff]; convert h0 using 2; ext x; simp
    have hall_gt : ∀ q : ℚ, ∀ᵐ x ∂μ_path, ((q : ℝ) : EReal) < Λ → ((q : ℝ) : EReal) < L x :=
      fun q ↦ if hq : ((q : ℝ) : EReal) < Λ
        then (hrat q hq).mono fun _ hx _ ↦ hx
        else Eventually.of_forall fun _ h ↦ absurd h hq
    refine (ae_all_iff.mpr hall_gt).mono fun x hx ↦ ?_
    by_contra hnot
    have hlt : L x < Λ := lt_of_not_ge hnot
    have ha : (Λ.toReal : EReal) = Λ :=
      EReal.coe_toReal hΛ_lt_top.ne (bot_le.trans_lt hlt).ne'
    rcases eq_or_ne (L x) ⊥ with hbot | hne_bot
    · obtain ⟨q, hqa⟩ := exists_rat_lt Λ.toReal
      have hxq := hx q (by rw [← ha, EReal.coe_lt_coe_iff]; exact hqa)
      rw [hbot] at hxq; exact not_lt_bot hxq
    · have hr : ((L x).toReal : EReal) = L x :=
        EReal.coe_toReal (hlt.trans hΛ_lt_top).ne hne_bot
      rw [← hr, ← ha, EReal.coe_lt_coe_iff] at hlt
      obtain ⟨q, hrq, hqa⟩ := exists_rat_btwn hlt
      have hxq := hx q (by rw [← ha, EReal.coe_lt_coe_iff]; exact hqa)
      rw [← hr, EReal.coe_lt_coe_iff] at hxq; linarith
  filter_upwards [hae_le, hae_ge] with x h1 h2; exact le_antisymm h1 h2

private lemma pathLaw_eq_infinitePi_clm [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace (E →L[ℝ] E)]
    {B : ℕ → Ω → E →L[ℝ] E} (hindep : iIndepFun B P)
    (hident : ∀ t, IdentDistrib (B t) (B 0) P P) :
    P.map (fun ω k ↦ B k ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (B 0)) := by
  have hB_meas : ∀ n, AEMeasurable (B n) P := fun n ↦ (hident n).aemeasurable_fst
  rw [hindep.map_fun_eq_infinitePi_map₀' hB_meas]
  congr 1; ext n : 1; exact (hident n).map_eq

/-- **General Furstenberg--Kesten almost-sure convergence for i.i.d. (possibly singular) step
operators (Eqs. (9), (43)).** Under i.i.d. continuous linear step operators
`B : ℕ → Ω → E →L[ℝ] E` with `Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) P`, the extended
normalized log operator norm `erealLog ‖clmCocycle B t ω‖ / (t : EReal)` converges `P`-almost
surely in `[-\infty, \infty)` to `maximalLyapunovExponent (P.map (B 0))`. -/
theorem ae_tendsto_erealLog_norm_clmCocycle_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {B : ℕ → Ω → E →L[ℝ] E} (hindep : iIndepFun B P)
    (hident : ∀ t, IdentDistrib (B t) (B 0) P P)
    (hint : Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ erealLog ‖clmCocycle B t ω‖ / (t : EReal)) atTop
        (𝓝 (maximalLyapunovExponent (P.map (B 0)))) := by
  have hB0_meas : AEMeasurable (B 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure (P.map (B 0)) :=
    (Measure.isProbabilityMeasure_map_iff hB0_meas).mpr inferInstance
  have hsm : StronglyMeasurable (fun M : E →L[ℝ] E ↦ Real.posLog ‖M‖) :=
    (measurable_posLog.comp continuous_norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun M : E →L[ℝ] E ↦ Real.posLog ‖M‖) (P.map (B 0)) :=
    (integrable_map_measure hsm.aestronglyMeasurable hB0_meas).mpr hint
  have hcoc := isExtendedSubadditiveCocycle_erealLog_clmPath (E := E) hint_Q
  have hmp : MeasurePreserving (TauCeti.Probability.shift (E →L[ℝ] E))
      (Measure.infinitePi fun _ : ℕ ↦ P.map (B 0))
      (Measure.infinitePi fun _ : ℕ ↦ P.map (B 0)) :=
    (Measure.ergodic_shift_infinitePi_const (P.map (B 0))).toMeasurePreserving
  have hae_lim := ae_tendsto_extendedSubadditiveLimit hmp hcoc
  have hae_const := (maximalLyapunovExponent_lt_top_and_ae_eq (E := E) (Q := P.map (B 0))).2
  have hae_path : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ P.map (B 0)),
      Tendsto (fun t : ℕ ↦ erealLog ‖clmCocycle (fun k z ↦ z k) t y‖ / (t : EReal)) atTop
        (𝓝 (maximalLyapunovExponent (P.map (B 0)))) := by
    filter_upwards [hae_lim, hae_const] with y hy_lim hy_eq
    simpa only [hy_eq] using hy_lim
  rw [← pathLaw_eq_infinitePi_clm hindep hident] at hae_path
  have hae := ae_of_ae_map (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst) hae_path
  refine hae.mono fun ω hω ↦ ?_
  simpa only [clmCocycle_path_eval] using hω

/-- Truncated finite-horizon subadditive upper bound for the extended maximal Lyapunov exponent:
for any i.i.d. (possibly singular) `B : ℕ → Ω → E →L[ℝ] E` with `Real.posLog ‖B 0‖` integrable,
and for every truncation level `M : ℕ` and horizon `k ≥ 1`,
`maximalLyapunovExponent (P.map (B 0)) ≤` the `k`-normalized truncated log-norm integral. -/
theorem maximalLyapunovExponent_le_integral_truncated_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {B : ℕ → Ω → E →L[ℝ] E} (hindep : iIndepFun B P)
    (hident : ∀ t, IdentDistrib (B t) (B 0) P P)
    (hint : Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) P)
    (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    maximalLyapunovExponent (P.map (B 0)) ≤
      (((∫ ω, (max (erealLog ‖clmCocycle B k ω‖)
        ((-(M : ℝ) * (k : ℝ) : ℝ) : EReal)).toReal ∂P) / (k : ℝ) : ℝ) : EReal) := by
  let Q : Measure (E →L[ℝ] E) := P.map (B 0)
  have hB0_meas : AEMeasurable (B 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hB0_meas).mpr inferInstance
  have hsm : StronglyMeasurable (fun M' : E →L[ℝ] E ↦ Real.posLog ‖M'‖) :=
    (measurable_posLog.comp continuous_norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun M' : E →L[ℝ] E ↦ Real.posLog ‖M'‖) Q :=
    (integrable_map_measure hsm.aestronglyMeasurable hB0_meas).mpr hint
  have hcoc := isExtendedSubadditiveCocycle_erealLog_clmPath (E := E) hint_Q
  let μ_path : Measure (ℕ → E →L[ℝ] E) := Measure.infinitePi fun _ : ℕ ↦ Q
  let F : ℕ → (ℕ → E →L[ℝ] E) → EReal :=
    fun n y ↦ erealLog ‖clmCocycle (fun t z ↦ z t) n y‖
  have herg : Ergodic (TauCeti.Probability.shift (E →L[ℝ] E)) μ_path :=
    Measure.ergodic_shift_infinitePi_const Q
  have htrunc_coc : IsSubadditiveCocycle (TauCeti.Probability.shift (E →L[ℝ] E))
      (truncatedCocycle F M) μ_path :=
    herg.toMeasurePreserving.isSubadditiveCocycle_truncatedCocycle hcoc M
  have hbdd : BddBelow ((fun n : ℕ ↦ (∫ y, truncatedCocycle F M n y ∂μ_path) / (n : ℝ)) ''
      Set.Ici 1) :=
    herg.toMeasurePreserving.bddBelow_integral_div_truncatedCocycle hcoc M
  have hae_sub := herg.subadditiveLimit_ae_eq_subadditiveConstant htrunc_coc hbdd
  have hae_const := (maximalLyapunovExponent_lt_top_and_ae_eq (E := E) (Q := Q)).2
  have hae_le : ∀ᵐ y ∂μ_path,
      maximalLyapunovExponent Q ≤ (subadditiveConstant (truncatedCocycle F M) μ_path : EReal) := by
    filter_upwards [hae_const, hae_sub] with y hy1 hy2
    have hinf_le : extendedSubadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E)) F μ_path y ≤
        (subadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E)) (truncatedCocycle F M)
          μ_path y : EReal) := by
      rw [extendedSubadditiveLimit_def]
      exact iInf_le (fun m ↦ (subadditiveLimit (TauCeti.Probability.shift (E →L[ℝ] E))
        (truncatedCocycle F m) μ_path y : EReal)) M
    rw [hy1, hy2] at hinf_le; exact hinf_le
  rcases hae_le.exists with ⟨_, hΛ_le_sub⟩
  have hsub_le := subadditiveConstant_le_integral_div hbdd hk
  have hint_eq : ∫ y, truncatedCocycle F M k y ∂μ_path =
      ∫ ω, (max (erealLog ‖clmCocycle B k ω‖)
        ((-(M : ℝ) * (k : ℝ) : ℝ) : EReal)).toReal ∂P := by
    have hpath : P.map (fun ω j ↦ B j ω) = μ_path := pathLaw_eq_infinitePi_clm hindep hident
    have hsm_trunc : StronglyMeasurable (truncatedCocycle F M k) :=
      (measurable_ereal_toReal.comp ((measurable_erealLog.comp
        (measurable_clmCocycle_path k).norm).max measurable_const)).stronglyMeasurable
    rw [← hpath, integral_map (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst)
      hsm_trunc.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [truncatedCocycle_apply, F, clmCocycle_path_eval]
  rw [hint_eq] at hsub_le
  exact hΛ_le_sub.trans (EReal.coe_le_coe_iff.mpr hsub_le)

private lemma measurable_ringInverse_clm [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] :
    Measurable (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) := by
  classical
  let U : Set (E →L[ℝ] E) := Set.range (Units.val : (E →L[ℝ] E)ˣ → (E →L[ℝ] E))
  have hopen : IsOpen U := (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpen_range
  have hcont : ContinuousOn (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U := by
    rw [continuousOn_iff]; intro x hx V hV hfxV; rcases hx with ⟨u, rfl⟩
    let invVal : (E →L[ℝ] E)ˣ → (E →L[ℝ] E) := fun w ↦ ((w⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
    have hinv_cont : Continuous invVal :=
      MulOpposite.continuous_unop.comp (continuous_snd.comp Units.continuous_embedProduct)
    let S : Set (E →L[ℝ] E)ˣ := invVal ⁻¹' V
    refine ⟨Units.val '' S,
      (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpenMap S (hinv_cont.isOpen_preimage V hV),
      ⟨u, by change invVal u ∈ V; dsimp only [invVal]; rw [← Ring.inverse_unit u]; exact hfxV, rfl⟩,
      ?_⟩
    rintro y ⟨⟨w, hwS, rfl⟩, _⟩
    change Ring.inverse (w : E →L[ℝ] E) ∈ V; rw [Ring.inverse_unit w]; exact hwS
  have hp : (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) =
      U.piecewise (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) 0 := by
    ext x : 1; by_cases hx : x ∈ U
    · simp [Set.piecewise, hx]
    · simp only [Set.piecewise, hx, ↓reduceIte, Pi.zero_apply]; exact Ring.inverse_non_unit x hx
  rw [hp]; exact hcont.measurable_piecewise continuousOn_const hopen.measurableSet

private lemma measurable_coe_symm_of_measurable_coe [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) :
    Measurable (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) := by
  have heq : (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) =
      Ring.inverse ∘ (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)) := by
    ext e : 1
    change (e.symm : E →L[ℝ] E) = Ring.inverse (e : E →L[ℝ] E)
    have hunit : (e.toUnit : E →L[ℝ] E) = (e : E →L[ℝ] E) := rfl
    have hinv : ((e.toUnit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = (e.symm : E →L[ℝ] E) := rfl
    rw [← hunit, Ring.inverse_unit, hinv]
  rw [heq]; exact measurable_ringInverse_clm.comp hcoe_meas

private lemma pathLaw_eq_infinitePi_const [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace (E ≃L[ℝ] E)] {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P) :
    TauCeti.Probability.pathLaw P A = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
  rw [TauCeti.Probability.pathLaw_def,
    hindep.map_fun_eq_infinitePi_map₀' fun n ↦ (hident n).aemeasurable_fst]
  congr 1; ext n : 1; exact (hident n).map_eq

private lemma integrable_log_norm_map_coord0 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableSpace (E ≃L[ℝ] E)]
    {f : (E ≃L[ℝ] E) → E →L[ℝ] E} (hf_meas : Measurable f)
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P)
    (hint : Integrable (fun ω ↦ Real.log ‖f (A 0 ω)‖) P) :
    Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖f (x 0)‖)
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hsm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖f e‖) :=
    (Real.measurable_log.comp hf_meas.norm).stronglyMeasurable
  have hint_Q := (integrable_map_measure hsm.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint
  rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map (A 0)) 0] at hint_Q
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp hint_Q

private lemma integral_log_norm_stepCocycle_eq [MeasurableSpace Ω] {P : Measure Ω}
    [FiniteDimensional ℝ E] [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P) (t : ℕ) :
    ∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P =
      ∫ x, logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun y ↦ y 0) t x
        ∂(Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hpath : P.map (fun ω k ↦ A k ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
    rw [← TauCeti.Probability.pathLaw_def]; exact pathLaw_eq_infinitePi_const hindep hident
  have hm := hcoord0_sm.measurable_logOperatorCocycle TauCeti.Probability.measurable_shift t
  rw [← hpath, integral_map (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst)
    hm.aestronglyMeasurable]
  rfl

private lemma maximalLyapunovExponent_map_coe_eq_subadditiveConstant
    [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {Q : Measure (E ≃L[ℝ] E)} [IsProbabilityMeasure Q]
    (hint_Q : Integrable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) Q)
    (hint_symm : Integrable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) Q) :
    maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) =
      (subadditiveConstant
        (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun y ↦ y 0))
        (Measure.infinitePi fun _ : ℕ ↦ Q) : EReal) := by
  let μE : Measure (ℕ → E ≃L[ℝ] E) := Measure.infinitePi fun _ : ℕ ↦ Q
  let coeCLM : (E ≃L[ℝ] E) → (E →L[ℝ] E) := fun e ↦ (e : E →L[ℝ] E)
  let B : ℕ → (ℕ → E ≃L[ℝ] E) → E →L[ℝ] E := fun t y ↦ coeCLM (y t)
  have hindep : iIndepFun B μE :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ coeCLM) (fun _ ↦ hcoe_meas)
  have hident : ∀ t, IdentDistrib (B t) (B 0) μE μE := by
    intro t
    have hmpt := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t
    have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
    refine ⟨(hcoe_meas.comp (measurable_pi_apply t)).aemeasurable,
      (hcoe_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change μE.map (coeCLM ∘ Function.eval t) = μE.map (coeCLM ∘ Function.eval 0)
    rw [← Measure.map_map hcoe_meas hmpt.measurable, ← Measure.map_map hcoe_meas hmp0.measurable,
      hmpt.map_eq, hmp0.map_eq]
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
  have heval0 : Measurable (Function.eval 0 : (ℕ → E ≃L[ℝ] E) → E ≃L[ℝ] E) := measurable_pi_apply 0
  have hmapB0 : μE.map (B 0) = Q.map coeCLM := by
    change μE.map (coeCLM ∘ Function.eval 0) = Q.map coeCLM
    rw [← Measure.map_map hcoe_meas hmp0.measurable, hmp0.map_eq]
  have hint_pos : Integrable (fun y : ℕ → E ≃L[ℝ] E ↦ Real.posLog ‖B 0 y‖) μE := by
    have hint_posQ : Integrable (fun e : E ≃L[ℝ] E ↦ Real.posLog ‖coeCLM e‖) Q :=
      ((integrable_const (0 : ℝ)).sup hint_Q).congr
        (Eventually.of_forall fun e ↦ by dsimp only [coeCLM]; simp [Real.posLog_def])
    rw [← hmp0.map_eq] at hint_posQ
    exact (integrable_map_measure ((measurable_posLog.comp
      hcoe_meas.norm).stronglyMeasurable.aestronglyMeasurable) heval0.aemeasurable).mp hint_posQ
  have hae1 := ae_tendsto_erealLog_norm_clmCocycle_div (E := E) hindep hident hint_pos
  rw [hmapB0] at hae1
  have herg : Ergodic (TauCeti.Probability.shift (E ≃L[ℝ] E)) μE :=
    Measure.ergodic_shift_infinitePi_const Q
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hint_x0 : Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖(x 0 : E →L[ℝ] E)‖) μE := by
    rw [← hmp0.map_eq] at hint_Q
    exact (integrable_map_measure ((Real.measurable_log.comp
      hcoe_meas.norm).stronglyMeasurable.aestronglyMeasurable) heval0.aemeasurable).mp hint_Q
  have hint_x0_symm :
      Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖((x 0).symm : E →L[ℝ] E)‖) μE := by
    have hsymm := measurable_coe_symm_of_measurable_coe hcoe_meas
    rw [← hmp0.map_eq] at hint_symm
    exact (integrable_map_measure ((Real.measurable_log.comp
      hsymm.norm).stronglyMeasurable.aestronglyMeasurable) heval0.aemeasurable).mp hint_symm
  have hae2 := herg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
    hcoord0_sm.aestronglyMeasurable hint_x0 hint_x0_symm
  rcases (hae1.and hae2).exists with ⟨y, hy1, hy2⟩
  have hcoc_eq : ∀ t : ℕ,
      clmCocycle B t y =
        operatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun z ↦ z 0) t y := by
    intro t; induction t with
    | zero => rfl
    | succ m ih =>
      rw [clmCocycle_succ, operatorCocycle_succ, ih]
      have hs : ((TauCeti.Probability.shift (E ≃L[ℝ] E))^[m] y) 0 = y m := by
        simpa only [zero_add] using shift_iterate_apply y m 0
      rw [hs]
  have hy2' :
      Tendsto (fun t : ℕ ↦ erealLog ‖clmCocycle B t y‖ / (t : EReal)) atTop
        (𝓝 ((subadditiveConstant
          (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun z ↦ z 0)) μE : ℝ) :
          EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto _).comp hy2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have hpos := norm_operatorCocycle_pos (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun z ↦ z 0) t y
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_def, hcoc_eq t, logOperatorCocycle_def, erealLog_of_pos hpos,
      EReal.coe_div, EReal.coe_natCast]
  exact tendsto_nhds_unique hy1 hy2'

private lemma maximalLyapunovExponent_map_A0_eq_subadditiveConstant
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E))) =
      (subadditiveConstant
        (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun y ↦ y 0))
        (Measure.infinitePi fun _ : ℕ ↦ P.map (A 0)) : EReal) := by
  have hmapA0 :=
    AEMeasurable.map_map_of_aemeasurable hcoe_meas.aemeasurable hident0.aemeasurable_fst
  have hsm_A : StronglyMeasurable
      (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hcoe_meas.norm).stronglyMeasurable
  have hint_Q :=
    (integrable_map_measure hsm_A.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint_A
  have hsm_symm : StronglyMeasurable
      (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp
      (measurable_coe_symm_of_measurable_coe hcoe_meas).norm).stronglyMeasurable
  have hint_symmQ :=
    (integrable_map_measure hsm_symm.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint_symm
  have : IsProbabilityMeasure (P.map (A 0)) :=
    (Measure.isProbabilityMeasure_map_iff hident0.aemeasurable_fst).mpr inferInstance
  rw [show P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E)) =
    (P.map (A 0)).map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)) from hmapA0.symm]
  exact maximalLyapunovExponent_map_coe_eq_subadditiveConstant hcoe_meas hint_Q hint_symmQ

private lemma stepCocycle_ergodic_setup [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    Ergodic (TauCeti.Probability.shift (E ≃L[ℝ] E))
        (Measure.infinitePi fun _ : ℕ ↦ P.map (A 0)) ∧
      AEStronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E))
        (Measure.infinitePi fun _ : ℕ ↦ P.map (A 0)) ∧
      Integrable (fun y : ℕ → E ≃L[ℝ] E ↦ Real.log ‖(y 0 : E →L[ℝ] E)‖)
        (Measure.infinitePi fun _ : ℕ ↦ P.map (A 0)) ∧
      Integrable (fun y : ℕ → E ≃L[ℝ] E ↦ Real.log ‖((y 0).symm : E →L[ℝ] E)‖)
        (Measure.infinitePi fun _ : ℕ ↦ P.map (A 0)) := by
  have : IsProbabilityMeasure (P.map (A 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  exact ⟨Measure.ergodic_shift_infinitePi_const (P.map (A 0)),
    (hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)).aestronglyMeasurable,
    integrable_log_norm_map_coord0 hcoe_meas (hident 0) hint_A,
    integrable_log_norm_map_coord0 (measurable_coe_symm_of_measurable_coe hcoe_meas) (hident 0)
      hint_symm⟩

/-- **Furstenberg--Kesten almost-sure convergence for i.i.d. invertible step operators (Eq. (9),
Appendix B.3, Eq. (43), lines 773--803).** Under i.i.d. invertible step operators `A` with
integrable `Real.log ‖A 0‖` and `Real.log ‖(A 0).symm‖`, the normalized log operator norm
`Real.log ‖stepCocycle A t ω‖ / t` converges `P`-almost surely (coerced into `EReal`) to
`maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E)))`. -/
theorem ae_tendsto_log_norm_stepCocycle_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ ((Real.log ‖stepCocycle A t ω‖ / (t : ℝ) : ℝ) : EReal)) atTop
        (𝓝 (maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E))))) := by
  obtain ⟨herg, hsm, hint1, hint2⟩ := stepCocycle_ergodic_setup hcoe_meas hident hint_A hint_symm
  have hae_path := herg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant hsm hint1 hint2
  have hΛ_eq := maximalLyapunovExponent_map_A0_eq_subadditiveConstant hcoe_meas (hident 0)
    hint_A hint_symm
  have hpath : P.map (fun ω k ↦ A k ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
    rw [← TauCeti.Probability.pathLaw_def]; exact pathLaw_eq_infinitePi_const hindep hident
  rw [← hpath] at hae_path
  refine (ae_of_ae_map (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst) hae_path).mono
    fun ω hω ↦ ?_
  rw [hΛ_eq]
  simpa only [Function.comp_def, stepCocycle_def, logOperatorCocycle_def, hpath] using
    (continuous_coe_real_ereal.tendsto _).comp hω

/-- **Furstenberg--Kesten expectation convergence (Eqs. (9), (43)).** Under the hypotheses of
`ae_tendsto_log_norm_stepCocycle_div`, the normalized expected log operator norm
`(∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P) / t` converges (in `EReal`) to
`maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E)))`. -/
theorem tendsto_integral_log_norm_stepCocycle_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    Tendsto (fun t : ℕ ↦ (((∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P) / (t : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E))))) := by
  obtain ⟨herg, hsm, hint1, hint2⟩ := stepCocycle_ergodic_setup hcoe_meas hident hint_A hint_symm
  have htend := herg.toMeasurePreserving.tendsto_integral_logOperatorCocycle_div hsm hint1 hint2
  rw [maximalLyapunovExponent_map_A0_eq_subadditiveConstant hcoe_meas (hident 0) hint_A hint_symm]
  simpa only [Function.comp_def, integral_log_norm_stepCocycle_eq hcoe_meas hindep hident] using
    (continuous_coe_real_ereal.tendsto _).comp htend

/-- Subadditive upper bound `maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E))) ≤
((∫ ω, Real.log ‖stepCocycle A k ω‖ ∂P) / k : EReal)` at every finite horizon `k ≥ 1`. -/
theorem maximalLyapunovExponent_map_le_integral_log_stepCocycle_div [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {k : ℕ} (hk : 1 ≤ k) :
    maximalLyapunovExponent (P.map (fun ω ↦ (A 0 ω : E →L[ℝ] E))) ≤
      (((∫ ω, Real.log ‖stepCocycle A k ω‖ ∂P) / (k : ℝ) : ℝ) : EReal) := by
  obtain ⟨herg, hsm, hint1, hint2⟩ := stepCocycle_ergodic_setup hcoe_meas hident hint_A hint_symm
  have hle := subadditiveConstant_le_integral_div
    (herg.toMeasurePreserving.bddBelow_integral_logOperatorCocycle_div hsm hint1 hint2) hk
  rw [← integral_log_norm_stepCocycle_eq hcoe_meas hindep hident k] at hle
  rw [maximalLyapunovExponent_map_A0_eq_subadditiveConstant hcoe_meas (hident 0) hint_A hint_symm]
  exact EReal.coe_le_coe_iff.mpr hle

end FurstenbergKestenIID

private lemma exists_opNorm_le_mul_sup_finBasis (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {hfin : Nonempty (Fin (Module.finrank ℝ E))} :
    ∃ C : ℝ, 0 < C ∧ ∀ M : E →L[ℝ] E,
      ‖M‖ ≤ C * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (Module.finrank ℝ E) ↦ ‖M (Module.finBasis ℝ E i)‖) := by
  let b := Module.finBasis ℝ E
  let φ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    { toLinearMap := b.coord i, cont := (b.coord i).continuous_of_finiteDimensional }
  have hsum_nn : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (φ i)
  refine ⟨1 + ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖, by linarith, fun M ↦ ?_⟩
  set S := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (Module.finrank ℝ E) ↦ ‖M (b i)‖)
  obtain ⟨i₀⟩ := hfin
  have hS_nn : 0 ≤ S :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖M (b i)‖) (Finset.mem_univ i₀))
  refine ContinuousLinearMap.opNorm_le_bound M (by positivity) fun v ↦ ?_
  have hMv : M v = ∑ i : Fin (Module.finrank ℝ E), b.repr v i • M (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  calc ‖M v‖
      ≤ ∑ i : Fin (Module.finrank ℝ E), ‖b.repr v i • M (b i)‖ := by rw [hMv]; exact norm_sum_le _ _
    _ = ∑ i : Fin (Module.finrank ℝ E), ‖φ i v‖ * ‖M (b i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]; rfl
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), (‖φ i‖ * ‖v‖) * S := Finset.sum_le_sum fun i _ ↦
        mul_le_mul ((φ i).le_opNorm v) (Finset.le_sup' (fun j ↦ ‖M (b j)‖) (Finset.mem_univ i))
          (norm_nonneg _) (by positivity)
    _ = ((∑ i : Fin (Module.finrank ℝ E), ‖φ i‖) * S) * ‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ ((1 + ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖) * S) * ‖v‖ := by gcongr; linarith

/-! ### 2. Theorem 3: Maximal Lyapunov Exponent Criterion for Probabilistic Stability -/

section TheoremThree

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]

omit [IsProbabilityMeasure P] [Nontrivial E] in
private lemma aestronglyMeasurable_clmCocycle
    {B : ℕ → Ω → E →L[ℝ] E} (hident : ∀ t, IdentDistrib (B t) (B 0) P P) (t : ℕ) :
    AEStronglyMeasurable (clmCocycle B t) P := by
  have heq : clmCocycle B t = (fun y : ℕ → E →L[ℝ] E ↦ clmCocycle (fun k z ↦ z k) t y) ∘
      fun ω k ↦ B k ω := funext fun ω ↦ (clmCocycle_path_eval B t ω).symm
  rw [heq]
  exact (measurable_clmCocycle_path t).stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable
    (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst)

omit [Nontrivial E] in
/-- **Sufficiency direction of Theorem 3 (lines 282--284)**: for
general (possibly singular) i.i.d. step operators `I - lam • H_hat t` with
`Real.posLog ‖I - lam • H_hat 0‖` integrable, if
`maximalLyapunovExponent (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0`, then
`linearizedSGDIterate lam H_hat θ_star θ₀` is probabilistically stable at `θ_star` for every
initialization `θ₀ : E`. -/
theorem isProbabilisticallyStable_of_maximalLyapunovExponent_neg
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hindep : iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω) P)
    (hident : ∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
      (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω) P P)
    (hint : Integrable (fun ω ↦ Real.posLog ‖ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω‖) P)
    (hΛ : maximalLyapunovExponent
      (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0)
    (θ_star θ₀ : E) :
    IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  let B : ℕ → Ω → E →L[ℝ] E := fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω
  rw [isProbabilisticallyStable_def]
  have hf_meas : ∀ t : ℕ, AEStronglyMeasurable (linearizedSGDIterate lam H_hat θ_star θ₀ t) P := by
    intro t
    have heq : linearizedSGDIterate lam H_hat θ_star θ₀ t =
        fun ω ↦ θ_star + clmCocycle B t ω (θ₀ - θ_star) :=
      funext fun ω ↦
        eq_add_of_sub_eq' (linearizedSGDIterate_sub_eq_clmCocycle lam H_hat θ_star θ₀ t ω)
    rw [heq]
    exact aestronglyMeasurable_const.add
      ((ContinuousLinearMap.apply ℝ E (θ₀ - θ_star)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_clmCocycle hident t))
  refine tendstoInMeasure_of_tendsto_ae hf_meas
    ((ae_tendsto_erealLog_norm_clmCocycle_div hindep hident hint).mono fun ω hω ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun t : ℕ ↦ ‖clmCocycle B t ω‖) atTop (𝓝 0) := by
    set Λ : EReal := maximalLyapunovExponent (P.map (B 0))
    have hδ : ∃ δ : ℝ, δ < 0 ∧ Λ < (δ : EReal) := by
      rcases eq_or_ne Λ ⊥ with hbot | hne_bot
      · exact ⟨-1, by norm_num, by rw [hbot]; exact EReal.bot_lt_coe _⟩
      · set r : ℝ := Λ.toReal
        have hr : (r : EReal) = Λ :=
          EReal.coe_toReal (hΛ.trans (EReal.coe_lt_top 0)).ne hne_bot
        rw [← hr, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hΛ
        exact ⟨r / 2, by linarith, by rw [← hr, EReal.coe_lt_coe_iff]; linarith⟩
    rcases hδ with ⟨δ, hδ_neg, hΛ_lt_δ⟩
    have hdom : ∀ᶠ t : ℕ in atTop, ‖clmCocycle B t ω‖ ≤ (Real.exp δ) ^ t := by
      filter_upwards [hω.eventually (gt_mem_nhds hΛ_lt_δ), eventually_ge_atTop 1] with t ht ht1
      by_cases h0 : ‖clmCocycle B t ω‖ = 0
      · rw [h0]; exact pow_nonneg (Real.exp_pos δ).le t
      · have hpos : 0 < ‖clmCocycle B t ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hlt_real : Real.log ‖clmCocycle B t ω‖ / (t : ℝ) < δ := by
          have ht' := ht
          rw [erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div,
            EReal.coe_lt_coe_iff] at ht'
          exact ht'
        calc ‖clmCocycle B t ω‖
            = Real.exp (Real.log ‖clmCocycle B t ω‖) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (δ * (t : ℝ)) :=
              Real.exp_le_exp.mpr ((div_lt_iff₀ (Nat.cast_pos.mpr ht1)).mp hlt_real).le
          _ = (Real.exp δ) ^ t := by rw [mul_comm, Real.exp_nat_mul]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr hδ_neg))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa using hnorm_tendsto.mul_const ‖θ₀ - θ_star‖)
  rw [linearizedSGDIterate_sub_eq_clmCocycle lam H_hat θ_star θ₀ t ω]
  exact (clmCocycle B t ω).le_opNorm (θ₀ - θ_star)

/-- **Necessity direction of Theorem 3 (lines 282--284)**: for
general (possibly singular) i.i.d. step operators `I - lam • H_hat t` with
`Real.posLog ‖I - lam • H_hat 0‖` integrable, if `linearizedSGDIterate lam H_hat θ_star θ₀` is
probabilistically stable at `θ_star` for every initialization `θ₀ : E` and
`maximalLyapunovExponent (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) ≠ 0`, then
`maximalLyapunovExponent (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0`. -/
theorem maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hindep : iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω) P)
    (hident : ∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
      (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω) P P)
    (hint : Integrable (fun ω ↦ Real.posLog ‖ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω‖) P)
    (hne : maximalLyapunovExponent
      (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) ≠ 0)
    {θ_star : E}
    (hstab : ∀ θ₀ : E,
      IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star) :
    maximalLyapunovExponent
      (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0 := by
  let B : ℕ → Ω → E →L[ℝ] E := fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have hfin : Nonempty (Fin (Module.finrank ℝ E)) :=
      Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℝ) (M := E))
    let b := Module.finBasis ℝ E
    obtain ⟨C, _, hC_bound⟩ := exists_opNorm_le_mul_sup_finBasis E (hfin := hfin)
    set Λ : EReal := maximalLyapunovExponent (P.map (B 0))
    have : IsProbabilityMeasure (P.map (B 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
    have hΛ_lt_top := (maximalLyapunovExponent_lt_top_and_ae_eq (E := E) (Q := P.map (B 0))).1
    set r : ℝ := Λ.toReal
    have hr_eq : (r : EReal) = Λ := EReal.coe_toReal hΛ_lt_top.ne (bot_le.trans_lt hgt).ne'
    have hr_pos : 0 < r := by rw [← hr_eq] at hgt; exact EReal.coe_pos.mp hgt
    let E_set : ℕ → Set Ω :=
      fun t ↦ {ω | ∃ i : Fin (Module.finrank ℝ E), 1 ≤ ‖clmCocycle B t ω (b i)‖}
    let E_coord : ℕ → Fin (Module.finrank ℝ E) → Set Ω :=
      fun t i ↦ {ω | 1 ≤ ‖clmCocycle B t ω (b i)‖}
    have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, ω ∈ E_set t := by
      refine (ae_tendsto_erealLog_norm_clmCocycle_div hindep hident hint).mono fun ω hω ↦ ?_
      have hhalf : ((r / 2 : ℝ) : EReal) < Λ := by
        rw [← hr_eq, EReal.coe_lt_coe_iff]; exact half_lt_self hr_pos
      have hnorm_atTop : Tendsto (fun t : ℕ ↦ ‖clmCocycle B t ω‖) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr (half_pos hr_pos)))
        filter_upwards [hω.eventually (lt_mem_nhds hhalf), eventually_ge_atTop 1] with t ht ht1
        have hpos : 0 < ‖clmCocycle B t ω‖ := by
          by_contra hle
          rw [erealLog_of_nonpos (le_of_not_gt hle)] at ht
          have hdiv_bot : (⊥ : EReal) / (t : EReal) = ⊥ := by
            rw [EReal.div_eq_inv_mul, ← EReal.coe_natCast, ← EReal.coe_inv]
            exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr ht1)))
          rw [hdiv_bot] at ht; exact not_lt_bot ht
        have ht_real : r / 2 < Real.log ‖clmCocycle B t ω‖ / (t : ℝ) := by
          have ht' := ht
          rw [erealLog_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div,
            EReal.coe_lt_coe_iff] at ht'
          exact ht'
        calc (Real.exp (r / 2)) ^ t
            = Real.exp ((r / 2) * (t : ℝ)) := by rw [mul_comm, Real.exp_nat_mul]
          _ ≤ Real.exp (Real.log ‖clmCocycle B t ω‖) :=
              Real.exp_le_exp.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr ht1)).mp ht_real).le
          _ = ‖clmCocycle B t ω‖ := Real.exp_log hpos
      filter_upwards [hnorm_atTop.eventually_ge_atTop C] with t ht
      have hsup_ge : 1 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (Module.finrank ℝ E) ↦ ‖clmCocycle B t ω (b i)‖) := by
        nlinarith [hC_bound (clmCocycle B t ω)]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin (Module.finrank ℝ E) ↦ ‖clmCocycle B t ω (b i)‖)
      exact ⟨i, hi ▸ hsup_ge⟩
    have hE_null : ∀ t : ℕ, NullMeasurableSet (E_set t) P := fun t ↦ by
      rw [show E_set t = ⋃ i : Fin (Module.finrank ℝ E), E_coord t i by
        ext ω; simp [E_set, E_coord]]
      refine NullMeasurableSet.iUnion fun i ↦ nullMeasurableSet_le aemeasurable_const ?_
      exact ((ContinuousLinearMap.apply ℝ E (b i)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_clmCocycle hident t)).norm.aemeasurable
    have htend_one : Tendsto (fun t : ℕ ↦ P.real (E_set t)) atTop (𝓝 1) := by
      choose S hS_meas hS_ae using hE_null; simp_rw [fun t ↦ measureReal_congr (hS_ae t)]
      let ind : ℕ → Ω → ℝ := fun t ↦ (S t).indicator fun _ ↦ (1 : ℝ)
      have hind := tendsto_integral_of_dominated_convergence (F := ind) (fun _ ↦ (1 : ℝ))
        (fun t ↦ aestronglyMeasurable_const.indicator (hS_meas t)) (integrable_const (1 : ℝ))
        (fun t ↦ Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ S t <;> simp [ind, hω])
        ((hae_ev.and (ae_all_iff.mpr fun t ↦ hS_ae t)).mono fun ω ⟨hω, hiff⟩ ↦
          tendsto_const_nhds.congr' (hω.mono fun t ht ↦
            (Set.indicator_of_mem ((hiff t).mp ht) (fun _ ↦ (1 : ℝ))).symm))
      simpa only [ind, integral_indicator_const _ (hS_meas _), smul_eq_mul, mul_one,
        integral_const, probReal_univ] using hind
    have hcoord_zero : ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun t : ℕ ↦ P.real (E_coord t i)) atTop (𝓝 0) := fun i ↦ by
      have hsi := isProbabilisticallyStable_iff_measureReal_norm.mp (hstab (θ_star + b i)) 1
        zero_lt_one
      have heq : ∀ t : ℕ,
          {ω | 1 ≤ ‖linearizedSGDIterate lam H_hat θ_star (θ_star + b i) t ω - θ_star‖} =
            E_coord t i := fun t ↦ by
        ext ω; simp only [Set.mem_ofPred_eq,
          linearizedSGDIterate_sub_eq_clmCocycle lam H_hat θ_star (θ_star + b i) t ω,
          add_sub_cancel_left]; rfl
      simpa only [heq] using hsi
    have hsum_zero :
        Tendsto (fun t : ℕ ↦ ∑ i : Fin (Module.finrank ℝ E), P.real (E_coord t i)) atTop (𝓝 0) := by
      suffices ∀ s : Finset (Fin (Module.finrank ℝ E)),
          Tendsto (fun t : ℕ ↦ ∑ i ∈ s, P.real (E_coord t i)) atTop (𝓝 0) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha, add_zero] using (hcoord_zero a).add ih
    have htend_zero : Tendsto (fun t : ℕ ↦ P.real (E_set t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ by
        have hsub : E_set t ⊆ ⋃ i, E_coord t i := fun ω ⟨i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, hi⟩
        exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le (μ := P) (E_coord t)))
        hsum_zero
    exact zero_ne_one (tendsto_nhds_unique htend_zero htend_one)

/-- **Theorem 3 (lines 282--284)**: for general (possibly singular)
i.i.d. step operators `I - lam • H_hat t` with `Real.posLog ‖I - lam • H_hat 0‖` integrable,
assuming `maximalLyapunovExponent (P.map (fun ω ↦ id - lam • H_hat 0 ω)) ≠ 0`, linearized SGD
is probabilistically stable at `θ_star` for every initialization `θ₀ : E` if and only if
`maximalLyapunovExponent (P.map (fun ω ↦ id - lam • H_hat 0 ω)) < 0`. -/
theorem probabilisticStability_forall_iff_maximalLyapunovExponent_neg
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hindep : iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω) P)
    (hident : ∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
      (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω) P P)
    (hint : Integrable (fun ω ↦ Real.posLog ‖ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω‖) P)
    (hne : maximalLyapunovExponent
      (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) ≠ 0)
    (θ_star : E) :
    (∀ θ₀ : E, IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star) ↔
      maximalLyapunovExponent
        (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0 :=
  ⟨maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable hindep hident hint hne,
    fun hΛ ↦ isProbabilisticallyStable_of_maximalLyapunovExponent_neg hindep hident hint hΛ θ_star⟩

end TheoremThree

/-! ### 3. Spectral Interval Bounds and Sufficient Stability Conditions (Eq. (10)) -/

section SpectralBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] {mCLM : MeasurableSpace (E →L[ℝ] E)} [BorelSpace (E →L[ℝ] E)]
  {mCLE : MeasurableSpace (E ≃L[ℝ] E)}

/-- **Two-sided spectral interval bounds (Eq. (10), lines 289--292)**: if `0 < r_min`, `0 < r_max`,
and `Q`-almost every invertible step operator `M : E ≃L[ℝ] E` satisfies
`r_min ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹` and `‖(M : E →L[ℝ] E)‖ ≤ r_max`, then
`maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))` lies in
`[(Real.log r_min : EReal), (Real.log r_max : EReal)]`. -/
theorem log_le_maximalLyapunovExponent_le_log
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {Q : Measure (E ≃L[ℝ] E)} [IsProbabilityMeasure Q]
    {r_min r_max : ℝ} (hr_min : 0 < r_min) (hr_max : 0 < r_max)
    (hlower : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, r_min ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹)
    (hupper : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, ‖(M : E →L[ℝ] E)‖ ≤ r_max) :
    (Real.log r_min : EReal) ≤
        maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) ∧
      maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) ≤
        (Real.log r_max : EReal) := by
  let μ_path : Measure (ℕ → E ≃L[ℝ] E) := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hmp : MeasurePreserving (TauCeti.Probability.shift (E ≃L[ℝ] E)) μ_path μ_path :=
    (Measure.ergodic_shift_infinitePi_const Q).toMeasurePreserving
  have hsymm_meas := measurable_coe_symm_of_measurable_coe hcoe_meas
  have hcoe_sm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable
  have hsymm_sm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) :=
    hsymm_meas.stronglyMeasurable
  have hae_two_sided : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q,
      r_min ≤ ‖(M : E →L[ℝ] E)‖ ∧ ‖(M : E →L[ℝ] E)‖ ≤ r_max ∧
      r_max⁻¹ ≤ ‖(M.symm : E →L[ℝ] E)‖ ∧ ‖(M.symm : E →L[ℝ] E)‖ ≤ r_min⁻¹ := by
    filter_upwards [hlower, hupper] with M hlo hhi
    have hsymm_le : ‖(M.symm : E →L[ℝ] E)‖ ≤ r_min⁻¹ :=
      (le_inv_comm₀ hr_min M.norm_symm_pos).mp hlo
    have h1 := M.one_le_norm_mul_norm_symm
    have hr_min_le : r_min ≤ ‖(M : E →L[ℝ] E)‖ := by
      have hmul : 1 ≤ ‖(M : E →L[ℝ] E)‖ * r_min⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left hsymm_le (norm_nonneg _))
      rwa [← div_eq_mul_inv, one_le_div hr_min] at hmul
    have hr_max_inv_le : r_max⁻¹ ≤ ‖(M.symm : E →L[ℝ] E)‖ := by
      have hmul : 1 ≤ r_max * ‖(M.symm : E →L[ℝ] E)‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hhi (norm_nonneg _))
      rwa [inv_le_iff_one_le_mul₀ hr_max, mul_comm]
    exact ⟨hr_min_le, hhi, hr_max_inv_le, hsymm_le⟩
  have hmap0 : μ_path.map (fun x : ℕ → E ≃L[ℝ] E ↦ x 0) = Q :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) 0
  have hsm_coe : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hcoe_sm.norm.measurable).stronglyMeasurable
  have hsm_symm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hsymm_sm.norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun M : E ≃L[ℝ] E ↦ Real.log ‖(M : E →L[ℝ] E)‖) Q :=
    Integrable.mono' (integrable_const (max |Real.log r_min| |Real.log r_max|))
      hsm_coe.aestronglyMeasurable (hae_two_sided.mono fun M ⟨h1, h2, _, _⟩ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans
          (Real.log_le_log hr_min h1), (Real.log_le_log M.norm_pos h2).trans
          ((le_abs_self (Real.log r_max)).trans (le_max_right _ _))⟩)
  have hint_symm_Q : Integrable (fun M : E ≃L[ℝ] E ↦ Real.log ‖(M.symm : E →L[ℝ] E)‖) Q :=
    Integrable.mono' (integrable_const (max |Real.log r_max⁻¹| |Real.log r_min⁻¹|))
      hsm_symm.aestronglyMeasurable (hae_two_sided.mono fun M ⟨_, _, h3, h4⟩ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans
          (Real.log_le_log (inv_pos.mpr hr_max) h3), (Real.log_le_log M.norm_symm_pos h4).trans
          ((le_abs_self (Real.log r_min⁻¹)).trans (le_max_right _ _))⟩)
  have hint_x0 : Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖(x 0 : E →L[ℝ] E)‖) μ_path :=
    (integrable_map_measure hsm_coe.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp (hmap0 ▸ hint_Q)
  have hint_x0_symm :
      Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖((x 0).symm : E →L[ℝ] E)‖) μ_path :=
    (integrable_map_measure hsm_symm.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp (hmap0 ▸ hint_symm_Q)
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_sm.comp_measurable (measurable_pi_apply 0)
  rw [maximalLyapunovExponent_map_coe_eq_subadditiveConstant hcoe_meas hint_Q hint_symm_Q]
  constructor
  · have hlo_sub := hmp.neg_integral_log_symm_le_subadditiveConstant_logOperatorCocycle
      hcoord0_sm.aestronglyMeasurable hint_x0 hint_x0_symm
    have hint_eq : ∫ x, Real.log ‖((x 0).symm : E →L[ℝ] E)‖ ∂μ_path =
        ∫ M, Real.log ‖(M.symm : E →L[ℝ] E)‖ ∂Q := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hsm_symm.aestronglyMeasurable]
    have hint_le : ∫ M, Real.log ‖(M.symm : E →L[ℝ] E)‖ ∂Q ≤ Real.log r_min⁻¹ :=
      (integral_mono_ae hint_symm_Q (integrable_const _)
        (hae_two_sided.mono fun M ⟨_, _, _, h4⟩ ↦ Real.log_le_log M.norm_symm_pos h4)).trans_eq
        (by simp)
    rw [hint_eq] at hlo_sub; rw [Real.log_inv] at hint_le
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have hhi_sub := hmp.subadditiveConstant_logOperatorCocycle_le_integral_log
      hcoord0_sm.aestronglyMeasurable hint_x0 hint_x0_symm
    have hint_eq : ∫ x, Real.log ‖(x 0 : E →L[ℝ] E)‖ ∂μ_path =
        ∫ M, Real.log ‖(M : E →L[ℝ] E)‖ ∂Q := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hsm_coe.aestronglyMeasurable]
    have hint_le : ∫ M, Real.log ‖(M : E →L[ℝ] E)‖ ∂Q ≤ Real.log r_max :=
      (integral_mono_ae hint_Q (integrable_const _)
        (hae_two_sided.mono fun M ⟨_, h2, _, _⟩ ↦ Real.log_le_log M.norm_pos h2)).trans_eq
        (by simp)
    rw [hint_eq] at hhi_sub; exact EReal.coe_le_coe_iff.mpr (hhi_sub.trans hint_le)

/-- **Strict two-sided spectral interval bounds (Eq. (10), lines 289--292)**: if
`0 < r_min < r_lo`, `0 < r_hi < r_max`, and `Q`-almost every invertible step operator
`M : E ≃L[ℝ] E` satisfies `r_lo ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹` and
`‖(M : E →L[ℝ] E)‖ ≤ r_hi`, then
`maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))` lies strictly in
`((Real.log r_min : EReal), (Real.log r_max : EReal))`. -/
theorem log_lt_maximalLyapunovExponent_lt_log
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {Q : Measure (E ≃L[ℝ] E)} [IsProbabilityMeasure Q]
    {r_min r_lo r_hi r_max : ℝ} (hr_min : 0 < r_min) (hr_lo : r_min < r_lo)
    (hr_hi : 0 < r_hi) (hr_max : r_hi < r_max)
    (hlower : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, r_lo ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹)
    (hupper : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, ‖(M : E →L[ℝ] E)‖ ≤ r_hi) :
    (Real.log r_min : EReal) <
        maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) ∧
      maximalLyapunovExponent (Q.map (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) <
        (Real.log r_max : EReal) := by
  obtain ⟨hlo, hhi⟩ := log_le_maximalLyapunovExponent_le_log hcoe_meas
    (hr_min.trans hr_lo) hr_hi hlower hupper
  exact ⟨(EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hr_min hr_lo)).trans_le hlo,
    hhi.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hr_hi hr_max))⟩

omit [Nontrivial E] in
/-- **Largest-eigenvalue / spectral-norm sufficient condition (lines 296--297)**: for general
(possibly singular) i.i.d. step operators `B_t = I - lam • H_hat t`, if
`‖I - lam • H_hat 0 ω‖ ≤ |1 - lam * h_star ω|` almost surely and
`∫ ω, Real.log |1 - lam * h_star ω| ∂P < 0`, then `maximalLyapunovExponent (P.map (B 0)) < 0` and
linearized SGD is probabilistically stable at `θ_star` for every initialization `θ₀ : E`. -/
theorem probabilisticStability_of_expectation_log_norm_le_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hindep : iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω) P)
    (hident : ∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
      (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω) P P)
    {h_star : Ω → ℝ}
    (hnorm_le : ∀ᵐ ω ∂P,
      ‖ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω‖ ≤ |1 - lam * h_star ω|)
    (hint_h : Integrable (fun ω ↦ Real.log |1 - lam * h_star ω|) P)
    (hlog_neg : ∫ ω, Real.log |1 - lam * h_star ω| ∂P < 0)
    (θ_star : E) :
    maximalLyapunovExponent (P.map (fun ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat 0 ω)) < 0 ∧
      ∀ θ₀ : E, IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  let B : ℕ → Ω → E →L[ℝ] E := fun t ω ↦ ContinuousLinearMap.id ℝ E - lam • H_hat t ω
  have hB0_aem : AEMeasurable (B 0) P := (hident 0).aemeasurable_fst
  have hint_pos : Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.posLog ‖B 0 ω‖) P :=
      (measurable_posLog.comp continuous_norm.measurable).aemeasurable.comp_aemeasurable
        hB0_aem |>.aestronglyMeasurable
    refine Integrable.mono' ((integrable_const (0 : ℝ)).sup hint_h) haesm
      (hnorm_le.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, Real.posLog_def]
    change max 0 (Real.log ‖B 0 ω‖) ≤ max 0 (Real.log |1 - lam * h_star ω|)
    by_cases h1 : ‖B 0 ω‖ ≤ 1
    · rw [max_eq_left (Real.log_nonpos (norm_nonneg _) h1)]; exact le_max_left 0 _
    · have hgt1 : 1 < ‖B 0 ω‖ := not_le.mp h1
      rw [max_eq_right (Real.log_pos hgt1).le]
      exact (Real.log_le_log (zero_lt_one.trans hgt1) hω).trans (le_max_right _ _)
  have htrunc_ae_sm : ∀ M : ℕ, AEStronglyMeasurable
      (fun ω ↦ (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal) P := fun M ↦
    (measurable_ereal_toReal.comp ((measurable_erealLog.comp continuous_norm.measurable).max
      measurable_const)).aemeasurable.comp_aemeasurable hB0_aem |>.aestronglyMeasurable
  have htrunc_le_posLog : ∀ M : ℕ, ∀ ω : Ω,
      (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ≤ Real.posLog ‖B 0 ω‖ := by
    intro M ω
    rw [← max_erealLog_norm_toReal_zero (B 0 ω)]
    have hM_le : ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal) ≤ (0 : EReal) :=
      EReal.coe_le_coe_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg M))
        zero_le_one)
    have hle_e := max_le_max_left (erealLog ‖B 0 ω‖) hM_le
    have h_toReal_max : (max (erealLog ‖B 0 ω‖) (0 : EReal)).toReal =
        max (erealLog ‖B 0 ω‖).toReal 0 := by
      by_cases h0 : ‖B 0 ω‖ = 0
      · simp [h0]
      · have hpos : 0 < ‖B 0 ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [erealLog_of_pos hpos, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
          EReal.toReal_coe, EReal.toReal_coe]
    rw [← h_toReal_max]
    exact EReal.toReal_le_toReal hle_e (by simp)
      (max_ne_top (erealLog_ne_top _) (EReal.coe_ne_top _))
  have htrunc_int : ∀ M : ℕ, Integrable
      (fun ω ↦ (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal) P := by
    intro M
    refine Integrable.mono' (hint_pos.add (integrable_const (M : ℝ))) (htrunc_ae_sm M)
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 : ((-(M : ℝ) : ℝ) : EReal) ≤
        max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal) := by
      simpa only [mul_one] using le_max_right (erealLog ‖B 0 ω‖)
        (((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal))
    have hlo : -(M : ℝ) ≤ (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal := by
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _)
        (max_ne_top (erealLog_ne_top _) (EReal.coe_ne_top _))
    rw [Real.norm_eq_abs, abs_le]
    have hpos_nn : 0 ≤ Real.posLog ‖B 0 ω‖ := Real.posLog_nonneg
    dsimp only [Pi.add_apply]
    exact ⟨by linarith, (htrunc_le_posLog M ω).trans (by linarith)⟩
  have htrunc_bound : ∀ M : ℕ, maximalLyapunovExponent (P.map (B 0)) ≤
      ((∫ ω, (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ∂P : ℝ) :
        EReal) := by
    intro M
    have hM := maximalLyapunovExponent_le_integral_truncated_div hindep hident hint_pos M (k := 1)
      le_rfl
    change maximalLyapunovExponent (P.map (B 0)) ≤
      (((∫ ω, (max (erealLog ‖clmCocycle B 1 ω‖)
        ((-(M : ℝ) * ((1 : ℕ) : ℝ) : ℝ) : EReal)).toReal ∂P) / ((1 : ℕ) : ℝ) : ℝ) :
        EReal) at hM
    have h1 : ∀ ω, clmCocycle B 1 ω = B 0 ω := fun ω ↦ by
      rw [clmCocycle_succ, clmCocycle_zero, ContinuousLinearMap.comp_id]
    simpa only [Nat.cast_one, div_one, h1] using hM
  have hΛ_neg : maximalLyapunovExponent (P.map (B 0)) < 0 := by
    let S₀ : Set Ω := {ω | B 0 ω = 0}
    have hS₀_null : NullMeasurableSet S₀ P :=
      hB0_aem.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const
    by_cases hS₀_pos : 0 < P S₀
    · obtain ⟨S, hS_meas, hS_ae⟩ := hS₀_null
      have hS_pos : 0 < P.real S := by
        rw [measureReal_def, measure_congr hS_ae.symm]
        exact ENNReal.toReal_pos hS₀_pos.ne' (measure_ne_top P S₀)
      let I₀ : ℝ := ∫ ω, Real.posLog ‖B 0 ω‖ ∂P
      obtain ⟨M, hM⟩ := exists_nat_gt ((I₀ + 1) / P.real S)
      have hM_mul : I₀ + 1 < (M : ℝ) * P.real S := by rwa [div_lt_iff₀ hS_pos] at hM
      have hsplit := (integral_add_compl hS_meas (htrunc_int M)).symm
      have hpart1 :
          ∫ ω in S, (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ∂P =
            -(M : ℝ) * P.real S := by
        have hae_S : ∀ᵐ ω ∂(P.restrict S),
            (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal = -(M : ℝ) := by
          have hae_eq : ∀ᵐ ω ∂(P.restrict S), ω ∈ S₀ := by
            filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hS_ae] with ω hω hiff
            exact hiff.mpr hω
          refine hae_eq.mono fun ω (hω : B 0 ω = 0) ↦ ?_
          simp only [hω, norm_zero, erealLog_zero, max_bot_left, mul_one, EReal.toReal_coe]
        rw [integral_congr_ae hae_S, setIntegral_const, smul_eq_mul, mul_comm]
      have hpart2 :
          ∫ ω in Sᶜ, (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ∂P ≤ I₀ :=
        (integral_mono ((htrunc_int M).integrableOn) hint_pos.integrableOn
          (htrunc_le_posLog M)).trans
          (setIntegral_le_integral hint_pos (Eventually.of_forall fun _ ↦ Real.posLog_nonneg))
      have hint_neg_M :
          ∫ ω, (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ∂P < 0 := by
        linarith
      exact (htrunc_bound M).trans_lt
        (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hint_neg_M)
    · have hS₀_zero : P S₀ = 0 := le_antisymm (not_lt.mp hS₀_pos) bot_le
      have hae_nz : ∀ᵐ ω ∂P, B 0 ω ≠ 0 := by rw [ae_iff]; convert hS₀_zero using 2; simp [S₀]
      let g : ℕ → Ω → ℝ := fun M ω ↦ max (Real.log |1 - lam * h_star ω|) (-(M : ℝ))
      have hg_tendsto : Tendsto (fun M : ℕ ↦ ∫ ω, g M ω ∂P) atTop
          (𝓝 (∫ ω, Real.log |1 - lam * h_star ω| ∂P)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun ω ↦ ‖Real.log |1 - lam * h_star ω|‖)
          (fun M ↦ (hint_h.aestronglyMeasurable.sup aestronglyMeasurable_const)) hint_h.norm
          (fun M ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
          by_cases hle : Real.log |1 - lam * h_star ω| ≤ -(M : ℝ)
          · have habs : abs (Real.log |1 - lam * h_star ω|) = -Real.log |1 - lam * h_star ω| :=
              abs_of_nonpos (hle.trans (neg_nonpos.mpr (Nat.cast_nonneg M)))
            dsimp only [g]; rw [max_eq_right hle, habs]; constructor <;> linarith
          · dsimp only [g]; rw [max_eq_left (not_le.mp hle).le]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · obtain ⟨M₀, hM₀⟩ := exists_nat_ge (-Real.log |1 - lam * h_star ω|)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop M₀] with M (hM : M₀ ≤ M)
          exact (max_eq_left ((neg_le_neg (Nat.cast_le.mpr hM)).trans (neg_le.mp hM₀))).symm
      obtain ⟨M, hM⟩ := (hg_tendsto.eventually (Iio_mem_nhds hlog_neg)).exists
      have hmono : ∫ ω, (max (erealLog ‖B 0 ω‖) ((-(M : ℝ) * (1 : ℝ) : ℝ) : EReal)).toReal ∂P ≤
          ∫ ω, g M ω ∂P := by
        refine integral_mono_ae (htrunc_int M) (hint_h.sup (integrable_const (-(M : ℝ)))) ?_
        filter_upwards [hae_nz, hnorm_le] with ω hnz hle
        have hpos : 0 < ‖B 0 ω‖ := norm_pos_iff.mpr hnz
        rw [erealLog_of_pos hpos, mul_one, ← EReal.coe_strictMono.monotone.map_max,
          EReal.toReal_coe]
        exact max_le_max_right (-(M : ℝ)) (Real.log_le_log hpos hle)
      exact (htrunc_bound M).trans_lt
        (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hmono.trans_lt hM)
  change maximalLyapunovExponent (P.map (B 0)) < 0 ∧ _
  exact ⟨hΛ_neg, isProbabilisticallyStable_of_maximalLyapunovExponent_neg hindep hident hint_pos
    hΛ_neg θ_star⟩

end SpectralBounds

/-- **Erratum counterexample (`version5_arxiv.tex`, Section 4.4, line 296)**: the source asserts
that if $h^*(x)$ is the largest eigenvalue of $\hat{H}(x)$ with $1 - h^*(x) > 0$ for all $x$,
then $\mathbb{E}_x[\log|1 - \lambda h^*(x)|] < 0$ implies $\theta_t \to_p 0$. On $\mathbb{R}^2$,
for the deterministic symmetric operator $\hat{H} = \mathrm{diag}(1/2, -1)$, the largest eigenvalue
is $h^* = 1/2$ with $1 - h^* > 0$ and $\mathbb{E}[\log|1 - 1 \cdot h^*|] = \log(1/2) < 0$, yet
from $\theta_0 = (0, 1)$ with $\lambda = 1$ the second coordinate grows as $\theta_{t,1} = 2^t$, so
`IsProbabilisticallyStable` fails. -/
theorem errata_largest_eigenvalue_counterexample :
    ∃ H_hat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ t ω, H_hat t ω = H_hat 0 (fun _ ↦ true)) ∧
      (∀ u v, ⟪H_hat 0 (fun _ ↦ true) u, v⟫_ℝ = ⟪u, H_hat 0 (fun _ ↦ true) v⟫_ℝ) ∧
      ((∀ v : EuclideanSpace ℝ (Fin 2),
          ⟪v, H_hat 0 (fun _ ↦ true) v⟫_ℝ ≤ (1 / 2) * ‖v‖ ^ 2) ∧
        H_hat 0 (fun _ ↦ true) (WithLp.toLp 2 ![1, 0]) =
          (1 / 2 : ℝ) • WithLp.toLp 2 ![1, 0]) ∧
      (0 < 1 - (1 / 2 : ℝ) ∧
        ∫ _ : ℕ → Bool, Real.log |1 - (1 : ℝ) * (1 / 2)| ∂bernoulliProductMeasure < 0) ∧
      ¬ IsProbabilisticallyStable bernoulliProductMeasure
          (linearizedSGDIterate 1 H_hat 0 (WithLp.toLp 2 ![0, 1])) 0 := by
  let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, -v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add, add_comm]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }
  let H_hat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ H₀
  refine ⟨H_hat, fun _ _ ↦ rfl, ?_, ⟨?_, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · intro u v; simp only [H_hat, H₀, PiLp.inner_apply, Fin.sum_univ_two,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial]; ring
  · intro v
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp only [H_hat, H₀, PiLp.inner_apply, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, hnorm]; nlinarith [sq_nonneg (v 1)]
  · ext i; fin_cases i <;> simp [H_hat, H₀]
  · rw [integral_const, probReal_univ, one_smul]; norm_num
    exact Real.log_neg (by norm_num) (by norm_num)
  · have htraj : ∀ (t : ℕ) (ω : ℕ → Bool),
        linearizedSGDIterate 1 H_hat 0 (WithLp.toLp 2 ![0, 1]) t ω =
          WithLp.toLp 2 ![0, (2 : ℝ) ^ t] := fun t ω ↦ by
      induction t with
      | zero => ext i; fin_cases i <;> simp
      | succ k ih =>
        rw [linearizedSGDIterate_succ, ih, sub_zero, one_smul]
        ext i; fin_cases i; · simp [H_hat, H₀]
        · simp [H_hat, H₀, pow_succ]; ring
    intro hstab; have h1 := isProbabilisticallyStable_iff_measureReal_norm.mp hstab 1 zero_lt_one
    have hset : ∀ t : ℕ,
        {ω | (1 : ℝ) ≤ ‖linearizedSGDIterate 1 H_hat 0 (WithLp.toLp 2 ![0, 1]) t ω - 0‖} =
          Set.univ := fun t ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, sub_zero, htraj t ω, Set.mem_univ, iff_true]
      have hcoord := PiLp.norm_apply_le (WithLp.toLp 2 ![0, (2 : ℝ) ^ t] :
        EuclideanSpace ℝ (Fin 2)) 1
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have hle : (1 : ℝ) ≤ ‖(WithLp.toLp 2 ![0, (2 : ℝ) ^ t] : EuclideanSpace ℝ (Fin 2)) 1‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)] using hpow
      exact hle.trans hcoord
    simp_rw [hset, probReal_univ] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

private lemma bernoulli_coord0_integrable (φ : Bool → ℝ) {f : (ℕ → Bool) → ℝ}
    (hf : ∀ ω, f ω = φ (ω 0)) : Integrable f bernoulliProductMeasure := by
  have heval0 : Measurable (Function.eval 0 : (ℕ → Bool) → Bool) := measurable_pi_apply 0
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hb : Integrable φ uniformBoolMeasure := Integrable.of_finite
  rw [← hmp0.map_eq] at hb
  have h1 := (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    heval0.aemeasurable).mp hb
  rw [← bernoulliProductMeasure_def] at h1
  exact h1.congr (Eventually.of_forall fun ω ↦ (hf ω).symm)

private lemma bernoulli_coord0_integral (φ : Bool → ℝ) :
    ∫ ω, φ (ω 0) ∂bernoulliProductMeasure = ∫ b : Bool, φ b ∂uniformBoolMeasure := by
  have heval0 : Measurable (Function.eval 0 : (ℕ → Bool) → Bool) := measurable_pi_apply 0
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hint := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure)
    heval0.aemeasurable (Measurable.of_discrete.aestronglyMeasurable (f := φ))
  rw [hmp0.map_eq] at hint; rw [bernoulliProductMeasure_def, ← hint]

private lemma bernoulli_identDistrib {mCLM : MeasurableSpace (ℝ →L[ℝ] ℝ)}
    {gB : Bool → ℝ →L[ℝ] ℝ} {B : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)}
    (hB_eq : ∀ t ω, B t ω = gB (ω t)) :
    iIndepFun B bernoulliProductMeasure ∧
      ∀ t, IdentDistrib (B t) (B 0) bernoulliProductMeasure bernoulliProductMeasure := by
  have hgB : Measurable gB := Measurable.of_discrete; refine ⟨?_, fun t ↦ ?_⟩
  · exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ gB)
      fun _ ↦ hgB).congr fun t ↦ Filter.EventuallyEq.of_eq (funext fun ω ↦ (hB_eq t ω).symm)
  · have hmpt := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
    have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
    have heqt : B t = gB ∘ Function.eval t := funext fun ω ↦ hB_eq t ω
    have heq0 : B 0 = gB ∘ Function.eval 0 := funext fun ω ↦ hB_eq 0 ω
    refine ⟨(heqt ▸ (hgB.comp (measurable_pi_apply t))).aemeasurable,
      (heq0 ▸ (hgB.comp (measurable_pi_apply 0))).aemeasurable, ?_⟩
    rw [heqt, heq0, bernoulliProductMeasure_def, ← Measure.map_map hgB hmpt.measurable,
      ← Measure.map_map hgB hmp0.measurable, hmpt.map_eq, hmp0.map_eq]

/-- **Unconditional non-degenerate witness for Theorem 3
(`probabilisticStability_forall_iff_maximalLyapunovExponent_neg`)**: on `E = ℝ` with
`P = bernoulliProductMeasure`, `lam = 1`, and non-constant i.i.d. invertible step operators
scaling by `1 / 2` on `true` and `3 / 2` on `false`, the maximal Lyapunov exponent is strictly
negative and linearized SGD is probabilistically stable for every initialization `θ₀ : ℝ`. -/
theorem exists_lyapunov_probabilisticallyStable_witness :
    ∃ (_ : MeasurableSpace (ℝ →L[ℝ] ℝ))
      (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      BorelSpace (ℝ →L[ℝ] ℝ) ∧
      iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω)
        bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω)
        (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω)
        bernoulliProductMeasure bernoulliProductMeasure) ∧
      H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) ∧
      Integrable (fun ω ↦ Real.posLog ‖ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω‖)
        bernoulliProductMeasure ∧
      maximalLyapunovExponent
        (bernoulliProductMeasure.map
          (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω)) < 0 ∧
      ∀ θ₀ : ℝ,
        IsProbabilisticallyStable bernoulliProductMeasure
          (linearizedSGDIterate 1 H_hat 0 θ₀) 0 := by
  let mCLM : MeasurableSpace (ℝ →L[ℝ] ℝ) := borel (ℝ →L[ℝ] ℝ)
  have hbCLM : BorelSpace (ℝ →L[ℝ] ℝ) := ⟨rfl⟩
  let gB : Bool → (ℝ →L[ℝ] ℝ) :=
    fun b ↦ (if b then (1 / 2 : ℝ) else (3 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  let H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun t ω ↦ (if ω t then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  let B : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun t ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω
  have hB_eq : ∀ t ω, B t ω = gB (ω t) := fun t ω ↦ by
    ext; cases hωt : ω t <;> simp [B, H_hat, gB, hωt] <;> norm_num
  obtain ⟨hindep, hident⟩ := bernoulli_identDistrib hB_eq
  have hint_pos : Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) bernoulliProductMeasure :=
    bernoulli_coord0_integrable (fun b ↦ Real.posLog ‖gB b‖) fun ω ↦ by rw [hB_eq 0 ω]
  have hne_const : H_hat 0 (fun _ ↦ true) ≠ H_hat 0 (fun _ ↦ false) := fun h ↦ by
    have h1 := congrArg (fun e : ℝ →L[ℝ] ℝ ↦ e 1) h; simp [H_hat] at h1; norm_num at h1
  have hΛ : maximalLyapunovExponent (bernoulliProductMeasure.map (B 0)) < 0 := by
    let h_star : (ℕ → Bool) → ℝ := fun ω ↦ if ω 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
    have hnorm_le : ∀ᵐ ω ∂bernoulliProductMeasure, ‖B 0 ω‖ ≤ |1 - (1 : ℝ) * h_star ω| :=
      Eventually.of_forall fun ω ↦ by
        rw [hB_eq 0 ω]; cases hω0 : ω 0 <;>
          simp [gB, h_star, hω0, norm_smul, ContinuousLinearMap.norm_id] <;> norm_num
    have hint_h :
        Integrable (fun ω ↦ Real.log |1 - (1 : ℝ) * h_star ω|) bernoulliProductMeasure :=
      bernoulli_coord0_integrable
        (fun b ↦ Real.log |1 - (1 : ℝ) * (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ))|) fun _ ↦ rfl
    have hlog_neg :
        ∫ ω, Real.log |1 - (1 : ℝ) * h_star ω| ∂bernoulliProductMeasure < 0 := by
      rw [bernoulli_coord0_integral fun b ↦ Real.log |1 - (1 : ℝ) *
          (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ))|, integral_uniformBoolMeasure]
      simp only [↓reduceIte, Bool.false_eq_true]; norm_num [abs_of_pos]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have hlog : Real.log ((1 / 2 : ℝ) * (3 / 2)) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    exact (probabilisticStability_of_expectation_log_norm_le_neg hindep hident
      hnorm_le hint_h hlog_neg 0).1
  exact ⟨mCLM, H_hat, hbCLM, hindep, hident, hne_const, hint_pos, hΛ,
    (probabilisticStability_forall_iff_maximalLyapunovExponent_neg
      hindep hident hint_pos hΛ.ne 0).mpr hΛ⟩

/-- **Unconditional singular witness for Theorem 3
(`probabilisticStability_forall_iff_maximalLyapunovExponent_neg`)**: on `E = ℝ` with
`P = bernoulliProductMeasure`, `lam = 1`, and non-invertible i.i.d. step operators equal to `0` on
`true` and `(3 / 2) • id` on `false`, the maximal Lyapunov exponent is strictly negative (in fact
`⊥`) and linearized SGD is probabilistically stable for every initialization `θ₀ : ℝ`. -/
theorem exists_singular_lyapunov_probabilisticallyStable_witness :
    ∃ (_ : MeasurableSpace (ℝ →L[ℝ] ℝ))
      (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      BorelSpace (ℝ →L[ℝ] ℝ) ∧
      iIndepFun (fun t ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω)
        bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω)
        (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω)
        bernoulliProductMeasure bernoulliProductMeasure) ∧
      (ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 (fun _ ↦ true)) = 0 ∧
      (ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 (fun _ ↦ false)) ≠ 0 ∧
      Integrable (fun ω ↦ Real.posLog ‖ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω‖)
        bernoulliProductMeasure ∧
      maximalLyapunovExponent
        (bernoulliProductMeasure.map
          (fun ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat 0 ω)) < 0 ∧
      ∀ θ₀ : ℝ,
        IsProbabilisticallyStable bernoulliProductMeasure
          (linearizedSGDIterate 1 H_hat 0 θ₀) 0 := by
  let mCLM : MeasurableSpace (ℝ →L[ℝ] ℝ) := borel (ℝ →L[ℝ] ℝ)
  have hbCLM : BorelSpace (ℝ →L[ℝ] ℝ) := ⟨rfl⟩
  let gB : Bool → (ℝ →L[ℝ] ℝ) :=
    fun b ↦ if b then 0 else (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun t ω ↦ (if ω t then (1 : ℝ) else (-1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  let B : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun t ω ↦ ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω
  have hB_eq : ∀ t ω, B t ω = gB (ω t) := fun t ω ↦ by
    ext; cases hωt : ω t <;> simp [B, H_hat, gB, hωt]; norm_num
  obtain ⟨hindep, hident⟩ := bernoulli_identDistrib hB_eq
  have hint_pos : Integrable (fun ω ↦ Real.posLog ‖B 0 ω‖) bernoulliProductMeasure :=
    bernoulli_coord0_integrable (fun b ↦ Real.posLog ‖gB b‖) fun ω ↦ by rw [hB_eq 0 ω]
  have hsing : B 0 (fun _ ↦ true) = 0 := by rw [hB_eq 0 (fun _ ↦ true)]; simp [gB]
  have hnz : B 0 (fun _ ↦ false) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun e : ℝ →L[ℝ] ℝ ↦ e 1) h; rw [hB_eq 0 (fun _ ↦ false)] at h1
    simp [gB] at h1
  have hΛ : maximalLyapunovExponent (bernoulliProductMeasure.map (B 0)) < 0 := by
    have hle := maximalLyapunovExponent_le_integral_truncated_div hindep hident hint_pos 2
      (k := 1) le_rfl
    change maximalLyapunovExponent (bernoulliProductMeasure.map (B 0)) ≤
      (((∫ ω, (max (erealLog ‖clmCocycle B 1 ω‖)
        ((-(2 : ℝ) * ((1 : ℕ) : ℝ) : ℝ) : EReal)).toReal ∂bernoulliProductMeasure) /
        ((1 : ℕ) : ℝ) : ℝ) : EReal) at hle
    have h1 : ∀ ω, clmCocycle B 1 ω = B 0 ω := fun ω ↦ by
      rw [clmCocycle_succ, clmCocycle_zero, ContinuousLinearMap.comp_id]
    simp only [h1, Nat.cast_one, div_one] at hle
    let φ : Bool → ℝ :=
      fun b ↦ (max (erealLog ‖gB b‖) (((-(2 : ℝ) * (1 : ℝ) : ℝ) : EReal))).toReal
    have hint_eq :
        ∫ ω, (max (erealLog ‖B 0 ω‖) (((-(2 : ℝ) * (1 : ℝ) : ℝ) : EReal))).toReal
          ∂bernoulliProductMeasure = ∫ b : Bool, φ b ∂uniformBoolMeasure := by
      have heq : (fun ω ↦ (max (erealLog ‖B 0 ω‖) (((-(2 : ℝ) * (1 : ℝ) : ℝ) : EReal))).toReal) =
          fun ω ↦ φ (ω 0) := by ext ω; simp only [φ, hB_eq 0 ω]
      rw [heq, bernoulli_coord0_integral φ]
    have htrue : φ true = -2 := by simp [φ, gB]
    have hfalse : φ false = Real.log (3 / 2) := by
      have hnorm : ‖gB false‖ = 3 / 2 := by simp [gB, norm_smul, ContinuousLinearMap.norm_id]
      have hlog_ge : -2 ≤ Real.log (3 / 2) := by
        have h1 := Real.log_le_log one_pos (by norm_num : (1 : ℝ) ≤ 3 / 2)
        rw [Real.log_one] at h1; linarith
      simp only [φ, hnorm, erealLog_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_one,
        ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
      exact max_eq_left hlog_ge
    have hlog_lt : Real.log (3 / 2) < 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).trans_lt (by norm_num)
    have hint_neg :
        ∫ ω, (max (erealLog ‖B 0 ω‖) (((-(2 : ℝ) * (1 : ℝ) : ℝ) : EReal))).toReal
          ∂bernoulliProductMeasure < 0 := by
      rw [hint_eq, integral_uniformBoolMeasure, htrue, hfalse]; linarith
    exact hle.trans_lt (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hint_neg)
  exact ⟨mCLM, H_hat, hbCLM, hindep, hident, hsing, hnz, hint_pos, hΛ,
    (probabilisticStability_forall_iff_maximalLyapunovExponent_neg
      hindep hident hint_pos hΛ.ne 0).mpr hΛ⟩

end Papers.arxiv_2303_13093
