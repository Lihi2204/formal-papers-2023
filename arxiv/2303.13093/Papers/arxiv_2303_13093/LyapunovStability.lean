module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v1), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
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
(`arXiv:2303.13093v1`), establishing the exact Furstenberg--Kesten Lyapunov exponent
characterization of probabilistic stability for linearized SGD and its spectral interval bounds
(small-learning-rate stability at positive-definite expected Hessians, Eqs. (13)--(14), is
formalized in `Papers.arxiv_2303_13093.SmallLearningRateStability`):

- **Furstenberg--Kesten convergence for i.i.d. step operators (`stepCocycle`,
  `ae_tendsto_log_norm_stepCocycle_div`, `tendsto_integral_log_norm_stepCocycle_div`, Eq. (10))**:
  for an i.i.d. sequence of invertible random step operators $A_t = I - \lambda \hat{H}_t$ on a
  nontrivial finite-dimensional real normed space $E$, the normalized log operator norm
  $\frac{1}{t} \log \|F_t\|$ of $F_t = A_{t-1} \cdots A_0$ converges both almost surely and in
  expectation to the maximal Lyapunov exponent $\Lambda$.
- **Exact stability criterion (`probabilisticStability_forall_iff_maximalLyapunovExponent_neg`,
  `exists_lyapunov_probabilisticallyStable_witness`, Theorem 3 / `\label{theo: main theorem}`)**:
  assuming $\Lambda \neq 0$, linearized SGD is probabilistically stable at $\theta^*$ for every
  initialization $\theta_0 \in E$ if and only if $\Lambda < 0$.
- **Spectral interval bounds (`log_le_maximalLyapunovExponent_le_log`,
  `log_lt_maximalLyapunovExponent_lt_log`, Eq. (12))**: weak and strict two-sided bounds
  $\log r_{\min} < \Lambda < \log r_{\max}$ from uniform lower and upper operator-norm bounds on
  the step operators and their inverses.
- **Largest-eigenvalue sufficient condition and counterexample
  (`probabilisticStability_of_expectation_log_norm_le_neg`,
  `errata_largest_eigenvalue_counterexample`)**: if
  $\|I - \lambda \hat{H}_0\| \le |1 - \lambda h^*|$ almost surely and
  $\mathbb{E}[\log |1 - \lambda h^*|] < 0$, then $\Lambda < 0$ and linearized SGD
  is probabilistically stable for every initialization; conversely, controlling only the largest
  eigenvalue $h^*$ without controlling negative eigenvalues fails even when $1 - h^* > 0$.

## Main declarations

- `Papers.arxiv_2303_13093.stepCocycle`: forward product cocycle $F_t = A_{t-1} \cdots A_0$.
- `Papers.arxiv_2303_13093.ae_tendsto_log_norm_stepCocycle_div`: almost-sure Furstenberg--Kesten
  convergence $\frac{1}{t}\log \|F_t\| \to \Lambda$.
- `Papers.arxiv_2303_13093.tendsto_integral_log_norm_stepCocycle_div`: expectation
  Furstenberg--Kesten convergence $\frac{1}{t}\mathbb{E}[\log \|F_t\|] \to \Lambda$.
- `Papers.arxiv_2303_13093.probabilisticStability_forall_iff_maximalLyapunovExponent_neg`:
  Theorem 3.
- `Papers.arxiv_2303_13093.exists_lyapunov_probabilisticallyStable_witness`: unconditional
  non-degenerate joint-hypothesis witness for Theorem 3.
- `Papers.arxiv_2303_13093.log_le_maximalLyapunovExponent_le_log`: two-sided spectral norm
  bounds (Eq. (12)).
- `Papers.arxiv_2303_13093.log_lt_maximalLyapunovExponent_lt_log`: strict two-sided spectral norm
  bounds (Eq. (12)).
- `Papers.arxiv_2303_13093.probabilisticStability_of_expectation_log_norm_le_neg`:
  spectral-dominance sufficient condition for probabilistic stability.
- `Papers.arxiv_2303_13093.errata_largest_eigenvalue_counterexample`: counterexample to the
  Section 4.4 largest-eigenvalue stability claim (`line 296`).

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v1`):
- Eq. (10) (`lines 273--280`) & Appendix B.3 (`lines 773--803`): `stepCocycle`,
  `stepCocycle_def`, `stepCocycle_zero`, `stepCocycle_succ`,
  `linearizedSGDIterate_sub_eq_stepCocycle`, `ae_tendsto_log_norm_stepCocycle_div`,
  `tendsto_integral_log_norm_stepCocycle_div`.
- Theorem 3 (`\label{theo: main theorem}`, `lines 282--284`) & Appendix B.3 (`lines 785--809`):
  `isProbabilisticallyStable_of_maximalLyapunovExponent_neg`,
  `maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable`,
  `probabilisticStability_forall_iff_maximalLyapunovExponent_neg`,
  `exists_lyapunov_probabilisticallyStable_witness`.
- Eq. (12) (`lines 289--292`): `log_le_maximalLyapunovExponent_le_log`,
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

/-! ### 1. Furstenberg--Kesten Convergence for I.I.D. Step Operators (Eq. (10)) -/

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

private lemma measurable_ringInverse_clm [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] :
    Measurable (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) := by
  classical
  let U : Set (E →L[ℝ] E) := Set.range (Units.val : (E →L[ℝ] E)ˣ → (E →L[ℝ] E))
  have hopen : IsOpen U := (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpen_range
  have hcont : ContinuousOn (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U := by
    rw [continuousOn_iff]
    intro x hx V hV hfxV
    rcases hx with ⟨u, rfl⟩
    let invVal : (E →L[ℝ] E)ˣ → (E →L[ℝ] E) := fun w ↦ ((w⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
    have hinv_cont : Continuous invVal :=
      MulOpposite.continuous_unop.comp (continuous_snd.comp Units.continuous_embedProduct)
    let S : Set (E →L[ℝ] E)ˣ := invVal ⁻¹' V
    have hS_open : IsOpen S := hinv_cont.isOpen_preimage V hV
    refine ⟨Units.val '' S,
      (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isOpenMap S hS_open, ?_, ?_⟩
    · refine ⟨u, ?_, rfl⟩
      change invVal u ∈ V
      dsimp only [invVal]
      rw [← Ring.inverse_unit u]
      exact hfxV
    · rintro y ⟨⟨w, hwS, rfl⟩, _⟩
      change Ring.inverse (w : E →L[ℝ] E) ∈ V
      rw [Ring.inverse_unit w]
      exact hwS
  have hp : (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) =
      U.piecewise (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) 0 := by
    ext x : 1
    by_cases hx : x ∈ U
    · simp [Set.piecewise, hx]
    · simp only [Set.piecewise, hx, ↓reduceIte, Pi.zero_apply]
      exact Ring.inverse_non_unit x hx
  rw [hp]
  exact hcont.measurable_piecewise continuousOn_const hopen.measurableSet

private lemma measurable_coe_symm_of_measurable_coe [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E))) :
    Measurable (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) := by
  have heq : (fun e : E ≃L[ℝ] E ↦ (e.symm : E →L[ℝ] E)) =
      Ring.inverse ∘ (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)) := by
    ext e : 1
    change (e.symm : E →L[ℝ] E) = Ring.inverse (e : E →L[ℝ] E)
    have hunit : (e.toUnit : E →L[ℝ] E) = (e : E →L[ℝ] E) := rfl
    have hinv : ((e.toUnit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = (e.symm : E →L[ℝ] E) := rfl
    rw [← hunit, Ring.inverse_unit, hinv]
  rw [heq]
  exact measurable_ringInverse_clm.comp hcoe_meas

private lemma pathLaw_eq_infinitePi_const [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace (E ≃L[ℝ] E)]
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P) :
    TauCeti.Probability.pathLaw P A = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦ (hident n).aemeasurable_fst
  rw [TauCeti.Probability.pathLaw_def, hindep.map_fun_eq_infinitePi_map₀' hA_meas]
  congr 1
  ext n : 1
  exact (hident n).map_eq

private lemma integrable_log_norm_coord0 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P) :
    Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖(x 0 : E →L[ℝ] E)‖)
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hsm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hcoe_meas.stronglyMeasurable.norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) (P.map (A 0)) :=
    (integrable_map_measure hsm.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint_A
  have hmap0 : (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))).map (fun x : ℕ → E ≃L[ℝ] E ↦ x 0) =
      P.map (A 0) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map (A 0)) 0
  rw [← hmap0] at hint_Q
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp hint_Q

private lemma integrable_log_norm_symm_coord0 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖((x 0).symm : E →L[ℝ] E)‖)
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hsymm_meas := measurable_coe_symm_of_measurable_coe hcoe_meas
  have hsm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hsymm_meas.stronglyMeasurable.norm.measurable).stronglyMeasurable
  have hint_Q : Integrable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) (P.map (A 0)) :=
    (integrable_map_measure hsm.aestronglyMeasurable hident0.aemeasurable_fst).mpr hint_symm
  have hmap0 : (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))).map (fun x : ℕ → E ≃L[ℝ] E ↦ x 0) =
      P.map (A 0) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map (A 0)) 0
  rw [← hmap0] at hint_Q
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp hint_Q

private lemma integral_log_norm_stepCocycle_eq [MeasurableSpace Ω] {P : Measure Ω}
    [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E ≃L[ℝ] E)]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P) (t : ℕ) :
    ∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P =
      ∫ x, logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun y ↦ y 0) t x
        ∂(Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦ (hident n).aemeasurable_fst
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hpath : P.map (fun ω k ↦ A k ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
    rw [← TauCeti.Probability.pathLaw_def]
    exact pathLaw_eq_infinitePi_const hindep hident
  have hm : Measurable
      (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun y ↦ y 0) t) :=
    hcoord0_sm.measurable_logOperatorCocycle TauCeti.Probability.measurable_shift t
  rw [← hpath, integral_map (AEMeasurable.of_eval hA_meas) hm.aestronglyMeasurable]
  rfl

private lemma ergodic_shift_infinitePi_stepCocycle [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace (E ≃L[ℝ] E)]
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident0 : IdentDistrib (A 0) (A 0) P P) :
    Ergodic (TauCeti.Probability.shift (E ≃L[ℝ] E))
      (Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0))) := by
  have : IsProbabilityMeasure (P.map (A 0)) :=
    (Measure.isProbabilityMeasure_map_iff hident0.aemeasurable_fst).mpr inferInstance
  exact Measure.ergodic_shift_infinitePi_const (P.map (A 0))

/-- **Furstenberg--Kesten almost-sure convergence for i.i.d. step operators (Eq. (10),
Appendix B.3 lines 773--803).** Under i.i.d. invertible step operators `A` with integrable
`Real.log ‖A 0‖` and `Real.log ‖(A 0).symm‖`, the normalized log operator norm
`Real.log ‖stepCocycle A t ω‖ / t` converges `P`-almost surely to
`maximalLyapunovExponent (P.map (A 0))`. -/
theorem ae_tendsto_log_norm_stepCocycle_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ Real.log ‖stepCocycle A t ω‖ / (t : ℝ)) atTop
        (𝓝 (maximalLyapunovExponent (P.map (A 0)))) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have herg := ergodic_shift_infinitePi_stepCocycle (hident 0)
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hae_path := herg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
    hcoord0_sm.aestronglyMeasurable
    (integrable_log_norm_coord0 hcoe_meas (hident 0) hint_A)
    (integrable_log_norm_symm_coord0 hcoe_meas (hident 0) hint_symm)
  rw [← maximalLyapunovExponent_def (P.map (A 0))] at hae_path
  have hpath :
      P.map (fun ω k ↦ A k ω) = Measure.infinitePi (fun _ : ℕ ↦ P.map (A 0)) := by
    rw [← TauCeti.Probability.pathLaw_def]
    exact pathLaw_eq_infinitePi_const hindep hident
  rw [← hpath] at hae_path
  have hae := ae_of_ae_map (AEMeasurable.of_eval fun n ↦ (hident n).aemeasurable_fst) hae_path
  refine hae.mono fun ω hω ↦ ?_
  simpa only [stepCocycle_def, logOperatorCocycle_def] using hω

/-- **Furstenberg--Kesten expectation convergence (Eq. (10)).** Under the hypotheses of
`ae_tendsto_log_norm_stepCocycle_div`, the normalized expected log operator norm
`(∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P) / t` converges to
`maximalLyapunovExponent (P.map (A 0))`. -/
theorem tendsto_integral_log_norm_stepCocycle_div [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P) :
    Tendsto (fun t : ℕ ↦ (∫ ω, Real.log ‖stepCocycle A t ω‖ ∂P) / (t : ℝ)) atTop
      (𝓝 (maximalLyapunovExponent (P.map (A 0)))) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have herg := ergodic_shift_infinitePi_stepCocycle (hident 0)
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have htend := herg.toMeasurePreserving.tendsto_integral_logOperatorCocycle_div
    hcoord0_sm.aestronglyMeasurable
    (integrable_log_norm_coord0 hcoe_meas (hident 0) hint_A)
    (integrable_log_norm_symm_coord0 hcoe_meas (hident 0) hint_symm)
  rw [← maximalLyapunovExponent_def (P.map (A 0))] at htend
  simpa only [integral_log_norm_stepCocycle_eq hcoe_meas hindep hident] using htend

/-- Subadditive upper bound `maximalLyapunovExponent (P.map (A 0)) ≤
(∫ ω, Real.log ‖stepCocycle A k ω‖ ∂P) / k` at every finite horizon `k ≥ 1`. -/
theorem maximalLyapunovExponent_map_le_integral_log_stepCocycle_div [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nontrivial E] [FiniteDimensional ℝ E]
    {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
    {mCLE : MeasurableSpace (E ≃L[ℝ] E)}
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {k : ℕ} (hk : 1 ≤ k) :
    maximalLyapunovExponent (P.map (A 0)) ≤
      (∫ ω, Real.log ‖stepCocycle A k ω‖ ∂P) / (k : ℝ) := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have herg := ergodic_shift_infinitePi_stepCocycle (hident 0)
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hle := subadditiveConstant_le_integral_div
    (herg.toMeasurePreserving.bddBelow_integral_logOperatorCocycle_div
      hcoord0_sm.aestronglyMeasurable
      (integrable_log_norm_coord0 hcoe_meas (hident 0) hint_A)
      (integrable_log_norm_symm_coord0 hcoe_meas (hident 0) hint_symm))
    hk
  rw [← maximalLyapunovExponent_def (P.map (A 0)),
    ← integral_log_norm_stepCocycle_eq hcoe_meas hindep hident k] at hle
  exact hle

end FurstenbergKestenIID

/-! ### 2. Theorem 3: Maximal Lyapunov Exponent Criterion for Probabilistic Stability -/

section TheoremThree

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
  {mCLE : MeasurableSpace (E ≃L[ℝ] E)}

include hbCLM

omit [IsProbabilityMeasure P] [Nontrivial E] in
private lemma aestronglyMeasurable_stepCocycle
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hident : ∀ t, IdentDistrib (A t) (A 0) P P) (t : ℕ) :
    AEStronglyMeasurable (stepCocycle A t) P := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦ (hident n).aemeasurable_fst
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_meas.stronglyMeasurable.comp_measurable (measurable_pi_apply 0)
  have hcoc_sm : StronglyMeasurable
      (operatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0) t) :=
    hcoord0_sm.operatorCocycle TauCeti.Probability.measurable_shift t
  exact hcoc_sm.aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval hA_meas)

/-- **Sufficiency direction of Theorem 3 (`\label{theo: main theorem}`, lines 282--284)**: if
`maximalLyapunovExponent (P.map (A 0)) < 0`, then `linearizedSGDIterate lam H_hat θ_star θ₀` is
probabilistically stable at `θ_star` for every initialization `θ₀ : E`. -/
theorem isProbabilisticallyStable_of_maximalLyapunovExponent_neg
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (hΛ : maximalLyapunovExponent (P.map (A 0)) < 0)
    (θ_star θ₀ : E) :
    IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  rw [isProbabilisticallyStable_def]
  have hf_meas : ∀ t : ℕ, AEStronglyMeasurable (linearizedSGDIterate lam H_hat θ_star θ₀ t) P := by
    intro t
    have heq : linearizedSGDIterate lam H_hat θ_star θ₀ t =
        fun ω ↦ θ_star + stepCocycle A t ω (θ₀ - θ_star) := by
      ext ω
      exact eq_add_of_sub_eq'
        (linearizedSGDIterate_sub_eq_stepCocycle A lam H_hat hstep θ_star θ₀ t ω)
    rw [heq]
    have heval : AEStronglyMeasurable (fun ω ↦ stepCocycle A t ω (θ₀ - θ_star)) P :=
      (ContinuousLinearMap.apply ℝ E (θ₀ - θ_star)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_stepCocycle (hbCLM := hbCLM) hcoe_meas hident t)
    exact aestronglyMeasurable_const.add heval
  refine tendstoInMeasure_of_tendsto_ae hf_meas ?_
  have hae_log := ae_tendsto_log_norm_stepCocycle_div (hbCLM := hbCLM) hcoe_meas hindep hident
    hint_A hint_symm
  refine hae_log.mono fun ω hω ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun t : ℕ ↦ ‖stepCocycle A t ω‖) atTop (𝓝 0) := by
    set Λ := maximalLyapunovExponent (P.map (A 0))
    have hhalf : Λ < Λ / 2 := by linarith
    have hev : ∀ᶠ t : ℕ in atTop, Real.log ‖stepCocycle A t ω‖ / (t : ℝ) < Λ / 2 :=
      hω.eventually (gt_mem_nhds hhalf)
    have hev_ge1 : ∀ᶠ t : ℕ in atTop, 1 ≤ t := eventually_ge_atTop 1
    have hdom : ∀ᶠ t : ℕ in atTop, ‖stepCocycle A t ω‖ ≤ (Real.exp (Λ / 2)) ^ t := by
      filter_upwards [hev, hev_ge1] with t ht ht1
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      have hlog_le : Real.log ‖stepCocycle A t ω‖ ≤ (Λ / 2) * (t : ℝ) :=
        ((div_lt_iff₀ ht_pos).mp ht).le
      have hpos : 0 < ‖stepCocycle A t ω‖ :=
        norm_operatorCocycle_pos (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0) t
          (fun k ↦ A k ω)
      calc
        ‖stepCocycle A t ω‖ = Real.exp (Real.log ‖stepCocycle A t ω‖) := (Real.exp_log hpos).symm
        _ ≤ Real.exp ((Λ / 2) * (t : ℝ)) := Real.exp_le_exp.mpr hlog_le
        _ = (Real.exp (Λ / 2)) ^ t := by rw [mul_comm, Real.exp_nat_mul]
    have hbase_lt : Real.exp (Λ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hbase_lt)
  have hzero : Tendsto (fun t : ℕ ↦ ‖stepCocycle A t ω‖ * ‖θ₀ - θ_star‖) atTop (𝓝 0) := by
    simpa using hnorm_tendsto.mul_const ‖θ₀ - θ_star‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hzero
  rw [linearizedSGDIterate_sub_eq_stepCocycle A lam H_hat hstep θ_star θ₀ t ω]
  exact (stepCocycle A t ω).le_opNorm (θ₀ - θ_star)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Nontrivial E] mCLM hbCLM mCLE in
private lemma exists_opNorm_le_mul_sup_finBasis {hfin : Nonempty (Fin (Module.finrank ℝ E))} :
    ∃ C : ℝ, 0 < C ∧ ∀ M : E →L[ℝ] E,
      ‖M‖ ≤ C * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (Module.finrank ℝ E) ↦ ‖M (Module.finBasis ℝ E i)‖) := by
  let b := Module.finBasis ℝ E
  let φ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦
    { toLinearMap := b.coord i
      cont := (b.coord i).continuous_of_finiteDimensional }
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (φ i)
  refine ⟨1 + ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖, by linarith, fun M ↦ ?_⟩
  set S := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (Module.finrank ℝ E) ↦ ‖M (b i)‖)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨i₀⟩ := hfin
    exact (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖M (b i)‖) (Finset.mem_univ i₀))
  refine ContinuousLinearMap.opNorm_le_bound M (by positivity) fun v ↦ ?_
  have hv : v = ∑ i : Fin (Module.finrank ℝ E), b.repr v i • b i := (b.sum_repr v).symm
  have hMv : M v = ∑ i : Fin (Module.finrank ℝ E), b.repr v i • M (b i) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  calc
    ‖M v‖ ≤ ∑ i : Fin (Module.finrank ℝ E), ‖b.repr v i • M (b i)‖ := by
      rw [hMv]; exact norm_sum_le _ _
    _ = ∑ i : Fin (Module.finrank ℝ E), ‖φ i v‖ * ‖M (b i)‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      rfl
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), (‖φ i‖ * ‖v‖) * S := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul ((φ i).le_opNorm v)
        (Finset.le_sup' (fun j ↦ ‖M (b j)‖) (Finset.mem_univ i))
        (norm_nonneg _) (by positivity)
    _ = ((∑ i : Fin (Module.finrank ℝ E), ‖φ i‖) * S) * ‖v‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    _ ≤ ((1 + ∑ i : Fin (Module.finrank ℝ E), ‖φ i‖) * S) * ‖v‖ := by
      gcongr
      linarith

/-- **Necessity direction of Theorem 3 (`\label{theo: main theorem}`, lines 282--284)**: if
`linearizedSGDIterate lam H_hat θ_star θ₀` is probabilistically stable at `θ_star` for every
initialization `θ₀ : E` and `maximalLyapunovExponent (P.map (A 0)) ≠ 0`, then
`maximalLyapunovExponent (P.map (A 0)) < 0`. -/
theorem maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (hne : maximalLyapunovExponent (P.map (A 0)) ≠ 0)
    {θ_star : E}
    (hstab : ∀ θ₀ : E,
      IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star) :
    maximalLyapunovExponent (P.map (A 0)) < 0 := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have hfin : Nonempty (Fin (Module.finrank ℝ E)) :=
      Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℝ) (M := E))
    let b := Module.finBasis ℝ E
    obtain ⟨C, hC_pos, hC_bound⟩ := exists_opNorm_le_mul_sup_finBasis (E := E) (hfin := hfin)
    set Λ := maximalLyapunovExponent (P.map (A 0))
    let E_set : ℕ → Set Ω :=
      fun t ↦ {ω | ∃ i : Fin (Module.finrank ℝ E), 1 ≤ ‖stepCocycle A t ω (b i)‖}
    let E_coord : ℕ → Fin (Module.finrank ℝ E) → Set Ω :=
      fun t i ↦ {ω | 1 ≤ ‖stepCocycle A t ω (b i)‖}
    have hae_log := ae_tendsto_log_norm_stepCocycle_div (hbCLM := hbCLM) hcoe_meas hindep hident
      hint_A hint_symm
    have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, ω ∈ E_set t := by
      refine hae_log.mono fun ω hω ↦ ?_
      have hhalf : Λ / 2 < Λ := half_lt_self hgt
      have hev_gt : ∀ᶠ t : ℕ in atTop, Λ / 2 < Real.log ‖stepCocycle A t ω‖ / (t : ℝ) :=
        hω.eventually (lt_mem_nhds hhalf)
      have hnorm_atTop : Tendsto (fun t : ℕ ↦ ‖stepCocycle A t ω‖) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr (half_pos hgt)))
        filter_upwards [hev_gt, eventually_ge_atTop 1] with t ht ht1
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
        have hlog_ge : (Λ / 2) * (t : ℝ) ≤ Real.log ‖stepCocycle A t ω‖ :=
          ((lt_div_iff₀ ht_pos).mp ht).le
        have hpos : 0 < ‖stepCocycle A t ω‖ :=
          norm_operatorCocycle_pos (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0) t
            (fun k ↦ A k ω)
        calc
          (Real.exp (Λ / 2)) ^ t = Real.exp ((Λ / 2) * (t : ℝ)) := by
            rw [mul_comm, Real.exp_nat_mul]
          _ ≤ Real.exp (Real.log ‖stepCocycle A t ω‖) := Real.exp_le_exp.mpr hlog_ge
          _ = ‖stepCocycle A t ω‖ := Real.exp_log hpos
      filter_upwards [hnorm_atTop.eventually_ge_atTop C] with t ht
      have hsup_ge : 1 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (Module.finrank ℝ E) ↦ ‖stepCocycle A t ω (b i)‖) := by
        nlinarith [hC_bound (stepCocycle A t ω)]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin (Module.finrank ℝ E) ↦ ‖stepCocycle A t ω (b i)‖)
      exact ⟨i, hi ▸ hsup_ge⟩
    have hE_null : ∀ t : ℕ, NullMeasurableSet (E_set t) P := by
      intro t
      have heq : E_set t = ⋃ i : Fin (Module.finrank ℝ E), E_coord t i := by
        ext ω; simp [E_set, E_coord]
      rw [heq]
      refine NullMeasurableSet.iUnion fun i ↦ ?_
      have heval : AEStronglyMeasurable (fun ω ↦ stepCocycle A t ω (b i)) P :=
        (ContinuousLinearMap.apply ℝ E (b i)).continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_stepCocycle (hbCLM := hbCLM) hcoe_meas hident t)
      exact nullMeasurableSet_le aemeasurable_const heval.norm.aemeasurable
    have htend_one : Tendsto (fun t : ℕ ↦ P.real (E_set t)) atTop (𝓝 1) := by
      choose S hS_meas hS_ae using hE_null
      have hreal_eq : ∀ t : ℕ, P.real (E_set t) = P.real (S t) :=
        fun t ↦ measureReal_congr (hS_ae t)
      simp_rw [hreal_eq]
      have hind_tendsto :
          Tendsto (fun t : ℕ ↦ ∫ ω, (S t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) atTop
            (𝓝 (∫ _ : Ω, (1 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun t ↦ aestronglyMeasurable_const.indicator (hS_meas t))
          (integrable_const (1 : ℝ)) (fun t ↦ Eventually.of_forall fun ω ↦ ?_) ?_
        · by_cases hω : ω ∈ S t <;> simp [hω]
        · refine (hae_ev.and (ae_all_iff.mpr fun t ↦ hS_ae t)).mono fun ω ⟨hω, hiff⟩ ↦ ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hω] with t ht
          have ht' : ω ∈ S t := (hiff t).mp ht
          simp [ht']
      simp only [integral_indicator_const _ (hS_meas _), smul_eq_mul, mul_one,
        integral_const, probReal_univ] at hind_tendsto
      exact hind_tendsto
    have hcoord_zero : ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun t : ℕ ↦ P.real (E_coord t i)) atTop (𝓝 0) := by
      intro i
      have hsi := isProbabilisticallyStable_iff_measureReal_norm.mp (hstab (θ_star + b i)) 1
        zero_lt_one
      have heq : ∀ t : ℕ,
          {ω | 1 ≤ ‖linearizedSGDIterate lam H_hat θ_star (θ_star + b i) t ω - θ_star‖} =
            E_coord t i := by
        intro t
        ext ω
        simp only [Set.mem_ofPred_eq,
          linearizedSGDIterate_sub_eq_stepCocycle A lam H_hat hstep θ_star (θ_star + b i) t ω,
          add_sub_cancel_left]
        rfl
      simpa only [heq] using hsi
    have hsum_zero :
        Tendsto (fun t : ℕ ↦ ∑ i : Fin (Module.finrank ℝ E), P.real (E_coord t i)) atTop (𝓝 0) := by
      suffices ∀ s : Finset (Fin (Module.finrank ℝ E)),
          Tendsto (fun t : ℕ ↦ ∑ i ∈ s, P.real (E_coord t i)) atTop (𝓝 0) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha, add_zero] using (hcoord_zero a).add ih
    have htend_zero : Tendsto (fun t : ℕ ↦ P.real (E_set t)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hsum_zero
      have hsub : E_set t ⊆ ⋃ i : Fin (Module.finrank ℝ E), E_coord t i := by
        intro ω ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      calc
        P.real (E_set t) ≤ P.real (⋃ i : Fin (Module.finrank ℝ E), E_coord t i) :=
          measureReal_mono hsub
        _ ≤ ∑ i : Fin (Module.finrank ℝ E), P.real (E_coord t i) :=
          measureReal_iUnion_fintype_le _
    exact zero_ne_one (tendsto_nhds_unique htend_zero htend_one)

/-- **Theorem 3 (`\label{theo: main theorem}`, lines 282--284)**: assuming
`maximalLyapunovExponent (P.map (A 0)) ≠ 0`, linearized SGD is probabilistically stable at
`θ_star` for every initialization `θ₀ : E` if and only if
`maximalLyapunovExponent (P.map (A 0)) < 0`. -/
theorem probabilisticStability_forall_iff_maximalLyapunovExponent_neg
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (hne : maximalLyapunovExponent (P.map (A 0)) ≠ 0)
    (θ_star : E) :
    (∀ θ₀ : E, IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star) ↔
      maximalLyapunovExponent (P.map (A 0)) < 0 :=
  ⟨maximalLyapunovExponent_neg_of_forall_isProbabilisticallyStable (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hstep hne,
    fun hΛ ↦ isProbabilisticallyStable_of_maximalLyapunovExponent_neg (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hstep hΛ θ_star⟩

end TheoremThree

/-! ### 3. Spectral Interval Bounds and Sufficient Stability Conditions (Eqs. (12)--(14)) -/

section SpectralBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] {mCLM : MeasurableSpace (E →L[ℝ] E)} {hbCLM : BorelSpace (E →L[ℝ] E)}
  {mCLE : MeasurableSpace (E ≃L[ℝ] E)}

include hbCLM

/-- **Two-sided spectral interval bounds (Eq. (12), lines 289--292)**: if `0 < r_min`, `0 < r_max`,
and `Q`-almost every invertible step operator `M : E ≃L[ℝ] E` satisfies
`r_min ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹` and `‖(M : E →L[ℝ] E)‖ ≤ r_max`, then
`Real.log r_min ≤ maximalLyapunovExponent Q ∧ maximalLyapunovExponent Q ≤ Real.log r_max`. -/
theorem log_le_maximalLyapunovExponent_le_log
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {Q : Measure (E ≃L[ℝ] E)} [IsProbabilityMeasure Q]
    {r_min r_max : ℝ} (hr_min : 0 < r_min) (hr_max : 0 < r_max)
    (hlower : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, r_min ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹)
    (hupper : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, ‖(M : E →L[ℝ] E)‖ ≤ r_max) :
    Real.log r_min ≤ maximalLyapunovExponent Q ∧
      maximalLyapunovExponent Q ≤ Real.log r_max := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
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
    have h1 : 1 ≤ ‖(M : E →L[ℝ] E)‖ * ‖(M.symm : E →L[ℝ] E)‖ := M.one_le_norm_mul_norm_symm
    have hr_min_le : r_min ≤ ‖(M : E →L[ℝ] E)‖ := by
      have hmul : 1 ≤ ‖(M : E →L[ℝ] E)‖ * r_min⁻¹ :=
        h1.trans (mul_le_mul_of_nonneg_left hsymm_le (norm_nonneg _))
      rwa [← div_eq_mul_inv, one_le_div hr_min] at hmul
    have hr_max_inv_le : r_max⁻¹ ≤ ‖(M.symm : E →L[ℝ] E)‖ := by
      have hmul : 1 ≤ r_max * ‖(M.symm : E →L[ℝ] E)‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hhi (norm_nonneg _))
      rwa [inv_le_iff_one_le_mul₀ hr_max, mul_comm]
    exact ⟨hr_min_le, hhi, hr_max_inv_le, hsymm_le⟩
  have hint_Q : Integrable (fun M : E ≃L[ℝ] E ↦ Real.log ‖(M : E →L[ℝ] E)‖) Q := by
    refine Integrable.mono' (integrable_const (max |Real.log r_min| |Real.log r_max|))
      (Real.measurable_log.comp hcoe_sm.norm.measurable).aestronglyMeasurable ?_
    refine hae_two_sided.mono fun M ⟨h1, h2, _, _⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (Real.log_le_log M.norm_pos h2).trans
      ((le_abs_self (Real.log r_max)).trans (le_max_right _ _))⟩
    have hlo_bound : -max |Real.log r_min| |Real.log r_max| ≤ Real.log r_min :=
      (neg_le_neg (le_max_left |Real.log r_min| |Real.log r_max|)).trans (neg_abs_le _)
    exact hlo_bound.trans (Real.log_le_log hr_min h1)
  have hint_symm_Q : Integrable (fun M : E ≃L[ℝ] E ↦ Real.log ‖(M.symm : E →L[ℝ] E)‖) Q := by
    refine Integrable.mono' (integrable_const (max |Real.log r_max⁻¹| |Real.log r_min⁻¹|))
      (Real.measurable_log.comp hsymm_sm.norm.measurable).aestronglyMeasurable ?_
    refine hae_two_sided.mono fun M ⟨_, _, h3, h4⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (Real.log_le_log M.norm_symm_pos h4).trans
      ((le_abs_self (Real.log r_min⁻¹)).trans (le_max_right _ _))⟩
    have hlo_bound : -max |Real.log r_max⁻¹| |Real.log r_min⁻¹| ≤ Real.log r_max⁻¹ :=
      (neg_le_neg (le_max_left |Real.log r_max⁻¹| |Real.log r_min⁻¹|)).trans (neg_abs_le _)
    exact hlo_bound.trans (Real.log_le_log (inv_pos.mpr hr_max) h3)
  have hmap0 : μ_path.map (fun x : ℕ → E ≃L[ℝ] E ↦ x 0) = Q :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) 0
  have hsm_coe : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hcoe_sm.norm.measurable).stronglyMeasurable
  have hsm_symm : StronglyMeasurable (fun e : E ≃L[ℝ] E ↦ Real.log ‖(e.symm : E →L[ℝ] E)‖) :=
    (Real.measurable_log.comp hsymm_sm.norm.measurable).stronglyMeasurable
  have hint_x0 : Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖(x 0 : E →L[ℝ] E)‖) μ_path := by
    rw [← hmap0] at hint_Q
    exact (integrable_map_measure hsm_coe.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint_Q
  have hint_x0_symm :
      Integrable (fun x : ℕ → E ≃L[ℝ] E ↦ Real.log ‖((x 0).symm : E →L[ℝ] E)‖) μ_path := by
    rw [← hmap0] at hint_symm_Q
    exact (integrable_map_measure hsm_symm.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint_symm_Q
  have hcoord0_sm : StronglyMeasurable (fun x : ℕ → E ≃L[ℝ] E ↦ (x 0 : E →L[ℝ] E)) :=
    hcoe_sm.comp_measurable (measurable_pi_apply 0)
  rw [maximalLyapunovExponent_def]
  constructor
  · have hlo_sub := hmp.neg_integral_log_symm_le_subadditiveConstant_logOperatorCocycle
      hcoord0_sm.aestronglyMeasurable hint_x0 hint_x0_symm
    have hint_eq :
        ∫ x : ℕ → E ≃L[ℝ] E, Real.log ‖((x 0).symm : E →L[ℝ] E)‖ ∂μ_path =
          ∫ M : E ≃L[ℝ] E, Real.log ‖(M.symm : E →L[ℝ] E)‖ ∂Q := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hsm_symm.aestronglyMeasurable]
    have hint_le : ∫ M : E ≃L[ℝ] E, Real.log ‖(M.symm : E →L[ℝ] E)‖ ∂Q ≤ Real.log r_min⁻¹ := by
      calc
        ∫ M : E ≃L[ℝ] E, Real.log ‖(M.symm : E →L[ℝ] E)‖ ∂Q ≤
            ∫ _ : E ≃L[ℝ] E, Real.log r_min⁻¹ ∂Q :=
          integral_mono_ae hint_symm_Q (integrable_const _)
            (hae_two_sided.mono fun M ⟨_, _, _, h4⟩ ↦ Real.log_le_log M.norm_symm_pos h4)
        _ = Real.log r_min⁻¹ := by simp
    rw [hint_eq] at hlo_sub; rw [Real.log_inv] at hint_le; linarith
  · have hhi_sub := hmp.subadditiveConstant_logOperatorCocycle_le_integral_log
      hcoord0_sm.aestronglyMeasurable hint_x0 hint_x0_symm
    have hint_eq :
        ∫ x : ℕ → E ≃L[ℝ] E, Real.log ‖(x 0 : E →L[ℝ] E)‖ ∂μ_path =
          ∫ M : E ≃L[ℝ] E, Real.log ‖(M : E →L[ℝ] E)‖ ∂Q := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hsm_coe.aestronglyMeasurable]
    have hint_le : ∫ M : E ≃L[ℝ] E, Real.log ‖(M : E →L[ℝ] E)‖ ∂Q ≤ Real.log r_max := by
      calc
        ∫ M : E ≃L[ℝ] E, Real.log ‖(M : E →L[ℝ] E)‖ ∂Q ≤
            ∫ _ : E ≃L[ℝ] E, Real.log r_max ∂Q :=
          integral_mono_ae hint_Q (integrable_const _)
            (hae_two_sided.mono fun M ⟨_, h2, _, _⟩ ↦ Real.log_le_log M.norm_pos h2)
        _ = Real.log r_max := by simp
    rw [hint_eq] at hhi_sub; exact hhi_sub.trans hint_le

/-- **Strict two-sided spectral interval bounds (Eq. (12), lines 289--292)**: if
`0 < r_min < r_lo`, `0 < r_hi < r_max`, and `Q`-almost every invertible step operator
`M : E ≃L[ℝ] E` satisfies `r_lo ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹` and
`‖(M : E →L[ℝ] E)‖ ≤ r_hi`, then
`Real.log r_min < maximalLyapunovExponent Q ∧ maximalLyapunovExponent Q < Real.log r_max`. -/
theorem log_lt_maximalLyapunovExponent_lt_log
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {Q : Measure (E ≃L[ℝ] E)} [IsProbabilityMeasure Q]
    {r_min r_lo r_hi r_max : ℝ} (hr_min : 0 < r_min) (hr_lo : r_min < r_lo)
    (hr_hi : 0 < r_hi) (hr_max : r_hi < r_max)
    (hlower : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, r_lo ≤ ‖(M.symm : E →L[ℝ] E)‖⁻¹)
    (hupper : ∀ᵐ (M : E ≃L[ℝ] E) ∂Q, ‖(M : E →L[ℝ] E)‖ ≤ r_hi) :
    Real.log r_min < maximalLyapunovExponent Q ∧
      maximalLyapunovExponent Q < Real.log r_max := by
  obtain ⟨hlo, hhi⟩ := log_le_maximalLyapunovExponent_le_log (hbCLM := hbCLM) hcoe_meas
    (hr_min.trans hr_lo) hr_hi hlower hupper
  exact ⟨(Real.log_lt_log hr_min hr_lo).trans_le hlo,
    hhi.trans_lt (Real.log_lt_log hr_hi hr_max)⟩

/-- **Largest-eigenvalue / spectral-norm sufficient condition (lines 296--297)**: if
`‖(A 0 ω : E →L[ℝ] E)‖ ≤ |1 - lam * h_star ω|` almost surely and
`∫ ω, Real.log |1 - lam * h_star ω| ∂P < 0`, then `maximalLyapunovExponent (P.map (A 0)) < 0` and
linearized SGD is probabilistically stable at `θ_star` for every initialization `θ₀ : E`. -/
theorem probabilisticStability_of_expectation_log_norm_le_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hcoe_meas : Measurable (fun e : E ≃L[ℝ] E ↦ (e : E →L[ℝ] E)))
    {A : ℕ → Ω → E ≃L[ℝ] E} (hindep : iIndepFun A P)
    (hident : ∀ t, IdentDistrib (A t) (A 0) P P)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖) P)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : E →L[ℝ] E)‖) P)
    {lam : ℝ} {H_hat : ℕ → Ω → E →L[ℝ] E}
    (hstep : ∀ t ω, (A t ω : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    {h_star : Ω → ℝ}
    (hnorm_le : ∀ᵐ ω ∂P, ‖(A 0 ω : E →L[ℝ] E)‖ ≤ |1 - lam * h_star ω|)
    (hint_h : Integrable (fun ω ↦ Real.log |1 - lam * h_star ω|) P)
    (hlog_neg : ∫ ω, Real.log |1 - lam * h_star ω| ∂P < 0)
    (θ_star : E) :
    maximalLyapunovExponent (P.map (A 0)) < 0 ∧
      ∀ θ₀ : E, IsProbabilisticallyStable P (linearizedSGDIterate lam H_hat θ_star θ₀) θ_star := by
  have : BorelSpace (E →L[ℝ] E) := hbCLM
  have hΛ_le1 : maximalLyapunovExponent (P.map (A 0)) ≤
      ∫ ω, Real.log ‖(A 0 ω : E →L[ℝ] E)‖ ∂P := by
    have h1 := maximalLyapunovExponent_map_le_integral_log_stepCocycle_div (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm le_rfl
    have heq : (fun ω ↦ Real.log ‖stepCocycle A 1 ω‖) =
        fun ω ↦ Real.log ‖(A 0 ω : E →L[ℝ] E)‖ := by
      ext ω
      rw [stepCocycle_succ, stepCocycle_zero, ContinuousLinearMap.comp_id]
    simpa only [heq, Nat.cast_one, div_one] using h1
  have hint_le : ∫ ω, Real.log ‖(A 0 ω : E →L[ℝ] E)‖ ∂P ≤
      ∫ ω, Real.log |1 - lam * h_star ω| ∂P := by
    refine integral_mono_ae hint_A hint_h ?_
    refine hnorm_le.mono fun ω hω ↦ Real.log_le_log (A 0 ω).norm_pos hω
  have hΛ_neg : maximalLyapunovExponent (P.map (A 0)) < 0 :=
    hΛ_le1.trans_lt (hint_le.trans_lt hlog_neg)
  exact ⟨hΛ_neg,
    isProbabilisticallyStable_of_maximalLyapunovExponent_neg (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hstep hΛ_neg θ_star⟩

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
        map_add' := fun u v ↦ by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c v ↦ by
          ext i
          fin_cases i
          · simp; ring
          · simp }
  let H_hat : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ H₀
  refine ⟨H_hat, fun _ _ ↦ rfl, ?_, ⟨?_, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · intro u v
    simp only [H_hat, H₀, PiLp.inner_apply, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  · intro v
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp only [H_hat, H₀, PiLp.inner_apply, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, hnorm]
    nlinarith [sq_nonneg (v 1)]
  · ext i
    fin_cases i <;> simp [H_hat, H₀]
  · rw [integral_const, probReal_univ, one_smul]
    norm_num
    exact Real.log_neg (by norm_num) (by norm_num)
  · have htraj : ∀ (t : ℕ) (ω : ℕ → Bool),
        linearizedSGDIterate 1 H_hat 0 (WithLp.toLp 2 ![0, 1]) t ω =
          WithLp.toLp 2 ![0, (2 : ℝ) ^ t] := by
      intro t ω
      induction t with
      | zero =>
        ext i
        fin_cases i <;> simp
      | succ k ih =>
        rw [linearizedSGDIterate_succ, ih, sub_zero, one_smul]
        ext i
        fin_cases i
        · simp [H_hat, H₀]
        · simp [H_hat, H₀, pow_succ]; ring
    intro hstab
    have h1 := isProbabilisticallyStable_iff_measureReal_norm.mp hstab 1 zero_lt_one
    have hset : ∀ t : ℕ,
        {ω | (1 : ℝ) ≤ ‖linearizedSGDIterate 1 H_hat 0 (WithLp.toLp 2 ![0, 1]) t ω - 0‖} =
          Set.univ := by
      intro t
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, htraj t ω, Set.mem_univ, iff_true]
      have hcoord : ‖(WithLp.toLp 2 ![0, (2 : ℝ) ^ t] : EuclideanSpace ℝ (Fin 2)) 1‖ ≤
          ‖(WithLp.toLp 2 ![0, (2 : ℝ) ^ t] : EuclideanSpace ℝ (Fin 2))‖ :=
        PiLp.norm_apply_le _ 1
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have hle :
          (1 : ℝ) ≤ ‖(WithLp.toLp 2 ![0, (2 : ℝ) ^ t] : EuclideanSpace ℝ (Fin 2)) 1‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)] using hpow
      exact hle.trans hcoord
    simp_rw [hset, probReal_univ] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

private lemma exists_lyapunov_probabilisticallyStable_witness_aux
    {mCLM : MeasurableSpace (ℝ →L[ℝ] ℝ)} (hbCLM : BorelSpace (ℝ →L[ℝ] ℝ)) :
    ∃ (_ : MeasurableSpace (ℝ ≃L[ℝ] ℝ))
      (A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ))
      (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      iIndepFun A bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (A t) (A 0) bernoulliProductMeasure bernoulliProductMeasure) ∧
      A 0 (fun _ ↦ true) ≠ A 0 (fun _ ↦ false) ∧
      Integrable (fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      (∀ t ω, (A t ω : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω) ∧
      maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0 ∧
      ∀ θ₀ : ℝ,
        IsProbabilisticallyStable bernoulliProductMeasure
          (linearizedSGDIterate 1 H_hat 0 θ₀) 0 := by
  let mCLE : MeasurableSpace (ℝ ≃L[ℝ] ℝ) :=
    MeasurableSpace.comap (fun e : ℝ ≃L[ℝ] ℝ ↦ (e : ℝ →L[ℝ] ℝ)) mCLM
  have hcoe_meas : Measurable (fun e : ℝ ≃L[ℝ] ℝ ↦ (e : ℝ →L[ℝ] ℝ)) :=
    measurable_iff_comap_le.mpr le_rfl
  let uTrue : ℝˣ := Units.mk0 (1 / 2 : ℝ) (by norm_num)
  let uFalse : ℝˣ := Units.mk0 (3 / 2 : ℝ) (by norm_num)
  let gA : Bool → (ℝ ≃L[ℝ] ℝ) :=
    fun b ↦ ContinuousLinearEquiv.smulLeft (if b then uTrue else uFalse)
  let A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ) := fun t ω ↦ gA (ω t)
  let H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun t ω ↦ (if ω t then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  have hgA : Measurable gA := Measurable.of_discrete
  have hindep : iIndepFun A bernoulliProductMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ gA) (fun _ ↦ hgA)
  have hident :
      ∀ t, IdentDistrib (A t) (A 0) bernoulliProductMeasure bernoulliProductMeasure := by
    intro t
    have hmp_t : MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
    have hmp_0 : MeasurePreserving (Function.eval 0) bernoulliProductMeasure uniformBoolMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
    refine ⟨(hgA.comp (measurable_pi_apply t)).aemeasurable,
      (hgA.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (gA ∘ Function.eval t) bernoulliProductMeasure =
      Measure.map (gA ∘ Function.eval 0) bernoulliProductMeasure
    rw [← Measure.map_map hgA hmp_t.measurable, ← Measure.map_map hgA hmp_0.measurable,
      hmp_t.map_eq, hmp_0.map_eq]
  have hne_const : A 0 (fun _ ↦ true) ≠ A 0 (fun _ ↦ false) := by
    intro h
    have h1 : (A 0 (fun _ ↦ true)) (1 : ℝ) = (A 0 (fun _ ↦ false)) (1 : ℝ) :=
      congrArg (fun e : ℝ ≃L[ℝ] ℝ ↦ e 1) h
    simp [A, gA, uTrue, uFalse] at h1
    norm_num at h1
  have hmp0 : MeasurePreserving (Function.eval 0) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hint_bool : ∀ φ : Bool → ℝ, Integrable (fun ω ↦ φ (ω 0)) bernoulliProductMeasure := by
    intro φ
    have hb : Integrable φ uniformBoolMeasure := Integrable.of_finite
    rw [← hmp0.map_eq] at hb
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hb
  have hint_A : Integrable (fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure :=
    hint_bool fun b ↦ Real.log ‖(gA b : ℝ →L[ℝ] ℝ)‖
  have hint_symm :
      Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure :=
    hint_bool fun b ↦ Real.log ‖((gA b).symm : ℝ →L[ℝ] ℝ)‖
  have hstep : ∀ t ω,
      (A t ω : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω := by
    intro t ω
    ext
    cases hωt : ω t <;> simp [A, gA, H_hat, uTrue, uFalse, hωt] <;> norm_num
  have hnorm_smul : ∀ u : ℝˣ,
      ‖(ContinuousLinearEquiv.smulLeft u : ℝ ≃L[ℝ] ℝ).toContinuousLinearMap‖ = |(u : ℝ)| := by
    intro u
    have hcoe : (ContinuousLinearEquiv.smulLeft u : ℝ ≃L[ℝ] ℝ).toContinuousLinearMap =
        (u : ℝ) • ContinuousLinearMap.id ℝ ℝ := by ext; simp [Units.smul_def]
    rw [hcoe, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs, mul_one]
  have hint_val :
      (∫ ω, Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖ ∂bernoulliProductMeasure) =
        (1 / 2) * (Real.log (1 / 2) + Real.log (3 / 2)) := by
    let φ : Bool → ℝ := fun b ↦ Real.log ‖(gA b : ℝ →L[ℝ] ℝ)‖
    have hcomp :
        (∫ ω, Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖ ∂bernoulliProductMeasure) =
          ∫ b : Bool, φ b ∂uniformBoolMeasure := by
      rw [← hmp0.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hcomp, integral_uniformBoolMeasure]
    simp only [φ, gA, ↓reduceIte, Bool.false_eq_true, hnorm_smul, uTrue, uFalse, Units.val_mk0,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hint_neg : ∫ ω, Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖ ∂bernoulliProductMeasure < 0 := by
    rw [hint_val, ← Real.log_mul (by norm_num) (by norm_num)]
    have hlog : Real.log ((1 / 2 : ℝ) * (3 / 2)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hΛ : maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0 := by
    have hle := maximalLyapunovExponent_map_le_integral_log_stepCocycle_div (mCLM := mCLM)
      (hbCLM := hbCLM) hcoe_meas hindep hident hint_A hint_symm le_rfl
    have heq : (fun ω ↦ Real.log ‖stepCocycle A 1 ω‖) =
        fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖ := by
      ext ω
      rw [stepCocycle_succ, stepCocycle_zero, ContinuousLinearMap.comp_id]
    rw [heq, Nat.cast_one, div_one] at hle
    exact hle.trans_lt hint_neg
  exact ⟨mCLE, A, H_hat, hindep, hident, hne_const, hint_A, hint_symm, hstep, hΛ,
    (probabilisticStability_forall_iff_maximalLyapunovExponent_neg (mCLM := mCLM) (hbCLM := hbCLM)
      hcoe_meas hindep hident hint_A hint_symm hstep hΛ.ne 0).mpr hΛ⟩

/-- **Unconditional non-degenerate witness for Theorem 3
(`probabilisticStability_forall_iff_maximalLyapunovExponent_neg`)**: on `E = ℝ` with
`P = bernoulliProductMeasure`, `lam = 1`, and non-constant i.i.d. invertible step operators
scaling by `1 / 2` on `true` and `3 / 2` on `false`, we have
`maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0` and global probabilistic
stability `∀ θ₀ : ℝ, IsProbabilisticallyStable bernoulliProductMeasure
(linearizedSGDIterate 1 H_hat 0 θ₀) 0`. -/
theorem exists_lyapunov_probabilisticallyStable_witness :
    ∃ (_ : MeasurableSpace (ℝ ≃L[ℝ] ℝ))
      (A : ℕ → (ℕ → Bool) → (ℝ ≃L[ℝ] ℝ))
      (H_hat : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ)),
      iIndepFun A bernoulliProductMeasure ∧
      (∀ t, IdentDistrib (A t) (A 0) bernoulliProductMeasure bernoulliProductMeasure) ∧
      A 0 (fun _ ↦ true) ≠ A 0 (fun _ ↦ false) ∧
      Integrable (fun ω ↦ Real.log ‖(A 0 ω : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      Integrable (fun ω ↦ Real.log ‖((A 0 ω).symm : ℝ →L[ℝ] ℝ)‖) bernoulliProductMeasure ∧
      (∀ t ω, (A t ω : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ - (1 : ℝ) • H_hat t ω) ∧
      maximalLyapunovExponent (bernoulliProductMeasure.map (A 0)) < 0 ∧
      ∀ θ₀ : ℝ,
        IsProbabilisticallyStable bernoulliProductMeasure
          (linearizedSGDIterate 1 H_hat 0 θ₀) 0 :=
  exists_lyapunov_probabilisticallyStable_witness_aux (mCLM := borel (ℝ →L[ℝ] ℝ))
    (@BorelSpace.mk (ℝ →L[ℝ] ℝ) _ (borel (ℝ →L[ℝ] ℝ)) rfl)

end Papers.arxiv_2303_13093
