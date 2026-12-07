module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v1), https://arxiv.org/abs/2311.16986v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import Papers.arxiv_2311_16986.IntegratedMeanFieldKernels

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow

/-!
# Integrated Mean-Field Opinion Dynamics and Coupled Continuity Equations

Formalizes the well-posedness and distributional continuity-equation theory for the integrated
single-population and multi-population mean-field opinion dynamics models on `Ω = [-1, 1]` from
Tigran Bakaryan, Yuliang Gu, Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere,
*Multi-population opinion dynamics model* (`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_16986.multiMeanField_wellPosed` and
  `Papers.arxiv_2311_16986.multiMeanField_pushforward_and_random_law`: global existence,
  uniqueness, `[-1, 1]` support/state invariance, pushforward flow representation, and random
  initial-state law propagation on `[0, T]` (`T > 0`) for the coupled multi-population continuity
  equations and representative agent trajectories at any finite Wasserstein exponent `1 ≤ p < ∞`.
* `Papers.arxiv_2311_16986.multiMeanField_wellPosed_one`: concrete `p = 1` specialization of
  `multiMeanField_wellPosed` matching the `W_1` contraction argument of Section 5.2.
* `Papers.arxiv_2311_16986.singleMeanField_wellPosed`: global existence, uniqueness, pushforward
  flow representation, and `[-1, 1]` invariance on `[0, T]` (`T > 0`) for the single-population
  mean-field continuity equation and representative agent ODE.
* `Papers.arxiv_2311_16986.exists_nondegenerate_twoPop_meanField_solution` and
  `Papers.arxiv_2311_16986.exists_escape_omega_of_neg_stubbornness`: non-degenerate `P = 2`
  two-population witness with distinct initial distributions and smooth Gaussian/exponential
  kernels, together with a sharpness counterexample showing escape from `[-1, 1]` when `α < 0`.

## Source correspondence

* Section 5.2:
  - Single-population well-posedness and continuity equation `\eqref{def-mf-dynamics}`,
    `\eqref{def-cont-eq}`: `singleMeanField_wellPosed`.
  - Multi-population well-posedness and coupled continuity-equation system
    `\eqref{def-multi-mf-dynamics}`, `\eqref{def-Zp-law}`, `\eqref{def-cont-eq-multi}`:
    `multiMeanField_wellPosed`, `multiMeanField_pushforward_and_random_law`,
    `multiMeanField_wellPosed_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2311_16986

/-! ### Frozen-profile ODE flows, `[-1, 1]` invariance, and Banach fixed-point coupling -/

private theorem gronwallBound_zero_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε x ≤ x * ε * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp [gronwallBound_K0, mul_comm]
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [congrFun (gronwallBound_of_K_ne_0 hK0) x, zero_mul, zero_add]
    have hexp_bound : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      rw [Real.exp_neg] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * x)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (K * x)).ne'] at hmul
      linarith
    calc ε / K * (Real.exp (K * x) - 1)
        ≤ ε / K * (K * x * Real.exp (K * x)) :=
          mul_le_mul_of_nonneg_left hexp_bound (div_nonneg hε hKp.le)
      _ = (ε / K * K) * (x * Real.exp (K * x)) := by ring
      _ = x * ε * Real.exp (K * x) := by rw [div_mul_cancel₀ _ hK0]; ring

private theorem omega_upper_of_hasDerivAt {α : ℝ} (hα : 0 ≤ α) (m γ : ℝ → ℝ)
    {s t : ℝ} (hst : s ≤ t) (hγs : γ s ≤ 1) (hm : ∀ u ∈ Set.Icc s t, m u ≤ 1)
    (hderiv : ∀ u ∈ Set.Icc s t, HasDerivAt γ (-α * γ u + α * m u) u) : γ t ≤ 1 := by
  let g (u : ℝ) : ℝ := Real.exp (α * (u - s)) * (γ u - 1)
  have hg_d (u : ℝ) (hu : u ∈ Set.Icc s t) :
      HasDerivAt g (Real.exp (α * (u - s)) * α * (m u - 1)) u := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * (r - s))) (Real.exp (α * (u - s)) * α) u :=
      (((hasDerivAt_id u).sub_const s).const_mul α).exp.congr_deriv (by dsimp only [id_eq]; ring)
    exact (hexp.mul ((hderiv u hu).sub_const 1)).congr_deriv (by ring)
  have hg_le : g t ≤ g s :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u hu ↦ (hg_d u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hg_d u (interior_subset hu)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hα)
          (sub_nonpos.2 (hm u (interior_subset hu))))
      (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have hs_le : g s ≤ 0 := by
    dsimp only [g]; rw [sub_self, mul_zero, Real.exp_zero, one_mul]; linarith
  have ht_le : Real.exp (α * (t - s)) * (γ t - 1) ≤ 0 := hg_le.trans hs_le
  nlinarith [Real.exp_pos (α * (t - s))]

/-- Forward invariance of `[-1, 1]` for any scalar trajectory satisfying `γ'(t) = -α γ(t) + α m(t)`
with `α ≥ 0` and `|m(t)| ≤ 1`. -/
private theorem omega_invariant_of_hasDerivAt {α : ℝ} (hα : 0 ≤ α) (m γ : ℝ → ℝ)
    {s t : ℝ} (hst : s ≤ t) (hγs : γ s ∈ Set.Icc (-1 : ℝ) 1)
    (hm : ∀ u ∈ Set.Icc s t, |m u| ≤ 1)
    (hderiv : ∀ u ∈ Set.Icc s t, HasDerivAt γ (-α * γ u + α * m u) u) :
    γ t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hhi := omega_upper_of_hasDerivAt hα m γ hst hγs.2
    (fun u hu ↦ (abs_le.1 (hm u hu)).2) hderiv
  have hlo := omega_upper_of_hasDerivAt hα (fun u ↦ -m u) (fun u ↦ -γ u) hst (by linarith [hγs.1])
    (fun u hu ↦ by linarith [(abs_le.1 (hm u hu)).1])
    (fun u hu ↦ (hderiv u hu).neg.congr_deriv (by ring))
  exact ⟨by linarith, hhi⟩

/-- Narrowly continuous pushforward probability law along `ODE.nonautonomousFlow`. -/
private def pushforwardProba (v : ℝ → ℝ → ℝ) {L : ℝ≥0}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M) (μ₀ : ProbabilityMeasure ℝ) (s t : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(μ₀ : Measure ℝ).map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t), inferInstance⟩

private theorem continuous_pushforwardProba (v : ℝ → ℝ → ℝ) {L : ℝ≥0}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M) (μ₀ : ProbabilityMeasure ℝ) (s : ℝ) :
    Continuous (pushforwardProba v hv_cont hv_lip hv_bound μ₀ s) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hmeas (t : ℝ) : Measurable (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t) := by
    have hl := ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t
    exact hl.continuous.measurable
  have hpush (t : ℝ) :
      ∫ x, f x ∂(pushforwardProba v hv_cont hv_lip hv_bound μ₀ s t : Measure ℝ) =
        ∫ x, f (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t x) ∂(μ₀ : Measure ℝ) :=
    integral_map (hmeas t).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hpush]
  rw [continuous_iff_continuousAt]
  intro t₀
  have hflow_cont : Continuous fun q : ℝ × ℝ ↦
      ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s q.1 q.2 :=
    (ODE.continuous_nonautonomousFlow v hv_cont hv_lip hv_bound).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun t ↦
      (f.continuous.comp (hflow_cont.comp (Continuous.prodMk_right t))).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ f.norm_coe_le_norm _)
    (integrable_const ‖f‖)
    (ae_of_all _ fun x ↦ by
      have hc :=
        f.continuous.comp (ODE.continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound s x)
      exact hc.continuousAt)

/-- Forward pushforward of any finite measure supported in `[-1, 1]` along `ODE.nonautonomousFlow`
solves `TauCeti.IsContinuityEquation` on `(a, b)`. -/
private theorem isContinuityEquation_map_nonautonomousFlow (v : ℝ → ℝ → ℝ) {L : ℝ≥0}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M) (P : Measure ℝ) [IsFiniteMeasure P]
    (hP_supp : P.support ⊆ Set.Icc (-1 : ℝ) 1) {a b : ℝ} (hab : a ≤ b) :
    TauCeti.IsContinuityEquation
      (fun t ↦ P.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound a t)) v a b := by
  let γ (x t : ℝ) : ℝ := ODE.nonautonomousFlow v hv_cont hv_lip hv_bound a t x
  have hγ_cont : Continuous (Function.uncurry γ) :=
    (ODE.continuous_nonautonomousFlow v hv_cont hv_lip hv_bound).comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  obtain ⟨M₀, hM₀⟩ := id hv_bound
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hv0 (t : ℝ) : ‖v t 0‖ ≤ M := (hM₀ t).trans (le_max_left _ _)
  let R : ℝ := 1 + Real.exp ((L : ℝ) * (b - a)) * (1 + (b - a) * (M + (L : ℝ)))
  have hR_nn : 0 ≤ R := by
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    dsimp only [R]
    positivity
  have hγ_bound {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc a b) :
      ‖γ x t‖ ≤ R := by
    have hdist0 : dist (γ x t) (γ 0 t) ≤ Real.exp ((L : ℝ) * |t - a|) * dist x 0 :=
      ODE.dist_nonautonomousFlow_le v hv_cont hv_lip hv_bound a t x 0
    have h0_bound : dist (γ 0 t) 0 ≤ (b - a) * M * Real.exp ((L : ℝ) * (b - a)) := by
      have happrox := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := a) (b := t)
        (f := γ 0) (g := fun _ ↦ (0 : ℝ))
        (f' := fun u ↦ v u (γ 0 u)) (g' := fun _ ↦ (0 : ℝ))
        (εf := 0) (εg := M) (δ := 0) hv_lip
        (ODE.continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound a 0).continuousOn
        (fun u _ ↦
          (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound a u 0).hasDerivWithinAt)
        (fun u _ ↦ by simp)
        continuousOn_const (fun u _ ↦ hasDerivWithinAt_const u _ 0)
        (fun u _ ↦ by simpa [dist_zero_left] using hv0 u)
        (by simp [γ]) t ⟨ht.1, le_rfl⟩
      rw [zero_add] at happrox
      have hg_le : gronwallBound 0 L M (t - a) ≤ (t - a) * M * Real.exp ((L : ℝ) * (t - a)) :=
        gronwallBound_zero_le L.coe_nonneg hM_nn
      have hta : t - a ≤ b - a := sub_le_sub_right ht.2 a
      have hexp_le : Real.exp ((L : ℝ) * (t - a)) ≤ Real.exp ((L : ℝ) * (b - a)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hta L.coe_nonneg)
      calc dist (γ 0 t) 0
          ≤ (t - a) * M * Real.exp ((L : ℝ) * (t - a)) := happrox.trans hg_le
        _ ≤ (b - a) * M * Real.exp ((L : ℝ) * (b - a)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hta hM_nn) hexp_le
              (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 hab) hM_nn)
    have hx_abs : dist x 0 ≤ 1 := by
      rw [Real.dist_eq, sub_zero]
      exact abs_le.2 hx
    have habs_ta : |t - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
      exact sub_le_sub_right ht.2 a
    have hexp_ta : Real.exp ((L : ℝ) * |t - a|) ≤ Real.exp ((L : ℝ) * (b - a)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs_ta L.coe_nonneg)
    have htri : ‖γ x t‖ ≤ dist (γ x t) (γ 0 t) + dist (γ 0 t) 0 := by
      simpa [dist_zero_right] using dist_triangle (γ x t) (γ 0 t) 0
    have hd1 : dist (γ x t) (γ 0 t) ≤ Real.exp ((L : ℝ) * (b - a)) * 1 :=
      hdist0.trans (mul_le_mul hexp_ta hx_abs dist_nonneg (Real.exp_pos _).le)
    have hba_nn : 0 ≤ b - a := sub_nonneg.2 hab
    have hexp_nn : 0 ≤ Real.exp ((L : ℝ) * (b - a)) := (Real.exp_pos _).le
    have hprod_le : (b - a) * M * Real.exp ((L : ℝ) * (b - a)) ≤
        Real.exp ((L : ℝ) * (b - a)) * ((b - a) * (M + (L : ℝ))) := by
      have hML : M ≤ M + (L : ℝ) := le_add_of_nonneg_right L.coe_nonneg
      calc (b - a) * M * Real.exp ((L : ℝ) * (b - a))
          ≤ (b - a) * (M + (L : ℝ)) * Real.exp ((L : ℝ) * (b - a)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hML hba_nn) hexp_nn
        _ = Real.exp ((L : ℝ) * (b - a)) * ((b - a) * (M + (L : ℝ))) := by ring
    dsimp only [R]
    linarith
  let Vmax : ℝ := M + (L : ℝ) * R
  have hV_bound {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc a b) :
      ‖v t (γ x t)‖ ≤ Vmax := by
    have hlip := (hv_lip t).dist_le_mul (γ x t) 0
    rw [dist_eq_norm, dist_zero_right] at hlip
    have htri : ‖v t (γ x t)‖ ≤ ‖v t (γ x t) - v t 0‖ + ‖v t 0‖ :=
      (norm_le_norm_add_norm_sub' (v t (γ x t)) (v t 0)).trans_eq (by rw [norm_sub_rev]; ring)
    dsimp only [Vmax]
    linarith [hv0 t, mul_le_mul_of_nonneg_left (hγ_bound hx ht) L.coe_nonneg]
  have hac_curve (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      AbsolutelyContinuousOnInterval (γ x) a b := by
    let Vmax_nn : ℝ≥0 := ⟨Vmax, by dsimp only [Vmax]; positivity⟩
    have hlip_on : LipschitzOnWith Vmax_nn (γ x) (Set.Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t _ ↦
          (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound a t x).hasDerivWithinAt)
        (fun t ht ↦ NNReal.coe_le_coe.1 (by rw [coe_nnNorm]; exact hV_bound hx ht))
    rw [← Set.uIcc_of_le hab] at hlip_on
    exact hlip_on.absolutelyContinuousOnInterval
  refine TauCeti.isContinuityEquation_map P hγ_cont.measurable hv_cont.measurable
    ((ae_mem_omega_of_support_subset hP_supp).mono hac_curve)
    (ae_of_all _ fun x ↦ ae_of_all _ fun t _ ↦
      ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound a t x)
    ?_
  have hinner : ∀ᵐ x ∂P,
      ∫⁻ t in Set.Ioo a b, ‖v t (γ x t)‖ₑ ≤
        ENNReal.ofReal Vmax * volume (Set.Ioo a b) := by
    filter_upwards [ae_mem_omega_of_support_subset hP_supp] with x hx
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans_eq
      ((lintegral_const (ENNReal.ofReal Vmax)).trans (by simp))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hV_bound hx (Ioo_subset_Icc_self ht))
  refine (lintegral_mono_ae hinner).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
    (measure_lt_top P univ)

section CoupledSystem

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : ℕ}
  {α lam σ ε : Fin P → ℝ}
  {K_d : ℝ → ℝ → ℝ} {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}

private def evalClamped {a b : ℝ} (hab : a ≤ b)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) (t : ℝ) :
    Fin P → OmegaWasserstein p :=
  ν ⟨min (max t a) b, ⟨le_min (le_max_right t a) hab, min_le_right _ _⟩⟩

private theorem evalClamped_of_mem {a b : ℝ} (hab : a ≤ b)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    evalClamped hab ν t = ν ⟨t, ht⟩ := by
  dsimp only [evalClamped]
  congr 1
  exact Subtype.ext (by change min (max t a) b = t; rw [max_eq_left ht.1, min_eq_left ht.2])

private theorem continuous_evalClamped {a b : ℝ} (hab : a ≤ b)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) : Continuous (evalClamped hab ν) :=
  ν.continuous.comp <| Continuous.subtype_mk
    ((continuous_id.max continuous_const).min continuous_const) _

private theorem dist_evalClamped_le_norm {a b : ℝ} (hab : a ≤ b)
    (ν₁ ν₂ : C(Set.Icc a b, Fin P → OmegaWasserstein p)) (t : ℝ) :
    dist (evalClamped hab ν₁ t) (evalClamped hab ν₂ t) ≤ dist ν₁ ν₂ :=
  ContinuousMap.dist_apply_le_dist _

/-- Frozen-profile global velocity field on `ℝ × ℝ` extending `t ∈ [a, b]` by clamping outside
`[a, b]`. -/
private def frozenVelocity {a b : ℝ} (hab : a ≤ b)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) (k : Fin P) (t x : ℝ) : ℝ :=
  multiMeanFieldVelocity p α lam K_d σ κ_d ε
    (OmegaWasserstein.profileToMeasure (evalClamped hab ν t)) k x

private theorem frozenVelocity_properties
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1) (hK : IsIntegratedPopKernel K_d)
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) {a b : ℝ} (hab : a ≤ b)
    (L_x C_W : ℝ≥0)
    (hLip : ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) (k : Fin P) :
    Continuous (Function.uncurry (frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε)
      (K_d := K_d) (κ_d := κ_d) hab ν k)) ∧
    (∀ t, LipschitzWith L_x (frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε)
      (K_d := K_d) (κ_d := κ_d) hab ν k t)) ∧
    (∃ M, ∀ t, ‖frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε)
      (K_d := K_d) (κ_d := κ_d) hab ν k t 0‖ ≤ M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    rintro ⟨t₀, x₀⟩ δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hcont_ν := (continuous_evalClamped hab ν).continuousAt (x := t₀)
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.1 hcont_ν
      ((δ / 2) / ((C_W : ℝ) + 1)) (div_pos hδ2 (by positivity))
    let η₂ : ℝ := (δ / 2) / ((L_x : ℝ) + 1)
    have hη₂_pos : 0 < η₂ := div_pos hδ2 (by positivity)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun ⟨t, x⟩ htx ↦ ?_⟩
    have ht_lt : dist t t₀ < η₁ :=
      (le_max_left _ _).trans_lt ((Prod.dist_eq.symm.trans_lt htx).trans_le (min_le_left _ _))
    have hx_lt : dist x x₀ < η₂ :=
      (le_max_right _ _).trans_lt ((Prod.dist_eq.symm.trans_lt htx).trans_le (min_le_right _ _))
    have hdν := hη₁ ht_lt
    have hv_le := hLip (evalClamped hab ν t) (evalClamped hab ν t₀) k x x₀
    change dist (frozenVelocity hab ν k t x) (frozenVelocity hab ν k t₀ x₀) < δ
    rw [Real.dist_eq]; dsimp only [frozenVelocity]
    have h1 : (L_x : ℝ) * |x - x₀| < δ / 2 := by
      rw [Real.dist_eq] at hx_lt
      calc (L_x : ℝ) * |x - x₀|
          ≤ (L_x : ℝ) * η₂ := mul_le_mul_of_nonneg_left hx_lt.le L_x.coe_nonneg
        _ = (δ / 2) * ((L_x : ℝ) / ((L_x : ℝ) + 1)) := by dsimp only [η₂]; ring
        _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).2 (by linarith)) hδ2
        _ = δ / 2 := mul_one _
    have h2 : (C_W : ℝ) * dist (evalClamped hab ν t) (evalClamped hab ν t₀) < δ / 2 := by
      calc (C_W : ℝ) * dist (evalClamped hab ν t) (evalClamped hab ν t₀)
          ≤ (C_W : ℝ) * ((δ / 2) / ((C_W : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hdν.le C_W.coe_nonneg
        _ = (δ / 2) * ((C_W : ℝ) / ((C_W : ℝ) + 1)) := by ring
        _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).2 (by linarith)) hδ2
        _ = δ / 2 := mul_one _
    linarith
  · intro t
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hv_le := hLip (evalClamped hab ν t) (evalClamped hab ν t) k x₁ x₂
    rw [dist_self, mul_zero, add_zero] at hv_le
    dsimp only [frozenVelocity]; simpa only [Real.dist_eq] using hv_le
  · refine ⟨|α k|, fun t ↦ ?_⟩
    rw [frozenVelocity, multiMeanFieldVelocity_eq_target, mul_zero, zero_add,
      Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_multiMeanFieldTarget_le_one p hlam_nonneg hlam_sum hK hκ (evalClamped hab ν t) k 0)

private theorem support_pushforwardProba_subset_omega
    (hα : ∀ k, 0 ≤ α k) (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    (hK : IsIntegratedPopKernel K_d)
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) {a b : ℝ} (hab : a ≤ b)
    (L_x C_W : ℝ≥0)
    (hLip : ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂)
    (μ_init : Fin P → OmegaWasserstein p)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) (s : Set.Icc a b) (k : Fin P) :
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν k
    (pushforwardProba (frozenVelocity hab ν k) hprop.1 hprop.2.1 hprop.2.2
      (μ_init k : ProbabilityMeasure ℝ) a s.1 : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro hprop
  change (((μ_init k : ProbabilityMeasure ℝ) : Measure ℝ).map
    (ODE.nonautonomousFlowHomeomorph (frozenVelocity hab ν k)
      hprop.1 hprop.2.1 hprop.2.2 a s.1)).support ⊆ Set.Icc (-1 : ℝ) 1
  rw [Measure.support_map_homeomorph]
  rintro _ ⟨x, hx, rfl⟩
  rw [ODE.nonautonomousFlowHomeomorph_apply]
  let γ (u : ℝ) : ℝ :=
    ODE.nonautonomousFlow (frozenVelocity hab ν k) hprop.1 hprop.2.1 hprop.2.2 a u x
  let m (u : ℝ) : ℝ := multiMeanFieldTarget p lam K_d σ κ_d ε
    (OmegaWasserstein.profileToMeasure (evalClamped hab ν u)) k (γ u)
  have hγa : γ a ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [γ, ODE.nonautonomousFlow_self] using (μ_init k).support_subset hx
  exact omega_invariant_of_hasDerivAt (hα k) m γ s.2.1 hγa
    (fun u _ ↦ abs_multiMeanFieldTarget_le_one p hlam_nonneg hlam_sum hK hκ
      (evalClamped hab ν u) k (γ u))
    (fun u _ ↦ by
      have hd := ODE.hasDerivAt_nonautonomousFlow (frozenVelocity hab ν k)
        hprop.1 hprop.2.1 hprop.2.2 a u x
      rwa [frozenVelocity, multiMeanFieldVelocity_eq_target] at hd)

/-- Short-time Picard–Banach operator mapping a continuous curve of law profiles `ν` on `[a, b]`
to the family of pushforward laws along the frozen-profile ODE flows starting from `μ_init` at
time `a`. -/
private def picardMap (hp_top : p ≠ ∞)
    (hα : ∀ k, 0 ≤ α k) (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    (hK : IsIntegratedPopKernel K_d)
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) {a b : ℝ} (hab : a ≤ b)
    (L_x C_W : ℝ≥0)
    (hLip : ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂)
    (μ_init : Fin P → OmegaWasserstein p)
    (ν : C(Set.Icc a b, Fin P → OmegaWasserstein p)) :
    C(Set.Icc a b, Fin P → OmegaWasserstein p) where
  toFun s k :=
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν k
    OmegaWasserstein.mk p
      (pushforwardProba (frozenVelocity hab ν k) hprop.1 hprop.2.1 hprop.2.2
        (μ_init k : ProbabilityMeasure ℝ) a s.1)
      (support_pushforwardProba_subset_omega hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip
        μ_init ν s k)
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν k
    have hcont_prob : Continuous fun s : Set.Icc a b ↦
        pushforwardProba (frozenVelocity hab ν k) hprop.1 hprop.2.1 hprop.2.2
          (μ_init k : ProbabilityMeasure ℝ) a s.1 :=
      (continuous_pushforwardProba (frozenVelocity hab ν k) hprop.1 hprop.2.1 hprop.2.2
        (μ_init k : ProbabilityMeasure ℝ) a).comp continuous_subtype_val
    exact continuousOn_univ.1 <| OmegaWasserstein.continuousOn_mk hp_top hcont_prob.continuousOn
      fun s ↦ support_pushforwardProba_subset_omega hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip
        μ_init ν s k

private theorem dist_picardMap_le (hp_top : p ≠ ∞)
    (hα : ∀ k, 0 ≤ α k) (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    (hK : IsIntegratedPopKernel K_d)
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) {a b : ℝ} (hab : a ≤ b)
    (L_x C_W : ℝ≥0)
    (hLip : ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂)
    (μ_init : Fin P → OmegaWasserstein p)
    (ν₁ ν₂ : C(Set.Icc a b, Fin P → OmegaWasserstein p)) :
    dist (picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_init ν₁)
      (picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_init ν₂) ≤
      (b - a) * (C_W : ℝ) * Real.exp ((L_x : ℝ) * (b - a)) * dist ν₁ ν₂ := by
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hC_nn : 0 ≤ (b - a) * (C_W : ℝ) * Real.exp ((L_x : ℝ) * (b - a)) * dist ν₁ ν₂ := by
    positivity
  rw [ContinuousMap.dist_le hC_nn]; intro s; rw [dist_pi_le_iff hC_nn]; intro k
  let hprop₁ := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν₁ k
  let hprop₂ := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν₂ k
  have hpert := TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le
    (frozenVelocity hab ν₁ k) (frozenVelocity hab ν₂ k)
    hprop₁.1 hprop₁.2.1 hprop₁.2.2 hprop₂.1 hprop₂.2.1 hprop₂.2.2
    (D := (C_W : ℝ) * dist ν₁ ν₂)
    (fun u z ↦ by
      have hv := hLip (evalClamped hab ν₁ u) (evalClamped hab ν₂ u) k z z
      rw [sub_self, abs_zero, mul_zero, zero_add] at hv; rw [Real.norm_eq_abs]
      exact hv.trans (mul_le_mul_of_nonneg_left (dist_evalClamped_le_norm hab ν₁ ν₂ u)
        C_W.coe_nonneg))
    (Fact.out : (1 : ℝ≥0∞) ≤ p) hp_top
    (μ := ((μ_init k : ProbabilityMeasure ℝ) : Measure ℝ))
    (ν := ((μ_init k : ProbabilityMeasure ℝ) : Measure ℝ)) rfl a s.1
  rw [TauCeti.wassersteinEDist_self, mul_zero, zero_add, measure_univ, ENNReal.one_rpow,
    mul_one, abs_of_nonneg (sub_nonneg.2 s.2.1)] at hpert
  have hg0 : 0 ≤ gronwallBound 0 L_x ((C_W : ℝ) * dist ν₁ ν₂) (s.1 - a) := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl (mul_nonneg C_W.coe_nonneg dist_nonneg) L_x.coe_nonneg
        (sub_nonneg.2 s.2.1)
  have hg_le : gronwallBound 0 L_x ((C_W : ℝ) * dist ν₁ ν₂) (s.1 - a) ≤
      (b - a) * (C_W : ℝ) * Real.exp ((L_x : ℝ) * (b - a)) * dist ν₁ ν₂ := by
    have h1 := gronwallBound_zero_le (x := s.1 - a) L_x.coe_nonneg
      (mul_nonneg C_W.coe_nonneg (dist_nonneg (x := ν₁) (y := ν₂)))
    have hsa : s.1 - a ≤ b - a := sub_le_sub_right s.2.2 a
    have hexp : Real.exp ((L_x : ℝ) * (s.1 - a)) ≤ Real.exp ((L_x : ℝ) * (b - a)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsa L_x.coe_nonneg)
    have h2 : (s.1 - a) * ((C_W : ℝ) * dist ν₁ ν₂) * Real.exp ((L_x : ℝ) * (s.1 - a)) ≤
        (b - a) * ((C_W : ℝ) * dist ν₁ ν₂) * Real.exp ((L_x : ℝ) * (b - a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsa (mul_nonneg C_W.coe_nonneg dist_nonneg))
        hexp (Real.exp_pos _).le (mul_nonneg hba (mul_nonneg C_W.coe_nonneg dist_nonneg))
    linarith
  change dist ((picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_init ν₁) s k)
    ((picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_init ν₂) s k) ≤ _
  rw [OmegaWasserstein.dist_eq]
  dsimp only [picardMap, ContinuousMap.coe_mk]
  rw [OmegaWasserstein.coe_mk, OmegaWasserstein.coe_mk]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpert).trans
    ((ENNReal.toReal_ofReal hg0).trans_le hg_le)

private theorem exists_contraction_step {T : ℝ} (hT : 0 ≤ T) (L_x C_W : ℝ≥0) :
    ∃ N : ℕ, 0 < N ∧ (T / N) * (C_W : ℝ) * Real.exp ((L_x : ℝ) * (T / N)) ≤ 1 / 2 := by
  let Kstep : ℝ := ((C_W : ℝ) + 1) * Real.exp ((L_x : ℝ) * (T + 1))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * T * Kstep)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp only [Nat.cast_zero] at hN
    have : 0 ≤ 2 * T * Kstep := by dsimp only [Kstep]; positivity
    linarith
  refine ⟨N, hN_pos, ?_⟩
  let δ : ℝ := T / N
  have hδ_nn : 0 ≤ δ := div_nonneg hT (Nat.cast_nonneg N)
  have hδ_le_T : δ ≤ T := div_le_self hT (Nat.one_le_cast.2 hN_pos)
  have hexp : Real.exp ((L_x : ℝ) * δ) ≤ Real.exp ((L_x : ℝ) * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) L_x.coe_nonneg)
  have h1 : δ * (C_W : ℝ) * Real.exp ((L_x : ℝ) * δ) ≤ δ * Kstep := by
    dsimp only [Kstep]
    calc δ * (C_W : ℝ) * Real.exp ((L_x : ℝ) * δ)
        = δ * ((C_W : ℝ) * Real.exp ((L_x : ℝ) * δ)) := by ring
      _ ≤ δ * (((C_W : ℝ) + 1) * Real.exp ((L_x : ℝ) * (T + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)) hδ_nn
  have h2 : δ * Kstep ≤ 1 / 2 := by
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hN_real]; linarith
  exact h1.trans h2

private theorem nonautonomousFlow_eq_of_eq_on_Icc {v₁ v₂ : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ≥0}
    (hc₁ : Continuous (Function.uncurry v₁)) (hl₁ : ∀ t, LipschitzWith L₁ (v₁ t))
    (hb₁ : ∃ M, ∀ t, ‖v₁ t 0‖ ≤ M)
    (hc₂ : Continuous (Function.uncurry v₂)) (hl₂ : ∀ t, LipschitzWith L₂ (v₂ t))
    (hb₂ : ∃ M, ∀ t, ‖v₂ t 0‖ ≤ M)
    {a u : ℝ} (hau : a ≤ u) (heq : ∀ r ∈ Set.Icc a u, v₂ r = v₁ r) (x : ℝ) :
    ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a u x =
      ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a u x := by
  have hap := dist_le_of_trajectories_ODE (v := v₁) (K := L₁) (a := a) (b := u)
    (f := fun r ↦ ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x)
    (g := fun r ↦ ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x) (δ := 0) hl₁
    (ODE.continuous_nonautonomousFlow_right v₁ hc₁ hl₁ hb₁ a x).continuousOn
    (fun r _ ↦ (ODE.hasDerivAt_nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x).hasDerivWithinAt)
    (ODE.continuous_nonautonomousFlow_right v₂ hc₂ hl₂ hb₂ a x).continuousOn
    (fun r hr ↦ ((ODE.hasDerivAt_nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x).hasDerivWithinAt)
      |>.congr_deriv (congrFun (heq r ⟨hr.1, hr.2.le⟩) _))
    (by simp) u ⟨hau, le_rfl⟩
  rw [zero_mul] at hap
  exact dist_le_zero.1 hap

private def mkOmegaCurve (hp_top : p ≠ ∞) {T : ℝ} (hT : 0 ≤ T)
    (μ : ℝ → Fin P → ProbabilityMeasure ℝ)
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
    (hcont : ∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T)) :
    C(Set.Icc 0 T, Fin P → OmegaWasserstein p) where
  toFun s k := OmegaWasserstein.mk p (μ s.1 k) (hsupp s.1 s.2 k)
  continuous_toFun := by
    let clamp0T (t : ℝ) : Set.Icc 0 T :=
      ⟨min (max t 0) T, ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩⟩
    have hclamp_id {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (clamp0T t).1 = t := by
      dsimp only [clamp0T]; rw [max_eq_left ht.1, min_eq_left ht.2]
    have hclamp_cont : Continuous fun t : ℝ ↦ (clamp0T t).1 :=
      (continuous_id.max continuous_const).min continuous_const
    refine continuous_pi fun k ↦ ?_
    have hc : Continuous fun t : ℝ ↦
        OmegaWasserstein.mk p (μ (clamp0T t).1 k) (hsupp (clamp0T t).1 (clamp0T t).2 k) :=
      continuousOn_univ.1 <| OmegaWasserstein.continuousOn_mk hp_top
        ((hcont k).comp hclamp_cont.continuousOn fun t _ ↦ (clamp0T t).2)
        (fun t ↦ hsupp (clamp0T t).1 (clamp0T t).2 k)
    exact (hc.comp continuous_subtype_val).congr fun s ↦ by ext; simp [hclamp_id s.2]

private theorem mkOmegaCurve_coe (hp_top : p ≠ ∞) {T : ℝ} (hT : 0 ≤ T)
    (μ : ℝ → Fin P → ProbabilityMeasure ℝ)
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
    (hcont : ∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T)) (s : Set.Icc 0 T) (r : Fin P) :
    (mkOmegaCurve hp_top hT μ hsupp hcont s r : ProbabilityMeasure ℝ) = μ s.1 r :=
  OmegaWasserstein.coe_mk p (μ s.1 r) (hsupp s.1 s.2 r)

private theorem wassersteinEDist_map_nonautonomousFlow_le_on_Icc
    {v₁ v₂ : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hc₁ : Continuous (Function.uncurry v₁)) (hl₁ : ∀ t, LipschitzWith L (v₁ t))
    (hb₁ : ∃ M, ∀ t, ‖v₁ t 0‖ ≤ M)
    (hc₂ : Continuous (Function.uncurry v₂)) (hl₂ : ∀ t, LipschitzWith L (v₂ t))
    (hb₂ : ∃ M, ∀ t, ‖v₂ t 0‖ ≤ M)
    {a u E : ℝ} (hau : a ≤ u) (hv_diff : ∀ r ∈ Set.Icc a u, ∀ z, ‖v₁ r z - v₂ r z‖ ≤ E)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    TauCeti.wassersteinEDist p
      (Q.map (ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a u))
      (Q.map (ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a u)) ≤
      ENNReal.ofReal (gronwallBound 0 L E (u - a)) := by
  have hm₁ := (ODE.lipschitzWith_nonautonomousFlow v₁ hc₁ hl₁ hb₁ a u).continuous.measurable
  have hm₂ := (ODE.lipschitzWith_nonautonomousFlow v₂ hc₂ hl₂ hb₂ a u).continuous.measurable
  have hpt (x : ℝ) : dist (ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a u x)
      (ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a u x) ≤ gronwallBound 0 L E (u - a) := by
    have hcont₁ : ContinuousOn (fun r ↦ ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x)
        (Set.Icc a u) := (ODE.continuous_nonautonomousFlow_right v₁ hc₁ hl₁ hb₁ a x).continuousOn
    have hcont₂ : ContinuousOn (fun r ↦ ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x)
        (Set.Icc a u) := (ODE.continuous_nonautonomousFlow_right v₂ hc₂ hl₂ hb₂ a x).continuousOn
    have hap := dist_le_of_approx_trajectories_ODE (v := v₁) (K := L) (a := a) (b := u)
      (f := fun r ↦ ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x)
      (g := fun r ↦ ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x)
      (f' := fun r ↦ v₁ r (ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x))
      (g' := fun r ↦ v₂ r (ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x))
      (εf := 0) (εg := E) (δ := 0) hl₁ hcont₁
      (fun r _ ↦ (ODE.hasDerivAt_nonautonomousFlow v₁ hc₁ hl₁ hb₁ a r x).hasDerivWithinAt)
      (fun _ _ ↦ (dist_self _).le) hcont₂
      (fun r _ ↦ (ODE.hasDerivAt_nonautonomousFlow v₂ hc₂ hl₂ hb₂ a r x).hasDerivWithinAt)
      (fun r hr ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hv_diff r ⟨hr.1, hr.2.le⟩ _)
      (by simp [ODE.nonautonomousFlow_self]) u ⟨hau, le_rfl⟩
    rwa [zero_add] at hap
  set f₁ := ODE.nonautonomousFlow v₁ hc₁ hl₁ hb₁ a u
  set f₂ := ODE.nonautonomousFlow v₂ hc₂ hl₂ hb₂ a u
  have hπ : TauCeti.IsCoupling (Q.map fun x ↦ (f₁ x, f₂ x)) (Q.map f₁) (Q.map f₂) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hm₁.prodMk hm₂)]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (hm₁.prodMk hm₂)]; rfl⟩
  refine (TauCeti.wassersteinEDist_le hπ p).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hm₁.prodMk hm₂).aemeasurable]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hc_enorm : eLpNorm (fun _ : ℝ ↦ ENNReal.ofReal (gronwallBound 0 L E (u - a))) p Q =
      ENNReal.ofReal (gronwallBound 0 L E (u - a)) := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero Q)]; simp
  rw [← hc_enorm]
  refine eLpNorm_mono_eNorm
    (measurable_edist.comp (hm₁.prodMk hm₂)).aestronglyMeasurable fun x ↦ ?_
  simp only [Function.comp_apply, eNorm_eq_self, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hpt x)

/-- Uniqueness of coupled continuity-equation solutions on `[0, T]` via Grönwall's inequality. -/
private theorem coupled_profile_unique (hp_top : p ≠ ∞)
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1) (hK : IsIntegratedPopKernel K_d)
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k))) {T : ℝ} (hT : 0 ≤ T)
    (L_x C_W : ℝ≥0)
    (hLip : ∀ (μ₁ μ₂ : Fin P → OmegaWasserstein p) (k : Fin P) (x₁ x₂ : ℝ),
      |multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₁) k x₁ -
        multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure μ₂) k x₂| ≤
        (L_x : ℝ) * |x₁ - x₂| + (C_W : ℝ) * dist μ₁ μ₂)
    {μ₁ μ₂ : ℝ → Fin P → ProbabilityMeasure ℝ}
    (hsupp₁ : ∀ t ∈ Set.Icc 0 T, ∀ k, (μ₁ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
    (hsupp₂ : ∀ t ∈ Set.Icc 0 T, ∀ k, (μ₂ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
    (hcont₁ : ∀ k, ContinuousOn (fun t ↦ μ₁ t k) (Set.Icc 0 T))
    (hcont₂ : ∀ k, ContinuousOn (fun t ↦ μ₂ t k) (Set.Icc 0 T))
    (hinit : ∀ k, μ₁ 0 k = μ₂ 0 k)
    (hce₁ : ∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ₁ t k : Measure ℝ))
      (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
        (fun r ↦ (μ₁ t r : Measure ℝ)) k x) 0 T)
    (hce₂ : ∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ₂ t k : Measure ℝ))
      (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
        (fun r ↦ (μ₂ t r : Measure ℝ)) k x) 0 T) :
    ∀ t ∈ Set.Icc 0 T, ∀ k, μ₁ t k = μ₂ t k := by
  let ν₁ := mkOmegaCurve hp_top hT μ₁ hsupp₁ hcont₁
  let ν₂ := mkOmegaCurve hp_top hT μ₂ hsupp₂ hcont₂
  have hpush_eq (ν : C(Set.Icc 0 T, Fin P → OmegaWasserstein p))
      (μ : ℝ → Fin P → ProbabilityMeasure ℝ)
      (hν_eq : ∀ s : Set.Icc 0 T, ∀ r, ((ν s r : ProbabilityMeasure ℝ) : Measure ℝ) =
        (μ s.1 r : Measure ℝ))
      (hcont : ∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T))
      (hce : ∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k x) 0 T) (k : Fin P) (s : Set.Icc 0 T)
      {hc hl hb} :
      (μ s.1 k : Measure ℝ) = (μ 0 k : Measure ℝ).map
        (ODE.nonautonomousFlow (frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε)
          (K_d := K_d) (κ_d := κ_d) hT ν k) hc (hl : ∀ t, LipschitzWith L_x _) hb 0 s.1) := by
    have hce_fr : TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε) (K_d := K_d) (κ_d := κ_d)
          hT ν k) 0 T := by
      refine (hce k).congr hc.measurable (ae_of_all _ fun t ht ↦ ae_of_all _ fun x ↦ ?_)
      have ht' : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
      dsimp only [frozenVelocity]; rw [evalClamped_of_mem hT ν ht']
      congr 1; funext r; rw [OmegaWasserstein.profileToMeasure_apply]
      exact (hν_eq ⟨t, ht'⟩ r).symm
    exact MeasureTheory.eq_map_flow_of_isContinuityEquation hc hl
      (ODE.nonautonomousFlow_self _ hc hl hb)
      (fun r x u ↦ ODE.hasDerivAt_nonautonomousFlow _ hc hl hb r u x)
      (ν := fun t ↦ (μ t k).toFiniteMeasure) hce_fr
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn (hcont k)) s.2
  obtain ⟨N, hN_pos, hfactor⟩ := exists_contraction_step hT L_x C_W
  let δ : ℝ := T / N
  have hδ_nn : 0 ≤ δ := div_nonneg hT (Nat.cast_nonneg N)
  have hn_le_T {n : ℕ} (hn : n ≤ N) : (n : ℝ) * δ ≤ T := by
    dsimp only [δ]
    calc (n : ℝ) * (T / N)
        ≤ (N : ℝ) * (T / N) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hδ_nn
      _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN_pos.ne')
  have hstep_eq : ∀ n (hn : n ≤ N) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (n * δ)),
      ν₁ ⟨t, ⟨ht.1, ht.2.trans (hn_le_T hn)⟩⟩ = ν₂ ⟨t, ⟨ht.1, ht.2.trans (hn_le_T hn)⟩⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      funext k; apply OmegaWasserstein.ext
      rw [mkOmegaCurve_coe hp_top hT μ₁ hsupp₁ hcont₁,
        mkOmegaCurve_coe hp_top hT μ₂ hsupp₂ hcont₂]
      exact ht0 ▸ hinit k
    | succ m ih =>
      intro hn t ht
      have hm_le : m ≤ N := Nat.le_of_succ_le hn
      by_cases htm : t ≤ m * δ
      · exact ih hm_le t ⟨ht.1, htm⟩
      · push Not at htm
        let a : ℝ := m * δ
        let b : ℝ := (m + 1 : ℕ) * δ
        have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hδ_nn
        have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith
        have hbT : b ≤ T := hn_le_T hn
        have ha_eq : ν₁ ⟨a, ⟨ha0, hab.trans hbT⟩⟩ = ν₂ ⟨a, ⟨ha0, hab.trans hbT⟩⟩ :=
          ih hm_le a ⟨ha0, le_rfl⟩
        have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
        let D : ℝ := ⨆ s : Set.Icc a b,
          dist (ν₁ ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩)
            (ν₂ ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩)
        have hD_bdd : BddAbove (Set.range fun s : Set.Icc a b ↦
            dist (ν₁ ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩)
              (ν₂ ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩)) :=
          ⟨2, by
            rintro _ ⟨s, rfl⟩; rw [dist_pi_le_iff (by norm_num)]
            exact fun _ ↦ OmegaWasserstein.dist_le_two _ _⟩
        have hD_nn : 0 ≤ D := le_ciSup_of_le hD_bdd ⟨a, left_mem_Icc.2 hab⟩ dist_nonneg
        have hD_le : D ≤ (1 / 2) * D := by
          refine ciSup_le fun s ↦ ?_
          rw [dist_pi_le_iff (by positivity)]; intro k
          obtain ⟨hc₁, hl₁, hb₁⟩ := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ
            hT L_x C_W hLip ν₁ k
          obtain ⟨hc₂, hl₂, hb₂⟩ := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ
            hT L_x C_W hLip ν₂ k
          have hm₁_as := (ODE.lipschitzWith_nonautonomousFlow _ hc₁ hl₁ hb₁ a s.1)
            |>.continuous.measurable
          have hm₁_0a := (ODE.lipschitzWith_nonautonomousFlow _ hc₁ hl₁ hb₁ 0 a)
            |>.continuous.measurable
          have hm₂_as := (ODE.lipschitzWith_nonautonomousFlow _ hc₂ hl₂ hb₂ a s.1)
            |>.continuous.measurable
          have hm₂_0a := (ODE.lipschitzWith_nonautonomousFlow _ hc₂ hl₂ hb₂ 0 a)
            |>.continuous.measurable
          have hν₁_eq (u : Set.Icc 0 T) (r : Fin P) :
              ((ν₁ u r : ProbabilityMeasure ℝ) : Measure ℝ) = (μ₁ u.1 r : Measure ℝ) :=
            congrArg ProbabilityMeasure.toMeasure (mkOmegaCurve_coe hp_top hT μ₁ hsupp₁ hcont₁ u r)
          have hν₂_eq (u : Set.Icc 0 T) (r : Fin P) :
              ((ν₂ u r : ProbabilityMeasure ℝ) : Measure ℝ) = (μ₂ u.1 r : Measure ℝ) :=
            congrArg ProbabilityMeasure.toMeasure (mkOmegaCurve_coe hp_top hT μ₂ hsupp₂ hcont₂ u r)
          have hmap₁ : (μ₁ s.1 k : Measure ℝ) = (μ₁ a k : Measure ℝ).map
              (ODE.nonautonomousFlow _ hc₁ hl₁ hb₁ a s.1) := by
            rw [hpush_eq ν₁ μ₁ hν₁_eq hcont₁ hce₁ k ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩
                (hc := hc₁) (hl := hl₁) (hb := hb₁),
              hpush_eq ν₁ μ₁ hν₁_eq hcont₁ hce₁ k ⟨a, ⟨ha0, hab.trans hbT⟩⟩
                (hc := hc₁) (hl := hl₁) (hb := hb₁),
              Measure.map_map hm₁_as hm₁_0a]
            congr 1; ext x; exact (ODE.nonautonomousFlow_trans _ hc₁ hl₁ hb₁ 0 a s.1 x).symm
          have hmap₂ : (μ₂ s.1 k : Measure ℝ) = (μ₂ a k : Measure ℝ).map
              (ODE.nonautonomousFlow _ hc₂ hl₂ hb₂ a s.1) := by
            rw [hpush_eq ν₂ μ₂ hν₂_eq hcont₂ hce₂ k ⟨s.1, ⟨ha0.trans s.2.1, s.2.2.trans hbT⟩⟩
                (hc := hc₂) (hl := hl₂) (hb := hb₂),
              hpush_eq ν₂ μ₂ hν₂_eq hcont₂ hce₂ k ⟨a, ⟨ha0, hab.trans hbT⟩⟩
                (hc := hc₂) (hl := hl₂) (hb := hb₂),
              Measure.map_map hm₂_as hm₂_0a]
            congr 1; ext x; exact (ODE.nonautonomousFlow_trans _ hc₂ hl₂ hb₂ 0 a s.1 x).symm
          have hμa_eq : (μ₁ a k : Measure ℝ) = (μ₂ a k : Measure ℝ) := by
            have h := congrArg OmegaWasserstein.toProbabilityMeasure (congrFun ha_eq k)
            rw [mkOmegaCurve_coe hp_top hT μ₁ hsupp₁ hcont₁,
              mkOmegaCurve_coe hp_top hT μ₂ hsupp₂ hcont₂] at h
            exact congrArg ProbabilityMeasure.toMeasure h
          have hpert : TauCeti.wassersteinEDist p
              (μ₁ s.1 k : Measure ℝ) (μ₂ s.1 k : Measure ℝ) ≤
              ENNReal.ofReal (gronwallBound 0 L_x ((C_W : ℝ) * D) (s.1 - a)) := by
            rw [hmap₁, hmap₂, hμa_eq]
            refine wassersteinEDist_map_nonautonomousFlow_le_on_Icc hc₁ hl₁ hb₁ hc₂ hl₂ hb₂
              s.2.1 (fun u hu z ↦ ?_) (μ₂ a k : Measure ℝ)
            have hu_ab : u ∈ Set.Icc a b := ⟨hu.1, hu.2.trans s.2.2⟩
            have hu_0T : u ∈ Set.Icc 0 T := ⟨ha0.trans hu.1, hu_ab.2.trans hbT⟩
            have hv := hLip (ν₁ ⟨u, hu_0T⟩) (ν₂ ⟨u, hu_0T⟩) k z z
            rw [sub_self, abs_zero, mul_zero, zero_add] at hv
            dsimp only [frozenVelocity]
            rw [evalClamped_of_mem hT ν₁ hu_0T, evalClamped_of_mem hT ν₂ hu_0T, Real.norm_eq_abs]
            exact hv.trans (mul_le_mul_of_nonneg_left
              (le_ciSup hD_bdd (⟨u, hu_ab⟩ : Set.Icc a b)) C_W.coe_nonneg)
          have hg0 : 0 ≤ gronwallBound 0 L_x ((C_W : ℝ) * D) (s.1 - a) := by
            simpa only [gronwallBound_x0] using
              gronwallBound_mono le_rfl (mul_nonneg C_W.coe_nonneg hD_nn) L_x.coe_nonneg
                (sub_nonneg.2 s.2.1)
          have hg_le : gronwallBound 0 L_x ((C_W : ℝ) * D) (s.1 - a) ≤ (1 / 2) * D := by
            have h1 := gronwallBound_zero_le (x := s.1 - a) L_x.coe_nonneg
              (mul_nonneg C_W.coe_nonneg hD_nn)
            have hsa : s.1 - a ≤ δ := by
              have hs_le : s.1 ≤ b := s.2.2
              dsimp only [a, b] at hs_le ⊢; push_cast at hs_le; linarith
            have hexp : Real.exp ((L_x : ℝ) * (s.1 - a)) ≤ Real.exp ((L_x : ℝ) * δ) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsa L_x.coe_nonneg)
            calc gronwallBound 0 L_x ((C_W : ℝ) * D) (s.1 - a)
                ≤ (s.1 - a) * ((C_W : ℝ) * D) * Real.exp ((L_x : ℝ) * (s.1 - a)) := h1
              _ ≤ δ * ((C_W : ℝ) * D) * Real.exp ((L_x : ℝ) * δ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hsa (mul_nonneg C_W.coe_nonneg hD_nn))
                    hexp (Real.exp_pos _).le (mul_nonneg hδ_nn (mul_nonneg C_W.coe_nonneg hD_nn))
              _ = (δ * (C_W : ℝ) * Real.exp ((L_x : ℝ) * δ)) * D := by ring
              _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hfactor hD_nn
          rw [OmegaWasserstein.dist_eq, mkOmegaCurve_coe hp_top hT μ₁ hsupp₁ hcont₁,
            mkOmegaCurve_coe hp_top hT μ₂ hsupp₂ hcont₂]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpert).trans
            ((ENNReal.toReal_ofReal hg0).trans_le hg_le)
        have hD_zero : D = 0 := by linarith
        have ht_ab : t ∈ Set.Icc a b := ⟨htm.le, ht.2⟩
        have hd_zero : dist (ν₁ ⟨t, ⟨ha0.trans ht_ab.1, ht_ab.2.trans hbT⟩⟩)
            (ν₂ ⟨t, ⟨ha0.trans ht_ab.1, ht_ab.2.trans hbT⟩⟩) = 0 :=
          le_antisymm
            ((le_ciSup hD_bdd (⟨t, ht_ab⟩ : Set.Icc a b)).trans_eq hD_zero) dist_nonneg
        exact dist_eq_zero.1 hd_zero
  intro t ht k
  have htN : t ∈ Set.Icc (0 : ℝ) (N * δ) := by
    refine ⟨ht.1, ?_⟩
    dsimp only [δ]; rw [mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN_pos.ne')]; exact ht.2
  have h := congrArg OmegaWasserstein.toProbabilityMeasure (congrFun (hstep_eq N le_rfl t htN) k)
  rwa [mkOmegaCurve_coe hp_top hT μ₁ hsupp₁ hcont₁,
    mkOmegaCurve_coe hp_top hT μ₂ hsupp₂ hcont₂] at h

private theorem ode_unique_on_Icc {v : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hv_lip : ∀ t, LipschitzWith L (v t))
    {T : ℝ} {γ₁ γ₂ : ℝ → ℝ} (h0 : γ₁ 0 = γ₂ 0)
    (hc₁ : ContinuousOn γ₁ (Set.Icc 0 T)) (hc₂ : ContinuousOn γ₂ (Set.Icc 0 T))
    (hd₁ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₁ (v t (γ₁ t)) (Set.Icc 0 T) t)
    (hd₂ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₂ (v t (γ₂ t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, γ₁ t = γ₂ t := by
  have to_Ici {γ : ℝ → ℝ}
      (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (v t (γ t)) (Set.Icc 0 T) t)
      (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      HasDerivWithinAt γ (v t (γ t)) (Set.Ici t) t :=
    (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
        ⟨Set.Iio T, Iio_mem_nhds ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩)
  intro t ht
  have hap := dist_le_of_trajectories_ODE (v := v) (K := L) (a := 0) (b := T)
    (f := γ₁) (g := γ₂) (δ := 0) hv_lip hc₁ (to_Ici hd₁) hc₂ (to_Ici hd₂)
    (by simp [h0]) t ht
  rw [zero_mul] at hap
  exact dist_le_zero.1 hap

end CoupledSystem

/-! ### Main well-posedness theorems and sharpness witnesses -/

/-- **Well-posedness of the integrated multi-population mean-field model and coupled continuity
equations.** Let `1 ≤ p < ∞`, `T > 0`, stubbornness parameters `α k ≥ 0`, nonnegative population
weights `lam` summing to `1`, population kernel `K_d` satisfying `IsIntegratedPopKernel`, local
opinion kernels `κ_d k (·, ·, ε k)` satisfying `IsIntegratedLocalKernel`, and initial probability
distributions `μ₀ k` supported in `[-1, 1]`.

1. **Coupled continuity equations:** There exists a unique narrowly continuous family
   `μ : ℝ → Fin P → ProbabilityMeasure ℝ` on `[0, T]` supported in `[-1, 1]` with `μ 0 = μ₀`
   solving the coupled continuity-equation system on `(0, T)`.
2. **Characteristic flow and pushforward law:** There exists a measurable `C¹` characteristic flow
   `Φ : Fin P → ℝ → ℝ → ℝ` pushing `(μ₀ k : Measure ℝ)` forward to `(μ t k : Measure ℝ)` at every
   `t ∈ [0, T]`.
3. **Representative agent trajectories:** For every initial state vector `x₀ ∈ [-1, 1]^P`, there
   exists a unique `C¹` trajectory `X : ℝ → Fin P → ℝ` on `[0, T]` solving the mean-field ODE
   system on `[0, T]` with `X 0 = x₀`, and `X t k ∈ [-1, 1]` for all `t ∈ [0, T]` and `k`. -/
theorem multiMeanField_wellPosed (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : ℕ} {T : ℝ} (hT : 0 < T) {α lam σ ε : Fin P → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d)
    {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)))
    (μ₀ : Fin P → ProbabilityMeasure ℝ)
    (hμ₀_supp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) :
    ∃ μ : ℝ → Fin P → ProbabilityMeasure ℝ,
      (∀ k, μ 0 k = μ₀ k) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T)) ∧
      (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k x) 0 T) ∧
      (∀ μ' : ℝ → Fin P → ProbabilityMeasure ℝ, (∀ k, μ' 0 k = μ₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k, (μ' t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) →
        (∀ k, ContinuousOn (fun t ↦ μ' t k) (Set.Icc 0 T)) →
        (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ' t k : Measure ℝ))
          (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
            (fun r ↦ (μ' t r : Measure ℝ)) k x) 0 T) →
        ∀ t ∈ Set.Icc 0 T, ∀ k, μ' t k = μ t k) ∧
      (∃ Φ : Fin P → ℝ → ℝ → ℝ, (∀ k x, Φ k 0 x = x) ∧
        (∀ k x, ContDiffOn ℝ 1 (fun t ↦ Φ k t x) (Set.Icc 0 T)) ∧
        (∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ Φ k s x)
          (multiMeanFieldVelocity p α lam K_d σ κ_d ε
            (fun r ↦ (μ t r : Measure ℝ)) k (Φ k t x)) (Set.Icc 0 T) t) ∧
        (∀ k, ∀ t ∈ Set.Icc 0 T, Measurable (Φ k t) ∧
          (μ t k : Measure ℝ) = (μ₀ k : Measure ℝ).map (Φ k t)) ∧
        (∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, Φ k t x ∈ Set.Icc (-1 : ℝ) 1)) ∧
      (∀ x₀ : Fin P → ℝ, (∀ k, x₀ k ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ X : ℝ → Fin P → ℝ, (∀ k, X 0 k = x₀ k) ∧
          (∀ k, ContDiffOn ℝ 1 (fun t ↦ X t k) (Set.Icc 0 T)) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ k, HasDerivWithinAt (fun s ↦ X s k)
            (multiMeanFieldVelocity p α lam K_d σ κ_d ε
              (fun r ↦ (μ t r : Measure ℝ)) k (X t k)) (Set.Icc 0 T) t) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ k, X t k ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ X' : ℝ → Fin P → ℝ, (∀ k, X' 0 k = x₀ k) →
            (∀ k, ContinuousOn (fun t ↦ X' t k) (Set.Icc 0 T)) →
            (∀ t ∈ Set.Icc 0 T, ∀ k, HasDerivWithinAt (fun s ↦ X' s k)
              (multiMeanFieldVelocity p α lam K_d σ κ_d ε
                (fun r ↦ (μ t r : Measure ℝ)) k (X' t k)) (Set.Icc 0 T) t) →
            ∀ t ∈ Set.Icc 0 T, ∀ k, X' t k = X t k)) := by
  obtain ⟨L_x, C_W, hLip⟩ :=
    exists_multiMeanFieldVelocity_lipschitz p α (σ := σ) hlam_nonneg hlam_sum hK hκ
  obtain ⟨N, hN_pos, hfactor⟩ := exists_contraction_step hT.le L_x C_W
  let δ : ℝ := T / N
  have hδ_pos : 0 < δ := div_pos hT (Nat.cast_pos.2 hN_pos)
  have hshort (a b : ℝ) (hab : a ≤ b) (hba : b - a = δ) (μ_a : Fin P → OmegaWasserstein p) :
      ∃ ν : C(Set.Icc a b, Fin P → OmegaWasserstein p),
        picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_a ν = ν := by
    have : Nonempty C(Set.Icc a b, Fin P → OmegaWasserstein p) := ⟨ContinuousMap.const _ μ_a⟩
    have hcontr : ContractingWith (1 / 2 : ℝ≥0)
        (picardMap hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip μ_a) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ν₁ ν₂ ↦ ?_⟩
      refine (dist_picardMap_le hp_top hα hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip
        μ_a ν₁ ν₂).trans ?_
      rw [hba]; exact mul_le_mul_of_nonneg_right hfactor dist_nonneg
    exact ⟨hcontr.fixedPoint _, hcontr.fixedPoint_isFixedPt⟩
  let μ₀_W : Fin P → OmegaWasserstein p := fun k ↦ OmegaWasserstein.mk p (μ₀ k) (hμ₀_supp k)
  have hglobal_step : ∀ m : ℕ,
      ∃ ν : C(Set.Icc (0 : ℝ) (m * δ), Fin P → OmegaWasserstein p),
        ν ⟨0, ⟨le_rfl, mul_nonneg (Nat.cast_nonneg m) hδ_pos.le⟩⟩ = μ₀_W ∧
        ∀ s : Set.Icc (0 : ℝ) (m * δ), ∀ k : Fin P,
          let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ
            (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le) L_x C_W hLip ν k
          ((ν s k : ProbabilityMeasure ℝ) : Measure ℝ) =
            (μ₀ k : Measure ℝ).map
              (ODE.nonautonomousFlow (frozenVelocity
                  (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le) ν k)
                hprop.1 hprop.2.1 hprop.2.2 0 s.1) := by
    intro m
    induction m with
    | zero =>
      let ν₀ : C(Set.Icc (0 : ℝ) ((0 : ℕ) * δ), Fin P → OmegaWasserstein p) :=
        ContinuousMap.const _ μ₀_W
      refine ⟨ν₀, rfl, fun s k ↦ ?_⟩
      intro hprop
      have hs0 : s.1 = 0 := le_antisymm (by simpa using s.2.2) s.2.1
      dsimp only [ν₀, ContinuousMap.const_apply, μ₀_W]
      rw [OmegaWasserstein.coe_mk, hs0]
      have hid : ODE.nonautonomousFlow
          (frozenVelocity (mul_nonneg (Nat.cast_nonneg 0) hδ_pos.le) ν₀ k)
          hprop.1 hprop.2.1 hprop.2.2 0 0 = id :=
        funext (ODE.nonautonomousFlow_self _ _ _ _ 0)
      rw [hid, Measure.map_id]
    | succ m ih =>
      obtain ⟨ν_m, hν_m0, hν_m_push⟩ := ih
      let a : ℝ := m * δ
      let b : ℝ := (m + 1 : ℕ) * δ
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hδ_pos.le
      have hb0 : 0 ≤ b := mul_nonneg (Nat.cast_nonneg (m + 1)) hδ_pos.le
      have hba : b - a = δ := by dsimp only [a, b]; push_cast; ring
      have hab : a ≤ b := by linarith
      let μ_a : Fin P → OmegaWasserstein p := ν_m ⟨a, ⟨ha0, le_rfl⟩⟩
      obtain ⟨ν_loc, hν_loc_fp⟩ := hshort a b hab hba μ_a
      have hglue_at_a : ν_loc ⟨a, ⟨le_rfl, hab⟩⟩ = μ_a := by
        rw [← hν_loc_fp]; funext k; apply OmegaWasserstein.ext
        dsimp only [picardMap, ContinuousMap.coe_mk]
        rw [OmegaWasserstein.coe_mk]
        apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq; intro A _
        let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν_loc k
        have hid : ODE.nonautonomousFlow (frozenVelocity hab ν_loc k)
            hprop.1 hprop.2.1 hprop.2.2 a a = id :=
          funext (ODE.nonautonomousFlow_self _ _ _ _ a)
        change ((μ_a k : ProbabilityMeasure ℝ) : Measure ℝ).map
          (ODE.nonautonomousFlow (frozenVelocity hab ν_loc k)
            hprop.1 hprop.2.1 hprop.2.2 a a) A = _
        rw [hid, Measure.map_id]
      let f_left : Set.Icc (0 : ℝ) b → Fin P → OmegaWasserstein p := fun s ↦
        ν_m ⟨min s.1 a, ⟨le_min s.2.1 ha0, min_le_right _ _⟩⟩
      let f_right : Set.Icc (0 : ℝ) b → Fin P → OmegaWasserstein p := fun s ↦
        ν_loc ⟨max s.1 a, ⟨le_max_right _ _, max_le s.2.2 hab⟩⟩
      have hf_left_cont : Continuous f_left :=
        ν_m.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)
      have hf_right_cont : Continuous f_right :=
        ν_loc.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _)
      let ν_next : C(Set.Icc (0 : ℝ) b, Fin P → OmegaWasserstein p) :=
        ⟨fun s ↦ if s.1 ≤ a then f_left s else f_right s,
          Continuous.if_le hf_left_cont hf_right_cont continuous_subtype_val continuous_const
            fun s hs ↦ by
              dsimp only [f_left, f_right] at *
              have h1 : (⟨min s.1 a, ⟨le_min s.2.1 ha0, min_le_right s.1 a⟩⟩ :
                  Set.Icc (0 : ℝ) a) = ⟨a, ⟨ha0, le_rfl⟩⟩ := Subtype.ext (by simp [hs])
              have h2 : (⟨max s.1 a, ⟨le_max_right s.1 a, max_le s.2.2 hab⟩⟩ :
                  Set.Icc a b) = ⟨a, ⟨le_rfl, hab⟩⟩ := Subtype.ext (by simp [hs])
              rw [h1, h2, hglue_at_a]⟩
      have hν_next_left {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) a) :
          ν_next ⟨t, ⟨ht.1, ht.2.trans hab⟩⟩ = ν_m ⟨t, ht⟩ := by
        change (if t ≤ a then f_left ⟨t, ⟨ht.1, ht.2.trans hab⟩⟩
          else f_right ⟨t, ⟨ht.1, ht.2.trans hab⟩⟩) = ν_m ⟨t, ht⟩
        split_ifs with hta
        · dsimp only [f_left]; congr 1; exact Subtype.ext (min_eq_left ht.2)
        · exact absurd ht.2 hta
      have hν_next_right {t : ℝ} (ht : t ∈ Set.Icc a b) :
          ν_next ⟨t, ⟨ha0.trans ht.1, ht.2⟩⟩ = ν_loc ⟨t, ht⟩ := by
        change (if t ≤ a then f_left ⟨t, ⟨ha0.trans ht.1, ht.2⟩⟩
          else f_right ⟨t, ⟨ha0.trans ht.1, ht.2⟩⟩) = ν_loc ⟨t, ht⟩
        split_ifs with hta
        · have hteq : t = a := le_antisymm hta ht.1
          dsimp only [f_left]
          have h1 : (⟨min t a, ⟨le_min (ha0.trans ht.1) ha0, min_le_right t a⟩⟩ :
              Set.Icc (0 : ℝ) a) = ⟨a, ⟨ha0, le_rfl⟩⟩ := Subtype.ext (by simp [hteq])
          have h2 : (⟨t, ht⟩ : Set.Icc a b) = ⟨a, ⟨le_rfl, hab⟩⟩ := Subtype.ext hteq
          rw [h1, h2, hglue_at_a]
        · dsimp only [f_right]; congr 1; exact Subtype.ext (max_eq_left ht.1)
      refine ⟨ν_next, by rw [hν_next_left ⟨le_rfl, ha0⟩, hν_m0], fun s k ↦ ?_⟩
      intro hprop_next
      let hprop_m := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ ha0 L_x C_W hLip ν_m k
      let hprop_loc := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hab L_x C_W hLip ν_loc k
      have hflow_left_eq {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) a) (x : ℝ) :
          ODE.nonautonomousFlow (frozenVelocity hb0 ν_next k)
            hprop_next.1 hprop_next.2.1 hprop_next.2.2 0 u x =
          ODE.nonautonomousFlow (frozenVelocity ha0 ν_m k)
            hprop_m.1 hprop_m.2.1 hprop_m.2.2 0 u x :=
        nonautonomousFlow_eq_of_eq_on_Icc hprop_next.1 hprop_next.2.1 hprop_next.2.2
          hprop_m.1 hprop_m.2.1 hprop_m.2.2 hu.1 (fun r hr ↦ by
            have hr_a : r ∈ Set.Icc (0 : ℝ) a := ⟨hr.1, hr.2.trans hu.2⟩
            ext z; dsimp only [frozenVelocity]
            rw [evalClamped_of_mem ha0 ν_m hr_a,
              evalClamped_of_mem hb0 ν_next ⟨hr.1, hr_a.2.trans hab⟩, hν_next_left hr_a]) x
      by_cases hsa : s.1 ≤ a
      · rw [show ν_next s = ν_m ⟨s.1, ⟨s.2.1, hsa⟩⟩ from hν_next_left ⟨s.2.1, hsa⟩,
          hν_m_push ⟨s.1, ⟨s.2.1, hsa⟩⟩ k]
        congr 1; ext x; exact (hflow_left_eq ⟨s.2.1, hsa⟩ x).symm
      · push Not at hsa
        have hs_ab : s.1 ∈ Set.Icc a b := ⟨hsa.le, s.2.2⟩
        have hflow_right_eq (y : ℝ) :
            ODE.nonautonomousFlow (frozenVelocity hb0 ν_next k)
              hprop_next.1 hprop_next.2.1 hprop_next.2.2 a s.1 y =
            ODE.nonautonomousFlow (frozenVelocity hab ν_loc k)
              hprop_loc.1 hprop_loc.2.1 hprop_loc.2.2 a s.1 y :=
          nonautonomousFlow_eq_of_eq_on_Icc hprop_next.1 hprop_next.2.1 hprop_next.2.2
            hprop_loc.1 hprop_loc.2.1 hprop_loc.2.2 hsa.le (fun r hr ↦ by
              have hr_ab : r ∈ Set.Icc a b := ⟨hr.1, hr.2.trans s.2.2⟩
              ext z; dsimp only [frozenVelocity]
              rw [evalClamped_of_mem hab ν_loc hr_ab,
                evalClamped_of_mem hb0 ν_next ⟨ha0.trans hr.1, hr_ab.2⟩, hν_next_right hr_ab]) y
        have hloc_push : ((ν_loc ⟨s.1, hs_ab⟩ k : ProbabilityMeasure ℝ) : Measure ℝ) =
            ((μ_a k : ProbabilityMeasure ℝ) : Measure ℝ).map
              (ODE.nonautonomousFlow (frozenVelocity hab ν_loc k)
                hprop_loc.1 hprop_loc.2.1 hprop_loc.2.2 a s.1) := by
          have hfp_k := congrFun (congrArg (fun φ : C(Set.Icc a b, _) ↦ φ ⟨s.1, hs_ab⟩) hν_loc_fp) k
          rw [← hfp_k]
          dsimp only [picardMap, ContinuousMap.coe_mk]
          rw [OmegaWasserstein.coe_mk]; rfl
        have hm_loc : Measurable (ODE.nonautonomousFlow (frozenVelocity hab ν_loc k)
            hprop_loc.1 hprop_loc.2.1 hprop_loc.2.2 a s.1) :=
          (ODE.lipschitzWith_nonautonomousFlow _ hprop_loc.1 hprop_loc.2.1 hprop_loc.2.2 a s.1)
            |>.continuous.measurable
        have hm_m : Measurable (ODE.nonautonomousFlow (frozenVelocity ha0 ν_m k)
            hprop_m.1 hprop_m.2.1 hprop_m.2.2 0 a) :=
          (ODE.lipschitzWith_nonautonomousFlow _ hprop_m.1 hprop_m.2.1 hprop_m.2.2 0 a)
            |>.continuous.measurable
        rw [show ν_next s = ν_loc ⟨s.1, hs_ab⟩ from hν_next_right hs_ab,
          hloc_push, hν_m_push ⟨a, ⟨ha0, le_rfl⟩⟩ k, Measure.map_map hm_loc hm_m]
        congr 1; ext x
        simp only [Function.comp_apply, ← hflow_right_eq, ← hflow_left_eq ⟨ha0, le_rfl⟩]
        exact ODE.nonautonomousFlow_trans (frozenVelocity hb0 ν_next k)
          hprop_next.1 hprop_next.2.1 hprop_next.2.2 0 a s.1 x
  have hNT : (N : ℝ) * δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN_pos.ne')
  obtain ⟨ν_N, hν_N0, hν_N_push⟩ := hglobal_step N
  let ν_T : C(Set.Icc 0 T, Fin P → OmegaWasserstein p) :=
    ⟨fun s ↦ ν_N ⟨s.1, ⟨s.2.1, hNT.symm ▸ s.2.2⟩⟩,
      ν_N.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  have hν_T_push (s : Set.Icc 0 T) (k : Fin P) :
      let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
      ((ν_T s k : ProbabilityMeasure ℝ) : Measure ℝ) =
        (μ₀ k : Measure ℝ).map
          (ODE.nonautonomousFlow (frozenVelocity hT.le ν_T k)
            hprop.1 hprop.2.1 hprop.2.2 0 s.1) := by
    intro hprop_T
    let h0N := mul_nonneg (Nat.cast_nonneg N) hδ_pos.le
    let hprop_N := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ h0N L_x C_W hLip ν_N k
    have hv_eq :
        frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε) (K_d := K_d) (κ_d := κ_d)
          hT.le ν_T k =
        frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε) (K_d := K_d) (κ_d := κ_d)
          h0N ν_N k := by
      ext t x; dsimp only [frozenVelocity, evalClamped, ν_T, ContinuousMap.coe_mk]
      exact congrArg
        (fun u : Set.Icc (0 : ℝ) (N * δ) ↦
          multiMeanFieldVelocity p α lam K_d σ κ_d ε (OmegaWasserstein.profileToMeasure (ν_N u))
            k x)
        (Subtype.ext (by change min (max t 0) T = min (max t 0) (N * δ); rw [hNT]))
    have hflow_eq : ODE.nonautonomousFlow (frozenVelocity hT.le ν_T k)
        hprop_T.1 hprop_T.2.1 hprop_T.2.2 0 s.1 =
      ODE.nonautonomousFlow (frozenVelocity h0N ν_N k)
        hprop_N.1 hprop_N.2.1 hprop_N.2.2 0 s.1 :=
      funext (nonautonomousFlow_eq_of_eq_on_Icc hprop_T.1 hprop_T.2.1 hprop_T.2.2
        hprop_N.1 hprop_N.2.1 hprop_N.2.2 s.2.1 fun r _ ↦ congrFun hv_eq.symm r)
    rw [hflow_eq]
    exact hν_N_push ⟨s.1, ⟨s.2.1, hNT.symm ▸ s.2.2⟩⟩ k
  let μ (t : ℝ) (k : Fin P) : ProbabilityMeasure ℝ :=
    (evalClamped hT.le ν_T t k : ProbabilityMeasure ℝ)
  have hμ_mem {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin P) :
      μ t k = (ν_T ⟨t, ht⟩ k : ProbabilityMeasure ℝ) := by
    dsimp only [μ]
    rw [evalClamped_of_mem hT.le ν_T ht]
  have hμ_0 (k : Fin P) : μ 0 k = μ₀ k := by
    rw [hμ_mem ⟨le_rfl, hT.le⟩ k]
    have h0 := congrFun hν_N0 k
    simpa [ν_T, μ₀_W] using congrArg OmegaWasserstein.toProbabilityMeasure h0
  have hμ_supp (t : ℝ) (_ : t ∈ Set.Icc 0 T) (k : Fin P) :
      (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 :=
    (evalClamped hT.le ν_T t k).support_subset
  have hμ_cont (k : Fin P) : ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T) :=
    (OmegaWasserstein.continuous_toProbabilityMeasure.comp
      ((continuous_apply k).comp (continuous_evalClamped hT.le ν_T))).continuousOn
  have hvel_eq_frozen (t x : ℝ) (k : Fin P) :
      multiMeanFieldVelocity p α lam K_d σ κ_d ε (fun r ↦ (μ t r : Measure ℝ)) k x =
        frozenVelocity (α := α) (lam := lam) (σ := σ) (ε := ε) (K_d := K_d) (κ_d := κ_d)
          hT.le ν_T k t x := by
    dsimp only [μ, frozenVelocity]
    congr 1; funext r; exact (OmegaWasserstein.profileToMeasure_apply _ r).symm
  have hμ_ce (k : Fin P) : TauCeti.IsContinuityEquation
      (fun t ↦ (μ t k : Measure ℝ))
      (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
        (fun r ↦ (μ t r : Measure ℝ)) k x) 0 T := by
    simp_rw [hvel_eq_frozen]
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    have hce_push := isContinuityEquation_map_nonautonomousFlow (frozenVelocity hT.le ν_T k)
      hprop.1 hprop.2.1 hprop.2.2 (μ₀ k : Measure ℝ) (hμ₀_supp k) hT.le
    have hμ_eq_all (t : ℝ) :
        (μ t k : Measure ℝ) = (μ₀ k : Measure ℝ).map
          (ODE.nonautonomousFlow (frozenVelocity hT.le ν_T k)
            hprop.1 hprop.2.1 hprop.2.2 0 (min (max t 0) T)) :=
      hν_T_push ⟨min (max t 0) T, ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩⟩ k
    have hμ_eq_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
        (μ t k : Measure ℝ) = (μ₀ k : Measure ℝ).map
          (ODE.nonautonomousFlow (frozenVelocity hT.le ν_T k) hprop.1 hprop.2.1 hprop.2.2 0 t) := by
      rw [hμ_eq_all t, max_eq_left ht.1.le, min_eq_left ht.2.le]
    have hmeas_μ : Measurable fun t : ℝ ↦ (μ t k : Measure ℝ) := by
      simp_rw [hμ_eq_all]
      exact hce_push.measurable.comp
        (((continuous_id.max continuous_const).min continuous_const).measurable)
    refine ⟨hmeas_μ, hprop.1.measurable,
      (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hμ_eq_Ioo ht]).trans_lt
        hce_push.lintegral_measure_univ_lt_top,
      (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hμ_eq_Ioo ht]).trans_lt
        hce_push.lintegral_lintegral_enorm_lt_top,
      fun φ hφ hφc hφs ↦
        (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hμ_eq_Ioo ht]).trans
          (hce_push.integral_integral_fderiv_eq_zero hφ hφc hφs)⟩
  let Φ (k : Fin P) (t x : ℝ) : ℝ :=
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    ODE.nonautonomousFlow (frozenVelocity hT.le ν_T k) hprop.1 hprop.2.1 hprop.2.2 0 t x
  have hΦ_0 (k : Fin P) (x : ℝ) : Φ k 0 x = x := ODE.nonautonomousFlow_self _ _ _ _ 0 x
  have hΦ_cd (k : Fin P) (x : ℝ) : ContDiffOn ℝ 1 (fun t ↦ Φ k t x) (Set.Icc 0 T) := by
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    have hd (t : ℝ) := ODE.hasDerivAt_nonautonomousFlow (frozenVelocity hT.le ν_T k)
      hprop.1 hprop.2.1 hprop.2.2 0 t x
    have hcont_Φ : Continuous fun t ↦ Φ k t x :=
      ODE.continuous_nonautonomousFlow_right (frozenVelocity hT.le ν_T k)
        hprop.1 hprop.2.1 hprop.2.2 0 x
    exact (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt,
      (hprop.1.comp (continuous_id.prodMk hcont_Φ)).congr fun t ↦ (hd t).deriv.symm⟩).contDiffOn
  have hΦ_deriv (k : Fin P) (t : ℝ) (_ : t ∈ Set.Icc 0 T) (x : ℝ) :
      HasDerivWithinAt (fun s ↦ Φ k s x)
        (multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k (Φ k t x)) (Set.Icc 0 T) t := by
    rw [hvel_eq_frozen]
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    exact (ODE.hasDerivAt_nonautonomousFlow (frozenVelocity hT.le ν_T k)
      hprop.1 hprop.2.1 hprop.2.2 0 t x).hasDerivWithinAt
  have hΦ_push (k : Fin P) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Measurable (Φ k t) ∧ (μ t k : Measure ℝ) = (μ₀ k : Measure ℝ).map (Φ k t) := by
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    refine ⟨(ODE.lipschitzWith_nonautonomousFlow (frozenVelocity hT.le ν_T k)
        hprop.1 hprop.2.1 hprop.2.2 0 t).continuous.measurable, ?_⟩
    rw [hμ_mem ht k]; exact hν_T_push ⟨t, ht⟩ k
  have hΦ_inv (k : Fin P) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Φ k t x ∈ Set.Icc (-1 : ℝ) 1 := by
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    let m (u : ℝ) : ℝ := multiMeanFieldTarget p lam K_d σ κ_d ε
      (OmegaWasserstein.profileToMeasure (evalClamped hT.le ν_T u)) k (Φ k u x)
    have hx0 : Φ k 0 x ∈ Set.Icc (-1 : ℝ) 1 := by rwa [hΦ_0]
    exact omega_invariant_of_hasDerivAt (hα k) m (fun u ↦ Φ k u x) ht.1 hx0
      (fun u _ ↦ abs_multiMeanFieldTarget_le_one p hlam_nonneg hlam_sum hK hκ
        (evalClamped hT.le ν_T u) k (Φ k u x))
      (fun u _ ↦ by
        have hd := ODE.hasDerivAt_nonautonomousFlow (frozenVelocity hT.le ν_T k)
          hprop.1 hprop.2.1 hprop.2.2 0 u x
        rwa [frozenVelocity, multiMeanFieldVelocity_eq_target] at hd)
  have hΦ_uniq (k : Fin P) (x : ℝ) (γ : ℝ → ℝ) (hγ0 : γ 0 = x)
      (hγc : ContinuousOn γ (Set.Icc 0 T))
      (hγd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
        (multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k (γ t)) (Set.Icc 0 T) t) :
      ∀ t ∈ Set.Icc 0 T, γ t = Φ k t x := by
    let hprop := frozenVelocity_properties hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip ν_T k
    exact ode_unique_on_Icc hprop.2.1 (hγ0.trans (hΦ_0 k x).symm) hγc (hΦ_cd k x).continuousOn
      (fun t ht ↦ by simpa only [hvel_eq_frozen] using hγd t ht)
      (fun t ht ↦ by simpa only [hvel_eq_frozen] using hΦ_deriv k t ht x)
  refine ⟨μ, hμ_0, hμ_supp, hμ_cont, hμ_ce,
    fun μ' h0' hsupp' hcont' hce' t ht k ↦
      coupled_profile_unique hp_top hlam_nonneg hlam_sum hK hκ hT.le L_x C_W hLip
        hsupp' hμ_supp hcont' hμ_cont (fun r ↦ (h0' r).trans (hμ_0 r).symm) hce' hμ_ce t ht k,
    ⟨Φ, hΦ_0, hΦ_cd, hΦ_deriv, hΦ_push, hΦ_inv⟩,
    fun x₀ hx₀ ↦ ⟨fun t k ↦ Φ k t (x₀ k), fun k ↦ hΦ_0 k (x₀ k), fun k ↦ hΦ_cd k (x₀ k),
      fun t ht k ↦ hΦ_deriv k t ht (x₀ k), fun t ht k ↦ hΦ_inv k (x₀ k) (hx₀ k) t ht,
      fun X' hX'0 hX'c hX'd t ht k ↦
        hΦ_uniq k (x₀ k) (fun s ↦ X' s k) (hX'0 k) (hX'c k) (fun u hu ↦ hX'd u hu k) t ht⟩⟩

/-- **Random-initial-state law propagation for the integrated multi-population mean-field model.**
For any measurable initial opinion vector `X₀ : Ω₀ → Fin P → ℝ` on a measure space `(Ω₀, P₀)`
whose marginal distributions satisfy `P₀.map (fun ω ↦ X₀ ω k) = (μ₀ k : Measure ℝ)`, evolving each
realization along the unique mean-field ODE system yields pathwise `C¹` trajectories whose marginal
law at every `t ∈ [0, T]` coincides with the coupled continuity-equation solution `μ t k`. -/
theorem multiMeanField_pushforward_and_random_law (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {P : ℕ} {T : ℝ} (hT : 0 < T) {α lam σ ε : Fin P → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d) {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)))
    (μ₀ : Fin P → ProbabilityMeasure ℝ)
    (hμ₀_supp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (X₀ : Ω₀ → Fin P → ℝ)
    (hX₀_meas : ∀ k, Measurable fun ω ↦ X₀ ω k)
    (hX₀_law : ∀ k, P₀.map (fun ω ↦ X₀ ω k) = (μ₀ k : Measure ℝ)) :
    ∃ (μ : ℝ → Fin P → ProbabilityMeasure ℝ) (X : Ω₀ → ℝ → Fin P → ℝ),
      (∀ k, μ 0 k = μ₀ k) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T)) ∧
      (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (fun t x ↦ multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k x) 0 T) ∧
      (∀ ω k, X ω 0 k = X₀ ω k) ∧ (∀ ω k, ContDiffOn ℝ 1 (fun t ↦ X ω t k) (Set.Icc 0 T)) ∧
      (∀ ω, ∀ t ∈ Set.Icc 0 T, ∀ k, HasDerivWithinAt (fun s ↦ X ω s k)
        (multiMeanFieldVelocity p α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k (X ω t k)) (Set.Icc 0 T) t) ∧
      (∀ ω k, X₀ ω k ∈ Set.Icc (-1 : ℝ) 1 → ∀ t ∈ Set.Icc 0 T, X ω t k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k, P₀.map (fun ω ↦ X ω t k) = (μ t k : Measure ℝ)) := by
  obtain ⟨μ, hμ0, hμ_supp, hμ_cont, hμ_ce, _, ⟨Φ, hΦ0, hΦ_cd, hΦ_d, hΦ_push, hΦ_inv⟩, _⟩ :=
    multiMeanField_wellPosed p hp_top hT hα hlam_nonneg hlam_sum hK hκ μ₀ hμ₀_supp
  refine ⟨μ, fun ω t k ↦ Φ k t (X₀ ω k), hμ0, hμ_supp, hμ_cont, hμ_ce,
    fun ω k ↦ hΦ0 k (X₀ ω k), fun ω k ↦ hΦ_cd k (X₀ ω k), fun ω t ht k ↦ hΦ_d k t ht (X₀ ω k),
    fun ω k hx₀ t ht ↦ hΦ_inv k (X₀ ω k) hx₀ t ht, fun t ht k ↦ ?_⟩
  rw [(hΦ_push k t ht).2, ← hX₀_law k, Measure.map_map (hΦ_push k t ht).1 (hX₀_meas k)]; rfl

/-- Concrete `p = 1` specialization of `multiMeanField_wellPosed` (using the `1`-Wasserstein
distance `W_1` between sub-population opinion distributions). -/
theorem multiMeanField_wellPosed_one {P : ℕ} {T : ℝ} (hT : 0 < T) {α lam σ ε : Fin P → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hlam_nonneg : ∀ r, 0 ≤ lam r) (hlam_sum : ∑ r, lam r = 1)
    {K_d : ℝ → ℝ → ℝ} (hK : IsIntegratedPopKernel K_d) {κ_d : Fin P → ℝ → ℝ → ℝ → ℝ}
    (hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)))
    (μ₀ : Fin P → ProbabilityMeasure ℝ)
    (hμ₀_supp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) :
    ∃ μ : ℝ → Fin P → ProbabilityMeasure ℝ,
      (∀ k, μ 0 k = μ₀ k) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc 0 T)) ∧
      (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (fun t x ↦ multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k x) 0 T) ∧
      (∀ μ' : ℝ → Fin P → ProbabilityMeasure ℝ, (∀ k, μ' 0 k = μ₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k, (μ' t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) →
        (∀ k, ContinuousOn (fun t ↦ μ' t k) (Set.Icc 0 T)) →
        (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ' t k : Measure ℝ))
          (fun t x ↦ multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
            (fun r ↦ (μ' t r : Measure ℝ)) k x) 0 T) →
        ∀ t ∈ Set.Icc 0 T, ∀ k, μ' t k = μ t k) ∧
      (∃ Φ : Fin P → ℝ → ℝ → ℝ, (∀ k x, Φ k 0 x = x) ∧
        (∀ k x, ContDiffOn ℝ 1 (fun t ↦ Φ k t x) (Set.Icc 0 T)) ∧
        (∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ Φ k s x)
          (multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
            (fun r ↦ (μ t r : Measure ℝ)) k (Φ k t x)) (Set.Icc 0 T) t) ∧
        (∀ k, ∀ t ∈ Set.Icc 0 T, Measurable (Φ k t) ∧
          (μ t k : Measure ℝ) = (μ₀ k : Measure ℝ).map (Φ k t)) ∧
        (∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, Φ k t x ∈ Set.Icc (-1 : ℝ) 1)) ∧
      (∀ x₀ : Fin P → ℝ, (∀ k, x₀ k ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ X : ℝ → Fin P → ℝ, (∀ k, X 0 k = x₀ k) ∧
          (∀ k, ContDiffOn ℝ 1 (fun t ↦ X t k) (Set.Icc 0 T)) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ k, HasDerivWithinAt (fun s ↦ X s k)
            (multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
              (fun r ↦ (μ t r : Measure ℝ)) k (X t k)) (Set.Icc 0 T) t) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ k, X t k ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ X' : ℝ → Fin P → ℝ, (∀ k, X' 0 k = x₀ k) →
            (∀ k, ContinuousOn (fun t ↦ X' t k) (Set.Icc 0 T)) →
            (∀ t ∈ Set.Icc 0 T, ∀ k, HasDerivWithinAt (fun s ↦ X' s k)
              (multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
                (fun r ↦ (μ t r : Measure ℝ)) k (X' t k)) (Set.Icc 0 T) t) →
            ∀ t ∈ Set.Icc 0 T, ∀ k, X' t k = X t k)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exact multiMeanField_wellPosed 1 ENNReal.one_ne_top hT hα hlam_nonneg hlam_sum hK hκ μ₀ hμ₀_supp

/-- **Well-posedness of the integrated single-population mean-field model and continuity
equation.** Let `T > 0`, stubbornness parameter `α ≥ 0`, local opinion kernel `κ_d (·, ·, ε)`
satisfying `IsIntegratedLocalKernel`, and initial probability distribution `μ₀` supported in
`[-1, 1]`. Then there exists a unique narrowly continuous family `μ : ℝ → ProbabilityMeasure ℝ` on
`[0, T]` supported in `[-1, 1]` with `μ 0 = μ₀` solving the single-population continuity equation
on `(0, T)`, pushed forward along a `C¹` characteristic flow `Φ` on `[0, T]` that defines the
unique `[-1, 1]`-valued `C¹` representative agent trajectory starting from any `x₀ ∈ [-1, 1]`. -/
theorem singleMeanField_wellPosed {T : ℝ} (hT : 0 < T) {α ε : ℝ} (hα : 0 ≤ α)
    {κ_d : ℝ → ℝ → ℝ → ℝ} (hκ : IsIntegratedLocalKernel (fun x y ↦ κ_d x y ε))
    (μ₀ : ProbabilityMeasure ℝ) (hμ₀_supp : (μ₀ : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      μ 0 = μ₀ ∧ (∀ t ∈ Set.Icc 0 T, (μ t : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn μ (Set.Icc 0 T) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure ℝ))
        (fun t x ↦ singleMeanFieldVelocity α ε κ_d (μ t : Measure ℝ) x) 0 T ∧
      (∀ μ' : ℝ → ProbabilityMeasure ℝ, μ' 0 = μ₀ →
        (∀ t ∈ Set.Icc 0 T, (μ' t : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) →
        ContinuousOn μ' (Set.Icc 0 T) →
        TauCeti.IsContinuityEquation (fun t ↦ (μ' t : Measure ℝ))
          (fun t x ↦ singleMeanFieldVelocity α ε κ_d (μ' t : Measure ℝ) x) 0 T →
        ∀ t ∈ Set.Icc 0 T, μ' t = μ t) ∧
      (∃ Φ : ℝ → ℝ → ℝ, (∀ x, Φ 0 x = x) ∧
        (∀ x, ContDiffOn ℝ 1 (fun t ↦ Φ t x) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ Φ s x)
          (singleMeanFieldVelocity α ε κ_d (μ t : Measure ℝ) (Φ t x)) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, Measurable (Φ t) ∧ (μ t : Measure ℝ) = (μ₀ : Measure ℝ).map (Φ t)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, Φ t x ∈ Set.Icc (-1 : ℝ) 1)) ∧
      (∀ x₀ ∈ Set.Icc (-1 : ℝ) 1, ∃ X : ℝ → ℝ, X 0 = x₀ ∧ ContDiffOn ℝ 1 X (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X
          (singleMeanFieldVelocity α ε κ_d (μ t : Measure ℝ) (X t)) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, X t ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ X' : ℝ → ℝ, X' 0 = x₀ → ContinuousOn X' (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X'
            (singleMeanFieldVelocity α ε κ_d (μ t : Measure ℝ) (X' t)) (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T, X' t = X t)) := by
  have hvel (ν : Fin 1 → Measure ℝ) (x : ℝ) :
      multiMeanFieldVelocity 1 (fun _ : Fin 1 ↦ α) (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 0)
        (fun _ ↦ κ_d) (fun _ ↦ ε) ν 0 x = singleMeanFieldVelocity α ε κ_d (ν 0) x := by
    have hν : ν = fun _ ↦ ν 0 := funext fun r ↦ congrArg ν (Subsingleton.elim r 0)
    rw [hν, multiMeanFieldVelocity_fin_one]
  obtain ⟨μ, hμ0, hμ_supp, hμ_cont, hμ_ce, hμ_uniq, ⟨Φ, hΦ0, hΦ_cd, hΦ_d, hΦ_push, hΦ_inv⟩,
      hX_all⟩ :=
    multiMeanField_wellPosed_one (P := 1) hT (α := fun _ ↦ α) (lam := fun _ ↦ 1) (σ := fun _ ↦ 0)
      (ε := fun _ ↦ ε) (fun _ ↦ hα) (fun _ ↦ zero_le_one) (by simp)
      isIntegratedPopKernel_const_one (fun _ ↦ hκ) (fun _ ↦ μ₀) (fun _ ↦ hμ₀_supp)
  have hce0 : TauCeti.IsContinuityEquation (fun t ↦ (μ t 0 : Measure ℝ))
      (fun t x ↦ singleMeanFieldVelocity α ε κ_d (μ t 0 : Measure ℝ) x) 0 T := by
    have h := hμ_ce 0; simpa only [hvel] using h
  refine ⟨fun t ↦ μ t 0, hμ0 0, fun t ht ↦ hμ_supp t ht 0, hμ_cont 0, hce0,
    fun μ' h0' hsupp' hcont' hce' t ht ↦
      hμ_uniq (fun s _ ↦ μ' s) (fun _ ↦ h0') (fun s hs _ ↦ hsupp' s hs) (fun _ ↦ hcont')
        (fun k ↦ by rw [Subsingleton.elim k 0]; simpa only [hvel] using hce') t ht 0,
    ⟨Φ 0, hΦ0 0, hΦ_cd 0, fun t ht x ↦ by simpa only [hvel] using hΦ_d 0 t ht x,
      hΦ_push 0, hΦ_inv 0⟩,
    fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨X, hX0, hX_cd, hX_d, hX_inv, hX_uniq⟩ := hX_all (fun _ ↦ x₀) (fun _ ↦ hx₀)
  exact ⟨fun t ↦ X t 0, hX0 0, hX_cd 0,
    fun t ht ↦ by simpa only [hvel] using hX_d t ht 0,
    fun t ht ↦ hX_inv t ht 0,
    fun X' hX'0 hX'c hX'd t ht ↦
      hX_uniq (fun s _ ↦ X' s) (fun _ ↦ hX'0) (fun _ ↦ hX'c)
        (fun u hu k ↦ by rw [Subsingleton.elim k 0]; simpa only [hvel] using hX'd u hu) t ht 0⟩

/-- **Non-degenerate two-population (`P = 2`) mean-field solution witness.** Instantiates
`multiMeanField_wellPosed_one` on `T = 1` with `α = ![1 / 2, 1 / 2]`, `lam = ![1 / 2, 1 / 2]`,
exponential population kernel `clampedExpPopKernel 1`, non-constant smooth Gaussian local kernel
`bumpGaussianKernel (1 / 4) (1 / 2)`, and distinct initial laws `diracProba (-1 / 2)` and
`diracProba (1 / 2)` at `1`-Wasserstein distance `1 > 0`. -/
theorem exists_nondegenerate_twoPop_meanField_solution :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σ : Fin 2 → ℝ := ![1, 1]
    let ε : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let K_d : ℝ → ℝ → ℝ := clampedExpPopKernel 1
    let κ_d : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ x y ε₀ ↦ bumpGaussianKernel (1 / 4) ε₀ x y
    let μ₀ : Fin 2 → ProbabilityMeasure ℝ := ![diracProba (-1 / 2), diracProba (1 / 2)]
    ∃ (hsupp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1)
      (μ : ℝ → Fin 2 → ProbabilityMeasure ℝ),
      bumpGaussianKernel (1 / 4) (1 / 2) 0 1 < bumpGaussianKernel (1 / 4) (1 / 2) 0 0 ∧
      dist (OmegaWasserstein.mk 1 (μ₀ 0) (hsupp 0))
        (OmegaWasserstein.mk 1 (μ₀ 1) (hsupp 1)) = 1 ∧
      (∀ k, μ 0 k = μ₀ k) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, (μ t k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, ContinuousOn (fun t ↦ μ t k) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ k, TauCeti.IsContinuityEquation (fun t ↦ (μ t k : Measure ℝ))
        (fun t x ↦ multiMeanFieldVelocity 1 α lam K_d σ κ_d ε
          (fun r ↦ (μ t r : Measure ℝ)) k x) 0 1) := by
  intro α lam σ ε K_d κ_d μ₀
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hsupp_pt {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
      (diracProba c : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (by
      change (Measure.dirac c) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' c isClosed_Icc.measurableSet.compl]; simp [hc])
  have hsupp : ∀ k, (μ₀ k : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> exact hsupp_pt ⟨by norm_num, by norm_num⟩
  have hα : ∀ k, 0 ≤ α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hlam_nn : ∀ r, 0 ≤ lam r := fun r ↦ by fin_cases r <;> norm_num [lam]
  have hlam_sum : ∑ r, lam r = 1 := by simp [lam, Fin.sum_univ_two]; norm_num
  have hK : IsIntegratedPopKernel K_d := isIntegratedPopKernel_clampedExpPopKernel zero_le_one
  have hκ : ∀ k, IsIntegratedLocalKernel (fun x y ↦ κ_d k x y (ε k)) := fun k ↦
    isIntegratedLocalKernel_bumpGaussianKernel (by norm_num) (by norm_num) (ε k)
  obtain ⟨μ, hμ0, hμ_supp, hμ_cont, hμ_ce, _, _, _⟩ :=
    multiMeanField_wellPosed_one (P := 2) zero_lt_one hα hlam_nn hlam_sum hK hκ μ₀ hsupp
  have hdist : dist (OmegaWasserstein.mk 1 (μ₀ 0) (hsupp 0))
      (OmegaWasserstein.mk 1 (μ₀ 1) (hsupp 1)) = 1 := by
    rw [OmegaWasserstein.dist_eq, OmegaWasserstein.coe_mk, OmegaWasserstein.coe_mk]
    change (TauCeti.wassersteinEDist 1 (Measure.dirac (-1 / 2 : ℝ))
      (Measure.dirac (1 / 2 : ℝ))).toReal = 1
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]; norm_num
  exact ⟨hsupp, μ, bumpGaussianKernel_lt_diag (by norm_num) (by norm_num), hdist,
    hμ0, hμ_supp, hμ_cont, hμ_ce⟩

/-- **Sharpness of `0 ≤ α` for `[-1, 1]` opinion invariance.** When `α = -1 < 0`, the unit
constant kernel `κ_d ≡ 1` satisfies `IsIntegratedLocalKernel` and the stationary law
`μ t = diracProba 0` supported in `[-1, 1]` solves the single-population continuity equation on
`(0, T)` for every `T > 0`, yet the unique `C¹` representative agent trajectory starting at
`x₀ = 1 ∈ [-1, 1]` is `X t = exp t`, which strictly escapes `[-1, 1]` on `[0, T]` (including at
`t = T`). -/
theorem exists_escape_omega_of_neg_stubbornness {T : ℝ} (hT : 0 < T) :
    let α : ℝ := -1
    let κ_d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let μ : ℝ → ProbabilityMeasure ℝ := fun _ ↦ diracProba 0
    α < 0 ∧ IsIntegratedLocalKernel (fun x y ↦ κ_d x y 1) ∧
    (∀ t, (μ t : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1) ∧
    TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure ℝ))
      (fun t x ↦ singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) x) 0 T ∧
    (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ ContDiffOn ℝ 1 Real.exp (Set.Icc 0 T) ∧ Real.exp 0 = 1 ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Real.exp
      (singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) (Real.exp t)) (Set.Icc 0 T) t) ∧
    (∀ X' : ℝ → ℝ, X' 0 = 1 → ContinuousOn X' (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X'
        (singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) (X' t)) (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Icc 0 T, X' t = Real.exp t) ∧
    T ∈ Set.Icc 0 T ∧ Real.exp T ∉ Set.Icc (-1 : ℝ) 1 ∧
    (∀ t ∈ Set.Ioc 0 T, Real.exp t ∉ Set.Icc (-1 : ℝ) 1) := by
  intro α κ_d μ
  have hsupp0 : (diracProba (0 : ℝ) : Measure ℝ).support ⊆ Set.Icc (-1 : ℝ) 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (by
      change (Measure.dirac (0 : ℝ)) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
      rw [Measure.dirac_apply' 0 isClosed_Icc.measurableSet.compl]; simp)
  have hvel (x : ℝ) : singleMeanFieldVelocity α 1 κ_d (diracProba (0 : ℝ) : Measure ℝ) x = x := by
    rw [singleMeanFieldVelocity_def, singleMeanFieldDenom_def,
      setIntegral_omega_eq_integral hsupp0, setIntegral_omega_eq_integral hsupp0]
    change -(-1 : ℝ) * x + (-1 / ∫ _, (1 : ℝ) ∂Measure.dirac (0 : ℝ)) *
      ∫ y, (1 : ℝ) * y ∂Measure.dirac (0 : ℝ) = x
    simp
  have hκ : IsIntegratedLocalKernel (fun x y ↦ κ_d x y 1) :=
    isIntegratedLocalKernel_of_c1_const_outside_box contDiff_const zero_lt_one
      (fun _ _ ↦ by simp [κ_d]) (fun _ _ _ ↦ rfl)
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure ℝ))
      (fun t x ↦ singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) x) 0 T := by
    have hm : Measurable (Function.uncurry fun t x ↦
        singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) x) := by
      have heq : (Function.uncurry fun t x ↦
          singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) x) = Prod.snd := by
        ext ⟨t, x⟩; exact hvel x
      rw [heq]; exact measurable_snd
    refine (TauCeti.isContinuityEquation_const (Measure.dirac (0 : ℝ)) 0 T).congr hm
      (ae_of_all _ fun _ _ ↦ ?_)
    change (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[Measure.dirac (0 : ℝ)]
      fun x ↦ singleMeanFieldVelocity α 1 κ_d (diracProba (0 : ℝ) : Measure ℝ) x
    simp_rw [hvel]; simp [Filter.EventuallyEq]
  have hexp_d (t : ℝ) (_ : t ∈ Set.Icc 0 T) : HasDerivWithinAt Real.exp
      (singleMeanFieldVelocity α 1 κ_d (μ t : Measure ℝ) (Real.exp t)) (Set.Icc 0 T) t := by
    simpa only [μ, hvel] using (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hesc {t : ℝ} (ht : 0 < t) : Real.exp t ∉ Set.Icc (-1 : ℝ) 1 := fun hmem ↦ by
    linarith [Real.one_lt_exp_iff.2 ht, hmem.2]
  refine ⟨by norm_num [α], hκ, fun _ ↦ hsupp0, hce, ⟨by norm_num, le_rfl⟩,
    Real.contDiff_exp.contDiffOn, Real.exp_zero, hexp_d, fun X' hX'0 hX'c hX'd t ht ↦ ?_,
    ⟨hT.le, le_rfl⟩, hesc hT, fun t ht ↦ hesc ht.1⟩
  have hlip : ∀ s : ℝ,
      LipschitzWith 1 (fun x ↦ singleMeanFieldVelocity α 1 κ_d (μ s : Measure ℝ) x) := fun s ↦ by
    have heq : (fun x ↦ singleMeanFieldVelocity α 1 κ_d (μ s : Measure ℝ) x) = id :=
      funext hvel
    rw [heq]; exact LipschitzWith.id
  exact ode_unique_on_Icc hlip (hX'0.trans Real.exp_zero.symm) hX'c
    Real.continuous_exp.continuousOn hX'd hexp_d t ht

end Papers.arxiv_2311_16986

end
