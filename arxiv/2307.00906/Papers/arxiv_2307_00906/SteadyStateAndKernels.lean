module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00906.ContactEquilibria
public import Papers.arxiv_2307_00906.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRight

/-!
# Separable Steady-State Opinion Distribution and Social-Contact Kernels

Separable Fokker–Planck steady-state analysis and social-network interaction kernels for Giacomo
Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics with
social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290), proved
under standard Lean axioms.

## Source correspondence

* Section 3.3: `\label{fpeq2}`, `\label{eq:perg}`, `\label{eq:perh}`, `\label{eq:ginf}`.
* Section 4: `\label{eq:kernel}`, `\label{eq:kernels}`, `\label{eq:hetconf}`, `\label{eq:subkern}`
  (`\label{eq:kernel_par}`, `\label{eq:H}`, `\label{eq:delta}`, `\label{eq:K}`).
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Separable Fokker–Planck factorization -/

private theorem integrable_fst_mul_of_integrable_stateMeasure {f : ℝ → ℝ → ℝ}
    (hf : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * f z.1 z.2) stateMeasure := by
  rw [stateMeasure_def] at hf ⊢
  have hqmp := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Icc (-1 : ℝ) 1)) (ν := volume.restrict (Ioi (0 : ℝ)))
  have hbound : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Icc (-1 : ℝ) 1)).prod
      (volume.restrict (Ioi (0 : ℝ))), ‖z.1‖ ≤ 1 := hqmp.ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (Real.norm_eq_abs x).trans_le (abs_le.mpr hx))
  exact hf.bdd_mul continuous_fst.aestronglyMeasurable hbound

/-- Under unit compromise propensity $P \equiv 1$ and unit-mass joint density $f$, the nonlocal
opinion alignment drift reduces to $\mathcal{E}[f](v, c) = \alpha (m_v - v)$. -/
theorem nonlocalOpinionDrift_const_one (α : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2) stateMeasure)
    (hf_mass : ∫ z, f z.1 z.2 ∂stateMeasure = 1) (v c : ℝ) :
    nonlocalOpinionDrift α (fun _ _ _ _ ↦ 1) f v c =
      α * ((∫ z, z.1 * f z.1 z.2 ∂stateMeasure) - v) := by
  rw [nonlocalOpinionDrift_def]
  have hcongr : (fun zStar : ℝ × ℝ ↦
      opinionDriftKernel (fun _ _ _ _ ↦ 1) v zStar.1 c zStar.2 * f zStar.1 zStar.2) =
      fun zStar ↦ zStar.1 * f zStar.1 zStar.2 - v * f zStar.1 zStar.2 := by
    ext zStar; rw [opinionDriftKernel_apply]; ring
  rw [hcongr, integral_sub (integrable_fst_mul_of_integrable_stateMeasure hf_int)
    (hf_int.const_mul v), integral_const_mul, hf_mass, mul_one]

private theorem integral_stateMeasure_mul (g h : ℝ → ℝ) :
    ∫ z, g z.1 * h z.2 ∂stateMeasure =
      (∫ v in Icc (-1 : ℝ) 1, g v) * ∫ c in Ioi (0 : ℝ), h c := by
  rw [stateMeasure_def]; exact integral_prod_mul g h

private theorem integral_fst_mul_stateMeasure_mul (g h : ℝ → ℝ) :
    ∫ z, z.1 * (g z.1 * h z.2) ∂stateMeasure =
      (∫ v in Icc (-1 : ℝ) 1, v * g v) * ∫ c in Ioi (0 : ℝ), h c := by
  have heq : (fun z : ℝ × ℝ ↦ z.1 * (g z.1 * h z.2)) = fun z ↦ (z.1 * g z.1) * h z.2 := by
    ext z; ring
  rw [heq, stateMeasure_def]; exact integral_prod_mul (fun v ↦ v * g v) h

/-- Separation of variables for the strong joint Fokker–Planck spatial operator at $\delta = 0$,
$P \equiv 1$, and $D(v, c) = 1 - v^2$ on a product density $f(v, c) = g(v) h(c)$ with unit marginal
masses. -/
theorem jointFokkerPlanckStrongRHS_mul (α μ cBar σ ν : ℝ) {g h : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) (hg_mass : ∫ v in Icc (-1 : ℝ) 1, g v = 1)
    (hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume) (hh_mass : ∫ c in Ioi (0 : ℝ), h c = 1)
    (v c : ℝ) :
    jointFokkerPlanckStrongRHS α μ 0 cBar σ ν (fun _ _ _ _ ↦ 1) (fun v _ ↦ 1 - v ^ 2)
        (fun v' c' ↦ g v' * h c') v c =
      opinionMarginalFPStrongRHS α σ (∫ vStar in Icc (-1 : ℝ) 1, vStar * g vStar) g v * h c +
        contactDegenerateStrongRHS μ (ν ^ 2) cBar h c * g v := by
  have hf_int : Integrable (fun z : ℝ × ℝ ↦ g z.1 * h z.2) stateMeasure := by
    rw [stateMeasure_def]; exact hg_int.mul_prod hh_int
  have hf_mass : ∫ z, g z.1 * h z.2 ∂stateMeasure = 1 := by
    rw [integral_stateMeasure_mul, hg_mass, hh_mass, mul_one]
  have hf_mom : ∫ z, z.1 * (g z.1 * h z.2) ∂stateMeasure =
      ∫ vStar in Icc (-1 : ℝ) 1, vStar * g vStar := by
    rw [integral_fst_mul_stateMeasure_mul, hh_mass, mul_one]
  rw [jointFokkerPlanckStrongRHS_def, opinionMarginalFPStrongRHS_def,
    contactDegenerateStrongRHS_def]
  have hdrift : (fun w ↦ nonlocalOpinionDrift α (fun _ _ _ _ ↦ 1)
        (fun v' c' ↦ g v' * h c') w c * (g w * h c)) =
      fun w ↦ (((∫ vStar in Icc (-1 : ℝ) 1, vStar * g vStar) - w) * g w) * (α * h c) := by
    ext w; rw [nonlocalOpinionDrift_const_one α hf_int hf_mass w c, hf_mom]; ring
  have hc_drift : (fun y ↦ asymptoticContactDrift μ 0 cBar y * (g v * h y)) =
      fun y ↦ (y * Real.log (y / cBar) * h y) * ((μ / 2) * g v) := by
    ext y; rw [asymptoticContactDrift_zero]; ring
  have hv_diff : (fun w ↦ (1 - w ^ 2) ^ 2 * (g w * h c)) =
      fun w ↦ ((1 - w ^ 2) ^ 2 * g w) * h c := by ext w; ring
  have hc_diff : (fun y ↦ y ^ 2 * (g v * h y)) = fun y ↦ (y ^ 2 * h y) * g v := by ext y; ring
  rw [hdrift, hc_drift, hv_diff, hc_diff, deriv_mul_const_field, deriv_mul_const_field,
    iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]; ring

/-- Time-dependent separation of variables for the Fokker–Planck PDE residual on a separable
ansatz $f(v, c, \tau) = g(v, \tau) h(c, \tau)$ at $\delta = 0$, $P \equiv 1$, and
$D(v, c) = 1 - v^2$. -/
theorem separable_fokkerPlanck_residual_eq (α μ cBar σ ν : ℝ) {g h : ℝ → ℝ → ℝ} {v c τ : ℝ}
    (hg_diff : DifferentiableAt ℝ (fun s ↦ g v s) τ)
    (hh_diff : DifferentiableAt ℝ (fun s ↦ h c s) τ)
    (hg_int : IntegrableOn (fun v' ↦ g v' τ) (Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v' in Icc (-1 : ℝ) 1, g v' τ = 1)
    (hh_int : IntegrableOn (fun c' ↦ h c' τ) (Ioi (0 : ℝ)) volume)
    (hh_mass : ∫ c' in Ioi (0 : ℝ), h c' τ = 1) :
    deriv (fun s ↦ g v s * h c s) τ -
        jointFokkerPlanckStrongRHS α μ 0 cBar σ ν (fun _ _ _ _ ↦ 1) (fun v' _ ↦ 1 - v' ^ 2)
          (fun v' c' ↦ g v' τ * h c' τ) v c =
      (deriv (fun s ↦ g v s) τ -
          opinionMarginalFPStrongRHS α σ (∫ vStar in Icc (-1 : ℝ) 1, vStar * g vStar τ)
            (fun v' ↦ g v' τ) v) * h c τ +
        (deriv (fun s ↦ h c s) τ -
          contactDegenerateStrongRHS μ (ν ^ 2) cBar (fun c' ↦ h c' τ) c) * g v τ := by
  have htime : deriv (fun s ↦ g v s * h c s) τ =
      deriv (fun s ↦ g v s) τ * h c τ + g v τ * deriv (fun s ↦ h c s) τ := by
    simpa only [Pi.mul_def] using deriv_mul hg_diff hh_diff
  rw [htime, jointFokkerPlanckStrongRHS_mul α μ cBar σ ν hg_int hg_mass hh_int hh_mass]; ring

/-- Stationary marginal profiles $(g_\infty, h_\infty)$ with unit mass yield a stationary product
solution $f_\infty(v, c) = g_\infty(v) h_\infty(c)$ of the coupled Fokker–Planck operator. -/
theorem jointFokkerPlanckStrongRHS_eq_zero_of_marginal_stationary (α μ cBar σ ν : ℝ)
    {g h : ℝ → ℝ} {v c : ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) (hg_mass : ∫ v' in Icc (-1 : ℝ) 1, g v' = 1)
    (hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume) (hh_mass : ∫ c' in Ioi (0 : ℝ), h c' = 1)
    (hg_stat : opinionMarginalFPStrongRHS α σ
      (∫ vStar in Icc (-1 : ℝ) 1, vStar * g vStar) g v = 0)
    (hh_stat : contactDegenerateStrongRHS μ (ν ^ 2) cBar h c = 0) :
    jointFokkerPlanckStrongRHS α μ 0 cBar σ ν (fun _ _ _ _ ↦ 1) (fun v' _ ↦ 1 - v' ^ 2)
      (fun v' c' ↦ g v' * h c') v c = 0 := by
  rw [jointFokkerPlanckStrongRHS_mul α μ cBar σ ν hg_int hg_mass hh_int hh_mass, hg_stat, hh_stat]
  ring

/-! ### Exact steady-state opinion distribution $g_\infty(v)$ -/

private theorem unnormalizedSteadyOpinion_neg (α σ mBar v : ℝ) :
    unnormalizedSteadyOpinion α σ (-mBar) (-v) = unnormalizedSteadyOpinion α σ mBar v := by
  by_cases hv : v ∈ Ioo (-1 : ℝ) 1
  · have hnv : -v ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [unnormalizedSteadyOpinion_of_mem hnv, unnormalizedSteadyOpinion_of_mem hv]
    have h1 : (1 + -v) ^ (-2 + α * -mBar / (2 * σ ^ 2)) =
        (1 - v) ^ (-2 - α * mBar / (2 * σ ^ 2)) := congr_arg₂ (· ^ ·) (by ring) (by ring)
    have h2 : (1 - -v) ^ (-2 - α * -mBar / (2 * σ ^ 2)) =
        (1 + v) ^ (-2 + α * mBar / (2 * σ ^ 2)) := congr_arg₂ (· ^ ·) (by ring) (by ring)
    have h3 : -(α * (1 - -mBar * -v)) / (σ ^ 2 * (1 - (-v) ^ 2)) =
        -(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2)) := by ring
    rw [h1, h2, h3]; ring
  · have hnv : -v ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hv ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [unnormalizedSteadyOpinion_of_notMem hnv, unnormalizedSteadyOpinion_of_notMem hv]

/-- Strict positivity of the unnormalized steady-state opinion profile on $(-1, 1)$. -/
theorem unnormalizedSteadyOpinion_pos (α σ mBar : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    0 < unnormalizedSteadyOpinion α σ mBar v := by
  rw [unnormalizedSteadyOpinion_of_mem hv]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith [hv.1]) _)
    (Real.rpow_pos_of_pos (by linarith [hv.2]) _)) (Real.exp_pos _)

/-- Nonnegativity of the unnormalized steady-state opinion profile on all of $\mathbb{R}$. -/
theorem unnormalizedSteadyOpinion_nonneg (α σ mBar v : ℝ) :
    0 ≤ unnormalizedSteadyOpinion α σ mBar v := by
  by_cases hv : v ∈ Ioo (-1 : ℝ) 1
  · exact (unnormalizedSteadyOpinion_pos α σ mBar hv).le
  · rw [unnormalizedSteadyOpinion_of_notMem hv]

/-- Exponential boundary decay $\tilde g_\infty(v) \to 0$ as $v \to 1^-$ when $\alpha > 0$,
$\sigma \neq 0$, and $\bar m_v \in (-1, 1)$. -/
theorem tendsto_unnormalizedSteadyOpinion_nhdsLT_one {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (unnormalizedSteadyOpinion α σ mBar) (𝓝[<] 1) (𝓝 0) := by
  set p1 : ℝ := -2 + α * mBar / (2 * σ ^ 2)
  set p2 : ℝ := -2 - α * mBar / (2 * σ ^ 2)
  set c0 : ℝ := α * (1 - mBar ^ 2) / (4 * σ ^ 2)
  have hc0_pos : 0 < c0 := div_pos (mul_pos hα (by nlinarith [hm.1, hm.2])) (by positivity)
  have h_inv : Tendsto (fun v : ℝ ↦ (1 - v)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous (fun v : ℝ ↦ 1 - v) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv; exact sub_pos.mpr hv
  have h_dom : Tendsto (fun v : ℝ ↦ (1 + v) ^ p1 *
      (((1 - v)⁻¹) ^ (-p2) * Real.exp (-c0 * (1 - v)⁻¹))) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun v : ℝ ↦ (1 + v) ^ p1) 1 :=
      ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
    simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p2) c0 hc0_pos).comp h_inv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dom
    (Filter.Eventually.of_forall (unnormalizedSteadyOpinion_nonneg α σ mBar)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  rw [unnormalizedSteadyOpinion_of_mem ⟨by linarith [hv.1], hv.2⟩]
  have h1sub : 0 < 1 - v := by linarith [hv.2]
  have hrpow : (1 - v) ^ p2 = ((1 - v)⁻¹) ^ (-p2) := by
    rw [Real.inv_rpow h1sub.le, ← Real.rpow_neg h1sub.le, neg_neg]
  have hexp : Real.exp (-(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2))) ≤
      Real.exp (-c0 * (1 - v)⁻¹) := by
    apply Real.exp_le_exp.mpr
    have hnum : α * ((1 - mBar ^ 2) / 2) ≤ α * (1 - mBar * v) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hm.1, hm.2, hv.1, hv.2, sq_nonneg (v - mBar)]) hα.le
    have hden_pos : 0 < σ ^ 2 * (1 - v ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hσ) (by nlinarith [hv.1, hv.2])
    have hden_le : σ ^ 2 * (1 - v ^ 2) ≤ 2 * σ ^ 2 * (1 - v) := by
      nlinarith [sq_nonneg (σ * (1 - v))]
    have hc0_eq : c0 * (1 - v)⁻¹ = (α * ((1 - mBar ^ 2) / 2)) / (2 * σ ^ 2 * (1 - v)) := by
      dsimp [c0]; field_simp [hσ, h1sub.ne']; ring
    have hdiv : c0 * (1 - v)⁻¹ ≤ (α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2)) := by
      rw [hc0_eq]
      exact div_le_div₀ (mul_nonneg hα.le (by nlinarith [hm.1, hm.2, hv.1, hv.2]))
        hnum hden_pos hden_le
    linarith [neg_div (σ ^ 2 * (1 - v ^ 2)) (α * (1 - mBar * v))]
  rw [hrpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
    (Real.rpow_nonneg (by linarith [hv.1]) _)

/-- Exponential boundary decay $\tilde g_\infty(v) \to 0$ as $v \to (-1)^+$ when $\alpha > 0$,
$\sigma \neq 0$, and $\bar m_v \in (-1, 1)$. -/
theorem tendsto_unnormalizedSteadyOpinion_nhdsGT_neg_one {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (unnormalizedSteadyOpinion α σ mBar) (𝓝[>] (-1)) (𝓝 0) := by
  have hm_neg : -mBar ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hneg : Tendsto (fun v : ℝ ↦ -v) (𝓝[>] (-1)) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using continuous_neg.tendsto (-1 : ℝ) |>.mono_left nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin] with v hv
        exact mem_Iio.mpr (by linarith [mem_Ioi.mp hv])⟩
  exact ((tendsto_unnormalizedSteadyOpinion_nhdsLT_one hα hσ hm_neg).comp hneg).congr
    (unnormalizedSteadyOpinion_neg α σ mBar)

private theorem continuousAt_unnormalizedSteadyOpinion_of_gt {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) {x : ℝ} (hx0 : -1 < x) :
    ContinuousAt (unnormalizedSteadyOpinion α σ mBar) x := by
  rcases lt_trichotomy x 1 with hx_in | rfl | hx_gt1
  · have heq : unnormalizedSteadyOpinion α σ mBar =ᶠ[𝓝 x] fun v ↦
        (1 + v) ^ (-2 + α * mBar / (2 * σ ^ 2)) * (1 - v) ^ (-2 - α * mBar / (2 * σ ^ 2)) *
          Real.exp (-(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2))) := by
      filter_upwards [Ioo_mem_nhds hx0 hx_in] with v hv
      exact unnormalizedSteadyOpinion_of_mem hv α σ mBar
    refine ContinuousAt.congr ?_ heq.symm
    have hden : σ ^ 2 * (1 - x ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hσ) (by nlinarith : 0 < 1 - x ^ 2).ne'
    have hc1 : ContinuousAt (fun v : ℝ ↦ 1 + v) x := by fun_prop
    have hc2 : ContinuousAt (fun v : ℝ ↦ 1 - v) x := by fun_prop
    refine ((ContinuousAt.rpow hc1 continuousAt_const (Or.inl (by linarith))).mul
      (ContinuousAt.rpow hc2 continuousAt_const (Or.inl (by linarith)))).mul
      (Real.continuous_exp.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) hden))
  · rw [ContinuousAt, unnormalizedSteadyOpinion_of_notMem (by simp) α σ mBar,
      ← nhdsLT_sup_nhdsGE (1 : ℝ), tendsto_sup]
    refine ⟨tendsto_unnormalizedSteadyOpinion_nhdsLT_one hα hσ hm, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (unnormalizedSteadyOpinion_of_notMem
      (fun h ↦ by linarith [h.2, mem_Ici.mp hv]) _ _ _).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hx_gt1] with v hv
    exact (unnormalizedSteadyOpinion_of_notMem
      (fun h ↦ by linarith [h.2, mem_Ioi.mp hv]) _ _ _).symm

private theorem continuous_unnormalizedSteadyOpinion {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    Continuous (unnormalizedSteadyOpinion α σ mBar) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : -1 < x
  · exact continuousAt_unnormalizedSteadyOpinion_of_gt hα hσ hm hx
  · have hm_neg : -mBar ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact ((continuousAt_unnormalizedSteadyOpinion_of_gt hα hσ hm_neg (by linarith)).comp
      continuous_neg.continuousAt).congr
      (Filter.Eventually.of_forall (unnormalizedSteadyOpinion_neg α σ mBar))

/-- Integrability of the unnormalized steady-state opinion profile on $(-1, 1)$. -/
theorem integrableOn_unnormalizedSteadyOpinion {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (unnormalizedSteadyOpinion α σ mBar) (Ioo (-1 : ℝ) 1) volume := by
  exact (continuous_unnormalizedSteadyOpinion hα hσ hm).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- Strict positivity of the normalization constant $K_\infty$ when $\alpha > 0$, $\sigma \neq 0$,
and $\bar m_v \in (-1, 1)$. -/
theorem steadyOpinionNormConst_pos {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    0 < steadyOpinionNormConst α σ mBar := by
  rw [steadyOpinionNormConst_def, inv_pos, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (unnormalizedSteadyOpinion_nonneg α σ mBar))
    (integrableOn_unnormalizedSteadyOpinion hα hσ hm)]
  have hsupp : Function.support (unnormalizedSteadyOpinion α σ mBar) ∩ Ioo (-1 : ℝ) 1 =
      Ioo (-1 : ℝ) 1 := by
    ext v; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    exact fun hv ↦ (unnormalizedSteadyOpinion_pos α σ mBar hv).ne'
  rw [hsupp, Real.volume_Ioo]; norm_num

/-- Strict positivity of the normalized steady-state opinion density $g_\infty(v)$ on $(-1, 1)$. -/
theorem steadyOpinionDensity_pos {α σ mBar v : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    0 < steadyOpinionDensity α σ mBar v := by
  rw [steadyOpinionDensity_def]
  exact mul_pos (steadyOpinionNormConst_pos hα hσ hm) (unnormalizedSteadyOpinion_pos α σ mBar hv)

/-- Nonnegativity of the normalized steady-state opinion density $g_\infty(v)$ on $\mathbb{R}$. -/
theorem steadyOpinionDensity_nonneg {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) (v : ℝ) :
    0 ≤ steadyOpinionDensity α σ mBar v := by
  rw [steadyOpinionDensity_def]
  exact mul_nonneg (steadyOpinionNormConst_pos hα hσ hm).le
    (unnormalizedSteadyOpinion_nonneg α σ mBar v)

private theorem continuous_steadyOpinionDensity {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    Continuous (steadyOpinionDensity α σ mBar) := by
  have heq : steadyOpinionDensity α σ mBar =
      fun v ↦ steadyOpinionNormConst α σ mBar * unnormalizedSteadyOpinion α σ mBar v := by
    ext v; exact steadyOpinionDensity_def α σ mBar v
  rw [heq]; exact continuous_const.mul (continuous_unnormalizedSteadyOpinion hα hσ hm)

/-- Boundary vanishing $(1 - v^2)^2 g_\infty(v) \to 0$ at both endpoints $v \to 1^-$ and
$v \to (-1)^+$. -/
theorem tendsto_one_sub_sq_sq_mul_steadyOpinionDensity_endpoints {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun v ↦ (1 - v ^ 2) ^ 2 * steadyOpinionDensity α σ mBar v) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun v ↦ (1 - v ^ 2) ^ 2 * steadyOpinionDensity α σ mBar v) (𝓝[>] (-1)) (𝓝 0) := by
  have hc := continuous_steadyOpinionDensity hα hσ hm
  have hcont : Continuous (fun v ↦ (1 - v ^ 2) ^ 2 * steadyOpinionDensity α σ mBar v) := by fun_prop
  have h1 : (1 - (1 : ℝ) ^ 2) ^ 2 * steadyOpinionDensity α σ mBar 1 = 0 := by norm_num
  have hneg1 : (1 - (-1 : ℝ) ^ 2) ^ 2 * steadyOpinionDensity α σ mBar (-1) = 0 := by norm_num
  exact ⟨h1 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hneg1 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

private theorem indicator_Icc_steadyOpinionDensity (α σ mBar : ℝ) :
    (Icc (-1 : ℝ) 1).indicator (steadyOpinionDensity α σ mBar) = steadyOpinionDensity α σ mBar := by
  ext v; by_cases hv : v ∈ Icc (-1 : ℝ) 1
  · exact indicator_of_mem hv _
  · rw [indicator_of_notMem hv, steadyOpinionDensity_def,
      unnormalizedSteadyOpinion_of_notMem (fun h ↦ hv (Ioo_subset_Icc_self h)), mul_zero]

/-- Unit total mass $\int_{[-1, 1]} g_\infty(v)\,\mathrm{d}v = 1$ of the normalized steady-state
opinion density. -/
theorem integral_steadyOpinionDensity_Icc {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    ∫ v in Icc (-1 : ℝ) 1, steadyOpinionDensity α σ mBar v = 1 := by
  have heq : steadyOpinionDensity α σ mBar =
      fun v ↦ steadyOpinionNormConst α σ mBar * unnormalizedSteadyOpinion α σ mBar v := by
    ext v; exact steadyOpinionDensity_def α σ mBar v
  rw [heq, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo, integral_const_mul,
    steadyOpinionNormConst_def]
  have hpos := steadyOpinionNormConst_pos hα hσ hm
  rw [steadyOpinionNormConst_def, inv_pos] at hpos; exact inv_mul_cancel₀ hpos.ne'

/-- The measure on $\mathbb{R}$ with density $g_\infty(v)$ is a probability measure. -/
theorem isProbabilityMeasure_withDensity_steadyOpinionDensity {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure
      (volume.withDensity (fun v ↦ ENNReal.ofReal (steadyOpinionDensity α σ mBar v))) := by
  constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (steadyOpinionDensity α σ mBar) volume := by
    rw [← indicator_Icc_steadyOpinionDensity α σ mBar, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_steadyOpinionDensity hα hσ hm).integrableOn_Icc
  have hint_eq : ∫ v, steadyOpinionDensity α σ mBar v = 1 := by
    rw [← indicator_Icc_steadyOpinionDensity α σ mBar, integral_indicator measurableSet_Icc]
    exact integral_steadyOpinionDensity_Icc hα hσ hm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (steadyOpinionDensity_nonneg hα hσ hm)),
    hint_eq, ENNReal.ofReal_one]

private theorem hasDerivAt_one_sub_sq_sq_mul_steadyOpinionDensity {α σ mBar v : ℝ}
    (hσ : σ ≠ 0) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w ↦ (1 - w ^ 2) ^ 2 * steadyOpinionDensity α σ mBar w)
      ((2 * α / σ ^ 2) * ((mBar - v) * steadyOpinionDensity α σ mBar v)) v := by
  set β : ℝ := α * mBar / (2 * σ ^ 2)
  set L : ℝ → ℝ := fun w ↦
    β * Real.log (1 + w) - β * Real.log (1 - w) - (α * (1 - mBar * w)) / (σ ^ 2 * (1 - w ^ 2))
  have h1v : 0 < 1 + v := by linarith [hv.1]
  have h1sub : 0 < 1 - v := by linarith [hv.2]
  have hsq : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have heq_on : ∀ w ∈ Ioo (-1 : ℝ) 1,
      (1 - w ^ 2) ^ 2 * steadyOpinionDensity α σ mBar w =
        steadyOpinionNormConst α σ mBar * Real.exp (L w) := by
    intro w hw
    have hw1 : 0 < 1 + w := by linarith [hw.1]
    have hw2 : 0 < 1 - w := by linarith [hw.2]
    rw [steadyOpinionDensity_def, unnormalizedSteadyOpinion_of_mem hw]
    have hfac : (1 - w ^ 2) ^ 2 = (1 + w) ^ (2 : ℝ) * (1 - w) ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two]; ring
    have hr1 : (1 + w) ^ (2 : ℝ) * (1 + w) ^ (-2 + β) = Real.exp (β * Real.log (1 + w)) := by
      rw [← Real.rpow_add hw1, Real.rpow_def_of_pos hw1]; ring_nf
    have hr2 : (1 - w) ^ (2 : ℝ) * (1 - w) ^ (-2 - β) = Real.exp (-(β * Real.log (1 - w))) := by
      rw [← Real.rpow_add hw2, Real.rpow_def_of_pos hw2]; ring_nf
    calc (1 - w ^ 2) ^ 2 * (steadyOpinionNormConst α σ mBar * ((1 + w) ^ (-2 + β) *
          (1 - w) ^ (-2 - β) * Real.exp (-(α * (1 - mBar * w)) / (σ ^ 2 * (1 - w ^ 2)))))
      _ = steadyOpinionNormConst α σ mBar * (((1 + w) ^ (2 : ℝ) * (1 + w) ^ (-2 + β)) *
            ((1 - w) ^ (2 : ℝ) * (1 - w) ^ (-2 - β)) *
            Real.exp (-(α * (1 - mBar * w)) / (σ ^ 2 * (1 - w ^ 2)))) := by rw [hfac]; ring
      _ = steadyOpinionNormConst α σ mBar * Real.exp (L w) := by
          rw [hr1, hr2, ← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [L]; ring
  have hd_log1 := ((Real.hasDerivAt_log h1v.ne').comp v
    ((hasDerivAt_const v 1).add (hasDerivAt_id v))).const_mul β
  have hd_log2 := ((Real.hasDerivAt_log h1sub.ne').comp v
    ((hasDerivAt_const v 1).sub (hasDerivAt_id v))).const_mul β
  have hd_num := ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).const_mul mBar)).const_mul α
  have hd_den := ((hasDerivAt_const v 1).sub (hasDerivAt_pow 2 v)).const_mul (σ ^ 2)
  have hd_L : HasDerivAt L ((2 * α * (mBar - v)) / (σ ^ 2 * (1 - v ^ 2) ^ 2)) v := by
    refine ((hd_log1.sub hd_log2).sub (hd_num.div hd_den (mul_ne_zero hσ2 hsq.ne'))).congr_deriv ?_
    dsimp [β]; field_simp [hσ2, h1v.ne', h1sub.ne', hsq.ne']; ring
  have hev : (fun w ↦ steadyOpinionNormConst α σ mBar * Real.exp (L w)) =ᶠ[𝓝 v]
      fun w ↦ (1 - w ^ 2) ^ 2 * steadyOpinionDensity α σ mBar w := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw; exact (heq_on w hw).symm
  refine ((hd_L.exp.const_mul (steadyOpinionNormConst α σ mBar)).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  calc steadyOpinionNormConst α σ mBar *
        (Real.exp (L v) * (2 * α * (mBar - v) / (σ ^ 2 * (1 - v ^ 2) ^ 2)))
    _ = ((1 - v ^ 2) ^ 2 * steadyOpinionDensity α σ mBar v) *
        (2 * α * (mBar - v) / (σ ^ 2 * (1 - v ^ 2) ^ 2)) := by rw [← mul_assoc, ← heq_on v hv]
    _ = (2 * α / σ ^ 2) * ((mBar - v) * steadyOpinionDensity α σ mBar v) := by
        field_simp [hσ2, hsq.ne']

/-- First-order stationary Fokker–Planck ODE
$\frac{\mathrm{d}}{\mathrm{d}v}((1 - v^2)^2 g_\infty(v)) =
\frac{2\alpha}{\sigma^2}(\bar m_v - v) g_\infty(v)$ on $(-1, 1)$. -/
theorem deriv_one_sub_sq_sq_mul_steadyOpinionDensity {α σ mBar v : ℝ}
    (hσ : σ ≠ 0) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    deriv (fun w ↦ (1 - w ^ 2) ^ 2 * steadyOpinionDensity α σ mBar w) v =
      (2 * α / σ ^ 2) * ((mBar - v) * steadyOpinionDensity α σ mBar v) := by
  exact (hasDerivAt_one_sub_sq_sq_mul_steadyOpinionDensity hσ hv).deriv

/-- The steady-state opinion density $g_\infty(v)$ is a classical stationary solution of the
marginal opinion Fokker–Planck operator on $(-1, 1)$. -/
theorem opinionMarginalFPStrongRHS_steadyOpinionDensity {α σ mBar v : ℝ}
    (hσ : σ ≠ 0) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    opinionMarginalFPStrongRHS α σ mBar (steadyOpinionDensity α σ mBar) v = 0 := by
  rw [opinionMarginalFPStrongRHS_def]
  have hev : deriv (fun w ↦ (1 - w ^ 2) ^ 2 * steadyOpinionDensity α σ mBar w) =ᶠ[𝓝 v]
      fun w ↦ (2 * α / σ ^ 2) * ((mBar - w) * steadyOpinionDensity α σ mBar w) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
    exact deriv_one_sub_sq_sq_mul_steadyOpinionDensity hσ hw
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev.deriv_eq,
    deriv_const_mul_field]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]; ring

/-- Mean-opinion self-consistency $\int_{[-1, 1]} v g_\infty(v)\,\mathrm{d}v = \bar m_v$ proved via
the Fundamental Theorem of Calculus on $[-1, 1]$. -/
theorem integral_mul_steadyOpinionDensity_Icc {α σ mBar : ℝ}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) :
    ∫ v in Icc (-1 : ℝ) 1, v * steadyOpinionDensity α σ mBar v = mBar := by
  set F : ℝ → ℝ := fun v ↦ (1 - v ^ 2) ^ 2 * steadyOpinionDensity α σ mBar v
  set f' : ℝ → ℝ := fun v ↦ (2 * α / σ ^ 2) * ((mBar - v) * steadyOpinionDensity α σ mBar v)
  have hcg := continuous_steadyOpinionDensity hα hσ hm
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hcf' : Continuous f' := by dsimp [f']; fun_prop
  have hftc : ∫ v in (-1 : ℝ)..1, f' v = F 1 - F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcF.continuousOn
      (fun _ hv ↦ hasDerivAt_one_sub_sq_sq_mul_steadyOpinionDensity hσ hv)
      (hcf'.intervalIntegrable _ _)
  have hF_ends : F 1 - F (-1) = 0 := by dsimp [F]; norm_num
  rw [hF_ends, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at hftc
  have hint_zero : ∫ v in Icc (-1 : ℝ) 1, (mBar - v) * steadyOpinionDensity α σ mBar v = 0 :=
    (mul_eq_zero.mp hftc).resolve_left (div_ne_zero (by linarith) (pow_ne_zero 2 hσ))
  have hsub_eq : (fun v ↦ (mBar - v) * steadyOpinionDensity α σ mBar v) =
      fun v ↦ mBar * steadyOpinionDensity α σ mBar v - v * steadyOpinionDensity α σ mBar v := by
    ext v; ring
  have hvg_int : IntegrableOn (fun v ↦ v * steadyOpinionDensity α σ mBar v) (Icc (-1) 1) volume :=
    (by fun_prop : Continuous (fun v ↦ v * steadyOpinionDensity α σ mBar v)).integrableOn_Icc
  rw [hsub_eq, integral_sub (hcg.integrableOn_Icc.const_mul mBar) hvg_int, integral_const_mul,
    integral_steadyOpinionDensity_Icc hα hσ hm, mul_one] at hint_zero; linarith

/-- Unit total mass of $f_\infty(v, c) = g_\infty(v) h_\infty(c)$ on
$[-1, 1] \times (0, \infty)$. -/
theorem integral_steadyProduct_stateMeasure {α σ mBar cBar : ℝ} {σc : ℝ≥0}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) (hσc : σc ≠ 0) :
    ∫ z, steadyOpinionDensity α σ mBar z.1 * logNormalContactDensity cBar σc z.2
      ∂stateMeasure = 1 := by
  rw [integral_stateMeasure_mul, integral_steadyOpinionDensity_Icc hα hσ hm,
    integral_logNormalContactDensity_Ioi_eq_one cBar hσc, mul_one]

/-- Mean-opinion self-consistency $\int v f_\infty(v, c)\,\mathrm{d}v\,\mathrm{d}c = \bar m_v$
of $f_\infty(v, c) = g_\infty(v) h_\infty(c)$. -/
theorem integral_fst_mul_steadyProduct_stateMeasure {α σ mBar cBar : ℝ} {σc : ℝ≥0}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) (hσc : σc ≠ 0) :
    ∫ z, z.1 * (steadyOpinionDensity α σ mBar z.1 * logNormalContactDensity cBar σc z.2)
      ∂stateMeasure = mBar := by
  rw [integral_fst_mul_stateMeasure_mul, integral_mul_steadyOpinionDensity_Icc hα hσ hm,
    integral_logNormalContactDensity_Ioi_eq_one cBar hσc, mul_one]

/-- Stationarity of $f_\infty(v, c) = g_\infty(v) h_\infty(c)$ for the coupled Fokker–Planck
operator at $\delta = 0$, $P \equiv 1$, and $D(v, c) = 1 - v^2$ under $\mu \sigma_c = \nu^2$. -/
theorem jointFokkerPlanckStrongRHS_steadyProduct_eq_zero {α μ cBar σ ν mBar v c : ℝ} {σc : ℝ≥0}
    (hα : 0 < α) (hσ : σ ≠ 0) (hm : mBar ∈ Ioo (-1 : ℝ) 1) (hcBar : 0 < cBar) (hσc : σc ≠ 0)
    (hbal : μ * (σc : ℝ) = ν ^ 2) (hv : v ∈ Ioo (-1 : ℝ) 1) (hc : 0 < c) :
    jointFokkerPlanckStrongRHS α μ 0 cBar σ ν (fun _ _ _ _ ↦ 1) (fun v' _ ↦ 1 - v' ^ 2)
      (fun v' c' ↦ steadyOpinionDensity α σ mBar v' * logNormalContactDensity cBar σc c')
      v c = 0 := by
  refine jointFokkerPlanckStrongRHS_eq_zero_of_marginal_stationary α μ cBar σ ν
    (continuous_steadyOpinionDensity hα hσ hm).integrableOn_Icc
    (integral_steadyOpinionDensity_Icc hα hσ hm)
    (integrableOn_logNormalContactDensity cBar hσc)
    (integral_logNormalContactDensity_Ioi_eq_one cBar hσc) ?_
    (contactDegenerateStrongRHS_logNormalContactDensity hcBar hσc hbal hc)
  rw [integral_mul_steadyOpinionDensity_Icc hα hσ hm]
  exact opinionMarginalFPStrongRHS_steadyOpinionDensity hσ hv

/-! ### Social-contact interaction kernels -/

/-- The bounded-confidence opinion indicator lies in $[0, 1]$. -/
theorem boundedConfidenceIndicator_mem_Icc (Δ v vStar : ℝ) :
    0 ≤ boundedConfidenceIndicator Δ v vStar ∧ boundedConfidenceIndicator Δ v vStar ≤ 1 := by
  rw [boundedConfidenceIndicator_def]; split_ifs <;> constructor <;> norm_num

/-- The quadratic contact weight lies in $[0, 1]$ for all $c, c_* \in \mathbb{R}$. -/
theorem quadraticContactWeight_mem_Icc (c cStar : ℝ) :
    0 ≤ quadraticContactWeight c cStar ∧ quadraticContactWeight c cStar ≤ 1 := by
  rw [quadraticContactWeight_apply]; refine ⟨by positivity, ?_⟩
  by_cases hden : c ^ 2 + cStar ^ 2 = 0
  · rw [hden, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hden))]; linarith [sq_nonneg c]

/-- The bounded-confidence compromise propensity with quadratic contact weight lies in $[0, 1]$. -/
theorem factoredPropensity_boundedConfidence_quadratic_mem_Icc (Δ v vStar c cStar : ℝ) :
    0 ≤ factoredPropensity (fun w wStar _ _ ↦ boundedConfidenceIndicator Δ w wStar)
        quadraticContactWeight v vStar c cStar ∧
      factoredPropensity (fun w wStar _ _ ↦ boundedConfidenceIndicator Δ w wStar)
        quadraticContactWeight v vStar c cStar ≤ 1 := by
  rw [factoredPropensity_apply]
  obtain ⟨hH0, hH1⟩ := boundedConfidenceIndicator_mem_Icc Δ v vStar
  obtain ⟨hK0, hK1⟩ := quadraticContactWeight_mem_Icc c cStar
  exact ⟨mul_nonneg hH0 hK0, by nlinarith⟩

/-- Pairwise partition of unity $K(c, c_*) + K(c_*, c) = 1$ for the quadratic contact weight away
from $(0, 0)$. -/
theorem quadraticContactWeight_add_symm {c cStar : ℝ} (h : (c, cStar) ≠ (0, 0)) :
    quadraticContactWeight c cStar + quadraticContactWeight cStar c = 1 := by
  rw [quadraticContactWeight_apply, quadraticContactWeight_apply, add_comm (cStar ^ 2) (c ^ 2),
    ← add_div, add_comm (cStar ^ 2) (c ^ 2)]
  exact div_self fun h0 ↦ h (Prod.ext (by nlinarith [sq_nonneg c, sq_nonneg cStar])
    (by nlinarith [sq_nonneg c, sq_nonneg cStar]))

/-- Influencer dominance $K(c, c_*) > 1/2 \iff c < c_*$ for the quadratic contact weight. -/
theorem half_lt_quadraticContactWeight_iff {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    (1 / 2 : ℝ) < quadraticContactWeight c cStar ↔ c < cStar := by
  rw [quadraticContactWeight_apply, div_lt_div_iff₀ (by norm_num) (by positivity)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Sub-threshold characterization $K(c, c_*) < 1/2 \iff c_* < c$ for the quadratic weight. -/
theorem quadraticContactWeight_lt_half_iff {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    quadraticContactWeight c cStar < 1 / 2 ↔ cStar < c := by
  rw [quadraticContactWeight_apply, div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Equal-contact symmetry $K(c, c) = 1/2$ for the quadratic contact weight when $c \neq 0$. -/
theorem quadraticContactWeight_self {c : ℝ} (hc : c ≠ 0) : quadraticContactWeight c c = 1 / 2 := by
  rw [quadraticContactWeight_apply]; field_simp [pow_ne_zero 2 hc]; ring

/-- Strict interior range $0 < \Delta(c, c_*) < 1$ of the heterogeneous confidence bound. -/
theorem heterogeneousConfidenceBound_mem_Ioo {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    0 < heterogeneousConfidenceBound c cStar ∧ heterogeneousConfidenceBound c cStar < 1 := by
  rw [heterogeneousConfidenceBound_apply]
  exact ⟨div_pos hcStar (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Threshold characterization $\Delta(c, c_*) > 1/2 \iff c < c_*$ for the heterogeneous bound. -/
theorem half_lt_heterogeneousConfidenceBound_iff {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    (1 / 2 : ℝ) < heterogeneousConfidenceBound c cStar ↔ c < cStar := by
  rw [heterogeneousConfidenceBound_apply, div_lt_div_iff₀ (by norm_num) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sub-threshold $\Delta(c, c_*) < 1/2 \iff c_* < c$ for the heterogeneous confidence bound. -/
theorem heterogeneousConfidenceBound_lt_half_iff {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    heterogeneousConfidenceBound c cStar < 1 / 2 ↔ cStar < c := by
  rw [heterogeneousConfidenceBound_apply, div_lt_div_iff₀ (by linarith) (by norm_num)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equal-contact value $\Delta(c, c) = 1/2$ for the heterogeneous confidence bound ($c \neq 0$). -/
theorem heterogeneousConfidenceBound_self {c : ℝ} (hc : c ≠ 0) :
    heterogeneousConfidenceBound c c = 1 / 2 := by
  rw [heterogeneousConfidenceBound_apply]; field_simp [hc]; ring

/-- Vanishing at $v = \pm 1$ and maximization at $v = 0$ of the Sznajd opinion factor $1 - v^2$. -/
theorem sznajdOpinionFactor_extremes_and_max (v : ℝ) :
    sznajdOpinionFactor 1 = 0 ∧ sznajdOpinionFactor (-1) = 0 ∧
      sznajdOpinionFactor 0 = 1 ∧ sznajdOpinionFactor v ≤ sznajdOpinionFactor 0 := by
  simp only [sznajdOpinionFactor_apply]
  exact ⟨by norm_num, by norm_num, by norm_num, by nlinarith [sq_nonneg v]⟩

/-- Bounds $0 \le (1 - v^2) c_*^2 / (c + c_*)^2 < 1$ on the Sznajd propensity for $v \in [-1, 1]$
and $c, c_* > 0$. -/
theorem sznajd_propensity_bounds {v c cStar : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hc : 0 < c) (hcStar : 0 < cStar) :
    0 ≤ sznajdOpinionFactor v * sznajdContactWeight c cStar ∧
      sznajdOpinionFactor v * sznajdContactWeight c cStar < 1 := by
  rw [sznajdOpinionFactor_apply, sznajdContactWeight_apply]
  have hv0 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hv1 : 1 - v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
  have hK0 : 0 ≤ cStar ^ 2 / (c + cStar) ^ 2 := by positivity
  have hK1 : cStar ^ 2 / (c + cStar) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  exact ⟨mul_nonneg hv0 hK0, by nlinarith⟩

/-- Strict unit-interval bounds $0 < r(c, c_*) < 1$ on the logarithmic contact ratio. -/
theorem logContactRatio_mem_Ioo {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    0 < logContactRatio c cStar ∧ logContactRatio c cStar < 1 := by
  rw [logContactRatio_def]
  have hlc : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  have hls : 0 < Real.log (1 + cStar) := Real.log_pos (by linarith)
  exact ⟨div_pos hls (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem logContactRatio_mono_right_antitone_left {c₁ c₂ cStar₁ cStar₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hcStar₁ : 0 < cStar₁) (hcStar₁₂ : cStar₁ ≤ cStar₂) :
    logContactRatio c₂ cStar₁ ≤ logContactRatio c₁ cStar₂ := by
  rw [logContactRatio_def, logContactRatio_def]
  have hlc₁ : 0 < Real.log (1 + c₁) := Real.log_pos (by linarith)
  have hlc₂ : 0 < Real.log (1 + c₂) := Real.log_pos (by linarith)
  have hlc_le := Real.log_le_log (by linarith : 0 < 1 + c₁) (by linarith : 1 + c₁ ≤ 1 + c₂)
  have hls₁ : 0 < Real.log (1 + cStar₁) := Real.log_pos (by linarith)
  have hls₂ : 0 < Real.log (1 + cStar₂) := Real.log_pos (by linarith)
  have hls_le :=
    Real.log_le_log (by linarith : 0 < 1 + cStar₁) (by linarith : 1 + cStar₁ ≤ 1 + cStar₂)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Unit-interval bounds $0 \le P(v, v_*, c, c_*; \theta) \le 1$ on the calibrated parametric
compromise propensity for $\theta_3 \ge 0$ and $c, c_* > 0$. -/
theorem parametricPropensity_mem_Icc {θ : Fin 4 → ℝ} (hθ2 : 0 ≤ θ 2) (v vStar : ℝ)
    {c cStar : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) :
    0 ≤ parametricPropensity θ v vStar c cStar ∧ parametricPropensity θ v vStar c cStar ≤ 1 := by
  rw [parametricPropensity_def, parametricOpinionIndicator_def, parametricContactWeight_def]
  obtain ⟨hH0, hH1⟩ :=
    boundedConfidenceIndicator_mem_Icc (parametricConfidenceBound θ c cStar) v vStar
  obtain ⟨hr0, hr1⟩ := logContactRatio_mem_Ioo hc hcStar
  have hK0 : 0 ≤ logContactRatio c cStar ^ θ 2 := Real.rpow_nonneg hr0.le _
  have hK1 : logContactRatio c cStar ^ θ 2 ≤ 1 := Real.rpow_le_one hr0.le hr1.le hθ2
  exact ⟨mul_nonneg hH0 hK0, by nlinarith⟩

/-- Monotonicity in $c_*$ and antitonicity in $c$ of $\Delta(c, c_*; \theta)$. -/
theorem parametricConfidenceBound_mono_right {θ : Fin 4 → ℝ} (hθ0 : 0 ≤ θ 0) (hθ1 : 0 ≤ θ 1)
    {c₁ c₂ cStar₁ cStar₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hcStar₁ : 0 < cStar₁) (hcStar₁₂ : cStar₁ ≤ cStar₂) :
    parametricConfidenceBound θ c₂ cStar₁ ≤ parametricConfidenceBound θ c₁ cStar₂ := by
  rw [parametricConfidenceBound_def, parametricConfidenceBound_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (logContactRatio_mem_Ioo (lt_of_lt_of_le hc₁ hc₁₂) hcStar₁).1.le
    (logContactRatio_mono_right_antitone_left hc₁ hc₁₂ hcStar₁ hcStar₁₂) hθ1) hθ0

/-- Monotonicity in $c_*$ and antitonicity in $c$ of $K(c, c_*; \theta)$. -/
theorem parametricContactWeight_mono_right {θ : Fin 4 → ℝ} (hθ2 : 0 ≤ θ 2)
    {c₁ c₂ cStar₁ cStar₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hcStar₁ : 0 < cStar₁) (hcStar₁₂ : cStar₁ ≤ cStar₂) :
    parametricContactWeight θ c₂ cStar₁ ≤ parametricContactWeight θ c₁ cStar₂ := by
  rw [parametricContactWeight_def, parametricContactWeight_def]
  exact Real.rpow_le_rpow (logContactRatio_mem_Ioo (lt_of_lt_of_le hc₁ hc₁₂) hcStar₁).1.le
    (logContactRatio_mono_right_antitone_left hc₁ hc₁₂ hcStar₁ hcStar₁₂) hθ2

/-- Nonnegativity and boundary vanishing at $v = \pm 1$ of $D(v, c; \theta)$. -/
theorem parametricDiffusion_nonneg {θ : Fin 4 → ℝ} (hθ3 : 0 ≤ θ 3) (v c : ℝ) :
    0 ≤ parametricDiffusion θ v c ∧
      parametricDiffusion θ 1 c = 0 ∧ parametricDiffusion θ (-1) c = 0 := by
  simp only [parametricDiffusion_apply]
  exact ⟨mul_nonneg hθ3 (Real.sqrt_nonneg _), by norm_num, by norm_num⟩

/-- Strict interior positivity of $D(v, c; \theta)$ on $(-1, 1)$ when $\theta_4 > 0$. -/
theorem parametricDiffusion_pos {θ : Fin 4 → ℝ} (hθ3 : 0 < θ 3)
    {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (c : ℝ) : 0 < parametricDiffusion θ v c := by
  rw [parametricDiffusion_apply, sq_abs]
  exact mul_pos hθ3 (Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2]))

end Papers.arxiv_2307_00906
