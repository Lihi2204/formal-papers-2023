module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghua Duan, Chun Liu, and Xingye Yue,
   "The Cumulative Distribution Function Based Method for Random Drift Model",
   arXiv:2310.17117 (CDF20231015.tex), https://arxiv.org/abs/2310.17117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.PDE.KimuraDrift.Basic
public import PaperLib.Analysis.PDE.KimuraDrift.WeakPillar
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Continuous Kimura Model, Conservation Laws, and Steady States (Section 1)

This module formalizes Section 1 of Duan, Liu, and Yue (`CDF20231015.tex`, `arXiv:2310.17117v1`),
connecting the forward equation Eq. (1.1) and CDF model Eq. (1.10) to
`TauCeti.PDE` (`PaperLib.Analysis.PDE.KimuraDrift`):

1. **Classical conservation laws (Eq. (1.2)–(1.4))**:
   - Spatial identities: `integral_kimuraForwardOp_eq_zero`,
     `integral_kimuraForwardOp_mul_fixationProb_eq_zero`,
     `integral_kimuraForwardOp_mul_id_eq_zero`, and `integral_kimuraForwardOp_mul_eq_flux_sub`.
   - Time-dependent zero-flux PDE conservation (`hasDerivAt_integral_mul_of_kimuraForwardPDE`,
     `integral_mul_eq_of_kimuraForwardPDE`, `hasDerivAt_integral_of_kimuraForwardPDE`,
     `integral_eq_of_kimuraForwardPDE`, `integral_eq_one_of_kimuraForwardPDE`) with non-vacuity
     witness `classicalConservation_nonvacuity_witness` ($M(x) = (1-x)-2x$).
   - Interior density plus boundary fixation atoms (`hasDerivAt_integral_mul_add_atoms_*`,
     `hasDerivAt_integral_add_atoms_*`, `hasDerivAt_integral_fixationProb_mul_add_atoms_*`,
     `hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift` and integrated forms),
     witness `pureDrift_atoms_nonvacuity_witness`, and Case 1 weak-solution conservation
     `kimura_selection_weakSolution_conservation_hasDerivAt`.
2. **Case 1 — Well-posedness & sign counterexample (Definition 1.1, Theorem 1.2)**:
   - `kimura_selection_wellPosed` and `kimura_pureDrift_wellPosed` (specializing
     `TauCeti.PDE.chalubSouza_kimura_prob` and `chalubSouza_kimura_pureDrift`).
   - `kimura_classicalSteadyState_wrongSign_counterexample`: smooth stationary solution $2(1-x)$
     for $M(x) = (1-x)-2x$ satisfies `IsKimuraWeakSteadyState` and `IsKimuraWeakSolution`, yet
     violates `IsKimuraWrongSignWeakSolution`.
3. **Case 2 — One-way mutation (Eq. (1.6)–(1.7))**:
   - `kimura_oneWayMutation_weakSteadyState_iff` ($\mu = \delta_1$).
4. **Case 3 — Two-way mutation (Eq. (1.8)–(1.9))**:
   - `kimura_twoWayMutation_betaMeasure_isWeakSteadyState`, `kimura_twoWayMutation_moment_rec`,
     `kimura_twoWayMutation_moment_eq_betaMeasure`, `kimura_twoWayMutation_weakSteadyState_unique`,
     and `kimura_twoWayMutation_weakSteadyState_iff`.

## Main declarations

- Spatial & PDE conservation (`Papers.arxiv_2310_17117.*`): `integral_kimuraForwardOp_eq_zero`,
  `integral_kimuraForwardOp_mul_fixationProb_eq_zero`, `integral_kimuraForwardOp_mul_id_eq_zero`,
  `integral_kimuraForwardOp_mul_eq_flux_sub`,
  `hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE`,
  `integral_mul_add_atoms_eq_of_kimuraForwardPDE`, `hasDerivAt_integral_mul_of_kimuraForwardPDE`,
  `integral_mul_eq_of_kimuraForwardPDE`, `hasDerivAt_integral_of_kimuraForwardPDE`,
  `integral_eq_of_kimuraForwardPDE`, `integral_eq_one_of_kimuraForwardPDE`,
  `hasDerivAt_integral_add_atoms_of_kimuraForwardPDE`, `integral_add_atoms_eq_of_kimuraForwardPDE`,
  `hasDerivAt_integral_fixationProb_mul_add_atoms_of_kimuraForwardPDE`,
  `integral_fixationProb_mul_add_atoms_eq_of_kimuraForwardPDE`,
  `hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift`,
  `integral_id_mul_add_atoms_eq_of_kimuraForwardPDE_pureDrift`,
  `classicalConservation_nonvacuity_witness`, `pureDrift_atoms_nonvacuity_witness`,
  `kimura_selection_weakSolution_conservation_hasDerivAt`.
- Section 1 cases (`Papers.arxiv_2310_17117.*`): `kimura_selection_wellPosed`,
  `kimura_pureDrift_wellPosed`, `kimura_classicalSteadyState_wrongSign_counterexample`,
  `kimura_oneWayMutation_weakSteadyState_iff`,
  `kimura_twoWayMutation_betaMeasure_isWeakSteadyState`, `kimura_twoWayMutation_moment_rec`,
  `kimura_twoWayMutation_moment_eq_betaMeasure`, `kimura_twoWayMutation_weakSteadyState_unique`,
  `kimura_twoWayMutation_weakSteadyState_iff`.

## Source correspondence (`CDF20231015.tex`)

- Section 1 (Eq. (1.1)–(1.4), (1.10)): `integral_kimuraForwardOp_*`,
  `hasDerivAt_integral_*`, `integral_*`, `kimura_selection_weakSolution_conservation_hasDerivAt`,
  `TauCeti.PDE.kimuraCdfOp_integral_eq`.
- Case 1 (Eq. (1.5), Def. 1.1, Thm. 1.2): `kimura_selection_wellPosed`,
  `kimura_pureDrift_wellPosed`, `kimura_classicalSteadyState_wrongSign_counterexample`.
- Case 2 (Eq. (1.6)–(1.7)): `kimura_oneWayMutation_weakSteadyState_iff`.
- Case 3 (Eq. (1.8)–(1.9)): `kimura_twoWayMutation_betaMeasure_isWeakSteadyState`,
  `kimura_twoWayMutation_weakSteadyState_unique`, `kimura_twoWayMutation_weakSteadyState_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17117

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Interval ENNReal

/-! ### 1. Classical Conservation Laws -/

section ClassicalConservation

/-- Classical mass conservation for smooth zero-flux solutions of Eq. (1.1):
if $f \in C^2$ and $M \in C^1$ near $[0, 1]$ with vanishing boundary flux
$\mathcal{J}_M f(0) = \mathcal{J}_M f(1) = 0$, then
$\int_0^1 (\mathcal{K}_M f)(x)\,dx = 0$ (hence $\frac{d}{dt}\int_0^1 f(t,x)\,dx = 0$). -/
theorem integral_kimuraForwardOp_eq_zero {M f : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux M f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux M f 1 = 0) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp M f x = 0 := by
  have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
    hM hf (φ := fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ contDiffAt_const) hf0 hf1
  have h1 : (fun x ↦ TauCeti.PDE.kimuraForwardOp M f x * (1 : ℝ)) =
      TauCeti.PDE.kimuraForwardOp M f := funext fun x ↦ mul_one _
  have hback : ∀ x : ℝ, TauCeti.PDE.kimuraBackwardOp M (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [TauCeti.PDE.kimuraBackwardOp_apply]
  simpa [h1, hback] using hibp

/-- Weighted $\theta_{\eta,\beta}$-moment conservation for smooth zero-flux solutions with selection
drift `M = TauCeti.PDE.kimuraSelectionDrift η β`:
$\int_0^1 (\mathcal{K}_M f)(x)\,\theta_{\eta,\beta}(x)\,dx = 0$. -/
theorem integral_kimuraForwardOp_mul_fixationProb_eq_zero (η β : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) f 1 = 0) :
    ∫ x in (0 : ℝ)..1,
      TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) f x *
        TauCeti.PDE.kimuraFixationProb η β x = 0 := by
  have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
    (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraSelectionDrift η β).contDiffAt)
    hf
    (fun _ _ ↦ ((TauCeti.PDE.contDiff_kimuraFixationProb η β).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
    hf0 hf1
  simp only [TauCeti.PDE.kimuraBackwardOp_kimuraFixationProb, mul_zero,
    intervalIntegral.integral_zero, neg_zero] at hibp
  exact hibp

/-- Pure-drift expectation conservation for smooth zero-flux solutions ($M \equiv 0$,
$\theta(x) = x$): $\int_0^1 (\mathcal{K}_0 f)(x)\,x\,dx = 0$. -/
theorem integral_kimuraForwardOp_mul_id_eq_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux (fun _ ↦ 0) f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux (fun _ ↦ 0) f 1 = 0) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) f x * x = 0 := by
  have hM : TauCeti.PDE.kimuraSelectionDrift 0 0 = fun _ ↦ 0 :=
    funext TauCeti.PDE.kimuraSelectionDrift_zero
  have hf0' : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift 0 0) f 0 = 0 := by
    rw [hM]; exact hf0
  have hf1' : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift 0 0) f 1 = 0 := by
    rw [hM]; exact hf1
  simpa [hM, TauCeti.PDE.kimuraFixationProb_pureDrift] using
    integral_kimuraForwardOp_mul_fixationProb_eq_zero 0 0 hf hf0' hf1'

private lemma continuousOn_intervalIntegral_mul_of_continuousOn {θ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (0 : ℝ) 1))
    (hf : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, f t x * θ x) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  let g : ℝ → ℝ → ℝ := fun s x ↦ f s x * θ x
  have hg_cont : ContinuousOn (Function.uncurry g) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hf.mul (hθ.comp continuousOn_snd fun _ hp ↦ hp.2)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      (hg_cont.mono (Set.prod_mono_left fun _ hs ↦ hs.1))
  have h_mem : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t₀, s ∈ Icc (0 : ℝ) (t₀ + 1) :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun _ h ↦ ⟨h.2, h.1.le⟩⟩
  have h_bound : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t₀,
      ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖g s x‖ ≤ B :=
    h_mem.mono fun s hs ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
  have h_meas : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t₀,
      AEStronglyMeasurable (g s) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨hs, hx⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_tend : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun s ↦ g s x) (𝓝[Ici (0 : ℝ)] t₀) (𝓝 (g t₀ x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      ((hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, Ioc_subset_Icc_self hx⟩) t₀ ht₀).tendsto
  simpa only [ContinuousWithinAt, g, ← intervalIntegral.integral_of_le zero_le_one] using
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      h_meas h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_tend

/-- General formal-adjoint integration-by-parts identity on $[0, 1]$ with boundary flux terms:
for $M \in C^1$ and $f, \varphi \in C^2$ near $[0, 1]$,
$$\int_0^1 (\mathcal{K}_M f)(x)\,\varphi(x)\,dx =
  \mathcal{J}_M(f)(1)\,\varphi(1) - \mathcal{J}_M(f)(0)\,\varphi(0) -
  \int_0^1 f(x)\,(\mathcal{K}_M^* \varphi)(x)\,dx.$$ -/
theorem integral_kimuraForwardOp_mul_eq_flux_sub {M f φ : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hφ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ x) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp M f x * φ x =
      TauCeti.PDE.kimuraFlux M f 1 * φ 1 - TauCeti.PDE.kimuraFlux M f 0 * φ 0 -
        ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraBackwardOp M φ x := by
  have hIcc_eq : ([[(0 : ℝ), 1]] : Set ℝ) = Icc 0 1 := uIcc_of_le zero_le_one
  have haf : ∀ x ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) x := fun x hx ↦
    TauCeti.PDE.contDiff_kimuraDiffCoeff.contDiffAt.mul (hf x hx)
  have hdaf : ∀ x ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun y ↦ deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) y) x :=
    fun x hx ↦ (haf x hx).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hMf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun z ↦ M z * f z) x := fun x hx ↦
    (hM x hx).mul ((hf x hx).of_le one_le_two)
  have hflux_c1 : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (TauCeti.PDE.kimuraFlux M f) x :=
    fun x hx ↦ by rw [TauCeti.PDE.kimuraFlux_def]; exact (hdaf x hx).neg.add (hMf x hx)
  have hdφ_c1 : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (deriv φ) x := fun x hx ↦
    (hφ x hx).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hddφ_cont : ContinuousOn (fun x ↦ deriv (deriv φ) x) (Icc 0 1) := fun x hx ↦
    ((hdφ_c1 x hx).derivWithin (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hdφ_cont : ContinuousOn (deriv φ) (Icc 0 1) :=
    fun x hx ↦ (hdφ_c1 x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc 0 1) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn M (Icc 0 1) := fun x hx ↦ (hM x hx).continuousAt.continuousWithinAt
  have hdaf_cont : ContinuousOn
      (fun x ↦ deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) x) (Icc 0 1) :=
    fun x hx ↦ (hdaf x hx).continuousAt.continuousWithinAt
  have hfwd_cont : ContinuousOn (TauCeti.PDE.kimuraForwardOp M f) (Icc 0 1) := fun x hx ↦ by
    have heq : TauCeti.PDE.kimuraForwardOp M f =ᶠ[𝓝 x] deriv (TauCeti.PDE.kimuraFlux M f) := by
      filter_upwards [((hdaf x hx).of_le le_rfl).eventually (by simp),
        ((hMf x hx).of_le le_rfl).eventually (by simp)] with y hy1 hy2
      exact TauCeti.PDE.kimuraForwardOp_eq_deriv_kimuraFlux
        (hy1.differentiableAt one_ne_zero) (hy2.differentiableAt one_ne_zero)
    exact (((hflux_c1 x hx).derivWithin
      (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.congr heq.symm).continuousWithinAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ ((hφ x (hIcc_eq ▸ hx)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt)
    (fun x hx ↦ by
      rw [hIcc_eq] at hx
      rw [TauCeti.PDE.kimuraForwardOp_eq_deriv_kimuraFlux
        ((hdaf x hx).differentiableAt one_ne_zero) ((hMf x hx).differentiableAt one_ne_zero)]
      exact ((hflux_c1 x hx).differentiableAt one_ne_zero).hasDerivAt)
    (hdφ_cont.intervalIntegrable_of_Icc zero_le_one)
    (hfwd_cont.intervalIntegrable_of_Icc zero_le_one)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ ((hdφ_c1 x (hIcc_eq ▸ hx)).differentiableAt one_ne_zero).hasDerivAt)
    (fun x hx ↦ ((haf x (hIcc_eq ▸ hx)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt)
    (hddφ_cont.intervalIntegrable_of_Icc zero_le_one)
    (hdaf_cont.intervalIntegrable_of_Icc zero_le_one)
  simp only [TauCeti.PDE.kimuraDiffCoeff_one, TauCeti.PDE.kimuraDiffCoeff_zero, zero_mul,
    mul_zero, sub_self, zero_sub] at hibp2
  have hsplit : ∫ x in (0 : ℝ)..1, deriv φ x * TauCeti.PDE.kimuraFlux M f x =
      -(∫ x in (0 : ℝ)..1,
          deriv φ x * deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) x) +
        ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) := by
    rw [show (fun x ↦ deriv φ x * TauCeti.PDE.kimuraFlux M f x) = fun x ↦
        -(deriv φ x * deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) x) +
          deriv φ x * (M x * f x) from funext fun x ↦ by rw [TauCeti.PDE.kimuraFlux_apply]; ring,
      intervalIntegral.integral_add
        (f := fun x ↦ -(deriv φ x * deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f z) x))
        (g := fun x ↦ deriv φ x * (M x * f x))
        ((hdφ_cont.mul hdaf_cont).neg.intervalIntegrable_of_Icc zero_le_one)
        ((hdφ_cont.mul (hM_cont.mul hf_cont)).intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_neg]
  have hrhs : ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraBackwardOp M φ x =
      (∫ x in (0 : ℝ)..1, deriv (deriv φ) x * (TauCeti.PDE.kimuraDiffCoeff x * f x)) +
        ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) := by
    rw [show (fun x ↦ f x * TauCeti.PDE.kimuraBackwardOp M φ x) = fun x ↦
        deriv (deriv φ) x * (TauCeti.PDE.kimuraDiffCoeff x * f x) +
          deriv φ x * (M x * f x) from funext fun x ↦ by
        rw [TauCeti.PDE.kimuraBackwardOp_apply]; ring,
      intervalIntegral.integral_add
        (f := fun x ↦ deriv (deriv φ) x * (TauCeti.PDE.kimuraDiffCoeff x * f x))
        (g := fun x ↦ deriv φ x * (M x * f x))
        ((hddφ_cont.mul ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.continuousOn.mul
          hf_cont)).intervalIntegrable_of_Icc zero_le_one)
        ((hdφ_cont.mul (hM_cont.mul hf_cont)).intervalIntegrable_of_Icc zero_le_one)]
  rw [intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _, hibp1, hsplit, hibp2, neg_neg, hrhs]
  ring

/-- Time-dependent weighted conservation law (Eq. (1.3)–(1.4)) for interior density $r(t, x)$
plus boundary point masses $a(t)\,\delta_0 + b(t)\,\delta_1$ absorbing the boundary flux. -/
theorem hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE
    {M θ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hθ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 θ x)
    (hθ_ode : ∀ x ∈ Ioo (0 : ℝ) 1, TauCeti.PDE.kimuraBackwardOp M θ x = 0)
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp M (r t) x = 0)
    {t : ℝ} (ht : 0 < t)
    (ha : HasDerivAt a (-TauCeti.PDE.kimuraFlux M (r t) 0) t)
    (hb : HasDerivAt b (TauCeti.PDE.kimuraFlux M (r t) 1) t) :
    HasDerivAt (fun s ↦ (∫ x in (0 : ℝ)..1, r s x * θ x) + a s * θ 0 + b s * θ 1) 0 t := by
  let u : Set ℝ := Ioo (t / 2) (t + 1)
  have hu_open : IsOpen u := isOpen_Ioo
  have hu_mem : u ∈ 𝓝 t := hu_open.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
  have hu_sub : u ⊆ Ioi (0 : ℝ) := fun s hs ↦ (half_pos ht).trans hs.1
  have hθ_on : ContDiffOn ℝ 1 θ (Icc (0 : ℝ) 1) := fun x hx ↦
    ((hθ x hx).of_le (by simp : (1 : ℕ∞ω) ≤ (2 : ℕ∞ω))).contDiffWithinAt
  have hG_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ r s x * θ x) (u ×ˢ [[(0 : ℝ), 1]]) := by
    rw [uIcc_of_le zero_le_one]
    exact (hr_time.mono (Set.prod_mono_left hu_sub)).mul
      (hθ_on.comp contDiffOn_snd fun _ hp ↦ hp.2)
  have hfderiv :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu_mem hG_cd).hasDerivAt
  have h_eval : (∫ x in (0 : ℝ)..1, fderiv ℝ (fun s ↦ r s x * θ x) t) 1 =
      ∫ x in (0 : ℝ)..1, deriv (fun s ↦ r s x * θ x) t :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      (((hG_cd.fderiv_left hu_open (n := 0)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨⟨half_lt_self ht, lt_add_one t⟩, hx⟩).intervalIntegrable)).symm
  have h_ne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
  have h_ae : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      deriv (fun s ↦ r s x * θ x) t = -(TauCeti.PDE.kimuraForwardOp M (r t) x * θ x) := by
    filter_upwards [h_ne1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hs_diff : DifferentiableAt ℝ (fun s ↦ r s x) t :=
      (((hr_time.mono (Set.prod_mono_left hu_sub)).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun s hs ↦ ⟨hs, Ioo_subset_Icc_self hx_ioo⟩).differentiableOn one_ne_zero t
          ⟨half_lt_self ht, lt_add_one t⟩).differentiableAt hu_mem
    have hpde := hr_pde t ht x hx_ioo
    rw [(hs_diff.hasDerivAt.mul_const (θ x)).deriv,
      show deriv (fun s ↦ r s x) t = -TauCeti.PDE.kimuraForwardOp M (r t) x by linarith]
    ring
  have hback_zero : ∫ x in (0 : ℝ)..1, r t x * TauCeti.PDE.kimuraBackwardOp M θ x = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [h_ne1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [hθ_ode x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩, mul_zero]
  rw [show (∫ x in (0 : ℝ)..1, fderiv ℝ (fun s ↦ r s x * θ x) t) 1 =
      TauCeti.PDE.kimuraFlux M (r t) 0 * θ 0 - TauCeti.PDE.kimuraFlux M (r t) 1 * θ 1 by
    rw [h_eval, intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_neg,
      integral_kimuraForwardOp_mul_eq_flux_sub hM (hr_space t ht) hθ, hback_zero, sub_zero]; ring]
    at hfderiv
  exact ((hfderiv.add (ha.mul_const (θ 0))).add (hb.mul_const (θ 1))).congr_deriv (by ring)

/-- Integrated weighted conservation law (Eq. (1.3)–(1.4)) for an interior classical density
$r(t, x)$ plus boundary point masses $a(t)\,\delta_0 + b(t)\,\delta_1$ for all $t \ge 0$. -/
theorem integral_mul_add_atoms_eq_of_kimuraForwardPDE
    {M θ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hθ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 θ x)
    (hθ_ode : ∀ x ∈ Ioo (0 : ℝ) 1, TauCeti.PDE.kimuraBackwardOp M θ x = 0)
    (hr_cont0 : ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp M (r t) x = 0)
    (ha_cont : ContinuousOn a (Ici (0 : ℝ)))
    (hb_cont : ContinuousOn b (Ici (0 : ℝ)))
    (ha : ∀ t : ℝ, 0 < t → HasDerivAt a (-TauCeti.PDE.kimuraFlux M (r t) 0) t)
    (hb : ∀ t : ℝ, 0 < t → HasDerivAt b (TauCeti.PDE.kimuraFlux M (r t) 1) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, r t x * θ x) + a t * θ 0 + b t * θ 1 =
      (∫ x in (0 : ℝ)..1, r 0 x * θ x) + a 0 * θ 0 + b 0 * θ 1 := by
  let Φ : ℝ → ℝ := fun s ↦ (∫ x in (0 : ℝ)..1, r s x * θ x) + a s * θ 0 + b s * θ 1
  have hΦ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 s := fun s hs ↦
    hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE hM hθ hθ_ode hr_time hr_space hr_pde
      hs (ha s hs) (hb s hs)
  have hΦ_const : ∀ s ∈ Ioi (0 : ℝ), Φ s = Φ 1 := fun s hs ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu ↦ (hΦ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hΦ_deriv u hu).deriv) hs zero_lt_one
  have hΦ_cont : ContinuousOn Φ (Ici (0 : ℝ)) :=
    ((continuousOn_intervalIntegral_mul_of_continuousOn
      (fun x hx ↦ (hθ x hx).continuousAt.continuousWithinAt) hr_cont0).add
      (ha_cont.mul continuousOn_const)).add (hb_cont.mul continuousOn_const)
  have h01 : Φ 0 = Φ 1 := tendsto_nhds_unique
    ((hΦ_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ (hΦ_const s hs).symm))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · exact (hΦ_const t ht_pos).trans h01.symm

/-- Time-dependent weighted conservation law (Eq. (1.3)–(1.4)) for classical zero-flux solutions
of Eq. (1.1): if $f$ satisfies $\partial_t f + \mathcal{K}_M f = 0$ on $(0, \infty) \times (0, 1)$
with zero boundary flux $\mathcal{J}_M(f(t))(0) = \mathcal{J}_M(f(t))(1) = 0$, and $\theta \in C^2$
solves the backward ODE $\mathcal{K}_M^* \theta = 0$ on $(0, 1)$, then
$\frac{d}{dt}\int_0^1 f(t, x)\,\theta(x)\,dx = 0$ for all $t > 0$. -/
theorem hasDerivAt_integral_mul_of_kimuraForwardPDE {M θ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hθ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 θ x)
    (hθ_ode : ∀ x ∈ Ioo (0 : ℝ) 1, TauCeti.PDE.kimuraBackwardOp M θ x = 0)
    (hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x)
    (hf_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0)
    (hf0 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 0 = 0)
    (hf1 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 1 = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, f s x * θ x) 0 t := by
  simpa only [zero_mul, add_zero] using hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE
    (a := fun _ ↦ 0) (b := fun _ ↦ 0) hM hθ hθ_ode hf_time hf_space hf_pde ht
    ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by rw [hf0 t ht, neg_zero]))
    ((hasDerivAt_const t (0 : ℝ)).congr_deriv (hf1 t ht).symm)

/-- Integrated weighted conservation law (Eq. (1.3)–(1.4)) for classical zero-flux solutions
of Eq. (1.1): $\int_0^1 f(t, x)\,\theta(x)\,dx = \int_0^1 f(0, x)\,\theta(x)\,dx$ for all
$t \ge 0$. -/
theorem integral_mul_eq_of_kimuraForwardPDE {M θ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hθ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 θ x)
    (hθ_ode : ∀ x ∈ Ioo (0 : ℝ) 1, TauCeti.PDE.kimuraBackwardOp M θ x = 0)
    (hf_cont0 : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x)
    (hf_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0)
    (hf0 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 0 = 0)
    (hf1 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 1 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..1, f t x * θ x = ∫ x in (0 : ℝ)..1, f 0 x * θ x := by
  simpa only [zero_mul, add_zero] using integral_mul_add_atoms_eq_of_kimuraForwardPDE
    (a := fun _ ↦ 0) (b := fun _ ↦ 0) hM hθ hθ_ode hf_cont0 hf_time hf_space hf_pde
    continuousOn_const continuousOn_const
    (fun s hs ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (by rw [hf0 s hs, neg_zero]))
    (fun s hs ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (hf1 s hs).symm) ht

/-- Time-dependent classical mass conservation (Eq. (1.2)): for any classical zero-flux solution
$f(t, x)$ of Eq. (1.1), $\frac{d}{dt}\int_0^1 f(t, x)\,dx = 0$ for all $t > 0$. -/
theorem hasDerivAt_integral_of_kimuraForwardPDE {M : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x)
    (hf_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0)
    (hf0 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 0 = 0)
    (hf1 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 1 = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, f s x) 0 t := by
  simpa only [mul_one] using hasDerivAt_integral_mul_of_kimuraForwardPDE (θ := fun _ : ℝ ↦ 1) hM
    (fun _ _ ↦ contDiffAt_const) (fun x _ ↦ by simp [TauCeti.PDE.kimuraBackwardOp_apply])
    hf_time hf_space hf_pde hf0 hf1 ht

/-- Integrated classical mass conservation (Eq. (1.2)):
$\int_0^1 f(t, x)\,dx = \int_0^1 f(0, x)\,dx$ for all $t \ge 0$. -/
theorem integral_eq_of_kimuraForwardPDE {M : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf_cont0 : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x)
    (hf_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0)
    (hf0 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 0 = 0)
    (hf1 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 1 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..1, f t x = ∫ x in (0 : ℝ)..1, f 0 x := by
  simpa only [mul_one] using integral_mul_eq_of_kimuraForwardPDE (θ := fun _ : ℝ ↦ 1) hM
    (fun _ _ ↦ contDiffAt_const) (fun x _ ↦ by simp [TauCeti.PDE.kimuraBackwardOp_apply])
    hf_cont0 hf_time hf_space hf_pde hf0 hf1 ht

/-- Unit-mass conservation law (Eq. (1.2)): if additionally $\int_0^1 f(0, x)\,dx = 1$, then
$\int_0^1 f(t, x)\,dx = 1$ for all $t \ge 0$. -/
theorem integral_eq_one_of_kimuraForwardPDE {M : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf_cont0 : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hf_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x)
    (hf_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0)
    (hf0 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 0 = 0)
    (hf1 : ∀ t : ℝ, 0 < t → TauCeti.PDE.kimuraFlux M (f t) 1 = 0)
    (hmass0 : ∫ x in (0 : ℝ)..1, f 0 x = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..1, f t x = 1 :=
  (integral_eq_of_kimuraForwardPDE hM hf_cont0 hf_time hf_space hf_pde hf0 hf1 ht).trans hmass0

/-- Time-dependent total-mass conservation (Eq. (1.2)) for $r(t, x)\,dx + a(t)\,\delta_0 +
b(t)\,\delta_1$: $\frac{d}{dt}(\int_0^1 r(t, x)\,dx + a(t) + b(t)) = 0$ for all $t > 0$. -/
theorem hasDerivAt_integral_add_atoms_of_kimuraForwardPDE
    {M : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp M (r t) x = 0)
    {t : ℝ} (ht : 0 < t) (ha : HasDerivAt a (-TauCeti.PDE.kimuraFlux M (r t) 0) t)
    (hb : HasDerivAt b (TauCeti.PDE.kimuraFlux M (r t) 1) t) :
    HasDerivAt (fun s ↦ (∫ x in (0 : ℝ)..1, r s x) + a s + b s) 0 t := by
  simpa only [mul_one] using hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE
    (θ := fun _ : ℝ ↦ 1) hM (fun _ _ ↦ contDiffAt_const)
    (fun x _ ↦ by simp [TauCeti.PDE.kimuraBackwardOp_apply]) hr_time hr_space hr_pde ht ha hb

/-- Integrated total-mass conservation (Eq. (1.2)) for $r(t, x)\,dx + a(t)\,\delta_0 +
b(t)\,\delta_1$ for all $t \ge 0$. -/
theorem integral_add_atoms_eq_of_kimuraForwardPDE
    {M : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hr_cont0 : ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp M (r t) x = 0)
    (ha_cont : ContinuousOn a (Ici (0 : ℝ))) (hb_cont : ContinuousOn b (Ici (0 : ℝ)))
    (ha : ∀ t : ℝ, 0 < t → HasDerivAt a (-TauCeti.PDE.kimuraFlux M (r t) 0) t)
    (hb : ∀ t : ℝ, 0 < t → HasDerivAt b (TauCeti.PDE.kimuraFlux M (r t) 1) t) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, r t x) + a t + b t = (∫ x in (0 : ℝ)..1, r 0 x) + a 0 + b 0 := by
  simpa only [mul_one] using integral_mul_add_atoms_eq_of_kimuraForwardPDE
    (θ := fun _ : ℝ ↦ 1) hM (fun _ _ ↦ contDiffAt_const)
    (fun x _ ↦ by simp [TauCeti.PDE.kimuraBackwardOp_apply])
    hr_cont0 hr_time hr_space hr_pde ha_cont hb_cont ha hb ht

/-- Time-dependent $\theta_{\eta,\beta}$-moment conservation (Eq. (1.3)–(1.4)) for selection
drift $M = \mathrm{kimuraSelectionDrift}\;\eta\;\beta$ with boundary fixation atoms
$a(t)\,\delta_0 + b(t)\,\delta_1$ ($\theta_{\eta,\beta}(0) = 0$, $\theta_{\eta,\beta}(1) = 1$). -/
theorem hasDerivAt_integral_fixationProb_mul_add_atoms_of_kimuraForwardPDE
    (η β : ℝ) {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t +
        TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) (r t) x = 0)
    {t : ℝ} (ht : 0 < t)
    (ha : HasDerivAt a (-TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) (r t) 0) t)
    (hb : HasDerivAt b (TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) (r t) 1) t) :
    HasDerivAt (fun s ↦
      (∫ x in (0 : ℝ)..1, r s x * TauCeti.PDE.kimuraFixationProb η β x) + b s) 0 t := by
  simpa only [TauCeti.PDE.kimuraFixationProb_zero, mul_zero, add_zero,
    TauCeti.PDE.kimuraFixationProb_one, mul_one] using
    hasDerivAt_integral_mul_add_atoms_of_kimuraForwardPDE
      (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraSelectionDrift η β).contDiffAt)
      (fun _ _ ↦ ((TauCeti.PDE.contDiff_kimuraFixationProb η β).of_le
        (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
      (fun x _ ↦ TauCeti.PDE.kimuraBackwardOp_kimuraFixationProb η β x)
      hr_time hr_space hr_pde ht ha hb

/-- Integrated $\theta_{\eta,\beta}$-moment conservation (Eq. (1.3)–(1.4)) for selection drift
with interior density $r(t, x)$ and boundary fixation atoms $a(t)\,\delta_0 + b(t)\,\delta_1$. -/
theorem integral_fixationProb_mul_add_atoms_eq_of_kimuraForwardPDE
    (η β : ℝ) {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hr_cont0 : ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t +
        TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) (r t) x = 0)
    (ha_cont : ContinuousOn a (Ici (0 : ℝ))) (hb_cont : ContinuousOn b (Ici (0 : ℝ)))
    (ha : ∀ t : ℝ, 0 < t →
      HasDerivAt a (-TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) (r t) 0) t)
    (hb : ∀ t : ℝ, 0 < t →
      HasDerivAt b (TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) (r t) 1) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, r t x * TauCeti.PDE.kimuraFixationProb η β x) + b t =
      (∫ x in (0 : ℝ)..1, r 0 x * TauCeti.PDE.kimuraFixationProb η β x) + b 0 := by
  simpa only [TauCeti.PDE.kimuraFixationProb_zero, mul_zero, add_zero,
    TauCeti.PDE.kimuraFixationProb_one, mul_one] using
    integral_mul_add_atoms_eq_of_kimuraForwardPDE
      (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraSelectionDrift η β).contDiffAt)
      (fun _ _ ↦ ((TauCeti.PDE.contDiff_kimuraFixationProb η β).of_le
        (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
      (fun x _ ↦ TauCeti.PDE.kimuraBackwardOp_kimuraFixationProb η β x)
      hr_cont0 hr_time hr_space hr_pde ha_cont hb_cont ha hb ht

/-- Time-dependent pure-drift expectation conservation ($M \equiv 0$, $\theta(x) = x$, Eq. (1.3))
for interior density $r(t, x)$ and boundary fixation atoms $a(t)\,\delta_0 + b(t)\,\delta_1$. -/
theorem hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift
    {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0)
    {t : ℝ} (ht : 0 < t) (ha : HasDerivAt a (-TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 0) t)
    (hb : HasDerivAt b (TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 1) t) :
    HasDerivAt (fun s ↦ (∫ x in (0 : ℝ)..1, r s x * x) + b s) 0 t := by
  have hM : TauCeti.PDE.kimuraSelectionDrift 0 0 = fun _ ↦ 0 :=
    funext TauCeti.PDE.kimuraSelectionDrift_zero
  rw [← hM] at hr_pde ha hb
  simpa only [TauCeti.PDE.kimuraFixationProb_pureDrift] using
    hasDerivAt_integral_fixationProb_mul_add_atoms_of_kimuraForwardPDE 0 0 hr_time hr_space
      hr_pde ht ha hb

/-- Integrated pure-drift expectation conservation ($M \equiv 0$, $\theta(x) = x$, Eq. (1.3))
for interior density $r(t, x)$ and boundary fixation atoms $a(t)\,\delta_0 + b(t)\,\delta_1$. -/
theorem integral_id_mul_add_atoms_eq_of_kimuraForwardPDE_pureDrift
    {r : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hr_cont0 : ContinuousOn (Function.uncurry r) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hr_space : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (r t) x)
    (hr_pde : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0)
    (ha_cont : ContinuousOn a (Ici (0 : ℝ))) (hb_cont : ContinuousOn b (Ici (0 : ℝ)))
    (ha : ∀ t : ℝ, 0 < t → HasDerivAt a (-TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 0) t)
    (hb : ∀ t : ℝ, 0 < t → HasDerivAt b (TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 1) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..1, r t x * x) + b t = (∫ x in (0 : ℝ)..1, r 0 x * x) + b 0 := by
  have hM : TauCeti.PDE.kimuraSelectionDrift 0 0 = fun _ ↦ 0 :=
    funext TauCeti.PDE.kimuraSelectionDrift_zero
  rw [← hM] at hr_pde ha hb
  simpa only [TauCeti.PDE.kimuraFixationProb_pureDrift] using
    integral_fixationProb_mul_add_atoms_eq_of_kimuraForwardPDE 0 0 hr_cont0 hr_time hr_space
      hr_pde ha_cont hb_cont ha hb ht

/-- Non-vacuity witness for time-dependent classical zero-flux conservation: for
$M(x) = (1 - x) - 2x$, $f(t, x) = 2(1 - x) + e^{-3t}(x^2 - \frac{4}{3}x + \frac{1}{3}) \ge 0$
solves $\partial_t f + \mathcal{K}_M f = 0$ with zero boundary flux and $\int_0^1 f(t,x)\,dx = 1$.
-/
theorem classicalConservation_nonvacuity_witness :
    let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
    let f : ℝ → ℝ → ℝ := fun t x ↦
      2 * (1 - x) + Real.exp (-3 * t) * (x ^ 2 - 4 / 3 * x + 1 / 3)
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f t x) ∧
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0) ∧
      (∀ t : ℝ, TauCeti.PDE.kimuraFlux M (f t) 0 = 0 ∧
        TauCeti.PDE.kimuraFlux M (f t) 1 = 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, f s x) 0 t) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ x in (0 : ℝ)..1, f t x = 1) := by
  let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
  let g : ℝ → ℝ := fun x ↦ x ^ 2 - 4 / 3 * x + 1 / 3
  let f : ℝ → ℝ → ℝ := fun t x ↦ 2 * (1 - x) + Real.exp (-3 * t) * g x
  have hg_cd : ContDiff ℝ ∞ g :=
    ((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).add contDiff_const
  have hf_cd : ContDiff ℝ ∞ (Function.uncurry f) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_snd)).add
      (((contDiff_const.mul contDiff_fst).exp).mul (hg_cd.comp contDiff_snd))
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f t x := fun t ht x hx ↦ by
    have hexp_le : Real.exp (-3 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_nn : 0 ≤ Real.exp (-3 * t) := (Real.exp_pos _).le
    have hmul : -(2 / 3 : ℝ) ≤ Real.exp (-3 * t) * (1 / 3 - x) := by nlinarith [hx.1, hx.2]
    rw [show f t x = (1 - x) * (2 + Real.exp (-3 * t) * (1 / 3 - x)) by dsimp only [f, g]; ring]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
  have hf'_x : ∀ t x : ℝ, HasDerivAt (f t) (-2 + Real.exp (-3 * t) * (2 * x - 4 / 3)) x :=
    fun t x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) x := by
        simpa using ((hasDerivAt_id x).const_sub 1).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-3 * t) * g y)
          (Real.exp (-3 * t) * (2 * x - 4 / 3)) x := by
        have hx1 : HasDerivAt (fun y : ℝ ↦ 4 / 3 * y) (4 / 3) x := by
          simpa using (hasDerivAt_id x).const_mul (4 / 3 : ℝ)
        exact (((((hasDerivAt_pow 2 x).sub hx1).add
          (hasDerivAt_const x (1 / 3 : ℝ))).const_mul (Real.exp (-3 * t)))).congr_deriv
          (by ring)
      exact h1.add h2
  have hprod_deriv : ∀ t x : ℝ,
      deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f t z) x =
        (1 - 2 * x) * f t x +
          TauCeti.PDE.kimuraDiffCoeff x * (-2 + Real.exp (-3 * t) * (2 * x - 4 / 3)) :=
    fun t x ↦ ((TauCeti.PDE.hasDerivAt_kimuraDiffCoeff x).mul (hf'_x t x)).deriv
  have hflux : ∀ t : ℝ, TauCeti.PDE.kimuraFlux M (f t) 0 = 0 ∧
      TauCeti.PDE.kimuraFlux M (f t) 1 = 0 := fun t ↦ by
    constructor <;>
      (rw [TauCeti.PDE.kimuraFlux_apply, hprod_deriv]
       simp only [M, TauCeti.PDE.kimuraMutationDrift_apply, TauCeti.PDE.kimuraDiffCoeff_apply, f, g]
       ring)
  have hpde : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ f s x) t + TauCeti.PDE.kimuraForwardOp M (f t) x = 0 := fun t _ x ↦ by
    have hexp_dt : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
        simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
      exact ha.exp.congr_deriv (by ring)
    have hdt : deriv (fun s ↦ f s x) t = -3 * Real.exp (-3 * t) * g x :=
      ((hasDerivAt_const t (2 * (1 - x))).add (hexp_dt.mul_const (g x))).congr_deriv (by ring)
        |>.deriv
    have h12 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
      (((show HasDerivAt (fun y : ℝ ↦ y) 1 x from hasDerivAt_id x).const_mul (2 : ℝ)).const_sub
        1).congr_deriv (by norm_num)
    have hf''_x : HasDerivAt (fun y ↦ -2 + Real.exp (-3 * t) * (2 * y - 4 / 3))
        (Real.exp (-3 * t) * 2) x :=
      ((((show HasDerivAt (fun y : ℝ ↦ y) 1 x from hasDerivAt_id x).const_mul (2 : ℝ)).sub_const
        (4 / 3 : ℝ)).const_mul (Real.exp (-3 * t))).const_add (-2 : ℝ) |>.congr_deriv (by ring)
    have hd2 : deriv (fun y ↦ deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * f t z) y) x =
        (-2 * f t x + (1 - 2 * x) * (-2 + Real.exp (-3 * t) * (2 * x - 4 / 3))) +
          ((1 - 2 * x) * (-2 + Real.exp (-3 * t) * (2 * x - 4 / 3)) +
            TauCeti.PDE.kimuraDiffCoeff x * (Real.exp (-3 * t) * 2)) := by
      rw [funext (hprod_deriv t)]
      exact ((h12.mul (hf'_x t x)).add
        ((TauCeti.PDE.hasDerivAt_kimuraDiffCoeff x).mul hf''_x)).deriv
    have hM' : HasDerivAt M (-3) x := by
      rw [show M = fun z : ℝ ↦ 1 - 3 * z from funext fun z ↦ by
        simp only [M, TauCeti.PDE.kimuraMutationDrift_apply]; ring]
      exact (((show HasDerivAt (fun z : ℝ ↦ z) 1 x from hasDerivAt_id x).const_mul
        (3 : ℝ)).const_sub 1).congr_deriv (by norm_num)
    have hMd : deriv (fun z ↦ M z * f t z) x =
        -3 * f t x + M x * (-2 + Real.exp (-3 * t) * (2 * x - 4 / 3)) :=
      (hM'.mul (hf'_x t x)).deriv
    rw [TauCeti.PDE.kimuraForwardOp_apply, hd2, hMd, hdt]
    simp only [M, TauCeti.PDE.kimuraMutationDrift_apply, TauCeti.PDE.kimuraDiffCoeff_apply, f, g]
    ring
  have hmass0 : ∫ x in (0 : ℝ)..1, f 0 x = 1 := by
    rw [show f 0 = fun x ↦ x ^ 2 - 10 / 3 * x + 7 / 3 from funext fun x ↦ by
        simp only [f, g, mul_zero, Real.exp_zero, one_mul]; ring,
      intervalIntegral.integral_add
        (f := fun x : ℝ ↦ x ^ 2 - 10 / 3 * x) (g := fun _ : ℝ ↦ 7 / 3)
        (((continuous_pow 2).sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 10 / 3 * x)
        ((continuous_pow 2).intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
      integral_pow, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    norm_num
  have hM_cd : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x :=
    fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2).contDiffAt
  have hf_time : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (hf_cd.of_le (by simp)).contDiffOn.mono (Set.subset_univ _)
  have hf_sp : ∀ t : ℝ, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f t) x := fun s _ _ _ ↦
    (hf_cd.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) |>.contDiffAt
  exact ⟨hnn, hpde, hflux,
    fun _ ht ↦ hasDerivAt_integral_of_kimuraForwardPDE hM_cd hf_time hf_sp
      (fun s hs x _ ↦ hpde s hs x) (fun s _ ↦ (hflux s).1) (fun s _ ↦ (hflux s).2) ht,
    fun _ ht ↦ integral_eq_one_of_kimuraForwardPDE hM_cd
      (hf_cd.continuous.continuousOn.mono (Set.subset_univ _)) hf_time hf_sp
      (fun s hs x _ ↦ hpde s hs x) (fun s _ ↦ (hflux s).1) (fun s _ ↦ (hflux s).2) hmass0 ht⟩

/-- Explicit elementary non-vacuity witness for pure-drift ($M \equiv 0$) mass and expectation
conservation with boundary fixation atoms: $r(t, x) = e^{-2t}$, $a(t) = b(t) = \frac{1}{2}(1 -
e^{-2t})$ solves $\partial_t r + \mathcal{K}_0 r = 0$ with $a'(t) = -\mathcal{J}_0(r(t))(0)$,
$b'(t) = \mathcal{J}_0(r(t))(1)$, unit total mass $\int_0^1 r(t,x)\,dx + a(t) + b(t) = 1$, and
conserved expectation $\int_0^1 r(t,x)\,x\,dx + b(t) = \frac{1}{2}$ for all $t \ge 0$. -/
theorem pureDrift_atoms_nonvacuity_witness :
    let r : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-2 * t)
    let a : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / 2
    let b : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / 2
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t ∧ 0 ≤ b t) ∧
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0) ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt a (-TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 0) t ∧
        HasDerivAt b (TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 1) t) ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt (fun s ↦ (∫ x in (0 : ℝ)..1, r s x) + a s + b s) 0 t ∧
        HasDerivAt (fun s ↦ (∫ x in (0 : ℝ)..1, r s x * x) + b s) 0 t) ∧
      (∀ t : ℝ, 0 ≤ t →
        (∫ x in (0 : ℝ)..1, r t x) + a t + b t = 1 ∧
        (∫ x in (0 : ℝ)..1, r t x * x) + b t = 1 / 2) := by
  let r : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-2 * t)
  let a : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / 2
  let b : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / 2
  have hexp_deriv :
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact ha.exp.congr_deriv (by ring)
  have hr_cd : ContDiff ℝ ∞ (Function.uncurry r) := (contDiff_const.mul contDiff_fst).exp
  have hflux_eq : ∀ t x : ℝ, TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) x =
      -(1 - 2 * x) * Real.exp (-2 * t) := fun t x ↦ by
    have hd := (TauCeti.PDE.hasDerivAt_kimuraDiffCoeff x).mul_const (Real.exp (-2 * t))
    rw [TauCeti.PDE.kimuraFlux_apply, show (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * r t z) =
        fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * Real.exp (-2 * t) from rfl,
      hd.deriv, zero_mul, add_zero]; ring
  have hpde : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0 := by
    intro t _ x
    have hd2 : deriv (fun y ↦ deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * r t z) y) x =
        -2 * Real.exp (-2 * t) := by
      rw [show (fun y ↦ deriv (fun z ↦ TauCeti.PDE.kimuraDiffCoeff z * r t z) y) =
          fun y ↦ (1 - 2 * y) * Real.exp (-2 * t) from funext fun y ↦
            ((TauCeti.PDE.hasDerivAt_kimuraDiffCoeff y).mul_const (Real.exp (-2 * t))).deriv]
      have ha : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
        (((show HasDerivAt (fun y : ℝ ↦ y) 1 x from hasDerivAt_id x).const_mul (2 : ℝ)).const_sub
          1).congr_deriv (by norm_num)
      exact (ha.mul_const (Real.exp (-2 * t))).deriv
    rw [TauCeti.PDE.kimuraForwardOp_apply, hd2,
      show deriv (fun z : ℝ ↦ (0 : ℝ) * r t z) x = 0 by simp, (hexp_deriv t).deriv]; ring
  have hflux_bal : ∀ t : ℝ, 0 < t →
      HasDerivAt a (-TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 0) t ∧
      HasDerivAt b (TauCeti.PDE.kimuraFlux (fun _ ↦ 0) (r t) 1) t := fun t _ ↦
    let hda := (((hexp_deriv t).const_sub 1).div_const 2).congr_deriv (by ring)
    ⟨hda.congr_deriv (by rw [hflux_eq t 0]; ring), hda.congr_deriv (by rw [hflux_eq t 1]; ring)⟩
  have hr_time : ContDiffOn ℝ 1 (Function.uncurry r) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (hr_cd.of_le (by simp)).contDiffOn.mono (Set.subset_univ _)
  refine ⟨fun t _ x _ ↦ (Real.exp_pos _).le, fun t ht ↦ ?_, hpde, hflux_bal, fun t ht ↦
    ⟨hasDerivAt_integral_add_atoms_of_kimuraForwardPDE (fun _ _ ↦ contDiffAt_const) hr_time
      (fun _ _ _ _ ↦ contDiffAt_const) (fun s hs x _ ↦ hpde s hs x) ht
      (hflux_bal t ht).1 (hflux_bal t ht).2,
    hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift hr_time
      (fun _ _ _ _ ↦ contDiffAt_const) (fun s hs x _ ↦ hpde s hs x) ht
      (hflux_bal t ht).1 (hflux_bal t ht).2⟩,
    fun t _ ↦ ⟨by dsimp only [a, b]; simp [intervalIntegral.integral_const]; ring, by
      dsimp only [a, b]
      rw [show (fun x ↦ r t x * x) = fun x ↦ Real.exp (-2 * t) * x from rfl,
        intervalIntegral.integral_const_mul, integral_id]; ring⟩⟩
  have hle : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩

/-- Time-derivative mass and $\theta_{\eta,\beta}$-moment conservation (Eq. (1.2)–(1.3)) for the
global measure-valued weak solution of Case 1 (natural selection $M = \mathrm{kimuraSelectionDrift}
\;\eta\;\beta$, including pure drift $\eta = \beta = 0$), non-vacuous for any initial
probability measure $f_0$ supported in $[0, 1]$. -/
theorem kimura_selection_weakSolution_conservation_hasDerivAt
    (η β : ℝ) (f₀ : Measure ℝ) [IsProbabilityMeasure f₀] (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ),
      TauCeti.PDE.IsKimuraWeakSolution (TauCeti.PDE.kimuraSelectionDrift η β) f₀ f ∧
      (∀ t : ℝ, 0 ≤ t → (f t Set.univ).toReal = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂(f t) =
          ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s ↦ (f s Set.univ).toReal) 0 t) ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt (fun s ↦ ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂(f s)) 0 t) := by
  obtain ⟨f, _, _, _, hweak, _, _, hmass, hmom, _⟩ :=
    TauCeti.PDE.chalubSouza_kimura_prob η β f₀ hf₀_supp
  refine ⟨f, hweak, fun t ht ↦ by simp [hmass t ht], hmom, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simp [hmass s hs.le]
  · refine (hasDerivAt_const t
        (∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hmom s hs.le

end ClassicalConservation

/-! ### 2. Case 1: Selection-Drift Well-Posedness and Sign Counterexample -/

section CaseOne

/-- Theorem 1.2 for Case 1 (natural selection $M(x) = x(1 - x)(\eta x + \beta)$):
for any initial probability measure $f_0$ supported in $[0, 1]$, there exists an essentially unique
global measure-valued weak solution $f$ conserving mass and the $\theta_{\eta,\beta}$-moment,
decomposing into a smooth classical interior part $r(t, x)$ and monotone boundary point masses
$a(t)\,\delta_0 + b(t)\,\delta_1$ converging exponentially to $a^\infty = 1 - \int \theta\,df_0$
and $b^\infty = \int \theta\,df_0$. -/
theorem kimura_selection_wellPosed (η β : ℝ) (f₀ : Measure ℝ) [IsProbabilityMeasure f₀]
    (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      TauCeti.PDE.IsKimuraWeakSolution (TauCeti.PDE.kimuraSelectionDrift η β) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂(f t) =
          ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity
            (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t +
          TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ,
        TauCeti.PDE.IsKimuraWeakSolution (TauCeti.PDE.kimuraSelectionDrift η β) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) :=
  TauCeti.PDE.chalubSouza_kimura_prob η β f₀ hf₀_supp

/-- Theorem 1.2 for Case 1 (pure drift $M(x) = 0$): specialization to zero
selection ($\eta = \beta = 0$) where total probability and expectation $\int x\,df_t(x)$ are
conserved and the boundary weights converge exponentially to $1 - \int x\,df_0$ and
$\int x\,df_0$. -/
theorem kimura_pureDrift_wellPosed (f₀ : Measure ℝ) [IsProbabilityMeasure f₀]
    (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      TauCeti.PDE.IsKimuraWeakSolution (fun _ ↦ 0) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ x, x ∂(f t) = ∫ x, x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity
            (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ,
        TauCeti.PDE.IsKimuraWeakSolution (fun _ ↦ 0) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) :=
  TauCeti.PDE.chalubSouza_kimura_pureDrift f₀ hf₀_supp

/-- Classical smooth steady-state counterexample (under standard Lean axioms) showing the
sign error in Definition 1.1 (`\frac{M(x)}{x(x-1)}`, which gives
`TauCeti.PDE.IsKimuraWrongSignWeakSolution`):
for mutation drift `M = TauCeti.PDE.kimuraMutationDrift 1 2` ($M(x) = (1 - x) - 2x$), the smooth
probability density $f_\infty(x) = 2(1 - x)$ on $[0, 1]$ satisfies:
1. nonnegative on $[0, 1]$ and $\int_0^1 f_\infty(x)\,dx = 1$,
2. identically vanishing flux $\mathcal{J}_M f_\infty(x) = 0$ and forward operator
   $\mathcal{K}_M f_\infty(x) = 0$ everywhere on $\mathbb{R}$,
3. the probability measure $d\mu = f_\infty\,dx|_{(0,1)}$ is a genuine weak steady state and induces
   a stationary true weak solution `IsKimuraWeakSolution M μ (fun _ ↦ μ)`, yet
4. `¬ IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ)`. -/
theorem kimura_classicalSteadyState_wrongSign_counterexample :
    let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
    let fInf : ℝ → ℝ := fun x ↦ 2 * (1 - x)
    let μ : Measure ℝ :=
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (fInf x))
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ fInf x) ∧
      (∫ x in (0 : ℝ)..1, fInf x = 1) ∧
      (∀ x : ℝ, TauCeti.PDE.kimuraFlux M fInf x = 0) ∧
      (∀ x : ℝ, TauCeti.PDE.kimuraForwardOp M fInf x = 0) ∧
      IsProbabilityMeasure μ ∧
      μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      TauCeti.PDE.IsKimuraWeakSteadyState M μ ∧
      TauCeti.PDE.IsKimuraWeakSolution M μ (fun _ ↦ μ) ∧
      ¬ TauCeti.PDE.IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ) := by
  let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
  let fInf : ℝ → ℝ := fun x ↦ 2 * (1 - x)
  let μ : Measure ℝ :=
    (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (fInf x))
  have hfInf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ fInf x := fun x hx ↦ by
    dsimp only [fInf]; linarith [hx.2]
  have hfInf_cont : Continuous fInf := continuous_const.mul (continuous_const.sub continuous_id)
  have hfInf_int : ∫ x in (0 : ℝ)..1, fInf x = 1 := by
    have hd : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2) (fInf x) x :=
      fun x _ ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        exact ((h.pow 2).neg).congr_deriv (by simp [fInf])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hfInf_cont.intervalIntegrable 0 1)]
    norm_num
  have hflux : ∀ x : ℝ, TauCeti.PDE.kimuraFlux M fInf x = 0 := fun x ↦ by
    have hprod : (fun z : ℝ ↦ TauCeti.PDE.kimuraDiffCoeff z * fInf z) =
        fun z : ℝ ↦ 2 * z * (1 - z) ^ 2 := funext fun z ↦ by
      simp only [TauCeti.PDE.kimuraDiffCoeff_apply, fInf]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * z * (1 - z) ^ 2)
        (2 * (1 - x) ^ 2 - 4 * x * (1 - x)) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
        ((hasDerivAt_id x).const_sub 1).pow 2
      exact (h1.mul h2).congr_deriv (by ring)
    rw [TauCeti.PDE.kimuraFlux_apply, hprod, hd.deriv]
    simp only [M, TauCeti.PDE.kimuraMutationDrift_apply, fInf]
    ring
  have hfwd : ∀ x : ℝ, TauCeti.PDE.kimuraForwardOp M fInf x = 0 := fun x ↦ by
    have h1 : ContDiff ℝ ∞
        (fun z : ℝ ↦ deriv (fun w ↦ TauCeti.PDE.kimuraDiffCoeff w * fInf w) z) := by
      have hcd : ContDiff ℝ ∞ (fun w : ℝ ↦ TauCeti.PDE.kimuraDiffCoeff w * fInf w) :=
        TauCeti.PDE.contDiff_kimuraDiffCoeff.mul
          (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact hcd.deriv' (n := ∞)
    have h2 : ContDiff ℝ ∞ (fun z : ℝ ↦ M z * fInf z) :=
      (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2).mul
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
    rw [TauCeti.PDE.kimuraForwardOp_eq_deriv_kimuraFlux
      ((h1.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x)
      ((h2.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x)]
    have hfl : TauCeti.PDE.kimuraFlux M fInf = fun _ ↦ 0 := funext hflux
    rw [hfl]
    simp
  have hf_meas : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (fInf x)) (volume.restrict (Ioo 0 1)) :=
    (ENNReal.continuous_ofReal.comp hfInf_cont).aemeasurable
  have hmass : μ Set.univ = 1 := by
    rw [show μ = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (fInf x)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        hfInf_int, ENNReal.ofReal_one]
    · exact hfInf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        hfInf_nn x (Ioo_subset_Icc_self hx)
  have hprob : IsProbabilityMeasure μ := ⟨hmass⟩
  have hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    change ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (fInf x))) (Icc 0 1)ᶜ = 0
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.inter_comm, ← Set.sdiff_eq,
      Set.sdiff_eq_empty.mpr Ioo_subset_Icc_self, measure_empty]
  have hμ_int : ∀ {g : ℝ → ℝ}, Continuous g →
      ∫ x, g x ∂μ = ∫ x in (0 : ℝ)..1, (fInf x * g x) := fun {g} hg ↦ by
    change ∫ x, g x ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (fInf x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : EqOn (fun x ↦ (ENNReal.ofReal (fInf x)).toReal • g x)
        (fun x ↦ fInf x * g x) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hfInf_nn x (Ioo_subset_Icc_self hx)), smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hsteady : TauCeti.PDE.IsKimuraWeakSteadyState M μ := by
    refine ⟨hprob, hsupp, fun φ hφ ↦ ?_⟩
    have hback_cont : Continuous (TauCeti.PDE.kimuraBackwardOp M φ) := by
      rw [show TauCeti.PDE.kimuraBackwardOp M φ = fun x ↦
          TauCeti.PDE.kimuraDiffCoeff x * deriv (deriv φ) x + M x * deriv φ x from
        funext (TauCeti.PDE.kimuraBackwardOp_apply M φ)]
      have hcd1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv' (n := 1)
      have hdd : Continuous (deriv (deriv φ)) := hcd1.continuous_deriv le_rfl
      have hd : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
      exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hdd).add
        (((TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous).mul hd)
    rw [hμ_int hback_cont]
    have hfInf_cd : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 fInf x := fun _ _ ↦
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt
    have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
      (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2).contDiffAt)
      hfInf_cd (fun _ _ ↦ hφ.contDiffAt) (hflux 0) (hflux 1)
    have h0 : ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp M fInf x * φ x = 0 := by
      simp_rw [hfwd, zero_mul, intervalIntegral.integral_zero]
    rw [show M = TauCeti.PDE.kimuraMutationDrift 1 2 from rfl] at h0
    dsimp only [fInf] at h0 hibp ⊢
    rw [h0] at hibp
    exact neg_eq_zero.mp hibp.symm
  have hweak : TauCeti.PDE.IsKimuraWeakSolution M μ (fun _ ↦ μ) := hsteady.isKimuraWeakSolution
  have hnot_wrong : ¬ TauCeti.PDE.IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ) := by
    intro hws
    let bTime : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let bSpace : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ bTime p.1 * (bSpace p.2 * p.2 ^ 2)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (bTime.contDiff.comp contDiff_fst).mul
        ((bSpace.contDiff.comp contDiff_snd).mul (contDiff_snd.pow 2))
    have hφ_supp : HasCompactSupport φ := by
      have hψ_supp : HasCompactSupport (fun x : ℝ ↦ bSpace x * x ^ 2) :=
        bSpace.hasCompactSupport.mul_right
      refine HasCompactSupport.of_support_subset_isCompact
        (bTime.hasCompactSupport.isCompact.prod hψ_supp.isCompact) fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      exact ⟨subset_tsupport (bTime : ℝ → ℝ) fun h0 ↦ hp (by simp [φ, h0]),
        subset_tsupport (fun x : ℝ ↦ bSpace x * x ^ 2) fun h0 ↦ hp (by simp [φ, h0])⟩
    have hbSpace_one : ∀ x ∈ Icc (0 : ℝ) 1, (bSpace : ℝ → ℝ) =ᶠ[𝓝 x] 1 := fun x hx ↦ by
      refine bSpace.eventuallyEq_one_of_mem_ball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 : ℝ) < x - 1 / 2 ∧ x - 1 / 2 < 1
      constructor <;> linarith [hx.1, hx.2]
    have hweak_id := hweak.weak_eq hφ_cd hφ_supp
    have hwrong_id := hws.weak_eq hφ_cd hφ_supp
    have hae_μ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hsupp
    have hwrong_int_eq_zero :
        ∫ t in Ici (0 : ℝ), ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
          0 := by
      have hweak_zero :
          ∫ t in Ici (0 : ℝ), ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 := by
        have hpt : ∀ t : ℝ, ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 :=
          fun t ↦ hsteady.integral_kimuraBackwardOp
            ((hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
              (contDiff_const.prodMk contDiff_id))
        simp_rw [hpt, integral_zero]
      linarith
    have h2M : ∀ t : ℝ,
        ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
          -4 * bTime t * ∫ x in (0 : ℝ)..1, (fInf x * (x * M x)) := fun t ↦ by
      have hback0 : ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 :=
        hsteady.integral_kimuraBackwardOp
          ((hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
            (contDiff_const.prodMk contDiff_id))
      have hdiff_pt : ∀ᵐ x ∂μ,
          TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x =
            TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x -
              4 * bTime t * (x * M x) := by
        filter_upwards [hae_μ] with x hx
        have hloc : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] fun y ↦ bTime t * y ^ 2 := by
          filter_upwards [hbSpace_one x hx] with y hy
          have hy1 : bSpace y = 1 := hy
          simp [φ, hy1]
        have hd1 : deriv (fun y ↦ φ (t, y)) x = 2 * bTime t * x := by
          rw [hloc.deriv_eq]
          have hd_sq : HasDerivAt (fun y : ℝ ↦ bTime t * y ^ 2) (2 * bTime t * x) x :=
            ((hasDerivAt_pow 2 x).const_mul (bTime t)).congr_deriv (by ring)
          exact hd_sq.deriv
        rw [TauCeti.PDE.kimuraWrongSignBackwardOp_apply, TauCeti.PDE.kimuraBackwardOp_apply, hd1]
        ring
      have hback_int : Integrable (TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y))) μ := by
        have hψ : ContDiff ℝ 2 (fun y ↦ φ (t, y)) :=
          (hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp (contDiff_const.prodMk contDiff_id)
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · have hdd : Continuous (deriv (deriv (fun y ↦ φ (t, y)))) :=
            (hψ.deriv' (n := 1)).continuous_deriv le_rfl
          have hd : Continuous (deriv (fun y ↦ φ (t, y))) := hψ.continuous_deriv one_le_two
          rw [TauCeti.PDE.kimuraBackwardOp_def]
          exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hdd).add
            ((TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous.mul hd)
        · refine HasCompactSupport.of_support_subset_isCompact bSpace.hasCompactSupport.isCompact
            fun x hx ↦ ?_
          by_contra hx'
          have hvan : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport (bSpace : ℝ → ℝ)).isOpen_compl.mem_nhds hx']
              with y hy
            simp [φ, image_eq_zero_of_notMem_tsupport hy]
          have hd1 : deriv (fun y ↦ φ (t, y)) x = 0 := by rw [hvan.deriv_eq]; simp
          have hd2 : deriv (deriv (fun y ↦ φ (t, y))) x = 0 := by
            have hvan' : deriv (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 :=
              hvan.eventuallyEq_nhds.mono fun _ hy ↦ by rw [hy.deriv_eq]; simp
            rw [hvan'.deriv_eq]; simp
          exact hx (by simp [TauCeti.PDE.kimuraBackwardOp_apply, hd1, hd2])
      have hM_cont : Continuous (fun x : ℝ ↦ x * M x) :=
        continuous_id.mul (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous
      have hM_int : Integrable (fun x ↦ 4 * bTime t * (x * M x)) μ := by
        obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.continuousOn
        refine Integrable.of_bound
          (continuous_const.mul hM_cont).aestronglyMeasurable
          (|4 * bTime t| * max CM 0) (hae_μ.mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hCM x hx).trans (le_max_left _ _)) (abs_nonneg _)
      rw [integral_congr_ae hdiff_pt, integral_sub hback_int hM_int, hback0, zero_sub,
        integral_const_mul, hμ_int hM_cont]
      ring
    have hM_val : ∫ x in (0 : ℝ)..1, (fInf x * (x * M x)) = -1 / 6 := by
      have hfn : (fun x : ℝ ↦ fInf x * (x * M x)) = fun x : ℝ ↦ 2 * x - 8 * x ^ 2 + 6 * x ^ 3 :=
        funext fun x ↦ by
          simp only [fInf, M, TauCeti.PDE.kimuraMutationDrift_apply]; ring
      have h_int12 : IntervalIntegrable (fun x : ℝ ↦ 2 * x - 8 * x ^ 2) volume 0 1 :=
        ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
      have h_int3 : IntervalIntegrable (fun x : ℝ ↦ 6 * x ^ 3) volume 0 1 :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
      have h_int1 : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      have h_int2 : IntervalIntegrable (fun x : ℝ ↦ 8 * x ^ 2) volume 0 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add h_int12 h_int3,
        intervalIntegral.integral_sub h_int1 h_int2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
      norm_num
    have hIci_pos : 0 < ∫ t in Ici (0 : ℝ), (bTime t : ℝ) := by
      have h_int : IntegrableOn (bTime : ℝ → ℝ) (Ici (0 : ℝ)) :=
        (bTime.continuous.integrable_of_hasCompactSupport bTime.hasCompactSupport).integrableOn
      have hle : ∫ t in Icc (0 : ℝ) 1, (bTime t : ℝ) ≤ ∫ t in Ici (0 : ℝ), (bTime t : ℝ) :=
        setIntegral_mono_set h_int (ae_of_all _ fun _ ↦ bTime.nonneg)
          (ae_of_all _ fun _ ht ↦ ht.1)
      have h1 : ∫ t in Icc (0 : ℝ) 1, (bTime t : ℝ) = 1 := by
        have hcon : ∀ t ∈ Icc (0 : ℝ) 1, (bTime t : ℝ) = 1 := fun t ht ↦
          bTime.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2)
        rw [setIntegral_congr_fun measurableSet_Icc hcon, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one]
      linarith
    have hcalc : ∫ t in Ici (0 : ℝ),
        ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
        (2 / 3 : ℝ) * ∫ t in Ici (0 : ℝ), (bTime t : ℝ) := by
      have hpt : ∀ t : ℝ,
          ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
            (2 / 3 : ℝ) * bTime t := fun t ↦ by
        rw [h2M t, hM_val]; ring
      simp_rw [hpt, integral_const_mul]
    rw [hwrong_int_eq_zero] at hcalc
    linarith
  exact ⟨hfInf_nn, hfInf_int, hflux, hfwd, hprob, hsupp, hsteady, hweak, hnot_wrong⟩

end CaseOne

/-! ### 3. Case 2: One-Way Mutation (Muller's Ratchet) -/

section CaseTwo

/-- Case 2 unique steady state (Eq. (1.7)): for $\gamma > 0$, a Borel probability
measure $\mu$ supported on $[0, 1]$ is a weak steady state for one-way mutation
$M(x) = \gamma(1 - x)$ (`TauCeti.PDE.kimuraMutationDrift γ 0`) if and only if $\mu = \delta_1$. -/
theorem kimura_oneWayMutation_weakSteadyState_iff {γ : ℝ} (hγ : 0 < γ) {μ : Measure ℝ} :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ 0) μ ↔
      μ = Measure.dirac 1 := by
  constructor
  · intro hμ
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have hsupp := hμ.compl_Icc
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hsupp
    have hx_id : ∫ x, TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ 0) id x ∂μ =
        0 := hμ.integral_kimuraBackwardOp contDiff_id
    have hfn : (fun x : ℝ ↦
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ 0) id x) =
        fun x : ℝ ↦ γ * (1 - x) := funext fun x ↦ by
      rw [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraMutationDrift_apply]
      have hd1 : deriv (id : ℝ → ℝ) x = 1 := deriv_id x
      have hd2 : deriv (deriv (id : ℝ → ℝ)) x = 0 := by
        have hid : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext deriv_id
        rw [hid]; simp
      rw [hd1, hd2]
      ring
    rw [hfn, integral_const_mul] at hx_id
    have hint_one_sub : ∫ x, (1 - x) ∂μ = 0 := (mul_eq_zero.mp hx_id).resolve_left hγ.ne'
    have hi_sub : Integrable (fun x : ℝ ↦ 1 - x) μ := by
      refine Integrable.of_bound (continuous_const.sub continuous_id).aestronglyMeasurable 1
        (hae.mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith [hx.1]
    have hae_zero : (fun x : ℝ ↦ 1 - x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hae.mono fun x hx ↦ sub_nonneg.mpr hx.2) hi_sub).mp
        hint_one_sub
    have hae_one : ∀ᵐ x ∂μ, x = 1 := hae_zero.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      linarith
    have hμ_sing : μ ({1} : Set ℝ)ᶜ = 0 :=
      ae_iff.mp (hae_one.mono fun x hx ↦ by simpa using hx)
    have hmass : μ {1} = 1 := by
      have h := measure_univ (μ := μ)
      rw [← measure_add_measure_compl (measurableSet_singleton (1 : ℝ)), hμ_sing, add_zero] at h
      exact h
    ext s hs
    by_cases h1 : (1 : ℝ) ∈ s
    · have hsub : ({1} : Set ℝ) ⊆ s := singleton_subset_iff.mpr h1
      have hs_ge : 1 ≤ μ s := hmass ▸ measure_mono hsub
      have hs_le : μ s ≤ 1 := (measure_mono (subset_univ s)).trans_eq measure_univ
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply, le_antisymm hs_le hs_ge]
    · have hsub : s ⊆ ({1} : Set ℝ)ᶜ := subset_compl_singleton_iff.mpr h1
      have hs0 : μ s = 0 := measure_mono_null hsub hμ_sing
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1, hs0]
  · rintro rfl
    have hsupp : Measure.dirac (1 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
    refine ⟨inferInstance, hsupp, fun φ _ ↦ ?_⟩
    rw [integral_dirac]
    simp [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraMutationDrift_apply]

end CaseTwo

/-! ### 4. Case 3: Two-Way Mutation Beta Steady State and Uniqueness -/

section CaseThree

private lemma deriv_beta_cutoff_product {γ μ : ℝ} (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun s : ℝ ↦ s ^ γ * (1 - s) ^ μ * deriv φ s)
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1) *
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x) x := by
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ μ) (-μ * (1 - x) ^ (μ - 1)) x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := (hasDerivAt_id x).const_sub 1
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx1_pos.ne')).comp x hsub).congr_deriv (by ring)
  have h12 : HasDerivAt (fun s : ℝ ↦ s ^ γ * (1 - s) ^ μ)
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1) * (γ * (1 - x) - μ * x)) x := by
    refine (h1.mul h2).congr_deriv ?_
    have hxpow : x ^ γ = x * x ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add hx0, Real.rpow_one]
    have h1xpow : (1 - x) ^ μ = (1 - x) * (1 - x) ^ (μ - 1) := by
      conv_lhs => rw [show μ = 1 + (μ - 1) by ring]
      rw [Real.rpow_add hx1_pos, Real.rpow_one]
    rw [hxpow, h1xpow]
    ring
  have h3 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    ((hφ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  refine (h12.mul h3).congr_deriv ?_
  have hxpow : x ^ γ = x * x ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hx0, Real.rpow_one]
  have h1xpow : (1 - x) ^ μ = (1 - x) * (1 - x) ^ (μ - 1) := by
    conv_lhs => rw [show μ = 1 + (μ - 1) by ring]
    rw [Real.rpow_add hx1_pos, Real.rpow_one]
  rw [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraDiffCoeff_apply,
    TauCeti.PDE.kimuraMutationDrift_apply, hxpow, h1xpow]
  ring

/-- Case 3 steady-state existence (Eq. (1.9)): for any $\gamma, \mu > 0$, the canonical
Beta distribution `ProbabilityTheory.betaMeasure γ μ` (whose density on $(0, 1)$ is
$B(\gamma, \mu)^{-1} x^{\gamma - 1} (1 - x)^{\mu - 1}$) is a weak steady state of the Kimura
equation with two-way mutation drift `TauCeti.PDE.kimuraMutationDrift γ μ`. -/
theorem kimura_twoWayMutation_betaMeasure_isWeakSteadyState {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ)
      (ProbabilityTheory.betaMeasure γ μ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) :=
    ProbabilityTheory.isProbabilityMeasureBeta hγ hμ
  have hsupp : ProbabilityTheory.betaMeasure γ μ (Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure γ μ)
  refine ⟨inferInstance, hsupp, fun φ hφ ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦
    x ^ (γ - 1) * (1 - x) ^ (μ - 1) *
      TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x
  let G : ℝ → ℝ := fun x ↦ x ^ γ * (1 - x) ^ μ * deriv φ x
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hγ hμ, smul_eq_mul]
  have hswap : (∫ x in Ioo (0 : ℝ) 1,
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1)) •
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x) =
      ∫ x in Ioo (0 : ℝ) 1, g x :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ rfl
  rw [hswap]
  have hg_int_Icc : IntervalIntegrable g volume 0 1 := by
    have hker : IntervalIntegrable (fun x : ℝ ↦ x ^ (γ - 1) * (1 - x) ^ (μ - 1)) volume 0 1 := by
      have hc := Complex.betaIntegral_convergent (u := γ) (v := μ) (by simpa) (by simpa)
      rw [intervalIntegrable_iff] at hc ⊢
      have hre : IntegrableOn (fun x : ℝ ↦
          ((x : ℂ) ^ ((γ : ℂ) - 1) * (1 - (x : ℂ)) ^ ((μ : ℂ) - 1)).re)
          (uIoc 0 1) volume := hc.re
      refine hre.congr_fun (fun x hx ↦ ?_) measurableSet_uIoc
      rw [uIoc_of_le zero_le_one] at hx
      dsimp only
      rw [show ((γ : ℂ) - 1) = (((γ - 1 : ℝ) : ℂ)) by push_cast; ring,
        show ((1 - (x : ℂ)) ^ ((μ : ℂ) - 1)) = (((1 - x : ℝ) : ℂ) ^ (((μ - 1 : ℝ) : ℂ))) by
          push_cast; ring,
        ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hback_cont :
        Continuous (TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ) := by
      have hd1 : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
      have hd2 : Continuous (deriv (deriv φ)) := (hφ.deriv' (n := 1)).continuous_deriv le_rfl
      rw [TauCeti.PDE.kimuraBackwardOp_def]
      exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hd2).add
        ((TauCeti.PDE.contDiff_kimuraMutationDrift γ μ (n := 0)).continuous.mul hd1)
    exact hker.mul_continuousOn hback_cont.continuousOn
  have htend : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 - ε), g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, g x)) := by
    have hg_on : IntegrableOn g [[(0 : ℝ), 1]] volume := by
      rw [uIcc_of_le zero_le_one]
      have h1 : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
        simpa [uIoc_of_le zero_le_one] using hg_int_Icc.1
      exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hg_on
    rw [uIcc_of_le zero_le_one] at hprim
    have ht1 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..(1 - ε), g x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
      have hc := (hprim.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto
      have h_sub : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝[(Icc (0 : ℝ) 1)] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hlim : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
          simpa using hlim
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact hc.comp h_sub
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, g x) (𝓝[>] 0) (𝓝 0) := by
      have hc := (hprim.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto
      rw [intervalIntegral.integral_same] at hc
      refine hc.comp (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in ε..(1 - ε), g x = (∫ x in (0 : ℝ)..(1 - ε), g x) - ∫ x in (0 : ℝ)..ε, g x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h2 : IntervalIntegrable g volume 0 ε :=
        hg_int_Icc.mono_set (by
          rw [uIcc_of_le hε.1.le, uIcc_of_le zero_le_one]
          exact fun x hx ↦ ⟨hx.1, hx.2.trans hε.2.le⟩)
      have h3 : IntervalIntegrable g volume ε (1 - ε) :=
        hg_int_Icc.mono_set (by
          rw [uIcc_of_le zero_le_one]
          intro x hx
          rcases le_or_gt ε (1 - ε) with hle | hgt
          · rw [uIcc_of_le hle] at hx
            exact ⟨by linarith [hε.1, hx.1], by linarith [hε.1, hx.2]⟩
          · rw [uIcc_of_ge hgt.le] at hx
            exact ⟨by linarith [hε.2, hx.1], by linarith [hε.2, hx.2]⟩)
      have hsum := intervalIntegral.integral_add_adjacent_intervals h2 h3
      linarith
    have hsub := ht1.sub ht0
    rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hsub
    exact hsub.congr' (hcongr.mono fun _ h ↦ h.symm)
  have hG_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∫ x in ε..(1 - ε), g x = G (1 - ε) - G ε := by
    intro ε hε
    have hε_lt : ε < 1 - ε := by linarith [hε.2]
    have hsub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hε.1, hx.1], by linarith [hε.1, hx.2]⟩
    have hG_deriv : ∀ x ∈ [[ε, 1 - ε]], HasDerivAt G (g x) x := fun x hx ↦ by
      rw [uIcc_of_le hε_lt.le] at hx
      exact deriv_beta_cutoff_product φ hφ (hsub hx).1 (hsub hx).2
    have hg_eps : IntervalIntegrable g volume ε (1 - ε) :=
      hg_int_Icc.mono_set (by
        rw [uIcc_of_le hε_lt.le, uIcc_of_le zero_le_one]
        exact fun x hx ↦ ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_eps
  have hG_lim_left : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝 0) (𝓝 ((0 : ℝ) ^ γ)) :=
        (Real.continuous_rpow_const hγ.le).continuousAt.tendsto
      simpa [Real.zero_rpow hγ.ne'] using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ) (𝓝 0) (𝓝 ((1 - 0) ^ μ)) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hμ.le)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (deriv φ 0)) :=
      (hφ.continuous_deriv one_le_two).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using ((h1.mul h2).mul h3)
  have hG_lim_right : Tendsto (fun ε : ℝ ↦ G (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ γ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ γ) (𝓝 0) (𝓝 ((1 - 0) ^ γ)) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hγ.le)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - (1 - ε)) ^ μ) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun ε : ℝ ↦ (1 - (1 - ε)) ^ μ) = fun ε : ℝ ↦ ε ^ μ := funext fun ε ↦ by ring_nf
      rw [heq]
      have : Tendsto (fun ε : ℝ ↦ ε ^ μ) (𝓝 0) (𝓝 ((0 : ℝ) ^ μ)) :=
        (Real.continuous_rpow_const hμ.le).continuousAt.tendsto
      simpa [Real.zero_rpow hμ.ne'] using this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε : ℝ ↦ deriv φ (1 - ε)) (𝓝[>] 0) (𝓝 (deriv φ 1)) := by
      have : Tendsto (fun ε : ℝ ↦ deriv φ (1 - ε)) (𝓝 0) (𝓝 (deriv φ (1 - 0))) :=
        ((hφ.continuous_deriv one_le_two).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa [G] using ((h1.mul h2).mul h3)
  have hG_sub_lim : Tendsto (fun ε : ℝ ↦ G (1 - ε) - G ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hG_lim_right.sub hG_lim_left
  have htend_G : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 - ε), g x) (𝓝[>] 0) (𝓝 0) :=
    hG_sub_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (hG_eps ε hε).symm)
  rw [tendsto_nhds_unique htend htend_G, mul_zero]

/-- Monomial moment recursion satisfied by every weak steady state $\nu$ of the two-way mutation
Kimura equation with drift `TauCeti.PDE.kimuraMutationDrift γ μ`: for every $k \in \mathbb{N}$,
$$(\gamma + \mu + k) \int x^{k+1}\,d\nu(x) = (\gamma + k) \int x^k\,d\nu(x).$$ -/
theorem kimura_twoWayMutation_moment_rec {γ μ : ℝ} {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν)
    (k : ℕ) :
    (γ + μ + k) * ∫ x, x ^ (k + 1) ∂ν = (γ + k) * ∫ x, x ^ k ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hae : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hν.compl_Icc
  have hint_pow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν := fun m ↦
    Integrable.of_bound (continuous_pow m).aestronglyMeasurable 1 (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
      exact pow_le_one₀ hx.1 hx.2)
  have hback0 : ∫ x, TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ)
      (fun y : ℝ ↦ y ^ (k + 1)) x ∂ν = 0 :=
    hν.integral_kimuraBackwardOp (contDiff_id.pow (k + 1) : ContDiff ℝ 2 _)
  have hd1 : deriv (fun x : ℝ ↦ x ^ (k + 1)) = fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k) :=
    funext fun x ↦ by simp
  have hd2 : deriv (fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k)) =
      fun x : ℝ ↦ ((k + 1 : ℝ) * (k : ℝ) * x ^ (k - 1)) := funext fun x ↦ by
    rcases k with _ | k'
    · simp
    · simp; ring
  have hpt : (fun x : ℝ ↦
      TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ)
        (fun y : ℝ ↦ y ^ (k + 1)) x) =
      fun x : ℝ ↦ ((k + 1 : ℝ) * (γ + k)) * x ^ k -
        ((k + 1 : ℝ) * (γ + μ + k)) * x ^ (k + 1) := funext fun x ↦ by
    rw [TauCeti.PDE.kimuraBackwardOp_apply, hd1, hd2, TauCeti.PDE.kimuraDiffCoeff_apply,
      TauCeti.PDE.kimuraMutationDrift_apply]
    rcases k with _ | k'
    · simp; ring
    · simp only [Nat.add_one_sub_one, Nat.cast_succ]
      ring
  rw [hpt, integral_sub ((hint_pow k).const_mul _) ((hint_pow (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at hback0
  have hstep : (k + 1 : ℝ) * ((γ + μ + k) * ∫ x, x ^ (k + 1) ∂ν) =
      (k + 1 : ℝ) * ((γ + k) * ∫ x, x ^ k ∂ν) := by linarith
  exact mul_left_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0) hstep

/-- All polynomial moments of any two-way mutation weak steady state agree with those of
`ProbabilityTheory.betaMeasure γ μ` whenever $\gamma > 0$ and $\mu > 0$. -/
theorem kimura_twoWayMutation_moment_eq_betaMeasure {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν)
    (k : ℕ) :
    ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂(ProbabilityTheory.betaMeasure γ μ) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hbeta := kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) := hbeta.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : γ + μ + k ≠ 0 := by positivity
    have hrec_ν := kimura_twoWayMutation_moment_rec hν k
    have hrec_β := kimura_twoWayMutation_moment_rec hbeta k
    rw [ih, ← hrec_β] at hrec_ν
    exact mul_left_cancel₀ hpos hrec_ν

/-- Uniqueness of the Case 3 steady state (Eq. (1.9)): for any $\gamma, \mu > 0$, any
weak steady state $\nu$ of `kimuraMutationDrift γ μ` equals `ProbabilityTheory.betaMeasure γ μ`,
proved via compact-support moment determinacy
(`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`) under standard Lean axioms. -/
theorem kimura_twoWayMutation_weakSteadyState_unique {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν) :
    ν = ProbabilityTheory.betaMeasure γ μ := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hbeta := kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) := hbeta.isProbabilityMeasure
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hν.compl_Icc
    hbeta.compl_Icc (kimura_twoWayMutation_moment_eq_betaMeasure hγ hμ hν)

/-- Exact characterization of Case 3 weak steady states (Eq. (1.9)): for
$\gamma, \mu > 0$, a Borel measure $\nu$ is a weak steady state of `kimuraMutationDrift γ μ` if and
only if $\nu = \mathrm{betaMeasure}\;\gamma\;\mu$. -/
theorem kimura_twoWayMutation_weakSteadyState_iff {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ} :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν ↔
      ν = ProbabilityTheory.betaMeasure γ μ :=
  ⟨kimura_twoWayMutation_weakSteadyState_unique hγ hμ,
    fun h ↦ h ▸ kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ⟩

end CaseThree

end Papers.arxiv_2310_17117
