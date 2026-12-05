module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Papers.arxiv_2301_00701.ClosedLoopSD
public import Papers.arxiv_2301_00701.Defs
public import Papers.arxiv_2301_00701.InertialAveraging

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2301_00701.ProximalAdaptive

/-!
# Closed-Loop Damped Inertial Gradient Dynamics

Asymptotic convergence analysis of second-order damped inertial gradient systems with implicit
Hessian-driven damping and closed-loop time scaling in a real Hilbert space $H$, under the standing
assumption $(\mathcal{A})$ (`IsAdmissibleObjective`), formalized from Sections 1.2, 3.2, 3.3,
3.4(a), and 3.5 of Attouch, Boț, and Nguyen (`arXiv:2301.00701v1`), together with explicit
closed-form non-degenerate witnesses in the strictly closed-loop regime ($p > 1$) and
standing-assumption-compliant counterexamples for boundary statement discrepancies.

Combining the first-order auxiliary trajectory reduction $y(t) = x(t) + \frac{1}{\gamma}
\frac{\tau(t)}{\dot{\tau}(t)} \dot{x}(t)$ and integral averaging theory of `InertialAveraging` with
the closed-loop steepest descent time-scale lower bounds of `ClosedLoopSD`, this module establishes:

1. **Closed-loop velocity control**: exact equivalence between the second-order velocity-feedback
   inertial system and the coupled first-order steepest-descent/averaging system (showing that
   first-order solutions automatically upgrade $x$ to a twice-differentiable trajectory), value
   decay $f(x(t)) - \inf_H f = o(t^{-(1 + q - 1/p)})$ and weak trajectory convergence to a global
   minimizer when $\gamma > 1$, and $o(\ln t / t^{1 + q - 1/p})$ value decay with weak convergence
   in the limiting case $\gamma = 1$.
2. **Closed-loop gradient-norm control**: exact equivalence with the coupled first-order
   gradient-feedback system, value decay $f(x(t)) - \inf_H f = o(t^{-pq})$ and weak trajectory
   convergence to a global minimizer for all $q > 0$, $p \ge 1$, and $\gamma > 1$, the limiting
   $\gamma = 1$ specialization $o(\ln t / t^{pq})$ with weak convergence, and the $q = 2$, $p > 1$
   comparison $f(x(t)) - \inf_H f = o(t^{-2p}) = o(t^{-(3p+1)/2})$ with the Lin–Jordan rate.
3. **Closed-form $p > 1$ witnesses on $f(z) = \frac{1}{4}\|z\|^4$**: admissibility of the quartic
   norm objective on every real Hilbert space and explicit rational power-law trajectories on every
   nontrivial real Hilbert space satisfying all hypotheses of the closed-loop velocity ($p = 2$)
   and gradient ($p = 3/2$) inertial theorems globally on $[2, +\infty)$.
4. **Boundary counterexamples under standing assumptions**: non-degenerate trajectories on any
   nontrivial real Hilbert space illustrating $t_0 = 0$ vanishing of $\tau(0)$ and $\dot{\tau}(0)$
   for the closed-loop time scale and the $k = 0, 1$ index boundary for the discrete extrapolation
   and relaxation ratios.

## Main declarations

- First-order equivalence and velocity-controlled inertial dynamics:
  `Papers.arxiv_2301_00701.firstOrder_auxTraj_eq_iff`,
  `Papers.arxiv_2301_00701.closedLoopInertialVel_iff_firstOrder`,
  `Papers.arxiv_2301_00701.closedLoopInertialVel_iff_firstOrder_of_hasDerivWithinAt`,
  `Papers.arxiv_2301_00701.closedLoopInertialVel_convergence`,
  `Papers.arxiv_2301_00701.closedLoopInertialVel_gamma_one_convergence`.
- Gradient-controlled inertial dynamics and Lin–Jordan rate comparison:
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_iff_firstOrder`,
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_iff_firstOrder_of_hasDerivWithinAt`,
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_convergence`,
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_gamma_one_convergence`,
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_q2_strictly_faster_than_linJordan`.
- Quartic norm objective and strictly closed-loop ($p > 1$) global witnesses:
  `Papers.arxiv_2301_00701.hasGradientAt_quartic_norm`,
  `Papers.arxiv_2301_00701.gradient_quartic_norm`,
  `Papers.arxiv_2301_00701.minimizers_quartic_norm`,
  `Papers.arxiv_2301_00701.iInf_quartic_norm`,
  `Papers.arxiv_2301_00701.isAdmissibleObjective_quartic_norm`,
  `Papers.arxiv_2301_00701.closedLoopInertialVel_quartic_witness`,
  `Papers.arxiv_2301_00701.closedLoopInertialGrad_quartic_witness`.
- Standing-assumption-compliant boundary counterexamples:
  `Papers.arxiv_2301_00701.erratum_timeScale_at_t0_zero`,
  `Papers.arxiv_2301_00701.erratum_proxInertial_extrapolation_at_k_one`.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- `\label{change var2540vv-intro}`, `\label{SD_rescale_1200bb2}`:
  `firstOrder_auxTraj_eq_iff`, `closedLoopInertialVel_iff_firstOrder`,
  `closedLoopInertialVel_iff_firstOrder_of_hasDerivWithinAt`, `closedLoopInertialVel_convergence`.
- `\label{thm:inertial_grad}`, `\label{SD_rescale_1200bb22}`:
  `closedLoopInertialGrad_iff_firstOrder`,
  `closedLoopInertialGrad_iff_firstOrder_of_hasDerivWithinAt`,
  `closedLoopInertialGrad_convergence`.
- Section 3.4(a) (comparison with `\label{ds:LJ}` / `\label{ds:LJ:fi_bb}` at $q = 2$):
  `closedLoopInertialGrad_q2_strictly_faster_than_linJordan`.
- `\label{SD_rescale_1200bb2_c}`, `\label{SD_rescale_1200bb2_d}`:
  `closedLoopInertialVel_gamma_one_convergence`, `closedLoopInertialGrad_gamma_one_convergence`.

## Formalization Notes

- In Section 2.1 (`\label{defi lambda-vel_b_general}` and `\label{time-scale-1}`), the source
  preprint allows $t_0 \ge 0$ while stating $\tau : [t_0, +\infty) \to \mathbb{R}_{++}$ and
  $\dot{\tau}(t) > 0$ for all $t \ge t_0$. At $t_0 = 0$ with $q = 2$, $p = 1$, $\lambda \equiv 1$,
  one has $\tau(0) = 0$ and right-hand derivative $0$ (`erratum_timeScale_at_t0_zero`); all
  closed-loop inertial theorems in Sections 3.2–3.5 accordingly assume $0 < t_0$.
- In Section 5.1 (lines 1989–1993), the source preprint writes
  $\frac{\tau_k}{\lambda_{k-1}} > 1$ and $\theta_k = \frac{\lambda_k}{\tau_{k+1}} \in ]0, 1[$
  without excluding the initial indices. With the initialization $\tau_0 = 0$, $\tau_1 = \lambda_0$,
  one has $\frac{\tau_1}{\lambda_0} = 1$ at $k = 1$ and $\theta_0 = \frac{\lambda_0}{\tau_1} = 1$
  at $k = 0$, while strict inequalities hold for all $k \ge 2$ and $k \ge 1$ respectively
  (`erratum_proxInertial_extrapolation_at_k_one`).
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### Private analytic and algebraic helpers for closed-loop inertial systems -/

section Helpers

private lemma closedLoop_deriv_eq {t₀ q : ℝ} {lam τ τ' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    τ' t = (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q) := by
  have h1 := (hτ_deriv t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have h2 := hτ_cl.derivWithin_eq ht₀ hq ht
  exact h1.symm.trans h2

private lemma closedLoop_deriv_pos {t₀ q : ℝ} {lam τ τ' : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    0 < τ' t := by
  rw [closedLoop_deriv_eq ht₀ hq hτ_cl hτ_deriv ht]
  exact hτ_cl.deriv_timeScale_pos ht₀ hq ht

private lemma tendsto_and_isBigO_inv_of_tau_lower_bound {t₀ θ C₁ : ℝ} {τ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hθ : 0 < θ) (hC₁ : 0 < C₁)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ_lb : ∀ t ≥ t₀, C₁ * (t - t₀) ^ θ ≤ τ t) :
    Tendsto τ atTop atTop ∧
      (fun t ↦ (τ t)⁻¹) =O[atTop] (fun t ↦ (t ^ θ)⁻¹) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hrpow : Tendsto (fun t : ℝ ↦ C₁ * (t - t₀) ^ θ) atTop atTop :=
    Tendsto.const_mul_atTop hC₁ ((tendsto_rpow_atTop hθ).comp hsub)
  have hτ_div : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hrpow
    filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
    exact hτ_lb t ht
  set c : ℝ := C₁ / (2 : ℝ) ^ θ
  have hc_pos : 0 < c := div_pos hC₁ (Real.rpow_pos_of_pos (by norm_num) θ)
  refine ⟨hτ_div, IsBigO.of_bound c⁻¹ ?_⟩
  filter_upwards [Filter.Ici_mem_atTop (2 * t₀)] with t ht
  have ht2 : 2 * t₀ ≤ t := ht
  have ht_ge : t₀ ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t / 2 := by linarith
  have h1 : (t / 2) ^ θ ≤ (t - t₀) ^ θ :=
    Real.rpow_le_rpow ht2_pos.le (by linarith) hθ.le
  rw [Real.div_rpow ht_pos.le (by norm_num) θ] at h1
  have hlow : c * t ^ θ ≤ τ t := by
    calc c * t ^ θ = C₁ * (t ^ θ / (2 : ℝ) ^ θ) := by dsimp only [c]; ring
      _ ≤ C₁ * (t - t₀) ^ θ := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ ≤ τ t := hτ_lb t ht_ge
  have hτ_pos_t : 0 < τ t := hτ_pos t ht_ge
  have hpow_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos_t.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le), ← mul_inv]
  exact (inv_le_inv₀ hτ_pos_t (mul_pos hc_pos hpow_pos)).mpr hlow

end Helpers

section FirstOrderAlgebraic

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Algebraic equivalence between the first-order averaging ODE
$\dot{x}(t) + \gamma \frac{\dot{\tau}(t)}{\tau(t)} x(t) -
\gamma \frac{\dot{\tau}(t)}{\tau(t)} y(t) = 0$ and the auxiliary trajectory relation
$y(t) = x(t) + \frac{1}{\gamma}\frac{\tau(t)}{\dot{\tau}(t)}\dot{x}(t)$ on $[t_0, +\infty)$ when
$\gamma > 0$, $\tau > 0$, and $\dot{\tau} > 0$. -/
theorem firstOrder_auxTraj_eq_iff {t₀ γ : ℝ} {τ τ' : ℝ → ℝ} {x x' y : ℝ → H}
    (hγ : 0 < γ) (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t) :
    (∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0) ↔
      ∀ t ≥ t₀, y t = inertialAuxTraj γ τ τ' x x' t := by
  refine forall₂_congr fun t ht ↦ ?_
  have hτt : τ t ≠ 0 := (hτ_pos t ht).ne'
  have hτ't : τ' t ≠ 0 := (hτ'_pos t ht).ne'
  rw [inertialAuxTraj_def]
  constructor
  · intro h
    have hsmul : (γ * (τ' t / τ t)) • y t = x' t + (γ * (τ' t / τ t)) • x t :=
      (sub_eq_zero.mp h).symm
    have hscaled := congrArg (fun v : H ↦ ((1 / γ) * (τ t / τ' t)) • v) hsmul
    simp only [smul_add, smul_smul] at hscaled
    have hc1 : (1 / γ) * (τ t / τ' t) * (γ * (τ' t / τ t)) = 1 := by
      field_simp [hγ.ne', hτt, hτ't]
    simp only [hc1, one_smul] at hscaled
    rw [add_comm] at hscaled
    exact hscaled
  · intro hy
    rw [hy, smul_add, smul_smul]
    have hc2 : (γ * (τ' t / τ t)) * ((1 / γ) * (τ t / τ' t)) = 1 := by
      field_simp [hγ.ne', hτt, hτ't]
    rw [hc2, one_smul]
    abel

end FirstOrderAlgebraic

section AuxTrajUpgrade

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_isInertialTimeScaled_of_firstOrder {f : H → ℝ} {γ t₀ : ℝ}
    {τ τ' τ'' : ℝ → ℝ} {x x' : ℝ → H}
    (hγ : 0 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hy : IsRescaledSteepestDescent f τ' t₀ (inertialAuxTraj γ τ τ' x x')) :
    ∃ x'', IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' := by
  let y : ℝ → H := inertialAuxTraj γ τ τ' x x'
  have hx'_eq : ∀ u ∈ Set.Ici t₀, x' u = (γ * (τ' u / τ u)) • (y u - x u) := by
    intro u hu
    have hτu : τ u ≠ 0 := (hτ_pos u hu).ne'
    have hτ'u : τ' u ≠ 0 := (hτ'_pos u hu).ne'
    have hsub : y u - x u = ((1 / γ) * (τ u / τ' u)) • x' u := by
      dsimp only [y]
      rw [inertialAuxTraj_def, add_sub_cancel_left]
    rw [hsub, smul_smul]
    have hc : (γ * (τ' u / τ u)) * ((1 / γ) * (τ u / τ' u)) = 1 := by
      field_simp [hγ.ne', hτu, hτ'u]
    rw [hc, one_smul]
  let x'' : ℝ → H := fun t ↦
    (γ * (τ' t / τ t)) • (-(τ' t • gradient f (y t)) - x' t) +
      (γ * ((τ'' t * τ t - τ' t * τ' t) / (τ t) ^ 2)) • (y t - x t)
  have hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t := by
    intro t ht
    have hdiv : HasDerivWithinAt (fun u ↦ τ' u / τ u)
        ((τ'' t * τ t - τ' t * τ' t) / (τ t) ^ 2) (Set.Ici t₀) t :=
      (hτ'_deriv t ht).div (hτ_deriv t ht) (hτ_pos t ht).ne'
    have hcoef' : HasDerivWithinAt (fun u ↦ γ * (τ' u / τ u))
        (γ * ((τ'' t * τ t - τ' t * τ' t) / (τ t) ^ 2)) (Set.Ici t₀) t :=
      hdiv.const_mul γ
    have hdiff : HasDerivWithinAt (fun u ↦ y u - x u)
        (-(τ' t • gradient f (y t)) - x' t) (Set.Ici t₀) t :=
      (hy.hasDerivWithinAt ht).sub (hx_deriv t ht)
    exact (hcoef'.fun_smul hdiff).congr hx'_eq (hx'_eq t ht)
  refine ⟨x'', ?_⟩
  exact (isInertialTimeScaled_iff_auxTraj hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx_deriv
    hx'_deriv).mpr fun t ht ↦ hy.hasDerivWithinAt ht

private lemma isInertialTimeScaled_iff_exists_of_hasDerivWithinAt {f : H → ℝ} {γ t₀ : ℝ}
    {τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) :
    IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' ↔
      ∃ x''₀, IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x''₀ := by
  constructor
  · exact fun hx ↦ ⟨x'', hx⟩
  · rintro ⟨x''₀, hx₀⟩
    rw [isInertialTimeScaled_iff] at hx₀ ⊢
    refine ⟨hx₀.1, hx'_deriv, fun t ht ↦ ?_⟩
    have heq : x'' t = x''₀ t := by
      have h1 := (hx'_deriv t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
      have h2 := (hx₀.2.1 t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
      exact h1.symm.trans h2
    rw [heq]
    exact hx₀.2.2 t ht

end AuxTrajUpgrade

/-! ### Section 3.2 & Section 3.5: Damped inertial system via closed-loop control of the velocity -/

section ClosedLoopInertialVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact equivalence between the second-order damped inertial system with velocity-feedback time
scaling and the coupled first-order rescaled steepest-descent and averaging system on
$[t_0, +\infty)$ for $t_0 > 0$, $q > 0$, and $\gamma > 0$, without assuming differentiability of
$\dot{x}$ on the first-order side. -/
theorem closedLoopInertialVel_iff_firstOrder {f : H → ℝ} {t₀ q p γ : ℝ} {lam τ τ' τ'' : ℝ → ℝ}
    {x x' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hγ : 0 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t) :
    let y := inertialAuxTraj γ τ τ' x x'
    ((∃ x'', IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') ∧
      ∀ t ≥ t₀,
        (lam t) ^ p * |τ' t| ^ (p - 1) *
          ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) ↔
      (IsRescaledSteepestDescent f τ' t₀ y ∧
        (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0) ∧
        ∀ t ≥ t₀, (lam t) ^ p * ‖derivWithin y (Set.Ici t₀) t‖ ^ (p - 1) = 1) := by
  dsimp only
  let y : ℝ → H := inertialAuxTraj γ τ τ' x x'
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  have hxy_true : ∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0 :=
    (firstOrder_auxTraj_eq_iff hγ hτ_pos hτ'_pos).mpr fun _ _ ↦ rfl
  constructor
  · rintro ⟨⟨x'', hx⟩, hlam⟩
    have hy : IsRescaledSteepestDescent f τ' t₀ y :=
      isRescaledSteepestDescent_iff.mpr
        (inertialAuxTraj_hasDerivWithinAt hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx)
    refine ⟨hy, fun t ht ↦ hx.hasDerivWithinAt ht, hxy_true, fun t ht ↦ ?_⟩
    rw [hy.derivWithin_eq ht, norm_neg, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg (τ' t)) (norm_nonneg _), ← mul_assoc]
    change (lam t) ^ p * |τ' t| ^ (p - 1) * ‖gradient f (inertialAuxTraj γ τ τ' x x' t)‖ ^ (p - 1) =
      1
    rw [inertialAuxTraj_def]
    exact hlam t ht
  · rintro ⟨hy, hx_deriv, -, hlam_y⟩
    refine ⟨exists_isInertialTimeScaled_of_firstOrder hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv
      hx_deriv hy, fun t ht ↦ ?_⟩
    have hnorm := hlam_y t ht
    rw [hy.derivWithin_eq ht, norm_neg, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg (τ' t)) (norm_nonneg _), ← mul_assoc] at hnorm
    change (lam t) ^ p * |τ' t| ^ (p - 1) * ‖gradient f (inertialAuxTraj γ τ τ' x x' t)‖ ^ (p - 1) =
      1 at hnorm
    rwa [inertialAuxTraj_def] at hnorm

/-- Fixed-acceleration form of `closedLoopInertialVel_iff_firstOrder` when $\dot{x}$ has derivative
$\ddot{x}$ within $[t_0, +\infty)$. -/
theorem closedLoopInertialVel_iff_firstOrder_of_hasDerivWithinAt {f : H → ℝ} {t₀ q p γ : ℝ}
    {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hγ : 0 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) :
    let y := inertialAuxTraj γ τ τ' x x'
    (IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' ∧
      ∀ t ≥ t₀,
        (lam t) ^ p * |τ' t| ^ (p - 1) *
          ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) ↔
      (IsRescaledSteepestDescent f τ' t₀ y ∧
        (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0) ∧
        ∀ t ≥ t₀, (lam t) ^ p * ‖derivWithin y (Set.Ici t₀) t‖ ^ (p - 1) = 1) := by
  dsimp only
  rw [isInertialTimeScaled_iff_exists_of_hasDerivWithinAt hx'_deriv]
  exact closedLoopInertialVel_iff_firstOrder ht₀ hq hγ hτ_cl hτ_deriv hτ'_deriv

/-- Convergence of the damped inertial gradient system with closed-loop velocity control: for an
admissible objective $f$ and parameters $t_0 > 0$, $q > 0$, $p \ge 1$, $\gamma > 1$, every solution
trajectory $x : [t_0, +\infty) \to H$ satisfies
$$f(x(t)) - \inf_H f = o\!\left(\frac{1}{t^{1 + q - 1/p}}\right)$$
as $t \to +\infty$ and converges weakly in $H$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem closedLoopInertialVel_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ q p γ : ℝ} {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p) (hγ : 1 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    (hlam_vel : ∀ t ≥ t₀,
      (lam t) ^ p * |τ' t| ^ (p - 1) *
        ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (1 + q - 1 / p))⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  obtain ⟨hy, -, -, hlam_y⟩ :=
    (closedLoopInertialVel_iff_firstOrder ht₀ hq hγ_pos hτ_cl hτ_deriv hτ'_deriv).mp
      ⟨⟨x'', hx⟩, hlam_vel⟩
  have hy_cl : IsRescaledSteepestDescent f
      (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ (inertialAuxTraj γ τ τ' x x') := by
    rw [isRescaledSteepestDescent_iff]
    intro t ht
    rw [← closedLoop_deriv_eq ht₀ hq hτ_cl hτ_deriv ht]
    exact hy.hasDerivWithinAt ht
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDVel_tau_lower_bound hf ht₀ hq hp hτ_cl hy_cl hlam_y
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hθ_pos : 0 < 1 + q - 1 / p := by
    have hdiv : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
    linarith
  obtain ⟨hτ_div, hbigO⟩ :=
    tendsto_and_isBigO_inv_of_tau_lower_bound ht₀ hθ_pos hC₁_pos hτ_pos hτ_lb
  obtain ⟨hrate, hweak⟩ :=
    inertialTimeScaled_convergence hf hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hτ_div hx
  exact ⟨hrate.trans_isBigO hbigO, hweak⟩

/-- Limiting case $\gamma = 1$ for the damped inertial system with closed-loop velocity control:
for an admissible objective $f$ and parameters $t_0 > 0$, $q > 0$, $p \ge 1$, every solution
trajectory $x : [t_0, +\infty) \to H$ satisfies
$$f(x(t)) - \inf_H f = o\!\left(\frac{\ln t}{t^{1 + q - 1/p}}\right)$$
as $t \to +\infty$ and converges weakly in $H$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem closedLoopInertialVel_gamma_one_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ q p : ℝ} {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f 1 τ τ' τ'' t₀ x x' x'')
    (hlam_vel : ∀ t ≥ t₀,
      (lam t) ^ p * |τ' t| ^ (p - 1) *
        ‖gradient f (x t + (τ t / τ' t) • x' t)‖ ^ (p - 1) = 1) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ Real.log t / t ^ (1 + q - 1 / p)) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  have hlam_vel' : ∀ t ≥ t₀,
      (lam t) ^ p * |τ' t| ^ (p - 1) *
        ‖gradient f (x t + ((1 / (1 : ℝ)) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1 := by
    intro t ht
    simpa only [div_one, one_mul] using hlam_vel t ht
  obtain ⟨hy, -, -, hlam_y⟩ :=
    (closedLoopInertialVel_iff_firstOrder ht₀ hq zero_lt_one hτ_cl hτ_deriv hτ'_deriv).mp
      ⟨⟨x'', hx⟩, hlam_vel'⟩
  have hy_cl : IsRescaledSteepestDescent f
      (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ (inertialAuxTraj 1 τ τ' x x') := by
    rw [isRescaledSteepestDescent_iff]
    intro t ht
    rw [← closedLoop_deriv_eq ht₀ hq hτ_cl hτ_deriv ht]
    exact hy.hasDerivWithinAt ht
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDVel_tau_lower_bound hf ht₀ hq hp hτ_cl hy_cl hlam_y
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hθ_pos : 0 < 1 + q - 1 / p := by
    have hdiv : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
    linarith
  obtain ⟨hτ_div, -⟩ :=
    tendsto_and_isBigO_inv_of_tau_lower_bound ht₀ hθ_pos hC₁_pos hτ_pos hτ_lb
  have hrate := inertialTimeScaled_gamma_one_poly_rate hf hθ_pos hτ_pos hτ'_pos hτ_deriv hτ'_deriv
    ⟨C₁, hC₁_pos, eventually_of_mem (Filter.Ici_mem_atTop t₀) hτ_lb⟩ hx
  have hweak := (inertialTimeScaled_gamma_one_convergence hf hτ_pos hτ'_pos hτ_deriv hτ'_deriv
    hτ_div hx).2
  exact ⟨hrate, hweak⟩

end ClosedLoopInertialVelocity

/-! ### Sections 3.3, 3.4(a), & 3.5: Damped inertial system via closed-loop gradient control -/

section ClosedLoopInertialGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact equivalence between the second-order damped inertial system with gradient-norm feedback
time scaling and the coupled first-order rescaled steepest-descent and averaging system on
$[t_0, +\infty)$ for $t_0 > 0$, $q > 0$, and $\gamma > 0$, without assuming differentiability of
$\dot{x}$ on the first-order side. -/
theorem closedLoopInertialGrad_iff_firstOrder {f : H → ℝ} {t₀ q p γ : ℝ} {lam τ τ' τ'' : ℝ → ℝ}
    {x x' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hγ : 0 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t) :
    let y := inertialAuxTraj γ τ τ' x x'
    ((∃ x'', IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'') ∧
      ∀ t ≥ t₀,
        (lam t) ^ p * ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) ↔
      (IsRescaledSteepestDescent f τ' t₀ y ∧
        (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0) ∧
        ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) := by
  dsimp only
  let y : ℝ → H := inertialAuxTraj γ τ τ' x x'
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  have hxy_true : ∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0 :=
    (firstOrder_auxTraj_eq_iff hγ hτ_pos hτ'_pos).mpr fun _ _ ↦ rfl
  constructor
  · rintro ⟨⟨x'', hx⟩, hlam⟩
    have hy : IsRescaledSteepestDescent f τ' t₀ y :=
      isRescaledSteepestDescent_iff.mpr
        (inertialAuxTraj_hasDerivWithinAt hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hx)
    refine ⟨hy, fun t ht ↦ hx.hasDerivWithinAt ht, hxy_true, fun t ht ↦ ?_⟩
    rw [inertialAuxTraj_def]
    exact hlam t ht
  · rintro ⟨hy, hx_deriv, -, hlam_y⟩
    refine ⟨exists_isInertialTimeScaled_of_firstOrder hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv
      hx_deriv hy, fun t ht ↦ ?_⟩
    have hnorm := hlam_y t ht
    rwa [inertialAuxTraj_def] at hnorm

/-- Fixed-acceleration form of `closedLoopInertialGrad_iff_firstOrder` when $\dot{x}$ has
derivative $\ddot{x}$ within $[t_0, +\infty)$. -/
theorem closedLoopInertialGrad_iff_firstOrder_of_hasDerivWithinAt {f : H → ℝ} {t₀ q p γ : ℝ}
    {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hγ : 0 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) :
    let y := inertialAuxTraj γ τ τ' x x'
    (IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'' ∧
      ∀ t ≥ t₀,
        (lam t) ^ p * ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) ↔
      (IsRescaledSteepestDescent f τ' t₀ y ∧
        (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, x' t + (γ * (τ' t / τ t)) • x t - (γ * (τ' t / τ t)) • y t = 0) ∧
        ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) := by
  dsimp only
  rw [isInertialTimeScaled_iff_exists_of_hasDerivWithinAt hx'_deriv]
  exact closedLoopInertialGrad_iff_firstOrder ht₀ hq hγ hτ_cl hτ_deriv hτ'_deriv

/-- Convergence of the damped inertial gradient system with closed-loop gradient-norm control: for
an admissible objective $f$ and parameters $t_0 > 0$, $q > 0$, $p \ge 1$, $\gamma > 1$, every
solution trajectory $x : [t_0, +\infty) \to H$ satisfies
$$f(x(t)) - \inf_H f = o\!\left(\frac{1}{t^{pq}}\right)$$
as $t \to +\infty$ and converges weakly in $H$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem closedLoopInertialGrad_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ q p γ : ℝ} {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p) (hγ : 1 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    (hlam_grad : ∀ t ≥ t₀,
      (lam t) ^ p * ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (p * q))⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  obtain ⟨hy, -, -, hlam_y⟩ :=
    (closedLoopInertialGrad_iff_firstOrder ht₀ hq hγ_pos hτ_cl hτ_deriv hτ'_deriv).mp
      ⟨⟨x'', hx⟩, hlam_grad⟩
  have hy_cl : IsRescaledSteepestDescent f
      (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ (inertialAuxTraj γ τ τ' x x') := by
    rw [isRescaledSteepestDescent_iff]
    intro t ht
    rw [← closedLoop_deriv_eq ht₀ hq hτ_cl hτ_deriv ht]
    exact hy.hasDerivWithinAt ht
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDGrad_tau_lower_bound hf ht₀ hq hp hτ_cl hy_cl hlam_y
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq
  obtain ⟨hτ_div, hbigO⟩ :=
    tendsto_and_isBigO_inv_of_tau_lower_bound ht₀ hpq_pos hC₁_pos hτ_pos hτ_lb
  obtain ⟨hrate, hweak⟩ :=
    inertialTimeScaled_convergence hf hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hτ_div hx
  exact ⟨hrate.trans_isBigO hbigO, hweak⟩

/-- Limiting case $\gamma = 1$ for the damped inertial system with closed-loop gradient-norm
control: for an admissible objective $f$ and parameters $t_0 > 0$, $q > 0$, $p \ge 1$, every
solution trajectory $x : [t_0, +\infty) \to H$ satisfies
$$f(x(t)) - \inf_H f = o\!\left(\frac{\ln t}{t^{pq}}\right)$$
as $t \to +\infty$ and converges weakly in $H$ to a global minimizer
$x^* \in \mathrm{argmin}_H f$. -/
theorem closedLoopInertialGrad_gamma_one_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ q p : ℝ} {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f 1 τ τ' τ'' t₀ x x' x'')
    (hlam_grad : ∀ t ≥ t₀,
      (lam t) ^ p * ‖gradient f (x t + (τ t / τ' t) • x' t)‖ ^ (p - 1) = 1) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ Real.log t / t ^ (p * q)) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun _ ht ↦ hτ_cl.pos ht₀ hq ht
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun _ ht ↦ closedLoop_deriv_pos ht₀ hq hτ_cl hτ_deriv ht
  have hlam_grad' : ∀ t ≥ t₀,
      (lam t) ^ p * ‖gradient f (x t + ((1 / (1 : ℝ)) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1 := by
    intro t ht
    simpa only [div_one, one_mul] using hlam_grad t ht
  obtain ⟨hy, -, -, hlam_y⟩ :=
    (closedLoopInertialGrad_iff_firstOrder ht₀ hq zero_lt_one hτ_cl hτ_deriv hτ'_deriv).mp
      ⟨⟨x'', hx⟩, hlam_grad'⟩
  have hy_cl : IsRescaledSteepestDescent f
      (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ (inertialAuxTraj 1 τ τ' x x') := by
    rw [isRescaledSteepestDescent_iff]
    intro t ht
    rw [← closedLoop_deriv_eq ht₀ hq hτ_cl hτ_deriv ht]
    exact hy.hasDerivWithinAt ht
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDGrad_tau_lower_bound hf ht₀ hq hp hτ_cl hy_cl hlam_y
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq
  obtain ⟨hτ_div, -⟩ :=
    tendsto_and_isBigO_inv_of_tau_lower_bound ht₀ hpq_pos hC₁_pos hτ_pos hτ_lb
  have hrate := inertialTimeScaled_gamma_one_poly_rate hf hpq_pos hτ_pos hτ'_pos hτ_deriv hτ'_deriv
    ⟨C₁, hC₁_pos, eventually_of_mem (Filter.Ici_mem_atTop t₀) hτ_lb⟩ hx
  have hweak := (inertialTimeScaled_gamma_one_convergence hf hτ_pos hτ'_pos hτ_deriv hτ'_deriv
    hτ_div hx).2
  exact ⟨hrate, hweak⟩

/-- Objective-value rate comparison at $q = 2$ and $p > 1$: the exponent $2p$ of closed-loop
gradient-controlled inertial dynamics strictly exceeds the Lin–Jordan exponent $(3p + 1) / 2$, and
every solution trajectory satisfies $f(x(t)) - \inf_H f = o(t^{-2p})$, hence also
$f(x(t)) - \inf_H f = o(t^{-(3p + 1)/2})$. -/
theorem closedLoopInertialGrad_q2_strictly_faster_than_linJordan
    {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ p γ : ℝ} {lam τ τ' τ'' : ℝ → ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hp : 1 < p) (hγ : 1 < γ)
    (hτ_cl : IsClosedLoopTimeScale t₀ 2 lam τ)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t)
    (hx : IsInertialTimeScaled f γ τ τ' τ'' t₀ x x' x'')
    (hlam_grad : ∀ t ≥ t₀,
      (lam t) ^ p * ‖gradient f (x t + ((1 / γ) * (τ t / τ' t)) • x' t)‖ ^ (p - 1) = 1) :
    (3 * p + 1) / 2 < 2 * p ∧
      (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (2 * p))⁻¹) ∧
      (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ ((3 * p + 1) / 2))⁻¹) := by
  have hexp_lt : (3 * p + 1) / 2 < 2 * p := by linarith
  have hconv := closedLoopInertialGrad_convergence hf ht₀ (by norm_num : (0 : ℝ) < 2) hp.le hγ
    hτ_cl hτ_deriv hτ'_deriv hx hlam_grad
  have h2p : (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (2 * p))⁻¹) := by
    simpa only [show p * (2 : ℝ) = 2 * p by ring] using hconv.1
  have hbigO : (fun t : ℝ ↦ (t ^ (2 * p))⁻¹) =O[atTop]
      (fun t : ℝ ↦ (t ^ ((3 * p + 1) / 2))⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht_pos : (0 : ℝ) < t := zero_lt_one.trans_le ht1
    have hpow_le : t ^ ((3 * p + 1) / 2) ≤ t ^ (2 * p) :=
      Real.rpow_le_rpow_of_exponent_le ht1 hexp_lt.le
    rw [one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le _))]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos ht_pos _)
      (Real.rpow_pos_of_pos ht_pos _)).mpr hpow_le
  exact ⟨hexp_lt, h2p, h2p.trans_isBigO hbigO⟩

end ClosedLoopInertialGradient

/-! ### Quartic norm objective and closed-form $p > 1$ witnesses on nontrivial Hilbert spaces -/

section QuarticWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The quartic norm functional $z \mapsto \frac{1}{4}\|z\|^4$ has gradient $\|z\|^2 z$ at every
point $z \in H$. -/
theorem hasGradientAt_quartic_norm (z : H) :
    HasGradientAt (fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) (‖z‖ ^ 2 • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hg : HasFDerivAt g (InnerProductSpace.toDual ℝ H z) z :=
    (hasGradientAt_half_norm_sq z).hasFDerivAt
  have hprod := hg.fun_mul hg
  have hfun : (fun u : H ↦ g u * g u) = fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4 := by
    ext u
    dsimp only [g]
    ring
  rw [hfun] at hprod
  convert hprod using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, g]
  ring

/-- Explicit gradient formula $\nabla(\frac{1}{4}\|\cdot\|^4)(z) = \|z\|^2 z$ on $H$. -/
theorem gradient_quartic_norm :
    gradient (fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) = fun z ↦ ‖z‖ ^ 2 • z :=
  gradient_eq hasGradientAt_quartic_norm

end QuarticWitnesses

section MinimizersQuarticNorm

variable {H : Type*} [NormedAddCommGroup H]

/-- The global minimizer set of $z \mapsto \frac{1}{4}\|z\|^4$ on $H$ is $\{0\}$. -/
theorem minimizers_quartic_norm :
    {z : H | IsMinOn (fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) Set.univ z} = {0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have h0 := hmin 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    have hpow : ‖z‖ ^ 4 ≤ 0 := by linarith
    have hsq : ‖z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg z])
  · rintro rfl y
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- The global infimum of $z \mapsto \frac{1}{4}\|z\|^4$ on $H$ is $0$. -/
theorem iInf_quartic_norm :
    (⨅ z : H, (1 / 4 : ℝ) * ‖z‖ ^ 4) = 0 := by
  refine le_antisymm ?_ (le_ciInf fun z ↦ by positivity)
  have hle := ciInf_le (f := fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
    ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩ (0 : H)
  simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    using hle

end MinimizersQuarticNorm

section QuarticAdmissibleAndTrajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The quartic norm objective $z \mapsto \frac{1}{4}\|z\|^4$ satisfies `IsAdmissibleObjective` on
every real Hilbert space $H$. -/
theorem isAdmissibleObjective_quartic_norm :
    IsAdmissibleObjective (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) := by
  rw [isAdmissibleObjective_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    have hnorm_sq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq1
    have hsq2 : (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 ≤ a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 := by
      have hdiff : a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 =
          a * b * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 := by
        linear_combination (a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2), mul_nonneg ha hb]
    have hpow4 : ‖a • x + b • y‖ ^ 4 ≤ a * ‖x‖ ^ 4 + b * ‖y‖ ^ 4 := by
      calc ‖a • x + b • y‖ ^ 4 = (‖a • x + b • y‖ ^ 2) ^ 2 := by ring
        _ ≤ (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hnorm_sq 2
        _ ≤ a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 := hsq2
        _ = a * ‖x‖ ^ 4 + b * ‖y‖ ^ 4 := by ring
    linarith
  · have heq : (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) =
        fun z : H ↦ ((1 / 2 : ℝ) * ⟪z, z⟫_ℝ) ^ 2 := by
      ext z
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).pow 2
  · rw [minimizers_quartic_norm]
    exact Set.singleton_nonempty 0
  · intro s hs
    rw [gradient_quartic_norm]
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hs
    set R : ℝ := max 0 C
    have hR_nn : 0 ≤ R := le_max_left 0 C
    let K : NNReal := ⟨3 * R ^ 2, by positivity⟩
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ ?_⟩
    simp only [dist_eq_norm]
    have huR : ‖u‖ ≤ R := (hC u hu).trans (le_max_right 0 C)
    have hwR : ‖w‖ ≤ R := (hC w hw).trans (le_max_right 0 C)
    have hsplit : ‖u‖ ^ 2 • u - ‖w‖ ^ 2 • w =
        ‖u‖ ^ 2 • (u - w) + (‖u‖ ^ 2 - ‖w‖ ^ 2) • w := by
      module
    rw [hsplit]
    have htri : ‖‖u‖ ^ 2 • (u - w) + (‖u‖ ^ 2 - ‖w‖ ^ 2) • w‖ ≤
        ‖‖u‖ ^ 2 • (u - w)‖ + ‖(‖u‖ ^ 2 - ‖w‖ ^ 2) • w‖ := norm_add_le _ _
    have hterm1 : ‖‖u‖ ^ 2 • (u - w)‖ ≤ R ^ 2 * ‖u - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) huR 2) (norm_nonneg _)
    have hterm2 : ‖(‖u‖ ^ 2 - ‖w‖ ^ 2) • w‖ ≤ 2 * R ^ 2 * ‖u - w‖ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖u‖ ^ 2 - ‖w‖ ^ 2 = (‖u‖ + ‖w‖) * (‖u‖ - ‖w‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w))]
      have habs : |‖u‖ - ‖w‖| ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
      have hsum : ‖u‖ + ‖w‖ ≤ 2 * R := by linarith
      have hprod1 : (‖u‖ + ‖w‖) * |‖u‖ - ‖w‖| ≤ (2 * R) * ‖u - w‖ :=
        mul_le_mul hsum habs (abs_nonneg _) (by positivity)
      calc (‖u‖ + ‖w‖) * |‖u‖ - ‖w‖| * ‖w‖
          ≤ ((2 * R) * ‖u - w‖) * R :=
            mul_le_mul hprod1 hwR (norm_nonneg w) (by positivity)
        _ = 2 * R ^ 2 * ‖u - w‖ := by ring
    change ‖‖u‖ ^ 2 • (u - w) + (‖u‖ ^ 2 - ‖w‖ ^ 2) • w‖ ≤ (3 * R ^ 2) * ‖u - w‖
    linarith

private lemma quartic_witness_core {v : H} (hv : ‖v‖ = 1) :
    (∀ t ≥ (2 : ℝ),
        t⁻¹ • v = inertialAuxTraj 2 (fun s ↦ s ^ 2 / 2) (fun s ↦ s)
          (fun s ↦ ((4 / 3 : ℝ) * s⁻¹) • v) (fun s ↦ (-(4 / 3 : ℝ) * (s ^ 2)⁻¹) • v) t) ∧
      IsClosedLoopTimeScale 2 1 (fun t ↦ t) (fun t ↦ t ^ 2 / 2) ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 2) t (Set.Ici 2) t) ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Ici 2) t) ∧
      IsInertialTimeScaled (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) 2
        (fun t ↦ t ^ 2 / 2) (fun t ↦ t) (fun _ ↦ 1) 2
        (fun t ↦ ((4 / 3 : ℝ) * t⁻¹) • v)
        (fun t ↦ (-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v)
        (fun t ↦ ((8 / 3 : ℝ) * (t ^ 3)⁻¹) • v) ∧
      IsRescaledSteepestDescent (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
        (fun t ↦ t) 2 (fun t ↦ t⁻¹ • v) ∧
      (∀ t ≥ (2 : ℝ),
        ‖gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (t⁻¹ • v)‖ = (t ^ 3)⁻¹) := by
  have haux : ∀ t ≥ (2 : ℝ),
      t⁻¹ • v = inertialAuxTraj 2 (fun s ↦ s ^ 2 / 2) (fun s ↦ s)
        (fun s ↦ ((4 / 3 : ℝ) * s⁻¹) • v) (fun s ↦ (-(4 / 3 : ℝ) * (s ^ 2)⁻¹) • v) t := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith
    rw [inertialAuxTraj_def, smul_smul, ← add_smul]
    congr 1
    field_simp [ht_ne]
    ring
  have hτ_cl : IsClosedLoopTimeScale 2 1 (fun t ↦ t) (fun t ↦ t ^ 2 / 2) := by
    rw [isClosedLoopTimeScale_iff]
    refine ⟨continuousOn_id, fun t ht ↦ by linarith, fun t _ ↦ ?_⟩
    have hcongr : ∫ r in (2 : ℝ)..t, r ^ (1 / (1 : ℝ)) = ∫ r in (2 : ℝ)..t, r := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [div_one, Real.rpow_one]
    have hint : ∫ r in (2 : ℝ)..t, r = t ^ 2 / 2 - (2 : ℝ) ^ 2 / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ r ^ 2 / 2) (f' := fun r : ℝ ↦ r)
        (fun r _ ↦ ?_) ((continuous_id : Continuous fun r : ℝ ↦ r).intervalIntegrable 2 t)
      have hd := (hasDerivAt_pow 2 r).div_const 2
      exact hd.congr_deriv (by ring)
    rw [hcongr, hint, Real.one_rpow, div_one, one_mul, Real.rpow_one]
    ring
  have hτ_deriv : ∀ t ≥ (2 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 2) t (Set.Ici 2) t := by
    intro t _
    exact (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).hasDerivWithinAt
  have hτ'_deriv : ∀ t ≥ (2 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Ici 2) t :=
    fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt
  have hx_deriv : ∀ t ≥ (2 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ ((4 / 3 : ℝ) * s⁻¹) • v)
      ((-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v) (Set.Ici 2) t := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s⁻¹) (-(4 / 3 : ℝ) * (t ^ 2)⁻¹) t :=
      ((hasDerivAt_inv ht_ne).const_mul (4 / 3 : ℝ)).congr_deriv (by field_simp [ht_ne])
    exact (hd.smul_const v).hasDerivWithinAt
  have hx'_deriv : ∀ t ≥ (2 : ℝ), HasDerivWithinAt
      (fun s : ℝ ↦ (-(4 / 3 : ℝ) * (s ^ 2)⁻¹) • v)
      (((8 / 3 : ℝ) * (t ^ 3)⁻¹) • v) (Set.Ici 2) t := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      hsq.fun_inv (pow_ne_zero 2 ht_ne)
    have hd : HasDerivAt (fun s : ℝ ↦ -(4 / 3 : ℝ) * (s ^ 2)⁻¹) ((8 / 3 : ℝ) * (t ^ 3)⁻¹) t :=
      (hinv2.const_mul (-(4 / 3 : ℝ))).congr_deriv (by field_simp [ht_ne]; ring)
    exact (hd.smul_const v).hasDerivWithinAt
  have hgrad_y : ∀ t ≥ (2 : ℝ),
      gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (t⁻¹ • v) = (t ^ 3)⁻¹ • v := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    rw [gradient_quartic_norm]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), hv, mul_one, smul_smul]
    congr 1
    field_simp [ht_pos.ne']
  have hy_sd : IsRescaledSteepestDescent (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
      (fun t ↦ t) 2 (fun t ↦ t⁻¹ • v) := by
    rw [isRescaledSteepestDescent_iff]
    intro t ht
    have ht_ne : t ≠ 0 := by linarith
    have hd : HasDerivWithinAt (fun s : ℝ ↦ s⁻¹ • v) ((-(t ^ 2)⁻¹) • v) (Set.Ici 2) t :=
      ((hasDerivAt_inv ht_ne).smul_const v).hasDerivWithinAt
    refine hd.congr_deriv ?_
    rw [hgrad_y t ht, smul_smul, ← neg_smul]
    congr 1
    field_simp [ht_ne]
  have hx_its : IsInertialTimeScaled (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) 2
      (fun t ↦ t ^ 2 / 2) (fun t ↦ t) (fun _ ↦ 1) 2
      (fun t ↦ ((4 / 3 : ℝ) * t⁻¹) • v)
      (fun t ↦ (-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v)
      (fun t ↦ ((8 / 3 : ℝ) * (t ^ 3)⁻¹) • v) := by
    rw [isInertialTimeScaled_iff_auxTraj (by norm_num)
      (fun t ht ↦ by positivity) (fun t ht ↦ by linarith)
      hτ_deriv hτ'_deriv hx_deriv hx'_deriv]
    intro t ht
    have hyd := hy_sd.hasDerivWithinAt ht
    refine (hyd.congr (fun u hu ↦ (haux u hu).symm) (haux t ht).symm).congr_deriv ?_
    rw [← haux t ht]
  have hnorm_grad : ∀ t ≥ (2 : ℝ),
      ‖gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (t⁻¹ • v)‖ = (t ^ 3)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    rw [hgrad_y t ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht_pos 3).le), hv,
      mul_one]
  exact ⟨haux, hτ_cl, hτ_deriv, hτ'_deriv, hx_its, hy_sd, hnorm_grad⟩

/-- Explicit non-degenerate global witness in the strictly closed-loop velocity regime
($p = 2 > 1$, $q = 1$, $\gamma = 2$, $t_0 = 2$) on any nontrivial real Hilbert space $H$: for the
quartic objective $f(z) = \frac{1}{4}\|z\|^4$ and a unit vector $v \in H$, the rational power-law
trajectories $\tau(t) = t^2 / 2$, $\lambda(t) = t$, $y(t) = t^{-1} v$, and
$x(t) = \frac{4}{3} t^{-1} v$ satisfy all hypotheses and conclusions of
`closedLoopInertialVel_convergence` with accelerated exponent $1 + q - 1/p = 3/2$. -/
theorem closedLoopInertialVel_quartic_witness [Nontrivial H] :
    let f : H → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
    let lam : ℝ → ℝ := fun t ↦ t
    let τ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let τ' : ℝ → ℝ := fun t ↦ t
    let τ'' : ℝ → ℝ := fun _ ↦ 1
    ∃ v : H, ‖v‖ = 1 ∧
      let y : ℝ → H := fun t ↦ t⁻¹ • v
      let x : ℝ → H := fun t ↦ ((4 / 3 : ℝ) * t⁻¹) • v
      let x' : ℝ → H := fun t ↦ (-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v
      let x'' : ℝ → H := fun t ↦ ((8 / 3 : ℝ) * (t ^ 3)⁻¹) • v
      IsAdmissibleObjective f ∧
      (∀ t ≥ (2 : ℝ), y t = inertialAuxTraj 2 τ τ' x x' t) ∧
      IsClosedLoopTimeScale 2 1 lam τ ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt τ (τ' t) (Set.Ici 2) t) ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt τ' (τ'' t) (Set.Ici 2) t) ∧
      IsInertialTimeScaled f 2 τ τ' τ'' 2 x x' x'' ∧
      (∀ t ≥ (2 : ℝ),
        (lam t) ^ (2 : ℝ) * |τ' t| ^ ((2 : ℝ) - 1) *
          ‖gradient f (x t + ((1 / (2 : ℝ)) * (τ t / τ' t)) • x' t)‖ ^ ((2 : ℝ) - 1) = 1) ∧
      IsRescaledSteepestDescent f τ' 2 y ∧
      (∀ t ≥ (2 : ℝ), (lam t) ^ (2 : ℝ) * ‖derivWithin y (Set.Ici 2) t‖ ^ ((2 : ℝ) - 1) = 1) ∧
      (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (3 / 2 : ℝ))⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : H := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨haux, hτ_cl, hτ_deriv, hτ'_deriv, hx_its, hy_sd, hnorm_grad⟩ := quartic_witness_core hv
  have hf : IsAdmissibleObjective (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) :=
    isAdmissibleObjective_quartic_norm
  have hlam_vel : ∀ t ≥ (2 : ℝ),
      t ^ (2 : ℝ) * |t| ^ ((2 : ℝ) - 1) *
        ‖gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
          (((4 / 3 : ℝ) * t⁻¹) • v + ((1 / (2 : ℝ)) * ((t ^ 2 / 2) / t)) •
            ((-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v))‖ ^ ((2 : ℝ) - 1) = 1 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have heq_y : ((4 / 3 : ℝ) * t⁻¹) • v + ((1 / (2 : ℝ)) * ((t ^ 2 / 2) / t)) •
        ((-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v) = t⁻¹ • v := by
      rw [← inertialAuxTraj_def 2 (fun s ↦ s ^ 2 / 2) (fun s ↦ s)
        (fun s ↦ ((4 / 3 : ℝ) * s⁻¹) • v) (fun s ↦ (-(4 / 3 : ℝ) * (s ^ 2)⁻¹) • v) t]
      exact (haux t ht).symm
    rw [heq_y, hnorm_grad t ht, abs_of_pos ht_pos, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_two, Real.rpow_one, Real.rpow_one]
    field_simp [ht_pos.ne']
  have hlam_y : ∀ t ≥ (2 : ℝ),
      t ^ (2 : ℝ) * ‖derivWithin (fun s ↦ s⁻¹ • v) (Set.Ici 2) t‖ ^ ((2 : ℝ) - 1) = 1 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    rw [hy_sd.derivWithin_eq ht, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hnorm_grad t ht, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    field_simp [ht_pos.ne']
  obtain ⟨hrate, hweak⟩ := closedLoopInertialVel_convergence hf (by norm_num : (0 : ℝ) < 2)
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
    hτ_cl hτ_deriv hτ'_deriv hx_its hlam_vel
  have hexp : (1 : ℝ) + 1 - 1 / 2 = 3 / 2 := by norm_num
  rw [hexp] at hrate
  exact ⟨v, hv, hf, haux, hτ_cl, hτ_deriv, hτ'_deriv, hx_its, hlam_vel, hy_sd, hlam_y,
    hrate, hweak⟩

/-- Explicit non-degenerate global witness in the strictly closed-loop gradient regime
($p = 3 / 2 > 1$, $q = 1$, $\gamma = 2$, $t_0 = 2$) on any nontrivial real Hilbert space $H$: for
the quartic objective $f(z) = \frac{1}{4}\|z\|^4$ and a unit vector $v \in H$, the rational
power-law trajectories $\tau(t) = t^2 / 2$, $\lambda(t) = t$, $y(t) = t^{-1} v$, and
$x(t) = \frac{4}{3} t^{-1} v$ satisfy all hypotheses and conclusions of
`closedLoopInertialGrad_convergence` with accelerated exponent $pq = 3/2$. -/
theorem closedLoopInertialGrad_quartic_witness [Nontrivial H] :
    let f : H → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
    let lam : ℝ → ℝ := fun t ↦ t
    let τ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let τ' : ℝ → ℝ := fun t ↦ t
    let τ'' : ℝ → ℝ := fun _ ↦ 1
    ∃ v : H, ‖v‖ = 1 ∧
      let y : ℝ → H := fun t ↦ t⁻¹ • v
      let x : ℝ → H := fun t ↦ ((4 / 3 : ℝ) * t⁻¹) • v
      let x' : ℝ → H := fun t ↦ (-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v
      let x'' : ℝ → H := fun t ↦ ((8 / 3 : ℝ) * (t ^ 3)⁻¹) • v
      IsAdmissibleObjective f ∧
      (∀ t ≥ (2 : ℝ), y t = inertialAuxTraj 2 τ τ' x x' t) ∧
      IsClosedLoopTimeScale 2 1 lam τ ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt τ (τ' t) (Set.Ici 2) t) ∧
      (∀ t ≥ (2 : ℝ), HasDerivWithinAt τ' (τ'' t) (Set.Ici 2) t) ∧
      IsInertialTimeScaled f 2 τ τ' τ'' 2 x x' x'' ∧
      (∀ t ≥ (2 : ℝ),
        (lam t) ^ (3 / 2 : ℝ) *
          ‖gradient f (x t + ((1 / (2 : ℝ)) * (τ t / τ' t)) • x' t)‖ ^ ((3 / 2 : ℝ) - 1) = 1) ∧
      IsRescaledSteepestDescent f τ' 2 y ∧
      (∀ t ≥ (2 : ℝ), (lam t) ^ (3 / 2 : ℝ) * ‖gradient f (y t)‖ ^ ((3 / 2 : ℝ) - 1) = 1) ∧
      (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ (3 / 2 : ℝ))⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : H := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨haux, hτ_cl, hτ_deriv, hτ'_deriv, hx_its, hy_sd, hnorm_grad⟩ := quartic_witness_core hv
  have hf : IsAdmissibleObjective (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) :=
    isAdmissibleObjective_quartic_norm
  have hlam_y : ∀ t ≥ (2 : ℝ),
      t ^ (3 / 2 : ℝ) *
        ‖gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (t⁻¹ • v)‖ ^ ((3 / 2 : ℝ) - 1) = 1 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hpow_inv : (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by
      rw [Real.rpow_neg ht_pos.le]
      norm_cast
    rw [hnorm_grad t ht, hpow_inv, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
      show (3 / 2 : ℝ) + (-3) * ((3 / 2 : ℝ) - 1) = 0 by ring, Real.rpow_zero]
  have hlam_grad : ∀ t ≥ (2 : ℝ),
      t ^ (3 / 2 : ℝ) *
        ‖gradient (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
          (((4 / 3 : ℝ) * t⁻¹) • v + ((1 / (2 : ℝ)) * ((t ^ 2 / 2) / t)) •
            ((-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v))‖ ^ ((3 / 2 : ℝ) - 1) = 1 := by
    intro t ht
    have heq_y : ((4 / 3 : ℝ) * t⁻¹) • v + ((1 / (2 : ℝ)) * ((t ^ 2 / 2) / t)) •
        ((-(4 / 3 : ℝ) * (t ^ 2)⁻¹) • v) = t⁻¹ • v := by
      rw [← inertialAuxTraj_def 2 (fun s ↦ s ^ 2 / 2) (fun s ↦ s)
        (fun s ↦ ((4 / 3 : ℝ) * s⁻¹) • v) (fun s ↦ (-(4 / 3 : ℝ) * (s ^ 2)⁻¹) • v) t]
      exact (haux t ht).symm
    rw [heq_y]
    exact hlam_y t ht
  obtain ⟨hrate, hweak⟩ := closedLoopInertialGrad_convergence hf (by norm_num : (0 : ℝ) < 2)
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) < 2)
    hτ_cl hτ_deriv hτ'_deriv hx_its hlam_grad
  have hexp : (3 / 2 : ℝ) * 1 = 3 / 2 := by norm_num
  rw [hexp] at hrate
  exact ⟨v, hv, hf, haux, hτ_cl, hτ_deriv, hτ'_deriv, hx_its, hlam_grad, hy_sd, hlam_y,
    hrate, hweak⟩

end QuarticAdmissibleAndTrajectories

/-! ### Standing-assumption-compliant counterexamples for boundary discrepancies -/

section ErrataCounterexamples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Boundary counterexample at $t_0 = 0$ on any nontrivial real Hilbert space $H$: for the
admissible objective $f(z) = \frac{1}{2}\|z\|^2$ and valid parameters $t_0 = 0 \ge 0$, $q = 2 > 0$,
$p = 1 \ge 1$, the non-stationary rescaled steepest descent trajectory $y(t) = e^{-t^2/4} y_0$
($y_0 \neq 0$) with $\lambda \equiv 1$ and $\tau(t) = t^2 / 4$ satisfies `IsClosedLoopTimeScale`,
`IsRescaledSteepestDescent`, and both velocity and gradient feedback equations on $[0, +\infty)$,
yet $\tau(0) = 0$ ($\tau(0) \notin (0, +\infty)$) and $\mathrm{derivWithin}\,\tau\,[0, +\infty)\,0
= 0$ ($\dot{\tau}(0)$ is not strictly positive). -/
theorem erratum_timeScale_at_t0_zero [Nontrivial H] :
    let f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let lam : ℝ → ℝ := fun _ ↦ 1
    let τ : ℝ → ℝ := fun t ↦ (t / 2) ^ (2 : ℝ)
    let τ' : ℝ → ℝ := fun t ↦ t / 2
    ∃ y₀ : H, y₀ ≠ 0 ∧
      let y : ℝ → H := fun t ↦ Real.exp (-(τ t)) • y₀
      IsAdmissibleObjective f ∧
      (∀ t ≥ (0 : ℝ), gradient f (y t) ≠ 0) ∧
      IsClosedLoopTimeScale 0 2 lam τ ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt τ (τ' t) (Set.Ici 0) t) ∧
      IsRescaledSteepestDescent f τ' 0 y ∧
      (∀ t ≥ (0 : ℝ), (lam t) ^ (1 : ℝ) * ‖derivWithin y (Set.Ici 0) t‖ ^ ((1 : ℝ) - 1) = 1) ∧
      (∀ t ≥ (0 : ℝ), (lam t) ^ (1 : ℝ) * ‖gradient f (y t)‖ ^ ((1 : ℝ) - 1) = 1) ∧
      τ 0 = 0 ∧
      ¬ (0 < τ 0) ∧
      derivWithin τ (Set.Ici 0) 0 = 0 ∧
      ¬ (0 < derivWithin τ (Set.Ici 0) 0) := by
  dsimp only
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  have hτ_eq : (fun t : ℝ ↦ (t / 2) ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 / 4 := by
    ext t
    rw [Real.rpow_two]
    ring
  have hτ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ (u / 2) ^ (2 : ℝ)) (t / 2) (Set.Ici 0) t := by
    intro t _
    rw [hτ_eq]
    exact (((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring)).hasDerivWithinAt
  have hτ_cl : IsClosedLoopTimeScale 0 2 (fun _ ↦ 1) (fun t ↦ (t / 2) ^ (2 : ℝ)) :=
    isClosedLoopTimeScale_openLoop le_rfl (by norm_num)
  have hy_sd : IsRescaledSteepestDescent (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (fun t ↦ t / 2) 0 (fun t ↦ Real.exp (-((t / 2) ^ (2 : ℝ))) • y₀) :=
    isRescaledSteepestDescent_half_norm_sq_exp 0 y₀ hτ_deriv
  have hgrad_ne : ∀ t ≥ (0 : ℝ),
      gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (Real.exp (-((t / 2) ^ (2 : ℝ))) • y₀) ≠ 0 := by
    intro t _
    rw [gradient_half_norm_sq, id_eq]
    exact smul_ne_zero (Real.exp_ne_zero _) hy₀
  have hτ0 : ((0 : ℝ) / 2) ^ (2 : ℝ) = 0 := by norm_num
  have hd0 : derivWithin (fun u : ℝ ↦ (u / 2) ^ (2 : ℝ)) (Set.Ici 0) 0 = 0 := by
    rw [(hτ_deriv 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    norm_num
  refine ⟨y₀, hy₀, isAdmissibleObjective_half_norm_sq, hgrad_ne, hτ_cl, hτ_deriv, hy_sd,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, hτ0, ?_, hd0, ?_⟩
  · rw [hτ0]
    exact lt_irrefl 0
  · rw [hd0]
    exact lt_irrefl 0

/-- Boundary counterexample at $k = 0, 1$ for the inertial adaptive proximal algorithm in the
strictly adaptive regime $p = 2 > 1$ on any nontrivial real Hilbert space $H$: along a genuine
non-terminating trajectory on $f(z) = \frac{1}{2}\|z\|^2$ with $\tau_0 = 0$ and
$\tau_{k+1} = \tau_k + \lambda_k$, the extrapolation ratio $\tau_k / \lambda_{k-1}$ equals $1$ at
$k = 1$ ($\neg (1 < \tau_1 / \lambda_0)$) and the relaxation weight $\theta_k = \lambda_k /
\tau_{k+1}$ equals $1$ at $k = 0$ ($\theta_0 \notin (0, 1)$), whereas $\tau_k / \lambda_{k-1} > 1$
holds for all $k \ge 2$ and $\lambda_k / \tau_{k+1} \in (0, 1)$ holds for all $k \ge 1$. -/
theorem erratum_proxInertial_extrapolation_at_k_one [Nontrivial H] :
    let f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ∃ (y_prev : H) (x y : ℕ → H) (lam τ : ℕ → ℝ),
      IsAdmissibleObjective f ∧
      y 0 ≠ y_prev ∧
      (∀ k, gradient f (y k) ≠ 0) ∧
      lam 0 = ‖y 0 - y_prev‖ ^ (-(2 - 1 : ℝ) / 2) ∧
      (∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(2 - 1 : ℝ) / 2)) ∧
      (∀ k, y (k + 1) = proxOp f (lam k) (y k)) ∧
      τ 0 = 0 ∧
      (∀ k, τ (k + 1) = τ k + lam k) ∧
      (∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1)) ∧
      τ 1 / lam 0 = 1 ∧
      ¬ (1 < τ 1 / lam 0) ∧
      lam 0 / τ 1 = 1 ∧
      lam 0 / τ 1 ∉ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k ≥ 2, 1 < τ k / lam (k - 1)) ∧
      ∀ k ≥ 1, lam k / τ (k + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  obtain ⟨hf, ⟨y_prev, x, y, lam, τ, hy0, hg, hl0, hls, hyr, hτ0, hτs, hxr, -, -, -, -⟩, -⟩ :=
    proxAdaptive_half_norm_sq_witness hy₀ (p := 2) (by norm_num)
  have hlam_pos : ∀ k, 0 < lam k :=
    proxAdaptiveVel_lam_pos hf hy0 hg hl0 hls hyr
  have hτ1 : τ 1 = lam 0 := by rw [hτs 0, hτ0, zero_add]
  have hdiv1 : τ 1 / lam 0 = 1 := by rw [hτ1, div_self (hlam_pos 0).ne']
  have hθ0 : lam 0 / τ 1 = 1 := by rw [hτ1, div_self (hlam_pos 0).ne']
  refine ⟨y_prev, x, y, lam, τ, hf, hy0, hg, hl0, hls, hyr, hτ0, hτs, hxr,
    hdiv1, by rw [hdiv1]; exact lt_irrefl 1,
    hθ0, by rw [hθ0]; exact fun h ↦ lt_irrefl 1 h.2,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hextrap := proxInertial_extrapolation_eq hlam_pos hτ0 hτs hyr hxr hm1
    simpa only [Nat.add_sub_cancel] using hextrap.2.2.1
  · have hextrap := proxInertial_extrapolation_eq hlam_pos hτ0 hτs hyr hxr hk
    exact hextrap.2.2.2

end ErrataCounterexamples

end Papers.arxiv_2301_00701
