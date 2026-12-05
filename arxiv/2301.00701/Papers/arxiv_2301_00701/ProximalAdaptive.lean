module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Papers.arxiv_2301_00701.Defs
public import Papers.arxiv_2301_00701.ProximalGeneral

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2301_00701.NonlinearGronwall
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Adaptive and Inertial Proximal Algorithms via Closed-Loop Time Scaling

Convergence rate and weak iterate convergence analysis for proximal algorithms with explicit
closed-loop adaptive step sizes and inertial averaging in real Hilbert spaces, formalized from
Sections 4.2, 4.3, and 5 of Attouch, Boț, and Nguyen (`arXiv:2301.00701v1`).

Given an admissible convex $C^1$ objective $f : H \to \mathbb{R}$ and exponent $p \ge 1$, this
module studies three discrete schemes derived by proximal-explicit temporal discretization and
discrete averaging of closed-loop steepest descent:

1. **Velocity-based adaptive proximal algorithm**:
   $\lambda_k = \|y_k - y_{k-1}\|^{-(p-1)/p}$ and $y_{k+1} = \mathrm{prox}_{\lambda_k f}(y_k)$,
   achieving cumulative time-scale growth $\tau_{k+1} \ge C_3 k^{2 - 1/p}$, value decay
   $f(y_k) - \inf_H f = o(k^{-(2 - 1/p)})$, and weak convergence of $(y_k)$ to a global minimizer.
2. **Gradient-based adaptive proximal algorithm**:
   $\lambda_k = \|\nabla f(y_k)\|^{-(p-1)/p}$ and $y_{k+1} = \mathrm{prox}_{\lambda_k f}(y_k)$,
   with $\lambda_k \to +\infty$ when $p > 1$, cumulative time-scale growth
   $\tau_{k+1} \ge C_3 k^{2 - 1/p}$, value decay $f(y_{k+1}) - \inf_H f = o(k^{-(2 - 1/p)})$, and
   weak convergence of $(y_k)$ to a global minimizer.
3. **Inertial adaptive proximal algorithm and geometric reformulation**:
   coupling the velocity-based proximal sequence with the discrete averaging step
   $x_{k+1} = (1 - \lambda_k / \tau_{k+1}) x_k + (\lambda_k / \tau_{k+1}) y_{k+1}$ yields the
   weighted average representation $x_{k+1} = \tau_{k+1}^{-1} \sum_{i=0}^k \lambda_i y_{i+1}$, an
   equivalent extrapolation-proximal-relaxation reformulation, value decay
   $f(x_k) - \inf_H f = O(k^{-(2 - 1/p)})$, and weak convergence of $(x_k)$ to a global minimizer.

## Main declarations

- Stopping optimality observation:
  `Papers.arxiv_2301_00701.proxAdaptive_isMinOn_of_gradient_eq_zero`.
- Velocity-based adaptive proximal algorithm:
  `Papers.arxiv_2301_00701.proxAdaptiveVel_lam_pos`,
  `Papers.arxiv_2301_00701.proxAdaptiveVel_step_ne`,
  `Papers.arxiv_2301_00701.proxAdaptiveVel_tau_lower_bound`,
  `Papers.arxiv_2301_00701.proxAdaptiveVel_convergence`.
- Gradient-based adaptive proximal algorithm:
  `Papers.arxiv_2301_00701.proxAdaptiveGrad_monotone_lam`,
  `Papers.arxiv_2301_00701.proxAdaptiveGrad_norm_grad_sq_le`,
  `Papers.arxiv_2301_00701.proxAdaptiveGrad_tendsto_lam_atTop`,
  `Papers.arxiv_2301_00701.proxAdaptiveGrad_tau_lower_bound`,
  `Papers.arxiv_2301_00701.proxAdaptiveGrad_convergence`.
- Inertial proximal algorithm and geometric reformulation:
  `Papers.arxiv_2301_00701.proxInertial_average_eq`,
  `Papers.arxiv_2301_00701.proxInertial_extrapolation_eq`,
  `Papers.arxiv_2301_00701.proxInertial_convergence`.
- Non-degenerate intended-domain witnesses on $f(x) = \frac{1}{2}\|x\|^2$:
  `Papers.arxiv_2301_00701.proxAdaptive_half_norm_sq_witness`,
  `Papers.arxiv_2301_00701.proxAdaptive_nontrivial_witness`.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`), Sections 4.2, 4.3, and 5:

- `\label{algo:prox-vbased}`, `\label{thm:prox-adapt-vel}`:
  `proxAdaptive_isMinOn_of_gradient_eq_zero`, `proxAdaptiveVel_lam_pos`,
  `proxAdaptiveVel_step_ne`, `proxAdaptiveVel_tau_lower_bound`, `proxAdaptiveVel_convergence`.
- `\label{algo:prox-gbased}`, and the unnumbered
  convergence theorem of Section 4.3:
  `proxAdaptiveGrad_monotone_lam`, `proxAdaptiveGrad_norm_grad_sq_le`,
  `proxAdaptiveGrad_tendsto_lam_atTop`, `proxAdaptiveGrad_tau_lower_bound`,
  `proxAdaptiveGrad_convergence`.
- `\label{algo:prox-inertial}`, and the
  extrapolation-relaxation display in Section 5.1 (lines 1989–1993):
  `proxInertial_average_eq`, `proxInertial_extrapolation_eq`, `proxInertial_convergence`.

## Formalization Notes

- At $p = 1$, the adaptive step-size formulas reduce to the constant step size $\lambda_k = 1$, so
  the expressions $\frac{2p}{p - 1}$ in the proofs of Sections 4.2 and 4.3 (and the divergence
  claim $\lim_{k \to +\infty} \lambda_k = +\infty$ in Section 4.3) apply strictly to $p > 1$,
  while the time-scale lower bound $\tau_{k+1} \ge C_3 k^{2 - 1/p}$ and convergence conclusions
  hold for all $p \ge 1$ by direct evaluation $\tau_{k+1} = k + 1 \ge k$ at $p = 1$.
- In Section 5.1 (lines 1989–1993), the source preprint writes
  $\frac{\tau_k}{\lambda_{k-1}} > 1$ alongside $\theta_k = \frac{\lambda_k}{\tau_{k+1}} \in ]0, 1[$
  (and omits a closing parenthesis in the displayed equation). At $k = 1$,
  $\tau_1 = \tau_0 + \lambda_0 = \lambda_0$ gives $\frac{\tau_1}{\lambda_0} = 1$, whereas
  $\frac{\tau_{k+1}}{\lambda_k} > 1$ and $\frac{\lambda_k}{\tau_{k+1}} \in (0, 1)$ hold for
  every $k \ge 1$ (equivalently, $\frac{\tau_k}{\lambda_{k-1}} > 1$ holds for every $k \ge 2$).
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Asymptotic and time-scale helpers -/

section Helpers

private lemma exponent_two_sub_inv_pos {p : ℝ} (hp : 1 ≤ p) : 0 < 2 - 1 / p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hdiv_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  linarith

private lemma gronwall_exponent_eq {p : ℝ} (hp : 1 < p) :
    (1 + 2 * p / (p - 1) + 1) / (1 + 2 * p / (p - 1) - 1) = 2 - 1 / p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  field_simp [hp_pos.ne', hp1_pos.ne']
  ring

private lemma tendsto_tau_atTop_of_lower_bound {τ : ℕ → ℝ} {C₃ α : ℝ}
    (hC₃ : 0 < C₃) (hα : 0 < α)
    (hbound : ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ α ≤ τ (k + 1)) :
    Tendsto τ atTop atTop := by
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun k : ℕ ↦ C₃ * (k : ℝ) ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hC₃ hpow
  have hsucc : Tendsto (fun k : ℕ ↦ τ (k + 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hmul
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hbound k hk
  refine (hsucc.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply, Nat.sub_add_cancel hk]

private lemma isBigO_inv_tau_of_lower_bound {τ : ℕ → ℝ} {C₃ α : ℝ}
    (hC₃ : 0 < C₃)
    (hbound : ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ α ≤ τ (k + 1)) :
    (fun k : ℕ ↦ (τ (k + 1))⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound C₃⁻¹ ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_pos : 0 < (k : ℝ) ^ α := Real.rpow_pos_of_pos hk_pos α
  have hprod_pos : 0 < C₃ * (k : ℝ) ^ α := mul_pos hC₃ hpow_pos
  have hτ_pos : 0 < τ (k + 1) := lt_of_lt_of_le hprod_pos (hbound k hk)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le), ← mul_inv]
  exact inv_anti₀ hprod_pos (hbound k hk)

private lemma isBigO_shift_pred_inv_rpow {α : ℝ} (hα : 0 ≤ α) :
    (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ α)⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ α) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf_le : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * (k - 1) := by omega
    have hreal : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : ((k : ℝ) / 2) ^ α ≤ ((k - 1 : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hhalf_le hα
  rw [Real.div_rpow hk_pos.le (by norm_num)] at hpow_le
  have hdiv_pos : 0 < (k : ℝ) ^ α / (2 : ℝ) ^ α :=
    div_pos (Real.rpow_pos_of_pos hk_pos α) (Real.rpow_pos_of_pos (by norm_num) α)
  have hinv_le : (((k - 1 : ℕ) : ℝ) ^ α)⁻¹ ≤ ((k : ℝ) ^ α / (2 : ℝ) ^ α)⁻¹ :=
    inv_anti₀ hdiv_pos hpow_le
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hk1_pos.le α)),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hk_pos.le α))]
  refine hinv_le.trans_eq ?_
  rw [inv_div, div_eq_mul_inv]

private lemma isLittleO_of_succ_isLittleO_inv_rpow {u : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (ho : (fun k ↦ u (k + 1)) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹)) :
    u =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) := by
  have ho_sub : (fun k : ℕ ↦ u (k - 1 + 1)) =o[atTop]
      (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ α)⁻¹) :=
    ho.comp_tendsto (tendsto_sub_atTop_nat 1)
  have hev : u =ᶠ[atTop] (fun k : ℕ ↦ u (k - 1 + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Nat.sub_add_cancel hk]
  exact (hev.trans_isLittleO ho_sub).trans_isBigO (isBigO_shift_pred_inv_rpow hα)

end Helpers

/-! ### Stopping optimality observation -/

section StoppingCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stopping criterion for the adaptive proximal algorithms: if $\nabla f(y_k) = 0$ at iteration
$k$, then $y_k$ is a global minimizer of the admissible objective $f$ on $H$. -/
theorem proxAdaptive_isMinOn_of_gradient_eq_zero {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {k : ℕ} (hgrad : gradient f (y k) = 0) :
    IsMinOn f Set.univ (y k) :=
  hf.isMinOn_iff_gradient_eq_zero.mpr hgrad

end StoppingCriterion

/-! ### Section 4.2: Velocity-based adaptive proximal algorithm -/

section VelocityAdaptive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proxAdaptiveVel_pos_and_step_ne {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    ∀ k, 0 < lam k ∧ y (k + 1) ≠ y k := by
  intro k
  induction k with
  | zero =>
    have hnorm0 : 0 < ‖y 0 - y_prev‖ := norm_sub_pos_iff.mpr hy_init
    have hlam0 : 0 < lam 0 := by
      rw [hlam_zero]
      exact Real.rpow_pos_of_pos hnorm0 _
    refine ⟨hlam0, fun heq ↦ hgrad_ne 0 ?_⟩
    exact (proxOp_eq_self_iff_gradient_eq_zero hf hlam0).mp ((hy_rec 0).symm.trans heq)
  | succ k ih =>
    have hnormk : 0 < ‖y (k + 1) - y k‖ := norm_sub_pos_iff.mpr ih.2
    have hlamk1 : 0 < lam (k + 1) := by
      rw [hlam_succ k]
      exact Real.rpow_pos_of_pos hnormk _
    refine ⟨hlamk1, fun heq ↦ hgrad_ne (k + 1) ?_⟩
    exact (proxOp_eq_self_iff_gradient_eq_zero hf hlamk1).mp ((hy_rec (k + 1)).symm.trans heq)

/-- Along a non-terminating trajectory of the velocity-based adaptive proximal algorithm, every
step size $\lambda_k$ is strictly positive. -/
theorem proxAdaptiveVel_lam_pos {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) (k : ℕ) :
    0 < lam k :=
  (proxAdaptiveVel_pos_and_step_ne hf hy_init hgrad_ne hlam_zero hlam_succ hy_rec k).1

/-- Along a non-terminating trajectory of the velocity-based adaptive proximal algorithm,
consecutive iterates satisfy $y_{k+1} \neq y_k$ at every step $k$. -/
theorem proxAdaptiveVel_step_ne {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) (k : ℕ) :
    y (k + 1) ≠ y k :=
  (proxAdaptiveVel_pos_and_step_ne hf hy_init hgrad_ne hlam_zero hlam_succ hy_rec k).2

/-- Polynomial lower bound $\tau_{k+1} \ge C_3 k^{2 - 1/p}$ ($k \ge 1$) for the cumulative time
scale of the velocity-based adaptive proximal algorithm for every $p \ge 1$. -/
theorem proxAdaptiveVel_tau_lower_bound {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {y : ℕ → H} {lam τ : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) :
    ∃ C₃ > 0, ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ (2 - 1 / p) ≤ τ (k + 1) := by
  have hboth := proxAdaptiveVel_pos_and_step_ne hf hy_init hgrad_ne hlam_zero hlam_succ hy_rec
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ (hboth k).1
  rcases hp.eq_or_lt with rfl | hp_gt
  · have hlam_one : ∀ k, lam k = 1 := by
      intro k
      cases k with
      | zero => simp only [hlam_zero, sub_self, neg_zero, zero_div, Real.rpow_zero]
      | succ k => simp only [hlam_succ k, sub_self, neg_zero, zero_div, Real.rpow_zero]
    refine ⟨1, zero_lt_one, fun k _ ↦ ?_⟩
    rw [proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1)]
    simp only [hlam_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, Nat.cast_add,
      Nat.cast_one]
    linarith
  · have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    have hvel := proxSeq_summable_vel hf hlam_pos hτ_zero hτ_succ hy_rec
    have hsum : Summable (fun k ↦ (τ k) ^ (1 : ℝ) * (lam k) ^ (-1 : ℝ) *
        (lam (k + 1)) ^ (-(2 * p / (p - 1)))) := by
      refine hvel.congr fun k ↦ ?_
      have hnorm_pos : 0 < ‖y (k + 1) - y k‖ := norm_sub_pos_iff.mpr (hboth k).2
      have hpow_eq : (lam (k + 1)) ^ (-(2 * p / (p - 1))) = ‖y (k + 1) - y k‖ ^ 2 := by
        rw [hlam_succ k, ← Real.rpow_mul hnorm_pos.le]
        have hexp : -(p - 1) / p * -(2 * p / (p - 1)) = 2 := by
          field_simp [hp_pos.ne', hp1_pos.ne']
        rw [hexp, Real.rpow_two]
      rw [Real.rpow_one, Real.rpow_neg_one, hpow_eq, div_eq_mul_inv]
    have habc : (1 : ℝ) < 1 + 2 * p / (p - 1) := by
      linarith [div_pos (mul_pos two_pos hp_pos) hp1_pos]
    obtain ⟨C₃, hC₃, hbound⟩ := lower_bound_partialSum_of_summable' hlam_pos hτ_zero hτ_succ
      zero_le_one zero_le_one (by positivity) habc hsum
    rw [gronwall_exponent_eq hp_gt] at hbound
    exact ⟨C₃, hC₃, hbound⟩

/-- Convergence of the velocity-based adaptive proximal algorithm: for any admissible objective $f$
and $p \ge 1$, the objective values satisfy $f(y_k) - \inf_H f = o(k^{-(2 - 1/p)})$ as
$k \to +\infty$, and $(y_k)$ converges weakly in $H$ to a global minimizer $y_*$ of $f$. -/
theorem proxAdaptiveVel_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    (fun k ↦ f (y k) - ⨅ z, f z) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
      (∃ yStar : H, IsMinOn f Set.univ yStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) := by
  let τ : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, lam i
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_succ : ∀ k, τ (k + 1) = τ k + lam k := fun k ↦ by simp [τ, Finset.sum_range_succ]
  have hlam_pos : ∀ k, 0 < lam k :=
    proxAdaptiveVel_lam_pos hf hy_init hgrad_ne hlam_zero hlam_succ hy_rec
  obtain ⟨C₃, hC₃, hbound⟩ := proxAdaptiveVel_tau_lower_bound hf hp hy_init hgrad_ne hlam_zero
    hlam_succ hy_rec hτ_zero hτ_succ
  have hα_pos : 0 < 2 - 1 / p := exponent_two_sub_inv_pos hp
  have hτ_div : Tendsto τ atTop atTop := tendsto_tau_atTop_of_lower_bound hC₃ hα_pos hbound
  have ho_tau := proxSeq_isLittleO_value hf hlam_pos hτ_zero hτ_succ hτ_div hy_rec
  have ho_succ := ho_tau.trans_isBigO (isBigO_inv_tau_of_lower_bound hC₃ hbound)
  refine ⟨isLittleO_of_succ_isLittleO_inv_rpow hα_pos.le ho_succ, ?_⟩
  exact proxSeq_weak_converges hf hlam_pos
    (hτ_div.congr (proxSeq_partialSum_eq hτ_zero hτ_succ)) hy_rec

end VelocityAdaptive

/-! ### Section 4.3: Gradient-based adaptive proximal algorithm -/

section GradientAdaptive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proxAdaptiveGrad_lam_pos_aux {f : H → ℝ} {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p)) (k : ℕ) :
    0 < lam k := by
  rw [hlam_def k]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (hgrad_ne k)) _

/-- Along a non-terminating trajectory of the gradient-based adaptive proximal algorithm with
$p \ge 1$, the adaptive step-size sequence $(\lambda_k)_{k \ge 0}$ is monotone nondecreasing. -/
theorem proxAdaptiveGrad_monotone_lam {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Monotone lam := by
  have hlam_pos : ∀ k, 0 < lam k := proxAdaptiveGrad_lam_pos_aux hgrad_ne hlam_def
  have hanti := proxSeq_antitone_norm_gradient hf hlam_pos hy_rec
  have hexp_nonpos : -(p - 1) / p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hp))
      (lt_of_lt_of_le zero_lt_one hp).le
  intro m n hmn
  rw [hlam_def m, hlam_def n]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (hgrad_ne n)) (hanti hmn) hexp_nonpos

/-- Consecutive squared gradient bound along a proximal sequence with monotone positive step sizes
and $L$-Lipschitz gradient on the iterate range:
$\|\nabla f(y_k)\|^2 \le (1 + L \lambda_{k+1})^2 \|\nabla f(y_{k+1})\|^2$. -/
theorem proxAdaptiveGrad_norm_grad_sq_le {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hlam_mono : Monotone lam)
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    {L : NNReal} (hLip : LipschitzOnWith L (gradient f) (Set.range y)) (k : ℕ) :
    ‖gradient f (y k)‖ ^ 2 ≤ (1 + (L : ℝ) * lam (k + 1)) ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by
  have htri : ‖gradient f (y k)‖ ≤
      ‖gradient f (y (k + 1))‖ + ‖gradient f (y (k + 1)) - gradient f (y k)‖ := by
    have hsub : gradient f (y k) =
        gradient f (y (k + 1)) - (gradient f (y (k + 1)) - gradient f (y k)) := by abel
    conv_lhs => rw [hsub]
    exact norm_sub_le _ _
  have hlip_step : ‖gradient f (y (k + 1)) - gradient f (y k)‖ ≤
      (L : ℝ) * ‖y (k + 1) - y k‖ := by
    have hdist := hLip.dist_le_mul (y (k + 1)) (Set.mem_range_self (k + 1))
      (y k) (Set.mem_range_self k)
    simpa only [dist_eq_norm] using hdist
  rw [proxSeq_norm_sub_eq hf hlam_pos hy_rec k] at hlip_step
  have hle1 : ‖gradient f (y k)‖ ≤ (1 + (L : ℝ) * lam k) * ‖gradient f (y (k + 1))‖ := by
    nlinarith [htri, hlip_step]
  have hle2 : (1 + (L : ℝ) * lam k) * ‖gradient f (y (k + 1))‖ ≤
      (1 + (L : ℝ) * lam (k + 1)) * ‖gradient f (y (k + 1))‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (hlam_mono (Nat.le_succ k)) L.coe_nonneg]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hle1.trans hle2) 2
  simpa only [mul_pow] using hsq

/-- For $p > 1$, the adaptive step sizes $\lambda_k = \|\nabla f(y_k)\|^{-(p-1)/p}$ of the
gradient-based proximal algorithm diverge to $+\infty$ as $k \to +\infty$. -/
theorem proxAdaptiveGrad_tendsto_lam_atTop {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hp : 1 < p)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Tendsto lam atTop atTop := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : ∀ k, 0 < lam k := proxAdaptiveGrad_lam_pos_aux hgrad_ne hlam_def
  have hlam_mono : Monotone lam := proxAdaptiveGrad_monotone_lam hf hp.le hgrad_ne hlam_def hy_rec
  have hgrad_sq : ∀ k, ‖gradient f (y k)‖ ^ 2 = (lam k) ^ (-(2 * p / (p - 1))) := by
    intro k
    have hg_pos : 0 < ‖gradient f (y k)‖ := norm_pos_iff.mpr (hgrad_ne k)
    rw [hlam_def k, ← Real.rpow_mul hg_pos.le]
    have hexp : -(p - 1) / p * -(2 * p / (p - 1)) = 2 := by
      field_simp [hp_pos.ne', hp1_pos.ne']
    rw [hexp, Real.rpow_two]
  have hsum : Summable (fun k ↦ lam k * (lam (k + 1)) ^ (-(2 * p / (p - 1)))) := by
    refine (proxSeq_summable_lam_norm_grad_sq hf hlam_pos hy_rec).congr fun k ↦ ?_
    rw [hgrad_sq (k + 1)]
  have htend0 := hsum.tendsto_atTop_zero
  rw [tendsto_atTop_atTop]
  intro B
  by_contra hnot
  push Not at hnot
  have hlt_B : ∀ k, lam k < B := fun k ↦ by
    obtain ⟨m, hkm, hlm⟩ := hnot k
    exact lt_of_le_of_lt (hlam_mono hkm) hlm
  have hB_pos : 0 < B := lt_trans (hlam_pos 0) (hlt_B 0)
  set c : ℝ := lam 0 * B ^ (-(2 * p / (p - 1)))
  have hc_pos : 0 < c := mul_pos (hlam_pos 0) (Real.rpow_pos_of_pos hB_pos _)
  have hc_le : ∀ k, c ≤ lam k * (lam (k + 1)) ^ (-(2 * p / (p - 1))) := fun k ↦ by
    have h1 : lam 0 ≤ lam k := hlam_mono (Nat.zero_le k)
    have h2 : B ^ (-(2 * p / (p - 1))) ≤ (lam (k + 1)) ^ (-(2 * p / (p - 1))) :=
      Real.rpow_le_rpow_of_nonpos (hlam_pos (k + 1)) (hlt_B (k + 1)).le
        (neg_nonpos.mpr (by positivity))
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hB_pos.le _) (hlam_pos k).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 c hc_pos)
  linarith [hc_le N, hN N le_rfl]

private lemma proxAdaptiveGrad_summable_gt_one {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam τ : ℕ → ℝ} {p : ℝ}
    (hp : 1 < p)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) :
    Summable (fun k ↦ (τ k) ^ (1 : ℝ) * (lam k) ^ (-(2 * p / (p - 1) - 1)) *
      (lam (k + 1)) ^ (-2 : ℝ)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : ∀ k, 0 < lam k := proxAdaptiveGrad_lam_pos_aux hgrad_ne hlam_def
  have hlam_mono : Monotone lam := proxAdaptiveGrad_monotone_lam hf hp.le hgrad_ne hlam_def hy_rec
  have hτ_nn : ∀ k, 0 ≤ τ k := τ_nonneg (fun k ↦ (hlam_pos k).le) hτ_zero hτ_succ
  obtain ⟨K, hLip⟩ := hf.lipschitzOnWith_gradient (proxSeq_bounded hf hlam_pos hy_rec)
  set L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  have hlam_top := proxAdaptiveGrad_tendsto_lam_atTop hf hp hgrad_ne hlam_def hy_rec
  have hLlam_top : Tendsto (fun k ↦ L * lam (k + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hL_pos (hlam_top.comp (tendsto_add_atTop_nat 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLlam_top.eventually_ge_atTop 1)
  have hdom : Summable (fun k ↦ (2 * L) ^ 2 * (τ k * lam k * ‖gradient f (y (k + 1))‖ ^ 2)) :=
    (proxSeq_summable_grad hf hlam_pos hτ_zero hτ_succ hy_rec).mul_left ((2 * L) ^ 2)
  have hdom_shift : Summable (fun k ↦
      (2 * L) ^ 2 * (τ (k + N) * lam (k + N) * ‖gradient f (y (k + N + 1))‖ ^ 2)) :=
    (summable_nat_add_iff N).mpr hdom
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hdom_shift
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hτ_nn (k + N)) _)
      (Real.rpow_nonneg (hlam_pos (k + N)).le _))
      (Real.rpow_nonneg (hlam_pos (k + N + 1)).le _)
  · set m := k + N
    have hmN : N ≤ m := Nat.le_add_left N k
    have h1_le : 1 ≤ L * lam (m + 1) := hN m hmN
    have hKL : 1 + (K : ℝ) * lam (m + 1) ≤ 2 * L * lam (m + 1) := by
      have hK_le : (K : ℝ) * lam (m + 1) ≤ L * lam (m + 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (hlam_pos (m + 1)).le
      linarith
    have hgrad_le := proxAdaptiveGrad_norm_grad_sq_le hf hlam_pos hlam_mono hy_rec hLip m
    have hgrad_le' : ‖gradient f (y m)‖ ^ 2 ≤
        (2 * L * lam (m + 1)) ^ 2 * ‖gradient f (y (m + 1))‖ ^ 2 := by
      have h1K_nn : 0 ≤ 1 + (K : ℝ) * lam (m + 1) :=
        add_nonneg zero_le_one (mul_nonneg K.coe_nonneg (hlam_pos (m + 1)).le)
      refine hgrad_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact pow_le_pow_left₀ h1K_nn hKL 2
    have hgrad_eq : ‖gradient f (y m)‖ ^ 2 = (lam m) ^ (-(2 * p / (p - 1))) := by
      have hg_pos : 0 < ‖gradient f (y m)‖ := norm_pos_iff.mpr (hgrad_ne m)
      rw [hlam_def m, ← Real.rpow_mul hg_pos.le]
      have hexp : -(p - 1) / p * -(2 * p / (p - 1)) = 2 := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      rw [hexp, Real.rpow_two]
    rw [hgrad_eq] at hgrad_le'
    have hmul := mul_le_mul_of_nonneg_left hgrad_le'
      (mul_nonneg (mul_nonneg (hτ_nn m) (hlam_pos m).le)
        (inv_nonneg.mpr (sq_nonneg (lam (m + 1)))))
    have hlhs : τ m * lam m * (lam (m + 1) ^ 2)⁻¹ * (lam m) ^ (-(2 * p / (p - 1))) =
        (τ m) ^ (1 : ℝ) * (lam m) ^ (-(2 * p / (p - 1) - 1)) * (lam (m + 1)) ^ (-2 : ℝ) := by
      have hcomb : (lam m) ^ (-(2 * p / (p - 1) - 1)) =
          lam m * (lam m) ^ (-(2 * p / (p - 1))) := by
        have hexp : -(2 * p / (p - 1) - 1) = 1 + -(2 * p / (p - 1)) := by ring
        rw [hexp, Real.rpow_add (hlam_pos m), Real.rpow_one]
      have hinv2 : (lam (m + 1) ^ 2)⁻¹ = (lam (m + 1)) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (hlam_pos (m + 1)).le, Real.rpow_two]
      rw [Real.rpow_one, ← hinv2, hcomb]
      ring
    have hrhs : τ m * lam m * (lam (m + 1) ^ 2)⁻¹ *
          ((2 * L * lam (m + 1)) ^ 2 * ‖gradient f (y (m + 1))‖ ^ 2) =
        (2 * L) ^ 2 * (τ m * lam m * ‖gradient f (y (m + 1))‖ ^ 2) := by
      have hsq_ne : lam (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (hlam_pos (m + 1)).ne'
      calc τ m * lam m * (lam (m + 1) ^ 2)⁻¹ *
            ((2 * L * lam (m + 1)) ^ 2 * ‖gradient f (y (m + 1))‖ ^ 2)
          = (2 * L) ^ 2 * (τ m * lam m * ‖gradient f (y (m + 1))‖ ^ 2) *
              (lam (m + 1) ^ 2 * (lam (m + 1) ^ 2)⁻¹) := by ring
        _ = (2 * L) ^ 2 * (τ m * lam m * ‖gradient f (y (m + 1))‖ ^ 2) := by
              rw [mul_inv_cancel₀ hsq_ne, mul_one]
    rwa [hlhs, hrhs] at hmul

/-- Polynomial lower bound $\tau_{k+1} \ge C_3 k^{2 - 1/p}$ ($k \ge 1$) for the cumulative time
scale of the gradient-based adaptive proximal algorithm for every $p \ge 1$. -/
theorem proxAdaptiveGrad_tau_lower_bound {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam τ : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) :
    ∃ C₃ > 0, ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ (2 - 1 / p) ≤ τ (k + 1) := by
  have hlam_pos : ∀ k, 0 < lam k := proxAdaptiveGrad_lam_pos_aux hgrad_ne hlam_def
  rcases hp.eq_or_lt with rfl | hp_gt
  · have hlam_one : ∀ k, lam k = 1 := fun k ↦ by
      simp only [hlam_def k, sub_self, neg_zero, zero_div, Real.rpow_zero]
    refine ⟨1, zero_lt_one, fun k _ ↦ ?_⟩
    rw [proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1)]
    simp only [hlam_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, Nat.cast_add,
      Nat.cast_one]
    linarith
  · have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    have hb_nn : 0 ≤ 2 * p / (p - 1) - 1 := by
      have hgt : 1 < 2 * p / (p - 1) := (one_lt_div hp1_pos).mpr (by linarith)
      linarith
    have habc : (1 : ℝ) < 2 * p / (p - 1) - 1 + 2 := by
      linarith [div_pos (mul_pos two_pos hp_pos) hp1_pos]
    have hsum := proxAdaptiveGrad_summable_gt_one hf hp_gt hgrad_ne hlam_def hy_rec hτ_zero hτ_succ
    obtain ⟨C₃, hC₃, hbound⟩ := lower_bound_partialSum_of_summable' hlam_pos hτ_zero hτ_succ
      zero_le_one hb_nn (by norm_num) habc hsum
    have hexp : (2 * p / (p - 1) - 1 + 2 + 1) / (2 * p / (p - 1) - 1 + 2 - 1) = 2 - 1 / p := by
      have h1 : 2 * p / (p - 1) - 1 + 2 = 1 + 2 * p / (p - 1) := by ring
      rw [h1, gronwall_exponent_eq hp_gt]
    rw [hexp] at hbound
    exact ⟨C₃, hC₃, hbound⟩

/-- Convergence of the gradient-based adaptive proximal algorithm: for any admissible objective $f$
and $p \ge 1$, the objective values satisfy $f(y_{k+1}) - \inf_H f = o(k^{-(2 - 1/p)})$ as
$k \to +\infty$, and $(y_k)$ converges weakly in $H$ to a global minimizer $y_*$ of $f$. -/
theorem proxAdaptiveGrad_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y : ℕ → H} {lam : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_def : ∀ k, lam k = ‖gradient f (y k)‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    (fun k ↦ f (y (k + 1)) - ⨅ z, f z) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
      (∃ yStar : H, IsMinOn f Set.univ yStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) := by
  let τ : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, lam i
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_succ : ∀ k, τ (k + 1) = τ k + lam k := fun k ↦ by simp [τ, Finset.sum_range_succ]
  have hlam_pos : ∀ k, 0 < lam k := proxAdaptiveGrad_lam_pos_aux hgrad_ne hlam_def
  obtain ⟨C₃, hC₃, hbound⟩ := proxAdaptiveGrad_tau_lower_bound hf hp hgrad_ne hlam_def hy_rec
    hτ_zero hτ_succ
  have hα_pos : 0 < 2 - 1 / p := exponent_two_sub_inv_pos hp
  have hτ_div : Tendsto τ atTop atTop := tendsto_tau_atTop_of_lower_bound hC₃ hα_pos hbound
  have ho_tau := proxSeq_isLittleO_value hf hlam_pos hτ_zero hτ_succ hτ_div hy_rec
  refine ⟨ho_tau.trans_isBigO (isBigO_inv_tau_of_lower_bound hC₃ hbound), ?_⟩
  exact proxSeq_weak_converges hf hlam_pos
    (hτ_div.congr (proxSeq_partialSum_eq hτ_zero hτ_succ)) hy_rec

end GradientAdaptive

/-! ### Section 5: Inertial adaptive proximal algorithm and geometric reformulation -/

section InertialAlgebraic

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Weighted average representation of the inertial iterates: if $\tau_0 = 0$,
$\tau_{k+1} = \tau_k + \lambda_k$ with $\lambda_k > 0$, and
$x_{k+1} = (1 - \lambda_k / \tau_{k+1}) x_k + (\lambda_k / \tau_{k+1}) y_{k+1}$, then
$x_{k+1} = \tau_{k+1}^{-1} \sum_{i=0}^k \lambda_i y_{i+1}$ for every $k \in \mathbb{N}$. -/
theorem proxInertial_average_eq {x y : ℕ → H} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hx_rec : ∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1))
    (k : ℕ) :
    x (k + 1) = (τ (k + 1))⁻¹ • ∑ i ∈ Finset.range (k + 1), lam i • y (i + 1) := by
  have hstep : ∀ j, τ (j + 1) • x (j + 1) = τ j • x j + lam j • y (j + 1) := fun j ↦ by
    have hτj1_pos : 0 < τ (j + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 j)
    have hτj1_ne : τ (j + 1) ≠ 0 := hτj1_pos.ne'
    rw [hx_rec j, smul_add, smul_smul, smul_smul]
    have hc1 : τ (j + 1) * (1 - lam j / τ (j + 1)) = τ j := by
      have hsub : τ (j + 1) * (1 - lam j / τ (j + 1)) = τ (j + 1) - lam j := by
        field_simp [hτj1_ne]
      rw [hsub, hτ_succ j]
      ring
    have hc2 : τ (j + 1) * (lam j / τ (j + 1)) = lam j := mul_div_cancel₀ (lam j) hτj1_ne
    rw [hc1, hc2]
  have htel : ∀ j, τ (j + 1) • x (j + 1) = ∑ i ∈ Finset.range (j + 1), lam i • y (i + 1) := by
    intro j
    induction j with
    | zero =>
      rw [hstep 0, hτ_zero, zero_smul, zero_add, Finset.range_one, Finset.sum_singleton]
    | succ j ih =>
      rw [hstep (j + 1), ih, ← Finset.sum_range_succ (fun i ↦ lam i • y (i + 1)) (j + 1)]
  have hτk1_pos : 0 < τ (k + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 k)
  rw [← htel k, smul_smul, inv_mul_cancel₀ hτk1_pos.ne', one_smul]

end InertialAlgebraic

section InertialGeometric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Extrapolation-proximal-relaxation reformulation of the inertial proximal algorithm: for every
$k \ge 1$, $y_k = x_{k-1} + (\tau_k / \lambda_{k-1})(x_k - x_{k-1})$,
$x_{k+1} = (1 - \lambda_k / \tau_{k+1}) x_k + (\lambda_k / \tau_{k+1}) \mathrm{prox}_{\lambda_k f}
(x_{k-1} + (\tau_k / \lambda_{k-1})(x_k - x_{k-1}))$, $\tau_{k+1} / \lambda_k > 1$, and
$\lambda_k / \tau_{k+1} \in (0, 1)$. -/
theorem proxInertial_extrapolation_eq {f : H → ℝ} {x y : ℕ → H} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hx_rec : ∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    y k = x (k - 1) + (τ k / lam (k - 1)) • (x k - x (k - 1)) ∧
      x (k + 1) = (1 - lam k / τ (k + 1)) • x k +
        (lam k / τ (k + 1)) • proxOp f (lam k)
          (x (k - 1) + (τ k / lam (k - 1)) • (x k - x (k - 1))) ∧
      1 < τ (k + 1) / lam k ∧
      (0 < lam k / τ (k + 1) ∧ lam k / τ (k + 1) < 1) := by
  have hy_eq : y k = x (k - 1) + (τ k / lam (k - 1)) • (x k - x (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : m + 1 - 1 = m := by omega
    rw [hm]
    have hτm1_pos : 0 < τ (m + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 m)
    have hlamm_ne : lam m ≠ 0 := (hlam_pos m).ne'
    have hdiff : x (m + 1) - x m = (lam m / τ (m + 1)) • (y (m + 1) - x m) := by
      rw [hx_rec m, sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, smul_smul]
    have hmul : (τ (m + 1) / lam m) * (lam m / τ (m + 1)) = 1 := by
      field_simp [hlamm_ne, hτm1_pos.ne']
    rw [hmul, one_smul, add_sub_cancel]
  have hx_eq : x (k + 1) = (1 - lam k / τ (k + 1)) • x k +
      (lam k / τ (k + 1)) • proxOp f (lam k)
        (x (k - 1) + (τ k / lam (k - 1)) • (x k - x (k - 1))) := by
    rw [hx_rec k, hy_rec k, ← hy_eq]
  have hτk_pos : 0 < τ k := τ_pos hlam_pos hτ_zero hτ_succ hk
  have hlamk_pos : 0 < lam k := hlam_pos k
  have hτk1_eq : τ (k + 1) = τ k + lam k := hτ_succ k
  have hlt : lam k < τ (k + 1) := by linarith
  have hτk1_pos : 0 < τ (k + 1) := by linarith
  exact ⟨hy_eq, hx_eq, (one_lt_div hlamk_pos).mpr hlt,
    ⟨div_pos hlamk_pos hτk1_pos, (div_lt_one hτk1_pos).mpr hlt⟩⟩

end InertialGeometric

section InertialConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proxInertial_value_le_inv_tau_mul_tsum {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {x y : ℕ → H} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hx_rec : ∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1)) :
    ∃ S ≥ 0, ∀ k, f (x (k + 1)) - ⨅ z, f z ≤ S * (τ (k + 1))⁻¹ := by
  have hsum_val := proxSeq_summable_value hf hlam_pos hy_rec
  set S : ℝ := ∑' i, lam i * (f (y (i + 1)) - ⨅ z, f z)
  have hterm_nn : ∀ i, 0 ≤ lam i * (f (y (i + 1)) - ⨅ z, f z) := fun i ↦
    mul_nonneg (hlam_pos i).le (hf.apply_sub_iInf_nonneg (y (i + 1)))
  refine ⟨S, tsum_nonneg hterm_nn, fun k ↦ ?_⟩
  have hτk1_pos : 0 < τ (k + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 k)
  have havg : x (k + 1) = ∑ i ∈ Finset.range (k + 1), (lam i / τ (k + 1)) • y (i + 1) := by
    rw [proxInertial_average_eq hlam_pos hτ_zero hτ_succ hx_rec k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, inv_mul_eq_div]
  have hw_nn : ∀ i ∈ Finset.range (k + 1), 0 ≤ lam i / τ (k + 1) := fun i _ ↦
    div_nonneg (hlam_pos i).le hτk1_pos.le
  have hw_sum : ∑ i ∈ Finset.range (k + 1), lam i / τ (k + 1) = 1 := by
    rw [← Finset.sum_div, ← proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1), div_self hτk1_pos.ne']
  have hjensen := hf.convexOn.map_sum_le hw_nn hw_sum fun i _ ↦ Set.mem_univ (y (i + 1))
  rw [← havg] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hconst_sum : ∑ i ∈ Finset.range (k + 1), (lam i / τ (k + 1)) * (⨅ z, f z) = ⨅ z, f z := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hgap_le : f (x (k + 1)) - ⨅ z, f z ≤
      (τ (k + 1))⁻¹ * ∑ i ∈ Finset.range (k + 1), lam i * (f (y (i + 1)) - ⨅ z, f z) := by
    have hdiff :
        (∑ i ∈ Finset.range (k + 1), (lam i / τ (k + 1)) * f (y (i + 1))) - ⨅ z, f z =
          (τ (k + 1))⁻¹ * ∑ i ∈ Finset.range (k + 1), lam i * (f (y (i + 1)) - ⨅ z, f z) := by
      conv_lhs => rw [← hconst_sum]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hpartial_le : ∑ i ∈ Finset.range (k + 1), lam i * (f (y (i + 1)) - ⨅ z, f z) ≤ S :=
    hsum_val.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ hterm_nn i
  calc f (x (k + 1)) - ⨅ z, f z
      ≤ (τ (k + 1))⁻¹ * ∑ i ∈ Finset.range (k + 1), lam i * (f (y (i + 1)) - ⨅ z, f z) := hgap_le
    _ ≤ (τ (k + 1))⁻¹ * S := mul_le_mul_of_nonneg_left hpartial_le (inv_nonneg.mpr hτk1_pos.le)
    _ = S * (τ (k + 1))⁻¹ := mul_comm _ _

end InertialConvergence

section InertialWeak

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma proxInertial_weak_converges_of_prox {x y : ℕ → H} {lam τ : ℕ → ℝ} {yStar : H}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hτ_div : Tendsto τ atTop atTop)
    (hx_rec : ∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1))
    (hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  have hℓ_y : Tendsto (fun i ↦ ℓ (y (i + 1))) atTop (𝓝 (ℓ yStar)) :=
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak) ℓ).comp
      (tendsto_add_atTop_nat 1)
  have hw_div : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, lam i) atTop atTop :=
    hτ_div.congr (proxSeq_partialSum_eq hτ_zero hτ_succ)
  have hcesaro := tendsto_weighted_cesaro_average (fun k ↦ (hlam_pos k).le) hw_div hℓ_y
  have hℓ_succ : Tendsto (fun k ↦ ℓ (x (k + 1))) atTop (𝓝 (ℓ yStar)) := by
    refine hcesaro.congr fun k ↦ ?_
    rw [proxInertial_average_eq hlam_pos hτ_zero hτ_succ hx_rec k, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1), div_eq_inv_mul]
  refine (hℓ_succ.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply, Nat.sub_add_cancel hk]

end InertialWeak

section InertialMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convergence of the inertial velocity-based adaptive proximal algorithm: for any admissible
objective $f$ and $p \ge 1$, the ergodic iterates $(x_k)_{k \ge 0}$ satisfy
$f(x_k) - \inf_H f = O(k^{-(2 - 1/p)})$ as $k \to +\infty$, and $(x_k)$ converges weakly in $H$ to
a global minimizer $x_*$ of $f$. -/
theorem proxInertial_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y_prev : H} {x y : ℕ → H} {lam τ : ℕ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hy_init : y 0 ≠ y_prev)
    (hgrad_ne : ∀ k, gradient f (y k) ≠ 0)
    (hlam_zero : lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p))
    (hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p))
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hx_rec : ∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1)) :
    (fun k ↦ f (x k) - ⨅ z, f z) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
      (∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hlam_pos : ∀ k, 0 < lam k :=
    proxAdaptiveVel_lam_pos hf hy_init hgrad_ne hlam_zero hlam_succ hy_rec
  obtain ⟨C₃, hC₃, hbound⟩ := proxAdaptiveVel_tau_lower_bound hf hp hy_init hgrad_ne hlam_zero
    hlam_succ hy_rec hτ_zero hτ_succ
  have hα_pos : 0 < 2 - 1 / p := exponent_two_sub_inv_pos hp
  have hτ_div : Tendsto τ atTop atTop := tendsto_tau_atTop_of_lower_bound hC₃ hα_pos hbound
  obtain ⟨S, -, hval_le⟩ :=
    proxInertial_value_le_inv_tau_mul_tsum hf hlam_pos hy_rec hτ_zero hτ_succ hx_rec
  have hO_succ : (fun k ↦ f (x (k + 1)) - ⨅ z, f z) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) := by
    have hO_tau : (fun k ↦ f (x (k + 1)) - ⨅ z, f z) =O[atTop] (fun k ↦ (τ (k + 1))⁻¹) := by
      refine Asymptotics.IsBigO.of_bound S ?_
      refine Eventually.of_forall fun k ↦ ?_
      have hτk1_pos : 0 < τ (k + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 k)
      rw [Real.norm_of_nonneg (hf.apply_sub_iInf_nonneg (x (k + 1))),
        Real.norm_of_nonneg (inv_nonneg.mpr hτk1_pos.le)]
      exact hval_le k
    exact hO_tau.trans (isBigO_inv_tau_of_lower_bound hC₃ hbound)
  have hO_sub : (fun k : ℕ ↦ f (x (k - 1 + 1)) - ⨅ z, f z) =O[atTop]
      (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ (2 - 1 / p))⁻¹) :=
    hO_succ.comp_tendsto (tendsto_sub_atTop_nat 1)
  have hev : (fun k ↦ f (x k) - ⨅ z, f z) =ᶠ[atTop]
      (fun k : ℕ ↦ f (x (k - 1 + 1)) - ⨅ z, f z) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Nat.sub_add_cancel hk]
  have hO_x : (fun k ↦ f (x k) - ⨅ z, f z) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) :=
    (hev.trans_isBigO hO_sub).trans (isBigO_shift_pred_inv_rpow hα_pos.le)
  obtain ⟨yStar, hyStar_min, hy_weak⟩ := proxSeq_weak_converges hf hlam_pos
    (hτ_div.congr (proxSeq_partialSum_eq hτ_zero hτ_succ)) hy_rec
  exact ⟨hO_x, ⟨yStar, hyStar_min,
    proxInertial_weak_converges_of_prox hlam_pos hτ_zero hτ_succ hτ_div hx_rec hy_weak⟩⟩

end InertialMain

/-! ### Non-degenerate intended-domain witnesses on $f(x) = \frac{1}{2}\|x\|^2$ -/

section IntendedDomainWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def velQuadState (p : ℝ) (y₀ : H) : ℕ → H × ℝ
  | 0 => (y₀, ‖y₀ - 0‖ ^ (-(p - 1) / p))
  | k + 1 =>
    let s := velQuadState p y₀ k
    let yNext := proxOp (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) s.2 s.1
    (yNext, ‖yNext - s.1‖ ^ (-(p - 1) / p))

private noncomputable def gradQuadIter (p : ℝ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    let yk := gradQuadIter p y₀ k
    proxOp (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (‖gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) yk‖ ^ (-(p - 1) / p)) yk

private noncomputable def inertialSeq (y : ℕ → H) (lam τ : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => (1 - lam k / τ (k + 1)) • inertialSeq y lam τ x₀ k + (lam k / τ (k + 1)) • y (k + 1)

/-- Joint intended-domain witness on $f(x) = \frac{1}{2}\|x\|^2$: for every nonzero initial point
$y_0 \in H$ and every $p \ge 1$, the velocity-based adaptive proximal trajectory, gradient-based
adaptive proximal trajectory, and inertial adaptive proximal trajectory exist globally without
finite termination and satisfy all hypotheses and conclusions of the adaptive and inertial
convergence theorems. -/
theorem proxAdaptive_half_norm_sq_witness {y₀ : H} (hy₀ : y₀ ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    let f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    IsAdmissibleObjective f ∧
      (∃ (y_prev : H) (x y : ℕ → H) (lam τ : ℕ → ℝ),
        y 0 ≠ y_prev ∧
        (∀ k, gradient f (y k) ≠ 0) ∧
        lam 0 = ‖y 0 - y_prev‖ ^ (-(p - 1) / p) ∧
        (∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p)) ∧
        (∀ k, y (k + 1) = proxOp f (lam k) (y k)) ∧
        τ 0 = 0 ∧
        (∀ k, τ (k + 1) = τ k + lam k) ∧
        (∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1)) ∧
        (fun k ↦ f (y k) - ⨅ z, f z) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
        (∃ yStar : H, IsMinOn f Set.univ yStar ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) ∧
        (fun k ↦ f (x k) - ⨅ z, f z) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
        (∃ xStar : H, IsMinOn f Set.univ xStar ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)))) ∧
      (∃ (yG : ℕ → H) (lamG τG : ℕ → ℝ),
        (∀ k, gradient f (yG k) ≠ 0) ∧
        (∀ k, lamG k = ‖gradient f (yG k)‖ ^ (-(p - 1) / p)) ∧
        (∀ k, yG (k + 1) = proxOp f (lamG k) (yG k)) ∧
        τG 0 = 0 ∧
        (∀ k, τG (k + 1) = τG k + lamG k) ∧
        (fun k ↦ f (yG (k + 1)) - ⨅ z, f z) =o[atTop]
          (fun k : ℕ ↦ ((k : ℝ) ^ (2 - 1 / p))⁻¹) ∧
        (∃ yStar : H, IsMinOn f Set.univ yStar ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (yG k)) atTop (𝓝 (toWeakSpace ℝ H yStar)))) := by
  dsimp only
  set f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hf : IsAdmissibleObjective f := isAdmissibleObjective_half_norm_sq
  refine ⟨hf, ?_, ?_⟩
  · let y : ℕ → H := fun k ↦ (velQuadState p y₀ k).1
    let lam : ℕ → ℝ := fun k ↦ (velQuadState p y₀ k).2
    let τ : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, lam i
    let x : ℕ → H := inertialSeq y lam τ y₀
    have hy0_ne : y 0 ≠ (0 : H) := hy₀
    have hlam0 : lam 0 = ‖y 0 - (0 : H)‖ ^ (-(p - 1) / p) := rfl
    have hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k) := fun _ ↦ rfl
    have hlam_succ : ∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(p - 1) / p) := fun _ ↦ rfl
    have hτ_zero : τ 0 = 0 := by simp only [τ, Finset.range_zero, Finset.sum_empty]
    have hτ_succ : ∀ k, τ (k + 1) = τ k + lam k := fun k ↦ Finset.sum_range_succ lam k
    have hx_rec : ∀ k, x (k + 1) =
        (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1) := fun _ ↦ rfl
    have hpos_ne : ∀ k, y k ≠ 0 ∧ 0 < lam k := by
      intro k
      induction k with
      | zero =>
        refine ⟨hy₀, ?_⟩
        rw [hlam0, sub_zero]
        exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hy₀) _
      | succ k ih =>
        have hyk1_eq : y (k + 1) = (1 + lam k)⁻¹ • y k := by
          rw [hy_rec k]
          exact proxOp_half_norm_sq ih.2 (y k)
        have h1lam_pos : 0 < 1 + lam k := by linarith [ih.2]
        have hyk1_ne : y (k + 1) ≠ 0 := by
          rw [hyk1_eq]
          exact smul_ne_zero (inv_ne_zero h1lam_pos.ne') ih.1
        have hdiff_ne : y (k + 1) - y k ≠ 0 := by
          have hsub : y (k + 1) - y k = ((1 + lam k)⁻¹ - 1) • y k := by
            rw [hyk1_eq, sub_smul, one_smul]
          rw [hsub]
          have hcoef_ne : (1 + lam k)⁻¹ - 1 ≠ 0 := by
            intro hzero
            have hinv_eq : (1 + lam k)⁻¹ = 1 := sub_eq_zero.mp hzero
            have : 1 + lam k = 1 := inv_eq_one.mp hinv_eq
            linarith [ih.2]
          exact smul_ne_zero hcoef_ne ih.1
        refine ⟨hyk1_ne, ?_⟩
        rw [hlam_succ k]
        exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hdiff_ne) _
    have hgrad_ne : ∀ k, gradient f (y k) ≠ 0 := fun k ↦ by
      dsimp only [f]
      rw [gradient_half_norm_sq, id_eq]
      exact (hpos_ne k).1
    have hvel := proxAdaptiveVel_convergence hf hp hy0_ne hgrad_ne hlam0 hlam_succ hy_rec
    have hinert := proxInertial_convergence hf hp hy0_ne hgrad_ne hlam0 hlam_succ hy_rec
      hτ_zero hτ_succ hx_rec
    exact ⟨0, x, y, lam, τ, hy0_ne, hgrad_ne, hlam0, hlam_succ, hy_rec, hτ_zero, hτ_succ, hx_rec,
      hvel.1, hvel.2, hinert.1, hinert.2⟩
  · let yG : ℕ → H := gradQuadIter p y₀
    let lamG : ℕ → ℝ := fun k ↦ ‖gradient f (yG k)‖ ^ (-(p - 1) / p)
    let τG : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, lamG i
    have hlamG_def : ∀ k, lamG k = ‖gradient f (yG k)‖ ^ (-(p - 1) / p) := fun _ ↦ rfl
    have hyG_rec : ∀ k, yG (k + 1) = proxOp f (lamG k) (yG k) := fun _ ↦ rfl
    have hτG_zero : τG 0 = 0 := by simp only [τG, Finset.range_zero, Finset.sum_empty]
    have hτG_succ : ∀ k, τG (k + 1) = τG k + lamG k := fun k ↦ Finset.sum_range_succ lamG k
    have hyG_ne : ∀ k, yG k ≠ 0 := by
      intro k
      induction k with
      | zero => exact hy₀
      | succ k ih =>
        have hgk_ne : gradient f (yG k) ≠ 0 := by
          dsimp only [f]
          rw [gradient_half_norm_sq, id_eq]
          exact ih
        have hlamk_pos : 0 < lamG k := by
          rw [hlamG_def k]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hgk_ne) _
        have hyk1_eq : yG (k + 1) = (1 + lamG k)⁻¹ • yG k := by
          rw [hyG_rec k]
          exact proxOp_half_norm_sq hlamk_pos (yG k)
        rw [hyk1_eq]
        exact smul_ne_zero (inv_ne_zero (by linarith)) ih
    have hgradG_ne : ∀ k, gradient f (yG k) ≠ 0 := fun k ↦ by
      dsimp only [f]
      rw [gradient_half_norm_sq, id_eq]
      exact hyG_ne k
    have hgrad_conv := proxAdaptiveGrad_convergence hf hp hgradG_ne hlamG_def hyG_rec
    exact ⟨yG, lamG, τG, hgradG_ne, hlamG_def, hyG_rec, hτG_zero, hτG_succ,
      hgrad_conv.1, hgrad_conv.2⟩

/-- Non-vacuity witness on any nontrivial real Hilbert space $H$ in the strictly adaptive regime
$p = 2$: all hypotheses and conclusions of the velocity-based, gradient-based (including
$\lambda_k \to +\infty$), and inertial proximal convergence theorems are jointly satisfiable on
$f(x) = \frac{1}{2}\|x\|^2$ with accelerated exponent $2 - 1 / 2 = 3 / 2$. -/
theorem proxAdaptive_nontrivial_witness [Nontrivial H] :
    ∃ (f : H → ℝ) (y_prev : H) (x y yG : ℕ → H) (lam τ lamG τG : ℕ → ℝ),
      IsAdmissibleObjective f ∧
      y 0 ≠ y_prev ∧
      (∀ k, gradient f (y k) ≠ 0) ∧
      lam 0 = ‖y 0 - y_prev‖ ^ (-(2 - 1 : ℝ) / 2) ∧
      (∀ k, lam (k + 1) = ‖y (k + 1) - y k‖ ^ (-(2 - 1 : ℝ) / 2)) ∧
      (∀ k, y (k + 1) = proxOp f (lam k) (y k)) ∧
      τ 0 = 0 ∧
      (∀ k, τ (k + 1) = τ k + lam k) ∧
      (∀ k, x (k + 1) = (1 - lam k / τ (k + 1)) • x k + (lam k / τ (k + 1)) • y (k + 1)) ∧
      (∀ k, gradient f (yG k) ≠ 0) ∧
      (∀ k, lamG k = ‖gradient f (yG k)‖ ^ (-(2 - 1 : ℝ) / 2)) ∧
      (∀ k, yG (k + 1) = proxOp f (lamG k) (yG k)) ∧
      τG 0 = 0 ∧
      (∀ k, τG (k + 1) = τG k + lamG k) ∧
      Tendsto lamG atTop atTop ∧
      (fun k ↦ f (y k) - ⨅ z, f z) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) ∧
      (∃ yStar : H, IsMinOn f Set.univ yStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) ∧
      (fun k ↦ f (yG (k + 1)) - ⨅ z, f z) =o[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) ∧
      (∃ yGStar : H, IsMinOn f Set.univ yGStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (yG k)) atTop (𝓝 (toWeakSpace ℝ H yGStar))) ∧
      (fun k ↦ f (x k) - ⨅ z, f z) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) ∧
      (∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  obtain ⟨hf, ⟨y_prev, x, y, lam, τ, hy0, hg, hl0, hls, hyr, hτ0, hτs, hxr, hoy, hwy, hOx, hwx⟩,
      ⟨yG, lamG, τG, hgG, hlG, hyGr, hτG0, hτGs, hoyG, hwyG⟩⟩ :=
    proxAdaptive_half_norm_sq_witness hy₀ (p := 2) (by norm_num)
  have hlamG_top := proxAdaptiveGrad_tendsto_lam_atTop hf (p := 2) (by norm_num) hgG hlG hyGr
  have hexp : (2 : ℝ) - 1 / (2 : ℝ) = 3 / 2 := by norm_num
  rw [hexp] at hoy hoyG hOx
  exact ⟨fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, y_prev, x, y, yG, lam, τ, lamG, τG, hf, hy0, hg, hl0, hls,
    hyr, hτ0, hτs, hxr, hgG, hlG, hyGr, hτG0, hτGs, hlamG_top, hoy, hwy, hoyG, hwyG, hOx, hwx⟩

end IntendedDomainWitnesses

end Papers.arxiv_2301_00701
