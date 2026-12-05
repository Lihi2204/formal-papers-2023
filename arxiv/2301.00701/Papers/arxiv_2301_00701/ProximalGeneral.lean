module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_00701.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General Proximal Algorithm Convergence Under Adaptive Step Sizes

General convergence and summability analysis for the proximal algorithm
$y_{k+1} = \mathrm{prox}_{\lambda_k f}(y_k)$ on a real Hilbert space $H$ under an admissible
convex $C^1$ objective $f : H \to \mathbb{R}$ and arbitrary positive step sizes
$(\lambda_k)_{k \ge 0}$ with cumulative time scale $\tau_0 = 0$, $\tau_{k+1} = \tau_k + \lambda_k$.

All summability, monotonicity, boundedness, and Fejér convergence properties — including
summability of $\lambda_k (f(y_{k+1}) - \inf f)$, $\lambda_k \|\nabla f(y_{k+1})\|^2$,
$\lambda_k^2 \|\nabla f(y_{k+1})\|^2$, $\tau_k \lambda_k \|\nabla f(y_{k+1})\|^2$, and
$(\tau_k / \lambda_k) \|y_{k+1} - y_k\|^2$, as well as monotonicity of $f(y_k) - \inf f$ and
$\|\nabla f(y_k)\|$ and boundedness of $(y_k)$ — are established unconditionally without requiring
$\sum_{k \ge 0} \lambda_k = +\infty$. Under the divergence assumption
$\tau_k = \sum_{i=0}^{k-1} \lambda_i \to +\infty$, an elementary Abel summation argument for
antitone sequences yields the $o(\tau_{k+1}^{-1})$ value decay rate and the
$o((\sum_{l=0}^k \tau_l \lambda_l)^{-1/2})$ gradient decay rate, and discrete Opial's lemma
establishes weak convergence of $(y_k)$ to a global minimizer.

## Main declarations

- Time scale arithmetic: `Papers.arxiv_2301_00701.proxSeq_partialSum_eq`,
  `Papers.arxiv_2301_00701.τ_nonneg`, `Papers.arxiv_2301_00701.τ_pos`,
  `Papers.arxiv_2301_00701.strictMono_τ`.
- Proximal step identities, descent, and Fejér estimates:
  `Papers.arxiv_2301_00701.proxSeq_sub_eq_neg_smul_gradient`,
  `Papers.arxiv_2301_00701.proxSeq_norm_sub_eq`,
  `Papers.arxiv_2301_00701.proxSeq_descent_step`,
  `Papers.arxiv_2301_00701.proxSeq_antitone_value`,
  `Papers.arxiv_2301_00701.proxSeq_antitone_norm_gradient`,
  `Papers.arxiv_2301_00701.proxSeq_fejer_step`,
  `Papers.arxiv_2301_00701.proxSeq_antitone_norm_sub`,
  `Papers.arxiv_2301_00701.proxSeq_bounded`,
  `Papers.arxiv_2301_00701.proxSeq_exists_tendsto_norm_sub`.
- Unconditional summability (without $\sum_{k \ge 0} \lambda_k = +\infty$):
  `Papers.arxiv_2301_00701.proxSeq_summable_value`,
  `Papers.arxiv_2301_00701.proxSeq_summable_lam_sq_norm_grad_sq`,
  `Papers.arxiv_2301_00701.proxSeq_summable_lam_norm_grad_sq`,
  `Papers.arxiv_2301_00701.proxSeq_summable_grad`,
  `Papers.arxiv_2301_00701.proxSeq_summable_vel`.
- Asymptotic rates and weak convergence under divergent step sums:
  `Papers.arxiv_2301_00701.proxSeq_isLittleO_value`,
  `Papers.arxiv_2301_00701.proxSeq_tendsto_iInf`,
  `Papers.arxiv_2301_00701.proxSeq_isLittleO_grad`,
  `Papers.arxiv_2301_00701.proxSeq_weak_converges`,
  `Papers.arxiv_2301_00701.proximalAlgorithm_convergence`,
  `Papers.arxiv_2301_00701.proximalAlgorithm_half_norm_sq_unit`.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`), Section 4.1:

- `\label{im 1e}`, `\label{im prox}`: `proxSeq_sub_eq_neg_smul_gradient`, `proxSeq_norm_sub_eq`.
- `\label{im dtau}`: `proxSeq_partialSum_eq`, `τ_nonneg`, `τ_pos`, `strictMono_τ`.
- `\label{prox-al:04}`: `proxSeq_fejer_step`, `proxSeq_bounded`,
  `proxSeq_exists_tendsto_norm_sub`, `proxSeq_summable_lam_sq_norm_grad_sq`.
- `\label{prox-al:05}`, `\label{prox-al:055}`: `proxSeq_descent_step`, `proxSeq_antitone_value`,
  `proxSeq_summable_lam_norm_grad_sq`.
- `\label{thm:prox1}`: `proxSeq_summable_value`, `proxSeq_summable_grad`, `proxSeq_summable_vel`,
  `proxSeq_isLittleO_value`, `proxSeq_antitone_norm_gradient`, `proxSeq_isLittleO_grad`,
  `proxSeq_weak_converges`, `proximalAlgorithm_convergence`.

## Formalization Notes

In the proof of `\label{thm:prox1}`, the source preprint attributes the monotonicity of
$\|\nabla f(y_k)\|$ to "the cocoercivity of $\nabla f$". Under the standing assumption
`\label{eq:basic_hypo}` (`IsAdmissibleObjective`), $\nabla f$ is only assumed Lipschitz continuous
on bounded sets (not globally Lipschitz or cocoercive), and the displayed algebraic inequality uses
only monotonicity $\langle y_{k+1} - y_k, \nabla f(y_{k+1}) - \nabla f(y_k) \rangle \ge 0$
(`IsAdmissibleObjective.monotone_gradient`). Moreover, the summability statements (including
`\label{prox-al:055}`) hold unconditionally for any positive sequence $(\lambda_k)_{k \ge 0}$
without assuming $\sum_{k \ge 0} \lambda_k = +\infty$, which avoids any circular dependency when
deducing divergence of $\sum_{k \ge 0} \lambda_k$ from these summability estimates in later
sections.
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

/-! ### Discrete Abel decay helper for antitone summable sequences -/

section AbelHelper

private lemma tendsto_sum_mul_zero_of_antitone_of_summable_mul {w u : ℕ → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hu_nonneg : ∀ k, 0 ≤ u k) (hu_anti : Antitone u)
    (hsum : Summable (fun k ↦ w k * u k))
    (hW_top : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), w i) atTop atTop) :
    Tendsto (fun k ↦ (∑ i ∈ Finset.range (k + 1), w i) * u k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hS_lim : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, w i * u i) atTop
      (𝓝 (∑' i, w i * u i)) :=
    hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS_lim (ε / 4) (by positivity)
  set C : ℝ := ∑ i ∈ Finset.range N, w i
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hW_top.eventually_ge_atTop (2 * C))
  refine ⟨max N K₀, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := (le_max_left N K₀).trans hk
  have hkK₀ : K₀ ≤ k := (le_max_right N K₀).trans hk
  have hsplit : ∑ i ∈ Finset.range (k + 1), w i = C + ∑ i ∈ Finset.Ico N (k + 1), w i :=
    (Finset.sum_range_add_sum_Ico w (by omega)).symm
  have hW_ge : 2 * C ≤ ∑ i ∈ Finset.range (k + 1), w i := hK₀ k hkK₀
  have hC_le_tail : C ≤ ∑ i ∈ Finset.Ico N (k + 1), w i := by linarith
  have hW_le_two_tail : ∑ i ∈ Finset.range (k + 1), w i ≤ 2 * ∑ i ∈ Finset.Ico N (k + 1), w i := by
    linarith
  have htail_le : (∑ i ∈ Finset.Ico N (k + 1), w i) * u k ≤
      ∑ i ∈ Finset.Ico N (k + 1), w i * u i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    exact mul_le_mul_of_nonneg_left (hu_anti hik) (hw_nonneg i)
  have hIco_sub : ∑ i ∈ Finset.Ico N (k + 1), w i * u i =
      (∑ i ∈ Finset.range (k + 1), w i * u i) - ∑ i ∈ Finset.range N, w i * u i :=
    Finset.sum_Ico_eq_sub (fun i ↦ w i * u i) (by omega)
  have hdist₁ : dist (∑ i ∈ Finset.range (k + 1), w i * u i) (∑' i, w i * u i) < ε / 4 :=
    hN (k + 1) (by omega)
  have hdist₂ : dist (∑ i ∈ Finset.range N, w i * u i) (∑' i, w i * u i) < ε / 4 :=
    hN N le_rfl
  rw [Real.dist_eq] at hdist₁ hdist₂
  have htail_lt : ∑ i ∈ Finset.Ico N (k + 1), w i * u i < ε / 2 := by
    rw [hIco_sub]
    linarith [(abs_lt.mp hdist₁).2, (abs_lt.mp hdist₂).1]
  have hW_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), w i :=
    Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  have hprod_nonneg : 0 ≤ (∑ i ∈ Finset.range (k + 1), w i) * u k :=
    mul_nonneg hW_nonneg (hu_nonneg k)
  have hprod_le : (∑ i ∈ Finset.range (k + 1), w i) * u k ≤
      2 * ∑ i ∈ Finset.Ico N (k + 1), w i * u i := by
    calc (∑ i ∈ Finset.range (k + 1), w i) * u k
        ≤ (2 * ∑ i ∈ Finset.Ico N (k + 1), w i) * u k :=
          mul_le_mul_of_nonneg_right hW_le_two_tail (hu_nonneg k)
      _ = 2 * ((∑ i ∈ Finset.Ico N (k + 1), w i) * u k) := mul_assoc _ _ _
      _ ≤ 2 * ∑ i ∈ Finset.Ico N (k + 1), w i * u i :=
          mul_le_mul_of_nonneg_left htail_le (by norm_num)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nonneg]
  linarith

end AbelHelper

/-! ### Discrete time scale recurrence -/

section DiscreteTimeScale

/-- Cumulative time scale identity: if $\tau_0 = 0$ and $\tau_{k+1} = \tau_k + \lambda_k$ for all
$k$, then $\tau_k = \sum_{i=0}^{k-1} \lambda_i$ for all $k \in \mathbb{N}$. -/
theorem proxSeq_partialSum_eq {lam τ : ℕ → ℝ} (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) (k : ℕ) :
    τ k = ∑ i ∈ Finset.range k, lam i := by
  induction k with
  | zero => simp only [hτ_zero, Finset.range_zero, Finset.sum_empty]
  | succ k ih => rw [hτ_succ k, ih, Finset.sum_range_succ]

/-- Nonnegativity of the cumulative time scale $\tau_k$ when step sizes are nonnegative and
$\tau_0 = 0$. -/
theorem τ_nonneg {lam τ : ℕ → ℝ} (hlam_nonneg : ∀ k, 0 ≤ lam k) (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) (k : ℕ) :
    0 ≤ τ k := by
  rw [proxSeq_partialSum_eq hτ_zero hτ_succ k]
  exact Finset.sum_nonneg fun i _ ↦ hlam_nonneg i

/-- Strict positivity of $\tau_k$ for all $k \ge 1$ when step sizes are strictly positive and
$\tau_0 = 0$. -/
theorem τ_pos {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) {k : ℕ} (hk : 1 ≤ k) :
    0 < τ k := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [hτ_succ m]
  have hm_nonneg : 0 ≤ τ m := τ_nonneg (fun j ↦ (hlam_pos j).le) hτ_zero hτ_succ m
  linarith [hlam_pos m]

/-- Strict monotonicity of the cumulative time scale $\tau$ when step sizes are strictly
positive. -/
theorem strictMono_τ {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k) :
    StrictMono τ :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [hτ_succ k]; linarith [hlam_pos k]

end DiscreteTimeScale

/-! ### Proximal step identities, descent estimates, and Fejér monotonicity -/

section ProximalSteps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Difference identity for the proximal iteration $y_{k+1} = \mathrm{prox}_{\lambda_k f}(y_k)$:
$y_{k+1} - y_k = -\lambda_k \nabla f(y_{k+1})$. -/
theorem proxSeq_sub_eq_neg_smul_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) (k : ℕ) :
    y (k + 1) - y k = -(lam k • gradient f (y (k + 1))) := by
  have hspec := proxOp_spec hf (hlam_pos k) (y k)
  rw [← hy_rec k] at hspec
  exact eq_neg_of_add_eq_zero_left hspec

/-- Step-length identity for the proximal iteration:
$\|y_{k+1} - y_k\| = \lambda_k \|\nabla f(y_{k+1})\|$. -/
theorem proxSeq_norm_sub_eq {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) (k : ℕ) :
    ‖y (k + 1) - y k‖ = lam k * ‖gradient f (y (k + 1))‖ := by
  rw [proxSeq_sub_eq_neg_smul_gradient hf hlam_pos hy_rec k, norm_neg, norm_smul,
    Real.norm_of_nonneg (hlam_pos k).le]

/-- Single-step objective descent inequality for the proximal algorithm:
$\lambda_k \|\nabla f(y_{k+1})\|^2 \le (f(y_k) - \inf_H f) - (f(y_{k+1}) - \inf_H f)$. -/
theorem proxSeq_descent_step {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) (k : ℕ) :
    lam k * ‖gradient f (y (k + 1))‖ ^ 2 ≤
      (f (y k) - ⨅ z, f z) - (f (y (k + 1)) - ⨅ z, f z) := by
  have hsub := hf.subgradient_ineq (y (k + 1)) (y k)
  have hstep : y k - y (k + 1) = lam k • gradient f (y (k + 1)) := by
    have hneg := proxSeq_sub_eq_neg_smul_gradient hf hlam_pos hy_rec k
    calc y k - y (k + 1) = -(y (k + 1) - y k) := by abel
      _ = lam k • gradient f (y (k + 1)) := by rw [hneg, neg_neg]
  have hinner : ⟪gradient f (y (k + 1)), y k - y (k + 1)⟫_ℝ =
      lam k * ‖gradient f (y (k + 1))‖ ^ 2 := by
    rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Monotone nonincrease of objective gaps $k \mapsto f(y_k) - \inf_H f$ along the proximal
algorithm. -/
theorem proxSeq_antitone_value {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Antitone (fun k ↦ f (y k) - ⨅ z, f z) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdesc := proxSeq_descent_step hf hlam_pos hy_rec k
  have hnonneg : 0 ≤ lam k * ‖gradient f (y (k + 1))‖ ^ 2 :=
    mul_nonneg (hlam_pos k).le (sq_nonneg _)
  linarith

/-- Monotone nonincrease of gradient norms $k \mapsto \|\nabla f(y_k)\|$ along the proximal
algorithm, proved via monotonicity of $\nabla f$. -/
theorem proxSeq_antitone_norm_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Antitone (fun k ↦ ‖gradient f (y k)‖) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set g : ℕ → H := fun j ↦ gradient f (y j)
  have hgrad_eq : g (k + 1) = (lam k)⁻¹ • (y k - y (k + 1)) := by
    simpa only [g, hy_rec k] using gradient_proxOp hf (hlam_pos k) (y k)
  have hmono : 0 ≤ ⟪g (k + 1) - g k, y (k + 1) - y k⟫_ℝ :=
    hf.monotone_gradient (y (k + 1)) (y k)
  have hinner_nonpos : ⟪g (k + 1), g (k + 1) - g k⟫_ℝ ≤ 0 := by
    have hcalc : ⟪g (k + 1), g (k + 1) - g k⟫_ℝ =
        -(lam k)⁻¹ * ⟪g (k + 1) - g k, y (k + 1) - y k⟫_ℝ := by
      rw [hgrad_eq, real_inner_smul_left, real_inner_comm]
      have hneg : y k - y (k + 1) = -(y (k + 1) - y k) := by abel
      rw [hneg, inner_neg_right]
      ring
    rw [hcalc]
    have hinv_pos : 0 < (lam k)⁻¹ := inv_pos.mpr (hlam_pos k)
    nlinarith
  have hid : ‖g k‖ ^ 2 =
      ‖g (k + 1)‖ ^ 2 - 2 * ⟪g (k + 1), g (k + 1) - g k⟫_ℝ + ‖g (k + 1) - g k‖ ^ 2 := by
    have hsub : g k = g (k + 1) - (g (k + 1) - g k) := by abel
    conv_lhs => rw [hsub]
    exact norm_sub_sq_real (g (k + 1)) (g (k + 1) - g k)
  have hsq_le : ‖g (k + 1)‖ ^ 2 ≤ ‖g k‖ ^ 2 := by
    linarith [sq_nonneg ‖g (k + 1) - g k‖]
  exact (sq_le_sq₀ (norm_nonneg (g (k + 1))) (norm_nonneg (g k))).mp hsq_le

/-- Single-step Fejér-type energy inequality relative to any global minimizer $z_*$ of $f$:
$\frac{1}{2}\|y_{k+1} - z_*\|^2 \le \frac{1}{2}\|y_k - z_*\|^2 - \lambda_k (f(y_{k+1}) -
\inf_H f) - \frac{1}{2}\lambda_k^2 \|\nabla f(y_{k+1})\|^2$. -/
theorem proxSeq_fejer_step {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    {zStar : H} (hzStar : IsMinOn f Set.univ zStar) (k : ℕ) :
    (1 / 2 : ℝ) * ‖y (k + 1) - zStar‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2 - lam k * (f (y (k + 1)) - ⨅ z, f z) -
        (1 / 2 : ℝ) * lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by
  have hnorm_sq : ‖y k - zStar‖ ^ 2 =
      ‖y (k + 1) - zStar‖ ^ 2 - 2 * ⟪y (k + 1) - zStar, y (k + 1) - y k⟫_ℝ +
        ‖y (k + 1) - y k‖ ^ 2 := by
    have hsub : y k - zStar = (y (k + 1) - zStar) - (y (k + 1) - y k) := by abel
    conv_lhs => rw [hsub]
    exact norm_sub_sq_real (y (k + 1) - zStar) (y (k + 1) - y k)
  have hstep := proxSeq_sub_eq_neg_smul_gradient hf hlam_pos hy_rec k
  have hinner_eq : ⟪y (k + 1) - zStar, y (k + 1) - y k⟫_ℝ =
      lam k * ⟪gradient f (y (k + 1)), zStar - y (k + 1)⟫_ℝ := by
    rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_comm, ← mul_neg,
      ← inner_neg_right, neg_sub]
  have hstep_norm : ‖y (k + 1) - y k‖ ^ 2 = lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by
    rw [proxSeq_norm_sub_eq hf hlam_pos hy_rec k, mul_pow]
  have hconv := hf.subgradient_ineq (y (k + 1)) zStar
  rw [hf.isMinOn_iff_eq_iInf.mp hzStar] at hconv
  have hinner_le : ⟪gradient f (y (k + 1)), zStar - y (k + 1)⟫_ℝ ≤
      -(f (y (k + 1)) - ⨅ z, f z) := by linarith
  have hmul_le : lam k * ⟪gradient f (y (k + 1)), zStar - y (k + 1)⟫_ℝ ≤
      -(lam k * (f (y (k + 1)) - ⨅ z, f z)) := by
    have hmul := mul_le_mul_of_nonneg_left hinner_le (hlam_pos k).le
    linarith
  linarith

/-- Fejér monotonicity of the proximal sequence relative to every global minimizer $z_*$:
$k \mapsto \|y_k - z_*\|$ is antitone. -/
theorem proxSeq_antitone_norm_sub {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    {zStar : H} (hzStar : IsMinOn f Set.univ zStar) :
    Antitone (fun k ↦ ‖y k - zStar‖) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hfej := proxSeq_fejer_step hf hlam_pos hy_rec hzStar k
  have hval_nonneg : 0 ≤ lam k * (f (y (k + 1)) - ⨅ z, f z) :=
    mul_nonneg (hlam_pos k).le (hf.apply_sub_iInf_nonneg (y (k + 1)))
  have hgrad_nonneg : 0 ≤ (1 / 2 : ℝ) * lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by positivity
  have hsq_le : ‖y (k + 1) - zStar‖ ^ 2 ≤ ‖y k - zStar‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg (y (k + 1) - zStar)) (norm_nonneg (y k - zStar))).mp hsq_le

/-- Boundedness of the proximal sequence $(y_k)_{k \ge 0}$ in $H$, unconditionally for any positive
step-size sequence $(\lambda_k)_{k \ge 0}$. -/
theorem proxSeq_bounded {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Bornology.IsBounded (Set.range y) := by
  obtain ⟨zStar, hzStar⟩ := hf.minimizers_nonempty
  have hanti := proxSeq_antitone_norm_sub hf hlam_pos hy_rec hzStar
  refine isBounded_iff_forall_norm_le.mpr ⟨‖y 0 - zStar‖ + ‖zStar‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk_le : ‖y k - zStar‖ ≤ ‖y 0 - zStar‖ := hanti (Nat.zero_le k)
  have htri : ‖y k‖ ≤ ‖y k - zStar‖ + ‖zStar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y k - zStar) zStar
  linarith

/-- Existence of the limit $\lim_{k \to +\infty} \|y_k - z_*\|$ for every global minimizer
$z_*$ of $f$ (first hypothesis of discrete Opial's lemma). -/
theorem proxSeq_exists_tendsto_norm_sub {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k))
    {zStar : H} (hzStar : IsMinOn f Set.univ zStar) :
    ∃ l : ℝ, Tendsto (fun k ↦ ‖y k - zStar‖) atTop (𝓝 l) := by
  have hanti := proxSeq_antitone_norm_sub hf hlam_pos hy_rec hzStar
  have hbdd : BddBelow (Set.range fun k ↦ ‖y k - zStar‖) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  exact ⟨⨅ k, ‖y k - zStar‖, tendsto_atTop_ciInf hanti hbdd⟩

end ProximalSteps

/-! ### Unconditional summability estimates -/

section UnconditionalSummability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Summability of weighted objective values $\sum_{k \ge 0} \lambda_k (f(y_{k+1}) - \inf_H f) <
+\infty$ for any positive step-size sequence $(\lambda_k)_{k \ge 0}$. -/
theorem proxSeq_summable_value {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ lam k * (f (y (k + 1)) - ⨅ z, f z)) := by
  obtain ⟨zStar, hzStar⟩ := hf.minimizers_nonempty
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (hlam_pos k).le (hf.apply_sub_iInf_nonneg (y (k + 1))))
    (c := (1 / 2 : ℝ) * ‖y 0 - zStar‖ ^ 2) fun N ↦ ?_
  have hstep : ∀ k ∈ Finset.range N,
      lam k * (f (y (k + 1)) - ⨅ z, f z) ≤
        (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y (k + 1) - zStar‖ ^ 2 := fun k _ ↦ by
    have hfej := proxSeq_fejer_step hf hlam_pos hy_rec hzStar k
    have hgrad_nonneg : 0 ≤ (1 / 2 : ℝ) * lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by
      positivity
    linarith
  have htel :
      ∑ k ∈ Finset.range N,
          ((1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y (k + 1) - zStar‖ ^ 2) =
        (1 / 2 : ℝ) * ‖y 0 - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y N - zStar‖ ^ 2 :=
    Finset.sum_range_sub' (fun k ↦ (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2) N
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq htel
  linarith [show 0 ≤ (1 / 2 : ℝ) * ‖y N - zStar‖ ^ 2 by positivity]

/-- Summability of squared step-size weighted gradients
$\sum_{k \ge 0} \lambda_k^2 \|\nabla f(y_{k+1})\|^2 < +\infty$ for any positive step-size sequence
$(\lambda_k)_{k \ge 0}$. -/
theorem proxSeq_summable_lam_sq_norm_grad_sq {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2) := by
  obtain ⟨zStar, hzStar⟩ := hf.minimizers_nonempty
  have hhalf : Summable (fun k ↦ (1 / 2 : ℝ) * (lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2)) := by
    refine summable_of_sum_range_le (fun k ↦ by positivity)
      (c := (1 / 2 : ℝ) * ‖y 0 - zStar‖ ^ 2) fun N ↦ ?_
    have hstep : ∀ k ∈ Finset.range N,
        (1 / 2 : ℝ) * (lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2) ≤
          (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y (k + 1) - zStar‖ ^ 2 := fun k _ ↦ by
      have hfej := proxSeq_fejer_step hf hlam_pos hy_rec hzStar k
      have hval_nonneg : 0 ≤ lam k * (f (y (k + 1)) - ⨅ z, f z) :=
        mul_nonneg (hlam_pos k).le (hf.apply_sub_iInf_nonneg (y (k + 1)))
      linarith
    have htel :
        ∑ k ∈ Finset.range N,
            ((1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y (k + 1) - zStar‖ ^ 2) =
          (1 / 2 : ℝ) * ‖y 0 - zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖y N - zStar‖ ^ 2 :=
      Finset.sum_range_sub' (fun k ↦ (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2) N
    have hsum_le := (Finset.sum_le_sum hstep).trans_eq htel
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖y N - zStar‖ ^ 2 by positivity]
  simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
    hhalf.mul_left 2

/-- Summability of step-size weighted squared gradients
$\sum_{k \ge 0} \lambda_k \|\nabla f(y_{k+1})\|^2 < +\infty$ for any positive step-size sequence
$(\lambda_k)_{k \ge 0}$. -/
theorem proxSeq_summable_lam_norm_grad_sq {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) {y : ℕ → H}
    (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ lam k * ‖gradient f (y (k + 1))‖ ^ 2) := by
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (hlam_pos k).le (sq_nonneg _))
    (c := f (y 0) - ⨅ z, f z) fun N ↦ ?_
  have htel :
      ∑ k ∈ Finset.range N, ((f (y k) - ⨅ z, f z) - (f (y (k + 1)) - ⨅ z, f z)) =
        (f (y 0) - ⨅ z, f z) - (f (y N) - ⨅ z, f z) :=
    Finset.sum_range_sub' (fun k ↦ f (y k) - ⨅ z, f z) N
  have hsum_le :
      ∑ k ∈ Finset.range N, lam k * ‖gradient f (y (k + 1))‖ ^ 2 ≤
        (f (y 0) - ⨅ z, f z) - (f (y N) - ⨅ z, f z) :=
    (Finset.sum_le_sum fun k _ ↦ proxSeq_descent_step hf hlam_pos hy_rec k).trans_eq htel
  linarith [hf.apply_sub_iInf_nonneg (y N)]

/-- Summability of time-scaled squared gradients
$\sum_{k \ge 0} \tau_k \lambda_k \|\nabla f(y_{k+1})\|^2 < +\infty$ for any positive step-size
sequence $(\lambda_k)_{k \ge 0}$, without assuming $\sum_{k \ge 0} \lambda_k = +\infty$. -/
theorem proxSeq_summable_grad {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0) (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ τ k * lam k * ‖gradient f (y (k + 1))‖ ^ 2) := by
  obtain ⟨zStar, hzStar⟩ := hf.minimizers_nonempty
  set E : ℕ → ℝ := fun k ↦ τ k * (f (y k) - ⨅ z, f z) + (1 / 2 : ℝ) * ‖y k - zStar‖ ^ 2
  have hτ_nonneg : ∀ k, 0 ≤ τ k := τ_nonneg (fun j ↦ (hlam_pos j).le) hτ_zero hτ_succ
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (mul_nonneg (hτ_nonneg k) (hlam_pos k).le) (sq_nonneg _))
    (c := E 0) fun N ↦ ?_
  have hstep : ∀ k ∈ Finset.range N,
      τ k * lam k * ‖gradient f (y (k + 1))‖ ^ 2 ≤ E k - E (k + 1) := fun k _ ↦ by
    have hdesc := mul_le_mul_of_nonneg_left
      (proxSeq_descent_step hf hlam_pos hy_rec k) (hτ_nonneg k)
    have hfej := proxSeq_fejer_step hf hlam_pos hy_rec hzStar k
    have hgrad_nonneg : 0 ≤ (1 / 2 : ℝ) * lam k ^ 2 * ‖gradient f (y (k + 1))‖ ^ 2 := by
      positivity
    dsimp only [E]
    rw [hτ_succ k]
    linarith
  have htel : ∑ k ∈ Finset.range N, (E k - E (k + 1)) = E 0 - E N := Finset.sum_range_sub' E N
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq htel
  have hEN_nonneg : 0 ≤ E N := by
    dsimp only [E]
    exact add_nonneg (mul_nonneg (hτ_nonneg N) (hf.apply_sub_iInf_nonneg (y N))) (by positivity)
  linarith

/-- Summability of time-scaled discrete velocities
$\sum_{k \ge 0} \frac{\tau_k}{\lambda_k} \|y_{k+1} - y_k\|^2 < +\infty$ for any positive
step-size sequence $(\lambda_k)_{k \ge 0}$, without assuming
$\sum_{k \ge 0} \lambda_k = +\infty$. -/
theorem proxSeq_summable_vel {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0) (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ (τ k / lam k) * ‖y (k + 1) - y k‖ ^ 2) := by
  refine (proxSeq_summable_grad hf hlam_pos hτ_zero hτ_succ hy_rec).congr fun k ↦ ?_
  rw [proxSeq_norm_sub_eq hf hlam_pos hy_rec k, mul_pow]
  have hlam_ne : lam k ≠ 0 := (hlam_pos k).ne'
  field_simp

end UnconditionalSummability

/-! ### Convergence rates and weak convergence under divergent step sums -/

section DivergentConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Little-o convergence rate of objective values: under $\tau_k \to +\infty$,
$f(y_{k+1}) - \inf_H f = o(\tau_{k+1}^{-1})$ as $k \to +\infty$. -/
theorem proxSeq_isLittleO_value {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0) (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hτ_div : Tendsto τ atTop atTop)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    (fun k ↦ f (y (k + 1)) - ⨅ z, f z) =o[atTop] (fun k ↦ (τ (k + 1))⁻¹) := by
  have hW_eq : ∀ k, ∑ i ∈ Finset.range (k + 1), lam i = τ (k + 1) :=
    fun k ↦ (proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1)).symm
  have hW_top : Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1), lam i) atTop atTop :=
    (hτ_div.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ (hW_eq k).symm
  have hprod_zero := tendsto_sum_mul_zero_of_antitone_of_summable_mul
    (w := lam) (u := fun k ↦ f (y (k + 1)) - ⨅ z, f z)
    (fun k ↦ (hlam_pos k).le)
    (fun k ↦ hf.apply_sub_iInf_nonneg (y (k + 1)))
    ((proxSeq_antitone_value hf hlam_pos hy_rec).comp_monotone fun _ _ h ↦ Nat.add_le_add_right h 1)
    (proxSeq_summable_value hf hlam_pos hy_rec)
    hW_top
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hprod_zero.congr fun k ↦ ?_
    rw [hW_eq k, div_inv_eq_mul, mul_comm]
  · refine Eventually.of_forall fun k hk ↦ ?_
    have hpos : 0 < τ (k + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 k)
    exact absurd hk (inv_ne_zero hpos.ne')

/-- Convergence of objective values $f(y_k) \to \inf_H f$ when
$\sum_{i=0}^{n-1} \lambda_i \to +\infty$. -/
theorem proxSeq_tendsto_iInf {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_div : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, lam i) atTop atTop)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Tendsto (fun k ↦ f (y k)) atTop (𝓝 (⨅ z, f z)) := by
  let τ : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, lam i
  have hτ_zero : τ 0 = 0 := by simp only [τ, Finset.range_zero, Finset.sum_empty]
  have hτ_succ : ∀ k, τ (k + 1) = τ k + lam k := fun k ↦ Finset.sum_range_succ lam k
  have ho := proxSeq_isLittleO_value hf hlam_pos hτ_zero hτ_succ hlam_div hy_rec
  have hτ_div_succ : Tendsto (fun k ↦ τ (k + 1)) atTop atTop :=
    hlam_div.comp (tendsto_add_atTop_nat 1)
  have hinv_zero : Tendsto (fun k ↦ (τ (k + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hτ_div_succ
  have hgap_zero : Tendsto (fun k ↦ f (y (k + 1)) - ⨅ z, f z) atTop (𝓝 0) := by
    have hmul := ho.tendsto_div_nhds_zero
    have hmul' : Tendsto (fun k ↦ (f (y (k + 1)) - ⨅ z, f z) / (τ (k + 1))⁻¹ * (τ (k + 1))⁻¹)
        atTop (𝓝 (0 * 0)) := hmul.mul hinv_zero
    rw [mul_zero] at hmul'
    refine hmul'.congr' ?_
    refine Eventually.of_forall fun k ↦ ?_
    dsimp only
    have hpos : 0 < τ (k + 1) := τ_pos hlam_pos hτ_zero hτ_succ (Nat.le_add_left 1 k)
    rw [div_mul_cancel₀ _ (inv_ne_zero hpos.ne')]
  have hsucc : Tendsto (fun k ↦ f (y (k + 1))) atTop (𝓝 (⨅ z, f z)) := by
    have hadd := hgap_zero.add_const (⨅ z, f z)
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ sub_add_cancel _ _
  refine (hsucc.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply, Nat.sub_add_cancel hk]

/-- Little-o convergence rate of gradient norms: under $\tau_k \to +\infty$,
$\|\nabla f(y_{k+1})\| = o\left(\left(\sum_{l=0}^k \tau_l \lambda_l\right)^{-1/2}\right)$
as $k \to +\infty$. -/
theorem proxSeq_isLittleO_grad {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0) (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hτ_div : Tendsto τ atTop atTop)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    (fun k ↦ ‖gradient f (y (k + 1))‖) =o[atTop]
      (fun k ↦ (Real.sqrt (∑ l ∈ Finset.range (k + 1), τ l * lam l))⁻¹) := by
  have hτ_nonneg : ∀ k, 0 ≤ τ k := τ_nonneg (fun j ↦ (hlam_pos j).le) hτ_zero hτ_succ
  have hτ_mono : Monotone τ := (strictMono_τ hlam_pos hτ_succ).monotone
  have hτ_one : τ 1 = lam 0 := by rw [hτ_succ 0, hτ_zero, zero_add]
  have hS_ge : ∀ k : ℕ, lam 0 * (τ (k + 1) - lam 0) ≤ ∑ l ∈ Finset.range (k + 1), τ l * lam l := by
    intro k
    have hsum_lam : ∑ l ∈ Finset.Ico 1 (k + 1), lam l = τ (k + 1) - lam 0 := by
      have hsub := Finset.sum_Ico_eq_sub lam (Nat.le_add_left 1 k)
      rw [← proxSeq_partialSum_eq hτ_zero hτ_succ (k + 1), Finset.sum_range_one] at hsub
      exact hsub
    have hmul_sum : lam 0 * (τ (k + 1) - lam 0) = ∑ l ∈ Finset.Ico 1 (k + 1), lam 0 * lam l := by
      rw [← hsum_lam, Finset.mul_sum]
    have hIco_le : ∑ l ∈ Finset.Ico 1 (k + 1), lam 0 * lam l ≤
        ∑ l ∈ Finset.Ico 1 (k + 1), τ l * lam l := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hle : lam 0 ≤ τ l := hτ_one ▸ hτ_mono hl1
      exact mul_le_mul_of_nonneg_right hle (hlam_pos l).le
    have hsplit : ∑ l ∈ Finset.range (k + 1), τ l * lam l =
        τ 0 * lam 0 + ∑ l ∈ Finset.Ico 1 (k + 1), τ l * lam l := by
      have h := Finset.sum_range_add_sum_Ico (fun l ↦ τ l * lam l) (Nat.le_add_left 1 k)
      simpa only [Finset.range_one, Finset.sum_singleton] using h.symm
    rw [hsplit, hτ_zero, zero_mul, zero_add]
    exact hmul_sum.le.trans hIco_le
  have hlower_top : Tendsto (fun k ↦ lam 0 * (τ (k + 1) - lam 0)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hτ_div.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (B / lam 0 + lam 0))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hτk : B / lam 0 + lam 0 ≤ τ (k + 1) := hK k hk
    have hdiv : B / lam 0 ≤ τ (k + 1) - lam 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (hlam_pos 0).le
    rwa [mul_div_cancel₀ B (hlam_pos 0).ne'] at hmul
  have hS_top : Tendsto (fun k ↦ ∑ l ∈ Finset.range (k + 1), τ l * lam l) atTop atTop :=
    tendsto_atTop_mono hS_ge hlower_top
  have hgrad_anti : Antitone (fun k ↦ ‖gradient f (y (k + 1))‖ ^ 2) := by
    intro m n hmn
    have hanti := proxSeq_antitone_norm_gradient hf hlam_pos hy_rec
    exact pow_le_pow_left₀ (norm_nonneg _) (hanti (Nat.add_le_add_right hmn 1)) 2
  have hprod_sq_zero := tendsto_sum_mul_zero_of_antitone_of_summable_mul
    (w := fun l ↦ τ l * lam l)
    (u := fun k ↦ ‖gradient f (y (k + 1))‖ ^ 2)
    (fun l ↦ mul_nonneg (hτ_nonneg l) (hlam_pos l).le)
    (fun k ↦ sq_nonneg _)
    hgrad_anti
    (by simpa only [mul_assoc] using proxSeq_summable_grad hf hlam_pos hτ_zero hτ_succ hy_rec)
    hS_top
  have hsqrt_zero :
      Tendsto (fun k ↦ Real.sqrt (∑ l ∈ Finset.range (k + 1), τ l * lam l) *
          ‖gradient f (y (k + 1))‖) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hprod_sq_zero
    rw [Real.sqrt_zero] at hcomp
    refine hcomp.congr fun k ↦ ?_
    have hS_nonneg : 0 ≤ ∑ l ∈ Finset.range (k + 1), τ l * lam l :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hτ_nonneg l) (hlam_pos l).le
    simp only [Function.comp_apply, Real.sqrt_mul hS_nonneg, Real.sqrt_sq (norm_nonneg _)]
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hsqrt_zero.congr fun k ↦ ?_
    rw [div_inv_eq_mul, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with k hk hzero
    have hS_pos : 0 < ∑ l ∈ Finset.range (k + 1), τ l * lam l := by
      have hterm_pos : 0 < τ 1 * lam 1 :=
        mul_pos (τ_pos hlam_pos hτ_zero hτ_succ le_rfl) (hlam_pos 1)
      have hmem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hsingle : τ 1 * lam 1 ≤ ∑ l ∈ Finset.range (k + 1), τ l * lam l :=
        Finset.single_le_sum (fun l _ ↦ mul_nonneg (hτ_nonneg l) (hlam_pos l).le) hmem
      linarith
    exact absurd hzero (inv_ne_zero (Real.sqrt_pos.mpr hS_pos).ne')

/-- Weak convergence of the proximal iterates $(y_k)_{k \ge 0}$ to a global minimizer
$y_* \in \mathrm{argmin}_H f$ when $\sum_{i=0}^{n-1} \lambda_i \to +\infty$. -/
theorem proxSeq_weak_converges {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_div : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, lam i) atTop atTop)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    ∃ yStar : H, IsMinOn f Set.univ yStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  have hval := proxSeq_tendsto_iInf hf hlam_pos hlam_div hy_rec
  obtain ⟨yStar, hyStar_mem, hyStar_lim⟩ :=
    opial_discrete (S := {x : H | IsMinOn f Set.univ x}) hf.minimizers_nonempty
      (fun z hz ↦ proxSeq_exists_tendsto_norm_sub hf hlam_pos hy_rec hz)
      (fun φ hφ z hz ↦
        hf.mem_minimizers_of_tendsto_toWeakSpace_of_tendsto_iInf hz (hval.comp hφ.tendsto_atTop))
  exact ⟨yStar, hyStar_mem, hyStar_lim⟩

/-- Main convergence theorem for the general proximal algorithm
$y_{k+1} = \mathrm{prox}_{\lambda_k f}(y_k)$ under an admissible objective $f$ and positive step
sizes $(\lambda_k)_{k \ge 0}$ with $\tau_0 = 0$, $\tau_{k+1} = \tau_k + \lambda_k$, and
$\tau_k \to +\infty$: summability of weighted values, time-scaled squared gradients, and
time-scaled discrete velocities; $o(\tau_{k+1}^{-1})$ value convergence;
$o((\sum_{l=0}^k \tau_l \lambda_l)^{-1/2})$ gradient convergence; and weak convergence of $(y_k)$
to a global minimizer. -/
theorem proximalAlgorithm_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam τ : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0) (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hτ_div : Tendsto τ atTop atTop)
    {y : ℕ → H} (hy_rec : ∀ k, y (k + 1) = proxOp f (lam k) (y k)) :
    Summable (fun k ↦ lam k * (f (y (k + 1)) - ⨅ z, f z)) ∧
      Summable (fun k ↦ τ k * lam k * ‖gradient f (y (k + 1))‖ ^ 2) ∧
      Summable (fun k ↦ (τ k / lam k) * ‖y (k + 1) - y k‖ ^ 2) ∧
      (fun k ↦ f (y (k + 1)) - ⨅ z, f z) =o[atTop] (fun k ↦ (τ (k + 1))⁻¹) ∧
      (fun k ↦ ‖gradient f (y (k + 1))‖) =o[atTop]
        (fun k ↦ (Real.sqrt (∑ l ∈ Finset.range (k + 1), τ l * lam l))⁻¹) ∧
      (∃ yStar : H, IsMinOn f Set.univ yStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar))) :=
  ⟨proxSeq_summable_value hf hlam_pos hy_rec,
    proxSeq_summable_grad hf hlam_pos hτ_zero hτ_succ hy_rec,
    proxSeq_summable_vel hf hlam_pos hτ_zero hτ_succ hy_rec,
    proxSeq_isLittleO_value hf hlam_pos hτ_zero hτ_succ hτ_div hy_rec,
    proxSeq_isLittleO_grad hf hlam_pos hτ_zero hτ_succ hτ_div hy_rec,
    proxSeq_weak_converges hf hlam_pos
      (hτ_div.congr (proxSeq_partialSum_eq hτ_zero hτ_succ)) hy_rec⟩

/-- Intended-domain witness: for $f(x) = \frac{1}{2}\|x\|^2$, unit step sizes $\lambda_k = 1$,
and $\tau_k = k$, the geometric contraction $y_k = 2^{-k} y_0$ is generated by `proxOp` and
satisfies all conclusions of `proximalAlgorithm_convergence`. -/
theorem proximalAlgorithm_half_norm_sq_unit (y₀ : H) :
    let f : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let lam : ℕ → ℝ := fun _ ↦ 1
    let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
    let y : ℕ → H := fun k ↦ (2⁻¹ : ℝ) ^ k • y₀
    IsAdmissibleObjective f ∧
      (∀ k, 0 < lam k) ∧ τ 0 = 0 ∧ (∀ k, τ (k + 1) = τ k + lam k) ∧
      Tendsto τ atTop atTop ∧ (∀ k, y (k + 1) = proxOp f (lam k) (y k)) ∧
      (Summable (fun k ↦ lam k * (f (y (k + 1)) - ⨅ z, f z)) ∧
        Summable (fun k ↦ τ k * lam k * ‖gradient f (y (k + 1))‖ ^ 2) ∧
        Summable (fun k ↦ (τ k / lam k) * ‖y (k + 1) - y k‖ ^ 2) ∧
        (fun k ↦ f (y (k + 1)) - ⨅ z, f z) =o[atTop] (fun k ↦ (τ (k + 1))⁻¹) ∧
        (fun k ↦ ‖gradient f (y (k + 1))‖) =o[atTop]
          (fun k ↦ (Real.sqrt (∑ l ∈ Finset.range (k + 1), τ l * lam l))⁻¹) ∧
        (∃ yStar : H, IsMinOn f Set.univ yStar ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yStar)))) := by
  dsimp only
  have hlam_pos : ∀ _ : ℕ, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hτ_zero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have hτ_succ : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := fun k ↦ by push_cast; ring
  have hy_rec : ∀ k : ℕ,
      (2⁻¹ : ℝ) ^ (k + 1) • y₀ =
        proxOp (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1 ((2⁻¹ : ℝ) ^ k • y₀) := fun k ↦ by
    rw [proxOp_half_norm_sq zero_lt_one, show (1 + 1 : ℝ) = 2 by norm_num, pow_succ', smul_smul]
  refine ⟨isAdmissibleObjective_half_norm_sq, hlam_pos, hτ_zero, hτ_succ,
    tendsto_natCast_atTop_atTop, hy_rec, ?_⟩
  exact proximalAlgorithm_convergence (f := fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
    isAdmissibleObjective_half_norm_sq (lam := fun _ ↦ 1) (τ := fun k ↦ (k : ℝ))
    hlam_pos hτ_zero hτ_succ tendsto_natCast_atTop_atTop
    (y := fun k ↦ (2⁻¹ : ℝ) ^ k • y₀) hy_rec

end DivergentConvergence

end Papers.arxiv_2301_00701
