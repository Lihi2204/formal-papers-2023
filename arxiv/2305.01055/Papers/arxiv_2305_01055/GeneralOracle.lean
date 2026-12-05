module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.Algorithms
public import Papers.arxiv_2305_01055.BoundedHessian

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# General-Case ISAD and Adaptive Penalty Oracle Fulfillment

This module formalizes the general-case `ISAD` algorithm and `General APO` analysis from Section 6
of `arXiv:2305.01055v2` under standard Lean axioms, without assuming global Hessian boundedness of
$h$.

## Main declarations

- `Papers.«arxiv-2305.01055».IsGeneralISADRun.beta_pos`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.beta_step_cases`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.beta_monotone`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.beta_eq_two_pow_mul_Ico`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.beta_eq_two_pow_mul`:
  positivity, doubling characterization, monotonicity, and $2^\kappa \beta_0$ update-count formula
  for the adaptive penalty sequence $\{\beta_t\}_{t \ge 0}$.
- `Papers.«arxiv-2305.01055».IsGeneralISADRun.zeta_monotone`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.xi_monotone`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.zeta_le_empiricalLipschitz_sq`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.xi_le_empiricalLipschitz_sq`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.tendsto_zeta_empiricalLipschitz_sq`,
  `Papers.«arxiv-2305.01055».IsGeneralISADRun.tendsto_xi_empiricalLipschitz_sq`:
  monotonicity, upper bounds, and convergence of $\zeta_t$ and $\xi_t$ to the squared empirical
  Lipschitz constants of $\nabla h + \nabla \phi$ and $\nabla \phi$.
- `Papers.«arxiv-2305.01055».exists_hessian_opNorm_bound_on_closedBall`,
  `Papers.«arxiv-2305.01055».exists_hessian_eigenvalue_bounds_on_closedBall`,
  `Papers.«arxiv-2305.01055».eEmpiricalLipschitz_gradient_ne_top_of_bounded`,
  `Papers.«arxiv-2305.01055».eEmpiricalLipschitz_gradient_add_ne_top_of_isBoundedTrajectory`:
  compact-ball Hessian operator-norm and extreme-eigenvalue bounds and finiteness of empirical
  Lipschitz constants for $C^2$ functions along bounded trajectories.
- `Papers.«arxiv-2305.01055».gradient_xSubproblemObj`,
  `Papers.«arxiv-2305.01055».hessianMatrix_xSubproblemObj_eq`,
  `Papers.«arxiv-2305.01055».strongConvexOn_xSubproblemObj_closedBall`,
  `Papers.«arxiv-2305.01055».xSubproblemObj_critical_decrease_on_closedBall`,
  `Papers.«arxiv-2305.01055».xSubproblemObj_secant_ratio_gt_of_critical`:
  gradient, Hessian decomposition, local strong convexity on $\mathcal{B}[0, D]$, and sufficient
  decrease at critical points of $g^{t+1}$.
- `Papers.«arxiv-2305.01055».generalISAD_isAdaptivePenaltySeq_of_tendsto`,
  `Papers.«arxiv-2305.01055».generalISAD_isAdaptivePenaltySeq_ae`:
  deterministic pathwise and stochastic almost-sure fulfillment of `IsAdaptivePenaltySeq` by
  `ISAD - General Case`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
- `\label{rem:1902}` and `\eqref{eq:beta_lower_bound}`:
  `IsGeneralISADRun.beta_step_cases`, `IsGeneralISADRun.beta_eq_two_pow_mul`,
  `IsGeneralISADRun.beta_monotone`.
- Compact-ball Weierstrass Hessian bounds and empirical Lipschitz finiteness:
  `exists_hessian_eigenvalue_bounds_on_closedBall`,
  `exists_hessian_opNorm_bound_on_closedBall`,
  `eEmpiricalLipschitz_gradient_ne_top_of_bounded`.
- `\eqref{eq:zeta_bounded_by_empirical_lipschitz}`–`\eqref{eq:xi_bounded_by_empirical_lipschitz}`:
  `IsGeneralISADRun.zeta_le_empiricalLipschitz_sq`,
  `IsGeneralISADRun.xi_le_empiricalLipschitz_sq`,
  `IsGeneralISADRun.tendsto_zeta_empiricalLipschitz_sq`,
  `IsGeneralISADRun.tendsto_xi_empiricalLipschitz_sq`.
- Local strong convexity of $g^{t+1}$ and `\eqref{eq:2024}`:
  `hessianMatrix_xSubproblemObj_eq`, `minEigenvalue_hessianMatrix_xSubproblemObj_ge`,
  `strongConvexOn_xSubproblemObj_closedBall`, `xSubproblemObj_critical_decrease_on_closedBall`.
- `\label{general_beta_oracle_fulfills_requirements}`:
  `generalISAD_isAdaptivePenaltySeq_of_tendsto`, `generalISAD_isAdaptivePenaltySeq_ae`.

See `README.md#formalization-notes` and `Papers/arxiv-2305.01055/Counterexamples.lean` for
discrepancy notes and counterexamples.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory PaperLib.Optimization.FirstOrder ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

private abbrev toDualCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry.toContinuousLinearMap

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · let : NeZero n := ⟨hn.ne'⟩
    have hsq := (gramMinEig_mul_norm_sq_le M v).2.trans_eq (by rw [gramMaxEig_eq_norm_sq])
    simpa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg M) (norm_nonneg v))] using Real.sqrt_le_sqrt hsq

private lemma opNorm_matrix_le_of_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin v‖ ≤ C * ‖v‖) :
    ‖M‖ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show M = 0 by ext i j; exact Fin.elim0 j, norm_zero]; exact hC
  · let : NeZero n := ⟨hn.ne'⟩
    let hH := Matrix.isHermitian_conjTranspose_mul_self M
    obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
    have hunorm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hu_sq : ‖M.toEuclideanLin u‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪M.toEuclideanLin u, M.toEuclideanLin u⟫_ℝ = ⟪u, (Mᴴ * M).toEuclideanLin u⟫_ℝ := by
        simpa using Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix (Fin m) (Fin m) ℝ) u
      rw [h1, hH.toEuclideanLin_eigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq,
        hunorm, one_pow, mul_one, ← gramMaxEig_eq_norm_sq, gramMaxEig_def, ← hi]; simp
    have hnorm_eq : ‖M‖ = ‖M.toEuclideanLin u‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using congr_arg Real.sqrt hu_sq.symm
    have hbu := hb u; rw [hunorm, mul_one] at hbu; exact hnorm_eq.trans_le hbu

private lemma hasFDerivAt_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + c)
      (innerSL ℝ ((Q + Qᵀ).toEuclideanLin y + b)) y := by
  let LQ := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  refine (((hasFDerivAt_id y).inner ℝ LQ.hasFDerivAt).add
    (innerSL ℝ b).hasFDerivAt |>.add_const c).congr_fderiv ?_
  ext w; have hadj := inner_toEuclideanLin_eq_transpose Q y w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply]
  change ⟪y, Q.toEuclideanLin w⟫_ℝ + ⟪w, LQ y⟫_ℝ + ⟪b, w⟫_ℝ = _
  rw [hadj, real_inner_comm (LQ y) w]
  change ⟪Qᵀ.toEuclideanLin y, w⟫_ℝ + ⟪Q.toEuclideanLin y, w⟫_ℝ + ⟪b, w⟫_ℝ =
    ⟪(Q + Qᵀ).toEuclideanLin y + b, w⟫_ℝ
  rw [map_add, LinearMap.add_apply, inner_add_left, inner_add_left]; ring

/-! ### 1. State Evolution, Monotonicity, and Doubling Formula of `generalAPO` -/

section OracleState

variable {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {P : EuclideanSpace ℝ (Fin n) → EReal} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
  {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β ζ ξ : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)}

/-- Every adaptive penalty iterate $\beta_t$ along `IsGeneralISADRun` is strictly positive. -/
theorem IsGeneralISADRun.beta_pos (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) (t : ℕ) :
    0 < β t := by
  rw [isGeneralISADRun_def] at hrun
  have hstep := (hrun.2.2.2 t).1; rw [isMetaISADStep_def] at hstep; exact hstep.1

/-- One-step recurrence for $\zeta_{t+1}$ along `IsGeneralISADRun`. -/
theorem IsGeneralISADRun.zeta_succ_eq (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) (t : ℕ) :
    ζ (t + 1) = if x (t + 1) = x t then ζ t
      else max (ζ t)
        (‖(gradient h (x (t + 1)) + gradient φ (x (t + 1))) -
            (gradient h (x t) + gradient φ (x t))‖ ^ 2 / ‖x (t + 1) - x t‖ ^ 2) := by
  rw [isGeneralISADRun_def] at hrun
  have hapo := (hrun.2.2.2 t).2; rw [generalAPO_def] at hapo; dsimp only at hapo
  have hvec : gradient h (x (t + 1)) + gradient φ (x (t + 1)) - gradient h (x t) -
      gradient φ (x t) = (gradient h (x (t + 1)) + gradient φ (x (t + 1))) -
        (gradient h (x t) + gradient φ (x t)) := by abel
  split_ifs at hapo with hx
  · simp only [Prod.mk.injEq] at hapo; simp [hx, hapo.2.1]
  · simp only [Prod.mk.injEq] at hapo; simp [hx, ← hvec, hapo.2.1]
  · simp only [Prod.mk.injEq] at hapo; simp [hx, ← hvec, hapo.2.1]
  · simp only [Prod.mk.injEq] at hapo; simp [hx, ← hvec, hapo.2.1]

/-- One-step recurrence for $\xi_{t+1}$ along `IsGeneralISADRun`. -/
theorem IsGeneralISADRun.xi_succ_eq (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) (t : ℕ) :
    ξ (t + 1) = if x (t + 1) = x t then ξ t
      else max (ξ t) (‖gradient φ (x (t + 1)) - gradient φ (x t)‖ ^ 2 / ‖x (t + 1) - x t‖ ^ 2) := by
  rw [isGeneralISADRun_def] at hrun
  have hapo := (hrun.2.2.2 t).2; rw [generalAPO_def] at hapo; dsimp only at hapo
  split_ifs at hapo with hx <;> simp only [Prod.mk.injEq] at hapo <;> simp [hx, hapo.2.2]

/-- The sequence $\{\zeta_t\}_{t \ge 0}$ generated by `IsGeneralISADRun` is nondecreasing. -/
theorem IsGeneralISADRun.zeta_monotone (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    Monotone ζ := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [hrun.zeta_succ_eq t]; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- The sequence $\{\xi_t\}_{t \ge 0}$ generated by `IsGeneralISADRun` is nondecreasing. -/
theorem IsGeneralISADRun.xi_monotone (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    Monotone ξ := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [hrun.xi_succ_eq t]; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- Every iterate $\zeta_t$ along `IsGeneralISADRun` is nonnegative. -/
theorem IsGeneralISADRun.zeta_nonneg (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) (t : ℕ) :
    0 ≤ ζ t := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  exact hrun'.2.1 ▸ hrun.zeta_monotone (Nat.zero_le t)

/-- Every iterate $\xi_t$ along `IsGeneralISADRun` is nonnegative. -/
theorem IsGeneralISADRun.xi_nonneg (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) (t : ℕ) :
    0 ≤ ξ t := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  exact hrun'.2.2.1 ▸ hrun.xi_monotone (Nat.zero_le t)

/-- Dichotomy and exact trigger condition for $\beta$-updates in `generalAPO`: at every iteration
$t$, either $\beta_{t+1} = \beta_t$ or $\beta_{t+1} = 2\beta_t$, and $\beta_{t+1} \ne \beta_t$ holds
if and only if $x_{t+1} \ne x_t$, $\tilde{\sigma}_{t+1} \ne 0$, and
$\frac{1}{4}\rho_t \le \frac{8(\zeta_{t+1} + \xi_{t+1} + \epsilon)}{\beta_t \tilde{\sigma}_{t+1}}$.
-/
theorem IsGeneralISADRun.beta_step_cases (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z)
    (t : ℕ) :
    let g := xSubproblemObj h φ (MBar (t + 1)) (y (t + 1)) (z t) (x t) (β t)
    (β (t + 1) = β t ∨ β (t + 1) = 2 * β t) ∧
      (β (t + 1) ≠ β t ↔
        x (t + 1) ≠ x t ∧ gramMinEig (MBar (t + 1)) ≠ 0 ∧
          (1 / 4 : ℝ) * (-(2 * (g (x (t + 1)) - g (x t))) / ‖x (t + 1) - x t‖ ^ 2) ≤
            (8 * (ζ (t + 1) + ξ (t + 1) + ε)) / (β t * gramMinEig (MBar (t + 1)))) := by
  intro g; have hβpos : 0 < β t := hrun.beta_pos t
  rw [isGeneralISADRun_def] at hrun
  have hapo := (hrun.2.2.2 t).2; rw [generalAPO_def] at hapo; dsimp only at hapo
  split_ifs at hapo with hx hσ hcond
  · simp only [Prod.mk.injEq] at hapo; exact ⟨Or.inl hapo.1, by simp [hapo.1, hx]⟩
  · simp only [Prod.mk.injEq] at hapo; exact ⟨Or.inl hapo.1, by simp [hapo.1, hσ]⟩
  · simp only [Prod.mk.injEq] at hapo; refine ⟨Or.inl hapo.1, ?_⟩
    rw [hapo.1, hapo.2.1, hapo.2.2]
    exact ⟨fun hne ↦ (hne rfl).elim, fun h ↦ (not_le_of_gt hcond h.2.2).elim⟩
  · simp only [Prod.mk.injEq] at hapo; refine ⟨Or.inr hapo.1, ?_⟩
    rw [hapo.1, hapo.2.1, hapo.2.2]
    exact ⟨fun _ ↦ ⟨hx, hσ, le_of_not_gt hcond⟩, fun _ ↦ by linarith⟩

/-- The adaptive penalty sequence $\{\beta_t\}_{t \ge 0}$ is nondecreasing. -/
theorem IsGeneralISADRun.beta_monotone (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    Monotone β := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hpos := hrun.beta_pos t; rcases (hrun.beta_step_cases t).1 with heq | htwo <;> linarith

private lemma finset_Ico_succ_right {s t : ℕ} (hst : s ≤ t) :
    Finset.Ico s (t + 1) = insert t (Finset.Ico s t) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

/-- Interval doubling formula: for $s \le t$, $\beta_t = 2^\kappa \beta_s$ where $\kappa$ is the
number of penalty updates on $[s, t)$. -/
theorem IsGeneralISADRun.beta_eq_two_pow_mul_Ico
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) {s t : ℕ} (hst : s ≤ t) :
    β t = (2 : ℝ) ^ ((Finset.Ico s t).filter (fun k ↦ β (k + 1) ≠ β k)).card * β s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [finset_Ico_succ_right hst, Finset.filter_insert]
    have ht_not_mem : t ∉ (Finset.Ico s t).filter (fun k ↦ β (k + 1) ≠ β k) := by
      simp [Finset.mem_Ico]
    split_ifs with hne
    · rcases (hrun.beta_step_cases t).1 with heq | htwo
      · exact (hne heq).elim
      · rw [Finset.card_insert_of_notMem ht_not_mem, pow_succ', htwo, ih]; ring
    · push Not at hne; rw [hne, ih]

/-- Cumulative doubling formula: after $t$ iterations, $\beta_t = 2^\kappa \beta_0$ where $\kappa$
is the number of indices $k < t$ at which $\beta_{k+1} \ne \beta_k$. -/
theorem IsGeneralISADRun.beta_eq_two_pow_mul (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z)
    (t : ℕ) :
    β t = (2 : ℝ) ^ ((Finset.range t).filter (fun k ↦ β (k + 1) ≠ β k)).card * β 0 := by
  simpa [Nat.Ico_zero_eq_range] using hrun.beta_eq_two_pow_mul_Ico (Nat.zero_le t)

end OracleState

/-! ### 2. Compact-Ball Hessian Bounds and Empirical Lipschitz Finiteness -/

section CompactBallBounds

/-- For a $C^2$ function $f : \mathbb{R}^n \to \mathbb{R}$, the Hessian matrix $\nabla^2 f(x)$ is
symmetric (`IsHermitian`). -/
theorem hessianMatrix_isHermitian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hessianMatrix f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (Optimization.hessianMatrix_isSymm hf.contDiffAt).eq]

private lemma norm_fderiv_fderiv_le_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ‖Optimization.hessianMatrix f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (norm_nonneg p)) fun q ↦ ?_
  rw [Real.norm_eq_abs, Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
    (Matrix.inner_toEuclideanCLM (Optimization.hessianMatrix f z) p q).symm, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm p _).trans ((mul_le_mul_of_nonneg_left
    (norm_toEuclideanLin_le _ q) (norm_nonneg p)).trans_eq (by ring))

private lemma l2_opNorm_le_dim_mul_sum_abs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ (n : ℝ) * ∑ i : Fin n, ∑ k : Fin n, |M i k| := by
  let S : ℝ := ∑ i : Fin n, ∑ k : Fin n, |M i k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  refine opNorm_matrix_le_of_toEuclideanLin_le M (by positivity) fun v ↦ ?_
  let w := M.toEuclideanLin v
  have hw_coord : ∀ j : Fin n, (w.ofLp j) ^ 2 ≤ (S * ‖v‖) ^ 2 := by
    intro j
    have hclm := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) M v j
    rw [Matrix.toEuclideanCLM_apply] at hclm
    have hcoord : w.ofLp j = ∑ k : Fin n, M j k * v.ofLp k := by simpa [w] using hclm
    have habs : |w.ofLp j| ≤ S * ‖v‖ := by
      rw [hcoord]
      calc |∑ k : Fin n, M j k * v.ofLp k|
          ≤ ∑ k : Fin n, |M j k * v.ofLp k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, |M j k| * |v.ofLp k| := by simp_rw [abs_mul]
        _ ≤ ∑ k : Fin n, |M j k| * ‖v‖ := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k) (abs_nonneg _)
        _ = (∑ k : Fin n, |M j k|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ S * ‖v‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i : Fin n ↦ ∑ k : Fin n, |M i k|)
              (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ j))
            (norm_nonneg v)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hsq : ‖w‖ ^ 2 ≤ ((n : ℝ) * S * ‖v‖) ^ 2 := by
    calc ‖w‖ ^ 2 = ∑ j : Fin n, (w.ofLp j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq w]; simp_rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin n, (S * ‖v‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ hw_coord j
      _ = (n : ℝ) * (S * ‖v‖) ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * (S * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
      _ = ((n : ℝ) * S * ‖v‖) ^ 2 := by ring
  simpa [w, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * S * ‖v‖)]
    using Real.sqrt_le_sqrt hsq

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_hessianMatrix_sub_norm_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun y ↦ ‖Optimization.hessianMatrix f y - Optimization.hessianMatrix f x‖)
      (nhds x) (nhds 0) := by
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hentry : ∀ i k : Fin n, Continuous (fun y ↦ Optimization.hessianMatrix f y i k) := by
    intro i k
    simp_rw [Optimization.hessianMatrix_apply]
    exact (hf2_cont.clm_apply continuous_const).clm_apply continuous_const
  let upper : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (n : ℝ) * ∑ i : Fin n, ∑ k : Fin n,
      |Optimization.hessianMatrix f y i k - Optimization.hessianMatrix f x i k|
  have hup_cont : Continuous upper := continuous_const.mul <|
    continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun k _ ↦
      ((hentry i k).sub continuous_const).abs
  have hup_x : upper x = 0 := by simp [upper]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ l2_opNorm_le_dim_mul_sum_abs _) (hup_x ▸ hup_cont.continuousAt.tendsto)

private lemma abs_minEigenvalue_sub_le_norm {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤ ‖A - B‖ := by
  have half : ∀ {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian),
      hP.minEigenvalue - hQ.minEigenvalue ≤ ‖P - Q‖ := by
    intro P Q hP hQ
    obtain ⟨i, hi⟩ := hQ.isLeast_range_eigenvalues_minEigenvalue.1
    let u : EuclideanSpace ℝ (Fin n) := hQ.eigenvectorBasis i
    have hunorm : ‖u‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i
    have huQ : ⟪u, Q.toEuclideanLin u⟫_ℝ = hQ.minEigenvalue := by
      dsimp only [u]; rw [hQ.toEuclideanLin_eigenvectorBasis, inner_smul_right,
        real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one, ← hi]; rfl
    have huP : hP.minEigenvalue ≤ ⟪u, P.toEuclideanLin u⟫_ℝ := by
      simpa [hunorm] using hP.minEigenvalue_mul_norm_sq_le_re_inner u
    have hdiff : ⟪u, P.toEuclideanLin u⟫_ℝ - ⟪u, Q.toEuclideanLin u⟫_ℝ =
        ⟪u, (P - Q).toEuclideanLin u⟫_ℝ := by rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    have hcs : ⟪u, (P - Q).toEuclideanLin u⟫_ℝ ≤ ‖P - Q‖ :=
      (real_inner_le_norm u ((P - Q).toEuclideanLin u)).trans
        ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (P - Q) u) (norm_nonneg u)).trans_eq
          (by rw [hunorm]; ring))
    linarith
  exact abs_sub_le_iff.mpr ⟨half hA hB, by simpa [norm_sub_rev] using half hB hA⟩

private lemma abs_maxEigenvalue_sub_le_norm {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.maxEigenvalue - hB.maxEigenvalue| ≤ ‖A - B‖ := by
  have half : ∀ {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian),
      hP.maxEigenvalue - hQ.maxEigenvalue ≤ ‖P - Q‖ := by
    intro P Q hP hQ
    obtain ⟨i, hi⟩ := hP.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : EuclideanSpace ℝ (Fin n) := hP.eigenvectorBasis i
    have hunorm : ‖u‖ = 1 := hP.eigenvectorBasis.orthonormal.1 i
    have huP : ⟪u, P.toEuclideanLin u⟫_ℝ = hP.maxEigenvalue := by
      dsimp only [u]; rw [hP.toEuclideanLin_eigenvectorBasis, inner_smul_right,
        real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one, ← hi]; rfl
    have huQ : ⟪u, Q.toEuclideanLin u⟫_ℝ ≤ hQ.maxEigenvalue := by
      simpa [hunorm] using hQ.re_inner_le_maxEigenvalue_mul_norm_sq u
    have hdiff : ⟪u, P.toEuclideanLin u⟫_ℝ - ⟪u, Q.toEuclideanLin u⟫_ℝ =
        ⟪u, (P - Q).toEuclideanLin u⟫_ℝ := by rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    have hcs : ⟪u, (P - Q).toEuclideanLin u⟫_ℝ ≤ ‖P - Q‖ :=
      (real_inner_le_norm u ((P - Q).toEuclideanLin u)).trans
        ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (P - Q) u) (norm_nonneg u)).trans_eq
          (by rw [hunorm]; ring))
    linarith
  exact abs_sub_le_iff.mpr ⟨half hA hB, by simpa [norm_sub_rev] using half hB hA⟩

/-- Weierstrass extreme-value attainment for the smallest and largest eigenvalues of
$\nabla^2 f(x)$ over the compact ball $\mathcal{B}[0, D]$ when $f \in C^2$ and $D \ge 0$. -/
theorem exists_hessian_eigenvalue_bounds_on_closedBall {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {D : ℝ} (hD : 0 ≤ D) :
    (∃ x_min ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
      IsMinOn (fun x ↦ (hessianMatrix_isHermitian hf x).minEigenvalue)
        (Metric.closedBall 0 D) x_min) ∧
    (∃ x_max ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
      IsMaxOn (fun x ↦ (hessianMatrix_isHermitian hf x).maxEigenvalue)
        (Metric.closedBall 0 D) x_max) := by
  have hmin_cont : Continuous (fun x ↦ (hessianMatrix_isHermitian hf x).minEigenvalue) := by
    rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (tendsto_hessianMatrix_sub_norm_zero hf x)
    rw [Real.norm_eq_abs]; exact abs_minEigenvalue_sub_le_norm _ _
  have hmax_cont : Continuous (fun x ↦ (hessianMatrix_isHermitian hf x).maxEigenvalue) := by
    rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (tendsto_hessianMatrix_sub_norm_zero hf x)
    rw [Real.norm_eq_abs]; exact abs_maxEigenvalue_sub_le_norm _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hD⟩
  exact ⟨(isCompact_closedBall 0 D).exists_isMinOn hne hmin_cont.continuousOn,
    (isCompact_closedBall 0 D).exists_isMaxOn hne hmax_cont.continuousOn⟩

/-- Compact-ball Hessian operator-norm and gradient Lipschitz bound for a $C^2$ function
$f : \mathbb{R}^n \to \mathbb{R}$ on $\mathcal{B}[0, D]$. -/
theorem exists_hessian_opNorm_bound_on_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (D : ℝ) :
    ∃ L ≥ (0 : ℝ),
      (∀ x ∈ Metric.closedBall 0 D, ‖Optimization.hessianMatrix f x‖ ≤ L) ∧
      ∀ u ∈ Metric.closedBall 0 D, ∀ v ∈ Metric.closedBall 0 D,
        ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖ := by
  rcases lt_or_ge D 0 with hDneg | hD
  · refine ⟨0, le_rfl, fun x hx ↦ ?_, fun u hu _ _ ↦ ?_⟩ <;> exfalso
    · rw [Metric.mem_closedBall] at hx; linarith [dist_nonneg (x := x) (y := 0)]
    · rw [Metric.mem_closedBall] at hu; linarith [dist_nonneg (x := u) (y := 0)]
  · have hnorm_cont : Continuous (fun x ↦ ‖Optimization.hessianMatrix f x‖) := by
      rw [continuous_iff_continuousAt]; intro x
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
        (tendsto_hessianMatrix_sub_norm_zero hf x)
      rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hD⟩
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall 0 D).exists_isMaxOn hne hnorm_cont.continuousOn
    let L : ℝ := ‖Optimization.hessianMatrix f x₀‖
    have hf2_le : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
        ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L := fun z hz ↦
      (norm_fderiv_fderiv_le_hessianMatrix f z).trans (hx₀ hz)
    have hf2_diff : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
        DifferentiableAt ℝ (fderiv ℝ f) z := fun z _ ↦
      ((hf.contDiffAt (x := z)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine ⟨L, norm_nonneg _, fun x hx ↦ hx₀ hx, fun u hu v hv ↦ ?_⟩
    have hfderiv_lip := Convex.norm_image_sub_le_of_norm_fderiv_le hf2_diff hf2_le
      (convex_closedBall 0 D) hv hu
    have hgrad_norm : ‖gradient f u - gradient f v‖ = ‖fderiv ℝ f u - fderiv ℝ f v‖ := by
      change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f u) -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f v)‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rwa [hgrad_norm]

/-- Uniform finite empirical Lipschitz bound of $\nabla f$ along any norm-bounded sequence when
$f \in C^2$. -/
theorem exists_empiricalLipschitz_gradient_le_of_bounded {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hx : ∃ D : ℝ, ∀ t : ℕ, ‖x t‖ ≤ D) :
    eEmpiricalLipschitz (gradient f) x ≠ ⊤ ∧
      ∃ L ≥ (0 : ℝ), empiricalLipschitz (gradient f) x ≤ L := by
  obtain ⟨D, hD⟩ := hx
  obtain ⟨L, hL0, -, hlip⟩ := exists_hessian_opNorm_bound_on_closedBall hf D
  have hmem : ∀ t, x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D := fun t ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD t
  obtain ⟨he, hr⟩ :=
    eEmpiricalLipschitz_le_of_bound hL0 fun t ↦ hlip (x (t + 1)) (hmem (t + 1)) (x t) (hmem t)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he, L, hL0, hr⟩

/-- Finiteness (`≠ ⊤`) of the extended empirical Lipschitz constant of $\nabla f$ along any
norm-bounded sequence when $f \in C^2$. -/
theorem eEmpiricalLipschitz_gradient_ne_top_of_bounded {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hx : ∃ D : ℝ, ∀ t : ℕ, ‖x t‖ ≤ D) :
    eEmpiricalLipschitz (gradient f) x ≠ ⊤ :=
  (exists_empiricalLipschitz_gradient_le_of_bounded hf hx).1

/-- Finiteness (`≠ ⊤`) of the extended empirical Lipschitz constants of $\nabla h + \nabla \phi$
and $\nabla \phi$ along a bounded primal-dual trajectory when $h, \phi \in C^2$. -/
theorem eEmpiricalLipschitz_gradient_add_ne_top_of_isBoundedTrajectory {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hbdd : IsBoundedTrajectory x y z) :
    eEmpiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ≠ ⊤ ∧
      eEmpiricalLipschitz (gradient φ) x ≠ ⊤ := by
  obtain ⟨D, -, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
  have hx : ∃ D : ℝ, ∀ t : ℕ, ‖x t‖ ≤ D := ⟨D, fun t ↦ (hD t).1⟩
  have hgrad_sum : (fun u ↦ gradient h u + gradient φ u) = gradient (h + φ) :=
    funext fun u ↦ (TauCeti.gradient_add (hh.differentiable (by norm_num) u)
      (hφ.differentiable (by norm_num) u)).symm
  rw [hgrad_sum]
  exact ⟨eEmpiricalLipschitz_gradient_ne_top_of_bounded (hh.add hφ) hx,
    eEmpiricalLipschitz_gradient_ne_top_of_bounded hφ hx⟩

end CompactBallBounds

/-! ### 3. Convergence of $\zeta_t$ and $\xi_t$ to Squared Empirical Lipschitz Constants -/

section SecantEstimators

private lemma running_sq_secant_le_empiricalLipschitz_sq {E G : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup G] {F : E → G} {x : ℕ → E} {s : ℕ → ℝ} (hs0 : s 0 = 0)
    (hstep_eq : ∀ t, x (t + 1) = x t → s (t + 1) = s t)
    (hstep_ne : ∀ t, x (t + 1) ≠ x t →
      s (t + 1) = max (s t) (‖F (x (t + 1)) - F (x t)‖ ^ 2 / ‖x (t + 1) - x t‖ ^ 2))
    (hfin : eEmpiricalLipschitz F x ≠ ⊤) (t : ℕ) :
    s t ≤ empiricalLipschitz F x ^ 2 := by
  induction t with
  | zero => rw [hs0]; positivity
  | succ t ih =>
    by_cases hne : x (t + 1) = x t
    · rw [hstep_eq t hne]; exact ih
    · rw [hstep_ne t hne]; refine max_le ih ?_
      have hpos : 0 < ‖x (t + 1) - x t‖ := norm_sub_pos_iff.mpr hne
      have hsec := norm_sub_le_empiricalLipschitz_mul F hfin t
      have hsq : ‖F (x (t + 1)) - F (x t)‖ ^ 2 ≤
          empiricalLipschitz F x ^ 2 * ‖x (t + 1) - x t‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hsec 2).trans_eq (by ring)
      exact (div_le_iff₀ (sq_pos_of_pos hpos)).mpr hsq

private lemma tendsto_running_sq_secant_empiricalLipschitz_sq {E G : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup G] {F : E → G} {x : ℕ → E} {s : ℕ → ℝ} (hs0 : s 0 = 0)
    (hstep_eq : ∀ t, x (t + 1) = x t → s (t + 1) = s t)
    (hstep_ne : ∀ t, x (t + 1) ≠ x t →
      s (t + 1) = max (s t) (‖F (x (t + 1)) - F (x t)‖ ^ 2 / ‖x (t + 1) - x t‖ ^ 2))
    (hfin : eEmpiricalLipschitz F x ≠ ⊤) :
    Filter.Tendsto s Filter.atTop (nhds (empiricalLipschitz F x ^ 2)) := by
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun t ↦ by
    by_cases hne : x (t + 1) = x t
    · rw [hstep_eq t hne]
    · rw [hstep_ne t hne]; exact le_max_left _ _
  have hs_nn : ∀ t, 0 ≤ s t := fun t ↦ hs0 ▸ hs_mono (Nat.zero_le t)
  have hs_ub : ∀ t, s t ≤ empiricalLipschitz F x ^ 2 :=
    running_sq_secant_le_empiricalLipschitz_sq hs0 hstep_eq hstep_ne hfin
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun t ↦ (hs_ub t).trans_lt hb⟩
  rcases lt_or_ge a 0 with ha_neg | ha0
  · exact Filter.Eventually.of_forall fun t ↦ ha_neg.trans_le (hs_nn t)
  · have hL_nn : 0 ≤ empiricalLipschitz F x := empiricalLipschitz_nonneg F x
    have hsqrt_lt : Real.sqrt a < empiricalLipschitz F x := by
      simpa [Real.sqrt_sq hL_nn] using Real.sqrt_lt_sqrt ha0 ha
    rw [empiricalLipschitz_def] at hsqrt_lt
    have hofReal_lt : ENNReal.ofReal (Real.sqrt a) < eEmpiricalLipschitz F x :=
      (ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg a) hfin).mpr hsqrt_lt
    rw [eEmpiricalLipschitz_def] at hofReal_lt
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hofReal_lt
    obtain ⟨hne, hratio_lt⟩ := lt_iSup_iff.mp hk
    have hsec_gt : Real.sqrt a < ‖F (x (k + 1)) - F (x k)‖ / ‖x (k + 1) - x k‖ :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg a) |>.mp hratio_lt
    have ha_lt_sq : a < ‖F (x (k + 1)) - F (x k)‖ ^ 2 / ‖x (k + 1) - x k‖ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hsec_gt (Real.sqrt_nonneg a) two_ne_zero
      rwa [Real.sq_sqrt ha0, div_pow] at hsq
    have hle_sk1 : ‖F (x (k + 1)) - F (x k)‖ ^ 2 / ‖x (k + 1) - x k‖ ^ 2 ≤ s (k + 1) := by
      rw [hstep_ne k hne]; exact le_max_right _ _
    exact Filter.eventually_atTop.mpr ⟨k + 1, fun t ht ↦
      (ha_lt_sq.trans_le hle_sk1).trans_le (hs_mono ht)⟩

variable {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {P : EuclideanSpace ℝ (Fin n) → EReal} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
  {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β ζ ξ : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)}

/-- For all $t$, $\zeta_t \le L^e_{\nabla h + \nabla \phi}(\{x_k\})^2$ whenever the extended
empirical Lipschitz constant of $\nabla h + \nabla \phi$ is finite. -/
theorem IsGeneralISADRun.zeta_le_empiricalLipschitz_sq
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z)
    (hfin : eEmpiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ≠ ⊤) (t : ℕ) :
    ζ t ≤ empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  exact running_sq_secant_le_empiricalLipschitz_sq hrun'.2.1
    (fun k hk ↦ by simp [hrun.zeta_succ_eq k, hk])
    (fun k hk ↦ by simp [hrun.zeta_succ_eq k, hk]) hfin t

/-- For all $t$, $\xi_t \le L^e_{\nabla \phi}(\{x_k\})^2$ whenever the extended empirical Lipschitz
constant of $\nabla \phi$ is finite. -/
theorem IsGeneralISADRun.xi_le_empiricalLipschitz_sq
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z)
    (hfin : eEmpiricalLipschitz (gradient φ) x ≠ ⊤) (t : ℕ) :
    ξ t ≤ empiricalLipschitz (gradient φ) x ^ 2 := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  exact running_sq_secant_le_empiricalLipschitz_sq hrun'.2.2.1
    (fun k hk ↦ by simp [hrun.xi_succ_eq k, hk])
    (fun k hk ↦ by simp [hrun.xi_succ_eq k, hk]) hfin t

/-- Convergence $\lim_{t \to \infty} \zeta_t = L^e_{\nabla h + \nabla \phi}(\{x_k\})^2$ along a
bounded trajectory when $h, \phi \in C^2$. -/
theorem IsGeneralISADRun.tendsto_zeta_empiricalLipschitz_sq
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    Filter.Tendsto ζ Filter.atTop
      (nhds (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2)) := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  have hfin := (eEmpiricalLipschitz_gradient_add_ne_top_of_isBoundedTrajectory hh hφ hbdd).1
  exact tendsto_running_sq_secant_empiricalLipschitz_sq hrun'.2.1
    (fun k hk ↦ by simp [hrun.zeta_succ_eq k, hk])
    (fun k hk ↦ by simp [hrun.zeta_succ_eq k, hk]) hfin

/-- Convergence $\lim_{t \to \infty} \xi_t = L^e_{\nabla \phi}(\{x_k\})^2$ along a bounded
trajectory when $\phi \in C^2$. -/
theorem IsGeneralISADRun.tendsto_xi_empiricalLipschitz_sq
    (hφ : ContDiff ℝ 2 φ) (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    Filter.Tendsto ξ Filter.atTop (nhds (empiricalLipschitz (gradient φ) x ^ 2)) := by
  have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
  obtain ⟨D, -, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
  have hfin := eEmpiricalLipschitz_gradient_ne_top_of_bounded hφ ⟨D, fun t ↦ (hD t).1⟩
  exact tendsto_running_sq_secant_empiricalLipschitz_sq hrun'.2.2.1
    (fun k hk ↦ by simp [hrun.xi_succ_eq k, hk])
    (fun k hk ↦ by simp [hrun.xi_succ_eq k, hk]) hfin

end SecantEstimators

/-! ### 4. Gradient, Hessian, Local Strong Convexity, and Critical Decrease of $g^{t+1}$ -/

section SubproblemStrongConvexity

private lemma hessianMatrix_add_eq {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (f₁ + f₂) x =
      Optimization.hessianMatrix f₁ x + Optimization.hessianMatrix f₂ x := by
  have hd₁ : Differentiable ℝ f₁ := hf₁.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ f₂ := hf₂.differentiable (by norm_num)
  have hf1 : fderiv ℝ (f₁ + f₂) = fderiv ℝ f₁ + fderiv ℝ f₂ := by
    ext y w; exact ((hd₁ y).hasFDerivAt.add (hd₂ y).hasFDerivAt).fderiv ▸ rfl
  have h2₁ := ((hf₁.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have h2₂ := ((hf₂.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hf2 : fderiv ℝ (fderiv ℝ (f₁ + f₂)) x =
      fderiv ℝ (fderiv ℝ f₁) x + fderiv ℝ (fderiv ℝ f₂) x := by
    rw [hf1]; exact (h2₁.hasFDerivAt.add h2₂.hasFDerivAt).fderiv
  ext j k; simp [Optimization.hessianMatrix_apply, hf2]

/-- Expansion of `xSubproblemObj` when $\phi$ is differentiable at $x_{\mathrm{curr}}$. -/
theorem xSubproblemObj_eq_of_differentiableAt {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hφ : DifferentiableAt ℝ φ xCurr) (x : EuclideanSpace ℝ (Fin n)) :
    xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr x =
      h x + φ x +
        ⟪x, ((βCurr / 2) • (MBarNextᵀ * MBarNext)).toEuclideanLin x⟫_ℝ +
        ⟪-(βCurr • MBarNextᵀ.toEuclideanLin yNext + MBarNextᵀ.toEuclideanLin zCurr +
          gradient φ xCurr), x⟫_ℝ +
        ((βCurr / 2) * ‖yNext‖ ^ 2 - φ xCurr + ⟪gradient φ xCurr, xCurr⟫_ℝ) := by
  have hbreg : bregmanDivergence φ x xCurr =
      φ x - φ xCurr - ⟪gradient φ xCurr, x - xCurr⟫_ℝ := by
    simpa using (hasGradientAt_iff_hasFDerivAt_innerSL.mp hφ.hasGradientAt).bregmanDivergence_eq x
  have hgram : ⟪x, ((βCurr / 2) • (MBarNextᵀ * MBarNext)).toEuclideanLin x⟫_ℝ =
      (βCurr / 2) * ‖MBarNext.toEuclideanLin x‖ ^ 2 := by
    have h1 : ⟪x, (MBarNextᵀ * MBarNext).toEuclideanLin x⟫_ℝ = ‖MBarNext.toEuclideanLin x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa using (Matrix.inner_toEuclideanLin_toEuclideanLin MBarNext 1 x).symm
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, h1]
  have hyx : ⟪MBarNext.toEuclideanLin x, yNext⟫_ℝ = ⟪MBarNextᵀ.toEuclideanLin yNext, x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose]
  rw [xSubproblemObj_def, hbreg, hgram, norm_sub_sq_real (MBarNext.toEuclideanLin x) yNext,
    inner_toEuclideanLin_eq_transpose MBarNext zCurr x, hyx]
  simp only [inner_neg_left, inner_add_left, inner_smul_left, inner_sub_right,
    RCLike.conj_to_real]; ring

/-- Smoothness preservation of `xSubproblemObj`: if $h, \phi \in C^k$ with $k \ge 1$, then
$g^{t+1} \in C^k$. -/
theorem contDiff_xSubproblemObj {n : ℕ} {k : WithTop ℕ∞}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hh : ContDiff ℝ k h) (hφ : ContDiff ℝ k φ) (hk : 1 ≤ k) :
    ContDiff ℝ k (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) := by
  have hφ_diff : DifferentiableAt ℝ φ xCurr := hφ.differentiable (by positivity) xCurr
  let LQ := Matrix.toEuclideanCLM (𝕜 := ℝ) ((βCurr / 2) • (MBarNextᵀ * MBarNext))
  let b := -(βCurr • MBarNextᵀ.toEuclideanLin yNext + MBarNextᵀ.toEuclideanLin zCurr +
    gradient φ xCurr)
  rw [funext (xSubproblemObj_eq_of_differentiableAt MBarNext yNext zCurr xCurr βCurr hφ_diff)]
  exact (((hh.add hφ).add (contDiff_id.inner ℝ LQ.contDiff)).add
    (innerSL ℝ b).contDiff).add contDiff_const

/-- Exact `HasGradientAt` formula for `xSubproblemObj`. -/
theorem hasGradientAt_xSubproblemObj {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr x : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x)
    (hφCurr : DifferentiableAt ℝ φ xCurr) :
    HasGradientAt (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr)
      (gradient h x + gradient φ x +
        βCurr • MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin x - yNext) -
        MBarNextᵀ.toEuclideanLin zCurr - gradient φ xCurr) x := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (βCurr / 2) • (MBarNextᵀ * MBarNext)
  let b := -(βCurr • MBarNextᵀ.toEuclideanLin yNext + MBarNextᵀ.toEuclideanLin zCurr +
    gradient φ xCurr)
  let c := (βCurr / 2) * ‖yNext‖ ^ 2 - φ xCurr + ⟪gradient φ xCurr, xCurr⟫_ℝ
  have hQsym : Q + Qᵀ = βCurr • (MBarNextᵀ * MBarNext) := by
    have hsym : (MBarNextᵀ * MBarNext)ᵀ = MBarNextᵀ * MBarNext := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    dsimp only [Q]; rw [Matrix.transpose_smul, hsym, ← add_smul]; norm_num
  have hmul : (MBarNextᵀ * MBarNext).toEuclideanLin x =
      MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin x) :=
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp MBarNextᵀ MBarNext).symm
  have hf_h := hasGradientAt_iff_hasFDerivAt_innerSL.mp hh.hasGradientAt
  have hf_φ := hasGradientAt_iff_hasFDerivAt_innerSL.mp hφ.hasGradientAt
  have hq := hasFDerivAt_quadForm Q b c x
  have hgrad_eq : gradient h x + gradient φ x + ((Q + Qᵀ).toEuclideanLin x + b) =
      gradient h x + gradient φ x +
        βCurr • MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin x - yNext) -
        MBarNextᵀ.toEuclideanLin zCurr - gradient φ xCurr := by
    rw [hQsym, map_smul, LinearMap.smul_apply, hmul]
    dsimp only [b]; rw [map_sub, smul_sub]; abel
  rw [hasGradientAt_iff_hasFDerivAt_innerSL,
    funext (xSubproblemObj_eq_of_differentiableAt MBarNext yNext zCurr xCurr βCurr hφCurr)]
  have hsum : HasFDerivAt
      (fun u ↦ (h u + φ u) + (⟪u, Q.toEuclideanLin u⟫_ℝ + ⟪b, u⟫_ℝ + c))
      (innerSL ℝ (gradient h x) + innerSL ℝ (gradient φ x) +
        innerSL ℝ ((Q + Qᵀ).toEuclideanLin x + b)) x := (hf_h.add hf_φ).add hq
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by dsimp; ring))
    |>.congr_fderiv ?_
  ext w; rw [← hgrad_eq]
  simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- Gradient formula $\nabla g^{t+1}(x) = \nabla h(x) + \nabla \phi(x) + \beta_t (\bar{M}^{t+1})^T
(\bar{M}^{t+1} x - y_{t+1}) - (\bar{M}^{t+1})^T z_t - \nabla \phi(x_t)$. -/
theorem gradient_xSubproblemObj {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr x : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x)
    (hφCurr : DifferentiableAt ℝ φ xCurr) :
    gradient (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) x =
      gradient h x + gradient φ x +
        βCurr • MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin x - yNext) -
        MBarNextᵀ.toEuclideanLin zCurr - gradient φ xCurr :=
  (hasGradientAt_xSubproblemObj MBarNext yNext zCurr xCurr x βCurr hh hφ hφCurr).gradient

/-- Hessian decomposition $\nabla^2 g^{t+1}(x) = \nabla^2 h(x) + \nabla^2 \phi(x) +
\beta_t (\bar{M}^{t+1})^T \bar{M}^{t+1}$ for $C^2$ functions $h$ and $\phi$. -/
theorem hessianMatrix_xSubproblemObj_eq {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr x : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) :
    Optimization.hessianMatrix (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) x =
      Optimization.hessianMatrix h x + Optimization.hessianMatrix φ x +
        βCurr • (MBarNextᵀ * MBarNext) := by
  let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr
  let A : Matrix (Fin n) (Fin n) ℝ := βCurr • (MBarNextᵀ * MBarNext)
  let LA : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (toDualCLM n).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
  let b := -(βCurr • MBarNextᵀ.toEuclideanLin yNext + MBarNextᵀ.toEuclideanLin zCurr +
    gradient φ xCurr)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hh_diff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hfderiv_g : fderiv ℝ g = fun y ↦ fderiv ℝ h y + fderiv ℝ φ y + LA y + innerSL ℝ b := by
    ext y w
    have hg_grad := hasGradientAt_xSubproblemObj MBarNext yNext zCurr xCurr y βCurr
      (hh_diff y) (hφ_diff y) (hφ_diff xCurr)
    have hf_g := hasGradientAt_iff_hasFDerivAt_innerSL.mp hg_grad
    have hf_h := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hh_diff y).hasGradientAt
    have hf_φ := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ_diff y).hasGradientAt
    have hcomp : (MBarNextᵀ * MBarNext).toEuclideanLin y =
        MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin y) :=
      WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec y.ofLp MBarNextᵀ MBarNext).symm
    have hmul : A.toEuclideanLin y =
        βCurr • MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin y) := by
      dsimp only [A]; rw [map_smul, LinearMap.smul_apply, hcomp]
    have hLA : (LA y) w = ⟪A.toEuclideanLin y, w⟫_ℝ := rfl
    rw [hf_g.fderiv, add_apply, add_apply, add_apply, hf_h.fderiv, hf_φ.fderiv, hLA, hmul]
    simp only [sub_apply, innerSL_apply_apply, b, map_sub, smul_sub, inner_add_left,
      inner_sub_left, inner_neg_left]; ring
  have hh2 := ((hh.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hφ2 := ((hφ.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hfderiv2 : fderiv ℝ (fderiv ℝ g) x =
      fderiv ℝ (fderiv ℝ h) x + fderiv ℝ (fderiv ℝ φ) x + LA := by
    rw [hfderiv_g]
    exact (((hh2.hasFDerivAt.add hφ2.hasFDerivAt).add LA.hasFDerivAt).add_const
      (innerSL ℝ b)).fderiv
  have hAsym : Aᵀ = A := by
    dsimp only [A]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext j k
  rw [Optimization.hessianMatrix_apply, hfderiv2]
  simp only [add_apply, Matrix.add_apply, Optimization.hessianMatrix_apply]
  congr 1
  change ⟪A.toEuclideanLin (EuclideanSpace.single j 1), EuclideanSpace.single k 1⟫_ℝ = A j k
  have h1 :
      ⟪A.toEuclideanLin (EuclideanSpace.single j 1), EuclideanSpace.single k 1⟫_ℝ = A k j := by
    rw [real_inner_comm]
    change ⟪EuclideanSpace.single k 1,
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j 1)⟫_ℝ = A k j
    rw [Matrix.inner_toEuclideanCLM]
    simp [Matrix.mulVec_single, mul_one, dotProduct_comm]
  have htr : A k j = Aᵀ j k := rfl
  rw [h1, htr, hAsym]

/-- Minimum-eigenvalue superadditivity
$\lambda_{\min}(\nabla^2 g^{t+1}(x)) \ge \lambda_{\min}(\nabla^2 (h + \phi)(x)) +
\beta_t \lambda_{\min}((\bar{M}^{t+1})^T \bar{M}^{t+1})$ when $\beta_t \ge 0$. -/
theorem minEigenvalue_hessianMatrix_xSubproblemObj_ge {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr x : EuclideanSpace ℝ (Fin n)) {βCurr : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hβ : 0 ≤ βCurr) :
    let hHg := hessianMatrix_isHermitian
      (contDiff_xSubproblemObj MBarNext yNext zCurr xCurr βCurr hh hφ (by norm_num)) x
    let hHsum := hessianMatrix_isHermitian (hh.add hφ) x
    hHsum.minEigenvalue + βCurr * gramMinEig MBarNext ≤ hHg.minEigenvalue := by
  intro hHg hHsum
  let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr
  obtain ⟨i, hi⟩ := hHg.isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ (Fin n) := hHg.eigenvectorBasis i
  have hunorm : ‖u‖ = 1 := hHg.eigenvectorBasis.orthonormal.1 i
  have hug : ⟪u, (Optimization.hessianMatrix g x).toEuclideanLin u⟫_ℝ = hHg.minEigenvalue := by
    dsimp only [u]; rw [hHg.toEuclideanLin_eigenvectorBasis, inner_smul_right,
      real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one, ← hi]; rfl
  have hdecomp : Optimization.hessianMatrix g x =
      Optimization.hessianMatrix (h + φ) x + βCurr • (MBarNextᵀ * MBarNext) := by
    rw [hessianMatrix_add_eq hh hφ x]
    exact hessianMatrix_xSubproblemObj_eq MBarNext yNext zCurr xCurr x βCurr hh hφ
  have hgram :
      ⟪u, (MBarNextᵀ * MBarNext).toEuclideanLin u⟫_ℝ = ‖MBarNext.toEuclideanLin u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using (Matrix.inner_toEuclideanLin_toEuclideanLin MBarNext 1 u).symm
  have h1 :
      hHsum.minEigenvalue ≤ ⟪u, (Optimization.hessianMatrix (h + φ) x).toEuclideanLin u⟫_ℝ := by
    have hraw := hHsum.minEigenvalue_mul_norm_sq_le_re_inner u
    change hHsum.minEigenvalue * ‖u‖ ^ 2 ≤
      ⟪u, (Optimization.hessianMatrix (h + φ) x).toEuclideanLin u⟫_ℝ at hraw
    rwa [hunorm, one_pow, mul_one] at hraw
  have h2 : gramMinEig MBarNext ≤ ‖MBarNext.toEuclideanLin u‖ ^ 2 := by
    simpa [hunorm] using (gramMinEig_mul_norm_sq_le MBarNext u).1
  rw [← hug, hdecomp, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, hgram]
  nlinarith

private lemma line_deriv2_of_contDiff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (u w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (u + r • w)) (⟪gradient g (u + s • w), w⟫_ℝ) s ∧
    HasDerivAt (fun r : ℝ ↦ ⟪gradient g (u + r • w), w⟫_ℝ)
      (w.ofLp ⬝ᵥ (Optimization.hessianMatrix g (u + s • w) *ᵥ w.ofLp)) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ u + r • w) w s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add u
  have hf_eq : ∀ y, fderiv ℝ g y w = ⟪gradient g y, w⟫_ℝ := fun y ↦ by
    have hf := hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hg.differentiable (by norm_num) y).hasGradientAt
    rw [hf.fderiv, innerSL_apply_apply]
  have hd1 : HasDerivAt (fun r : ℝ ↦ g (u + r • w)) (⟪gradient g (u + s • w), w⟫_ℝ) s := by
    rw [← hf_eq (u + s • w)]
    exact ((hg.differentiable (by norm_num) (u + s • w)).hasFDerivAt).comp_hasDerivAt s hline
  let φ_line : ℝ → ℝ := fun r ↦ fderiv ℝ g (u + r • w) w
  have hd2 : HasDerivAt φ_line
      (w.ofLp ⬝ᵥ (Optimization.hessianMatrix g (u + s • w) *ᵥ w.ofLp)) s := by
    have hf2 := ((hg.contDiffAt (x := u + s • w)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    simpa [φ_line, Optimization.fderiv_fderiv_eq_dotProduct_mulVec] using
      (hf2.hasFDerivAt.comp_hasDerivAt s hline).clm_apply (hasDerivAt_const s w)
  rw [show (fun r : ℝ ↦ ⟪gradient g (u + r • w), w⟫_ℝ) = φ_line from
    funext fun r ↦ (hf_eq (u + r • w)).symm]
  exact ⟨hd1, hd2⟩

/-- Local $(\beta_t \tilde{\sigma}_{t+1} - L)$-strong convexity of $g^{t+1}$ on the closed ball
$\mathcal{B}[0, D]$ when $\|\nabla^2(h + \phi)(x)\| \le L$ on $\mathcal{B}[0, D]$ and
$\beta_t \ge 0$. -/
theorem strongConvexOn_xSubproblemObj_closedBall {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) {βCurr D L : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hβ : 0 ≤ βCurr)
    (hL : ∀ x ∈ Metric.closedBall 0 D, ‖Optimization.hessianMatrix (h + φ) x‖ ≤ L) :
    StrongConvexOn (Metric.closedBall 0 D) (βCurr * gramMinEig MBarNext - L)
      (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) := by
  let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_xSubproblemObj MBarNext yNext zCurr xCurr βCurr hh hφ (by norm_num)
  have hg_grad : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
      HasGradientAt g (gradient g z) z := fun z _ ↦
    (hg_cd.differentiable (by norm_num) z).hasGradientAt
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_closedBall 0 D) hg_grad]
  intro u hu v hv; let w := v - u
  let ψ : ℝ → ℝ := fun s ↦ g (u + s • w)
  let ψ' : ℝ → ℝ := fun s ↦ ⟪gradient g (u + s • w), w⟫_ℝ
  let ψ'' : ℝ → ℝ := fun s ↦
    w.ofLp ⬝ᵥ (Optimization.hessianMatrix g (u + s • w) *ᵥ w.ofLp)
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s ∧ HasDerivAt ψ' (ψ'' s) s :=
    fun s _ ↦ line_deriv2_of_contDiff hg_cd u w s
  have hm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((βCurr * gramMinEig MBarNext - L) * ‖w‖ ^ 2) ≤ ψ'' s := by
    intro s hs
    have hmem : u + s • w ∈ Metric.closedBall 0 D := by
      have hconv : (1 - s) • u + s • v = u + s • w := by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hconv]; exact (convex_closedBall 0 D) hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hquad_eq : ψ'' s =
        w.ofLp ⬝ᵥ (Optimization.hessianMatrix (h + φ) (u + s • w) *ᵥ w.ofLp) +
          βCurr * ‖MBarNext.toEuclideanLin w‖ ^ 2 := by
      dsimp only [ψ'', g]
      rw [hessianMatrix_xSubproblemObj_eq MBarNext yNext zCurr xCurr (u + s • w) βCurr hh hφ,
        ← hessianMatrix_add_eq hh hφ (u + s • w), Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 2
      rw [(Matrix.inner_toEuclideanCLM (MBarNextᵀ * MBarNext) w w).symm,
        Matrix.toEuclideanCLM_apply, ← real_inner_self_eq_norm_sq]
      simpa using (Matrix.inner_toEuclideanLin_toEuclideanLin MBarNext 1 w).symm
    let H := Optimization.hessianMatrix (h + φ) (u + s • w)
    have hHnorm : ‖H‖ ≤ L := hL _ hmem
    have habs : |⟪w, H.toEuclideanLin w⟫_ℝ| ≤ L * ‖w‖ ^ 2 :=
      (abs_real_inner_le_norm w _).trans
        ((mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le H w).trans
          (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg w))) (norm_nonneg w)).trans_eq (by ring))
    have hquad_lo : -L * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) := by
      rw [(Matrix.inner_toEuclideanCLM H w w).symm, Matrix.toEuclideanCLM_apply]
      linarith [(abs_le.mp habs).1]
    have hgram_lo := (gramMinEig_mul_norm_sq_le MBarNext w).1
    rw [hquad_eq]; nlinarith
  have hsc_line : StrongConvexOn (Set.Icc (0 : ℝ) 1)
      ((βCurr * gramMinEig MBarNext - L) * ‖w‖ ^ 2) ψ :=
    strongConvexOn_of_deriv2_ge (convex_Icc 0 1) (fun s hs ↦ (hd s hs).1)
      (fun s hs ↦ (hd s hs).2) hm
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_Icc (0 : ℝ) 1)
    fun s hs ↦ (hd s hs).1.hasGradientAt').mp hsc_line
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  have hψ0 : ψ 0 = g u := by simp [ψ]
  have hψ1 : ψ 1 = g v := by simp [ψ, w]
  have hψ'0 : ψ' 0 = ⟪gradient g u, v - u⟫_ℝ := by simp [ψ', w]
  rw [hψ0, hψ1, hψ'0] at htan
  simp only [Real.inner_apply, sub_zero, mul_one, norm_one, one_pow] at htan
  dsimp only [g, w] at htan ⊢; linarith

/-- Sufficient decrease at any critical point $x_{\mathrm{next}} \in \mathrm{Crit}\,g^{t+1}$ in
$\mathcal{B}[0, D]$:
$g^{t+1}(x_{\mathrm{next}}) - g^{t+1}(x_{\mathrm{curr}}) \le
-\frac{\beta_t \tilde{\sigma}_{t+1} - L}{2}\|x_{\mathrm{next}} - x_{\mathrm{curr}}\|^2$. -/
theorem xSubproblemObj_critical_decrease_on_closedBall {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) {βCurr D L : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hβ : 0 ≤ βCurr)
    (hL : ∀ x ∈ Metric.closedBall 0 D, ‖Optimization.hessianMatrix (h + φ) x‖ ≤ L)
    (hxNext : xNext ∈ Metric.closedBall 0 D) (hxCurr : xCurr ∈ Metric.closedBall 0 D)
    (hcrit : xNext ∈ criticalSetReal (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr)) :
    let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr
    g xNext - g xCurr ≤
      -((βCurr * gramMinEig MBarNext - L) / 2) * ‖xNext - xCurr‖ ^ 2 := by
  intro g
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_xSubproblemObj MBarNext yNext zCurr xCurr βCurr hh hφ (by norm_num)
  have hgrad0 : gradient g xNext = 0 :=
    (mem_criticalSetReal_iff_gradient_eq_zero
      (hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt).mp hcrit
  have hsc := strongConvexOn_xSubproblemObj_closedBall MBarNext yNext zCurr xCurr hh hφ hβ hL
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_closedBall 0 D)
    fun z _ ↦ (hg_cd.differentiable (by norm_num) z).hasGradientAt).mp hsc xNext hxNext xCurr hxCurr
  change g xNext + ⟪gradient g xNext, xCurr - xNext⟫_ℝ +
    ((βCurr * gramMinEig MBarNext - L) / 2) * ‖xCurr - xNext‖ ^ 2 ≤ g xCurr at htan
  rw [hgrad0, inner_zero_left, add_zero, norm_sub_rev xCurr xNext] at htan; linarith

/-- Lower bound $\rho_t > 4C$ on the empirical strong-convexity ratio whenever
$x_{\mathrm{next}} \ne x_{\mathrm{curr}}$ and $\beta_t \tilde{\sigma}_{t+1} - L > 4C$. -/
theorem xSubproblemObj_secant_ratio_gt_of_critical {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) {βCurr D L C : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hβ : 0 ≤ βCurr)
    (hL : ∀ x ∈ Metric.closedBall 0 D, ‖Optimization.hessianMatrix (h + φ) x‖ ≤ L)
    (hxNext : xNext ∈ Metric.closedBall 0 D) (hxCurr : xCurr ∈ Metric.closedBall 0 D)
    (hcrit : xNext ∈ criticalSetReal (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr))
    (hne : xNext ≠ xCurr) (hmod : 4 * C < βCurr * gramMinEig MBarNext - L) :
    let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr
    4 * C < -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2 := by
  intro g
  have hdec := xSubproblemObj_critical_decrease_on_closedBall MBarNext yNext zCurr xCurr xNext
    hh hφ hβ hL hxNext hxCurr hcrit
  change g xNext - g xCurr ≤ -((βCurr * gramMinEig MBarNext - L) / 2) * ‖xNext - xCurr‖ ^ 2 at hdec
  have hpos : 0 < ‖xNext - xCurr‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [lt_div_iff₀ hpos]; nlinarith [mul_lt_mul_of_pos_right hmod hpos]

end SubproblemStrongConvexity

/-! ### 5. Fulfillment of `IsAdaptivePenaltySeq` by `ISAD - General Case` -/

section Fulfillment

private lemma exists_stable_of_monotone_bdd {f : ℕ → ℕ} (hf : Monotone f) :
    ∀ N : ℕ, (∀ m, f m ≤ N) → ∃ M : ℕ, ∀ m ≥ M, f m = f M
  | 0, hb => ⟨0, fun m _ ↦ by have := hb m; have := hb 0; omega⟩
  | N + 1, hb => by
    by_cases hle : ∀ m, f m ≤ N
    · exact exists_stable_of_monotone_bdd hf N hle
    · push Not at hle; obtain ⟨M, hM⟩ := hle
      refine ⟨M, fun m hm ↦ ?_⟩
      have := hf hm; have := hb m; have := hb M; omega

/-- Deterministic pathwise fulfillment of `IsAdaptivePenaltySeq` by `ISAD - General Case` whenever
$\bar{M}^t \to A$ with $\lambda_{\min}(A^T A) > 0$ and the primal-dual trajectory is bounded. -/
theorem generalISAD_isAdaptivePenaltySeq_of_tendsto {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal} {ε : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β ζ ξ : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hε : 0 < ε) (hσ : 0 < gramMinEig A)
    (htend : Filter.Tendsto MBar Filter.atTop (nhds A))
    (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    IsAdaptivePenaltySeq h φ (gramMinEig A) MBar β x y z := by
  let σ := gramMinEig A
  obtain ⟨D, -, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
  have hx_ball : ∀ t, x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D := fun t ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hD t).1
  obtain ⟨L, hL0, hL_hess, -⟩ := exists_hessian_opNorm_bound_on_closedBall (hh.add hφ) D
  obtain ⟨hfin₁, hfin₂⟩ := eEmpiricalLipschitz_gradient_add_ne_top_of_isBoundedTrajectory hh hφ hbdd
  let L₁ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x
  let L₂ := empiricalLipschitz (gradient φ) x
  have hζ_le : ∀ t, ζ t ≤ L₁ ^ 2 := hrun.zeta_le_empiricalLipschitz_sq hfin₁
  have hξ_le : ∀ t, ξ t ≤ L₂ ^ 2 := hrun.xi_le_empiricalLipschitz_sq hfin₂
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    gramMinEig_eventually_sandwich_of_tendsto hσ htend (ε := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)
  have hσ_lo : ∀ t ≥ K₁, (3 / 4 : ℝ) * σ ≤ gramMinEig (MBar (t + 1)) := fun t ht ↦ by
    have h := (hK₁ (t + 1) (by omega)).1; dsimp only [σ]; linarith
  have hσ_hi : ∀ t ≥ K₁, gramMinEig (MBar (t + 1)) ≤ (5 / 4 : ℝ) * σ := fun t ht ↦ by
    have h := (hK₁ (t + 1) (by omega)).2.1; dsimp only [σ]; linarith
  have hβ0_pos : 0 < β 0 := hrun.beta_pos 0
  let C : ℝ := (8 * (L₁ ^ 2 + L₂ ^ 2 + ε)) / ((1 / 2 : ℝ) * σ * β 0)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hrhs_lt : ∀ t ≥ K₁,
      (8 * (ζ (t + 1) + ξ (t + 1) + ε)) / (β t * gramMinEig (MBar (t + 1))) < C := by
    intro t ht
    have hnum_le : 8 * (ζ (t + 1) + ξ (t + 1) + ε) ≤ 8 * (L₁ ^ 2 + L₂ ^ 2 + ε) := by
      linarith [hζ_le (t + 1), hξ_le (t + 1)]
    have hnum_pos : 0 < 8 * (ζ (t + 1) + ξ (t + 1) + ε) := by
      have := hrun.zeta_nonneg (t + 1); have := hrun.xi_nonneg (t + 1); linarith
    have hβ_ge : β 0 ≤ β t := hrun.beta_monotone (Nat.zero_le t)
    have hσ_gt : (1 / 2 : ℝ) * σ < gramMinEig (MBar (t + 1)) := by linarith [hσ_lo t ht]
    have hden_lt : (1 / 2 : ℝ) * σ * β 0 < β t * gramMinEig (MBar (t + 1)) := by
      calc (1 / 2 : ℝ) * σ * β 0
          < gramMinEig (MBar (t + 1)) * β 0 := mul_lt_mul_of_pos_right hσ_gt hβ0_pos
        _ ≤ gramMinEig (MBar (t + 1)) * β t :=
            mul_le_mul_of_nonneg_left hβ_ge (gramMinEig_nonneg _)
        _ = β t * gramMinEig (MBar (t + 1)) := mul_comm _ _
    exact (div_lt_div_of_pos_left hnum_pos (by positivity) hden_lt).trans_le
      (div_le_div_of_nonneg_right hnum_le (by positivity))
  let B : ℝ := (5 * C + L) / ((3 / 4 : ℝ) * σ)
  have hno_upd_of_ge : ∀ t ≥ K₁, B ≤ β t → β (t + 1) = β t := by
    intro t ht hB_le; by_contra hne_β
    obtain ⟨hx_ne, -, hle_cond⟩ := (hrun.beta_step_cases t).2.mp hne_β
    have hlt_C := hle_cond.trans_lt (hrhs_lt t ht)
    have hmod : 4 * C < β t * gramMinEig (MBar (t + 1)) - L := by
      have h1 := (div_le_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * σ)).mp hB_le
      have h2 := mul_le_mul_of_nonneg_left (hσ_lo t ht) (hrun.beta_pos t).le
      linarith
    have hcrit : x (t + 1) ∈ criticalSetReal
        (xSubproblemObj h φ (MBar (t + 1)) (y (t + 1)) (z t) (x t) (β t)) := by
      have hrun' := hrun; rw [isGeneralISADRun_def] at hrun'
      have hstep := (hrun'.2.2.2 t).1; rw [isMetaISADStep_def] at hstep; exact hstep.2.2.2.1
    have hgt_4C := xSubproblemObj_secant_ratio_gt_of_critical (MBar (t + 1)) (y (t + 1)) (z t)
      (x t) (x (t + 1)) hh hφ (hrun.beta_pos t).le hL_hess (hx_ball (t + 1)) (hx_ball t)
      hcrit hx_ne hmod
    dsimp only at hgt_4C; linarith
  have hβK₁_pos : 0 < β K₁ := hrun.beta_pos K₁
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / β K₁) one_lt_two
  have hB_lt_pow : B < (2 : ℝ) ^ N * β K₁ := (div_lt_iff₀ hβK₁_pos).mp hN
  let cnt : ℕ → ℕ := fun m ↦
    ((Finset.Ico K₁ (K₁ + m)).filter (fun k ↦ β (k + 1) ≠ β k)).card
  have hcnt_mono : Monotone cnt := fun m₁ m₂ hm ↦
    Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hm K₁)))
  have hcnt_bdd : ∀ m : ℕ, cnt m ≤ N := by
    intro m; induction m with
    | zero => simp [cnt]
    | succ m ih =>
      have hsub : K₁ + (m + 1) = (K₁ + m) + 1 := by omega
      dsimp only [cnt]
      rw [hsub, finset_Ico_succ_right (Nat.le_add_right K₁ m), Finset.filter_insert]
      have hnot_mem : K₁ + m ∉ (Finset.Ico K₁ (K₁ + m)).filter (fun k ↦ β (k + 1) ≠ β k) := by
        simp [Finset.mem_Ico]
      split_ifs with hne
      · have hβ_lt_B : β (K₁ + m) < B := by
          by_contra hge; push Not at hge
          exact hne (hno_upd_of_ge (K₁ + m) (Nat.le_add_right K₁ m) hge)
        have hpow_eq := hrun.beta_eq_two_pow_mul_Ico (Nat.le_add_right K₁ m)
        change β (K₁ + m) = (2 : ℝ) ^ (cnt m) * β K₁ at hpow_eq
        have hlt_N : cnt m < N := by
          by_contra hge_N; push Not at hge_N
          have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hge_N) hβK₁_pos.le
          linarith
        rw [Finset.card_insert_of_notMem hnot_mem]; change cnt m + 1 ≤ N; omega
      · exact ih
  obtain ⟨M₀, hM₀⟩ := exists_stable_of_monotone_bdd hcnt_mono N hcnt_bdd
  let K_tilde := K₁ + M₀
  have hstep_eq_after : ∀ k ≥ K_tilde, β (k + 1) = β k := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hcard_eq : cnt (M₀ + j + 1) = cnt (M₀ + j) :=
      (hM₀ (M₀ + j + 1) (by omega)).trans (hM₀ (M₀ + j) (Nat.le_add_right M₀ j)).symm
    dsimp only [cnt] at hcard_eq
    have hsub : K₁ + (M₀ + j + 1) = (K₁ + (M₀ + j)) + 1 := by omega
    rw [hsub, finset_Ico_succ_right (Nat.le_add_right K₁ (M₀ + j)), Finset.filter_insert]
      at hcard_eq
    have hnot_mem : K₁ + (M₀ + j) ∉
        (Finset.Ico K₁ (K₁ + (M₀ + j))).filter (fun r ↦ β (r + 1) ≠ β r) := by
      simp [Finset.mem_Ico]
    by_contra hne
    dsimp only [K_tilde] at hne
    have hne' : β ((K₁ + (M₀ + j)) + 1) ≠ β (K₁ + (M₀ + j)) := by
      rwa [show (K₁ + (M₀ + j)) + 1 = K₁ + M₀ + j + 1 by omega,
        show K₁ + (M₀ + j) = K₁ + M₀ + j by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hne').elim, Finset.card_insert_of_notMem hnot_mem]
      at hcard_eq
    omega
  have hβ_const : ∀ k ≥ K_tilde, β k = β K_tilde := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hstep_eq_after k hk, ih]
  have htend_sum : Filter.Tendsto (fun m ↦ ζ m + ξ m) Filter.atTop (nhds (L₁ ^ 2 + L₂ ^ 2)) :=
    (hrun.tendsto_zeta_empiricalLipschitz_sq hh hφ hbdd).add
      (hrun.tendsto_xi_empiricalLipschitz_sq hφ hbdd)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend_sum).1 _ (by linarith :
    L₁ ^ 2 + L₂ ^ 2 - ε / 2 < L₁ ^ 2 + L₂ ^ 2))
  let K_stable := max K₁ (max K_tilde K₂)
  have hKs_pos : 0 < K_stable := lt_of_lt_of_le hK₁_pos (le_max_left _ _)
  have hKs_ge_K₁ : K₁ ≤ K_stable := le_max_left _ _
  have hKs_ge_Kt : K_tilde ≤ K_stable := (le_max_left _ _).trans (le_max_right _ _)
  have hKs_ge_K₂ : K₂ ≤ K_stable := (le_max_right _ _).trans (le_max_right _ _)
  let β_star := β K_stable
  have hβ_star_pos : 0 < β_star := hrun.beta_pos K_stable
  have hβ_stab : ∀ k > K_stable, β k = β_star := fun k hk ↦ by
    dsimp only [β_star]; rw [hβ_const k (hKs_ge_Kt.trans hk.le), hβ_const K_stable hKs_ge_Kt]
  let ρ : ℝ := (16 / 5 : ℝ) * ((8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * σ))
  rw [isAdaptivePenaltySeq_iff]
  refine ⟨K_stable, hKs_pos, ρ, by dsimp [ρ]; positivity, hβ_stab, ?_, ?_⟩
  · intro k hk
    let gk := xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k)
    change gk (x (k + 1)) - gk (x k) ≤ -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2
    by_cases hx_eq : x (k + 1) = x k
    · simp [hx_eq]
    · have hβk : β k = β_star := hβ_stab k hk
      have hno_upd : ¬ (β (k + 1) ≠ β k) := by
        rw [hβk, hβ_stab (k + 1) (by omega)]; exact not_not.mpr rfl
      have hσk1_pos : 0 < gramMinEig (MBar (k + 1)) :=
        lt_of_lt_of_le (by positivity) (hσ_lo k (hKs_ge_K₁.trans hk.le))
      have hσk1_hi : gramMinEig (MBar (k + 1)) ≤ (5 / 4 : ℝ) * σ :=
        hσ_hi k (hKs_ge_K₁.trans hk.le)
      have hnot_cond : ¬ ((1 / 4 : ℝ) * (-(2 * (gk (x (k + 1)) - gk (x k))) /
            ‖x (k + 1) - x k‖ ^ 2) ≤
          (8 * (ζ (k + 1) + ξ (k + 1) + ε)) / (β k * gramMinEig (MBar (k + 1)))) :=
        fun hc ↦ hno_upd ((hrun.beta_step_cases k).2.mpr ⟨hx_eq, hσk1_pos.ne', hc⟩)
      push Not at hnot_cond; rw [hβk] at hnot_cond
      have hsum_gt : L₁ ^ 2 + L₂ ^ 2 + ε / 2 < ζ (k + 1) + ξ (k + 1) + ε := by
        linarith [hK₂ (k + 1) (by omega)]
      have hρ_lt_ratio : ρ < -(2 * (gk (x (k + 1)) - gk (x k))) / ‖x (k + 1) - x k‖ ^ 2 := by
        have h1 : (8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * ((5 / 4 : ℝ) * σ)) ≤
            (8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * gramMinEig (MBar (k + 1))) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hβ_star_pos hσk1_pos)
            (mul_le_mul_of_nonneg_left hσk1_hi hβ_star_pos.le)
        have h2 : (8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * gramMinEig (MBar (k + 1))) <
            (8 * (ζ (k + 1) + ξ (k + 1) + ε)) / (β_star * gramMinEig (MBar (k + 1))) :=
          div_lt_div_of_pos_right (by linarith) (mul_pos hβ_star_pos hσk1_pos)
        have hρ_eq : ρ = 4 * ((8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * ((5 / 4 : ℝ) * σ))) := by
          dsimp only [ρ]; field_simp [hβ_star_pos.ne', hσ.ne']; ring
        linarith
      have hnorm_pos : 0 < ‖x (k + 1) - x k‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx_eq)
      linarith [(lt_div_iff₀ hnorm_pos).mp hρ_lt_ratio]
  · intro k hk; rw [hβ_stab k hk]
    have h1 : (8 / (β_star * σ)) * (L₁ ^ 2 + L₂ ^ 2) <
        (8 * (L₁ ^ 2 + L₂ ^ 2 + ε / 2)) / (β_star * σ) := by
      rw [div_mul_eq_mul_div]; exact div_lt_div_of_pos_right (by linarith) (mul_pos hβ_star_pos hσ)
    exact h1.trans (by dsimp only [ρ]; exact lt_mul_of_one_lt_left (by positivity) (by norm_num))

/-- Almost-sure stochastic fulfillment of `IsAdaptivePenaltySeq` by `ISAD - General Case` under
`HasFullRankExpectation` and pathwise almost-sure sample-mean convergence and boundedness. -/
theorem generalISAD_isAdaptivePenaltySeq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {ε : ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {MBar : Ω → ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β ζ ξ : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hε : 0 < ε)
    (hrank : HasFullRankExpectation μ M)
    (htend : ∀ᵐ ω ∂μ, Filter.Tendsto (MBar ω) Filter.atTop (nhds (expectedMatrix μ M)))
    (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsGeneralISADRun h P φ ε (MBar ω) (β ω) (ζ ω) (ξ ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, IsAdaptivePenaltySeq h φ (gramMinEig (expectedMatrix μ M))
      (MBar ω) (β ω) (x ω) (y ω) (z ω) := by
  rw [hasFullRankExpectation_iff] at hrank
  filter_upwards [htend, hbdd, hrun] with ω hω_tend hω_bdd hω_run
  exact generalISAD_isAdaptivePenaltySeq_of_tendsto hh hφ hε hrank hω_tend hω_bdd hω_run

end Fulfillment

end Papers.arxiv_2305_01055
