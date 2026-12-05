module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiushan Jiang, Li Wang, Dongya Zhao, Ling
   Shi, "Model-free Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic
   Discrete-time Systems", arXiv:2311.14992 (v1), https://arxiv.org/abs/2311.14992. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14992.ProblemSetup
public import PaperLib.Optimization.Control.StochasticH2HInfty.MonotoneLQR

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Coupled GARE Optimality and $l_\omega^2$ Stability for Stochastic $H_2/H_\infty$ Control

Formalizes the optimality and stability results of Section II of Jiang, Wang, Zhao, and Shi
(`arXiv:2311.14992v1`) under standard Lean axioms:

1. **Finite-Gain $l_\omega^2$ Stability**:
   - `Papers.arxiv_2311_14992.exists_l2_state_bound_of_isASMS`: system-only $l_\omega^2$ gain
     bound and mean-square convergence for driven ASMS SDLTI trajectories.
2. **Bounded Real Lemma and Coupled GARE Saddle-Point Optimality**:
   - `Papers.arxiv_2311_14992.perturbationNormLt_of_isStabilizingCoupledGARE`: strict
     disturbance attenuation $\|\mathcal{L}\| < \gamma$ from any stabilizing coupled GARE
     solution.
   - `Papers.arxiv_2311_14992.isStochasticH2HInftySolution_of_isStabilizingCoupledGARE`: proof
     that any stabilizing coupled GARE solution $(P_1^*, K_1^*, P_2^*, K_2^*)$ solves Problem 1
     with $J_i(x_0, u^*, v^*) = x_0^\top P_i^* x_0$.
   - `Papers.arxiv_2311_14992.exists_stabilizingCoupledGARE_empty_m2`: unconditional existence of
     a stabilizing coupled GARE solution solving Problem 1 in the pure stochastic LQR
     specialization (`[IsEmpty m₂]`).
   - `Papers.arxiv_2311_14992.exists_stabilizingCoupledGARE_of_tendsto_iter`: stabilizing coupled
     GARE and Problem 1 solution from entrywise convergence of the zero-initialized coupled
     recursion to a well-defined pair with admissible control and ASMS closed loop.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section PrivateHelpers

private lemma dotProduct_self_nonneg'' {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x

private lemma exists_quadratic_bounds_of_posDef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ μmin μmax : ℝ, 0 < μmin ∧ 0 < μmax ∧
      ∀ x : n → ℝ, μmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ μmax * (x ⬝ᵥ x) := by
  classical
  obtain ⟨μmin, μmax, hmin, hmax, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨μmin, μmax, hmin, hmax, fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using hbds () (WithLp.toLp 2 x)

private lemma mulVec_dotProduct_mulVec_le {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : r, ∑ j : s, M i j ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x

private lemma abs_dotProduct_mulVec_le_frobenius {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : n → ℝ, |x ⬝ᵥ (P *ᵥ x)| ≤ M * (x ⬝ᵥ x) := by
  let M : ℝ := ∑ i : n, ∑ j : n, |P i j|
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  have h1 : |x ⬝ᵥ (P *ᵥ x)| ≤ ∑ i : n, ∑ j : n, |P i j| * (|x i| * |x j|) := by
    have hpt : x ⬝ᵥ (P *ᵥ x) = ∑ i : n, ∑ j : n, P i j * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
  have h2 : (∑ i : n, ∑ j : n, |P i j| * (|x i| * |x j|)) ≤ M * (x ⬝ᵥ x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : |x i| * |x j| ≤ x ⬝ᵥ x := by
      have hi : x i * x i ≤ x ⬝ᵥ x :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
      have hj : x j * x j ≤ x ⬝ᵥ x :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
      nlinarith [sq_nonneg (|x i| - |x j|), abs_mul_abs_self (x i), abs_mul_abs_self (x j)]
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  exact h1.trans h2

private lemma two_mul_quad_le_young {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {ε : ℝ} (hε : 0 < ε) (x y : n → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ y)) ≤ ε * (x ⬝ᵥ (P *ᵥ x)) + (1 / ε) * (y ⬝ᵥ (P *ᵥ y)) := by
  let z : n → ℝ := √ε • x - (1 / √ε) • y
  have hz : 0 ≤ z ⬝ᵥ (P *ᵥ z) := posSemidef_quad_nonneg hP.posSemidef z
  have h1 : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have h2 : (1 / √ε) * (1 / √ε) = 1 / ε := by rw [one_div_mul_one_div, h1]
  have h3 : √ε * (1 / √ε) = 1 := mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hε)
  have hsym : y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
    rw [dotProduct_comm y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hP.isHermitian.isSymm.eq]
  have hexp : z ⬝ᵥ (P *ᵥ z) =
      ε * (x ⬝ᵥ (P *ᵥ x)) - 2 * (x ⬝ᵥ (P *ᵥ y)) + (1 / ε) * (y ⬝ᵥ (P *ᵥ y)) := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym,
      mul_sub, ← mul_assoc, h1, h2, h3]
    rw [mul_comm (1 / √ε) √ε, h3]
    ring
  linarith

private lemma dotProduct_quad_conj' {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (S : Matrix r r ℝ) (x : s → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma pair_quad_bound {n s : Type*} [Fintype n] [Fintype s]
    {P : Matrix n n ℝ} {μP_max : ℝ} (hPmax : 0 < μP_max)
    (hPbds : ∀ x : n → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ μP_max * (x ⬝ᵥ x))
    (M₁ M₂ : Matrix n s ℝ) (v : s → ℝ) :
    (M₁ *ᵥ v) ⬝ᵥ (P *ᵥ (M₁ *ᵥ v)) + (M₂ *ᵥ v) ⬝ᵥ (P *ᵥ (M₂ *ᵥ v)) ≤
      μP_max * ((∑ i : n, ∑ j : s, M₁ i j ^ 2) +
        (∑ i : n, ∑ j : s, M₂ i j ^ 2)) * (v ⬝ᵥ v) := by
  have hm1 := (hPbds (M₁ *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (mulVec_dotProduct_mulVec_le M₁ v) hPmax.le)
  have hm2 := (hPbds (M₂ *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (mulVec_dotProduct_mulVec_le M₂ v) hPmax.le)
  nlinarith [dotProduct_self_nonneg'' v, hPmax]

private lemma dotProduct_mulVec_comm {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : r → ℝ) (y : s → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma integrable_dotProduct_of_memLp' {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ}
    (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ) (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) :
    Integrable (fun a ↦ X a ⬝ᵥ Y a) μ := by
  simp_rw [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_mul (hY i)

private lemma integrable_quad_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (M : Matrix r r ℝ) :
    Integrable (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) μ := by
  have hpt : (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) =
      fun a ↦ ∑ i : r, ∑ j : r, M i j * (X a i * X a j) := by
    ext a
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul (M i j)

private lemma memLp_mulVec_coord' {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : ∀ j, MemLp (fun a ↦ X a j) 2 μ) (i : s) :
    MemLp (fun a ↦ (M *ᵥ X a) i) 2 μ := by
  classical
  have hsum : ∀ t : Finset r, MemLp (fun a ↦ ∑ j ∈ t, M i j * X a j) 2 μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((hX j).const_mul (M i j)).add ih
  simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ

private lemma isNoiseNonAnticipative_mulVec {Ω r s : Type*} [Fintype r]
    {ω : ℕ → Ω → ℝ} (M : Matrix s r ℝ) {X : ℕ → Ω → r → ℝ}
    (hX : IsNoiseNonAnticipative ω X) :
    IsNoiseNonAnticipative ω (fun k a ↦ M *ᵥ X k a) := by
  rw [isNoiseNonAnticipative_iff] at hX ⊢
  intro k i
  simp only [Matrix.mulVec, dotProduct]
  exact @Finset.measurable_fun_sum ℝ r Ω _ _ _ (pastNoiseSigma ω k) _ Finset.univ
    fun j _ ↦ @Measurable.const_mul ℝ Ω _ _ (pastNoiseSigma ω k) _ _ (hX k j) (M i j)

private lemma tendsto_abs_quad_zero_of_tendsto_norm {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} {x : ℕ → Ω → n → ℝ}
    (hx_lp : ∀ k i, MemLp (fun a ↦ x k a i) 2 μ)
    (hx_lim : Tendsto (fun k : ℕ ↦ ∫ a, x k a ⬝ᵥ x k a ∂μ) atTop (𝓝 0))
    (P : Matrix n n ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ a, x N a ⬝ᵥ (P *ᵥ x N a) ∂μ) atTop (𝓝 0) := by
  obtain ⟨MP, _, hMP_le⟩ := abs_dotProduct_mulVec_le_frobenius P
  refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hx_lim.const_mul MP)
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi1 : Integrable (fun a ↦ |x N a ⬝ᵥ (P *ᵥ x N a)|) μ :=
    (integrable_quad_of_memLp (hx_lp N) P).abs
  have hi2 := (integrable_dotProduct_of_memLp' (hx_lp N) (hx_lp N)).const_mul MP
  rw [← integral_const_mul]
  exact integral_mono hi1 hi2 fun a ↦ hMP_le (x N a)

end PrivateHelpers

section CoupledGAREOptimality

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]

private lemma feedbackStateTraj_eq_closedLoopDistTraj {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) :
    let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    xs = Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ (fun k a ↦ K₁ *ᵥ xs k a) := by
  intro xs
  have hpt : ∀ t a, xs t a = Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀
      (fun k a ↦ K₁ *ᵥ xs k a) t a := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      dsimp only [xs, feedbackStateTraj_def] at ih ⊢
      rw [Matrix.stochAutTrajectory_succ, Matrix.closedLoopDistTraj_succ, ← ih a]
      ext i
      simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  funext t a
  exact hpt t a

private lemma feedbackStateTraj_eq_feedbackDistRespTraj {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) :
    let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    xs = feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁ x₀ (fun k a ↦ K₂ *ᵥ xs k a) := by
  intro xs
  have hpt : ∀ t a, xs t a = feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁ x₀
      (fun k a ↦ K₂ *ᵥ xs k a) t a := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      dsimp only [xs, feedbackStateTraj_def, feedbackDistRespTraj_def] at ih ⊢
      rw [Matrix.stochAutTrajectory_succ, Matrix.stochStateTrajectory_succ]
      dsimp only
      rw [← ih a]
      ext i
      simp only [Matrix.zero_mulVec, add_zero, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  funext t a
  exact hpt t a

private lemma stageCost1_step_identity [DecidableEq m₂] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω)
    {P₁s : Matrix n n ℝ} (hP1_symm : P₁s.IsSymm)
    {K₁s : Matrix m₂ n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hric1 : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - (Cᵀ * C) -
      K₂sᵀ * K₂s + (γ ^ 2) • (K₁sᵀ * K₁s) = P₁s)
    (hΔ₁K₁ : Matrix.gareDelta1 C₁ C₂ γ P₁s * K₁s =
      -(C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂))
    (x₀ : n → ℝ) {v : ℕ → Ω → m₂ → ℝ} (hv_na : IsNoiseNonAnticipative ω v)
    (hv_lp : ∀ k i, MemLp (fun a ↦ v k a i) 2 μ) (k : ℕ) :
    let x := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v
    let w : Ω → m₂ → ℝ := fun a ↦ v k a - K₁s *ᵥ x k a
    stageCost1 μ C γ (x k) (fun a ↦ K₂s *ᵥ x k a) (v k) =
      (∫ a, x k a ⬝ᵥ (P₁s *ᵥ x k a) ∂μ) -
        (∫ a, x (k + 1) a ⬝ᵥ (P₁s *ᵥ x (k + 1) a) ∂μ) +
        (∫ a, w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w a) ∂μ) := by
  intro x w
  have := hω.1
  have hx_na := Matrix.isNoiseNonAnticipative_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ hv_na
  have hx_lp := Matrix.memLp_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ hω K₂s x₀ hv_na hv_lp
  have hw_lp : ∀ i, MemLp (fun a ↦ w a i) 2 μ := fun i ↦
    (hv_lp k i).sub (memLp_mulVec_coord' K₁s (hx_lp k) i)
  have hx_eq := Matrix.closedLoopDistTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v
  have hsucc := Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
    A₁ A₂ B₁ C₁ C₂ hω x₀ (u := fun k a ↦ K₂s *ᵥ x k a) (v := v)
    (isNoiseNonAnticipative_mulVec K₂s hx_na) hv_na
    (fun j i ↦ memLp_mulVec_coord' K₂s (hx_lp j) i) hv_lp P₁s k
  rw [← hx_eq] at hsucc
  have hpt : ∀ a : Ω,
      (A₁ *ᵥ x k a + B₁ *ᵥ (K₂s *ᵥ x k a) + C₁ *ᵥ v k a) ⬝ᵥ
        (P₁s *ᵥ (A₁ *ᵥ x k a + B₁ *ᵥ (K₂s *ᵥ x k a) + C₁ *ᵥ v k a)) +
      (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (P₁s *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a)) =
      x k a ⬝ᵥ (P₁s *ᵥ x k a) + (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) +
        (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) - γ ^ 2 * (v k a ⬝ᵥ v k a) +
        w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w a) := by
    intro a
    let xa := x k a
    let va := v k a
    have hsplit_v : va = K₁s *ᵥ xa + w a := by dsimp [va, xa, w]; abel
    have h1 : A₁ *ᵥ xa + B₁ *ᵥ (K₂s *ᵥ xa) + C₁ *ᵥ va =
        (A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa + C₁ *ᵥ w a := by
      rw [hsplit_v, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      abel
    have h2 : A₂ *ᵥ xa + C₂ *ᵥ va = (A₂ + C₂ * K₁s) *ᵥ xa + C₂ *ᵥ w a := by
      rw [hsplit_v, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      abel
    rw [h1, h2]
    have hquadA := hP1_symm.add_dotProduct_mulVec_add
      ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) (C₁ *ᵥ w a)
    have hquadB := hP1_symm.add_dotProduct_mulVec_add ((A₂ + C₂ * K₁s) *ᵥ xa) (C₂ *ᵥ w a)
    have hcl : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ
          (P₁s *ᵥ ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa)) +
        ((A₂ + C₂ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ ((A₂ + C₂ * K₁s) *ᵥ xa)) =
        xa ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s *ᵥ xa) := by
      rw [← dotProduct_quad_conj' _ P₁s, ← dotProduct_quad_conj' _ P₁s,
        ← dotProduct_add, ← Matrix.add_mulVec, Matrix.stochClosedLoopOp_def]
    have hric_x : xa ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s *ᵥ xa) =
        xa ⬝ᵥ (P₁s *ᵥ xa) + (C *ᵥ xa) ⬝ᵥ (C *ᵥ xa) + (K₂s *ᵥ xa) ⬝ᵥ (K₂s *ᵥ xa) -
          γ ^ 2 * ((K₁s *ᵥ xa) ⬝ᵥ (K₁s *ᵥ xa)) := by
      have hstep1 := congrArg (fun M : Matrix n n ℝ ↦ xa ⬝ᵥ (M *ᵥ xa)) hric1
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_transpose_mul_self] at hstep1
      linarith
    have hcross_eq : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₁ *ᵥ w a)) +
        ((A₂ + C₂ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₂ *ᵥ w a)) =
        -(w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ (K₁s *ᵥ xa))) +
          w a ⬝ᵥ ((C₁ᵀ * P₁s * C₁ + C₂ᵀ * P₁s * C₂) *ᵥ (K₁s *ᵥ xa)) := by
      have hL : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₁ *ᵥ w a)) +
          ((A₂ + C₂ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₂ *ᵥ w a)) =
          w a ⬝ᵥ ((C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂ +
            (C₁ᵀ * P₁s * C₁ + C₂ᵀ * P₁s * C₂) * K₁s) *ᵥ xa) := by
        rw [Matrix.mulVec_mulVec (M := P₁s) (N := C₁), dotProduct_mulVec_comm (P₁s * C₁),
          Matrix.mulVec_mulVec (M := P₁s) (N := C₂), dotProduct_mulVec_comm (P₁s * C₂),
          Matrix.mulVec_mulVec (M := (P₁s * C₁)ᵀ), Matrix.mulVec_mulVec (M := (P₁s * C₂)ᵀ),
          ← dotProduct_add, ← Matrix.add_mulVec]
        have hm : (P₁s * C₁)ᵀ * (A₁ + B₁ * K₂s + C₁ * K₁s) +
            (P₁s * C₂)ᵀ * (A₂ + C₂ * K₁s) =
            C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂ +
              (C₁ᵀ * P₁s * C₁ + C₂ᵀ * P₁s * C₂) * K₁s := by
          simp only [Matrix.transpose_mul, hP1_symm.eq, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
          abel
        rw [hm]
      have hR : -(w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ (K₁s *ᵥ xa))) =
          w a ⬝ᵥ ((C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂) *ᵥ xa) := by
        rw [Matrix.mulVec_mulVec, hΔ₁K₁, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      rw [hL, Matrix.add_mulVec, dotProduct_add, ← hR, ← Matrix.mulVec_mulVec (N := K₁s)]
    have hquad_w : (C₁ *ᵥ w a) ⬝ᵥ (P₁s *ᵥ (C₁ *ᵥ w a)) +
        (C₂ *ᵥ w a) ⬝ᵥ (P₁s *ᵥ (C₂ *ᵥ w a)) =
        w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w a) - γ ^ 2 * (w a ⬝ᵥ w a) := by
      rw [← dotProduct_quad_conj' C₁ P₁s, ← dotProduct_quad_conj' C₂ P₁s,
        Matrix.gareDelta1_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have hv_sq : va ⬝ᵥ va = (K₁s *ᵥ xa) ⬝ᵥ (K₁s *ᵥ xa) + 2 * (w a ⬝ᵥ (K₁s *ᵥ xa)) +
        w a ⬝ᵥ w a := by
      rw [hsplit_v, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (K₁s *ᵥ xa) (w a)]; ring
    have hΔK : w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ (K₁s *ᵥ xa)) =
        γ ^ 2 * (w a ⬝ᵥ (K₁s *ᵥ xa)) +
          w a ⬝ᵥ ((C₁ᵀ * P₁s * C₁ + C₂ᵀ * P₁s * C₂) *ᵥ (K₁s *ᵥ xa)) := by
      rw [Matrix.gareDelta1_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      ring
    have hcross_val :
        ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₁ *ᵥ w a)) +
          ((A₂ + C₂ * K₁s) *ᵥ xa) ⬝ᵥ (P₁s *ᵥ (C₂ *ᵥ w a)) =
        -(γ ^ 2 * (w a ⬝ᵥ (K₁s *ᵥ xa))) := by
      linarith [hcross_eq, hΔK]
    have hgv_sq : γ ^ 2 * (va ⬝ᵥ va) =
        γ ^ 2 * ((K₁s *ᵥ xa) ⬝ᵥ (K₁s *ᵥ xa)) + 2 * (γ ^ 2 * (w a ⬝ᵥ (K₁s *ᵥ xa))) +
          γ ^ 2 * (w a ⬝ᵥ w a) := by
      rw [hv_sq]; ring
    dsimp only [xa, va] at hquadA hquadB hcl hric_x hcross_val hquad_w hgv_sq ⊢
    linarith
  have hi_cx : Integrable (fun a ↦ (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ :=
    integrable_dotProduct_of_memLp'
      (memLp_mulVec_coord' C (hx_lp k)) (memLp_mulVec_coord' C (hx_lp k))
  have hi_kx : Integrable (fun a ↦ (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a)) μ :=
    integrable_dotProduct_of_memLp'
      (memLp_mulVec_coord' K₂s (hx_lp k)) (memLp_mulVec_coord' K₂s (hx_lp k))
  have hi_xp1 : Integrable (fun a ↦ x k a ⬝ᵥ (P₁s *ᵥ x k a)) μ :=
    integrable_quad_of_memLp (hx_lp k) P₁s
  have hi_v : Integrable (fun a ↦ γ ^ 2 * (v k a ⬝ᵥ v k a)) μ :=
    (integrable_dotProduct_of_memLp' (hv_lp k) (hv_lp k)).const_mul (γ ^ 2)
  have hi_wΔw : Integrable (fun a ↦ w a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w a)) μ :=
    integrable_quad_of_memLp hw_lp (Matrix.gareDelta1 C₁ C₂ γ P₁s)
  have hi_12 : Integrable (fun a ↦
      x k a ⬝ᵥ (P₁s *ᵥ x k a) + (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ := hi_xp1.add hi_cx
  have hi_123 : Integrable (fun a ↦
      x k a ⬝ᵥ (P₁s *ᵥ x k a) + (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) +
        (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a)) μ := hi_12.add hi_kx
  have hi_1234 : Integrable (fun a ↦
      x k a ⬝ᵥ (P₁s *ᵥ x k a) + (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) +
        (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) - γ ^ 2 * (v k a ⬝ᵥ v k a)) μ := hi_123.sub hi_v
  have hi_vcx : Integrable (fun a ↦
      γ ^ 2 * (v k a ⬝ᵥ v k a) - (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ := hi_v.sub hi_cx
  have hint_eq := integral_congr_ae (ae_of_all μ hpt)
  dsimp only [x] at hint_eq hi_cx hi_kx hi_xp1 hi_wΔw hi_12 hi_123 hi_1234 hi_vcx ⊢
  rw [← hsucc, integral_add hi_1234 hi_wΔw, integral_sub hi_123 hi_v,
    integral_add hi_12 hi_kx, integral_add hi_xp1 hi_cx] at hint_eq
  rw [stageCost1_def, integral_sub hi_vcx hi_kx, integral_sub hi_v hi_cx]
  linarith

private lemma stageCost2_step_identity [DecidableEq m₁] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω)
    {P₂s : Matrix n n ℝ} (hP2_symm : P₂s.IsSymm)
    {K₁s : Matrix m₂ n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hric2 : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s + (Cᵀ * C) +
      K₂sᵀ * K₂s = P₂s)
    (hΔ₂K₂ : Matrix.gareDelta2 B₁ P₂s * K₂s = -(B₁ᵀ * P₂s * (A₁ + C₁ * K₁s)))
    (x₀ : n → ℝ) {u : ℕ → Ω → m₁ → ℝ} (hu_na : IsNoiseNonAnticipative ω u)
    (hu_lp : ∀ k i, MemLp (fun a ↦ u k a i) 2 μ) (k : ℕ) :
    let x := feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u
    let wu : Ω → m₁ → ℝ := fun a ↦ u k a - K₂s *ᵥ x k a
    stageCost2 μ C (x k) (u k) (fun a ↦ K₁s *ᵥ x k a) =
      (∫ a, x k a ⬝ᵥ (P₂s *ᵥ x k a) ∂μ) -
        (∫ a, x (k + 1) a ⬝ᵥ (P₂s *ᵥ x (k + 1) a) ∂μ) +
        (∫ a, wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ wu a) ∂μ) := by
  intro x wu
  have := hω.1
  have hx_na : IsNoiseNonAnticipative ω x :=
    Matrix.isNoiseNonAnticipative_stochStateTrajectory (A₁ + C₁ * K₁s) (A₂ + C₂ * K₁s) B₁ 0 0
      ω x₀ hu_na (isNoiseNonAnticipative_const ω 0)
  have hx_lp : ∀ k i, MemLp (fun a ↦ x k a i) 2 μ :=
    Matrix.memLp_stochStateTrajectory (A₁ + C₁ * K₁s) (A₂ + C₂ * K₁s) B₁ 0 0
      hω x₀ hu_na (isNoiseNonAnticipative_const ω 0) hu_lp (fun _ _ ↦ MemLp.zero)
  have hwu_lp : ∀ i, MemLp (fun a ↦ wu a i) 2 μ := fun i ↦
    (hu_lp k i).sub (memLp_mulVec_coord' K₂s (hx_lp k) i)
  have hx_eq := feedbackDistRespTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u
  have hsucc := Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
    A₁ A₂ B₁ C₁ C₂ hω x₀ (u := u) (v := fun k a ↦ K₁s *ᵥ x k a)
    hu_na (isNoiseNonAnticipative_mulVec K₁s hx_na)
    hu_lp (fun j i ↦ memLp_mulVec_coord' K₁s (hx_lp j) i) P₂s k
  rw [← hx_eq] at hsucc
  have hpt : ∀ a : Ω,
      (A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ (K₁s *ᵥ x k a)) ⬝ᵥ
        (P₂s *ᵥ (A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ (K₁s *ᵥ x k a))) +
      (A₂ *ᵥ x k a + C₂ *ᵥ (K₁s *ᵥ x k a)) ⬝ᵥ
        (P₂s *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ (K₁s *ᵥ x k a))) =
      x k a ⬝ᵥ (P₂s *ᵥ x k a) - (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) -
        (u k a ⬝ᵥ u k a) + wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ wu a) := by
    intro a
    let xa := x k a
    let ua := u k a
    have hsplit_u : ua = K₂s *ᵥ xa + wu a := by dsimp [ua, xa, wu]; abel
    have h1 : A₁ *ᵥ xa + B₁ *ᵥ ua + C₁ *ᵥ (K₁s *ᵥ xa) =
        (A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa + B₁ *ᵥ wu a := by
      rw [hsplit_u, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel
    have h2 : A₂ *ᵥ xa + C₂ *ᵥ (K₁s *ᵥ xa) = (A₂ + C₂ * K₁s) *ᵥ xa := by
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [h1, h2]
    have hquadA := hP2_symm.add_dotProduct_mulVec_add
      ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) (B₁ *ᵥ wu a)
    have hcl : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ
          (P₂s *ᵥ ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa)) +
        ((A₂ + C₂ * K₁s) *ᵥ xa) ⬝ᵥ (P₂s *ᵥ ((A₂ + C₂ * K₁s) *ᵥ xa)) =
        xa ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s *ᵥ xa) := by
      rw [← dotProduct_quad_conj' _ P₂s, ← dotProduct_quad_conj' _ P₂s,
        ← dotProduct_add, ← Matrix.add_mulVec, Matrix.stochClosedLoopOp_def]
    have hric_x : xa ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s *ᵥ xa) =
        xa ⬝ᵥ (P₂s *ᵥ xa) - (C *ᵥ xa) ⬝ᵥ (C *ᵥ xa) - (K₂s *ᵥ xa) ⬝ᵥ (K₂s *ᵥ xa) := by
      have hstep1 := congrArg (fun M : Matrix n n ℝ ↦ xa ⬝ᵥ (M *ᵥ xa)) hric2
      simp only [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mul_self] at hstep1
      linarith
    have hcross_eq : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ (P₂s *ᵥ (B₁ *ᵥ wu a)) =
        -(wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ (K₂s *ᵥ xa))) +
          wu a ⬝ᵥ ((B₁ᵀ * P₂s * B₁) *ᵥ (K₂s *ᵥ xa)) := by
      have hL : ((A₁ + B₁ * K₂s + C₁ * K₁s) *ᵥ xa) ⬝ᵥ (P₂s *ᵥ (B₁ *ᵥ wu a)) =
          wu a ⬝ᵥ ((B₁ᵀ * P₂s * (A₁ + C₁ * K₁s) + B₁ᵀ * P₂s * B₁ * K₂s) *ᵥ xa) := by
        rw [Matrix.mulVec_mulVec (M := P₂s) (N := B₁), dotProduct_mulVec_comm (P₂s * B₁),
          Matrix.mulVec_mulVec (M := (P₂s * B₁)ᵀ)]
        have hm : (P₂s * B₁)ᵀ * (A₁ + B₁ * K₂s + C₁ * K₁s) =
            B₁ᵀ * P₂s * (A₁ + C₁ * K₁s) + B₁ᵀ * P₂s * B₁ * K₂s := by
          simp only [Matrix.transpose_mul, hP2_symm.eq, Matrix.mul_add, Matrix.mul_assoc]
          abel
        rw [hm]
      have hR : -(wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ (K₂s *ᵥ xa))) =
          wu a ⬝ᵥ ((B₁ᵀ * P₂s * (A₁ + C₁ * K₁s)) *ᵥ xa) := by
        rw [Matrix.mulVec_mulVec, hΔ₂K₂, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      rw [hL, Matrix.add_mulVec, dotProduct_add, ← hR, ← Matrix.mulVec_mulVec (N := K₂s)]
    have hquad_w : (B₁ *ᵥ wu a) ⬝ᵥ (P₂s *ᵥ (B₁ *ᵥ wu a)) =
        wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ wu a) - wu a ⬝ᵥ wu a := by
      rw [← dotProduct_quad_conj' B₁ P₂s, Matrix.gareDelta2_def, Matrix.add_mulVec,
        Matrix.one_mulVec, dotProduct_add]
      ring
    have hu_sq : ua ⬝ᵥ ua = (K₂s *ᵥ xa) ⬝ᵥ (K₂s *ᵥ xa) + 2 * (wu a ⬝ᵥ (K₂s *ᵥ xa)) +
        wu a ⬝ᵥ wu a := by
      rw [hsplit_u, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (K₂s *ᵥ xa) (wu a)]; ring
    have hΔK : wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ (K₂s *ᵥ xa)) =
        wu a ⬝ᵥ (K₂s *ᵥ xa) + wu a ⬝ᵥ ((B₁ᵀ * P₂s * B₁) *ᵥ (K₂s *ᵥ xa)) := by
      rw [Matrix.gareDelta2_def, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    dsimp only [xa, ua] at hquadA hcl hric_x hcross_eq hquad_w hu_sq hΔK ⊢
    linarith
  have hi_cx : Integrable (fun a ↦ (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ :=
    integrable_dotProduct_of_memLp'
      (memLp_mulVec_coord' C (hx_lp k)) (memLp_mulVec_coord' C (hx_lp k))
  have hi_u : Integrable (fun a ↦ u k a ⬝ᵥ u k a) μ :=
    integrable_dotProduct_of_memLp' (hu_lp k) (hu_lp k)
  have hi_xp2 : Integrable (fun a ↦ x k a ⬝ᵥ (P₂s *ᵥ x k a)) μ :=
    integrable_quad_of_memLp (hx_lp k) P₂s
  have hi_wΔw : Integrable (fun a ↦ wu a ⬝ᵥ (Matrix.gareDelta2 B₁ P₂s *ᵥ wu a)) μ :=
    integrable_quad_of_memLp hwu_lp (Matrix.gareDelta2 B₁ P₂s)
  have hi_sub1 : Integrable (fun a ↦ x k a ⬝ᵥ (P₂s *ᵥ x k a) -
      (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a)) μ := hi_xp2.sub hi_cx
  have hi_sub2 : Integrable (fun a ↦ x k a ⬝ᵥ (P₂s *ᵥ x k a) -
      (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) - u k a ⬝ᵥ u k a) μ := hi_sub1.sub hi_u
  have hint_eq := integral_congr_ae (ae_of_all μ hpt)
  dsimp only [x] at hint_eq hi_cx hi_xp2 hi_wΔw hi_sub1 hi_sub2 ⊢
  rw [← hsucc, integral_add hi_sub2 hi_wΔw, integral_sub hi_sub1 hi_u,
    integral_sub hi_xp2 hi_cx] at hint_eq
  rw [stageCost2_def, integral_add hi_cx hi_u]
  linarith

end CoupledGAREOptimality

section MainOptimality

/-- **Finite-gain $l_\omega^2$ stability theorem**: if $(F_1, F_2)$ is ASMS, there exist
system-only constants $C_0, M_{\mathrm{gain}} \ge 0$ such that for any white-noise probability
space in universe `u`, initial state $z_0 \in \mathbb{R}^n$, and input $w \in l_\omega^2$, the
driven trajectory $z_{k+1} = F_1 z_k + G_1 w_k + (F_2 z_k + G_2 w_k) \omega_k$ has summable
second moments, satisfies $\lim_{k \to \infty} \mathbb{E}[\|z_k\|^2] = 0$, and obeys
$\sum_{k=0}^\infty \mathbb{E}[\|z_k\|^2] \le C_0 \|z_0\|^2 + M_{\mathrm{gain}} \|w\|^2$. -/
theorem exists_l2_state_bound_of_isASMS.{u₁, u₂, u}
    {n : Type u₁} {r : Type u₂} [Fintype n] [DecidableEq n] [Fintype r]
    (F₁ F₂ : Matrix n n ℝ) (G₁ G₂ : Matrix n r ℝ)
    (hasms : Matrix.IsASMS F₁ F₂) :
    ∃ C₀ Mgain : ℝ, 0 ≤ C₀ ∧ 0 ≤ Mgain ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
        IsIndependentWhiteNoise μ ω →
        ∀ (z₀ : n → ℝ) (w : ℕ → Ω → r → ℝ), IsL2Process μ ω w →
          let z := Matrix.stochStateTrajectory F₁ F₂ (0 : Matrix n Empty ℝ) G₁ G₂ ω z₀ 0 w
          Summable (fun k : ℕ ↦ ∫ a, z k a ⬝ᵥ z k a ∂μ) ∧
            Tendsto (fun k : ℕ ↦ ∫ a, z k a ⬝ᵥ z k a ∂μ) atTop (𝓝 0) ∧
            (∑' k : ℕ, ∫ a, z k a ⬝ᵥ z k a ∂μ) ≤
              C₀ * (z₀ ⬝ᵥ z₀) + Mgain * l2ProcessNormSq μ w := by
  obtain ⟨P, hP, hΔ⟩ := (Matrix.isASMS_iff_exists_posDef_lyapunov F₁ F₂).mp hasms
  obtain ⟨_, μP_max, _, hPmax, hPbds⟩ := exists_quadratic_bounds_of_posDef hP
  obtain ⟨α, _, hα, _, hΔbds⟩ := exists_quadratic_bounds_of_posDef hΔ
  obtain ⟨cF, hcF_pos, hcF_eq⟩ : ∃ cF : ℝ, 0 < cF ∧
      cF = (∑ i : n, ∑ j : n, F₁ i j ^ 2) + (∑ i : n, ∑ j : n, F₂ i j ^ 2) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨ε, hε_pos, hε_eq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε = α / (2 * μP_max * cF) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨cG, _, hcG_eq⟩ : ∃ cG : ℝ, 0 ≤ cG ∧
      cG = (∑ i : n, ∑ j : r, G₁ i j ^ 2) + (∑ i : n, ∑ j : r, G₂ i j ^ 2) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK_nonneg, hK_eq⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = μP_max * (1 + 1 / ε) * cG :=
    ⟨_, by positivity, rfl⟩
  refine ⟨(2 / α) * μP_max, (2 / α) * K, by positivity, by positivity, ?_⟩
  intro Ω _ μ ω hω z₀ w hw z
  have := hω.1
  have hz_lp : ∀ k i, MemLp (fun a ↦ z k a i) 2 μ :=
    Matrix.memLp_stochStateTrajectory F₁ F₂ 0 G₁ G₂ hω z₀
      (isNoiseNonAnticipative_const ω 0) hw.1 (fun _ _ ↦ MemLp.zero) hw.2.1
  have hstep : ∀ k : ℕ,
      (∫ a, z (k + 1) a ⬝ᵥ (P *ᵥ z (k + 1) a) ∂μ) ≤
        (∫ a, z k a ⬝ᵥ (P *ᵥ z k a) ∂μ) - (α / 2) * (∫ a, z k a ⬝ᵥ z k a ∂μ) +
          K * (∫ a, w k a ⬝ᵥ w k a ∂μ) := by
    intro k
    have hsucc := Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
      F₁ F₂ (0 : Matrix n Empty ℝ) G₁ G₂ hω z₀
      (u := (0 : ℕ → Ω → Empty → ℝ)) (v := w)
      (isNoiseNonAnticipative_const ω 0) hw.1 (fun _ _ ↦ MemLp.zero) hw.2.1 P k
    have hpt : ∀ a : Ω,
        ((F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a) ⬝ᵥ
          (P *ᵥ (F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a)) +
         (F₂ *ᵥ z k a + G₂ *ᵥ w k a) ⬝ᵥ (P *ᵥ (F₂ *ᵥ z k a + G₂ *ᵥ w k a))) ≤
        z k a ⬝ᵥ (P *ᵥ z k a) - (α / 2) * (z k a ⬝ᵥ z k a) + K * (w k a ⬝ᵥ w k a) := by
      intro a
      let xa := z k a
      let ua := w k a
      have hsub_eq : xa ⬝ᵥ (Matrix.stochLyapunovMap F₁ F₂ P *ᵥ xa) =
          xa ⬝ᵥ (P *ᵥ xa) - xa ⬝ᵥ ((P - Matrix.stochLyapunovMap F₁ F₂ P) *ᵥ xa) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
      have hlyap : xa ⬝ᵥ (Matrix.stochLyapunovMap F₁ F₂ P *ᵥ xa) ≤
          xa ⬝ᵥ (P *ᵥ xa) - α * (xa ⬝ᵥ xa) := by
        rw [hsub_eq]; linarith [(hΔbds xa).1]
      have hquad_pair : ∀ (F : Matrix n n ℝ) (G : Matrix n r ℝ),
          (F *ᵥ xa + G *ᵥ ua) ⬝ᵥ (P *ᵥ (F *ᵥ xa + G *ᵥ ua)) ≤
            (1 + ε) * ((F *ᵥ xa) ⬝ᵥ (P *ᵥ (F *ᵥ xa))) +
              (1 + 1 / ε) * ((G *ᵥ ua) ⬝ᵥ (P *ᵥ (G *ᵥ ua))) := fun F G ↦ by
        have hexp := hP.isHermitian.isSymm.add_dotProduct_mulVec_add (F *ᵥ xa) (G *ᵥ ua)
        have hy := two_mul_quad_le_young hP hε_pos (F *ᵥ xa) (G *ᵥ ua)
        linarith
      have heps_bound : ε * ((F₁ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₁ *ᵥ xa)) +
          (F₂ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₂ *ᵥ xa))) ≤ (α / 2) * (xa ⬝ᵥ xa) := by
        have hsumF : (F₁ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₁ *ᵥ xa)) +
            (F₂ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₂ *ᵥ xa)) ≤ μP_max * cF * (xa ⬝ᵥ xa) := by
          have hb := pair_quad_bound hPmax (fun x ↦ (hPbds x).2) F₁ F₂ xa
          have hle1 : μP_max * ((∑ i : n, ∑ j : n, F₁ i j ^ 2) +
              (∑ i : n, ∑ j : n, F₂ i j ^ 2)) ≤ μP_max * cF := by
            rw [hcF_eq]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hPmax.le
          exact hb.trans (mul_le_mul_of_nonneg_right hle1 (dotProduct_self_nonneg'' xa))
        have hε_prod : ε * (μP_max * cF) = α / 2 := by
          rw [hε_eq]; field_simp [hPmax.ne', hcF_pos.ne']
        calc ε * ((F₁ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₁ *ᵥ xa)) +
              (F₂ *ᵥ xa) ⬝ᵥ (P *ᵥ (F₂ *ᵥ xa)))
            ≤ ε * (μP_max * cF * (xa ⬝ᵥ xa)) := mul_le_mul_of_nonneg_left hsumF hε_pos.le
          _ = (ε * (μP_max * cF)) * (xa ⬝ᵥ xa) := by ring
          _ = (α / 2) * (xa ⬝ᵥ xa) := by rw [hε_prod]
      have hu_bound : (1 + 1 / ε) * ((G₁ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₁ *ᵥ ua)) +
          (G₂ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₂ *ᵥ ua))) ≤ K * (ua ⬝ᵥ ua) := by
        have hsumG : (G₁ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₁ *ᵥ ua)) +
            (G₂ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₂ *ᵥ ua)) ≤ μP_max * cG * (ua ⬝ᵥ ua) := by
          simpa only [← hcG_eq] using pair_quad_bound hPmax (fun x ↦ (hPbds x).2) G₁ G₂ ua
        have h1 : (1 + 1 / ε) * ((G₁ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₁ *ᵥ ua)) +
            (G₂ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₂ *ᵥ ua))) ≤ (1 + 1 / ε) * (μP_max * cG * (ua ⬝ᵥ ua)) :=
          mul_le_mul_of_nonneg_left hsumG (by positivity)
        have hK_prod : (1 + 1 / ε) * (μP_max * cG) = K := by rw [hK_eq]; ring
        calc (1 + 1 / ε) * ((G₁ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₁ *ᵥ ua)) +
              (G₂ *ᵥ ua) ⬝ᵥ (P *ᵥ (G₂ *ᵥ ua)))
            ≤ (1 + 1 / ε) * (μP_max * cG * (ua ⬝ᵥ ua)) := h1
          _ = ((1 + 1 / ε) * (μP_max * cG)) * (ua ⬝ᵥ ua) := by ring
          _ = K * (ua ⬝ᵥ ua) := by rw [hK_prod]
      have hdot_eq := (Matrix.dotProduct_stochLyapunovMap_mulVec F₁ F₂ P xa).symm
      have hq1 := hquad_pair F₁ G₁
      have hq2 := hquad_pair F₂ G₂
      simp only [Matrix.zero_mulVec, add_zero]
      linarith
    have hint_lhs : Integrable (fun a ↦
        (F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a) ⬝ᵥ
          (P *ᵥ (F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a)) +
         (F₂ *ᵥ z k a + G₂ *ᵥ w k a) ⬝ᵥ (P *ᵥ (F₂ *ᵥ z k a + G₂ *ᵥ w k a))) μ := by
      have hd : ∀ i, MemLp (fun a ↦ (F₁ *ᵥ z k a + G₁ *ᵥ w k a) i) 2 μ := fun i ↦
        (memLp_mulVec_coord' F₁ (hz_lp k) i).add (memLp_mulVec_coord' G₁ (hw.2.1 k) i)
      have hg : ∀ i, MemLp (fun a ↦ (F₂ *ᵥ z k a + G₂ *ᵥ w k a) i) 2 μ := fun i ↦
        (memLp_mulVec_coord' F₂ (hz_lp k) i).add (memLp_mulVec_coord' G₂ (hw.2.1 k) i)
      have hint_eq : (fun a ↦
          (F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a) ⬝ᵥ
            (P *ᵥ (F₁ *ᵥ z k a + (0 : Matrix n Empty ℝ) *ᵥ (0 : Empty → ℝ) + G₁ *ᵥ w k a)) +
           (F₂ *ᵥ z k a + G₂ *ᵥ w k a) ⬝ᵥ (P *ᵥ (F₂ *ᵥ z k a + G₂ *ᵥ w k a))) =
          (fun a ↦ (F₁ *ᵥ z k a + G₁ *ᵥ w k a) ⬝ᵥ (P *ᵥ (F₁ *ᵥ z k a + G₁ *ᵥ w k a))) +
           (fun a ↦ (F₂ *ᵥ z k a + G₂ *ᵥ w k a) ⬝ᵥ (P *ᵥ (F₂ *ᵥ z k a + G₂ *ᵥ w k a))) := by
        ext a; simp only [Matrix.zero_mulVec, add_zero, Pi.add_apply]
      rw [hint_eq]
      exact (integrable_quad_of_memLp hd P).add (integrable_quad_of_memLp hg P)
    have hint_zPz := integrable_quad_of_memLp (hz_lp k) P
    have hint_zz := integrable_dotProduct_of_memLp' (hz_lp k) (hz_lp k)
    have hint_ww := integrable_dotProduct_of_memLp' (hw.2.1 k) (hw.2.1 k)
    have hint_sub : Integrable (fun a ↦
        z k a ⬝ᵥ (P *ᵥ z k a) - (α / 2) * (z k a ⬝ᵥ z k a)) μ :=
      hint_zPz.sub (hint_zz.const_mul (α / 2))
    have hint_rhs : Integrable (fun a ↦
        z k a ⬝ᵥ (P *ᵥ z k a) - (α / 2) * (z k a ⬝ᵥ z k a) + K * (w k a ⬝ᵥ w k a)) μ :=
      hint_sub.add (hint_ww.const_mul K)
    have hle := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add hint_sub (hint_ww.const_mul K),
      integral_sub hint_zPz (hint_zz.const_mul (α / 2)),
      integral_const_mul, integral_const_mul] at hle
    exact hsucc.le.trans hle
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ a, z k a ⬝ᵥ z k a ∂μ) ≤
        ((2 / α) * μP_max) * (z₀ ⬝ᵥ z₀) + ((2 / α) * K) * l2ProcessNormSq μ w := by
    intro N
    have hsum_step : ∑ k ∈ Finset.range N, (α / 2) * (∫ a, z k a ⬝ᵥ z k a ∂μ) ≤
        ∑ k ∈ Finset.range N, ((∫ a, z k a ⬝ᵥ (P *ᵥ z k a) ∂μ) -
          (∫ a, z (k + 1) a ⬝ᵥ (P *ᵥ z (k + 1) a) ∂μ) + K * (∫ a, w k a ⬝ᵥ w k a ∂μ)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun k ↦ ∫ a, z k a ⬝ᵥ (P *ᵥ z k a) ∂μ) N] at hsum_step
    have h0 : ∫ a, z 0 a ⬝ᵥ (P *ᵥ z 0 a) ∂μ ≤ μP_max * (z₀ ⬝ᵥ z₀) := by
      have hz0 : z 0 = fun _ ↦ z₀ := Matrix.stochStateTrajectory_zero _ _ _ _ _ _ _ _ _
      simpa [hz0] using (hPbds z₀).2
    have hN : 0 ≤ ∫ a, z N a ⬝ᵥ (P *ᵥ z N a) ∂μ :=
      integral_nonneg fun a ↦ posSemidef_quad_nonneg hP.posSemidef (z N a)
    have hw_sum : ∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ w k a ∂μ ≤ l2ProcessNormSq μ w := by
      rw [ProbabilityTheory.l2ProcessNormSq_def]
      exact hw.2.2.sum_le_tsum (Finset.range N) fun k _ ↦
        integral_nonneg fun a ↦ dotProduct_self_nonneg'' (w k a)
    have h1 : (α / 2) * (∑ k ∈ Finset.range N, ∫ a, z k a ⬝ᵥ z k a ∂μ) ≤
        μP_max * (z₀ ⬝ᵥ z₀) + K * l2ProcessNormSq μ w := by
      have hkw := mul_le_mul_of_nonneg_left hw_sum hK_nonneg
      linarith
    have hdiv := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / α by positivity)
    have hα2 : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rw [← mul_assoc, hα2, one_mul] at hdiv
    exact hdiv.trans_eq (by ring)
  have hsumm : Summable (fun k : ℕ ↦ ∫ a, z k a ⬝ᵥ z k a ∂μ) :=
    summable_of_sum_range_le (fun k ↦ integral_nonneg fun a ↦ dotProduct_self_nonneg'' (z k a))
      hpartial
  exact ⟨hsumm, hsumm.tendsto_atTop_zero, hsumm.tsum_le_of_sum_range_le hpartial⟩

section CoupledGARESection2

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]

private lemma stageCost1_abs_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (C : Matrix p n ℝ) (γ : ℝ)
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ}
    (hx : ∀ i, MemLp (fun a ↦ x a i) 2 μ)
    (hu : ∀ i, MemLp (fun a ↦ u a i) 2 μ)
    (hv : ∀ i, MemLp (fun a ↦ v a i) 2 μ) :
    ‖stageCost1 μ C γ x u v‖ ≤
      γ ^ 2 * (∫ a, v a ⬝ᵥ v a ∂μ) +
        ((∑ i : p, ∑ j : n, C i j ^ 2) * (∫ a, x a ⬝ᵥ x a ∂μ) +
          (∫ a, u a ⬝ᵥ u a ∂μ)) := by
  obtain ⟨cC, _, hcC_eq⟩ : ∃ cC : ℝ, 0 ≤ cC ∧ cC = ∑ i : p, ∑ j : n, C i j ^ 2 :=
    ⟨_, by positivity, rfl⟩
  rw [← hcC_eq, Real.norm_eq_abs, stageCost1_def]
  refine abs_integral_le_integral_abs.trans ?_
  have hi_v : Integrable (fun a ↦ γ ^ 2 * (v a ⬝ᵥ v a)) μ :=
    (integrable_dotProduct_of_memLp' hv hv).const_mul (γ ^ 2)
  have hi_cx : Integrable (fun a ↦ (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a)) μ :=
    integrable_dotProduct_of_memLp' (memLp_mulVec_coord' C hx) (memLp_mulVec_coord' C hx)
  have hi_x : Integrable (fun a ↦ cC * (x a ⬝ᵥ x a)) μ :=
    (integrable_dotProduct_of_memLp' hx hx).const_mul cC
  have hi_u : Integrable (fun a ↦ u a ⬝ᵥ u a) μ := integrable_dotProduct_of_memLp' hu hu
  have hi_xu : Integrable (fun a ↦ cC * (x a ⬝ᵥ x a) + (u a ⬝ᵥ u a)) μ := hi_x.add hi_u
  have hi_abs : Integrable (fun a ↦
      |γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) - (u a ⬝ᵥ u a)|) μ :=
    ((hi_v.sub hi_cx).sub hi_u).abs
  have hm := integral_mono hi_abs (hi_v.add hi_xu) fun a ↦ by
    have hv0 : 0 ≤ γ ^ 2 * (v a ⬝ᵥ v a) :=
      mul_nonneg (sq_nonneg γ) (dotProduct_self_nonneg'' _)
    have hcx0 : 0 ≤ (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) := dotProduct_self_nonneg'' _
    have hu0 : 0 ≤ u a ⬝ᵥ u a := dotProduct_self_nonneg'' _
    have h1 := abs_sub (γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a)) (u a ⬝ᵥ u a)
    have h2 := abs_sub (γ ^ 2 * (v a ⬝ᵥ v a)) ((C *ᵥ x a) ⬝ᵥ (C *ᵥ x a))
    rw [abs_of_nonneg hu0] at h1
    rw [abs_of_nonneg hv0, abs_of_nonneg hcx0] at h2
    have hcx : (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) ≤ cC * (x a ⬝ᵥ x a) :=
      hcC_eq ▸ mulVec_dotProduct_mulVec_le C (x a)
    change _ ≤ γ ^ 2 * (v a ⬝ᵥ v a) + (cC * (x a ⬝ᵥ x a) + (u a ⬝ᵥ u a))
    linarith
  simpa only [integral_add hi_v hi_xu, integral_add hi_x hi_u,
    integral_const_mul, Pi.add_apply] using hm

private lemma closedLoop_riccati_step_identities [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    {P₁s : Matrix n n ℝ} {K₁s : Matrix m₂ n ℝ}
    {P₂s : Matrix n n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hgare : Matrix.IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s) :
    (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - (Cᵀ * C) -
      K₂sᵀ * K₂s + (γ ^ 2) • (K₁sᵀ * K₁s) = P₁s) ∧
    (Matrix.gareDelta1 C₁ C₂ γ P₁s * K₁s =
      -(C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂)) ∧
    (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s + (Cᵀ * C) +
      K₂sᵀ * K₂s = P₂s) ∧
    (Matrix.gareDelta2 B₁ P₂s * K₂s = -(B₁ᵀ * P₂s * (A₁ + C₁ * K₁s))) := by
  rw [Matrix.isCoupledGARE_def] at hgare
  rcases hgare with ⟨hP1_symm, hP2_symm, hwd, hRic1, hRic2, hK1_eq, hK2_eq⟩
  have hid := Matrix.stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ
    hP1_symm hP2_symm hK1_eq hK2_eq (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne')
  have hric1_ident : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁s K₁s K₂s - (Cᵀ * C) -
      K₂sᵀ * K₂s + (γ ^ 2) • (K₁sᵀ * K₁s) = P₁s := by
    rw [hid.2.1]
    exact sub_eq_zero.mp (by rw [← hRic1]; abel)
  have hric2_ident : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂s K₁s K₂s + (Cᵀ * C) +
      K₂sᵀ * K₂s = P₂s := by
    rw [hid.2.2.2]
    exact sub_eq_zero.mp (by rw [← hRic2]; abel)
  have hM₁T : ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂)ᵀ =
      C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂ := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP1_symm.eq, Matrix.mul_assoc]
  have hΔ₁K₁ : Matrix.gareDelta1 C₁ C₂ γ P₁s * K₁s =
      -(C₁ᵀ * P₁s * (A₁ + B₁ * K₂s) + C₂ᵀ * P₁s * A₂) := by
    rw [hK1_eq, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hwd.1.det_pos.ne'), Matrix.one_mul, hM₁T]
  have hM₂T : ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁)ᵀ = B₁ᵀ * P₂s * (A₁ + C₁ * K₁s) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP2_symm.eq, Matrix.mul_assoc]
  have hΔ₂K₂ : Matrix.gareDelta2 B₁ P₂s * K₂s = -(B₁ᵀ * P₂s * (A₁ + C₁ * K₁s)) := by
    rw [hK2_eq, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hwd.2.1.det_pos.ne'), Matrix.one_mul, hM₂T]
  exact ⟨hric1_ident, hΔ₁K₁, hric2_ident, hΔ₂K₂⟩

private lemma closedLoopDistTraj_eq_driven {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v =
      Matrix.stochStateTrajectory (A₁ + B₁ * K₂) A₂
        (0 : Matrix n Empty ℝ) C₁ C₂ ω x₀ 0 v := by
  have hpt : ∀ k a, Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v k a =
      Matrix.stochStateTrajectory (A₁ + B₁ * K₂) A₂
        (0 : Matrix n Empty ℝ) C₁ C₂ ω x₀ 0 v k a := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      simp [Matrix.closedLoopDistTraj_succ, Matrix.stochStateTrajectory_succ, ih a]
  funext k a
  exact hpt k a

private lemma summable_linMap_traj_of_summable {Ω s m : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype m] {μ : Measure Ω} (K : Matrix m s ℝ)
    {x : ℕ → Ω → s → ℝ} (hx_lp : ∀ k i, MemLp (fun a ↦ x k a i) 2 μ)
    (hx_sum : Summable (fun k : ℕ ↦ ∫ a, x k a ⬝ᵥ x k a ∂μ)) :
    Summable (fun k : ℕ ↦ ∫ a, (K *ᵥ x k a) ⬝ᵥ (K *ᵥ x k a) ∂μ) := by
  let cK : ℝ := ∑ i : m, ∑ j : s, K i j ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ dotProduct_self_nonneg'' _)
    (fun k ↦ ?_) (hx_sum.mul_left cK)
  have hi1 := integrable_dotProduct_of_memLp'
    (memLp_mulVec_coord' K (hx_lp k)) (memLp_mulVec_coord' K (hx_lp k))
  have hi2 := (integrable_dotProduct_of_memLp' (hx_lp k) (hx_lp k)).const_mul cK
  rw [← integral_const_mul]
  exact integral_mono hi1 hi2 fun a ↦ mulVec_dotProduct_mulVec_le K (x k a)

private lemma integral_sub_mulVec_le {Ω s m : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype m] {μ : Measure Ω} (K : Matrix m s ℝ)
    {y : Ω → m → ℝ} {x : Ω → s → ℝ}
    (hy : ∀ i, MemLp (fun a ↦ y a i) 2 μ) (hx : ∀ i, MemLp (fun a ↦ x a i) 2 μ) :
    (∫ a, (y a - K *ᵥ x a) ⬝ᵥ (y a - K *ᵥ x a) ∂μ) ≤
      2 * (∫ a, y a ⬝ᵥ y a ∂μ) +
        2 * (∑ i : m, ∑ j : s, K i j ^ 2) * (∫ a, x a ⬝ᵥ x a ∂μ) := by
  obtain ⟨cK, _, hcK_eq⟩ : ∃ cK : ℝ, 0 ≤ cK ∧ cK = ∑ i : m, ∑ j : s, K i j ^ 2 :=
    ⟨_, by positivity, rfl⟩
  rw [← hcK_eq]
  have hyk : ∀ i, MemLp (fun a ↦ (y a - K *ᵥ x a) i) 2 μ := fun i ↦
    (hy i).sub (memLp_mulVec_coord' K hx i)
  have hi_l := integrable_dotProduct_of_memLp' hyk hyk
  have hi_y : Integrable (fun a ↦ 2 * (y a ⬝ᵥ y a)) μ :=
    (integrable_dotProduct_of_memLp' hy hy).const_mul 2
  have hi_x : Integrable (fun a ↦ 2 * cK * (x a ⬝ᵥ x a)) μ :=
    (integrable_dotProduct_of_memLp' hx hx).const_mul (2 * cK)
  have hm := integral_mono hi_l (hi_y.add hi_x) fun a ↦ by
    have h1 : (y a - K *ᵥ x a) ⬝ᵥ (y a - K *ᵥ x a) ≤
        2 * (y a ⬝ᵥ y a) + 2 * ((K *ᵥ x a) ⬝ᵥ (K *ᵥ x a)) := by
      simp only [dotProduct, Pi.sub_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg (y a i + (K *ᵥ x a) i)]
    have h2 : (K *ᵥ x a) ⬝ᵥ (K *ᵥ x a) ≤ cK * (x a ⬝ᵥ x a) :=
      hcK_eq ▸ mulVec_dotProduct_mulVec_le K (x a)
    change _ ≤ 2 * (y a ⬝ᵥ y a) + 2 * cK * (x a ⬝ᵥ x a)
    linarith
  simpa only [integral_add hi_y hi_x, integral_const_mul, Pi.add_apply] using hm

end CoupledGARESection2

/-- **Bounded Real Lemma (`\|\mathcal{L}\| < \gamma`)**: any stabilizing coupled GARE solution
`(P₁*, K₁*, P₂*, K₂*)` with `0 < γ` achieves strict disturbance attenuation
`Matrix.PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂* γ`. -/
theorem perturbationNormLt_of_isStabilizingCoupledGARE.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P₁s : Matrix n n ℝ} {K₁s : Matrix m₂ n ℝ}
    {P₂s : Matrix n n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hsol : Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s) :
    Matrix.PerturbationNormLt.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C K₂s γ := by
  have hsteps := closedLoop_riccati_step_identities A₁ A₂ B₁ C₁ C₂ C γ hsol.1
  rw [Matrix.isStabilizingCoupledGARE_def] at hsol
  rcases hsol with ⟨hgare, hP1_neg, _, hadm, hcl_asms⟩
  rw [Matrix.isCoupledGARE_def] at hgare
  rcases hgare with ⟨hP1_symm, _, hwd, _, _, _, _⟩
  obtain ⟨lam1, _, hlam1, _, hΔ₁bds⟩ := exists_quadratic_bounds_of_posDef hwd.1
  obtain ⟨_, Mcl, _, hMcl_nonneg, hcl_bound⟩ :=
    exists_l2_state_bound_of_isASMS.{u₁, u₃, u}
      (A₁ + B₁ * K₂s + C₁ * K₁s) (A₂ + C₂ * K₁s) C₁ C₂ hcl_asms
  let cK1 : ℝ := ∑ i : m₂, ∑ j : n, K₁s i j ^ 2
  have hcK1_nonneg : 0 ≤ cK1 := by positivity
  let denom : ℝ := 2 * cK1 * Mcl + 2
  have hdenom_pos : 0 < denom := by positivity
  let κ : ℝ := min (lam1 / denom) (γ ^ 2 / 2)
  have hκ_pos : 0 < κ := lt_min (div_pos hlam1 hdenom_pos) (by positivity)
  let η : ℝ := √(γ ^ 2 - κ)
  have hη_sq : η ^ 2 = γ ^ 2 - κ :=
    Real.sq_sqrt (by linarith [min_le_right (lam1 / denom) (γ ^ 2 / 2)])
  have hη_lt : η < γ := by
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_lt_sqrt (by linarith [min_le_right (lam1 / denom) (γ ^ 2 / 2)]) (by linarith)
  rw [Matrix.perturbationNormLt_def]
  refine ⟨η, ⟨Real.sqrt_nonneg _, hη_lt⟩, ?_⟩
  intro Ω _ μ ω hω v hv
  have := hω.1
  let x := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s 0 v
  let w : ℕ → Ω → m₂ → ℝ := fun k a ↦ v k a - K₁s *ᵥ x k a
  have hx_na := Matrix.isNoiseNonAnticipative_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s 0 hv.1
  have hx_lp := Matrix.memLp_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ hω K₂s 0 hv.1 hv.2.1
  have hw_na : IsNoiseNonAnticipative ω w :=
    (isNoiseNonAnticipative_iff ω w).mpr fun k i ↦
      ((isNoiseNonAnticipative_iff ω v).mp hv.1 k i).sub
        ((isNoiseNonAnticipative_iff ω _).mp (isNoiseNonAnticipative_mulVec K₁s hx_na) k i)
  have hw_lp_coord : ∀ k i, MemLp (fun a ↦ w k a i) 2 μ := fun k i ↦
    (hv.2.1 k i).sub (memLp_mulVec_coord' K₁s (hx_lp k) i)
  have hx_eq_driven : x = Matrix.stochStateTrajectory (A₁ + B₁ * K₂s + C₁ * K₁s)
      (A₂ + C₂ * K₁s) (0 : Matrix n Empty ℝ) C₁ C₂ ω 0 0 w := by
    have hpt : ∀ k a, x k a = Matrix.stochStateTrajectory (A₁ + B₁ * K₂s + C₁ * K₁s)
        (A₂ + C₂ * K₁s) (0 : Matrix n Empty ℝ) C₁ C₂ ω 0 0 w k a := by
      intro k
      induction k with
      | zero => intro a; rfl
      | succ k ih =>
        intro a
        simp only [x, Matrix.closedLoopDistTraj_succ, Matrix.stochStateTrajectory_succ,
          Matrix.zero_mulVec, add_zero, ← ih a, w]
        simp only [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    funext k a
    exact hpt k a
  have hx_summ_adm : Summable (fun k : ℕ ↦ ∫ a, x k a ⬝ᵥ x k a ∂μ) := by
    obtain ⟨_, _, _, _, hxb⟩ := exists_l2_state_bound_of_isASMS.{u₁, u₃, u}
      (A₁ + B₁ * K₂s) A₂ C₁ C₂ hadm
    dsimp only [x]
    rw [closedLoopDistTraj_eq_driven]
    exact (hxb μ ω hω 0 v hv).1
  have hw_summ : Summable (fun k : ℕ ↦ ∫ a, w k a ⬝ᵥ w k a ∂μ) :=
    Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun a ↦ dotProduct_self_nonneg'' (w k a))
      (fun k ↦ integral_sub_mulVec_le K₁s (hv.2.1 k) (hx_lp k))
      ((hv.2.2.mul_left 2).add (hx_summ_adm.mul_left (2 * cK1)))
  have hcl_res := hcl_bound μ ω hω 0 w ⟨hw_na, hw_lp_coord, hw_summ⟩
  rw [← hx_eq_driven] at hcl_res
  have hx_tsum_le : (∑' k : ℕ, ∫ a, x k a ⬝ᵥ x k a ∂μ) ≤ Mcl * l2ProcessNormSq μ w := by
    simpa using hcl_res.2.2
  have hv_le_w_tsum : l2ProcessNormSq μ v ≤ (2 * cK1 * Mcl + 2) * l2ProcessNormSq μ w := by
    have hterm : ∀ k : ℕ, (∫ a, v k a ⬝ᵥ v k a ∂μ) ≤
        2 * (∫ a, w k a ⬝ᵥ w k a ∂μ) + 2 * cK1 * (∫ a, x k a ⬝ᵥ x k a ∂μ) := fun k ↦ by
      have hv_eq : v k = fun a ↦ w k a - (-K₁s) *ᵥ x k a := by
        ext a i; simp [w, Matrix.neg_mulVec]
      have hnegK : (∑ i : m₂, ∑ j : n, (-K₁s) i j ^ 2) = cK1 := by simp [cK1]
      simpa only [hv_eq, hnegK] using integral_sub_mulVec_le (-K₁s) (hw_lp_coord k) (hx_lp k)
    have hsum_rhs := (hw_summ.mul_left 2).add (hcl_res.1.mul_left (2 * cK1))
    rw [ProbabilityTheory.l2ProcessNormSq_def]
    calc (∑' k : ℕ, ∫ a, v k a ⬝ᵥ v k a ∂μ)
        ≤ ∑' k : ℕ, (2 * (∫ a, w k a ⬝ᵥ w k a ∂μ) + 2 * cK1 * (∫ a, x k a ⬝ᵥ x k a ∂μ)) :=
          hv.2.2.tsum_le_tsum hterm hsum_rhs
      _ = 2 * l2ProcessNormSq μ w + 2 * cK1 * (∑' k : ℕ, ∫ a, x k a ⬝ᵥ x k a ∂μ) := by
          rw [Summable.tsum_add (hw_summ.mul_left _) (hcl_res.1.mul_left _),
            tsum_mul_left, tsum_mul_left, ProbabilityTheory.l2ProcessNormSq_def]
      _ ≤ 2 * l2ProcessNormSq μ w + 2 * cK1 * (Mcl * l2ProcessNormSq μ w) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_tsum_le
            (mul_nonneg zero_le_two hcK1_nonneg))
      _ = (2 * cK1 * Mcl + 2) * l2ProcessNormSq μ w := by ring
  have hstep_out : ∀ k : ℕ,
      (∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) =
        γ ^ 2 * (∫ a, v k a ⬝ᵥ v k a ∂μ) +
          ((∫ a, x (k + 1) a ⬝ᵥ (P₁s *ᵥ x (k + 1) a) ∂μ) -
           (∫ a, x k a ⬝ᵥ (P₁s *ᵥ x k a) ∂μ)) -
          (∫ a, w k a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w k a) ∂μ) := fun k ↦ by
    have hst := stageCost1_step_identity A₁ A₂ B₁ C₁ C₂ C γ hω hP1_symm hsteps.1 hsteps.2.1
      0 hv.1 hv.2.1 k
    dsimp only [x, w] at hst ⊢
    rw [stageCost1_def] at hst
    have hi_v := (integrable_dotProduct_of_memLp' (hv.2.1 k) (hv.2.1 k)).const_mul (γ ^ 2)
    have hi_cx := integrable_dotProduct_of_memLp'
      (memLp_mulVec_coord' C (hx_lp k)) (memLp_mulVec_coord' C (hx_lp k))
    have hi_kx := integrable_dotProduct_of_memLp'
      (memLp_mulVec_coord' K₂s (hx_lp k)) (memLp_mulVec_coord' K₂s (hx_lp k))
    have hpt_out : (fun a ↦ γ ^ 2 * (v k a ⬝ᵥ v k a) -
        (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) - (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a)) =
        fun a ↦ γ ^ 2 * (v k a ⬝ᵥ v k a) -
          ((C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a)) := by
      ext a; ring
    have hi_out : Integrable (fun a ↦
        (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a)) μ :=
      hi_cx.add hi_kx
    rw [hpt_out, integral_sub hi_v hi_out, integral_const_mul] at hst
    linarith
  have hpartial_out : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) ≤
        γ ^ 2 * (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) -
          lam1 * (∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ w k a ∂μ) := by
    intro N
    have hsum_tel : (∑ k ∈ Finset.range N,
        ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) =
        γ ^ 2 * (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) +
          ((∫ a, x N a ⬝ᵥ (P₁s *ᵥ x N a) ∂μ) - (∫ a, x 0 a ⬝ᵥ (P₁s *ᵥ x 0 a) ∂μ)) -
          (∑ k ∈ Finset.range N,
            ∫ a, w k a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w k a) ∂μ) := by
      simp_rw [hstep_out, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have htel := Finset.sum_range_sub (fun k ↦ ∫ a, x k a ⬝ᵥ (P₁s *ᵥ x k a) ∂μ) N
      linarith
    have hx0_zero : ∫ a, x 0 a ⬝ᵥ (P₁s *ᵥ x 0 a) ∂μ = 0 := by
      have hx0 : x 0 = fun _ ↦ 0 := Matrix.closedLoopDistTraj_zero _ _ _ _ _ _ _ _ _
      simp [hx0]
    have hxN_nonpos : ∫ a, x N a ⬝ᵥ (P₁s *ᵥ x N a) ∂μ ≤ 0 := by
      have hneg : 0 ≤ -(∫ a, x N a ⬝ᵥ (P₁s *ᵥ x N a) ∂μ) := by
        simpa only [← integral_neg, ← dotProduct_neg, ← Matrix.neg_mulVec] using
          integral_nonneg fun a ↦ posSemidef_quad_nonneg hP1_neg.posSemidef (x N a)
      linarith
    have hw_lower : lam1 * (∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ w k a ∂μ) ≤
        ∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ w k a) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hi1 :=
        (integrable_dotProduct_of_memLp' (hw_lp_coord k) (hw_lp_coord k)).const_mul lam1
      have hi2 := integrable_quad_of_memLp (hw_lp_coord k) (Matrix.gareDelta1 C₁ C₂ γ P₁s)
      rw [← integral_const_mul]
      exact integral_mono hi1 hi2 fun a ↦ (hΔ₁bds (w k a)).1
    linarith
  have hout_summ : Summable (fun k : ℕ ↦
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) :=
    summable_of_sum_range_le (c := γ ^ 2 * l2ProcessNormSq μ v)
      (fun k ↦ integral_nonneg fun a ↦ add_nonneg
        (dotProduct_self_nonneg'' (C *ᵥ x k a)) (dotProduct_self_nonneg'' (K₂s *ᵥ x k a)))
      fun N ↦ by
        have hv_sub : ∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ ≤ l2ProcessNormSq μ v := by
          rw [ProbabilityTheory.l2ProcessNormSq_def]
          exact hv.2.2.sum_le_tsum (Finset.range N) fun k _ ↦
            integral_nonneg fun a ↦ dotProduct_self_nonneg'' (v k a)
        have hw_sub : 0 ≤ ∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ w k a ∂μ :=
          Finset.sum_nonneg fun k _ ↦ integral_nonneg fun a ↦ dotProduct_self_nonneg'' (w k a)
        have h1 : γ ^ 2 * (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) ≤
            γ ^ 2 * l2ProcessNormSq μ v := mul_le_mul_of_nonneg_left hv_sub (sq_nonneg γ)
        have h2 : 0 ≤ lam1 * (∑ k ∈ Finset.range N, ∫ a, w k a ⬝ᵥ w k a ∂μ) :=
          mul_nonneg hlam1.le hw_sub
        linarith [hpartial_out N]
  have htsum_bound : (∑' k : ℕ,
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) ≤
      γ ^ 2 * l2ProcessNormSq μ v - lam1 * l2ProcessNormSq μ w := by
    refine le_of_tendsto_of_tendsto hout_summ.hasSum.tendsto_sum_nat
      ((hv.2.2.hasSum.tendsto_sum_nat.const_mul (γ ^ 2)).sub
        (hw_summ.hasSum.tendsto_sum_nat.const_mul lam1))
      (Eventually.of_forall fun N ↦ hpartial_out N)
  have hκ_bound : κ * l2ProcessNormSq μ v ≤ lam1 * l2ProcessNormSq μ w := by
    have hw_nn : 0 ≤ l2ProcessNormSq μ w := ProbabilityTheory.l2ProcessNormSq_nonneg μ w
    calc κ * l2ProcessNormSq μ v
        ≤ (lam1 / denom) * l2ProcessNormSq μ v :=
          mul_le_mul_of_nonneg_right (min_le_left _ _)
            (ProbabilityTheory.l2ProcessNormSq_nonneg μ v)
      _ ≤ (lam1 / denom) * (denom * l2ProcessNormSq μ w) :=
          mul_le_mul_of_nonneg_left hv_le_w_tsum (by positivity)
      _ = lam1 * l2ProcessNormSq μ w := by field_simp [hdenom_pos.ne']
  have hle_real : (∑' k : ℕ,
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂s *ᵥ x k a) ⬝ᵥ (K₂s *ᵥ x k a) ∂μ) ≤
      η ^ 2 * l2ProcessNormSq μ v := by
    rw [hη_sq]; linarith
  exact ⟨hout_summ, (Matrix.perturbationOutEnergySq_le_ofReal_iff hω hv
    (mul_nonneg (sq_nonneg _) (ProbabilityTheory.l2ProcessNormSq_nonneg μ v))).mpr
    ⟨hout_summ, hle_real⟩⟩

/-- **Main Section II Optimality Theorem**: any stabilizing coupled GARE solution
`(P₁*, K₁*, P₂*, K₂*)` with `0 < γ` solves Problem 1 (`IsStochasticH2HInftySolution`) and
achieves exact saddle-point values $J_1(x_0, u^*, v^*) = x_0^\top P_1^* x_0$ and
$J_2(x_0, u^*, v^*) = x_0^\top P_2^* x_0$. -/
theorem isStochasticH2HInftySolution_of_isStabilizingCoupledGARE.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P₁s : Matrix n n ℝ} {K₁s : Matrix m₂ n ℝ}
    {P₂s : Matrix n n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hsol : Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s) :
    IsStochasticH2HInftySolution.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
        IsIndependentWhiteNoise μ ω →
        ∀ x₀ : n → ℝ,
          let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
          let us := fun k a ↦ K₂s *ᵥ xs k a
          let vs := fun k a ↦ K₁s *ᵥ xs k a
          perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs = x₀ ⬝ᵥ (P₁s *ᵥ x₀) ∧
            perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs = x₀ ⬝ᵥ (P₂s *ᵥ x₀) := by
  have hbrl := perturbationNormLt_of_isStabilizingCoupledGARE.{u₁, u₂, u₃, u₄, u}
    A₁ A₂ B₁ C₁ C₂ C hγ hsol
  have hsteps := closedLoop_riccati_step_identities A₁ A₂ B₁ C₁ C₂ C γ hsol.1
  rw [Matrix.isStabilizingCoupledGARE_def] at hsol
  rcases hsol with ⟨hgare, _, hP2_pos, hadm, hcl_asms⟩
  rw [Matrix.isCoupledGARE_def] at hgare
  rcases hgare with ⟨hP1_symm, hP2_symm, hwd, _, _, _, _⟩
  let cC : ℝ := ∑ i : p, ∑ j : n, C i j ^ 2
  have hxs_l2_and_vals : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
      IsIndependentWhiteNoise μ ω → ∀ x₀ : n → ℝ,
        let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
        let us := fun k a ↦ K₂s *ᵥ xs k a
        let vs := fun k a ↦ K₁s *ᵥ xs k a
        IsL2Process μ ω us ∧ IsL2Process μ ω vs ∧
          Summable (fun k : ℕ ↦ stageCost1 μ C γ (xs k) (us k) (vs k)) ∧
          Summable (fun k : ℕ ↦ stageCost2 μ C (xs k) (us k) (vs k)) ∧
          perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs = x₀ ⬝ᵥ (P₁s *ᵥ x₀) ∧
          perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs = x₀ ⬝ᵥ (P₂s *ᵥ x₀) := by
    intro Ω _ μ ω hω x₀ xs us vs
    have := hω.1
    obtain ⟨_, _, _, _, hxb⟩ := exists_l2_state_bound_of_isASMS.{u₁, 0, u}
      (A₁ + B₁ * K₂s + C₁ * K₁s) (A₂ + C₂ * K₁s)
      (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) hcl_asms
    have hxs_eq : xs = Matrix.stochStateTrajectory (A₁ + B₁ * K₂s + C₁ * K₁s) (A₂ + C₂ * K₁s)
        (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) ω x₀ 0 0 := by
      dsimp only [xs]
      rw [feedbackStateTraj_def]
      exact Matrix.stochAutTrajectory_eq_stochStateTrajectory _ _ 0 0 0 ω x₀
    have hxs_res := hxb μ ω hω x₀ (0 : ℕ → Ω → Empty → ℝ) (isL2Process_zero μ ω)
    dsimp only at hxs_res
    rw [← hxs_eq] at hxs_res
    have hxs_na : IsNoiseNonAnticipative ω xs := by
      rw [hxs_eq]
      exact Matrix.isNoiseNonAnticipative_stochStateTrajectory _ _ 0 0 0 ω x₀
        (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
    have hxs_lp : ∀ k i, MemLp (fun a ↦ xs k a i) 2 μ := fun k i ↦ by
      have hm := Matrix.memLp_stochStateTrajectory
        (A₁ + B₁ * K₂s + C₁ * K₁s) (A₂ + C₂ * K₁s)
        (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ)
        hω x₀ (u := 0) (v := 0)
        (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
        (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) k i
      exact hm.ae_eq (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun hxs_eq k) a) i).symm)
    have hus_l2 : IsL2Process μ ω us :=
      ⟨isNoiseNonAnticipative_mulVec K₂s hxs_na, fun k i ↦ memLp_mulVec_coord' K₂s (hxs_lp k) i,
        summable_linMap_traj_of_summable K₂s hxs_lp hxs_res.1⟩
    have hvs_l2 : IsL2Process μ ω vs :=
      ⟨isNoiseNonAnticipative_mulVec K₁s hxs_na, fun k i ↦ memLp_mulVec_coord' K₁s (hxs_lp k) i,
        summable_linMap_traj_of_summable K₁s hxs_lp hxs_res.1⟩
    have hr1_step : ∀ k : ℕ,
        stageCost1 μ C γ (xs k) (us k) (vs k) =
          (∫ a, xs k a ⬝ᵥ (P₁s *ᵥ xs k a) ∂μ) -
            (∫ a, xs (k + 1) a ⬝ᵥ (P₁s *ᵥ xs (k + 1) a) ∂μ) := fun k ↦ by
      have hxs_cl := feedbackStateTraj_eq_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
      have hst := stageCost1_step_identity A₁ A₂ B₁ C₁ C₂ C γ hω hP1_symm hsteps.1 hsteps.2.1
        x₀ hvs_l2.1 hvs_l2.2.1 k
      dsimp only [xs, us, vs] at hxs_cl hst ⊢
      rw [← hxs_cl] at hst
      simpa using hst
    have hr2_step : ∀ k : ℕ,
        stageCost2 μ C (xs k) (us k) (vs k) =
          (∫ a, xs k a ⬝ᵥ (P₂s *ᵥ xs k a) ∂μ) -
            (∫ a, xs (k + 1) a ⬝ᵥ (P₂s *ᵥ xs (k + 1) a) ∂μ) := fun k ↦ by
      have hxs_fr := feedbackStateTraj_eq_feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
      have hst := stageCost2_step_identity A₁ A₂ B₁ C₁ C₂ C hω hP2_symm hsteps.2.2.1 hsteps.2.2.2
        x₀ hus_l2.1 hus_l2.2.1 k
      dsimp only [xs, us, vs] at hxs_fr hst ⊢
      rw [← hxs_fr] at hst
      simpa using hst
    have hxs0 : ∀ P : Matrix n n ℝ,
        (∫ a, xs 0 a ⬝ᵥ (P *ᵥ xs 0 a) ∂μ) = x₀ ⬝ᵥ (P *ᵥ x₀) := fun P ↦ by
      have h0 : xs 0 = fun _ ↦ x₀ := Matrix.stochAutTrajectory_zero _ _ _ _
      simp [h0]
    have hquad_tsum_eq : ∀ {P : Matrix n n ℝ} {f : ℕ → ℝ},
        (∀ k, f k = (∫ a, xs k a ⬝ᵥ (P *ᵥ xs k a) ∂μ) -
          (∫ a, xs (k + 1) a ⬝ᵥ (P *ᵥ xs (k + 1) a) ∂μ)) →
        Tendsto (fun N ↦ ∫ a, xs N a ⬝ᵥ (P *ᵥ xs N a) ∂μ) atTop (𝓝 0) →
        Summable (fun k ↦ ‖f k‖) → (∑' k : ℕ, f k) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
      intro P f hf hlim hsumm
      refine (hasSum_iff_tendsto_nat_of_summable_norm hsumm).mpr ?_ |>.tsum_eq
      have hpt : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) =
          fun N : ℕ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - (∫ a, xs N a ⬝ᵥ (P *ᵥ xs N a) ∂μ) := by
        ext N
        simp_rw [hf, Finset.sum_range_sub' (fun k ↦ ∫ a, xs k a ⬝ᵥ (P *ᵥ xs k a) ∂μ) N, hxs0 P]
      rw [hpt]; simpa using tendsto_const_nhds.sub hlim
    have hs1_norm : Summable (fun k ↦ ‖stageCost1 μ C γ (xs k) (us k) (vs k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ stageCost1_abs_integral_le C γ (hxs_lp k) (hus_l2.2.1 k) (hvs_l2.2.1 k))
        ((hvs_l2.2.2.mul_left (γ ^ 2)).add ((hxs_res.1.mul_left cC).add hus_l2.2.2))
    have hs2_norm : Summable (fun k ↦ ‖stageCost2 μ C (xs k) (us k) (vs k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((hxs_res.1.mul_left cC).add hus_l2.2.2)
      rw [Real.norm_of_nonneg (stageCost2_nonneg μ C (xs k) (us k) (vs k)), stageCost2_def]
      have hi_cx := integrable_dotProduct_of_memLp'
        (memLp_mulVec_coord' C (hxs_lp k)) (memLp_mulVec_coord' C (hxs_lp k))
      have hi_u := integrable_dotProduct_of_memLp' (hus_l2.2.1 k) (hus_l2.2.1 k)
      have hi_x := (integrable_dotProduct_of_memLp' (hxs_lp k) (hxs_lp k)).const_mul cC
      rw [integral_add hi_cx hi_u, ← integral_const_mul]
      exact add_le_add (integral_mono hi_cx hi_x fun a ↦ mulVec_dotProduct_mulVec_le C (xs k a))
        le_rfl
    have hJ1 : perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs = x₀ ⬝ᵥ (P₁s *ᵥ x₀) := by
      rw [perfIndex1_def]; dsimp only; rw [← feedbackStateTraj_eq_stochStateTrajectory]
      exact hquad_tsum_eq hr1_step (tendsto_abs_quad_zero_of_tendsto_norm hxs_lp hxs_res.2.1 P₁s)
        hs1_norm
    have hJ2 : perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs = x₀ ⬝ᵥ (P₂s *ᵥ x₀) := by
      rw [perfIndex2_def]; dsimp only; rw [← feedbackStateTraj_eq_stochStateTrajectory]
      exact hquad_tsum_eq hr2_step (tendsto_abs_quad_zero_of_tendsto_norm hxs_lp hxs_res.2.1 P₂s)
        hs2_norm
    exact ⟨hus_l2, hvs_l2, hs1_norm.of_norm, hs2_norm.of_norm, hJ1, hJ2⟩
  have hquad_tsum_le : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      {x : ℕ → Ω → n → ℝ} {P : Matrix n n ℝ} {f : ℕ → ℝ} {x₀ : n → ℝ},
      (∀ k, (∫ a, x k a ⬝ᵥ (P *ᵥ x k a) ∂μ) -
        (∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ) ≤ f k) →
      (∫ a, x 0 a ⬝ᵥ (P *ᵥ x 0 a) ∂μ) = x₀ ⬝ᵥ (P *ᵥ x₀) →
      Tendsto (fun N ↦ ∫ a, x N a ⬝ᵥ (P *ᵥ x N a) ∂μ) atTop (𝓝 0) →
      Summable f → x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∑' k : ℕ, f k := by
    intro Ω _ μ x P f x₀ hge hx0 hlim hsumm
    have hle := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := x₀ ⬝ᵥ (P *ᵥ x₀)) |>.sub hlim)
      hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    · simpa using hle
    · have htel := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hge k
      rwa [Finset.sum_range_sub' (fun k ↦ ∫ a, x k a ⬝ᵥ (P *ᵥ x k a) ∂μ) N, hx0] at htel
  refine ⟨⟨hadm, hbrl, ?_, ?_⟩, ?_⟩
  · rw [isWorstCaseDisturbance_def]
    intro Ω _ μ ω hω x₀ _ _ _
    have := hω.1
    obtain ⟨_, hvs_l2, hs1_summ, _, hJ1_eq, _⟩ := hxs_l2_and_vals μ ω hω x₀
    refine ⟨hvs_l2, hs1_summ, fun v hv ↦ ?_⟩
    dsimp only
    let xv := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v
    obtain ⟨_, _, _, _, hxb⟩ := exists_l2_state_bound_of_isASMS.{u₁, u₃, u}
      (A₁ + B₁ * K₂s) A₂ C₁ C₂ hadm
    have hxv_res := hxb μ ω hω x₀ v hv
    dsimp only at hxv_res
    rw [← closedLoopDistTraj_eq_driven] at hxv_res
    have hxv_lp := Matrix.memLp_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ hω K₂s x₀ hv.1 hv.2.1
    have hr1_ge : ∀ k : ℕ,
        (∫ a, xv k a ⬝ᵥ (P₁s *ᵥ xv k a) ∂μ) -
          (∫ a, xv (k + 1) a ⬝ᵥ (P₁s *ᵥ xv (k + 1) a) ∂μ) ≤
          stageCost1 μ C γ (xv k) (fun a ↦ K₂s *ᵥ xv k a) (v k) := fun k ↦ by
      have hst := stageCost1_step_identity A₁ A₂ B₁ C₁ C₂ C γ hω hP1_symm hsteps.1 hsteps.2.1
        x₀ hv.1 hv.2.1 k
      have hw_nn : 0 ≤ ∫ a, (v k a - K₁s *ᵥ xv k a) ⬝ᵥ
          (Matrix.gareDelta1 C₁ C₂ γ P₁s *ᵥ (v k a - K₁s *ᵥ xv k a)) ∂μ :=
        integral_nonneg fun a ↦ posSemidef_quad_nonneg hwd.1.posSemidef _
      dsimp only [xv] at hst ⊢; linarith
    have hxv0 : (∫ a, xv 0 a ⬝ᵥ (P₁s *ᵥ xv 0 a) ∂μ) = x₀ ⬝ᵥ (P₁s *ᵥ x₀) := by
      have h0 : xv 0 = fun _ ↦ x₀ := Matrix.closedLoopDistTraj_zero _ _ _ _ _ _ _ _ _
      simp [h0]
    have hr1_summ : Summable (fun k : ℕ ↦
        stageCost1 μ C γ (xv k) (fun a ↦ K₂s *ᵥ xv k a) (v k)) :=
      Summable.of_norm_bounded
        ((hv.2.2.mul_left (γ ^ 2)).add ((hxv_res.1.mul_left cC).add
          (summable_linMap_traj_of_summable K₂s hxv_lp hxv_res.1)))
        (fun k ↦ stageCost1_abs_integral_le C γ (hxv_lp k)
          (memLp_mulVec_coord' K₂s (hxv_lp k)) (hv.2.1 k))
    have htraj := (Matrix.closedLoopDistTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v).symm
    refine ⟨hr1_summ, ?_⟩
    rw [hJ1_eq, perfIndex1_def]; dsimp only; rw [htraj]
    exact hquad_tsum_le μ hr1_ge hxv0
      (tendsto_abs_quad_zero_of_tendsto_norm hxv_lp hxv_res.2.1 P₁s) hr1_summ
  · intro Ω _ μ ω hω x₀ _ _ _
    have := hω.1
    obtain ⟨hus_l2, _, _, hs2_summ, _, hJ2_eq⟩ := hxs_l2_and_vals μ ω hω x₀
    refine ⟨hus_l2, hs2_summ, fun u hu ↦ ?_⟩
    dsimp only
    let xu := feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u
    intro hxu_lim hxu_summ
    have hxu_lp : ∀ k i, MemLp (fun a ↦ xu k a i) 2 μ :=
      Matrix.memLp_stochStateTrajectory (A₁ + C₁ * K₁s) (A₂ + C₂ * K₁s) B₁ 0 0
        hω x₀ hu.1 (isNoiseNonAnticipative_const ω 0) hu.2.1 (fun _ _ ↦ MemLp.zero)
    have hr2_ge : ∀ k : ℕ,
        (∫ a, xu k a ⬝ᵥ (P₂s *ᵥ xu k a) ∂μ) -
          (∫ a, xu (k + 1) a ⬝ᵥ (P₂s *ᵥ xu (k + 1) a) ∂μ) ≤
          stageCost2 μ C (xu k) (u k) (fun a ↦ K₁s *ᵥ xu k a) := fun k ↦ by
      have hst := stageCost2_step_identity A₁ A₂ B₁ C₁ C₂ C hω hP2_symm hsteps.2.2.1 hsteps.2.2.2
        x₀ hu.1 hu.2.1 k
      have hw_nn : 0 ≤ ∫ a, (u k a - K₂s *ᵥ xu k a) ⬝ᵥ
          (Matrix.gareDelta2 B₁ P₂s *ᵥ (u k a - K₂s *ᵥ xu k a)) ∂μ :=
        integral_nonneg fun a ↦ posSemidef_quad_nonneg hwd.2.1.posSemidef _
      dsimp only [xu] at hst ⊢; linarith
    have hxu0 : (∫ a, xu 0 a ⬝ᵥ (P₂s *ᵥ xu 0 a) ∂μ) = x₀ ⬝ᵥ (P₂s *ᵥ x₀) := by
      have h0 : xu 0 = fun _ ↦ x₀ := Matrix.stochStateTrajectory_zero _ _ _ _ _ _ _ _ _
      simp [h0]
    have htraj := (feedbackDistRespTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u).symm
    rw [hJ2_eq, perfIndex2_def]; dsimp only; rw [htraj]
    exact hquad_tsum_le μ hr2_ge hxu0
      (tendsto_abs_quad_zero_of_tendsto_norm hxu_lp hxu_lim P₂s) hxu_summ
  · exact fun μ ω hω x₀ ↦
      let ⟨_, _, _, _, hJ1, hJ2⟩ := hxs_l2_and_vals μ ω hω x₀
      ⟨hJ1, hJ2⟩

end MainOptimality

section CoupledGAREOptimality

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]

/-- Under exact observability (`\label{assumption}` 2) and existence of an admissible control
(`\label{assumption}` 1) in the pure stochastic LQR specialization (`[IsEmpty m₂]`) with `0 < γ`,
the coupled GAREs admit a stabilizing solution `(P₁*, K₁*, P₂*, K₂*)` with `P₁* = -P₂*` solving
Problem 1 under standard Lean axioms. -/
theorem exists_stabilizingCoupledGARE_empty_m2 [DecidableEq n]
    [DecidableEq m₁] [DecidableEq m₂] [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hobs : Matrix.IsExactObservable A₁ A₂ C)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂) :
    ∃ P₁s : Matrix n n ℝ, ∃ K₁s : Matrix m₂ n ℝ, ∃ P₂s : Matrix n n ℝ, ∃ K₂s : Matrix m₁ n ℝ,
      P₁s = -P₂s ∧
        Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
        IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s := by
  obtain ⟨_, P₁s, K₁s, P₂s, K₂s, hneg, hsol, _, _, _, _⟩ :=
    PaperLib.Matrix.stochH2HInftyIter_tendsto_of_isEmpty_m2 A₁ A₂ B₁ C₁ C₂ C γ hobs hadm
  exact ⟨P₁s, K₁s, P₂s, K₂s, hneg, hsol,
    (isStochasticH2HInftySolution_of_isStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C hγ hsol).1⟩

/-- For arbitrary disturbance dimension `m₂`, if `(A₁, A₂; C)` is exactly observable with `0 < γ`
and the zero-initialized coupled GARE recursion converges entrywise to a well-defined pair
`(P₁*, P₂*)` whose limiting control gain `K₂*` is admissible and whose coupled closed loop is ASMS,
then `(P₁*, K₁*, P₂*, K₂*)` is a stabilizing coupled GARE solution solving Problem 1 under
standard Lean axioms. -/
theorem exists_stabilizingCoupledGARE_of_tendsto_iter [DecidableEq n]
    [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hobs : Matrix.IsExactObservable A₁ A₂ C)
    {P₁s P₂s : Matrix n n ℝ}
    (hP₁ : Tendsto (fun i ↦ (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1)
      atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2)
      atTop (𝓝 P₂s))
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁s P₂s)
    (hadm : Matrix.IsAdmissibleCtrl A₁ A₂ B₁ (Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s))
    (hcl : Matrix.IsASMS
      (A₁ + B₁ * Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s +
        C₁ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)
      (A₂ + C₂ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)) :
    let K₁s := Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    let K₂s := Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
      IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s := by
  intro K₁s K₂s
  have hstab := (PaperLib.Matrix.isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter
    A₁ A₂ B₁ C₁ C₂ C γ hobs hP₁ hP₂ hwd hadm hcl).2.2
  exact ⟨hstab,
    (isStochasticH2HInftySolution_of_isStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C hγ hstab).1⟩

end CoupledGAREOptimality

end Papers.arxiv_2311_14992
