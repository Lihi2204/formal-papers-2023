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

public import Papers.arxiv_2311_14992.Optimality
public import Papers.arxiv_2311_14992.QFunctions
public import PaperLib.Optimization.Control.StochasticH2HInfty.MonotoneLQR

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Value Iteration Algorithm and Convergence Lemmas for Stochastic $H_2/H_\infty$ Control

Formalizes Algorithm 2 and Lemmas 3–7 of Section III-C and
Appendices B–D of Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`) under standard Lean axioms:

1. **Closed-Loop Covariance Operator Bridge (`\eqref{AXY1Y2}`, `\eqref{xk+1Pxk+1-xkPxk}`)**:
   `integral_dotProduct_mulVec_feedbackStateTraj_succ` and
   `integral_dotProduct_mulVec_stochStateTrajectory_feedback_step`.
2. **Algorithm 2 and Lemma 3**:
   `viMat1`, `viMat2`, `viGain1`, `viGain2`, `viGain1_zero`, `viGain2_zero`, `viVal1`, `viVal2`,
   policy improvement (`viPolicyImprovement1_isLeast`, `viPolicyImprovement2_isLeast`), value
   updates (`viVal1_succ_eq_stageCost1_add_next`, `viVal2_succ_eq_stageCost2_add_next`), and
   Riccati equivalence (`lem_vi_p_riccati`).
3. **Repaired Lemma 4**:
   `psiMat1`, `psiMat2`, `psiVal1`, `psiVal2`, one-step trajectory expectation formulas, and
   opponent-fixed comparisons `psiMat1_sub_viMat1_posSemidef` / `viVal1_le_psiVal1` and
   `psiMat2_sub_viMat2_posSemidef` / `viVal2_le_psiVal2`.
4. **Repaired Lemma 5 (`\label{LemV1V2dandiao}`, Appendix B)**:
   `viIter_empty_m2_monotone`, `viMat2_posSemidef`, `viMat2_posDef_of_posDef`, and
   `viMat1_neg_posSemidef`.
5. **Repaired Lemma 6 (`\label{LemV2youjie}`, Appendix C)**:
   `psiMat2_const_eq_sum_iterate`, `viVal2_bounded_of_isEmpty_m2`, and
   `viVal2_bounded_of_tendsto_iter`.
6. **Lemma 7 (`\label{LemV1+V2>0}`, Appendix D)**:
   `viMat_add_posSemidef` and `viVal1_add_viVal2_nonneg`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) :=
  by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (P *ᵥ x) :=
  by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef :=
  by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

private lemma dotProduct_quad_conj {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (S : Matrix r r ℝ) (x : s → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma memLp_mulVec_coord {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : ∀ j, MemLp (fun a ↦ X a j) 2 μ) (i : s) : MemLp (fun a ↦ (M *ᵥ X a) i) 2 μ := by
  classical
  have hsum : ∀ t : Finset r, MemLp (fun a ↦ ∑ j ∈ t, M i j * X a j) 2 μ := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => simp_rw [Finset.sum_insert hj]; exact ((hX j).const_mul (M i j)).add ih
  simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ

private lemma measurable_past_mulVec {Ω r s : Type*} [Fintype r]
    {ω : ℕ → Ω → ℝ} {k : ℕ} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : Measurable[pastNoiseSigma ω k] X) :
    Measurable[pastNoiseSigma ω k] (fun a ↦ M *ᵥ X a) := by
  rw [@measurable_pi_iff Ω s (fun _ ↦ ℝ) (pastNoiseSigma ω k) _]
  intro i; simp only [Matrix.mulVec, dotProduct]
  have hxc := (@measurable_pi_iff Ω r (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp hX
  exact @Finset.measurable_fun_sum ℝ r Ω _ _ _ (pastNoiseSigma ω k) _ Finset.univ
    fun j _ ↦ @Measurable.const_mul ℝ Ω _ _ (pastNoiseSigma ω k) _ _ (hxc j) (M i j)

private lemma integrable_dotProduct_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) : Integrable (fun a ↦ X a ⬝ᵥ Y a) μ := by
  simp_rw [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_mul (hY i)

private lemma integrable_quad_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ) (M : Matrix r r ℝ) :
    Integrable (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) μ :=
  integrable_dotProduct_of_memLp hX (memLp_mulVec_coord M hX)

private lemma integrable_mulVec_sq {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r] [Fintype s]
    {μ : Measure Ω} {X : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ) (M : Matrix s r ℝ) :
    Integrable (fun a ↦ (M *ᵥ X a) ⬝ᵥ (M *ᵥ X a)) μ :=
  integrable_dotProduct_of_memLp (memLp_mulVec_coord M hX) (memLp_mulVec_coord M hX)

private lemma feedbackStateTraj_memLp {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype m₁] [Fintype m₂] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) (k : ℕ) (j : n) :
    MemLp (fun a ↦ feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ k a j) 2 μ := by
  have hmem := Matrix.memLp_stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)
    (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) 0 hω x₀
    (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
    (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) k j
  have heq := Matrix.stochAutTrajectory_eq_stochStateTrajectory (m₁ := Empty) (m₂ := Empty)
    (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) 0 0 0 ω x₀
  exact hmem.ae_eq (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun heq k) a) j).symm)

private lemma integral_quad_step_cost1 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype m₁] [Fintype m₂] [Fintype p] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    ∫ a, x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ -
        Cᵀ * C - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) *ᵥ x k a) ∂μ =
      stageCost1 μ C γ (x k) (fun a ↦ K₂ *ᵥ x k a) (fun a ↦ K₁ *ᵥ x k a) +
        ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ := by
  intro x
  have hstep := Matrix.integral_dotProduct_mulVec_stochClosedLoop A₁ A₂ B₁ C₁ C₂ hω x₀ K₁ K₂ P k
  have hx_lp := feedbackStateTraj_memLp A₁ A₂ B₁ C₁ C₂ hω K₁ K₂ x₀ k
  have hi_v := (integrable_mulVec_sq hx_lp K₁).const_mul (γ ^ 2)
  have hi_cx := integrable_mulVec_sq hx_lp C
  have hi_u := integrable_mulVec_sq hx_lp K₂
  have hi_cl := integrable_quad_of_memLp hx_lp (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂)
  have hpt : ∀ a : Ω,
      x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ -
        Cᵀ * C - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) *ᵥ x k a) =
        (γ ^ 2 * ((K₁ *ᵥ x k a) ⬝ᵥ (K₁ *ᵥ x k a)) - (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) -
          (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) +
          x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) := by
    intro a; simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self]
    ring
  have h1 : ∫ a, x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ -
      Cᵀ * C - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) *ᵥ x k a) ∂μ =
    ∫ a, (γ ^ 2 * ((K₁ *ᵥ x k a) ⬝ᵥ (K₁ *ᵥ x k a)) - (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) -
      (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) ∂μ +
      ∫ a, x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) ∂μ := by
    rw [funext hpt, integral_add (f := fun a ↦ γ ^ 2 * ((K₁ *ᵥ x k a) ⬝ᵥ (K₁ *ᵥ x k a)) -
      (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) - (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a))
      ((hi_v.sub hi_cx).sub hi_u) hi_cl]
  refine h1.trans ?_; dsimp only [x, feedbackStateTraj_def] at hstep ⊢; rw [stageCost1_def, ← hstep]

private lemma integral_quad_step_cost2 {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype m₁] [Fintype m₂] [Fintype p] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    ∫ a, x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ +
        Cᵀ * C + K₂ᵀ * K₂) *ᵥ x k a) ∂μ =
      stageCost2 μ C (x k) (fun a ↦ K₂ *ᵥ x k a) (fun a ↦ K₁ *ᵥ x k a) +
        ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ := by
  intro x
  have hstep := Matrix.integral_dotProduct_mulVec_stochClosedLoop A₁ A₂ B₁ C₁ C₂ hω x₀ K₁ K₂ P k
  have hx_lp := feedbackStateTraj_memLp A₁ A₂ B₁ C₁ C₂ hω K₁ K₂ x₀ k
  have hi_cx := integrable_mulVec_sq hx_lp C
  have hi_u := integrable_mulVec_sq hx_lp K₂
  have hi_cl := integrable_quad_of_memLp hx_lp (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂)
  have hpt : ∀ a : Ω,
      x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ +
        Cᵀ * C + K₂ᵀ * K₂) *ᵥ x k a) =
        ((C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) +
          x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) := by
    intro a; simp only [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mul_self]; ring
  have h1 : ∫ a, x k a ⬝ᵥ ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ +
      Cᵀ * C + K₂ᵀ * K₂) *ᵥ x k a) ∂μ =
    ∫ a, ((C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) ∂μ +
      ∫ a, x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) ∂μ := by
    rw [funext hpt, integral_add (f := fun a ↦ (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) +
      (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a)) (hi_cx.add hi_u) hi_cl]
  refine h1.trans ?_; dsimp only [x, feedbackStateTraj_def] at hstep ⊢; rw [stageCost2_def, ← hstep]

private lemma stochClosedLoopOp_dist_quad_diff {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    {P₁ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hΔ₁ : IsUnit (Matrix.gareDelta1 C₁ C₂ γ P₁).det)
    {K₁ : Matrix m₂ n ℝ} (K₂ : Matrix m₁ n ℝ)
    (hK₁ : K₁ = -(Matrix.gareDelta1 C₁ C₂ γ P₁)⁻¹ *
      ((A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂)ᵀ)
    (Y₁ : Matrix m₂ n ℝ) :
    (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ Y₁ K₂ + (γ ^ 2) • (Y₁ᵀ * Y₁)) -
      (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) =
      (Y₁ - K₁)ᵀ * Matrix.gareDelta1 C₁ C₂ γ P₁ * (Y₁ - K₁) := by
  set Δ₁ := Matrix.gareDelta1 C₁ C₂ γ P₁; set M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
  have hΔ₁K₁ : Δ₁ * K₁ = -M₁ᵀ := by
    rw [hK₁, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hΔ₁, Matrix.one_mul]
  have hM₁T : M₁ᵀ = -(Δ₁ * K₁) := by rw [hΔ₁K₁, neg_neg]
  have hM₁ : M₁ = -(K₁ᵀ * Δ₁) := by
    calc M₁ = M₁ᵀᵀ := (Matrix.transpose_transpose M₁).symm
      _ = (-(Δ₁ * K₁))ᵀ := by rw [hM₁T]
      _ = -(K₁ᵀ * Δ₁) := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, (Matrix.isSymm_gareDelta1 C₁ C₂ γ hP₁).eq]
  have hexp (Z : Matrix m₂ n ℝ) :
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ Z K₂ + (γ ^ 2) • (Zᵀ * Z) =
        (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ +
          M₁ * Z + Zᵀ * M₁ᵀ + Zᵀ * Δ₁ * Z := by
    simp only [Matrix.stochClosedLoopOp_def, Δ₁, Matrix.gareDelta1_def, M₁,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP₁.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_assoc]; abel
  rw [hexp Y₁, hexp K₁, hM₁T, hM₁]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.transpose_sub, Matrix.mul_assoc]; abel

private lemma stochClosedLoopOp_ctrl_quad_diff {n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {P₂ : Matrix n n ℝ} (hP₂ : P₂.IsSymm) (hΔ₂ : IsUnit (Matrix.gareDelta2 B₁ P₂).det)
    (K₁ : Matrix m₂ n ℝ) {K₂ : Matrix m₁ n ℝ}
    (hK₂ : K₂ = -(Matrix.gareDelta2 B₁ P₂)⁻¹ * ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁)ᵀ)
    (Y₂ : Matrix m₁ n ℝ) :
    (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ Y₂ + Y₂ᵀ * Y₂) -
      (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + K₂ᵀ * K₂) =
      (Y₂ - K₂)ᵀ * Matrix.gareDelta2 B₁ P₂ * (Y₂ - K₂) := by
  set Δ₂ := Matrix.gareDelta2 B₁ P₂; set M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
  have hΔ₂K₂ : Δ₂ * K₂ = -M₂ᵀ := by
    rw [hK₂, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hΔ₂, Matrix.one_mul]
  have hM₂T : M₂ᵀ = -(Δ₂ * K₂) := by rw [hΔ₂K₂, neg_neg]
  have hM₂ : M₂ = -(K₂ᵀ * Δ₂) := by
    calc M₂ = M₂ᵀᵀ := (Matrix.transpose_transpose M₂).symm
      _ = (-(Δ₂ * K₂))ᵀ := by rw [hM₂T]
      _ = -(K₂ᵀ * Δ₂) := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, (Matrix.isSymm_gareDelta2 B₁ hP₂).eq]
  have hexp (Z : Matrix m₁ n ℝ) :
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ Z + Zᵀ * Z =
        (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) +
          (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) +
          M₂ * Z + Zᵀ * M₂ᵀ + Zᵀ * Δ₂ * Z := by
    have hsplit : A₁ + B₁ * Z + C₁ * K₁ = (A₁ + C₁ * K₁) + B₁ * Z := by abel
    simp only [Matrix.stochClosedLoopOp_def, hsplit, Δ₂, Matrix.gareDelta2_def, M₂,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP₂.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
  rw [hexp Y₂, hexp K₂, hM₂T, hM₂]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.transpose_sub, Matrix.mul_assoc]; abel

private lemma replace_step_na_memLp {Ω r : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} {u : ℕ → Ω → r → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hu_lp : ∀ t j, MemLp (fun a ↦ u t a j) 2 μ)
    {k : ℕ} {uk : Ω → r → ℝ} (huk_na : Measurable[pastNoiseSigma ω k] uk)
    (huk_lp : ∀ j, MemLp (fun a ↦ uk a j) 2 μ) :
    IsNoiseNonAnticipative ω (fun t ↦ if t = k then uk else u t) ∧
      ∀ t j, MemLp (fun a ↦ (if t = k then uk else u t) a j) 2 μ := by
  refine ⟨fun t ↦ ?_, fun t j ↦ ?_⟩
  · dsimp only; split_ifs with htk
    · subst htk; exact huk_na
    · exact hu_na t
  · split_ifs with htk
    · subst htk; exact huk_lp j
    · exact hu_lp t j

private lemma stochStateTrajectory_replace_step {Ω n m₁ m₂ : Type*} [Fintype n]
    [Fintype m₁] [Fintype m₂] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ)
    (uk : Ω → m₁ → ℝ) (vk : Ω → m₂ → ℝ) (k : ℕ) :
    let u' : ℕ → Ω → m₁ → ℝ := fun t ↦ if t = k then uk else u t
    let v' : ℕ → Ω → m₂ → ℝ := fun t ↦ if t = k then vk else v t
    Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u' v' k =
      Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k ∧
    ∀ a : Ω,
      let xk := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a
      Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u' v' (k + 1) a =
        A₁ *ᵥ xk + B₁ *ᵥ uk a + C₁ *ᵥ vk a + ω k a • (A₂ *ᵥ xk + C₂ *ᵥ vk a) := by
  intro u' v'
  have hprefix : ∀ t ≤ k,
      Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u' v' t =
        Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v t := by
    intro t ht; induction t with
    | zero => rfl
    | succ t ih =>
      have htk : t ≠ k := by omega
      ext a i; simp only [Matrix.stochStateTrajectory_succ, ih (Nat.le_of_succ_le ht), u', v', htk,
        ↓reduceIte]
  refine ⟨hprefix k le_rfl, fun a ↦ ?_⟩
  simp only [Matrix.stochStateTrajectory_succ, hprefix k le_rfl, u', v', ↓reduceIte]

end PrivateHelpers

/-! ### Section 1: Closed-Loop Covariance Operator Bridge -/

section ClosedLoopCovarianceBridge

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

/-- Closed-loop one-step quadratic expectation identity (`\eqref{xk+1Pxk+1-xkPxk}`) along
`feedbackStateTraj`. -/
theorem integral_dotProduct_mulVec_feedbackStateTraj_succ {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ =
      ∫ a, x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) ∂μ :=
  Matrix.integral_dotProduct_mulVec_stochClosedLoop A₁ A₂ B₁ C₁ C₂ hω x₀ K₁ K₂ P k

/-- One-step covariance operator identity (`\eqref{xk+1Pxk+1-xkPxk}`) at step `k` along any
controlled SDLTI trajectory with $u_k = K_2 x_k$ and $v_k = K_1 x_k$. -/
theorem integral_dotProduct_mulVec_stochStateTrajectory_feedback_step
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hv_na : IsNoiseNonAnticipative ω v)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (P : Matrix n n ℝ) (k : ℕ)
    (huk : ∀ a, u k a = K₂ *ᵥ Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a)
    (hvk : ∀ a, v k a = K₁ *ᵥ Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ =
      ∫ a, x k a ⬝ᵥ (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) ∂μ := by
  intro x; refine (Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
    A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp P k).trans
    (integral_congr_ae (ae_of_all μ fun a ↦ ?_))
  dsimp only [x]; rw [huk a, hvk a]
  set xka := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a
  have h1 : A₁ *ᵥ xka + B₁ *ᵥ (K₂ *ᵥ xka) + C₁ *ᵥ (K₁ *ᵥ xka) =
      (A₁ + B₁ * K₂ + C₁ * K₁) *ᵥ xka := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h2 : A₂ *ᵥ xka + C₂ *ᵥ (K₁ *ᵥ xka) = (A₂ + C₂ * K₁) *ᵥ xka := by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [h1, h2, ← dotProduct_quad_conj _ P, ← dotProduct_quad_conj _ P,
    ← dotProduct_add, ← Matrix.add_mulVec, Matrix.stochClosedLoopOp_def]

end ClosedLoopCovarianceBridge

/-! ### Section 2: Algorithm 2 and Lemma 3 -/

section ValueIterationAlgorithm

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- First Value Iteration matrix $P_1^{(i)}$ in Algorithm 2. -/
noncomputable def viMat1 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) : Matrix n n ℝ :=
  (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1
/-- Definitional formula for `viMat1`. -/
theorem viMat1_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i = (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1 := rfl
/-- Initial value $P_1^{(0)} = 0$ in Algorithm 2. -/
@[simp] lemma viMat1_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) : viMat1 A₁ A₂ B₁ C₁ C₂ Q γ 0 = 0 := rfl

/-- Second Value Iteration matrix $P_2^{(i)}$ in Algorithm 2. -/
noncomputable def viMat2 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) : Matrix n n ℝ :=
  (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2
/-- Definitional formula for `viMat2`. -/
theorem viMat2_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i = (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2 := rfl
/-- Initial value $P_2^{(0)} = 0$ in Algorithm 2. -/
@[simp] lemma viMat2_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) : viMat2 A₁ A₂ B₁ C₁ C₂ Q γ 0 = 0 := rfl

/-- Disturbance feedback gain $K_1^{(i)}$ at Value Iteration step `i`. -/
noncomputable def viGain1 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) : Matrix m₂ n ℝ :=
  Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)
/-- Definitional formula for `viGain1`. -/
theorem viGain1_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i = Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i) := rfl

/-- Control feedback gain $K_2^{(i)}$ at Value Iteration step `i`. -/
noncomputable def viGain2 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) : Matrix m₁ n ℝ :=
  Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)
/-- Definitional formula for `viGain2`. -/
theorem viGain2_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i = Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i) := rfl

/-- Initial disturbance gain $K_1^{(0)} = 0$ in Algorithm 2. -/
@[simp] theorem viGain1_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) : viGain1 A₁ A₂ B₁ C₁ C₂ Q γ 0 = 0 := by
  ext r s
  simp [viGain1_def, Matrix.gareGain1_def, Matrix.gareGainPair_def, Matrix.gareCoupledRHS_def]
/-- Initial control gain $K_2^{(0)} = 0$ in Algorithm 2. -/
@[simp] theorem viGain2_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) : viGain2 A₁ A₂ B₁ C₁ C₂ Q γ 0 = 0 := by
  ext r s
  simp [viGain2_def, Matrix.gareGain2_def, Matrix.gareGainPair_def, Matrix.gareCoupledRHS_def]

/-- First Value Iteration value function $V_1^{(i)}(x) = x^\top P_1^{(i)} x$. -/
noncomputable def viVal1 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i *ᵥ x)
/-- Definitional formula for `viVal1`. -/
theorem viVal1_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) (x : n → ℝ) :
    viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i x = x ⬝ᵥ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i *ᵥ x) := rfl
/-- Initial value function $V_1^{(0)}(x) = 0$. -/
@[simp] lemma viVal1_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) : viVal1 A₁ A₂ B₁ C₁ C₂ Q γ 0 x = 0 := by
  simp [viVal1_def]

/-- Second Value Iteration value function $V_2^{(i)}(x) = x^\top P_2^{(i)} x$. -/
noncomputable def viVal2 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i *ᵥ x)
/-- Definitional formula for `viVal2`. -/
theorem viVal2_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) (x : n → ℝ) :
    viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x = x ⬝ᵥ (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i *ᵥ x) := rfl
/-- Initial value function $V_2^{(0)}(x) = 0$. -/
@[simp] lemma viVal2_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) : viVal2 A₁ A₂ B₁ C₁ C₂ Q γ 0 x = 0 := by
  simp [viVal2_def]

/-- **Policy improvement for Player 1 (`\eqref{viui-VI-iteration}`)**: $v_k^{(i)} = K_1^{(i)} x_k$
minimizes $r_1(x_k, K_2^{(i)} x_k, v_k) + \mathbb{E}[x_{k+1}^\top P_1^{(i)} x_{k+1}]$. -/
theorem viPolicyImprovement1_isLeast [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u_past : ℕ → Ω → m₁ → ℝ} {v_past : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u_past) (hv_na : IsNoiseNonAnticipative ω v_past)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u_past k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v_past k a j) 2 μ) (i k : ℕ)
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i)) :
    let Q := Cᵀ * C; let P₁ := viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i
    let K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i; let K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let xk := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u_past v_past k
    let xnext (v' : Ω → m₂ → ℝ) (a : Ω) : n → ℝ :=
      A₁ *ᵥ xk a + B₁ *ᵥ (K₂ *ᵥ xk a) + C₁ *ᵥ v' a + ω k a • (A₂ *ᵥ xk a + C₂ *ᵥ v' a)
    IsLeast
      { r : ℝ | ∃ v' : Ω → m₂ → ℝ,
        Measurable[pastNoiseSigma ω k] v' ∧ (∀ j, MemLp (fun a ↦ v' a j) 2 μ) ∧
          r = stageCost1 μ C γ xk (fun a ↦ K₂ *ᵥ xk a) v' +
            ∫ a, xnext v' a ⬝ᵥ (P₁ *ᵥ xnext v' a) ∂μ }
      (stageCost1 μ C γ xk (fun a ↦ K₂ *ᵥ xk a) (fun a ↦ K₁ *ᵥ xk a) +
        ∫ a, xnext (fun a ↦ K₁ *ᵥ xk a) a ⬝ᵥ (P₁ *ᵥ xnext (fun a ↦ K₁ *ᵥ xk a) a) ∂μ) := by
  intro Q P₁ K₁ K₂ xk xnext
  have hQ_symm : Q.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i
  have hxk_na := Matrix.isNoiseNonAnticipative_stochStateTrajectory
    A₁ A₂ B₁ C₁ C₂ ω x₀ hu_na hv_na k
  have hxk_lp := Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k
  have hK₂_meas := measurable_past_mulVec K₂ hxk_na
  have hK₂_lp := memLp_mulVec_coord K₂ hxk_lp
  have hobj (v' : Ω → m₂ → ℝ) (hv'_meas : Measurable[pastNoiseSigma ω k] v')
      (hv'_lp : ∀ j, MemLp (fun a ↦ v' a j) 2 μ) :
      stageCost1 μ C γ xk (fun a ↦ K₂ *ᵥ xk a) v' + ∫ a, xnext v' a ⬝ᵥ (P₁ *ᵥ xnext v' a) ∂μ =
      qFuncFromMat μ (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) xk (fun a ↦ K₂ *ᵥ xk a) v' := by
    let w_u : ℕ → Ω → m₁ → ℝ := fun t ↦ if t = k then (fun a ↦ K₂ *ᵥ xk a) else u_past t
    let w_v : ℕ → Ω → m₂ → ℝ := fun t ↦ if t = k then v' else v_past t
    obtain ⟨hu'_na, hu'_lp⟩ := replace_step_na_memLp hu_na hu_lp hK₂_meas hK₂_lp
    obtain ⟨hw'_na, hw'_lp⟩ := replace_step_na_memLp hv_na hv_lp hv'_meas hv'_lp
    have hrep := stochStateTrajectory_replace_step A₁ A₂ B₁ C₁ C₂ ω x₀ u_past v_past
      (fun a ↦ K₂ *ᵥ xk a) v' k
    have hq := qMat1_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C γ P₁ hω x₀ hu'_na hw'_na hu'_lp hw'_lp k
    dsimp only at hq hrep; rw [hrep.1] at hq
    have hnext_eq : Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ w_u w_v (k + 1) = xnext v' :=
      funext hrep.2
    rw [hnext_eq] at hq; simp only [↓reduceIte, ← qFuncFromMat_def] at hq; exact hq.symm
  have hl := qMat1_qGain1_isLeast A₁ A₂ B₁ C₁ C₂ hQ_symm γ hsymm.1
    (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i) hwd hxk_lp
  dsimp only [viMat1_def, viMat2_def] at hl
  rw [qGain1_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2,
    qGain2_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2] at hl
  refine ⟨⟨fun a ↦ K₁ *ᵥ xk a, measurable_past_mulVec K₁ hxk_na,
    memLp_mulVec_coord K₁ hxk_lp, rfl⟩, ?_⟩
  rintro r ⟨v', hv'_meas, hv'_lp, rfl⟩
  rw [hobj v' hv'_meas hv'_lp, hobj (fun a ↦ K₁ *ᵥ xk a)
    (measurable_past_mulVec K₁ hxk_na) (memLp_mulVec_coord K₁ hxk_lp)]
  dsimp only [K₁, K₂]; rw [viGain1_def, viGain2_def, viMat1_def, viMat2_def]
  exact hl.2 ⟨v', hv'_lp, rfl⟩

/-- **Policy improvement for Player 2 (`\eqref{viui-VI-iteration}`)**: $u_k^{(i)} = K_2^{(i)} x_k$
minimizes $r_2(x_k, u_k, K_1^{(i)} x_k) + \mathbb{E}[x_{k+1}^\top P_2^{(i)} x_{k+1}]$. -/
theorem viPolicyImprovement2_isLeast [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u_past : ℕ → Ω → m₁ → ℝ} {v_past : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u_past) (hv_na : IsNoiseNonAnticipative ω v_past)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u_past k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v_past k a j) 2 μ) (i k : ℕ)
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i)) :
    let Q := Cᵀ * C; let P₂ := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i; let K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let xk := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u_past v_past k
    let xnext (u' : Ω → m₁ → ℝ) (a : Ω) : n → ℝ :=
      A₁ *ᵥ xk a + B₁ *ᵥ u' a + C₁ *ᵥ (K₁ *ᵥ xk a) + ω k a • (A₂ *ᵥ xk a + C₂ *ᵥ (K₁ *ᵥ xk a))
    IsLeast
      { r : ℝ | ∃ u' : Ω → m₁ → ℝ,
        Measurable[pastNoiseSigma ω k] u' ∧ (∀ j, MemLp (fun a ↦ u' a j) 2 μ) ∧
          r = stageCost2 μ C xk u' (fun a ↦ K₁ *ᵥ xk a) +
            ∫ a, xnext u' a ⬝ᵥ (P₂ *ᵥ xnext u' a) ∂μ }
      (stageCost2 μ C xk (fun a ↦ K₂ *ᵥ xk a) (fun a ↦ K₁ *ᵥ xk a) +
        ∫ a, xnext (fun a ↦ K₂ *ᵥ xk a) a ⬝ᵥ (P₂ *ᵥ xnext (fun a ↦ K₂ *ᵥ xk a) a) ∂μ) := by
  intro Q P₂ K₁ K₂ xk xnext
  have hQ_symm : Q.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ_symm γ i
  have hxk_na := Matrix.isNoiseNonAnticipative_stochStateTrajectory
    A₁ A₂ B₁ C₁ C₂ ω x₀ hu_na hv_na k
  have hxk_lp := Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k
  have hK₁_meas := measurable_past_mulVec K₁ hxk_na
  have hK₁_lp := memLp_mulVec_coord K₁ hxk_lp
  have hobj (u' : Ω → m₁ → ℝ) (hu'_meas : Measurable[pastNoiseSigma ω k] u')
      (hu'_lp : ∀ j, MemLp (fun a ↦ u' a j) 2 μ) :
      stageCost2 μ C xk u' (fun a ↦ K₁ *ᵥ xk a) + ∫ a, xnext u' a ⬝ᵥ (P₂ *ᵥ xnext u' a) ∂μ =
      qFuncFromMat μ (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) xk u' (fun a ↦ K₁ *ᵥ xk a) := by
    let w_u : ℕ → Ω → m₁ → ℝ := fun t ↦ if t = k then u' else u_past t
    let w_v : ℕ → Ω → m₂ → ℝ := fun t ↦ if t = k then (fun a ↦ K₁ *ᵥ xk a) else v_past t
    obtain ⟨hwu_na, hwu_lp⟩ := replace_step_na_memLp hu_na hu_lp hu'_meas hu'_lp
    obtain ⟨hwv_na, hwv_lp⟩ := replace_step_na_memLp hv_na hv_lp hK₁_meas hK₁_lp
    have hrep := stochStateTrajectory_replace_step A₁ A₂ B₁ C₁ C₂ ω x₀ u_past v_past
      u' (fun a ↦ K₁ *ᵥ xk a) k
    have hq := qMat2_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C P₂ hω x₀ hwu_na hwv_na hwu_lp hwv_lp k
    dsimp only at hq hrep; rw [hrep.1] at hq
    have hnext_eq : Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ w_u w_v (k + 1) = xnext u' :=
      funext hrep.2
    rw [hnext_eq] at hq; simp only [↓reduceIte, ← qFuncFromMat_def] at hq; exact hq.symm
  have hl := qMat2_qGain2_isLeast A₁ A₂ B₁ C₁ C₂ hQ_symm γ hsymm.1 hsymm.2 hwd hxk_lp
  dsimp only [viMat1_def, viMat2_def] at hl
  rw [qGain1_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2,
    qGain2_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2] at hl
  refine ⟨⟨fun a ↦ K₂ *ᵥ xk a, measurable_past_mulVec K₂ hxk_na,
    memLp_mulVec_coord K₂ hxk_lp, rfl⟩, ?_⟩
  rintro r ⟨u', hu'_meas, hu'_lp, rfl⟩
  rw [hobj u' hu'_meas hu'_lp, hobj (fun a ↦ K₂ *ᵥ xk a)
    (measurable_past_mulVec K₂ hxk_na) (memLp_mulVec_coord K₂ hxk_lp)]
  dsimp only [K₁, K₂]; rw [viGain1_def, viGain2_def, viMat1_def, viMat2_def]
  exact hl.2 ⟨u', hu'_lp, rfl⟩

/-- Value update (`\eqref{Vi-VI-iteration}`) for $V_1^{(i+1)}$ along $(K_1^{(i)}, K_2^{(i)})$. -/
theorem viVal1_succ_eq_stageCost1_add_next [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) (i k : ℕ) :
    let Q := Cᵀ * C; let K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i; let K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    ∫ a, viVal1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) (x k a) ∂μ =
      stageCost1 μ C γ (x k) (fun a ↦ K₂ *ᵥ x k a) (fun a ↦ K₁ *ᵥ x k a) +
        ∫ a, viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i (x (k + 1) a) ∂μ :=
  integral_quad_step_cost1 A₁ A₂ B₁ C₁ C₂ C γ hω x₀
    (viGain1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) (viGain2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i)
    (viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) k

/-- Value update (`\eqref{Vi-VI-iteration}`) for $V_2^{(i+1)}$ along $(K_1^{(i)}, K_2^{(i)})$. -/
theorem viVal2_succ_eq_stageCost2_add_next [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) (i k : ℕ) :
    let Q := Cᵀ * C; let K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i; let K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    ∫ a, viVal2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) (x k a) ∂μ =
      stageCost2 μ C (x k) (fun a ↦ K₂ *ᵥ x k a) (fun a ↦ K₁ *ᵥ x k a) +
        ∫ a, viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i (x (k + 1) a) ∂μ :=
  integral_quad_step_cost2 A₁ A₂ B₁ C₁ C₂ C hω x₀
    (viGain1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) (viGain2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i)
    (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) k

/-- **Lemma 3 (`\label{LemVI-P}`, `\eqref{VIPiteration:A}`)**: closed-loop $\mathcal{A}$-operator
and decoupled Riccati recursion equivalence at step `i`. -/
theorem lem_vi_p_riccati (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ)
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) :
    let P₁ := viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i; let P₂ := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i; let K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i
    let Δ₁ := Matrix.gareDelta1 C₁ C₂ γ P₁; let Δ₂ := Matrix.gareDelta2 B₁ P₂
    let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
    let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
    (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ +
        (γ ^ 2) • (K₁ᵀ * K₁)) ∧
    (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂) ∧
    (K₁ = -Δ₁⁻¹ * M₁ᵀ ∧ K₂ = -Δ₂⁻¹ * M₂ᵀ) ∧
    (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ -
        M₁ * Δ₁⁻¹ * M₁ᵀ) ∧
    (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) +
        (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q - M₂ * Δ₂⁻¹ * M₂ᵀ) := by
  intro P₁ P₂ K₁ K₂ Δ₁ Δ₂ M₁ M₂
  have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hgain := Matrix.gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm.1 hsymm.2 hwd
  have hric := Matrix.stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ Q γ
    hsymm.1 hsymm.2 hgain.1.1 hgain.1.2
    (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne')
  exact ⟨rfl, rfl, hgain.1, hric.2.1, hric.2.2.2⟩

end ValueIterationAlgorithm

/-! ### Section 3: Repaired Lemma 4 -/

section RepairedLemma4

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

/-- Auxiliary Riccati sequence $\Psi_1^{(i)}$ for arbitrary feedback policies `η₁, η₂`. -/
def psiMat1 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => 0
  | i + 1 => Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i) (η₁ i) (η₂ i) -
      Q - (η₂ i)ᵀ * η₂ i + (γ ^ 2) • ((η₁ i)ᵀ * η₁ i)
/-- Initial value $\Psi_1^{(0)} = 0$. -/
@[simp] lemma psiMat1_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) :
    psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ 0 = 0 := rfl
/-- Step relation for `psiMat1`. -/
@[simp] lemma psiMat1_succ (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ) :
    psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ (i + 1) = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i) (η₁ i) (η₂ i) -
      Q - (η₂ i)ᵀ * η₂ i + (γ ^ 2) • ((η₁ i)ᵀ * η₁ i) := rfl

/-- Auxiliary Riccati sequence $\Psi_2^{(i)}$ for arbitrary feedback policies `η₁, η₂`. -/
def psiMat2 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | i + 1 => Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i) (η₁ i) (η₂ i) + Q + (η₂ i)ᵀ * η₂ i
/-- Initial value $\Psi_2^{(0)} = 0$. -/
@[simp] lemma psiMat2_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) :
    psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ 0 = 0 := rfl
/-- Step relation for `psiMat2`. -/
@[simp] lemma psiMat2_succ (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ) :
    psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ (i + 1) = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i) (η₁ i) (η₂ i) + Q + (η₂ i)ᵀ * η₂ i := rfl

/-- Auxiliary value function $\Psi_1^{(i)}(x) = x^\top \Psi_1^{(i)} x$. -/
def psiVal1 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ)
    (i : ℕ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i *ᵥ x)
/-- Definitional formula for `psiVal1`. -/
theorem psiVal1_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ)
    (i : ℕ) (x : n → ℝ) :
    psiVal1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i x = x ⬝ᵥ (psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i *ᵥ x) := rfl

/-- Auxiliary value function $\Psi_2^{(i)}(x) = x^\top \Psi_2^{(i)} x$. -/
def psiVal2 (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i *ᵥ x)
/-- Definitional formula for `psiVal2`. -/
theorem psiVal2_def (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (Q : Matrix n n ℝ) (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ) (x : n → ℝ) :
    psiVal2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i x = x ⬝ᵥ (psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i *ᵥ x) := rfl

/-- One-step trajectory expectation recursion for $\Psi_1^{(i+1)}$. -/
theorem psiVal1_succ_eq_stageCost1_add_next [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i k : ℕ) :
    let Q := Cᵀ * C; let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω (η₁ i) (η₂ i) x₀
    ∫ a, psiVal1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ (i + 1) (x k a) ∂μ =
      stageCost1 μ C γ (x k) (fun a ↦ η₂ i *ᵥ x k a) (fun a ↦ η₁ i *ᵥ x k a) +
        ∫ a, psiVal1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i (x (k + 1) a) ∂μ :=
  integral_quad_step_cost1 A₁ A₂ B₁ C₁ C₂ C γ hω x₀ (η₁ i) (η₂ i)
    (psiMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ η₁ η₂ i) k

/-- One-step trajectory expectation recursion for $\Psi_2^{(i+1)}$. -/
theorem psiVal2_succ_eq_stageCost2_add_next [Fintype p] {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i k : ℕ) :
    let Q := Cᵀ * C; let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω (η₁ i) (η₂ i) x₀
    ∫ a, psiVal2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ (i + 1) (x k a) ∂μ =
      stageCost2 μ C (x k) (fun a ↦ η₂ i *ᵥ x k a) (fun a ↦ η₁ i *ᵥ x k a) +
        ∫ a, psiVal2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i (x (k + 1) a) ∂μ :=
  integral_quad_step_cost2 A₁ A₂ B₁ C₁ C₂ C hω x₀ (η₁ i) (η₂ i)
    (psiMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) η₁ η₂ i) k

/-- **Repaired Lemma 4 (Part 1)**: when `Q` is symmetric, the coupled
GARE is well-defined for `j < i`, and `η₂ j = viGain2 ... j` for `j < i`, we have
$\Psi_1^{(i)} - P_1^{(i)} \ge 0$ for any disturbance sequence `η₁`. -/
theorem psiMat1_sub_viMat1_posSemidef [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ)
    (hη₂ : ∀ j < i, η₂ j = viGain2 A₁ A₂ B₁ C₁ C₂ Q γ j)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) :
    (psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i - viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i).PosSemidef := by
  induction i with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ i ih =>
    have hwi := hwd i (Nat.lt_succ_self i)
    have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ γ i
    have hgain := Matrix.gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm.1 hsymm.2 hwi
    set P₁ := viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i; set K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i
    set K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i; set Ψ₁ := psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i
    have hdiff_eq :
        psiMat1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ (i + 1) - viMat1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
          Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (Ψ₁ - P₁) (η₁ i) K₂ +
            ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ (η₁ i) K₂ +
              (γ ^ 2) • ((η₁ i)ᵀ * η₁ i)) -
             (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ + (γ ^ 2) • (K₁ᵀ * K₁))) := by
      change (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Ψ₁ (η₁ i) (η₂ i) -
          Q - (η₂ i)ᵀ * η₂ i + (γ ^ 2) • ((η₁ i)ᵀ * η₁ i)) -
        (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ -
          Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) = _
      rw [hη₂ i (Nat.lt_succ_self i), Matrix.stochClosedLoopOp_sub]; abel
    have hquad := stochClosedLoopOp_dist_quad_diff A₁ A₂ B₁ C₁ C₂ γ hsymm.1
      (Ne.isUnit hwi.1.det_pos.ne') K₂ hgain.1.1 (η₁ i)
    rw [hdiff_eq]
    simp only [P₁, K₁, K₂, viMat1_def, viMat2_def, viGain1_def, viGain2_def] at hquad ⊢
    rw [hquad]
    exact (Matrix.posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (ih (fun j hj ↦ hη₂ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hwd j (Nat.lt_succ_of_lt hj)))
      (η₁ i) K₂).add (posSemidef_transpose_mul_mul (η₁ i - K₁) hwi.1.posSemidef)

/-- Pointwise value comparison $V_1^{(i)}(x) \le \Psi_1^{(i)}(x)$. -/
theorem viVal1_le_psiVal1 [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ)
    (hη₂ : ∀ j < i, η₂ j = viGain2 A₁ A₂ B₁ C₁ C₂ Q γ j)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) (x : n → ℝ) :
    viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ psiVal1 A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i x := by
  have hnonneg := posSemidef_quad_nonneg
    (psiMat1_sub_viMat1_posSemidef A₁ A₂ B₁ C₁ C₂ hQ γ η₁ η₂ i hη₂ hwd) x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith [viVal1_def A₁ A₂ B₁ C₁ C₂ Q γ i x, psiVal1_def A₁ A₂ B₁ C₁ C₂ Q γ η₁ η₂ i x]

/-- **Repaired Lemma 4 (Part 2)**: when $Q \ge 0$, the coupled GARE is
well-defined for `j < i`, and `η₁ j = viGain1 ... j` for `j < i`, we have
$\Psi_2^{(i)} - P_2^{(i)} \ge 0$ for any control sequence `η₂`. -/
theorem psiMat2_sub_viMat2_posSemidef [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ)
    (hη₁ : ∀ j < i, η₁ j = viGain1 A₁ A₂ B₁ C₁ C₂ Q γ j)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) :
    (psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i - viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i).PosSemidef := by
  induction i with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ i ih =>
    have hwi := hwd i (Nat.lt_succ_self i)
    have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ.isHermitian.isSymm γ i
    have hgain := Matrix.gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm.1 hsymm.2 hwi
    set P₂ := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i; set K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i
    set K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i; set Ψ₂ := psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i
    have hdiff_eq :
        psiMat2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ (i + 1) - viMat2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
          Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (Ψ₂ - P₂) K₁ (η₂ i) +
            ((Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ (η₂ i) + (η₂ i)ᵀ * η₂ i) -
             (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + K₂ᵀ * K₂)) := by
      change (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ Ψ₂ (η₁ i) (η₂ i) + Q + (η₂ i)ᵀ * η₂ i) -
        (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂) = _
      rw [hη₁ i (Nat.lt_succ_self i), Matrix.stochClosedLoopOp_sub]; abel
    have hquad := stochClosedLoopOp_ctrl_quad_diff A₁ A₂ B₁ C₁ C₂ hsymm.2
      (Ne.isUnit hwi.2.1.det_pos.ne') K₁ hgain.1.2 (η₂ i)
    rw [hdiff_eq]
    simp only [P₂, K₁, K₂, viMat1_def, viMat2_def, viGain1_def, viGain2_def] at hquad ⊢
    rw [hquad]
    exact (Matrix.posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
      (ih (fun j hj ↦ hη₁ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hwd j (Nat.lt_succ_of_lt hj)))
      K₁ (η₂ i)).add (posSemidef_transpose_mul_mul (η₂ i - K₂) hwi.2.1.posSemidef)

/-- Pointwise value comparison $V_2^{(i)}(x) \le \Psi_2^{(i)}(x)$. -/
theorem viVal2_le_psiVal2 [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (η₁ : ℕ → Matrix m₂ n ℝ) (η₂ : ℕ → Matrix m₁ n ℝ) (i : ℕ)
    (hη₁ : ∀ j < i, η₁ j = viGain1 A₁ A₂ B₁ C₁ C₂ Q γ j)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) (x : n → ℝ) :
    viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ psiVal2 A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i x := by
  have hnonneg := posSemidef_quad_nonneg
    (psiMat2_sub_viMat2_posSemidef A₁ A₂ B₁ C₁ C₂ hQ γ η₁ η₂ i hη₁ hwd) x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith [viVal2_def A₁ A₂ B₁ C₁ C₂ Q γ i x, psiVal2_def A₁ A₂ B₁ C₁ C₂ Q η₁ η₂ i x]

end RepairedLemma4

/-! ### Section 4: Repaired Lemma 5 (`\label{LemV1V2dandiao}`, Appendix B) -/

section RepairedLemma5

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Repaired Lemma 5 (`\label{LemV1V2dandiao}`, Appendix B)**: in the pure stochastic LQR
specialization (`IsEmpty m₂`), $V_1^{(i)}$ is non-increasing and $V_2^{(i)}$ is non-decreasing. -/
theorem viIter_empty_m2_monotone [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ) (x : n → ℝ) :
    viVal1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) x ≤ viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i x ∧
      viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ viVal2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) x := by
  obtain ⟨_, h2, h1⟩ := PaperLib.Matrix.stochH2HInftyIter_empty_m2_monotone A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hq1 := posSemidef_quad_nonneg h1 x; have hq2 := posSemidef_quad_nonneg h2 x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq1 hq2
  dsimp only [viVal1_def, viVal2_def, viMat1_def, viMat2_def]
  exact ⟨sub_nonneg.mp hq1, sub_nonneg.mp hq2⟩

/-- Unconditional positive semidefiniteness $P_2^{(i)} \ge 0$ when $Q \ge 0$. -/
theorem viMat2_posSemidef (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ) :
    (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i).PosSemidef :=
  Matrix.posSemidef_stochH2HInftyIter_snd A₁ A₂ B₁ C₁ C₂ hQ γ i
/-- Unconditional non-negativity $0 \le V_2^{(i)}(x)$ when $Q \ge 0$. -/
theorem viVal2_nonneg (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ) (x : n → ℝ) :
    0 ≤ viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x :=
  posSemidef_quad_nonneg (viMat2_posSemidef A₁ A₂ B₁ C₁ C₂ hQ γ i) x

/-- Strict positive definiteness $P_2^{(i)} > 0$ for $i \ge 1$ whenever $Q > 0$. -/
theorem viMat2_posDef_of_posDef (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) (γ : ℝ)
    {i : ℕ} (hi : 1 ≤ i) : (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i).PosDef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  set K₁ := viGain1 A₁ A₂ B₁ C₁ C₂ Q γ k; set K₂ := viGain2 A₁ A₂ B₁ C₁ C₂ Q γ k
  have hstep : viMat2 A₁ A₂ B₁ C₁ C₂ Q γ (k + 1) =
      Q + (Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ k) K₁ K₂ +
        K₂ᵀ * K₂) := by
    change Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ k) K₁ K₂ +
      Q + K₂ᵀ * K₂ = _; abel
  rw [hstep]
  exact hQ.add_posSemidef ((Matrix.posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
    (viMat2_posSemidef A₁ A₂ B₁ C₁ C₂ hQ.posSemidef γ k) K₁ K₂).add
    (posSemidef_transpose_mul_self K₂))
/-- Strict positivity $0 < V_2^{(i)}(x)$ for $i \ge 1$ and $x \ne 0$ whenever $Q > 0$. -/
theorem viVal2_pos_of_posDef (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (γ : ℝ) {i : ℕ} (hi : 1 ≤ i) {x : n → ℝ} (hx : x ≠ 0) :
    0 < viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x :=
  posDef_quad_pos (viMat2_posDef_of_posDef A₁ A₂ B₁ C₁ C₂ hQ γ hi) hx

/-- Non-positivity $-P_1^{(i)} \ge 0$ along any well-defined prefix when $Q \ge 0$. -/
theorem viMat1_neg_posSemidef (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) :
    (-(viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i)).PosSemidef :=
  Matrix.neg_posSemidef_stochH2HInftyIter_fst A₁ A₂ B₁ C₁ C₂ hQ γ i hwd
/-- Non-positivity $V_1^{(i)}(x) \le 0$ along any well-defined prefix when $Q \ge 0$. -/
theorem viVal1_nonpos (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) (i : ℕ)
    (hwd : ∀ j < i, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ j)) (x : n → ℝ) :
    viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ 0 := by
  have hnonneg := posSemidef_quad_nonneg (viMat1_neg_posSemidef A₁ A₂ B₁ C₁ C₂ hQ γ i hwd) x
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg; linarith [viVal1_def A₁ A₂ B₁ C₁ C₂ Q γ i x]

end RepairedLemma5

/-! ### Section 5: Repaired Lemma 6 (`\label{LemV2youjie}`, Appendix C) -/

section RepairedLemma6

variable {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

/-- **Appendix C telescoping sum identity**: under stationary policies $\eta_1^{(j)} = K_1$ and
$\eta_2^{(j)} = K_2$, $\Psi_2^{(i)}$ is the $i$-step partial Neumann sum of
$\mathcal{L}_{K_1, K_2}$ applied to $Q + K_2^\top K_2$. -/
theorem psiMat2_const_eq_sum_iterate (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (i : ℕ) :
    psiMat2 A₁ A₂ B₁ C₁ C₂ Q (fun _ ↦ K₁) (fun _ ↦ K₂) i =
      ∑ k ∈ Finset.range i,
        (Matrix.stochLyapunovMap (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁))^[k]
          (Q + K₂ᵀ * K₂) := by
  set T := Matrix.stochLyapunovMap (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁); set S := Q + K₂ᵀ * K₂
  induction i with
  | zero => simp
  | succ i ih =>
    rw [psiMat2_succ, ih, Finset.sum_range_succ']
    have hcl : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
        (∑ k ∈ Finset.range i, T^[k] S) K₁ K₂ = ∑ k ∈ Finset.range i, T^[k + 1] S := by
      change T (∑ k ∈ Finset.range i, T^[k] S) = ∑ k ∈ Finset.range i, T^[k + 1] S
      clear ih
      induction i with
      | zero => simp [T]
      | succ m ihm =>
        rw [Finset.sum_range_succ]; dsimp only [T] at ihm ⊢
        rw [Matrix.stochLyapunovMap_add, ihm, Finset.sum_range_succ, Function.iterate_succ_apply']
    rw [hcl, Function.iterate_zero_apply]; simp only [S]; abel

/-- **Repaired Lemma 6 (pure stochastic LQR specialization, `[IsEmpty m₂]`, Appendix C)**:
when $Q \ge 0$ and there exists an admissible control gain `K₂`, there exists $Y \ge 0$ such that
$0 \le V_2^{(i)}(x) \le x^\top Y x$ for all $i \in \mathbb{N}$ and $x \in \mathbb{R}^n$. -/
theorem viVal2_bounded_of_isEmpty_m2 [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    [IsEmpty m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧
      ∀ (i : ℕ) (x : n → ℝ),
        0 ≤ viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ∧
          viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ x ⬝ᵥ (Y *ᵥ x) := by
  obtain ⟨Y, hY_psd, _, hbdd⟩ :=
    PaperLib.Matrix.stochH2HInftyIter_bounded_of_isEmpty_m2 A₁ A₂ B₁ C₁ C₂ hQ γ hadm
  refine ⟨Y, hY_psd, fun i x ↦ ⟨viVal2_nonneg A₁ A₂ B₁ C₁ C₂ hQ γ i x, ?_⟩⟩
  have hnn := posSemidef_quad_nonneg (hbdd i) x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  simpa [viVal2_def, viMat2_def] using hnn

/-- **Repaired Lemma 6 (general convergent-iterate bound, Appendix C)**:
when $Q \ge 0$ and the zero-initialized matrix sequence $P_2^{(i)}$ converges entrywise to a
limit `P₂s`, there exists $Y \ge 0$ such that $0 \le V_2^{(i)}(x) \le x^\top Y x$ for all
$i \in \mathbb{N}$ and $x \in \mathbb{R}^n$. -/
theorem viVal2_bounded_of_tendsto_iter [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ) {P₂s : Matrix n n ℝ}
    (hP₂_tend : Tendsto (fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i) atTop (𝓝 P₂s)) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧
      ∀ (i : ℕ) (x : n → ℝ),
        0 ≤ viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ∧
          viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x ≤ x ⬝ᵥ (Y *ᵥ x) := by
  classical
  let P₂ : ℕ → Matrix n n ℝ := fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
  have hentry_bdd : ∀ r s : n, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, |P₂ i r s| ≤ B := by
    intro r s; have hlim : Tendsto (fun i : ℕ ↦ P₂ i r s) atTop (𝓝 (P₂s r s)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP₂_tend r) s)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨|P₂s r s| + 1 + ∑ k ∈ Finset.range N, |P₂ k r s|, by positivity, fun i ↦ ?_⟩
    by_cases hi : N ≤ i
    · have hd : |P₂ i r s - P₂s r s| < 1 := by simpa [Real.dist_eq] using hN i hi
      have habs : |P₂ i r s| ≤ |P₂s r s| + 1 := by
        simpa [sub_add_cancel] using (abs_add_le (P₂ i r s - P₂s r s) (P₂s r s)).trans (by linarith)
      exact habs.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ abs_nonneg _))
    · exact (Finset.single_le_sum (f := fun k ↦ |P₂ k r s|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_of_not_le hi))).trans (le_add_of_nonneg_left (by positivity))
  choose B hB_nonneg hB_le using hentry_bdd
  let M : ℝ := ∑ r : n, ∑ s : n, B r s
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hB_nonneg r s
  refine ⟨M • (1 : Matrix n n ℝ), Matrix.PosSemidef.one.smul hM_nonneg, fun i x ↦ ?_⟩
  refine ⟨viVal2_nonneg A₁ A₂ B₁ C₁ C₂ hQ γ i x, ?_⟩
  rw [viVal2_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hpt : x ⬝ᵥ (P₂ i *ᵥ x) = ∑ r : n, ∑ s : n, P₂ i r s * (x r * x s) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hcoord (t : n) : x t * x t ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ t)
  rw [hpt]
  calc (∑ r : n, ∑ s : n, P₂ i r s * (x r * x s))
      ≤ ∑ r : n, ∑ s : n, B r s * (|x r| * |x s|) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        have habs : P₂ i r s * (x r * x s) ≤ |P₂ i r s| * (|x r| * |x s|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
        exact habs.trans (mul_le_mul_of_nonneg_right (hB_le r s i) (by positivity))
    _ ≤ M * (x ⬝ᵥ x) := by
        dsimp only [M]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_
        have hr := hcoord r; have hs := hcoord s
        have hsq : |x r| * |x s| ≤ x ⬝ᵥ x := by
          nlinarith [sq_nonneg (|x r| - |x s|), abs_mul_abs_self (x r), abs_mul_abs_self (x s)]
        exact mul_le_mul_of_nonneg_left hsq (hB_nonneg r s)

end RepairedLemma6

/-! ### Section 6: Lemma 7 (`\label{LemV1+V2>0}`, Appendix D) -/

section Lemma7

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Lemma 7 (matrix form, Appendix D)**: $P_1^{(i)} + P_2^{(i)} \ge 0$. -/
theorem viMat_add_posSemidef (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i + viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i).PosSemidef :=
  Matrix.posSemidef_stochH2HInftyIter_add A₁ A₂ B₁ C₁ C₂ Q γ i

/-- **Lemma 7 (value form, Appendix D)**:
$V_1^{(i)}(x) + V_2^{(i)}(x) \ge 0$ under standard Lean axioms. -/
theorem viVal1_add_viVal2_nonneg (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) (x : n → ℝ) :
    0 ≤ viVal1 A₁ A₂ B₁ C₁ C₂ Q γ i x + viVal2 A₁ A₂ B₁ C₁ C₂ Q γ i x := by
  rw [viVal1_def, viVal2_def, ← dotProduct_add, ← Matrix.add_mulVec]
  exact posSemidef_quad_nonneg (viMat_add_posSemidef A₁ A₂ B₁ C₁ C₂ Q γ i) x

end Lemma7

end Papers.arxiv_2311_14992
