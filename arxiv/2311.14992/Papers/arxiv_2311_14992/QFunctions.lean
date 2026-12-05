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
public import PaperLib.Optimization.Control.StochasticH2HInfty.CoupledGARE
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Q-Function Setup and Model-Free Gain Recovery for Stochastic $H_2/H_\infty$ Control

Formalizes Section III-A ("Q-function Setup for Stochastic Systems") and Bellman/gain identities
from Section III-B and Appendix A of Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_14992.augVec`, `Papers.arxiv_2311_14992.qFuncFromMat`,
  `Papers.arxiv_2311_14992.qMat1`, `Papers.arxiv_2311_14992.qMat2`.
- `Papers.arxiv_2311_14992.qMat1_quad_expectation_eq`,
  `Papers.arxiv_2311_14992.qMat2_quad_expectation_eq`, `Papers.arxiv_2311_14992.qEvalMat`.
- `Papers.arxiv_2311_14992.qGain1`, `Papers.arxiv_2311_14992.qGain2`,
  `Papers.arxiv_2311_14992.qMat_hjb_saddle_of_isStabilizingCoupledGARE`.

## Source correspondence

- Section III-A, `\eqref{J1:k}`–`\eqref{H2}` (`final_version.tex:311-395`): `tailPerfIndex1`,
  `tailPerfIndex2`, `qMat1`, `qMat2`, `qMat1_quad_expectation_eq`, `qMat2_quad_expectation_eq`.
- Section III-A, `\eqref{u*v* by Q*}`–`\eqref{K1K2 by H1H2}` (`final_version.tex:396-428`):
  `qGain1`, `qGain2`, `qGain1_qMat`, `qGain2_qMat`, `qMat_hjb_saddle_of_isStabilizingCoupledGARE`.
- Section III-B, `\eqref{Pi:Hi}` (`final_version.tex:460-473`): `feedbackLiftMat`, `qEvalMat`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section AugmentedVectors
variable {n m₁ m₂ : Type*}

/-- Augmented state-control-disturbance vector $[x_k^\top, u_k^\top, v_k^\top]^\top$. -/
def augVec (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) : n ⊕ m₁ ⊕ m₂ → ℝ := Sum.elim x (Sum.elim u v)
/-- Definitional formula for `augVec`. -/
theorem augVec_def (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    augVec x u v = Sum.elim x (Sum.elim u v) := rfl
/-- Evaluation of `augVec` on `Sum.inl i`. -/
@[simp, grind =] lemma augVec_inl (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) (i : n) :
    augVec x u v (Sum.inl i) = x i := rfl
/-- Evaluation of `augVec` on `Sum.inr (Sum.inl i)`. -/
@[simp, grind =] lemma augVec_inr_inl (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) (i : m₁) :
    augVec x u v (Sum.inr (Sum.inl i)) = u i := rfl
/-- Evaluation of `augVec` on `Sum.inr (Sum.inr i)`. -/
@[simp, grind =] lemma augVec_inr_inr (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) (i : m₂) :
    augVec x u v (Sum.inr (Sum.inr i)) = v i := rfl
/-- Zero simplification for `augVec`. -/
@[simp] lemma augVec_zero : augVec (0 : n → ℝ) (0 : m₁ → ℝ) (0 : m₂ → ℝ) = 0 := by
  ext (i | i | i) <;> rfl
/-- Additivity of `augVec`. -/
theorem augVec_add (x₁ x₂ : n → ℝ) (u₁ u₂ : m₁ → ℝ) (v₁ v₂ : m₂ → ℝ) :
    augVec (x₁ + x₂) (u₁ + u₂) (v₁ + v₂) = augVec x₁ u₁ v₁ + augVec x₂ u₂ v₂ := by
  ext (i | i | i) <;> rfl
/-- Quadratic expectation $\mathbb{E}[z_k^\top H z_k]$ on an augmented process `z`. -/
noncomputable def augQuadForm [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (z : Ω → n ⊕ m₁ ⊕ m₂ → ℝ) : ℝ := ∫ a, z a ⬝ᵥ (H *ᵥ z a) ∂μ
/-- Definitional formula for `augQuadForm`. -/
theorem augQuadForm_def [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (z : Ω → n ⊕ m₁ ⊕ m₂ → ℝ) :
    augQuadForm μ H z = ∫ a, z a ⬝ᵥ (H *ᵥ z a) ∂μ := rfl
/-- Quadratic Q-function $Q(x_k, u_k, v_k) = \mathbb{E}[z_k^\top H z_k]$ induced by `H`. -/
noncomputable def qFuncFromMat [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) : ℝ :=
  augQuadForm μ H (fun a ↦ augVec (x a) (u a) (v a))
/-- Definitional formula for `qFuncFromMat`. -/
theorem qFuncFromMat_def [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) : qFuncFromMat μ H x u v =
      ∫ a, augVec (x a) (u a) (v a) ⬝ᵥ (H *ᵥ augVec (x a) (u a) (v a)) ∂μ := rfl
end AugmentedVectors

section PrivateHelpers
private lemma dotProduct_quad_conj {r s : Type*} [Fintype r] [Fintype s] (M : Matrix r s ℝ)
    (S : Matrix r r ℝ) (x : s → ℝ) : x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma isSymm_conj_rect {n r : Type*} [Fintype n] (M : Matrix n r ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) : (Mᵀ * P * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.eq, Matrix.mul_assoc]
private lemma conj_fromCols3 {n m₁ m₂ : Type*} [Fintype n]
    (X : Matrix n n ℝ) (Y : Matrix n m₁ ℝ) (Z : Matrix n m₂ ℝ) (P : Matrix n n ℝ) :
    (Matrix.fromCols X (Matrix.fromCols Y Z))ᵀ * P * Matrix.fromCols X (Matrix.fromCols Y Z) =
      Matrix.fromBlocks (Xᵀ * P * X) (Matrix.fromCols (Xᵀ * P * Y) (Xᵀ * P * Z))
        (Matrix.fromRows (Yᵀ * P * X) (Zᵀ * P * X))
        (Matrix.fromBlocks (Yᵀ * P * Y) (Yᵀ * P * Z) (Zᵀ * P * Y) (Zᵀ * P * Z)) := by
  simp only [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.mul_fromCols]
  ext (i | i | i) (j | j | j) <;> rfl
private lemma memLp_mulVec_coord' {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : ∀ j, MemLp (fun a ↦ X a j) 2 μ) (i : s) : MemLp (fun a ↦ (M *ᵥ X a) i) 2 μ := by
  classical
  have hsum : ∀ t : Finset r, MemLp (fun a ↦ ∑ j ∈ t, M i j * X a j) 2 μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => simp_rw [Finset.sum_insert hj]; exact ((hX j).const_mul _).add ih
  simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ
private lemma integrable_dotProduct_of_memLp' {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) : Integrable (fun a ↦ X a ⬝ᵥ Y a) μ := by
  simp_rw [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_mul (hY i)
private lemma integrable_quad_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (M : Matrix r r ℝ) : Integrable (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) μ :=
  integrable_dotProduct_of_memLp' hX (memLp_mulVec_coord' M hX)
private lemma isNoiseNonAnticipative_mulVec' {Ω r s : Type*} [Fintype r] {ω : ℕ → Ω → ℝ}
    (M : Matrix s r ℝ) {X : ℕ → Ω → r → ℝ} (hX : IsNoiseNonAnticipative ω X) :
    IsNoiseNonAnticipative ω (fun k a ↦ M *ᵥ X k a) := by
  rw [isNoiseNonAnticipative_iff] at hX ⊢
  refine fun k i ↦ @Finset.measurable_fun_sum ℝ r Ω _ _ _ (pastNoiseSigma ω k) _ Finset.univ
    fun j _ ↦ @Measurable.const_mul ℝ Ω _ _ (pastNoiseSigma ω k) _ _ (hX k j) (M i j)
private lemma tendsto_integral_dotProduct_mulVec_zero {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} {x : ℕ → Ω → n → ℝ} (hx_lp : ∀ k j, MemLp (fun a ↦ x k a j) 2 μ)
    (htend : Tendsto (fun k ↦ ∫ a, x k a ⬝ᵥ x k a ∂μ) atTop (𝓝 0)) (P : Matrix n n ℝ) :
    Tendsto (fun k ↦ ∫ a, x k a ⬝ᵥ (P *ᵥ x k a) ∂μ) atTop (𝓝 0) := by
  let C : ℝ := ∑ i : n, ∑ j : n, |P i j|
  have hle (y : n → ℝ) : |y ⬝ᵥ (P *ᵥ y)| ≤ C * (y ⬝ᵥ y) := by
    have hij (i j : n) : |y i * y j| ≤ y ⬝ᵥ y := by
      have h1 : y i * y i ≤ y ⬝ᵥ y :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ i)
      have h2 : y j * y j ≤ y ⬝ᵥ y :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ j)
      rw [abs_mul]; nlinarith [sq_abs (y i), sq_abs (y j), sq_nonneg (|y i| - |y j|)]
    calc |y ⬝ᵥ (P *ᵥ y)| = |∑ i : n, ∑ j : n, P i j * (y i * y j)| := by
          congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : n, ∑ j : n, |P i j| * |y i * y j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by rw [abs_mul]
      _ ≤ ∑ i : n, ∑ j : n, |P i j| * (y ⬝ᵥ y) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)
      _ = C * (y ⬝ᵥ y) := by simp_rw [← Finset.sum_mul, C]
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [mul_zero] using htend.const_mul C)
  rw [Real.norm_eq_abs, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (integrable_quad_of_memLp (hx_lp k) P).abs
    ((integrable_dotProduct_of_memLp' (hx_lp k) (hx_lp k)).const_mul C) fun a ↦ hle (x k a))
private lemma hasSum_telescoping_of_tendsto_zero (f V : ℕ → ℝ) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_step : ∀ t, f t = V t - V (t + 1)) (hV_tend : Tendsto V atTop (𝓝 0)) (k : ℕ) :
    HasSum (fun t ↦ f (k + t)) (V k) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ hf_nonneg _) _).mpr ?_
  have hsum (N : ℕ) : (∑ t ∈ Finset.range N, f (k + t)) = V k - V (k + N) := by
    have htele := Finset.sum_range_sub' (fun t ↦ V (k + t)) N
    simp only [add_zero] at htele; rw [← htele]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hf_step (k + t), add_assoc]
  simp_rw [hsum]
  simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub
    (hV_tend.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat k))
private lemma feedbackStateTraj_nonanticipative {Ω n m₁ m₂ : Type*} [Fintype n] [Fintype m₁]
    [Fintype m₂] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) :
    IsNoiseNonAnticipative ω (feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀) := by
  rw [feedbackStateTraj_def, Matrix.stochAutTrajectory_eq_stochStateTrajectory
    (m₁ := Empty) (m₂ := Empty) _ _ (0 : Matrix n Empty ℝ) 0 0]
  exact Matrix.isNoiseNonAnticipative_stochStateTrajectory _ _ _ _ _ ω x₀
    (isNoiseNonAnticipative_const ω _) (isNoiseNonAnticipative_const ω _)
private lemma feedbackStateTraj_memLp {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype m₁] [Fintype m₂] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (K₁ : Matrix m₂ n ℝ)
    (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) (t : ℕ) (j : n) :
    MemLp (fun a ↦ feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ t a j) 2 μ := by
  have hmem := Matrix.memLp_stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)
    (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) 0 hω x₀ (isNoiseNonAnticipative_const ω 0)
    (isNoiseNonAnticipative_const ω 0) (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) t j
  have heq := Matrix.stochAutTrajectory_eq_stochStateTrajectory (m₁ := Empty) (m₂ := Empty)
    (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) 0 0 0 ω x₀
  exact hmem.ae_eq (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun heq t) a) j).symm)
private lemma memLp_augVec' {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ} (hx : ∀ j, MemLp (fun a ↦ x a j) 2 μ)
    (hu : ∀ j, MemLp (fun a ↦ u a j) 2 μ) (hv : ∀ j, MemLp (fun a ↦ v a j) 2 μ)
    (j : n ⊕ m₁ ⊕ m₂) : MemLp (fun a ↦ augVec (x a) (u a) (v a) j) 2 μ := by
  rcases j with j | j | j <;> [exact hx j; exact hu j; exact hv j]
end PrivateHelpers

section QMatrices
variable {n m₁ m₂ : Type*}

/-- Block-diagonal stage-cost matrix $\mathrm{diag}(-Q, -I, \gamma^2 I)$ for $H_1(P_1)$. -/
def qCostBlock1 [DecidableEq m₁] [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) :
    Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ := Matrix.fromBlocks (-Q) 0 0
  (Matrix.fromBlocks (-1 : Matrix m₁ m₁ ℝ) 0 0 ((γ ^ 2) • (1 : Matrix m₂ m₂ ℝ)))
/-- Definitional formula for `qCostBlock1`. -/
theorem qCostBlock1_def [DecidableEq m₁] [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) :
    qCostBlock1 (m₁ := m₁) (m₂ := m₂) Q γ = Matrix.fromBlocks (-Q) 0 0
      (Matrix.fromBlocks (-1 : Matrix m₁ m₁ ℝ) 0 0 ((γ ^ 2) • (1 : Matrix m₂ m₂ ℝ))) := rfl
/-- Block-diagonal stage-cost matrix $\mathrm{diag}(Q, I, 0)$ for $H_2(P_2)$. -/
def qCostBlock2 [DecidableEq m₁] (Q : Matrix n n ℝ) : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ :=
  Matrix.fromBlocks Q 0 0 (Matrix.fromBlocks (1 : Matrix m₁ m₁ ℝ) 0 0 (0 : Matrix m₂ m₂ ℝ))
/-- Definitional formula for `qCostBlock2`. -/
theorem qCostBlock2_def [DecidableEq m₁] (Q : Matrix n n ℝ) : qCostBlock2 (m₁ := m₁) (m₂ := m₂) Q =
    Matrix.fromBlocks Q 0 0 (Matrix.fromBlocks (1 : Matrix m₁ m₁ ℝ) 0 0 0) := rfl
/-- Drift dynamics row matrix $\begin{bmatrix} A_1 & B_1 & C_1 \end{bmatrix}$. -/
def qDynCol1 (A₁ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ : Matrix n m₂ ℝ) :
    Matrix n (n ⊕ m₁ ⊕ m₂) ℝ := Matrix.fromCols A₁ (Matrix.fromCols B₁ C₁)
/-- Definitional formula for `qDynCol1`. -/
theorem qDynCol1_def (A₁ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ : Matrix n m₂ ℝ) :
    qDynCol1 A₁ B₁ C₁ = Matrix.fromCols A₁ (Matrix.fromCols B₁ C₁) := rfl
/-- Action of `qDynCol1` on an augmented vector. -/
theorem qDynCol1_mulVec_augVec [Fintype n] [Fintype m₁] [Fintype m₂] (A₁ : Matrix n n ℝ)
    (B₁ : Matrix n m₁ ℝ) (C₁ : Matrix n m₂ ℝ) (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    qDynCol1 A₁ B₁ C₁ *ᵥ augVec x u v = A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v := by
  rw [qDynCol1_def, augVec_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    add_assoc]
/-- Diffusion dynamics row matrix $\begin{bmatrix} A_2 & 0 & C_2 \end{bmatrix}$. -/
def qDynCol2 (A₂ : Matrix n n ℝ) (C₂ : Matrix n m₂ ℝ) : Matrix n (n ⊕ m₁ ⊕ m₂) ℝ :=
  Matrix.fromCols A₂ (Matrix.fromCols (0 : Matrix n m₁ ℝ) C₂)
/-- Definitional formula for `qDynCol2`. -/
theorem qDynCol2_def (A₂ : Matrix n n ℝ) (C₂ : Matrix n m₂ ℝ) :
    qDynCol2 (m₁ := m₁) A₂ C₂ = Matrix.fromCols A₂ (Matrix.fromCols (0 : Matrix n m₁ ℝ) C₂) := rfl
/-- Action of `qDynCol2` on an augmented vector. -/
theorem qDynCol2_mulVec_augVec [Fintype n] [Fintype m₁] [Fintype m₂]
    (A₂ : Matrix n n ℝ) (C₂ : Matrix n m₂ ℝ) (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    qDynCol2 A₂ C₂ *ᵥ augVec x u v = A₂ *ᵥ x + C₂ *ᵥ v := by
  rw [qDynCol2_def, augVec_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, zero_add]

section SystemQMatrices
variable [Fintype n] [DecidableEq m₁]
variable (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)

/-- Block Q-matrix $H_1(P_1)$ (`\eqref{H1}`). -/
def qMat1 [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ := qCostBlock1 Q γ +
  (qDynCol1 A₁ B₁ C₁)ᵀ * P₁ * qDynCol1 A₁ B₁ C₁ + (qDynCol2 A₂ C₂)ᵀ * P₁ * qDynCol2 A₂ C₂
/-- Definitional formula for `qMat1`. -/
theorem qMat1_def [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁ = qCostBlock1 Q γ + (qDynCol1 A₁ B₁ C₁)ᵀ * P₁ *
      qDynCol1 A₁ B₁ C₁ + (qDynCol2 A₂ C₂)ᵀ * P₁ * qDynCol2 A₂ C₂ := rfl
/-- Symmetry of `qMat1` when `Q` and `P₁` are symmetric. -/
theorem isSymm_qMat1 [DecidableEq m₂] {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ)
    {P₁ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) : (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).IsSymm :=
  ((by simp only [qCostBlock1_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_neg, Matrix.transpose_zero, Matrix.transpose_one, Matrix.transpose_smul,
    hQ.eq] : (qCostBlock1 (m₁ := m₁) (m₂ := m₂) Q γ).IsSymm).add (isSymm_conj_rect _ hP₁)).add
    (isSymm_conj_rect _ hP₁)
/-- Block Q-matrix $H_2(P_2)$ (`\eqref{H2}`). -/
def qMat2 (Q P₂ : Matrix n n ℝ) : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ := qCostBlock2 Q +
  (qDynCol1 A₁ B₁ C₁)ᵀ * P₂ * qDynCol1 A₁ B₁ C₁ + (qDynCol2 A₂ C₂)ᵀ * P₂ * qDynCol2 A₂ C₂
/-- Definitional formula for `qMat2`. -/
theorem qMat2_def (Q P₂ : Matrix n n ℝ) : qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂ = qCostBlock2 Q +
    (qDynCol1 A₁ B₁ C₁)ᵀ * P₂ * qDynCol1 A₁ B₁ C₁ + (qDynCol2 A₂ C₂)ᵀ * P₂ * qDynCol2 A₂ C₂ := rfl
/-- Symmetry of `qMat2` when `Q` and `P₂` are symmetric. -/
theorem isSymm_qMat2 {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {P₂ : Matrix n n ℝ} (hP₂ : P₂.IsSymm) :
    (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).IsSymm :=
  ((by simp only [qCostBlock2_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_one, hQ.eq] :
    (qCostBlock2 (m₁ := m₁) (m₂ := m₂) Q).IsSymm).add (isSymm_conj_rect _ hP₂)).add
    (isSymm_conj_rect _ hP₂)

/-- Explicit 3-by-3 block decomposition of `qMat1` matching `\eqref{H1}` (`\Gamma_1(i,j)`). -/
theorem qMat1_eq_fromBlocks [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁ = Matrix.fromBlocks (A₁ᵀ * P₁ * A₁ + A₂ᵀ * P₁ * A₂ - Q)
      (Matrix.fromCols (A₁ᵀ * P₁ * B₁) (A₁ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂))
      (Matrix.fromRows (B₁ᵀ * P₁ * A₁) (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂))
      (Matrix.fromBlocks (B₁ᵀ * P₁ * B₁ - 1) (B₁ᵀ * P₁ * C₁) (C₁ᵀ * P₁ * B₁)
        (C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂ + (γ ^ 2) • 1)) := by
  rw [qMat1_def, qCostBlock1_def, qDynCol1_def, qDynCol2_def, conj_fromCols3, conj_fromCols3]
  ext (i | i | i) (j | j | j) <;> simp [sub_eq_add_neg] <;> ring
/-- Explicit 3-by-3 block decomposition of `qMat2` matching `\eqref{H2}` (`\Gamma_2(i,j)`). -/
theorem qMat2_eq_fromBlocks (Q P₂ : Matrix n n ℝ) :
    qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂ = Matrix.fromBlocks (A₁ᵀ * P₂ * A₁ + A₂ᵀ * P₂ * A₂ + Q)
      (Matrix.fromCols (A₁ᵀ * P₂ * B₁) (A₁ᵀ * P₂ * C₁ + A₂ᵀ * P₂ * C₂))
      (Matrix.fromRows (B₁ᵀ * P₂ * A₁) (C₁ᵀ * P₂ * A₁ + C₂ᵀ * P₂ * A₂))
      (Matrix.fromBlocks (B₁ᵀ * P₂ * B₁ + 1) (B₁ᵀ * P₂ * C₁) (C₁ᵀ * P₂ * B₁)
        (C₁ᵀ * P₂ * C₁ + C₂ᵀ * P₂ * C₂)) := by
  rw [qMat2_def, qCostBlock2_def, qDynCol1_def, qDynCol2_def, conj_fromCols3, conj_fromCols3]
  ext (i | i | i) (j | j | j) <;> simp <;> ring
/-- Block $\Gamma_1(1,1)$ of `qMat1`. -/
theorem qMat1_toBlocks₁₁ [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).toBlocks₁₁ = A₁ᵀ * P₁ * A₁ + A₂ᵀ * P₁ * A₂ - Q := by
  rw [qMat1_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]
/-- Block $(\Gamma_1(1,2), \Gamma_1(1,3))$ of `qMat1`. -/
theorem qMat1_toBlocks₁₂ [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).toBlocks₁₂ =
      Matrix.fromCols (A₁ᵀ * P₁ * B₁) (A₁ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂) := by
  rw [qMat1_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₂]
/-- Lower-left block of `qMat1`. -/
theorem qMat1_toBlocks₂₁ [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).toBlocks₂₁ =
      Matrix.fromRows (B₁ᵀ * P₁ * A₁) (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂) := by
  rw [qMat1_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₁]
/-- Lower-right 2-by-2 block of `qMat1`. -/
theorem qMat1_toBlocks₂₂ [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).toBlocks₂₂ = Matrix.fromBlocks (B₁ᵀ * P₁ * B₁ - 1)
      (B₁ᵀ * P₁ * C₁) (C₁ᵀ * P₁ * B₁) (C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂ + (γ ^ 2) • 1) := by
  rw [qMat1_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₂]
/-- Block $\Gamma_2(1,1)$ of `qMat2`. -/
theorem qMat2_toBlocks₁₁ (Q P₂ : Matrix n n ℝ) :
    (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).toBlocks₁₁ = A₁ᵀ * P₂ * A₁ + A₂ᵀ * P₂ * A₂ + Q := by
  rw [qMat2_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]
/-- Block $(\Gamma_2(1,2), \Gamma_2(1,3))$ of `qMat2`. -/
theorem qMat2_toBlocks₁₂ (Q P₂ : Matrix n n ℝ) :
    (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).toBlocks₁₂ =
      Matrix.fromCols (A₁ᵀ * P₂ * B₁) (A₁ᵀ * P₂ * C₁ + A₂ᵀ * P₂ * C₂) := by
  rw [qMat2_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₂]
/-- Lower-left block of `qMat2`. -/
theorem qMat2_toBlocks₂₁ (Q P₂ : Matrix n n ℝ) :
    (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).toBlocks₂₁ =
      Matrix.fromRows (B₁ᵀ * P₂ * A₁) (C₁ᵀ * P₂ * A₁ + C₂ᵀ * P₂ * A₂) := by
  rw [qMat2_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₁]
/-- Lower-right 2-by-2 block of `qMat2`. -/
theorem qMat2_toBlocks₂₂ (Q P₂ : Matrix n n ℝ) :
    (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).toBlocks₂₂ = Matrix.fromBlocks (B₁ᵀ * P₂ * B₁ + 1)
      (B₁ᵀ * P₂ * C₁) (C₁ᵀ * P₂ * B₁) (C₁ᵀ * P₂ * C₁ + C₂ᵀ * P₂ * C₂) := by
  rw [qMat2_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₂]

/-- Pointwise quadratic form expansion of `qMat1`. -/
theorem dotProduct_qMat1_mulVec_augVec [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    augVec x u v ⬝ᵥ (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁ *ᵥ augVec x u v) =
      (γ ^ 2 * (v ⬝ᵥ v) - x ⬝ᵥ (Q *ᵥ x) - u ⬝ᵥ u) + ((A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) ⬝ᵥ
        (P₁ *ᵥ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v)) +
        (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (P₁ *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v))) := by
  rw [qMat1_def]; simp only [Matrix.add_mulVec, dotProduct_add]
  have hc : augVec x u v ⬝ᵥ (qCostBlock1 Q γ *ᵥ augVec x u v) =
      γ ^ 2 * (v ⬝ᵥ v) - x ⬝ᵥ (Q *ᵥ x) - u ⬝ᵥ u := by rw [qCostBlock1_def, augVec_def]; simp only [
    Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, zero_add, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.dotProduct_block, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
  rw [hc, dotProduct_quad_conj (qDynCol1 A₁ B₁ C₁), dotProduct_quad_conj (qDynCol2 A₂ C₂),
    qDynCol1_mulVec_augVec, qDynCol2_mulVec_augVec, add_assoc]
/-- Pointwise quadratic form expansion of `qMat2`. -/
theorem dotProduct_qMat2_mulVec_augVec [Fintype m₁] [Fintype m₂]
    (Q P₂ : Matrix n n ℝ) (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    augVec x u v ⬝ᵥ (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂ *ᵥ augVec x u v) = (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ u) +
      ((A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) ⬝ᵥ (P₂ *ᵥ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v)) +
        (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (P₂ *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v))) := by
  rw [qMat2_def]; simp only [Matrix.add_mulVec, dotProduct_add]
  have hc : augVec x u v ⬝ᵥ (qCostBlock2 Q *ᵥ augVec x u v) = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ u := by
    rw [qCostBlock2_def, augVec_def]; simp only [Matrix.fromBlocks_mulVec, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec,
      Matrix.dotProduct_block, dotProduct_zero]
  rw [hc, dotProduct_quad_conj (qDynCol1 A₁ B₁ C₁), dotProduct_quad_conj (qDynCol2 A₂ C₂),
    qDynCol1_mulVec_augVec, qDynCol2_mulVec_augVec, add_assoc]
end SystemQMatrices
end QMatrices

section ExpectationAndBellman
variable {Ω n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p] [MeasurableSpace Ω]
variable (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ)

private lemma integral_qMat_eq (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (P : Matrix n n ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ} (hu_na : IsNoiseNonAnticipative ω u)
    (hv_na : IsNoiseNonAnticipative ω v) (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (k : ℕ) (cost : Ω → ℝ) (hcost : Integrable cost μ)
    (hpt : ∀ a, let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
      augVec (x k a) (u k a) (v k a) ⬝ᵥ (H *ᵥ augVec (x k a) (u k a) (v k a)) = cost a +
        ((A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ v k a) ⬝ᵥ (P *ᵥ (A₁ *ᵥ x k a + B₁ *ᵥ u k a +
          C₁ *ᵥ v k a)) + (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (P *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a)))) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    ∫ a, augVec (x k a) (u k a) (v k a) ⬝ᵥ (H *ᵥ augVec (x k a) (u k a) (v k a)) ∂μ =
      (∫ a, cost a ∂μ) + ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ := by
  intro x
  have hx := Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k
  have hdyn : Integrable (fun a ↦ (A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ v k a) ⬝ᵥ
      (P *ᵥ (A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ v k a)) +
      (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (P *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a))) μ :=
    (integrable_quad_of_memLp (fun i ↦ ((memLp_mulVec_coord' A₁ hx i).add
      (memLp_mulVec_coord' B₁ (hu_lp k) i)).add (memLp_mulVec_coord' C₁ (hv_lp k) i)) P).add
      (integrable_quad_of_memLp (fun i ↦ (memLp_mulVec_coord' A₂ hx i).add
        (memLp_mulVec_coord' C₂ (hv_lp k) i)) P)
  rw [funext hpt, integral_add hcost hdyn,
    ← Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
      A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp P k]
/-- Quadratic expectation identity (`\eqref{Q1Q2:i}`) for `qMat1` along controlled trajectories. -/
theorem qMat1_quad_expectation_eq [DecidableEq m₁] [DecidableEq m₂] (γ : ℝ) (P₁ : Matrix n n ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ} (hu_na : IsNoiseNonAnticipative ω u)
    (hv_na : IsNoiseNonAnticipative ω v) (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (k : ℕ) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    ∫ a, augVec (x k a) (u k a) (v k a) ⬝ᵥ
        (qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁ *ᵥ augVec (x k a) (u k a) (v k a)) ∂μ =
      stageCost1 μ C γ (x k) (u k) (v k) + ∫ a, x (k + 1) a ⬝ᵥ (P₁ *ᵥ x (k + 1) a) ∂μ := by
  intro x; have hc := memLp_mulVec_coord' C
    (Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k)
  have hint : Integrable (fun a ↦
      γ ^ 2 * (v k a ⬝ᵥ v k a) - (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) - u k a ⬝ᵥ u k a) μ :=
    (((integrable_dotProduct_of_memLp' (hv_lp k) (hv_lp k)).const_mul _).sub
      (integrable_dotProduct_of_memLp' hc hc)).sub
      (integrable_dotProduct_of_memLp' (hu_lp k) (hu_lp k))
  rw [integral_qMat_eq A₁ A₂ B₁ C₁ C₂ _ P₁ hω x₀ hu_na hv_na hu_lp hv_lp k _ hint fun a ↦ by
    dsimp only; rw [dotProduct_qMat1_mulVec_augVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose], ← stageCost1_def]
/-- Quadratic expectation identity (`\eqref{Q1Q2:i}`) for `qMat2` along controlled trajectories. -/
theorem qMat2_quad_expectation_eq [DecidableEq m₁] (P₂ : Matrix n n ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ} (hu_na : IsNoiseNonAnticipative ω u)
    (hv_na : IsNoiseNonAnticipative ω v) (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (k : ℕ) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    ∫ a, augVec (x k a) (u k a) (v k a) ⬝ᵥ
        (qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂ *ᵥ augVec (x k a) (u k a) (v k a)) ∂μ =
      stageCost2 μ C (x k) (u k) (v k) + ∫ a, x (k + 1) a ⬝ᵥ (P₂ *ᵥ x (k + 1) a) ∂μ := by
  intro x; have hc := memLp_mulVec_coord' C
    (Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k)
  have hint : Integrable (fun a ↦ (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + u k a ⬝ᵥ u k a) μ :=
    (integrable_dotProduct_of_memLp' hc hc).add
      (integrable_dotProduct_of_memLp' (hu_lp k) (hu_lp k))
  rw [integral_qMat_eq A₁ A₂ B₁ C₁ C₂ _ P₂ hω x₀ hu_na hv_na hu_lp hv_lp k _ hint fun a ↦ by
    dsimp only; rw [dotProduct_qMat2_mulVec_augVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose], ← stageCost2_def]

private lemma tsum_shift_eq_head_add_tail {f : ℕ → ℝ} (hsum : Summable f) (k : ℕ) :
    ∑' t : ℕ, f (k + t) = f k + ∑' t : ℕ, f (k + 1 + t) := by
  have h1 : Summable (fun t ↦ f (k + t)) := by
    simpa only [Function.comp_def] using hsum.comp_injective (fun _ _ ↦ Nat.add_left_cancel)
  rw [h1.tsum_eq_zero_add, add_zero]
  exact congrArg _ (tsum_congr fun t ↦ by rw [show k + (t + 1) = k + 1 + t by omega])
/-- Tail $H_\infty$ performance index $J_1(x_k, u_k, v_k)$ from step `k` (`\eqref{J1:k}`). -/
noncomputable def tailPerfIndex1 (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) : ℝ :=
  let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
  ∑' t : ℕ, stageCost1 μ C γ (x (k + t)) (u (k + t)) (v (k + t))
/-- Definitional formula for `tailPerfIndex1`. -/
theorem tailPerfIndex1_def (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) :
    tailPerfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v k =
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
      ∑' t : ℕ, stageCost1 μ C γ (x (k + t)) (u (k + t)) (v (k + t)) := rfl
/-- Reduction of `tailPerfIndex1` at `k = 0` to `perfIndex1`. -/
@[simp] lemma tailPerfIndex1_zero (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    tailPerfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v 0 = perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v := by
  simp [tailPerfIndex1_def, perfIndex1_def]
/-- Bellman one-step shift from time `k` for `tailPerfIndex1` (`\eqref{J1:k}`). -/
theorem tailPerfIndex1_eq_stageCost1_add_succ (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) (hsum : Summable (fun t : ℕ ↦
      stageCost1 μ C γ (Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v t) (u t) (v t))) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    tailPerfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v k = stageCost1 μ C γ (x k) (u k) (v k) +
      tailPerfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v (k + 1) := tsum_shift_eq_head_add_tail hsum k
/-- Tail $H_2$ performance index $J_2(x_k, u_k, v_k)$ from step `k` (`\eqref{J2:k}`). -/
noncomputable def tailPerfIndex2 (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) : ℝ :=
  let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
  ∑' t : ℕ, stageCost2 μ C (x (k + t)) (u (k + t)) (v (k + t))
/-- Definitional formula for `tailPerfIndex2`. -/
theorem tailPerfIndex2_def (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) :
    tailPerfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v k =
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
      ∑' t : ℕ, stageCost2 μ C (x (k + t)) (u (k + t)) (v (k + t)) := rfl
/-- Reduction of `tailPerfIndex2` at `k = 0` to `perfIndex2`. -/
@[simp] lemma tailPerfIndex2_zero (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    tailPerfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v 0 = perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v := by
  simp [tailPerfIndex2_def, perfIndex2_def]
/-- Bellman one-step shift from time `k` for `tailPerfIndex2` (`\eqref{J2:k}`). -/
theorem tailPerfIndex2_eq_stageCost2_add_succ (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) (hsum : Summable (fun t : ℕ ↦
      stageCost2 μ C (Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v t) (u t) (v t))) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    tailPerfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v k = stageCost2 μ C (x k) (u k) (v k) +
      tailPerfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v (k + 1) := tsum_shift_eq_head_add_tail hsum k
end ExpectationAndBellman

section FeedbackAndModelFreeGains
variable {n m₁ m₂ : Type*}

/-- Feedback lifting matrix $[I, K_2^\top, K_1^\top]^\top$ (`\eqref{Pi:Hi}`). -/
def feedbackLiftMat [DecidableEq n] (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    Matrix (n ⊕ m₁ ⊕ m₂) n ℝ := Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromRows K₂ K₁)
/-- Definitional formula for `feedbackLiftMat`. -/
theorem feedbackLiftMat_def [DecidableEq n] (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    feedbackLiftMat K₁ K₂ = Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromRows K₂ K₁) := rfl
/-- Action of `feedbackLiftMat` on a state vector `x`. -/
theorem feedbackLiftMat_mulVec [Fintype n] [DecidableEq n] (K₁ : Matrix m₂ n ℝ)
    (K₂ : Matrix m₁ n ℝ) (x : n → ℝ) :
    feedbackLiftMat K₁ K₂ *ᵥ x = augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) := by
  rw [feedbackLiftMat_def, augVec_def]; simp only [Matrix.fromRows_mulVec, Matrix.one_mulVec]

section FeedbackEval
variable [Fintype n] [DecidableEq n] [Fintype m₁] [Fintype m₂]

/-- Composition of `qDynCol1` with `feedbackLiftMat`. -/
theorem qDynCol1_mul_feedbackLiftMat (A₁ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ : Matrix n m₂ ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    qDynCol1 A₁ B₁ C₁ * feedbackLiftMat K₁ K₂ = A₁ + B₁ * K₂ + C₁ * K₁ := by
  rw [qDynCol1_def, feedbackLiftMat_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
    Matrix.fromCols_mul_fromRows, add_assoc]
/-- Composition of `qDynCol2` with `feedbackLiftMat`. -/
theorem qDynCol2_mul_feedbackLiftMat (A₂ : Matrix n n ℝ) (C₂ : Matrix n m₂ ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    qDynCol2 A₂ C₂ * feedbackLiftMat K₁ K₂ = A₂ + C₂ * K₁ := by
  rw [qDynCol2_def, feedbackLiftMat_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
    Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
/-- Feedback evaluation matrix (`\eqref{Pi:Hi}`). -/
def qEvalMat (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    Matrix n n ℝ := (feedbackLiftMat K₁ K₂)ᵀ * H * feedbackLiftMat K₁ K₂
/-- Definitional formula for `qEvalMat`. -/
theorem qEvalMat_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    qEvalMat H K₁ K₂ = (feedbackLiftMat K₁ K₂)ᵀ * H * feedbackLiftMat K₁ K₂ := rfl
/-- Symmetry of `qEvalMat H K₁ K₂` when `H` is symmetric. -/
theorem isSymm_qEvalMat {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH : H.IsSymm)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) : (qEvalMat H K₁ K₂).IsSymm :=
  isSymm_conj_rect (feedbackLiftMat K₁ K₂) hH
/-- Quadratic form identity for `qEvalMat`. -/
theorem dotProduct_qEvalMat_mulVec (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x : n → ℝ) : x ⬝ᵥ (qEvalMat H K₁ K₂ *ᵥ x) =
      augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) ⬝ᵥ (H *ᵥ augVec x (K₂ *ᵥ x) (K₁ *ᵥ x)) := by
  rw [qEvalMat_def, dotProduct_quad_conj, feedbackLiftMat_mulVec]
/-- Expectation evaluation of `qFuncFromMat` under linear feedback policies. -/
theorem qFuncFromMat_feedback_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x : Ω → n → ℝ) : qFuncFromMat μ H x (fun a ↦ K₂ *ᵥ x a) (fun a ↦ K₁ *ᵥ x a) =
      ∫ a, x a ⬝ᵥ (qEvalMat H K₁ K₂ *ᵥ x a) ∂μ :=
  integral_congr_ae (ae_of_all μ fun a ↦ (dotProduct_qEvalMat_mulVec H K₁ K₂ (x a)).symm)
end FeedbackEval

/-- Model-free extractor for the $(1,1)$ block $\Gamma(1,1)$ of `H`. -/
def qBlock11 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix n n ℝ := H.toBlocks₁₁
/-- Definitional formula for `qBlock11`. -/
theorem qBlock11_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : qBlock11 H = H.toBlocks₁₁ := rfl
/-- Entrywise evaluation of `qBlock11`. -/
@[simp, grind =] lemma qBlock11_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i j : n) :
    qBlock11 H i j = H (Sum.inl i) (Sum.inl j) := rfl
/-- Model-free extractor for the $(1,2)$ block $\Gamma(1,2)$ of `H`. -/
def qBlock12 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix n m₁ ℝ := H.toBlocks₁₂.toCols₁
/-- Definitional formula for `qBlock12`. -/
theorem qBlock12_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBlock12 H = H.toBlocks₁₂.toCols₁ := rfl
/-- Entrywise evaluation of `qBlock12`. -/
@[simp, grind =] lemma qBlock12_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i : n) (j : m₁) :
    qBlock12 H i j = H (Sum.inl i) (Sum.inr (Sum.inl j)) := rfl
/-- Model-free extractor for the $(1,3)$ block $\Gamma(1,3)$ of `H`. -/
def qBlock13 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix n m₂ ℝ := H.toBlocks₁₂.toCols₂
/-- Definitional formula for `qBlock13`. -/
theorem qBlock13_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBlock13 H = H.toBlocks₁₂.toCols₂ := rfl
/-- Entrywise evaluation of `qBlock13`. -/
@[simp, grind =] lemma qBlock13_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i : n) (j : m₂) :
    qBlock13 H i j = H (Sum.inl i) (Sum.inr (Sum.inr j)) := rfl
/-- Model-free extractor for the $(2,2)$ block $\Gamma(2,2)$ of `H`. -/
def qBlock22 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix m₁ m₁ ℝ := H.toBlocks₂₂.toBlocks₁₁
/-- Definitional formula for `qBlock22`. -/
theorem qBlock22_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBlock22 H = H.toBlocks₂₂.toBlocks₁₁ := rfl
/-- Entrywise evaluation of `qBlock22`. -/
@[simp, grind =] lemma qBlock22_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i j : m₁) :
    qBlock22 H i j = H (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := rfl
/-- Model-free extractor for the $(2,3)$ block $\Gamma(2,3)$ of `H`. -/
def qBlock23 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix m₁ m₂ ℝ := H.toBlocks₂₂.toBlocks₁₂
/-- Definitional formula for `qBlock23`. -/
theorem qBlock23_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBlock23 H = H.toBlocks₂₂.toBlocks₁₂ := rfl
/-- Entrywise evaluation of `qBlock23`. -/
@[simp, grind =] lemma qBlock23_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i : m₁) (j : m₂) :
    qBlock23 H i j = H (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := rfl
/-- Model-free extractor for the $(3,3)$ block $\Gamma(3,3)$ of `H`. -/
def qBlock33 (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix m₂ m₂ ℝ := H.toBlocks₂₂.toBlocks₂₂
/-- Definitional formula for `qBlock33`. -/
theorem qBlock33_def (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qBlock33 H = H.toBlocks₂₂.toBlocks₂₂ := rfl
/-- Entrywise evaluation of `qBlock33`. -/
@[simp, grind =] lemma qBlock33_apply (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) (i j : m₂) :
    qBlock33 H i j = H (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := rfl
/-- Model-free coupled block matrix from `(H₁, H₂)` (`\eqref{K1K2 by H1H2}`). -/
def qGainBlock (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix (m₂ ⊕ m₁) (m₂ ⊕ m₁) ℝ :=
  Matrix.fromBlocks (qBlock33 H₁) (qBlock23 H₁)ᵀ (qBlock23 H₂) (qBlock22 H₂)
/-- Definitional formula for `qGainBlock`. -/
theorem qGainBlock_def (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : qGainBlock H₁ H₂ =
    Matrix.fromBlocks (qBlock33 H₁) (qBlock23 H₁)ᵀ (qBlock23 H₂) (qBlock22 H₂) := rfl
/-- Model-free coupled RHS matrix from `(H₁, H₂)` (`\eqref{K1K2 by H1H2}`). -/
def qGainRHS (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix (m₂ ⊕ m₁) n ℝ :=
  Matrix.fromRows (qBlock13 H₁)ᵀ (qBlock12 H₂)ᵀ
/-- Definitional formula for `qGainRHS`. -/
theorem qGainRHS_def (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qGainRHS H₁ H₂ = Matrix.fromRows (qBlock13 H₁)ᵀ (qBlock12 H₂)ᵀ := rfl

section ModelFreeGains
variable [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- Model-free stacked gain pair $\begin{bmatrix} K_1 \\ K_2 \end{bmatrix}$ from `(H₁, H₂)`. -/
noncomputable def qGainPair (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix (m₂ ⊕ m₁) n ℝ :=
  -((qGainBlock H₁ H₂)⁻¹ * qGainRHS H₁ H₂)
/-- Definitional formula for `qGainPair`. -/
theorem qGainPair_def (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qGainPair H₁ H₂ = -((qGainBlock H₁ H₂)⁻¹ * qGainRHS H₁ H₂) := rfl
/-- Model-free disturbance gain $K_1$ extracted from `(H₁, H₂)` (`\eqref{K1K2 by H1H2}`). -/
noncomputable def qGain1 (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix m₂ n ℝ :=
  Matrix.toRows₁ (qGainPair H₁ H₂)
/-- Definitional formula for `qGain1`. -/
theorem qGain1_def (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qGain1 H₁ H₂ = Matrix.toRows₁ (qGainPair H₁ H₂) := rfl
/-- Model-free control gain $K_2$ extracted from `(H₁, H₂)` (`\eqref{K1K2 by H1H2}`). -/
noncomputable def qGain2 (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) : Matrix m₁ n ℝ :=
  Matrix.toRows₂ (qGainPair H₁ H₂)
/-- Definitional formula for `qGain2`. -/
theorem qGain2_def (H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) :
    qGain2 H₁ H₂ = Matrix.toRows₂ (qGainPair H₁ H₂) := rfl
/-- Model-free coupled gain equations solved by `(qGain1 H₁ H₂, qGain2 H₁ H₂)` when invertible. -/
theorem qGain_blockSystem_eq {H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ}
    (hdet : IsUnit (qGainBlock H₁ H₂).det) :
    qBlock33 H₁ * qGain1 H₁ H₂ + (qBlock23 H₁)ᵀ * qGain2 H₁ H₂ + (qBlock13 H₁)ᵀ = 0 ∧
      qBlock23 H₂ * qGain1 H₁ H₂ + qBlock22 H₂ * qGain2 H₁ H₂ + (qBlock12 H₂)ᵀ = 0 := by
  have hsys : qGainBlock H₁ H₂ * Matrix.fromRows (qGain1 H₁ H₂) (qGain2 H₁ H₂) +
      qGainRHS H₁ H₂ = 0 := by
    rw [qGain1_def, qGain2_def, Matrix.fromRows_toRows (qGainPair H₁ H₂), qGainPair_def,
      Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      neg_add_cancel]
  rw [qGainBlock_def, qGainRHS_def, Matrix.fromBlocks_mul_fromRows] at hsys
  exact (Matrix.fromRows_ext_iff _ _ 0 0).mp <| by
    rw [Matrix.fromRows_zero, ← hsys]; ext (i | i) j <;> simp [Matrix.add_apply, add_assoc]
end ModelFreeGains

section QEvalAndGainBridges
variable [Fintype n] [DecidableEq m₁]
variable (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)

omit [DecidableEq m₁] in
private lemma qEvalMat_dyn_part [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (P : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    (feedbackLiftMat K₁ K₂)ᵀ * ((qDynCol1 A₁ B₁ C₁)ᵀ * P * qDynCol1 A₁ B₁ C₁ +
        (qDynCol2 A₂ C₂)ᵀ * P * qDynCol2 A₂ C₂) * feedbackLiftMat K₁ K₂ =
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ := by
  simp only [Matrix.mul_add, Matrix.add_mul]
  have hd (D : Matrix n (n ⊕ m₁ ⊕ m₂) ℝ) : (feedbackLiftMat K₁ K₂)ᵀ * (Dᵀ * P * D) *
      feedbackLiftMat K₁ K₂ = (D * feedbackLiftMat K₁ K₂)ᵀ * P * (D * feedbackLiftMat K₁ K₂) := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [hd, hd, qDynCol1_mul_feedbackLiftMat, qDynCol2_mul_feedbackLiftMat,
    Matrix.stochClosedLoopOp_def]
/-- Closed-loop evaluation of `qMat1` (`\eqref{LammaP1i-Hi}`). -/
theorem qEvalMat_qMat1 [DecidableEq n] [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    qEvalMat (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) K₁ K₂ =
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁) := by
  have hcost : (feedbackLiftMat K₁ K₂)ᵀ * qCostBlock1 Q γ * feedbackLiftMat K₁ K₂ =
      -Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁) := by
    rw [feedbackLiftMat_def, qCostBlock1_def, Matrix.transpose_fromRows, Matrix.transpose_fromRows,
      Matrix.transpose_one]; simp only [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_one, Matrix.fromCols_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]; abel
  rw [qEvalMat_def, qMat1_def, add_assoc, Matrix.mul_add, Matrix.add_mul, hcost,
    qEvalMat_dyn_part]; abel
/-- Closed-loop evaluation of `qMat2` (`\eqref{LammaP2i-Hi}`). -/
theorem qEvalMat_qMat2 [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (Q P₂ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    qEvalMat (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) K₁ K₂ =
      Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂ := by
  have hcost : (feedbackLiftMat K₁ K₂)ᵀ * qCostBlock2 Q * feedbackLiftMat K₁ K₂ = Q + K₂ᵀ * K₂ := by
    rw [feedbackLiftMat_def, qCostBlock2_def, Matrix.transpose_fromRows, Matrix.transpose_fromRows,
      Matrix.transpose_one]; simp only [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
      Matrix.one_mul]
  rw [qEvalMat_def, qMat2_def, add_assoc, Matrix.mul_add, Matrix.add_mul, hcost,
    qEvalMat_dyn_part]; abel
/-- Identification of the 6 blocks of `qMat1` with `\eqref{H1}` (`\Gamma_1(i,j)`). -/
theorem qBlock_qMat1 [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁
    qBlock11 H₁ = A₁ᵀ * P₁ * A₁ + A₂ᵀ * P₁ * A₂ - Q ∧ qBlock12 H₁ = A₁ᵀ * P₁ * B₁ ∧
      qBlock13 H₁ = A₁ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂ ∧ qBlock22 H₁ = B₁ᵀ * P₁ * B₁ - 1 ∧
      qBlock23 H₁ = B₁ᵀ * P₁ * C₁ ∧ qBlock33 H₁ = Matrix.gareDelta1 C₁ C₂ γ P₁ := by
  refine ⟨qMat1_toBlocks₁₁ A₁ A₂ B₁ C₁ C₂ Q γ P₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qBlock12_def, qMat1_toBlocks₁₂, Matrix.toCols₁_fromCols]
  · rw [qBlock13_def, qMat1_toBlocks₁₂, Matrix.toCols₂_fromCols]
  · rw [qBlock22_def, qMat1_toBlocks₂₂, Matrix.toBlocks_fromBlocks₁₁]
  · rw [qBlock23_def, qMat1_toBlocks₂₂, Matrix.toBlocks_fromBlocks₁₂]
  · rw [qBlock33_def, qMat1_toBlocks₂₂, Matrix.toBlocks_fromBlocks₂₂, Matrix.gareDelta1_def]; abel
/-- Identification of the 6 blocks of `qMat2` with `\eqref{H2}` (`\Gamma_2(i,j)`). -/
theorem qBlock_qMat2 (Q P₂ : Matrix n n ℝ) :
    let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂
    qBlock11 H₂ = A₁ᵀ * P₂ * A₁ + A₂ᵀ * P₂ * A₂ + Q ∧ qBlock12 H₂ = A₁ᵀ * P₂ * B₁ ∧
      qBlock13 H₂ = A₁ᵀ * P₂ * C₁ + A₂ᵀ * P₂ * C₂ ∧ qBlock22 H₂ = Matrix.gareDelta2 B₁ P₂ ∧
      qBlock23 H₂ = B₁ᵀ * P₂ * C₁ ∧ qBlock33 H₂ = C₁ᵀ * P₂ * C₁ + C₂ᵀ * P₂ * C₂ := by
  refine ⟨qMat2_toBlocks₁₁ A₁ A₂ B₁ C₁ C₂ Q P₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qBlock12_def, qMat2_toBlocks₁₂, Matrix.toCols₁_fromCols]
  · rw [qBlock13_def, qMat2_toBlocks₁₂, Matrix.toCols₂_fromCols]
  · rw [qBlock22_def, qMat2_toBlocks₂₂, Matrix.toBlocks_fromBlocks₁₁, Matrix.gareDelta2_def]; abel
  · rw [qBlock23_def, qMat2_toBlocks₂₂, Matrix.toBlocks_fromBlocks₁₂]
  · rw [qBlock33_def, qMat2_toBlocks₂₂, Matrix.toBlocks_fromBlocks₂₂]
/-- Bridge equating `qGainBlock` on `(qMat1 P₁, qMat2 P₂)` with `Matrix.gareCoupledBlock`. -/
theorem qGainBlock_qMat [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (P₂ : Matrix n n ℝ) :
    qGainBlock (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) =
      Matrix.gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ := by
  have hb1 := qBlock_qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁; have hb2 := qBlock_qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂
  dsimp only at hb1 hb2
  rw [qGainBlock_def, Matrix.gareCoupledBlock_def, hb1.2.2.2.2.2, hb1.2.2.2.2.1, hb2.2.2.2.2.1,
    hb2.2.2.2.1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP₁.eq,
    ← Matrix.mul_assoc]
/-- Bridge equating `qGainRHS` on `(qMat1 P₁, qMat2 P₂)` with `Matrix.gareCoupledRHS`. -/
theorem qGainRHS_qMat [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) :
    qGainRHS (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) =
      Matrix.gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ := by
  have hb1 := qBlock_qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁; have hb2 := qBlock_qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂
  dsimp only at hb1 hb2; rw [qGainRHS_def, Matrix.gareCoupledRHS_def, hb1.2.2.1, hb2.2.1]
  congr 1 <;> simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP₁.eq, hP₂.eq, Matrix.mul_assoc]
/-- Bridge equating `qGainPair` on `(qMat1 P₁, qMat2 P₂)` with `Matrix.gareGainPair`. -/
theorem qGainPair_qMat [Fintype m₁] [Fintype m₂] [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) :
    qGainPair (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) =
      Matrix.gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ := by
  rw [qGainPair_def, Matrix.gareGainPair_def, qGainBlock_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ P₂,
    qGainRHS_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ hP₂]
/-- Bridge equating `qGain1` on `(qMat1 P₁, qMat2 P₂)` with `Matrix.gareGain1`. -/
theorem qGain1_qMat [Fintype m₁] [Fintype m₂] [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) :
    qGain1 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) =
      Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ := by
  rw [qGain1_def, Matrix.gareGain1_def, qGainPair_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ hP₂]
/-- Bridge equating `qGain2` on `(qMat1 P₁, qMat2 P₂)` with `Matrix.gareGain2`. -/
theorem qGain2_qMat [Fintype m₁] [Fintype m₂] [DecidableEq m₂] (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) :
    qGain2 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁) (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂) =
      Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ := by
  rw [qGain2_def, Matrix.gareGain2_def, qGainPair_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ hP₂]
end QEvalAndGainBridges
end FeedbackAndModelFreeGains

section GreedyAndSaddleOptimality
variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

private lemma quad_split_step {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH : H.IsSymm)
    (z₀ δ : n ⊕ m₁ ⊕ m₂ → ℝ) (hcross : δ ⬝ᵥ (H *ᵥ z₀) = 0) :
    (z₀ + δ) ⬝ᵥ (H *ᵥ (z₀ + δ)) = z₀ ⬝ᵥ (H *ᵥ z₀) + δ ⬝ᵥ (H *ᵥ δ) := by
  rw [hH.add_dotProduct_mulVec_add, hH.dotProduct_mulVec_comm (x := z₀) (y := δ), hcross,
    mul_zero, add_zero]
/-- Model-free completion-of-squares identity for any symmetric `H₁` and stationary `(K₁, K₂)`. -/
theorem augVec_quad_split_dist {H₁ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH₁ : H₁.IsSymm)
    {K₁ : Matrix m₂ n ℝ} {K₂ : Matrix m₁ n ℝ}
    (hstat : qBlock33 H₁ * K₁ + (qBlock23 H₁)ᵀ * K₂ + (qBlock13 H₁)ᵀ = 0)
    (x : n → ℝ) (v : m₂ → ℝ) :
    augVec x (K₂ *ᵥ x) v ⬝ᵥ (H₁ *ᵥ augVec x (K₂ *ᵥ x) v) =
      augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ augVec x (K₂ *ᵥ x) (K₁ *ᵥ x)) +
        (v - K₁ *ᵥ x) ⬝ᵥ (qBlock33 H₁ *ᵥ (v - K₁ *ᵥ x)) := by
  let z₀ := augVec x (K₂ *ᵥ x) (K₁ *ᵥ x); let δ := augVec (0 : n → ℝ) (0 : m₁ → ℝ) (v - K₁ *ᵥ x)
  have hδ : δ ⬝ᵥ (H₁ *ᵥ δ) = (v - K₁ *ᵥ x) ⬝ᵥ (qBlock33 H₁ *ᵥ (v - K₁ *ᵥ x)) := by
    simp [δ, augVec_def, dotProduct, Matrix.mulVec, qBlock33_apply]
  have hrow (i : m₂) : (H₁ *ᵥ z₀) (Sum.inr (Sum.inr i)) =
      (qBlock33 H₁ *ᵥ (K₁ *ᵥ x) + (qBlock23 H₁)ᵀ *ᵥ (K₂ *ᵥ x) + (qBlock13 H₁)ᵀ *ᵥ x) i := by
    have h1 (j : n) : H₁ (Sum.inr (Sum.inr i)) (Sum.inl j) = qBlock13 H₁ j i := hH₁.apply _ _
    have h2 (j : m₁) : H₁ (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = qBlock23 H₁ j i :=
      hH₁.apply _ _
    simp only [z₀, Matrix.mulVec, dotProduct, augVec_def, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, Matrix.transpose_apply, qBlock33_apply]
    simp_rw [h1, h2]; abel
  have hcross : δ ⬝ᵥ (H₁ *ᵥ z₀) = 0 := by
    have hc (i : m₂) : (H₁ *ᵥ z₀) (Sum.inr (Sum.inr i)) = 0 := by
      rw [hrow, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
        ← Matrix.add_mulVec, hstat, Matrix.zero_mulVec, Pi.zero_apply]
    simp [δ, augVec_def, dotProduct, hc]
  rw [show augVec x (K₂ *ᵥ x) v = z₀ + δ by rw [← augVec_add]; simp,
    quad_split_step hH₁ z₀ δ hcross, hδ]
/-- Model-free completion-of-squares identity for any symmetric `H₂` and stationary `(K₁, K₂)`. -/
theorem augVec_quad_split_ctrl {H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH₂ : H₂.IsSymm)
    {K₁ : Matrix m₂ n ℝ} {K₂ : Matrix m₁ n ℝ}
    (hstat : qBlock23 H₂ * K₁ + qBlock22 H₂ * K₂ + (qBlock12 H₂)ᵀ = 0)
    (x : n → ℝ) (u : m₁ → ℝ) :
    augVec x u (K₁ *ᵥ x) ⬝ᵥ (H₂ *ᵥ augVec x u (K₁ *ᵥ x)) =
      augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) ⬝ᵥ (H₂ *ᵥ augVec x (K₂ *ᵥ x) (K₁ *ᵥ x)) +
        (u - K₂ *ᵥ x) ⬝ᵥ (qBlock22 H₂ *ᵥ (u - K₂ *ᵥ x)) := by
  let z₀ := augVec x (K₂ *ᵥ x) (K₁ *ᵥ x); let δ := augVec (0 : n → ℝ) (u - K₂ *ᵥ x) (0 : m₂ → ℝ)
  have hδ : δ ⬝ᵥ (H₂ *ᵥ δ) = (u - K₂ *ᵥ x) ⬝ᵥ (qBlock22 H₂ *ᵥ (u - K₂ *ᵥ x)) := by
    simp [δ, augVec_def, dotProduct, Matrix.mulVec, qBlock22_apply]
  have hrow (i : m₁) : (H₂ *ᵥ z₀) (Sum.inr (Sum.inl i)) =
      (qBlock23 H₂ *ᵥ (K₁ *ᵥ x) + qBlock22 H₂ *ᵥ (K₂ *ᵥ x) + (qBlock12 H₂)ᵀ *ᵥ x) i := by
    have h1 (j : n) : H₂ (Sum.inr (Sum.inl i)) (Sum.inl j) = qBlock12 H₂ j i := hH₂.apply _ _
    simp only [z₀, Matrix.mulVec, dotProduct, augVec_def, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, Matrix.transpose_apply, qBlock22_apply, qBlock23_apply]
    simp_rw [h1]; abel
  have hcross : δ ⬝ᵥ (H₂ *ᵥ z₀) = 0 := by
    have hc (i : m₁) : (H₂ *ᵥ z₀) (Sum.inr (Sum.inl i)) = 0 := by
      rw [hrow, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
        ← Matrix.add_mulVec, hstat, Matrix.zero_mulVec, Pi.zero_apply]
    simp [δ, augVec_def, dotProduct, hc]
  rw [show augVec x u (K₁ *ᵥ x) = z₀ + δ by rw [← augVec_add]; simp,
    quad_split_step hH₂ z₀ δ hcross, hδ]

/-- Model-free greedy optimality of `v = qGain1 H₁ H₂ *ᵥ x` when `qBlock33 H₁ > 0`. -/
theorem qGain1_isLeast [DecidableEq m₁] [DecidableEq m₂]
    {H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH₁ : H₁.IsSymm)
    (hdet : IsUnit (qGainBlock H₁ H₂).det) (h33 : (qBlock33 H₁).PosDef) (x : n → ℝ) :
    let K₁ := qGain1 H₁ H₂; let K₂ := qGain2 H₁ H₂
    IsLeast { r : ℝ | ∃ v : m₂ → ℝ, r = augVec x (K₂ *ᵥ x) v ⬝ᵥ (H₁ *ᵥ augVec x (K₂ *ᵥ x) v) }
      (augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) ⬝ᵥ (H₁ *ᵥ augVec x (K₂ *ᵥ x) (K₁ *ᵥ x))) := by
  refine ⟨⟨_, rfl⟩, fun r ⟨v, hr⟩ ↦ hr ▸ ?_⟩
  rw [augVec_quad_split_dist hH₁ (qGain_blockSystem_eq hdet).1 x v]; exact le_add_of_nonneg_right
    (by simpa only [star_trivial] using h33.posSemidef.dotProduct_mulVec_nonneg _)
/-- Model-free greedy optimality of `u = qGain2 H₁ H₂ *ᵥ x` when `qBlock22 H₂ > 0`. -/
theorem qGain2_isLeast [DecidableEq m₁] [DecidableEq m₂]
    {H₁ H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (hH₂ : H₂.IsSymm)
    (hdet : IsUnit (qGainBlock H₁ H₂).det) (h22 : (qBlock22 H₂).PosDef) (x : n → ℝ) :
    let K₁ := qGain1 H₁ H₂; let K₂ := qGain2 H₁ H₂
    IsLeast { r : ℝ | ∃ u : m₁ → ℝ, r = augVec x u (K₁ *ᵥ x) ⬝ᵥ (H₂ *ᵥ augVec x u (K₁ *ᵥ x)) }
      (augVec x (K₂ *ᵥ x) (K₁ *ᵥ x) ⬝ᵥ (H₂ *ᵥ augVec x (K₂ *ᵥ x) (K₁ *ᵥ x))) := by
  refine ⟨⟨_, rfl⟩, fun r ⟨u, hr⟩ ↦ hr ▸ ?_⟩
  rw [augVec_quad_split_ctrl hH₂ (qGain_blockSystem_eq hdet).2 x u]; exact le_add_of_nonneg_right
    (by simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg _)

private lemma integral_augQuad_isLeast {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ} (z : (Ω → α → ℝ) → Ω → n ⊕ m₁ ⊕ m₂ → ℝ)
    (hint : ∀ f, (∀ j, MemLp (fun a ↦ f a j) 2 μ) →
      Integrable (fun a ↦ z f a ⬝ᵥ (H *ᵥ z f a)) μ)
    {f₀ : Ω → α → ℝ} (hf₀ : ∀ j, MemLp (fun a ↦ f₀ a j) 2 μ)
    (hpt : ∀ (f : Ω → α → ℝ) (a : Ω), z f₀ a ⬝ᵥ (H *ᵥ z f₀ a) ≤ z f a ⬝ᵥ (H *ᵥ z f a)) :
    IsLeast { r : ℝ | ∃ f : Ω → α → ℝ, (∀ j, MemLp (fun a ↦ f a j) 2 μ) ∧
        r = ∫ a, z f a ⬝ᵥ (H *ᵥ z f a) ∂μ } (∫ a, z f₀ a ⬝ᵥ (H *ᵥ z f₀ a) ∂μ) :=
  ⟨⟨f₀, hf₀, rfl⟩, fun _ ⟨f, hf, hr⟩ ↦ hr ▸ integral_mono (hint f₀ hf₀) (hint f hf) (hpt f)⟩
/-- Greedy optimality of `v = qGain1 (qMat1 P₁) (qMat2 P₂) *ᵥ x` on `qMat1` in expectation. -/
theorem qMat1_qGain1_isLeast [DecidableEq m₁] [DecidableEq m₂]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) {P₁ : Matrix n n ℝ} (hP₁ : P₁.IsSymm)
    (P₂ : Matrix n n ℝ) (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂)
    {x : Ω → n → ℝ} (hx_lp : ∀ j, MemLp (fun a ↦ x a j) 2 μ) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁; let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂
    IsLeast { r : ℝ | ∃ v : Ω → m₂ → ℝ, (∀ j, MemLp (fun a ↦ v a j) 2 μ) ∧
        r = qFuncFromMat μ H₁ x (fun a ↦ qGain2 H₁ H₂ *ᵥ x a) v }
      (qFuncFromMat μ H₁ x (fun a ↦ qGain2 H₁ H₂ *ᵥ x a) (fun a ↦ qGain1 H₁ H₂ *ᵥ x a)) := by
  intro H₁ H₂; have hK₂ := memLp_mulVec_coord' (qGain2 H₁ H₂) hx_lp
  have hdet : IsUnit (qGainBlock H₁ H₂).det := by
    rw [qGainBlock_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ P₂]; exact hwd.2.2
  have h33 : (qBlock33 H₁).PosDef := by
    rw [(qBlock_qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁).2.2.2.2.2]; exact hwd.1
  exact integral_augQuad_isLeast (fun v a ↦ augVec (x a) (qGain2 H₁ H₂ *ᵥ x a) (v a))
    (fun _ hv ↦ integrable_quad_of_memLp (memLp_augVec' hx_lp hK₂ hv) H₁)
    (memLp_mulVec_coord' (qGain1 H₁ H₂) hx_lp) fun v a ↦
      (qGain1_isLeast (isSymm_qMat1 A₁ A₂ B₁ C₁ C₂ hQ γ hP₁) hdet h33 (x a)).2 ⟨v a, rfl⟩
/-- Greedy optimality of `u = qGain2 (qMat1 P₁) (qMat2 P₂) *ᵥ x` on `qMat2` in expectation. -/
theorem qMat2_qGain2_isLeast [DecidableEq m₁] [DecidableEq m₂]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂)
    {x : Ω → n → ℝ} (hx_lp : ∀ j, MemLp (fun a ↦ x a j) 2 μ) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁; let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂
    IsLeast { r : ℝ | ∃ u : Ω → m₁ → ℝ, (∀ j, MemLp (fun a ↦ u a j) 2 μ) ∧
        r = qFuncFromMat μ H₂ x u (fun a ↦ qGain1 H₁ H₂ *ᵥ x a) }
      (qFuncFromMat μ H₂ x (fun a ↦ qGain2 H₁ H₂ *ᵥ x a) (fun a ↦ qGain1 H₁ H₂ *ᵥ x a)) := by
  intro H₁ H₂; have hK₁ := memLp_mulVec_coord' (qGain1 H₁ H₂) hx_lp
  have hdet : IsUnit (qGainBlock H₁ H₂).det := by
    rw [qGainBlock_qMat A₁ A₂ B₁ C₁ C₂ Q γ hP₁ P₂]; exact hwd.2.2
  have h22 : (qBlock22 H₂).PosDef := by
    rw [(qBlock_qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂).2.2.2.1]; exact hwd.2.1
  exact integral_augQuad_isLeast (fun u a ↦ augVec (x a) (u a) (qGain1 H₁ H₂ *ᵥ x a))
    (fun _ hu ↦ integrable_quad_of_memLp (memLp_augVec' hx_lp hu hK₁) H₂)
    (memLp_mulVec_coord' (qGain2 H₁ H₂) hx_lp) fun u a ↦
      (qGain2_isLeast (isSymm_qMat2 A₁ A₂ B₁ C₁ C₂ hQ hP₂) hdet h22 (x a)).2 ⟨u a, rfl⟩

section CoupledGARE
variable {p : Type*} [Fintype p] {A₁ A₂ : Matrix n n ℝ} {B₁ : Matrix n m₁ ℝ}
  {C₁ C₂ : Matrix n m₂ ℝ} {C : Matrix p n ℝ} {γ : ℝ}
  {P₁ : Matrix n n ℝ} {K₁s : Matrix m₂ n ℝ} {P₂ : Matrix n n ℝ} {K₂s : Matrix m₁ n ℝ}

omit [Fintype n] in
private lemma isSymm_ctMul (C : Matrix p n ℝ) : (Cᵀ * C).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Coupled GARE solutions evaluate `qMat1` and `qMat2` back to `P₁` and `P₂` (`\eqref{Pi:Hi}`)
and match model-free gain recovery `(qGain1, qGain2)`. -/
theorem qEvalMat_eq_of_isCoupledGARE [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    (hg : Matrix.IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁s P₂ K₂s) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁; let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂
    qEvalMat H₁ K₁s K₂s = P₁ ∧ qEvalMat H₂ K₁s K₂s = P₂ ∧
      qGain1 H₁ H₂ = K₁s ∧ qGain2 H₁ H₂ = K₂s := by
  intro H₁ H₂; rcases hg with ⟨hP₁, hP₂, hwd, hric1, hric2, hK₁, hK₂⟩
  have hΔ₁ : IsUnit (Matrix.gareDelta1 C₁ C₂ γ P₁).det := Ne.isUnit hwd.1.det_pos.ne'
  have hΔ₂ : IsUnit (Matrix.gareDelta2 B₁ P₂).det := Ne.isUnit hwd.2.1.det_pos.ne'
  have hric := Matrix.stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ
    hP₁ hP₂ hK₁ hK₂ hΔ₁ hΔ₂
  have hpair : Matrix.gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ = Matrix.fromRows K₁s K₂s := by
    have hm := congrArg (fun M ↦ (Matrix.gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂)⁻¹ * M)
      ((Matrix.coupledGainEq_iff_blockSystem A₁ A₂ B₁ C₁ C₂ γ hP₁ hP₂ hΔ₁ hΔ₂ K₁s K₂s).mp
        ⟨hK₁, hK₂⟩)
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hwd.2.2,
      Matrix.one_mul, Matrix.mul_zero] at hm
    exact (eq_neg_of_add_eq_zero_left hm).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qEvalMat_qMat1, hric.2.1]; exact eq_of_sub_eq_zero (by rw [← hric1]; abel)
  · rw [qEvalMat_qMat2, hric.2.2.2]; exact eq_of_sub_eq_zero (by rw [← hric2]; abel)
  · rw [qGain1_qMat A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ hP₁ hP₂, Matrix.gareGain1_def, hpair,
      Matrix.toRows₁_fromRows]
  · rw [qGain2_qMat A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ hP₁ hP₂, Matrix.gareGain2_def, hpair,
      Matrix.toRows₂_fromRows]
/-- Pointwise quadratic saddle-point gaps for `(qMat1, qMat2)` around a coupled GARE solution. -/
theorem qMat_quad_gap_of_isCoupledGARE [DecidableEq m₁] [DecidableEq m₂]
    (hg : Matrix.IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁s P₂ K₂s)
    (x : n → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁; let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂
    augVec x (K₂s *ᵥ x) v ⬝ᵥ (H₁ *ᵥ augVec x (K₂s *ᵥ x) v) =
        x ⬝ᵥ (P₁ *ᵥ x) + (v - K₁s *ᵥ x) ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ γ P₁ *ᵥ (v - K₁s *ᵥ x)) ∧
      augVec x u (K₁s *ᵥ x) ⬝ᵥ (H₂ *ᵥ augVec x u (K₁s *ᵥ x)) =
        x ⬝ᵥ (P₂ *ᵥ x) + (u - K₂s *ᵥ x) ⬝ᵥ (Matrix.gareDelta2 B₁ P₂ *ᵥ (u - K₂s *ᵥ x)) := by
  classical
  intro H₁ H₂; obtain ⟨hE1, hE2, hG1, hG2⟩ := qEvalMat_eq_of_isCoupledGARE hg
  have hsys := qGain_blockSystem_eq (by
    rw [qGainBlock_qMat A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ hg.1 P₂]; exact hg.2.2.1.2.2)
  rw [hG1, hG2] at hsys
  have h1 := augVec_quad_split_dist (isSymm_qMat1 A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ hg.1) hsys.1 x v
  have h2 := augVec_quad_split_ctrl (isSymm_qMat2 A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) hg.2.1) hsys.2 x u
  rw [← dotProduct_qEvalMat_mulVec H₁ K₁s K₂s x, hE1,
    (qBlock_qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁).2.2.2.2.2] at h1
  rw [← dotProduct_qEvalMat_mulVec H₂ K₁s K₂s x, hE2,
    (qBlock_qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂).2.2.2.1] at h2
  exact ⟨h1, h2⟩
/-- One-step Q-function saddle-point optimality and HJB recursion (`\eqref{J1*}`–`\eqref{J2*}`). -/
theorem qMat_hjb_saddle_of_isStabilizingCoupledGARE
    [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂] {Ω : Type*} [MeasurableSpace Ω]
    (hstab : Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁s P₂ K₂s)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ} (hu_na : IsNoiseNonAnticipative ω u)
    (hv_na : IsNoiseNonAnticipative ω v) (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (k : ℕ) :
    let H₁ := qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁; let H₂ := qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
    qFuncFromMat μ H₁ (x k) (u k) (v k) = stageCost1 μ C γ (x k) (u k) (v k) +
        qFuncFromMat μ H₁ (x (k + 1)) (fun a ↦ K₂s *ᵥ x (k + 1) a) (fun a ↦ K₁s *ᵥ x (k + 1) a) ∧
      qFuncFromMat μ H₂ (x k) (u k) (v k) = stageCost2 μ C (x k) (u k) (v k) +
        qFuncFromMat μ H₂ (x (k + 1)) (fun a ↦ K₂s *ᵥ x (k + 1) a) (fun a ↦ K₁s *ᵥ x (k + 1) a) ∧
      IsLeast { r : ℝ | ∃ v' : Ω → m₂ → ℝ, (∀ j, MemLp (fun a ↦ v' a j) 2 μ) ∧
          r = qFuncFromMat μ H₁ (xs k) (fun a ↦ K₂s *ᵥ xs k a) v' }
        (qFuncFromMat μ H₁ (xs k) (fun a ↦ K₂s *ᵥ xs k a) (fun a ↦ K₁s *ᵥ xs k a)) ∧
      IsLeast { r : ℝ | ∃ u' : Ω → m₁ → ℝ, (∀ j, MemLp (fun a ↦ u' a j) 2 μ) ∧
          r = qFuncFromMat μ H₂ (xs k) u' (fun a ↦ K₁s *ᵥ xs k a) }
        (qFuncFromMat μ H₂ (xs k) (fun a ↦ K₂s *ᵥ xs k a) (fun a ↦ K₁s *ᵥ xs k a)) := by
  intro H₁ H₂ x xs; obtain ⟨hE1, hE2, hG1, hG2⟩ := qEvalMat_eq_of_isCoupledGARE hstab.1
  have hxs := feedbackStateTraj_memLp A₁ A₂ B₁ C₁ C₂ hω K₁s K₂s x₀ k
  have hm1 := qMat1_qGain1_isLeast A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ hstab.1.1 P₂ hstab.1.2.2.1 hxs
  have hm2 := qMat2_qGain2_isLeast A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ hstab.1.1 hstab.1.2.1
    hstab.1.2.2.1 hxs
  dsimp only at hm1 hm2; rw [hG1, hG2] at hm1 hm2; refine ⟨?_, ?_, hm1, hm2⟩
  · rw [qFuncFromMat_def, qMat1_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C γ P₁ hω x₀ hu_na hv_na
      hu_lp hv_lp k, qFuncFromMat_feedback_eq, hE1]
  · rw [qFuncFromMat_def, qMat2_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C P₂ hω x₀ hu_na hv_na
      hu_lp hv_lp k, qFuncFromMat_feedback_eq, hE2]
/-- Infinite-horizon quadratic value formulas (`\eqref{J1*}`–`\eqref{J2*}`) under stabilization. -/
theorem tailPerfIndex_eq_of_isStabilizingCoupledGARE
    [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂] {Ω : Type*} [MeasurableSpace Ω]
    (hstab : Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁s P₂ K₂s)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) (k : ℕ) :
    let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
    let us := fun t a ↦ K₂s *ᵥ xs t a; let vs := fun t a ↦ K₁s *ᵥ xs t a
    tailPerfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs k = ∫ a, xs k a ⬝ᵥ (P₁ *ᵥ xs k a) ∂μ ∧
      tailPerfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs k = ∫ a, xs k a ⬝ᵥ (P₂ *ᵥ xs k a) ∂μ := by
  intro xs us vs
  have hxs_eq := feedbackStateTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
  have hxs_na := feedbackStateTraj_nonanticipative A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
  have hxs_lp := feedbackStateTraj_memLp A₁ A₂ B₁ C₁ C₂ hω K₁s K₂s x₀
  have hus_lp (t : ℕ) := memLp_mulVec_coord' K₂s (hxs_lp t)
  have hvs_lp (t : ℕ) := memLp_mulVec_coord' K₁s (hxs_lp t)
  obtain ⟨hE1, hE2, _, _⟩ := qEvalMat_eq_of_isCoupledGARE hstab.1
  have hr1 (t : ℕ) : stageCost1 μ C γ (xs t) (us t) (vs t) =
      ∫ a, xs t a ⬝ᵥ (P₁ *ᵥ xs t a) ∂μ - ∫ a, xs (t + 1) a ⬝ᵥ (P₁ *ᵥ xs (t + 1) a) ∂μ := by
    have hq := qMat1_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C γ P₁ hω x₀
      (isNoiseNonAnticipative_mulVec' K₂s hxs_na) (isNoiseNonAnticipative_mulVec' K₁s hxs_na)
      hus_lp hvs_lp t
    dsimp only at hq; rw [← hxs_eq, ← qFuncFromMat_def, qFuncFromMat_feedback_eq, hE1] at hq
    linarith
  have hr2 (t : ℕ) : stageCost2 μ C (xs t) (us t) (vs t) =
      ∫ a, xs t a ⬝ᵥ (P₂ *ᵥ xs t a) ∂μ - ∫ a, xs (t + 1) a ⬝ᵥ (P₂ *ᵥ xs (t + 1) a) ∂μ := by
    have hq := qMat2_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C P₂ hω x₀
      (isNoiseNonAnticipative_mulVec' K₂s hxs_na) (isNoiseNonAnticipative_mulVec' K₁s hxs_na)
      hus_lp hvs_lp t
    dsimp only at hq; rw [← hxs_eq, ← qFuncFromMat_def, qFuncFromMat_feedback_eq, hE2] at hq
    linarith
  have hadd (t : ℕ) : ∫ a, xs t a ⬝ᵥ ((P₁ + P₂) *ᵥ xs t a) ∂μ =
      ∫ a, xs t a ⬝ᵥ (P₁ *ᵥ xs t a) ∂μ + ∫ a, xs t a ⬝ᵥ (P₂ *ᵥ xs t a) ∂μ := by
    simpa only [Matrix.add_mulVec, dotProduct_add] using integral_add
      (integrable_quad_of_memLp (hxs_lp t) P₁) (integrable_quad_of_memLp (hxs_lp t) P₂)
  have hxs_tend := (Matrix.isASMS_iff_tendsto_integral hω _ _).mp hstab.2.2.2.2 x₀
  have hhas2 := hasSum_telescoping_of_tendsto_zero
    (fun t ↦ stageCost2 μ C (xs t) (us t) (vs t)) (fun t ↦ ∫ a, xs t a ⬝ᵥ (P₂ *ᵥ xs t a) ∂μ)
    (fun t ↦ stageCost2_nonneg _ _ _ _ _) hr2
    (tendsto_integral_dotProduct_mulVec_zero hxs_lp hxs_tend P₂) k
  have hhas12 := hasSum_telescoping_of_tendsto_zero
    (fun t ↦ stageCost1 μ C γ (xs t) (us t) (vs t) + stageCost2 μ C (xs t) (us t) (vs t))
    (fun t ↦ ∫ a, xs t a ⬝ᵥ ((P₁ + P₂) *ᵥ xs t a) ∂μ)
    (fun t ↦ by rw [stageCost1_add_stageCost2 C γ (hxs_lp t) (hus_lp t) (hvs_lp t)]
                exact mul_nonneg (sq_nonneg γ) (integral_nonneg fun _ ↦
                  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    (fun t ↦ by rw [hr1 t, hr2 t, hadd t, hadd (t + 1)]; ring)
    (tendsto_integral_dotProduct_mulVec_zero hxs_lp hxs_tend (P₁ + P₂)) k
  refine ⟨?_, ?_⟩
  · rw [tailPerfIndex1_def]; dsimp only; rw [← hxs_eq]
    exact (by simpa only [add_sub_cancel_right, hadd k] using hhas12.sub hhas2 : HasSum
      (fun t ↦ stageCost1 μ C γ (xs (k + t)) (us (k + t)) (vs (k + t)))
      (∫ a, xs k a ⬝ᵥ (P₁ *ᵥ xs k a) ∂μ)).tsum_eq
  · rw [tailPerfIndex2_def]; dsimp only; rw [← hxs_eq]; exact hhas2.tsum_eq
end CoupledGARE
end GreedyAndSaddleOptimality

end Papers.arxiv_2311_14992
