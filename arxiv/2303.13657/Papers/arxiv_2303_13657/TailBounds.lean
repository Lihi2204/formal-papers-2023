module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13657.Defs
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Truncation Tail Series, Almost-Sure Summability, and $L^1$ Error Bounds

This module formalizes sequence-space measurability, the truncation remainder decomposition, and
the three term-by-term $L^1$ tail estimates (`3_Main.tex`, Section 3.2, lines 117–172 and
Eqs. (13)–(15)) from the proof of Theorem 2 in Z. Wang, Y. Gao, S. Wang, M. M. Zavlanos,
A. Abate, and K. H. Johansson, *Policy Evaluation in Distributional LQR* (`arXiv:2303.13657v1`):

1. **Sequence-space measurability**:
   - `measurable_quadNoiseTerm_seq`, `measurable_linearStateTerm_seq`,
     `measurable_crossNoiseInnerSum_seq`, `measurable_crossNoiseTerm_seq`,
     `measurable_returnApproxPath_seq`, `measurable_returnExactPath_seq`,
     `measurable_returnTailPath_seq`.
2. **Shifted tail series and $\gamma^N$ factorization (`3_Main.tex`, lines 118–123)**:
   - `quadNoiseTail`, `linearStateTail`, `crossNoiseTail`, and `returnTailPath_eq_pow_mul`.
3. **Euclidean and $\ell^2$ spectral norm estimates**:
   - `norm_toLp_sq_eq_dotProduct`, `abs_dotProduct_mulVec_le`,
   - `abs_dotProduct_self_mulVec_le_opNorm`, `abs_dotProduct_self_mulVec_le_eigenvalues₀_zero`,
   - `l2_opNorm_pow_le`, `l2_opNorm_pow_le_of_le`,
   - `abs_dotProduct_mulVec_pow_le`, `norm_crossNoiseInnerSum_le`,
     `abs_dotProduct_crossNoiseInnerSum_le`, `sum_pow_sub_le_div`.
4. **Almost-sure summability and $L^1$ bounds (`3_Main.tex`, Eqs. (13), (14), (15))**:
   - `ae_summable_and_integral_abs_tsum_le`,
   - `integral_abs_quadNoiseTail_le` and
     `integral_abs_quadNoiseTail_le_eigenvalues₀_zero` (Eq. (13)),
   - `integral_abs_linearStateTail_le` (Eq. (14), both the tight $\rho_K^{N+1}$ bound and the
     uniform $(1 - \gamma \rho_K)^{-1}$ bound),
   - `integral_abs_dotProduct_crossNoiseInnerSum_le` and
     `integral_abs_crossNoiseTail_le` (Eq. (15)).
-/

public section

namespace Papers.arxiv_2303_13657

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 0. Sequence-Space Measurability of Return Terms -/

section SequenceMeasurability

private lemma measurable_dotProduct_mulVec_seq {ι : Type*} [MeasurableSpace ι]
    (P : Matrix n n ℝ) {f g : ι → n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w : ι ↦ f w ⬝ᵥ (P *ᵥ g w)) := by
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine (measurable_pi_apply i |>.comp hf).mul ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.mul (measurable_pi_apply j |>.comp hg)

/-- Measurability of `quadNoiseTerm P γ · k` on the sequence space
$\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_quadNoiseTerm_seq (P : Matrix n n ℝ) (γ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → n → ℝ ↦ quadNoiseTerm P γ w k) := by
  simp_rw [quadNoiseTerm_def]
  exact measurable_const.mul
    (measurable_dotProduct_mulVec_seq P (measurable_pi_apply k) (measurable_pi_apply k))

variable [DecidableEq n]

/-- Measurability of `linearStateTerm P A_K γ · x k` on $\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_linearStateTerm_seq (P A_K : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → n → ℝ ↦ linearStateTerm P A_K γ w x k) := by
  simp_rw [linearStateTerm_def]
  exact measurable_const.mul
    (measurable_dotProduct_mulVec_seq P (measurable_pi_apply k) measurable_const)

/-- Measurability of `crossNoiseInnerSum A_K · k` on $\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_crossNoiseInnerSum_seq (A_K : Matrix n n ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → n → ℝ ↦ crossNoiseInnerSum A_K w k) := by
  rw [measurable_pi_iff]
  intro i
  simp only [crossNoiseInnerSum_def, Finset.sum_apply, mulVec, dotProduct]
  refine Finset.measurable_sum (Finset.range k) fun τ _ ↦ ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply τ))

/-- Measurability of `crossNoiseTerm P A_K γ · k` on $\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_crossNoiseTerm_seq (P A_K : Matrix n n ℝ) (γ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → n → ℝ ↦ crossNoiseTerm P A_K γ w k) := by
  simp_rw [crossNoiseTerm_def]
  exact measurable_const.mul
    (measurable_dotProduct_mulVec_seq P (measurable_pi_apply k)
      (measurable_crossNoiseInnerSum_seq A_K k))

/-- Measurability of the finite-parameter return map $w \mapsto G^K_N(x; w)$ on the sequence space
$\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_returnApproxPath_seq (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Measurable (fun w : ℕ → n → ℝ ↦ returnApproxPath P A_K γ N w x) := by
  simp_rw [returnApproxPath_def]
  refine ((measurable_const.add ?_).add ?_).add ?_
  · exact Finset.measurable_sum (Finset.range N) fun k _ ↦ measurable_quadNoiseTerm_seq P γ k
  · exact measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun k _ ↦
        measurable_linearStateTerm_seq P A_K γ x k)
  · exact measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun k _ ↦
        measurable_crossNoiseTerm_seq P A_K γ k)

/-- Measurability of the exact return map $w \mapsto G^K(x; w)$ on the sequence space
$\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_returnExactPath_seq (P A_K : Matrix n n ℝ) (γ : ℝ) (x : n → ℝ) :
    Measurable (fun w : ℕ → n → ℝ ↦ returnExactPath P A_K γ w x) := by
  simp_rw [returnExactPath_def]
  refine ((measurable_const.add ?_).add ?_).add ?_
  · exact Measurable.tsum fun k ↦ measurable_quadNoiseTerm_seq P γ k
  · exact measurable_const.mul
      (Measurable.tsum fun k ↦ measurable_linearStateTerm_seq P A_K γ x k)
  · exact measurable_const.mul
      (Measurable.tsum fun k ↦ measurable_crossNoiseTerm_seq P A_K γ k)

/-- Measurability of the tail return map $w \mapsto Y_N(x; w)$ on the sequence space
$\mathbb{N} \to (n \to \mathbb{R})$. -/
theorem measurable_returnTailPath_seq (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Measurable (fun w : ℕ → n → ℝ ↦ returnTailPath P A_K γ N w x) := by
  simp_rw [returnTailPath_def]
  refine (Measurable.add ?_ ?_).add ?_
  · exact Measurable.tsum fun t ↦ measurable_quadNoiseTerm_seq P γ (t + N)
  · exact measurable_const.mul
      (Measurable.tsum fun t ↦ measurable_linearStateTerm_seq P A_K γ x (t + N))
  · exact measurable_const.mul
      (Measurable.tsum fun t ↦ measurable_crossNoiseTerm_seq P A_K γ (t + N))

end SequenceMeasurability

/-! ### 1. Shifted Tail Series and $\gamma^N$ Factorization (`3_Main.tex`, lines 118–123) -/

section TailShift

/-- Shifted quadratic disturbance tail series
$\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P w_{t+N}$ (`3_Main.tex`, line 121). -/
noncomputable def quadNoiseTail (P : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (N : ℕ) : ℝ :=
  ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ w (t + N)))

theorem quadNoiseTail_def (P : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (N : ℕ) :
    quadNoiseTail P γ w N = ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ w (t + N))) := by
  rfl

variable [DecidableEq n]

/-- Shifted state-disturbance cross tail series
$\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P A_K^{t+N+1} x$ (`3_Main.tex`, line 121). -/
noncomputable def linearStateTail (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ)
    (x : n → ℝ) (N : ℕ) : ℝ :=
  ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x)))

theorem linearStateTail_def (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ)
    (x : n → ℝ) (N : ℕ) :
    linearStateTail P A_K γ w x N =
      ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x))) := by
  rfl

/-- Shifted disturbance-disturbance cross tail series
$\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P \sum_{\tau=0}^{t+N-1} A_K^{t+N-\tau} w_\tau$
(`3_Main.tex`, line 122). -/
noncomputable def crossNoiseTail (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (N : ℕ) : ℝ :=
  ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w (t + N)))

theorem crossNoiseTail_def (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ) (N : ℕ) :
    crossNoiseTail P A_K γ w N =
      ∑' t : ℕ, γ ^ (t + 1) * (w (t + N) ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w (t + N))) := by
  rfl

/-- **Tail $\gamma^N$ factorization (`3_Main.tex`, lines 118–123)**:
The truncation remainder `returnTailPath P A_K γ N w x` factors as
$$Y_N = \gamma^N \left(\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P w_{t+N}
  + 2 \sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P A_K^{t+N+1} x
  + 2 \sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P
      \sum_{\tau=0}^{t+N-1} A_K^{t+N-\tau} w_\tau\right).$$ -/
theorem returnTailPath_eq_pow_mul (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    (w : ℕ → n → ℝ) (x : n → ℝ) :
    returnTailPath P A_K γ N w x =
      γ ^ N * (quadNoiseTail P γ w N +
        2 * linearStateTail P A_K γ w x N +
        2 * crossNoiseTail P A_K γ w N) := by
  have hpow : ∀ t : ℕ, γ ^ (t + N + 1) = γ ^ N * γ ^ (t + 1) := fun t ↦ by
    rw [show t + N + 1 = N + (t + 1) by omega, pow_add]
  have h1 : (∑' t : ℕ, quadNoiseTerm P γ w (t + N)) = γ ^ N * quadNoiseTail P γ w N := by
    rw [quadNoiseTail_def, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    simp only [quadNoiseTerm_def, hpow t, mul_assoc]
  have h2 : (∑' t : ℕ, linearStateTerm P A_K γ w x (t + N)) =
      γ ^ N * linearStateTail P A_K γ w x N := by
    rw [linearStateTail_def, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    simp only [linearStateTerm_def, hpow t, mul_assoc]
  have h3 : (∑' t : ℕ, crossNoiseTerm P A_K γ w (t + N)) =
      γ ^ N * crossNoiseTail P A_K γ w N := by
    rw [crossNoiseTail_def, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    simp only [crossNoiseTerm_def, hpow t, mul_assoc]
  rw [returnTailPath_def, h1, h2, h3]
  ring

end TailShift

/-! ### 2. Euclidean & Spectral Norm Bounds for Quadratic and Bilinear LQR Terms -/

section NormAndMomentBounds

/-- Euclidean norm squared of `WithLp.toLp 2 v` equals `v ⬝ᵥ v`. -/
theorem norm_toLp_sq_eq_dotProduct (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Measurability of the Euclidean norm `v ↦ ‖WithLp.toLp 2 v‖` on `n → ℝ`. -/
theorem measurable_norm_toLp : Measurable (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖) := by
  have heq : (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖) =
      fun v : n → ℝ ↦ Real.sqrt (v ⬝ᵥ v) := by
    ext v
    rw [← norm_toLp_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  refine Real.continuous_sqrt.measurable.comp ?_
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).mul (measurable_pi_apply i)

variable [DecidableEq n]

/-- Cauchy–Schwarz and $\ell^2$ operator norm bound for a bilinear form $v^T P u$:
$|v \cdot (P u)| \le \|P\|_2 \|v\|_2 \|u\|_2$. -/
theorem abs_dotProduct_mulVec_le (P : Matrix n n ℝ) (v u : n → ℝ) :
    |v ⬝ᵥ (P *ᵥ u)| ≤ ‖P‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
  have hinner : v ⬝ᵥ (P *ᵥ u) =
      ⟪WithLp.toLp 2 v, (EuclideanSpace.equiv n ℝ).symm (P *ᵥ u)⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]
  calc |⟪WithLp.toLp 2 v, (EuclideanSpace.equiv n ℝ).symm (P *ᵥ u)⟫_ℝ|
      ≤ ‖WithLp.toLp 2 v‖ * ‖(EuclideanSpace.equiv n ℝ).symm (P *ᵥ u)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖P‖ * ‖WithLp.toLp 2 u‖) :=
        mul_le_mul_of_nonneg_left (P.l2_opNorm_mulVec (WithLp.toLp 2 u)) (norm_nonneg _)
    _ = ‖P‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by ring

/-- Quadratic form bound in terms of the $\ell^2$ operator norm $\|P\|_2$:
$|v^T P v| \le \|P\|_2 (v^T v)$. -/
theorem abs_dotProduct_self_mulVec_le_opNorm (P : Matrix n n ℝ) (v : n → ℝ) :
    |v ⬝ᵥ (P *ᵥ v)| ≤ ‖P‖ * (v ⬝ᵥ v) := by
  rw [← norm_toLp_sq_eq_dotProduct, sq, ← mul_assoc]
  exact abs_dotProduct_mulVec_le P v v

/-- Quadratic form bound in terms of the maximum eigenvalue $\lambda_{\max}(P)$ for a
positive-semidefinite matrix $P$ (`3_Main.tex`, Eq. (13)):
$|v^T P v| \le \lambda_{\max}(P) (v^T v)$. -/
theorem abs_dotProduct_self_mulVec_le_eigenvalues₀_zero [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (v : n → ℝ) :
    |v ⬝ᵥ (P *ᵥ v)| ≤
      hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (v ⬝ᵥ v) := by
  rw [← hP.l2_opNorm_eq_eigenvalues₀_zero]
  exact abs_dotProduct_self_mulVec_le_opNorm P v

/-- Submultiplicativity of the $\ell^2$ operator norm for matrix powers:
$\|M^k\|_2 \le \|M\|_2^k$ for all $k \in \mathbb{N}$. -/
theorem l2_opNorm_pow_le (M : Matrix n n ℝ) : ∀ k : ℕ, ‖M ^ k‖ ≤ ‖M‖ ^ k
  | 0 => by simpa only [pow_zero] using l2_opNorm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (l2_opNorm_mul (M ^ k) M).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le M k) (norm_nonneg M))

/-- If $\|M\|_2 \le \rho$, then $\|M^k\|_2 \le \rho^k$ for all $k \in \mathbb{N}$. -/
theorem l2_opNorm_pow_le_of_le {M : Matrix n n ℝ} {ρ : ℝ} (hM : ‖M‖ ≤ ρ) (k : ℕ) :
    ‖M ^ k‖ ≤ ρ ^ k :=
  (l2_opNorm_pow_le M k).trans (pow_le_pow_left₀ (norm_nonneg M) hM k)

/-- Pointwise bound on the state-disturbance bilinear form (`3_Main.tex`, Eq. (14)):
$|w_k^T P A_K^{k+1} x| \le \|w_k\|_2 \|P\|_2 \rho_K^{k+1} \|x\|_2$ when $\|A_K\|_2 \le \rho_K$. -/
theorem abs_dotProduct_mulVec_pow_le (P A_K : Matrix n n ℝ) (x v : n → ℝ) (k : ℕ)
    {ρ_K : ℝ} (hρ : ‖A_K‖ ≤ ρ_K) :
    |v ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ x))| ≤
      ‖WithLp.toLp 2 v‖ * ‖P‖ * ρ_K ^ (k + 1) * ‖WithLp.toLp 2 x‖ := by
  have h1 := abs_dotProduct_mulVec_le P v ((A_K ^ (k + 1)) *ᵥ x)
  have h2 : ‖WithLp.toLp 2 ((A_K ^ (k + 1)) *ᵥ x)‖ ≤
      ρ_K ^ (k + 1) * ‖WithLp.toLp 2 x‖ := by
    calc ‖WithLp.toLp 2 ((A_K ^ (k + 1)) *ᵥ x)‖
        ≤ ‖A_K ^ (k + 1)‖ * ‖WithLp.toLp 2 x‖ :=
          (A_K ^ (k + 1)).l2_opNorm_mulVec (WithLp.toLp 2 x)
      _ ≤ ρ_K ^ (k + 1) * ‖WithLp.toLp 2 x‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_pow_le_of_le hρ (k + 1)) (norm_nonneg _)
  calc |v ⬝ᵥ (P *ᵥ ((A_K ^ (k + 1)) *ᵥ x))|
      ≤ ‖P‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 ((A_K ^ (k + 1)) *ᵥ x)‖ := h1
    _ ≤ ‖P‖ * ‖WithLp.toLp 2 v‖ * (ρ_K ^ (k + 1) * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖WithLp.toLp 2 v‖ * ‖P‖ * ρ_K ^ (k + 1) * ‖WithLp.toLp 2 x‖ := by ring

/-- Pointwise bound on the inner sum $\sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau$ (`3_Main.tex`,
Eq. (15)):
$\left\|\sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau\right\|_2
  \le \sum_{\tau=0}^{k-1} \rho_K^{k-\tau} \|w_\tau\|_2$. -/
theorem norm_crossNoiseInnerSum_le (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ)
    {ρ_K : ℝ} (hρ : ‖A_K‖ ≤ ρ_K) :
    ‖WithLp.toLp 2 (crossNoiseInnerSum A_K w k)‖ ≤
      ∑ τ ∈ Finset.range k, ρ_K ^ (k - τ) * ‖WithLp.toLp 2 (w τ)‖ := by
  rw [crossNoiseInnerSum_def]
  have hmap : WithLp.toLp 2 (∑ τ ∈ Finset.range k, (A_K ^ (k - τ)) *ᵥ w τ) =
      ∑ τ ∈ Finset.range k, WithLp.toLp 2 ((A_K ^ (k - τ)) *ᵥ w τ) := by
    ext i
    simp
  rw [hmap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
  calc ‖WithLp.toLp 2 ((A_K ^ (k - τ)) *ᵥ w τ)‖
      ≤ ‖A_K ^ (k - τ)‖ * ‖WithLp.toLp 2 (w τ)‖ :=
        (A_K ^ (k - τ)).l2_opNorm_mulVec (WithLp.toLp 2 (w τ))
    _ ≤ ρ_K ^ (k - τ) * ‖WithLp.toLp 2 (w τ)‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_pow_le_of_le hρ (k - τ)) (norm_nonneg _)

/-- Pointwise bound on the disturbance-disturbance cross bilinear form (`3_Main.tex`, Eq. (15)):
$\left|w_k^T P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau\right|
  \le \|P\|_2 \sum_{\tau=0}^{k-1} \rho_K^{k-\tau} \|w_k\|_2 \|w_\tau\|_2$. -/
theorem abs_dotProduct_crossNoiseInnerSum_le (P A_K : Matrix n n ℝ)
    (w : ℕ → n → ℝ) (k : ℕ) {ρ_K : ℝ} (hρ : ‖A_K‖ ≤ ρ_K) :
    |w k ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w k)| ≤
      ‖P‖ * ∑ τ ∈ Finset.range k,
        ρ_K ^ (k - τ) * (‖WithLp.toLp 2 (w k)‖ * ‖WithLp.toLp 2 (w τ)‖) := by
  calc |w k ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K w k)|
      ≤ ‖P‖ * ‖WithLp.toLp 2 (w k)‖ *
          ‖WithLp.toLp 2 (crossNoiseInnerSum A_K w k)‖ :=
        abs_dotProduct_mulVec_le P (w k) (crossNoiseInnerSum A_K w k)
    _ ≤ ‖P‖ * ‖WithLp.toLp 2 (w k)‖ *
          (∑ τ ∈ Finset.range k, ρ_K ^ (k - τ) * ‖WithLp.toLp 2 (w τ)‖) :=
        mul_le_mul_of_nonneg_left (norm_crossNoiseInnerSum_le A_K w k hρ)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖P‖ * ∑ τ ∈ Finset.range k,
          ρ_K ^ (k - τ) * (‖WithLp.toLp 2 (w k)‖ * ‖WithLp.toLp 2 (w τ)‖) := by
        rw [mul_assoc, Finset.mul_sum]
        refine congrArg (‖P‖ * ·) (Finset.sum_congr rfl fun τ _ ↦ by ring)

/-- Geometric partial sum inequality used in Eq. (15) (`3_Main.tex`, line 164):
for $0 \le \rho < 1$ and every $k \in \mathbb{N}$,
$\sum_{\tau=0}^{k-1} \rho^{k-\tau} \le \frac{\rho}{1 - \rho}$. -/
theorem sum_pow_sub_le_div {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ k : ℕ, (∑ τ ∈ Finset.range k, ρ ^ (k - τ)) ≤ ρ / (1 - ρ)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hρ0 (sub_nonneg.mpr hρ1.le)
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have hfactor : (∑ τ ∈ Finset.range k, ρ ^ (k + 1 - τ)) =
        ρ * ∑ τ ∈ Finset.range k, ρ ^ (k - τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hlt : τ < k := Finset.mem_range.mp hτ
      rw [show k + 1 - τ = (k - τ) + 1 by omega, pow_succ']
    rw [hfactor]
    have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hstep := mul_le_mul_of_nonneg_left (sum_pow_sub_le_div hρ0 hρ1 k) hρ0
    calc ρ * (∑ τ ∈ Finset.range k, ρ ^ (k - τ)) + ρ
        ≤ ρ * (ρ / (1 - ρ)) + ρ := by linarith
      _ = ρ / (1 - ρ) := by
          field_simp [hpos.ne']
          ring

/-! ### 3. Series Summability and $L^1$ Tail Bounds (Eqs. (13), (14), (15)) -/

/-- General $L^1$ series helper: if `F : ℕ → Ω → ℝ` consists of integrable terms whose $L^1$ norms
have a summable majorant `b : ℕ → ℝ`, then `F` is almost everywhere absolutely summable,
`∑' k, F k ω` is integrable, and `∫ ω, |∑' k, F k ω| ∂μ ≤ ∑' k, b k`. -/
theorem ae_summable_and_integral_abs_tsum_le {F : ℕ → Ω → ℝ} {b : ℕ → ℝ} {μ : Measure Ω}
    (hF_int : ∀ k, Integrable (F k) μ)
    (hF_le : ∀ k, (∫ ω, |F k ω| ∂μ) ≤ b k)
    (hb_sum : Summable b) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ |F k ω|)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ F k ω)) ∧
      Integrable (fun ω ↦ ∑' k, F k ω) μ ∧
      (∫ ω, |∑' k, F k ω| ∂μ) ≤ ∑' k, b k := by
  have hnorm_nonneg : ∀ k, 0 ≤ ∫ ω, ‖F k ω‖ ∂μ :=
    fun k ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  have hnorm_le : ∀ k, (∫ ω, ‖F k ω‖ ∂μ) ≤ b k := by
    intro k
    simpa only [Real.norm_eq_abs] using hF_le k
  have hF_sum : Summable (fun k ↦ ∫ ω, ‖F k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le hnorm_nonneg hnorm_le hb_sum
  have hF_abs_sum : Summable (fun k ↦ ∫ ω, |F k ω| ∂μ) := by
    simpa only [Real.norm_eq_abs] using hF_sum
  have hmeas_ofReal : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal |F k ω|) μ :=
    fun k ↦ (hF_int k).abs.aemeasurable.ennreal_ofReal
  have hlint_lt : (∫⁻ ω, (∑' k, ENNReal.ofReal |F k ω|) ∂μ) < ⊤ := by
    rw [lintegral_tsum hmeas_ofReal]
    have heq : (fun k ↦ ∫⁻ ω, ENNReal.ofReal |F k ω| ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ ω, |F k ω| ∂μ) :=
      funext fun k ↦
        (ofReal_integral_eq_lintegral_ofReal (hF_int k).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) hF_abs_sum]
    exact ENNReal.ofReal_lt_top
  have hae_abs : ∀ᵐ ω ∂μ, Summable (fun k ↦ |F k ω|) := by
    refine (ae_lt_top' (AEMeasurable.tsum hmeas_ofReal) hlint_lt.ne).mono fun ω hω ↦ ?_
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hω.ne
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ F k ω) :=
    hae_abs.mono fun ω hω ↦ hω.of_abs
  have hint_abs : Integrable (fun ω ↦ ∑' k, |F k ω|) μ := by
    refine ⟨AEMeasurable.aestronglyMeasurable
      (AEMeasurable.tsum fun k ↦ (hF_int k).abs.1.aemeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
    filter_upwards [hae_abs] with ω hω
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hω]
  have hint_F : Integrable (fun ω ↦ ∑' k, F k ω) μ := by
    refine hint_abs.mono'
      (AEMeasurable.aestronglyMeasurable (AEMeasurable.tsum fun k ↦ (hF_int k).1.aemeasurable)) ?_
    filter_upwards [hae_abs] with ω hω
    rw [Real.norm_eq_abs]
    exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hω)
  have hint_eq : (∫ ω, (∑' k, |F k ω|) ∂μ) = ∑' k, ∫ ω, |F k ω| ∂μ :=
    (integral_tsum_of_summable_integral_norm
      (fun k ↦ (hF_int k).abs)
      (by simpa only [Real.norm_eq_abs, abs_abs] using hF_sum)).symm
  have hbound : (∫ ω, |∑' k, F k ω| ∂μ) ≤ ∑' k, b k := by
    calc (∫ ω, |∑' k, F k ω| ∂μ)
        ≤ ∫ ω, (∑' k, |F k ω|) ∂μ := by
          refine integral_mono_ae hint_F.abs hint_abs ?_
          filter_upwards [hae_abs] with ω hω
          exact Real.norm_eq_abs _ ▸
            norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hω)
      _ = ∑' k, ∫ ω, |F k ω| ∂μ := hint_eq
      _ ≤ ∑' k, b k :=
          Summable.tsum_le_tsum hF_le hF_abs_sum hb_sum
  exact ⟨hae_abs, hae_sum, hint_F, hbound⟩

private lemma summable_geometric_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    Summable (fun t : ℕ ↦ r ^ (t + 1) * c) ∧
      (∑' t : ℕ, r ^ (t + 1) * c) = c * (r / (1 - r)) := by
  have hgeom : Summable (fun t : ℕ ↦ r ^ t) := summable_geometric_of_lt_one hr0 hr1
  have h1 : (fun t : ℕ ↦ r ^ (t + 1) * c) = (fun t : ℕ ↦ (c * r) * r ^ t) := by
    ext t; rw [pow_succ]; ring
  rw [h1]
  refine ⟨hgeom.mul_left (c * r), ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  ring

/-- **First tail bound (`3_Main.tex`, Eq. (13))**:
If $\mathbb{E}[w_k^T w_k] \le \sigma_0^2$ for all $k \in \mathbb{N}$ and $\gamma \in [0, 1)$, then
`quadNoiseTail` is almost everywhere absolutely summable, integrable, and satisfies
$$\mathbb{E}\left|\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P w_{t+N}\right|
  \le \sum_{t=0}^\infty \gamma^{t+1} \mathbb{E}|w_{t+N}^T P w_{t+N}|
  \le \|P\|_2 \sigma_0^2 \frac{\gamma}{1 - \gamma}.$$ -/
theorem integral_abs_quadNoiseTail_le (P : Matrix n n ℝ) {γ σ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2) (N : ℕ) :
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦ |γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ w (t + N) ω))|)) ∧
      (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦ γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ w (t + N) ω)))) ∧
      Integrable (fun ω ↦ quadNoiseTail P γ (fun k ↦ w k ω) N) μ ∧
      (∫ ω, |quadNoiseTail P γ (fun k ↦ w k ω) N| ∂μ) ≤
        ‖P‖ * σ₀ ^ 2 * (γ / (1 - γ)) := by
  set F : ℕ → Ω → ℝ := fun t ω ↦ γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ w (t + N) ω))
  have hF_meas : ∀ t, Measurable (F t) := fun t ↦ by
    have heq : F t = (fun seq ↦ quadNoiseTerm P γ seq t) ∘ (fun ω k ↦ w (k + N) ω) := by
      ext ω; simp only [F, Function.comp_apply, quadNoiseTerm_def]
    rw [heq]
    exact (measurable_quadNoiseTerm_seq P γ t).comp
      (measurable_pi_iff.mpr fun k ↦ hw_meas (k + N))
  have hF_int : ∀ t, Integrable (F t) μ := by
    intro t
    refine ((hw_sq_int (t + N)).const_mul (γ ^ (t + 1) * ‖P‖)).mono'
      (hF_meas t).aestronglyMeasurable ?_
    filter_upwards with ω
    change |F t ω| ≤ γ ^ (t + 1) * ‖P‖ * (w (t + N) ω ⬝ᵥ w (t + N) ω)
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_self_mulVec_le_opNorm P (w (t + N) ω))
      (pow_nonneg hγ0 _)
  have hF_le : ∀ t, (∫ ω, |F t ω| ∂μ) ≤ γ ^ (t + 1) * (‖P‖ * σ₀ ^ 2) := by
    intro t
    calc (∫ ω, |F t ω| ∂μ)
        ≤ ∫ ω, γ ^ (t + 1) * (‖P‖ * (w (t + N) ω ⬝ᵥ w (t + N) ω)) ∂μ := by
          refine integral_mono_ae (hF_int t).abs
            (((hw_sq_int (t + N)).const_mul ‖P‖).const_mul (γ ^ (t + 1))) ?_
          filter_upwards with ω
          dsimp [F]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
          exact mul_le_mul_of_nonneg_left (abs_dotProduct_self_mulVec_le_opNorm P (w (t + N) ω))
            (pow_nonneg hγ0 _)
      _ = γ ^ (t + 1) * (‖P‖ * ∫ ω, w (t + N) ω ⬝ᵥ w (t + N) ω ∂μ) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ γ ^ (t + 1) * (‖P‖ * σ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hw_sq_le (t + N)) (norm_nonneg P))
            (pow_nonneg hγ0 _)
  obtain ⟨hsum_b, htsum_b⟩ := summable_geometric_shift hγ0 hγ1 (‖P‖ * σ₀ ^ 2)
  obtain ⟨h1, h2, h3, h4⟩ := ae_summable_and_integral_abs_tsum_le hF_int hF_le hsum_b
  rw [htsum_b] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- **First tail bound in terms of $\lambda_{\max}(P)$ (`3_Main.tex`, Eq. (13))**:
For a positive-semidefinite matrix $P$ on a nonempty state index type `n`,
$\|P\|_2 = \lambda_{\max}(P)$, yielding Eq. (13) verbatim. -/
theorem integral_abs_quadNoiseTail_le_eigenvalues₀_zero [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {γ σ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2) (N : ℕ) :
    (∫ ω, |quadNoiseTail P γ (fun k ↦ w k ω) N| ∂μ) ≤
      hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * σ₀ ^ 2 * (γ / (1 - γ)) := by
  rw [← hP.l2_opNorm_eq_eigenvalues₀_zero]
  exact (integral_abs_quadNoiseTail_le P hγ0 hγ1 hw_meas hw_sq_int hw_sq_le N).2.2.2

/-- **Second tail bound (`3_Main.tex`, Eq. (14))**:
If $\mathbb{E}[\|w_k\|_2] \le \mu_0$ for all $k \in \mathbb{N}$, $\|A_K\|_2 \le \rho_K < 1$, and
$\gamma \in [0, 1)$, then `linearStateTail` is almost everywhere absolutely summable, integrable,
and satisfies both the sharper $\rho_K^{N+1}$-weighted bound and Eq. (14):
$$2 \mathbb{E}\left|\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P A_K^{t+N+1} x\right|
  \le 2 \mu_0 \|P\|_2 \|x\|_2 \frac{\gamma \rho_K^{N+1}}{1 - \gamma \rho_K}
  \le 2 \mu_0 \|P\|_2 \|x\|_2 \frac{\gamma}{1 - \gamma \rho_K}.$$ -/
theorem integral_abs_linearStateTail_le (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K μ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦
        |γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x)))|)) ∧
      (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦
        γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x))))) ∧
      Integrable (fun ω ↦ linearStateTail P A_K γ (fun k ↦ w k ω) x N) μ ∧
      2 * (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) ≤
        2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ * ρ_K ^ (N + 1) / (1 - γ * ρ_K)) ∧
      2 * (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) ≤
        2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ / (1 - γ * ρ_K)) := by
  have hρ0 : 0 ≤ ρ_K := (norm_nonneg _).trans hρ
  set F : ℕ → Ω → ℝ :=
    fun t ω ↦ γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x)))
  have hF_meas : ∀ t, Measurable (F t) := fun t ↦ by
    have heq : F t =
        (fun seq ↦ linearStateTerm P A_K γ seq ((A_K ^ N) *ᵥ x) t) ∘
          (fun ω k ↦ w (k + N) ω) := by
      ext ω
      simp only [F, Function.comp_apply, linearStateTerm_def, mulVec_mulVec, ← pow_add,
        show t + 1 + N = t + N + 1 by omega]
    rw [heq]
    exact (measurable_linearStateTerm_seq P A_K γ ((A_K ^ N) *ᵥ x) t).comp
      (measurable_pi_iff.mpr fun k ↦ hw_meas (k + N))
  have hF_int : ∀ t, Integrable (F t) μ := by
    intro t
    refine ((hw_norm_int (t + N)).const_mul
      (γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖))).mono'
      (hF_meas t).aestronglyMeasurable ?_
    filter_upwards with ω
    change |F t ω| ≤
      γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) *
        ‖WithLp.toLp 2 (w (t + N) ω)‖
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    calc γ ^ (t + 1) * |w (t + N) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x))|
        ≤ γ ^ (t + 1) *
            (‖WithLp.toLp 2 (w (t + N) ω)‖ * ‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) :=
          mul_le_mul_of_nonneg_left
            (abs_dotProduct_mulVec_pow_le P A_K x (w (t + N) ω) (t + N) hρ)
            (pow_nonneg hγ0 _)
      _ = γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) *
            ‖WithLp.toLp 2 (w (t + N) ω)‖ := by ring
  set c : ℝ := μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ * ρ_K ^ (N + 1))
  have hF_le : ∀ t, (∫ ω, |F t ω| ∂μ) ≤ (γ * ρ_K) ^ t * c := by
    intro t
    calc (∫ ω, |F t ω| ∂μ)
        ≤ ∫ ω, γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) *
            ‖WithLp.toLp 2 (w (t + N) ω)‖ ∂μ := by
          refine integral_mono_ae (hF_int t).abs
            ((hw_norm_int (t + N)).const_mul _) ?_
          filter_upwards with ω
          dsimp [F]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
          calc γ ^ (t + 1) * |w (t + N) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + N + 1)) *ᵥ x))|
              ≤ γ ^ (t + 1) *
                  (‖WithLp.toLp 2 (w (t + N) ω)‖ * ‖P‖ *
                    ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) :=
                mul_le_mul_of_nonneg_left
                  (abs_dotProduct_mulVec_pow_le P A_K x (w (t + N) ω) (t + N) hρ)
                  (pow_nonneg hγ0 _)
            _ = γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) *
                  ‖WithLp.toLp 2 (w (t + N) ω)‖ := by ring
      _ = γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) *
            ∫ ω, ‖WithLp.toLp 2 (w (t + N) ω)‖ ∂μ :=
          integral_const_mul _ _
      _ ≤ γ ^ (t + 1) * (‖P‖ * ρ_K ^ (t + N + 1) * ‖WithLp.toLp 2 x‖) * μ₀ :=
          mul_le_mul_of_nonneg_left (hw_norm_le (t + N))
            (mul_nonneg (pow_nonneg hγ0 _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)) (norm_nonneg _)))
      _ = (γ * ρ_K) ^ t * c := by
          dsimp [c]
          rw [mul_pow, show t + N + 1 = t + (N + 1) by omega, pow_add, pow_succ]
          ring
  have hγρ0 : 0 ≤ γ * ρ_K := mul_nonneg hγ0 hρ0
  have hγρ1 : γ * ρ_K < 1 := by
    calc γ * ρ_K ≤ γ * 1 := mul_le_mul_of_nonneg_left hρ1.le hγ0
      _ < 1 := by linarith
  have hsum_b : Summable (fun t : ℕ ↦ (γ * ρ_K) ^ t * c) :=
    (summable_geometric_of_lt_one hγρ0 hγρ1).mul_right c
  have htsum_b : (∑' t : ℕ, (γ * ρ_K) ^ t * c) =
      μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ * ρ_K ^ (N + 1) / (1 - γ * ρ_K)) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγρ0 hγρ1]
    dsimp [c]
    ring
  obtain ⟨h1, h2, h3, h4⟩ := ae_summable_and_integral_abs_tsum_le hF_int hF_le hsum_b
  rw [htsum_b] at h4
  change (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) ≤
    μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ * ρ_K ^ (N + 1) / (1 - γ * ρ_K)) at h4
  have hsharp : 2 * (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) ≤
      2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ * ρ_K ^ (N + 1) / (1 - γ * ρ_K)) := by
    linarith
  have hcoarse : 2 * (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) ≤
      2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ / (1 - γ * ρ_K)) := by
    refine hsharp.trans ?_
    have hpow_le : ρ_K ^ (N + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hdiv_le : γ * ρ_K ^ (N + 1) / (1 - γ * ρ_K) ≤ γ / (1 - γ * ρ_K) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hγ0 hpow_le) (sub_nonneg.mpr hγρ1.le)
    exact mul_le_mul_of_nonneg_left hdiv_le
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hμ₀) (norm_nonneg _)) (norm_nonneg _))
  exact ⟨h1, h2, h3, hsharp, hcoarse⟩

/-- **Single-step $L^1$ bound for the disturbance-disturbance cross term (`3_Main.tex`, Eq. (15))**:
When $w$ is an independent disturbance sequence (`iIndepFun w μ`) with
$\mathbb{E}[\|w_k\|_2] \le \mu_0$ and $\|A_K\|_2 \le \rho_K < 1$,
$$\mathbb{E}\left|w_k^T P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau\right|
  \le \mu_0^2 \|P\|_2 \sum_{\tau=0}^{k-1} \rho_K^{k-\tau}
  \le \mu_0^2 \|P\|_2 \frac{\rho_K}{1 - \rho_K}.$$ -/
theorem integral_abs_dotProduct_crossNoiseInnerSum_le (P A_K : Matrix n n ℝ)
    {ρ_K μ₀ : ℝ} (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1) (hμ₀ : 0 ≤ μ₀)
    {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (k : ℕ) :
    Integrable (fun ω ↦ w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)) μ ∧
      (∫ ω, |w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)| ∂μ) ≤
        μ₀ ^ 2 * ‖P‖ * (ρ_K / (1 - ρ_K)) := by
  have hρ0 : 0 ≤ ρ_K := (norm_nonneg _).trans hρ
  have hprod_int : ∀ τ ∈ Finset.range k,
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖) μ := by
    intro τ hτ
    have hne : k ≠ τ := Nat.ne_of_gt (Finset.mem_range.mp hτ)
    have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖)
        (fun ω ↦ ‖WithLp.toLp 2 (w τ ω)‖) μ :=
      (hindep.indepFun hne).comp measurable_norm_toLp measurable_norm_toLp
    exact hind.integrable_mul (hw_norm_int k) (hw_norm_int τ)
  have hprod_le : ∀ τ ∈ Finset.range k,
      (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖ ∂μ) ≤ μ₀ ^ 2 := by
    intro τ hτ
    have hne : k ≠ τ := Nat.ne_of_gt (Finset.mem_range.mp hτ)
    have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖)
        (fun ω ↦ ‖WithLp.toLp 2 (w τ ω)‖) μ :=
      (hindep.indepFun hne).comp measurable_norm_toLp measurable_norm_toLp
    rw [hind.integral_fun_mul_eq_mul_integral (hw_norm_int k).1 (hw_norm_int τ).1, sq]
    exact mul_le_mul (hw_norm_le k) (hw_norm_le τ)
      (integral_nonneg fun _ ↦ norm_nonneg _) hμ₀
  have hmaj_int : Integrable (fun ω ↦ ‖P‖ * ∑ τ ∈ Finset.range k,
      ρ_K ^ (k - τ) * (‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖)) μ :=
    (integrable_finsetSum (Finset.range k) fun τ hτ ↦
      (hprod_int τ hτ).const_mul _).const_mul ‖P‖
  have hcross_meas :
      Measurable (fun ω ↦ w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)) := by
    have h := (measurable_crossNoiseTerm_seq P A_K 1 k).comp (measurable_pi_iff.mpr hw_meas)
    convert h using 1
    ext ω
    simp [crossNoiseTerm_def]
  have hcross_int :
      Integrable (fun ω ↦ w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)) μ := by
    refine hmaj_int.mono' hcross_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_dotProduct_crossNoiseInnerSum_le P A_K (fun j ↦ w j ω) k hρ
  refine ⟨hcross_int, ?_⟩
  calc (∫ ω, |w k ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) k)| ∂μ)
      ≤ ∫ ω, ‖P‖ * ∑ τ ∈ Finset.range k,
          ρ_K ^ (k - τ) * (‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖) ∂μ := by
        refine integral_mono_ae hcross_int.abs hmaj_int ?_
        filter_upwards with ω
        exact abs_dotProduct_crossNoiseInnerSum_le P A_K (fun j ↦ w j ω) k hρ
    _ = ‖P‖ * ∑ τ ∈ Finset.range k,
          ρ_K ^ (k - τ) * (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ * ‖WithLp.toLp 2 (w τ ω)‖ ∂μ) := by
        rw [integral_const_mul,
          integral_finsetSum (Finset.range k) fun τ hτ ↦ (hprod_int τ hτ).const_mul _]
        refine congrArg (‖P‖ * ·) (Finset.sum_congr rfl fun τ _ ↦ integral_const_mul _ _)
    _ ≤ ‖P‖ * ∑ τ ∈ Finset.range k, ρ_K ^ (k - τ) * μ₀ ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun τ hτ ↦
            mul_le_mul_of_nonneg_left (hprod_le τ hτ) (pow_nonneg hρ0 _))
          (norm_nonneg P)
    _ = μ₀ ^ 2 * ‖P‖ * ∑ τ ∈ Finset.range k, ρ_K ^ (k - τ) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ μ₀ ^ 2 * ‖P‖ * (ρ_K / (1 - ρ_K)) :=
        mul_le_mul_of_nonneg_left (sum_pow_sub_le_div hρ0 hρ1 k)
          (mul_nonneg (sq_nonneg μ₀) (norm_nonneg P))

/-- **Third tail bound (`3_Main.tex`, Eq. (15))**:
When $w$ is an independent disturbance sequence (`iIndepFun w μ`) with
$\mathbb{E}[\|w_k\|_2] \le \mu_0$, $\|A_K\|_2 \le \rho_K < 1$, and $\gamma \in [0, 1)$,
`crossNoiseTail` is almost everywhere absolutely summable, integrable, and satisfies Eq. (15):
$$2 \mathbb{E}\left|\sum_{t=0}^\infty \gamma^{t+1} w_{t+N}^T P
    \sum_{\tau=0}^{t+N-1} A_K^{t+N-\tau} w_\tau\right|
  \le 2 \mu_0^2 \|P\|_2 \frac{\gamma \rho_K}{(1 - \gamma)(1 - \rho_K)}.$$ -/
theorem integral_abs_crossNoiseTail_le (P A_K : Matrix n n ℝ) {γ ρ_K μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦
        |γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) (t + N)))|)) ∧
      (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦
        γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) (t + N))))) ∧
      Integrable (fun ω ↦ crossNoiseTail P A_K γ (fun k ↦ w k ω) N) μ ∧
      2 * (∫ ω, |crossNoiseTail P A_K γ (fun k ↦ w k ω) N| ∂μ) ≤
        2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K))) := by
  set F : ℕ → Ω → ℝ := fun t ω ↦
    γ ^ (t + 1) * (w (t + N) ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) (t + N)))
  have hF_step : ∀ t, Integrable (F t) μ ∧
      (∫ ω, |F t ω| ∂μ) ≤ γ ^ (t + 1) * (μ₀ ^ 2 * ‖P‖ * (ρ_K / (1 - ρ_K))) := by
    intro t
    obtain ⟨hint, hle⟩ := integral_abs_dotProduct_crossNoiseInnerSum_le P A_K hρ hρ1 hμ₀
      hw_meas hindep hw_norm_int hw_norm_le (t + N)
    refine ⟨hint.const_mul (γ ^ (t + 1)), ?_⟩
    have hrew : (fun ω ↦ |F t ω|) = fun ω ↦
        γ ^ (t + 1) * |w (t + N) ω ⬝ᵥ (P *ᵥ crossNoiseInnerSum A_K (fun j ↦ w j ω) (t + N))| := by
      ext ω; dsimp [F]; rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hγ0 _)
  obtain ⟨hsum_b, htsum_b⟩ :=
    summable_geometric_shift hγ0 hγ1 (μ₀ ^ 2 * ‖P‖ * (ρ_K / (1 - ρ_K)))
  obtain ⟨h1, h2, h3, h4⟩ :=
    ae_summable_and_integral_abs_tsum_le (fun t ↦ (hF_step t).1) (fun t ↦ (hF_step t).2) hsum_b
  rw [htsum_b] at h4
  have h5 : 2 * (∫ ω, |crossNoiseTail P A_K γ (fun k ↦ w k ω) N| ∂μ) ≤
      2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K))) := by
    calc 2 * (∫ ω, |crossNoiseTail P A_K γ (fun k ↦ w k ω) N| ∂μ)
        ≤ 2 * (μ₀ ^ 2 * ‖P‖ * (ρ_K / (1 - ρ_K)) * (γ / (1 - γ))) :=
          mul_le_mul_of_nonneg_left h4 zero_le_two
      _ = 2 * μ₀ ^ 2 * ‖P‖ * ((ρ_K / (1 - ρ_K)) * (γ / (1 - γ))) := by ring
      _ = 2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K))) := by
          rw [div_mul_div_comm, mul_comm ρ_K γ, mul_comm (1 - ρ_K) (1 - γ)]
  exact ⟨h1, h2, h3, h5⟩

end NormAndMomentBounds

end Papers.arxiv_2303_13657
