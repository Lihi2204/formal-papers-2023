module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v3), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06137.Vectorization
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Consistency and Asymptotic Normality of Half-Vectorized Regression Estimators

Formalization of Appendix C (Theorem 4, Theorem 5, Remark 2, `draft_arXiv.tex:1445-1560`) of
`arXiv:2307.06137v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Population Gram & Hessian (Remark 2)**: `popDesignGram`, `popHessian`, `popHessian_posDef`,
  `popHessian_zero_one_eq_blockDiagonal`, `popHessian_zero_one_posDef_iff`,
  `popHessian_zero_one_isUnit_det_iff`, and the genuine-domain Gaussian log-map counterexample
  `errata_remark2_hessian_blocks_counterexample`.
- **Consistency (Theorem 4)**: `errata_thm3_consist_counterexample` refuting the
  literal unidentifiable statement, together with sharp repairs `thm_consist_ae` and
  `thm_consist_inProb`.
- **Asymptotic normality (Theorem 5)**: `covMatrix_mCriterionGrad_eq`,
  `thm_asymnorm`, and `thm_asymnorm_secondMoment`.
- **Joint non-vacuity**: `exists_joint_consist_and_asymnorm_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace Ring Topology

namespace Papers.arxiv_2307_06137

private lemma abs_ofLp_le_norm {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) (i : ι) :
    |z.ofLp i| ≤ ‖z‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i

private lemma euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ≤ ∑ i : ι, |u.ofLp i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma integral_ofLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ ι} (hf : Integrable f μ) (i : ι) :
    (∫ ω, f ω ∂μ).ofLp i = ∫ ω, (f ω).ofLp i ∂μ := by
  simpa [EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

private lemma continuous_ofLp_coord {ι : Type*} (i : ι) :
    Continuous (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ ↦ ℝ))

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (u v : ι → ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hu : ∀ j, |u j| ≤ B₁) (hv : ∀ k, |v k| ≤ B₂) :
    |u ⬝ᵥ M *ᵥ v| ≤ (∑ j, ∑ k, |M j k|) * B₁ * B₂ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ j, ∑ k, u j * (M j k * v k)|
      ≤ ∑ j, ∑ k, |M j k| * (|u j| * |v k|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
              simp only [abs_mul]; exact le_of_eq (by ring)
    _ ≤ ∑ j, ∑ k, |M j k| * (B₁ * B₂) := Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum
          fun k _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul (hu j) (hv k) (abs_nonneg _) hB₁)
            (abs_nonneg _)
    _ = (∑ j, ∑ k, |M j k|) * B₁ * B₂ := by simp only [← Finset.sum_mul]; ring

private lemma abs_residual_le {d₁ d₂ : ℕ}
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂))
    (j : freeAugIdx d₂) :
    |y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * θ.ofLp (i, j)| ≤
      ‖y‖ + (Fintype.card (freeAugIdx d₁) : ℝ) * ‖θ‖ * ‖x‖ := by
  refine (abs_sub _ _).trans (add_le_add (abs_ofLp_le_norm y j) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : freeAugIdx d₁, |x.ofLp i * θ.ofLp (i, j)|
      ≤ ∑ _ : freeAugIdx d₁, ‖x‖ * ‖θ‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_ofLp_le_norm x i)
            (abs_ofLp_le_norm θ (i, j)) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card (freeAugIdx d₁) : ℝ) * ‖θ‖ * ‖x‖ := by simp; ring

private lemma aestronglyMeasurable_of_aemeasurable_pair {d₁ d₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ) :
    AEStronglyMeasurable zX μ ∧ AEStronglyMeasurable zY μ :=
  ⟨(measurable_fst.comp_aemeasurable hm).aestronglyMeasurable,
    (measurable_snd.comp_aemeasurable hm).aestronglyMeasurable⟩

private lemma integrable_ofLp_mul_ofLp {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι₁] [Fintype ι₂]
    {f : Ω → EuclideanSpace ℝ ι₁} {g : Ω → EuclideanSpace ℝ ι₂}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) (hgb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C)
    (i : ι₁) (j : ι₂) : Integrable (fun ω ↦ (f ω).ofLp i * (g ω).ofLp j) μ := by
  refine Integrable.of_bound (((continuous_ofLp_coord i).comp_aestronglyMeasurable hf).mul
    ((continuous_ofLp_coord j).comp_aestronglyMeasurable hg)) (max C 0 * max C 0) ?_
  filter_upwards [hfb, hgb] with ω h1 h2
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((abs_ofLp_le_norm (f ω) i).trans (h1.trans (le_max_left _ _)))
    ((abs_ofLp_le_norm (g ω) j).trans (h2.trans (le_max_left _ _)))
    (abs_nonneg _) (le_max_right _ _)

private lemma integrable_coord_prod_of_bdd {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C) :
    (∀ i j : freeAugIdx d₁, Integrable (fun ω ↦ (zX ω).ofLp i * (zX ω).ofLp j) μ) ∧
      (∀ (i : freeAugIdx d₁) (j : freeAugIdx d₂),
        Integrable (fun ω ↦ (zX ω).ofLp i * (zY ω).ofLp j) μ) :=
  let ⟨hmX, hmY⟩ := aestronglyMeasurable_of_aemeasurable_pair hm
  ⟨fun i j ↦ integrable_ofLp_mul_ofLp hmX hmX (hbdd.mono fun _ h ↦ h.1)
      (hbdd.mono fun _ h ↦ h.1) i j,
    fun i j ↦ integrable_ofLp_mul_ofLp hmX hmY (hbdd.mono fun _ h ↦ h.1)
      (hbdd.mono fun _ h ↦ h.2) i j⟩

private lemma integrable_coord_mul_residual {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C)
    (i₁ : freeAugIdx d₁) (k : freeAugIdx d₂) :
    Integrable (fun ω ↦ (zX ω).ofLp i₁ *
      ((zY ω).ofLp k - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, k))) μ := by
  have ⟨hXX, hXY⟩ := integrable_coord_prod_of_bdd hm hbdd
  have heq : (fun ω ↦ (zX ω).ofLp i₁ *
      ((zY ω).ofLp k - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, k))) =
      fun ω ↦ (zX ω).ofLp i₁ * (zY ω).ofLp k -
        ∑ j : freeAugIdx d₁, θ₀.ofLp (j, k) * ((zX ω).ofLp i₁ * (zX ω).ofLp j) := by
    funext ω; simp only [mul_sub, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [heq]
  exact (hXY i₁ k).sub (integrable_finsetSum Finset.univ fun j _ ↦ (hXX i₁ j).const_mul _)

private lemma toEuclideanCLM_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ∑ a : ι, ∑ b : ι, |A a b| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun u ↦ ?_
  have hrow (a : ι) :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A u).ofLp a‖ ≤ (∑ b : ι, |A a b|) * ‖u‖ := by
    rw [Real.norm_eq_abs, Matrix.ofLp_toEuclideanCLM]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : ι, |A a b * u.ofLp b|
        ≤ ∑ b : ι, |A a b| * ‖u‖ := Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_ofLp_le_norm u b) (abs_nonneg _)
      _ = (∑ b : ι, |A a b|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖
      ≤ ∑ a : ι, |(Matrix.toEuclideanCLM (𝕜 := ℝ) A u).ofLp a| := euclidean_norm_le_sum_abs _
    _ ≤ ∑ a : ι, (∑ b : ι, |A a b|) * ‖u‖ := Finset.sum_le_sum fun a _ ↦ hrow a
    _ = (∑ a : ι, ∑ b : ι, |A a b|) * ‖u‖ := (Finset.sum_mul _ _ _).symm

/-! ### 1. Population Design Gram Matrix, Hessian, and Remark 2 -/

section PopulationHessian

/-- Population design Gram matrix $\mathbb{E}[\mathrm{vech}^*(X_0)\mathrm{vech}^*(X_0)^\top]$. -/
@[nolint defsWithUnderscore]
def popDesignGram {d₁ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)) (μ : Measure Ω) :
    Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (zX 0 ω).ofLp i * (zX 0 ω).ofLp j ∂μ

/-- Definitional unfolding of `popDesignGram`. -/
theorem popDesignGram_def {d₁ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)) (μ : Measure Ω) :
    popDesignGram zX μ = Matrix.of fun i j ↦ ∫ ω, (zX 0 ω).ofLp i * (zX 0 ω).ofLp j ∂μ := by
  rfl

@[simp]
theorem popDesignGram_apply {d₁ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)) (μ : Measure Ω) (i j : freeAugIdx d₁) :
    popDesignGram zX μ i j = ∫ ω, (zX 0 ω).ofLp i * (zX 0 ω).ofLp j ∂μ := by
  rfl

theorem popDesignGram_isSymm {d₁ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)) (μ : Measure Ω) :
    (popDesignGram zX μ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, popDesignGram_apply, mul_comm]

/-- Population Hessian $V_{\theta_0} = 2 (G_X \otimes M_{2*})$ of the expected M-estimation
criterion. -/
@[nolint defsWithUnderscore]
def popHessian {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) :
    Matrix (freeAugIdx d₁ × freeAugIdx d₂) (freeAugIdx d₁ × freeAugIdx d₂) ℝ :=
  2 • (G_X ⊗ₖ refInnerMatrix m₂Star S₂Star)

/-- Definitional unfolding of `popHessian`. -/
theorem popHessian_def {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) :
    popHessian m₂Star S₂Star G_X = 2 • (G_X ⊗ₖ refInnerMatrix m₂Star S₂Star) := by
  rfl

@[simp]
theorem popHessian_apply {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ)
    (a b : freeAugIdx d₁ × freeAugIdx d₂) :
    popHessian m₂Star S₂Star G_X a b =
      2 * (G_X a.1 b.1 * refInnerMatrix m₂Star S₂Star a.2 b.2) := by
  rw [popHessian_def, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.kronecker_apply]

/-- Positive definiteness of `popHessian` when both `S₂Star` and `G_X` are positive definite. -/
theorem popHessian_posDef {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.PosDef)
    {G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ} (hGX : G_X.PosDef) :
    (popHessian m₂Star S₂Star G_X).PosDef := by
  rw [popHessian_def, ← Nat.cast_smul_eq_nsmul ℝ 2]
  exact (hGX.kronecker (refInnerMatrix_posDef m₂Star hS₂)).smul zero_lt_two

/-- Sharp Remark 2 identity at $(m_{2*}, \Sigma_{2*}) = (0, I_{d_2})$: `popHessian 0 1 G_X` is
block-diagonal with diagonal blocks `2 • G_X` on mean and diagonal coordinates and `4 • G_X` on
strictly subdiagonal covariance coordinates. -/
theorem popHessian_zero_one_eq_blockDiagonal {d₁ d₂ : ℕ}
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) :
    popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X =
      Matrix.blockDiagonal fun idx₂ : freeAugIdx d₂ ↦ (2 * offDiagWeight idx₂) • G_X := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [popHessian_apply, refInnerMatrix_zero_one_eq_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
  split_ifs with h
  · subst h; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  · simp

/-- Mean-coordinate diagonal block of `popHessian 0 1 G_X` equals `(2 : ℝ) • G_X`. -/
theorem popHessian_zero_one_block_zero_col {d₁ d₂ : ℕ}
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) (r : Fin d₂) (i₁ i₂ : freeAugIdx d₁) :
    popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X
      (i₁, ⟨(r, 0), Nat.zero_le _⟩) (i₂, ⟨(r, 0), Nat.zero_le _⟩) = 2 * G_X i₁ i₂ := by
  rw [popHessian_zero_one_eq_blockDiagonal]; simp

/-- Covariance-diagonal block of `popHessian 0 1 G_X` equals `(2 : ℝ) • G_X`. -/
theorem popHessian_zero_one_block_diag {d₁ d₂ : ℕ}
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) (r : Fin d₂) (i₁ i₂ : freeAugIdx d₁) :
    popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X
      (i₁, ⟨(r, r.succ), le_rfl⟩) (i₂, ⟨(r, r.succ), le_rfl⟩) = 2 * G_X i₁ i₂ := by
  rw [popHessian_zero_one_eq_blockDiagonal]; simp

/-- Strictly subdiagonal covariance block of `popHessian 0 1 G_X` equals `(4 : ℝ) • G_X`. -/
theorem popHessian_zero_one_block_subdiag {d₁ d₂ : ℕ}
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) {r j : Fin d₂} (hj : j.1 < r.1)
    (i₁ i₂ : freeAugIdx d₁) :
    popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X
      (i₁, ⟨(r, j.succ), Nat.succ_le_succ hj.le⟩)
      (i₂, ⟨(r, j.succ), Nat.succ_le_succ hj.le⟩) = 4 * G_X i₁ i₂ := by
  rw [popHessian_apply, refInnerMatrix_zero_one_eq_diagonal]
  simp [offDiagWeight_subdiag hj]; ring

/-- Sharp Remark 2 equivalence for positive definiteness when $d_2 \ge 1$. -/
theorem popHessian_zero_one_posDef_iff {d₁ d₂ : ℕ} [NeZero d₂]
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) :
    (popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X).PosDef ↔
      G_X.PosDef := by
  refine ⟨fun hV ↦ ?_, popHessian_posDef 0 Matrix.PosDef.one⟩
  let idx₀ : freeAugIdx d₂ := ⟨(⟨0, NeZero.pos d₂⟩, 0), Nat.zero_le _⟩
  have hsym : G_X.IsHermitian := by
    ext i j
    have hVeq := congrFun (congrFun hV.isHermitian.eq (j, idx₀)) (i, idx₀)
    have h1 := popHessian_zero_one_block_zero_col G_X ⟨0, NeZero.pos d₂⟩ j i
    have h2 := popHessian_zero_one_block_zero_col G_X ⟨0, NeZero.pos d₂⟩ i j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hVeq ⊢; linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  let u : freeAugIdx d₁ × freeAugIdx d₂ → ℝ := fun p ↦ if p.2 = idx₀ then x p.1 else 0
  have hu : u ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨(i, idx₀), by simpa [u] using hi⟩
  have hpos := hV.dotProduct_mulVec_pos hu
  have hquad : star u ⬝ᵥ popHessian (0 : EuclideanSpace ℝ (Fin d₂))
      (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X *ᵥ u = 2 * (star x ⬝ᵥ G_X *ᵥ x) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [popHessian_zero_one_eq_blockDiagonal, Finset.sum_comm,
      Finset.sum_eq_single idx₀ (fun j₁ _ hj₁ ↦ by simp [u, hj₁]) (by simp)]
    simp only [u, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single idx₀ (fun j₂ _ hj₂ ↦ by simp [hj₂]) (by simp)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp [idx₀]; ring
  linarith

/-- Sharp Remark 2 equivalence for nonsingularity (`IsUnit det`) when $d_2 \ge 1$. -/
theorem popHessian_zero_one_isUnit_det_iff {d₁ d₂ : ℕ} [NeZero d₂]
    (G_X : Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ) :
    IsUnit (popHessian (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) G_X).det ↔
      IsUnit G_X.det := by
  rw [popHessian_zero_one_eq_blockDiagonal, Matrix.det_blockDiagonal]
  simp only [Matrix.det_smul, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, mul_ne_zero_iff]
  have hpow_ne (idx : freeAugIdx d₂) :
      (2 * offDiagWeight idx) ^ Fintype.card (freeAugIdx d₁) ≠ 0 :=
    pow_ne_zero _ (by rw [offDiagWeight_def]; split_ifs <;> norm_num)
  exact ⟨fun h ↦ (h ⟨(⟨0, NeZero.pos d₂⟩, 0), Nat.zero_le _⟩).2, fun h idx ↦ ⟨hpow_ne idx, h⟩⟩

private def logCounterBaseMeas : Measure (Bool × Bool) := uniformOn Set.univ

private lemma isProbabilityMeasure_logCounterBaseMeas : IsProbabilityMeasure logCounterBaseMeas :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨(true, true), Set.mem_univ _⟩

private def logCounterMeas : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ ↦ logCounterBaseMeas

private lemma isProbabilityMeasure_logCounterMeas : IsProbabilityMeasure logCounterMeas := by
  have : IsProbabilityMeasure logCounterBaseMeas := isProbabilityMeasure_logCounterBaseMeas
  change IsProbabilityMeasure (Measure.infinitePi fun _ ↦ logCounterBaseMeas)
  infer_instance

private def logCounterMean (b : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if b.1 then (1 : ℝ) else -1

private def logCounterCov (b : Bool × Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  (if b.2 then (9 / 4 : ℝ) else 1 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma gaussianTransportMat_one_logCounterCov (b : Bool × Bool) :
    gaussianTransportMat (1 : Matrix (Fin 1) (Fin 1) ℝ) (logCounterCov b) =
      (if b.2 then (3 / 2 : ℝ) else 1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [gaussianTransportMat_def]
  let c : ℝ := if b.2 then 3 / 2 else 1 / 2
  let A : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hc_nn : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hc_nn)
  have hmul : A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * A = logCounterCov b := by
    rw [Matrix.mul_one, smul_mul_smul_comm, mul_one]
    congr 1; dsimp [c, logCounterCov]; split_ifs <;> norm_num
  have h1sp : IsStrictlyPositive (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.PosDef.one.isStrictlyPositive
  exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul hmul h1sp hA_nonneg).symm

private def logCounterXiBase (b : Bool × Bool) : XiSpace 1 :=
  gaussianLogMap 0 1 (logCounterMean b) (logCounterCov b)

private def logCounterVecBase (b : Bool × Bool) : EuclideanSpace ℝ (freeAugIdx 1) :=
  WithLp.toLp 2 (vechStar (xiToAugMat (logCounterXiBase b)))

private def logCounterXi (k : ℕ) (ω : ℕ → Bool × Bool) : XiSpace 1 := logCounterXiBase (ω k)

private def logCounterVec (k : ℕ) (ω : ℕ → Bool × Bool) : EuclideanSpace ℝ (freeAugIdx 1) :=
  logCounterVecBase (ω k)

private lemma logCounterVecBase_apply (b : Bool × Bool) (idx : freeAugIdx 1) :
    (logCounterVecBase b).ofLp idx =
      if idx.1.2.1 = 0 then (if b.1 then (1 : ℝ) else -1)
      else (if b.2 then (1 / 2 : ℝ) else -(1 / 2)) := by
  rcases idx with ⟨⟨p, q⟩, hq⟩
  rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
  · fin_cases p; simp [logCounterVecBase, logCounterXiBase, logCounterMean]
  · rw [logCounterVecBase, WithLp.ofLp_toLp, vechStar_apply, xiToAugMat_succ_col]
    fin_cases p; fin_cases j
    simp only [logCounterXiBase, gaussianLogMap_V, gaussianTransportMat_one_logCounterCov,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    cases b.2 <;> norm_num

private lemma logCounterVec_norm_le (k : ℕ) (ω : ℕ → Bool × Bool) : ‖logCounterVec k ω‖ ≤ 2 := by
  have hsq : ∑ idx : freeAugIdx 1, ‖(logCounterVec k ω).ofLp idx‖ ^ 2 ≤ 2 ^ 2 := by
    calc ∑ idx : freeAugIdx 1, ‖(logCounterVec k ω).ofLp idx‖ ^ 2
        ≤ ∑ _ : freeAugIdx 1, (1 : ℝ) := Finset.sum_le_sum fun idx _ ↦ by
            change ‖(logCounterVecBase (ω k)).ofLp idx‖ ^ 2 ≤ 1
            rw [logCounterVecBase_apply]; split_ifs <;> norm_num
      _ = (Fintype.card (freeAugIdx 1) : ℝ) := by simp
      _ ≤ 2 ^ 2 := by rw [card_freeAugIdx]; norm_num
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma integral_logCounterBaseMeas (f : Bool × Bool → ℝ) :
    ∫ b, f b ∂logCounterBaseMeas = (∑ b : Bool × Bool, f b) / 4 := by
  rw [logCounterBaseMeas, ← Finset.coe_univ, Finset.integral_uniformOn_finset]
  simp [Fintype.card_prod]; ring

private lemma logCounterVec_integral_zero : ∫ ω, logCounterVec 0 ω ∂logCounterMeas = 0 := by
  have : IsProbabilityMeasure logCounterBaseMeas := isProbabilityMeasure_logCounterBaseMeas
  have : IsProbabilityMeasure logCounterMeas := isProbabilityMeasure_logCounterMeas
  have hmeas : Measurable (logCounterVec 0) :=
    (Measurable.of_discrete (f := logCounterVecBase)).comp (measurable_pi_apply 0)
  have hint : Integrable (logCounterVec 0) logCounterMeas := Integrable.of_bound
    hmeas.aestronglyMeasurable 2 (.of_forall fun ω ↦ logCounterVec_norm_le 0 ω)
  ext idx
  rw [integral_ofLp hint idx, PiLp.zero_apply]
  let g : Bool × Bool → ℝ := fun b ↦
    if idx.1.2.1 = 0 then (if b.1 then (1 : ℝ) else -1) else (if b.2 then 1 / 2 else -(1 / 2))
  have hcomp : (fun ω : ℕ → Bool × Bool ↦ (logCounterVec 0 ω).ofLp idx) = fun ω ↦ g (ω 0) := by
    funext ω; exact logCounterVecBase_apply (ω 0) idx
  rw [hcomp, ← integral_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  change ∫ b, g b ∂((Measure.infinitePi fun _ ↦ logCounterBaseMeas).map fun ω ↦ ω 0) = 0
  rw [Measure.infinitePi_map_eval (fun _ ↦ logCounterBaseMeas) 0, integral_logCounterBaseMeas,
    Fintype.sum_prod_type]
  by_cases h0 : idx.1.2.1 = 0 <;> simp [g, h0]

private lemma popDesignGram_logCounterVec_apply (i j : freeAugIdx 1) :
    popDesignGram logCounterVec logCounterMeas i j =
      if i = j then (if i.1.2.1 = 0 then (1 : ℝ) else 1 / 4) else 0 := by
  have : IsProbabilityMeasure logCounterBaseMeas := isProbabilityMeasure_logCounterBaseMeas
  rw [popDesignGram_apply]
  let φ : Bool × Bool → ℝ := fun b ↦ (logCounterVecBase b).ofLp i * (logCounterVecBase b).ofLp j
  have hcomp : (fun ω : ℕ → Bool × Bool ↦
      (logCounterVec 0 ω).ofLp i * (logCounterVec 0 ω).ofLp j) = fun ω ↦ φ (ω 0) := rfl
  rw [hcomp, ← integral_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  change ∫ b, φ b ∂((Measure.infinitePi fun _ ↦ logCounterBaseMeas).map fun ω ↦ ω 0) = _
  rw [Measure.infinitePi_map_eval (fun _ ↦ logCounterBaseMeas) 0, integral_logCounterBaseMeas,
    Fintype.sum_prod_type]
  rcases i with ⟨⟨p₁, q₁⟩, hq₁⟩; rcases j with ⟨⟨p₂, q₂⟩, hq₂⟩
  fin_cases p₁; fin_cases q₁ <;> fin_cases p₂ <;> fin_cases q₂ <;>
    · simp only [φ, logCounterVecBase_apply, Fintype.sum_bool]; norm_num

private lemma popDesignGram_logCounterVec_posDef :
    (popDesignGram logCounterVec logCounterMeas).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (popDesignGram_isSymm _ _)) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ popDesignGram logCounterVec logCounterMeas *ᵥ x =
      ∑ i : freeAugIdx 1, (if i.1.2.1 = 0 then (1 : ℝ) else 1 / 4) * x i ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, popDesignGram_logCounterVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsq_pos : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
  have hterm_pos : 0 < (if i₀.1.2.1 = 0 then (1 : ℝ) else 1 / 4) * x i₀ ^ 2 := by
    split_ifs <;> positivity
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if i.1.2.1 = 0 then (1 : ℝ) else 1 / 4) * x i ^ 2 :=
    fun i _ ↦ by split_ifs <;> positivity
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnn (Finset.mem_univ i₀))

/-- Genuine-domain Remark 2 discrepancy counterexample: on an i.i.d. bounded sequence supported on
`gaussianLogMap 0 1 m S` with `S.PosDef`, `(popDesignGram zX μ).PosDef` holds yet
`popHessian 0 1 G_X ≠ blockDiagonal (fun _ ↦ G_X)` at both `d₂ = 1` (factor `2`) and `d₂ = 2`
(subdiagonal block `⟨(1, 1), _⟩` equals `4 • G_X`). -/
theorem errata_remark2_hessian_blocks_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → XiSpace 1) (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1)),
      (∀ k ω, zX k ω = WithLp.toLp 2 (vechStar (xiToAugMat (X k ω)))) ∧
      (∀ k ω, ∃ (m : EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin 1) (Fin 1) ℝ),
        S.PosDef ∧ X k ω = gaussianLogMap 0 1 m S) ∧
      iIndepFun zX μ ∧ (∀ k, IdentDistrib (zX k) (zX 0) μ μ) ∧
      (∃ C : ℝ, ∀ k ω, ‖zX k ω‖ ≤ C) ∧ (∫ ω, zX 0 ω ∂μ = 0) ∧ (popDesignGram zX μ).PosDef ∧
      popHessian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (popDesignGram zX μ) ≠
        Matrix.blockDiagonal (fun _ : freeAugIdx 1 ↦ popDesignGram zX μ) ∧
      popHessian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (popDesignGram zX μ) ≠
        Matrix.blockDiagonal (fun _ : freeAugIdx 2 ↦ popDesignGram zX μ) ∧
      (∀ i₁ i₂ : freeAugIdx 1,
        popHessian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (popDesignGram zX μ) (i₁, ⟨(1, 1), by decide⟩) (i₂, ⟨(1, 1), by decide⟩) =
          (4 : ℝ) * popDesignGram zX μ i₁ i₂) := by
  have : IsProbabilityMeasure logCounterBaseMeas := isProbabilityMeasure_logCounterBaseMeas
  have hprob := isProbabilityMeasure_logCounterMeas
  have hind : iIndepFun logCounterVec logCounterMeas :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ logCounterBaseMeas)).comp
      (fun _ ↦ logCounterVecBase) (fun _ ↦ Measurable.of_discrete)
  have hident (k : ℕ) : IdentDistrib (logCounterVec k) (logCounterVec 0) logCounterMeas
      logCounterMeas :=
    (logCounterBaseMeas.identDistrib_eval_infinitePi k 0).comp
      (Measurable.of_discrete : Measurable logCounterVecBase)
  let idxA : freeAugIdx 1 := ⟨(0, 0), by decide⟩
  have hG_A : popDesignGram logCounterVec logCounterMeas idxA idxA = 1 := by
    rw [popDesignGram_logCounterVec_apply]; simp [idxA]
  have hne₁ : popHessian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (popDesignGram logCounterVec logCounterMeas) ≠ Matrix.blockDiagonal
        (fun _ : freeAugIdx 1 ↦ popDesignGram logCounterVec logCounterMeas) := by
    intro h
    have heq := congrFun (congrFun h (idxA, idxA)) (idxA, idxA)
    have hL := popHessian_zero_one_block_zero_col (popDesignGram logCounterVec logCounterMeas)
      (0 : Fin 1) idxA idxA
    simp only [Matrix.blockDiagonal_apply, ↓reduceIte, hG_A] at heq hL; linarith
  let idxSub : freeAugIdx 2 := ⟨(1, (0 : Fin 2).succ), by decide⟩
  have hsub (i₁ i₂ : freeAugIdx 1) :
      popHessian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (popDesignGram logCounterVec logCounterMeas) (i₁, idxSub) (i₂, idxSub) =
        4 * popDesignGram logCounterVec logCounterMeas i₁ i₂ :=
    popHessian_zero_one_block_subdiag (popDesignGram logCounterVec logCounterMeas)
      (show (0 : Fin 2).1 < (1 : Fin 2).1 by decide) i₁ i₂
  have hne₂ : popHessian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (popDesignGram logCounterVec logCounterMeas) ≠ Matrix.blockDiagonal
        (fun _ : freeAugIdx 2 ↦ popDesignGram logCounterVec logCounterMeas) := by
    intro h
    have heq := congrFun (congrFun h (idxA, idxSub)) (idxA, idxSub)
    have hL := hsub idxA idxA
    simp only [Matrix.blockDiagonal_apply, ↓reduceIte, hG_A] at heq hL; linarith
  exact ⟨ℕ → Bool × Bool, inferInstance, logCounterMeas, hprob, logCounterXi, logCounterVec,
    fun _ _ ↦ rfl, fun k ω ↦ ⟨logCounterMean (ω k), logCounterCov (ω k),
      Matrix.PosDef.one.smul (by cases (ω k).2 <;> norm_num), rfl⟩,
    hind, hident, ⟨2, logCounterVec_norm_le⟩, logCounterVec_integral_zero,
    popDesignGram_logCounterVec_posDef, hne₁, hne₂, hsub⟩

end PopulationHessian

/-! ### 2. Theorem 4 Counterexample and Sharp Repairs -/

section Consistency

/-- Counterexample refuting the literal consistency claim when design identifiability
`(popDesignGram zX μ).PosDef` is omitted: even with `S₂Star = 1` positive definite, `Θ₀` compact,
`θ₀ ∈ interior Θ₀`, bounded support `{0}`, i.i.d. observations, and exact empirical minimization,
a constant nonzero minimizer `θ_hat n ω = θ₁` (`‖θ₁‖ = 1`) fails to converge to `θ₀ = 0` almost
surely and in probability. -/
theorem errata_thm3_consist_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (m₂Star : EuclideanSpace ℝ (Fin 1)) (S₂Star : Matrix (Fin 1) (Fin 1) ℝ)
      (Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)))
      (θ₀ : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1))
      (zX zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1))
      (θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)),
      S₂Star.PosDef ∧ IsCompact Θ₀ ∧ θ₀ ∈ interior Θ₀ ∧
      iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ) ∧
      (∀ k ω, (zX k ω, zY k ω) ∈ ({0} : Set _) ∧ ‖zX k ω‖ ≤ 0 ∧ ‖zY k ω‖ ≤ 0) ∧
      (∀ (i₁ i₂ : freeAugIdx 1),
        ∫ ω, (zX 0 ω).ofLp i₁ *
          ((zY 0 ω).ofLp i₂ - ∑ j, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0) ∧
      (∀ n, AEMeasurable (θ_hat n) μ) ∧
      (∀ n ω, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp) ∧
      (∀ ω n, dist (θ_hat n ω) θ₀ = 1) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀)) ∧
      ¬ (∀ ε > 0, Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) := by
  let idx₀ : freeAugIdx 1 × freeAugIdx 1 := (⟨(0, 0), Nat.zero_le _⟩, ⟨(0, 0), Nat.zero_le _⟩)
  let θ₁ : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1) := WithLp.toLp 2 (Pi.single idx₀ 1)
  have hθ₁_norm : ‖θ₁‖ = 1 := by simp [θ₁]
  let Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)) := Metric.closedBall 0 1
  let μ : Measure Unit := Measure.dirac ()
  let zX : ℕ → Unit → EuclideanSpace ℝ (freeAugIdx 1) := fun _ _ ↦ 0
  let zY : ℕ → Unit → EuclideanSpace ℝ (freeAugIdx 1) := fun _ _ ↦ 0
  let θ_hat : ℕ → Unit → EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1) := fun _ _ ↦ θ₁
  have hind : iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : ∀ i ∈ S, (0, 0) ∈ sets i
    · have hL : (⋂ i ∈ S, (fun ω ↦ (zX i ω, zY i ω)) ⁻¹' sets i) = Set.univ := by
        ext ω; simpa [zX, zY] using h0
      have hR (i : ℕ) (hi : i ∈ S) : (fun ω ↦ (zX i ω, zY i ω)) ⁻¹' sets i = Set.univ := by
        ext ω; simpa [zX, zY] using h0 i hi
      rw [hL, measure_univ, Finset.prod_congr rfl fun i hi ↦ by rw [hR i hi, measure_univ],
        Finset.prod_const_one]
    · push Not at h0; obtain ⟨i₀, hi₀, hi₀_mem⟩ := h0
      have hsub : (⋂ i ∈ S, (fun ω ↦ (zX i ω, zY i ω)) ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hi₀_mem (h i₀ hi₀)
      have h0' : μ ((fun ω ↦ (zX i₀ ω, zY i₀ ω)) ⁻¹' sets i₀) = 0 := by
        have : (fun ω ↦ (zX i₀ ω, zY i₀ ω)) ⁻¹' sets i₀ = ∅ := by ext ω; simp [zX, zY, hi₀_mem]
        rw [this, measure_empty]
      rw [hsub, measure_empty, Finset.prod_eq_zero hi₀ h0']
  have hm0 (θ : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)) : mCriterion
      (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) θ.ofLp 0 0 = 0 := by
    simp [mCriterion_eq_dotProduct_mulVec]
  have hdist : ∀ ω n, dist (θ_hat n ω) 0 = 1 := fun _ _ ↦ by
    simpa [θ_hat, dist_zero_right] using hθ₁_norm
  let z₀ : EuclideanSpace ℝ (freeAugIdx 1) × EuclideanSpace ℝ (freeAugIdx 1) := (0, 0)
  refine ⟨Unit, inferInstance, μ, inferInstance, 0, 1, Θ₀, 0, zX, zY, θ_hat,
    Matrix.PosDef.one, isCompact_closedBall 0 1,
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one),
    hind, fun _ ↦ IdentDistrib.refl (aemeasurable_const : AEMeasurable (fun _ : Unit ↦ z₀) μ),
    fun _ _ ↦ ⟨rfl, by simp [zX], by simp [zY]⟩, fun _ _ ↦ by simp [zX],
    fun _ ↦ aemeasurable_const, fun n ω ↦ ⟨?_, fun θ _ ↦ ?_⟩, hdist, ?_, ?_⟩
  · simp [Θ₀, θ_hat, Metric.mem_closedBall, dist_zero_right, hθ₁_norm]
  · simp [zX, zY, hm0]
  · intro hae; obtain ⟨ω, hω⟩ := hae.exists
    have h1 := hω.dist (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ _)))
    simp_rw [hdist ω, dist_self] at h1
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)
  · intro hprob; have h := hprob (1 / 2) (by norm_num)
    have hset (n : ℕ) : {ω : Unit | (1 / 2 : ℝ) ≤ ‖θ_hat n ω - 0‖} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_zero, θ_hat, hθ₁_norm]
      norm_num
    simp_rw [hset, probReal_univ] at h
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h)

private lemma mCriterion_sub_mCriterion_eq {d₁ d₂ : ℕ}
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.IsSymm) (θ₁ θ₂ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    mCriterion m₂Star S₂Star θ₁.ofLp x.ofLp y.ofLp -
        mCriterion m₂Star S₂Star θ₂.ofLp x.ofLp y.ofLp =
      (fun j ↦ -∑ i : freeAugIdx d₁, x.ofLp i * (θ₁.ofLp (i, j) - θ₂.ofLp (i, j))) ⬝ᵥ
        (refInnerMatrix m₂Star S₂Star) *ᵥ
        (fun j ↦
          2 * y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * (θ₁.ofLp (i, j) + θ₂.ofLp (i, j))) := by
  let M := refInnerMatrix m₂Star S₂Star
  let r₁ : freeAugIdx d₂ → ℝ := fun j ↦ y.ofLp j - ∑ i, x.ofLp i * θ₁.ofLp (i, j)
  let r₂ : freeAugIdx d₂ → ℝ := fun j ↦ y.ofLp j - ∑ i, x.ofLp i * θ₂.ofLp (i, j)
  have hsub : r₁ - r₂ = fun j ↦ -∑ i, x.ofLp i * (θ₁.ofLp (i, j) - θ₂.ofLp (i, j)) := by
    funext j; simp only [Pi.sub_apply, r₁, r₂, mul_sub, Finset.sum_sub_distrib]; ring
  have hadd : r₁ + r₂ =
      fun j ↦ 2 * y.ofLp j - ∑ i, x.ofLp i * (θ₁.ofLp (i, j) + θ₂.ofLp (i, j)) := by
    funext j; simp only [Pi.add_apply, r₁, r₂, mul_add, Finset.sum_add_distrib]; ring
  have hcross : r₁ ⬝ᵥ M *ᵥ r₂ = r₂ ⬝ᵥ M *ᵥ r₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (refInnerMatrix_isSymm m₂Star hS₂).eq, dotProduct_comm]
  rw [mCriterion_eq_dotProduct_mulVec, mCriterion_eq_dotProduct_mulVec, ← hsub, ← hadd]
  change r₁ ⬝ᵥ M *ᵥ r₁ - r₂ ⬝ᵥ M *ᵥ r₂ = (r₁ - r₂) ⬝ᵥ M *ᵥ (r₁ + r₂)
  rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct, hcross]; ring

private lemma mCriterion_abs_sub_le {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.IsSymm)
    {R : ℝ} {θ₁ θ₂ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    (hθ₁ : ‖θ₁‖ ≤ R) (hθ₂ : ‖θ₂‖ ≤ R)
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    |mCriterion m₂Star S₂Star θ₁.ofLp x.ofLp y.ofLp -
        mCriterion m₂Star S₂Star θ₂.ofLp x.ofLp y.ofLp| ≤
      (2 * (∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, |refInnerMatrix m₂Star S₂Star j k|) *
        (Fintype.card (freeAugIdx d₁) : ℝ) * ‖x‖ *
        (‖y‖ + (Fintype.card (freeAugIdx d₁) : ℝ) * R * ‖x‖)) * dist θ₁ θ₂ := by
  rw [mCriterion_sub_mCriterion_eq m₂Star hS₂]
  let N₁ : ℝ := (Fintype.card (freeAugIdx d₁) : ℝ)
  have hu (j : freeAugIdx d₂) :
      |-∑ i : freeAugIdx d₁, x.ofLp i * (θ₁.ofLp (i, j) - θ₂.ofLp (i, j))| ≤
        N₁ * ‖x‖ * dist θ₁ θ₂ := by
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : freeAugIdx d₁, |x.ofLp i * (θ₁.ofLp (i, j) - θ₂.ofLp (i, j))|
        ≤ ∑ _ : freeAugIdx d₁, ‖x‖ * dist θ₁ θ₂ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, dist_eq_norm]
            exact mul_le_mul (abs_ofLp_le_norm x i) (abs_ofLp_le_norm (θ₁ - θ₂) (i, j))
              (abs_nonneg _) (norm_nonneg _)
      _ = N₁ * ‖x‖ * dist θ₁ θ₂ := by simp [N₁, mul_assoc]
  have hv (k : freeAugIdx d₂) :
      |2 * y.ofLp k - ∑ i : freeAugIdx d₁, x.ofLp i * (θ₁.ofLp (i, k) + θ₂.ofLp (i, k))| ≤
        2 * (‖y‖ + N₁ * R * ‖x‖) := by
    have hsum : |∑ i : freeAugIdx d₁, x.ofLp i * (θ₁.ofLp (i, k) + θ₂.ofLp (i, k))| ≤
        2 * N₁ * R * ‖x‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : freeAugIdx d₁, |x.ofLp i * (θ₁.ofLp (i, k) + θ₂.ofLp (i, k))|
          ≤ ∑ _ : freeAugIdx d₁, ‖x‖ * (2 * R) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; exact mul_le_mul (abs_ofLp_le_norm x i) ((abs_add_le _ _).trans (by
                linarith [abs_ofLp_le_norm θ₁ (i, k), abs_ofLp_le_norm θ₂ (i, k)]))
                (abs_nonneg _) (norm_nonneg _)
        _ = 2 * N₁ * R * ‖x‖ := by simp [N₁]; ring
    calc |2 * y.ofLp k - ∑ i, x.ofLp i * (θ₁.ofLp (i, k) + θ₂.ofLp (i, k))|
        ≤ |2 * y.ofLp k| + |∑ i, x.ofLp i * (θ₁.ofLp (i, k) + θ₂.ofLp (i, k))| := abs_sub _ _
      _ ≤ 2 * ‖y‖ + 2 * N₁ * R * ‖x‖ := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            linarith [abs_ofLp_le_norm y k]
      _ = 2 * (‖y‖ + N₁ * R * ‖x‖) := by ring
  exact (abs_dotProduct_mulVec_le (refInnerMatrix m₂Star S₂Star) _ _ (by positivity) hu hv
    ).trans_eq (by ring)

private lemma continuous_mCriterion {d₁ d₂ : ℕ}
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)) :
    Continuous (fun e : EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂) ↦
      mCriterion m₂Star S₂Star θ.ofLp e.1.ofLp e.2.ofLp) := by
  have heq (e : EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂)) :
      mCriterion m₂Star S₂Star θ.ofLp e.1.ofLp e.2.ofLp =
        ∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, refInnerMatrix m₂Star S₂Star j k *
          (e.2.ofLp j - ∑ i, e.1.ofLp i * θ.ofLp (i, j)) *
          (e.2.ofLp k - ∑ i, e.1.ofLp i * θ.ofLp (i, k)) := by
    rw [mCriterion_eq_dotProduct_mulVec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq]
  refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun k _ ↦
    Continuous.mul (Continuous.mul continuous_const ?_) ?_ <;>
    exact ((continuous_ofLp_coord _).comp continuous_snd).sub (continuous_finsetSum Finset.univ
      fun i _ ↦ ((continuous_ofLp_coord i).comp continuous_fst).mul continuous_const)

private lemma integrable_mCriterion_of_bdd {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C) :
    Integrable (fun ω ↦ mCriterion m₂Star S₂Star θ.ofLp (zX ω).ofLp (zY ω).ofLp) μ := by
  have hmeas := ((continuous_mCriterion m₂Star S₂Star θ).measurable.comp_aemeasurable hm
    ).aestronglyMeasurable
  let C₀ := max C 0
  let N₁ : ℝ := (Fintype.card (freeAugIdx d₁) : ℝ)
  let B := (∑ j, ∑ k, |refInnerMatrix m₂Star S₂Star j k|) * (C₀ + N₁ * ‖θ‖ * C₀) ^ 2
  refine Integrable.of_bound hmeas B ?_
  filter_upwards [hbdd] with ω hω
  have hr_b (j : freeAugIdx d₂) :
      |(zY ω).ofLp j - ∑ i : freeAugIdx d₁, (zX ω).ofLp i * θ.ofLp (i, j)| ≤
        C₀ + N₁ * ‖θ‖ * C₀ :=
    (abs_residual_le θ (zX ω) (zY ω) j).trans <| add_le_add (hω.2.trans (le_max_left C 0))
      (mul_le_mul_of_nonneg_left (hω.1.trans (le_max_left C 0)) (by positivity))
  rw [Real.norm_eq_abs, mCriterion_eq_dotProduct_mulVec]
  exact (abs_dotProduct_mulVec_le (refInnerMatrix m₂Star S₂Star) _ _ (by positivity) hr_b hr_b
    ).trans_eq (by dsimp [B]; ring)

private lemma popCriterion_sub_eq_dotProduct_mulVec {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.IsSymm) (θ₀ θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)}
    {zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX 0 ω, zY 0 ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0) :
    (∫ ω, -mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) -
        (∫ ω, -mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) =
      (θ - θ₀).ofLp ⬝ᵥ (popDesignGram zX μ ⊗ₖ refInnerMatrix m₂Star S₂Star) *ᵥ
        (θ - θ₀).ofLp := by
  let M := refInnerMatrix m₂Star S₂Star
  have hMsym : M.IsSymm := refInnerMatrix_isSymm m₂Star hS₂
  have hint0 := integrable_mCriterion_of_bdd m₂Star S₂Star θ₀ hm hbdd
  have hintθ := integrable_mCriterion_of_bdd m₂Star S₂Star θ hm hbdd
  have ⟨hXX, _⟩ := integrable_coord_prod_of_bdd hm hbdd
  let cross (ω : Ω) : ℝ := -2 * ∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, ∑ i₁ : freeAugIdx d₁,
    (θ.ofLp (i₁, j) - θ₀.ofLp (i₁, j)) * M j k * ((zX 0 ω).ofLp i₁ *
      ((zY 0 ω).ofLp k - ∑ i₂ : freeAugIdx d₁, (zX 0 ω).ofLp i₂ * θ₀.ofLp (i₂, k)))
  let quad (ω : Ω) : ℝ := ∑ p : freeAugIdx d₁ × freeAugIdx d₂,
    ∑ q : freeAugIdx d₁ × freeAugIdx d₂,
      ((θ.ofLp p - θ₀.ofLp p) * (θ.ofLp q - θ₀.ofLp q) * M p.2 q.2) *
        ((zX 0 ω).ofLp p.1 * (zX 0 ω).ofLp q.1)
  have hpt (ω : Ω) : mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp -
      mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp = cross ω + quad ω := by
    let r₀ : freeAugIdx d₂ → ℝ :=
      fun j ↦ (zY 0 ω).ofLp j - ∑ i, (zX 0 ω).ofLp i * θ₀.ofLp (i, j)
    let d : freeAugIdx d₂ → ℝ :=
      fun j ↦ ∑ i, (zX 0 ω).ofLp i * (θ.ofLp (i, j) - θ₀.ofLp (i, j))
    have hrθ : (fun j ↦ (zY 0 ω).ofLp j - ∑ i, (zX 0 ω).ofLp i * θ.ofLp (i, j)) = r₀ - d := by
      funext j; simp only [Pi.sub_apply, r₀, d, mul_sub, Finset.sum_sub_distrib]; ring
    have hcross : r₀ ⬝ᵥ M *ᵥ d = d ⬝ᵥ M *ᵥ r₀ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym.eq, dotProduct_comm]
    rw [mCriterion_eq_dotProduct_mulVec, mCriterion_eq_dotProduct_mulVec, hrθ]
    change (r₀ - d) ⬝ᵥ M *ᵥ (r₀ - d) - r₀ ⬝ᵥ M *ᵥ r₀ = _
    have hdiff : (r₀ - d) ⬝ᵥ M *ᵥ (r₀ - d) - r₀ ⬝ᵥ M *ᵥ r₀ =
        -2 * (d ⬝ᵥ M *ᵥ r₀) + d ⬝ᵥ M *ᵥ d := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]; ring
    rw [hdiff]; congr 1
    · congr 1; simp only [dotProduct, Matrix.mulVec, d, r₀, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [dotProduct, Matrix.mulVec, d, Finset.sum_mul, Finset.mul_sum]
      calc ∑ j, ∑ k, ∑ i₂, ∑ i₁, (zX 0 ω).ofLp i₁ * (θ.ofLp (i₁, j) - θ₀.ofLp (i₁, j)) *
              (M j k * ((zX 0 ω).ofLp i₂ * (θ.ofLp (i₂, k) - θ₀.ofLp (i₂, k))))
          = ∑ j, ∑ k, ∑ i₁, ∑ i₂, _ := Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ i₁, ∑ k, ∑ i₂, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ i₁, ∑ i₂, ∑ k, _ := Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i₁, ∑ j, ∑ i₂, ∑ k, _ := Finset.sum_comm
        _ = quad ω := by
              dsimp [quad]; simp only [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_res := fun i₁ k ↦ integrable_coord_mul_residual θ₀ hm hbdd i₁ k
  have hint_cross : Integrable cross μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i₁ _ ↦ (hint_res i₁ k).const_mul _).const_mul _
  have hint_quad : Integrable quad μ :=
    integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
      (hXX p.1 q.1).const_mul _
  have hL_eq : (∫ ω, -mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) -
      (∫ ω, -mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) =
      ∫ ω, cross ω + quad ω ∂μ := by
    calc (∫ ω, -mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) -
          (∫ ω, -mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ)
        = (∫ ω, mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) -
            (∫ ω, mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ) := by
            rw [integral_neg, integral_neg]; ring
      _ = ∫ ω, mCriterion m₂Star S₂Star θ.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp -
            mCriterion m₂Star S₂Star θ₀.ofLp (zX 0 ω).ofLp (zY 0 ω).ofLp ∂μ :=
            (integral_sub hintθ hint0).symm
      _ = ∫ ω, cross ω + quad ω ∂μ := integral_congr_ae (.of_forall hpt)
  have hcross0 : ∫ ω, cross ω ∂μ = 0 := by
    simp only [cross, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i₁ _ ↦ (hint_res i₁ k).const_mul _]
    have hs0 : ∑ j, ∫ ω, ∑ k, ∑ i₁, (θ.ofLp (i₁, j) - θ₀.ofLp (i₁, j)) * M j k *
        ((zX 0 ω).ofLp i₁ *
          ((zY 0 ω).ofLp k - ∑ i₂, (zX 0 ω).ofLp i₂ * θ₀.ofLp (i₂, k))) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i₁ _ ↦
        (hint_res i₁ k).const_mul _]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun i₁ _ ↦ (hint_res i₁ k).const_mul _]
      exact Finset.sum_eq_zero fun i₁ _ ↦ by rw [integral_const_mul, horth i₁ k, mul_zero]
    rw [hs0, mul_zero]
  have hquad_int : ∫ ω, quad ω ∂μ = ∑ p, ∑ q,
      ((θ.ofLp p - θ₀.ofLp p) * (θ.ofLp q - θ₀.ofLp q) * M p.2 q.2) *
        popDesignGram zX μ p.1 q.1 := by
    simp only [quad]
    rw [integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ (hXX p.1 q.1).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hXX p.1 q.1).const_mul _]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, popDesignGram_apply]
  rw [hL_eq, integral_add hint_cross hint_quad, hcross0, zero_add, hquad_int]
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, PiLp.sub_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Helper deriving population orthogonality `horth` from zero-mean noise independent of `zX`. -/
theorem orthogonality_of_indepFun_zero_mean {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY zE : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hmodel : ∀ ω, zY ω = WithLp.toLp 2
      (fun j ↦ ∑ i : freeAugIdx d₁, (zX ω).ofLp i * θ₀.ofLp (i, j) + (zE ω).ofLp j))
    (hindep : IndepFun zX zE μ) (hmX : AEStronglyMeasurable zX μ)
    (hmE : AEStronglyMeasurable zE μ) (hmeanE : ∫ ω, zE ω ∂μ = 0) (hintE : Integrable zE μ) :
    ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX ω).ofLp i₁ *
        ((zY ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0 := by
  intro i₁ i₂
  have hres (ω : Ω) :
      (zY ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, i₂) = (zE ω).ofLp i₂ := by
    rw [hmodel ω]; simp
  simp_rw [hres]
  have hind_coord :=
    hindep.comp (continuous_ofLp_coord i₁).measurable (continuous_ofLp_coord i₂).measurable
  have hmul := hind_coord.integral_fun_mul_eq_mul_integral
    ((continuous_ofLp_coord i₁).comp_aestronglyMeasurable hmX)
    ((continuous_ofLp_coord i₂).comp_aestronglyMeasurable hmE)
  simp only [Function.comp_apply] at hmul
  rw [hmul, ← integral_ofLp hintE i₂, hmeanE, PiLp.zero_apply, mul_zero]

/-- **Sharp Theorem 4 (Almost-sure strong consistency)**: under positive definite reference
covariance `S₂Star.PosDef` and design Gram matrix `(popDesignGram zX μ).PosDef`, compact
parameter set `Θ₀` with `θ₀ ∈ Θ₀`, i.i.d. bounded observations, and population orthogonality at
`θ₀`, any empirical minimizer sequence `θ_hat n` on `Θ₀` converges almost surely to `θ₀`. -/
theorem thm_consist_ae {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₂Star : EuclideanSpace ℝ (Fin d₂)}
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))}
    {θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)}
    {zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    (hS₂ : S₂Star.PosDef) (hGX : (popDesignGram zX μ).PosDef)
    (hΘ : IsCompact Θ₀) (hθ₀ : θ₀ ∈ Θ₀)
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (zX i ω, zY i ω)) (fun ω ↦ (zX j ω, zY j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0)
    (hmin : ∀ n, ∀ᵐ ω ∂μ, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀) := by
  let E := EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂)
  let P := EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)
  let Z : ℕ → Ω → E := fun k ω ↦ (zX k ω, zY k ω)
  let f : E → P → ℝ := fun e θ ↦ -mCriterion m₂Star S₂Star θ.ofLp e.1.ofLp e.2.ofLp
  let Q : P → ℝ := fun θ ↦ ∫ ω', f (Z 0 ω') θ ∂μ
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨R₀, hR₀⟩ := hΘ.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hΘ_R : ∀ θ ∈ Θ₀, ‖θ‖ ≤ R := fun θ hθ ↦ by
    rw [← dist_zero_right θ]; exact (Metric.mem_closedBall.mp (hR₀ hθ)).trans (le_max_left _ _)
  let M := refInnerMatrix m₂Star S₂Star
  have hS₂_sym : S₂Star.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₂.isHermitian
  let C_M : ℝ := ∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, |M j k|
  let N₁ : ℝ := (Fintype.card (freeAugIdx d₁) : ℝ)
  let env : E → ℝ := fun e ↦ 2 * C_M * N₁ * ‖e.1‖ * (‖e.2‖ + N₁ * R * ‖e.1‖)
  have hC_M_nn : 0 ≤ C_M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have henv_nn (e : E) : 0 ≤ env e := by dsimp [env]; positivity
  have hf_lip (e : E) (θ₁ : P) (hθ₁ : θ₁ ∈ Θ₀) (θ₂ : P) (hθ₂ : θ₂ ∈ Θ₀) :
      |f e θ₁ - f e θ₂| ≤ env e * dist θ₁ θ₂ := by
    have heq : |f e θ₁ - f e θ₂| = |mCriterion m₂Star S₂Star θ₁.ofLp e.1.ofLp e.2.ofLp -
        mCriterion m₂Star S₂Star θ₂.ofLp e.1.ofLp e.2.ofLp| := by
      dsimp [f]; rw [neg_sub_neg, abs_sub_comm]
    rw [heq]; exact mCriterion_abs_sub_le m₂Star hS₂_sym (hΘ_R θ₁ hθ₁) (hΘ_R θ₂ hθ₂) e.1 e.2
  have hf_meas (θ : P) (_ : θ ∈ Θ₀) : Measurable (fun e : E ↦ f e θ) :=
    (continuous_mCriterion m₂Star S₂Star θ).neg.measurable
  have henv_meas : Measurable env :=
    ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul
      ((continuous_norm.comp continuous_snd).add
        (continuous_const.mul (continuous_norm.comp continuous_fst)))).measurable
  have hmZ : AEMeasurable (Z 0) μ := (hident 0).aemeasurable_fst
  have hf_int (θ : P) (_ : θ ∈ Θ₀) : Integrable (fun ω ↦ f (Z 0 ω) θ) μ :=
    (integrable_mCriterion_of_bdd m₂Star S₂Star θ hmZ hC).neg
  have henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ := by
    refine Integrable.of_bound (henv_meas.comp_aemeasurable hmZ).aestronglyMeasurable
      (2 * C_M * N₁ * max C 0 * (max C 0 + N₁ * R * max C 0)) ?_
    filter_upwards [hC] with ω hω
    have hX_le := hω.1.trans (le_max_left C 0); have hY_le := hω.2.trans (le_max_left C 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (henv_nn (Z 0 ω))]; dsimp [env, Z]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hX_le (by positivity))
      (add_le_add hY_le (mul_le_mul_of_nonneg_left hX_le (by positivity)))
      (by positivity) (by positivity)
  have hunif := ae_uniform_tendsto_sampleAvgCriterion_of_iid hΘ hindep hident henv_nn hf_lip
    hf_meas henv_meas hf_int henv_int
  have hQ_sub (θ : P) : Q θ₀ - Q θ =
      (θ - θ₀).ofLp ⬝ᵥ (popDesignGram zX μ ⊗ₖ M) *ᵥ (θ - θ₀).ofLp :=
    popCriterion_sub_eq_dotProduct_mulVec m₂Star hS₂_sym θ₀ θ hmZ hC horth
  have hQ_cont : ContinuousOn Q Θ₀ := by
    have heq : Q = fun θ ↦
        Q θ₀ - (θ - θ₀).ofLp ⬝ᵥ (popDesignGram zX μ ⊗ₖ M) *ᵥ (θ - θ₀).ofLp := by
      funext θ; linarith [hQ_sub θ]
    rw [heq]; refine (continuous_const.sub ?_).continuousOn
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun a _ ↦ continuous_finsetSum Finset.univ fun b _ ↦
      Continuous.mul ((continuous_ofLp_coord a).comp (continuous_id.sub continuous_const))
        (Continuous.mul continuous_const
          ((continuous_ofLp_coord b).comp (continuous_id.sub continuous_const)))
  have hG_pd : (popDesignGram zX μ ⊗ₖ M).PosDef :=
    hGX.kronecker (refInnerMatrix_posDef m₂Star hS₂)
  have hident_Q : IsKLIdentifiableOn Θ₀ Q θ₀ := by
    refine ⟨hθ₀, fun θ _ hne ↦ ?_⟩
    have hpos := hG_pd.dotProduct_mulVec_pos
      (fun h ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h)))
    simp only [star_trivial] at hpos; linarith [hQ_sub θ]
  have hmax : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, IsEmpiricalMaximizerOn Θ₀
      (sampleAvgCriterion (fun k ω θ ↦ f (Z k ω) θ) n ω) (θ_hat n ω) := by
    filter_upwards [ae_all_iff.mpr hmin] with ω hω
    refine Filter.Eventually.of_forall fun n ↦ ⟨(hω n).1, fun θ hθ ↦ ?_⟩
    simp only [sampleAvgCriterion_def, f, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
    exact (hω n).2 θ hθ
  exact ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn hΘ hQ_cont hident_Q hunif hmax

/-- **Sharp Theorem 4 (Convergence in probability)**: under the hypotheses of `thm_consist_ae`
together with a.e. measurability of `θ_hat n`, `θ_hat n → θ₀` in probability. -/
theorem thm_consist_inProb {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₂Star : EuclideanSpace ℝ (Fin d₂)}
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))}
    {θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)}
    {zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    (hS₂ : S₂Star.PosDef) (hGX : (popDesignGram zX μ).PosDef)
    (hΘ : IsCompact Θ₀) (hθ₀ : θ₀ ∈ Θ₀)
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (zX i ω, zY i ω)) (fun ω ↦ (zX j ω, zY j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hmin : ∀ n, ∀ᵐ ω ∂μ, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp) :
    ∀ ε > 0, Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
  (tendstoInMeasure_iff_measureReal_norm).mp <|
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hθ_meas n).aestronglyMeasurable)
      (thm_consist_ae hS₂ hGX hΘ hθ₀ hindep hident hbdd horth hmin)

end Consistency

/-! ### 3. Theorem 5 Asymptotic Normality -/

section AsymptoticNormality

private lemma mCriterionGrad_continuous {d₁ d₂ : ℕ}
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)) :
    Continuous (fun e : EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂) ↦
      mCriterionGrad m₂Star S₂Star θ e.1 e.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : freeAugIdx d₁ × freeAugIdx d₂ ↦ ℝ)).comp
    (continuous_pi fun idx ↦ ?_)
  simp only [mCriterionGrad_apply, Matrix.mulVec, dotProduct]
  refine Continuous.mul (continuous_const.mul ((continuous_ofLp_coord idx.1).comp continuous_fst))
    (continuous_finsetSum Finset.univ fun k _ ↦ Continuous.mul continuous_const ?_)
  exact ((continuous_ofLp_coord k).comp continuous_snd).sub
    (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_ofLp_coord i).comp continuous_fst).mul continuous_const)

private lemma memLp_mCriterionGrad_of_bdd {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C) :
    MemLp (fun ω ↦ mCriterionGrad m₂Star S₂Star θ (zX ω) (zY ω)) 2 μ := by
  have hm_grad := ((mCriterionGrad_continuous m₂Star S₂Star θ).measurable.comp_aemeasurable hm
    ).aestronglyMeasurable
  let M := refInnerMatrix m₂Star S₂Star
  let C_M : ℝ := ∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, |M j k|
  let N₁ : ℝ := (Fintype.card (freeAugIdx d₁) : ℝ)
  let N₀ : ℝ := (Fintype.card (freeAugIdx d₁ × freeAugIdx d₂) : ℝ)
  let C₀ : ℝ := max C 0
  let B₀ : ℝ := 2 * C₀ * C_M * (C₀ + N₁ * ‖θ‖ * C₀)
  refine MemLp.of_bound hm_grad (√N₀ * B₀) ?_
  filter_upwards [hbdd] with ω hω
  have hX_le := hω.1.trans (le_max_left C 0)
  have hY_le := hω.2.trans (le_max_left C 0)
  have hcoord (idx : freeAugIdx d₁ × freeAugIdx d₂) :
      ‖(mCriterionGrad m₂Star S₂Star θ (zX ω) (zY ω)).ofLp idx‖ ≤ B₀ := by
    rw [Real.norm_eq_abs, mCriterionGrad_apply, Matrix.mulVec, dotProduct, abs_mul]
    have hx_le : |(-2 : ℝ) * (zX ω).ofLp idx.1| ≤ 2 * C₀ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left ((abs_ofLp_le_norm (zX ω) idx.1).trans hX_le) (by norm_num)
    have hr_le (k : freeAugIdx d₂) :
        |(zY ω).ofLp k - ∑ i : freeAugIdx d₁, (zX ω).ofLp i * θ.ofLp (i, k)| ≤
          C₀ + N₁ * ‖θ‖ * C₀ :=
      (abs_residual_le θ (zX ω) (zY ω) k).trans <|
        add_le_add hY_le (mul_le_mul_of_nonneg_left hX_le (by positivity))
    have hM_le : |∑ k : freeAugIdx d₂, M idx.2 k *
        ((zY ω).ofLp k - ∑ i, (zX ω).ofLp i * θ.ofLp (i, k))| ≤ C_M * (C₀ + N₁ * ‖θ‖ * C₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : freeAugIdx d₂, |M idx.2 k * ((zY ω).ofLp k - ∑ i, (zX ω).ofLp i * θ.ofLp (i, k))|
          ≤ ∑ k : freeAugIdx d₂, |M idx.2 k| * (C₀ + N₁ * ‖θ‖ * C₀) := Finset.sum_le_sum fun k _ ↦
              by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr_le k) (abs_nonneg _)
        _ = (∑ k : freeAugIdx d₂, |M idx.2 k|) * (C₀ + N₁ * ‖θ‖ * C₀) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ C_M * (C₀ + N₁ * ‖θ‖ * C₀) := mul_le_mul_of_nonneg_right (Finset.single_le_sum
              (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (M j k)) (Finset.mem_univ idx.2))
              (by positivity)
    exact (mul_le_mul hx_le hM_le (abs_nonneg _) (by positivity)).trans_eq (by dsimp [B₀]; ring)
  rw [EuclideanSpace.norm_eq]
  have hsqN : √N₀ ^ 2 = N₀ := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsq : ∑ idx : freeAugIdx d₁ × freeAugIdx d₂,
      ‖(mCriterionGrad m₂Star S₂Star θ (zX ω) (zY ω)).ofLp idx‖ ^ 2 ≤ (√N₀ * B₀) ^ 2 := by
    calc ∑ idx : freeAugIdx d₁ × freeAugIdx d₂,
          ‖(mCriterionGrad m₂Star S₂Star θ (zX ω) (zY ω)).ofLp idx‖ ^ 2
        ≤ ∑ _ : freeAugIdx d₁ × freeAugIdx d₂, B₀ ^ 2 :=
            Finset.sum_le_sum fun idx _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord idx) 2
      _ = N₀ * B₀ ^ 2 := by simp [N₀]
      _ = √N₀ ^ 2 * B₀ ^ 2 := by rw [hsqN]
      _ = (√N₀ * B₀) ^ 2 := (mul_pow _ _ _).symm
  exact Real.sqrt_le_iff.mpr ⟨by dsimp [B₀]; positivity, hsq⟩

/-- Under population orthogonality at `θ₀`, the score vector `mCriterionGrad` at `θ₀` has
population mean zero. -/
theorem integral_mCriterionGrad_eq_zero {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX ω).ofLp i₁ *
        ((zY ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0) :
    ∫ ω, mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω) ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)) μ :=
    (memLp_mCriterionGrad_of_bdd m₂Star S₂Star θ₀ hm hbdd).integrable one_le_two
  ext ⟨i₁, i₂⟩
  rw [integral_ofLp hint (i₁, i₂), PiLp.zero_apply]
  have heq : (fun ω ↦ (mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)).ofLp (i₁, i₂)) =
      fun ω ↦ ∑ k : freeAugIdx d₂, (-2 * refInnerMatrix m₂Star S₂Star i₂ k) *
        ((zX ω).ofLp i₁ *
          ((zY ω).ofLp k - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, k))) := by
    funext ω; simp only [mCriterionGrad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦
    (integrable_coord_mul_residual θ₀ hm hbdd i₁ k).const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, horth i₁ k, mul_zero]

/-- Under population orthogonality at `θ₀`, the score covariance matrix
`TauCeti.covMatrix (μ.map g₀)` equals the score outer-product second moment matrix `𝔼[g₀ g₀ᵀ]`. -/
theorem covMatrix_mCriterionGrad_eq {d₁ d₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    {zX : Ω → EuclideanSpace ℝ (freeAugIdx d₁)} {zY : Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    (hm : AEMeasurable (fun ω ↦ (zX ω, zY ω)) μ)
    {C : ℝ} (hbdd : ∀ᵐ ω ∂μ, ‖zX ω‖ ≤ C ∧ ‖zY ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX ω).ofLp i₁ *
        ((zY ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0) :
    TauCeti.covMatrix (μ.map fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)) =
      Matrix.of fun a b ↦
        ∫ ω, (mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)).ofLp a *
          (mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)).ofLp b ∂μ := by
  let g₀ : Ω → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂) :=
    fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX ω) (zY ω)
  have hg₀_Lp : MemLp g₀ 2 μ := memLp_mCriterionGrad_of_bdd m₂Star S₂Star θ₀ hm hbdd
  have hg₀_mean : ∫ ω, g₀ ω ∂μ = 0 :=
    integral_mCriterionGrad_eq_zero m₂Star S₂Star θ₀ hm hbdd horth
  have hg₀_int : Integrable g₀ μ := hg₀_Lp.integrable one_le_two
  ext a b
  have ha_Lp : MemLp (fun ω ↦ (g₀ ω).ofLp a) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hg₀_Lp
  have hb_Lp : MemLp (fun ω ↦ (g₀ ω).ofLp b) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hg₀_Lp
  have ha0 : ∫ ω, (g₀ ω).ofLp a ∂μ = 0 := by
    rw [← integral_ofLp hg₀_int a, hg₀_mean, PiLp.zero_apply]
  have hb0 : ∫ ω, (g₀ ω).ofLp b ∂μ = 0 := by
    rw [← integral_ofLp hg₀_int b, hg₀_mean, PiLp.zero_apply]
  rw [covMatrix_map_apply hg₀_Lp a b, ProbabilityTheory.covariance_eq_sub ha_Lp hb_Lp]
  simp only [ha0, hb0, mul_zero, sub_zero, Matrix.of_apply]; rfl

/-- **Theorem 5 (Huber sandwich asymptotic normality, `draft_arXiv.tex:1521-1528`)**: under positive
definite `S₂Star` and `popDesignGram zX μ`, compact `Θ₀` with `θ₀ ∈ interior Θ₀`, i.i.d. bounded
observations, population orthogonality at `θ₀`, and a.e. measurable empirical minimizers
`θ_hat n`, `√n (θ_hat n - θ₀)` converges in distribution to `N(0, V⁻¹ S V⁻¹ᵀ)` where
`V = popHessian m₂Star S₂Star (popDesignGram zX μ)` and `S = TauCeti.covMatrix (μ.map g₀)`. -/
theorem thm_asymnorm {d₁ d₂ : ℕ} {Ω Ω'' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {m₂Star : EuclideanSpace ℝ (Fin d₂)} {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))}
    {θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)}
    {zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {W : Ω'' → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    (hS₂ : S₂Star.PosDef) (hGX : (popDesignGram zX μ).PosDef)
    (hΘ : IsCompact Θ₀) (hθ₀_int : θ₀ ∈ interior Θ₀)
    (hindep : iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hmin : ∀ n, ∀ᵐ ω ∂μ, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp)
    (hW : HasLaw W (multivariateGaussian 0
      ((popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹ *
        TauCeti.covMatrix (μ.map fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX 0 ω) (zY 0 ω)) *
        (popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀))
      atTop W (fun _ ↦ μ) P'' := by
  let I₀ := freeAugIdx d₁ × freeAugIdx d₂
  let M := refInnerMatrix m₂Star S₂Star
  let G_X := popDesignGram zX μ
  let V := popHessian m₂Star S₂Star G_X
  let g₀ : Ω → EuclideanSpace ℝ I₀ := fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX 0 ω) (zY 0 ω)
  let S := TauCeti.covMatrix (μ.map g₀)
  let Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) V (θ - θ₀)
  let Ψ_est : ℕ → Ω → EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ := fun n ω θ ↦
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, mCriterionGrad m₂Star S₂Star θ (zX k ω) (zY k ω)
  let r : ℕ → ℝ := fun n ↦ √(n : ℝ)
  have hmZ : AEMeasurable (fun ω ↦ (zX 0 ω, zY 0 ω)) μ := (hident 0).aemeasurable_fst
  obtain ⟨C, hC⟩ := hbdd
  have hV_unit : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det V).mp (popHessian_posDef m₂Star hS₂ hGX).isUnit
  have hg₀_Lp : MemLp g₀ 2 μ := memLp_mCriterionGrad_of_bdd m₂Star S₂Star θ₀ hmZ hC
  have hS_psd : S.PosSemidef := posSemidef_covMatrix_map hg₀_Lp
  have hr : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hΨ0 : Ψ θ₀ = 0 := by simp [Ψ]
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀ := by
    have heq : Ψ = fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) V θ -
        Matrix.toEuclideanCLM (𝕜 := ℝ) V θ₀ := by ext θ i; simp [Ψ]
    rw [heq]; exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) V).hasFDerivAt (x := θ₀)).sub_const _
  have hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖})
      atTop (𝓝 0) :=
    thm_consist_inProb hS₂ hGX hΘ (interior_subset hθ₀_int)
      (fun _ _ hij ↦ hindep.indepFun hij) hident ⟨C, hC⟩ horth hθ_meas hmin
  have hS₂_sym : S₂Star.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₂.isHermitian
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  have hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖r n • Ψ_est n ω (θ_hat n ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hθ_cons δ hδ_pos)
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hmin n] with ω ⟨_, hω_min⟩ (hnorm : ε ≤ ‖r n • Ψ_est n ω (θ_hat n ω)‖)
    by_contra hnot
    have hlt : ‖θ_hat n ω - θ₀‖ < δ := not_le.mp hnot
    let M_n : EuclideanSpace ℝ I₀ → ℝ := fun θ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp
    have hloc : IsLocalMin M_n (θ_hat n ω) := Filter.Eventually.mono
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
      fun θ hθ ↦ hω_min θ (hδ_ball hθ)
    have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) ↦
      hasFDerivAt_mCriterion m₂Star hS₂_sym (θ_hat n ω) (zX k ω) (zY k ω)
    have hclm : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        innerSL ℝ (mCriterionGrad m₂Star S₂Star (θ_hat n ω) (zX k ω) (zY k ω)) =
        innerSL ℝ (Ψ_est n ω (θ_hat n ω)) := by simp only [Ψ_est, map_smul, map_sum]
    have hzero_clm : innerSL ℝ (Ψ_est n ω (θ_hat n ω)) = 0 :=
      (hclm ▸ hsum.const_mul (n : ℝ)⁻¹).fderiv.symm.trans hloc.fderiv_eq_zero
    have hsq0 : ‖Ψ_est n ω (θ_hat n ω)‖ ^ 2 = 0 := by
      have hval := congrArg (fun L : EuclideanSpace ℝ I₀ →L[ℝ] ℝ ↦ L (Ψ_est n ω (θ_hat n ω)))
        hzero_clm
      simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hval
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0), smul_zero, norm_zero] at hnorm
    linarith
  have hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real
      {ω | ε * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) := by
    let Ghat : ℕ → Ω → Matrix (freeAugIdx d₁) (freeAugIdx d₁) ℝ := fun n ω ↦
      Matrix.of fun i j ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (zX k ω).ofLp i * (zX k ω).ofLp j
    let Vhat : ℕ → Ω → Matrix I₀ I₀ ℝ := fun n ω ↦ (2 : ℝ) • (Ghat n ω ⊗ₖ M)
    have hdiff_eq (n : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ I₀) :
        (Ψ_est n ω θ - Ψ θ) - (Ψ_est n ω θ₀ - Ψ θ₀) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat n ω - V) (θ - θ₀) := by
      have hVhat_eq : Vhat n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          (2 : ℝ) • (Matrix.vecMulVec (zX k ω).ofLp (zX k ω).ofLp ⊗ₖ M) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Vhat, Ghat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Matrix.kronecker_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h1 : Ψ_est n ω θ - Ψ_est n ω θ₀ =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat n ω) (θ - θ₀) := by
        calc Ψ_est n ω θ - Ψ_est n ω θ₀
            = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
                (mCriterionGrad m₂Star S₂Star θ (zX k ω) (zY k ω) -
                  mCriterionGrad m₂Star S₂Star θ₀ (zX k ω) (zY k ω)) := by
                simp only [Ψ_est, ← smul_sub, ← Finset.sum_sub_distrib]
          _ = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Matrix.toEuclideanCLM (𝕜 := ℝ)
                ((2 : ℝ) • (Matrix.vecMulVec (zX k ω).ofLp (zX k ω).ofLp ⊗ₖ M)) (θ - θ₀) := by
                congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [mCriterionGrad_sub_eq_toEuclideanCLM, ← Nat.cast_smul_eq_nsmul ℝ 2,
                  Nat.cast_ofNat]
          _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat n ω) (θ - θ₀) := by
                rw [hVhat_eq, map_smul, map_sum, smul_apply, sum_apply]
      have h2 : Ψ θ - Ψ θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) V (θ - θ₀) := by simp [Ψ]
      have hre : (Ψ_est n ω θ - Ψ θ) - (Ψ_est n ω θ₀ - Ψ θ₀) =
          (Ψ_est n ω θ - Ψ_est n ω θ₀) - (Ψ θ - Ψ θ₀) := by abel
      rw [hre, h1, h2, ← sub_apply, ← map_sub]
    let C_M : ℝ := ∑ j₁ : freeAugIdx d₂, ∑ j₂ : freeAugIdx d₂, |M j₁ j₂|
    let D : ℕ → Ω → ℝ := fun n ω ↦
      2 * C_M * ∑ i₁ : freeAugIdx d₁, ∑ i₂ : freeAugIdx d₁, |Ghat n ω i₁ i₂ - G_X i₁ i₂|
    have hD_bound (n : ℕ) (ω : Ω) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat n ω - V)‖ ≤ D n ω := by
      refine (toEuclideanCLM_opNorm_le (Vhat n ω - V)).trans (le_of_eq ?_)
      have hmat (i₁ i₂ : freeAugIdx d₁) (j₁ j₂ : freeAugIdx d₂) :
          |(Vhat n ω - V) (i₁, j₁) (i₂, j₂)| = 2 * |Ghat n ω i₁ i₂ - G_X i₁ i₂| * |M j₁ j₂| := by
        rw [Matrix.sub_apply]; dsimp only [Vhat, V]
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, popHessian_apply]
        have heq : 2 * (Ghat n ω i₁ i₂ * M j₁ j₂) - 2 * (G_X i₁ i₂ * M j₁ j₂) =
            2 * (Ghat n ω i₁ i₂ - G_X i₁ i₂) * M j₁ j₂ := by ring
        change |2 * (Ghat n ω i₁ i₂ * M j₁ j₂) - 2 * (G_X i₁ i₂ * M j₁ j₂)| = _
        rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [I₀]; simp only [Fintype.sum_prod_type]; simp_rw [hmat]
      calc ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, 2 * |Ghat n ω i₁ i₂ - G_X i₁ i₂| * |M j₁ j₂|
          = ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, 2 * |Ghat n ω i₁ i₂ - G_X i₁ i₂| * |M j₁ j₂| :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = D n ω := by
              dsimp [D, C_M]; simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have ⟨hXX, _⟩ := integrable_coord_prod_of_bdd hmZ hC
    have hslln (i₁ i₂ : freeAugIdx d₁) :
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ghat n ω i₁ i₂) atTop (𝓝 (G_X i₁ i₂)) := by
      let φ : EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂) → ℝ :=
        fun e ↦ e.1.ofLp i₁ * e.1.ofLp i₂
      have hφ_meas : Measurable φ :=
        ((continuous_ofLp_coord i₁).comp continuous_fst).measurable.mul
          ((continuous_ofLp_coord i₂).comp continuous_fst).measurable
      have hsl := ProbabilityTheory.strong_law_ae_real (μ := μ)
        (fun k ω ↦ (zX k ω).ofLp i₁ * (zX k ω).ofLp i₂) (hXX i₁ i₂)
        (fun a b hab ↦ (hindep.indepFun hab).comp hφ_meas hφ_meas)
        (fun k ↦ (hident k).comp hφ_meas)
      filter_upwards [hsl] with ω hω
      simpa only [Ghat, Matrix.of_apply, G_X, popDesignGram_apply, div_eq_inv_mul] using hω
    have hD_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ D n ω) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr fun i₁ ↦ ae_all_iff.mpr fun i₂ ↦ hslln i₁ i₂] with ω hω
      have h0 : (∑ _ : freeAugIdx d₁, ∑ _ : freeAugIdx d₁, (0 : ℝ)) = 0 := by simp
      have hsum : Tendsto (fun n ↦ ∑ i₁ : freeAugIdx d₁, ∑ i₂ : freeAugIdx d₁,
          |Ghat n ω i₁ i₂ - G_X i₁ i₂|) atTop (𝓝 0) := by
        rw [← h0]
        refine tendsto_finsetSum Finset.univ fun i₁ _ ↦
          tendsto_finsetSum Finset.univ fun i₂ _ ↦ ?_
        simpa only [sub_self, abs_zero] using ((hω i₁ i₂).sub_const (G_X i₁ i₂)).abs
      simpa only [mul_zero] using hsum.const_mul (2 * C_M)
    have hD_meas (n : ℕ) : AEStronglyMeasurable (D n) μ := by
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i₁ _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i₂ _ ↦
          continuous_abs.comp_aestronglyMeasurable
            (((Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ by
              have ⟨hmXk, _⟩ :=
                aestronglyMeasurable_of_aemeasurable_pair (hident k).aemeasurable_fst
              exact ((continuous_ofLp_coord i₁).comp_aestronglyMeasurable hmXk).mul
                ((continuous_ofLp_coord i₂).comp_aestronglyMeasurable hmXk)).const_mul _).sub
              aestronglyMeasurable_const)).const_mul _
    intro ε hε
    have hD_ev : Tendsto (fun n ↦ μ.real {ω | ε ≤ D n ω}) atTop (𝓝 0) := by
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D _ _ from by
        dsimp [D]; positivity)] using
          (tendstoInMeasure_iff_measureReal_norm).mp
            (tendstoInMeasure_of_tendsto_ae hD_meas hD_ae) ε hε
    rw [← tendsto_add_atTop_iff_nat 1] at hD_ev ⊢
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hD_ev
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hdiff_eq (n + 1) ω (θ_hat (n + 1) ω)] at hω
    have hr_pos : 0 < (r (n + 1))⁻¹ := by dsimp [r]; positivity
    have hnorm_pos : 0 < ‖θ_hat (n + 1) ω - θ₀‖ := by
      by_contra h0
      rw [norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _)), map_zero, norm_zero,
        add_zero] at hω
      linarith [mul_pos hε hr_pos]
    have hmul : ε * ‖θ_hat (n + 1) ω - θ₀‖ ≤ D (n + 1) ω * ‖θ_hat (n + 1) ω - θ₀‖ :=
      calc ε * ‖θ_hat (n + 1) ω - θ₀‖
          ≤ ε * ((r (n + 1))⁻¹ + ‖θ_hat (n + 1) ω - θ₀‖) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr_pos.le) hε.le
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat (n + 1) ω - V) (θ_hat (n + 1) ω - θ₀)‖ := hω
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Vhat (n + 1) ω - V)‖ * ‖θ_hat (n + 1) ω - θ₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ D (n + 1) ω * ‖θ_hat (n + 1) ω - θ₀‖ :=
              mul_le_mul_of_nonneg_right (hD_bound (n + 1) ω) (norm_nonneg _)
    exact le_of_mul_le_mul_right hmul hnorm_pos
  have hCLT : TendstoInDistribution (fun n ω ↦ r n • Ψ_est n ω θ₀) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 S) := by
    let gradMap : EuclideanSpace ℝ (freeAugIdx d₁) × EuclideanSpace ℝ (freeAugIdx d₂) →
        EuclideanSpace ℝ I₀ := fun e ↦ mCriterionGrad m₂Star S₂Star θ₀ e.1 e.2
    have hgrad_meas : Measurable gradMap :=
      (mCriterionGrad_continuous m₂Star S₂Star θ₀).measurable
    let g : ℕ → Ω → EuclideanSpace ℝ I₀ := fun k ω ↦ gradMap (zX k ω, zY k ω)
    have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (hindep.comp (fun _ ↦ gradMap) (fun _ ↦ hgrad_meas)) (fun k ↦ (hident k).comp hgrad_meas)
      hg₀_Lp (HasLaw.id : HasLaw id (multivariateGaussian 0 S) _)
    have hg_mean : ∫ ω', g 0 ω' ∂μ = 0 :=
      integral_mCriterionGrad_eq_zero m₂Star S₂Star θ₀ hmZ hC horth
    have heq : (fun (n : ℕ) ω ↦ r n • Ψ_est n ω θ₀) = fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, g k ω - (n : ℝ) • ∫ ω', g 0 ω' ∂μ) := by
      funext n ω; rw [hg_mean, smul_zero, sub_zero]; dsimp [r, Ψ_est, g, gradMap]; rw [smul_smul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hcoef : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; exact Real.sq_sqrt hn_pos.le
        rw [hcoef]
    rw [heq]; exact hclt
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian
    hV_unit hS_psd hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT HasLaw.id hW

/-- Second-moment matrix formulation of Theorem 5 (`draft_arXiv.tex:1521-1528`), matching
$\mathbb{E}[\nabla_\theta m_{\theta_0} \nabla_\theta m_{\theta_0}^\top]$ directly. -/
theorem thm_asymnorm_secondMoment {d₁ d₂ : ℕ} {Ω Ω'' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {m₂Star : EuclideanSpace ℝ (Fin d₂)} {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))}
    {θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁)}
    {zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₂)}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    {W : Ω'' → EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)}
    (hS₂ : S₂Star.PosDef) (hGX : (popDesignGram zX μ).PosDef)
    (hΘ : IsCompact Θ₀) (hθ₀_int : θ₀ ∈ interior Θ₀)
    (hindep : iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C)
    (horth : ∀ (i₁ : freeAugIdx d₁) (i₂ : freeAugIdx d₂),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j : freeAugIdx d₁, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hmin : ∀ n, ∀ᵐ ω ∂μ, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp)
    (hW : HasLaw W (multivariateGaussian 0
      ((popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹ *
        (Matrix.of fun a b ↦ ∫ ω, (mCriterionGrad m₂Star S₂Star θ₀ (zX 0 ω) (zY 0 ω)).ofLp a *
          (mCriterionGrad m₂Star S₂Star θ₀ (zX 0 ω) (zY 0 ω)).ofLp b ∂μ) *
        (popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀))
      atTop W (fun _ ↦ μ) P'' := by
  have hcov := covMatrix_mCriterionGrad_eq m₂Star S₂Star θ₀ (hident 0).aemeasurable_fst
    hbdd.choose_spec horth
  exact thm_asymnorm hS₂ hGX hΘ hθ₀_int hindep hident hbdd horth hθ_meas hmin (hcov ▸ hW)

end AsymptoticNormality

/-! ### 4. Joint Non-Vacuity Witness -/

section JointWitness

/-- Joint non-vacuity witness showing all hypotheses of `thm_consist_ae`, `thm_consist_inProb`,
and `thm_asymnorm` are simultaneously satisfiable on a non-degenerate `d₁ = d₂ = 1` Gaussian
distribution-on-distribution regression model with nonzero `θ₀ ∈ interior Θ₀` and positive
definite `(popDesignGram zX μ).PosDef`. -/
theorem exists_joint_consist_and_asymnorm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (m₂Star : EuclideanSpace ℝ (Fin 1)) (S₂Star : Matrix (Fin 1) (Fin 1) ℝ)
      (Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)))
      (θ₀ : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1))
      (zX : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1))
      (zY : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1))
      (θ_hat : ℕ → Ω → EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)),
      θ₀ ≠ 0 ∧ S₂Star.PosDef ∧ (popDesignGram zX μ).PosDef ∧
      IsCompact Θ₀ ∧ θ₀ ∈ interior Θ₀ ∧
      iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω)) μ μ) ∧
      (∃ C : ℝ, ∀ᵐ ω ∂μ, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C) ∧
      (∀ (i₁ i₂ : freeAugIdx 1),
        ∫ ω, (zX 0 ω).ofLp i₁ *
          ((zY 0 ω).ofLp i₂ - ∑ j, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂μ = 0) ∧
      (∀ n, AEMeasurable (θ_hat n) μ) ∧
      (∀ n, ∀ᵐ ω ∂μ, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          mCriterion m₂Star S₂Star (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          mCriterion m₂Star S₂Star θ.ofLp (zX k ω).ofLp (zY k ω).ofLp) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop
        (id : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1) → _) (fun _ ↦ μ)
        (multivariateGaussian 0
          ((popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹ *
            TauCeti.covMatrix (μ.map fun ω ↦ mCriterionGrad m₂Star S₂Star θ₀ (zX 0 ω) (zY 0 ω)) *
            (popHessian m₂Star S₂Star (popDesignGram zX μ))⁻¹.transpose)) := by
  have : IsProbabilityMeasure logCounterBaseMeas := isProbabilityMeasure_logCounterBaseMeas
  have hprob := isProbabilityMeasure_logCounterMeas
  let idx₀ : freeAugIdx 1 × freeAugIdx 1 := (⟨(0, 0), Nat.zero_le _⟩, ⟨(0, 0), Nat.zero_le _⟩)
  let θ₀ : EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1) :=
    WithLp.toLp 2 (Pi.single idx₀ (1 / 2))
  have hθ₀_norm : ‖θ₀‖ = 1 / 2 := by simp [θ₀]
  have hθ₀_ne : θ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hθ₀_norm; norm_num at hθ₀_norm
  let Θ₀ : Set (EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1)) := Metric.closedBall 0 1
  have hΘ : IsCompact Θ₀ := isCompact_closedBall 0 1
  have hθ₀_int : θ₀ ∈ interior Θ₀ := Metric.ball_subset_interior_closedBall
    (by simp only [Metric.mem_ball, dist_zero_right, hθ₀_norm]; norm_num)
  let g_pair : Bool × Bool → EuclideanSpace ℝ (freeAugIdx 1) × EuclideanSpace ℝ (freeAugIdx 1) :=
    fun b ↦ (logCounterVecBase b,
      WithLp.toLp 2 fun j ↦ ∑ i : freeAugIdx 1, (logCounterVecBase b).ofLp i * θ₀.ofLp (i, j))
  let zX := logCounterVec
  let zY : ℕ → (ℕ → Bool × Bool) → EuclideanSpace ℝ (freeAugIdx 1) := fun k ω ↦ (g_pair (ω k)).2
  have hind : iIndepFun (fun k ω ↦ (zX k ω, zY k ω)) logCounterMeas :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ logCounterBaseMeas)).comp
      (fun _ ↦ g_pair) (fun _ ↦ Measurable.of_discrete)
  have hident (k : ℕ) : IdentDistrib (fun ω ↦ (zX k ω, zY k ω)) (fun ω ↦ (zX 0 ω, zY 0 ω))
      logCounterMeas logCounterMeas :=
    (logCounterBaseMeas.identDistrib_eval_infinitePi k 0).comp
      (Measurable.of_discrete : Measurable g_pair)
  have hbdd : ∃ C : ℝ, ∀ᵐ ω ∂logCounterMeas, ‖zX 0 ω‖ ≤ C ∧ ‖zY 0 ω‖ ≤ C := by
    refine ⟨4, .of_forall fun ω ↦ ⟨(logCounterVec_norm_le 0 ω).trans (by norm_num), ?_⟩⟩
    have hcoord (j : freeAugIdx 1) : |(zY 0 ω).ofLp j| ≤ 2 := by
      calc |∑ i : freeAugIdx 1, (zX 0 ω).ofLp i * θ₀.ofLp (i, j)|
          ≤ ∑ i : freeAugIdx 1, |(zX 0 ω).ofLp i * θ₀.ofLp (i, j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : freeAugIdx 1, 2 * (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul ((abs_ofLp_le_norm (zX 0 ω) i).trans (logCounterVec_norm_le 0 ω))
                ((abs_ofLp_le_norm θ₀ (i, j)).trans hθ₀_norm.le) (abs_nonneg _) (by norm_num)
        _ = 2 := by simp [card_freeAugIdx]
    calc ‖zY 0 ω‖ ≤ ∑ j : freeAugIdx 1, |(zY 0 ω).ofLp j| := euclidean_norm_le_sum_abs _
      _ ≤ ∑ _ : freeAugIdx 1, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = 4 := by simp [card_freeAugIdx]; norm_num
  have horth : ∀ (i₁ i₂ : freeAugIdx 1),
      ∫ ω, (zX 0 ω).ofLp i₁ *
        ((zY 0 ω).ofLp i₂ - ∑ j, (zX 0 ω).ofLp j * θ₀.ofLp (j, i₂)) ∂logCounterMeas = 0 := by
    intro i₁ i₂; simp [zY, g_pair, zX, logCounterVec]
  let θ_hat : ℕ → (ℕ → Bool × Bool) →
      EuclideanSpace ℝ (freeAugIdx 1 × freeAugIdx 1) := fun _ _ ↦ θ₀
  have hθ_meas (n : ℕ) : AEMeasurable (θ_hat n) logCounterMeas := aemeasurable_const
  have hmin (n : ℕ) : ∀ᵐ ω ∂logCounterMeas, θ_hat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        mCriterion (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          θ.ofLp (zX k ω).ofLp (zY k ω).ofLp := by
    refine .of_forall fun ω ↦ ⟨interior_subset hθ₀_int, fun θ _ ↦ ?_⟩
    have hm0 (k : ℕ) : mCriterion (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (θ_hat n ω).ofLp (zX k ω).ofLp (zY k ω).ofLp = 0 := by
      simp [mCriterion_eq_dotProduct_mulVec, θ_hat, zY, g_pair, zX, logCounterVec]
    have hnn (k : ℕ) : 0 ≤ mCriterion (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) θ.ofLp (zX k ω).ofLp (zY k ω).ofLp := by
      rw [mCriterion_eq_dotProduct_mulVec]
      simpa only [star_trivial] using
        (refInnerMatrix_posDef 0 Matrix.PosDef.one).posSemidef.dotProduct_mulVec_nonneg _
    simp_rw [hm0, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ ↦ hnn k)
  have hae := thm_consist_ae Matrix.PosDef.one popDesignGram_logCounterVec_posDef hΘ
    (interior_subset hθ₀_int) (fun _ _ hij ↦ hind.indepFun hij) hident hbdd horth hmin
  have hclt := thm_asymnorm Matrix.PosDef.one popDesignGram_logCounterVec_posDef hΘ hθ₀_int
    hind hident hbdd horth hθ_meas hmin (HasLaw.id : HasLaw id _ _)
  exact ⟨ℕ → Bool × Bool, inferInstance, logCounterMeas, hprob, 0, 1, Θ₀, θ₀, zX, zY, θ_hat,
    hθ₀_ne, Matrix.PosDef.one, popDesignGram_logCounterVec_posDef, hΘ, hθ₀_int,
    hind, hident, hbdd, horth, hθ_meas, hmin, hae, hclt⟩

end JointWitness

end Papers.arxiv_2307_06137

end
