module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litu Rout, Advait Parulekar, Constantine
   Caramanis, Sanjay Shakkottai, "A Theoretical Justification for Image Inpainting using
   Denoising Diffusion Probabilistic Models", arXiv:2302.01217 (v1),
   https://arxiv.org/abs/2302.01217v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01217.MultiStateSetup

/-!
# Independent-Noise Multi-State DDPM MMSE Optimization (`arXiv:2302.01217v1`)

This module formalizes Assumption 9, Corollary 10, and Appendix A.6 of Rout, Parulekar,
Caramanis, and Shakkottai (`arXiv:2302.01217v1`), establishing unconditional global optimality and
uniqueness of $\boldsymbol{\theta}^* = [\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0}]$ when the
forward and reverse dispersion noises are independent:

1. **Joint Bochner-Integral and Closed-Form Independent-Noise Loss**:
   - `multiStateIndepExpectedLoss`: uniform discrete-time expectation over $t \in \{1, \dots, T\}$
     of the joint Gaussian Bochner integral over independent $\mathbf{z}_0$,
     $\overrightarrow{\boldsymbol{\epsilon}}$, and $\overleftarrow{\boldsymbol{\epsilon}}$.
   - `multiStateIndepLoss` and `multiStateIndepExpectedLoss_eq_multiStateIndepLoss`.
2. **Global MMSE Optimality and Uniqueness (Corollary 10)**:
   - Orthogonal excess-loss decomposition `multiStateIndepLoss_sub_optimal`.
   - Unconditional global optimality (`multiStateIndepLoss_ge_optimal`,
     `multiStateIndepExpectedLoss_ge_optimal`) and uniqueness (`multiStateIndepLoss_eq_optimal_iff`,
     `multiStateIndepExpectedLoss_eq_optimal_iff`).

## Main declarations

* `Papers.arxiv_2302_01217.multiStateIndepLoss`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_eq_multiStateIndepLoss`
* `Papers.arxiv_2302_01217.multiStateIndepLoss_sub_optimal`
* `Papers.arxiv_2302_01217.multiStateIndepLoss_ge_optimal`
* `Papers.arxiv_2302_01217.multiStateIndepLoss_eq_optimal_iff`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_ge_optimal`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_eq_optimal_iff`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_closedForm_eq_integral`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_closedForm_ge_optimal`
* `Papers.arxiv_2302_01217.multiStateIndepExpectedLoss_eq_closedForm_iff`
* `Papers.arxiv_2302_01217.corollary10_nonvacuity`

## Source correspondence

* Section 3.2.4 (`subsec:main-slow-jump`), Assumption 9 (`assm:indepedence`), Corollary 10
  (`cor:gen-d-dim-t-states`) & Appendix A.6 (`subsec:prf-cor-gen-d-dim-t-state`):
  `multiStateIndepLoss`, `multiStateIndepExpectedLoss`,
  `multiStateIndepExpectedLoss_eq_multiStateIndepLoss`, `multiStateIndepLoss_sub_optimal`,
  `multiStateIndepLoss_ge_optimal`, `multiStateIndepLoss_eq_optimal_iff`,
  `multiStateIndepExpectedLoss_ge_optimal`, `multiStateIndepExpectedLoss_eq_optimal_iff`,
  `multiStateIndepExpectedLoss_closedForm_eq_integral`,
  `multiStateIndepExpectedLoss_closedForm_ge_optimal`,
  `multiStateIndepExpectedLoss_eq_closedForm_iff`, `corollary10_nonvacuity`.

## Formalization Notes

None in this module. On $\mathrm{range}(\mathbf{A})$, the commuted and uncommuted inverse covariance
operators coincide identically, so Corollary 10 holds unconditionally for all $T \ge 1$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2302_01217

section MultiStateIndepLoss

variable {d k : ℕ}

/-- Expected $(T + 1)$-state MMSE objective under Assumption 9 (independent forward and reverse
Gaussian dispersion noises $\overrightarrow{\boldsymbol{\epsilon}},
\overleftarrow{\boldsymbol{\epsilon}} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$) for a linear
model $\mu_{\boldsymbol{\theta}}(\overleftarrow{\mathbf{x}_t}, t) =
\mathbf{W}\overleftarrow{\mathbf{x}_t} + t \mathbf{b}$:
$\mathcal{L}_T^{\mathrm{indep}}(\mathbf{W}, \mathbf{b}) =
\mathbb{E}_{t, \mathbf{z}_0, \overrightarrow{\boldsymbol{\epsilon}},
\overleftarrow{\boldsymbol{\epsilon}}}
[\|\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) -
(\mathbf{W}\overleftarrow{\mathbf{x}_t} + t \mathbf{b})\|^2]$. -/
noncomputable def multiStateIndepLoss (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uniformTimeExpectation T (fun t ↦
    ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (alphaBar β t) • W) * A) *
        (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (alphaBar β t) • W) * A)ᵀ)).trace +
      (alphaStep β t * (1 - alphaBar β (t - 1)) ^ 2 / (1 - alphaBar β t)) *
        (1 : Matrix (Fin d) (Fin d) ℝ).trace +
      (1 - alphaBar β t) * (W * Wᵀ).trace +
      (t : ℝ) ^ 2 * ‖b‖ ^ 2))

/-- Joint Bochner-integral $(T + 1)$-state MMSE objective under Assumption 9 (Corollary 10):
$\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}
\mathbb{E}_{\mathbf{z}_0, \overrightarrow{\boldsymbol{\epsilon}},
\overleftarrow{\boldsymbol{\epsilon}}}
[\|\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) -
\mu_{\boldsymbol{\theta}}(\overleftarrow{\mathbf{x}_t}, t)\|^2]$ using `posteriorMean`,
`forwardMarginalSample`, and `augmentedLinearModel`. -/
noncomputable def multiStateIndepExpectedLoss (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uniformTimeExpectation T (fun t ↦
    ∫ p : EuclideanSpace ℝ (Fin k) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖posteriorMean β t
          (forwardMarginalSample β t (dataSample A p.1) p.2.1) (dataSample A p.1) -
        augmentedLinearModel W b
          (forwardMarginalSample β t (dataSample A p.1) p.2.2) t‖ ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))))

/-- Under $0 \le \alpha_t$ and $0 \le \bar{\alpha}_t < 1$ for $1 \le t \le T$, the joint
Gaussian integral objective `multiStateIndepExpectedLoss` equals `multiStateIndepLoss`. -/
theorem multiStateIndepExpectedLoss_eq_multiStateIndepLoss
    {A : Matrix (Fin d) (Fin k) ℝ} {β : ℕ → ℝ} {T : ℕ}
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepExpectedLoss A β T W b = multiStateIndepLoss A β T W b := by
  rw [multiStateIndepExpectedLoss, multiStateIndepLoss, uniformTimeExpectation_def,
    uniformTimeExpectation_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  set t := s + 1
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le s)
  have htSub : t - 1 = s := Nat.add_sub_cancel s 1
  have h1SubPos : 0 < 1 - alphaBar β t := sub_pos.mpr (hBar1 s hs)
  have hIntegrand :
      (fun p : EuclideanSpace ℝ (Fin k) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ‖posteriorMean β t
            (forwardMarginalSample β t (dataSample A p.1) p.2.1) (dataSample A p.1) -
          augmentedLinearModel W b
            (forwardMarginalSample β t (dataSample A p.1) p.2.2) t‖ ^ 2) =
      (fun p ↦
        ‖matVecMul ((Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A) p.1 +
          matVecMul ((Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
            Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2.1 +
          matVecMul (-(Real.sqrt (1 - alphaBar β t) • W)) p.2.2 +
          (-((t : ℝ) • b))‖ ^ 2) := by
    ext p
    have hPost := posteriorMean_forwardMarginalSample β t ht1 (hα s hs) (hBar0 s hs)
      (hBar1 s hs) (dataSample A p.1) p.2.1
    rw [htSub] at hPost
    rw [hPost, forwardMarginalSample_def, augmentedLinearModel_def, dataSample_def]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, matVecMul_add, matVecMul_smul,
      smul_matVecMul, sub_matVecMul, neg_matVecMul, one_matVecMul, matVecMul_mul]
    congr 1
    abel_nf
  rw [hIntegrand, integral_norm_sq_matVecMul_triple_stdGaussian_prod, htSub]
  have hM₂ :
      ((Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
          Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
          Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
      (alphaStep β t * (1 - alphaBar β s) ^ 2 / (1 - alphaBar β t)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← sq, div_pow, mul_pow, Real.sq_sqrt (hα s hs), Real.sq_sqrt h1SubPos.le]
  have hM₃ :
      (-(Real.sqrt (1 - alphaBar β t) • W)) *
        (-(Real.sqrt (1 - alphaBar β t) • W))ᵀ =
      (1 - alphaBar β t) • (W * Wᵀ) := by
    rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt h1SubPos.le]
  rw [hM₂, hM₃, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, norm_neg, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg t), mul_pow]

/-- Orthogonal excess-loss decomposition for the $(T + 1)$-state independent-noise DDPM objective
around $(\mathbf{W}^*, \mathbf{b}^*) = (\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0})$: for
$\Delta := \mathbf{W} - \bar{\nu}\mathbf{A}\mathbf{A}^T$,
$$\mathcal{L}_T^{\mathrm{indep}}(\mathbf{W}, \mathbf{b}) -
\mathcal{L}_T^{\mathrm{indep}}(\mathbf{W}^*, \mathbf{0}) =
\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}
\left[\bar{\alpha}_t \mathrm{Tr}((\Delta \mathbf{A})(\Delta \mathbf{A})^T) +
(1 - \bar{\alpha}_t)\mathrm{Tr}(\Delta \Delta^T) + t^2 \|\mathbf{b}\|^2\right].$$ -/
theorem multiStateIndepLoss_sub_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    let WOpt := multiStateBarNu β T • (A * Aᵀ)
    let Δ := W - WOpt
    multiStateIndepLoss A β T W b - multiStateIndepLoss A β T WOpt 0 =
      uniformTimeExpectation T (fun t ↦
        alphaBar β t * ((Δ * A) * (Δ * A)ᵀ).trace +
          (1 - alphaBar β t) * (Δ * Δᵀ).trace +
          (t : ℝ) ^ 2 * ‖b‖ ^ 2) := by
  dsimp only
  set νBar := multiStateBarNu β T
  set WOpt := νBar • (A * Aᵀ)
  set Δ := W - WOpt
  have hBarNe : ∀ s ∈ Finset.range T, alphaBar β (s + 1) ≠ 1 :=
    fun s hs ↦ (hBar1 s hs).ne
  have hνBar_eq : νBar =
      uniformTimeExpectation T
        (fun t ↦ alphaBar β (t - 1) * Real.sqrt (alphaStep β t)) :=
    multiStateBarNu_eq hT hBarNe
  have hPA : (A * Aᵀ) * A = A := hA.mul_transpose_mul
  have hW : W = WOpt + Δ := by simp [Δ]
  have hCrossZero :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        (Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
          (1 - alphaBar β (s + 1)) * νBar) = 0 := by
    have hTerm : ∀ s ∈ Finset.range T,
        Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
          (1 - alphaBar β (s + 1)) * νBar =
        alphaBar β s * Real.sqrt (alphaStep β (s + 1)) - νBar := by
      intro s hs
      have hBarSucc : alphaBar β (s + 1) = alphaBar β s * alphaStep β (s + 1) :=
        alphaBar_succ β s
      have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
        rw [hBarSucc]
        exact mul_nonneg (hBar0 s hs) (hα s hs)
      have hSqrtSucc : Real.sqrt (alphaBar β (s + 1)) =
          Real.sqrt (alphaBar β s) * Real.sqrt (alphaStep β (s + 1)) := by
        rw [hBarSucc, Real.sqrt_mul (hBar0 s hs)]
      have hSqSucc : Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1)) =
          alphaBar β (s + 1) := Real.mul_self_sqrt hBarSuccNonneg
      have hSqPrev : Real.sqrt (alphaBar β s) * Real.sqrt (alphaBar β s) =
          alphaBar β s := Real.mul_self_sqrt (hBar0 s hs)
      calc
        Real.sqrt (alphaBar β (s + 1)) *
            (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
            (1 - alphaBar β (s + 1)) * νBar
          = Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β s) -
              (Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1))) * νBar -
              (1 - alphaBar β (s + 1)) * νBar := by ring
        _ = (Real.sqrt (alphaBar β s) * Real.sqrt (alphaBar β s)) *
              Real.sqrt (alphaStep β (s + 1)) -
              alphaBar β (s + 1) * νBar - (1 - alphaBar β (s + 1)) * νBar := by
              rw [hSqSucc, hSqrtSucc]
              ring
        _ = alphaBar β s * Real.sqrt (alphaStep β (s + 1)) - νBar := by
              rw [hSqPrev]
              ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, mul_sub]
    have h1 : (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        alphaBar β s * Real.sqrt (alphaStep β (s + 1)) = νBar := by
      rw [hνBar_eq, uniformTimeExpectation_def]
      simp only [Nat.add_sub_cancel]
    have h2 : (T : ℝ)⁻¹ * ∑ _s ∈ Finset.range T, νBar = νBar :=
      uniformTimeExpectation_const hT νBar
    rw [h1, h2, sub_self]
  rw [multiStateIndepLoss, multiStateIndepLoss, ← uniformTimeExpectation_sub]
  have hStep : ∀ s ∈ Finset.range T,
      let t := s + 1
      ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A) *
          (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A)ᵀ)).trace +
        (alphaStep β t * (1 - alphaBar β (t - 1)) ^ 2 / (1 - alphaBar β t)) *
          (1 : Matrix (Fin d) (Fin d) ℝ).trace +
        (1 - alphaBar β t) * (W * Wᵀ).trace +
        (t : ℝ) ^ 2 * ‖b‖ ^ 2) -
      ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • WOpt) * A) *
          (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • WOpt) * A)ᵀ)).trace +
        (alphaStep β t * (1 - alphaBar β (t - 1)) ^ 2 / (1 - alphaBar β t)) *
          (1 : Matrix (Fin d) (Fin d) ℝ).trace +
        (1 - alphaBar β t) * (WOpt * WOptᵀ).trace +
        (t : ℝ) ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      alphaBar β t * ((Δ * A) * (Δ * A)ᵀ).trace +
        (1 - alphaBar β t) * (Δ * Δᵀ).trace +
        (t : ℝ) ^ 2 * ‖b‖ ^ 2 -
        2 * (Real.sqrt (alphaBar β t) *
          (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β t) * νBar) -
          (1 - alphaBar β t) * νBar) * ((A * Aᵀ) * Δᵀ).trace := by
    intro s hs
    dsimp only
    have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
      rw [alphaBar_succ]
      exact mul_nonneg (hBar0 s hs) (hα s hs)
    have hSqSucc : Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1)) =
        alphaBar β (s + 1) := Real.mul_self_sqrt hBarSuccNonneg
    have hWOptA : WOpt * A = νBar • A := by
      dsimp [WOpt]
      rw [Matrix.smul_mul, hPA]
    have hWA : (Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        Real.sqrt (alphaBar β (s + 1)) • W) * A =
        (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A -
          Real.sqrt (alphaBar β (s + 1)) • (Δ * A) := by
      rw [hW, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.add_mul, hWOptA, smul_add, smul_smul, ← sub_sub, ← sub_smul]
    have hWOptA_diff : (Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        Real.sqrt (alphaBar β (s + 1)) • WOpt) * A =
        (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        hWOptA, smul_smul, ← sub_smul]
    have hTrSymm : (Δ * (A * Aᵀ)).trace = ((A * Aᵀ) * Δᵀ).trace := by
      rw [← trace_transpose (Δ * (A * Aᵀ)), transpose_mul, transpose_mul,
        transpose_transpose]
    have hTr1 :
        ((((Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A -
            Real.sqrt (alphaBar β (s + 1)) • (Δ * A)) *
          ((Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A -
            Real.sqrt (alphaBar β (s + 1)) • (Δ * A))ᵀ)).trace =
        (((Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A) *
          ((Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) • A)ᵀ).trace -
        2 * (Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar)) *
          ((A * Aᵀ) * Δᵀ).trace +
        alphaBar β (s + 1) * ((Δ * A) * (Δ * A)ᵀ).trace := by
      set r := Real.sqrt (alphaBar β (s + 1))
      have hr2 : r * r = alphaBar β (s + 1) := hSqSucc
      have hCrossTr : (A * (Δ * A)ᵀ).trace = ((A * Aᵀ) * Δᵀ).trace := by
        rw [transpose_mul, ← Matrix.mul_assoc]
      have hCrossTr2 : ((Δ * A) * Aᵀ).trace = ((A * Aᵀ) * Δᵀ).trace := by
        rw [Matrix.mul_assoc, hTrSymm]
      simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
        hCrossTr, hCrossTr2, smul_eq_mul]
      rw [mul_sub, mul_sub, ← mul_assoc r r, hr2]
      ring
    have hTr2 :
        (W * Wᵀ).trace =
          (WOpt * WOptᵀ).trace + 2 * νBar * ((A * Aᵀ) * Δᵀ).trace + (Δ * Δᵀ).trace := by
      rw [hW, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      have hWOptT : WOptᵀ = νBar • (A * Aᵀ) := by
        dsimp [WOpt]
        rw [transpose_mul, transpose_transpose]
      have hCross1 : (WOpt * Δᵀ).trace = νBar * ((A * Aᵀ) * Δᵀ).trace := by
        dsimp [WOpt]
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
      have hCross2 : (Δ * WOptᵀ).trace = νBar * ((A * Aᵀ) * Δᵀ).trace := by
        rw [hWOptT, Matrix.mul_smul, trace_smul, smul_eq_mul, hTrSymm]
      rw [trace_add, trace_add, trace_add, hCross1, hCross2]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hWA, hWOptA_diff, hTr1, hTr2, norm_zero]
    ring
  rw [uniformTimeExpectation_def, uniformTimeExpectation_def,
    Finset.sum_congr rfl hStep, Finset.sum_sub_distrib, mul_sub]
  have hCancel :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        2 * (Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
          (1 - alphaBar β (s + 1)) * νBar) * ((A * Aᵀ) * Δᵀ).trace = 0 := by
    have hPull :
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          2 * (Real.sqrt (alphaBar β (s + 1)) *
            (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
            (1 - alphaBar β (s + 1)) * νBar) * ((A * Aᵀ) * Δᵀ).trace =
        (2 * ((A * Aᵀ) * Δᵀ).trace) *
          ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
            (Real.sqrt (alphaBar β (s + 1)) *
              (Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * νBar) -
              (1 - alphaBar β (s + 1)) * νBar)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hPull, hCrossZero, mul_zero]
  rw [hCancel, sub_zero]

/-- Global optimality of $\boldsymbol{\theta}^* = [\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0}]$
for the $(T + 1)$-state DDPM objective under Assumption 9 (Corollary 10): under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $0 \le \alpha_t$, $0 \le \bar{\alpha}_t < 1$ ($T \ne 0$),
$(\mathbf{W}^*, \mathbf{b}^*) = (\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0})$ minimizes
`multiStateIndepLoss A β T W b` over all $\mathbf{W} \in \mathbb{R}^{d \times d}$ and
$\mathbf{b} \in \mathbb{R}^d$. -/
theorem multiStateIndepLoss_ge_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepLoss A β T (multiStateBarNu β T • (A * Aᵀ)) 0 ≤
      multiStateIndepLoss A β T W b := by
  rw [← sub_nonneg, multiStateIndepLoss_sub_optimal hA hT hα hBar0 hBar1 W b,
    uniformTimeExpectation_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦ ?_)
  have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
    rw [alphaBar_succ]
    exact mul_nonneg (hBar0 s hs) (hα s hs)
  have h1SubPos : 0 ≤ 1 - alphaBar β (s + 1) := sub_nonneg.mpr (hBar1 s hs).le
  have hTr1 : 0 ≤ (((W - multiStateBarNu β T • (A * Aᵀ)) * A) *
      ((W - multiStateBarNu β T • (A * Aᵀ)) * A)ᵀ).trace :=
    trace_mul_transpose_nonneg _
  have hTr2 : 0 ≤ ((W - multiStateBarNu β T • (A * Aᵀ)) *
      (W - multiStateBarNu β T • (A * Aᵀ))ᵀ).trace :=
    trace_mul_transpose_nonneg _
  positivity

/-- Uniqueness of the global minimizer $(\mathbf{W}^*, \mathbf{b}^*) =
(\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0})$ for `multiStateIndepLoss A β T`: under the
hypotheses of `multiStateIndepLoss_ge_optimal`, equality holds if and only if
$\mathbf{W} = \bar{\nu}\mathbf{A}\mathbf{A}^T$ and $\mathbf{b} = \mathbf{0}$. -/
theorem multiStateIndepLoss_eq_optimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepLoss A β T W b =
      multiStateIndepLoss A β T (multiStateBarNu β T • (A * Aᵀ)) 0 ↔
      W = multiStateBarNu β T • (A * Aᵀ) ∧ b = 0 := by
  constructor
  · intro hEq
    set WOpt := multiStateBarNu β T • (A * Aᵀ)
    have hDiff := multiStateIndepLoss_sub_optimal hA hT hα hBar0 hBar1 W b
    dsimp only at hDiff
    rw [hEq, sub_self] at hDiff
    have hRes := eq_zero_of_uniformTimeExpectation_trace_add_norm_eq_zero hT hα hBar0 hBar1
      hDiff.symm
    exact ⟨sub_eq_zero.mp hRes.1, hRes.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Global optimality of $\boldsymbol{\theta}^* = [\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0}]$
for the joint Bochner-integral $(T + 1)$-state objective `multiStateIndepExpectedLoss A β T`
under Assumption 9 (Corollary 10). -/
theorem multiStateIndepExpectedLoss_ge_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepExpectedLoss A β T (multiStateBarNu β T • (A * Aᵀ)) 0 ≤
      multiStateIndepExpectedLoss A β T W b := by
  rw [multiStateIndepExpectedLoss_eq_multiStateIndepLoss hα hBar0 hBar1,
    multiStateIndepExpectedLoss_eq_multiStateIndepLoss hα hBar0 hBar1]
  exact multiStateIndepLoss_ge_optimal hA hT hα hBar0 hBar1 W b

/-- Uniqueness of the global minimizer $(\bar{\nu}\mathbf{A}\mathbf{A}^T, \mathbf{0})$ for
the joint Bochner-integral $(T + 1)$-state objective `multiStateIndepExpectedLoss A β T`. -/
theorem multiStateIndepExpectedLoss_eq_optimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepExpectedLoss A β T W b =
      multiStateIndepExpectedLoss A β T (multiStateBarNu β T • (A * Aᵀ)) 0 ↔
      W = multiStateBarNu β T • (A * Aᵀ) ∧ b = 0 := by
  rw [multiStateIndepExpectedLoss_eq_multiStateIndepLoss hα hBar0 hBar1,
    multiStateIndepExpectedLoss_eq_multiStateIndepLoss hα hBar0 hBar1]
  exact multiStateIndepLoss_eq_optimal_iff hA hT hα hBar0 hBar1 W b

/-- Direct Bochner-integral evaluation of `multiStateIndepExpectedLoss` at the Corollary 10
closed-form augmented parameter matrix
`multiStateIndepClosedFormWeights A β T = [multiStateBarNu β T • (A * Aᵀ), 0]`. -/
theorem multiStateIndepExpectedLoss_closedForm_eq_integral
    (A : Matrix (Fin d) (Fin k) ℝ) (β : ℕ → ℝ) (T : ℕ) :
    multiStateIndepExpectedLoss A β T (multiStateBarNu β T • (A * Aᵀ)) 0 =
      uniformTimeExpectation T (fun t ↦
        ∫ p : EuclideanSpace ℝ (Fin k) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          ‖posteriorMean β t
              (forwardMarginalSample β t (dataSample A p.1) p.2.1) (dataSample A p.1) -
            toLp 2 (multiStateIndepClosedFormWeights A β T *ᵥ
              Sum.elim (forwardMarginalSample β t (dataSample A p.1) p.2.2).ofLp
                (fun _ : Unit ↦ (t : ℝ)))‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
            ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
              (stdGaussian (EuclideanSpace ℝ (Fin d)))))) := by
  simp_rw [multiStateIndepClosedFormWeights_action]
  rfl

/-- Corollary 10 (`cor:gen-d-dim-t-states`) formulated directly in terms of the closed-form
augmented parameter matrix `multiStateIndepClosedFormWeights A β T`: the independent-noise
expected MMSE loss of `multiStateIndepClosedFormWeights A β T` bounds `multiStateIndepExpectedLoss`
below for every linear predictor `(W, b)`. -/
theorem multiStateIndepExpectedLoss_closedForm_ge_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    uniformTimeExpectation T (fun t ↦
      ∫ p : EuclideanSpace ℝ (Fin k) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        ‖posteriorMean β t
            (forwardMarginalSample β t (dataSample A p.1) p.2.1) (dataSample A p.1) -
          toLp 2 (multiStateIndepClosedFormWeights A β T *ᵥ
            Sum.elim (forwardMarginalSample β t (dataSample A p.1) p.2.2).ofLp
              (fun _ : Unit ↦ (t : ℝ)))‖ ^ 2
        ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d)))))) ≤
      multiStateIndepExpectedLoss A β T W b := by
  rw [← multiStateIndepExpectedLoss_closedForm_eq_integral]
  exact multiStateIndepExpectedLoss_ge_optimal hA hT hα hBar0 hBar1 W b

/-- Uniqueness in Corollary 10 formulated directly against `multiStateIndepClosedFormWeights A β T`:
a linear predictor `(W, b)` attains the minimum independent-noise expected MMSE loss of
`multiStateIndepClosedFormWeights A β T` if and only if
$\mathbf{W} = \bar{\nu}\mathbf{A}\mathbf{A}^T$ and $\mathbf{b} = \mathbf{0}$. -/
theorem multiStateIndepExpectedLoss_eq_closedForm_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateIndepExpectedLoss A β T W b =
      uniformTimeExpectation T (fun t ↦
        ∫ p : EuclideanSpace ℝ (Fin k) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          ‖posteriorMean β t
              (forwardMarginalSample β t (dataSample A p.1) p.2.1) (dataSample A p.1) -
            toLp 2 (multiStateIndepClosedFormWeights A β T *ᵥ
              Sum.elim (forwardMarginalSample β t (dataSample A p.1) p.2.2).ofLp
                (fun _ : Unit ↦ (t : ℝ)))‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
            ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
              (stdGaussian (EuclideanSpace ℝ (Fin d)))))) ↔
      W = multiStateBarNu β T • (A * Aᵀ) ∧ b = 0 := by
  rw [← multiStateIndepExpectedLoss_closedForm_eq_integral]
  exact multiStateIndepExpectedLoss_eq_optimal_iff hA hT hα hBar0 hBar1 W b

/-- Non-vacuity witness for Corollary 10 (`cor:gen-d-dim-t-states`): there exists a concrete
non-degenerate $(T + 1)$-state model ($d = 2, k = 1, T = 2$, $\mathbf{A} = [1; 0]$,
$\beta_0 = 0, \beta_1 = \beta_2 = 1/2$) satisfying `IsOrthonormalModel A`, all schedule hypotheses,
$\bar{\nu} > 0$, nonzero closed-form weight matrix $\bar{\nu}\mathbf{A}\mathbf{A}^T$, and
strict suboptimality of $(\mathbf{0}, \mathbf{0})$ under `multiStateIndepExpectedLoss`. -/
theorem corollary10_nonvacuity :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    let β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
    IsOrthonormalModel A ∧
      β 0 = 0 ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1) ∧
      (∀ s ∈ Finset.range 2, 0 ≤ alphaStep β (s + 1)) ∧
      (∀ s ∈ Finset.range 2, 0 ≤ alphaBar β s) ∧
      (∀ s ∈ Finset.range 2, alphaBar β (s + 1) < 1) ∧
      0 < multiStateBarNu β 2 ∧
      multiStateBarNu β 2 • (A * Aᵀ) ≠ 0 ∧
      multiStateIndepExpectedLoss A β 2 (multiStateBarNu β 2 • (A * Aᵀ)) 0 <
        multiStateIndepExpectedLoss A β 2 0 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  set β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
  have hA : IsOrthonormalModel A := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply]
  have hSched : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1 := by
    intro t ht1 ht2
    interval_cases t <;> simp [β] <;> norm_num
  have hα : ∀ s ∈ Finset.range 2, 0 ≤ alphaStep β (s + 1) := by
    intro s _
    simp only [alphaStep_def, β]
    norm_num
  have hBar1 : alphaBar β 1 = (1 : ℝ) / 2 := by
    simp [alphaBar_succ, alphaBar_zero, alphaStep_def, β]
    norm_num
  have hBar2 : alphaBar β 2 = (1 : ℝ) / 4 := by
    rw [alphaBar_succ, hBar1]
    simp [alphaStep_def, β]
    norm_num
  have hBar0 : ∀ s ∈ Finset.range 2, 0 ≤ alphaBar β s := by
    intro s hs
    rw [Finset.mem_range] at hs
    interval_cases s
    · simp
    · rw [hBar1]; norm_num
  have hBarLt : ∀ s ∈ Finset.range 2, alphaBar β (s + 1) < 1 := by
    intro s hs
    rw [Finset.mem_range] at hs
    interval_cases s
    · rw [zero_add, hBar1]; norm_num
    · rw [one_add_one_eq_two, hBar2]; norm_num
  have hBarNe1 : ∀ s ∈ Finset.range 2, alphaBar β (s + 1) ≠ 1 :=
    fun s hs ↦ (hBarLt s hs).ne
  have hAlphaStep1 : alphaStep β 1 = (1 : ℝ) / 2 := by
    simp only [alphaStep_def, β, one_ne_zero, ↓reduceIte]
    norm_num
  have hAlphaStep2 : alphaStep β 2 = (1 : ℝ) / 2 := by
    simp only [alphaStep_def, β, OfNat.ofNat_ne_zero, ↓reduceIte]
    norm_num
  have h2Sub1 : (2 : ℕ) - 1 = 1 := rfl
  have hBarNuPos : 0 < multiStateBarNu β 2 := by
    rw [multiStateBarNu_eq (by norm_num) hBarNe1, uniformTimeExpectation_def,
      Finset.sum_range_succ, Finset.sum_range_one, zero_add, one_add_one_eq_two]
    simp only [Nat.sub_self, alphaBar_zero, h2Sub1, hBar1, hAlphaStep1,
      hAlphaStep2, one_mul]
    have hSqrt : 0 < Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hMatNeZero : multiStateBarNu β 2 • (A * Aᵀ) ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 0) 0
    have hAA00 : (A * Aᵀ) 0 0 = 1 := by simp [A, Matrix.mul_apply]
    simp only [Matrix.smul_apply, hAA00, smul_eq_mul, mul_one, Matrix.zero_apply] at hEntry
    exact hBarNuPos.ne' hEntry
  have hLe := multiStateIndepExpectedLoss_ge_optimal hA (T := 2) (by norm_num)
    hα hBar0 hBarLt 0 0
  have hNe :
      multiStateIndepExpectedLoss A β 2 (multiStateBarNu β 2 • (A * Aᵀ)) 0 ≠
        multiStateIndepExpectedLoss A β 2 0 0 := by
    intro hEq
    have hUniq := (multiStateIndepExpectedLoss_eq_optimal_iff hA (T := 2) (by norm_num)
      hα hBar0 hBarLt 0 0).mp hEq.symm
    exact hMatNeZero hUniq.1.symm
  exact ⟨hA, rfl, hSched, hα, hBar0, hBarLt, hBarNuPos, hMatNeZero, lt_of_le_of_ne hLe hNe⟩

end MultiStateIndepLoss

end Papers.arxiv_2302_01217

end
