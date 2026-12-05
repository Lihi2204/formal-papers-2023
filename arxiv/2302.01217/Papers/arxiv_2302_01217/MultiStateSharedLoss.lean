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
# Shared-Noise Multi-State DDPM MMSE Optimization (`arXiv:2302.01217v1`)

This module formalizes the $(T + 1)$-state shared-noise DDPM training objective, global MMSE
optimality, uniqueness, and Theorem 8 expectation–inverse commutation analysis from Section 3.2.4
and Appendix A.5 of Rout, Parulekar, Caramanis, and Shakkottai (`arXiv:2302.01217v1`):

1. **Joint Bochner-Integral and Closed-Form Shared-Noise Loss**:
   - `multiStateSharedExpectedLoss`: the discrete-time uniform expectation over
     $t \in \{1, \dots, T\}$ of the joint Gaussian Bochner integral
     $\mathbb{E}_{\mathbf{z}_0, \boldsymbol{\epsilon}}
     [\|\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) -
     \mu_{\boldsymbol{\theta}}(\overrightarrow{\mathbf{x}_t}, t)\|^2]$.
   - `multiStateSharedLoss` and `multiStateSharedExpectedLoss_eq_multiStateSharedLoss`: exact
     evaluation to the matrix trace objective.
2. **Exact Uncommuted Global MMSE Optimality & Uniqueness**:
   - Orthogonal excess-loss decomposition `multiStateSharedLoss_sub_exactOptimal` around
     $(\mathbf{W}_{\mathrm{exact}}^*, \mathbf{b}^*) =
     (\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d,
     \mathbf{0})$.
   - Global optimality (`multiStateLoss_ge_exactOptimal`,
     `multiStateSharedExpectedLoss_ge_exactOptimal`) and uniqueness
     (`multiStateLoss_eq_exactOptimal_iff`,
     `multiStateSharedExpectedLoss_eq_exactOptimal_iff`).
3. **Theorem 8 Expectation–Inverse Commutation Counterexample & Disproof**:
   - `multiState_commuted_inv_counterexample`: explicit $T = 2, d = 2, k = 1$ valid instance
     ($\beta_0 = 0, \beta_1 = \beta_2 = 1/2$) demonstrating that the Appendix A.5 commuted formula
     $\nu\mathbf{A}\mathbf{A}^T + \gamma\mathbf{I}_2$ strictly fails to minimize
     `multiStateSharedExpectedLoss` when $k < d$ and $\bar{\alpha}_t$ is non-constant.
   - `theorem8_commuted_formula_false` and `theorem8_exact_nonvacuity`: public standard-axioms
     disproof of the Theorem 8 commuted optimality claim and standing-hypothesis non-vacuity witness
     for the exact uncommuted minimizer.

## Main declarations

* `Papers.arxiv_2302_01217.multiStateSharedLoss`
* `Papers.arxiv_2302_01217.multiStateSharedExpectedLoss`
* `Papers.arxiv_2302_01217.multiStateSharedExpectedLoss_eq_multiStateSharedLoss`
* `Papers.arxiv_2302_01217.multiStateSharedLoss_sub_exactOptimal`
* `Papers.arxiv_2302_01217.multiStateLoss_ge_exactOptimal`
* `Papers.arxiv_2302_01217.multiStateLoss_eq_exactOptimal_iff`
* `Papers.arxiv_2302_01217.multiStateSharedExpectedLoss_ge_exactOptimal`
* `Papers.arxiv_2302_01217.multiStateSharedExpectedLoss_eq_exactOptimal_iff`
* `Papers.arxiv_2302_01217.multiState_commuted_inv_counterexample`
* `Papers.arxiv_2302_01217.theorem8_commuted_formula_false`
* `Papers.arxiv_2302_01217.theorem8_exact_nonvacuity`

## Source correspondence

* Section 3.2.4 (`subsec:main-slow-jump`), Theorem 8 (`thm:gen-d-dim-t-states`) & Appendix A.5
  (`subsec:prf-thm-gen-d-dim-t-state`): `multiStateSharedLoss`, `multiStateSharedExpectedLoss`,
  `multiStateSharedExpectedLoss_eq_multiStateSharedLoss`, `multiStateSharedLoss_sub_exactOptimal`,
  `multiStateLoss_ge_exactOptimal`, `multiStateLoss_eq_exactOptimal_iff`,
  `multiStateSharedExpectedLoss_ge_exactOptimal`,
  `multiStateSharedExpectedLoss_eq_exactOptimal_iff`, `multiState_commuted_inv_counterexample`,
  `theorem8_commuted_formula_false`, `theorem8_exact_nonvacuity`.

## Formalization Notes

* In `arXiv:2302.01217v1`, Appendix A.5 (`subsec:prf-thm-gen-d-dim-t-state`, lines 1885–1969)
  commutes $\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}$ with matrix inversion, yielding an
  orthogonal-complement scalar $\gamma$ that differs from $\gamma_{\mathrm{exact}}$ whenever
  $k < d$ and $T \ge 2$ with non-constant $\bar{\alpha}_t$
  (`multiState_commuted_inv_counterexample`, `theorem8_commuted_formula_false`). The exact global
  MMSE minimizer is proved in `multiStateSharedExpectedLoss_ge_exactOptimal` and
  `multiStateSharedExpectedLoss_eq_exactOptimal_iff`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2302_01217

section MultiStateSharedLoss

variable {d k : ℕ}

/-- Expected $(T + 1)$-state MMSE objective when forward and reverse states share the same
dispersion noise $\boldsymbol{\epsilon}$ (Theorem 8 setting):
$\mathcal{L}_T(\mathbf{W}, \mathbf{b}) =
\mathbb{E}_{t, \mathbf{z}_0, \boldsymbol{\epsilon}}
[\|\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) -
(\mathbf{W}\overrightarrow{\mathbf{x}_t} + t \mathbf{b})\|^2]$. -/
noncomputable def multiStateSharedLoss (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uniformTimeExpectation T (fun t ↦
    ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (alphaBar β t) • W) * A) *
        (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (alphaBar β t) • W) * A)ᵀ)).trace +
      (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
            Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (1 - alphaBar β t) • W) *
        (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
            Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Real.sqrt (1 - alphaBar β t) • W)ᵀ)).trace +
      (t : ℝ) ^ 2 * ‖b‖ ^ 2))

/-- Joint Bochner-integral $(T + 1)$-state MMSE objective for Theorem 8 (`thm:gen-d-dim-t-states`):
$\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}
\mathbb{E}_{\mathbf{z}_0, \boldsymbol{\epsilon}}
[\|\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) -
\mu_{\boldsymbol{\theta}}(\overrightarrow{\mathbf{x}_t}, t)\|^2]$ using `posteriorMean`,
`forwardMarginalSample`, and `augmentedLinearModel`. -/
noncomputable def multiStateSharedExpectedLoss (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (T : ℕ) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uniformTimeExpectation T (fun t ↦
    ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d),
      ‖posteriorMean β t
          (forwardMarginalSample β t (dataSample A p.1) p.2) (dataSample A p.1) -
        augmentedLinearModel W b
          (forwardMarginalSample β t (dataSample A p.1) p.2) t‖ ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))))

/-- Under $0 \le \alpha_t$ and $0 \le \bar{\alpha}_t < 1$ for $1 \le t \le T$, the joint
Gaussian integral objective `multiStateSharedExpectedLoss` equals `multiStateSharedLoss`. -/
theorem multiStateSharedExpectedLoss_eq_multiStateSharedLoss
    {A : Matrix (Fin d) (Fin k) ℝ} {β : ℕ → ℝ} {T : ℕ}
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateSharedExpectedLoss A β T W b = multiStateSharedLoss A β T W b := by
  rw [multiStateSharedExpectedLoss, multiStateSharedLoss, uniformTimeExpectation_def,
    uniformTimeExpectation_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  set t := s + 1
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le s)
  have htSub : t - 1 = s := Nat.add_sub_cancel s 1
  have hIntegrand :
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦
        ‖posteriorMean β t
            (forwardMarginalSample β t (dataSample A p.1) p.2) (dataSample A p.1) -
          augmentedLinearModel W b
            (forwardMarginalSample β t (dataSample A p.1) p.2) t‖ ^ 2) =
      (fun p ↦
        ‖matVecMul ((Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A) p.1 +
          matVecMul ((Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (1 - alphaBar β t) • W) p.2 +
          (-((t : ℝ) • b))‖ ^ 2) := by
    ext p
    have hPost := posteriorMean_forwardMarginalSample β t ht1 (hα s hs) (hBar0 s hs)
      (hBar1 s hs) (dataSample A p.1) p.2
    rw [htSub] at hPost
    rw [hPost, forwardMarginalSample_def, augmentedLinearModel_def, dataSample_def]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, matVecMul_add, matVecMul_smul,
      smul_matVecMul, sub_matVecMul, one_matVecMul, matVecMul_mul]
    congr 1
    abel_nf
  rw [hIntegrand, integral_norm_sq_matVecMul_add_stdGaussian_prod, htSub]
  simp only [norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t), mul_pow]

/-- Orthogonal excess-loss decomposition for the $(T + 1)$-state shared-noise DDPM objective
around $(\mathbf{W}_{\mathrm{exact}}^*, \mathbf{b}^*) =
(\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d, \mathbf{0})$:
for $\Delta := \mathbf{W} - \mathbf{W}_{\mathrm{exact}}^*$,
$$\mathcal{L}_T(\mathbf{W}, \mathbf{b}) -
\mathcal{L}_T(\mathbf{W}_{\mathrm{exact}}^*, \mathbf{0}) =
\mathbb{E}_{t \sim \mathrm{Uniform}\{1, \dots, T\}}
\left[\bar{\alpha}_t \mathrm{Tr}((\Delta \mathbf{A})(\Delta \mathbf{A})^T) +
(1 - \bar{\alpha}_t)\mathrm{Tr}(\Delta \Delta^T) + t^2 \|\mathbf{b}\|^2\right].$$ -/
theorem multiStateSharedLoss_sub_exactOptimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    let WOpt := multiStateExactNu β T • (A * Aᵀ) +
      multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)
    let Δ := W - WOpt
    multiStateSharedLoss A β T W b - multiStateSharedLoss A β T WOpt 0 =
      uniformTimeExpectation T (fun t ↦
        alphaBar β t * ((Δ * A) * (Δ * A)ᵀ).trace +
          (1 - alphaBar β t) * (Δ * Δᵀ).trace +
          (t : ℝ) ^ 2 * ‖b‖ ^ 2) := by
  dsimp only
  set WOpt := multiStateExactNu β T • (A * Aᵀ) +
    multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)
  set Δ := W - WOpt
  have hPA : (A * Aᵀ) * A = A := hA.mul_transpose_mul
  have hW : W = WOpt + Δ := by simp [Δ]
  have hDenomPos : 0 < uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t) := by
    rw [uniformTimeExpectation_def]
    have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (Nat.pos_of_ne_zero hT)
    have hSumPos : 0 < ∑ s ∈ Finset.range T, (1 - alphaBar β (s + 1)) :=
      lt_of_lt_of_le (sub_pos.mpr (hBar1 0 h0_mem))
        (Finset.single_le_sum (fun s hs ↦ sub_nonneg.mpr (hBar1 s hs).le) h0_mem)
    have hTPos : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT))
    positivity
  have hNuAddGamma :
      multiStateExactNu β T + multiStateExactGamma β T =
        uniformTimeExpectation T (fun t ↦ Real.sqrt (alphaStep β t)) := by
    rw [multiStateExactNu_def, sub_add_cancel]
  have hCross1 :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        (Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) -
            Real.sqrt (alphaBar β (s + 1)) *
              (multiStateExactNu β T + multiStateExactGamma β T)) +
        Real.sqrt (1 - alphaBar β (s + 1)) *
          (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1)) -
            Real.sqrt (1 - alphaBar β (s + 1)) *
              (multiStateExactNu β T + multiStateExactGamma β T))) = 0 := by
    have hSimp : ∀ s ∈ Finset.range T,
        Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) -
            Real.sqrt (alphaBar β (s + 1)) *
              (multiStateExactNu β T + multiStateExactGamma β T)) +
        Real.sqrt (1 - alphaBar β (s + 1)) *
          (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1)) -
            Real.sqrt (1 - alphaBar β (s + 1)) *
              (multiStateExactNu β T + multiStateExactGamma β T)) =
        Real.sqrt (alphaStep β (s + 1)) -
          (multiStateExactNu β T + multiStateExactGamma β T) := by
      intro s hs
      have hBarSucc : alphaBar β (s + 1) = alphaBar β s * alphaStep β (s + 1) :=
        alphaBar_succ β s
      have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
        rw [hBarSucc]
        exact mul_nonneg (hBar0 s hs) (hα s hs)
      have h1SubPos : 0 < 1 - alphaBar β (s + 1) := sub_pos.mpr (hBar1 s hs)
      have hSqrt1SubNe : Real.sqrt (1 - alphaBar β (s + 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr h1SubPos
      have hSqrtSucc : Real.sqrt (alphaBar β (s + 1)) =
          Real.sqrt (alphaBar β s) * Real.sqrt (alphaStep β (s + 1)) := by
        rw [hBarSucc, Real.sqrt_mul (hBar0 s hs)]
      have hSqSucc : Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1)) =
          alphaBar β (s + 1) := Real.mul_self_sqrt hBarSuccNonneg
      have hSqPrev : Real.sqrt (alphaBar β s) * Real.sqrt (alphaBar β s) =
          alphaBar β s := Real.mul_self_sqrt (hBar0 s hs)
      have hSq1Sub :
          Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1)) =
          1 - alphaBar β (s + 1) := Real.mul_self_sqrt h1SubPos.le
      have hDivCancel :
          Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1))) =
          Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) :=
        mul_div_cancel₀ _ hSqrt1SubNe
      calc
        Real.sqrt (alphaBar β (s + 1)) *
            (Real.sqrt (alphaBar β s) -
              Real.sqrt (alphaBar β (s + 1)) *
                (multiStateExactNu β T + multiStateExactGamma β T)) +
          Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β (s + 1)) -
              Real.sqrt (1 - alphaBar β (s + 1)) *
                (multiStateExactNu β T + multiStateExactGamma β T))
          = Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β s) -
              (Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1))) *
                (multiStateExactNu β T + multiStateExactGamma β T) +
              Real.sqrt (1 - alphaBar β (s + 1)) *
                (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                  Real.sqrt (1 - alphaBar β (s + 1))) -
              (Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1))) *
                (multiStateExactNu β T + multiStateExactGamma β T) := by ring
        _ = (Real.sqrt (alphaBar β s) * Real.sqrt (alphaBar β s)) *
              Real.sqrt (alphaStep β (s + 1)) -
              alphaBar β (s + 1) * (multiStateExactNu β T + multiStateExactGamma β T) +
              Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) -
              (1 - alphaBar β (s + 1)) *
                (multiStateExactNu β T + multiStateExactGamma β T) := by
              rw [hSqSucc, hSq1Sub, hDivCancel, hSqrtSucc]
              ring
        _ = Real.sqrt (alphaStep β (s + 1)) -
              (multiStateExactNu β T + multiStateExactGamma β T) := by
              rw [hSqPrev]
              ring
    rw [Finset.sum_congr rfl hSimp, Finset.sum_sub_distrib, mul_sub]
    have h1 : (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T, Real.sqrt (alphaStep β (s + 1)) =
        multiStateExactNu β T + multiStateExactGamma β T := by
      rw [hNuAddGamma, uniformTimeExpectation_def]
    have h2 : (T : ℝ)⁻¹ * ∑ _s ∈ Finset.range T,
        (multiStateExactNu β T + multiStateExactGamma β T) =
        multiStateExactNu β T + multiStateExactGamma β T :=
      uniformTimeExpectation_const hT _
    rw [h1, h2, sub_self]
  have hCross2 :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        Real.sqrt (1 - alphaBar β (s + 1)) *
          (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1)) -
            Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T) = 0 := by
    have hSimp : ∀ s ∈ Finset.range T,
        Real.sqrt (1 - alphaBar β (s + 1)) *
          (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1)) -
            Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T) =
        Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) -
          (1 - alphaBar β (s + 1)) * multiStateExactGamma β T := by
      intro s hs
      have h1SubPos : 0 < 1 - alphaBar β (s + 1) := sub_pos.mpr (hBar1 s hs)
      have hSqrt1SubNe : Real.sqrt (1 - alphaBar β (s + 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr h1SubPos
      have hSq1Sub :
          Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1)) =
          1 - alphaBar β (s + 1) := Real.mul_self_sqrt h1SubPos.le
      have hDivCancel :
          Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1))) =
          Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) :=
        mul_div_cancel₀ _ hSqrt1SubNe
      calc
        Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β (s + 1)) -
              Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T)
          = Real.sqrt (1 - alphaBar β (s + 1)) *
              (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β (s + 1))) -
            (Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1))) *
              multiStateExactGamma β T := by ring
        _ = Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) -
              (1 - alphaBar β (s + 1)) * multiStateExactGamma β T := by
              rw [hDivCancel, hSq1Sub]
    rw [Finset.sum_congr rfl hSimp, Finset.sum_sub_distrib, mul_sub]
    have h2 :
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          (1 - alphaBar β (s + 1)) * multiStateExactGamma β T =
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) := by
      rw [← Finset.sum_mul, ← mul_assoc]
      change uniformTimeExpectation T (fun t ↦ 1 - alphaBar β t) *
        multiStateExactGamma β T = _
      rw [multiStateExactGamma_def, mul_inv_cancel_left₀ hDenomPos.ne',
        uniformTimeExpectation_def]
      simp only [Nat.add_sub_cancel]
    rw [h2, sub_self]
  rw [multiStateSharedLoss, multiStateSharedLoss, ← uniformTimeExpectation_sub]
  have hStep : ∀ s ∈ Finset.range T,
      let t := s + 1
      ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A) *
          (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • W) * A)ᵀ)).trace +
        (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
              Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (1 - alphaBar β t) • W) *
          (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
              Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (1 - alphaBar β t) • W)ᵀ)).trace +
        (t : ℝ) ^ 2 * ‖b‖ ^ 2) -
      ((((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • WOpt) * A) *
          (((Real.sqrt (alphaBar β (t - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (alphaBar β t) • WOpt) * A)ᵀ)).trace +
        (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
              Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (1 - alphaBar β t) • WOpt) *
          (((Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
              Real.sqrt (1 - alphaBar β t)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            Real.sqrt (1 - alphaBar β t) • WOpt)ᵀ)).trace +
        (t : ℝ) ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      alphaBar β t * ((Δ * A) * (Δ * A)ᵀ).trace +
        (1 - alphaBar β t) * (Δ * Δᵀ).trace +
        (t : ℝ) ^ 2 * ‖b‖ ^ 2 -
        2 * (Real.sqrt (alphaBar β t) *
          (Real.sqrt (alphaBar β s) -
            Real.sqrt (alphaBar β t) *
              (multiStateExactNu β T + multiStateExactGamma β T)) +
          Real.sqrt (1 - alphaBar β t) *
            (Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β t) -
              Real.sqrt (1 - alphaBar β t) *
                (multiStateExactNu β T + multiStateExactGamma β T))) *
          ((A * Aᵀ) * Δᵀ).trace -
        2 * (Real.sqrt (1 - alphaBar β t) *
          (Real.sqrt (alphaStep β t) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β t) -
            Real.sqrt (1 - alphaBar β t) * multiStateExactGamma β T)) *
          (((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) * Δᵀ).trace := by
    intro s hs
    dsimp only
    have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
      rw [alphaBar_succ]
      exact mul_nonneg (hBar0 s hs) (hα s hs)
    have h1SubPos : 0 < 1 - alphaBar β (s + 1) := sub_pos.mpr (hBar1 s hs)
    have hSqSucc : Real.sqrt (alphaBar β (s + 1)) * Real.sqrt (alphaBar β (s + 1)) =
        alphaBar β (s + 1) := Real.mul_self_sqrt hBarSuccNonneg
    have hSq1Sub :
        Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1)) =
        1 - alphaBar β (s + 1) := Real.mul_self_sqrt h1SubPos.le
    have hWOptA : WOpt * A =
        (multiStateExactNu β T + multiStateExactGamma β T) • A := by
      dsimp [WOpt]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hPA,
        ← add_smul]
    set cSum := multiStateExactNu β T + multiStateExactGamma β T
    set cGam := multiStateExactGamma β T
    set a1 := Real.sqrt (alphaBar β s) - Real.sqrt (alphaBar β (s + 1)) * cSum
    set r1 := Real.sqrt (alphaBar β (s + 1))
    set q := Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
      Real.sqrt (1 - alphaBar β (s + 1))
    set r2 := Real.sqrt (1 - alphaBar β (s + 1))
    have hWA : (Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        r1 • W) * A = a1 • A - r1 • (Δ * A) := by
      rw [hW, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.add_mul, hWOptA, smul_add, smul_smul, ← sub_sub, ← sub_smul]
    have hWOptA_diff : (Real.sqrt (alphaBar β s) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        r1 • WOpt) * A = a1 • A := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        hWOptA, smul_smul, ← sub_smul]
    have hTrSymm : (Δ * (A * Aᵀ)).trace = ((A * Aᵀ) * Δᵀ).trace := by
      rw [← trace_transpose (Δ * (A * Aᵀ)), transpose_mul, transpose_mul,
        transpose_transpose]
    have hTr1 :
        (((a1 • A - r1 • (Δ * A)) * (a1 • A - r1 • (Δ * A))ᵀ)).trace =
          ((a1 • A) * (a1 • A)ᵀ).trace -
            2 * (r1 * a1) * ((A * Aᵀ) * Δᵀ).trace +
            alphaBar β (s + 1) * ((Δ * A) * (Δ * A)ᵀ).trace := by
      have hCrossTr : (A * (Δ * A)ᵀ).trace = ((A * Aᵀ) * Δᵀ).trace := by
        rw [transpose_mul, ← Matrix.mul_assoc]
      have hCrossTr2 : ((Δ * A) * Aᵀ).trace = ((A * Aᵀ) * Δᵀ).trace := by
        rw [Matrix.mul_assoc, hTrSymm]
      simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
        hCrossTr, hCrossTr2, smul_eq_mul]
      rw [mul_sub, mul_sub, ← mul_assoc r1 r1, hSqSucc]
      ring
    set BOpt := q • (1 : Matrix (Fin d) (Fin d) ℝ) - r2 • WOpt
    have hW2 : q • (1 : Matrix (Fin d) (Fin d) ℝ) - r2 • W = BOpt - r2 • Δ := by
      dsimp [BOpt]
      rw [hW, smul_add, sub_add_eq_sub_sub]
    have hBOptCross :
        (BOpt * Δᵀ).trace =
          (q - r2 * cSum) * ((A * Aᵀ) * Δᵀ).trace +
            (q - r2 * cGam) * (((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) * Δᵀ).trace := by
      have hBOptEq :
          BOpt = (q - r2 * cSum) • (A * Aᵀ) +
            (q - r2 * cGam) • ((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) := by
        dsimp [BOpt, WOpt, cSum, cGam]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hBOptEq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    have hBOptCross2 : (Δ * BOptᵀ).trace = (BOpt * Δᵀ).trace := by
      rw [← trace_transpose (Δ * BOptᵀ), transpose_mul, transpose_transpose]
    have hTr2 :
        (((BOpt - r2 • Δ) * (BOpt - r2 • Δ)ᵀ)).trace =
          (BOpt * BOptᵀ).trace - 2 * r2 * (BOpt * Δᵀ).trace +
            (1 - alphaBar β (s + 1)) * (Δ * Δᵀ).trace := by
      simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
        hBOptCross2, smul_eq_mul]
      rw [mul_sub, ← mul_assoc r2 r2, hSq1Sub]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hWA, hWOptA_diff, hW2, hTr1, hTr2, hBOptCross, norm_zero]
    ring
  rw [uniformTimeExpectation_def, uniformTimeExpectation_def,
    Finset.sum_congr rfl hStep, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    mul_sub, mul_sub]
  have hCancel1 :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        2 * (Real.sqrt (alphaBar β (s + 1)) *
          (Real.sqrt (alphaBar β s) -
            Real.sqrt (alphaBar β (s + 1)) *
              (multiStateExactNu β T + multiStateExactGamma β T)) +
          Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β (s + 1)) -
              Real.sqrt (1 - alphaBar β (s + 1)) *
                (multiStateExactNu β T + multiStateExactGamma β T))) *
          ((A * Aᵀ) * Δᵀ).trace = 0 := by
    have hPull :
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          2 * (Real.sqrt (alphaBar β (s + 1)) *
            (Real.sqrt (alphaBar β s) -
              Real.sqrt (alphaBar β (s + 1)) *
                (multiStateExactNu β T + multiStateExactGamma β T)) +
            Real.sqrt (1 - alphaBar β (s + 1)) *
              (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                  Real.sqrt (1 - alphaBar β (s + 1)) -
                Real.sqrt (1 - alphaBar β (s + 1)) *
                  (multiStateExactNu β T + multiStateExactGamma β T))) *
            ((A * Aᵀ) * Δᵀ).trace =
        (2 * ((A * Aᵀ) * Δᵀ).trace) *
          ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
            (Real.sqrt (alphaBar β (s + 1)) *
              (Real.sqrt (alphaBar β s) -
                Real.sqrt (alphaBar β (s + 1)) *
                  (multiStateExactNu β T + multiStateExactGamma β T)) +
              Real.sqrt (1 - alphaBar β (s + 1)) *
                (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                    Real.sqrt (1 - alphaBar β (s + 1)) -
                  Real.sqrt (1 - alphaBar β (s + 1)) *
                    (multiStateExactNu β T + multiStateExactGamma β T)))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hPull, hCross1, mul_zero]
  have hCancel2 :
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        2 * (Real.sqrt (1 - alphaBar β (s + 1)) *
          (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
              Real.sqrt (1 - alphaBar β (s + 1)) -
            Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T)) *
          (((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) * Δᵀ).trace = 0 := by
    have hPull :
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
          2 * (Real.sqrt (1 - alphaBar β (s + 1)) *
            (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                Real.sqrt (1 - alphaBar β (s + 1)) -
              Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T)) *
            (((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) * Δᵀ).trace =
        (2 * (((1 : Matrix (Fin d) (Fin d) ℝ) - A * Aᵀ) * Δᵀ).trace) *
          ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
            Real.sqrt (1 - alphaBar β (s + 1)) *
              (Real.sqrt (alphaStep β (s + 1)) * (1 - alphaBar β s) /
                  Real.sqrt (1 - alphaBar β (s + 1)) -
                Real.sqrt (1 - alphaBar β (s + 1)) * multiStateExactGamma β T)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hPull, hCross2, mul_zero]
  rw [hCancel1, hCancel2, sub_zero, sub_zero]

/-- Global MMSE optimality of
$(\mathbf{W}_{\mathrm{exact}}^*, \mathbf{b}^*) =
(\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d, \mathbf{0})$
for the $(T + 1)$-state shared-noise objective `multiStateSharedLoss A β T W b`. -/
theorem multiStateLoss_ge_exactOptimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateSharedLoss A β T
      (multiStateExactNu β T • (A * Aᵀ) +
        multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ≤
      multiStateSharedLoss A β T W b := by
  rw [← sub_nonneg, multiStateSharedLoss_sub_exactOptimal hA hT hα hBar0 hBar1 W b,
    uniformTimeExpectation_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦ ?_)
  have hBarSuccNonneg : 0 ≤ alphaBar β (s + 1) := by
    rw [alphaBar_succ]
    exact mul_nonneg (hBar0 s hs) (hα s hs)
  have h1SubPos : 0 ≤ 1 - alphaBar β (s + 1) := sub_nonneg.mpr (hBar1 s hs).le
  set Δ := W - (multiStateExactNu β T • (A * Aᵀ) +
    multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hTr1 : 0 ≤ ((Δ * A) * (Δ * A)ᵀ).trace := trace_mul_transpose_nonneg _
  have hTr2 : 0 ≤ (Δ * Δᵀ).trace := trace_mul_transpose_nonneg _
  positivity

/-- Uniqueness of the global minimizer $(\mathbf{W}_{\mathrm{exact}}^*, \mathbf{b}^*) =
(\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d, \mathbf{0})$
for `multiStateSharedLoss A β T`: under the hypotheses of `multiStateLoss_ge_exactOptimal`,
equality holds if and only if
$\mathbf{W} = \nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d$
and $\mathbf{b} = \mathbf{0}$. -/
theorem multiStateLoss_eq_exactOptimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateSharedLoss A β T W b =
      multiStateSharedLoss A β T
        (multiStateExactNu β T • (A * Aᵀ) +
          multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ↔
      W = multiStateExactNu β T • (A * Aᵀ) +
          multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
        b = 0 := by
  constructor
  · intro hEq
    have hDiff := multiStateSharedLoss_sub_exactOptimal hA hT hα hBar0 hBar1 W b
    dsimp only at hDiff
    rw [hEq, sub_self] at hDiff
    have hRes := eq_zero_of_uniformTimeExpectation_trace_add_norm_eq_zero hT hα hBar0 hBar1
      hDiff.symm
    exact ⟨sub_eq_zero.mp hRes.1, hRes.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Global MMSE optimality of
$(\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d, \mathbf{0})$
for the joint Bochner-integral $(T + 1)$-state shared-noise objective
`multiStateSharedExpectedLoss A β T`. -/
theorem multiStateSharedExpectedLoss_ge_exactOptimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateSharedExpectedLoss A β T
      (multiStateExactNu β T • (A * Aᵀ) +
        multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ≤
      multiStateSharedExpectedLoss A β T W b := by
  rw [multiStateSharedExpectedLoss_eq_multiStateSharedLoss hα hBar0 hBar1,
    multiStateSharedExpectedLoss_eq_multiStateSharedLoss hα hBar0 hBar1]
  exact multiStateLoss_ge_exactOptimal hA hT hα hBar0 hBar1 W b

/-- Uniqueness of the global minimizer
$(\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_d, \mathbf{0})$
for the joint Bochner-integral $(T + 1)$-state shared-noise objective
`multiStateSharedExpectedLoss A β T`. -/
theorem multiStateSharedExpectedLoss_eq_exactOptimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hα : ∀ s ∈ Finset.range T, 0 ≤ alphaStep β (s + 1))
    (hBar0 : ∀ s ∈ Finset.range T, 0 ≤ alphaBar β s)
    (hBar1 : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    multiStateSharedExpectedLoss A β T W b =
      multiStateSharedExpectedLoss A β T
        (multiStateExactNu β T • (A * Aᵀ) +
          multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ↔
      W = multiStateExactNu β T • (A * Aᵀ) +
          multiStateExactGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
        b = 0 := by
  rw [multiStateSharedExpectedLoss_eq_multiStateSharedLoss hα hBar0 hBar1,
    multiStateSharedExpectedLoss_eq_multiStateSharedLoss hα hBar0 hBar1]
  exact multiStateLoss_eq_exactOptimal_iff hA hT hα hBar0 hBar1 W b

/-- Concrete $T = 2, d = 2, k = 1$ counterexample on genuine carriers satisfying
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_1$ ($\mathbf{A} = [1; 0]$) and variance schedule
$\beta_1 = \beta_2 = 1/2$ ($\bar{\alpha}_1 = 1/2, \bar{\alpha}_2 = 1/4$): commuting
$\mathbb{E}_{t \sim \mathrm{Uniform}\{1, 2\}}$ with matrix inversion in Appendix A.5 yields
$\mathbb{E}_t[(1 - \bar{\alpha}_t)^{-1}] = 5/3 \ne 8/5 = (\mathbb{E}_t[1 - \bar{\alpha}_t])^{-1}$,
so $\gamma \ne \gamma_{\mathrm{exact}}$, $\nu \mathbf{A}\mathbf{A}^T + \gamma \mathbf{I}_2 \ne
\nu_{\mathrm{exact}}\mathbf{A}\mathbf{A}^T + \gamma_{\mathrm{exact}}\mathbf{I}_2$, and the
Theorem 8 commuted parameter matrix achieves strictly larger MMSE loss than the exact solution. -/
theorem multiState_commuted_inv_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    let β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
    IsOrthonormalModel A ∧
      β 0 = 0 ∧ 0 < β 1 ∧ β 1 < 1 ∧ 0 < β 2 ∧ β 2 < 1 ∧
      uniformTimeExpectation 2 (fun t ↦ 1 / (1 - alphaBar β t)) = (5 : ℝ) / 3 ∧
      (uniformTimeExpectation 2 (fun t ↦ 1 - alphaBar β t))⁻¹ = (8 : ℝ) / 5 ∧
      multiStateGamma β 2 ≠ multiStateExactGamma β 2 ∧
      multiStateNu β 2 • (A * Aᵀ) +
          multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
        multiStateExactNu β 2 • (A * Aᵀ) +
          multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      multiStateSharedExpectedLoss A β 2
          (multiStateExactNu β 2 • (A * Aᵀ) +
            multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 <
        multiStateSharedExpectedLoss A β 2
          (multiStateNu β 2 • (A * Aᵀ) +
            multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  set β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
  have hA : IsOrthonormalModel A := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply]
  have hBar1 : alphaBar β 1 = (1 : ℝ) / 2 := by
    simp [alphaBar_succ, alphaBar_zero, alphaStep_def, β]
    norm_num
  have hBar2 : alphaBar β 2 = (1 : ℝ) / 4 := by
    rw [alphaBar_succ, hBar1]
    simp [alphaStep_def, β]
    norm_num
  have hExpInv :
      uniformTimeExpectation 2 (fun t ↦ 1 / (1 - alphaBar β t)) = (5 : ℝ) / 3 := by
    rw [uniformTimeExpectation_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, hBar1, hBar2]
    norm_num
  have hInvExp :
      (uniformTimeExpectation 2 (fun t ↦ 1 - alphaBar β t))⁻¹ = (8 : ℝ) / 5 := by
    rw [uniformTimeExpectation_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, hBar1, hBar2]
    norm_num
  have hAlphaStep2 : alphaStep β 2 = (1 : ℝ) / 2 := by
    simp only [alphaStep_def, β, OfNat.ofNat_ne_zero, ↓reduceIte]
    norm_num
  have h2Sub1 : (2 : ℕ) - 1 = 1 := rfl
  have hFactorPos :
      0 < uniformTimeExpectation 2
        (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) := by
    rw [uniformTimeExpectation_def, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
      one_add_one_eq_two]
    simp only [Nat.sub_self, alphaBar_zero, sub_self, mul_zero,
      h2Sub1, hBar1, hAlphaStep2, zero_add]
    have hSqrt : 0 < Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hGammaNe : multiStateGamma β 2 ≠ multiStateExactGamma β 2 := by
    rw [multiStateGamma_def, multiStateExactGamma_def, hExpInv, hInvExp]
    intro hEq
    have hEq' : (5 : ℝ) / 3 = (8 : ℝ) / 5 := mul_right_cancel₀ hFactorPos.ne' hEq
    norm_num at hEq'
  have hMatNe :
      multiStateNu β 2 • (A * Aᵀ) +
          multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠
        multiStateExactNu β 2 • (A * Aᵀ) +
          multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro hEq
    have hEntry := congrFun (congrFun hEq 1) 1
    have hAA11 : (A * Aᵀ) 1 1 = 0 := by
      simp [A, Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, hAA11, mul_zero, zero_add,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hEntry
    exact hGammaNe hEntry
  have hα : ∀ s ∈ Finset.range 2, 0 ≤ alphaStep β (s + 1) := by
    intro s _
    simp only [alphaStep_def, β]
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
  have hLossLe := multiStateSharedExpectedLoss_ge_exactOptimal hA (T := 2) (by norm_num)
    hα hBar0 hBarLt
    (multiStateNu β 2 • (A * Aᵀ) + multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
  have hLossNe :
      multiStateSharedExpectedLoss A β 2
          (multiStateNu β 2 • (A * Aᵀ) +
            multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ≠
        multiStateSharedExpectedLoss A β 2
          (multiStateExactNu β 2 • (A * Aᵀ) +
            multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
    intro hEq
    have hUnique := (multiStateSharedExpectedLoss_eq_exactOptimal_iff hA (T := 2) (by norm_num)
      hα hBar0 hBarLt
      (multiStateNu β 2 • (A * Aᵀ) + multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      0).mp hEq
    exact hMatNe hUnique.1
  have hLossLt :
      multiStateSharedExpectedLoss A β 2
          (multiStateExactNu β 2 • (A * Aᵀ) +
            multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 <
        multiStateSharedExpectedLoss A β 2
          (multiStateNu β 2 • (A * Aᵀ) +
            multiStateGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 :=
    lt_of_le_of_ne hLossLe hLossNe.symm
  refine ⟨hA, rfl, by norm_num [β], by norm_num [β], by norm_num [β], by norm_num [β],
    hExpInv, hInvExp, hGammaNe, hMatNe, hLossLt⟩

/-- Public standard-axioms disproof of the Theorem 8 (`thm:gen-d-dim-t-states`,
`main.tex:1095–1137`) commuted optimality formula under all standing and local hypotheses
(`IsOrthonormalModel A`, $k > 0$, $T \ne 0$, $\beta_0 = 0$, $0 < \beta_t < 1$): the Appendix A.5
commuted matrix $\nu\mathbf{A}\mathbf{A}^T + \gamma\mathbf{I}_d$ fails in general to globally
minimize `multiStateSharedExpectedLoss A β T`. -/
theorem theorem8_commuted_formula_false :
    ¬ (∀ (d k T : ℕ) (A : Matrix (Fin d) (Fin k) ℝ) (β : ℕ → ℝ)
        (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
        IsOrthonormalModel A → 0 < k → T ≠ 0 → β 0 = 0 →
        (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) →
        multiStateSharedExpectedLoss A β T
            (multiStateNu β T • (A * Aᵀ) +
              multiStateGamma β T • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ≤
          multiStateSharedExpectedLoss A β T W b) := by
  intro hClaim
  rcases multiState_commuted_inv_counterexample with
    ⟨hA, hβ0, hβ1Pos, hβ1Lt, hβ2Pos, hβ2Lt, _, _, _, _, hLossLt⟩
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  let β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
  have hSched : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1 := by
    intro t ht1 ht2
    interval_cases t
    · exact ⟨hβ1Pos, hβ1Lt⟩
    · exact ⟨hβ2Pos, hβ2Lt⟩
  have hLe := hClaim 2 1 2 A β
    (multiStateExactNu β 2 • (A * Aᵀ) +
      multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    0 hA Nat.one_pos (by norm_num) hβ0 hSched
  exact not_le_of_gt hLossLt hLe

/-- Standing-hypothesis non-vacuity witness for the Theorem 8 setup and repaired exact global
MMSE minimizer (`multiStateSharedExpectedLoss_ge_exactOptimal`): the hypotheses of
`theorem8_commuted_formula_false` are jointly satisfied on a non-degenerate model ($d = 2, k = 1,
T = 2$) where the exact uncommuted solution is nonzero and achieves strictly lower loss than
$(\mathbf{0}, \mathbf{0})$. -/
theorem theorem8_exact_nonvacuity :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    let β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
    IsOrthonormalModel A ∧ (1 : ℕ) < 2 ∧ β 0 = 0 ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1) ∧
      multiStateExactNu β 2 • (A * Aᵀ) +
          multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
      multiStateSharedExpectedLoss A β 2
          (multiStateExactNu β 2 • (A * Aᵀ) +
            multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 <
        multiStateSharedExpectedLoss A β 2 0 0 := by
  dsimp only
  rcases multiState_commuted_inv_counterexample with
    ⟨hA, hβ0, hβ1Pos, hβ1Lt, hβ2Pos, hβ2Lt, _, hInvExp, _, _, _⟩
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  set β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
  have hSched : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1 := by
    intro t ht1 ht2
    interval_cases t
    · exact ⟨hβ1Pos, hβ1Lt⟩
    · exact ⟨hβ2Pos, hβ2Lt⟩
  have hBar1 : alphaBar β 1 = (1 : ℝ) / 2 := by
    simp [alphaBar_succ, alphaBar_zero, alphaStep_def, β]
    norm_num
  have hBar2 : alphaBar β 2 = (1 : ℝ) / 4 := by
    rw [alphaBar_succ, hBar1]
    simp [alphaStep_def, β]
    norm_num
  have hα : ∀ s ∈ Finset.range 2, 0 ≤ alphaStep β (s + 1) := by
    intro s _
    simp only [alphaStep_def, β]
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
  have hAlphaStep2 : alphaStep β 2 = (1 : ℝ) / 2 := by
    simp only [alphaStep_def, β, OfNat.ofNat_ne_zero, ↓reduceIte]
    norm_num
  have h2Sub1 : (2 : ℕ) - 1 = 1 := rfl
  have hFactorPos :
      0 < uniformTimeExpectation 2
        (fun t ↦ Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1))) := by
    rw [uniformTimeExpectation_def, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
      one_add_one_eq_two]
    simp only [Nat.sub_self, alphaBar_zero, sub_self, mul_zero,
      h2Sub1, hBar1, hAlphaStep2, zero_add]
    have hSqrt : 0 < Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hExactGammaPos : 0 < multiStateExactGamma β 2 := by
    rw [multiStateExactGamma_def, hInvExp]
    positivity
  have hExactNeZero :
      multiStateExactNu β 2 • (A * Aᵀ) +
          multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 1) 1
    have hAA11 : (A * Aᵀ) 1 1 = 0 := by simp [A, Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, hAA11, mul_zero, zero_add,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at hEntry
    exact hExactGammaPos.ne' hEntry
  have hLe := multiStateSharedExpectedLoss_ge_exactOptimal hA (T := 2) (by norm_num)
    hα hBar0 hBarLt 0 0
  have hNe :
      multiStateSharedExpectedLoss A β 2
          (multiStateExactNu β 2 • (A * Aᵀ) +
            multiStateExactGamma β 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ≠
        multiStateSharedExpectedLoss A β 2 0 0 := by
    intro hEq
    have hUniq := (multiStateSharedExpectedLoss_eq_exactOptimal_iff hA (T := 2) (by norm_num)
      hα hBar0 hBarLt 0 0).mp hEq.symm
    exact hExactNeZero hUniq.1.symm
  exact ⟨hA, Nat.one_lt_two, hβ0, hSched, hExactNeZero, lt_of_le_of_ne hLe hNe⟩

end MultiStateSharedLoss

end Papers.arxiv_2302_01217

end
