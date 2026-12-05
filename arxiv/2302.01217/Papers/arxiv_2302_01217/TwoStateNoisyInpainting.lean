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

public import Papers.arxiv_2302_01217.TwoStateInpainting

/-!
# Noisy-Generator Two-State RePaint$^+$ Stability (`arXiv:2302.01217v1`)

This module formalizes Section 3.2.3 (`subsec:image-inpainting-with-noise`) and Appendices A.3–A.4
(`subsec:prf-thm-inp-d-dim-noise`, `subsec:prf-cor-inp-d-dim`) of Rout, Parulekar, Caramanis, and
Shakkottai (`arXiv:2302.01217v1`), establishing finite-step and uniform compact-support error
bounds for two-state RePaint$^+$ with a $\delta$-perturbed DDPM generator
$\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* + \boldsymbol{\delta}\sqrt{1 - \beta}$:

1. **Perturbed Error Recursion (`repaintPlusNoisyTwoState_succ_sub_dataSample`,
   `repaintPlusNoisyTwoState_sub_dataSample`,
   `repaintPlusNoisyTwoState_sub_dataSample_eq_sum_succ`)**:
   - Exact geometric-sum error expansion under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ with
     honest noisy initialization
     $\overleftarrow{\mathbf{x}_0^0} = (\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
     \overleftarrow{\mathbf{x}_1}$.
2. **Finite-Step Reconstruction Bounds & Theorem 6 Erratum (`Theorem 6`, `thm:inp-d-dim-noise`)**:
   - Repaired tight bound `norm_repaintPlusNoisyTwoState_sub_le_tight` with
     $\|\hat{\boldsymbol{\theta}}\|$ and $(1 - \hat{\lambda}_{\max}^{r+1})$ asymptotic
     coefficient.
   - Repaired paper-form bound `norm_repaintPlusNoisyTwoState_sub_le` with
     $\|\hat{\boldsymbol{\theta}}\|$ replacing $\|\boldsymbol{\theta}^*\|$, plus non-vacuity
     `theorem6_repaired_nonvacuity`.
   - Counterexample `noisy_literal_bound_counterexample` and standard-axioms disproof
     `theorem6_literal_bound_false` showing that Theorem 6's literal $\|\boldsymbol{\theta}^*\|$
     bound fails for all $r \in \mathbb{N}$ under Algorithm 2 with $\hat{\boldsymbol{\theta}}$.
3. **Compact-Support Uniform Recovery (`Corollary 7`, `cor:thm-inp-d-dim-noise`)**:
   - Pointwise bound `sup_asymptotic_error_le_eps_of_noisy_generator`.
   - Fixed-initialization uniform supremum bound `sSup_noisy_error_le_eps_of_init` and bounded-ball
     uniform bound `sSup_noisy_error_le_eps_eventually` over
     $\|\overrightarrow{\mathbf{x}_0}\| \le \kappa$.

## Main declarations

* `Papers.arxiv_2302_01217.repaintPlusNoisyTwoState_succ_sub_dataSample`
* `Papers.arxiv_2302_01217.repaintPlusNoisyTwoState_sub_dataSample`
* `Papers.arxiv_2302_01217.repaintPlusNoisyTwoState_sub_dataSample_eq_sum_succ`
* `Papers.arxiv_2302_01217.norm_repaintPlusNoisyTwoState_sub_le_tight`
* `Papers.arxiv_2302_01217.norm_repaintPlusNoisyTwoState_sub_le`
* `Papers.arxiv_2302_01217.noisy_literal_bound_counterexample`
* `Papers.arxiv_2302_01217.theorem6_literal_bound_false`
* `Papers.arxiv_2302_01217.theorem6_repaired_nonvacuity`
* `Papers.arxiv_2302_01217.sup_asymptotic_error_le_eps_of_noisy_generator`
* `Papers.arxiv_2302_01217.sSup_noisy_error_le_eps_eventually`
* `Papers.arxiv_2302_01217.sSup_noisy_error_le_eps_of_init`

## Source correspondence

* Section 3.2.3 (`subsec:image-inpainting-with-noise`), Theorem 6 (`thm:inp-d-dim-noise`),
  Corollary 7 (`cor:thm-inp-d-dim-noise`) & Appendices A.3–A.4 (`subsec:prf-thm-inp-d-dim-noise`,
  `subsec:prf-cor-inp-d-dim`): `repaintPlusNoisyTwoState_succ_sub_dataSample`,
  `repaintPlusNoisyTwoState_sub_dataSample`, `repaintPlusNoisyTwoState_sub_dataSample_eq_sum_succ`,
  `norm_repaintPlusNoisyTwoState_sub_le_tight`, `norm_repaintPlusNoisyTwoState_sub_le`,
  `noisy_literal_bound_counterexample`, `theorem6_literal_bound_false`,
  `theorem6_repaired_nonvacuity`, `sup_asymptotic_error_le_eps_of_noisy_generator`,
  `sSup_noisy_error_le_eps_eventually`, `sSup_noisy_error_le_eps_of_init`.

## Formalization Notes

* In `arXiv:2302.01217v1`, Appendix A.3 (`subsec:prf-thm-inp-d-dim-noise`, `main.tex:1581`)
  substitutes the noiseless alignment $\overleftarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{A}^T
  \overleftarrow{\mathbf{x}_1}$ instead of the noisy-generator alignment
  $\overleftarrow{\mathbf{x}_0} = (\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
  \overleftarrow{\mathbf{x}_1}$ from Algorithm 2 (`alg:repaint-inference-special`). Consequently,
  Theorem 6 (`thm:inp-d-dim-noise`, `main.tex:1056`) displays $\|\boldsymbol{\theta}^*\|$ rather
  than $\|\hat{\boldsymbol{\theta}}\|$ in the initial-distance term, which fails in general for
  every $r \in \mathbb{N}$ (`noisy_literal_bound_counterexample`, `theorem6_literal_bound_false`).
  Replacing $\|\boldsymbol{\theta}^*\|$ by $\|\hat{\boldsymbol{\theta}}\|$ repairs Theorem 6
  (`norm_repaintPlusNoisyTwoState_sub_le_tight`, `norm_repaintPlusNoisyTwoState_sub_le`), and
  Corollary 7 (`cor:thm-inp-d-dim-noise`) holds unconditionally for the honest noisy algorithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2302_01217

/-! ### Section 3.2.3 & Appendices A.3–A.4: Image Inpainting with Noisy Generator -/

section NoisyTwoStateInpainting

variable {d k : ℕ}

private lemma noisy_matrix_mul_geom_sum_add_one (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    M * (∑ i ∈ Finset.range r, M ^ i) + 1 = ∑ i ∈ Finset.range (r + 1), M ^ i := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' M i).symm

private lemma norm_noisyWeights_div_sqrt {A : Matrix (Fin d) (Fin k) ℝ}
    {δ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ) :
    ‖θHat‖ / Real.sqrt (1 - β) = ‖A * Aᵀ + δ‖ := by
  have hSqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  have hEq : θHat = Real.sqrt (1 - β) • (A * Aᵀ + δ) := by
    rw [hθHat, optimalTwoStateWeights_def, smul_add]
  rw [hEq, norm_smul, Real.norm_of_nonneg hSqrt_pos.le,
    mul_div_cancel_left₀ _ hSqrt_pos.ne']

/-- Single-step error recursion for two-state RePaint$^+$ with a $\delta$-perturbed generator
$\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* + \boldsymbol{\delta}\sqrt{1 - \beta}$: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$,
$\overleftarrow{\mathbf{x}_0^{r+1}} - \overrightarrow{\mathbf{x}_0} =
((\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})\mathbf{D}(\mathbf{m}))
(\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}) +
\boldsymbol{\delta}\overrightarrow{\mathbf{x}_0}$. -/
lemma repaintPlusNoisyTwoState_succ_sub_dataSample {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev (r + 1) - dataSample A z0 =
      matVecMul ((A * Aᵀ + δ) * maskDiag m)
        (repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0) +
        matVecMul δ (dataSample A z0) := by
  have hFixed : matVecMul (A * Aᵀ) (dataSample A z0) = dataSample A z0 :=
    hA.matVecMul_projMatrix_matVecMul z0
  have hFixedAdd :
      matVecMul (A * Aᵀ + δ) (dataSample A z0) =
        dataSample A z0 + matVecMul δ (dataSample A z0) := by
    rw [add_matVecMul, hFixed]
  calc
    repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev (r + 1) - dataSample A z0
      = (matVecMul (A * Aᵀ + δ)
          (inpaintCombine m (repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r)
            (dataSample A z0)) -
          matVecMul (A * Aᵀ + δ) (dataSample A z0)) +
        matVecMul δ (dataSample A z0) := by
        rw [repaintPlusNoisyTwoState_succ, hFixedAdd]
        abel
    _ = matVecMul (A * Aᵀ + δ)
          (inpaintCombine m (repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r)
            (dataSample A z0) - dataSample A z0) +
        matVecMul δ (dataSample A z0) := by
        rw [← matVecMul_sub]
    _ = matVecMul ((A * Aᵀ + δ) * maskDiag m)
          (repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0) +
        matVecMul δ (dataSample A z0) := by
        rw [inpaintCombine_sub_right, matVecMul_mul]

/-- Closed-form $r$-step error expansion for two-state RePaint$^+$ with a $\delta$-perturbed
generator (Appendix A.3, Equation `eq:prf-thm-inp-d-dim-noise-1`):
$\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0} =
((\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})\mathbf{D}(\mathbf{m}))^r
((\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}) +
(\sum_{i=0}^{r-1} ((\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})\mathbf{D}(\mathbf{m}))^i)
\boldsymbol{\delta}\overrightarrow{\mathbf{x}_0}$. -/
theorem repaintPlusNoisyTwoState_sub_dataSample {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0 =
      matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ r)
        (matVecMul (A * Aᵀ + δ) x1Rev - dataSample A z0) +
        matVecMul (∑ i ∈ Finset.range r, ((A * Aᵀ + δ) * maskDiag m) ^ i)
          (matVecMul δ (dataSample A z0)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repaintPlusNoisyTwoState_succ_sub_dataSample hA, ih, matVecMul_add, matVecMul_mul,
      ← pow_succ', matVecMul_mul, add_assoc]
    congr 1
    rw [← noisy_matrix_mul_geom_sum_add_one ((A * Aᵀ + δ) * maskDiag m) r,
      add_matVecMul, one_matVecMul]

/-- Expanded $(r+1)$-term error representation separating $(\mathbf{A}\mathbf{A}^T +
\boldsymbol{\delta})(\overleftarrow{\mathbf{x}_1} - \overrightarrow{\mathbf{x}_0})$ from the
accumulated perturbation $\sum_{i=0}^{r} \hat{\mathbf{M}}^i \boldsymbol{\delta}
\overrightarrow{\mathbf{x}_0}$. -/
theorem repaintPlusNoisyTwoState_sub_dataSample_eq_sum_succ {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0 =
      matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ r)
        (matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0)) +
        matVecMul (∑ i ∈ Finset.range (r + 1), ((A * Aᵀ + δ) * maskDiag m) ^ i)
          (matVecMul δ (dataSample A z0)) := by
  have hFixed : matVecMul (A * Aᵀ) (dataSample A z0) = dataSample A z0 :=
    hA.matVecMul_projMatrix_matVecMul z0
  have hInitDiff :
      matVecMul (A * Aᵀ + δ) x1Rev - dataSample A z0 =
        matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0) +
          matVecMul δ (dataSample A z0) := by
    calc
      matVecMul (A * Aᵀ + δ) x1Rev - dataSample A z0
        = matVecMul (A * Aᵀ + δ) x1Rev -
            (matVecMul (A * Aᵀ) (dataSample A z0) + matVecMul δ (dataSample A z0)) +
            matVecMul δ (dataSample A z0) := by
          rw [hFixed]
          abel
      _ = matVecMul (A * Aᵀ + δ) x1Rev - matVecMul (A * Aᵀ + δ) (dataSample A z0) +
            matVecMul δ (dataSample A z0) := by
          rw [← add_matVecMul]
      _ = matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0) +
            matVecMul δ (dataSample A z0) := by
          rw [matVecMul_sub]
  have hSum :
      matVecMul (∑ i ∈ Finset.range (r + 1), ((A * Aᵀ + δ) * maskDiag m) ^ i)
          (matVecMul δ (dataSample A z0)) =
        matVecMul (∑ i ∈ Finset.range r, ((A * Aᵀ + δ) * maskDiag m) ^ i)
            (matVecMul δ (dataSample A z0)) +
          matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ r) (matVecMul δ (dataSample A z0)) := by
    rw [Finset.sum_range_succ, add_matVecMul]
  rw [repaintPlusNoisyTwoState_sub_dataSample hA, hInitDiff, matVecMul_add, hSum]
  abel

/-- Tight finite-sum reconstruction error bound for two-state RePaint$^+$ with a $\delta$-perturbed
generator $\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* +
\boldsymbol{\delta}\sqrt{1 - \beta}$:
$\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
\hat{\lambda}_{\max}^r \frac{\|\hat{\boldsymbol{\theta}}\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}} +
(1 - \hat{\lambda}_{\max}^{r+1}) \frac{\|\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}^*\|
\|\overrightarrow{\mathbf{x}_0}\|}{(1 - \hat{\lambda}_{\max})\sqrt{1 - \beta}}$. -/
theorem norm_repaintPlusNoisyTwoState_sub_le_tight {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {δ : Matrix (Fin d) (Fin d) ℝ} {m : Fin d → ℝ}
    (hm : IsValidNoisyInpaintingMask A δ m) {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
      (noisyMaskSpectralNorm A δ m) ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) +
        (1 - (noisyMaskSpectralNorm A δ m) ^ (r + 1)) *
          (‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
            ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) := by
  have hlam_lt : noisyMaskSpectralNorm A δ m < 1 := hm.spectralNorm_lt_one
  have hlam_nonneg : 0 ≤ noisyMaskSpectralNorm A δ m := noisyMaskSpectralNorm_nonneg A δ m
  have h1_sub_pos : 0 < 1 - noisyMaskSpectralNorm A δ m := sub_pos.mpr hlam_lt
  have hβ_pos : 0 < 1 - β := sub_pos.mpr hβ
  have hSqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr hβ_pos
  have hδ_norm : ‖δ‖ = ‖θHat - optimalTwoStateWeights A β‖ / Real.sqrt (1 - β) := by
    have hDiff : θHat - optimalTwoStateWeights A β = Real.sqrt (1 - β) • δ := by
      rw [hθHat, add_sub_cancel_left]
    rw [hDiff, norm_smul, Real.norm_of_nonneg hSqrt_pos.le,
      mul_div_cancel_left₀ _ hSqrt_pos.ne']
  have hSumVec : ∀ n : ℕ,
      matVecMul (∑ i ∈ Finset.range n, ((A * Aᵀ + δ) * maskDiag m) ^ i)
          (matVecMul δ (dataSample A z0)) =
        ∑ i ∈ Finset.range n,
          matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ i) (matVecMul δ (dataSample A z0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_matVecMul, ih, Finset.sum_range_succ]
  have hTerm1 :
      ‖matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ r)
          (matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0))‖ ≤
        (noisyMaskSpectralNorm A δ m) ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) := by
    calc
      ‖matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ r)
          (matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0))‖
        ≤ ‖(A * Aᵀ + δ) * maskDiag m‖ ^ r *
            ‖matVecMul (A * Aᵀ + δ) (x1Rev - dataSample A z0)‖ :=
          norm_matVecMul_pow_le ((A * Aᵀ + δ) * maskDiag m) r _
      _ ≤ (noisyMaskSpectralNorm A δ m) ^ r *
            (‖A * Aᵀ + δ‖ * ‖x1Rev - dataSample A z0‖) := by
          rw [← noisyMaskSpectralNorm_def]
          exact mul_le_mul_of_nonneg_left
            (norm_matVecMul_le (A * Aᵀ + δ) (x1Rev - dataSample A z0))
            (pow_nonneg hlam_nonneg r)
      _ = (noisyMaskSpectralNorm A δ m) ^ r *
            (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) := by
          rw [← norm_noisyWeights_div_sqrt hβ hθHat, div_mul_eq_mul_div]
  have hGeomSum :
      ∑ i ∈ Finset.range (r + 1), (noisyMaskSpectralNorm A δ m) ^ i =
        (1 - (noisyMaskSpectralNorm A δ m) ^ (r + 1)) /
          (1 - noisyMaskSpectralNorm A δ m) := by
    rw [geom_sum_eq hlam_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hTerm2 :
      ‖matVecMul (∑ i ∈ Finset.range (r + 1), ((A * Aᵀ + δ) * maskDiag m) ^ i)
          (matVecMul δ (dataSample A z0))‖ ≤
        (1 - (noisyMaskSpectralNorm A δ m) ^ (r + 1)) *
          (‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
            ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) := by
    rw [hSumVec (r + 1)]
    calc
      ‖∑ i ∈ Finset.range (r + 1),
          matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ i) (matVecMul δ (dataSample A z0))‖
        ≤ ∑ i ∈ Finset.range (r + 1),
            ‖matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ i) (matVecMul δ (dataSample A z0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            (noisyMaskSpectralNorm A δ m) ^ i * (‖δ‖ * ‖dataSample A z0‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            ‖matVecMul (((A * Aᵀ + δ) * maskDiag m) ^ i) (matVecMul δ (dataSample A z0))‖
              ≤ (noisyMaskSpectralNorm A δ m) ^ i * ‖matVecMul δ (dataSample A z0)‖ := by
                rw [noisyMaskSpectralNorm_def]
                exact norm_matVecMul_pow_le ((A * Aᵀ + δ) * maskDiag m) i _
            _ ≤ (noisyMaskSpectralNorm A δ m) ^ i * (‖δ‖ * ‖dataSample A z0‖) :=
                mul_le_mul_of_nonneg_left (norm_matVecMul_le δ (dataSample A z0))
                  (pow_nonneg hlam_nonneg i)
      _ = (∑ i ∈ Finset.range (r + 1), (noisyMaskSpectralNorm A δ m) ^ i) *
            (‖δ‖ * ‖dataSample A z0‖) := by
          rw [Finset.sum_mul]
      _ = (1 - (noisyMaskSpectralNorm A δ m) ^ (r + 1)) *
            (‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
              ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) := by
          rw [hGeomSum, hδ_norm, div_mul_eq_mul_div, div_mul_eq_mul_div,
            mul_div_assoc, div_div, mul_comm (Real.sqrt (1 - β))]
  rw [repaintPlusNoisyTwoState_sub_dataSample_eq_sum_succ hA]
  exact (norm_add_le _ _).trans (add_le_add hTerm1 hTerm2)

/-- Repaired reconstruction error bound for two-state RePaint$^+$ with a $\delta$-approximate DDPM
generator $\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* +
\boldsymbol{\delta}\sqrt{1 - \beta}$ (Theorem 6, `thm:inp-d-dim-noise`, repairing
$\|\boldsymbol{\theta}^*\|$ to $\|\hat{\boldsymbol{\theta}}\|$):
$\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
\hat{\lambda}_{\max}^r (\frac{\|\hat{\boldsymbol{\theta}}\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}} +
\frac{\|\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}^*\|
\|\overrightarrow{\mathbf{x}_0}\|}{(1 - \hat{\lambda}_{\max})\sqrt{1 - \beta}}) +
\frac{\|\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}^*\|
\|\overrightarrow{\mathbf{x}_0}\|}{(1 - \hat{\lambda}_{\max})\sqrt{1 - \beta}}$. -/
theorem norm_repaintPlusNoisyTwoState_sub_le {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {δ : Matrix (Fin d) (Fin d) ℝ} {m : Fin d → ℝ}
    (hm : IsValidNoisyInpaintingMask A δ m) {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
      (noisyMaskSpectralNorm A δ m) ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) +
            ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
              ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) +
        ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
          ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β)) := by
  refine (norm_repaintPlusNoisyTwoState_sub_le_tight hA hm hβ hθHat z0 x1Rev r).trans ?_
  set lamHat := noisyMaskSpectralNorm A δ m
  set E := ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
    ((1 - lamHat) * Real.sqrt (1 - β))
  have hlam_nonneg : 0 ≤ lamHat := noisyMaskSpectralNorm_nonneg A δ m
  have hPow1 : 0 ≤ lamHat ^ r := pow_nonneg hlam_nonneg r
  have hPow2 : 0 ≤ lamHat ^ (r + 1) := pow_nonneg hlam_nonneg (r + 1)
  have hE_nonneg : 0 ≤ E := by
    have h1 : 0 < 1 - lamHat := sub_pos.mpr hm.spectralNorm_lt_one
    have h2 : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
    dsimp [E]
    positivity
  have hFactor : (1 - lamHat ^ (r + 1)) * E ≤ (lamHat ^ r + 1) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE_nonneg
  linarith

/-- Explicit counterexample showing that Theorem 6's literal $\|\boldsymbol{\theta}^*\|$ bound
fails for **every** $r \in \mathbb{N}$ under honest Algorithm 2 execution with
$\hat{\boldsymbol{\theta}}$ ($d = 2, k = 1$, $\mathbf{A} = [1; 0]$, $\mathbf{m} = [0; 1]$,
$\boldsymbol{\delta} = [[0, 0], [10, 1/2]]$, $\beta = 3/4$, $\mathbf{z}_0 = \mathbf{0}$,
$\overleftarrow{\mathbf{x}_1} = [1; 0]$): all standing hypotheses hold (with
$\hat{\lambda}_{\max} = 1/2 < 1$), yet the true reconstruction error is at least
$10 \cdot (1/2)^r > (1/2)^r = \mathrm{RHS}_{\mathrm{lit}}(r)$. -/
theorem noisy_literal_bound_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let δ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 1 / 2 else 0)
    let β : ℝ := (3 : ℝ) / 4
    let θHat : Matrix (Fin 2) (Fin 2) ℝ :=
      optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ
    let z0 : EuclideanSpace ℝ (Fin 1) := 0
    let x1Rev : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ if i = 0 then 1 else 0)
    IsOrthonormalModel A ∧ IsValidInpaintingMask A m ∧ IsValidNoisyInpaintingMask A δ m ∧
      0 < β ∧ β < 1 ∧ noisyMaskSpectralNorm A δ m = (1 : ℝ) / 2 ∧
      ∀ r : ℕ,
        (noisyMaskSpectralNorm A δ m) ^ r *
            (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) +
              ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
                ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) +
          ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
            ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β)) <
          ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
  set m : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  set δ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 1 / 2 else 0)
  set β : ℝ := (3 : ℝ) / 4
  set θHat : Matrix (Fin 2) (Fin 2) ℝ :=
    optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ
  set z0 : EuclideanSpace ℝ (Fin 1) := 0
  set x1Rev : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ if i = 0 then 1 else 0)
  have hA : IsOrthonormalModel A := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hmBin : IsBinaryMask m := by
    intro i
    fin_cases i <;> simp [m]
  have hM0 : (A * Aᵀ) * maskDiag m = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, m, maskDiag_def, Matrix.mul_apply, Matrix.diagonal_apply]
  have hmValid : IsValidInpaintingMask A m :=
    ⟨hmBin, by
      rw [maskSpectralNorm_def, hM0, norm_zero]
      exact zero_lt_one⟩
  have hMNoisyApply : ∀ v : EuclideanSpace ℝ (Fin 2),
      (matVecMul ((A * Aᵀ + δ) * maskDiag m) v).ofLp 0 = 0 ∧
      (matVecMul ((A * Aᵀ + δ) * maskDiag m) v).ofLp 1 = (1 / 2) * v.ofLp 1 := by
    intro v
    constructor <;>
    · simp [matVecMul_apply, mulVec, dotProduct, Matrix.mul_apply,
        A, δ, m, maskDiag_def, Matrix.diagonal_apply, Finset.univ_unique,
        Fin.default_eq_zero]
  have hLamLe : noisyMaskSpectralNorm A δ m ≤ (1 : ℝ) / 2 := by
    rw [noisyMaskSpectralNorm_def, ← norm_matCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [matCLM_apply, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, (hMNoisyApply v).1, (hMNoisyApply v).2]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ (v.ofLp 0) ^ 2 := sq_nonneg _
    linarith
  have hLamEq : noisyMaskSpectralNorm A δ m = (1 : ℝ) / 2 := by
    refine le_antisymm hLamLe ?_
    rw [noisyMaskSpectralNorm_def, ← norm_matCLM]
    set e₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ if i = 0 then 0 else 1)
    have hNormE1 : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    have hImg : ‖matCLM ((A * Aᵀ + δ) * maskDiag m) e₁‖ = (1 : ℝ) / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [matCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        (hMNoisyApply e₁).1, (hMNoisyApply e₁).2]
      have he1_1 : e₁.ofLp 1 = 1 := by simp [e₁]
      rw [he1_1, mul_one]
      norm_num
    have hOp := (matCLM ((A * Aᵀ + δ) * maskDiag m)).le_opNorm e₁
    rw [hImg, hNormE1, mul_one] at hOp
    exact hOp
  have hmNoisy : IsValidNoisyInpaintingMask A δ m :=
    ⟨hmBin, by linarith⟩
  have hβ0 : (0 : ℝ) < β := by norm_num [β]
  have hβ1 : β < 1 := by norm_num [β]
  have hX0 : dataSample A z0 = 0 := by simp [z0, dataSample_def]
  have hNormX1 : ‖x1Rev - dataSample A z0‖ = 1 := by
    rw [hX0, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x1Rev]
  have hThetaStar :
      ‖optimalTwoStateWeights A β‖ / Real.sqrt (1 - β) = 1 := by
    rw [norm_optimalTwoStateWeights_div_sqrt A hβ1, ← projMatrix_def,
      hA.norm_projMatrix_eq_one]
  have hInitApply :
      (matVecMul (A * Aᵀ + δ) x1Rev).ofLp 0 = 1 ∧
      (matVecMul (A * Aᵀ + δ) x1Rev).ofLp 1 = 10 := by
    constructor <;>
    · simp [matVecMul_apply, mulVec, dotProduct, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, A, δ, x1Rev]
  have hApplyStep : ∀ v : EuclideanSpace ℝ (Fin 2),
      (matVecMul (A * Aᵀ + δ) (inpaintCombine m v 0)).ofLp 0 = 0 ∧
      (matVecMul (A * Aᵀ + δ) (inpaintCombine m v 0)).ofLp 1 = (1 / 2) * v.ofLp 1 := by
    intro v
    constructor <;>
    · simp [matVecMul_apply, mulVec, dotProduct, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero,
        inpaintCombine_apply, m, A, δ]
  have hSuccCoords : ∀ r : ℕ,
      (repaintPlusNoisyTwoState A δ m 0 x1Rev (r + 1)).ofLp 0 = 0 ∧
      (repaintPlusNoisyTwoState A δ m 0 x1Rev (r + 1)).ofLp 1 =
        10 * ((1 : ℝ) / 2) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      rw [repaintPlusNoisyTwoState_succ, repaintPlusNoisyTwoState_zero]
      constructor
      · exact (hApplyStep (matVecMul (A * Aᵀ + δ) x1Rev)).1
      · rw [(hApplyStep (matVecMul (A * Aᵀ + δ) x1Rev)).2, hInitApply.2]
        norm_num
    | succ r ih =>
      rw [repaintPlusNoisyTwoState_succ]
      constructor
      · exact (hApplyStep _).1
      · rw [(hApplyStep _).2, ih.2]
        ring
  refine ⟨hA, hmValid, hmNoisy, hβ0, hβ1, hLamEq, fun r ↦ ?_⟩
  have hRHS :
      (noisyMaskSpectralNorm A δ m) ^ r *
          (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) +
            ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
              ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) +
        ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
          ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β)) = ((1 : ℝ) / 2) ^ r := by
    rw [hNormX1, hX0, norm_zero, mul_zero, zero_div, add_zero, add_zero,
      hLamEq, mul_one, hThetaStar, mul_one]
  rw [hRHS, hX0, sub_zero]
  have hLHS : 10 * ((1 : ℝ) / 2) ^ r ≤
      ‖repaintPlusNoisyTwoState A δ m 0 x1Rev r‖ := by
    cases r with
    | zero =>
      rw [pow_zero, mul_one, repaintPlusNoisyTwoState_zero]
      refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hInitApply.1, hInitApply.2]
      norm_num
    | succ r =>
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        (hSuccCoords r).1, (hSuccCoords r).2]
      simp_rw [Real.norm_eq_abs, sq_abs]
      norm_num
  have hPowPos : (0 : ℝ) < ((1 : ℝ) / 2) ^ r := by positivity
  linarith

/-- Public standard-axioms disproof of the literal $\|\boldsymbol{\theta}^*\|$ inequality stated
in Theorem 6 (`thm:inp-d-dim-noise`, `main.tex:1052–1060`) under all standing and local hypotheses
(`IsOrthonormalModel A`, $k > 0$, `IsValidNoisyInpaintingMask A δ m`, $0 < \beta < 1$,
$\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* + \boldsymbol{\delta}\sqrt{1 - \beta}$):
when Algorithm 2 (`alg:repaint-inference-special`) runs with $\hat{\boldsymbol{\theta}}$, the
$\|\boldsymbol{\theta}^*\|$ bound fails in general for every $r \in \mathbb{N}$. -/
theorem theorem6_literal_bound_false :
    ¬ (∀ (d k : ℕ) (A : Matrix (Fin d) (Fin k) ℝ) (δ : Matrix (Fin d) (Fin d) ℝ)
        (m : Fin d → ℝ) (β : ℝ) (θHat : Matrix (Fin d) (Fin d) ℝ)
        (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ),
        IsOrthonormalModel A → 0 < k → IsValidNoisyInpaintingMask A δ m → 0 < β → β < 1 →
        θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ →
        ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
          (noisyMaskSpectralNorm A δ m) ^ r *
              (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) +
                ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
                  ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) +
            ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
              ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) := by
  intro hClaim
  rcases noisy_literal_bound_counterexample with
    ⟨hA, _, hmNoisy, hβ0, hβ1, _, hLt⟩
  exact not_le_of_gt (hLt 0)
    (hClaim 2 1 _ _ _ _ _ _ _ 0 hA Nat.one_pos hmNoisy hβ0 hβ1 rfl)

/-- Non-vacuity witness for the repaired Theorem 6 (`norm_repaintPlusNoisyTwoState_sub_le`):
all standing and noisy-generator hypotheses hold jointly on a non-degenerate $d = 2, k = 1$
system with $\boldsymbol{\delta} \ne \mathbf{0}$, $\overrightarrow{\mathbf{x}_0} \ne \mathbf{0}$,
and $0 < \hat{\lambda}_{\max} < 1$. -/
theorem theorem6_repaired_nonvacuity :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ ↦ if i = 0 then 1 else 0)
    let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let δ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 1 / 2 else 0)
    let β : ℝ := (3 : ℝ) / 4
    let θHat : Matrix (Fin 2) (Fin 2) ℝ :=
      optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ
    let z0 : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ 1)
    let x1Rev : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ if i = 0 then 2 else 1)
    IsOrthonormalModel A ∧ IsValidNoisyInpaintingMask A δ m ∧ 0 < β ∧ β < 1 ∧
      δ ≠ 0 ∧ dataSample A z0 ≠ 0 ∧ 0 < noisyMaskSpectralNorm A δ m ∧
      ∀ r : ℕ,
        ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
          (noisyMaskSpectralNorm A δ m) ^ r *
              (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) +
                ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
                  ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β))) +
            ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
              ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β)) := by
  dsimp only
  rcases noisy_literal_bound_counterexample with
    ⟨hA, _, hmNoisy, hβ0, hβ1, hLam, _⟩
  refine ⟨hA, hmNoisy, hβ0, hβ1, ?_, ?_, by linarith, fun r ↦
    norm_repaintPlusNoisyTwoState_sub_le hA hmNoisy hβ1 rfl _ _ r⟩
  · intro h0
    have hEntry := congrFun (congrFun h0 1) 0
    simp at hEntry
  · intro h0
    have hEntry := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0
    simp [dataSample_def, matVecMul_apply, mulVec, dotProduct] at hEntry

/-- Compact-support asymptotic reconstruction bound for noisy-generator RePaint$^+$: when
$\|\overrightarrow{\mathbf{x}_0}\| \le \kappa$ and the generator perturbation satisfies
$\|\boldsymbol{\delta}\| =
\frac{\|\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}^*\|}{\sqrt{1 - \beta}}
\le \frac{\epsilon(1 - \hat{\lambda}_{\max})}{\kappa}$, the asymptotic reconstruction error ceiling
$\frac{\|\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}^*\|
\|\overrightarrow{\mathbf{x}_0}\|}{(1 - \hat{\lambda}_{\max})\sqrt{1 - \beta}}$ is at most
$\epsilon$, and the step-$r$ error is bounded by
$\hat{\lambda}_{\max}^r \frac{\|\hat{\boldsymbol{\theta}}\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}} + \epsilon$. -/
theorem sup_asymptotic_error_le_eps_of_noisy_generator {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {δ : Matrix (Fin d) (Fin d) ℝ} {m : Fin d → ℝ}
    (hm : IsValidNoisyInpaintingMask A δ m) {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ)
    {κ ε : ℝ} (hκ : 0 < κ)
    (hδ : ‖δ‖ ≤ ε * (1 - noisyMaskSpectralNorm A δ m) / κ)
    (z0 : EuclideanSpace ℝ (Fin k)) (hz0 : ‖dataSample A z0‖ ≤ κ)
    (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
        ((1 - noisyMaskSpectralNorm A δ m) * Real.sqrt (1 - β)) ≤ ε ∧
      ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
        (noisyMaskSpectralNorm A δ m) ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) + ε := by
  set lamHat := noisyMaskSpectralNorm A δ m
  have h1_sub_pos : 0 < 1 - lamHat := sub_pos.mpr hm.spectralNorm_lt_one
  have hSqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  have hδ_norm : ‖θHat - optimalTwoStateWeights A β‖ / Real.sqrt (1 - β) = ‖δ‖ := by
    have hDiff : θHat - optimalTwoStateWeights A β = Real.sqrt (1 - β) • δ := by
      rw [hθHat, add_sub_cancel_left]
    rw [hDiff, norm_smul, Real.norm_of_nonneg hSqrt_pos.le,
      mul_div_cancel_left₀ _ hSqrt_pos.ne']
  have hAsymp :
      ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
          ((1 - lamHat) * Real.sqrt (1 - β)) ≤ ε := by
    have hBound_nonneg : 0 ≤ ε * (1 - lamHat) / κ := (norm_nonneg δ).trans hδ
    calc
      ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
          ((1 - lamHat) * Real.sqrt (1 - β))
        = (‖θHat - optimalTwoStateWeights A β‖ / Real.sqrt (1 - β)) *
            ‖dataSample A z0‖ / (1 - lamHat) := by
          rw [mul_comm (1 - lamHat), ← div_div, ← mul_div_right_comm]
      _ = ‖δ‖ * ‖dataSample A z0‖ / (1 - lamHat) := by rw [hδ_norm]
      _ ≤ (ε * (1 - lamHat) / κ) * κ / (1 - lamHat) := by
          refine div_le_div_of_nonneg_right ?_ h1_sub_pos.le
          exact mul_le_mul hδ hz0 (norm_nonneg _) hBound_nonneg
      _ = ε := by
          rw [div_mul_cancel₀ _ hκ.ne', mul_div_cancel_right₀ _ h1_sub_pos.ne']
  refine ⟨hAsymp, ?_⟩
  have hTight := norm_repaintPlusNoisyTwoState_sub_le_tight hA hm hβ hθHat z0 x1Rev r
  have h1_sub_pow_le : 1 - lamHat ^ (r + 1) ≤ 1 :=
    sub_le_self 1 (pow_nonneg (noisyMaskSpectralNorm_nonneg A δ m) (r + 1))
  have hE_nonneg :
      0 ≤ ‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
        ((1 - lamHat) * Real.sqrt (1 - β)) := by
    positivity
  calc
    ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r - dataSample A z0‖
      ≤ lamHat ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) +
        (1 - lamHat ^ (r + 1)) *
          (‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
            ((1 - lamHat) * Real.sqrt (1 - β))) := hTight
    _ ≤ lamHat ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) +
        1 * (‖θHat - optimalTwoStateWeights A β‖ * ‖dataSample A z0‖ /
            ((1 - lamHat) * Real.sqrt (1 - β))) := by
        gcongr
    _ ≤ lamHat ^ r *
          (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) + ε := by
        rw [one_mul]
        gcongr

/-- Compact-support uniform asymptotic recovery for Corollary 7 (`cor:thm-inp-d-dim-noise`):
if $\|\overrightarrow{\mathbf{x}_0}\| \le \kappa$, $\|\overleftarrow{\mathbf{x}_1}\| \le R_0$,
and $\|\boldsymbol{\delta}\| \le \frac{\epsilon(1 - \hat{\lambda}_{\max})}{2\kappa}$, then for all
sufficiently large $r$, the supremum reconstruction error over all compactly supported samples
satisfies $\sup_{\|\overrightarrow{\mathbf{x}_0}\| \le \kappa}
\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le \epsilon$. -/
theorem sSup_noisy_error_le_eps_eventually {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {δ : Matrix (Fin d) (Fin d) ℝ} {m : Fin d → ℝ}
    (hm : IsValidNoisyInpaintingMask A δ m) {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ)
    {κ ε R₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hR₀ : 0 ≤ R₀)
    (hδ : ‖δ‖ ≤ (ε / 2) * (1 - noisyMaskSpectralNorm A δ m) / κ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x1Rev : EuclideanSpace ℝ (Fin d), ‖x1Rev‖ ≤ R₀ →
      sSup ((fun z0 : EuclideanSpace ℝ (Fin k) ↦
        ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r -
          dataSample A z0‖) '' {z0 | ‖dataSample A z0‖ ≤ κ}) ≤ ε := by
  set lamHat := noisyMaskSpectralNorm A δ m
  set C₀ := ‖θHat‖ * (R₀ + κ) / Real.sqrt (1 - β)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hβ_pos : 0 < 1 - β := sub_pos.mpr hβ
    dsimp [C₀]
    positivity
  have hTend : Tendsto (fun r : ℕ ↦ lamHat ^ r * C₀) atTop (nhds (0 * C₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (noisyMaskSpectralNorm_nonneg A δ m)
      hm.spectralNorm_lt_one).mul_const C₀
  rw [zero_mul] at hTend
  obtain ⟨r₀, hr₀⟩ := (Metric.tendsto_atTop.mp hTend) (ε / 2) (half_pos hε)
  refine ⟨r₀, fun r hr x1Rev hx1Rev ↦ ?_⟩
  have hNonempty :
      ((fun z0 : EuclideanSpace ℝ (Fin k) ↦
        ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r -
          dataSample A z0‖) '' {z0 | ‖dataSample A z0‖ ≤ κ}).Nonempty := by
    refine ⟨_, ⟨0, ?_, rfl⟩⟩
    simp [dataSample_def, hκ.le]
  refine csSup_le hNonempty ?_
  rintro y ⟨z0, hz0, rfl⟩
  have hPt := (sup_asymptotic_error_le_eps_of_noisy_generator hA hm hβ hθHat hκ hδ
    z0 hz0 x1Rev r).2
  have hDiff : ‖x1Rev - dataSample A z0‖ ≤ R₀ + κ :=
    (norm_sub_le x1Rev (dataSample A z0)).trans (add_le_add hx1Rev hz0)
  have hCoeff :
      ‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β) ≤ C₀ := by
    dsimp [C₀]
    have hSqrt : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDiff (norm_nonneg _)) hSqrt.le
  have hPow : lamHat ^ r * C₀ ≤ ε / 2 := by
    have hDist := hr₀ r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg (noisyMaskSpectralNorm_nonneg A δ m) r) hC₀_nonneg)] at hDist
    exact hDist.le
  have hMono :
      lamHat ^ r * (‖θHat‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)) ≤
        lamHat ^ r * C₀ :=
    mul_le_mul_of_nonneg_left hCoeff (pow_nonneg (noisyMaskSpectralNorm_nonneg A δ m) r)
  linarith

/-- Corollary 7 (`cor:thm-inp-d-dim-noise`) for fixed reverse initialization
$\overleftarrow{\mathbf{x}_1}$: if $\|\boldsymbol{\delta}\| \le
\frac{\epsilon(1 - \hat{\lambda}_{\max})}{2\kappa}$ and $0 < \kappa, \epsilon$, then there exists
$r_0 \in \mathbb{N}$ such that for all $r \ge r_0$,
$\sup_{\|\overrightarrow{\mathbf{x}_0}\| \le \kappa}
\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le \epsilon$. -/
theorem sSup_noisy_error_le_eps_of_init {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {δ : Matrix (Fin d) (Fin d) ℝ} {m : Fin d → ℝ}
    (hm : IsValidNoisyInpaintingMask A δ m) {β : ℝ} (hβ : β < 1)
    {θHat : Matrix (Fin d) (Fin d) ℝ}
    (hθHat : θHat = optimalTwoStateWeights A β + Real.sqrt (1 - β) • δ)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hδ : ‖δ‖ ≤ (ε / 2) * (1 - noisyMaskSpectralNorm A δ m) / κ)
    (x1Rev : EuclideanSpace ℝ (Fin d)) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      sSup ((fun z0 : EuclideanSpace ℝ (Fin k) ↦
        ‖repaintPlusNoisyTwoState A δ m (dataSample A z0) x1Rev r -
          dataSample A z0‖) '' {z0 | ‖dataSample A z0‖ ≤ κ}) ≤ ε := by
  obtain ⟨r₀, hr₀⟩ := sSup_noisy_error_le_eps_eventually hA hm hβ hθHat hκ hε
    (norm_nonneg x1Rev) hδ
  exact ⟨r₀, fun r hr ↦ hr₀ r hr x1Rev le_rfl⟩

end NoisyTwoStateInpainting

end Papers.arxiv_2302_01217

end
