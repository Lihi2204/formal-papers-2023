module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.ConvFiniteDiff

/-!
# Numerical Experiment Architectures, Test Metrics, and Curriculum Scheduler

This module formalizes Section 6 of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`):

1. **`5 × 5` filter embeddings and expressivity** (Section 6, lines 437–440, 449–455, 554, and
   `\eqref{eq:refArch}`): embedding `3 × 3` and `1 × 1` filter kernels into `5 × 5` filter kernels
   preserves periodic "same" convolution identically (`embed_three_to_five_conv2D`,
   `embed_one_to_five_conv2D`), yielding two-layer `5 × 5` CNN representations of quadratic and
   linear semi-discrete PDEs (`thm_repr_quadratic_pde_five_by_five`,
   `thm_repr_linear_pde_five_by_five`) and instantiations for linear advection
   (`thm_repr_five_by_five_linearAdvection`), the heat equation (`thm_repr_five_by_five_heat`),
   and the `10`-channel Fisher equation (`thm_repr_five_by_five_fisher`,
   `conv2DSame_idStencil2D`, `semidiscreteQuadraticRHS_fisher_eq`).
2. **Test trajectory evaluation metrics** (Section 6, `\eqref{eq:maxE}`–`\eqref{eq:relE}`,
   lines 460–462): nonnegativity and exact-fit vanishing of `maxAbsError`, `meanSqError`, and
   `avgRelError` (`maxAbsError_nonneg`, `maxAbsError_eq_zero_of_exact`, `meanSqError_nonneg`,
   `meanSqError_eq_zero_of_exact`, `avgRelError_nonneg`, `avgRelError_eq_zero_of_exact`).
3. **Curriculum training scheduler** (Section 6, Algorithm 1 , lines 468–488):
   step-wise learning-rate decay (`curriculumStep_lr_eq`, where `e ∈ [135, 270]` on line 480
   denotes the discrete two-element milestone list `[135, 270]` per "dividing the learning rate
   by 10 every 135 epochs" on line 468, matching `e = 135 ∨ e = 270` in `curriculumStep`),
   initial 135-epoch invariance (`alg_curriculum_stage_epochs`), full 300-epoch stage schedule
   (`alg_curriculum_stage_full`), and stage base learning-rate halving across `M ∈ [2, 3, 4]`
   (`alg_curriculum_stage_baseLrs`).
4. **Non-degenerate `3 × 3` periodic grid witness** (`exists_nondegenerate_grid_witness`).

## Main declarations

- Filter embeddings & `5 × 5` expressivity: `embed_three_to_five_conv2D`,
  `embed_one_to_five_conv2D`, `thm_repr_quadratic_pde_five_by_five`,
  `thm_repr_linear_pde_five_by_five`, `thm_repr_five_by_five_linearAdvection`,
  `thm_repr_five_by_five_heat`, `conv2DSame_idStencil2D`,
  `semidiscreteQuadraticRHS_fisher_eq`, `thm_repr_five_by_five_fisher`.
- Test metrics: `maxAbsError_nonneg`, `maxAbsError_eq_zero_of_exact`, `meanSqError_nonneg`,
  `meanSqError_eq_zero_of_exact`, `avgRelError_nonneg`, `avgRelError_eq_zero_of_exact`.
- Curriculum scheduler (Algorithm 1): `curriculumStep_lr_eq`, `alg_curriculum_stage_epochs`,
  `alg_curriculum_stage_full`, `alg_curriculum_stage_baseLrs`.
- Non-vacuity witness: `exists_nondegenerate_grid_witness`.

## Source correspondence

From `main.tex` (`arXiv:2305.00723`):

- Section 6 (line 449, `\eqref{eq:refArch}`): `embed_three_to_five_conv2D`,
  `embed_one_to_five_conv2D`, `thm_repr_quadratic_pde_five_by_five`,
  `thm_repr_linear_pde_five_by_five`.
- Section 6 (, , ,
  lines 437–440, 449–455, 554): `thm_repr_five_by_five_linearAdvection`,
  `thm_repr_five_by_five_heat`, `conv2DSame_idStencil2D`,
  `semidiscreteQuadraticRHS_fisher_eq`, `thm_repr_five_by_five_fisher`.
- Section 6 (`\eqref{eq:maxE}`–`\eqref{eq:relE}`, lines 460–462): `maxAbsError_nonneg`,
  `maxAbsError_eq_zero_of_exact`, `meanSqError_nonneg`, `meanSqError_eq_zero_of_exact`,
  `avgRelError_nonneg`, `avgRelError_eq_zero_of_exact`.
- Section 6 (Algorithm 1 , lines 468–488): `curriculumStep_lr_eq`,
  `alg_curriculum_stage_epochs`, `alg_curriculum_stage_full`, `alg_curriculum_stage_baseLrs`.

## Formalization notes

Discrepancies between Section 6.2 (`line 521` footnote 2 and `line 523`) and Appendix A.2
(`line 683`) are formalized in `Papers.arxiv_2305_00723.PeriodicQ1FEM`.
-/

public section

namespace Papers.arxiv_2305_00723

open scoped Matrix.Norms.Frobenius

/-! ### Section 6: Filter Embeddings, `5 × 5` Expressivity, and Test Error Metrics -/

/-- Embedding a `3 × 3` filter kernel into the center of a `5 × 5` filter kernel preserves
periodic "same" convolution identically (line 449). -/
theorem embed_three_to_five_conv2D {p : ℕ} [NeZero p]
    (K : Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    NeuralNetwork.conv2DSame (r := 2) (NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2) K) U =
      NeuralNetwork.conv2DSame (r := 1) K U :=
  NeuralNetwork.conv2DSame_embedKernel2D (by decide : 1 ≤ 2) K U

/-- Embedding a `1 × 1` output filter kernel into the center of a `5 × 5` filter kernel
preserves periodic "same" convolution identically (line 449). -/
theorem embed_one_to_five_conv2D {p : ℕ} [NeZero p]
    (H : Matrix (Fin (2 * 0 + 1)) (Fin (2 * 0 + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    NeuralNetwork.conv2DSame (r := 2) (NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2) H) U =
      NeuralNetwork.conv2DSame (r := 0) H U :=
  NeuralNetwork.conv2DSame_embedKernel2D (by decide : 0 ≤ 2) H U

private lemma twoLayerCNNRHS_embed {p C r₁ r₂ r₁' r₂' : ℕ} [NeZero p]
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') (σ : ℝ → ℝ)
    (K : NeuralNetwork.FilterTensor2D C 1 (2 * r₁ + 1) ℝ)
    (H : NeuralNetwork.FilterTensor2D 1 C (2 * r₂ + 1) ℝ)
    (b₁ : Fin C → ℝ) (b₂ : ℝ) (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := r₁') (r₂ := r₂') σ
        (fun c cin ↦ NeuralNetwork.embedKernel2D h₁ (K c cin))
        (fun cout c ↦ NeuralNetwork.embedKernel2D h₂ (H cout c)) b₁ b₂ U =
      twoLayerCNNRHS (r₁ := r₁) (r₂ := r₂) σ K H b₁ b₂ U := by
  ext i j
  simp only [twoLayerCNNRHS_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [NeuralNetwork.conv2DSame_embedKernel2D h₁, NeuralNetwork.conv2DSame_embedKernel2D h₂]

/-- **`5 × 5` CNN expressivity for quadratic PDEs** (Section 6, line 449 and `\eqref{eq:refArch}`):
embedding the `3 × 3` first-layer filters `reprQuadraticK L D₁ D₂` and `1 × 1` output filters
`reprQuadraticH β` into `5 × 5` filters via `NeuralNetwork.embedKernel2D` yields a two-layer
`5 × 5` `RePU 2` CNN identically equal to `semidiscreteQuadraticRHS (r := 1) L β D₁ D₂`. -/
theorem thm_repr_quadratic_pde_five_by_five {p I : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 2) (r₂ := 2) (NeuralNetwork.repu 2)
        (fun c cin ↦
          NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2) (reprQuadraticK L D₁ D₂ c cin))
        (fun cout c ↦
          NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2) (reprQuadraticH β cout c))
        (reprQuadraticB1 I) reprQuadraticB2 U =
      semidiscreteQuadraticRHS (r := 1) L β D₁ D₂ U := by
  rw [twoLayerCNNRHS_embed, thm_repr_quadratic_pde]

/-- **`5 × 5` CNN expressivity for linear PDEs** (Section 6, line 449 and `\eqref{eq:refArch}`):
embedding the `3 × 3` first-layer filters `reprLinearK L` and `1 × 1` output filters `reprLinearH`
into `5 × 5` filters via `NeuralNetwork.embedKernel2D` yields a two-layer `5 × 5` `ReLU` CNN
identically equal to `NeuralNetwork.conv2DSame (r := 1) L`. -/
theorem thm_repr_linear_pde_five_by_five {p : ℕ} [NeZero p]
    (L : Matrix (Fin 3) (Fin 3) ℝ) (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 2) (r₂ := 2) NeuralNetwork.relu
        (fun c cin ↦ NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2) (reprLinearK L c cin))
        (fun cout c ↦ NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2) (reprLinearH cout c))
        reprLinearB1 reprLinearB2 U =
      NeuralNetwork.conv2DSame (r := 1) L U := by
  rw [twoLayerCNNRHS_embed, thm_repr_linear_pde]

/-- **`5 × 5` CNN expressivity for the linear advection equation** (Section 6, line 438,
`\eqref{eq:refArch}`, and ): for any grid size `p ≥ 1` (`[NeZero p]`)
and mesh size `δx : ℝ`, a two-layer `5 × 5` `ReLU` CNN with `2` hidden channels reproduces
`NeuralNetwork.conv2DSame (r := 1) ((1 / δx) • (derivXStencil2D + derivYStencil2D)) U`. -/
theorem thm_repr_five_by_five_linearAdvection {p : ℕ} [NeZero p] (δx : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 2) (r₂ := 2) NeuralNetwork.relu
        (fun c cin ↦
          NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2)
            (reprLinearK ((1 / δx) • (derivXStencil2D + derivYStencil2D)) c cin))
        (fun cout c ↦ NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2) (reprLinearH cout c))
        reprLinearB1 reprLinearB2 U =
      NeuralNetwork.conv2DSame (r := 1) ((1 / δx) • (derivXStencil2D + derivYStencil2D)) U :=
  thm_repr_linear_pde_five_by_five ((1 / δx) • (derivXStencil2D + derivYStencil2D)) U

/-- **`5 × 5` CNN expressivity for the heat equation** (Section 6, line 439, `\eqref{eq:refArch}`,
and ): for any grid size `p ≥ 1` (`[NeZero p]`), diffusivity `α : ℝ`, and
mesh size `δx : ℝ`, a two-layer `5 × 5` `ReLU` CNN with `2` hidden channels reproduces
`NeuralNetwork.conv2DSame (r := 1) ((α / δx ^ 2) • laplacianStencil2D) U`. -/
theorem thm_repr_five_by_five_heat {p : ℕ} [NeZero p] (α δx : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (r₁ := 2) (r₂ := 2) NeuralNetwork.relu
        (fun c cin ↦
          NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2)
            (reprLinearK ((α / δx ^ 2) • laplacianStencil2D) c cin))
        (fun cout c ↦ NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2) (reprLinearH cout c))
        reprLinearB1 reprLinearB2 U =
      NeuralNetwork.conv2DSame (r := 1) ((α / δx ^ 2) • laplacianStencil2D) U :=
  thm_repr_linear_pde_five_by_five ((α / δx ^ 2) • laplacianStencil2D) U

/-- Periodic "same" convolution with the `3 × 3` identity stencil `idStencil2D` returns `U`. -/
theorem conv2DSame_idStencil2D {p : ℕ} [NeZero p] (U : Matrix (Fin p) (Fin p) ℝ) :
    NeuralNetwork.conv2DSame (r := 1) idStencil2D U = U := by
  ext i j
  simp only [NeuralNetwork.conv2DSame_apply, idStencil2D_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [Fin.isValue, Fin.ext_iff, Fin.reduceFinMk]
  have hc (k : Fin p) : NeuralNetwork.conv2DWrapIndex k 1 1 = k :=
    NeuralNetwork.conv2DWrapIndex_center k 1
  rw [hc, hc]

/-- Algebraic simplification of the Fisher equation semi-discretization
`\partial_t u = \alpha \Delta u + u(1 - u)`: `semidiscreteQuadraticRHS` with
`L = (α / δx²) • laplacianStencil2D + idStencil2D`, `I = 1`, `β = -1`, `D₁ = D₂ = idStencil2D`
evaluates to `(α / δx²) • (laplacianStencil2D * U) + U - U ⊙ U`. -/
theorem semidiscreteQuadraticRHS_fisher_eq {p : ℕ} [NeZero p] (α δx : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    semidiscreteQuadraticRHS (r := 1) ((α / δx ^ 2) • laplacianStencil2D + idStencil2D)
        (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ idStencil2D)
        (fun _ : Fin 1 ↦ idStencil2D) U =
      (α / δx ^ 2) • NeuralNetwork.conv2DSame (r := 1) laplacianStencil2D U + U -
        Matrix.hadamard U U := by
  rw [semidiscreteQuadraticRHS_def, NeuralNetwork.conv2DSame_add_left,
    NeuralNetwork.conv2DSame_smul_left, conv2DSame_idStencil2D, Fin.sum_univ_one]
  simp [sub_eq_add_neg, add_assoc]

/-- **`5 × 5` CNN expressivity for the Fisher equation** (Section 6, lines 440, 455, and 554,
): with `I = 1` quadratic interaction (`4 + 6 * 1 = 10` hidden channels), a
two-layer `5 × 5` `RePU 2` CNN reproduces `semidiscreteQuadraticRHS` for the Fisher
semi-discretization `L_fisher(α, δx) = (α / δx²) • laplacianStencil2D + idStencil2D`, `β = -1`,
`D₁ = D₂ = idStencil2D`. -/
theorem thm_repr_five_by_five_fisher {p : ℕ} [NeZero p] (α δx : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    twoLayerCNNRHS (C := 10) (r₁ := 2) (r₂ := 2) (NeuralNetwork.repu 2)
        (fun c cin ↦
          NeuralNetwork.embedKernel2D (by decide : 1 ≤ 2)
            (reprQuadraticK ((α / δx ^ 2) • laplacianStencil2D + idStencil2D)
              (fun _ : Fin 1 ↦ idStencil2D) (fun _ : Fin 1 ↦ idStencil2D) c cin))
        (fun cout c ↦
          NeuralNetwork.embedKernel2D (by decide : 0 ≤ 2)
            (reprQuadraticH (fun _ : Fin 1 ↦ (-1 : ℝ)) cout c))
        (reprQuadraticB1 1) reprQuadraticB2 U =
      semidiscreteQuadraticRHS (r := 1) ((α / δx ^ 2) • laplacianStencil2D + idStencil2D)
        (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ idStencil2D)
        (fun _ : Fin 1 ↦ idStencil2D) U :=
  thm_repr_quadratic_pde_five_by_five ((α / δx ^ 2) • laplacianStencil2D + idStencil2D)
    (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ idStencil2D) (fun _ : Fin 1 ↦ idStencil2D) U

/-- Nonnegativity of the maximum entrywise test error `maxE(m)` (`\eqref{eq:maxE}`). -/
theorem maxAbsError_nonneg {N p : ℕ} [NeZero N] [NeZero p]
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    0 ≤ maxAbsError N_θ U m := by
  rw [maxAbsError_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun idx : Fin N × Fin p × Fin p ↦
      |((N_θ^[m] (U idx.1 0) - U idx.1 m) idx.2.1 idx.2.2)|)
      (Finset.mem_univ (0, 0, 0)))

/-- Vanishing of `maxE(m)` when `N_θ^[m]` reproduces every test trajectory at step `m`. -/
theorem maxAbsError_eq_zero_of_exact {N p : ℕ} [NeZero N] [NeZero p]
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ)
    (hexact : ∀ n : Fin N, N_θ^[m] (U n 0) = U n m) :
    maxAbsError N_θ U m = 0 := by
  refine le_antisymm ?_ (maxAbsError_nonneg N_θ U m)
  rw [maxAbsError_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun idx _ ↦ ?_
  simp [hexact idx.1]

/-- Nonnegativity of the spatial mean squared test error `mse(m)` (`\eqref{eq:mseE}`). -/
theorem meanSqError_nonneg {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    0 ≤ meanSqError N_θ U m := by
  rw [meanSqError_def]
  positivity

/-- Vanishing of `mse(m)` when `N_θ^[m]` reproduces every test trajectory at step `m`. -/
theorem meanSqError_eq_zero_of_exact {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ)
    (hexact : ∀ n : Fin N, N_θ^[m] (U n 0) = U n m) :
    meanSqError N_θ U m = 0 := by
  rw [meanSqError_def]
  have hsum : (∑ n : Fin N, (1 / ((p : ℝ) ^ 2)) * ‖N_θ^[m] (U n 0) - U n m‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [hexact n]
  rw [hsum, mul_zero]

/-- Nonnegativity of the average Frobenius relative test error `rE(m)` (`\eqref{eq:relE}`). -/
theorem avgRelError_nonneg {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    0 ≤ avgRelError N_θ U m := by
  rw [avgRelError_def]
  positivity

/-- Vanishing of `rE(m)` when `N_θ^[m]` reproduces every test trajectory at step `m`. -/
theorem avgRelError_eq_zero_of_exact {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ)
    (hexact : ∀ n : Fin N, N_θ^[m] (U n 0) = U n m) :
    avgRelError N_θ U m = 0 := by
  rw [avgRelError_def]
  have hsum : (∑ n : Fin N, ‖N_θ^[m] (U n 0) - U n m‖ / ‖U n m‖) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [hexact n]
  rw [hsum, mul_zero]

/-! ### Section 6: Curriculum Training Scheduler (Algorithm 1) -/

/-- Exact characterization of the single-epoch learning-rate update in Algorithm 1: epochs `e =
135` and `e = 270` divide `lr` by `10`, and all other epochs
leave `lr` unchanged. In Algorithm 1 (, line 480), `e ∈ [135, 270]` denotes the
discrete two-element milestone list `[135, 270]` ("dividing the learning rate by 10 every 135
epochs", line 468), matching `e = 135 ∨ e = 270` in `curriculumStep`. -/
theorem curriculumStep_lr_eq (e : ℕ) (st : CurriculumRun) :
    (curriculumStep e st).lr = if e = 135 ∨ e = 270 then st.lr / 10 else st.lr :=
  rfl

private lemma curriculum_foldl_lr_eq (k : ℕ) (st : CurriculumRun) :
    ((List.range k).foldl (fun s e ↦ curriculumStep e s) st).lr =
      if k ≤ 135 then st.lr
      else if k ≤ 270 then st.lr / 10
      else st.lr / 100 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      curriculumStep_lr_eq, ih]
    split_ifs <;> first | omega | ring

private lemma curriculum_foldl_horizon (l : List ℕ) (st : CurriculumRun) :
    (l.foldl (fun s e ↦ curriculumStep e s) st).horizon = st.horizon := by
  induction l generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma curriculum_foldl_baseLr (l : List ℕ) (st : CurriculumRun) :
    (l.foldl (fun s e ↦ curriculumStep e s) st).baseLr = st.baseLr := by
  induction l generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Running `135` initial epochs (`e = 0, …, 134`) in Algorithm 1 keeps
`lr` equal to the stage base learning rate `ℓ`. -/
theorem alg_curriculum_stage_epochs (M : ℕ) (ℓ : ℝ) :
    (runCurriculumStage 135 M ℓ).lr = ℓ := by
  rw [runCurriculumStage_def, curriculum_foldl_lr_eq]
  norm_num

/-- Running a full `300`-epoch curriculum stage in Algorithm 1 divides the
learning rate by `10` at epochs `e = 135` and `e = 270`, ending at `ℓ / 100`. -/
theorem alg_curriculum_stage_full (M : ℕ) (ℓ : ℝ) :
    (runCurriculumStage 300 M ℓ).lr = ℓ / 100 := by
  rw [runCurriculumStage_def, curriculum_foldl_lr_eq]
  norm_num

/-- Across the three curriculum stages `M ∈ [2, 3, 4]` of Algorithm 1
starting from `ℓ₀ = 5e-3` with halving `ℓ ← ℓ / 2`, `runFullCurriculum (5e-3 : ℝ)` produces base
learning rates `[0.005, 0.0025, 0.00125]` and horizons `[2, 3, 4]`. -/
theorem alg_curriculum_stage_baseLrs :
    (runFullCurriculum (5e-3 : ℝ)).map CurriculumRun.baseLr = [0.005, 0.0025, 0.00125] ∧
    (runFullCurriculum (5e-3 : ℝ)).map CurriculumRun.horizon = [2, 3, 4] := by
  change
    ([runCurriculumStage 300 2 (5e-3 : ℝ), runCurriculumStage 300 3 ((5e-3 : ℝ) / 2),
      runCurriculumStage 300 4 ((5e-3 : ℝ) / 4)]).map CurriculumRun.baseLr =
      [0.005, 0.0025, 0.00125] ∧
    ([runCurriculumStage 300 2 (5e-3 : ℝ), runCurriculumStage 300 3 ((5e-3 : ℝ) / 2),
      runCurriculumStage 300 4 ((5e-3 : ℝ) / 4)]).map CurriculumRun.horizon = [2, 3, 4]
  simp only [runCurriculumStage_def, List.map_cons, List.map_nil,
    curriculum_foldl_baseLr, curriculum_foldl_horizon]
  norm_num

/-! ### Non-Vacuity Witness on a Non-Degenerate `3 × 3` Periodic Grid -/

/-- Non-vacuity witness on a non-degenerate `3 × 3` periodic grid confirming that
`twoLayerCNNRHS` with `RePU 2` represents a nontrivial advection-diffusion-reaction PDE
(`L = laplacianStencil2D`, `I = 1`, `β 0 = -1`, `D₁ 0 = idStencil2D`, `D₂ 0 = idStencil2D`) on a
non-constant input matrix `U`. -/
theorem exists_nondegenerate_grid_witness :
    ∃ (L D₁ D₂ : Matrix (Fin 3) (Fin 3) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
      U ≠ 0 ∧
      twoLayerCNNRHS (r₁ := 1) (r₂ := 0) (NeuralNetwork.repu 2)
          (reprQuadraticK L (fun _ : Fin 1 ↦ D₁) (fun _ : Fin 1 ↦ D₂))
          (reprQuadraticH (fun _ : Fin 1 ↦ (-1 : ℝ)))
          (reprQuadraticB1 1) reprQuadraticB2 U =
        semidiscreteQuadraticRHS (r := 1) L (fun _ : Fin 1 ↦ (-1 : ℝ))
          (fun _ : Fin 1 ↦ D₁) (fun _ : Fin 1 ↦ D₂) U := by
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  refine ⟨laplacianStencil2D, idStencil2D, idStencil2D, U, ?_, ?_⟩
  · intro h
    have h00 : U 0 0 = 0 := by
      have := congrFun (congrFun h 0) 0
      simpa using this
    simp [U] at h00
  · exact thm_repr_quadratic_pde laplacianStencil2D (fun _ : Fin 1 ↦ (-1 : ℝ))
      (fun _ : Fin 1 ↦ idStencil2D) (fun _ : Fin 1 ↦ idStencil2D) U

end Papers.arxiv_2305_00723
