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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Conv2D
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Core Definitions for Pixel-Data PDE Predictions and Two-Layer CNNs

Core definitions for Sections 2–6 of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`):
ResNet blocks, substepped integrators, rollout losses, semi-discrete quadratic PDE right-hand
sides (via `Matrix.hadamard`), two-layer periodic CNNs (via `Matrix.map`), 2D finite-difference
stencils, Frobenius tangent projections (via `TauCeti.Analysis.Matrix.Frobenius`),
Lagrange-multiplier Euler updates, test metrics, and Algorithm 1 curriculum scheduling.
-/

public section

namespace Papers.arxiv_2305_00723

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 2–3: Residual Networks, Substepped Integrators, Losses, and Semi-Discrete PDEs -/

/-- A single residual network block `x ↦ x + F x` (explicit Euler step of size `1`). -/
@[expose] def resNetStep {E : Type*} [Add E] (F : E → E) (x : E) : E :=
  x + F x

@[simp]
lemma resNetStep_apply {E : Type*} [Add E] (F : E → E) (x : E) :
    resNetStep F x = x + F x :=
  rfl

/-- Composition of `L` residual network layers `x ↦ x + F_i x` ordered from `i = 0` to `L - 1`. -/
@[expose] def resNetCompose {E : Type*} [Add E] : ∀ {L : ℕ}, (Fin L → E → E) → E → E
  | 0, _, x => x
  | _ + 1, F, x => resNetStep (F (Fin.last _)) (resNetCompose (fun i ↦ F i.castSucc) x)

@[simp]
lemma resNetCompose_zero {E : Type*} [Add E] (F : Fin 0 → E → E) (x : E) :
    resNetCompose F x = x :=
  rfl

@[simp]
lemma resNetCompose_succ {E : Type*} [Add E] {L : ℕ} (F : Fin (L + 1) → E → E) (x : E) :
    resNetCompose F x =
      resNetStep (F (Fin.last L)) (resNetCompose (fun i ↦ F i.castSucc) x) :=
  rfl

/-- `k`-fold substepped numerical integrator `φ^[k]`. -/
@[expose] def substepIntegrate {E : Type*} (k : ℕ) (φ : E → E) (x : E) : E :=
  φ^[k] x

@[simp]
lemma substepIntegrate_apply {E : Type*} (k : ℕ) (φ : E → E) (x : E) :
    substepIntegrate k φ x = φ^[k] x :=
  rfl

/-- Multi-step mean squared rollout loss `\eqref{eq:lossPixel}` over `N` initial conditions and `Q`
rollout steps. -/
noncomputable def rolloutLoss {E : Type*} [SeminormedAddCommGroup E] {N Q : ℕ}
    (Φ N_θ : E → E) (U₀ : Fin N → E) : ℝ :=
  (1 / ((N : ℝ) * (Q : ℝ))) *
    ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2

lemma rolloutLoss_def {E : Type*} [SeminormedAddCommGroup E] {N Q : ℕ}
    (Φ N_θ : E → E) (U₀ : Fin N → E) :
    rolloutLoss (Q := Q) Φ N_θ U₀ =
      (1 / ((N : ℝ) * (Q : ℝ))) *
        ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2 := by
  unfold rolloutLoss
  rfl

/-- Noise-injected multi-step rollout loss `\eqref{eq:lossNoise}` on `U₀ n + δ n`. -/
noncomputable def noisyRolloutLoss {E : Type*} [SeminormedAddCommGroup E] {N Q : ℕ}
    (Φ N_θ : E → E) (U₀ δ : Fin N → E) : ℝ :=
  (1 / ((N : ℝ) * (Q : ℝ))) *
    ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n + δ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2

lemma noisyRolloutLoss_def {E : Type*} [SeminormedAddCommGroup E] {N Q : ℕ}
    (Φ N_θ : E → E) (U₀ δ : Fin N → E) :
    noisyRolloutLoss (Q := Q) Φ N_θ U₀ δ =
      (1 / ((N : ℝ) * (Q : ℝ))) *
        ∑ n : Fin N, ∑ q : Fin Q, ‖N_θ^[q.1 + 1] (U₀ n + δ n) - Φ^[q.1 + 1] (U₀ n)‖ ^ 2 := by
  unfold noisyRolloutLoss
  rfl

/-- Right-hand side `F(U) = L * U + ∑ i, β_i • ((D₁_i * U) ⊙ (D₂_i * U))` of a spatially
semi-discretized quadratic PDE `\eqref{eq:semi}` on a periodic `p × p` grid. -/
@[expose] def semidiscreteQuadraticRHS {p r I : ℕ} [NeZero p]
    (L : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  NeuralNetwork.conv2DSame L U +
    ∑ i : Fin I,
      β i • Matrix.hadamard (NeuralNetwork.conv2DSame (D₁ i) U) (NeuralNetwork.conv2DSame (D₂ i) U)

lemma semidiscreteQuadraticRHS_def {p r I : ℕ} [NeZero p]
    (L : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) (β : Fin I → ℝ)
    (D₁ D₂ : Fin I → Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    semidiscreteQuadraticRHS L β D₁ D₂ U =
      NeuralNetwork.conv2DSame L U +
        ∑ i : Fin I,
          β i •
            Matrix.hadamard (NeuralNetwork.conv2DSame (D₁ i) U) (NeuralNetwork.conv2DSame (D₂ i) U)
              :=
  rfl

/-! ### Section 4: Two-Layer CNN Right-Hand Side and Finite-Difference Stencils -/

/-- Two-layer periodic 2D convolutional vector field `\eqref{eq:pp}`:
`F_θ(U) = H * σ(K * U + b₁) + b₂`. -/
@[expose] def twoLayerCNNRHS {p C r₁ r₂ : ℕ} [NeZero p]
    (σ : ℝ → ℝ)
    (K : NeuralNetwork.FilterTensor2D C 1 (2 * r₁ + 1) ℝ)
    (H : NeuralNetwork.FilterTensor2D 1 C (2 * r₂ + 1) ℝ)
    (b₁ : Fin C → ℝ) (b₂ : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let hidden :=
    NeuralNetwork.actChannelTensor σ
      (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K (fun _ ↦ U)) b₁)
  NeuralNetwork.conv2DMultiSame H hidden 0 + Matrix.of fun _ _ ↦ b₂

@[simp]
lemma twoLayerCNNRHS_apply {p C r₁ r₂ : ℕ} [NeZero p]
    (σ : ℝ → ℝ)
    (K : NeuralNetwork.FilterTensor2D C 1 (2 * r₁ + 1) ℝ)
    (H : NeuralNetwork.FilterTensor2D 1 C (2 * r₂ + 1) ℝ)
    (b₁ : Fin C → ℝ) (b₂ : ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    twoLayerCNNRHS σ K H b₁ b₂ U i j =
      (∑ c : Fin C,
        NeuralNetwork.conv2DSame (H 0 c)
          ((NeuralNetwork.conv2DSame (K c 0) U + Matrix.of fun _ _ ↦ b₁ c).map σ) i j) + b₂ := by
  simp only [twoLayerCNNRHS, NeuralNetwork.conv2DMultiSame_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  ext x y
  simp [NeuralNetwork.actChannelTensor_apply, NeuralNetwork.addChannelBias_apply, Matrix.map_apply]

/-- Identity `3 × 3` point-evaluation stencil `[[0, 0, 0], [0, 1, 0], [0, 0, 0]]`. -/
@[expose] def idStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then 1 else 0

@[simp]
lemma idStencil2D_apply (a b : Fin 3) :
    idStencil2D a b = if a = 1 ∧ b = 1 then 1 else 0 :=
  rfl

/-- Standard `3 × 3` five-point discrete Laplacian stencil `[[0, 1, 0], [1, -4, 1], [0, 1, 0]]`. -/
@[expose] def laplacianStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = 1 ∧ b = 1 then -4
    else if (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ ((a = 0 ∨ a = 2) ∧ b = 1) then 1
    else 0

@[simp]
lemma laplacianStencil2D_apply (a b : Fin 3) :
    laplacianStencil2D a b =
      if a = 1 ∧ b = 1 then -4
      else if (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ ((a = 0 ∨ a = 2) ∧ b = 1) then 1
      else 0 :=
  rfl

/-- Second-order `3 × 3` centered difference stencil in `x`. -/
@[expose] noncomputable def derivXStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if b = 1 then if a = 2 then (1 / 2 : ℝ) else if a = 0 then -(1 / 2 : ℝ) else 0 else 0

@[simp]
lemma derivXStencil2D_apply (a b : Fin 3) :
    derivXStencil2D a b =
      if b = 1 then if a = 2 then (1 / 2 : ℝ) else if a = 0 then -(1 / 2 : ℝ) else 0 else 0 :=
  rfl

/-- Second-order `3 × 3` centered difference stencil in `y`. -/
@[expose] noncomputable def derivYStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = 1 then if b = 2 then (1 / 2 : ℝ) else if b = 0 then -(1 / 2 : ℝ) else 0 else 0

@[simp]
lemma derivYStencil2D_apply (a b : Fin 3) :
    derivYStencil2D a b =
      if a = 1 then if b = 2 then (1 / 2 : ℝ) else if b = 0 then -(1 / 2 : ℝ) else 0 else 0 :=
  rfl

/-- Second-order `3 × 3` centered second-derivative stencil in `x`. -/
@[expose] def derivXXStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if b = 1 then if a = 1 then -2 else 1 else 0

@[simp]
lemma derivXXStencil2D_apply (a b : Fin 3) :
    derivXXStencil2D a b = if b = 1 then if a = 1 then -2 else 1 else 0 :=
  rfl

/-- Second-order `3 × 3` centered second-derivative stencil in `y`. -/
@[expose] def derivYYStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if a = 1 then if b = 1 then -2 else 1 else 0

@[simp]
lemma derivYYStencil2D_apply (a b : Fin 3) :
    derivYYStencil2D a b = if a = 1 then if b = 1 then -2 else 1 else 0 :=
  rfl

/-- Second-order `3 × 3` centered mixed partial derivative stencil `∂_{xy}`. -/
@[expose] noncomputable def derivXYStencil2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if (a = 2 ∧ b = 2) ∨ (a = 0 ∧ b = 0) then (1 / 4 : ℝ)
    else if (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) then -(1 / 4 : ℝ)
    else 0

@[simp]
lemma derivXYStencil2D_apply (a b : Fin 3) :
    derivXYStencil2D a b =
      if (a = 2 ∧ b = 2) ∨ (a = 0 ∧ b = 0) then (1 / 4 : ℝ)
      else if (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) then -(1 / 4 : ℝ)
      else 0 :=
  rfl

/-! ### Section 5–6: Norm-Preserving Methods, Test Metrics, and Curriculum Scheduler -/

/-- Orthogonal projection of `G(U)` onto the tangent space at
`U` to the Frobenius sphere `{V | ‖V‖ = ‖U‖}`. -/
noncomputable def sphereTangentProj {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  G U - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) • U

lemma sphereTangentProj_def {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    sphereTangentProj G U = G U - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) • U := by
  unfold sphereTangentProj
  rfl

/-- Lagrange-multiplier norm-preserving Euler step `\eqref{eq:projectionMethod}`. -/
noncomputable def lagrangeEulerStep {p : ℕ} (δt : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let Utilde := U + δt • F U
  (‖U‖ / ‖Utilde‖) • Utilde

lemma lagrangeEulerStep_def {p : ℕ} (δt : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    lagrangeEulerStep δt F U = (‖U‖ / ‖U + δt • F U‖) • (U + δt • F U) := by
  unfold lagrangeEulerStep
  rfl

/-- Maximum entrywise test error `maxE(m)` (`\eqref{eq:maxE}`). -/
noncomputable def maxAbsError {N p : ℕ} [NeZero N] [NeZero p]
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun idx : Fin N × Fin p × Fin p ↦
    |((N_θ^[m] (U idx.1 0) - U idx.1 m) idx.2.1 idx.2.2)|

lemma maxAbsError_def {N p : ℕ} [NeZero N] [NeZero p]
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    maxAbsError N_θ U m =
      Finset.sup' Finset.univ Finset.univ_nonempty fun idx : Fin N × Fin p × Fin p ↦
        |((N_θ^[m] (U idx.1 0) - U idx.1 m) idx.2.1 idx.2.2)| := by
  unfold maxAbsError
  rfl

/-- Average spatial mean-squared test error `mse(m)` (`\eqref{eq:mseE}`). -/
noncomputable def meanSqError {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, (1 / ((p : ℝ) ^ 2)) * ‖N_θ^[m] (U n 0) - U n m‖ ^ 2

lemma meanSqError_def {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    meanSqError N_θ U m =
      (1 / (N : ℝ)) * ∑ n : Fin N, (1 / ((p : ℝ) ^ 2)) * ‖N_θ^[m] (U n 0) - U n m‖ ^ 2 := by
  unfold meanSqError
  rfl

/-- Average Frobenius relative test error `rE(m)` (`\eqref{eq:relE}`). -/
noncomputable def avgRelError {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ‖N_θ^[m] (U n 0) - U n m‖ / ‖U n m‖

lemma avgRelError_def {N p : ℕ}
    (N_θ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Fin N → ℕ → Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    avgRelError N_θ U m =
      (1 / (N : ℝ)) * ∑ n : Fin N, ‖N_θ^[m] (U n 0) - U n m‖ / ‖U n m‖ := by
  unfold avgRelError
  rfl

/-- State of the curriculum learning rate scheduler in Algorithm 1. -/
@[ext]
structure CurriculumRun where
  /-- Current horizon length `M ∈ {2, 3, 4}`. -/
  horizon : ℕ
  /-- Current base learning rate `ℓ`. -/
  baseLr : ℝ
  /-- Active step learning rate `lr`. -/
  lr : ℝ

/-- Single epoch update of the learning-rate scheduler in Algorithm 1 (`e ∈ {135, 270}`, dividing
`lr` by `10` every `135` epochs). -/
@[expose] noncomputable def curriculumStep (e : ℕ) (st : CurriculumRun) : CurriculumRun :=
  { st with lr := if e = 135 ∨ e = 270 then st.lr / 10 else st.lr }

/-- Runs `epochs` epochs within a curriculum stage starting at `baseLr`. -/
@[expose] noncomputable def runCurriculumStage (epochs : ℕ) (M : ℕ) (baseLr : ℝ) : CurriculumRun :=
  (List.range epochs).foldl (fun st e ↦ curriculumStep e st)
    { horizon := M, baseLr := baseLr, lr := baseLr }

lemma runCurriculumStage_def (epochs : ℕ) (M : ℕ) (baseLr : ℝ) :
    runCurriculumStage epochs M baseLr =
      (List.range epochs).foldl (fun st e ↦ curriculumStep e st)
        { horizon := M, baseLr := baseLr, lr := baseLr } :=
  rfl

/-- Full outer curriculum schedule of Algorithm 1 across stages `M ∈ [2, 3, 4]` with
`Epochs = 300` and `ℓ ← ℓ / 2` between stages. -/
@[expose] noncomputable def runFullCurriculum (ℓ₀ : ℝ) : List CurriculumRun :=
  [runCurriculumStage 300 2 ℓ₀, runCurriculumStage 300 3 (ℓ₀ / 2),
    runCurriculumStage 300 4 (ℓ₀ / 4)]

end Papers.arxiv_2305_00723
