module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_16188.SRkUpdate
public import Papers.arxiv_2303_16188.SelfConcordantStep
public import Papers.arxiv_2303_16188.Sequences
public import Papers.arxiv_2303_16188.StochasticSequences

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Rank-$k$ Algorithm, Linear Convergence, and Refined Step Bounds

This module formalizes Algorithm 1, Theorem 4.2, Appendix C, shared Hessian-integral helpers, and
the refined one-step quasi-Newton bounds needed for Theorem 4.3 of Chengchang Liu, Cheng Chen, and
Luo Luo, *Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`, under standard Lean axioms. Full-rank
$k = d$ exact Newton recovery (Corollary 4.6) is formalized in
`Papers.arxiv_2303_16188.SRkNewtonRecovery`.

## Main declarations

- **Quasi-Newton step, rescaling, and `SR-k` iterates (Algorithm 1)**:
  - `Papers.arxiv_2303_16188.qnNextPoint`, `Papers.arxiv_2303_16188.qnScaledEst`:
    quasi-Newton primal step $x_+ = x - G^{-1}\nabla f(x)$ and self-concordant rescaled Hessian
    estimator $\tilde{G} = (1 + M \|x_+ - x\|_x) G$.
  - `Papers.arxiv_2303_16188.stdGaussianSeqMeasure`: infinite product probability measure of
    independent $d \times k$ standard Gaussian direction matrices on
    $\mathbb{N} \to \mathbb{R}^{d \times k}$.
  - `Papers.arxiv_2303_16188.randSRkState`, `Papers.arxiv_2303_16188.randSRkIter`,
    `Papers.arxiv_2303_16188.randSRkEst`, `Papers.arxiv_2303_16188.measurable_randSRkState`,
    `Papers.arxiv_2303_16188.measurable_randSRkIter`,
    `Papers.arxiv_2303_16188.measurable_randSRkEst`: randomized `SR-k` sequences and Borel
    measurability.
  - `Papers.arxiv_2303_16188.greedySRkState`, `Papers.arxiv_2303_16188.greedySRkIter`,
    `Papers.arxiv_2303_16188.greedySRkEst`, `Papers.arxiv_2303_16188.greedyDirSeq`:
    greedy coordinate `SR-k` sequences and realization as a trajectory of `randSRkState`.
- **Global linear convergence (Theorem 4.2)**:
  - `Papers.arxiv_2303_16188.randSRk_linear_convergence`,
    `Papers.arxiv_2303_16188.greedySRk_linear_convergence`: Loewner sandwich
    $\nabla^2 f(x_t) \preceq G_t \preceq \frac{3\eta_0}{2}\nabla^2 f(x_t)$ and geometric Newton
    decrement decay $\lambda(x_t) \le (1 - 1 / (2\eta_0))^t \lambda(x_0)$.
- **Shared Hessian, bilinear-bound, and integral helpers**:
  - `Papers.arxiv_2303_16188.abs_two_dotProduct_mulVec_le_symm_smul`,
    `Papers.arxiv_2303_16188.intervalIntegral_sum_finset`,
    `Papers.arxiv_2303_16188.continuous_hessianMatrix_line`,
    `Papers.arxiv_2303_16188.hessian_dotProduct_sub_le`,
    `Papers.arxiv_2303_16188.gradient_sub_eq_intervalIntegral_mulVec`,
    `Papers.arxiv_2303_16188.dotProduct_intervalIntegral_mulVec`.
- **Refined one-step quasi-Newton bounds**:
  - `Papers.arxiv_2303_16188.quasiNewton_step_refined_bounds`,
    `Papers.arxiv_2303_16188.quasiNewton_step_one_add_le`,
    `Papers.arxiv_2303_16188.sqrt_eta_diff_le`,
    `Papers.arxiv_2303_16188.telescoping_step_scalar`.

## Source correspondence

- Section 4 (`symmetric-rank-k-preprint.tex`, lines 760–887):
  - Algorithm 1 (`\label{alg:SRK}`, lines 819–833): `qnNextPoint`, `qnScaledEst`,
    `stdGaussianSeqMeasure`, `randSRkState`, `randSRkIter`, `randSRkEst`, `greedySRkState`,
    `greedySRkIter`, `greedySRkEst`.
  - Theorem 4.2 (`\label{thm:srklinear}`, lines 803–815) and Appendix C
    (`symmetric-rank-k-preprint.tex`, lines 1626–1695): `randSRk_linear_convergence`,
    `greedySRk_linear_convergence`.
- Appendix D (`symmetric-rank-k-preprint.tex`, lines 1698–1853):
  - One-step step-norm and telescoping inequalities used in Theorem 4.3:
    `quasiNewton_step_refined_bounds`, `quasiNewton_step_one_add_le`, `sqrt_eta_diff_le`,
    `telescoping_step_scalar`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Quasi-Newton Step, Rescaled Estimator, and `SR-k` Trajectories -/

/-- Quasi-Newton primal update `x - G⁻¹ ∇f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def qnNextPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)

/-- Definitional unfolding of `qnNextPoint`. -/
theorem qnNextPoint_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) :
    qnNextPoint f x G = x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x) := by rw [qnNextPoint]

/-- Self-concordant rescaled Hessian estimator `(1 + M * ‖qnNextPoint f x G - x‖_x) • G`. -/
def qnScaledEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + M * localNorm f x (qnNextPoint f x G - x)) • G

/-- Definitional unfolding of `qnScaledEst`. -/
theorem qnScaledEst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) :
    qnScaledEst f M x G = (1 + M * localNorm f x (qnNextPoint f x G - x)) • G := by rw [qnScaledEst]

/-- Infinite product probability measure on `ℕ → Matrix (Fin d) (Fin k) ℝ` whose coordinates are
independent standard `d × k` Gaussian random matrices `stdGaussianMatrix d k`. -/
def stdGaussianSeqMeasure (d k : ℕ) : Measure (ℕ → Matrix (Fin d) (Fin k) ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussianMatrix d k)

/-- Definitional unfolding of `stdGaussianSeqMeasure`. -/
theorem stdGaussianSeqMeasure_def (d k : ℕ) :
    stdGaussianSeqMeasure d k = Measure.infinitePi (fun _ : ℕ ↦ stdGaussianMatrix d k) := by
  rw [stdGaussianSeqMeasure]

/-- `stdGaussianSeqMeasure d k` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianSeqMeasure (d k : ℕ) :
    IsProbabilityMeasure (stdGaussianSeqMeasure d k) := by
  rw [stdGaussianSeqMeasure_def]; infer_instance

/-- Coupled primal-estimator state sequence `(x_t, G_t)` of the `SR-k` method driven by a sequence
of `d × k` direction matrices `U : ℕ → Matrix (Fin d) (Fin k) ℝ`. -/
def randSRkState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀)
  | t + 1 =>
      let p := randSRkState f M x₀ G₀ U t
      let x' := qnNextPoint f p.1 p.2
      let G' := qnScaledEst f M p.1 p.2
      (x', srkUpdate G' (hessianMatrix f x') (U t))

/-- Primal iterate sequence `x_t` of the randomized (or direction-sequence) `SR-k` method. -/
def randSRkIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (randSRkState f M x₀ G₀ U t).1

/-- Definitional unfolding of `randSRkIter`. -/
theorem randSRkIter_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkIter f M x₀ G₀ U t = (randSRkState f M x₀ G₀ U t).1 := by rw [randSRkIter]

/-- Hessian estimator sequence `G_t` of the randomized (or direction-sequence) `SR-k` method. -/
def randSRkEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (randSRkState f M x₀ G₀ U t).2

/-- Definitional unfolding of `randSRkEst`. -/
theorem randSRkEst_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkEst f M x₀ G₀ U t = (randSRkState f M x₀ G₀ U t).2 := by rw [randSRkEst]

@[simp] theorem randSRkState_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : randSRkState f M x₀ G₀ U 0 = (x₀, G₀) := by
  rw [randSRkState]

@[simp] theorem randSRkState_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkState f M x₀ G₀ U (t + 1) =
      let x' := qnNextPoint f (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t)
      let G' := qnScaledEst f M (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t)
      (x', srkUpdate G' (hessianMatrix f x') (U t)) := by
  rw [randSRkState, ← randSRkIter_def, ← randSRkEst_def]

@[simp] theorem randSRkIter_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : randSRkIter f M x₀ G₀ U 0 = x₀ := by
  rw [randSRkIter, randSRkState_zero]

@[simp] theorem randSRkIter_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkIter f M x₀ G₀ U (t + 1) =
      qnNextPoint f (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t) := by
  rw [randSRkIter, randSRkState_succ]

@[simp] theorem randSRkEst_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : randSRkEst f M x₀ G₀ U 0 = G₀ := by
  rw [randSRkEst, randSRkState_zero]

@[simp] theorem randSRkEst_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkEst f M x₀ G₀ U (t + 1) =
      let x' := qnNextPoint f (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t)
      let G' := qnScaledEst f M (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t)
      srkUpdate G' (hessianMatrix f x') (U t) := by
  rw [randSRkEst, randSRkState_succ]

/-- Coupled primal-estimator state sequence `(x_t, G_t)` of the greedy coordinate `SR-k` method. -/
def greedySRkState {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀)
  | t + 1 =>
      let p := greedySRkState f M k x₀ G₀ t
      let x' := qnNextPoint f p.1 p.2
      let G' := qnScaledEst f M p.1 p.2
      let H' := hessianMatrix f x'
      (x', srkUpdate G' H' (greedyCoordMatrix k (G' - H')))

/-- Primal iterate sequence `x_t` of the greedy coordinate `SR-k` method. -/
def greedySRkIter {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (greedySRkState f M k x₀ G₀ t).1

/-- Definitional unfolding of `greedySRkIter`. -/
theorem greedySRkIter_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkIter f M k x₀ G₀ t = (greedySRkState f M k x₀ G₀ t).1 := by rw [greedySRkIter]

/-- Hessian estimator sequence `G_t` of the greedy coordinate `SR-k` method. -/
def greedySRkEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (greedySRkState f M k x₀ G₀ t).2

/-- Definitional unfolding of `greedySRkEst`. -/
theorem greedySRkEst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkEst f M k x₀ G₀ t = (greedySRkState f M k x₀ G₀ t).2 := by rw [greedySRkEst]

@[simp] theorem greedySRkState_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    greedySRkState f M k x₀ G₀ 0 = (x₀, G₀) := by rw [greedySRkState]

@[simp] theorem greedySRkState_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkState f M k x₀ G₀ (t + 1) =
      let x' := qnNextPoint f (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      let G' := qnScaledEst f M (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      let H' := hessianMatrix f x'
      (x', srkUpdate G' H' (greedyCoordMatrix k (G' - H'))) := by
  rw [greedySRkState, ← greedySRkIter_def, ← greedySRkEst_def]

@[simp] theorem greedySRkIter_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    greedySRkIter f M k x₀ G₀ 0 = x₀ := by rw [greedySRkIter, greedySRkState_zero]

@[simp] theorem greedySRkIter_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkIter f M k x₀ G₀ (t + 1) =
      qnNextPoint f (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t) := by
  rw [greedySRkIter, greedySRkState_succ]

@[simp] theorem greedySRkEst_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    greedySRkEst f M k x₀ G₀ 0 = G₀ := by rw [greedySRkEst, greedySRkState_zero]

@[simp] theorem greedySRkEst_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkEst f M k x₀ G₀ (t + 1) =
      let x' := qnNextPoint f (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      let G' := qnScaledEst f M (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      let H' := hessianMatrix f x'
      srkUpdate G' H' (greedyCoordMatrix k (G' - H')) := by
  rw [greedySRkEst, greedySRkState_succ]

/-- The deterministic sequence of greedy coordinate direction matrices `E_k(G'_t - H'_{t+1})`
realizing `greedySRkState` as a trajectory of `randSRkState`. -/
def greedyDirSeq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin k) ℝ :=
  let x' := qnNextPoint f (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
  let G' := qnScaledEst f M (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
  greedyCoordMatrix k (G' - hessianMatrix f x')

/-- Definitional unfolding of `greedyDirSeq`. -/
theorem greedyDirSeq_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedyDirSeq f M k x₀ G₀ t =
      let x' := qnNextPoint f (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      let G' := qnScaledEst f M (greedySRkIter f M k x₀ G₀ t) (greedySRkEst f M k x₀ G₀ t)
      greedyCoordMatrix k (G' - hessianMatrix f x') := by rw [greedyDirSeq]

/-- Realization of `greedySRkState` as `randSRkState` driven by `greedyDirSeq`. -/
theorem greedySRkState_eq_randSRkState {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkState f M k x₀ G₀ t =
      randSRkState f M x₀ G₀ (greedyDirSeq f M k x₀ G₀) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hi : greedySRkIter f M k x₀ G₀ t = randSRkIter f M x₀ G₀ (greedyDirSeq f M k x₀ G₀) t := by
      rw [greedySRkIter_def, randSRkIter_def, ih]
    have he : greedySRkEst f M k x₀ G₀ t = randSRkEst f M x₀ G₀ (greedyDirSeq f M k x₀ G₀) t := by
      rw [greedySRkEst_def, randSRkEst_def, ih]
    rw [greedySRkState_succ, randSRkState_succ, greedyDirSeq_def, hi, he]

/-- Realization of `greedySRkIter` as `randSRkIter` driven by `greedyDirSeq`. -/
theorem greedySRkIter_eq_randSRkIter {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkIter f M k x₀ G₀ t =
      randSRkIter f M x₀ G₀ (greedyDirSeq f M k x₀ G₀) t := by
  rw [greedySRkIter_def, randSRkIter_def, greedySRkState_eq_randSRkState]

/-- Realization of `greedySRkEst` as `randSRkEst` driven by `greedyDirSeq`. -/
theorem greedySRkEst_eq_randSRkEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    greedySRkEst f M k x₀ G₀ t =
      randSRkEst f M x₀ G₀ (greedyDirSeq f M k x₀ G₀) t := by
  rw [greedySRkEst_def, randSRkEst_def, greedySRkState_eq_randSRkState]

/-! ### 2. Symmetry and Borel Measurability -/

/-- If `G₀` and all values of `hessianMatrix f` are Hermitian, then `randSRkEst f M x₀ G₀ U t` is
Hermitian for every direction sequence `U` and step `t`. -/
theorem isHermitian_randSRkEst {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    (randSRkEst f M x₀ G₀ U t).IsHermitian := by
  induction t with
  | zero => simpa using hG₀
  | succ t ih =>
    rw [randSRkEst_succ]
    refine isHermitian_srkUpdate ?_ (hH_herm _) (U t)
    rw [qnScaledEst_def]; exact ih.smul (IsSelfAdjoint.all _)

/-- Borel measurability of `ω ↦ toEuclideanCLM (𝕜 := ℝ) (A ω) (v ω)`. -/
theorem measurable_toEuclideanCLM_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (A ω) (v ω)) := by
  rw [show (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (A ω) (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, A ω i j * (v ω).ofLp j) by
    funext ω; ext i; simp [mulVec, dotProduct]]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
    (((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp hv)

/-- Borel measurability of `ω ↦ weightedNorm (A ω) (v ω)`. -/
theorem measurable_weightedNorm_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun ω ↦ weightedNorm (A ω) (v ω)) := by
  rw [show (fun ω ↦ weightedNorm (A ω) (v ω)) =
      fun ω ↦ √(∑ i : Fin d, (v ω).ofLp i * ∑ j : Fin d, A ω i j * (v ω).ofLp j) by
    funext ω; simp [weightedNorm_def, mulVec, dotProduct]]
  have hvi (j : Fin d) : Measurable (fun ω ↦ (v ω).ofLp j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp hv
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    (hvi i).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul (hvi j)))

/-- Borel measurability of `ω ↦ qnNextPoint f (x ω) (G ω)` when `gradient f` is continuous. -/
theorem measurable_qnNextPoint_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad : Continuous (gradient f))
    {x : Ω → EuclideanSpace ℝ (Fin d)} {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hx : Measurable x) (hG : Measurable G) :
    Measurable (fun ω ↦ qnNextPoint f (x ω) (G ω)) := by
  rw [show (fun ω ↦ qnNextPoint f (x ω) (G ω)) =
      fun ω ↦ x ω - toEuclideanCLM (𝕜 := ℝ) (G ω)⁻¹ (gradient f (x ω)) by
    funext ω; rw [qnNextPoint_def]]
  exact hx.sub (measurable_toEuclideanCLM_apply (TauCeti.measurable_matrix_inv.comp hG)
    (hgrad.measurable.comp hx))

/-- Borel measurability of `ω ↦ qnScaledEst f M (x ω) (G ω)` when `gradient f` and
`hessianMatrix f` are continuous. -/
theorem measurable_qnScaledEst_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hgrad : Continuous (gradient f)) (hhess : Continuous (hessianMatrix f))
    {x : Ω → EuclideanSpace ℝ (Fin d)} {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hx : Measurable x) (hG : Measurable G) :
    Measurable (fun ω ↦ qnScaledEst f M (x ω) (G ω)) := by
  have hx' := measurable_qnNextPoint_comp hgrad hx hG
  have hr : Measurable (fun ω ↦ localNorm f (x ω) (qnNextPoint f (x ω) (G ω) - x ω)) := by
    rw [show (fun ω ↦ localNorm f (x ω) (qnNextPoint f (x ω) (G ω) - x ω)) =
        fun ω ↦ weightedNorm (hessianMatrix f (x ω)) (qnNextPoint f (x ω) (G ω) - x ω) by
      funext ω; rw [localNorm_def]]
    exact measurable_weightedNorm_comp (hhess.measurable.comp hx) (hx'.sub hx)
  rw [show (fun ω ↦ qnScaledEst f M (x ω) (G ω)) =
      fun ω ↦ (1 + M * localNorm f (x ω) (qnNextPoint f (x ω) (G ω) - x ω)) • G ω by
    funext ω; rw [qnScaledEst_def]]
  exact (measurable_const.add (hr.const_mul M)).smul hG

/-- Borel measurability of `U ↦ randSRkState f M x₀ G₀ U t` whenever `gradient f` and
`hessianMatrix f` are continuous and `G₀` and `hessianMatrix f` are Hermitian. -/
theorem measurable_randSRkState {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hgrad : Continuous (gradient f)) (hhess : Continuous (hessianMatrix f))
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randSRkState f M x₀ G₀ U t) := by
  induction t with
  | zero => simpa only [randSRkState_zero] using measurable_const
  | succ t ih =>
    have hx : Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randSRkIter f M x₀ G₀ U t) := by
      simpa only [randSRkIter_def] using ih.fst
    have hG : Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randSRkEst f M x₀ G₀ U t) := by
      simpa only [randSRkEst_def] using ih.snd
    have hx' := measurable_qnNextPoint_comp hgrad hx hG
    have hH' : Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
        hessianMatrix f (qnNextPoint f (randSRkIter f M x₀ G₀ U t)
          (randSRkEst f M x₀ G₀ U t))) := hhess.measurable.comp hx'
    have hHerm : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ,
        (qnScaledEst f M (randSRkIter f M x₀ G₀ U t) (randSRkEst f M x₀ G₀ U t) -
          hessianMatrix f (qnNextPoint f (randSRkIter f M x₀ G₀ U t)
            (randSRkEst f M x₀ G₀ U t))).IsHermitian := fun U ↦ by
      rw [qnScaledEst_def]
      exact ((isHermitian_randSRkEst hH_herm hG₀ U t).smul (IsSelfAdjoint.all _)).sub (hH_herm _)
    simpa only [randSRkState_succ] using hx'.prodMk (measurable_srkUpdate
      (measurable_qnScaledEst_comp (M := M) hgrad hhess hx hG)
      hH' (measurable_pi_apply t) hHerm)

/-- Borel measurability of `U ↦ randSRkIter f M x₀ G₀ U t`. -/
theorem measurable_randSRkIter {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hgrad : Continuous (gradient f)) (hhess : Continuous (hessianMatrix f))
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randSRkIter f M x₀ G₀ U t) := by
  simpa only [randSRkIter_def] using (measurable_randSRkState hgrad hhess hH_herm hG₀ t).fst

/-- Borel measurability of `U ↦ randSRkEst f M x₀ G₀ U t`. -/
theorem measurable_randSRkEst {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hgrad : Continuous (gradient f)) (hhess : Continuous (hessianMatrix f))
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randSRkEst f M x₀ G₀ U t) := by
  simpa only [randSRkEst_def] using (measurable_randSRkState hgrad hhess hH_herm hG₀ t).snd

/-! ### 3. Global Linear Convergence of `SR-k` Methods (Theorem 4.2) -/

/-- Rescaled Loewner bound factor sequence `η_t` along an `SR-k` trajectory:
`η_0 = η₀` and `η_{t+1} = (1 + M * ‖x_{t+1} - x_t‖_{x_t})^2 * η_t`. -/
def srkEtaSeq {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (η₀ : ℝ) : ℕ → ℝ
  | 0 => η₀
  | t + 1 =>
      let x := randSRkIter f M x₀ G₀ U t; let x_next := randSRkIter f M x₀ G₀ U (t + 1)
      (1 + M * localNorm f x (x_next - x)) ^ 2 * srkEtaSeq f M x₀ G₀ U η₀ t

/-- Value of `srkEtaSeq` at step `0`. -/
@[simp] theorem srkEtaSeq_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (η₀ : ℝ) : srkEtaSeq f M x₀ G₀ U η₀ 0 = η₀ := by
  rw [srkEtaSeq]

/-- Recursive relation of `srkEtaSeq` at step `t + 1`. -/
@[simp] theorem srkEtaSeq_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (η₀ : ℝ) (t : ℕ) :
    srkEtaSeq f M x₀ G₀ U η₀ (t + 1) =
      (1 + M * localNorm f (randSRkIter f M x₀ G₀ U t)
        (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)) ^ 2 *
        srkEtaSeq f M x₀ G₀ U η₀ t := by rw [srkEtaSeq]

/-- Pathwise Loewner sandwich and positive-definiteness invariants for `srkEtaSeq` along any
direction sequence `U`. -/
theorem srkEtaSeq_invariants {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀) (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    1 ≤ srkEtaSeq f M x₀ G₀ U η₀ t ∧
      hessianMatrix f (randSRkIter f M x₀ G₀ U t) ≤ randSRkEst f M x₀ G₀ U t ∧
      randSRkEst f M x₀ G₀ U t ≤
        srkEtaSeq f M x₀ G₀ U η₀ t • hessianMatrix f (randSRkIter f M x₀ G₀ U t) ∧
      (randSRkEst f M x₀ G₀ U t).PosDef := by
  induction t with
  | zero =>
    have hH₀_pd := posDef_hessianMatrix hf hμ (h2f x₀)
    have hG₀_pd : G₀.PosDef := by
      simpa only [add_sub_cancel] using hH₀_pd.add_posSemidef (Matrix.le_iff.mp hG₀_lo)
    simpa [srkEtaSeq_zero] using ⟨hη₀, hG₀_lo, hG₀_hi, hG₀_pd⟩
  | succ t ih =>
    obtain ⟨hη_ge, hlo, hhi, _⟩ := ih
    let x := randSRkIter f M x₀ G₀ U t; let G := randSRkEst f M x₀ G₀ U t
    let x' := qnNextPoint f x G
    have hx' : randSRkIter f M x₀ G₀ U (t + 1) = x' := randSRkIter_succ f M x₀ G₀ U t
    have hr_nn : 0 ≤ M * localNorm f x (x' - x) := mul_nonneg hSC.nonneg (localNorm_nonneg f x _)
    have hη_succ_ge : 1 ≤ srkEtaSeq f M x₀ G₀ U η₀ (t + 1) := by
      rw [srkEtaSeq_succ, hx']; exact one_le_mul_of_one_le_of_one_le (by nlinarith) hη_ge
    have hresc := rescaled_hessian_loewner_bounds (x_plus := x') hSC (by linarith) hlo hhi
    dsimp only at hresc
    change hessianMatrix f x' ≤ (1 + M * localNorm f x (x - x')) • G ∧
      (1 + M * localNorm f x (x - x')) • G ≤
        (srkEtaSeq f M x₀ G₀ U η₀ t * (1 + M * localNorm f x (x - x')) ^ 2) •
          hessianMatrix f x' at hresc
    rw [show (1 + M * localNorm f x (x - x')) • G = qnScaledEst f M x G by
      rw [qnScaledEst_def, localNorm_sub_comm f x x x']] at hresc
    have hsrk := srkUpdate_le_smul hresc.1 hresc.2 (U t)
    rw [show srkEtaSeq f M x₀ G₀ U η₀ t * (1 + M * localNorm f x (x - x')) ^ 2 =
        srkEtaSeq f M x₀ G₀ U η₀ (t + 1) by
      rw [srkEtaSeq_succ, hx', localNorm_sub_comm f x x x', mul_comm]] at hsrk
    have hG_succ : randSRkEst f M x₀ G₀ U (t + 1) =
        srkUpdate (qnScaledEst f M x G) (hessianMatrix f x') (U t) :=
      randSRkEst_succ f M x₀ G₀ U t
    have hG'_pd : (randSRkEst f M x₀ G₀ U (t + 1)).PosDef := by
      rw [hG_succ]; exact posDef_srkUpdate (posDef_hessianMatrix hf hμ (h2f x')) hresc.1 (U t)
    rw [hx', hG_succ]; exact ⟨hη_succ_ge, hsrk.1, hsrk.2, hG'_pd⟩

/-- Coupled linear convergence bounds `srkEtaSeq ≤ 3 * η₀ / 2` and geometric Newton decrement
decay along any direction sequence `U`. -/
theorem srkEtaSeq_coupled_bounds {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    srkEtaSeq f M x₀ G₀ U η₀ t ≤ 3 * η₀ / 2 ∧
      newtonDecrement f (randSRkIter f M x₀ G₀ U t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  let lam (s : ℕ) : ℝ := newtonDecrement f (randSRkIter f M x₀ G₀ U s)
  let η_seq : ℕ → ℝ := srkEtaSeq f M x₀ G₀ U η₀
  have hinv := srkEtaSeq_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi U
  have hlam_rec : ∀ s, M * lam s ≤ 2 →
      lam (s + 1) ≤ (1 - 1 / η_seq s) * lam s + M * lam s ^ 2 / 2 +
        M ^ 2 * lam s ^ 3 / (4 * η_seq s) := fun s hMlam ↦ by
    obtain ⟨hη_ge, hlo, hhi, hG_pd⟩ := hinv s
    simpa only [lam, randSRkIter_succ, qnNextPoint_def] using
      quasiNewton_step_newtonDecrement_le hf h2f hSC hG_pd hη_ge hlo hhi hMlam
  have hη_rec : ∀ s, η_seq (s + 1) ≤ (1 + M * lam s) ^ 2 * η_seq s := fun s ↦ by
    obtain ⟨hη_ge, hlo, hhi, hG_pd⟩ := hinv s
    let rs := localNorm f (randSRkIter f M x₀ G₀ U s)
      (randSRkIter f M x₀ G₀ U (s + 1) - randSRkIter f M x₀ G₀ U s)
    have hrs_nn : 0 ≤ M * rs := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
    have hr_le : rs ≤ lam s := by
      dsimp only [rs, lam]; rw [randSRkIter_succ, qnNextPoint_def]
      exact quasiNewton_step_localNorm_le hG_pd hη_ge hlo hhi
    have hsq_le : (1 + M * rs) ^ 2 ≤ (1 + M * lam s) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [mul_le_mul_of_nonneg_left hr_le hSC.nonneg]) 2
    dsimp only [η_seq]; rw [srkEtaSeq_succ]; exact mul_le_mul_of_nonneg_right hsq_le (by linarith)
  have hc := coupled_linear_convergence (fun s ↦ newtonDecrement_nonneg f _)
    (fun s ↦ (hinv s).1) hSC.nonneg hSC.nonneg hlam_rec hη_rec
    (by simpa [lam, η_seq, srkEtaSeq_zero] using hinit) t
  exact ⟨hc.1.trans (by simpa [η_seq, srkEtaSeq_zero] using hc.2.1),
    by simpa [η_seq, lam] using hc.2.2⟩

/-- **Global linear convergence and two-sided Loewner sandwich for `randSRk` (Theorem 4.2).**
Under `1 ≤ η₀`, `M * λ(x₀) ≤ ln(3/2) / (4 * η₀)`, and
`∇²f(x₀) ≤ G₀ ≤ η₀ • ∇²f(x₀)`, for every direction sequence `U` and every `t : ℕ`:
`∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and `λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)`. -/
theorem randSRk_linear_convergence {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    hessianMatrix f (randSRkIter f M x₀ G₀ U t) ≤ randSRkEst f M x₀ G₀ U t ∧
      randSRkEst f M x₀ G₀ U t ≤
        (3 * η₀ / 2) • hessianMatrix f (randSRkIter f M x₀ G₀ U t) ∧
      newtonDecrement f (randSRkIter f M x₀ G₀ U t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  have hf := hL.differentiable
  obtain ⟨_, hlo, hhi_seq, _⟩ := srkEtaSeq_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi U t
  obtain ⟨hη_le, hlam⟩ := srkEtaSeq_coupled_bounds hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t
  have hH_psd := (posDef_hessianMatrix hf hμ (h2f (randSRkIter f M x₀ G₀ U t))).posSemidef
  refine ⟨hlo, hhi_seq.trans ?_, hlam⟩
  rw [Matrix.le_iff, ← sub_smul]; exact hH_psd.smul (by linarith)

/-- **Global linear convergence and two-sided Loewner sandwich for greedy `SR-k` (Theorem 4.2).** -/
theorem greedySRk_linear_convergence {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    hessianMatrix f (greedySRkIter f M k x₀ G₀ t) ≤ greedySRkEst f M k x₀ G₀ t ∧
      greedySRkEst f M k x₀ G₀ t ≤
        (3 * η₀ / 2) • hessianMatrix f (greedySRkIter f M k x₀ G₀ t) ∧
      newtonDecrement f (greedySRkIter f M k x₀ G₀ t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  rw [greedySRkIter_eq_randSRkIter, greedySRkEst_eq_randSRkEst]
  exact randSRk_linear_convergence h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi _ t

/-! ### 4. Shared Hessian, Bilinear-Bound, and Integral Helpers -/

/-- Off-diagonal bilinear form bound `2 * |u ⬝ᵥ (D *ᵥ w)| ≤ R * (u ⬝ᵥ (B *ᵥ u) + w ⬝ᵥ (B *ᵥ w))`
for symmetric matrices satisfying `-R • B ≤ D ≤ R • B`. -/
theorem abs_two_dotProduct_mulVec_le_symm_smul {d : ℕ}
    {B D : Matrix (Fin d) (Fin d) ℝ} {R : ℝ} (hB : B.IsSymm) (hD : D.IsSymm)
    (hlo : -R • B ≤ D) (hhi : D ≤ R • B) (u w : Fin d → ℝ) :
    2 * |u ⬝ᵥ (D *ᵥ w)| ≤ R * (u ⬝ᵥ (B *ᵥ u) + w ⬝ᵥ (B *ᵥ w)) := by
  have h1 : 0 ≤ (u + w) ⬝ᵥ ((R • B - D) *ᵥ (u + w)) := by
    simpa using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u + w)
  have h2 : 0 ≤ (u - w) ⬝ᵥ ((D - (-R • B)) *ᵥ (u - w)) := by
    simpa using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u - w)
  have h3 : 0 ≤ (u - w) ⬝ᵥ ((R • B - D) *ᵥ (u - w)) := by
    simpa using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u - w)
  have h4 : 0 ≤ (u + w) ⬝ᵥ ((D - (-R • B)) *ᵥ (u + w)) := by
    simpa using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u + w)
  have hsymD : w ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ (D *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
  have hsymB : w ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (B *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
  simp only [sub_mulVec, add_mulVec, mulVec_add, mulVec_sub, smul_mulVec, neg_smul,
    dotProduct_sub, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_eq_mul, sub_neg_eq_add, hsymD, hsymB] at h1 h2 h3 h4
  rcases le_or_gt 0 (u ⬝ᵥ (D *ᵥ w)) with hnn | hneg
  · rw [abs_of_nonneg hnn]; linarith
  · rw [abs_of_neg hneg]; linarith

private lemma mulVec_sq_le_of_symm_Icc {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hD : D.IsSymm)
    (hlo : -R • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D)
    (hhi : D ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ) :
    (D *ᵥ v) ⬝ᵥ (D *ᵥ v) ≤ R ^ 2 * (v ⬝ᵥ v) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hb := abs_two_dotProduct_mulVec_le_symm_smul Matrix.isSymm_one hD hlo hhi (D *ᵥ v) v
    simp only [one_mulVec] at hb
    have habs : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) ≤ |(D *ᵥ v) ⬝ᵥ (D *ᵥ v)| := le_abs_self _
    linarith [abs_nonneg ((D *ᵥ v) ⬝ᵥ (D *ᵥ v))]
  · have hb :=
      abs_two_dotProduct_mulVec_le_symm_smul Matrix.isSymm_one hD hlo hhi (D *ᵥ v) (R • v)
    simp only [one_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hb
    have hnn : 0 ≤ R * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) :=
      mul_nonneg hR_pos.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    rw [abs_of_nonneg hnn] at hb
    nlinarith

/-- Linearity of the interval integral for a finite sum of continuous real functions. -/
theorem intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hgi : Continuous (g i) := hg i (Finset.mem_insert_self i s)
    have hgs : Continuous (fun t ↦ ∑ j ∈ s, g j t) := by
      have : ∀ j ∈ s, Continuous (g j) := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
      fun_prop
    simp only [Finset.sum_insert hi]
    rw [← ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]
    exact intervalIntegral.integral_add (hgi.intervalIntegrable a b) (hgs.intervalIntegrable a b)

/-- Entrywise continuity of `t ↦ hessianMatrix f (x + t • s)` for strongly self-concordant
twice-differentiable `f`. -/
theorem continuous_hessianMatrix_line {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hSC : IsStronglySelfConcordant f M)
    (x s : EuclideanSpace ℝ (Fin d)) :
    ∀ i j : Fin d, Continuous (fun t : ℝ ↦ hessianMatrix f (x + t • s) i j) :=
  let hc := (continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  fun i j ↦ hc.matrix_elem i j

/-- Scalarized quadratic-form bound from strong self-concordance:
`v ⬝ᵥ (∇²f(y) *ᵥ v) - v ⬝ᵥ (∇²f(x) *ᵥ v) ≤ M * ‖y - x‖_z * (v ⬝ᵥ (∇²f(w) *ᵥ v))`. -/
theorem hessian_dotProduct_sub_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hSC : IsStronglySelfConcordant f M)
    (x y w z : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (hessianMatrix f y *ᵥ v) - v ⬝ᵥ (hessianMatrix f x *ᵥ v) ≤
      M * localNorm f z (y - x) * (v ⬝ᵥ (hessianMatrix f w *ᵥ v)) := by
  have hqd := (Matrix.le_iff.mp (hSC.hessian_sub_le x y w z)).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hqd
  linarith

/-- Fundamental theorem of calculus for gradients along a line segment:
`∇f(x_next) - ∇f(x) = (∫_0^1 ∇²f(x + t(x_next - x)) dt) (x_next - x)`. -/
theorem gradient_sub_eq_intervalIntegral_mulVec {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hSC : IsStronglySelfConcordant f M)
    (x x_next : EuclideanSpace ℝ (Fin d)) :
    let s := x_next - x
    (gradient f x_next - gradient f x).ofLp =
      (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j) *ᵥ s.ofLp := by
  intro s
  have hcont_entry := continuous_hessianMatrix_line hf h2f hSC x s
  let H_int : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j
  ext i
  let P_i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
  let φ : ℝ → ℝ := fun t ↦ P_i (gradient f (x + t • s))
  let φ' : ℝ → ℝ := fun t ↦ ∑ j : Fin d, hessianMatrix f (x + t • s) i j * s.ofLp j
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hp := P_i.hasFDerivAt.comp_hasDerivAt t
      ((hasFDerivAt_gradient_hessianMatrix (h2f (x + t • s))).comp_hasDerivAt t hlin)
    have hval : P_i (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s) = φ' t := by
      change (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f (x + t • s)) s).ofLp i = φ' t
      simp [mulVec, dotProduct, φ']
    rwa [hval] at hp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by dsimp [φ']; fun_prop : Continuous φ').intervalIntegrable 0 1)
  have hφ1 : φ 1 = (gradient f x_next).ofLp i := by
    change (gradient f (x + (1 : ℝ) • s)).ofLp i = _
    rw [show x + (1 : ℝ) • s = x_next by dsimp [s]; rw [one_smul, add_sub_cancel]]
  have hφ0 : φ 0 = (gradient f x).ofLp i := by
    change (gradient f (x + (0 : ℝ) • s)).ofLp i = _; rw [zero_smul, add_zero]
  have hint_sum : ∫ t in (0 : ℝ)..1, φ' t = (H_int *ᵥ s.ofLp) i := by
    dsimp only [φ', H_int, mulVec]
    rw [intervalIntegral_sum_finset _ _ fun j _ ↦ by fun_prop]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [intervalIntegral.integral_mul_const]
  rw [hφ1, hφ0, hint_sum] at hftc
  change (gradient f x_next).ofLp i - (gradient f x).ofLp i = (H_int *ᵥ s.ofLp) i
  exact hftc.symm

/-- Pulling bilinear pairings `u ⬝ᵥ (· *ᵥ w)` inside the entrywise Hessian interval integral. -/
theorem dotProduct_intervalIntegral_mulVec {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hSC : IsStronglySelfConcordant f M)
    (x s : EuclideanSpace ℝ (Fin d)) (u w : Fin d → ℝ) :
    u ⬝ᵥ ((Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j) *ᵥ w) =
      ∫ t in (0 : ℝ)..1, u ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) := by
  have hcont_entry := continuous_hessianMatrix_line hf h2f hSC x s
  have hsum_eq : (fun t : ℝ ↦ u ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) =
      fun t : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, u i * (hessianMatrix f (x + t • s) i j * w j) := by
    ext t; simp only [dotProduct, mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ (u i)
  rw [hsum_eq, intervalIntegral_sum_finset _ _ fun i _ ↦ by fun_prop]
  simp only [dotProduct, mulVec, of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_sum_finset _ _ fun j _ ↦ by fun_prop, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-! ### 5. Refined One-Step Quasi-Newton and Telescoping Helpers -/

private lemma whitened_commuting_bounds {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hη : 1 ≤ η) (hW_lo : (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ W)
    (hW_hi : W ≤ (1 : Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ) :
    (1 / η ^ 2) * (v ⬝ᵥ v) ≤ (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ∧ (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ≤ v ⬝ᵥ v ∧
      ((1 - W) *ᵥ v) ⬝ᵥ ((1 - W) *ᵥ v) ≤
        ((η - 1) / (η + 1)) * (v ⬝ᵥ v - (W *ᵥ v) ⬝ᵥ (W *ᵥ v)) := by
  have hη_pos : 0 < η := by linarith
  have hW_symm : W.IsSymm := by
    have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) - W)ᵀ = 1 - W :=
      (Matrix.le_iff.mp hW_hi).isHermitian.isSymm.eq
    change Wᵀ = W; rw [transpose_sub, transpose_one] at h1; exact sub_right_inj.mp h1
  have hlo_quad : (1 / η ^ 2) * (v ⬝ᵥ v) ≤ (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
    let D := W - (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hvDv : 0 ≤ v ⬝ᵥ (D *ᵥ v) := by
      simpa [D, one_div] using (Matrix.le_iff.mp hW_lo).dotProduct_mulVec_nonneg v
    have hDvDv : 0 ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hWv : W *ᵥ v = (1 / η) • v + D *ᵥ v := by
      dsimp [D]; rw [sub_mulVec, smul_mulVec, one_mulVec, add_sub_cancel]
    have hsym : (D *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (D *ᵥ v) := dotProduct_comm _ _
    rw [hWv]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hsym]
    have h1 : 0 ≤ (1 / η) * (v ⬝ᵥ (D *ᵥ v)) := mul_nonneg (by positivity) hvDv
    have hsq : (1 / η) * ((1 / η) * (v ⬝ᵥ v)) = (1 / η ^ 2) * (v ⬝ᵥ v) := by ring
    linarith
  let m : ℝ := (1 + 1 / η) / 2; let R : ℝ := (1 - 1 / η) / 2
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith [(div_le_one hη_pos).mpr hη]
  let D_m : Matrix (Fin d) (Fin d) ℝ := W - m • 1
  have hDm_symm : D_m.IsSymm := by
    change (W - m • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = W - m • 1; simp [hW_symm.eq]
  have hDm_lo : -R • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D_m := by
    rw [Matrix.le_iff]
    rw [show D_m - (-R • (1 : Matrix (Fin d) (Fin d) ℝ)) = W - (1 / η) • 1 by
      dsimp [D_m, m, R]; ext i j; simp; ring]
    exact Matrix.le_iff.mp hW_lo
  have hDm_hi : D_m ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff]
    rw [show R • (1 : Matrix (Fin d) (Fin d) ℝ) - D_m = 1 - W by
      dsimp [D_m, m, R]; ext i j; simp; ring]
    exact Matrix.le_iff.mp hW_hi
  have hDm_sq := mulVec_sq_le_of_symm_Icc hR_nn hDm_symm hDm_lo hDm_hi v
  have hsym : (W *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (W *ᵥ v) := dotProduct_comm _ _
  have hDm_exp : (D_m *ᵥ v) ⬝ᵥ (D_m *ᵥ v) =
      (W *ᵥ v) ⬝ᵥ (W *ᵥ v) - 2 * m * (v ⬝ᵥ (W *ᵥ v)) + m ^ 2 * (v ⬝ᵥ v) := by
    simp only [D_m, sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]; ring
  rw [hDm_exp] at hDm_sq
  have hhi_quad : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ≤ v ⬝ᵥ v := by
    have hv1W : 0 ≤ v ⬝ᵥ ((1 - W) *ᵥ v) := by
      simpa using (Matrix.le_iff.mp hW_hi).dotProduct_mulVec_nonneg v
    simp only [sub_mulVec, one_mulVec, dotProduct_sub] at hv1W
    have hkey : R ^ 2 - m ^ 2 = -(1 / η) := by dsimp [R, m]; ring
    have h2m : 2 * m = 1 + 1 / η := by dsimp [m]; ring
    have h1 : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ≤ (1 + 1 / η) * (v ⬝ᵥ (W *ᵥ v)) - (1 / η) * (v ⬝ᵥ v) := by
      calc (W *ᵥ v) ⬝ᵥ (W *ᵥ v)
          ≤ 2 * m * (v ⬝ᵥ (W *ᵥ v)) + (R ^ 2 - m ^ 2) * (v ⬝ᵥ v) := by linarith
        _ = (1 + 1 / η) * (v ⬝ᵥ (W *ᵥ v)) - (1 / η) * (v ⬝ᵥ v) := by rw [h2m, hkey]; ring
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : v ⬝ᵥ (W *ᵥ v) ≤ v ⬝ᵥ v)
      (by positivity : 0 ≤ 1 + 1 / η)]
  have h1W_exp : ((1 - W) *ᵥ v) ⬝ᵥ ((1 - W) *ᵥ v) =
      v ⬝ᵥ v - 2 * (v ⬝ᵥ (W *ᵥ v)) + (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
    simp only [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, hsym]; ring
  refine ⟨hlo_quad, hhi_quad, ?_⟩; rw [h1W_exp]
  have hid : ((η - 1) / (η + 1)) * (v ⬝ᵥ v - (W *ᵥ v) ⬝ᵥ (W *ᵥ v)) -
      (v ⬝ᵥ v - 2 * (v ⬝ᵥ (W *ᵥ v)) + (W *ᵥ v) ⬝ᵥ (W *ᵥ v)) =
      (2 * η / (η + 1)) * (R ^ 2 * (v ⬝ᵥ v) -
        ((W *ᵥ v) ⬝ᵥ (W *ᵥ v) - 2 * m * (v ⬝ᵥ (W *ᵥ v)) + m ^ 2 * (v ⬝ᵥ v))) := by
    dsimp [R, m]; field_simp [hη_pos.ne', (by linarith : η + 1 ≠ 0)]; ring
  have hfac_nn : 0 ≤ 2 * η / (η + 1) := by positivity
  nlinarith

private lemma cfc_sqrt_inv_identities {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    let Q := CFC.sqrt H; let S := Q * H⁻¹
    Q.IsSymm ∧ S.IsSymm ∧ Q * Q = H ∧ S * S = H⁻¹ ∧ S * Q = 1 ∧ Q * S = 1 ∧ S * H * S = 1 := by
  intro Q S
  have hQ_symm : Q.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.isSymm
  have hQQ : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hH_invH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hQH_comm : Q * H = H * Q := by rw [← hQQ, Matrix.mul_assoc]
  have hHinvQ_comm : H⁻¹ * Q = Q * H⁻¹ := by
    calc H⁻¹ * Q = H⁻¹ * (Q * H * H⁻¹) := by
          rw [Matrix.mul_assoc Q H H⁻¹, hHH_inv, Matrix.mul_one]
      _ = (H⁻¹ * H) * (Q * H⁻¹) := by rw [hQH_comm]; simp only [Matrix.mul_assoc]
      _ = Q * H⁻¹ := by rw [hH_invH, Matrix.one_mul]
  have hS_symm : S.IsSymm := by
    change (Q * H⁻¹)ᵀ = Q * H⁻¹
    rw [transpose_mul, hH.inv.isHermitian.isSymm.eq, hQ_symm.eq, hHinvQ_comm]
  have hSQ : S * Q = 1 := by
    change (Q * H⁻¹) * Q = 1; rw [← hHinvQ_comm, Matrix.mul_assoc, hQQ, hH_invH]
  have hQS : Q * S = 1 := by change Q * (Q * H⁻¹) = 1; rw [← Matrix.mul_assoc, hQQ, hHH_inv]
  have hSS : S * S = H⁻¹ := by
    calc S * S = Q * (H⁻¹ * Q) * H⁻¹ := by simp only [S, Matrix.mul_assoc]
      _ = (Q * Q) * (H⁻¹ * H⁻¹) := by rw [hHinvQ_comm]; simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by simp only [hQQ, ← Matrix.mul_assoc, hHH_inv, Matrix.one_mul]
  have hSHS : S * H * S = 1 := by
    rw [← hQQ]; calc S * (Q * Q) * S = (S * Q) * (Q * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSQ, hQS, Matrix.mul_one]
  exact ⟨hQ_symm, hS_symm, hQQ, hSS, hSQ, hQS, hSHS⟩

private lemma inv_le_smul_inv_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ c • B) : B⁻¹ ≤ c • A⁻¹ := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hB_smul_pd : (c • B).PosDef := hB.smul hc
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAinv_pinv : A⁻¹.hermitianPseudoInverse = A := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hA.inv, Matrix.nonsing_inv_nonsing_inv A hA_unit]
  have hcB_inv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    have hmul : (c • B) * (c⁻¹ • B⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]
    simpa only [Matrix.mul_assoc, hmul, Matrix.mul_one, Matrix.one_mul] using
      congrArg (· * (c⁻¹ • B⁻¹))
        (Matrix.nonsing_inv_mul (c • B) (isUnit_iff_ne_zero.mpr hB_smul_pd.det_pos.ne'))
  have hblock : (Matrix.fromBlocks (c • B) I Iᵀ A⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
    refine ⟨hA.inv.posSemidef, ?_, ?_⟩
    · rw [hAinv_pinv, Matrix.nonsing_inv_mul A hA_unit, sub_self, Matrix.mul_zero]
    · simp only [I, hAinv_pinv, transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.le_iff.mp h
  have h11 := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mp hblock).2.2
  simp only [I, Matrix.hermitianPseudoInverse_of_posDef hB_smul_pd, hcB_inv, transpose_one,
    Matrix.one_mul, Matrix.mul_one] at h11
  have h2 : c • (c⁻¹ • B⁻¹) ≤ c • A⁻¹ := by rw [Matrix.le_iff, ← smul_sub]; exact h11.smul hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2

private lemma conj_le_conj_symm {d : ℕ} {A B S : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (hS : S.IsSymm) : S * A * S ≤ S * B * S := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hD := Matrix.le_iff.mp hAB
  have hherm : (S * (B - A) * S).IsHermitian := by
    rw [isHermitian_iff_isSymm]; change (S * (B - A) * S)ᵀ = S * (B - A) * S
    rw [transpose_mul, transpose_mul, hS.eq, hD.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have hq : v ⬝ᵥ ((S * (B - A) * S) *ᵥ v) = (S *ᵥ v) ⬝ᵥ ((B - A) *ᵥ (S *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS.eq]
  rw [star_trivial, hq]; simpa using hD.dotProduct_mulVec_nonneg (S *ᵥ v)

private lemma vec_add_norm_sq_le {d : ℕ} (a b : Fin d → ℝ) :
    √((a + b) ⬝ᵥ (a + b)) ≤ √(a ⬝ᵥ a) + √(b ⬝ᵥ b) := by
  have hnorm (w : Fin d → ℝ) : √(w ⬝ᵥ w) = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
    have hsq : w ⬝ᵥ w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, hnorm, hnorm]
  exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)

/-- Refined one-step quasi-Newton bounds separating the directional step norm `r = ‖x_+ - x‖_x`
from `λ(x)`: `λ(x) / η ≤ r ≤ λ(x)` and
`λ(x_+) ≤ (1 + M * r / 2) * (√(((η - 1) / (η + 1)) * (λ(x)^2 - r^2)) + M * r^2 / 2)`. -/
theorem quasiNewton_step_refined_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M η : ℝ} {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη : 1 ≤ η) (hHG : hessianMatrix f x ≤ G) (hGη : G ≤ η • hessianMatrix f x) :
    let x_next := qnNextPoint f x G; let r := localNorm f x (x_next - x)
    let lam := newtonDecrement f x
    (lam / η ≤ r ∧ r ≤ lam) ∧
      newtonDecrement f x_next ≤
        (1 + M * r / 2) * (√(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) + M * r ^ 2 / 2) := by
  intro x_next r lam
  have hη_pos : 0 < η := by linarith
  let H_x := hessianMatrix f x; let H_next := hessianMatrix f x_next
  have hHx_pd : H_x.PosDef := posDef_hessianMatrix hf hμ (h2f x)
  have hHnext_pd : H_next.PosDef := posDef_hessianMatrix hf hμ (h2f x_next)
  have hG_pd : G.PosDef := (add_sub_cancel H_x G) ▸ hHx_pd.add_posSemidef (Matrix.le_iff.mp hHG)
  let s : EuclideanSpace ℝ (Fin d) := x_next - x
  have hr_nn : 0 ≤ r := localNorm_nonneg f x s
  have hlam_nn : 0 ≤ lam := newtonDecrement_nonneg f x
  obtain ⟨hQ_symm, hS_symm, hQQ, hSS, hSQ, hQS, hSHxS⟩ := cfc_sqrt_inv_identities hHx_pd
  let Q := CFC.sqrt H_x; let S := Q * H_x⁻¹; let W : Matrix (Fin d) (Fin d) ℝ := Q * G⁻¹ * Q
  have hW_hi : W ≤ 1 := by
    have h := inv_le_smul_inv_posDef one_pos hHx_pd hG_pd (by simpa only [one_smul] using hHG)
    rw [one_smul] at h; simpa only [hSQ] using conj_le_conj_symm h hQ_symm
  have hW_lo : (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ W := by
    have hc := conj_le_conj_symm (inv_le_smul_inv_posDef hη_pos hG_pd hHx_pd hGη) hQ_symm
    rw [Matrix.mul_smul, Matrix.smul_mul, hSQ] at hc
    rw [Matrix.le_iff] at hc ⊢
    rw [show W - (1 / η) • (1 : Matrix (Fin d) (Fin d) ℝ) = (1 / η) • (η • W - 1) by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hη_pos.ne', one_smul]]
    exact hc.smul (by positivity)
  let g := (gradient f x).ofLp; let v := S *ᵥ g
  have hv_sq : v ⬝ᵥ v = lam ^ 2 := by
    have hlam_sq : lam ^ 2 = g ⬝ᵥ (H_x⁻¹ *ᵥ g) := by
      dsimp only [lam]; rw [newtonDecrement_def]
      exact sq_weightedNorm_of_posSemidef hHx_pd.inv.posSemidef (gradient f x)
    rw [hlam_sq]; change (S *ᵥ g) ⬝ᵥ (S *ᵥ g) = g ⬝ᵥ (H_x⁻¹ *ᵥ g)
    rw [dotProduct_mulVec, ← mulVec_transpose, hS_symm.eq, mulVec_mulVec, hSS, dotProduct_comm]
  have hs_eq : s.ofLp = -(G⁻¹ *ᵥ g) := by
    have hs_lp : s = -toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x) := by
      dsimp [s, x_next]; rw [qnNextPoint_def]; abel
    simp [hs_lp, g]
  have hg_eq : g = Q *ᵥ v := by change g = Q *ᵥ (S *ᵥ g); rw [mulVec_mulVec, hQS, one_mulVec]
  have hWv_eq : W *ᵥ v = Q *ᵥ (G⁻¹ *ᵥ g) := by
    dsimp only [W]; rw [← mulVec_mulVec, ← hg_eq, mulVec_mulVec]
  have hWv_sq : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = r ^ 2 := by
    have hr_sq : r ^ 2 = s.ofLp ⬝ᵥ (H_x *ᵥ s.ofLp) := by
      dsimp only [r, s]; rw [localNorm_def]; exact sq_weightedNorm_of_posSemidef hHx_pd.posSemidef _
    rw [hr_sq, hs_eq, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hWv_eq,
      dotProduct_mulVec, ← mulVec_transpose, hQ_symm.eq, mulVec_mulVec, hQQ, dotProduct_comm]
  obtain ⟨hw_lo, hw_hi, hw_1mW⟩ := whitened_commuting_bounds hη hW_lo hW_hi v
  rw [hv_sq, hWv_sq] at hw_lo hw_hi hw_1mW
  have hr_bounds : lam / η ≤ r ∧ r ≤ lam :=
    ⟨(sq_le_sq₀ (div_nonneg hlam_nn hη_pos.le) hr_nn).mp
      (by calc (lam / η) ^ 2 = (1 / η ^ 2) * lam ^ 2 := by ring
            _ ≤ r ^ 2 := hw_lo), (sq_le_sq₀ hr_nn hlam_nn).mp hw_hi⟩
  have hcont_entry := continuous_hessianMatrix_line hf h2f hSC x s
  let H_int : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • s) i j
  have hHint_symm : H_int.IsSymm := by
    ext i j; simp only [H_int, transpose_apply, of_apply]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simpa [transpose_apply] using
        congrFun (congrFun (isSymm_hessianMatrix hf (h2f (x + t • s))).eq i) j
  have hgrad_ftc : (gradient f x_next - gradient f x).ofLp = H_int *ᵥ s.ofLp :=
    gradient_sub_eq_intervalIntegral_mulVec hf h2f hSC x x_next
  have hHint_quad (w : Fin d → ℝ) :
      w ⬝ᵥ (H_int *ᵥ w) = ∫ t in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) :=
    dotProduct_intervalIntegral_mulVec hf h2f hSC x s w w
  let c : ℝ := M * r / 2; have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hSC.nonneg hr_nn) zero_le_two
  have hint_t (a : ℝ) : ∫ t in (0 : ℝ)..1, (t * M * r) * a = c * a := by
    let F : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 * M * r) * a
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t * M * r) * a) t := fun t _ ↦ by
      have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact ((hp.mul_const M).mul_const r).mul_const a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t : ℝ ↦ (t * M * r) * a).intervalIntegrable 0 1)]
    dsimp [F, c]; ring
  have hHint_Icc : -c • H_x ≤ H_int - H_x ∧ H_int - H_x ≤ c • H_x := by
    have hquad_pm (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (w : Fin d → ℝ) :
        σ * (w ⬝ᵥ (H_int *ᵥ w) - w ⬝ᵥ (H_x *ᵥ w)) ≤ c * (w ⬝ᵥ (H_x *ᵥ w)) := by
      rw [hHint_quad w, ← hint_t (w ⬝ᵥ (H_x *ᵥ w))]
      have hc_q : Continuous (fun t : ℝ ↦ w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) := by
        simp only [dotProduct, mulVec]; fun_prop
      have hconst1 : ∫ t in (0 : ℝ)..1, w ⬝ᵥ (H_x *ᵥ w) = w ⬝ᵥ (H_x *ᵥ w) := by simp
      have hmulσ : σ * ((∫ t in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w)) -
          ∫ t in (0 : ℝ)..1, w ⬝ᵥ (H_x *ᵥ w)) =
          ∫ t in (0 : ℝ)..1, σ * (w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) -
            w ⬝ᵥ (H_x *ᵥ w)) := by
        rw [← intervalIntegral.integral_sub (hc_q.intervalIntegrable 0 1)
          intervalIntegrable_const, ← intervalIntegral.integral_const_mul]
      rw [← hconst1, hmulσ]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun t ⟨ht0, _⟩ ↦ ?_
      have hsub_pt : σ * (w ⬝ᵥ (hessianMatrix f (x + t • s) *ᵥ w) - w ⬝ᵥ (H_x *ᵥ w)) ≤
          t * M * r * (w ⬝ᵥ (H_x *ᵥ w)) := by
        rcases hσ with rfl | rfl
        · have hqd := hessian_dotProduct_sub_le hSC x (x + t • s) x x w
          rw [add_sub_cancel_left, localNorm_def, weightedNorm_smul, abs_of_nonneg ht0,
            ← localNorm_def] at hqd
          dsimp only [H_x] at hqd ⊢; linarith
        · have hqd := hessian_dotProduct_sub_le hSC (x + t • s) x x x w
          rw [show x - (x + t • s) = (-t) • s by ext i; simp, localNorm_def, weightedNorm_smul,
            abs_of_nonpos (by linarith), neg_neg, ← localNorm_def] at hqd
          dsimp only [H_x] at hqd ⊢; linarith
      simpa using hsub_pt
    refine ⟨Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (((isHermitian_iff_isSymm.mpr hHint_symm).sub hHx_pd.isHermitian).sub
        (hHx_pd.isHermitian.smul (IsSelfAdjoint.all _))) fun w ↦ ?_),
      Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hHx_pd.isHermitian.smul (IsSelfAdjoint.all _)).sub
        ((isHermitian_iff_isSymm.mpr hHint_symm).sub hHx_pd.isHermitian)) fun w ↦ ?_)⟩
    · have h := hquad_pm (-1) (Or.inr rfl) w
      rw [star_trivial, show H_int - H_x - -c • H_x = H_int - H_x + c • H_x by
        rw [neg_smul, sub_neg_eq_add]]
      simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]; linarith
    · have h := hquad_pm 1 (Or.inl rfl) w
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]; linarith
  let Y : Matrix (Fin d) (Fin d) ℝ := S * H_int * S
  let D_Y : Matrix (Fin d) (Fin d) ℝ := 1 - Y
  have hDY_symm : D_Y.IsSymm := by
    have hY_symm : Y.IsSymm := by
      change (S * H_int * S)ᵀ = S * H_int * S
      calc (S * H_int * S)ᵀ = Sᵀ * (S * H_int)ᵀ := transpose_mul _ _
        _ = S * (H_int * S) := by rw [transpose_mul S H_int, hS_symm.eq, hHint_symm.eq]
        _ = S * H_int * S := (Matrix.mul_assoc _ _ _).symm
    change ((1 : Matrix (Fin d) (Fin d) ℝ) - Y)ᵀ = 1 - Y; simp [hY_symm.eq]
  have hDY_hi : D_Y ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hHx_sub : H_x - H_int ≤ c • H_x := by
      rw [Matrix.le_iff, show c • H_x - (H_x - H_int) = (H_int - H_x) - (-c • H_x) by
        rw [neg_smul]; abel]
      exact Matrix.le_iff.mp hHint_Icc.1
    have hc_conj := conj_le_conj_symm hHx_sub hS_symm
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSHxS] at hc_conj
  have hDY_lo : -c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ D_Y := by
    have hc_conj := conj_le_conj_symm hHint_Icc.2 hS_symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSHxS] at hc_conj
    rw [Matrix.le_iff] at hc_conj ⊢
    rwa [show D_Y - (-c • (1 : Matrix (Fin d) (Fin d) ℝ)) = c • 1 - (Y - 1) by
      dsimp [D_Y]; rw [neg_smul]; abel]
  have hDY_sq := mulVec_sq_le_of_symm_Icc hc_nn hDY_symm hDY_lo hDY_hi (W *ᵥ v)
  rw [hWv_sq] at hDY_sq
  let g_next := (gradient f x_next).ofLp
  have hSg_next : S *ᵥ g_next = (1 - W) *ᵥ v + D_Y *ᵥ (W *ᵥ v) := by
    have hg1 : g_next = g + H_int *ᵥ s.ofLp := by
      have h := hgrad_ftc; change g_next - g = H_int *ᵥ s.ofLp at h
      rw [← h]; abel
    have hSH : S *ᵥ (H_int *ᵥ (G⁻¹ *ᵥ g)) = Y *ᵥ (W *ᵥ v) := by
      rw [hWv_eq]
      calc S *ᵥ (H_int *ᵥ (G⁻¹ *ᵥ g))
          = S *ᵥ (H_int *ᵥ ((S * Q) *ᵥ (G⁻¹ *ᵥ g))) := by rw [hSQ, one_mulVec]
        _ = Y *ᵥ (Q *ᵥ (G⁻¹ *ᵥ g)) := by simp only [Y, mulVec_mulVec, Matrix.mul_assoc]
    rw [hg1, hs_eq, mulVec_add, mulVec_neg, mulVec_neg, show S *ᵥ g = v from rfl, hSH]
    simp only [D_Y, sub_mulVec, one_mulVec]; abel
  have hHx_le_Hnext : H_x ≤ (1 + M * r) • H_next := by
    have hsub := hSC.hessian_sub_le x_next x x_next x
    rw [localNorm_sub_comm f x x x_next] at hsub
    rw [Matrix.le_iff] at hsub ⊢
    rwa [show (1 + M * r) • H_next - H_x = (M * r) • H_next - (H_x - H_next) by
      rw [add_smul, one_smul]; abel]
  have h1Mr_pos : 0 < 1 + M * r := by linarith [mul_nonneg hSC.nonneg hr_nn]
  have hHnext_inv_le : H_next⁻¹ ≤ (1 + M * r) • H_x⁻¹ :=
    inv_le_smul_inv_posDef h1Mr_pos hHx_pd hHnext_pd hHx_le_Hnext
  have hwn_Hx : weightedNorm H_x⁻¹ (gradient f x_next) = √((S *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next)) := by
    rw [weightedNorm_def]; congr 1
    change g_next ⬝ᵥ (H_x⁻¹ *ᵥ g_next) = (S *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next)
    calc g_next ⬝ᵥ (H_x⁻¹ *ᵥ g_next) = g_next ⬝ᵥ ((S * S) *ᵥ g_next) := by rw [hSS]
      _ = (Sᵀ *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      _ = (S *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next) := by rw [hS_symm.eq]
  have hnorm_Sg_le : √((S *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next)) ≤
      √(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) + M * r ^ 2 / 2 := by
    rw [hSg_next]
    have htri := vec_add_norm_sq_le ((1 - W) *ᵥ v) (D_Y *ᵥ (W *ᵥ v))
    have ht1 : √((((1 - W) *ᵥ v) ⬝ᵥ ((1 - W) *ᵥ v))) ≤
        √(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) := Real.sqrt_le_sqrt hw_1mW
    have ht2 : √(((D_Y *ᵥ (W *ᵥ v)) ⬝ᵥ (D_Y *ᵥ (W *ᵥ v)))) ≤ M * r ^ 2 / 2 := by
      calc √(((D_Y *ᵥ (W *ᵥ v)) ⬝ᵥ (D_Y *ᵥ (W *ᵥ v))))
          ≤ √((c * r) ^ 2) := Real.sqrt_le_sqrt (hDY_sq.trans_eq (by ring))
        _ = M * r ^ 2 / 2 := by rw [Real.sqrt_sq (mul_nonneg hc_nn hr_nn)]; dsimp [c]; ring
    linarith
  have hsqrt_1Mr : √(1 + M * r) ≤ 1 + M * r / 2 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M * r)])).trans_eq (Real.sqrt_sq (by linarith))
  refine ⟨hr_bounds, ?_⟩
  calc newtonDecrement f x_next
      ≤ weightedNorm ((1 + M * r) • H_x⁻¹) (gradient f x_next) := by
        rw [newtonDecrement_def]; exact weightedNorm_mono hHnext_inv_le _
    _ = √(1 + M * r) * √((S *ᵥ g_next) ⬝ᵥ (S *ᵥ g_next)) := by
        rw [weightedNorm_smul_matrix h1Mr_pos.le, hwn_Hx]
    _ ≤ (1 + M * r / 2) * (√(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) + M * r ^ 2 / 2) :=
        mul_le_mul hsqrt_1Mr hnorm_Sg_le (Real.sqrt_nonneg _) (by linarith)

/-- Step-norm multiplicative bound when `hessianMatrix f x ≤ G ≤ (1 + δ) • hessianMatrix f x`:
`λ(x_next) ≤ (1 + M * r / 2) * (δ + M * r / 2) * λ(x)`. -/
theorem quasiNewton_step_one_add_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ M δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hδ : 0 ≤ δ) (hHG : hessianMatrix f x ≤ G) (hGδ : G ≤ (1 + δ) • hessianMatrix f x) :
    let x_next := qnNextPoint f x G; let r := localNorm f x (x_next - x)
    let lam := newtonDecrement f x
    newtonDecrement f x_next ≤ (1 + M * r / 2) * (δ + M * r / 2) * lam := by
  intro x_next r lam
  let η : ℝ := 1 + δ
  have hη : 1 ≤ η := by dsimp [η]; linarith
  have hη_pos : 0 < η := by linarith
  obtain ⟨⟨hr_lo, hr_hi⟩, hdec⟩ := quasiNewton_step_refined_bounds hf h2f hμ hSC hη hHG hGδ
  have hr_nn : 0 ≤ r := localNorm_nonneg f x _
  have hlam_nn : 0 ≤ lam := newtonDecrement_nonneg f x
  have hsq_lo : (lam / η) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (div_nonneg hlam_nn hη_pos.le) hr_lo 2
  have hsqrt_le : √(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) ≤ δ * lam := by
    have h1 : ((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2) ≤ (δ * lam) ^ 2 := by
      have hfac_nn : 0 ≤ (η - 1) / (η + 1) := div_nonneg (by linarith) (by linarith)
      calc ((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)
          ≤ ((η - 1) / (η + 1)) * (lam ^ 2 - (lam / η) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac_nn
        _ = ((δ / (1 + δ)) * lam) ^ 2 := by
            dsimp [η]; field_simp [hη_pos.ne', (by linarith : 1 + δ + 1 ≠ 0)]; ring
        _ ≤ (δ * lam) ^ 2 := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (div_le_self hδ hη) hlam_nn) 2
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (mul_nonneg hδ hlam_nn))
  have hr2_le : M * r ^ 2 / 2 ≤ (M * r / 2) * lam := by
    have h2 : M * r ^ 2 ≤ M * (r * lam) := mul_le_mul_of_nonneg_left (by nlinarith) hSC.nonneg
    linarith
  have h1Mr_nn : 0 ≤ 1 + M * r / 2 := by linarith [mul_nonneg hSC.nonneg hr_nn]
  calc newtonDecrement f x_next
      ≤ (1 + M * r / 2) * (√(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) + M * r ^ 2 / 2) := hdec
    _ ≤ (1 + M * r / 2) * (δ * lam + (M * r / 2) * lam) :=
        mul_le_mul_of_nonneg_left (by linarith) h1Mr_nn
    _ = (1 + M * r / 2) * (δ + M * r / 2) * lam := by ring

/-- AM-GM linearizing upper bound for the refined square-root step contraction in terms of the
excess scalar `b = r^2 / lam - lam / η^2`. -/
theorem sqrt_eta_diff_le {η r lam : ℝ} (hη : 1 ≤ η) (hr_nn : 0 ≤ r)
    (hr_lo : lam / η ≤ r) (hr_hi : r ≤ lam) :
    let b := if lam = 0 then 0 else r ^ 2 / lam - lam / η ^ 2
    0 ≤ b ∧ r ≤ lam / η + √(lam * b) ∧
      √(((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2)) ≤
        (1 - 1 / η) * lam - (η / (2 * (η + 1))) * b := by
  intro b
  have hη_pos : 0 < η := by linarith
  have hlam_nn : 0 ≤ lam := hr_nn.trans hr_hi
  rcases hlam_nn.eq_or_lt with hlam0 | hlam_pos
  · simp [b, ← hlam0, le_antisymm (hr_hi.trans_eq hlam0.symm) hr_nn]
  · have hb_eq : b = r ^ 2 / lam - lam / η ^ 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hlam_pos.ne'
    have hsq_lo : (lam / η) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hlam_pos.le hη_pos.le) hr_lo 2
    have hb_nn : 0 ≤ b := by
      rw [hb_eq, show lam / η ^ 2 = (lam / η) ^ 2 / lam by field_simp [hlam_pos.ne', hη_pos.ne']]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right hsq_lo hlam_pos.le)
    have hr_ub : r ≤ lam / η + √(lam * b) := by
      have hlamb : lam * b = r ^ 2 - (lam / η) ^ 2 := by
        rw [hb_eq]; field_simp [hlam_pos.ne', hη_pos.ne']
      have hsq : r ^ 2 ≤ (lam / η + √(lam * b)) ^ 2 := by
        nlinarith [Real.sq_sqrt (mul_nonneg hlam_pos.le hb_nn),
          show 0 ≤ 2 * (lam / η) * √(lam * b) by positivity]
      exact (sq_le_sq₀ hr_nn
        (add_nonneg (div_nonneg hlam_pos.le hη_pos.le) (Real.sqrt_nonneg _))).mp hsq
    refine ⟨hb_nn, hr_ub, ?_⟩; rw [hb_eq]
    let rhs := (1 - 1 / η) * lam - (η / (2 * (η + 1))) * (r ^ 2 / lam - lam / η ^ 2)
    have hrhs_eq : rhs = ((2 * η ^ 2 - 1) * lam ^ 2 - η ^ 2 * r ^ 2) / (2 * η * (η + 1) * lam) := by
      dsimp [rhs]; field_simp [hη_pos.ne', (by linarith : η + 1 ≠ 0), hlam_pos.ne']; ring
    have hrhs_nn : 0 ≤ rhs := by
      rw [hrhs_eq]; refine div_nonneg ?_ (by positivity)
      nlinarith [pow_le_pow_left₀ hr_nn hr_hi 2, show 1 ≤ η ^ 2 by nlinarith]
    have hsq_diff : rhs ^ 2 - ((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2) =
        ((η ^ 2 * r ^ 2 - lam ^ 2) / (2 * η * (η + 1) * lam)) ^ 2 := by
      rw [hrhs_eq]; field_simp [hη_pos.ne', (by linarith : η + 1 ≠ 0), hlam_pos.ne']; ring
    have hle_sq : ((η - 1) / (η + 1)) * (lam ^ 2 - r ^ 2) ≤ rhs ^ 2 := by
      linarith [sq_nonneg ((η ^ 2 * r ^ 2 - lam ^ 2) / (2 * η * (η + 1) * lam))]
    exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq hrhs_nn)

/-- One-step scalar telescoping inequality pairing `Lt / ηt` and `bt` for pathwise step sums. -/
theorem telescoping_step_scalar {L0 Lt Lnext Rt ηt η0 bt : ℝ}
    (hLt : 0 ≤ Lt) (hRt : 0 ≤ Rt) (hRt_le : Rt ≤ Lt) (hLt_le : Lt ≤ L0)
    (hbt : 0 ≤ bt) (hη0_ge : 1 ≤ η0) (hηt_ge : η0 ≤ ηt)
    (hstep : Lnext ≤ (1 + Rt / 2) * ((1 - 1 / ηt) * Lt - (ηt / (2 * (ηt + 1))) * bt +
      Rt ^ 2 / 2)) :
    Lnext + Lt / ηt + (η0 / (2 * (η0 + 1))) * bt ≤ Lt + (1 + L0 / 4) * L0 * Rt := by
  have hηt_pos : 0 < ηt := by linarith
  have hη_coeff : η0 / (2 * (η0 + 1)) ≤ ηt / (2 * (ηt + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hdrop1 : 0 ≤ (Rt / 2) * (Lt / ηt) :=
    mul_nonneg (div_nonneg hRt zero_le_two) (div_nonneg hLt hηt_pos.le)
  have hdrop2 : 0 ≤ (Rt / 2) * ((ηt / (2 * (ηt + 1))) * bt) :=
    mul_nonneg (div_nonneg hRt zero_le_two) (mul_nonneg (div_nonneg hηt_pos.le (by linarith)) hbt)
  have hdrop3 : (η0 / (2 * (η0 + 1))) * bt ≤ (ηt / (2 * (ηt + 1))) * bt :=
    mul_le_mul_of_nonneg_right hη_coeff hbt
  have herr_le : (Rt / 2) * Lt + (1 + Rt / 2) * (Rt ^ 2 / 2) ≤ (1 + L0 / 4) * L0 * Rt := by
    have hL0 : 0 ≤ L0 := hLt.trans hLt_le; have hR0 : Rt ≤ L0 := hRt_le.trans hLt_le
    nlinarith [mul_le_mul (by linarith : 1 + Rt / 2 ≤ 1 + L0 / 2)
      (by linarith : Rt / 2 ≤ L0 / 2) (div_nonneg hRt zero_le_two) (by linarith : 0 ≤ 1 + L0 / 2)]
  have hL_expanded : (1 + Rt / 2) * ((1 - 1 / ηt) * Lt - (ηt / (2 * (ηt + 1))) * bt +
      Rt ^ 2 / 2) = Lt - Lt / ηt - (ηt / (2 * (ηt + 1))) * bt - (Rt / 2) * (Lt / ηt) -
        (Rt / 2) * ((ηt / (2 * (ηt + 1))) * bt) + ((Rt / 2) * Lt + (1 +
          Rt / 2) * (Rt ^ 2 / 2)) := by
    field_simp [hηt_pos.ne']; ring
  linarith

end Papers.arxiv_2303_16188
