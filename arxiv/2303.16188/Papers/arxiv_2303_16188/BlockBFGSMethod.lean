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
public import Papers.arxiv_2303_16188.BlockBFGSUpdate
public import Papers.arxiv_2303_16188.SelfConcordantStep
public import Papers.arxiv_2303_16188.Sequences
public import Papers.arxiv_2303_16188.StochasticSequences

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Randomized Block BFGS and Block DFP Optimization Methods and Linear Convergence

This module formalizes the optimization algorithms, local linear convergence guarantees, and
full-rank Hessian recovery properties of Section 5 and Appendix E of Chengchang Liu, Cheng Chen,
and Luo Luo, *Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`, under standard Lean axioms (the
local superlinear convergence analysis of Theorem 5.5 is formalized in
`Papers.arxiv_2303_16188.BlockBFGSConvergence`, `BlockBFGSFourVar`, and `BlockBFGSTheorem`):

- **Classical variant (`\label{alg:bfgs-v1}`, earlier version, dropped in v7)**: classical
  randomized block BFGS method with greedy two-point objective acceptance and unrescaled Hessian
  updates, together with monotone objective decrease.
- **Algorithm 2**: proposed randomized block BFGS (variant (a)) and
  randomized block DFP (variant (b)) methods with self-concordant step rescaling
  $\tilde{G}_t = (1 + M r_t) G_t$ and Borel measurability on the infinite Gaussian direction
  sequence space.
- **Lemma E.1**: deterministic and almost-sure local linear convergence
  and uniform Hessian condition sandwich $\nabla^2 f(x_t) \preceq G_t \preceq \frac{3}{2}\eta_0
  \nabla^2 f(x_t)$ for both block BFGS and block DFP.
- **Remark 5.10 (`k = d`)**: almost-sure exact Hessian recovery $G_t = \nabla^2 f(x_t)$ for
  $t \ge 1$ and local quadratic convergence $\lambda(x_{t+1}) \le M \lambda(x_t)^2$.

## Main declarations

- `Papers.arxiv_2303_16188.randBlockBFGSv1State`,
  `Papers.arxiv_2303_16188.randBlockBFGSv1Iter`,
  `Papers.arxiv_2303_16188.randBlockBFGSv1Est`,
  `Papers.arxiv_2303_16188.f_randBlockBFGSv1Iter_le_succ`,
  `Papers.arxiv_2303_16188.f_randBlockBFGSv1Iter_antitone`.
- `Papers.arxiv_2303_16188.randBlockBFGSState`,
  `Papers.arxiv_2303_16188.randBlockBFGSIter`,
  `Papers.arxiv_2303_16188.randBlockBFGSEst`,
  `Papers.arxiv_2303_16188.measurable_randBlockBFGSState`,
  `Papers.arxiv_2303_16188.measurable_randBlockBFGSIter`,
  `Papers.arxiv_2303_16188.measurable_randBlockBFGSEst`.
- `Papers.arxiv_2303_16188.randBlockDFPState`,
  `Papers.arxiv_2303_16188.randBlockDFPIter`,
  `Papers.arxiv_2303_16188.randBlockDFPEst`,
  `Papers.arxiv_2303_16188.measurable_randBlockDFPState`,
  `Papers.arxiv_2303_16188.measurable_randBlockDFPIter`,
  `Papers.arxiv_2303_16188.measurable_randBlockDFPEst`.
- `Papers.arxiv_2303_16188.randBlockBFGS_linear_convergence`,
  `Papers.arxiv_2303_16188.ae_randBlockBFGS_linear_convergence`,
  `Papers.arxiv_2303_16188.randBlockDFP_linear_convergence`,
  `Papers.arxiv_2303_16188.ae_randBlockDFP_linear_convergence`.
- `Papers.arxiv_2303_16188.ae_randBlockBFGSIter_self_le_sq`,
  `Papers.arxiv_2303_16188.ae_randBlockDFPIter_self_le_sq`.

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, lines 1133–1147, 1284–1287):
  - Earlier-version classical variant (`\label{alg:bfgs-v1}`, dropped in v7):
    `randBlockBFGSv1State`, `randBlockBFGSv1Iter`, `randBlockBFGSv1Est`,
    `f_randBlockBFGSv1Iter_antitone`.
  - Algorithm 2 (`\label{alg:bfgs}`, lines 1133–1147): `randBlockBFGSState`,
    `randBlockDFPState`.
  - Remark 5.10 (full-rank `k = d`, lines 1284–1287): `ae_randBlockBFGSIter_self_le_sq`,
    `ae_randBlockDFPIter_self_le_sq`.
- Appendix E (`symmetric-rank-k-preprint.tex`, lines 1854–1869):
  - Lemma E.1:
    `randBlockBFGS_linear_convergence`, `ae_randBlockBFGS_linear_convergence`,
    `randBlockDFP_linear_convergence`, `ae_randBlockDFP_linear_convergence`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Earlier-Version Classical Randomized Block BFGS -/

/-- State sequence `(x_t, G_t)` of the earlier-version classical randomized block BFGS
(`\label{alg:bfgs-v1}`, dropped in v7 `symmetric-rank-k-preprint.tex`), which accepts the
quasi-Newton trial point `x_+ = x_t - G_t⁻¹ ∇f(x_t)` when `f x_+ ≤ f x_t` and updates
`G_{t+1} = blockBFGSUpdate G_t (hessianMatrix f x_t) (U t)`. -/
def randBlockBFGSv1State {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀)
  | t + 1 =>
    let p := randBlockBFGSv1State f x₀ G₀ U t
    let x_plus := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
    let x_next := if f x_plus ≤ f p.1 then x_plus else p.1
    (x_next, blockBFGSUpdate p.2 (hessianMatrix f p.1) (U t))

/-- Definitional unfolding of `randBlockBFGSv1State`. -/
theorem randBlockBFGSv1State_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1State f x₀ G₀ U t =
      match t with
      | 0 => (x₀, G₀)
      | s + 1 =>
        let p := randBlockBFGSv1State f x₀ G₀ U s
        let x_plus := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
        let x_next := if f x_plus ≤ f p.1 then x_plus else p.1
        (x_next, blockBFGSUpdate p.2 (hessianMatrix f p.1) (U s)) := by
  cases t <;> rfl

@[simp]
theorem randBlockBFGSv1State_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSv1State f x₀ G₀ U 0 = (x₀, G₀) := by
  rw [randBlockBFGSv1State]

@[simp]
theorem randBlockBFGSv1State_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1State f x₀ G₀ U (t + 1) =
      let p := randBlockBFGSv1State f x₀ G₀ U t
      let x_plus := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
      (if f x_plus ≤ f p.1 then x_plus else p.1,
        blockBFGSUpdate p.2 (hessianMatrix f p.1) (U t)) := by
  rw [randBlockBFGSv1State]

/-- Iterate sequence `x_t` of the earlier-version classical randomized block BFGS
(`\label{alg:bfgs-v1}`, dropped in v7). -/
def randBlockBFGSv1Iter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (randBlockBFGSv1State f x₀ G₀ U t).1

/-- Definitional unfolding of `randBlockBFGSv1Iter`. -/
theorem randBlockBFGSv1Iter_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1Iter f x₀ G₀ U t = (randBlockBFGSv1State f x₀ G₀ U t).1 := by
  rw [randBlockBFGSv1Iter]

/-- Hessian estimator sequence `G_t` of the earlier-version classical randomized block BFGS
(`\label{alg:bfgs-v1}`, dropped in v7). -/
def randBlockBFGSv1Est {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (randBlockBFGSv1State f x₀ G₀ U t).2

/-- Definitional unfolding of `randBlockBFGSv1Est`. -/
theorem randBlockBFGSv1Est_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1Est f x₀ G₀ U t = (randBlockBFGSv1State f x₀ G₀ U t).2 := by
  rw [randBlockBFGSv1Est]

@[simp]
theorem randBlockBFGSv1Iter_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSv1Iter f x₀ G₀ U 0 = x₀ := by
  rw [randBlockBFGSv1Iter_def, randBlockBFGSv1State_zero]

@[simp]
theorem randBlockBFGSv1Est_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSv1Est f x₀ G₀ U 0 = G₀ := by
  rw [randBlockBFGSv1Est_def, randBlockBFGSv1State_zero]

@[simp]
theorem randBlockBFGSv1Iter_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1Iter f x₀ G₀ U (t + 1) =
      let x := randBlockBFGSv1Iter f x₀ G₀ U t
      let G := randBlockBFGSv1Est f x₀ G₀ U t
      let x_plus := x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)
      if f x_plus ≤ f x then x_plus else x := by
  rfl

@[simp]
theorem randBlockBFGSv1Est_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSv1Est f x₀ G₀ U (t + 1) =
      blockBFGSUpdate (randBlockBFGSv1Est f x₀ G₀ U t)
        (hessianMatrix f (randBlockBFGSv1Iter f x₀ G₀ U t)) (U t) := by
  rfl

/-- One-step objective non-increase along the iterate sequence of classical randomized block
BFGS. -/
theorem f_randBlockBFGSv1Iter_le_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    f (randBlockBFGSv1Iter f x₀ G₀ U (t + 1)) ≤ f (randBlockBFGSv1Iter f x₀ G₀ U t) := by
  rw [randBlockBFGSv1Iter_succ]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Objective values along classical randomized block BFGS iterates form an antitone sequence. -/
theorem f_randBlockBFGSv1Iter_antitone {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    Antitone (fun t ↦ f (randBlockBFGSv1Iter f x₀ G₀ U t)) :=
  antitone_nat_of_succ_le (f_randBlockBFGSv1Iter_le_succ f x₀ G₀ U)

/-! ### 2. Algorithm 2: Randomized Block BFGS and Randomized Block DFP -/

private def blockQNNextPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x - toEuclideanCLM (𝕜 := ℝ) G⁻¹ (gradient f x)

private def blockQNScaledEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 + M * localNorm f x (blockQNNextPoint f x G - x)) • G

private def blockQNState {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀)
  | t + 1 =>
    let p := blockQNState upd f M x₀ G₀ U t
    let x_next := blockQNNextPoint f p.1 p.2
    let G_tilde := blockQNScaledEst f M p.1 p.2
    (x_next, upd G_tilde (hessianMatrix f x_next) (U t))

/-- State sequence `(x_t, G_t)` of the rescaled randomized block BFGS method (Algorithm 2(a),
`symmetric-rank-k-preprint.tex:1133-1147`). -/
def randBlockBFGSState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  blockQNState blockBFGSUpdate f M x₀ G₀ U

/-- Definitional unfolding of `randBlockBFGSState`. -/
theorem randBlockBFGSState_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSState f M x₀ G₀ U t =
      match t with
      | 0 => (x₀, G₀)
      | s + 1 =>
        let p := randBlockBFGSState f M x₀ G₀ U s
        let x_next := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
        let r := localNorm f p.1 (x_next - p.1)
        (x_next, blockBFGSUpdate ((1 + M * r) • p.2) (hessianMatrix f x_next) (U s)) := by
  cases t <;> rfl

@[simp]
theorem randBlockBFGSState_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSState f M x₀ G₀ U 0 = (x₀, G₀) := by
  rw [randBlockBFGSState, blockQNState]

@[simp]
theorem randBlockBFGSState_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSState f M x₀ G₀ U (t + 1) =
      let p := randBlockBFGSState f M x₀ G₀ U t
      let x_next := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
      let r := localNorm f p.1 (x_next - p.1)
      (x_next, blockBFGSUpdate ((1 + M * r) • p.2) (hessianMatrix f x_next) (U t)) := by
  rfl

/-- Iterate sequence `x_t` of the rescaled randomized block BFGS method (Algorithm 2(a)). -/
def randBlockBFGSIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (randBlockBFGSState f M x₀ G₀ U t).1

/-- Definitional unfolding of `randBlockBFGSIter`. -/
theorem randBlockBFGSIter_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSIter f M x₀ G₀ U t = (randBlockBFGSState f M x₀ G₀ U t).1 := by
  rw [randBlockBFGSIter]

/-- Hessian estimator sequence `G_t` of the rescaled randomized block BFGS method
(Algorithm 2(a)). -/
def randBlockBFGSEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (randBlockBFGSState f M x₀ G₀ U t).2

/-- Definitional unfolding of `randBlockBFGSEst`. -/
theorem randBlockBFGSEst_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSEst f M x₀ G₀ U t = (randBlockBFGSState f M x₀ G₀ U t).2 := by
  rw [randBlockBFGSEst]

@[simp]
theorem randBlockBFGSIter_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSIter f M x₀ G₀ U 0 = x₀ := by
  rw [randBlockBFGSIter_def, randBlockBFGSState_zero]

@[simp]
theorem randBlockBFGSEst_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockBFGSEst f M x₀ G₀ U 0 = G₀ := by
  rw [randBlockBFGSEst_def, randBlockBFGSState_zero]

@[simp]
theorem randBlockBFGSIter_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSIter f M x₀ G₀ U (t + 1) =
      randBlockBFGSIter f M x₀ G₀ U t -
        toEuclideanCLM (𝕜 := ℝ) (randBlockBFGSEst f M x₀ G₀ U t)⁻¹
          (gradient f (randBlockBFGSIter f M x₀ G₀ U t)) := by
  rfl

@[simp]
theorem randBlockBFGSEst_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockBFGSEst f M x₀ G₀ U (t + 1) =
      let x := randBlockBFGSIter f M x₀ G₀ U t
      let G := randBlockBFGSEst f M x₀ G₀ U t
      let x_next := randBlockBFGSIter f M x₀ G₀ U (t + 1)
      let r := localNorm f x (x_next - x)
      blockBFGSUpdate ((1 + M * r) • G) (hessianMatrix f x_next) (U t) := by
  rfl

/-- State sequence `(x_t, G_t)` of the rescaled randomized block DFP method (Algorithm 2(b),
`symmetric-rank-k-preprint.tex:1133-1147`). -/
def randBlockDFPState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  blockQNState blockDFPUpdate f M x₀ G₀ U

/-- Definitional unfolding of `randBlockDFPState`. -/
theorem randBlockDFPState_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPState f M x₀ G₀ U t =
      match t with
      | 0 => (x₀, G₀)
      | s + 1 =>
        let p := randBlockDFPState f M x₀ G₀ U s
        let x_next := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
        let r := localNorm f p.1 (x_next - p.1)
        (x_next, blockDFPUpdate ((1 + M * r) • p.2) (hessianMatrix f x_next) (U s)) := by
  cases t <;> rfl

@[simp]
theorem randBlockDFPState_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockDFPState f M x₀ G₀ U 0 = (x₀, G₀) := by
  rw [randBlockDFPState, blockQNState]

@[simp]
theorem randBlockDFPState_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPState f M x₀ G₀ U (t + 1) =
      let p := randBlockDFPState f M x₀ G₀ U t
      let x_next := p.1 - toEuclideanCLM (𝕜 := ℝ) p.2⁻¹ (gradient f p.1)
      let r := localNorm f p.1 (x_next - p.1)
      (x_next, blockDFPUpdate ((1 + M * r) • p.2) (hessianMatrix f x_next) (U t)) := by
  rfl

/-- Iterate sequence `x_t` of the rescaled randomized block DFP method (Algorithm 2(b)). -/
def randBlockDFPIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (randBlockDFPState f M x₀ G₀ U t).1

/-- Definitional unfolding of `randBlockDFPIter`. -/
theorem randBlockDFPIter_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPIter f M x₀ G₀ U t = (randBlockDFPState f M x₀ G₀ U t).1 := by
  rw [randBlockDFPIter]

/-- Hessian estimator sequence `G_t` of the rescaled randomized block DFP method
(Algorithm 2(b)). -/
def randBlockDFPEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (randBlockDFPState f M x₀ G₀ U t).2

/-- Definitional unfolding of `randBlockDFPEst`. -/
theorem randBlockDFPEst_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPEst f M x₀ G₀ U t = (randBlockDFPState f M x₀ G₀ U t).2 := by
  rw [randBlockDFPEst]

@[simp]
theorem randBlockDFPIter_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockDFPIter f M x₀ G₀ U 0 = x₀ := by
  rw [randBlockDFPIter_def, randBlockDFPState_zero]

@[simp]
theorem randBlockDFPEst_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    randBlockDFPEst f M x₀ G₀ U 0 = G₀ := by
  rw [randBlockDFPEst_def, randBlockDFPState_zero]

@[simp]
theorem randBlockDFPIter_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPIter f M x₀ G₀ U (t + 1) =
      randBlockDFPIter f M x₀ G₀ U t -
        toEuclideanCLM (𝕜 := ℝ) (randBlockDFPEst f M x₀ G₀ U t)⁻¹
          (gradient f (randBlockDFPIter f M x₀ G₀ U t)) := by
  rfl

@[simp]
theorem randBlockDFPEst_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randBlockDFPEst f M x₀ G₀ U (t + 1) =
      let x := randBlockDFPIter f M x₀ G₀ U t
      let G := randBlockDFPEst f M x₀ G₀ U t
      let x_next := randBlockDFPIter f M x₀ G₀ U (t + 1)
      let r := localNorm f x (x_next - x)
      blockDFPUpdate ((1 + M * r) • G) (hessianMatrix f x_next) (U t) := by
  rfl

/-! #### Borel measurability and finite-prefix factorization on the direction sequence space -/

private lemma measurable_gradient_fn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient f) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

private lemma measurable_hessianMatrix_fn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (hessianMatrix f) := by
  change Measurable (fun x (i j : Fin d) ↦ hessianMatrix f x i j)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [hessianMatrix_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ f) (EuclideanSpace.single j (1 : ℝ)))

private lemma measurable_weightedNorm_pair {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      weightedNorm p.1 p.2) := by
  simp_rw [weightedNorm_def]
  have hdot : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)) := by
    simp only [dotProduct, mulVec]; fun_prop
  exact (Real.continuous_sqrt.comp hdot).measurable

private lemma measurable_localNorm_pair {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      localNorm f p.1 p.2) := by
  simp_rw [localNorm_def]
  exact measurable_weightedNorm_pair.comp
    (((measurable_hessianMatrix_fn f).comp measurable_fst).prodMk measurable_snd)

private lemma measurable_newtonDecrement_fn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (newtonDecrement f) := by
  change Measurable (fun x ↦ newtonDecrement f x)
  simp_rw [newtonDecrement_def]
  exact measurable_weightedNorm_pair.comp
    ((TauCeti.measurable_matrix_inv.comp (measurable_hessianMatrix_fn f)).prodMk
      (measurable_gradient_fn f))

private lemma measurable_toEuclideanCLM_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (M ω) (v ω)) := by
  have hfn : Measurable (fun ω (i : Fin d) ↦ (M ω *ᵥ (v ω).ofLp) i) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
      (((EuclideanSpace.proj j).continuous.measurable).comp hv)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hfn

private lemma measurable_blockQNNextPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      blockQNNextPoint f p.1 p.2) :=
  measurable_fst.sub (measurable_toEuclideanCLM_comp
    (TauCeti.measurable_matrix_inv.comp measurable_snd)
    ((measurable_gradient_fn f).comp measurable_fst))

private lemma measurable_blockQNScaledEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      blockQNScaledEst f M p.1 p.2) := by
  have hr : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      1 + M * localNorm f p.1 (blockQNNextPoint f p.1 p.2 - p.1)) :=
    measurable_const.add (measurable_const.mul
      ((measurable_localNorm_pair f).comp
        (measurable_fst.prodMk ((measurable_blockQNNextPoint f).sub measurable_fst))))
  exact continuous_smul.measurable.comp (hr.prodMk measurable_snd)

private lemma measurable_blockQNState {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ blockQNState upd f M x₀ G₀ U t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [blockQNState]
    have hx := (measurable_blockQNNextPoint f).comp ih
    have hGt := (measurable_blockQNScaledEst f M).comp ih
    exact hx.prodMk (hupd hGt ((measurable_hessianMatrix_fn f).comp hx) (measurable_pi_apply t))

/-- Borel measurability of `U ↦ randBlockBFGSState f M x₀ G₀ U t`. -/
theorem measurable_randBlockBFGSState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockBFGSState f M x₀ G₀ U t) :=
  measurable_blockQNState (fun hG hA hV ↦ measurable_blockBFGSUpdate hG hA hV) f M x₀ G₀ t

/-- Borel measurability of `U ↦ randBlockBFGSIter f M x₀ G₀ U t`. -/
theorem measurable_randBlockBFGSIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockBFGSIter f M x₀ G₀ U t) :=
  (measurable_randBlockBFGSState f M x₀ G₀ t).fst

/-- Borel measurability of `U ↦ randBlockBFGSEst f M x₀ G₀ U t`. -/
theorem measurable_randBlockBFGSEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockBFGSEst f M x₀ G₀ U t) :=
  (measurable_randBlockBFGSState f M x₀ G₀ t).snd

/-- Borel measurability of `U ↦ randBlockDFPState f M x₀ G₀ U t`. -/
theorem measurable_randBlockDFPState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockDFPState f M x₀ G₀ U t) :=
  measurable_blockQNState (fun hG hA hV ↦ measurable_blockDFPUpdate hG hA hV) f M x₀ G₀ t

/-- Borel measurability of `U ↦ randBlockDFPIter f M x₀ G₀ U t`. -/
theorem measurable_randBlockDFPIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockDFPIter f M x₀ G₀ U t) :=
  (measurable_randBlockDFPState f M x₀ G₀ t).fst

/-- Borel measurability of `U ↦ randBlockDFPEst f M x₀ G₀ U t`. -/
theorem measurable_randBlockDFPEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦ randBlockDFPEst f M x₀ G₀ U t) :=
  (measurable_randBlockDFPState f M x₀ G₀ t).snd

/-- Prefix state `blockQNPrefixState` depending solely on `(Finset.range t).restrict U`. -/
private def blockQNPrefixState {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    (t : ℕ) → (Finset.range t → Matrix (Fin d) (Fin k) ℝ) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0, _ => (x₀, G₀)
  | t + 1, w =>
    let p := blockQNPrefixState upd f M x₀ G₀ t
      (fun i ↦ w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
    let x_next := blockQNNextPoint f p.1 p.2
    let G_tilde := blockQNScaledEst f M p.1 p.2
    (x_next, upd G_tilde (hessianMatrix f x_next)
      (w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩))

private lemma blockQNState_eq_prefix {d k : ℕ}
    (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    blockQNState upd f M x₀ G₀ U t =
      blockQNPrefixState upd f M x₀ G₀ t ((Finset.range t).restrict U) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [blockQNState, blockQNPrefixState]
    rw [ih]
    rfl

private lemma measurable_blockQNPrefixState {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (blockQNPrefixState upd f M x₀ G₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [blockQNPrefixState]
    have hproj : Measurable (fun (w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ)
        (i : Finset.range t) ↦
        w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hp := ih.comp hproj
    have hx := (measurable_blockQNNextPoint f).comp hp
    have hGt := (measurable_blockQNScaledEst f M).comp hp
    have hlast : Measurable (fun w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ ↦
        w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩) :=
      measurable_pi_apply _
    exact hx.prodMk (hupd hGt ((measurable_hessianMatrix_fn f).comp hx) hlast)

/-- Fubini factorization for `Measure.infinitePi`: any bounded measurable observable of
`((Finset.range t).restrict ω, ω t)` integrates by averaging over `ω t ~ ν` first. -/
theorem integral_restrict_eval_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    {Φ : (Finset.range t → α) × α → ℝ} (hΦ_meas : Measurable Φ)
    {B : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ B) :
    ∫ ω, Φ ((Finset.range t).restrict ω, ω t) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ ω, (∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν)
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind_all : iIndepFun (fun (i : ℕ) (ω : ℕ → α) ↦ ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp [Finset.mem_range]
  have hind_fin :=
    hind_all.indepFun_finset (Finset.range t) {t} hdisj (fun _ ↦ measurable_pi_apply _)
  have heval_eq : (Function.eval t : (ℕ → α) → α) =
      (fun w : ({t} : Finset ℕ) → α ↦ w ⟨t, Finset.mem_singleton_self t⟩) ∘
        ({t} : Finset ℕ).restrict := by
    funext ω; rfl
  have hind : IndepFun (Finset.range t).restrict (Function.eval t) P := by
    rw [heval_eq]
    exact hind_fin.comp measurable_id (measurable_pi_apply _)
  have hm_res : Measurable ((Finset.range t).restrict : (ℕ → α) → _) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_ev : Measurable (Function.eval t : (ℕ → α) → α) := measurable_pi_apply t
  have hmap_prod : P.map (fun ω ↦ ((Finset.range t).restrict ω, ω t)) =
      (P.map (Finset.range t).restrict).prod (P.map (Function.eval t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_res.aemeasurable hm_ev.aemeasurable).mp hind
  have hmap_ev : P.map (Function.eval t) = ν :=
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) t).map_eq
  rw [hmap_ev] at hmap_prod
  have : IsProbabilityMeasure (P.map (Finset.range t).restrict) :=
    ⟨by rw [Measure.map_apply hm_res .univ, Set.preimage_univ, measure_univ]⟩
  have hInt_prod : Integrable Φ ((P.map (Finset.range t).restrict).prod ν) :=
    (integrable_const B).mono' hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd p))
  calc ∫ ω, Φ ((Finset.range t).restrict ω, ω t) ∂P
      = ∫ p, Φ p ∂(P.map (fun ω ↦ ((Finset.range t).restrict ω, ω t))) :=
        (integral_map (hm_res.prodMk hm_ev).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ w, (∫ u, Φ (w, u) ∂ν) ∂(P.map (Finset.range t).restrict) := by
        rw [hmap_prod, integral_prod _ hInt_prod]
    _ = ∫ ω, (∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν) ∂P := by
        have hslice_meas : Measurable (fun w ↦ ∫ u, Φ (w, u) ∂ν) :=
          hΦ_meas.stronglyMeasurable.integral_prod_right'.measurable
        exact integral_map hm_res.aemeasurable hslice_meas.aestronglyMeasurable

private lemma ae_forall_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {p : α → Prop} (hp : ∀ᵐ u ∂ν, p u) :
    ∀ᵐ U ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ t : ℕ, p (U t) := by
  rw [ae_all_iff]
  exact fun t ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) t).quasiMeasurePreserving.ae hp

/-! ### 3. Lemma E.1: Linear Convergence and Remark 5.10 (`k = d` Quadratic Convergence) -/

private def blockQNEtaSeq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (st : ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) : ℕ → ℝ
  | 0 => η₀
  | t + 1 => (1 + M * newtonDecrement f (st t).1) ^ 2 * blockQNEtaSeq f M η₀ st t

private lemma blockQN_linear_convergence {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
      A ≤ upd G A V ∧ upd G A V ≤ η • A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hU : ∀ t, IsUnit ((U t)ᵀ * U t)) :
    ∀ t : ℕ,
      let p := blockQNState upd f M x₀ G₀ U t
      hessianMatrix f p.1 ≤ p.2 ∧
        p.2 ≤ (3 * η₀ / 2) • hessianMatrix f p.1 ∧
        newtonDecrement f p.1 ≤ (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  let st := blockQNState upd f M x₀ G₀ U
  let η_seq := blockQNEtaSeq f M η₀ st
  have hη_ge_one : ∀ t, 1 ≤ η_seq t := by
    intro t
    induction t with
    | zero => exact hη₀
    | succ t ih =>
      change 1 ≤ (1 + M * newtonDecrement f (st t).1) ^ 2 * η_seq t
      have hMlam : 0 ≤ M * newtonDecrement f (st t).1 :=
        mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
      nlinarith
  have hsand : ∀ t, hessianMatrix f (st t).1 ≤ (st t).2 ∧
      (st t).2 ≤ η_seq t • hessianMatrix f (st t).1 := by
    intro t
    induction t with
    | zero => exact ⟨hG₀_lo, hG₀_hi⟩
    | succ t ih =>
      obtain ⟨hlo_t, hhi_t⟩ := ih
      have hHx_pd : (hessianMatrix f (st t).1).PosDef := posDef_hessianMatrix hf hμ (h2f (st t).1)
      have hGt_pd : (st t).2.PosDef := by
        simpa only [add_sub_cancel] using hHx_pd.add_posSemidef (Matrix.le_iff.mp hlo_t)
      have hHn_pd : (hessianMatrix f (st (t + 1)).1).PosDef :=
        posDef_hessianMatrix hf hμ (h2f (st (t + 1)).1)
      have hresc := rescaled_hessian_loewner_bounds hSC
        (zero_le_one.trans (hη_ge_one t)) hlo_t hhi_t
        (x_plus := blockQNNextPoint f (st t).1 (st t).2)
      have hr_eq : localNorm f (st t).1 ((st t).1 - blockQNNextPoint f (st t).1 (st t).2) =
          localNorm f (st t).1 (blockQNNextPoint f (st t).1 (st t).2 - (st t).1) :=
        localNorm_sub_comm f (st t).1 (st t).1 _
      have hr_le : localNorm f (st t).1 ((st t).1 - blockQNNextPoint f (st t).1 (st t).2) ≤
          newtonDecrement f (st t).1 := by
        rw [hr_eq]
        exact quasiNewton_step_localNorm_le hGt_pd (hη_ge_one t) hlo_t hhi_t
      have hGtilde_lo : hessianMatrix f (st (t + 1)).1 ≤
          blockQNScaledEst f M (st t).1 (st t).2 := by
        change hessianMatrix f (blockQNNextPoint f (st t).1 (st t).2) ≤
          (1 + M * localNorm f (st t).1 (blockQNNextPoint f (st t).1 (st t).2 - (st t).1)) •
            (st t).2
        rw [← hr_eq]; exact hresc.1
      have hGtilde_pd : (blockQNScaledEst f M (st t).1 (st t).2).PosDef := by
        simpa only [add_sub_cancel] using hHn_pd.add_posSemidef (Matrix.le_iff.mp hGtilde_lo)
      have hcoeff_le : η_seq t *
          (1 + M * localNorm f (st t).1 ((st t).1 - blockQNNextPoint f (st t).1 (st t).2)) ^ 2 ≤
          η_seq (t + 1) := by
        change _ ≤ (1 + M * newtonDecrement f (st t).1) ^ 2 * η_seq t
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (hη_ge_one t))
        refine pow_le_pow_left₀
          (add_nonneg zero_le_one (mul_nonneg hSC.nonneg (localNorm_nonneg f _ _))) ?_ 2
        linarith [mul_le_mul_of_nonneg_left hr_le hSC.nonneg]
      have hGtilde_hi : blockQNScaledEst f M (st t).1 (st t).2 ≤
          η_seq (t + 1) • hessianMatrix f (st (t + 1)).1 := by
        have h1 : blockQNScaledEst f M (st t).1 (st t).2 ≤
            (η_seq t * (1 + M * localNorm f (st t).1
              ((st t).1 - blockQNNextPoint f (st t).1 (st t).2)) ^ 2) •
              hessianMatrix f (st (t + 1)).1 := by
          change (1 + M * localNorm f (st t).1
            (blockQNNextPoint f (st t).1 (st t).2 - (st t).1)) • (st t).2 ≤ _
          rw [← hr_eq]; exact hresc.2
        refine h1.trans ?_
        rw [Matrix.le_iff, ← sub_smul]
        exact hHn_pd.posSemidef.smul (sub_nonneg.mpr hcoeff_le)
      exact hupd_loewner hHn_pd hGtilde_pd (hη_ge_one (t + 1)) hGtilde_lo hGtilde_hi (hU t)
  have hlam_rec : ∀ t, M * newtonDecrement f (st t).1 ≤ 2 →
      newtonDecrement f (st (t + 1)).1 ≤
        (1 - 1 / η_seq t) * newtonDecrement f (st t).1 +
          M * newtonDecrement f (st t).1 ^ 2 / 2 +
          M ^ 2 * newtonDecrement f (st t).1 ^ 3 / (4 * η_seq t) := by
    intro t hM2
    obtain ⟨hlo_t, hhi_t⟩ := hsand t
    have hHx_pd : (hessianMatrix f (st t).1).PosDef := posDef_hessianMatrix hf hμ (h2f (st t).1)
    have hGt_pd : (st t).2.PosDef := by
      simpa only [add_sub_cancel] using hHx_pd.add_posSemidef (Matrix.le_iff.mp hlo_t)
    exact quasiNewton_step_newtonDecrement_le hf h2f hSC hGt_pd (hη_ge_one t) hlo_t hhi_t hM2
  have hinit0 : max M M * newtonDecrement f (st 0).1 ≤ Real.log (3 / 2) / (4 * η_seq 0) := by
    rw [max_self]; exact hinit
  have hcoupled := coupled_linear_convergence
    (lam := fun t ↦ newtonDecrement f (st t).1)
    (η_tilde := η_seq) (m₁ := M) (m₂ := M)
    (fun t ↦ newtonDecrement_nonneg f _) hη_ge_one hSC.nonneg hSC.nonneg
    hlam_rec (fun t ↦ le_rfl) hinit0
  intro t
  obtain ⟨hlo_t, hhi_t⟩ := hsand t
  obtain ⟨hη1, hη2, hlam_t⟩ := hcoupled t
  have hη_32 : η_seq t ≤ 3 * η₀ / 2 := hη1.trans hη2
  have hHx_pd : (hessianMatrix f (st t).1).PosDef := posDef_hessianMatrix hf hμ (h2f (st t).1)
  refine ⟨hlo_t, hhi_t.trans ?_, hlam_t⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact hHx_pd.posSemidef.smul (sub_nonneg.mpr hη_32)

/-- **Deterministic linear convergence for randomized block BFGS (Lemma E.1).** Whenever every
direction block `U t` has full column rank
(`IsUnit ((U t)ᵀ * U t)`), the iterates satisfy `∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and
`λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)` for all `t : ℕ`. -/
theorem randBlockBFGS_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hU : ∀ t, IsUnit ((U t)ᵀ * U t)) (t : ℕ) :
    hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t) ≤ randBlockBFGSEst f M x₀ G₀ U t ∧
      randBlockBFGSEst f M x₀ G₀ U t ≤
        (3 * η₀ / 2) • hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t) ∧
      newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ :=
  blockQN_linear_convergence (fun hA hG hη hAG hGη hV ↦ blockBFGSUpdate_le_smul hA hG hη hAG hGη hV)
    hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi hU t

/-- **Deterministic linear convergence for randomized block DFP (Lemma E.1).** Whenever every
direction block `U t` has full column rank
(`IsUnit ((U t)ᵀ * U t)`), the iterates satisfy `∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and
`λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)` for all `t : ℕ`. -/
theorem randBlockDFP_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hU : ∀ t, IsUnit ((U t)ᵀ * U t)) (t : ℕ) :
    hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t) ≤ randBlockDFPEst f M x₀ G₀ U t ∧
      randBlockDFPEst f M x₀ G₀ U t ≤
        (3 * η₀ / 2) • hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t) ∧
      newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ :=
  blockQN_linear_convergence (fun hA _ hη hAG hGη hV ↦ blockDFPUpdate_le_smul hA hη hAG hGη hV)
    hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi hU t

/-- **Almost-sure linear convergence for randomized block BFGS (Lemma E.1).** For `k ≤ d` and
i.i.d. standard Gaussian direction blocks, the Loewner
sandwich `∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and geometric rate
`λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)` hold simultaneously for all `t : ℕ` almost surely. -/
theorem ae_randBlockBFGS_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) :
    ∀ᵐ U ∂(Measure.infinitePi fun _ : ℕ ↦ stdGaussianMatrix d k),
      ∀ t : ℕ,
        hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t) ≤ randBlockBFGSEst f M x₀ G₀ U t ∧
        randBlockBFGSEst f M x₀ G₀ U t ≤
          (3 * η₀ / 2) • hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t) ∧
        newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t) ≤
          (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  filter_upwards [ae_forall_infinitePi (stdGaussianMatrix d k)
    (ae_isUnit_transpose_mul_stdGaussianMatrix hk_le)] with U hU
  exact randBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi hU

/-- **Almost-sure linear convergence for randomized block DFP (Lemma E.1).** For `k ≤ d` and
i.i.d. standard Gaussian direction blocks, the Loewner
sandwich `∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and geometric rate
`λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)` hold simultaneously for all `t : ℕ` almost surely. -/
theorem ae_randBlockDFP_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) :
    ∀ᵐ U ∂(Measure.infinitePi fun _ : ℕ ↦ stdGaussianMatrix d k),
      ∀ t : ℕ,
        hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t) ≤ randBlockDFPEst f M x₀ G₀ U t ∧
        randBlockDFPEst f M x₀ G₀ U t ≤
          (3 * η₀ / 2) • hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t) ∧
        newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t) ≤
          (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  filter_upwards [ae_forall_infinitePi (stdGaussianMatrix d k)
    (ae_isUnit_transpose_mul_stdGaussianMatrix hk_le)] with U hU
  exact randBlockDFP_linear_convergence hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi hU

/-! #### Remark 5.10: Full-rank `k = d` exact Hessian recovery and quadratic convergence -/

private lemma blockQN_self_le_sq {d : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_eq : ∀ {G A V : Matrix (Fin d) (Fin d) ℝ},
      G.PosDef → A.PosDef → IsUnit V → upd G A V = A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hU : ∀ t, IsUnit (U t)) :
    ∀ t : ℕ, 1 ≤ t →
      let p := blockQNState upd f M x₀ G₀ U t
      p.2 = hessianMatrix f p.1 ∧
        (M * newtonDecrement f p.1 ≤ 2 →
          newtonDecrement f (blockQNState upd f M x₀ G₀ U (t + 1)).1 ≤
            M * newtonDecrement f p.1 ^ 2) := by
  let st := blockQNState upd f M x₀ G₀ U
  have hstep_eq : ∀ s : ℕ, hessianMatrix f (st s).1 ≤ (st s).2 →
      (st (s + 1)).2 = hessianMatrix f (st (s + 1)).1 := by
    intro s hlo
    have hHn_pd : (hessianMatrix f (st (s + 1)).1).PosDef :=
      posDef_hessianMatrix hf hμ (h2f (st (s + 1)).1)
    have h1Mr_nn : 0 ≤ 1 + M * localNorm f (st s).1 ((st (s + 1)).1 - (st s).1) :=
      add_nonneg zero_le_one (mul_nonneg hSC.nonneg (localNorm_nonneg f (st s).1 _))
    have hH_le : hessianMatrix f (st (s + 1)).1 ≤
        (1 + M * localNorm f (st s).1 ((st (s + 1)).1 - (st s).1)) •
          hessianMatrix f (st s).1 := by
      have hsub := hSC.hessian_sub_le (st s).1 (st (s + 1)).1 (st s).1 (st s).1
      rw [Matrix.le_iff] at hsub ⊢
      have heq : (1 + M * localNorm f (st s).1 ((st (s + 1)).1 - (st s).1)) •
          hessianMatrix f (st s).1 - hessianMatrix f (st (s + 1)).1 =
          (M * localNorm f (st s).1 ((st (s + 1)).1 - (st s).1)) • hessianMatrix f (st s).1 -
            (hessianMatrix f (st (s + 1)).1 - hessianMatrix f (st s).1) := by
        rw [add_smul, one_smul]; abel
      rwa [heq]
    have hGtilde_lo : hessianMatrix f (st (s + 1)).1 ≤ blockQNScaledEst f M (st s).1 (st s).2 := by
      refine hH_le.trans ?_
      change _ ≤ (1 + M * localNorm f (st s).1 ((st (s + 1)).1 - (st s).1)) • (st s).2
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hlo).smul h1Mr_nn
    have hGtilde_pd : (blockQNScaledEst f M (st s).1 (st s).2).PosDef := by
      simpa only [add_sub_cancel] using hHn_pd.add_posSemidef (Matrix.le_iff.mp hGtilde_lo)
    exact hupd_eq hGtilde_pd hHn_pd (hU s)
  have hlo_all : ∀ s : ℕ, hessianMatrix f (st s).1 ≤ (st s).2 := by
    intro s
    induction s with
    | zero => exact hG₀_lo
    | succ s ih => exact (hstep_eq s ih).ge
  intro t ht
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hG_eq : (st (s + 1)).2 = hessianMatrix f (st (s + 1)).1 := hstep_eq s (hlo_all s)
  refine ⟨hG_eq, fun hM2 ↦ ?_⟩
  have hHx_pd : (hessianMatrix f (st (s + 1)).1).PosDef :=
    posDef_hessianMatrix hf hμ (h2f (st (s + 1)).1)
  have hGt_pd : (st (s + 1)).2.PosDef := hG_eq ▸ hHx_pd
  have hhi_1 : (st (s + 1)).2 ≤ (1 + (0 : ℝ)) • hessianMatrix f (st (s + 1)).1 := by simp [hG_eq]
  have hq := quasiNewton_step_newtonDecrement_le_of_one_add hf h2f hSC hGt_pd le_rfl
    hG_eq.symm.le hhi_1 hM2
  have hhalf_nn : 0 ≤ M * newtonDecrement f (st (s + 1)).1 ^ 2 / 2 :=
    div_nonneg (mul_nonneg hSC.nonneg (sq_nonneg _)) zero_le_two
  have hfac_le : 1 + M * newtonDecrement f (st (s + 1)).1 / 2 ≤ 2 := by
    have hM2' : M * newtonDecrement f (st (s + 1)).1 ≤ 2 := hM2
    linarith
  calc newtonDecrement f (st (s + 2)).1
      ≤ (1 + M * newtonDecrement f (st (s + 1)).1 / 2) *
          ((0 + M * newtonDecrement f (st (s + 1)).1 / 2) / (1 + 0)) *
          newtonDecrement f (st (s + 1)).1 := hq
    _ = (1 + M * newtonDecrement f (st (s + 1)).1 / 2) *
          (M * newtonDecrement f (st (s + 1)).1 ^ 2 / 2) := by ring
    _ ≤ 2 * (M * newtonDecrement f (st (s + 1)).1 ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hfac_le hhalf_nn
    _ = M * newtonDecrement f (st (s + 1)).1 ^ 2 := by ring

/-- **Remark 5.10 (full-rank `k = d` exact Hessian recovery and local quadratic convergence for
randomized block BFGS, `symmetric-rank-k-preprint.tex:1284-1287`).** When `k = d`, almost surely
for every `t ≥ 1`,
`randBlockBFGSEst f M x₀ G₀ U t = hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t)` and
`M * λ(x_t) ≤ 2 → λ(x_{t+1}) ≤ M * λ(x_t) ^ 2`. -/
theorem ae_randBlockBFGSIter_self_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) :
    ∀ᵐ U ∂(Measure.infinitePi fun _ : ℕ ↦ stdGaussianMatrix d d),
      ∀ t : ℕ, 1 ≤ t →
        randBlockBFGSEst f M x₀ G₀ U t = hessianMatrix f (randBlockBFGSIter f M x₀ G₀ U t) ∧
          (M * newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t) ≤ 2 →
            newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) ≤
              M * newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t) ^ 2) := by
  filter_upwards [ae_forall_infinitePi (stdGaussianMatrix d d)
    (ae_isUnit_stdGaussianMatrix d)] with U hU
  exact blockQN_self_le_sq
    (fun hG hA hV ↦ blockBFGSUpdate_eq_of_isUnit hG.isUnit hA.isUnit hV)
    hf h2f hμ hSC hG₀_lo hU

/-- **Remark 5.10 (full-rank `k = d` exact Hessian recovery and local quadratic convergence for
randomized block DFP, `symmetric-rank-k-preprint.tex:1284-1287`).** When `k = d`, almost surely
for every `t ≥ 1`,
`randBlockDFPEst f M x₀ G₀ U t = hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t)` and
`M * λ(x_t) ≤ 2 → λ(x_{t+1}) ≤ M * λ(x_t) ^ 2`. -/
theorem ae_randBlockDFPIter_self_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) :
    ∀ᵐ U ∂(Measure.infinitePi fun _ : ℕ ↦ stdGaussianMatrix d d),
      ∀ t : ℕ, 1 ≤ t →
        randBlockDFPEst f M x₀ G₀ U t = hessianMatrix f (randBlockDFPIter f M x₀ G₀ U t) ∧
          (M * newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t) ≤ 2 →
            newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) ≤
              M * newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t) ^ 2) := by
  filter_upwards [ae_forall_infinitePi (stdGaussianMatrix d d)
    (ae_isUnit_stdGaussianMatrix d)] with U hU
  exact blockQN_self_le_sq
    (fun _ hA hV ↦ blockDFPUpdate_eq_of_isUnit _ hA.isUnit hV)
    hf h2f hμ hSC hG₀_lo hU

end Papers.arxiv_2303_16188


