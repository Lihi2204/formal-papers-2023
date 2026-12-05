module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v1), https://arxiv.org/abs/2305.14342v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Matrix.PosDef

/-!
# Definitions for Sophia Optimization and Diagonal Hessian Estimators

Core definitions, canonical-carrier predicates, and API lemmas for *Sophia: A Scalable Stochastic
Second-order Optimizer for Language Model Pre-training* (`arXiv:2305.14342v1`), proved under
standard Lean axioms.

## Main declarations

* `clipScalar`, `clipVec`, `hadamard`: elementwise clipping and Hadamard product on
  `EuclideanSpace ℝ ι`.
* `sophiaAlgStep`, `sophiaAlgFullStep`, `sophiaDiagStep`, `sophiaEMAHessian`, `sophiaMomentum`,
  `signGDStep`, `signGDIterate`, `signGDQuadratic2D`: Sophia, momentum/EMA updates, and SignGD
  comparison setup.
* `hutchinsonEst`, `hutchinsonGradVecEst`, `softmaxVec`, `softmaxPMF`, `crossEntropyLoss`,
  `paramJacobian`, `gaussNewtonMatrix`, `gnbEstSingle`, `gnbBatchLoss`, `gnbEstBatch`,
  `squaredLoss`: Hutchinson and Gauss–Newton–Bartlett (GNB) diagonal Hessian estimators.
* `HasSophiaMinPD`, `HasHessianMultLipschitz`, `IsEigenDecomp`, `canonicalEigenMat`,
  `canonicalEigenVals`, `sophiaNewtonStep`, `IsSophiaConvexTrajectory`,
  `canonicalSophiaTrajectory`, `sophiaDecrement`: convex-analysis assumptions, orthogonal
  eigendecomposition interface, and clipped Newton updates.

## Source correspondence

* `intro.tex`: `hutchinsonGradVecEst`, `gnbEstBatch`, `sophiaAlgStep`,
  `sophiaAlgFullStep`, `sophiaMomentum`, `sophiaEMAHessian`.
* `method.tex`: `clipScalar`, `clipVec`, `sophiaDiagStep`, `sophiaAlgStep`, `hutchinsonEst`,
  `softmaxVec`, `softmaxPMF`, `crossEntropyLoss`, `paramJacobian`, `gaussNewtonMatrix`,
  `gnbEstSingle`, `gnbBatchLoss`, `gnbEstBatch`, `squaredLoss`.
* `theoretical_analysis.tex`:
  `HasSophiaMinPD`, `HasHessianMultLipschitz`, `IsEigenDecomp`, `sophiaNewtonStep`,
  `IsSophiaConvexTrajectory`, `canonicalSophiaTrajectory`.
* `appendix.tex`: `sophiaDecrement`, `signGDStep`, `signGDIterate`,
  `signGDQuadratic2D`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix Set Unitary
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2305_14342

/-! ### Clipping, Hadamard Product, and Optimizer Steps -/

section ClippingAndSteps

/-- Scalar elementwise clipping operator `clip(z, ρ) = max(min(z, ρ), -ρ)`. -/
def clipScalar (z ρ : ℝ) : ℝ := max (min z ρ) (-ρ)

/-- Definitional unfolding of `clipScalar`. -/
theorem clipScalar_def (z ρ : ℝ) : clipScalar z ρ = max (min z ρ) (-ρ) := rfl

/-- When `0 ≤ ρ`, `|clipScalar z ρ| ≤ ρ`. -/
theorem abs_clipScalar_le {z ρ : ℝ} (hρ : 0 ≤ ρ) : |clipScalar z ρ| ≤ ρ := by
  rw [clipScalar_def, abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- When `|z| ≤ ρ`, clipping acts as the identity: `clipScalar z ρ = z`. -/
@[simp]
theorem clipScalar_eq_self_of_abs_le {z ρ : ℝ} (hz : |z| ≤ ρ) : clipScalar z ρ = z := by
  rcases abs_le.mp hz with ⟨hlo, hhi⟩
  rw [clipScalar_def, min_eq_left hhi, max_eq_left hlo]

/-- When `0 ≤ ρ`, `|clipScalar z ρ| = min |z| ρ`. -/
theorem abs_clipScalar_eq_min {z ρ : ℝ} (hρ : 0 ≤ ρ) : |clipScalar z ρ| = min |z| ρ := by
  rw [clipScalar_def]
  rcases le_total z ρ with h1 | h1
  · rcases le_total (-ρ) z with h2 | h2
    · rw [min_eq_left h1, max_eq_left h2, min_eq_left (abs_le.mpr ⟨h2, h1⟩)]
    · have hz_neg : z ≤ 0 := by linarith
      rw [min_eq_left h1, max_eq_right h2, abs_neg, abs_of_nonneg hρ, abs_of_nonpos hz_neg]
      exact (min_eq_right (by linarith)).symm
  · have hz_nonneg : 0 ≤ z := by linarith
    rw [min_eq_right h1, max_eq_left (by linarith), abs_of_nonneg hρ, abs_of_nonneg hz_nonneg]
    exact (min_eq_right h1).symm

/-- When `0 ≤ ρ`, `0 ≤ z * clipScalar z ρ` and `z * clipScalar z ρ = |z| * min |z| ρ`. -/
theorem mul_clipScalar_eq {z ρ : ℝ} (hρ : 0 ≤ ρ) :
    z * clipScalar z ρ = |z| * min |z| ρ := by
  rw [clipScalar_def]
  rcases le_total z 0 with hz0 | hz0
  · rw [abs_of_nonpos hz0, min_eq_left (by linarith)]
    rcases le_total (-ρ) z with hlo | hlo
    · rw [max_eq_left hlo, min_eq_left (by linarith)]; ring
    · rw [max_eq_right hlo, min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg hz0, max_eq_left (by linarith [min_le_right z ρ, le_min hz0 hρ])]

/-- Elementwise clipping on `EuclideanSpace ℝ ι`. -/
def clipVec {ι : Type*} (z : EuclideanSpace ℝ ι) (ρ : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ clipScalar (z.ofLp i) ρ)

/-- Definitional unfolding of `clipVec`. -/
theorem clipVec_def {ι : Type*} (z : EuclideanSpace ℝ ι) (ρ : ℝ) :
    clipVec z ρ = WithLp.toLp 2 (fun i ↦ clipScalar (z.ofLp i) ρ) := rfl

@[simp, grind =]
theorem clipVec_apply {ι : Type*} (z : EuclideanSpace ℝ ι) (ρ : ℝ) (i : ι) :
    (clipVec z ρ).ofLp i = clipScalar (z.ofLp i) ρ := rfl

/-- When `∀ i, |z.ofLp i| ≤ ρ`, `clipVec z ρ = z`. -/
theorem clipVec_eq_self_of_forall_abs_le {ι : Type*} {z : EuclideanSpace ℝ ι} {ρ : ℝ}
    (hz : ∀ i, |z.ofLp i| ≤ ρ) : clipVec z ρ = z := by
  ext i; simp [hz i]

/-- Euclidean norm bound on clipped vectors: for finite `ι` and `0 ≤ ρ`,
`‖clipVec z ρ‖ ≤ √(Fintype.card ι) * ρ`. -/
theorem norm_clipVec_le {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖clipVec z ρ‖ ≤ Real.sqrt (Fintype.card ι) * ρ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : ι, ‖(clipVec z ρ).ofLp i‖ ^ 2
        ≤ ∑ _i : ι, ρ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, clipVec_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clipScalar_le (z := z.ofLp i) hρ) 2
    _ = (Fintype.card ι : ℝ) * ρ ^ 2 := by simp

/-- Coordinatewise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ ι`. -/
def hadamard {ι : Type*} (u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ u.ofLp i * v.ofLp i)

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def {ι : Type*} (u v : EuclideanSpace ℝ ι) :
    hadamard u v = WithLp.toLp 2 (fun i ↦ u.ofLp i * v.ofLp i) := rfl

@[simp, grind =]
theorem hadamard_apply {ι : Type*} (u v : EuclideanSpace ℝ ι) (i : ι) :
    (hadamard u v).ofLp i = u.ofLp i * v.ofLp i := rfl

/-- Single Sophia update step with unit clipping threshold normalized into the step size:
`θ - η • clip(m / max(γ • h, ε), 1)`. -/
def sophiaAlgStep {ι : Type*} (η γ ε : ℝ) (θ m h : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  θ - η • WithLp.toLp 2 (fun i ↦ clipScalar (m.ofLp i / max (γ * h.ofLp i) ε) 1)

/-- Definitional unfolding of `sophiaAlgStep`. -/
theorem sophiaAlgStep_def {ι : Type*} (η γ ε : ℝ) (θ m h : EuclideanSpace ℝ ι) :
    sophiaAlgStep η γ ε θ m h =
      θ - η • WithLp.toLp 2 (fun i ↦ clipScalar (m.ofLp i / max (γ * h.ofLp i) ε) 1) := rfl

@[simp, grind =]
theorem sophiaAlgStep_apply {ι : Type*} (η γ ε : ℝ) (θ m h : EuclideanSpace ℝ ι) (i : ι) :
    (sophiaAlgStep η γ ε θ m h).ofLp i =
      θ.ofLp i - η * clipScalar (m.ofLp i / max (γ * h.ofLp i) ε) 1 := rfl

/-- Diagonal-Hessian Sophia update with threshold `ρ`: `θ - η • clip(g / max(h, ε), ρ)`. -/
def sophiaDiagStep {ι : Type*} (η ρ ε : ℝ) (θ g h : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  θ - η • clipVec (WithLp.toLp 2 (fun i ↦ g.ofLp i / max (h.ofLp i) ε)) ρ

/-- Definitional unfolding of `sophiaDiagStep`. -/
theorem sophiaDiagStep_def {ι : Type*} (η ρ ε : ℝ) (θ g h : EuclideanSpace ℝ ι) :
    sophiaDiagStep η ρ ε θ g h =
      θ - η • clipVec (WithLp.toLp 2 (fun i ↦ g.ofLp i / max (h.ofLp i) ε)) ρ := rfl

@[simp, grind =]
theorem sophiaDiagStep_apply {ι : Type*} (η ρ ε : ℝ) (θ g h : EuclideanSpace ℝ ι) (i : ι) :
    (sophiaDiagStep η ρ ε θ g h).ofLp i =
      θ.ofLp i - η * clipScalar (g.ofLp i / max (h.ofLp i) ε) ρ := rfl

/-- Exponential moving average update for the gradient (`m_t = β₁ m_{t-1} + (1 - β₁) g_t`). -/
def sophiaMomentum {ι : Type*} (β₁ : ℝ) (mPrev g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  β₁ • mPrev + (1 - β₁) • g

/-- Definitional unfolding of `sophiaMomentum`. -/
theorem sophiaMomentum_def {ι : Type*} (β₁ : ℝ) (mPrev g : EuclideanSpace ℝ ι) :
    sophiaMomentum β₁ mPrev g = β₁ • mPrev + (1 - β₁) • g := rfl

/-- Lazy `k`-step EMA update for the diagonal Hessian estimate: updates with
`β₂ h_{t-k} + (1 - β₂) hHat` when `t % k = 1 % k`, and preserves `h_{t-1}` otherwise. -/
def sophiaEMAHessian {ι : Type*} (β₂ : ℝ) (k t : ℕ)
    (hPrev hLagK hHat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if t % k = 1 % k then β₂ • hLagK + (1 - β₂) • hHat else hPrev

/-- Definitional unfolding of `sophiaEMAHessian`. -/
theorem sophiaEMAHessian_def {ι : Type*} (β₂ : ℝ) (k t : ℕ)
    (hPrev hLagK hHat : EuclideanSpace ℝ ι) :
    sophiaEMAHessian β₂ k t hPrev hLagK hHat =
      if t % k = 1 % k then β₂ • hLagK + (1 - β₂) • hHat else hPrev := rfl

/-- Decoupled weight-decay followed by the clipped diagonal Sophia update. -/
def sophiaAlgFullStep {ι : Type*} (η lam γ ε : ℝ) (θ m h : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  sophiaAlgStep η γ ε (θ - (η * lam) • θ) m h

/-- Definitional unfolding of `sophiaAlgFullStep`. -/
theorem sophiaAlgFullStep_def {ι : Type*} (η lam γ ε : ℝ) (θ m h : EuclideanSpace ℝ ι) :
    sophiaAlgFullStep η lam γ ε θ m h =
      sophiaAlgStep η γ ε (θ - (η * lam) • θ) m h := rfl

/-- One step of `SignGD`: `θ - η • sign(∇ L(θ))`. -/
def signGDStep {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  θ - η • WithLp.toLp 2 (fun i ↦ Real.sign ((gradient L θ).ofLp i))

/-- Definitional unfolding of `signGDStep`. -/
theorem signGDStep_def {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    signGDStep η L θ = θ - η • WithLp.toLp 2 (fun i ↦ Real.sign ((gradient L θ).ofLp i)) := rfl

@[simp, grind =]
theorem signGDStep_apply {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) (i : ι) :
    (signGDStep η L θ).ofLp i = θ.ofLp i - η * Real.sign ((gradient L θ).ofLp i) := rfl

/-- Exact `SignGD` iterate sequence `θ_{t+1} = signGDStep η L (θ_t)`. -/
def signGDIterate {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => θ₀
  | t + 1 => signGDStep η L (signGDIterate η L θ₀ t)

@[simp]
theorem signGDIterate_zero {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) :
    signGDIterate η L θ₀ 0 = θ₀ := rfl

@[simp]
theorem signGDIterate_succ {ι : Type*} [Fintype ι] (η : ℝ)
    (L : EuclideanSpace ℝ ι → ℝ) (θ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    signGDIterate η L θ₀ (t + 1) = signGDStep η L (signGDIterate η L θ₀ t) := rfl

/-- Two-dimensional quadratic test function `L_{μ,β}(θ) = (μ/2) θ₀² + (β/2) θ₁²`. -/
def signGDQuadratic2D (μ β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (μ / 2) * (θ.ofLp 0) ^ 2 + (β / 2) * (θ.ofLp 1) ^ 2

/-- Definitional unfolding of `signGDQuadratic2D`. -/
theorem signGDQuadratic2D_def (μ β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    signGDQuadratic2D μ β θ = (μ / 2) * (θ.ofLp 0) ^ 2 + (β / 2) * (θ.ofLp 1) ^ 2 := rfl

end ClippingAndSteps

/-! ### Diagonal Hessian Estimators -/

section Estimators

/-- Hutchinson diagonal Hessian estimator `u ⊙ (∇² ℓ(θ) u)`. -/
def hutchinsonEst {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamard u (WithLp.toLp 2 (Optimization.hessianMat ℓ θ *ᵥ u.ofLp))

/-- Definitional unfolding of `hutchinsonEst`. -/
theorem hutchinsonEst_def {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) :
    hutchinsonEst ℓ θ u =
      hadamard u (WithLp.toLp 2 (Optimization.hessianMat ℓ θ *ᵥ u.ofLp)) := rfl

@[simp, grind =]
theorem hutchinsonEst_apply {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hutchinsonEst ℓ θ u).ofLp i =
      u.ofLp i * (Optimization.hessianMat ℓ θ *ᵥ u.ofLp) i := rfl

/-- Gradient-inner-product form `u ⊙ ∇_θ ⟨∇ ℓ(θ), u⟩` of Hutchinson's estimator. -/
def hutchinsonGradVecEst {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamard u (gradient (fun x ↦ ⟪gradient ℓ x, u⟫_ℝ) θ)

/-- Definitional unfolding of `hutchinsonGradVecEst`. -/
theorem hutchinsonGradVecEst_def {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) :
    hutchinsonGradVecEst ℓ θ u =
      hadamard u (gradient (fun x ↦ ⟪gradient ℓ x, u⟫_ℝ) θ) := rfl

/-- Softmax probability vector `softmax(t)_y = exp(t_y) / ∑ j, exp(t_j)` on logits
`t : EuclideanSpace ℝ (Fin V)`, defined via `Finset.softmax`. -/
def softmaxVec {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) : ℝ :=
  Finset.univ.softmax t.ofLp y

/-- Compatibility identity between `softmaxVec` and `Finset.univ.softmax`. -/
theorem softmaxVec_eq_finset_softmax {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    softmaxVec t y = Finset.univ.softmax t.ofLp y := rfl

/-- Definitional unfolding of `softmaxVec`. -/
theorem softmaxVec_def {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    softmaxVec t y = Real.exp (t.ofLp y) / ∑ j : Fin V, Real.exp (t.ofLp j) := rfl

/-- Strict positivity of every softmax coordinate when `0 < V`. -/
theorem softmaxVec_pos {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    0 < softmaxVec t y :=
  Finset.softmax_pos (s := Finset.univ)
    ⟨⟨0, NeZero.pos V⟩, Finset.mem_univ _⟩ t.ofLp y

/-- Softmax coordinates sum to `1` when `0 < V`. -/
@[simp]
theorem sum_softmaxVec {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) :
    ∑ y : Fin V, softmaxVec t y = 1 :=
  Finset.sum_softmax (s := Finset.univ)
    ⟨⟨0, NeZero.pos V⟩, Finset.mem_univ _⟩ t.ofLp

/-- Categorical distribution `Cat(t)` with probabilities `softmax(t)`, defined via
`PMF.ofSoftmax`. -/
def softmaxPMF {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) : PMF (Fin V) :=
  have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp (NeZero.pos V)
  PaperLib.PMF.ofSoftmax t.ofLp

@[simp, grind =]
theorem softmaxPMF_apply {V : ℕ} [NeZero V] (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    softmaxPMF t y = ENNReal.ofReal (softmaxVec t y) := by
  rw [softmaxPMF, PaperLib.PMF.ofSoftmax_apply]
  rfl

/-- Multiclass softmax cross-entropy loss `ℓ_ce(t, y) = -log(softmax(t)_y)`. -/
def crossEntropyLoss {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) : ℝ :=
  -Real.log (softmaxVec t y)

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {V : ℕ} (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    crossEntropyLoss t y = -Real.log (softmaxVec t y) := rfl

/-- Log-sum-exp formula `ℓ_ce(t, y) = log(∑ j, exp(t_j)) - t_y`. -/
theorem crossEntropyLoss_eq_log_sum_exp_sub {V : ℕ} [NeZero V]
    (t : EuclideanSpace ℝ (Fin V)) (y : Fin V) :
    crossEntropyLoss t y = Real.log (∑ j : Fin V, Real.exp (t.ofLp j)) - t.ofLp y := by
  have hsum : ∑ j : Fin V, Real.exp (t.ofLp j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ Real.exp_pos (t.ofLp j)) Finset.univ_nonempty).ne'
  rw [crossEntropyLoss_def, softmaxVec_def, Real.log_div (Real.exp_ne_zero _) hsum,
    Real.log_exp]
  ring

/-- Parameter-by-logit Jacobian `J_θ f(θ) ∈ ℝ^{d × V}`, whose `(i, j)` entry is
`∂(f(θ)_j) / ∂θ_i`. -/
def paramJacobian {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin V) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (f z).ofLp j) θ
    (EuclideanSpace.single i 1)

/-- Definitional unfolding of `paramJacobian`. -/
theorem paramJacobian_def {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) :
    paramJacobian f θ = Matrix.of fun i j ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (f z).ofLp j) θ
        (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem paramJacobian_apply {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin V) :
    paramJacobian f θ i j =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (f z).ofLp j) θ
        (EuclideanSpace.single i 1) := rfl

/-- Gauss–Newton matrix `J_θ f(θ) · S · J_θ f(θ)ᵀ`. -/
def gaussNewtonMatrix {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (S : Matrix (Fin V) (Fin V) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  paramJacobian f θ * S * (paramJacobian f θ)ᵀ

/-- Definitional unfolding of `gaussNewtonMatrix`. -/
theorem gaussNewtonMatrix_def {d V : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (S : Matrix (Fin V) (Fin V) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonMatrix f S θ = paramJacobian f θ * S * (paramJacobian f θ)ᵀ := rfl

/-- Single-example Gauss–Newton–Bartlett (GNB) diagonal estimator
`∇_θ ℓ_ce(f(θ), ŷ) ⊙ ∇_θ ℓ_ce(f(θ), ŷ)`. -/
def gnbEstSingle {d V : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin V) : EuclideanSpace ℝ (Fin d) :=
  hadamard (gradient (fun z ↦ crossEntropyLoss (f z) y) θ)
    (gradient (fun z ↦ crossEntropyLoss (f z) y) θ)

/-- Definitional unfolding of `gnbEstSingle`. -/
theorem gnbEstSingle_def {d V : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin V) :
    gnbEstSingle f θ y =
      hadamard (gradient (fun z ↦ crossEntropyLoss (f z) y) θ)
        (gradient (fun z ↦ crossEntropyLoss (f z) y) θ) := rfl

@[simp, grind =]
theorem gnbEstSingle_apply {d V : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin V) (i : Fin d) :
    (gnbEstSingle f θ y).ofLp i =
      ((gradient (fun z ↦ crossEntropyLoss (f z) y) θ).ofLp i) ^ 2 := by
  simp [gnbEstSingle_def, sq]

/-- Mini-batch loss `L̂(θ) = (1 / B) ∑ b, ℓ_ce(f_b(θ), ŷ_b)` on resampled labels. -/
def gnbBatchLoss {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (y : Fin B → Fin V) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, crossEntropyLoss (f b θ) (y b)

/-- Definitional unfolding of `gnbBatchLoss`. -/
theorem gnbBatchLoss_def {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (y : Fin B → Fin V) (θ : EuclideanSpace ℝ (Fin d)) :
    gnbBatchLoss f y θ = (B : ℝ)⁻¹ * ∑ b : Fin B, crossEntropyLoss (f b θ) (y b) := rfl

/-- Mini-batch GNB diagonal estimator `B • (∇_θ L̂(θ) ⊙ ∇_θ L̂(θ))`. -/
def gnbEstBatch {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → Fin V) : EuclideanSpace ℝ (Fin d) :=
  (B : ℝ) • hadamard (gradient (gnbBatchLoss f y) θ) (gradient (gnbBatchLoss f y) θ)

/-- Definitional unfolding of `gnbEstBatch`. -/
theorem gnbEstBatch_def {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → Fin V) :
    gnbEstBatch f θ y =
      (B : ℝ) • hadamard (gradient (gnbBatchLoss f y) θ) (gradient (gnbBatchLoss f y) θ) := rfl

@[simp, grind =]
theorem gnbEstBatch_apply {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → Fin V) (i : Fin d) :
    (gnbEstBatch f θ y).ofLp i =
      (B : ℝ) * ((gradient (gnbBatchLoss f y) θ).ofLp i) ^ 2 := by
  simp [gnbEstBatch_def, sq]

/-- Half squared loss `ℓ(u, y) = (1 / 2) (u - y)²`. -/
def squaredLoss (u y : ℝ) : ℝ := (1 / 2 : ℝ) * (u - y) ^ 2

/-- Definitional unfolding of `squaredLoss`. -/
theorem squaredLoss_def (u y : ℝ) : squaredLoss u y = (1 / 2 : ℝ) * (u - y) ^ 2 := rfl

end Estimators

/-! ### Convex Analysis Assumptions, Eigendecompositions, and Clipped Newton Updates -/

section TheoreticalAssumptions

/-- Smooth strict-convexity and positive-definite minimizer assumption:
`L : EuclideanSpace ℝ (Fin d) → ℝ` is `C²`, globally strictly convex, attains a global minimum at
`θstar`, and has minimum Hessian eigenvalue `μ = λ_min(∇² L(θstar)) > 0` (characterized by the
sharp Rayleigh-quotient lower bound and unit-sphere attainment). -/
structure HasSophiaMinPD {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : Prop where
  /-- Twice continuous differentiability of `L`. -/
  contDiff : ContDiff ℝ 2 L
  /-- Global strict convexity of `L` on `ℝ^d`. -/
  strictConvex : StrictConvexOn ℝ Set.univ L
  /-- Global optimality of `θstar` for `L`. -/
  isMin : IsMinOn L Set.univ θstar
  /-- Strict positivity of the minimum Hessian eigenvalue `μ` at `θstar`. -/
  mu_pos : 0 < μ
  /-- Rayleigh-quotient lower bound `μ ‖v‖² ≤ vᵀ ∇² L(θstar) v` for all `v`. -/
  rayleigh_ge : ∀ v : EuclideanSpace ℝ (Fin d),
    μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat L θstar *ᵥ v.ofLp)
  /-- Attainment of the minimum Rayleigh quotient `μ` on the unit sphere at `θstar`. -/
  rayleigh_attained : ∃ v : EuclideanSpace ℝ (Fin d),
    ‖v‖ = 1 ∧ v.ofLp ⬝ᵥ (Optimization.hessianMat L θstar *ᵥ v.ofLp) = μ

/-- Local multiplicative Hessian continuity: there is `R > 0` such that `∇² L` is everywhere
invertible and whenever `‖θ - θ'‖ ≤ R`, `‖∇² L(θ')⁻¹ ∇² L(θ)‖₂ ≤ 2` in the Euclidean operator
norm `Matrix.toEuclideanCLM`. -/
structure HasHessianMultLipschitz {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : Prop where
  /-- Strict positivity of the neighborhood radius `R`. -/
  R_pos : 0 < R
  /-- Invertibility of the Hessian matrix `∇² L(θ)` at every parameter `θ`. -/
  hessian_isUnit : ∀ θ : EuclideanSpace ℝ (Fin d), IsUnit (Optimization.hessianMat L θ)
  /-- Multiplicative Euclidean operator-norm bound `‖∇² L(θ')⁻¹ ∇² L(θ)‖₂ ≤ 2` on `R`-balls. -/
  mult_lipschitz : ∀ θ θ' : EuclideanSpace ℝ (Fin d),
    ‖θ - θ'‖ ≤ R →
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((Optimization.hessianMat L θ')⁻¹ * Optimization.hessianMat L θ)‖ ≤ 2

/-- Under `HasSophiaMinPD` and `HasHessianMultLipschitz`, `L` has positive-definite Hessian at
every `θ`. -/
theorem posDef_hessianMat_of_assumptions {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (θ : EuclideanSpace ℝ (Fin d)) : (Optimization.hessianMat L θ).PosDef := by
  have hpsd : (Optimization.hessianMat L θ).PosSemidef :=
    Optimization.posSemidef_hessianMat h1.contDiff h1.strictConvex.convexOn θ
  have hdet : (Optimization.hessianMat L θ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit θ)).ne_zero
  refine hpsd.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  have hnonneg : 0 ≤ hpsd.isHermitian.eigenvalues i := hpsd.eigenvalues_nonneg i
  have hne : hpsd.isHermitian.eigenvalues i ≠ 0 := by
    intro h0
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Under `HasSophiaMinPD`, `L` has positive-definite Hessian at the minimizer `θstar`. -/
theorem HasSophiaMinPD.posDef_at_min {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ) :
    (Optimization.hessianMat L θstar).PosDef := by
  have hsymm : (Optimization.hessianMat L θstar).IsHermitian :=
    Optimization.isHermitian_hessianMat (h1.contDiff.contDiffAt)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [star_trivial]
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (fun h ↦ hv (congrArg WithLp.ofLp h))
  have hle := h1.rayleigh_ge w
  have hpos : 0 < μ * ‖w‖ ^ 2 := mul_pos h1.mu_pos (sq_pos_of_pos hw)
  exact lt_of_lt_of_le hpos (by simpa [w] using hle)

/-- Under `HasSophiaMinPD`, `0 < d` (since a unit vector in `EuclideanSpace ℝ (Fin d)` exists). -/
theorem HasSophiaMinPD.dim_pos {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ) : 0 < d := by
  by_contra h0
  have hd : d = 0 := Nat.eq_zero_of_not_pos h0
  subst hd
  rcases h1.rayleigh_attained with ⟨v, hv, _⟩
  have hv0 : v = 0 := Subsingleton.elim v 0
  rw [hv0, norm_zero] at hv
  norm_num at hv

/-- Under `HasSophiaMinPD`, the gradient of `L` vanishes at `θstar` and uniquely at `θstar`. -/
theorem HasSophiaMinPD.gradient_eq_zero_iff {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h1 : HasSophiaMinPD L θstar μ)
    (θ : EuclideanSpace ℝ (Fin d)) : gradient L θ = 0 ↔ θ = θstar := by
  have hdiff : ∀ x, HasGradientAt L (gradient L x) x :=
    fun x ↦ (h1.contDiff.differentiable (by norm_num) x).hasGradientAt
  have hmin0 : gradient L θstar = 0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      h1.strictConvex.convexOn hdiff θstar).mp h1.isMin
  exact ⟨fun h ↦
    PaperLib.Optimization.FirstOrder.subsingleton_critical_of_strictConvexOn
      h1.strictConvex hdiff h hmin0,
    fun h ↦ h ▸ hmin0⟩

/-- Orthogonal eigendecomposition `A = Vᵀ * diagonal σ * V` with `V * Vᵀ = 1`
(rows of `V` are the orthonormal eigenvectors). -/
structure IsEigenDecomp {d : ℕ} (A V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ) : Prop where
  /-- Row-orthonormality `V * Vᵀ = 1` of the eigenvector matrix `V`. -/
  orth : V * Vᵀ = 1
  /-- Spectral factorization `A = Vᵀ * diagonal σ * V`. -/
  decomp : A = Vᵀ * Matrix.diagonal σ * V

/-- For finite square real matrices, `V * Vᵀ = 1` implies `Vᵀ * V = 1`. -/
theorem IsEigenDecomp.transpose_mul_self {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (h : IsEigenDecomp A V σ) : Vᵀ * V = 1 :=
  _root_.mul_eq_one_comm.mp h.orth

/-- Canonical orthogonal matrix `V` (`(hA.eigenvectorUnitary : Matrix _ _ _)ᵀ`) for a Hermitian
real matrix `A`. -/
def canonicalEigenMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ

/-- Canonical eigenvalues `σ` for a Hermitian real matrix `A`. -/
def canonicalEigenVals {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Fin d → ℝ :=
  hA.eigenvalues

/-- Every Hermitian real matrix admits `IsEigenDecomp` via `canonicalEigenMat` and
`canonicalEigenVals`. -/
theorem isEigenDecomp_canonical {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    IsEigenDecomp A (canonicalEigenMat A hA) (canonicalEigenVals A hA) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, U,
      hstar] using hs
  refine ⟨?_, ?_⟩
  · simpa [canonicalEigenMat, Matrix.transpose_transpose] using hUU
  · simpa [canonicalEigenMat, canonicalEigenVals, Matrix.transpose_transpose] using hspec

/-- For positive-definite `A`, every eigenvalue in any `IsEigenDecomp A V σ` is strictly
positive. -/
theorem IsEigenDecomp.eigenval_pos {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hdec : IsEigenDecomp A V σ) (hA : A.PosDef) (i : Fin d) : 0 < σ i := by
  let e : Fin d → ℝ := Pi.single i 1
  let v : Fin d → ℝ := Vᵀ *ᵥ e
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : V *ᵥ v = V *ᵥ 0 := congrArg (V *ᵥ ·) hv0
    rw [show v = Vᵀ *ᵥ e from rfl, Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have hi := congrFun h1 i
    simp [e] at hi
  have hquad : v ⬝ᵥ (A *ᵥ v) = σ i := by
    have hVtv : V *ᵥ v = e := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec]
    calc
      v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Vᵀ * Matrix.diagonal σ * V) *ᵥ v) := by rw [← hdec.decomp]
      _ = v ⬝ᵥ (Vᵀ *ᵥ (Matrix.diagonal σ *ᵥ (V *ᵥ v))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (V *ᵥ v) ⬝ᵥ (Matrix.diagonal σ *ᵥ (V *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = e ⬝ᵥ (Matrix.diagonal σ *ᵥ e) := by rw [hVtv]
      _ = σ i := by simp [e]
  rw [← hquad]
  simpa [star_trivial] using hA.dotProduct_mulVec_pos hv_ne

/-- Deterministic full-Hessian clipped Newton step:
`θ - η Vᵀ clip(V (∇² L(θ))⁻¹ ∇ L(θ), ρ)`. -/
def sophiaNewtonStep {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ - η • WithLp.toLp 2
    (Vᵀ *ᵥ (clipVec (WithLp.toLp 2 (V *ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ
      (gradient L θ).ofLp))) ρ).ofLp)

/-- Definitional unfolding of `sophiaNewtonStep`. -/
theorem sophiaNewtonStep_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    sophiaNewtonStep L η ρ V θ =
      θ - η • WithLp.toLp 2 (Vᵀ *ᵥ (clipVec (WithLp.toLp 2
        (V *ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ (gradient L θ).ofLp))) ρ).ofLp) := rfl

/-- Trajectory predicate for eigenspace-clipped Newton updates: at every step `t`, `θ (t + 1)`
equals `sophiaNewtonStep L η ρ V_t (θ t)` for some orthogonal eigendecomposition `(V_t, σ_t)`
of `∇² L(θ t)`. -/
def IsSophiaConvexTrajectory {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℕ, ∃ (V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
    IsEigenDecomp (Optimization.hessianMat L (θ t)) V σ ∧
      θ (t + 1) = sophiaNewtonStep L η ρ V (θ t)

/-- Definitional unfolding of `IsSophiaConvexTrajectory`. -/
theorem isSophiaConvexTrajectory_iff {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSophiaConvexTrajectory L η ρ θ ↔
      ∀ t : ℕ, ∃ (V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
        IsEigenDecomp (Optimization.hessianMat L (θ t)) V σ ∧
          θ (t + 1) = sophiaNewtonStep L η ρ V (θ t) := Iff.rfl

/-- Canonical clipped Newton trajectory built from `canonicalEigenMat`, proving non-vacuity of
`IsSophiaConvexTrajectory` for every `C²` function `L` and initial point `θ₀`. -/
def canonicalSophiaTrajectory {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
      let θt := canonicalSophiaTrajectory L η ρ θ₀ t
      let H := Optimization.hessianMat L θt
      let V := if hH : H.IsHermitian then canonicalEigenMat H hH else 1
      sophiaNewtonStep L η ρ V θt

/-- Every `C²` function `L` and initial iterate `θ₀` admits a trajectory satisfying
`IsSophiaConvexTrajectory`. -/
theorem exists_sophiaConvexTrajectory {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : ContDiff ℝ 2 L) (η ρ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ θ : ℕ → EuclideanSpace ℝ (Fin d), θ 0 = θ₀ ∧ IsSophiaConvexTrajectory L η ρ θ := by
  refine ⟨canonicalSophiaTrajectory L η ρ θ₀, rfl, fun t ↦ ?_⟩
  set θt := canonicalSophiaTrajectory L η ρ θ₀ t
  have hH : (Optimization.hessianMat L θt).IsHermitian :=
    Optimization.isHermitian_hessianMat (hL.contDiffAt)
  refine ⟨canonicalEigenMat (Optimization.hessianMat L θt) hH,
    canonicalEigenVals (Optimization.hessianMat L θt) hH,
    isEigenDecomp_canonical hH, ?_⟩
  dsimp [canonicalSophiaTrajectory]
  split_ifs with h'
  · rfl
  · exact absurd hH h'

/-- One-step clipped Newton decrement `∑ i, min (ρ |v_iᵀ ∇ L(θ)|, σ_i⁻¹ |v_iᵀ ∇ L(θ)|²)`. -/
def sophiaDecrement {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (ρ : ℝ) : ℝ :=
  ∑ i : Fin d,
    min (ρ * |(V *ᵥ (gradient L θ).ofLp) i|)
      ((σ i)⁻¹ * |(V *ᵥ (gradient L θ).ofLp) i| ^ 2)

/-- Definitional unfolding of `sophiaDecrement`. -/
theorem sophiaDecrement_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (ρ : ℝ) :
    sophiaDecrement L θ V σ ρ =
      ∑ i : Fin d,
        min (ρ * |(V *ᵥ (gradient L θ).ofLp) i|)
          ((σ i)⁻¹ * |(V *ᵥ (gradient L θ).ofLp) i| ^ 2) := rfl

end TheoreticalAssumptions

end Papers.arxiv_2305_14342
