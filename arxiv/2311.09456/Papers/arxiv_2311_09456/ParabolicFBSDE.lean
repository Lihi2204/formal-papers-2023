module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_09456.EllipticOperators

/-!
# Coupled FBSDE Euler--Maruyama Schemes, FBSNN, and Diffusion Monte Carlo Semigroup Losses

This module completes the formalization of the Section 2 review of stochastic differential equation
(SDE) based deep neural network methods in `arXiv:2311.09456v2`
(`DeepMartDirichlet.tex`, lines 197--275):

1. **DeepBSDE coupled Euler--Maruyama scheme**: forward state step `deepBSDEStepX`, backward value
   step `deepBSDEStepY`, recursive path evolution `deepBSDEPath`, and exact gradient-ansatz step
   consistency with `fbsdeGradientProcess`.
2. **Forward-Backward Stochastic Neural Networks (FBSNN)**: coupled discrete Markov chain one
   `(fbsnnStepX, fbsnnStepY, fbsnnGradZ)` and `fbsnnChainOne`, direct neural-network evaluation
   Markov chain two `fbsnnChainTwo`, and the expected trajectory-plus-terminal loss `fbsnnLoss`
   with nonnegativity, exact zero-loss characterization, and vanishing on consistent solutions.
3. **Diffusion Monte Carlo (DMC) semigroup eigensolver**: pure-diffusion forward step `dmcStepX`
   and path `dmcPathX`, backward-parabolic value step `dmcStepU` and path `dmcPathU`, and the
   semigroup fixed-point loss `dmcSemigroupLoss` with nonnegativity and almost-sure zero-loss
   characterization.

## Main declarations

* `Papers.arxiv_2311_09456.deepBSDEStepX`,
  `Papers.arxiv_2311_09456.deepBSDEStepY`,
  `Papers.arxiv_2311_09456.deepBSDEPath`.
* `Papers.arxiv_2311_09456.fbsnnChainOne`,
  `Papers.arxiv_2311_09456.fbsnnChainTwo`,
  `Papers.arxiv_2311_09456.fbsnnPathObjective`,
  `Papers.arxiv_2311_09456.fbsnnLoss`,
  `Papers.arxiv_2311_09456.fbsnnLoss_nonneg`,
  `Papers.arxiv_2311_09456.fbsnnLoss_eq_zero_iff`.
* `Papers.arxiv_2311_09456.dmcStepX`,
  `Papers.arxiv_2311_09456.dmcPathX`,
  `Papers.arxiv_2311_09456.dmcStepU`,
  `Papers.arxiv_2311_09456.dmcPathU`,
  `Papers.arxiv_2311_09456.dmcSemigroupLoss`,
  `Papers.arxiv_2311_09456.dmcSemigroupLoss_nonneg`,
  `Papers.arxiv_2311_09456.dmcSemigroupLoss_eq_zero_iff`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 2, DeepBSDE Euler--Maruyama scheme (`\label{eq-Xn}`, lines 198--218):
  `deepBSDEStepX`, `deepBSDEStepY`, `deepBSDEPath`.
* Section 2, FBSNN Markov chains one & two and loss functional (lines 221--241):
  `fbsnnChainOne`, `fbsnnChainTwo`, `fbsnnPathObjective`, `fbsnnLoss`, `fbsnnLoss_nonneg`,
  `fbsnnLoss_eq_zero_iff`.
* Section 2, Diffusion Monte Carlo semigroup eigensolver SDE evolution and `Loss_{semigroup}`
  (lines 264--274): `dmcStepX`, `dmcPathX`, `dmcStepU`, `dmcPathU`, `dmcSemigroupLoss`,
  `dmcSemigroupLoss_nonneg`, `dmcSemigroupLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09456

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. DeepBSDE Coupled Euler--Maruyama Scheme -/

section DeepBSDE

variable {d : ℕ}

/-- Coupled Euler--Maruyama forward state step
$X_{n+1} = X_n + \Delta t_n\,\mu(t_n, X_n, Y_n, Z_n) + \sigma(t_n, X_n, Y_n)\,\Delta B_n$
on $\mathbb{R}^d$. -/
def deepBSDEStepX
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin d)) (Y : ℝ) (Z : EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X + Δt • μ t X Y Z + WithLp.toLp 2 (Matrix.mulVec (σ t X Y) ΔB.ofLp)

/-- Definitional unfolding of `deepBSDEStepX`. -/
theorem deepBSDEStepX_def
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin d)) (Y : ℝ) (Z : EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) :
    deepBSDEStepX μ σ t X Y Z Δt ΔB =
      X + Δt • μ t X Y Z + WithLp.toLp 2 (Matrix.mulVec (σ t X Y) ΔB.ofLp) := rfl

/-- Coordinatewise evaluation of `deepBSDEStepX`. -/
@[simp, grind =]
theorem deepBSDEStepX_apply
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin d)) (Y : ℝ) (Z : EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deepBSDEStepX μ σ t X Y Z Δt ΔB i =
      X i + Δt * μ t X Y Z i + ∑ j : Fin d, σ t X Y i j * ΔB j := by
  simp [deepBSDEStepX, Matrix.mulVec, dotProduct]

/-- Coupled Euler--Maruyama backward value step
$Y_{n+1} = Y_n + \Delta t_n\,\phi(t_n, X_n, Y_n, Z_n) +
\langle Z_n, \sigma(t_n, X_n, Y_n)\,\Delta B_n \rangle$. -/
noncomputable def deepBSDEStepY
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin d)) (Y : ℝ) (Z : EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Y + Δt * ϕ t X Y Z + ⟪Z, WithLp.toLp 2 (Matrix.mulVec (σ t X Y) ΔB.ofLp)⟫_ℝ

/-- Definitional unfolding of `deepBSDEStepY`. -/
@[simp, grind =]
theorem deepBSDEStepY_apply
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (X : EuclideanSpace ℝ (Fin d)) (Y : ℝ) (Z : EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) :
    deepBSDEStepY ϕ σ t X Y Z Δt ΔB =
      Y + Δt * ϕ t X Y Z + ⟪Z, WithLp.toLp 2 (Matrix.mulVec (σ t X Y) ΔB.ofLp)⟫_ℝ := rfl

/-- Recursive coupled DeepBSDE Euler--Maruyama trajectory $(X_n, Y_n)$ driven by a sequence of
gradient network approximations `Z_net n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def deepBSDEPath
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Z_net : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x₀, y₀)
  | n + 1 =>
      let p := deepBSDEPath μ σ ϕ Z_net tGrid Δt ΔB x₀ y₀ n
      let z := Z_net n p.1
      (deepBSDEStepX μ σ (tGrid n) p.1 p.2 z (Δt n) (ΔB n),
       deepBSDEStepY ϕ σ (tGrid n) p.1 p.2 z (Δt n) (ΔB n))

/-- Initial state `(x₀, y₀)` of `deepBSDEPath`. -/
@[simp, grind =]
theorem deepBSDEPath_zero
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Z_net : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : ℝ) :
    deepBSDEPath μ σ ϕ Z_net tGrid Δt ΔB x₀ y₀ 0 = (x₀, y₀) := rfl

/-- One-step recurrence of `deepBSDEPath`. -/
@[simp, grind =]
theorem deepBSDEPath_succ
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Z_net : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : ℝ) (n : ℕ) :
    deepBSDEPath μ σ ϕ Z_net tGrid Δt ΔB x₀ y₀ (n + 1) =
      let p := deepBSDEPath μ σ ϕ Z_net tGrid Δt ΔB x₀ y₀ n
      let z := Z_net n p.1
      (deepBSDEStepX μ σ (tGrid n) p.1 p.2 z (Δt n) (ΔB n),
       deepBSDEStepY ϕ σ (tGrid n) p.1 p.2 z (Δt n) (ΔB n)) := rfl

end DeepBSDE

/-! ### 2. Forward-Backward Stochastic Neural Networks (FBSNN) -/

section FBSNN

variable {d : ℕ}

/-- FBSNN Markov chain one: starting from $X_0 = x_0$, $Y_0 = u(t_0, x_0)$, and
$Z_0 = \nabla u(t_0, x_0)$, evolves $(X_{n+1}, Y_{n+1})$ by the coupled Euler--Maruyama equations
and updates $Z_{n+1} = \nabla u(t_{n+1}, X_{n+1})$. -/
noncomputable def fbsnnChainOne
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, u (tGrid 0) x₀, gradient (u (tGrid 0)) x₀)
  | n + 1 =>
      let q := fbsnnChainOne μ σ ϕ u tGrid Δt ΔB x₀ n
      let xNext := deepBSDEStepX μ σ (tGrid n) q.1 q.2.1 q.2.2 (Δt n) (ΔB n)
      let yNext := deepBSDEStepY ϕ σ (tGrid n) q.1 q.2.1 q.2.2 (Δt n) (ΔB n)
      (xNext, yNext, gradient (u (tGrid (n + 1))) xNext)

/-- Initial triple `(x₀, u (tGrid 0) x₀, gradient (u (tGrid 0)) x₀)` of `fbsnnChainOne`. -/
@[simp, grind =]
theorem fbsnnChainOne_zero
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fbsnnChainOne μ σ ϕ u tGrid Δt ΔB x₀ 0 =
      (x₀, u (tGrid 0) x₀, gradient (u (tGrid 0)) x₀) := rfl

/-- One-step recurrence of `fbsnnChainOne`. -/
@[simp, grind =]
theorem fbsnnChainOne_succ
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (tGrid Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fbsnnChainOne μ σ ϕ u tGrid Δt ΔB x₀ (n + 1) =
      let q := fbsnnChainOne μ σ ϕ u tGrid Δt ΔB x₀ n
      let xNext := deepBSDEStepX μ σ (tGrid n) q.1 q.2.1 q.2.2 (Δt n) (ΔB n)
      let yNext := deepBSDEStepY ϕ σ (tGrid n) q.1 q.2.1 q.2.2 (Δt n) (ΔB n)
      (xNext, yNext, gradient (u (tGrid (n + 1))) xNext) := rfl

/-- FBSNN Markov chain two $Y^\star_n = u(t_n, X_n)$ evaluating the candidate solution directly
along the state trajectory. -/
def fbsnnChainTwo (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (tGrid : ℕ → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  u (tGrid n) (X n)

/-- Pointwise evaluation of `fbsnnChainTwo`. -/
@[simp, grind =]
theorem fbsnnChainTwo_apply (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (tGrid : ℕ → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fbsnnChainTwo u tGrid X n = u (tGrid n) (X n) := rfl

/-- Pathwise FBSNN mismatch and terminal objective:
$$\frac{1}{N} \sum_{n=1}^N |Y_n - Y^\star_n|^2 +
\frac{1}{50} |Y^\star_N - g(X_N)|^2 + \frac{1}{50} \|Z_N - \nabla g(X_N)\|^2,$$
matching the $0.02 = \frac{1}{50}$ terminal value and gradient penalty weights. -/
noncomputable def fbsnnPathObjective {N : ℕ}
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : ℕ → ℝ)
    (Z_N : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (Y (k + 1) - Y_star (k + 1)) ^ 2) +
    (1 / 50 : ℝ) * (Y_star N - g (X N)) ^ 2 +
    (1 / 50 : ℝ) * ‖Z_N - gradient g (X N)‖ ^ 2

/-- Definitional unfolding of `fbsnnPathObjective`. -/
theorem fbsnnPathObjective_def {N : ℕ}
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : ℕ → ℝ)
    (Z_N : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    fbsnnPathObjective (N := N) X Y Y_star Z_N g =
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (Y (k + 1) - Y_star (k + 1)) ^ 2) +
        (1 / 50 : ℝ) * (Y_star N - g (X N)) ^ 2 +
        (1 / 50 : ℝ) * ‖Z_N - gradient g (X N)‖ ^ 2 := rfl

/-- Pathwise nonnegativity of `fbsnnPathObjective`. -/
theorem fbsnnPathObjective_nonneg {N : ℕ}
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : ℕ → ℝ)
    (Z_N : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fbsnnPathObjective (N := N) X Y Y_star Z_N g := by
  rw [fbsnnPathObjective_def]
  refine add_nonneg (add_nonneg ?_ (mul_nonneg (by norm_num) (sq_nonneg _)))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero characterization of `fbsnnPathObjective` when $N > 0$: vanishes if and only if
$Y_{k+1} = Y^\star_{k+1}$ for all $k < N$, $Y^\star_N = g(X_N)$, and $Z_N = \nabla g(X_N)$. -/
theorem fbsnnPathObjective_eq_zero_iff {N : ℕ} (hN : 0 < N)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : ℕ → ℝ)
    (Z_N : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    fbsnnPathObjective (N := N) X Y Y_star Z_N g = 0 ↔
      (∀ k < N, Y (k + 1) = Y_star (k + 1)) ∧
        Y_star N = g (X N) ∧ Z_N = gradient g (X N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (Y (k + 1) - Y_star (k + 1)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ (1 / 50 : ℝ) * (Y_star N - g (X N)) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h3_nn : 0 ≤ (1 / 50 : ℝ) * ‖Z_N - gradient g (X N)‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [fbsnnPathObjective_def, add_eq_zero_iff_of_nonneg (add_nonneg h1_nn h2_nn) h3_nn,
    add_eq_zero_iff_of_nonneg h1_nn h2_nn, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    mul_eq_zero, or_iff_right (by norm_num : (1 / 50 : ℝ) ≠ 0), sq_eq_zero_iff, sub_eq_zero,
    mul_eq_zero, or_iff_right (by norm_num : (1 / 50 : ℝ) ≠ 0), sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, and_assoc]
  refine and_congr_left' ⟨fun h k hk ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    (h k (Finset.mem_range.mpr hk))), fun h k hk ↦ ?_⟩
  rw [h k (Finset.mem_range.mp hk), sub_self, sq, mul_zero]

/-- Expected Forward-Backward Stochastic Neural Network loss:
$$\mathbb{E}\Bigl[\frac{1}{N} \sum_{n=1}^N |Y_n - Y^\star_n|^2 +
0.02\,|Y^\star_N - g(X_N)|^2 + 0.02\,\|Z_N - \nabla g(X_N)\|^2\Bigr].$$ -/
noncomputable def fbsnnLoss {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (N : ℕ)
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : Ω → ℕ → ℝ)
    (Z_N : Ω → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ω, fbsnnPathObjective (N := N) (X ω) (Y ω) (Y_star ω) (Z_N ω) g ∂ℙ

/-- Definitional unfolding of `fbsnnLoss`. -/
theorem fbsnnLoss_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (N : ℕ)
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : Ω → ℕ → ℝ)
    (Z_N : Ω → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    fbsnnLoss ℙ N X Y Y_star Z_N g =
      ∫ ω, fbsnnPathObjective (N := N) (X ω) (Y ω) (Y_star ω) (Z_N ω) g ∂ℙ := rfl

/-- Nonnegativity of `fbsnnLoss`. -/
theorem fbsnnLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (N : ℕ)
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : Ω → ℕ → ℝ)
    (Z_N : Ω → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fbsnnLoss ℙ N X Y Y_star Z_N g :=
  integral_nonneg fun ω ↦ fbsnnPathObjective_nonneg (X ω) (Y ω) (Y_star ω) (Z_N ω) g

/-- Under integrability of `fbsnnPathObjective` and $N > 0$, `fbsnnLoss` vanishes if and only if
almost surely $Y_n = Y^\star_n$ for all $1 \le n \le N$, $Y^\star_N = g(X_N)$, and
$Z_N = \nabla g(X_N)$. -/
theorem fbsnnLoss_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {N : ℕ}
    (hN : 0 < N) (X : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (Y Y_star : Ω → ℕ → ℝ)
    (Z_N : Ω → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint : Integrable
      (fun ω ↦ fbsnnPathObjective (N := N) (X ω) (Y ω) (Y_star ω) (Z_N ω) g) ℙ) :
    fbsnnLoss ℙ N X Y Y_star Z_N g = 0 ↔
      ∀ᵐ ω ∂ℙ, (∀ k < N, Y ω (k + 1) = Y_star ω (k + 1)) ∧
        Y_star ω N = g (X ω N) ∧ Z_N ω = gradient g (X ω N) := by
  rw [fbsnnLoss_def, integral_eq_zero_iff_of_nonneg
    (fun ω ↦ fbsnnPathObjective_nonneg (X ω) (Y ω) (Y_star ω) (Z_N ω) g) hint]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ (fbsnnPathObjective_eq_zero_iff hN _ _ _ _ _).mp hω,
    fun h ↦ h.mono fun ω hω ↦ (fbsnnPathObjective_eq_zero_iff hN _ _ _ _ _).mpr hω⟩

end FBSNN

/-! ### 3. Diffusion Monte Carlo (DMC) Semigroup Eigensolver -/

section DiffusionMonteCarlo

variable {d : ℕ}

/-- Diffusion Monte Carlo forward state step $X_{n+1} = X_n + \sigma(X_n)\,\Delta B_n$ without
drift. -/
def dmcStepX (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X ΔB : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X + WithLp.toLp 2 (Matrix.mulVec (σ X) ΔB.ofLp)

/-- Coordinatewise evaluation of `dmcStepX`. -/
@[simp, grind =]
theorem dmcStepX_apply (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X ΔB : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmcStepX σ X ΔB i = X i + ∑ j : Fin d, σ X i j * ΔB j := by
  simp [dmcStepX, Matrix.mulVec, dotProduct]

/-- Recursive Diffusion Monte Carlo state trajectory $X_n$ starting from $x_0$. -/
def dmcPathX (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => dmcStepX σ (dmcPathX σ ΔB x₀ n) (ΔB n)

/-- Initial state of `dmcPathX`. -/
@[simp, grind =]
theorem dmcPathX_zero (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    dmcPathX σ ΔB x₀ 0 = x₀ := rfl

/-- One-step recurrence of `dmcPathX`. -/
@[simp, grind =]
theorem dmcPathX_succ (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    dmcPathX σ ΔB x₀ (n + 1) = dmcStepX σ (dmcPathX σ ΔB x₀ n) (ΔB n) := rfl

/-- Diffusion Monte Carlo backward-parabolic value step:
$u_{n+1} = u_n + (\lambda \Psi(X_n) - \langle \mu(X_n), \nabla \Psi(X_n) \rangle)\Delta t +
\langle \nabla \Psi(X_n), \Delta B_n \rangle$. -/
noncomputable def dmcStepU
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (u_n Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u_n + (lam * Ψ X - ⟪μ X, gradient Ψ X⟫_ℝ) * Δt + ⟪gradient Ψ X, ΔB⟫_ℝ

/-- Pointwise evaluation of `dmcStepU`. -/
@[simp, grind =]
theorem dmcStepU_apply
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (u_n Δt : ℝ) (ΔB : EuclideanSpace ℝ (Fin d)) :
    dmcStepU μ Ψ lam X u_n Δt ΔB =
      u_n + (lam * Ψ X - ⟪μ X, gradient Ψ X⟫_ℝ) * Δt + ⟪gradient Ψ X, ΔB⟫_ℝ := rfl

/-- Recursive Diffusion Monte Carlo value evolution $u_n$ initialized at $u_0 = \Psi(X_0)$. -/
noncomputable def dmcPathU
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam Δt : ℝ)
    (X ΔB : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => Ψ (X 0)
  | n + 1 => dmcStepU μ Ψ lam (X n) (dmcPathU μ Ψ lam Δt X ΔB n) Δt (ΔB n)

/-- Initial value $u_0 = \Psi(X_0)$ of `dmcPathU`. -/
@[simp, grind =]
theorem dmcPathU_zero
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam Δt : ℝ)
    (X ΔB : ℕ → EuclideanSpace ℝ (Fin d)) :
    dmcPathU μ Ψ lam Δt X ΔB 0 = Ψ (X 0) := rfl

/-- One-step recurrence of `dmcPathU`. -/
@[simp, grind =]
theorem dmcPathU_succ
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam Δt : ℝ)
    (X ΔB : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    dmcPathU μ Ψ lam Δt X ΔB (n + 1) =
      dmcStepU μ Ψ lam (X n) (dmcPathU μ Ψ lam Δt X ΔB n) Δt (ΔB n) := rfl

/-- Diffusion Monte Carlo semigroup loss
$\mathrm{Loss}_{\mathrm{semigroup}}(\theta, \lambda) =
\mathbb{E}[|u_N - \Psi(X_N)|^2]$. -/
noncomputable def dmcSemigroupLoss {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (u_N : Ω → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X_N : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (u_N ω - Ψ (X_N ω)) ^ 2 ∂ℙ

/-- Definitional unfolding of `dmcSemigroupLoss`. -/
theorem dmcSemigroupLoss_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (u_N : Ω → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X_N : Ω → EuclideanSpace ℝ (Fin d)) :
    dmcSemigroupLoss ℙ u_N Ψ X_N = ∫ ω, (u_N ω - Ψ (X_N ω)) ^ 2 ∂ℙ := rfl

/-- Nonnegativity of `dmcSemigroupLoss`. -/
theorem dmcSemigroupLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (u_N : Ω → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X_N : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ dmcSemigroupLoss ℙ u_N Ψ X_N :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under integrability of the squared semigroup residual, `dmcSemigroupLoss` vanishes if and only
if $u_N = \Psi(X_N)$ almost surely. -/
theorem dmcSemigroupLoss_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (u_N : Ω → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X_N : Ω → EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun ω ↦ (u_N ω - Ψ (X_N ω)) ^ 2) ℙ) :
    dmcSemigroupLoss ℙ u_N Ψ X_N = 0 ↔ u_N =ᵐ[ℙ] (fun ω ↦ Ψ (X_N ω)) := by
  rw [dmcSemigroupLoss_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω),
    fun h ↦ h.mono fun ω hω ↦ ?_⟩
  simp [hω]

/-- On any exact semigroup fixed point $u_N(\omega) = \Psi(X_N(\omega))$, `dmcSemigroupLoss`
equals zero. -/
theorem dmcSemigroupLoss_eq_zero_of_fixedPoint {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (X_N : Ω → EuclideanSpace ℝ (Fin d)) :
    dmcSemigroupLoss ℙ (fun ω ↦ Ψ (X_N ω)) Ψ X_N = 0 := by
  simp [dmcSemigroupLoss]

end DiffusionMonteCarlo

end Papers.arxiv_2311_09456

end
