module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Celentano, Alba Lia Masiello,
   Gloria Paoli, "A remark on solutions to semilinear equations with Robin boundary conditions",
   arXiv:2304.00806v2, https://arxiv.org/abs/2304.00806v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MovingPlanes.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PDE.MovingPlanes.BallSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Semilinear Dirichlet and Robin Boundary Value Problems on Euclidean Balls

This module defines the semilinear elliptic Dirichlet and Robin boundary value problems on
origin-centered balls `Metric.ball 0 R ⊂ EuclideanSpace ℝ (Fin n)` and symmetric intervals
`Set.Ioo (-R) R ⊂ ℝ`, the Gidas–Ni–Nirenberg nonlinearity decomposition `f = f₁ + f₂` (`f₁` locally
Lipschitz, `f₂` monotone), and the explicit symmetry-breaking family `counterexampleFn` and
`counterexampleRHS` from Celentano, Masiello, and Paoli (`arXiv:2304.00806v2`). It also deduces the
paper's statement of the Gidas–Ni–Nirenberg Dirichlet symmetry theorem
(`gidas_ni_nirenberg_dirichlet_ball`).

## Main declarations

* `Papers.arxiv_2304_00806.IsGNNNonlinearity`: decomposition `f = f₁ + f₂` with `f₁` locally
  Lipschitz and `f₂` monotone.
* `Papers.arxiv_2304_00806.IsSemilinearDirichletBallSol`: positive `C²` solution of `-Δ u = f(u)`
  in `Metric.ball 0 R` with `u = 0` on `Metric.sphere 0 R`.
* `Papers.arxiv_2304_00806.IsSemilinearRobinBallSol`: `C²` solution of `-Δ u = f(u)` in
  `Metric.ball 0 R` with Robin boundary condition `∂u/∂ν + β u = 0` on `Metric.sphere 0 R`.
* `Papers.arxiv_2304_00806.IsSemilinearRobinIntervalSol`: `C²` solution of `-u'' = f(u)` in
  `Set.Ioo (-R) R` with Robin boundary conditions at `±R`.
* `Papers.arxiv_2304_00806.counterexampleFn` and `Papers.arxiv_2304_00806.counterexampleRHS`:
  explicit non-radial family `(‖x - x₀‖² + R² - ‖x₀‖²)^(-β R)` and its nonlinear right-hand side.
* `Papers.arxiv_2304_00806.gidas_ni_nirenberg_dirichlet_ball`: Theorem 1.1.

## Source correspondence

* `main.tex`:
  * Equation (1) and Theorem 1.1:
    `IsSemilinearDirichletBallSol`, `IsGNNNonlinearity`, `gidas_ni_nirenberg_dirichlet_ball`.
  * Equation (2): `IsSemilinearRobinBallSol`.
  * Theorem 2.1 problem statement: `IsSemilinearRobinIntervalSol`.
  * Theorem 3.1 and Equations (7)–(8), (13):
    `counterexampleAlphaSq`, `counterexampleC1`, `counterexampleC2`, `counterexampleC3`,
    `counterexampleRHS`, `counterexampleFn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00806

open InnerProductSpace Laplacian Metric PaperLib Set TauCeti

/-- A nonlinearity `f : ℝ → ℝ` satisfies the Gidas–Ni–Nirenberg structural condition if it splits
as `f = f₁ + f₂` with `f₁` locally Lipschitz on `ℝ` and `f₂` monotonically non-decreasing. -/
def IsGNNNonlinearity (f : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ, LocallyLipschitz f₁ ∧ Monotone f₂ ∧ ∀ t : ℝ, f t = f₁ t + f₂ t

/-- Unfolding identity for `IsGNNNonlinearity`. -/
theorem isGNNNonlinearity_def (f : ℝ → ℝ) :
    IsGNNNonlinearity f =
      (∃ f₁ f₂ : ℝ → ℝ, LocallyLipschitz f₁ ∧ Monotone f₂ ∧ ∀ t : ℝ, f t = f₁ t + f₂ t) := by
  rfl

@[simp, grind =]
theorem isGNNNonlinearity_iff {f : ℝ → ℝ} :
    IsGNNNonlinearity f ↔
      ∃ f₁ f₂ : ℝ → ℝ, LocallyLipschitz f₁ ∧ Monotone f₂ ∧ ∀ t : ℝ, f t = f₁ t + f₂ t :=
  Iff.rfl

/-- Every locally Lipschitz function satisfies `IsGNNNonlinearity` with `f₂ = 0`. -/
theorem IsGNNNonlinearity.of_locallyLipschitz {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    IsGNNNonlinearity f :=
  ⟨f, 0, hf, monotone_const, fun t ↦ by simp⟩

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a positive classical solution to the
semilinear Dirichlet problem `-Δ u = f(u)` in `Metric.ball 0 R`, `u = 0` on `Metric.sphere 0 R`. -/
def IsSemilinearDirichletBallSol (n : ℕ) (R : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
    (∀ x ∈ Metric.ball 0 R, 0 < u x) ∧
    (∀ x ∈ Metric.sphere 0 R, u x = 0) ∧
    (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x))

/-- Unfolding identity for `IsSemilinearDirichletBallSol`. -/
theorem isSemilinearDirichletBallSol_def (n : ℕ) (R : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSemilinearDirichletBallSol n R f u =
      (ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.ball 0 R, 0 < u x) ∧
        (∀ x ∈ Metric.sphere 0 R, u x = 0) ∧
        (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x))) := by
  rfl

@[simp, grind =]
theorem isSemilinearDirichletBallSol_iff {n : ℕ} {R : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSemilinearDirichletBallSol n R f u ↔
      ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.ball 0 R, 0 < u x) ∧
        (∀ x ∈ Metric.sphere 0 R, u x = 0) ∧
        (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x)) :=
  Iff.rfl

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a classical solution to the semilinear Robin
problem `-Δ u = f(u)` in `Metric.ball 0 R`, `∂u/∂ν + β u = 0` on `Metric.sphere 0 R`, where
`ν(x) = R⁻¹ • x` is the outward unit normal. -/
def IsSemilinearRobinBallSol (n : ℕ) (R β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
    (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x)) ∧
    (∀ x ∈ Metric.sphere 0 R,
      fderivWithin ℝ u (Metric.closedBall 0 R) x (R⁻¹ • x) + β * u x = 0)

/-- Unfolding identity for `IsSemilinearRobinBallSol`. -/
theorem isSemilinearRobinBallSol_def (n : ℕ) (R β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSemilinearRobinBallSol n R β f u =
      (ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x)) ∧
        (∀ x ∈ Metric.sphere 0 R,
          fderivWithin ℝ u (Metric.closedBall 0 R) x (R⁻¹ • x) + β * u x = 0)) := by
  rfl

@[simp, grind =]
theorem isSemilinearRobinBallSol_iff {n : ℕ} {R β : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSemilinearRobinBallSol n R β f u ↔
      ContDiffOn ℝ 2 u (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.ball 0 R, -Δ u x = f (u x)) ∧
        (∀ x ∈ Metric.sphere 0 R,
          fderivWithin ℝ u (Metric.closedBall 0 R) x (R⁻¹ • x) + β * u x = 0) :=
  Iff.rfl

/-- A function `u : ℝ → ℝ` is a classical solution to the one-dimensional semilinear Robin
problem `-u'' = f(u)` in `Set.Ioo (-R) R`, `∂u/∂ν(±R) + β u(±R) = 0` at `x = ±R`. -/
def IsSemilinearRobinIntervalSol (R β : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc (-R) R) ∧
    (∀ x ∈ Set.Ioo (-R) R, -deriv (deriv u) x = f (u x)) ∧
    derivWithin u (Set.Icc (-R) R) R + β * u R = 0 ∧
    -derivWithin u (Set.Icc (-R) R) (-R) + β * u (-R) = 0

/-- Unfolding identity for `IsSemilinearRobinIntervalSol`. -/
theorem isSemilinearRobinIntervalSol_def (R β : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) :
    IsSemilinearRobinIntervalSol R β f u =
      (ContDiffOn ℝ 2 u (Set.Icc (-R) R) ∧
        (∀ x ∈ Set.Ioo (-R) R, -deriv (deriv u) x = f (u x)) ∧
        derivWithin u (Set.Icc (-R) R) R + β * u R = 0 ∧
        -derivWithin u (Set.Icc (-R) R) (-R) + β * u (-R) = 0) := by
  rfl

@[simp, grind =]
theorem isSemilinearRobinIntervalSol_iff {R β : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ} :
    IsSemilinearRobinIntervalSol R β f u ↔
      ContDiffOn ℝ 2 u (Set.Icc (-R) R) ∧
        (∀ x ∈ Set.Ioo (-R) R, -deriv (deriv u) x = f (u x)) ∧
        derivWithin u (Set.Icc (-R) R) R + β * u R = 0 ∧
        -derivWithin u (Set.Icc (-R) R) (-R) + β * u (-R) = 0 :=
  Iff.rfl

/-- The squared parameter `α² := R² - ‖x₀‖²` for an offset point `x₀ ∈ Metric.ball 0 R`. -/
def counterexampleAlphaSq (n : ℕ) (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  R ^ 2 - ‖x₀‖ ^ 2

/-- Unfolding identity for `counterexampleAlphaSq`. -/
theorem counterexampleAlphaSq_def (n : ℕ) (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    counterexampleAlphaSq n R x₀ = R ^ 2 - ‖x₀‖ ^ 2 := by
  rfl

/-- The leading prefactor `c₁ := 2 β R` in the counterexample nonlinearity. -/
def counterexampleC1 (R β : ℝ) : ℝ :=
  2 * β * R

/-- Unfolding identity for `counterexampleC1`. -/
theorem counterexampleC1_def (R β : ℝ) : counterexampleC1 R β = 2 * β * R := by
  rfl

/-- The coefficient `c₂ := -2(β R + 1) + n` in the counterexample nonlinearity. -/
def counterexampleC2 (n : ℕ) (R β : ℝ) : ℝ :=
  -2 * (β * R + 1) + (n : ℝ)

/-- Unfolding identity for `counterexampleC2`. -/
theorem counterexampleC2_def (n : ℕ) (R β : ℝ) :
    counterexampleC2 n R β = -2 * (β * R + 1) + (n : ℝ) := by
  rfl

/-- The coefficient `c₃ := 2(β R + 1) α²` in the counterexample nonlinearity. -/
def counterexampleC3 (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * (β * R + 1) * counterexampleAlphaSq n R x₀

/-- Unfolding identity for `counterexampleC3`. -/
theorem counterexampleC3_def (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    counterexampleC3 n R β x₀ = 2 * (β * R + 1) * counterexampleAlphaSq n R x₀ := by
  rfl

/-- The nonlinear right-hand side `f(t) = c₁ t (c₂ t^(1/(β R)) + c₃ t^(2/(β R)))` for `t > 0`
(extended continuously by `0` for `t ≤ 0`). -/
def counterexampleRHS (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else counterexampleC1 R β * t *
    (counterexampleC2 n R β * t ^ (1 / (β * R)) +
      counterexampleC3 n R β x₀ * t ^ (2 / (β * R)))

/-- Unfolding identity for `counterexampleRHS`. -/
theorem counterexampleRHS_def (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    counterexampleRHS n R β x₀ t =
      if t ≤ 0 then 0
      else counterexampleC1 R β * t *
        (counterexampleC2 n R β * t ^ (1 / (β * R)) +
          counterexampleC3 n R β x₀ * t ^ (2 / (β * R))) := by
  rfl

/-- Evaluation formula for `counterexampleRHS` at positive values `0 < t`. -/
@[simp]
theorem counterexampleRHS_of_pos {n : ℕ} {R β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 < t) :
    counterexampleRHS n R β x₀ t =
      counterexampleC1 R β * t *
        (counterexampleC2 n R β * t ^ (1 / (β * R)) +
          counterexampleC3 n R β x₀ * t ^ (2 / (β * R))) := by
  simp [counterexampleRHS, not_le.mpr ht]

/-- Evaluation formula for `counterexampleRHS` at nonpositive values `t ≤ 0`. -/
@[simp]
theorem counterexampleRHS_of_nonpos {n : ℕ} {R β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ≤ 0) :
    counterexampleRHS n R β x₀ t = 0 := by
  simp [counterexampleRHS, ht]

/-- The explicit symmetry-breaking Robin solution
`φ(x) := (‖x - x₀‖² + R² - ‖x₀‖²)^(-β R)` on `EuclideanSpace ℝ (Fin n)`. -/
def counterexampleFn (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-(β * R))

/-- Unfolding identity for `counterexampleFn`. -/
theorem counterexampleFn_def (n : ℕ) (R β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    counterexampleFn n R β x₀ x = (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-(β * R)) := by
  rfl

/-- **Gidas–Ni–Nirenberg Dirichlet symmetry theorem (arbitrary center).** Let `n ≥ 1`,
`c : EuclideanSpace ℝ (Fin n)`, `R > 0`, and `f = f₁ + f₂` with `f₁` locally Lipschitz and `f₂`
non-decreasing. Every positive `C²` solution `u` to `-Δ u = f(u)` in `Metric.ball c R` with
`u = 0` on `Metric.sphere c R` is radially symmetric around `c` on `Metric.closedBall c R` and
satisfies `∂u/∂r(x) = fderiv ℝ u x (‖x - c‖⁻¹ • (x - c)) < 0` for every
`x ∈ Metric.ball c R \ {c}`. -/
theorem gidas_ni_nirenberg_dirichlet_ball_around {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : IsGNNNonlinearity f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f (u x)) :
    MovingPlanes.IsRadialAround c (Metric.closedBall c R) u ∧
      ∀ x ∈ Metric.ball c R, x ≠ c → fderiv ℝ u x (‖x - c‖⁻¹ • (x - c)) < 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hf
  have hu_pde' : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x) := fun x hx ↦ by
    rw [hu_pde x hx, hfeq]
  have hgnn := MovingPlanes.isRadialAround_and_fderiv_neg_of_laplacian_eq_add
    hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde'
  refine ⟨hgnn.1, fun x hx hxc ↦ ?_⟩
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  have hx_sub : x - c = ‖x - c‖ • (‖x - c‖⁻¹ • (x - c)) := by
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  have hd := hgnn.2.1 x hx hxc
  rw [hx_sub, map_smul, smul_eq_mul] at hd
  by_contra! hge
  have hmul := mul_nonneg hnorm_pos.le hge
  linarith

/-- **Gidas–Ni–Nirenberg Dirichlet symmetry theorem.** Let `n ≥ 1`, `R > 0`, and `f = f₁ + f₂`
with `f₁` locally Lipschitz and `f₂` non-decreasing. Every positive `C²` solution `u` to
`-Δ u = f(u)` in `Metric.ball 0 R` with `u = 0` on `Metric.sphere 0 R` is radially symmetric
around `0` on `Metric.closedBall 0 R` and satisfies
`∂u/∂r(x) = fderiv ℝ u x (‖x‖⁻¹ • x) < 0` for every `x ∈ Metric.ball 0 R \ {0}`. -/
theorem gidas_ni_nirenberg_dirichlet_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : IsGNNNonlinearity f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsSemilinearDirichletBallSol n R f u) :
    MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.closedBall 0 R) u ∧
      ∀ x ∈ Metric.ball 0 R, x ≠ 0 → fderiv ℝ u x (‖x‖⁻¹ • x) < 0 := by
  obtain ⟨hu_c2, hu_pos, hu_bdry, hu_pde⟩ := hu
  simpa using gidas_ni_nirenberg_dirichlet_ball_around hn 0 hR hf hu_c2 hu_pos hu_bdry hu_pde

end Papers.arxiv_2304_00806

end

end
