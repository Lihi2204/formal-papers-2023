module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 23: Periodically Perturbed Double-Gyre Flow and Ulam Discretization

This module formalizes the periodically perturbed double-gyre flow from Example 23 of
`arXiv:2308.07663v1` (*Coherent set identification via direct low rank maximum likelihood
estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter Koltai) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stream function and Hamiltonian velocity field**: the spatial perturbation map $f(x, t)$,
   stream function $\psi(x, y, t) = A \sin(\pi f(x, t)) \sin(\pi y)$, Hamiltonian velocity field
   $(u, w) = (-\partial\psi/\partial y, \partial\psi/\partial x)$, partial derivatives
   $\partial u / \partial x$ and $\partial w / \partial y$, divergence-freeness
   $\partial u/\partial x + \partial w/\partial y = 0$, and instantaneous tangency of the
   velocity field to level sets of $\psi(\cdot, \cdot, t_0)$ (Figure 3).
2. **Domain boundary, monotonicity, separatrix, and temporal periodicity**: endpoint identities
   $f(0, t) = 0$ and $f(2, t) = 2$, invariance $f([0, 2], t) \subseteq [0, 2]$ for
   $|\delta| \le 1/2$, monotonicity and unique separatrix location $f(x, t) = 1$ for
   $|\delta| < 1/2$, tangential boundary conditions on $\partial([0, 2] \times [0, 1])$,
   unperturbed gyre centers $(1/2, 1/2)$ and $(3/2, 1/2)$ when $\delta = 0$, general
   $(2\pi / \omega)$-periodicity, and specialization to $A = 1/4$, $\delta = 1/4$, $\omega = 2\pi$
   (period $T = 1$, $t + 1$ and $t + 40$ periodicity).
3. **Uniform $64 \times 32 = 2048$ box discretization**: the $2048$ half-open square cells
   of side length $\rho = 1/32$ partitioning $[0, 2) \times [0, 1)$, and the total sample size
   $S = 204\,800$ from $100$ samples per box.

## Main declarations

- `Papers.arxiv_2308_07663.doubleGyreF`, `Papers.arxiv_2308_07663.doubleGyreFDerivX`,
  `Papers.arxiv_2308_07663.doubleGyrePsi`, `Papers.arxiv_2308_07663.doubleGyreVelX`,
  `Papers.arxiv_2308_07663.doubleGyreVelY`, `Papers.arxiv_2308_07663.doubleGyreVelXDerivX`,
  `Papers.arxiv_2308_07663.doubleGyreVelYDerivY`
- `Papers.arxiv_2308_07663.doubleGyre_divergence_free`,
  `Papers.arxiv_2308_07663.hasDerivAt_doubleGyrePsi_along_frozen_traj`
- `Papers.arxiv_2308_07663.doubleGyreF_mem_Icc`,
  `Papers.arxiv_2308_07663.monotoneOn_doubleGyreF`,
  `Papers.arxiv_2308_07663.strictMonoOn_doubleGyreF`,
  `Papers.arxiv_2308_07663.existsUnique_doubleGyreF_eq_one`,
  `Papers.arxiv_2308_07663.doubleGyre_boundary_tangency`,
  `Papers.arxiv_2308_07663.doubleGyre_unperturbed_gyre_centers`,
  `Papers.arxiv_2308_07663.doubleGyre_periodic`
- `Papers.arxiv_2308_07663.doubleGyreA`, `Papers.arxiv_2308_07663.doubleGyreDelta`,
  `Papers.arxiv_2308_07663.doubleGyreOmega`, `Papers.arxiv_2308_07663.doubleGyreRho`,
  `Papers.arxiv_2308_07663.doubleGyre_add_one`, `Papers.arxiv_2308_07663.doubleGyre_add_forty`
- `Papers.arxiv_2308_07663.doubleGyreBox`,
  `Papers.arxiv_2308_07663.card_doubleGyreBox_index`,
  `Papers.arxiv_2308_07663.pairwiseDisjoint_doubleGyreBox`,
  `Papers.arxiv_2308_07663.iUnion_doubleGyreBox_eq`,
  `Papers.arxiv_2308_07663.sampleSize_countMatrixOfSamples_doubleGyre`

## Source correspondence

- `\label{example:periodically_perturbed_double_gyre}`,
  `\label{fig:contour_DG}` (`bibliography.tex`, lines 1611–1743): all declarations in this
  module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07663

open Function

/-! ### 1. Stream function, Hamiltonian velocity field, and frozen-time tangency -/

section DoubleGyreField

/-- Spatial coordinate perturbation $f(x, t) = \delta \sin(\omega t) x^2 +
(1 - 2\delta \sin(\omega t)) x$ of the periodically perturbed double-gyre flow. -/
noncomputable def doubleGyreF (δ ω x t : ℝ) : ℝ :=
  δ * Real.sin (ω * t) * x ^ 2 + (1 - 2 * δ * Real.sin (ω * t)) * x

theorem doubleGyreF_def (δ ω x t : ℝ) :
    doubleGyreF δ ω x t =
      δ * Real.sin (ω * t) * x ^ 2 + (1 - 2 * δ * Real.sin (ω * t)) * x := by
  unfold doubleGyreF; rfl

/-- Spatial derivative $\partial_x f(x, t) = 2 \delta \sin(\omega t) x +
(1 - 2\delta \sin(\omega t))$ of `doubleGyreF`. -/
noncomputable def doubleGyreFDerivX (δ ω x t : ℝ) : ℝ :=
  2 * δ * Real.sin (ω * t) * x + (1 - 2 * δ * Real.sin (ω * t))

theorem doubleGyreFDerivX_def (δ ω x t : ℝ) :
    doubleGyreFDerivX δ ω x t =
      2 * δ * Real.sin (ω * t) * x + (1 - 2 * δ * Real.sin (ω * t)) := by
  unfold doubleGyreFDerivX; rfl

/-- Stream function $\psi(x, y, t) = A \sin(\pi f(x, t)) \sin(\pi y)$ of the double-gyre
flow. -/
noncomputable def doubleGyrePsi (A δ ω x y t : ℝ) : ℝ :=
  A * Real.sin (Real.pi * doubleGyreF δ ω x t) * Real.sin (Real.pi * y)

theorem doubleGyrePsi_def (A δ ω x y t : ℝ) :
    doubleGyrePsi A δ ω x y t =
      A * Real.sin (Real.pi * doubleGyreF δ ω x t) * Real.sin (Real.pi * y) := by
  unfold doubleGyrePsi; rfl

/-- Horizontal velocity component $u(x, y, t) = -\partial_y \psi(x, y, t) =
-\pi A \sin(\pi f(x, t)) \cos(\pi y)$. -/
noncomputable def doubleGyreVelX (A δ ω x y t : ℝ) : ℝ :=
  -Real.pi * A * Real.sin (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y)

theorem doubleGyreVelX_def (A δ ω x y t : ℝ) :
    doubleGyreVelX A δ ω x y t =
      -Real.pi * A * Real.sin (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y) := by
  unfold doubleGyreVelX; rfl

/-- Vertical velocity component $w(x, y, t) = \partial_x \psi(x, y, t) =
\pi A \cos(\pi f(x, t)) \sin(\pi y) \partial_x f(x, t)$. -/
noncomputable def doubleGyreVelY (A δ ω x y t : ℝ) : ℝ :=
  Real.pi * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.sin (Real.pi * y) *
    doubleGyreFDerivX δ ω x t

theorem doubleGyreVelY_def (A δ ω x y t : ℝ) :
    doubleGyreVelY A δ ω x y t =
      Real.pi * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.sin (Real.pi * y) *
        doubleGyreFDerivX δ ω x t := by
  unfold doubleGyreVelY; rfl

/-- Spatial $x$-derivative $\partial_x u(x, y, t)$ of the horizontal velocity component. -/
noncomputable def doubleGyreVelXDerivX (A δ ω x y t : ℝ) : ℝ :=
  -(Real.pi ^ 2) * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y) *
    doubleGyreFDerivX δ ω x t

theorem doubleGyreVelXDerivX_def (A δ ω x y t : ℝ) :
    doubleGyreVelXDerivX A δ ω x y t =
      -(Real.pi ^ 2) * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y) *
        doubleGyreFDerivX δ ω x t := by
  unfold doubleGyreVelXDerivX; rfl

/-- Spatial $y$-derivative $\partial_y w(x, y, t)$ of the vertical velocity component. -/
noncomputable def doubleGyreVelYDerivY (A δ ω x y t : ℝ) : ℝ :=
  Real.pi ^ 2 * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y) *
    doubleGyreFDerivX δ ω x t

theorem doubleGyreVelYDerivY_def (A δ ω x y t : ℝ) :
    doubleGyreVelYDerivY A δ ω x y t =
      Real.pi ^ 2 * A * Real.cos (Real.pi * doubleGyreF δ ω x t) * Real.cos (Real.pi * y) *
        doubleGyreFDerivX δ ω x t := by
  unfold doubleGyreVelYDerivY; rfl

/-- Exact spatial derivative of `doubleGyreF` with respect to $x$. -/
theorem hasDerivAt_doubleGyreF_x (δ ω x t : ℝ) :
    HasDerivAt (fun x' ↦ doubleGyreF δ ω x' t) (doubleGyreFDerivX δ ω x t) x := by
  simp_rw [doubleGyreF_def]
  have h1 : HasDerivAt (fun x' ↦ δ * Real.sin (ω * t) * x' ^ 2)
      (δ * Real.sin (ω * t) * (2 * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul _
  have h2 : HasDerivAt (fun x' ↦ (1 - 2 * δ * Real.sin (ω * t)) * x')
      ((1 - 2 * δ * Real.sin (ω * t)) * 1) x :=
    (hasDerivAt_id x).const_mul _
  convert h1.add h2 using 1
  rw [doubleGyreFDerivX_def]
  ring

/-- The partial derivative of the stream function $\psi$ with respect to $y$ equals
$-u(x, y, t)$. -/
theorem hasDerivAt_doubleGyrePsi_y (A δ ω x y t : ℝ) :
    HasDerivAt (fun y' ↦ doubleGyrePsi A δ ω x y' t) (-doubleGyreVelX A δ ω x y t) y := by
  simp_rw [doubleGyrePsi_def]
  have hy : HasDerivAt (fun y' ↦ Real.sin (Real.pi * y'))
      (Real.cos (Real.pi * y) * Real.pi) y := by
    simpa using ((hasDerivAt_id y).const_mul Real.pi).sin
  convert hy.const_mul (A * Real.sin (Real.pi * doubleGyreF δ ω x t)) using 1
  rw [doubleGyreVelX_def]
  ring

/-- The partial derivative of the stream function $\psi$ with respect to $x$ equals
$w(x, y, t)$. -/
theorem hasDerivAt_doubleGyrePsi_x (A δ ω x y t : ℝ) :
    HasDerivAt (fun x' ↦ doubleGyrePsi A δ ω x' y t) (doubleGyreVelY A δ ω x y t) x := by
  simp_rw [doubleGyrePsi_def]
  have hx : HasDerivAt (fun x' ↦ Real.sin (Real.pi * doubleGyreF δ ω x' t))
      (Real.cos (Real.pi * doubleGyreF δ ω x t) * (Real.pi * doubleGyreFDerivX δ ω x t)) x :=
    ((hasDerivAt_doubleGyreF_x δ ω x t).const_mul Real.pi).sin
  convert (hx.const_mul A).mul_const (Real.sin (Real.pi * y)) using 1
  rw [doubleGyreVelY_def]
  ring

/-- Exact $x$-derivative of the horizontal velocity component $u$. -/
theorem hasDerivAt_doubleGyreVelX_x (A δ ω x y t : ℝ) :
    HasDerivAt (fun x' ↦ doubleGyreVelX A δ ω x' y t)
      (doubleGyreVelXDerivX A δ ω x y t) x := by
  simp_rw [doubleGyreVelX_def]
  have hx : HasDerivAt (fun x' ↦ Real.sin (Real.pi * doubleGyreF δ ω x' t))
      (Real.cos (Real.pi * doubleGyreF δ ω x t) * (Real.pi * doubleGyreFDerivX δ ω x t)) x :=
    ((hasDerivAt_doubleGyreF_x δ ω x t).const_mul Real.pi).sin
  convert (hx.const_mul (-Real.pi * A)).mul_const (Real.cos (Real.pi * y)) using 1
  rw [doubleGyreVelXDerivX_def]
  ring

/-- Exact $y$-derivative of the vertical velocity component $w$. -/
theorem hasDerivAt_doubleGyreVelY_y (A δ ω x y t : ℝ) :
    HasDerivAt (fun y' ↦ doubleGyreVelY A δ ω x y' t)
      (doubleGyreVelYDerivY A δ ω x y t) y := by
  simp_rw [doubleGyreVelY_def]
  have hy : HasDerivAt (fun y' ↦ Real.sin (Real.pi * y'))
      (Real.cos (Real.pi * y) * Real.pi) y := by
    simpa using ((hasDerivAt_id y).const_mul Real.pi).sin
  convert ((hy.const_mul (Real.pi * A * Real.cos (Real.pi * doubleGyreF δ ω x t))).mul_const
    (doubleGyreFDerivX δ ω x t)) using 1
  rw [doubleGyreVelYDerivY_def]
  ring

/-- The Hamiltonian double-gyre velocity field is divergence-free:
$\partial_x u + \partial_y w = 0$. -/
theorem doubleGyre_divergence_free (A δ ω x y t : ℝ) :
    doubleGyreVelXDerivX A δ ω x y t + doubleGyreVelYDerivY A δ ω x y t = 0 := by
  rw [doubleGyreVelXDerivX_def, doubleGyreVelYDerivY_def]
  ring

/-- At any frozen time $t_0$, the velocity field is instantaneously tangential to level sets of
the stream function $\psi(\cdot, \cdot, t_0)$: along any trajectory solving the frozen-time ODE
at $s$, the derivative of $\tau \mapsto \psi(\gamma_x(\tau), \gamma_y(\tau), t_0)$ vanishes. -/
theorem hasDerivAt_doubleGyrePsi_along_frozen_traj {A δ ω t₀ s : ℝ} {γx γy : ℝ → ℝ}
    (hγx : HasDerivAt γx (doubleGyreVelX A δ ω (γx s) (γy s) t₀) s)
    (hγy : HasDerivAt γy (doubleGyreVelY A δ ω (γx s) (γy s) t₀) s) :
    HasDerivAt (fun τ ↦ doubleGyrePsi A δ ω (γx τ) (γy τ) t₀) 0 s := by
  simp_rw [doubleGyrePsi_def]
  have hf : HasDerivAt (fun τ ↦ doubleGyreF δ ω (γx τ) t₀)
      (doubleGyreFDerivX δ ω (γx s) t₀ * doubleGyreVelX A δ ω (γx s) (γy s) t₀) s :=
    (hasDerivAt_doubleGyreF_x δ ω (γx s) t₀).comp s hγx
  have hsinF : HasDerivAt (fun τ ↦ A * Real.sin (Real.pi * doubleGyreF δ ω (γx τ) t₀))
      (A * (Real.cos (Real.pi * doubleGyreF δ ω (γx s) t₀) *
        (Real.pi * (doubleGyreFDerivX δ ω (γx s) t₀ *
          doubleGyreVelX A δ ω (γx s) (γy s) t₀)))) s :=
    ((hf.const_mul Real.pi).sin).const_mul A
  have hsinY : HasDerivAt (fun τ ↦ Real.sin (Real.pi * γy τ))
      (Real.cos (Real.pi * γy s) * (Real.pi * doubleGyreVelY A δ ω (γx s) (γy s) t₀)) s :=
    (hγy.const_mul Real.pi).sin
  convert hsinF.mul hsinY using 1
  rw [doubleGyreVelX_def, doubleGyreVelY_def]
  ring

end DoubleGyreField

/-! ### 2. Domain boundary, monotonicity, separatrix, and temporal periodicity -/

section DomainAndPeriodicity

/-- Left boundary value $f(0, t) = 0$. -/
theorem doubleGyreF_zero (δ ω t : ℝ) : doubleGyreF δ ω 0 t = 0 := by
  rw [doubleGyreF_def]
  ring

/-- Right boundary value $f(2, t) = 2$. -/
theorem doubleGyreF_two (δ ω t : ℝ) : doubleGyreF δ ω 2 t = 2 := by
  rw [doubleGyreF_def]
  ring

/-- Midpoint evaluation $f(1, t) = 1 - \delta \sin(\omega t)$. -/
theorem doubleGyreF_one (δ ω t : ℝ) : doubleGyreF δ ω 1 t = 1 - δ * Real.sin (ω * t) := by
  rw [doubleGyreF_def]
  ring

private theorem abs_sin_mul_le_abs {δ ω t : ℝ} : |δ * Real.sin (ω * t)| ≤ |δ| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_sin_le_one (ω * t))

/-- Whenever $|\delta| \le 1/2$, the spatial perturbation $f(\cdot, t)$ maps $[0, 2]$ into
$[0, 2]$. -/
theorem doubleGyreF_mem_Icc {δ ω x t : ℝ} (hδ : |δ| ≤ 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) : doubleGyreF δ ω x t ∈ Set.Icc (0 : ℝ) 2 := by
  have hs : |δ * Real.sin (ω * t)| ≤ 1 / 2 := abs_sin_mul_le_abs.trans hδ
  have hleft : |δ * Real.sin (ω * t) * (x - 2)| ≤ 1 := by
    rw [abs_mul]
    have hx2 : |x - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg (x - 2)]
  have hright : |δ * Real.sin (ω * t) * x| ≤ 1 := by
    rw [abs_mul]
    have hx0 : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg x]
  have hlow : 0 ≤ x * (1 + δ * Real.sin (ω * t) * (x - 2)) :=
    mul_nonneg hx.1 (by linarith [(abs_le.mp hleft).1])
  have hhigh : 0 ≤ (2 - x) * (1 + δ * Real.sin (ω * t) * x) :=
    mul_nonneg (by linarith [hx.2]) (by linarith [(abs_le.mp hright).1])
  rw [Set.mem_Icc, doubleGyreF_def]
  exact ⟨by linarith, by linarith⟩

/-- For $|\delta| \le 1/2$ and $x \in [0, 2]$, the spatial derivative $\partial_x f(x, t)$ is
nonnegative. -/
theorem doubleGyreFDerivX_nonneg {δ ω x t : ℝ} (hδ : |δ| ≤ 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ doubleGyreFDerivX δ ω x t := by
  have hs : |δ * Real.sin (ω * t)| ≤ 1 / 2 := abs_sin_mul_le_abs.trans hδ
  have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hterm : |2 * (δ * Real.sin (ω * t)) * (x - 1)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg (x - 1)]
  rw [doubleGyreFDerivX_def]
  linarith [(abs_le.mp hterm).1]

/-- For $|\delta| < 1/2$ and $x \in [0, 2]$, the spatial derivative $\partial_x f(x, t)$ is
strictly positive. -/
theorem doubleGyreFDerivX_pos {δ ω x t : ℝ} (hδ : |δ| < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) : 0 < doubleGyreFDerivX δ ω x t := by
  have hs : |δ * Real.sin (ω * t)| < 1 / 2 := abs_sin_mul_le_abs.trans_lt hδ
  have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hterm : |2 * (δ * Real.sin (ω * t)) * (x - 1)| < 1 := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg (x - 1)]
  rw [doubleGyreFDerivX_def]
  linarith [(abs_lt.mp hterm).1]

/-- For $|\delta| \le 1/2$, $x \mapsto f(x, t)$ is monotone on $[0, 2]$. -/
theorem monotoneOn_doubleGyreF {δ : ℝ} (ω t : ℝ) (hδ : |δ| ≤ 1 / 2) :
    MonotoneOn (fun x ↦ doubleGyreF δ ω x t) (Set.Icc (0 : ℝ) 2) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hs : |δ * Real.sin (ω * t)| ≤ 1 / 2 := abs_sin_mul_le_abs.trans hδ
  have hsum : |x₁ + x₂ - 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hx₁.1, hx₂.1], by linarith [hx₁.2, hx₂.2]⟩
  have hfac : |δ * Real.sin (ω * t) * (x₁ + x₂ - 2)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg (x₁ + x₂ - 2)]
  have hdiff : 0 ≤ (x₂ - x₁) * (1 + δ * Real.sin (ω * t) * (x₁ + x₂ - 2)) :=
    mul_nonneg (sub_nonneg.mpr hle) (by linarith [(abs_le.mp hfac).1])
  dsimp only
  rw [doubleGyreF_def, doubleGyreF_def]
  linarith

/-- For $|\delta| < 1/2$, $x \mapsto f(x, t)$ is strictly monotone on $[0, 2]$. -/
theorem strictMonoOn_doubleGyreF {δ : ℝ} (ω t : ℝ) (hδ : |δ| < 1 / 2) :
    StrictMonoOn (fun x ↦ doubleGyreF δ ω x t) (Set.Icc (0 : ℝ) 2) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hs : |δ * Real.sin (ω * t)| < 1 / 2 := abs_sin_mul_le_abs.trans_lt hδ
  have hsum : |x₁ + x₂ - 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hx₁.1, hx₂.1], by linarith [hx₁.2, hx₂.2]⟩
  have hfac : |δ * Real.sin (ω * t) * (x₁ + x₂ - 2)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (δ * Real.sin (ω * t)), abs_nonneg (x₁ + x₂ - 2)]
  have hdiff : 0 < (x₂ - x₁) * (1 + δ * Real.sin (ω * t) * (x₁ + x₂ - 2)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith [(abs_lt.mp hfac).1])
  dsimp only
  rw [doubleGyreF_def, doubleGyreF_def]
  linarith

/-- For $|\delta| < 1/2$, at every time $t$ there is a unique separatrix coordinate
$x \in (0, 2)$ satisfying $f(x, t) = 1$. -/
theorem existsUnique_doubleGyreF_eq_one {δ : ℝ} (ω t : ℝ) (hδ : |δ| < 1 / 2) :
    ∃! x, x ∈ Set.Ioo (0 : ℝ) 2 ∧ doubleGyreF δ ω x t = 1 := by
  have hcont : ContinuousOn (fun x ↦ doubleGyreF δ ω x t) (Set.Icc (0 : ℝ) 2) := by
    simp_rw [doubleGyreF_def]
    exact Continuous.continuousOn (by fun_prop)
  have hmem : (1 : ℝ) ∈ Set.Icc (doubleGyreF δ ω 0 t) (doubleGyreF δ ω 2 t) := by
    rw [doubleGyreF_zero, doubleGyreF_two]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  dsimp only at hxEq
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [doubleGyreF_zero] at hxEq
    norm_num at hxEq
  have hx2 : x ≠ 2 := by
    rintro rfl
    rw [doubleGyreF_two] at hxEq
    norm_num at hxEq
  refine ⟨x, ⟨⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx2⟩, hxEq⟩,
    fun x' ⟨hx'Ioo, hx'Eq⟩ ↦ ?_⟩
  exact (strictMonoOn_doubleGyreF ω t hδ).injOn
    ⟨le_of_lt hx'Ioo.1, le_of_lt hx'Ioo.2⟩ hxIcc (hx'Eq.trans hxEq.symm)

/-- Along the instantaneous separatrix $f(x, t) = 1$, both the horizontal velocity $u$ and the
stream function $\psi$ vanish. -/
theorem doubleGyre_separatrix_tangency {A δ ω x y t : ℝ} (hf : doubleGyreF δ ω x t = 1) :
    doubleGyreVelX A δ ω x y t = 0 ∧ doubleGyrePsi A δ ω x y t = 0 := by
  simp [doubleGyreVelX_def, doubleGyrePsi_def, hf, Real.sin_pi]

/-- On the vertical boundary lines $x = 0$ and $x = 2$, both the horizontal velocity $u$ and
the stream function $\psi$ vanish. -/
theorem doubleGyre_boundary_tangency_x (A δ ω x y t : ℝ) (hx : x = 0 ∨ x = 2) :
    doubleGyreVelX A δ ω x y t = 0 ∧ doubleGyrePsi A δ ω x y t = 0 := by
  rcases hx with rfl | rfl
  · simp [doubleGyreVelX_def, doubleGyrePsi_def, doubleGyreF_zero]
  · simp [doubleGyreVelX_def, doubleGyrePsi_def, doubleGyreF_two, mul_comm Real.pi 2,
      Real.sin_two_pi]

/-- On the horizontal boundary lines $y = 0$ and $y = 1$, both the vertical velocity $w$ and
the stream function $\psi$ vanish. -/
theorem doubleGyre_boundary_tangency_y (A δ ω x y t : ℝ) (hy : y = 0 ∨ y = 1) :
    doubleGyreVelY A δ ω x y t = 0 ∧ doubleGyrePsi A δ ω x y t = 0 := by
  rcases hy with rfl | rfl
  · simp [doubleGyreVelY_def, doubleGyrePsi_def]
  · simp [doubleGyreVelY_def, doubleGyrePsi_def, Real.sin_pi]

/-- Combined boundary tangency on $\partial([0, 2] \times [0, 1])$: the normal velocity component
and stream function $\psi$ vanish on all four sides of the rectangular domain. -/
theorem doubleGyre_boundary_tangency (A δ ω x y t : ℝ) :
    ((x = 0 ∨ x = 2) → doubleGyreVelX A δ ω x y t = 0 ∧ doubleGyrePsi A δ ω x y t = 0) ∧
    ((y = 0 ∨ y = 1) → doubleGyreVelY A δ ω x y t = 0 ∧ doubleGyrePsi A δ ω x y t = 0) :=
  ⟨doubleGyre_boundary_tangency_x A δ ω x y t, doubleGyre_boundary_tangency_y A δ ω x y t⟩

/-- In the unperturbed case $\delta = 0$, the gyre centers $(1/2, 1/2)$ and $(3/2, 1/2)$ are
equilibrium points where both velocity components vanish. -/
theorem doubleGyre_unperturbed_gyre_centers (A ω t : ℝ) :
    (doubleGyreVelX A 0 ω (1 / 2) (1 / 2) t = 0 ∧
      doubleGyreVelY A 0 ω (1 / 2) (1 / 2) t = 0) ∧
    (doubleGyreVelX A 0 ω (3 / 2) (1 / 2) t = 0 ∧
      doubleGyreVelY A 0 ω (3 / 2) (1 / 2) t = 0) := by
  have hpi2 : Real.cos (Real.pi * 2⁻¹) = 0 := by
    rw [← div_eq_mul_inv]; exact Real.cos_pi_div_two
  have h3pi2 : Real.cos (Real.pi * (3 / 2)) = 0 := by
    have h : Real.pi * (3 / 2) = Real.pi / 2 + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  simp [doubleGyreVelX_def, doubleGyreVelY_def, doubleGyreF_def, hpi2, h3pi2]

/-- Temporal $(2\pi / \omega)$-periodicity of `doubleGyreF` for $\omega \ne 0$. -/
theorem doubleGyreF_periodic (δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x t : ℝ) :
    doubleGyreF δ ω x (t + 2 * Real.pi / ω) = doubleGyreF δ ω x t := by
  have hsin : Real.sin (ω * (t + 2 * Real.pi / ω)) = Real.sin (ω * t) := by
    rw [mul_add, mul_div_cancel₀ _ hω, Real.sin_add_two_pi]
  rw [doubleGyreF_def, doubleGyreF_def, hsin]

/-- Temporal $(2\pi / \omega)$-periodicity of `doubleGyreFDerivX` for $\omega \ne 0$. -/
theorem doubleGyreFDerivX_periodic (δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x t : ℝ) :
    doubleGyreFDerivX δ ω x (t + 2 * Real.pi / ω) = doubleGyreFDerivX δ ω x t := by
  have hsin : Real.sin (ω * (t + 2 * Real.pi / ω)) = Real.sin (ω * t) := by
    rw [mul_add, mul_div_cancel₀ _ hω, Real.sin_add_two_pi]
  rw [doubleGyreFDerivX_def, doubleGyreFDerivX_def, hsin]

/-- Temporal $(2\pi / \omega)$-periodicity of `doubleGyrePsi` for $\omega \ne 0$. -/
theorem doubleGyrePsi_periodic (A δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x y t : ℝ) :
    doubleGyrePsi A δ ω x y (t + 2 * Real.pi / ω) = doubleGyrePsi A δ ω x y t := by
  rw [doubleGyrePsi_def, doubleGyrePsi_def, doubleGyreF_periodic δ hω]

/-- Temporal $(2\pi / \omega)$-periodicity of `doubleGyreVelX` for $\omega \ne 0$. -/
theorem doubleGyreVelX_periodic (A δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x y t : ℝ) :
    doubleGyreVelX A δ ω x y (t + 2 * Real.pi / ω) = doubleGyreVelX A δ ω x y t := by
  rw [doubleGyreVelX_def, doubleGyreVelX_def, doubleGyreF_periodic δ hω]

/-- Temporal $(2\pi / \omega)$-periodicity of `doubleGyreVelY` for $\omega \ne 0$. -/
theorem doubleGyreVelY_periodic (A δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x y t : ℝ) :
    doubleGyreVelY A δ ω x y (t + 2 * Real.pi / ω) = doubleGyreVelY A δ ω x y t := by
  rw [doubleGyreVelY_def, doubleGyreVelY_def, doubleGyreF_periodic δ hω,
    doubleGyreFDerivX_periodic δ hω]

/-- Joint temporal $(2\pi / \omega)$-periodicity of $f$, $\psi$, $u$, and $w$ for
$\omega \ne 0$. -/
theorem doubleGyre_periodic (A δ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x y t : ℝ) :
    doubleGyreF δ ω x (t + 2 * Real.pi / ω) = doubleGyreF δ ω x t ∧
    doubleGyrePsi A δ ω x y (t + 2 * Real.pi / ω) = doubleGyrePsi A δ ω x y t ∧
    doubleGyreVelX A δ ω x y (t + 2 * Real.pi / ω) = doubleGyreVelX A δ ω x y t ∧
    doubleGyreVelY A δ ω x y (t + 2 * Real.pi / ω) = doubleGyreVelY A δ ω x y t :=
  ⟨doubleGyreF_periodic δ hω x t, doubleGyrePsi_periodic A δ hω x y t,
    doubleGyreVelX_periodic A δ hω x y t, doubleGyreVelY_periodic A δ hω x y t⟩

/-- Amplitude parameter $A = 1/4$ for the benchmark double-gyre system. -/
noncomputable def doubleGyreA : ℝ := 1 / 4

theorem doubleGyreA_def : doubleGyreA = 1 / 4 := by
  unfold doubleGyreA; rfl

/-- Perturbation amplitude $\delta = 1/4$ for the benchmark double-gyre system. -/
noncomputable def doubleGyreDelta : ℝ := 1 / 4

theorem doubleGyreDelta_def : doubleGyreDelta = 1 / 4 := by
  unfold doubleGyreDelta; rfl

/-- Angular oscillation frequency $\omega = 2\pi$ for the benchmark double-gyre system. -/
noncomputable def doubleGyreOmega : ℝ := 2 * Real.pi

theorem doubleGyreOmega_def : doubleGyreOmega = 2 * Real.pi := by
  unfold doubleGyreOmega; rfl

/-- Box edge length and spatial perturbation radius $\rho = 1/32$ for the benchmark double-gyre
discretization. -/
noncomputable def doubleGyreRho : ℝ := 1 / 32

theorem doubleGyreRho_def : doubleGyreRho = 1 / 32 := by
  unfold doubleGyreRho; rfl

/-- The canonical perturbation amplitude satisfies $|\delta| \le 1/2$. -/
theorem abs_doubleGyreDelta_le : |doubleGyreDelta| ≤ 1 / 2 := by
  rw [doubleGyreDelta_def]
  norm_num

/-- The canonical perturbation amplitude satisfies $|\delta| < 1/2$. -/
theorem abs_doubleGyreDelta_lt : |doubleGyreDelta| < 1 / 2 := by
  rw [doubleGyreDelta_def]
  norm_num

/-- The canonical angular frequency $\omega = 2\pi$ is nonzero. -/
theorem doubleGyreOmega_ne_zero : doubleGyreOmega ≠ 0 := by
  rw [doubleGyreOmega_def]
  exact mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- Under $\omega = 2\pi$, the oscillation period $2\pi / \omega$ equals $1$. -/
theorem doubleGyre_period_eq_one : 2 * Real.pi / doubleGyreOmega = 1 := by
  rw [doubleGyreOmega_def, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Unit-period shift invariance $f(x, t + 1) = f(x, t)$ for the canonical parameters. -/
theorem doubleGyreF_add_one (x t : ℝ) :
    doubleGyreF doubleGyreDelta doubleGyreOmega x (t + 1) =
      doubleGyreF doubleGyreDelta doubleGyreOmega x t := by
  simpa [doubleGyre_period_eq_one] using
    doubleGyreF_periodic doubleGyreDelta doubleGyreOmega_ne_zero x t

/-- Unit-period shift invariance $\psi(x, y, t + 1) = \psi(x, y, t)$ for the canonical
parameters. -/
theorem doubleGyrePsi_add_one (x y t : ℝ) :
    doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  simpa [doubleGyre_period_eq_one] using
    doubleGyrePsi_periodic doubleGyreA doubleGyreDelta doubleGyreOmega_ne_zero x y t

/-- Unit-period shift invariance $u(x, y, t + 1) = u(x, y, t)$ for the canonical parameters. -/
theorem doubleGyreVelX_add_one (x y t : ℝ) :
    doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  simpa [doubleGyre_period_eq_one] using
    doubleGyreVelX_periodic doubleGyreA doubleGyreDelta doubleGyreOmega_ne_zero x y t

/-- Unit-period shift invariance $w(x, y, t + 1) = w(x, y, t)$ for the canonical parameters. -/
theorem doubleGyreVelY_add_one (x y t : ℝ) :
    doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  simpa [doubleGyre_period_eq_one] using
    doubleGyreVelY_periodic doubleGyreA doubleGyreDelta doubleGyreOmega_ne_zero x y t

/-- Joint $1$-periodicity of $f$, $\psi$, $u$, and $w$ for the canonical parameters. -/
theorem doubleGyre_add_one (x y t : ℝ) :
    doubleGyreF doubleGyreDelta doubleGyreOmega x (t + 1) =
      doubleGyreF doubleGyreDelta doubleGyreOmega x t ∧
    doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y t ∧
    doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y t ∧
    doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 1) =
      doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y t :=
  ⟨doubleGyreF_add_one x t, doubleGyrePsi_add_one x y t, doubleGyreVelX_add_one x y t,
    doubleGyreVelY_add_one x y t⟩

private theorem doubleGyreF_add_nat (x t : ℝ) : ∀ k : ℕ,
    doubleGyreF doubleGyreDelta doubleGyreOmega x (t + k) =
      doubleGyreF doubleGyreDelta doubleGyreOmega x t
  | 0 => by simp
  | k + 1 => by
      push_cast
      rw [← add_assoc, doubleGyreF_add_one, doubleGyreF_add_nat x t k]

private theorem doubleGyreFDerivX_add_nat (x t : ℝ) : ∀ k : ℕ,
    doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x (t + k) =
      doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x t
  | 0 => by simp
  | k + 1 => by
      push_cast
      have h1 : doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x (t + k + 1) =
          doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x (t + k) := by
        simpa [doubleGyre_period_eq_one] using
          doubleGyreFDerivX_periodic doubleGyreDelta doubleGyreOmega_ne_zero x (t + k)
      rw [← add_assoc, h1, doubleGyreFDerivX_add_nat x t k]

/-- Shift invariance $f(x, t + 40) = f(x, t)$ over $40$ periods for the canonical parameters. -/
theorem doubleGyreF_add_forty (x t : ℝ) :
    doubleGyreF doubleGyreDelta doubleGyreOmega x (t + 40) =
      doubleGyreF doubleGyreDelta doubleGyreOmega x t := by
  simpa using doubleGyreF_add_nat x t 40

/-- Shift invariance $\psi(x, y, t + 40) = \psi(x, y, t)$ over $40$ periods for the canonical
parameters. -/
theorem doubleGyrePsi_add_forty (x y t : ℝ) :
    doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  rw [doubleGyrePsi_def, doubleGyrePsi_def, doubleGyreF_add_forty]

/-- Shift invariance $u(x, y, t + 40) = u(x, y, t)$ over $40$ periods for the canonical
parameters. -/
theorem doubleGyreVelX_add_forty (x y t : ℝ) :
    doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  rw [doubleGyreVelX_def, doubleGyreVelX_def, doubleGyreF_add_forty]

/-- Shift invariance $w(x, y, t + 40) = w(x, y, t)$ over $40$ periods for the canonical
parameters. -/
theorem doubleGyreVelY_add_forty (x y t : ℝ) :
    doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y t := by
  have hdx : doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x (t + 40) =
      doubleGyreFDerivX doubleGyreDelta doubleGyreOmega x t := by
    simpa using doubleGyreFDerivX_add_nat x t 40
  rw [doubleGyreVelY_def, doubleGyreVelY_def, doubleGyreF_add_forty, hdx]

/-- Joint $40$-period shift invariance of $f$, $\psi$, $u$, and $w$ for the canonical
parameters. -/
theorem doubleGyre_add_forty (x y t : ℝ) :
    doubleGyreF doubleGyreDelta doubleGyreOmega x (t + 40) =
      doubleGyreF doubleGyreDelta doubleGyreOmega x t ∧
    doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyrePsi doubleGyreA doubleGyreDelta doubleGyreOmega x y t ∧
    doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyreVelX doubleGyreA doubleGyreDelta doubleGyreOmega x y t ∧
    doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y (t + 40) =
      doubleGyreVelY doubleGyreA doubleGyreDelta doubleGyreOmega x y t :=
  ⟨doubleGyreF_add_forty x t, doubleGyrePsi_add_forty x y t, doubleGyreVelX_add_forty x y t,
    doubleGyreVelY_add_forty x y t⟩

end DomainAndPeriodicity

/-! ### 3. Uniform `64 × 32 = 2048` Ulam box discretization and `204800` sample size -/

section BoxDiscretization

/-- Uniform $64 \times 32$ square box
$B_{i, j} = [i/32, (i+1)/32) \times [j/32, (j+1)/32)$ of side length $1/32$ covering
$[0, 2) \times [0, 1)$. -/
noncomputable def doubleGyreBox (c : Fin 64 × Fin 32) : Set (ℝ × ℝ) :=
  Set.Ico ((c.1 : ℝ) / 32) (((c.1 : ℝ) + 1) / 32) ×ˢ
    Set.Ico ((c.2 : ℝ) / 32) (((c.2 : ℝ) + 1) / 32)

theorem doubleGyreBox_def (c : Fin 64 × Fin 32) :
    doubleGyreBox c =
      Set.Ico ((c.1 : ℝ) / 32) (((c.1 : ℝ) + 1) / 32) ×ˢ
        Set.Ico ((c.2 : ℝ) / 32) (((c.2 : ℝ) + 1) / 32) := by
  unfold doubleGyreBox; rfl

@[simp, grind =]
theorem mem_doubleGyreBox_iff {c : Fin 64 × Fin 32} {p : ℝ × ℝ} :
    p ∈ doubleGyreBox c ↔
      ((c.1 : ℝ) / 32 ≤ p.1 ∧ p.1 < ((c.1 : ℝ) + 1) / 32) ∧
        ((c.2 : ℝ) / 32 ≤ p.2 ∧ p.2 < ((c.2 : ℝ) + 1) / 32) := by
  simp [doubleGyreBox_def, Set.mem_prod, Set.mem_Ico]

/-- Every box in the $64 \times 32$ discretization is Borel measurable. -/
theorem measurableSet_doubleGyreBox (c : Fin 64 × Fin 32) :
    MeasurableSet (doubleGyreBox c) := by
  rw [doubleGyreBox_def]
  exact measurableSet_Ico.prod measurableSet_Ico

/-- Every box in the $64 \times 32$ discretization is nonempty. -/
theorem doubleGyreBox_nonempty (c : Fin 64 × Fin 32) : (doubleGyreBox c).Nonempty := by
  refine ⟨((c.1 : ℝ) / 32, (c.2 : ℝ) / 32), ?_⟩
  rw [mem_doubleGyreBox_iff]
  constructor <;> constructor <;> linarith

/-- Every box in the $64 \times 32$ discretization is contained in
$\Omega = [0, 2] \times [0, 1]$. -/
theorem doubleGyreBox_subset_domain (c : Fin 64 × Fin 32) :
    doubleGyreBox c ⊆ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  rw [mem_doubleGyreBox_iff] at hp
  have hc1 : ((c.1 : ℕ) : ℝ) + 1 ≤ 64 := by exact_mod_cast c.1.isLt
  have hc2 : ((c.2 : ℕ) : ℝ) + 1 ≤ 32 := by exact_mod_cast c.2.isLt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hp.1.1
  · linarith [hp.1.2]
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hp.2.1
  · linarith [hp.2.2]

/-- The $64 \times 32$ grid has $2048$ boxes. -/
theorem card_doubleGyreBox_index : Fintype.card (Fin 64 × Fin 32) = 2048 := by
  simp [Fintype.card_prod]

private theorem fin_grid_disjoint {N : ℕ} {k₁ k₂ : Fin N} {x : ℝ}
    (hx₁ : (k₁ : ℝ) / 32 ≤ x ∧ x < ((k₁ : ℝ) + 1) / 32)
    (hx₂ : (k₂ : ℝ) / 32 ≤ x ∧ x < ((k₂ : ℝ) + 1) / 32) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hle : ((k₁ : ℕ) : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1]
  · have hle : ((k₂ : ℕ) : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
    linarith [hx₂.2, hx₁.1]

/-- Distinct boxes in the $64 \times 32$ discretization are pairwise disjoint. -/
theorem pairwiseDisjoint_doubleGyreBox : Pairwise (Disjoint on doubleGyreBox) := by
  intro c₁ c₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_doubleGyreBox_iff] at hp₁ hp₂
  exact hne (Prod.ext (fin_grid_disjoint hp₁.1 hp₂.1) (fin_grid_disjoint hp₁.2 hp₂.2))

private theorem exists_fin_grid_iff (N : ℕ) {x : ℝ} :
    (∃ k : Fin N, (k : ℝ) / 32 ≤ x ∧ x < ((k : ℝ) + 1) / 32) ↔
      0 ≤ x ∧ x < (N : ℝ) / 32 := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hkN : ((k : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hk1, by linarith⟩
  · rintro ⟨hx0, hxN⟩
    have hx32 : 0 ≤ 32 * x := by linarith
    have hk_le : (Nat.floor (32 * x) : ℝ) ≤ 32 * x := Nat.floor_le hx32
    have hk_lt_real : (Nat.floor (32 * x) : ℝ) < (N : ℝ) := by linarith
    have hk_lt : Nat.floor (32 * x) < N := Nat.cast_lt.mp hk_lt_real
    refine ⟨⟨Nat.floor (32 * x), hk_lt⟩, ?_, ?_⟩
    · change (Nat.floor (32 * x) : ℝ) / 32 ≤ x
      linarith
    · change x < ((Nat.floor (32 * x) : ℝ) + 1) / 32
      have hk_gt : 32 * x < (Nat.floor (32 * x) : ℝ) + 1 := Nat.lt_floor_add_one (32 * x)
      linarith

/-- The $2048$ boxes partition the half-open domain $[0, 2) \times [0, 1)$. -/
theorem iUnion_doubleGyreBox_eq :
    (⋃ c, doubleGyreBox c) = Set.Ico (0 : ℝ) 2 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, mem_doubleGyreBox_iff, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨⟨i, j⟩, hi, hj⟩
    have hx : 0 ≤ x ∧ x < (64 : ℝ) / 32 := (exists_fin_grid_iff 64).mp ⟨i, hi⟩
    have hy : 0 ≤ y ∧ y < (32 : ℝ) / 32 := (exists_fin_grid_iff 32).mp ⟨j, hj⟩
    exact ⟨⟨hx.1, by linarith⟩, ⟨hy.1, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx2⟩, ⟨hy0, hy1⟩⟩
    obtain ⟨i, hi⟩ := (exists_fin_grid_iff 64).mpr ⟨hx0, by linarith⟩
    obtain ⟨j, hj⟩ := (exists_fin_grid_iff 32).mpr ⟨hy0, by linarith⟩
    exact ⟨(i, j), hi, hj⟩

/-- Populating each of the $64 \times 32 = 2048$ boxes with $100$ samples yields a total
empirical count-matrix sample size of $S = 204\,800$. -/
theorem sampleSize_countMatrixOfSamples_doubleGyre
    (X Y : (Fin 64 × Fin 32) × Fin 100 → Fin 64 × Fin 32) :
    sampleSize (countMatrixOfSamples X Y) = 204800 := by
  rw [sampleSize_countMatrixOfSamples]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

end BoxDiscretization

end Papers.arxiv_2308_07663
