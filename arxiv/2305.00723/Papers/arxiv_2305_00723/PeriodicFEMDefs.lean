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

public import Papers.arxiv_2305_00723.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Doubly Periodic `Q₁` Finite Element Definitions on `[0, 1]²`

Definitions for the doubly periodic `Q₁` finite element basis, interpolant, spatial gradients,
square integral, and randomized initial conditions from Appendix A of
`arXiv:2305.00723`.
-/

public section

namespace Papers.arxiv_2305_00723

/-- Periodic 1D piecewise linear hat basis function `φ_i` on `[0, 1]` with `p` uniform intervals,
identifying node `p` with node `0`. -/
noncomputable def periodicHat1D (p : ℕ) (i : Fin p) (x : ℝ) : ℝ :=
  let h : ℝ := 1 / (p : ℝ)
  let x₀ : ℝ := (i.1 : ℝ) * h
  let d : ℝ := x - x₀
  let dPer : ℝ := d - Int.floor d
  if dPer ≤ h then 1 - dPer / h
  else if 1 - h ≤ dPer then (dPer - (1 - h)) / h
  else 0

lemma periodicHat1D_def (p : ℕ) (i : Fin p) (x : ℝ) :
    periodicHat1D p i x =
      let h : ℝ := 1 / (p : ℝ)
      let x₀ : ℝ := (i.1 : ℝ) * h
      let d : ℝ := x - x₀
      let dPer : ℝ := d - Int.floor d
      if dPer ≤ h then 1 - dPer / h
      else if 1 - h ≤ dPer then (dPer - (1 - h)) / h
      else 0 := by
  unfold periodicHat1D
  rfl

/-- Weak piecewise constant derivative `φ_i'` of `periodicHat1D p i` on `[0, 1]`. -/
noncomputable def periodicHatDeriv1D (p : ℕ) (i : Fin p) (x : ℝ) : ℝ :=
  let h : ℝ := 1 / (p : ℝ)
  let x₀ : ℝ := (i.1 : ℝ) * h
  let d : ℝ := x - x₀
  let dPer : ℝ := d - Int.floor d
  if dPer < h then -(1 / h)
  else if 1 - h < dPer then 1 / h
  else 0

lemma periodicHatDeriv1D_def (p : ℕ) (i : Fin p) (x : ℝ) :
    periodicHatDeriv1D p i x =
      let h : ℝ := 1 / (p : ℝ)
      let x₀ : ℝ := (i.1 : ℝ) * h
      let d : ℝ := x - x₀
      let dPer : ℝ := d - Int.floor d
      if dPer < h then -(1 / h)
      else if 1 - h < dPer then 1 / h
      else 0 := by
  unfold periodicHatDeriv1D
  rfl

/-- Evaluation of the doubly periodic `Q₁` finite element interpolant
`∑_{i,j} U_{i,j} φ_i(x) φ_j(y)` associated with nodal matrix `U : Matrix (Fin p) (Fin p) ℝ`. -/
noncomputable def periodicQ1Eval {p : ℕ}
    (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHat1D p i x * periodicHat1D p j y

lemma periodicQ1Eval_def {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) :
    periodicQ1Eval U x y =
      ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHat1D p i x * periodicHat1D p j y := by
  unfold periodicQ1Eval
  rfl

/-- Spatial `x`-derivative `∂_x U_h(x, y)` of the doubly periodic `Q₁` interpolant. -/
noncomputable def periodicQ1GradX {p : ℕ}
    (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHatDeriv1D p i x * periodicHat1D p j y

lemma periodicQ1GradX_def {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) :
    periodicQ1GradX U x y =
      ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHatDeriv1D p i x * periodicHat1D p j y := by
  unfold periodicQ1GradX
  rfl

/-- Spatial `y`-derivative `∂_y U_h(x, y)` of the doubly periodic `Q₁` interpolant. -/
noncomputable def periodicQ1GradY {p : ℕ}
    (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHat1D p i x * periodicHatDeriv1D p j y

lemma periodicQ1GradY_def {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) :
    periodicQ1GradY U x y =
      ∑ i : Fin p, ∑ j : Fin p, U i j * periodicHat1D p i x * periodicHatDeriv1D p j y := by
  unfold periodicQ1GradY
  rfl

/-- Iterated Riemann integral `∫₀¹ ∫₀¹ f(x, y) dy dx` on the unit square `Ω = [0, 1]²`. -/
noncomputable def squareIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y

lemma squareIntegral_def (f : ℝ → ℝ → ℝ) :
    squareIntegral f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y := by
  unfold squareIntegral
  rfl

/-- Randomized initial condition `u₀(x, y) = sin(2π α₁ (x - x_s)) cos(2π α₂ (y - y_s)) + 1`
for the linear advection experiment. -/
noncomputable def linAdvInitCond (α₁ α₂ : ℕ) (x_s y_s x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (α₁ : ℝ) * (x - x_s)) *
    Real.cos (2 * Real.pi * (α₂ : ℝ) * (y - y_s)) + 1

lemma linAdvInitCond_def (α₁ α₂ : ℕ) (x_s y_s x y : ℝ) :
    linAdvInitCond α₁ α₂ x_s y_s x y =
      Real.sin (2 * Real.pi * (α₁ : ℝ) * (x - x_s)) *
        Real.cos (2 * Real.pi * (α₂ : ℝ) * (y - y_s)) + 1 := by
  unfold linAdvInitCond
  rfl

/-- Randomized initial condition `u₀(x, y) = sin(kπ (x - x_p)) sin(kπ (y - y_p))`
for the heat and Fisher experiments (`\eqref{eq:heat:ic}`). -/
noncomputable def heatInitCond (k : ℕ) (x_p y_p x y : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * (x - x_p)) *
    Real.sin ((k : ℝ) * Real.pi * (y - y_p))

lemma heatInitCond_def (k : ℕ) (x_p y_p x y : ℝ) :
    heatInitCond k x_p y_p x y =
      Real.sin ((k : ℝ) * Real.pi * (x - x_p)) *
        Real.sin ((k : ℝ) * Real.pi * (y - y_p)) := by
  unfold heatInitCond
  rfl

end Papers.arxiv_2305_00723
