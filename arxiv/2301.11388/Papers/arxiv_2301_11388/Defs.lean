module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Core Definitions for 1D Schrödinger Operators with Generalized Point Interaction

This module establishes the foundational mathematical objects and algebraic invariants for the
one-dimensional Schrödinger operator `H_V^{\mathcal{A}} = -d^2/dx^2 + V` realized on two positive
half-lines `e_j = [0, \infty)` (`j = 1, 2`) coupled at the origin by generalized point interaction
matching conditions.

## Main declarations

* `Papers.arxiv_2301_11388.halfLineMeasure`, `Papers.arxiv_2301_11388.HalfLineL2`,
  `Papers.arxiv_2301_11388.TwoEdgeL2`: canonical `L^2([0, \infty); \mathbb{C})` and
  `L^2([0, \infty); \mathbb{C}) \oplus L^2([0, \infty); \mathbb{C})` Hilbert space carriers.
* `Papers.arxiv_2301_11388.IsL1Potential`, `Papers.arxiv_2301_11388.IsFaddeevPotential`:
  integrability conditions `\int_0^\infty |V_j(x)| \, dx < \infty` and
  `\int_0^\infty (1 + x) |V_j(x)| \, dx < \infty`.
* `Papers.arxiv_2301_11388.pointInteractionMatrix`,
  `Papers.arxiv_2301_11388.PointInteractionBC`: the generalized point interaction matrix
  `\mathcal{A} = e^{i\phi} \begin{pmatrix} a & b \\ c & d \end{pmatrix}` (`a d - b c = -1`,
  `\phi \in [-\pi/2, \pi/2]`) and matching boundary condition at `x = 0`.
* `Papers.arxiv_2301_11388.IsSchrodingerSolOn`, `Papers.arxiv_2301_11388.wronskian`,
  `Papers.arxiv_2301_11388.wronskian_eq_of_isSchrodingerSolOn`,
  `Papers.arxiv_2301_11388.wronskian_jost_regular_eq_w`: second-order Schrödinger ODE solutions
  on subsets of `\mathbb{R}` and Wronskian constancy.
* `Papers.arxiv_2301_11388.charFuncL`, `Papers.arxiv_2301_11388.charNumN`,
  `Papers.arxiv_2301_11388.freeDenom`, `Papers.arxiv_2301_11388.traceDenom`,
  `Papers.arxiv_2301_11388.perturbationDet`: characteristic Wronskian combination `L(\zeta)`,
  cleared-denominator numerator, free denominators, and explicit perturbation determinant `D(z)`.
* `Papers.arxiv_2301_11388.alpha1`, `Papers.arxiv_2301_11388.alpha2`,
  `Papers.arxiv_2301_11388.alpha3`, `Papers.arxiv_2301_11388.alpha4`,
  `Papers.arxiv_2301_11388.poleOrderP`, `Papers.arxiv_2301_11388.zeroOrderQ`,
  `Papers.arxiv_2301_11388.zeroOrderR`, `Papers.arxiv_2301_11388.zeroOrderS`,
  `Papers.arxiv_2301_11388.zeroOrderT`: low-energy constants and integer pole/zero orders for
  Levinson's formula.

## Source correspondence

* Source preprint: `arXiv:2301.11388v2` (`main.tex`).
* `\label{theop}`, `\label{gencond}`: `halfLineMeasure`, `HalfLineL2`,
  `TwoEdgeL2`, `IsL1Potential`, `pointInteractionMatrix`, `PointInteractionBC`.
* `\label{t1}`, `\label{PDEx}`: `charFuncL`, `charNumN`, `freeDenom`,
  `traceDenom`, `perturbationDet`.
* `\label{constants}`, `\label{lea}`: `IsFaddeevPotential`, `alpha1`,
  `alpha2`, `alpha3`, `alpha4`, `poleOrderP`, `zeroOrderQ`, `zeroOrderR`, `zeroOrderS`,
  `zeroOrderT`.

## Formalization notes

* In `\eqref{constants}` (Section 1, line 224 of `main.tex`), `\alpha_3` is printed as
  `(c \theta_2(0,0) + d \theta_2'(0,0)) \dot{\theta}_1(0,0)`. In Section 3 (line 707), the constant
  term of the perturbation determinant numerator when `w_1(0) \neq 0` and `w_2(0) = 0` is derived
  as `b \theta_1'(0,0) \theta_2'(0,0) - d \theta_1(0,0) \theta_2'(0,0)`. Here `alpha3` uses the
  latter mathematically consistent formula; see `Papers/arxiv_2301_11388/README.md`.
-/

public section

open Complex MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2301_11388

/-! ### Canonical Half-Line Hilbert Spaces and Potential Conditions -/

/-- Lebesgue measure restricted to the positive open half-line `(0, \infty)`. -/
@[expose] noncomputable def halfLineMeasure : Measure ℝ :=
  volume.restrict (Ioi (0 : ℝ))

/-- Definitional unfolding of `halfLineMeasure`. -/
theorem halfLineMeasure_def : halfLineMeasure = volume.restrict (Ioi (0 : ℝ)) :=
  rfl

/-- `halfLineMeasure` is σ-finite (and hence s-finite). -/
instance instSigmaFiniteHalfLineMeasure : SigmaFinite halfLineMeasure := by
  rw [halfLineMeasure_def]
  infer_instance

/-- The Hilbert space `L^2([0, \infty); \mathbb{C})` on a single positive half-line. -/
abbrev HalfLineL2 : Type :=
  Lp ℂ 2 halfLineMeasure

/-- The Hilbert space `L^2([0, \infty); \mathbb{C}) \oplus L^2([0, \infty); \mathbb{C})` of the
two-edge star graph realization of `\mathbb{R}`. -/
abbrev TwoEdgeL2 : Type :=
  WithLp 2 (HalfLineL2 × HalfLineL2)

/-- The `L^1([0, \infty))` integrability condition `\int_0^\infty |V(x)| \, dx < \infty` on a
real-valued half-line potential `V`. -/
def IsL1Potential (V : ℝ → ℝ) : Prop :=
  IntegrableOn V (Ioi (0 : ℝ)) volume

/-- Definitional unfolding of `IsL1Potential`. -/
theorem isL1Potential_def (V : ℝ → ℝ) :
    IsL1Potential V = IntegrableOn V (Ioi (0 : ℝ)) volume := by
  rw [IsL1Potential]

/-- Characterization of `IsL1Potential` via `MeasureTheory.IntegrableOn`. -/
@[simp, grind =]
theorem isL1Potential_iff {V : ℝ → ℝ} :
    IsL1Potential V ↔ IntegrableOn V (Ioi (0 : ℝ)) volume := by
  rw [IsL1Potential]

/-- The Faddeev–Marchenko weighted integrability condition
`\int_0^\infty (1 + x) |V(x)| \, dx < \infty` (for a measurable potential `V`) required for
low-energy Jost asymptotics and Levinson's formula. -/
def IsFaddeevPotential (V : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun x ↦ (1 + x) * |V x|) (Ioi (0 : ℝ)) volume

/-- Definitional unfolding of `IsFaddeevPotential`. -/
theorem isFaddeevPotential_def (V : ℝ → ℝ) :
    IsFaddeevPotential V =
      (AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) ∧
        IntegrableOn (fun x ↦ (1 + x) * |V x|) (Ioi (0 : ℝ)) volume) := by
  rw [IsFaddeevPotential]

/-- Characterization of `IsFaddeevPotential`. -/
@[grind =]
theorem isFaddeevPotential_iff {V : ℝ → ℝ} :
    IsFaddeevPotential V ↔
      AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) ∧
        IntegrableOn (fun x ↦ (1 + x) * |V x|) (Ioi (0 : ℝ)) volume := by
  rw [IsFaddeevPotential]

/-- Every potential satisfying the weighted Faddeev–Marchenko condition
`\int_0^\infty (1 + x) |V(x)| \, dx < \infty` is `L^1([0, \infty))`. -/
theorem IsFaddeevPotential.isL1Potential {V : ℝ → ℝ} (hV : IsFaddeevPotential V) :
    IsL1Potential V := by
  rw [isL1Potential_iff]
  refine hV.2.mono' hV.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have h1 : 1 ≤ 1 + x := by linarith
  have habs : 0 ≤ |V x| := abs_nonneg (V x)
  calc
    ‖V x‖ = |V x| := Real.norm_eq_abs (V x)
    _ = 1 * |V x| := (one_mul _).symm
    _ ≤ (1 + x) * |V x| := mul_le_mul_of_nonneg_right h1 habs

/-! ### Generalized Point Interaction Matrix and Matching Conditions -/

/-- The `2 \times 2` generalized point interaction matrix
`\mathcal{A} = e^{i\phi} \begin{pmatrix} a & b \\ c & d \end{pmatrix}`. -/
noncomputable def pointInteractionMatrix (ϕ a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (I * (ϕ : ℂ)) • !![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)]

/-- Definitional unfolding of `pointInteractionMatrix`. -/
theorem pointInteractionMatrix_def (ϕ a b c d : ℝ) :
    pointInteractionMatrix ϕ a b c d =
      exp (I * (ϕ : ℂ)) • !![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] := by
  rw [pointInteractionMatrix]

/-- The determinant of `pointInteractionMatrix ϕ a b c d` is `e^{2i\phi} (a d - b c)`. -/
theorem det_pointInteractionMatrix (ϕ a b c d : ℝ) :
    (pointInteractionMatrix ϕ a b c d).det =
      exp (2 * I * (ϕ : ℂ)) * ((a : ℂ) * d - b * c) := by
  simp only [pointInteractionMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← exp_nat_mul]
  ring_nf

/-- Generalized point interaction matching condition at `x = 0` coupling the boundary values
`(\psi_1(0), \psi_1'(0))` and `(\psi_2(0), \psi_2'(0))` via
`[\psi_1(0), \psi_1'(0)]^T = \mathcal{A} [\psi_2(0), \psi_2'(0)]^T`. -/
def PointInteractionBC (ϕ a b c d : ℝ) (ψ₁ ψ₁' ψ₂ ψ₂' : ℂ) : Prop :=
  ![ψ₁, ψ₁'] = pointInteractionMatrix ϕ a b c d *ᵥ ![ψ₂, ψ₂']

/-- Definitional unfolding of `PointInteractionBC`. -/
theorem pointInteractionBC_def (ϕ a b c d : ℝ) (ψ₁ ψ₁' ψ₂ ψ₂' : ℂ) :
    PointInteractionBC ϕ a b c d ψ₁ ψ₁' ψ₂ ψ₂' =
      (![ψ₁, ψ₁'] = pointInteractionMatrix ϕ a b c d *ᵥ ![ψ₂, ψ₂']) := by
  rw [PointInteractionBC]

/-- Componentwise characterization of `PointInteractionBC`. -/
@[grind =]
theorem pointInteractionBC_iff {ϕ a b c d : ℝ} {ψ₁ ψ₁' ψ₂ ψ₂' : ℂ} :
    PointInteractionBC ϕ a b c d ψ₁ ψ₁' ψ₂ ψ₂' ↔
      ψ₁ = exp (I * (ϕ : ℂ)) * ((a : ℂ) * ψ₂ + (b : ℂ) * ψ₂') ∧
        ψ₁' = exp (I * (ϕ : ℂ)) * ((c : ℂ) * ψ₂ + (d : ℂ) * ψ₂') := by
  rw [pointInteractionBC_def, pointInteractionMatrix_def, ← List.ofFn_inj]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf

/-! ### Second-Order Half-Line Schrödinger Equation and Wronskian -/

/-- First-order system formulation of the one-dimensional Schrödinger differential equation
`-u''(x) + V(x) u(x) = \zeta^2 u(x)` on `S \subseteq \mathbb{R}`, meaning `u` has derivative
`u'` and `u'` has derivative `(V(x) - \zeta^2) u(x)` within `S` at every `x \in S`. -/
def IsSchrodingerSolOn (V : ℝ → ℝ) (ζ : ℂ) (u u' : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
    HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x) S x

/-- Definitional unfolding of `IsSchrodingerSolOn`. -/
theorem isSchrodingerSolOn_def (V : ℝ → ℝ) (ζ : ℂ) (u u' : ℝ → ℂ) (S : Set ℝ) :
    IsSchrodingerSolOn V ζ u u' S =
      (∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
        HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x) S x) := by
  rw [IsSchrodingerSolOn]

/-- Characterization of `IsSchrodingerSolOn`. -/
@[grind =]
theorem isSchrodingerSolOn_iff {V : ℝ → ℝ} {ζ : ℂ} {u u' : ℝ → ℂ} {S : Set ℝ} :
    IsSchrodingerSolOn V ζ u u' S ↔
      ∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
        HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x) S x := by
  rw [IsSchrodingerSolOn]

/-- Subset restriction of `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.mono {V : ℝ → ℝ} {ζ : ℂ} {u u' : ℝ → ℂ} {S T : Set ℝ}
    (hu : IsSchrodingerSolOn V ζ u u' S) (hTS : T ⊆ S) :
    IsSchrodingerSolOn V ζ u u' T :=
  fun x hx ↦ ⟨(hu x (hTS hx)).1.mono hTS, (hu x (hTS hx)).2.mono hTS⟩

/-- The Wronskian `W(u, v)(x) = u(x) v'(x) - u'(x) v(x)` of two differentiable complex-valued
functions on `\mathbb{R}`. -/
def wronskian (u u' v v' : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * v' x - u' x * v x

/-- Definitional unfolding of `wronskian`. -/
theorem wronskian_def (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian u u' v v' x = u x * v' x - u' x * v x := by
  rw [wronskian]

/-- Pointwise evaluation of `wronskian`. -/
@[grind =]
theorem wronskian_apply (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian u u' v v' x = u x * v' x - u' x * v x := by
  rw [wronskian]

/-- The Wronskian of two solutions of `-y'' + V y = \zeta^2 y` has derivative zero on `S`. -/
theorem hasDerivWithinAt_wronskian_zero {V : ℝ → ℝ} {ζ : ℂ} {u u' v v' : ℝ → ℂ} {S : Set ℝ}
    (hu : IsSchrodingerSolOn V ζ u u' S) (hv : IsSchrodingerSolOn V ζ v v' S)
    {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (wronskian u u' v v') 0 S x := by
  have h1 := ((hu x hx).1.mul (hv x hx).2).sub ((hu x hx).2.mul (hv x hx).1)
  refine h1.congr_deriv ?_
  ring

/-- On a convex subset `S \subseteq \mathbb{R}`, the Wronskian of any two solutions of
`-y'' + V y = \zeta^2 y` is constant. -/
theorem wronskian_eq_of_isSchrodingerSolOn {V : ℝ → ℝ} {ζ : ℂ} {u u' v v' : ℝ → ℂ} {S : Set ℝ}
    (hS : Convex ℝ S) (hu : IsSchrodingerSolOn V ζ u u' S) (hv : IsSchrodingerSolOn V ζ v v' S)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    wronskian u u' v v' x = wronskian u u' v v' y := by
  have hle := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun z hz ↦ (hasDerivWithinAt_wronskian_zero hu hv hz).hasFDerivWithinAt)
    (fun _ _ ↦ by simp) hS hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- For the Jost solution `\theta` and the regular solution `\phi` satisfying `\phi(0) = 0` and
`\phi'(0) = 1`, the constant Wronskian `W(\theta, \phi)(x)` equals `w(\zeta) = \theta(0, \zeta)`. -/
theorem wronskian_jost_regular_eq_w {V : ℝ → ℝ} {ζ : ℂ} {θ θ' φ φ' : ℝ → ℂ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hθ : IsSchrodingerSolOn V ζ θ θ' S) (hφ : IsSchrodingerSolOn V ζ φ φ' S)
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 1) {x : ℝ} (hx : x ∈ S) :
    wronskian θ θ' φ φ' x = θ 0 := by
  rw [wronskian_eq_of_isSchrodingerSolOn hS hθ hφ hx h0, wronskian_apply, hφ0, hφ'0]
  ring

/-! ### Characteristic Function `L(\zeta)` and Perturbation Determinant `D(z)` -/

/-- The characteristic boundary Wronskian quotient
`L(\zeta) = a w_1'/w_1 - d w_2'/w_2 + b (w_1' w_2')/(w_1 w_2) - c`. -/
noncomputable def charFuncL (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) : ℂ :=
  (a : ℂ) * (w₁' / w₁) - (d : ℂ) * (w₂' / w₂) + (b : ℂ) * ((w₁' * w₂') / (w₁ * w₂)) - (c : ℂ)

/-- Definitional unfolding of `charFuncL`. -/
theorem charFuncL_def (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    charFuncL a b c d w₁ w₁' w₂ w₂' =
      (a : ℂ) * (w₁' / w₁) - (d : ℂ) * (w₂' / w₂) +
        (b : ℂ) * ((w₁' * w₂') / (w₁ * w₂)) - (c : ℂ) := by
  rw [charFuncL]

/-- The cleared-denominator numerator
`N(\zeta) = a w_1' w_2 - d w_1 w_2' + b w_1' w_2' - c w_1 w_2`. -/
def charNumN (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) : ℂ :=
  (a : ℂ) * w₁' * w₂ - (d : ℂ) * w₁ * w₂' + (b : ℂ) * w₁' * w₂' - (c : ℂ) * w₁ * w₂

/-- Definitional unfolding of `charNumN`. -/
theorem charNumN_def (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    charNumN a b c d w₁ w₁' w₂ w₂' =
      (a : ℂ) * w₁' * w₂ - (d : ℂ) * w₁ * w₂' + (b : ℂ) * w₁' * w₂' - (c : ℂ) * w₁ * w₂ := by
  rw [charNumN]

/-- When `w_1 \neq 0` and `w_2 \neq 0`, `L(\zeta) w_1 w_2 = N(\zeta)`. -/
theorem charFuncL_mul_eq_charNumN {a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ = charNumN a b c d w₁ w₁' w₂ w₂' := by
  rw [charFuncL_def, charNumN_def]
  field_simp [hw₁, hw₂]

/-- The unperturbed denominator `(a - d) i \zeta - (b \zeta^2 + c)` appearing in `D(z)`. -/
def freeDenom (a b c d : ℝ) (ζ : ℂ) : ℂ :=
  ((a : ℂ) - (d : ℂ)) * I * ζ - ((b : ℂ) * ζ ^ 2 + (c : ℂ))

/-- Definitional unfolding of `freeDenom`. -/
theorem freeDenom_def (a b c d : ℝ) (ζ : ℂ) :
    freeDenom a b c d ζ = ((a : ℂ) - (d : ℂ)) * I * ζ - ((b : ℂ) * ζ ^ 2 + (c : ℂ)) := by
  rw [freeDenom]

/-- The denominator `(a - d) \zeta + (b \zeta^2 + c) i` appearing inside the logarithmic
derivative of the trace formula `\eqref{traceformula}`. -/
def traceDenom (a b c d : ℝ) (ζ : ℂ) : ℂ :=
  ((a : ℂ) - (d : ℂ)) * ζ + ((b : ℂ) * ζ ^ 2 + (c : ℂ)) * I

/-- Definitional unfolding of `traceDenom`. -/
theorem traceDenom_def (a b c d : ℝ) (ζ : ℂ) :
    traceDenom a b c d ζ = ((a : ℂ) - (d : ℂ)) * ζ + ((b : ℂ) * ζ ^ 2 + (c : ℂ)) * I := by
  rw [traceDenom]

/-- Relationship `freeDenom a b c d ζ = I * traceDenom a b c d ζ` between the two denominators. -/
theorem freeDenom_eq_I_mul_traceDenom (a b c d : ℝ) (ζ : ℂ) :
    freeDenom a b c d ζ = I * traceDenom a b c d ζ := by
  rw [freeDenom_def, traceDenom_def]
  linear_combination -((b : ℂ) * ζ ^ 2 + (c : ℂ)) * I_sq

/-- Explicit perturbation determinant
`D(\zeta^2) = L(\zeta) w_1(\zeta) w_2(\zeta) / ((a - d) i \zeta - (b \zeta^2 + c))`
from Theorem 1.1 (`\eqref{PDEx}`). -/
noncomputable def perturbationDet (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) (ζ : ℂ) : ℂ :=
  charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ / freeDenom a b c d ζ

/-- Definitional unfolding of `perturbationDet`. -/
theorem perturbationDet_def (a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) (ζ : ℂ) :
    perturbationDet a b c d w₁ w₁' w₂ w₂' ζ =
      charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ / freeDenom a b c d ζ := by
  rw [perturbationDet]

/-- Cleared-denominator representation `D(\zeta^2) = N(\zeta) / ((a - d) i \zeta - (b \zeta^2 + c))`
when `w_1 \neq 0` and `w_2 \neq 0`. -/
theorem perturbationDet_eq_charNumN_div {a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet a b c d w₁ w₁' w₂ w₂' ζ =
      charNumN a b c d w₁ w₁' w₂ w₂' / freeDenom a b c d ζ := by
  rw [perturbationDet_def, charFuncL_mul_eq_charNumN hw₁ hw₂]

/-! ### Low-Energy Constants and Levinson Pole/Zero Order Functions -/

/-- Low-energy constant `\alpha_1` from `\eqref{constants}` governing the `O(\zeta)` term of
`L(\zeta)` when `w_1(0) \neq 0`, `w_2(0) \neq 0`, and `L(0) = 0`. -/
noncomputable def alpha1 (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) : ℂ :=
  ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) - (a : ℂ) * (w₂₀ / w₁₀) + (d : ℂ) * (w₁₀ / w₂₀)) * I

/-- Definitional unfolding of `alpha1`. -/
theorem alpha1_def (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) :
    alpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ =
      ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) -
        (a : ℂ) * (w₂₀ / w₁₀) + (d : ℂ) * (w₁₀ / w₂₀)) * I := by
  rw [alpha1]

/-- Low-energy constant
`\alpha_2 = a \theta_1'(0,0) \theta_2(0,0) + b \theta_1'(0,0) \theta_2'(0,0)`
from `\eqref{constants}` governing Case 3 (`w_1(0) = 0`, `w_2(0) \neq 0`). -/
def alpha2 (a b : ℝ) (w₁'₀ w₂₀ w₂'₀ : ℂ) : ℂ :=
  (a : ℂ) * w₁'₀ * w₂₀ + (b : ℂ) * w₁'₀ * w₂'₀

/-- Definitional unfolding of `alpha2`. -/
theorem alpha2_def (a b : ℝ) (w₁'₀ w₂₀ w₂'₀ : ℂ) :
    alpha2 a b w₁'₀ w₂₀ w₂'₀ = (a : ℂ) * w₁'₀ * w₂₀ + (b : ℂ) * w₁'₀ * w₂'₀ := by
  rw [alpha2]

/-- Low-energy constant
`\alpha_3 = b \theta_1'(0,0) \theta_2'(0,0) - d \theta_1(0,0) \theta_2'(0,0)`
governing Case 4 (`w_1(0) \neq 0`, `w_2(0) = 0`), derived in Section 3 (line 707). -/
def alpha3 (b d : ℝ) (w₁₀ w₁'₀ w₂'₀ : ℂ) : ℂ :=
  (b : ℂ) * w₁'₀ * w₂'₀ - (d : ℂ) * w₁₀ * w₂'₀

/-- Definitional unfolding of `alpha3`. -/
theorem alpha3_def (b d : ℝ) (w₁₀ w₁'₀ w₂'₀ : ℂ) :
    alpha3 b d w₁₀ w₁'₀ w₂'₀ = (b : ℂ) * w₁'₀ * w₂'₀ - (d : ℂ) * w₁₀ * w₂'₀ := by
  rw [alpha3]

/-- Low-energy constant
`\alpha_4 = a \theta_1'(0,0) \dot{\theta}_2(0,0) - d \dot{\theta}_1(0,0) \theta_2'(0,0)`
from `\eqref{constants}` governing Case 5 (`w_1(0) = 0`, `w_2(0) = 0`). -/
def alpha4 (a d : ℝ) (w₁'₀ w₂'₀ w₁Dot₀ w₂Dot₀ : ℂ) : ℂ :=
  (a : ℂ) * w₁'₀ * w₂Dot₀ - (d : ℂ) * w₁Dot₀ * w₂'₀

/-- Definitional unfolding of `alpha4`. -/
theorem alpha4_def (a d : ℝ) (w₁'₀ w₂'₀ w₁Dot₀ w₂Dot₀ : ℂ) :
    alpha4 a d w₁'₀ w₂'₀ w₁Dot₀ w₂Dot₀ =
      (a : ℂ) * w₁'₀ * w₂Dot₀ - (d : ℂ) * w₁Dot₀ * w₂'₀ := by
  rw [alpha4]

/-- Pole-order integer `P(a, b, c, d) \in \{0, 1, 2\}` of the free denominator
`(a - d) i \zeta - (b \zeta^2 + c)` at `\zeta = 0` in Theorem 1.2. -/
noncomputable def poleOrderP (a b c d : ℝ) : ℤ :=
  if c ≠ 0 then 0
  else if a - d ≠ 0 then 1
  else if b ≠ 0 then 2
  else 0

/-- Zero-order integer `Q \in \{0, 1, 2\}` for Case 1/2 (`w_1(0) \neq 0`, `w_2(0) \neq 0`) in
Theorem 1.2. -/
noncomputable def zeroOrderQ (b : ℝ) (L₀ α₁ : ℂ) : ℤ :=
  if L₀ ≠ 0 then 0
  else if α₁ ≠ 0 then 1
  else if b ≠ 0 then 2
  else 0

/-- Zero-order integer `R \in \{0, 1\}` for Case 3 (`w_1(0) = 0`, `w_2(0) \neq 0`) in
Theorem 1.2. -/
noncomputable def zeroOrderR (α₂ : ℂ) : ℤ :=
  if α₂ ≠ 0 then 0 else 1

/-- Zero-order integer `S \in \{0, 1\}` for Case 4 (`w_1(0) \neq 0`, `w_2(0) = 0`) in
Theorem 1.2. -/
noncomputable def zeroOrderS (α₃ : ℂ) : ℤ :=
  if α₃ ≠ 0 then 0 else 1

/-- Zero-order integer `T \in \{0, 1, 2\}` for Case 5 (`w_1(0) = 0`, `w_2(0) = 0`) in
Theorem 1.2. -/
noncomputable def zeroOrderT (b c : ℝ) (α₄ : ℂ) : ℤ :=
  if b ≠ 0 then 0
  else if α₄ ≠ 0 then 1
  else if c ≠ 0 then 2
  else 0

/-- For real point-interaction parameters satisfying `a d - b c = -1`, if `c = 0` then necessarily
`a - d \neq 0`, so `poleOrderP` takes only the values `0` or `1`. -/
theorem poleOrderP_le_one_of_det_eq_neg_one {a b c d : ℝ} (hdet : a * d - b * c = -1) :
    poleOrderP a b c d ≤ 1 := by
  unfold poleOrderP
  split_ifs with hc had hb
  · norm_num
  · norm_num
  · exfalso
    push Not at hc had
    have ha : a = d := sub_eq_zero.mp had
    rw [hc, ha] at hdet
    nlinarith [sq_nonneg d]
  · norm_num

end Papers.arxiv_2301_11388
