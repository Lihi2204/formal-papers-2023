module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamika P. Kekulthotuwage Don, Kevin
   Burrage, Kate J. Helmstedt, Pamela M. Burrage, "Stability switching in Lotka-Volterra and
   Ricker-type predator-prey systems with arbitrary step size", arXiv:2303.00967 (v1),
   https://arxiv.org/abs/2303.00967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Predator–Prey Models, Equilibria, and Jacobian Matrices

Definitions of the continuous-time and arbitrary-step forward-Euler discrete-time
Ricker-type and logistic Lotka–Volterra predator–prey models, their shared equilibrium points
$E_1, E_2, E_3$, stability threshold parameters $\theta, T, D$, and Fréchet Jacobian matrices.

## Main declarations

* `Papers.arxiv_2303_00967.preyRate`, `Papers.arxiv_2303_00967.predatorRate`: per-capita
  growth and predation rates $X(N, P)$ and $Y(N, P)$.
* `Papers.arxiv_2303_00967.unitRickerMap`, `Papers.arxiv_2303_00967.discreteRickerMap`,
  `Papers.arxiv_2303_00967.discreteLVMap`: discrete-time Ricker-type and Lotka–Volterra maps.
* `Papers.arxiv_2303_00967.rickerVectorField`, `Papers.arxiv_2303_00967.lvVectorField`:
  continuous-time Ricker-type and logistic Lotka–Volterra ODE vector fields.
* `Papers.arxiv_2303_00967.eq1`, `Papers.arxiv_2303_00967.eq2`,
  `Papers.arxiv_2303_00967.eq3`: the three equilibrium points $E_1, E_2, E_3$.
* `Papers.arxiv_2303_00967.rickerJacobianMat`, `Papers.arxiv_2303_00967.lvJacobianMat`,
  `Papers.arxiv_2303_00967.discreteRickerJacobianMat`,
  `Papers.arxiv_2303_00967.discreteLVJacobianMat`: explicit $2 \times 2$ Jacobian matrices
  and Fréchet derivative characterizations.

## Source correspondence

Formalizes Section 1 (Equations , , , ,
, ), Section 2 (, Equations
, , and Jacobians $\widehat{J_R}, \widehat{J_{LV}},
J_R, J_{LV}$), and the Euler matrix relations $\widehat{J_R} = I + h J_R$,
$\widehat{J_{LV}} = I + h J_{LV}$ in Section 3 of `arXiv:2303.00967v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_00967

open PaperLib

noncomputable section

section Definitions

/-- Per-capita prey growth rate $X(N, P) = r(1 - N/K) - \alpha P$. -/
def preyRate (r K α : ℝ) (z : ℝ × ℝ) : ℝ :=
  r * (1 - z.1 / K) - α * z.2

/-- Definitional unfolding of `preyRate`. -/
lemma preyRate_def (r K α : ℝ) :
    preyRate r K α = fun z ↦ r * (1 - z.1 / K) - α * z.2 := rfl

/-- Evaluation of `preyRate` at `(N, P)`. -/
@[simp] lemma preyRate_apply (r K α : ℝ) (z : ℝ × ℝ) :
    preyRate r K α z = r * (1 - z.1 / K) - α * z.2 := rfl

/-- Per-capita predator growth rate $Y(N, P) = \alpha \gamma N - c$. -/
def predatorRate (α γ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  α * γ * z.1 - c

/-- Definitional unfolding of `predatorRate`. -/
lemma predatorRate_def (α γ c : ℝ) :
    predatorRate α γ c = fun z ↦ α * γ * z.1 - c := rfl

/-- Evaluation of `predatorRate` at `(N, P)`. -/
@[simp] lemma predatorRate_apply (α γ c : ℝ) (z : ℝ × ℝ) :
    predatorRate α γ c z = α * γ * z.1 - c := rfl

/-- Unit-step discrete Ricker-type predator–prey map. -/
def unitRickerMap (r K α γ c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.exp (preyRate r K α z), z.2 * Real.exp (predatorRate α γ c z))

/-- Definitional unfolding of `unitRickerMap`. -/
lemma unitRickerMap_def (r K α γ c : ℝ) :
    unitRickerMap r K α γ c =
      fun z ↦ (z.1 * Real.exp (preyRate r K α z), z.2 * Real.exp (predatorRate α γ c z)) := rfl

/-- Evaluation of `unitRickerMap`. -/
@[simp] lemma unitRickerMap_apply (r K α γ c : ℝ) (z : ℝ × ℝ) :
    unitRickerMap r K α γ c z =
      (z.1 * Real.exp (preyRate r K α z), z.2 * Real.exp (predatorRate α γ c z)) := rfl

/-- Arbitrary-step discrete Ricker-type predator–prey map. -/
def discreteRickerMap (r K α γ c h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 + h * (Real.exp (preyRate r K α z) - 1)),
   z.2 * (1 + h * (Real.exp (predatorRate α γ c z) - 1)))

/-- Definitional unfolding of `discreteRickerMap`. -/
lemma discreteRickerMap_def (r K α γ c h : ℝ) :
    discreteRickerMap r K α γ c h =
      fun z ↦ (z.1 * (1 + h * (Real.exp (preyRate r K α z) - 1)),
               z.2 * (1 + h * (Real.exp (predatorRate α γ c z) - 1))) := rfl

/-- Evaluation of `discreteRickerMap`. -/
@[simp] lemma discreteRickerMap_apply (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerMap r K α γ c h z =
      (z.1 * (1 + h * (Real.exp (preyRate r K α z) - 1)),
       z.2 * (1 + h * (Real.exp (predatorRate α γ c z) - 1))) := rfl

/-- Arbitrary-step discrete Lotka–Volterra predator–prey map. -/
def discreteLVMap (r K α γ c h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 + h * preyRate r K α z), z.2 * (1 + h * predatorRate α γ c z))

/-- Definitional unfolding of `discreteLVMap`. -/
lemma discreteLVMap_def (r K α γ c h : ℝ) :
    discreteLVMap r K α γ c h =
      fun z ↦ (z.1 * (1 + h * preyRate r K α z), z.2 * (1 + h * predatorRate α γ c z)) := rfl

/-- Evaluation of `discreteLVMap`. -/
@[simp] lemma discreteLVMap_apply (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVMap r K α γ c h z =
      (z.1 * (1 + h * preyRate r K α z), z.2 * (1 + h * predatorRate α γ c z)) := rfl

/-- Continuous-time Ricker-type ODE vector field. -/
def rickerVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (Real.exp (preyRate r K α z) - 1), z.2 * (Real.exp (predatorRate α γ c z) - 1))

/-- Definitional unfolding of `rickerVectorField`. -/
lemma rickerVectorField_def (r K α γ c : ℝ) :
    rickerVectorField r K α γ c =
      fun z ↦ (z.1 * (Real.exp (preyRate r K α z) - 1),
               z.2 * (Real.exp (predatorRate α γ c z) - 1)) := rfl

/-- Evaluation of `rickerVectorField`. -/
@[simp] lemma rickerVectorField_apply (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerVectorField r K α γ c z =
      (z.1 * (Real.exp (preyRate r K α z) - 1),
       z.2 * (Real.exp (predatorRate α γ c z) - 1)) := rfl

/-- Continuous-time logistic Lotka–Volterra ODE vector field. -/
def lvVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * preyRate r K α z, z.2 * predatorRate α γ c z)

/-- Definitional unfolding of `lvVectorField`. -/
lemma lvVectorField_def (r K α γ c : ℝ) :
    lvVectorField r K α γ c = fun z ↦ (z.1 * preyRate r K α z, z.2 * predatorRate α γ c z) := rfl

/-- Evaluation of `lvVectorField`. -/
@[simp] lemma lvVectorField_apply (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvVectorField r K α γ c z = (z.1 * preyRate r K α z, z.2 * predatorRate α γ c z) := rfl

/-- Trivial extinction equilibrium $E_1 = (0, 0)$. -/
def eq1 : ℝ × ℝ := (0, 0)

/-- Definitional unfolding of `eq1`. -/
lemma eq1_def : eq1 = (0, 0) := rfl

/-- First coordinate of `eq1`. -/
@[simp] lemma eq1_fst : eq1.1 = 0 := rfl

/-- Second coordinate of `eq1`. -/
@[simp] lemma eq1_snd : eq1.2 = 0 := rfl

/-- Predator-free carrying-capacity equilibrium $E_2 = (K, 0)$. -/
def eq2 (K : ℝ) : ℝ × ℝ := (K, 0)

/-- Definitional unfolding of `eq2`. -/
lemma eq2_def (K : ℝ) : eq2 K = (K, 0) := rfl

/-- First coordinate of `eq2`. -/
@[simp] lemma eq2_fst (K : ℝ) : (eq2 K).1 = K := rfl

/-- Second coordinate of `eq2`. -/
@[simp] lemma eq2_snd (K : ℝ) : (eq2 K).2 = 0 := rfl

/-- Interior coexistence equilibrium
$E_3 = (c/(\alpha\gamma), (r/\alpha)(1 - c/(K\alpha\gamma)))$. -/
def eq3 (r K α γ c : ℝ) : ℝ × ℝ :=
  (c / (α * γ), (r / α) * (1 - c / (K * α * γ)))

/-- Definitional unfolding of `eq3`. -/
lemma eq3_def (r K α γ c : ℝ) :
    eq3 r K α γ c = (c / (α * γ), (r / α) * (1 - c / (K * α * γ))) := rfl

/-- First coordinate of `eq3`. -/
@[simp] lemma eq3_fst (r K α γ c : ℝ) : (eq3 r K α γ c).1 = c / (α * γ) := rfl

/-- Second coordinate of `eq3`. -/
@[simp] lemma eq3_snd (r K α γ c : ℝ) :
    (eq3 r K α γ c).2 = (r / α) * (1 - c / (K * α * γ)) := rfl

/-- Stability threshold parameter $\theta = \alpha\gamma K - c$. -/
def stabilityThreshold (α γ K c : ℝ) : ℝ :=
  α * γ * K - c

/-- Definitional unfolding of `stabilityThreshold`. -/
lemma stabilityThreshold_def (α γ K c : ℝ) :
    stabilityThreshold α γ K c = α * γ * K - c := rfl

/-- Evaluation of `stabilityThreshold`. -/
@[simp] lemma stabilityThreshold_apply (α γ K c : ℝ) :
    stabilityThreshold α γ K c = α * γ * K - c := rfl

/-- Trace parameter $T = \frac{rc}{\alpha\gamma K}$ of $-J$ at $E_3$. -/
def coexistenceTrace (r c α γ K : ℝ) : ℝ :=
  r * c / (α * γ * K)

/-- Definitional unfolding of `coexistenceTrace`. -/
lemma coexistenceTrace_def (r c α γ K : ℝ) :
    coexistenceTrace r c α γ K = r * c / (α * γ * K) := rfl

/-- Evaluation of `coexistenceTrace`. -/
@[simp] lemma coexistenceTrace_apply (r c α γ K : ℝ) :
    coexistenceTrace r c α γ K = r * c / (α * γ * K) := rfl

/-- Determinant parameter $D = c(r - T)$ of $J$ at $E_3$. -/
def coexistenceDet (r c α γ K : ℝ) : ℝ :=
  c * (r - coexistenceTrace r c α γ K)

/-- Definitional unfolding of `coexistenceDet`. -/
lemma coexistenceDet_def (r c α γ K : ℝ) :
    coexistenceDet r c α γ K = c * (r - coexistenceTrace r c α γ K) := rfl

/-- Evaluation of `coexistenceDet`. -/
@[simp] lemma coexistenceDet_apply (r c α γ K : ℝ) :
    coexistenceDet r c α γ K = c * (r - coexistenceTrace r c α γ K) := rfl

/-- Jacobian matrix $J_R(N, P)$ of the continuous-time Ricker-type system. -/
def rickerJacobianMat (r K α γ c : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        Real.exp (preyRate r K α z) - 1 - (r / K) * z.1 * Real.exp (preyRate r K α z)
      else
        -α * z.1 * Real.exp (preyRate r K α z)
    else
      if j = 0 then
        α * γ * z.2 * Real.exp (predatorRate α γ c z)
      else
        Real.exp (predatorRate α γ c z) - 1

/-- Definitional unfolding of `rickerJacobianMat`. -/
lemma rickerJacobianMat_def (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerJacobianMat r K α γ c z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            Real.exp (preyRate r K α z) - 1 - (r / K) * z.1 * Real.exp (preyRate r K α z)
          else
            -α * z.1 * Real.exp (preyRate r K α z)
        else
          if j = 0 then
            α * γ * z.2 * Real.exp (predatorRate α γ c z)
          else
            Real.exp (predatorRate α γ c z) - 1 := rfl

/-- Entry $(0, 0)$ of `rickerJacobianMat`. -/
@[simp] lemma rickerJacobianMat_zero_zero (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerJacobianMat r K α γ c z 0 0 =
      Real.exp (preyRate r K α z) - 1 - (r / K) * z.1 * Real.exp (preyRate r K α z) := rfl

/-- Entry $(0, 1)$ of `rickerJacobianMat`. -/
@[simp] lemma rickerJacobianMat_zero_one (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerJacobianMat r K α γ c z 0 1 = -α * z.1 * Real.exp (preyRate r K α z) := rfl

/-- Entry $(1, 0)$ of `rickerJacobianMat`. -/
@[simp] lemma rickerJacobianMat_one_zero (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerJacobianMat r K α γ c z 1 0 = α * γ * z.2 * Real.exp (predatorRate α γ c z) := rfl

/-- Entry $(1, 1)$ of `rickerJacobianMat`. -/
@[simp] lemma rickerJacobianMat_one_one (r K α γ c : ℝ) (z : ℝ × ℝ) :
    rickerJacobianMat r K α γ c z 1 1 = Real.exp (predatorRate α γ c z) - 1 := rfl

/-- Jacobian matrix $J_{LV}(N, P)$ of the continuous-time Lotka–Volterra system. -/
def lvJacobianMat (r K α γ c : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then preyRate r K α z - (r / K) * z.1 else -α * z.1
    else
      if j = 0 then α * γ * z.2 else predatorRate α γ c z

/-- Definitional unfolding of `lvJacobianMat`. -/
lemma lvJacobianMat_def (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvJacobianMat r K α γ c z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then preyRate r K α z - (r / K) * z.1 else -α * z.1
        else
          if j = 0 then α * γ * z.2 else predatorRate α γ c z := rfl

/-- Entry $(0, 0)$ of `lvJacobianMat`. -/
@[simp] lemma lvJacobianMat_zero_zero (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvJacobianMat r K α γ c z 0 0 = preyRate r K α z - (r / K) * z.1 := rfl

/-- Entry $(0, 1)$ of `lvJacobianMat`. -/
@[simp] lemma lvJacobianMat_zero_one (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvJacobianMat r K α γ c z 0 1 = -α * z.1 := rfl

/-- Entry $(1, 0)$ of `lvJacobianMat`. -/
@[simp] lemma lvJacobianMat_one_zero (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvJacobianMat r K α γ c z 1 0 = α * γ * z.2 := rfl

/-- Entry $(1, 1)$ of `lvJacobianMat`. -/
@[simp] lemma lvJacobianMat_one_one (r K α γ c : ℝ) (z : ℝ × ℝ) :
    lvJacobianMat r K α γ c z 1 1 = predatorRate α γ c z := rfl

/-- Jacobian matrix $\widehat{J_R}(N, P)$ of the discrete Ricker-type map. -/
def discreteRickerJacobianMat (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        1 + h * (Real.exp (preyRate r K α z) - 1 - (r / K) * z.1 * Real.exp (preyRate r K α z))
      else
        -α * z.1 * h * Real.exp (preyRate r K α z)
    else
      if j = 0 then
        α * γ * z.2 * h * Real.exp (predatorRate α γ c z)
      else
        1 + h * (Real.exp (predatorRate α γ c z) - 1)

/-- Definitional unfolding of `discreteRickerJacobianMat`. -/
lemma discreteRickerJacobianMat_def (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            1 + h * (Real.exp (preyRate r K α z) - 1 -
              (r / K) * z.1 * Real.exp (preyRate r K α z))
          else
            -α * z.1 * h * Real.exp (preyRate r K α z)
        else
          if j = 0 then
            α * γ * z.2 * h * Real.exp (predatorRate α γ c z)
          else
            1 + h * (Real.exp (predatorRate α γ c z) - 1) := rfl

/-- Entry $(0, 0)$ of `discreteRickerJacobianMat`. -/
@[simp] lemma discreteRickerJacobianMat_zero_zero (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z 0 0 =
      1 + h * (Real.exp (preyRate r K α z) - 1 -
        (r / K) * z.1 * Real.exp (preyRate r K α z)) := rfl

/-- Entry $(0, 1)$ of `discreteRickerJacobianMat`. -/
@[simp] lemma discreteRickerJacobianMat_zero_one (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z 0 1 =
      -α * z.1 * h * Real.exp (preyRate r K α z) := rfl

/-- Entry $(1, 0)$ of `discreteRickerJacobianMat`. -/
@[simp] lemma discreteRickerJacobianMat_one_zero (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z 1 0 =
      α * γ * z.2 * h * Real.exp (predatorRate α γ c z) := rfl

/-- Entry $(1, 1)$ of `discreteRickerJacobianMat`. -/
@[simp] lemma discreteRickerJacobianMat_one_one (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z 1 1 =
      1 + h * (Real.exp (predatorRate α γ c z) - 1) := rfl

/-- Jacobian matrix $\widehat{J_{LV}}(N, P)$ of the discrete Lotka–Volterra map. -/
def discreteLVJacobianMat (r K α γ c h : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 + h * (preyRate r K α z - (r / K) * z.1) else -α * h * z.1
    else
      if j = 0 then α * γ * h * z.2 else 1 + h * predatorRate α γ c z

/-- Definitional unfolding of `discreteLVJacobianMat`. -/
lemma discreteLVJacobianMat_def (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 + h * (preyRate r K α z - (r / K) * z.1) else -α * h * z.1
        else
          if j = 0 then α * γ * h * z.2 else 1 + h * predatorRate α γ c z := rfl

/-- Entry $(0, 0)$ of `discreteLVJacobianMat`. -/
@[simp] lemma discreteLVJacobianMat_zero_zero (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z 0 0 =
      1 + h * (preyRate r K α z - (r / K) * z.1) := rfl

/-- Entry $(0, 1)$ of `discreteLVJacobianMat`. -/
@[simp] lemma discreteLVJacobianMat_zero_one (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z 0 1 = -α * h * z.1 := rfl

/-- Entry $(1, 0)$ of `discreteLVJacobianMat`. -/
@[simp] lemma discreteLVJacobianMat_one_zero (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z 1 0 = α * γ * h * z.2 := rfl

/-- Entry $(1, 1)$ of `discreteLVJacobianMat`. -/
@[simp] lemma discreteLVJacobianMat_one_one (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z 1 1 = 1 + h * predatorRate α γ c z := rfl

end Definitions

section StructuralIdentities

/-- For unit step size $h = 1$, the generalized discrete Ricker-type map reduces
to the unit-step discrete Ricker-type map. -/
theorem discreteRickerMap_one (r K α γ c : ℝ) :
    discreteRickerMap r K α γ c 1 = unitRickerMap r K α γ c := by
  ext z <;> simp

/-- The discrete Ricker-type map is the forward Euler discretisation of the
continuous-time Ricker-type ODE with step size $h$. -/
theorem discreteRickerMap_eq_add_smul (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerMap r K α γ c h z = z + h • rickerVectorField r K α γ c z := by
  ext <;> simp <;> ring

/-- The discrete Lotka–Volterra map is the forward Euler discretisation of the
continuous-time logistic Lotka–Volterra ODE with step size $h$. -/
theorem discreteLVMap_eq_add_smul (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVMap r K α γ c h z = z + h • lvVectorField r K α γ c z := by
  ext <;> simp <;> ring

/-- The discrete Ricker-type Jacobian satisfies $\widehat{J_R} = I + h J_R$. -/
theorem discreteRickerJacobianMat_eq_one_add_smul (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteRickerJacobianMat r K α γ c h z = 1 + h • rickerJacobianMat r K α γ c z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The discrete Lotka–Volterra Jacobian satisfies $\widehat{J_{LV}} = I + h J_{LV}$. -/
theorem discreteLVJacobianMat_eq_one_add_smul (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    discreteLVJacobianMat r K α γ c h z = 1 + h • lvJacobianMat r K α γ c z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Algebraic identity $D = c(r - T) = \theta T$ at the coexistence equilibrium $E_3$. -/
theorem coexistenceDet_eq_threshold_mul_trace {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    coexistenceDet r c α γ K = stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  simp only [coexistenceDet_apply, coexistenceTrace_apply, stabilityThreshold_apply]
  field_simp

end StructuralIdentities

section Equilibria

/-- Vanishing of the per-capita rates $X(z) = Y(z) = 0$ uniquely determines $E_3$. -/
theorem preyRate_eq_zero_and_predatorRate_eq_zero_iff {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (z : ℝ × ℝ) :
    preyRate r K α z = 0 ∧ predatorRate α γ c z = 0 ↔ z = eq3 r K α γ c := by
  constructor
  · rintro ⟨hX, hY⟩
    simp only [preyRate_apply, predatorRate_apply] at hX hY
    have hz1 : z.1 = c / (α * γ) := by
      rw [eq_div_iff (mul_ne_zero hα hγ)]
      linarith
    have hz2 : z.2 = (r / α) * (1 - c / (K * α * γ)) := by
      rw [hz1] at hX
      have hα_eq : α * z.2 = r * (1 - c / (K * α * γ)) := by
        have hdiv : c / (α * γ) / K = c / (K * α * γ) := by
          rw [div_div]
          ring_nf
        rw [hdiv] at hX
        linarith
      calc z.2 = (α * z.2) / α := by field_simp
        _ = (r * (1 - c / (K * α * γ))) / α := by rw [hα_eq]
        _ = (r / α) * (1 - c / (K * α * γ)) := by ring
    exact Prod.ext hz1 hz2
  · rintro rfl
    simp only [preyRate_apply, predatorRate_apply, eq3_fst, eq3_snd]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- The equilibria of the continuous-time logistic Lotka–Volterra ODE are
precisely $E_1$, $E_2$, and $E_3$. -/
theorem lvVectorField_eq_zero_iff {r K α γ c : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (z : ℝ × ℝ) :
    lvVectorField r K α γ c z = 0 ↔ z = eq1 ∨ z = eq2 K ∨ z = eq3 r K α γ c := by
  constructor
  · intro h0
    have h1 : z.1 * preyRate r K α z = 0 := congrArg Prod.fst h0
    have h2 : z.2 * predatorRate α γ c z = 0 := congrArg Prod.snd h0
    rcases mul_eq_zero.mp h1 with hz1 | hX
    · rcases mul_eq_zero.mp h2 with hz2 | hY
      · exact Or.inl (Prod.ext hz1 hz2)
      · simp only [predatorRate_apply, hz1, mul_zero, zero_sub, neg_eq_zero] at hY
        exact absurd hY hc
    · rcases mul_eq_zero.mp h2 with hz2 | hY
      · refine Or.inr (Or.inl (Prod.ext ?_ hz2))
        simp only [preyRate_apply, hz2, mul_zero, sub_zero, mul_eq_zero, hr, false_or] at hX
        rw [sub_eq_zero, eq_comm, div_eq_iff hK, one_mul] at hX
        exact hX
      · exact Or.inr (Or.inr ((preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ z).mp
          ⟨hX, hY⟩))
  · rintro (rfl | rfl | rfl)
    · ext <;> simp
    · ext <;> simp [div_self hK]
    · obtain ⟨hX, hY⟩ :=
        (preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl
      rw [lvVectorField_apply, hX, hY]
      simp

/-- The equilibria of the continuous-time Ricker-type ODE are precisely
$E_1$, $E_2$, and $E_3$. -/
theorem rickerVectorField_eq_zero_iff {r K α γ c : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (z : ℝ × ℝ) :
    rickerVectorField r K α γ c z = 0 ↔ z = eq1 ∨ z = eq2 K ∨ z = eq3 r K α γ c := by
  have hiff : rickerVectorField r K α γ c z = 0 ↔ lvVectorField r K α γ c z = 0 := by
    simp only [rickerVectorField_apply, lvVectorField_apply, Prod.mk_eq_zero, mul_eq_zero,
      sub_eq_zero, Real.exp_eq_one_iff]
  exact hiff.trans (lvVectorField_eq_zero_iff hr hK hα hγ hc z)

/-- For any nonzero step size $h \neq 0$, the fixed points of the discrete Ricker-type map are
precisely $E_1$, $E_2$, and $E_3$. -/
theorem isFixedPt_discreteRickerMap_iff {r K α γ c h : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) (z : ℝ × ℝ) :
    Function.IsFixedPt (discreteRickerMap r K α γ c h) z ↔
      z = eq1 ∨ z = eq2 K ∨ z = eq3 r K α γ c := by
  have hfix : Function.IsFixedPt (discreteRickerMap r K α γ c h) z ↔
      rickerVectorField r K α γ c z = 0 := by
    rw [Function.IsFixedPt, discreteRickerMap_eq_add_smul, add_eq_left, smul_eq_zero]
    simp [hh]
  exact hfix.trans (rickerVectorField_eq_zero_iff hr hK hα hγ hc z)

/-- For any nonzero step size $h \neq 0$, the fixed points of the discrete Lotka–Volterra map
are precisely $E_1$, $E_2$, and $E_3$. -/
theorem isFixedPt_discreteLVMap_iff {r K α γ c h : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) (z : ℝ × ℝ) :
    Function.IsFixedPt (discreteLVMap r K α γ c h) z ↔
      z = eq1 ∨ z = eq2 K ∨ z = eq3 r K α γ c := by
  have hfix : Function.IsFixedPt (discreteLVMap r K α γ c h) z ↔
      lvVectorField r K α γ c z = 0 := by
    rw [Function.IsFixedPt, discreteLVMap_eq_add_smul, add_eq_left, smul_eq_zero]
    simp [hh]
  exact hfix.trans (lvVectorField_eq_zero_iff hr hK hα hγ hc z)

/-- The interior coexistence equilibrium $E_3$ has strictly positive prey and predator densities
if and only if $\theta = \alpha\gamma K - c > 0$. -/
theorem eq3_pos_iff {r K α γ c : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) :
    (0 < (eq3 r K α γ c).1 ∧ 0 < (eq3 r K α γ c).2) ↔ 0 < stabilityThreshold α γ K c := by
  have hαγ : 0 < α * γ := mul_pos hα hγ
  have hKαγ : 0 < K * α * γ := mul_pos (mul_pos hK hα) hγ
  have hx : 0 < (eq3 r K α γ c).1 := div_pos hc hαγ
  simp only [hx, true_and, eq3_snd, stabilityThreshold_apply]
  rw [mul_pos_iff_of_pos_left (div_pos hr hα), sub_pos, div_lt_one hKαγ]
  constructor <;> intro h <;> linarith

end Equilibria

section Derivatives

private lemma hasFDerivAt_preyRate (r K α : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (preyRate r K α)
      ((-(r / K)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-α) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ r * (1 - p.1 / K))
      ((-(r / K)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hdiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / K)
        (K⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      simpa only [div_eq_mul_inv, mul_comm] using hfst.const_mul K⁻¹
    exact ((hdiv.const_sub 1).const_mul r).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by
        simp [div_eq_mul_inv]
        ring)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ α * p.2) (α • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hsnd.const_mul α
  exact (h1.sub h2).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp [sub_eq_add_neg])

private lemma hasFDerivAt_predatorRate (α γ c : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (predatorRate α γ c) ((α * γ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  exact ((hfst.const_mul (α * γ)).sub_const c).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp)

/-- Fréchet derivative of the continuous-time Lotka–Volterra vector field. -/
theorem hasFDerivAt_lvVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (lvVectorField r K α γ c)
      (ODE.prodMatrixCLM (lvJacobianMat r K α γ c z)) z := by
  have hX := hasFDerivAt_preyRate r K α z
  have hY := hasFDerivAt_predatorRate α γ c z
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * preyRate r K α p)
      (z.1 • ((-(r / K)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-α) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        preyRate r K α z • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.mul hX
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * predatorRate α γ c p)
      (z.2 • ((α * γ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        predatorRate α γ c z • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd.mul hY
  exact (hf1.prodMk hf2).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring)

/-- The planar Jacobian matrix of `lvVectorField` equals `lvJacobianMat`. -/
theorem planarJacobianMatrix_lvVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) :
    Dynamics.planarJacobianMatrix (lvVectorField r K α γ c) z = lvJacobianMat r K α γ c z := by
  rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt (hasFDerivAt_lvVectorField r K α γ c z)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fréchet derivative of the continuous-time Ricker-type vector field. -/
theorem hasFDerivAt_rickerVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (rickerVectorField r K α γ c)
      (ODE.prodMatrixCLM (rickerJacobianMat r K α γ c z)) z := by
  have hX := hasFDerivAt_preyRate r K α z
  have hY := hasFDerivAt_predatorRate α γ c z
  have hexpX : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (preyRate r K α p) - 1)
      (Real.exp (preyRate r K α z) •
        ((-(r / K)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-α) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hX.exp).sub_const 1
  have hexpY : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (predatorRate α γ c p) - 1)
      (Real.exp (predatorRate α γ c z) • ((α * γ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (hY.exp).sub_const 1
  have hf1 := hasFDerivAt_fst.mul hexpX
  have hf2 := hasFDerivAt_snd.mul hexpY
  exact (hf1.prodMk hf2).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring)

/-- The planar Jacobian matrix of `rickerVectorField` equals `rickerJacobianMat`. -/
theorem planarJacobianMatrix_rickerVectorField (r K α γ c : ℝ) (z : ℝ × ℝ) :
    Dynamics.planarJacobianMatrix (rickerVectorField r K α γ c) z =
      rickerJacobianMat r K α γ c z := by
  rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt (hasFDerivAt_rickerVectorField r K α γ c z)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fréchet derivative of the discrete Lotka–Volterra map. -/
theorem hasFDerivAt_discreteLVMap (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (discreteLVMap r K α γ c h)
      (ODE.prodMatrixCLM (discreteLVJacobianMat r K α γ c h z)) z := by
  have hsum : discreteLVMap r K α γ c h = fun p ↦ p + h • lvVectorField r K α γ c p :=
    funext (discreteLVMap_eq_add_smul r K α γ c h)
  rw [hsum]
  exact ((hasFDerivAt_id z).add ((hasFDerivAt_lvVectorField r K α γ c z).const_smul h)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring)

/-- The planar Jacobian matrix of `discreteLVMap` equals `discreteLVJacobianMat`. -/
theorem planarJacobianMatrix_discreteLVMap (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    Dynamics.planarJacobianMatrix (discreteLVMap r K α γ c h) z =
      discreteLVJacobianMat r K α γ c h z := by
  rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt (hasFDerivAt_discreteLVMap r K α γ c h z)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fréchet derivative of the discrete Ricker-type map. -/
theorem hasFDerivAt_discreteRickerMap (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (discreteRickerMap r K α γ c h)
      (ODE.prodMatrixCLM (discreteRickerJacobianMat r K α γ c h z)) z := by
  have hsum : discreteRickerMap r K α γ c h = fun p ↦ p + h • rickerVectorField r K α γ c p :=
    funext (discreteRickerMap_eq_add_smul r K α γ c h)
  rw [hsum]
  exact ((hasFDerivAt_id z).add
    ((hasFDerivAt_rickerVectorField r K α γ c z).const_smul h)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring)

/-- The planar Jacobian matrix of `discreteRickerMap` equals `discreteRickerJacobianMat`. -/
theorem planarJacobianMatrix_discreteRickerMap (r K α γ c h : ℝ) (z : ℝ × ℝ) :
    Dynamics.planarJacobianMatrix (discreteRickerMap r K α γ c h) z =
      discreteRickerJacobianMat r K α γ c h z := by
  rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt
    (hasFDerivAt_discreteRickerMap r K α γ c h z)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Smoothness (`ContDiff ℝ ⊤`) of the continuous-time Lotka–Volterra vector field. -/
theorem contDiff_lvVectorField (r K α γ c : ℝ) :
    ContDiff ℝ ⊤ (lvVectorField r K α γ c) := by
  have hX : ContDiff ℝ ⊤ (preyRate r K α) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_fst.div_const K))).sub
      (contDiff_const.mul contDiff_snd)
  have hY : ContDiff ℝ ⊤ (predatorRate α γ c) :=
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  exact (contDiff_fst.mul hX).prodMk (contDiff_snd.mul hY)

/-- Smoothness (`ContDiff ℝ ⊤`) of the continuous-time Ricker-type vector field. -/
theorem contDiff_rickerVectorField (r K α γ c : ℝ) :
    ContDiff ℝ ⊤ (rickerVectorField r K α γ c) := by
  have hX : ContDiff ℝ ⊤ (preyRate r K α) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_fst.div_const K))).sub
      (contDiff_const.mul contDiff_snd)
  have hY : ContDiff ℝ ⊤ (predatorRate α γ c) :=
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  exact (contDiff_fst.mul ((hX.exp).sub contDiff_const)).prodMk
    (contDiff_snd.mul ((hY.exp).sub contDiff_const))

end Derivatives

end

end Papers.arxiv_2303_00967
