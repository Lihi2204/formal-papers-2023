module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.ChainModel
public import Papers.arxiv_2306_04084.ConfidenceEllipse
public import Papers.arxiv_2306_04084.RootSubproblem

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Lorenz System Numerical Experiment and Structural Witnesses (`arXiv:2306.04084v1`)

This module formalizes Section 4 (*Numerical tests*, lines 589–782) of Naoki Marumo, Takeru
Matsuda, and Yuto Miyatake, *Modelling the discretization error of initial value problems using
the Wishart distribution* (`arXiv:2306.04084v1`, <https://arxiv.org/abs/2306.04084v1>).

1. **Lorenz system ODE**:
   the three-dimensional Lorenz vector field `lorenzField`, standard chaotic parameters
   `(σ, ρ, β) = (10, 28, 8/3)` (`lorenzSigma`, `lorenzRho`, `lorenzBeta`), initial state
   `(-10, -1, 40)ᵀ` (`lorenzInit`), global and `[0, 15]` initial value problem predicates
   `IsLorenzSolution` and `IsLorenzSolutionOn` with derivative lemmas and `C^∞` smoothness
   `contDiff_lorenzField`.
2. **Experimental setup, chain/DAG non-vacuity, and diamond DAG**:
   identity observation operator `𝒪(x) = (x₁, x₂, x₃)ᵀ` (`lorenzObs`) bridged to `obsMapAt` and
   `solutionMap` (`obsMapAt_lorenzObs_solutionMap`), diagonal observation noise covariance
   `Γ = diag(0.05², 0.01², 0.05²)` (`lorenzGamma`), observation time grid `tᵢ = 0.05 i` for
   `i : Fin 300` (`lorenzObsTime`, `isObsTimeGrid_lorenzObsTime`,
   `lorenzObsTime_mem_Icc_fifteen`), uniform Wishart block degrees of freedom `kᵢ = 3` across
   `100` blocks in `\eqref{eq:partition}` (`(2)`) summing to `300` (`lorenzBlockSize`,
   `sum_lorenzBlockSize`), the joint intended-domain witness `lorenz_intendedDomain_witness`
   connecting Section 4 to the chain problem `\eqref{form2}` (`(3)`) and rooted DAG problem
   `\eqref{prob:form1}` (`(4)`), and the 4-vertex diamond DAG `diamondDigraph` showing that
   rooted DAG feasibility strictly generalizes chain graphs on positive-definite `3 × 3`
   covariances (`diamondDigraph_primal_witness`).
3. **Subproblem optimality and 2D confidence ellipse embracing witnesses**:
   block-coordinate subproblem optimality on the Lorenz parameters (`lorenz_subproblem_witness`)
   and 2D projected confidence ellipse embracing along `3 × 3` block-monotone Lorenz covariances
   (`lorenz_confidenceEllipse_embracing_witness`, building on
   `Papers.arxiv_2306_04084.ConfidenceEllipse`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **Lorenz system**: `lorenzField`, `lorenzField_def`, `lorenzField_apply_zero`,
  `lorenzField_apply_one`, `lorenzField_apply_two`, `lorenzSigma`, `lorenzSigma_def`, `lorenzRho`,
  `lorenzRho_def`, `lorenzBeta`, `lorenzBeta_def`, `lorenzInit`, `lorenzInit_def`,
  `lorenzInit_apply`, `lorenzInit_zero`, `lorenzInit_one`, `lorenzInit_two`, `IsLorenzSolution`,
  `isLorenzSolution_def`, `isLorenzSolution_iff`, `IsLorenzSolution.hasDerivAt`,
  `IsLorenzSolution.initial`, `IsLorenzSolution.hasDerivAt_coord₀`,
  `IsLorenzSolution.hasDerivAt_coord₁`, `IsLorenzSolution.hasDerivAt_coord₂`,
  `IsLorenzSolutionOn`, `isLorenzSolutionOn_def`, `isLorenzSolutionOn_iff`,
  `IsLorenzSolutionOn.hasDerivWithinAt`, `IsLorenzSolutionOn.initial`,
  `IsLorenzSolutionOn.hasDerivAt_of_mem_Ioo`, `IsLorenzSolution.isLorenzSolutionOn`,
  `contDiff_lorenzField`.
* **Experimental setup & non-vacuity**: `lorenzObs`, `lorenzObs_def`, `lorenzObs_apply`,
  `obsMapAt_lorenzObs_solutionMap`, `obsMapAt_lorenzObs_lorenzObsTime`, `lorenzGamma`,
  `lorenzGamma_def`, `lorenzGamma_posDef`, `lorenzGamma_isSymm`, `lorenzObsTime`,
  `lorenzObsTime_def`, `strictMono_lorenzObsTime`, `lorenzObsTime_nonneg`,
  `lorenzObsTime_le_fifteen`, `lorenzObsTime_mem_Icc_fifteen`, `isObsTimeGrid_lorenzObsTime`,
  `lorenzBlockSize`, `lorenzBlockSize_def`, `lorenzBlockSize_apply`, `sum_lorenzBlockSize`,
  `lorenz_intendedDomain_witness`.
* **Diamond DAG & Section 4 witnesses**: `diamondDigraph`, `diamondDigraph_def`,
  `diamondDigraph_adj`, `isRootedDag_diamondDigraph`, `diamondDigraph_ne_chainDigraph`,
  `diamondDigraph_primal_witness`, `lorenz_subproblem_witness`,
  `lorenz_confidenceEllipse_embracing_witness`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 4, lines 589–782):
  * Lines 598–620 (Lorenz ODE, parameters, initial condition, finite horizon `[0, 15]`):
    `lorenzField`, `lorenzSigma`, `lorenzRho`, `lorenzBeta`, `lorenzInit`, `IsLorenzSolution`,
    `IsLorenzSolutionOn`, `contDiff_lorenzField`.
  * Lines 620–623 (observation operator, noise covariance, time grid, block degrees of freedom):
    `lorenzObs`, `obsMapAt_lorenzObs_solutionMap`, `lorenzGamma`, `lorenzObsTime`,
    `lorenzObsTime_mem_Icc_fifteen`, `isObsTimeGrid_lorenzObsTime`, `lorenzBlockSize`,
    `sum_lorenzBlockSize`, `lorenz_intendedDomain_witness`.
  * Lines 624–635 (monotonicity / ellipse embracing across blocks and Algorithm 1 subproblems):
    `lorenz_confidenceEllipse_embracing_witness`, `lorenz_subproblem_witness`,
    `diamondDigraph_primal_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open scoped Matrix MatrixOrder

/-! ### 1. Lorenz System ODE -/

section LorenzODE

/-- Vector field of the 3-dimensional Lorenz system with parameters `(σ, ρ, β)`:
`(σ (-x₁ + x₂), x₁ (ρ - x₃) - x₂, x₁ x₂ - β x₃)ᵀ`. -/
def lorenzField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    if i = 0 then σ * (-x 0 + x 1)
    else if i = 1 then x 0 * (ρ - x 2) - x 1
    else x 0 * x 1 - β * x 2)

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x =
      WithLp.toLp 2 (fun i : Fin 3 ↦
        if i = 0 then σ * (-x 0 + x 1)
        else if i = 1 then x 0 * (ρ - x 2) - x 1
        else x 0 * x 1 - β * x 2) :=
  (rfl)

/-- First coordinate of `lorenzField`. -/
@[simp]
theorem lorenzField_apply_zero (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 0 = σ * (-x 0 + x 1) :=
  (rfl)

/-- Second coordinate of `lorenzField`. -/
@[simp]
theorem lorenzField_apply_one (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 1 = x 0 * (ρ - x 2) - x 1 :=
  (rfl)

/-- Third coordinate of `lorenzField`. -/
@[simp]
theorem lorenzField_apply_two (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 2 = x 0 * x 1 - β * x 2 :=
  (rfl)

/-- Standard Prandtl parameter `σ = 10` for the Lorenz numerical experiment. -/
def lorenzSigma : ℝ := 10

/-- Definitional unfolding of `lorenzSigma`. -/
theorem lorenzSigma_def : lorenzSigma = 10 :=
  (rfl)

/-- Standard Rayleigh parameter `ρ = 28` for the Lorenz numerical experiment. -/
def lorenzRho : ℝ := 28

/-- Definitional unfolding of `lorenzRho`. -/
theorem lorenzRho_def : lorenzRho = 28 :=
  (rfl)

/-- Standard geometric parameter `β = 8 / 3` for the Lorenz numerical experiment. -/
def lorenzBeta : ℝ := 8 / 3

/-- Definitional unfolding of `lorenzBeta`. -/
theorem lorenzBeta_def : lorenzBeta = 8 / 3 :=
  (rfl)

/-- Initial state `(-10, -1, 40)ᵀ` for the Lorenz numerical experiment. -/
def lorenzInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then -10 else if i = 1 then -1 else 40)

/-- Definitional unfolding of `lorenzInit`. -/
theorem lorenzInit_def :
    lorenzInit =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then -10 else if i = 1 then -1 else 40) :=
  (rfl)

/-- Coordinate evaluation of `lorenzInit`. -/
theorem lorenzInit_apply (i : Fin 3) :
    lorenzInit i = if i = 0 then -10 else if i = 1 then -1 else 40 :=
  (rfl)

/-- First coordinate of `lorenzInit`. -/
@[simp]
theorem lorenzInit_zero : lorenzInit 0 = -10 :=
  (rfl)

/-- Second coordinate of `lorenzInit`. -/
@[simp]
theorem lorenzInit_one : lorenzInit 1 = -1 :=
  (rfl)

/-- Third coordinate of `lorenzInit`. -/
@[simp]
theorem lorenzInit_two : lorenzInit 2 = 40 :=
  (rfl)

/-- Predicate asserting that `x : ℝ → EuclideanSpace ℝ (Fin 3)` solves the Lorenz initial value
problem with parameters `(lorenzSigma, lorenzRho, lorenzBeta)` and initial condition `lorenzInit`.
-/
def IsLorenzSolution (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsIvpSolution (fun state (_ : Unit) ↦ lorenzField lorenzSigma lorenzRho lorenzBeta state)
    lorenzInit (fun t _ ↦ x t)

/-- Definitional unfolding of `IsLorenzSolution`. -/
theorem isLorenzSolution_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLorenzSolution x =
      IsIvpSolution (fun state (_ : Unit) ↦ lorenzField lorenzSigma lorenzRho lorenzBeta state)
        lorenzInit (fun t _ ↦ x t) :=
  (rfl)

/-- Characterization of `IsLorenzSolution` by global differentiability along `lorenzField` and
initial value `x 0 = lorenzInit`. -/
@[simp, grind =]
theorem isLorenzSolution_iff (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLorenzSolution x ↔
      (∀ t, HasDerivAt x (lorenzField lorenzSigma lorenzRho lorenzBeta (x t)) t) ∧
        x 0 = lorenzInit := by
  rw [isLorenzSolution_def, isIvpSolution_iff]
  simp

/-- Derivative along the Lorenz vector field at any `t : ℝ` for a Lorenz solution `x`. -/
theorem IsLorenzSolution.hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) (t : ℝ) :
    HasDerivAt x (lorenzField lorenzSigma lorenzRho lorenzBeta (x t)) t :=
  (isLorenzSolution_iff x).mp hx |>.1 t

/-- Initial condition `x 0 = lorenzInit` for a Lorenz solution `x`. -/
theorem IsLorenzSolution.initial {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) :
    x 0 = lorenzInit :=
  (isLorenzSolution_iff x).mp hx |>.2

private lemma hasDerivAt_coord_of_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 3) :
    HasDerivAt (fun s ↦ x s i) (v i) t :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

/-- First coordinate ODE derivative `dx₀/dt = σ (-x₀ + x₁)` along a Lorenz solution. -/
theorem IsLorenzSolution.hasDerivAt_coord₀ {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) (t : ℝ) :
    HasDerivAt (fun s ↦ x s 0) (lorenzSigma * (-x t 0 + x t 1)) t := by
  simpa using hasDerivAt_coord_of_hasDerivAt (hx.hasDerivAt t) 0

/-- Second coordinate ODE derivative `dx₁/dt = x₀ (ρ - x₂) - x₁` along a Lorenz solution. -/
theorem IsLorenzSolution.hasDerivAt_coord₁ {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) (t : ℝ) :
    HasDerivAt (fun s ↦ x s 1) (x t 0 * (lorenzRho - x t 2) - x t 1) t := by
  simpa using hasDerivAt_coord_of_hasDerivAt (hx.hasDerivAt t) 1

/-- Third coordinate ODE derivative `dx₂/dt = x₀ x₁ - β x₂` along a Lorenz solution. -/
theorem IsLorenzSolution.hasDerivAt_coord₂ {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) (t : ℝ) :
    HasDerivAt (fun s ↦ x s 2) (x t 0 * x t 1 - lorenzBeta * x t 2) t := by
  simpa using hasDerivAt_coord_of_hasDerivAt (hx.hasDerivAt t) 2

/-- Predicate asserting that `x : ℝ → EuclideanSpace ℝ (Fin 3)` solves the Lorenz initial value
problem on the experiment time horizon `[0, 15]`. -/
def IsLorenzSolutionOn (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsIvpSolutionOn 15
    (fun state (_ : Unit) ↦ lorenzField lorenzSigma lorenzRho lorenzBeta state)
    lorenzInit (fun t _ ↦ x t)

/-- Definitional unfolding of `IsLorenzSolutionOn`. -/
theorem isLorenzSolutionOn_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLorenzSolutionOn x =
      IsIvpSolutionOn 15
        (fun state (_ : Unit) ↦ lorenzField lorenzSigma lorenzRho lorenzBeta state)
        lorenzInit (fun t _ ↦ x t) :=
  (rfl)

/-- Characterization of `IsLorenzSolutionOn` by restricted differentiability on `[0, 15]` along
`lorenzField` and initial value `x 0 = lorenzInit`. -/
@[simp, grind =]
theorem isLorenzSolutionOn_iff (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLorenzSolutionOn x ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 15,
        HasDerivWithinAt x (lorenzField lorenzSigma lorenzRho lorenzBeta (x t))
          (Set.Icc (0 : ℝ) 15) t) ∧
        x 0 = lorenzInit := by
  rw [isLorenzSolutionOn_def, isIvpSolutionOn_iff]
  simp

/-- Restricted derivative along the Lorenz vector field on `[0, 15]`. -/
theorem IsLorenzSolutionOn.hasDerivWithinAt {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolutionOn x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 15) :
    HasDerivWithinAt x (lorenzField lorenzSigma lorenzRho lorenzBeta (x t))
      (Set.Icc (0 : ℝ) 15) t :=
  (isLorenzSolutionOn_iff x).mp hx |>.1 t ht

/-- Initial condition `x 0 = lorenzInit` for a Lorenz solution on `[0, 15]`. -/
theorem IsLorenzSolutionOn.initial {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolutionOn x) :
    x 0 = lorenzInit :=
  (isLorenzSolutionOn_iff x).mp hx |>.2

/-- Interior derivative along the Lorenz vector field for `t ∈ (0, 15)`. -/
theorem IsLorenzSolutionOn.hasDerivAt_of_mem_Ioo {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolutionOn x) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 15) :
    HasDerivAt x (lorenzField lorenzSigma lorenzRho lorenzBeta (x t)) t :=
  (isLorenzSolutionOn_def x ▸ hx).hasDerivAt_of_mem_Ioo () ht

/-- Every global Lorenz solution restricts to a Lorenz solution on `[0, 15]`. -/
theorem IsLorenzSolution.isLorenzSolutionOn {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsLorenzSolution x) :
    IsLorenzSolutionOn x := by
  rw [isLorenzSolutionOn_def]
  exact IsIvpSolution.isIvpSolutionOn (isLorenzSolution_def x ▸ hx) 15

/-- Smoothness (`C^∞`) of the Lorenz vector field `lorenzField σ ρ β`. -/
theorem contDiff_lorenzField (σ ρ β : ℝ) : ContDiff ℝ ⊤ (lorenzField σ ρ β) := by
  have hdef : lorenzField σ ρ β = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦
        if i = 0 then σ * (-x 0 + x 1)
        else if i = 1 then x 0 * (ρ - x 2) - x 1
        else x 0 * x 1 - β * x 2) :=
    funext (lorenzField_def σ ρ β)
  rw [hdef]
  have hpi : ContDiff ℝ ⊤ (fun (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) ↦
      if i = 0 then σ * (-x 0 + x 1)
      else if i = 1 then x 0 * (ρ - x 2) - x 1
      else x 0 * x 1 - β * x 2) := by
    rw [contDiff_pi]
    intro i
    have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff
    have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).contDiff
    have hc2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).contDiff
    fin_cases i
    · simpa using contDiff_const.mul (hc0.neg.add hc1)
    · simpa using (hc0.mul (contDiff_const.sub hc2)).sub hc1
    · simpa using (hc0.mul hc1).sub (contDiff_const.mul hc2)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  exact e.toContinuousLinearMap.contDiff.comp hpi

end LorenzODE

/-! ### 2. Section 4 Experimental Setup & Joint Intended-Domain Non-Vacuity -/

section ExperimentalSetup

/-- Observation operator `𝒪(x) = (x₁, x₂, x₃)ᵀ` for the Lorenz numerical experiment. -/
def lorenzObs : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.id

/-- Definitional unfolding of `lorenzObs`. -/
theorem lorenzObs_def :
    lorenzObs = (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  (rfl)

/-- Pointwise evaluation of `lorenzObs`. -/
@[simp, grind =]
theorem lorenzObs_apply (x : EuclideanSpace ℝ (Fin 3)) : lorenzObs x = x :=
  (rfl)

/-- Evaluating `obsMapAt lorenzObs i` on `solutionMap x t θ` yields `x (t i) θ`. -/
theorem obsMapAt_lorenzObs_solutionMap {Θ : Type*} {N : ℕ}
    (x : ℝ → Θ → EuclideanSpace ℝ (Fin 3)) (t : Fin N → ℝ) (θ : Θ) (i : Fin N) :
    obsMapAt lorenzObs i (solutionMap x t θ) = x (t i) θ := by
  rw [obsMapAt_solutionMap, lorenzObs_apply]

/-- Observation noise covariance `Γ = diag(0.05², 0.01², 0.05²)` for the Lorenz experiment. -/
def lorenzGamma : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ if i = 1 then (0.01 : ℝ) ^ 2 else (0.05 : ℝ) ^ 2)

/-- Definitional unfolding of `lorenzGamma`. -/
theorem lorenzGamma_def :
    lorenzGamma =
      Matrix.diagonal (fun i : Fin 3 ↦ if i = 1 then (0.01 : ℝ) ^ 2 else (0.05 : ℝ) ^ 2) :=
  (rfl)

/-- Positive definiteness of `lorenzGamma`. -/
theorem lorenzGamma_posDef : lorenzGamma.PosDef := by
  rw [lorenzGamma_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Symmetry of `lorenzGamma`. -/
theorem lorenzGamma_isSymm : lorenzGamma.IsSymm := by
  rw [lorenzGamma_def]
  exact Matrix.isSymm_diagonal _

/-- Observation time grid `tᵢ = 0.05 i` for `i : Fin 300`, spanning `[0, 14.95] ⊆ [0, 15]`. -/
def lorenzObsTime (i : Fin 300) : ℝ :=
  (i : ℝ) * (0.05 : ℝ)

/-- Definitional unfolding of `lorenzObsTime`. -/
theorem lorenzObsTime_def (i : Fin 300) : lorenzObsTime i = (i : ℝ) * (0.05 : ℝ) :=
  (rfl)

/-- Strict monotonicity of the observation time grid `lorenzObsTime`. -/
theorem strictMono_lorenzObsTime : StrictMono lorenzObsTime := by
  intro i j hij
  rw [lorenzObsTime_def, lorenzObsTime_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) (by norm_num)

/-- Nonnegativity of every observation time in `lorenzObsTime`. -/
theorem lorenzObsTime_nonneg (i : Fin 300) : 0 ≤ lorenzObsTime i := by
  rw [lorenzObsTime_def]
  positivity

/-- Upper bound `lorenzObsTime i ≤ 15` across all `300` observation times (`tᵢ ≤ 14.95 ≤ 15`). -/
theorem lorenzObsTime_le_fifteen (i : Fin 300) : lorenzObsTime i ≤ 15 := by
  rw [lorenzObsTime_def]
  have hi : (i : ℝ) ≤ 299 := by
    exact_mod_cast Nat.le_pred_of_lt i.isLt
  nlinarith

/-- Every observation time `lorenzObsTime i` lies in the compact interval `[0, 15]`. -/
theorem lorenzObsTime_mem_Icc_fifteen (i : Fin 300) :
    lorenzObsTime i ∈ Set.Icc (0 : ℝ) 15 :=
  ⟨lorenzObsTime_nonneg i, lorenzObsTime_le_fifteen i⟩

/-- The Lorenz observation times `lorenzObsTime` form a valid observation grid
`0 ≤ t₀ < ⋯ < t₂₉₉`. -/
theorem isObsTimeGrid_lorenzObsTime : IsObsTimeGrid lorenzObsTime :=
  (isObsTimeGrid_iff lorenzObsTime).mpr ⟨lorenzObsTime_nonneg, strictMono_lorenzObsTime⟩

/-- Evaluating `obsMapAt lorenzObs i` on the Lorenz solution map at grid time `lorenzObsTime i`
yields `x (lorenzObsTime i)`. -/
theorem obsMapAt_lorenzObs_lorenzObsTime (x : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 300) :
    obsMapAt lorenzObs i (solutionMap (fun t (_ : Unit) ↦ x t) lorenzObsTime ()) =
      x (lorenzObsTime i) :=
  obsMapAt_lorenzObs_solutionMap (fun t _ ↦ x t) lorenzObsTime () i

/-- Uniform block sizes `kᵢ = 3` across the `100` Wishart blocks of the Lorenz experiment. -/
def lorenzBlockSize : Fin 100 → ℕ :=
  fun _ ↦ 3

/-- Definitional unfolding of `lorenzBlockSize`. -/
theorem lorenzBlockSize_def : lorenzBlockSize = fun _ : Fin 100 ↦ 3 :=
  (rfl)

/-- Evaluation of `lorenzBlockSize` on each block index. -/
@[simp, grind =]
theorem lorenzBlockSize_apply (i : Fin 100) : lorenzBlockSize i = 3 :=
  (rfl)

/-- Total number of observations across the `100` blocks:
`∑ i : Fin 100, lorenzBlockSize i = 300`. -/
theorem sum_lorenzBlockSize : ∑ i : Fin 100, lorenzBlockSize i = 300 := by
  simp

private lemma isBlockLoewnerMonotone_lorenzSigmaBlock :
    IsBlockLoewnerMonotone
      (fun i : Fin 100 ↦ ((i.1 + 1 : ℝ) * (0.01 : ℝ)) • lorenzGamma) := by
  rw [isBlockLoewnerMonotone_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hc : (0 : ℝ) ≤ (i.1 + 1 : ℝ) * (0.01 : ℝ) := by positivity
    exact lorenzGamma_posDef.posSemidef.smul hc
  · rw [Matrix.le_iff]
    have hdiff :
        ((j.1 + 1 : ℝ) * (0.01 : ℝ)) • lorenzGamma -
          ((i.1 + 1 : ℝ) * (0.01 : ℝ)) • lorenzGamma =
          (((j.1 : ℝ) - (i.1 : ℝ)) * (0.01 : ℝ)) • lorenzGamma := by
      rw [← sub_smul]
      congr 1
      ring
    have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    have hc : (0 : ℝ) ≤ ((j.1 : ℝ) - (i.1 : ℝ)) * (0.01 : ℝ) := by nlinarith
    rw [hdiff]
    exact lorenzGamma_posDef.posSemidef.smul hc

/-- Joint intended-domain non-vacuity witness on the Section 4 Lorenz dimensions (`p = 3`,
`N = 300`, `n = 100`, `kᵢ = 3`), verifying the observation time grid on `[0, 15]`, positive
definiteness of `lorenzGamma`, block and sequence Loewner monotonicity of a `3 × 3`
piecewise-constant discretization error covariance family `SigmaBlock`, chain primal feasibility
for `(3)`, rooted DAG structure of `chainDigraph 100`, and DAG primal feasibility for `(4)`. -/
theorem lorenz_intendedDomain_witness :
    let SigmaBlock : Fin 100 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun i ↦ ((i.1 + 1 : ℝ) * (0.01 : ℝ)) • lorenzGamma
    let QDag : Fin 101 → Matrix (Fin 3) (Fin 3) ℝ :=
      Fin.cases lorenzGamma (fun i ↦ lorenzGamma + SigmaBlock i)
    IsObsTimeGrid lorenzObsTime ∧
      (∀ i : Fin 300, lorenzObsTime i ∈ Set.Icc (0 : ℝ) 15) ∧
      lorenzGamma.PosDef ∧
      IsBlockLoewnerMonotone SigmaBlock ∧
      IsLoewnerMonotoneCov
        (fun r : Fin (∑ i, lorenzBlockSize i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) ∧
      chainPrimalFeasible lorenzGamma (fun i ↦ lorenzGamma + SigmaBlock i) ∧
      IsRootedDag (chainDigraph 100) ∧
      dagPrimalFeasible (chainDigraph 100) lorenzGamma QDag ∧
      ∀ v : Fin 101, (QDag v).PosDef := by
  intro SigmaBlock QDag
  have hBlock : IsBlockLoewnerMonotone SigmaBlock := isBlockLoewnerMonotone_lorenzSigmaBlock
  have hk : ∀ i : Fin 100, 0 < lorenzBlockSize i := fun i ↦ by simp
  have hSeq : IsLoewnerMonotoneCov
      (fun r : Fin (∑ i, lorenzBlockSize i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) :=
    (isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff lorenzBlockSize hk SigmaBlock).mpr hBlock
  have hChain : chainPrimalFeasible lorenzGamma (fun i ↦ lorenzGamma + SigmaBlock i) :=
    (chainPrimalFeasible_add_iff lorenzGamma_posDef.posSemidef SigmaBlock).mpr hBlock
  have hDag : IsRootedDag (chainDigraph 100) := isRootedDag_chainDigraph 100
  have hDagFeas : dagPrimalFeasible (chainDigraph 100) lorenzGamma QDag := by
    rw [dagPrimalFeasible_chainDigraph_iff lorenzGamma_posDef.posSemidef]
    obtain ⟨hpsd, hΓle, hmono⟩ := (chainPrimalFeasible_iff lorenzGamma _).mp hChain
    exact ⟨rfl, hpsd, hΓle, hmono⟩
  have hPosDef : ∀ v : Fin 101, (QDag v).PosDef :=
    fun v ↦ (posDef_of_dagPrimalFeasible hDag lorenzGamma_posDef hDagFeas v).2
  exact ⟨isObsTimeGrid_lorenzObsTime, lorenzObsTime_mem_Icc_fifteen, lorenzGamma_posDef,
    hBlock, hSeq, hChain, hDag, hDagFeas, hPosDef⟩

end ExperimentalSetup

/-! ### 3. Diamond Rooted DAG Witness -/

section DiamondDag

/-- Four-vertex diamond digraph on `Fin 4` with directed arcs `0 → 1`, `0 → 2`, `1 → 3`, and
`2 → 3`. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `diamondDigraph`. -/
theorem diamondDigraph_def :
    diamondDigraph =
      ⟨fun u v : Fin 4 ↦
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ :=
  (rfl)

/-- Adjacency characterization for `diamondDigraph`. -/
@[simp, grind =]
theorem diamondDigraph_adj (u v : Fin 4) :
    diamondDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) :=
  .rfl

/-- `diamondDigraph` is a rooted DAG on `Fin 4`. -/
theorem isRootedDag_diamondDigraph : IsRootedDag diamondDigraph := by
  rw [isRootedDag_iff]
  refine ⟨?_, ?_⟩
  · exact Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ by
        rw [diamondDigraph_adj] at h
        fin_cases u <;> fin_cases v <;> simp_all [Fin.lt_def]⟩
  · intro v
    fin_cases v
    · exact .refl
    · exact .single (by simp)
    · exact .single (by simp)
    · exact (Relation.ReflTransGen.single (by simp : diamondDigraph.Adj 0 1)).tail (by simp)

/-- `diamondDigraph` is distinct from `chainDigraph 3` on `Fin 4`. -/
theorem diamondDigraph_ne_chainDigraph : diamondDigraph ≠ chainDigraph 3 := by
  intro heq
  have hadj : (chainDigraph 3).Adj 0 2 := heq ▸ (by simp : diamondDigraph.Adj 0 2)
  rw [chainDigraph_adj] at hadj
  norm_num at hadj

/-- Non-degenerate `3 × 3` primal witness showing that Section 3's rooted DAG framework `(4)`
(`diamondDigraph`) strictly generalizes chain graphs (`chainDigraph 3`): it admits a
positive-definite primal-feasible family `Q : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ` rooted at
`lorenzGamma` whose incomparable diamond branches `Q 1` and `Q 2` satisfy neither `Q 1 ≤ Q 2` nor
`Q 2 ≤ Q 1`. -/
theorem diamondDigraph_primal_witness :
    let d₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0)
    let d₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal (fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0)
    let Q : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![lorenzGamma, lorenzGamma + d₁, lorenzGamma + d₂, lorenzGamma + d₁ + d₂]
    IsRootedDag diamondDigraph ∧
      dagPrimalFeasible diamondDigraph lorenzGamma Q ∧
      (∀ v : Fin 4, (Q v).PosDef) ∧
      ¬ (Q 1 ≤ Q 2) ∧ ¬ (Q 2 ≤ Q 1) ∧
      ¬ dagPrimalFeasible (chainDigraph 3) lorenzGamma Q := by
  intro d₁ d₂ Q
  have hd₁_psd : d₁.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hd₂_psd : d₂.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ0 : Q 0 = lorenzGamma := rfl
  have hQpsd : ∀ v : Fin 4, (Q v).PosSemidef := by
    intro v
    fin_cases v
    · exact lorenzGamma_posDef.posSemidef
    · exact lorenzGamma_posDef.posSemidef.add hd₁_psd
    · exact lorenzGamma_posDef.posSemidef.add hd₂_psd
    · exact (lorenzGamma_posDef.posSemidef.add hd₁_psd).add hd₂_psd
  have hQadj : ∀ u v : Fin 4, diamondDigraph.Adj u v → Q u ≤ Q v := by
    intro u v huv
    rw [diamondDigraph_adj] at huv
    rw [Matrix.le_iff]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Q] using hd₁_psd
    · simpa [Q] using hd₂_psd
    · have hsub : Q 3 - Q 1 = d₂ := by
        ext i j
        simp [Q, add_assoc]
      rw [hsub]
      exact hd₂_psd
    · have hsub : Q 3 - Q 2 = d₁ := by
        ext i j
        simp [Q]
      rw [hsub]
      exact hd₁_psd
  have hFeas : dagPrimalFeasible diamondDigraph lorenzGamma Q :=
    (dagPrimalFeasible_iff).mpr ⟨hQ0, hQpsd, hQadj⟩
  have hPosDef : ∀ v : Fin 4, (Q v).PosDef :=
    fun v ↦ (posDef_of_dagPrimalFeasible isRootedDag_diamondDigraph lorenzGamma_posDef hFeas v).2
  have hnot12 : ¬ (Q 1 ≤ Q 2) := by
    intro h12
    have hdiag := (Matrix.le_iff.mp h12).diag_nonneg (i := 0)
    simp [Q, d₁, d₂] at hdiag
    norm_num at hdiag
  have hnot21 : ¬ (Q 2 ≤ Q 1) := by
    intro h21
    have hdiag := (Matrix.le_iff.mp h21).diag_nonneg (i := 1)
    simp [Q, d₁, d₂] at hdiag
    norm_num at hdiag
  have hnotChain : ¬ dagPrimalFeasible (chainDigraph 3) lorenzGamma Q := by
    intro hChain
    have hadj : (chainDigraph 3).Adj 1 2 := by
      rw [chainDigraph_adj]
      norm_num
    exact hnot12 (((dagPrimalFeasible_iff).mp hChain).2.2 1 2 hadj)
  exact ⟨isRootedDag_diamondDigraph, hFeas, hPosDef, hnot12, hnot21, hnotChain⟩

end DiamondDag

/-! ### 4. Subproblem Optimality and Confidence Ellipse Embracing Witnesses -/

section Witnesses

/-- Non-degenerate `3 × 3` block-coordinate subproblem witness on the Lorenz base covariance
`lorenzGamma` and block degree of freedom `k = 3`, verifying feasibility and global optimality of
`subproblemOneSol` and `subproblemTwoSol`. -/
theorem lorenz_subproblem_witness :
    let Γ := lorenzGamma
    let k : ℝ := (lorenzBlockSize 0 : ℝ)
    let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • Γ
    let B : Matrix (Fin 3) (Fin 3) ℝ := Γ
    subproblemOneFeasible k k A B (subproblemOneSol k k A B) ∧
      IsMaxOn (subproblemOneObj k k A B) {Y | subproblemOneFeasible k k A B Y}
        (subproblemOneSol k k A B) ∧
      subproblemTwoFeasible k B (subproblemTwoSol Γ k B) ∧
      IsMaxOn (subproblemTwoObj Γ k B) {Y | subproblemTwoFeasible k B Y}
        (subproblemTwoSol Γ k B) := by
  intro Γ k A B
  have hk : 0 < k := by
    simp [k]
  have hB_symm : B.IsSymm := lorenzGamma_isSymm
  have hA_symm : A.IsSymm := hB_symm.smul 2
  have hB_pd : B.PosDef := lorenzGamma_posDef
  have hA_pd : A.PosDef := hB_pd.smul (by norm_num)
  have hfeas1 : ∃ Y₀, subproblemOneFeasible k k A B Y₀ := by
    refine ⟨0, (subproblemOneFeasible_iff k k A B 0).mpr ⟨Matrix.PosSemidef.zero, ?_, ?_⟩⟩
    · simpa only [sub_zero] using hA_pd.smul hk
    · simpa only [add_zero] using hB_pd.smul hk
  exact ⟨subproblemOneSol_feasible hk hk hA_symm hB_symm hfeas1,
    subproblemOneSol_isMaxOn hk hk hA_symm hB_symm hfeas1,
    subproblemTwoSol_feasible hB_pd hk hB_symm,
    subproblemTwoSol_isMaxOn hB_pd hk hB_symm⟩

/-- Non-degenerate `3 × 3` projected confidence ellipse embracing witness for the Lorenz
experiment covariances `lorenzGamma + SigmaBlock i`: for every pair of distinct coordinates
`a ≠ b`, all block indices `i ≤ j`, and every level `0 ≤ c`, the `2 × 2` projected confidence
ellipse at block `j` embraces the projected confidence ellipse at block `i`. -/
theorem lorenz_confidenceEllipse_embracing_witness :
    let SigmaBlock : Fin 100 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun i ↦ ((i.1 + 1 : ℝ) * (0.01 : ℝ)) • lorenzGamma
    IsBlockLoewnerMonotone SigmaBlock ∧
      (∀ i : Fin 100, (lorenzGamma + SigmaBlock i).PosDef) ∧
      (∀ (a b : Fin 3), a ≠ b → ∀ i : Fin 100,
        (submatrix2x2 (lorenzGamma + SigmaBlock i) a b).PosDef) ∧
      ∀ (a b : Fin 3), a ≠ b → ∀ (i j : Fin 100), i ≤ j → ∀ (c : ℝ), 0 ≤ c →
        confidenceEllipse (submatrix2x2 (lorenzGamma + SigmaBlock i) a b) c ⊆
          confidenceEllipse (submatrix2x2 (lorenzGamma + SigmaBlock j) a b) c := by
  intro SigmaBlock
  have hBlock : IsBlockLoewnerMonotone SigmaBlock := isBlockLoewnerMonotone_lorenzSigmaBlock
  have hpsd := (isBlockLoewnerMonotone_iff SigmaBlock).mp hBlock |>.1
  have hQ_pd : ∀ i : Fin 100, (lorenzGamma + SigmaBlock i).PosDef :=
    fun i ↦ lorenzGamma_posDef.add_posSemidef (hpsd i)
  have hSub_pd : ∀ (a b : Fin 3), a ≠ b → ∀ i : Fin 100,
      (submatrix2x2 (lorenzGamma + SigmaBlock i) a b).PosDef :=
    fun _ _ hab i ↦ posDef_submatrix2x2 (hQ_pd i) hab
  have hSub : ∀ (a b : Fin 3), a ≠ b → ∀ (i j : Fin 100), i ≤ j → ∀ (c : ℝ), 0 ≤ c →
      confidenceEllipse (submatrix2x2 (lorenzGamma + SigmaBlock i) a b) c ⊆
        confidenceEllipse (submatrix2x2 (lorenzGamma + SigmaBlock j) a b) c :=
    fun _ _ hab _ _ hij _ hc ↦ confidenceEllipse_submatrix2x2_subset_of_isBlockLoewnerMonotone
      lorenzGamma_posDef hBlock hab hij hc
  exact ⟨hBlock, hQ_pd, hSub_pd, hSub⟩

end Witnesses

end

end Papers.arxiv_2306_04084
