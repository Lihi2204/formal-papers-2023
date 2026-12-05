module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

/-!
# Mathematical Model, Equilibria, and Control Definitions for an HIV/AIDS Epidemic System

This module formalizes the core mathematical definitions of `arXiv:2304.08251v1`
(*Stability analysis and optimal control of an HIV/AIDS epidemic model* by Nouar Chorfi,
Salem Abdelmalek, and Samir Bendoukha):

* The four-compartment population vector $x = (S, I_1, I_2, A)$ in
  `EuclideanSpace ℝ (Fin 4)` and total population $N = S + I_1 + I_2 + A$ (Eq. (2.1)).
* The force of infection $\beta_m$ (Eq. (2.3)) and the fourth-order HIV/AIDS transmission
  ODE vector field (Eq. (2.2)).
* The epidemiologically feasible region $\Upsilon \subseteq \mathbb{R}_+^4$ (Eq. (3.10)).
* The disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$, the next-generation matrices
  $F(E_0)$ and $V(E_0)$ (Eqs. (4.9)–(4.11)), the basic reproduction number
  $R_0 = \zeta_1 + \zeta_2 + \zeta_3 + \zeta_4$ (Eq. (4.12)), and the endemic equilibrium
  $E_1 = (S^*, I_1^*, I_2^*, A^*)$ (Eqs. (4.5)–(4.8)).
* The three-control HIV/AIDS system (Eq. (6.1)), the quadratic cost functional $J(u_1, u_2, u_3)$
  (Eq. (6.3)), the admissible control set $U$, the Pontryagin Hamiltonian $H$ (Eq. (8.1)),
  the adjoint ODE vector field (Eq. (8.2)), and the projected optimality map
  (Eqs. (8.4)–(8.6)).

## Main declarations

* `Papers.arxiv_2304_08251.hivState`, `Papers.arxiv_2304_08251.totalPop`
* `Papers.arxiv_2304_08251.infectionForce`, `Papers.arxiv_2304_08251.hivVectorField`
* `Papers.arxiv_2304_08251.feasibleRegion`, `Papers.arxiv_2304_08251.diseaseFreeEq`
* `Papers.arxiv_2304_08251.nextGenF`, `Papers.arxiv_2304_08251.nextGenV`,
  `Papers.arxiv_2304_08251.nextGenVInv`, `Papers.arxiv_2304_08251.basicReprodNumber`
* `Papers.arxiv_2304_08251.endemicCoeffB1`, `Papers.arxiv_2304_08251.endemicCoeffB0`,
  `Papers.arxiv_2304_08251.endemicBetaM`, `Papers.arxiv_2304_08251.endemicEq`
* `Papers.arxiv_2304_08251.controlledHivField`, `Papers.arxiv_2304_08251.controlObjective`,
  `Papers.arxiv_2304_08251.admissibleControlSet`, `Papers.arxiv_2304_08251.controlHamiltonian`,
  `Papers.arxiv_2304_08251.adjointVectorField`,
  `Papers.arxiv_2304_08251.optimalControlCharacterization`

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 2, Eqs. (2.1)–(2.3) (L102, L105–118, L121–123):
    `totalPop`, `infectionForce`, `hivVectorField`.
  - Section 3.2, Eq. (3.10) (L211–218, L260–265): `feasibleRegion`.
  - Section 4, Eqs. (4.9)–(4.12) (L360–408), Eqs. (4.5)–(4.8) (L308–340):
    `diseaseFreeEq`, `nextGenF`, `nextGenV`, `nextGenVInv`, `nextGenVInvPaper`,
    `reprodZeta1`, `reprodZeta2`, `reprodZeta3`, `reprodZeta4`, `basicReprodNumber`,
    `endemicCoeffB1`, `endemicCoeffB0`, `endemicBetaM`, `endemicStateOfBeta`, `endemicEq`.
  - Section 6, Eqs. (6.1), (6.3) (L697–708, L715–718, L733–737):
    `controlledHivField`, `controlRunningCost`, `controlObjective`, `controlValueBox`,
    `admissibleControlSet`.
  - Section 8, Eqs. (8.1)–(8.2), (8.4)–(8.6) (L819–825, L838–854, L863–873):
    `controlHamiltonian`, `adjointVectorField`, `optimalControlCharacterization`.

See `README.md` (`## Formalization Notes` §1) for discussion of the row-3 cofactors of
$\det(V)\,V^{-1}$ in Eq. (4.11) and the comparison between `nextGenVInvPaper` and `nextGenVInv`
in `Equilibria.lean`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2304_08251

/-! ### Section 2: Compartmental State Vector, Force of Infection, and Uncontrolled ODE System -/

/-- Construct a four-compartment state vector `(S, I₁, I₂, A)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def hivState (S I₁ I₂ A : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![S, I₁, I₂, A]

theorem hivState_def (S I₁ I₂ A : ℝ) :
    hivState S I₁ I₂ A = WithLp.toLp 2 ![S, I₁, I₂, A] := by rfl

@[simp]
theorem hivState_apply_zero (S I₁ I₂ A : ℝ) : hivState S I₁ I₂ A 0 = S := by rfl

@[simp]
theorem hivState_apply_one (S I₁ I₂ A : ℝ) : hivState S I₁ I₂ A 1 = I₁ := by rfl

@[simp]
theorem hivState_apply_two (S I₁ I₂ A : ℝ) : hivState S I₁ I₂ A 2 = I₂ := by rfl

@[simp]
theorem hivState_apply_three (S I₁ I₂ A : ℝ) : hivState S I₁ I₂ A 3 = A := by rfl

/-- Construct a three-component control vector `(u₁, u₂, u₃)` in `Fin 3 → ℝ`. -/
def controlVec (u₁ u₂ u₃ : ℝ) : Fin 3 → ℝ :=
  ![u₁, u₂, u₃]

theorem controlVec_def (u₁ u₂ u₃ : ℝ) : controlVec u₁ u₂ u₃ = ![u₁, u₂, u₃] := by rfl

@[simp]
theorem controlVec_apply_zero (u₁ u₂ u₃ : ℝ) : controlVec u₁ u₂ u₃ 0 = u₁ := by rfl

@[simp]
theorem controlVec_apply_one (u₁ u₂ u₃ : ℝ) : controlVec u₁ u₂ u₃ 1 = u₂ := by rfl

@[simp]
theorem controlVec_apply_two (u₁ u₂ u₃ : ℝ) : controlVec u₁ u₂ u₃ 2 = u₃ := by rfl

/-- Total population $N = S + I_1 + I_2 + A$ (equation (2.01), `Corr_paper_ODE.tex:102`). -/
def totalPop (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 + x 1 + x 2 + x 3

theorem totalPop_def (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 := by rfl

@[simp]
theorem totalPop_apply (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 := by rfl

theorem totalPop_hivState (S I₁ I₂ A : ℝ) :
    totalPop (hivState S I₁ I₂ A) = S + I₁ + I₂ + A := by rfl

/-- Effective contact rate $\Lambda_i = (1 - u_1) \beta_i c_i$ (`Corr_paper_ODE.tex:440-445`). -/
def contactRate (u₁ β c : ℝ) : ℝ :=
  (1 - u₁) * β * c

theorem contactRate_def (u₁ β c : ℝ) : contactRate u₁ β c = (1 - u₁) * β * c := by rfl

@[simp]
theorem contactRate_apply (u₁ β c : ℝ) : contactRate u₁ β c = (1 - u₁) * β * c := by rfl

/-- Weighted infectious contact numerator $\beta_1 c_1 I_1 + \beta_2 c_2 I_2 + \beta_3 c_3 A$
appearing in equation (2.0) (`Corr_paper_ODE.tex:121-123`). -/
def weightedInfectious (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3

theorem weightedInfectious_def (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x =
      β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3 := by rfl

@[simp]
theorem weightedInfectious_apply (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x =
      β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3 := by rfl

/-- Force of infection
$\beta_m = \frac{(1 - u_1)(\beta_1 c_1 I_1 + \beta_2 c_2 I_2 + \beta_3 c_3 A)}{N}$
(equation (2.0), `Corr_paper_ODE.tex:121-123`). -/
noncomputable def infectionForce (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x / totalPop x

theorem infectionForce_def (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x =
      (1 - u₁) * (β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) /
        (x 0 + x 1 + x 2 + x 3) := by rfl

@[simp]
theorem infectionForce_apply (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x =
      (1 - u₁) * (β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) / totalPop x := by rfl

/-- Fourth-order HIV/AIDS ODE system vector field (equation (2.02),
`Corr_paper_ODE.tex:105-118`). -/
noncomputable def hivVectorField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let βm := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x
  hivState
    (Q₀ - βm * x 0 - μ * x 0)
    (βm * x 0 - (θ + μ + δ) * x 1)
    (θ * x 1 - (δ + μ + π) * x 2)
    (δ * x 1 + δ * x 2 + π * x 2 - (α + μ) * x 3)

theorem hivVectorField_def (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x =
      hivState
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 - μ * x 0)
        (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 - (θ + μ + δ) * x 1)
        (θ * x 1 - (δ + μ + π) * x 2)
        (δ * x 1 + δ * x 2 + π * x 2 - (α + μ) * x 3) := by rfl

@[simp]
theorem hivVectorField_apply_zero (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 0 =
      Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 - μ * x 0 := by rfl

@[simp]
theorem hivVectorField_apply_one (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 1 =
      infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 - (θ + μ + δ) * x 1 := by rfl

@[simp]
theorem hivVectorField_apply_two (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 2 =
      θ * x 1 - (δ + μ + π) * x 2 := by rfl

@[simp]
theorem hivVectorField_apply_three (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 3 =
      δ * x 1 + δ * x 2 + π * x 2 - (α + μ) * x 3 := by rfl

/-- Epidemiologically feasible region
$\Upsilon = \{(S, I_1, I_2, A) \in \mathbb{R}_+^4 : S + I_1 + I_2 + A \le Q_0 / \mu\}$
(equation (2.04), `Corr_paper_ODE.tex:211-218, 260-265`). -/
def feasibleRegion (Q₀ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x ∈ ODE.nonnegOrthant (Fin 4) | totalPop x ≤ Q₀ / μ}

theorem feasibleRegion_def (Q₀ μ : ℝ) :
    feasibleRegion Q₀ μ = {x ∈ ODE.nonnegOrthant (Fin 4) | totalPop x ≤ Q₀ / μ} := by rfl

@[simp]
theorem mem_feasibleRegion_iff {Q₀ μ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ feasibleRegion Q₀ μ ↔ (∀ i : Fin 4, 0 ≤ x i) ∧ totalPop x ≤ Q₀ / μ := by
  simp [feasibleRegion, ODE.mem_nonnegOrthant_iff]

/-! ### Section 4: Equilibria, Next-Generation Matrices, and Basic Reproduction Number $R_0$ -/

/-- Disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ (`Corr_paper_ODE.tex:278-279`). -/
noncomputable def diseaseFreeEq (Q₀ μ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  hivState (Q₀ / μ) 0 0 0

theorem diseaseFreeEq_def (Q₀ μ : ℝ) :
    diseaseFreeEq Q₀ μ = hivState (Q₀ / μ) 0 0 0 := by rfl

@[simp]
theorem diseaseFreeEq_apply_zero (Q₀ μ : ℝ) : diseaseFreeEq Q₀ μ 0 = Q₀ / μ := by rfl

@[simp]
theorem diseaseFreeEq_apply_one (Q₀ μ : ℝ) : diseaseFreeEq Q₀ μ 1 = 0 := by rfl

@[simp]
theorem diseaseFreeEq_apply_two (Q₀ μ : ℝ) : diseaseFreeEq Q₀ μ 2 = 0 := by rfl

@[simp]
theorem diseaseFreeEq_apply_three (Q₀ μ : ℝ) : diseaseFreeEq Q₀ μ 3 = 0 := by rfl

theorem totalPop_diseaseFreeEq (Q₀ μ : ℝ) :
    totalPop (diseaseFreeEq Q₀ μ) = Q₀ / μ := by
  simp [diseaseFreeEq]

/-- Next-generation new-infection matrix $F(E_0)$ (equation (2.10),
`Corr_paper_ODE.tex:360-367`). -/
def nextGenF (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 - u₁) * β₁ * c₁, (1 - u₁) * β₂ * c₂, (1 - u₁) * β₃ * c₃],
              ![0, 0, 0],
              ![0, 0, 0]]

theorem nextGenF_def (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) :
    nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ =
      Matrix.of ![![(1 - u₁) * β₁ * c₁, (1 - u₁) * β₂ * c₂, (1 - u₁) * β₃ * c₃],
                  ![0, 0, 0],
                  ![0, 0, 0]] := by rfl

/-- Next-generation transition matrix $V(E_0)$ (equation (2.11),
`Corr_paper_ODE.tex:371-377`). -/
def nextGenV (θ π δ α μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![θ + δ + μ, 0, 0],
              ![-θ, δ + μ + π, 0],
              ![-δ, -(δ + π), α + μ]]

theorem nextGenV_def (θ π δ α μ : ℝ) :
    nextGenV θ π δ α μ =
      Matrix.of ![![θ + δ + μ, 0, 0],
                  ![-θ, δ + μ + π, 0],
                  ![-δ, -(δ + π), α + μ]] := by rfl

/-- Exact inverse matrix $V(E_0)^{-1}$ (repairing the row-3 cofactor display typos
$\delta(\theta + \mu + \pi) \to \delta(\delta + \mu + \pi)$ in entry `(2, 0)` and
$(\delta + \pi)(\delta + \mu + \pi) \to (\delta + \pi)(\theta + \delta + \mu)$ in entry `(2, 1)`
of Eq. (4.11), `Corr_paper_ODE.tex:382-391`). -/
noncomputable def nextGenVInv (θ π δ α μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let detV := (θ + δ + μ) * (δ + μ + π) * (α + μ)
  (1 / detV) •
    Matrix.of ![![(δ + μ + π) * (α + μ), 0, 0],
                ![θ * (α + μ), (θ + δ + μ) * (α + μ), 0],
                ![θ * (δ + π) + δ * (δ + μ + π), (δ + π) * (θ + δ + μ),
                  (θ + δ + μ) * (δ + μ + π)]]

theorem nextGenVInv_def (θ π δ α μ : ℝ) :
    nextGenVInv θ π δ α μ =
      ((1 / ((θ + δ + μ) * (δ + μ + π) * (α + μ))) •
        Matrix.of ![![(δ + μ + π) * (α + μ), 0, 0],
                    ![θ * (α + μ), (θ + δ + μ) * (α + μ), 0],
                    ![θ * (δ + π) + δ * (δ + μ + π), (δ + π) * (θ + δ + μ),
                      (θ + δ + μ) * (δ + μ + π)]]) := by rfl

/-- Verbatim printed matrix display in Eq. (4.11) (`Corr_paper_ODE.tex:382-391`), which writes
$\theta(\delta + \pi) + \delta(\theta + \mu + \pi)$ in entry `(2, 0)`. -/
noncomputable def nextGenVInvPaper (θ π δ α μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let detV := (θ + δ + μ) * (δ + μ + π) * (α + μ)
  (1 / detV) •
    Matrix.of ![![(δ + μ + π) * (α + μ), 0, 0],
                ![θ * (α + μ), (θ + δ + μ) * (α + μ), 0],
                ![θ * (δ + π) + δ * (θ + μ + π), (δ + π) * (δ + μ + π),
                  (θ + δ + μ) * (δ + μ + π)]]

theorem nextGenVInvPaper_def (θ π δ α μ : ℝ) :
    nextGenVInvPaper θ π δ α μ =
      ((1 / ((θ + δ + μ) * (δ + μ + π) * (α + μ))) •
        Matrix.of ![![(δ + μ + π) * (α + μ), 0, 0],
                    ![θ * (α + μ), (θ + δ + μ) * (α + μ), 0],
                    ![θ * (δ + π) + δ * (θ + μ + π), (δ + π) * (δ + μ + π),
                      (θ + δ + μ) * (δ + μ + π)]]) := by rfl

/-- First reproduction number component
$\zeta_1 = \frac{(1 - u_1)\beta_1 c_1}{\theta + \delta + \mu}$ (`Corr_paper_ODE.tex:399-400`). -/
noncomputable def reprodZeta1 (β₁ c₁ θ δ μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₁ * c₁ / (θ + δ + μ)

theorem reprodZeta1_def (β₁ c₁ θ δ μ u₁ : ℝ) :
    reprodZeta1 β₁ c₁ θ δ μ u₁ = (1 - u₁) * β₁ * c₁ / (θ + δ + μ) := by rfl

@[simp]
theorem reprodZeta1_apply (β₁ c₁ θ δ μ u₁ : ℝ) :
    reprodZeta1 β₁ c₁ θ δ μ u₁ = (1 - u₁) * β₁ * c₁ / (θ + δ + μ) := by rfl

/-- Second reproduction number component
$\zeta_2 = \frac{(1 - u_1)\beta_2 c_2 \theta}{(\theta + \delta + \mu)(\delta + \mu + \pi)}$
(`Corr_paper_ODE.tex:401-402`). -/
noncomputable def reprodZeta2 (β₂ c₂ θ π δ μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₂ * c₂ * θ / ((θ + δ + μ) * (δ + μ + π))

theorem reprodZeta2_def (β₂ c₂ θ π δ μ u₁ : ℝ) :
    reprodZeta2 β₂ c₂ θ π δ μ u₁ =
      (1 - u₁) * β₂ * c₂ * θ / ((θ + δ + μ) * (δ + μ + π)) := by rfl

@[simp]
theorem reprodZeta2_apply (β₂ c₂ θ π δ μ u₁ : ℝ) :
    reprodZeta2 β₂ c₂ θ π δ μ u₁ =
      (1 - u₁) * β₂ * c₂ * θ / ((θ + δ + μ) * (δ + μ + π)) := by rfl

/-- Third reproduction number component
$\zeta_3 = \frac{(1 - u_1)\beta_3 c_3 \theta(\delta + \pi)}{B C E}$ where
$B = \theta + \delta + \mu, C = \delta + \mu + \pi, E = \alpha + \mu$
(`Corr_paper_ODE.tex:403-405`). -/
noncomputable def reprodZeta3 (β₃ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₃ * c₃ * θ * (δ + π) / ((θ + δ + μ) * (δ + μ + π) * (α + μ))

theorem reprodZeta3_def (β₃ c₃ θ π δ α μ u₁ : ℝ) :
    reprodZeta3 β₃ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ * θ * (δ + π) / ((θ + δ + μ) * (δ + μ + π) * (α + μ)) := by rfl

@[simp]
theorem reprodZeta3_apply (β₃ c₃ θ π δ α μ u₁ : ℝ) :
    reprodZeta3 β₃ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ * θ * (δ + π) / ((θ + δ + μ) * (δ + μ + π) * (α + μ)) := by rfl

/-- Fourth reproduction number component
$\zeta_4 = \frac{(1 - u_1)\beta_3 c_3 \delta}{(\theta + \delta + \mu)(\alpha + \mu)}$
(`Corr_paper_ODE.tex:406-407`). -/
noncomputable def reprodZeta4 (β₃ c₃ θ δ α μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₃ * c₃ * δ / ((θ + δ + μ) * (α + μ))

theorem reprodZeta4_def (β₃ c₃ θ δ α μ u₁ : ℝ) :
    reprodZeta4 β₃ c₃ θ δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ * δ / ((θ + δ + μ) * (α + μ)) := by rfl

@[simp]
theorem reprodZeta4_apply (β₃ c₃ θ δ α μ u₁ : ℝ) :
    reprodZeta4 β₃ c₃ θ δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ * δ / ((θ + δ + μ) * (α + μ)) := by rfl

/-- Basic reproduction number $R_0 = \zeta_1 + \zeta_2 + \zeta_3 + \zeta_4$
(Eq. (4.12), `Corr_paper_ODE.tex:395`). -/
noncomputable def basicReprodNumber (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  reprodZeta1 β₁ c₁ θ δ μ u₁ +
    reprodZeta2 β₂ c₂ θ π δ μ u₁ +
    reprodZeta3 β₃ c₃ θ π δ α μ u₁ +
    reprodZeta4 β₃ c₃ θ δ α μ u₁

theorem basicReprodNumber_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      reprodZeta1 β₁ c₁ θ δ μ u₁ +
        reprodZeta2 β₂ c₂ θ π δ μ u₁ +
        reprodZeta3 β₃ c₃ θ π δ α μ u₁ +
        reprodZeta4 β₃ c₃ θ δ α μ u₁ := by rfl

/-- Coefficient
$B_1 = (\delta + \alpha + \mu)(\theta + \mu + \delta) + \pi(\alpha + \delta + \mu + \theta)$
in Eq. (4.8) (`Corr_paper_ODE.tex:334`). -/
def endemicCoeffB1 (θ π δ α μ : ℝ) : ℝ :=
  (δ + α + μ) * (θ + μ + δ) + π * (α + δ + μ + θ)

theorem endemicCoeffB1_def (θ π δ α μ : ℝ) :
    endemicCoeffB1 θ π δ α μ = (δ + α + μ) * (θ + μ + δ) + π * (α + δ + μ + θ) := by rfl

@[simp]
theorem endemicCoeffB1_apply (θ π δ α μ : ℝ) :
    endemicCoeffB1 θ π δ α μ = (δ + α + μ) * (θ + μ + δ) + π * (α + δ + μ + θ) := by rfl

/-- Coefficient $B_0 = (\alpha + \mu)(\pi + \delta + \mu)(\delta + \theta + \mu)(1 - R_0)$
in Eq. (4.8) (`Corr_paper_ODE.tex:336-337`). -/
noncomputable def endemicCoeffB0 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (α + μ) * (π + δ + μ) * (δ + θ + μ) *
    (1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)

theorem endemicCoeffB0_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (α + μ) * (π + δ + μ) * (δ + θ + μ) *
        (1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

/-- Endemic force of infection $\beta_m^* = -B_0 / B_1$
(Eq. (4.7), `Corr_paper_ODE.tex:328`). -/
noncomputable def endemicBetaM (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  -endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ / endemicCoeffB1 θ π δ α μ

theorem endemicBetaM_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      -endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ / endemicCoeffB1 θ π δ α μ := by rfl

/-- Equilibrium state vector $(S^*, I_1^*, I_2^*, A^*)$ parameterized by $\beta_m^*$
(Eq. (4.5), `Corr_paper_ODE.tex:308-320`). -/
noncomputable def endemicStateOfBeta (Q₀ θ π δ α μ βm : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  hivState
    (Q₀ / (βm + μ))
    (Q₀ * βm / ((θ + δ + μ) * (βm + μ)))
    (Q₀ * βm * θ / ((θ + δ + μ) * (δ + μ + π) * (βm + μ)))
    (Q₀ * βm * ((π + δ) * (δ + θ) + δ * μ) /
      ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)))

theorem endemicStateOfBeta_def (Q₀ θ π δ α μ βm : ℝ) :
    endemicStateOfBeta Q₀ θ π δ α μ βm =
      hivState
        (Q₀ / (βm + μ))
        (Q₀ * βm / ((θ + δ + μ) * (βm + μ)))
        (Q₀ * βm * θ / ((θ + δ + μ) * (δ + μ + π) * (βm + μ)))
        (Q₀ * βm * ((π + δ) * (δ + θ) + δ * μ) /
          ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ))) := by rfl

@[simp]
theorem endemicStateOfBeta_apply_zero (Q₀ θ π δ α μ βm : ℝ) :
    endemicStateOfBeta Q₀ θ π δ α μ βm 0 = Q₀ / (βm + μ) := by rfl

@[simp]
theorem endemicStateOfBeta_apply_one (Q₀ θ π δ α μ βm : ℝ) :
    endemicStateOfBeta Q₀ θ π δ α μ βm 1 = Q₀ * βm / ((θ + δ + μ) * (βm + μ)) := by rfl

@[simp]
theorem endemicStateOfBeta_apply_two (Q₀ θ π δ α μ βm : ℝ) :
    endemicStateOfBeta Q₀ θ π δ α μ βm 2 =
      Q₀ * βm * θ / ((θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by rfl

@[simp]
theorem endemicStateOfBeta_apply_three (Q₀ θ π δ α μ βm : ℝ) :
    endemicStateOfBeta Q₀ θ π δ α μ βm 3 =
      Q₀ * βm * ((π + δ) * (δ + θ) + δ * μ) /
        ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by rfl

/-- Endemic equilibrium $E_1 = (S^*, I_1^*, I_2^*, A^*)$ of system (2.2)
(Eqs. (4.5)–(4.8), `Corr_paper_ODE.tex:281-283, 308-340`). -/
noncomputable def endemicEq (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  endemicStateOfBeta Q₀ θ π δ α μ (endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)

theorem endemicEq_def (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      endemicStateOfBeta Q₀ θ π δ α μ (endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

/-! ### Sections 6–8: Controlled HIV/AIDS System, Cost Functional, Hamiltonian, and Adjoint ODE -/

/-- Controlled HIV/AIDS ODE system vector field with controls $u = (u_1, u_2, u_3)$
(Eq. (6.1), `Corr_paper_ODE.tex:697-708`). -/
noncomputable def controlledHivField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let βm := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x
  hivState
    (Q₀ - βm * x 0 - μ * x 0)
    (βm * x 0 - (u 1 * θ + μ + δ) * x 1)
    (u 1 * θ * x 1 - (δ + μ + u 2 * π) * x 2)
    (δ * x 1 + δ * x 2 + u 2 * π * x 2 - (α + μ) * x 3)

theorem controlledHivField_def (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u =
      hivState
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 - μ * x 0)
        (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 - (u 1 * θ + μ + δ) * x 1)
        (u 1 * θ * x 1 - (δ + μ + u 2 * π) * x 2)
        (δ * x 1 + δ * x 2 + u 2 * π * x 2 - (α + μ) * x 3) := by rfl

@[simp]
theorem controlledHivField_apply_zero (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u 0 =
      Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 - μ * x 0 := by rfl

@[simp]
theorem controlledHivField_apply_one (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u 1 =
      infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 - (u 1 * θ + μ + δ) * x 1 := by rfl

@[simp]
theorem controlledHivField_apply_two (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u 2 =
      u 1 * θ * x 1 - (δ + μ + u 2 * π) * x 2 := by rfl

@[simp]
theorem controlledHivField_apply_three (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u 3 =
      δ * x 1 + δ * x 2 + u 2 * π * x 2 - (α + μ) * x 3 := by rfl

/-- Running cost integrand $L(x, u) = a I_1 + b_1 u_1^2 + b_2 u_2^2 + b_3 u_3^2$
(Eq. (6.3), `Corr_paper_ODE.tex:716-717, 791`). -/
def controlRunningCost (a b₁ b₂ b₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : ℝ :=
  a * x 1 + b₁ * (u 0) ^ 2 + b₂ * (u 1) ^ 2 + b₃ * (u 2) ^ 2

theorem controlRunningCost_def (a b₁ b₂ b₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlRunningCost a b₁ b₂ b₃ x u =
      a * x 1 + b₁ * (u 0) ^ 2 + b₂ * (u 1) ^ 2 + b₃ * (u 2) ^ 2 := by rfl

@[simp]
theorem controlRunningCost_apply (a b₁ b₂ b₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlRunningCost a b₁ b₂ b₃ x u =
      a * x 1 + b₁ * (u 0) ^ 2 + b₂ * (u 1) ^ 2 + b₃ * (u 2) ^ 2 := by rfl

/-- Objective functional
$J(u_1, u_2, u_3) = \int_0^T (a I_1(t) + b_1 u_1(t)^2 + b_2 u_2(t)^2 + b_3 u_3(t)^2)\,dt$
(Eq. (6.3), `Corr_paper_ODE.tex:716-717`). -/
noncomputable def controlObjective (a b₁ b₂ b₃ T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) (u : ℝ → (Fin 3 → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..T, controlRunningCost a b₁ b₂ b₃ (x t) (u t)

theorem controlObjective_def (a b₁ b₂ b₃ T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) (u : ℝ → (Fin 3 → ℝ)) :
    controlObjective a b₁ b₂ b₃ T x u =
      ∫ t in (0 : ℝ)..T, controlRunningCost a b₁ b₂ b₃ (x t) (u t) := by rfl

/-- Pointwise control constraint cube $[0, 1]^3 \subseteq \mathrm{Fin}\ 3 \to \mathbb{R}$
(`Corr_paper_ODE.tex:733-737`). -/
def controlValueBox : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1

theorem controlValueBox_def :
    controlValueBox = Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1 := by rfl

@[simp]
theorem mem_controlValueBox_iff {v : Fin 3 → ℝ} :
    v ∈ controlValueBox ↔ ∀ i : Fin 3, v i ∈ Icc (0 : ℝ) 1 := by
  simp [controlValueBox, Pi.le_def, forall_and]

/-- Admissible control set
$U = \{u : [0, T] \to \mathbb{R}^3 \mid u \text{ is measurable and } 0 \le u_i(t) \le 1\}$
on $[0, T]$ (`Corr_paper_ODE.tex:733-737`). -/
def admissibleControlSet (T : ℝ) : Set (ℝ → (Fin 3 → ℝ)) :=
  {u | AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, u t ∈ controlValueBox}

theorem admissibleControlSet_def (T : ℝ) :
    admissibleControlSet T =
      {u | AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, u t ∈ controlValueBox} := by rfl

@[simp]
theorem mem_admissibleControlSet_iff {T : ℝ} {u : ℝ → (Fin 3 → ℝ)} :
    u ∈ admissibleControlSet T ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, ∀ i : Fin 3, u t i ∈ Icc (0 : ℝ) 1 := by
  simp [admissibleControlSet]

/-- Pontryagin Hamiltonian $H(x, \lambda, u) = L(x, u) + \langle \lambda, F(x, u) \rangle$
(Eq. (8.1), `Corr_paper_ODE.tex:819-825`). -/
noncomputable def controlHamiltonian (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ y v ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ y v)
    (fun _ y v ↦ controlRunningCost a b₁ b₂ b₃ y v) 0 x lam u

theorem controlHamiltonian_def (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam u =
      Dynamics.pontryaginHamiltonian
        (fun _ y v ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ y v)
        (fun _ y v ↦ controlRunningCost a b₁ b₂ b₃ y v) 0 x lam u := by rfl

/-- Right-hand side of the adjoint ODE system (Eq. (8.2),
`Corr_paper_ODE.tex:838-854`). -/
noncomputable def adjointVectorField (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let N := totalPop x
  let βm := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x
  hivState
    ((βm - βm * x 0 / N) * (lam 0 - lam 1) + μ * lam 0)
    (((1 - u 0) * β₁ * c₁ * x 0 - βm * x 0) / N * (lam 0 - lam 1) +
      lam 1 * (u 1 * θ + μ + δ) - u 1 * θ * lam 2 - δ * lam 3 - a)
    (((1 - u 0) * β₂ * c₂ * x 0 - βm * x 0) / N * (lam 0 - lam 1) +
      lam 2 * (δ + μ + u 2 * π) - lam 3 * (δ + u 2 * π))
    (((1 - u 0) * β₃ * c₃ * x 0 - βm * x 0) / N * (lam 0 - lam 1) +
      lam 3 * (α + μ))

theorem adjointVectorField_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u =
      hivState
        ((infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 / totalPop x) *
            (lam 0 - lam 1) + μ * lam 0)
        (((1 - u 0) * β₁ * c₁ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
            (lam 0 - lam 1) +
          lam 1 * (u 1 * θ + μ + δ) - u 1 * θ * lam 2 - δ * lam 3 - a)
        (((1 - u 0) * β₂ * c₂ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
            (lam 0 - lam 1) +
          lam 2 * (δ + μ + u 2 * π) - lam 3 * (δ + u 2 * π))
        (((1 - u 0) * β₃ * c₃ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
            (lam 0 - lam 1) +
          lam 3 * (α + μ)) := by rfl

@[simp]
theorem adjointVectorField_apply_zero (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 0 =
      (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 / totalPop x) *
          (lam 0 - lam 1) + μ * lam 0 := by rfl

@[simp]
theorem adjointVectorField_apply_one (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 1 =
      ((1 - u 0) * β₁ * c₁ * x 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
          (lam 0 - lam 1) +
        lam 1 * (u 1 * θ + μ + δ) - u 1 * θ * lam 2 - δ * lam 3 - a := by rfl

@[simp]
theorem adjointVectorField_apply_two (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 2 =
      ((1 - u 0) * β₂ * c₂ * x 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
          (lam 0 - lam 1) +
        lam 2 * (δ + μ + u 2 * π) - lam 3 * (δ + u 2 * π) := by rfl

@[simp]
theorem adjointVectorField_apply_three (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 3 =
      ((1 - u 0) * β₃ * c₃ * x 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0) / totalPop x *
          (lam 0 - lam 1) +
        lam 3 * (α + μ) := by rfl

/-- Optimal control projection formulas $(u_1^*, u_2^*, u_3^*)$ in Eqs. (8.4)–(8.6)
(`Corr_paper_ODE.tex:863-873`). -/
noncomputable def optimalControlCharacterization (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  controlVec
    (max 0 (min 1
      ((β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / (2 * b₁ * totalPop x) *
        (lam 1 - lam 0))))
    (max 0 (min 1 (θ * x 1 * (lam 1 - lam 2) / (2 * b₂))))
    (max 0 (min 1 (π * x 2 * (lam 2 - lam 3) / (2 * b₃))))

theorem optimalControlCharacterization_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) :
    optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam =
      controlVec
        (max 0 (min 1
          ((β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / (2 * b₁ * totalPop x) *
            (lam 1 - lam 0))))
        (max 0 (min 1 (θ * x 1 * (lam 1 - lam 2) / (2 * b₂))))
        (max 0 (min 1 (π * x 2 * (lam 2 - lam 3) / (2 * b₃)))) := by rfl

@[simp]
theorem optimalControlCharacterization_apply_zero (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) :
    optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam 0 =
      max 0 (min 1
        ((β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / (2 * b₁ * totalPop x) *
          (lam 1 - lam 0))) := by rfl

@[simp]
theorem optimalControlCharacterization_apply_one (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) :
    optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam 1 =
      max 0 (min 1 (θ * x 1 * (lam 1 - lam 2) / (2 * b₂))) := by rfl

@[simp]
theorem optimalControlCharacterization_apply_two (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) :
    optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam 2 =
      max 0 (min 1 (π * x 2 * (lam 2 - lam 3) / (2 * b₃))) := by rfl

end Papers.arxiv_2304_08251
