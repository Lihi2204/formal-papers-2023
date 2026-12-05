module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Coccolo, Miguel A. F. Sanjuán,
   "Nonlinear delayed forcing drives a non-delayed Duffing oscillator", arXiv:2309.07512,
   https://arxiv.org/abs/2309.07512, DOI: https://doi.org/10.1016/j.cnsns.2023.107635. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RetardedEquation

/-!
# Coupled Delayed and Non-Delayed Duffing Oscillators

Formalization of the unidirectional continuous control coupling scheme, the coupled delayed driver
and non-delayed response Duffing equations, double-well potentials, equilibria, planar local
asymptotic stability, saddle instability, global forward well-posedness, and steady-state
displacement from Section 2 and Section 3 of Mattia Coccolo and Miguel A. F. Sanjuán,
*Nonlinear delayed forcing drives a non-delayed Duffing oscillator* (`arXiv:2309.07512`,
DOI `10.1016/j.cnsns.2023.107635`).

## Main declarations

* Standing parameters: `Papers.arxiv_2309_07512.paperMu`, `Papers.arxiv_2309_07512.paperAlpha`,
  `Papers.arxiv_2309_07512.paperGamma`, `Papers.arxiv_2309_07512.paperDriverInitPos`,
  `Papers.arxiv_2309_07512.paperDriverInitVel`, `Papers.arxiv_2309_07512.paperResponseInitPos`,
  `Papers.arxiv_2309_07512.paperResponseInitVel`, `Papers.arxiv_2309_07512.paperDriverConstHistory`,
  `Papers.arxiv_2309_07512.paperResponseInit`.
* Continuous control & Duffing vector fields: `Papers.arxiv_2309_07512.continuousControlField`,
  `Papers.arxiv_2309_07512.duffingCouplingMatrix`, `Papers.arxiv_2309_07512.duffingVectorField`,
  `coupledDuffingResponseField`, `driverDuffingField`,
  `Papers.arxiv_2309_07512.IsDriverDuffingSol`, `Papers.arxiv_2309_07512.IsCoupledResponseSol`,
  `Papers.arxiv_2309_07512.isCoupledResponseSol_zero_iff`,
  `Papers.arxiv_2309_07512.isCoupledResponseSol_const_iff`,
  `Papers.arxiv_2309_07512.IsDriverDuffingSol.hasDerivAt_pos_vel`,
  `Papers.arxiv_2309_07512.IsCoupledResponseSol.hasDerivAt_pos_vel`.
* Potentials & equilibria: `Papers.arxiv_2309_07512.driverPotential`,
  `Papers.arxiv_2309_07512.responsePotential`, `Papers.arxiv_2309_07512.hasDerivAt_driverPotential`,
  `Papers.arxiv_2309_07512.hasDerivAt_responsePotential`,
  `Papers.arxiv_2309_07512.tendsto_driverPotential_atTop`,
  `Papers.arxiv_2309_07512.tendsto_responsePotential_atTop`, `Papers.arxiv_2309_07512.driverEqPlus`,
  `Papers.arxiv_2309_07512.driverEqMinus`, `Papers.arxiv_2309_07512.duffingVectorField_eq_zero_iff`,
  `Papers.arxiv_2309_07512.driverDuffingField_const_eq_zero_iff`,
  `Papers.arxiv_2309_07512.abs_driverEqPlus_sub_paperDecimal_lt`.
* Stability & global well-posedness: `Papers.arxiv_2309_07512.duffingJacobian`,
  `Papers.arxiv_2309_07512.isLocallyAsymptoticallyStable_duffing_eq`,
  `Papers.arxiv_2309_07512.isLocallyAsymptoticallyStable_paperDuffing_eq`,
  `Papers.arxiv_2309_07512.charpoly_paperDuffing_stableFocus`,
  `Papers.arxiv_2309_07512.not_isLyapunovStable_duffing_zero`,
  `Papers.arxiv_2309_07512.coupledResponseEnergy`,
  `Papers.arxiv_2309_07512.existsUnique_global_duffing_sol`,
  `Papers.arxiv_2309_07512.existsUnique_global_coupled_const_sol`,
  `Papers.arxiv_2309_07512.const_isDriverDuffingSol`.
* Coupled steady states: `Papers.arxiv_2309_07512.exists_shifted_sameWell_equilibrium`,
  `Papers.arxiv_2309_07512.exists_shifted_oppositeWell_equilibrium`,
  `Papers.arxiv_2309_07512.exists_duffing_intendedDomain_witnesses`.

## Source correspondence

- Compiled TeX source (`Coccolo_Sanjuan_review_1.tex`, strictly before `\end{document}`):
  - Continuous control scheme (Sec. 2, Eq. (1)): `Papers.arxiv_2309_07512.continuousControlField`,
    `duffingCouplingMatrix`, `coupledDuffingResponseField_eq`.
  - Coupled Duffing driver/response equations (`\label{eq:1}`):
    `driverDuffingField`, `coupledDuffingResponseField`,
    `Papers.arxiv_2309_07512.IsDriverDuffingSol`, `Papers.arxiv_2309_07512.IsCoupledResponseSol`,
    `Papers.arxiv_2309_07512.IsDriverDuffingSol.hasDerivAt_pos_vel`,
    `Papers.arxiv_2309_07512.IsCoupledResponseSol.hasDerivAt_pos_vel`.
  - Repaired double-well potentials (`\label{eq:Pot}`): `Papers.arxiv_2309_07512.driverPotential`,
    `Papers.arxiv_2309_07512.responsePotential`.
  - Driver & response fixed points (`\label{eq:2}`, `\label{eq:3}`):
    `Papers.arxiv_2309_07512.driverEqPlus`, `Papers.arxiv_2309_07512.driverEqMinus`,
    `Papers.arxiv_2309_07512.duffingVectorField_eq_zero_iff`,
    `Papers.arxiv_2309_07512.driverDuffingField_const_eq_zero_iff`,
    `Papers.arxiv_2309_07512.isLocallyAsymptoticallyStable_duffing_eq`,
    `Papers.arxiv_2309_07512.not_isLyapunovStable_duffing_zero`.
  - Shifted response equilibria under steady driver (Sec. 3):
    `Papers.arxiv_2309_07512.exists_shifted_sameWell_equilibrium`,
    `Papers.arxiv_2309_07512.exists_shifted_oppositeWell_equilibrium`.
-/

@[expose] public section

open Filter Matrix Metric ODE Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_07512

/-! ### 1. Standing Parameter Values -/

section Parameters

/-- Standing linear viscous damping parameter `μ = 0.01`. -/
noncomputable def paperMu : ℝ := 1 / 100

/-- Standing Duffing cubic stiffness parameter `α = -1`. -/
def paperAlpha : ℝ := -1

/-- Standing driver delay feedback gain `γ = -0.5`. -/
noncomputable def paperGamma : ℝ := -1 / 2

/-- Standing constant driver initial position history `u₀ = 1`. -/
def paperDriverInitPos : ℝ := 1

/-- Standing constant driver initial velocity history `v₀ = 1`. -/
def paperDriverInitVel : ℝ := 1

/-- Standing initial response position `x₀ = 0.5`. -/
noncomputable def paperResponseInitPos : ℝ := 1 / 2

/-- Standing initial response velocity `y₀ = 0.5`. -/
noncomputable def paperResponseInitVel : ℝ := 1 / 2

theorem paperMu_def : paperMu = (1 / 100 : ℝ) := rfl
theorem paperAlpha_def : paperAlpha = (-1 : ℝ) := rfl
theorem paperGamma_def : paperGamma = (-1 / 2 : ℝ) := rfl
theorem paperDriverInitPos_def : paperDriverInitPos = (1 : ℝ) := rfl
theorem paperDriverInitVel_def : paperDriverInitVel = (1 : ℝ) := rfl
theorem paperResponseInitPos_def : paperResponseInitPos = (1 / 2 : ℝ) := rfl
theorem paperResponseInitVel_def : paperResponseInitVel = (1 / 2 : ℝ) := rfl

end Parameters

/-! ### 2. Continuous Control Coupling and Coupled Duffing Equations -/

section VectorFields

/-- **Continuous control coupling scheme**: modifies an autonomous vector field `G` on
`EuclideanSpace ℝ (Fin d)` by adding `C · (x₁ - x₂)`. -/
def continuousControlField {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  G x₂ + WithLp.toLp 2 (C *ᵥ (x₁.ofLp - x₂.ofLp))

theorem continuousControlField_def {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    continuousControlField G C x₁ x₂ = G x₂ + WithLp.toLp 2 (C *ᵥ (x₁.ofLp - x₂.ofLp)) := rfl

@[simp, grind =]
theorem continuousControlField_apply {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    continuousControlField G C x₁ x₂ i =
      G x₂ i + (C *ᵥ (x₁.ofLp - x₂.ofLp)) i := rfl

@[simp, grind =]
theorem continuousControlField_zero_matrix {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    continuousControlField G 0 x₁ x₂ = G x₂ := by
  ext i
  simp

/-- Planar coupling matrix `Cmat(C)` with single nonzero `(1, 0)`-entry equal to `C`, feeding the
position difference `x₁ - x₂` into the velocity equation. -/
def duffingCouplingMatrix (C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then C else 0

theorem duffingCouplingMatrix_def (C : ℝ) :
    duffingCouplingMatrix C = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then C else 0 := rfl

@[simp, grind =]
theorem duffingCouplingMatrix_apply (C : ℝ) (i j : Fin 2) :
    duffingCouplingMatrix C i j = if i = 1 ∧ j = 0 then C else 0 := rfl

@[simp, grind =]
theorem duffingCouplingMatrix_zero : duffingCouplingMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Uncoupled Duffing oscillator vector field `(x, v) ↦ (v, -μ v - α x (1 - x^2))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def duffingVectorField (μ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 1, -μ * y 1 - α * y 0 * (1 - y 0 ^ 2)]

theorem duffingVectorField_def (μ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    duffingVectorField μ α y = WithLp.toLp 2 ![y 1, -μ * y 1 - α * y 0 * (1 - y 0 ^ 2)] := rfl

@[simp, grind =]
theorem duffingVectorField_zero_apply (μ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    duffingVectorField μ α y 0 = y 1 := rfl

@[simp, grind =]
theorem duffingVectorField_one_apply (μ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    duffingVectorField μ α y 1 = -μ * y 1 - α * y 0 * (1 - y 0 ^ 2) := rfl

/-- Driven Duffing response vector field obtained by applying `continuousControlField` with
`duffingCouplingMatrix C` and scalar driving position `x₁`. -/
def coupledDuffingResponseField (μ α C x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  continuousControlField (duffingVectorField μ α) (duffingCouplingMatrix C)
    (WithLp.toLp 2 ![x₁, 0]) y

theorem coupledDuffingResponseField_def (μ α C x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledDuffingResponseField μ α C x₁ y =
      continuousControlField (duffingVectorField μ α) (duffingCouplingMatrix C)
        (WithLp.toLp 2 ![x₁, 0]) y := rfl

/-- Coordinate form of the coupled Duffing response vector field:
`(v₂, -μ v₂ - α x₂ (1 - x₂^2) + C (x₁ - x₂))`. -/
theorem coupledDuffingResponseField_eq (μ α C x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledDuffingResponseField μ α C x₁ y =
      WithLp.toLp 2 ![y 1, -μ * y 1 - α * y 0 * (1 - y 0 ^ 2) + C * (x₁ - y 0)] := by
  ext i
  fin_cases i
  · simp [coupledDuffingResponseField, Matrix.mulVec, dotProduct]
  · simp [coupledDuffingResponseField, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem coupledDuffingResponseField_zero_apply (μ α C x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledDuffingResponseField μ α C x₁ y 0 = y 1 := by
  rw [coupledDuffingResponseField_eq]
  rfl

@[simp, grind =]
theorem coupledDuffingResponseField_one_apply (μ α C x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledDuffingResponseField μ α C x₁ y 1 =
      -μ * y 1 - α * y 0 * (1 - y 0 ^ 2) + C * (x₁ - y 0) := by
  rw [coupledDuffingResponseField_eq]
  rfl

@[simp, grind =]
theorem coupledDuffingResponseField_zero (μ α x₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledDuffingResponseField μ α 0 x₁ y = duffingVectorField μ α y := by
  ext i
  fin_cases i <;> simp [coupledDuffingResponseField_eq]

/-- Time-delayed Duffing driver history functional
`φ ↦ (φ(0)₀', -μ φ(0)₁ - α φ(0)₀ (1 - φ(0)₀^2) - γ φ(-τ)₀)`. -/
def driverDuffingField (μ α γ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![φ 0 1, -μ * φ 0 1 - α * φ 0 0 * (1 - φ 0 0 ^ 2) - γ * φ (-τ) 0]

theorem driverDuffingField_def (μ α γ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    driverDuffingField μ α γ τ φ =
      WithLp.toLp 2 ![φ 0 1, -μ * φ 0 1 - α * φ 0 0 * (1 - φ 0 0 ^ 2) - γ * φ (-τ) 0] := rfl

@[simp, grind =]
theorem driverDuffingField_zero_apply (μ α γ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    driverDuffingField μ α γ τ φ 0 = φ 0 1 := rfl

@[simp, grind =]
theorem driverDuffingField_one_apply (μ α γ τ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    driverDuffingField μ α γ τ φ 1 =
      -μ * φ 0 1 - α * φ 0 0 * (1 - φ 0 0 ^ 2) - γ * φ (-τ) 0 := rfl

/-- Constant driver initial history `(u₀, v₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def driverConstHistory (u₀ v₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![u₀, v₀]

theorem driverConstHistory_def (u₀ v₀ : ℝ) :
    driverConstHistory u₀ v₀ = fun _ ↦ WithLp.toLp 2 ![u₀, v₀] := rfl

@[simp, grind =]
theorem driverConstHistory_apply (u₀ v₀ t : ℝ) :
    driverConstHistory u₀ v₀ t = WithLp.toLp 2 ![u₀, v₀] := rfl

/-- Standing driver constant history `(1, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def paperDriverConstHistory : ℝ → EuclideanSpace ℝ (Fin 2) :=
  driverConstHistory paperDriverInitPos paperDriverInitVel

/-- Standing response initial state `(0.5, 0.5)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def paperResponseInit : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![paperResponseInitPos, paperResponseInitVel]

theorem paperDriverConstHistory_def :
    paperDriverConstHistory = driverConstHistory paperDriverInitPos paperDriverInitVel := rfl

theorem paperResponseInit_def :
    paperResponseInit = WithLp.toLp 2 ![paperResponseInitPos, paperResponseInitVel] := rfl

/-- Global solution of the time-delayed Duffing driver system from initial history `φ`. -/
def IsDriverDuffingSol (μ α γ τ : ℝ) (φ x : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsGlobalRetardedSol τ (driverDuffingField μ α γ τ) φ x

theorem isDriverDuffingSol_def (μ α γ τ : ℝ) (φ x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsDriverDuffingSol μ α γ τ φ x =
      IsGlobalRetardedSol τ (driverDuffingField μ α γ τ) φ x := rfl

@[grind =]
theorem isDriverDuffingSol_iff {μ α γ τ : ℝ} {φ x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsDriverDuffingSol μ α γ τ φ x ↔
      IsGlobalRetardedSol τ (driverDuffingField μ α γ τ) φ x := Iff.rfl

/-- Global forward solution of the coupled Duffing response system driven by `x₁ : ℝ → ℝ`
starting at `y₀ : EuclideanSpace ℝ (Fin 2)`. -/
def IsCoupledResponseSol (μ α C : ℝ) (x₁ : ℝ → ℝ) (y₀ : EuclideanSpace ℝ (Fin 2))
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  y 0 = y₀ ∧ ContinuousOn y (Ici 0) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt y (coupledDuffingResponseField μ α C (x₁ t) (y t)) (Ici 0) t

theorem isCoupledResponseSol_def (μ α C : ℝ) (x₁ : ℝ → ℝ) (y₀ : EuclideanSpace ℝ (Fin 2))
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledResponseSol μ α C x₁ y₀ y = (y 0 = y₀ ∧ ContinuousOn y (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt y (coupledDuffingResponseField μ α C (x₁ t) (y t)) (Ici 0) t) :=
  rfl

@[grind =]
theorem isCoupledResponseSol_iff {μ α C : ℝ} {x₁ : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledResponseSol μ α C x₁ y₀ y ↔ y 0 = y₀ ∧ ContinuousOn y (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt y (coupledDuffingResponseField μ α C (x₁ t) (y t)) (Ici 0) t :=
  Iff.rfl

/-- At `C = 0`, `IsCoupledResponseSol` reduces to an autonomous global forward
solution of `Papers.arxiv_2309_07512.duffingVectorField`. -/
theorem isCoupledResponseSol_zero_iff {μ α : ℝ} {x₁ : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledResponseSol μ α 0 x₁ y₀ y ↔
      IsGlobalForwardODESol (duffingVectorField μ α) univ y₀ y := by
  simp only [isCoupledResponseSol_iff, coupledDuffingResponseField_zero, isGlobalForwardODESol_iff,
    mem_univ, implies_true, true_and]
  exact ⟨fun ⟨h0, _, hd⟩ ↦ ⟨h0, hd⟩, fun ⟨h0, hd⟩ ↦
    ⟨h0, fun _ ht ↦ (hd _ ht).continuousWithinAt, hd⟩⟩

/-- When the driver position `x₁` is constant `c`, `Papers.arxiv_2309_07512.IsCoupledResponseSol`
reduces to an autonomous global forward solution of
`Papers.arxiv_2309_07512.coupledDuffingResponseField`. -/
theorem isCoupledResponseSol_const_iff {μ α C c : ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledResponseSol μ α C (fun _ ↦ c) y₀ y ↔
      IsGlobalForwardODESol (coupledDuffingResponseField μ α C c) univ y₀ y := by
  simp only [isCoupledResponseSol_iff, isGlobalForwardODESol_iff, mem_univ, implies_true, true_and]
  exact ⟨fun ⟨h0, _, hd⟩ ↦ ⟨h0, hd⟩, fun ⟨h0, hd⟩ ↦
    ⟨h0, fun _ ht ↦ (hd _ ht).continuousWithinAt, hd⟩⟩

private lemma hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ x s i) (v i) t :=
  (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

/-- Scalar second-order DDE derivatives on `(0, ∞)` extracted from any phase-space solution of
`Papers.arxiv_2309_07512.IsDriverDuffingSol`. -/
theorem IsDriverDuffingSol.hasDerivAt_pos_vel {μ α γ τ : ℝ}
    {φ u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : IsDriverDuffingSol μ α γ τ φ u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ u s 0) (u t 1) t ∧
      HasDerivAt (fun s ↦ u s 1)
        (-μ * u t 1 - γ * u (t - τ) 0 - α * u t 0 * (1 - u t 0 ^ 2)) t ∧
      HasDerivAt (deriv (fun s ↦ u s 0))
        (-μ * deriv (fun s ↦ u s 0) t - γ * u (t - τ) 0 - α * u t 0 * (1 - u t 0 ^ 2)) t := by
  rw [isDriverDuffingSol_iff] at hu
  have hd := hu.hasDerivAt ht
  have hd0 : HasDerivAt (fun s ↦ u s 0) (u t 1) t := by
    simpa [historySegment_apply] using hasDerivAt_coord hd 0
  have hd1 : HasDerivAt (fun s ↦ u s 1)
      (-μ * u t 1 - γ * u (t - τ) 0 - α * u t 0 * (1 - u t 0 ^ 2)) t := by
    refine (hasDerivAt_coord hd 1).congr_deriv ?_
    simp [driverDuffingField_one_apply, historySegment_apply, sub_eq_add_neg, add_assoc]
    ring
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), deriv (fun r ↦ u r 0) s = u s 1 := fun s hs ↦ by
    have hds := hu.hasDerivAt hs
    have hds0 : HasDerivAt (fun r ↦ u r 0) (u s 1) s := by
      simpa [historySegment_apply] using hasDerivAt_coord hds 0
    exact hds0.deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ u s 0))
      (-μ * deriv (fun s ↦ u s 0) t - γ * u (t - τ) 0 - α * u t 0 * (1 - u t 0 ^ 2)) t := by
    rw [hcongr t ht]
    exact hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hcongr)
  exact ⟨hd0, hd1, hd2⟩

/-- Scalar second-order ODE derivatives on `(0, ∞)` extracted from any phase-space solution of
`Papers.arxiv_2309_07512.IsCoupledResponseSol`. -/
theorem IsCoupledResponseSol.hasDerivAt_pos_vel {μ α C : ℝ} {x₁ : ℝ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsCoupledResponseSol μ α C x₁ y₀ y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ y s 0) (y t 1) t ∧
      HasDerivAt (fun s ↦ y s 1)
        (-μ * y t 1 - α * y t 0 * (1 - y t 0 ^ 2) + C * (x₁ t - y t 0)) t ∧
      HasDerivAt (deriv (fun s ↦ y s 0))
        (-μ * deriv (fun s ↦ y s 0) t - α * y t 0 * (1 - y t 0 ^ 2) + C * (x₁ t - y t 0)) t := by
  rw [isCoupledResponseSol_iff] at hy
  have hd : HasDerivAt y (coupledDuffingResponseField μ α C (x₁ t) (y t)) t :=
    (hy.2.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hd0 : HasDerivAt (fun s ↦ y s 0) (y t 1) t := by
    simpa [coupledDuffingResponseField_zero_apply] using hasDerivAt_coord hd 0
  have hd1 : HasDerivAt (fun s ↦ y s 1)
      (-μ * y t 1 - α * y t 0 * (1 - y t 0 ^ 2) + C * (x₁ t - y t 0)) t := by
    refine (hasDerivAt_coord hd 1).congr_deriv ?_
    simp [coupledDuffingResponseField_one_apply]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), deriv (fun r ↦ y r 0) s = y s 1 := fun s hs ↦ by
    have hds : HasDerivAt y (coupledDuffingResponseField μ α C (x₁ s) (y s)) s :=
      (hy.2.2 s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hds0 : HasDerivAt (fun r ↦ y r 0) (y s 1) s := by
      simpa [coupledDuffingResponseField_zero_apply] using hasDerivAt_coord hds 0
    exact hds0.deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ y s 0))
      (-μ * deriv (fun s ↦ y s 0) t - α * y t 0 * (1 - y t 0 ^ 2) + C * (x₁ t - y t 0)) t := by
    rw [hcongr t ht]
    exact hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hcongr)
  exact ⟨hd0, hd1, hd2⟩

end VectorFields

/-! ### 3. Repaired Double-Well Potentials and Equilibria -/

section PotentialsAndEquilibria

/-- Repaired driver potential
`V_DS(x) = α x ^ 2 / 2 - α x ^ 4 / 4 + γ x ^ 2 / 2` matching the static restoring force
`-γ x - α x (1 - x ^ 2) = -V_DS'(x)`. -/
noncomputable def driverPotential (α γ x : ℝ) : ℝ :=
  α * x ^ 2 / 2 - α * x ^ 4 / 4 + γ * x ^ 2 / 2

/-- Repaired response potential
`V_RS(x) = α x ^ 2 / 2 - α x ^ 4 / 4` matching `-α x (1 - x ^ 2) = -V_RS'(x)`. -/
noncomputable def responsePotential (α x : ℝ) : ℝ :=
  α * x ^ 2 / 2 - α * x ^ 4 / 4

theorem driverPotential_def (α γ x : ℝ) :
    driverPotential α γ x = α * x ^ 2 / 2 - α * x ^ 4 / 4 + γ * x ^ 2 / 2 := rfl

theorem responsePotential_def (α x : ℝ) :
    responsePotential α x = α * x ^ 2 / 2 - α * x ^ 4 / 4 := rfl

@[simp, grind =]
theorem driverPotential_zero_gamma (α x : ℝ) : driverPotential α 0 x = responsePotential α x := by
  simp [driverPotential, responsePotential]

/-- Exact derivative of the repaired driver potential:
`V_DS'(x) = γ x + α x (1 - x ^ 2)`. -/
theorem hasDerivAt_driverPotential (α γ x : ℝ) :
    HasDerivAt (driverPotential α γ) (γ * x + α * x * (1 - x ^ 2)) x := by
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hcomb := (((hx2.const_mul α).div_const 2).sub ((hx4.const_mul α).div_const 4)).add
    ((hx2.const_mul γ).div_const 2)
  refine hcomb.congr_deriv ?_
  ring

/-- Exact derivative of the repaired response potential:
`V_RS'(x) = α x (1 - x ^ 2)`. -/
theorem hasDerivAt_responsePotential (α x : ℝ) :
    HasDerivAt (responsePotential α) (α * x * (1 - x ^ 2)) x := by
  have h := (hasDerivAt_driverPotential α 0 x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (driverPotential_zero_gamma α t).symm)
  exact h.congr_deriv (by ring)

/-- Coercivity of the driver potential as `|x| → ∞` when `α < 0`. -/
theorem tendsto_driverPotential_atTop {α : ℝ} (hα : α < 0) (γ : ℝ) :
    Tendsto (driverPotential α γ) atTop atTop ∧ Tendsto (driverPotential α γ) atBot atTop := by
  have hα_pos : 0 < -α := neg_pos.mpr hα
  have hlow : ∀ x : ℝ, (-α) / 8 * x ^ 4 + (-((α + γ) ^ 2 / (-α) / 2)) ≤
      driverPotential α γ x := fun x ↦ by
    rw [driverPotential_def]
    have hsq : 0 ≤ (-α) / 8 * (x ^ 2 - 2 * (α + γ) / α) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hne1 : α ≠ 0 := hα.ne
    have hne2 : -α ≠ 0 := hα_pos.ne'
    have hcalc : (-α) / 8 * (x ^ 2 - 2 * (α + γ) / α) ^ 2 =
        (α * x ^ 2 / 2 - α * x ^ 4 / 4 + γ * x ^ 2 / 2) -
          ((-α) / 8 * x ^ 4 + (-((α + γ) ^ 2 / (-α) / 2))) := by
      field_simp [hne1, hne2]
      ring
    linarith
  have ht_top : Tendsto (fun x : ℝ ↦ (-α) / 8 * x ^ 4 + (-((α + γ) ^ 2 / (-α) / 2)))
      atTop atTop :=
    tendsto_atTop_add_const_right atTop _
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_mul_atTop (by positivity))
  have ht_bot : Tendsto (fun x : ℝ ↦ (-α) / 8 * x ^ 4 + (-((α + γ) ^ 2 / (-α) / 2)))
      atBot atTop := by
    have h4 : Tendsto (fun x : ℝ ↦ x ^ 4) atBot atTop := by
      refine (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_neg_atBot_atTop |>.congr ?_
      intro x
      dsimp
      ring
    exact tendsto_atTop_add_const_right atBot _ (h4.const_mul_atTop (by positivity))
  exact ⟨tendsto_atTop_mono hlow ht_top, tendsto_atTop_mono hlow ht_bot⟩

/-- Coercivity of the response potential as `|x| → ∞` when `α < 0`. -/
theorem tendsto_responsePotential_atTop {α : ℝ} (hα : α < 0) :
    Tendsto (responsePotential α) atTop atTop ∧ Tendsto (responsePotential α) atBot atTop := by
  have h := tendsto_driverPotential_atTop hα 0
  refine ⟨h.1.congr fun x ↦ driverPotential_zero_gamma α x,
    h.2.congr fun x ↦ driverPotential_zero_gamma α x⟩

/-- Positive nonzero driver equilibrium `√((α + γ) / α)`. -/
noncomputable def driverEqPlus (α γ : ℝ) : ℝ :=
  Real.sqrt ((α + γ) / α)

/-- Negative nonzero driver equilibrium `-√((α + γ) / α)`. -/
noncomputable def driverEqMinus (α γ : ℝ) : ℝ :=
  -Real.sqrt ((α + γ) / α)

theorem driverEqPlus_def (α γ : ℝ) : driverEqPlus α γ = Real.sqrt ((α + γ) / α) := rfl
theorem driverEqMinus_def (α γ : ℝ) : driverEqMinus α γ = -Real.sqrt ((α + γ) / α) := rfl

/-- Exact algebraic classification of equilibria of the uncoupled Duffing vector field. -/
theorem duffingVectorField_eq_zero_iff {μ α : ℝ} (hα : α ≠ 0) (x v : ℝ) :
    duffingVectorField μ α (WithLp.toLp 2 ![x, v]) = 0 ↔
      v = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  simp only [duffingVectorField, WithLp.ext_iff]
  constructor
  · intro h
    have h0 : v = 0 := by simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h
    have h1 : -μ * v - α * x * (1 - x ^ 2) = 0 := by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 1) h
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    have hfac : α * (x * (1 - x ^ 2)) = 0 := by linarith
    refine ⟨h0, ?_⟩
    rcases mul_eq_zero.mp hfac with ha0 | hmul
    · exact False.elim (hα ha0)
    · rcases mul_eq_zero.mp hmul with rfl | hsq
      · exact Or.inl rfl
      · have hx2 : x ^ 2 = 1 ^ 2 := by linarith
        exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hx2)
  · rintro ⟨rfl, hx⟩
    ext i
    fin_cases i
    · simp
    · change -μ * 0 - α * x * (1 - x ^ 2) = 0
      rcases hx with rfl | rfl | rfl <;> ring

/-- Exact algebraic classification of constant-history equilibria of the delayed Duffing driver. -/
theorem driverDuffingField_const_eq_zero_iff {μ α γ τ : ℝ} (hα : α ≠ 0)
    (hpos : 0 < (α + γ) / α) (x v : ℝ) :
    driverDuffingField μ α γ τ (fun _ ↦ WithLp.toLp 2 ![x, v]) = 0 ↔
      v = 0 ∧ (x = 0 ∨ x = driverEqPlus α γ ∨ x = driverEqMinus α γ) := by
  simp only [driverDuffingField, WithLp.ext_iff]
  have hsq : Real.sqrt ((α + γ) / α) ^ 2 = (α + γ) / α := Real.sq_sqrt hpos.le
  constructor
  · intro h
    have h0 : v = 0 := by simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h
    have h1 : -μ * v - α * x * (1 - x ^ 2) - γ * x = 0 := by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 1) h
    rw [h0, mul_zero, zero_sub] at h1
    have hfac : x * (α * x ^ 2 - (α + γ)) = 0 := by linarith
    refine ⟨h0, ?_⟩
    rcases mul_eq_zero.mp hfac with rfl | hquad
    · exact Or.inl rfl
    · have hx2 : x ^ 2 = driverEqPlus α γ ^ 2 := by
        rw [driverEqPlus_def, hsq]
        field_simp [hα]
        linarith
      exact Or.inr (by
        rw [driverEqPlus_def, driverEqMinus_def]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2)
  · rintro ⟨rfl, hx⟩
    ext i
    fin_cases i
    · simp
    · change -μ * 0 - α * x * (1 - x ^ 2) - γ * x = 0
      rcases hx with rfl | rfl | rfl
      · ring
      · rw [driverEqPlus_def]
        have hmul : α * Real.sqrt ((α + γ) / α) ^ 2 = α + γ := by
          rw [hsq]; exact mul_div_cancel₀ _ hα
        linear_combination Real.sqrt ((α + γ) / α) * hmul
      · rw [driverEqMinus_def]
        have hmul : α * Real.sqrt ((α + γ) / α) ^ 2 = α + γ := by
          rw [hsq]; exact mul_div_cancel₀ _ hα
        linear_combination -Real.sqrt ((α + γ) / α) * hmul

/-- At the standing parameters `α = -1, γ = -0.5`, `driverEqPlus` evaluates to `√(3 / 2)`
and lies in `(1.224, 1.225)` within `10⁻³` of `1.225`. -/
theorem abs_driverEqPlus_sub_paperDecimal_lt :
    driverEqPlus paperAlpha paperGamma = Real.sqrt (3 / 2) ∧
      (1224 / 1000 : ℝ) < driverEqPlus paperAlpha paperGamma ∧
      driverEqPlus paperAlpha paperGamma < (1225 / 1000 : ℝ) ∧
      |driverEqPlus paperAlpha paperGamma - (1225 / 1000 : ℝ)| < 1 / 1000 := by
  have heq : driverEqPlus paperAlpha paperGamma = Real.sqrt (3 / 2) := by
    rw [driverEqPlus_def, paperAlpha_def, paperGamma_def]
    congr 1
    norm_num
  have hlo : (1224 / 1000 : ℝ) < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (3 / 2) < (1225 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨heq, heq ▸ hlo, heq ▸ hhi, ?_⟩
  rw [heq, abs_sub_lt_iff]
  constructor <;> linarith

end PotentialsAndEquilibria

/-! ### 4. Planar Stability of Equilibria and Global Forward Well-Posedness -/

section PlanarStabilityAndWellPosedness

private noncomputable def e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)

/-- Jacobian matrix of `Papers.arxiv_2309_07512.duffingVectorField μ α` at `(x₀, 0)`:
`[[0, 1], [-α (1 - 3 x₀^2), -μ]]`. -/
noncomputable def duffingJacobian (μ α x₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -α * (1 - 3 * x₀ ^ 2) else -μ)

theorem duffingJacobian_def (μ α x₀ : ℝ) :
    duffingJacobian μ α x₀ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -α * (1 - 3 * x₀ ^ 2) else -μ) := rfl

@[simp, grind =]
theorem duffingJacobian_trace (μ α x₀ : ℝ) : (duffingJacobian μ α x₀).trace = -μ := by
  simp [duffingJacobian, Matrix.trace_fin_two]

@[simp, grind =]
theorem duffingJacobian_det (μ α x₀ : ℝ) :
    (duffingJacobian μ α x₀).det = α * (1 - 3 * x₀ ^ 2) := by
  simp [duffingJacobian, Matrix.det_fin_two]

private def duffingFinTwo (μ α : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then v 1 else -μ * v 1 - α * v 0 * (1 - v 0 ^ 2)

private lemma duffingFinTwo_eq_conj (μ α : ℝ) (v : Fin 2 → ℝ) :
    duffingFinTwo μ α v = e2 (duffingVectorField μ α (e2.symm v)) := by
  ext i
  fin_cases i <;> rfl

private lemma duffingFinTwo_eq_zero (μ α : ℝ) {x₀ : ℝ}
    (hx₀ : α * x₀ * (1 - x₀ ^ 2) = 0) :
    duffingFinTwo μ α (fun i ↦ if i = 0 then x₀ else 0) = 0 := by
  ext i
  fin_cases i
  · simp [duffingFinTwo]
  · simp [duffingFinTwo, hx₀]

private lemma contDiff_duffingFinTwo (μ α : ℝ) : ContDiff ℝ 1 (duffingFinTwo μ α) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
  · have h0 : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ v 0) :=
      (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ v 1) :=
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    dsimp [duffingFinTwo]
    fun_prop

private lemma hasFDerivAt_duffingFinTwo (μ α x₀ : ℝ) :
    HasFDerivAt (duffingFinTwo μ α) (duffingJacobian μ α x₀).mulVecLin.toContinuousLinearMap
      (fun i ↦ if i = 0 then x₀ else 0) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then x₀ else 0
  have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) p0 a := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) p1 a := p1.hasFDerivAt
  have hcubic : HasFDerivAt (fun v : Fin 2 → ℝ ↦ -α * v 0 * (1 - v 0 ^ 2))
      ((-α * (1 - 3 * x₀ ^ 2)) • p0) a := by
    have hpow2 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2) ((2 * a 0) • p0) a := by
      simpa using hp0.pow 2
    have hdiff : HasFDerivAt (fun v : Fin 2 → ℝ ↦ 1 - v 0 ^ 2) (-((2 * a 0) • p0)) a :=
      ((hasFDerivAt_const (1 : ℝ) a).fun_sub hpow2).congr_fderiv (by ext w; simp)
    have hprod := (hp0.const_mul (-α)).mul hdiff
    refine hprod.congr_fderiv ?_
    ext w
    simp [a, p0, mul_sub]
    ring
  have hcomp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ -μ * v 1 - α * v 0 * (1 - v 0 ^ 2))
      ((-α * (1 - 3 * x₀ ^ 2)) • p0 + (-μ) • p1) a := by
    have hsub : HasFDerivAt (fun v : Fin 2 → ℝ ↦ -μ * v 1 + (-α * v 0 * (1 - v 0 ^ 2)))
        ((-μ) • p1 + (-α * (1 - 3 * x₀ ^ 2)) • p0) a := (hp1.const_mul (-μ)).add hcubic
    have hev : (fun v : Fin 2 → ℝ ↦ -μ * v 1 - α * v 0 * (1 - v 0 ^ 2)) =
        (fun v : Fin 2 → ℝ ↦ -μ * v 1 + (-α * v 0 * (1 - v 0 ^ 2))) := by
      funext v
      ring
    rw [hev]
    exact hsub.congr_fderiv (by ext w; simp; ring)
  have hpi : HasFDerivAt (duffingFinTwo μ α)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then p1 else (-α * (1 - 3 * x₀ ^ 2)) • p0 + (-μ) • p1) a := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [duffingFinTwo] using hp1
    · simpa [duffingFinTwo] using hcomp1
  refine hpi.congr_fderiv ?_
  ext w i
  fin_cases i <;>
    simp [duffingJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1]

/-- **Local asymptotic stability of nonzero uncoupled Duffing equilibria** `(±1, 0)` on
`EuclideanSpace ℝ (Fin 2)` whenever `0 < μ` and `α < 0`. -/
theorem isLocallyAsymptoticallyStable_duffing_eq {μ α s : ℝ}
    (hμ : 0 < μ) (hα : α < 0) (hs : s = 1 ∨ s = -1) :
    IsLocallyAsymptoticallyStable (duffingVectorField μ α) (WithLp.toLp 2 ![s, 0]) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfin : IsLocallyAsymptoticallyStable (duffingFinTwo μ α) (fun i ↦ if i = 0 then s else 0) :=
    isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
      (duffingFinTwo_eq_zero μ α (by rw [hs2]; ring))
      (hasFDerivAt_duffingFinTwo μ α s)
      (by simp [hμ])
      (by simp [hs2]; linarith)
  have hconj := (isLocallyAsymptoticallyStable_conj_iff e2.symm (duffingFinTwo μ α)
    (fun i ↦ if i = 0 then s else 0)).mpr hfin
  have hvf : (fun y ↦ e2.symm (duffingFinTwo μ α (e2.symm.symm y))) = duffingVectorField μ α := by
    funext y
    rw [ContinuousLinearEquiv.symm_symm, duffingFinTwo_eq_conj,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have heq : e2.symm (fun i : Fin 2 ↦ if i = 0 then s else 0) = WithLp.toLp 2 ![s, 0] := by
    ext i
    fin_cases i <;> rfl
  rwa [hvf, heq] at hconj

/-- At the standing parameters `(μ, α) = (0.01, -1)`, both `(±1, 0)` equilibria of the uncoupled
response Duffing oscillator are locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_paperDuffing_eq {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsLocallyAsymptoticallyStable (duffingVectorField paperMu paperAlpha)
      (WithLp.toLp 2 ![s, 0]) :=
  isLocallyAsymptoticallyStable_duffing_eq (by rw [paperMu_def]; norm_num)
    (by rw [paperAlpha_def]; norm_num) hs

/-- At the standing parameters `(0.01, -1)` and `(±1, 0)`, the linearized Jacobian is a **stable
focus** with complex conjugate eigenvalues `-μ/2 ± i √(2 - μ^2/4)`. -/
theorem charpoly_paperDuffing_stableFocus {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let M := duffingJacobian paperMu paperAlpha s
    0 < M.det - M.trace ^ 2 / 4 ∧
      (∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 → z.re = -paperMu / 2 ∧ z.re < 0) ∧
      ∃ ω > 0, ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔
        z = ⟨M.trace / 2, ω⟩ ∨ z = ⟨M.trace / 2, -ω⟩ := by
  intro M
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htr : M.trace < 0 := by simp [M, paperMu_def]
  have hdet : M.det = 2 := by simp [M, paperAlpha_def, hs2]; norm_num
  have hlt : M.trace ^ 2 < 4 * M.det := by
    rw [duffingJacobian_trace, hdet, paperMu_def]
    norm_num
  have hsf := charpoly_finTwo_stableFocus htr hlt
  refine ⟨by linarith, fun z hz ↦ ?_, Real.sqrt (M.det - M.trace ^ 2 / 4), hsf.1,
    hsf.2.2.2.2.2.2⟩
  rcases hsf.2.2.2.2.2.2 z |>.mp hz with rfl | rfl <;>
    simp [M, duffingJacobian_trace, paperMu_def] <;> norm_num

/-- **Saddle instability of the origin `(0, 0)`**: for every damping `μ` and any `α < 0`, the
equilibrium `(0, 0)` of `Papers.arxiv_2309_07512.duffingVectorField μ α` is not Lyapunov stable. -/
theorem not_isLyapunovStable_duffing_zero (μ : ℝ) {α : ℝ} (hα : α < 0) :
    ¬ IsLyapunovStable (duffingVectorField μ α) 0 := by
  have huns : ¬ IsLyapunovStable (duffingFinTwo μ α) (fun i ↦ if i = 0 then (0 : ℝ) else 0) :=
    not_isLyapunovStable_finTwo_of_contDiffAt_det_neg
      (duffingFinTwo_eq_zero μ α (by ring))
      (contDiff_duffingFinTwo μ α).contDiffAt
      (hasFDerivAt_duffingFinTwo μ α 0)
      (by simp; linarith)
  have hconj := (isLyapunovStable_conj_iff e2.symm (duffingFinTwo μ α)
    (fun i ↦ if i = 0 then (0 : ℝ) else 0)).not.mpr huns
  have hvf : (fun y ↦ e2.symm (duffingFinTwo μ α (e2.symm.symm y))) = duffingVectorField μ α := by
    funext y
    rw [ContinuousLinearEquiv.symm_symm, duffingFinTwo_eq_conj,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h0 : e2.symm (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 0) = 0 := by
    ext i
    fin_cases i <;> rfl
  rwa [hvf, h0] at hconj

/-- Modified mechanical energy
`E(x, v) = v^2 / 2 + V_RS(x) + C (c - x)^2 / 2` for the Duffing response oscillator under steady
driving `x₁ ≡ c` (reducing to `v^2 / 2 + V_RS(x)` when `C = 0`). -/
noncomputable def coupledResponseEnergy (α C c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 1 ^ 2 / 2 + responsePotential α (y 0) + C * (c - y 0) ^ 2 / 2

theorem coupledResponseEnergy_def (α C c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    coupledResponseEnergy α C c y =
      y 1 ^ 2 / 2 + responsePotential α (y 0) + C * (c - y 0) ^ 2 / 2 := rfl

private lemma locallyLipschitzOn_coupledDuffingResponseField (μ α C c : ℝ) :
    LocallyLipschitzOn univ (coupledDuffingResponseField μ α C c) := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v i ↦
    if i = 0 then v 1 else -μ * v 1 - α * v 0 * (1 - v 0 ^ 2) + C * (c - v 0)
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    · have h0 : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ v 0) :=
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ v 1) :=
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
      dsimp [g]
      fun_prop
  have hfc : ContDiff ℝ 1 (coupledDuffingResponseField μ α C c) := by
    have heq : coupledDuffingResponseField μ α C c = fun y ↦ e2.symm (g (e2 y)) := by
      funext y
      ext i
      fin_cases i <;> simp [g, e2, coupledDuffingResponseField_eq]
    rw [heq]
    exact e2.symm.contDiff.comp (hg.comp e2.contDiff)
  intro z _
  obtain ⟨K, U, hU, hK⟩ := hfc.contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- **Global forward existence, uniqueness, and energy decay for the coupled response under
constant driving** `x₁ ≡ c` (with `0 ≤ μ`, `α < 0`, `0 ≤ C`) from every initial state `y₀`,
including `DuffingOscillator.paperResponseInit`. -/
theorem existsUnique_global_coupled_const_sol {μ α C : ℝ} (hμ : 0 ≤ μ) (hα : α < 0) (hC : 0 ≤ C)
    (c : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledResponseSol μ α C (fun _ ↦ c) y₀ y ∧
      (∀ t ≥ 0, coupledResponseEnergy α C c (y t) ≤ coupledResponseEnergy α C c y₀) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
        IsCoupledResponseSol μ α C (fun _ ↦ c) y₀ z → EqOn z y (Ici 0) := by
  have hα_pos : 0 < -α := neg_pos.mpr hα
  let V := coupledResponseEnergy α C c
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ↦
    (y 1) • p1 + (α * y 0 * (1 - y 0 ^ 2) - C * (c - y 0)) • p0
  have hV' : ∀ z ∈ univ, HasFDerivAt V (V' z) z := fun z _ ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 z := p0.hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 z := p1.hasFDerivAt
    have hv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2 / 2) ((z 1) • p1) z := by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * y 1 ^ 2)
          ((z 1) • p1) z := by
        simpa using ((h1.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext w; simp [p1]; ring)
      exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ responsePotential α (y 0))
        ((α * z 0 * (1 - z 0 ^ 2)) • p0) z := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (hasDerivAt_responsePotential α (z 0)).comp_hasFDerivAt z h0
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ C * (c - y 0) ^ 2 / 2)
        ((-C * (c - z 0)) • p0) z := by
      have hdiff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - y 0) (-p0) z :=
        ((hasFDerivAt_const c z).fun_sub h0).congr_fderiv (by ext w; simp)
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (C * (c - y 0) ^ 2))
          ((-C * (c - z 0)) • p0) z := by
        simpa using (((hdiff.pow 2).const_mul C).const_mul (1 / 2 : ℝ)).congr_fderiv
          (by ext w; simp [p0]; ring)
      exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
    have htot := (hv.add hp).add hc
    exact htot.congr_fderiv (by ext w; simp [V', p0, p1]; ring)
  have hdiss : ∀ z ∈ univ, V' z (coupledDuffingResponseField μ α C c z) ≤ 0 := fun z _ ↦ by
    have hid : V' z (coupledDuffingResponseField μ α C c z) = -μ * z 1 ^ 2 := by
      simp [V', p0, p1]
      ring
    rw [hid]
    nlinarith [sq_nonneg (z 1)]
  let E₀ : ℝ := max (V y₀) 0 + 1
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith [le_max_right (V y₀) 0]
  have hsub_bdd : ∃ R : ℝ, 0 ≤ R ∧ {z : EuclideanSpace ℝ (Fin 2) | z ∈ univ ∧ V z ≤ V y₀} ⊆
      closedBall 0 R := by
    let B : ℝ := |α| / 2 + 1
    have hB_pos : 0 < B := by positivity
    let R : ℝ := Real.sqrt (2 * (E₀ + B) + Real.sqrt (8 * (E₀ + B) / (-α) + 1)) + 1
    refine ⟨R, by positivity, fun z ⟨_, hzV⟩ ↦ ?_⟩
    have hpot : (-α) / 8 * z 0 ^ 4 - (-α) / 2 ≤ responsePotential α (z 0) := by
      rw [responsePotential_def]
      have hsq : 0 ≤ (-α) / 8 * (z 0 ^ 2 - 2) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    have hvel : z 1 ^ 2 / 2 ≤ E₀ + B := by
      have hc0 : 0 ≤ C * (c - z 0) ^ 2 / 2 := by positivity
      have h1 : 0 ≤ (-α) / 8 * z 0 ^ 4 := by
        have h4 : z 0 ^ 4 = (z 0 ^ 2) ^ 2 := by ring
        rw [h4]
        positivity
      have h2 : (-α) / 2 ≤ B := by dsimp [B]; rw [abs_of_neg hα]; linarith
      have hle : V z ≤ E₀ := hzV.trans ((le_max_left (V y₀) 0).trans (by dsimp [E₀]; linarith))
      dsimp [V, coupledResponseEnergy] at hle
      linarith
    have hx4 : (-α) / 8 * z 0 ^ 4 ≤ E₀ + B := by
      have hc0 : 0 ≤ C * (c - z 0) ^ 2 / 2 := by positivity
      have hv0 : 0 ≤ z 1 ^ 2 / 2 := by positivity
      have h2 : (-α) / 2 ≤ B := by dsimp [B]; rw [abs_of_neg hα]; linarith
      have hle : V z ≤ E₀ := hzV.trans ((le_max_left (V y₀) 0).trans (by dsimp [E₀]; linarith))
      dsimp [V, coupledResponseEnergy] at hle
      linarith
    have hnorm_sq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hx2 : z 0 ^ 2 ≤ Real.sqrt (8 * (E₀ + B) / (-α) + 1) := by
      rw [Real.le_sqrt (sq_nonneg _) (by positivity)]
      have hdiv : z 0 ^ 4 ≤ 8 * (E₀ + B) / (-α) := by
        rw [le_div_iff₀ hα_pos]; linarith
      calc (z 0 ^ 2) ^ 2 = z 0 ^ 4 := by ring
        _ ≤ 8 * (E₀ + B) / (-α) + 1 := by linarith
    have hv2 : z 1 ^ 2 ≤ 2 * (E₀ + B) := by linarith
    rw [mem_closedBall_zero_iff]
    have hsq_le : ‖z‖ ^ 2 ≤ R ^ 2 := by
      have hlt : 2 * (E₀ + B) + Real.sqrt (8 * (E₀ + B) / (-α) + 1) ≤ (R - 1) ^ 2 := by
        dsimp [R]; rw [add_sub_cancel_right, Real.sq_sqrt (by positivity)]
      have hR1 : 0 ≤ R - 1 := by
        dsimp [R]
        linarith [Real.sqrt_nonneg (2 * (E₀ + B) + Real.sqrt (8 * (E₀ + B) / (-α) + 1))]
      have : (R - 1) ^ 2 ≤ R ^ 2 := by nlinarith
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  obtain ⟨R, _, hsub⟩ := hsub_bdd
  obtain ⟨y, hy_sol, _, hy_E, hy_uniq⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ (locallyLipschitzOn_coupledDuffingResponseField μ α C c)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (subset_univ _) (mem_univ y₀)
    hsub hV' hdiss
  exact ⟨y, isCoupledResponseSol_const_iff.mpr hy_sol, hy_E, fun z hz ↦
    hy_uniq z (isCoupledResponseSol_const_iff.mp hz)⟩

/-- **Global forward existence and uniqueness for the uncoupled Duffing response oscillator**
from every initial condition `y₀ : EuclideanSpace ℝ (Fin 2)` when `0 ≤ μ` and `α < 0`. -/
theorem existsUnique_global_duffing_sol {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α < 0)
    (y₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGlobalForwardODESol (duffingVectorField μ α) univ y₀ y ∧
      (∀ t ≥ 0, coupledResponseEnergy α 0 0 (y t) ≤ coupledResponseEnergy α 0 0 y₀) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
        IsGlobalForwardODESol (duffingVectorField μ α) univ y₀ z → EqOn z y (Ici 0) := by
  obtain ⟨y, hy, hE, huniq⟩ := existsUnique_global_coupled_const_sol hμ hα le_rfl 0 y₀
  exact ⟨y, isCoupledResponseSol_zero_iff.mp hy, hE, fun z hz ↦
    huniq z (isCoupledResponseSol_zero_iff.mpr hz)⟩

/-- Any equilibrium `x₀` of `γ x + α x (1 - x^2) = 0` yields a constant global solution of the
delayed Duffing driver system. -/
theorem const_isDriverDuffingSol {μ α γ τ x₀ : ℝ} (heq : γ * x₀ + α * x₀ * (1 - x₀ ^ 2) = 0) :
    IsDriverDuffingSol μ α γ τ (fun _ ↦ WithLp.toLp 2 ![x₀, 0])
      (fun _ ↦ WithLp.toLp 2 ![x₀, 0]) := by
  rw [isDriverDuffingSol_iff, isGlobalRetardedSol_iff]
  refine ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ ?_⟩
  have h0 : driverDuffingField μ α γ τ (historySegment (fun _ ↦ WithLp.toLp 2 ![x₀, 0]) t) = 0 := by
    ext i
    fin_cases i
    · simp [driverDuffingField_zero_apply, historySegment_apply]
    · simp [driverDuffingField_one_apply, historySegment_apply]
      linarith
  rw [h0]
  exact hasDerivWithinAt_const t (Ici 0) (WithLp.toLp 2 ![x₀, 0])

end PlanarStabilityAndWellPosedness

/-! ### 5. Shifted Coupled Response Equilibria and Intended-Domain Witnesses -/

section CoupledSteadyStates

/-- **Same-well shifted steady-state equilibrium** of the coupled Duffing response driven by the
constant driver fixed point `x_* = s * driverEqPlus α γ` (`s = ±1`): for every `C > 0` (`α < 0`,
`γ < 0`), there exists a steady state `y_*` strictly between `s` and `x_*` (`1 < s * y_* < s * x_*`)
solving the response equilibrium equation and yielding a constant global `IsCoupledResponseSol`. -/
theorem exists_shifted_sameWell_equilibrium {μ α γ C s : ℝ}
    (hα : α < 0) (hγ : γ < 0) (hC : 0 < C) (hs : s = 1 ∨ s = -1) :
    let xstar := s * driverEqPlus α γ
    ∃ ystar : ℝ,
      1 < s * ystar ∧ s * ystar < s * xstar ∧
      α * ystar * (1 - ystar ^ 2) = C * (xstar - ystar) ∧
      IsCoupledResponseSol μ α C (fun _ ↦ xstar)
        (WithLp.toLp 2 ![ystar, 0]) (fun _ ↦ WithLp.toLp 2 ![ystar, 0]) := by
  intro xstar
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpos_rat : 1 < (α + γ) / α := by
    rw [lt_div_iff_of_neg hα]
    linarith
  have hdp_gt : 1 < driverEqPlus α γ := by
    rw [driverEqPlus_def, Real.lt_sqrt (zero_le_one)]
    simpa using hpos_rat
  have hdp_sq : driverEqPlus α γ ^ 2 = (α + γ) / α := by
    rw [driverEqPlus_def]
    exact Real.sq_sqrt (by linarith)
  let dp := driverEqPlus α γ
  let g : ℝ → ℝ := fun u ↦ α * u * (1 - u ^ 2) - C * (dp - u)
  have hg_cont : Continuous g := by fun_prop
  have hg1 : g 1 < 0 := by
    dsimp [g]
    have : 0 < C * (dp - 1) := mul_pos hC (sub_pos.mpr hdp_gt)
    linarith
  have hgdp : 0 < g dp := by
    dsimp [g]
    have hmul : α * (1 - dp ^ 2) = -γ := by
      have : α * dp ^ 2 = α + γ := by rw [hdp_sq]; exact mul_div_cancel₀ _ hα.ne
      linarith
    have heq : α * dp * (1 - dp ^ 2) = -γ * dp := by
      calc α * dp * (1 - dp ^ 2) = dp * (α * (1 - dp ^ 2)) := by ring
        _ = dp * (-γ) := by rw [hmul]
        _ = -γ * dp := by ring
    rw [sub_self, mul_zero, sub_zero, heq]
    exact mul_pos (neg_pos.mpr hγ) (zero_lt_one.trans hdp_gt)
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hdp_gt.le hg_cont.continuousOn
    ⟨hg1.le, hgdp.le⟩
  have hu_gt : 1 < u := lt_of_le_of_ne hu_mem.1 fun h1 ↦ by rw [← h1] at hu_eq; linarith
  have hu_lt : u < dp := lt_of_le_of_ne hu_mem.2 fun hdp ↦ by rw [hdp] at hu_eq; linarith
  let ystar := s * u
  have hsu : s * ystar = u := by dsimp [ystar]; rw [← mul_assoc, ← sq, hs2, one_mul]
  have hsx : s * xstar = dp := by dsimp [xstar]; rw [← mul_assoc, ← sq, hs2, one_mul]
  have heq_y : α * ystar * (1 - ystar ^ 2) = C * (xstar - ystar) := by
    have hgu : α * u * (1 - u ^ 2) = C * (dp - u) := sub_eq_zero.mp hu_eq
    have hy2 : ystar ^ 2 = u ^ 2 := by dsimp [ystar]; rw [mul_pow, hs2, one_mul]
    calc α * ystar * (1 - ystar ^ 2) = s * (α * u * (1 - u ^ 2)) := by
          dsimp [ystar]; rw [hy2]; ring
      _ = s * (C * (dp - u)) := by rw [hgu]
      _ = C * (xstar - ystar) := by dsimp [xstar, ystar]; ring
  refine ⟨ystar, hsu ▸ hu_gt, hsu.symm ▸ hsx.symm ▸ hu_lt, heq_y, ?_⟩
  rw [isCoupledResponseSol_const_iff, isGlobalForwardODESol_iff]
  refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hzero : coupledDuffingResponseField μ α C xstar (WithLp.toLp 2 ![ystar, 0]) = 0 := by
    ext i
    fin_cases i
    · simp
    · simp; linarith
  rw [hzero]
  exact hasDerivWithinAt_const t (Ici 0) (WithLp.toLp 2 ![ystar, 0])

/-- **Opposite-well displaced equilibrium for small coupling** (`0 < C ≤ 0.1`, covering `C = 0.06`
with steady positive driver `x_* = √(3/2)`): a steady equilibrium `y_opp ∈ (-1, -4/5)` persists in
the negative well, strictly displaced upward from `-1` toward `√(3/2)`. -/
theorem exists_shifted_oppositeWell_equilibrium {μ C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1 / 10) :
    let xstar := driverEqPlus paperAlpha paperGamma
    ∃ yopp : ℝ,
      -1 < yopp ∧ yopp < -4 / 5 ∧
      paperAlpha * yopp * (1 - yopp ^ 2) = C * (xstar - yopp) ∧
      xstar - yopp < xstar - (-1 : ℝ) ∧
      IsCoupledResponseSol μ paperAlpha C (fun _ ↦ xstar)
        (WithLp.toLp 2 ![yopp, 0]) (fun _ ↦ WithLp.toLp 2 ![yopp, 0]) := by
  intro xstar
  have hxstar := abs_driverEqPlus_sub_paperDecimal_lt
  have hdp_pos : 0 < xstar := by linarith [hxstar.2.1]
  have hdp_lt : xstar < 1225 / 1000 := hxstar.2.2.1
  let g : ℝ → ℝ := fun y ↦ paperAlpha * y * (1 - y ^ 2) - C * (xstar - y)
  have hg_cont : Continuous g := by fun_prop
  have hg_left : g (-1) < 0 := by
    dsimp [g, paperAlpha]
    have hmul : 0 < C * (xstar - (-1)) := mul_pos hC0 (by linarith)
    linarith
  have hg_right : 0 < g (-4 / 5) := by
    dsimp [g, paperAlpha]
    have hc_ub : C * (xstar - (-4 / 5)) ≤ (1 / 10 : ℝ) * (1225 / 1000 + 4 / 5) :=
      mul_le_mul hC1 (by linarith) (by linarith) (by norm_num)
    linarith
  obtain ⟨yopp, hy_mem, hy_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -4 / 5)
    hg_cont.continuousOn ⟨hg_left.le, hg_right.le⟩
  have hy_gt : -1 < yopp := lt_of_le_of_ne hy_mem.1 fun h1 ↦ by rw [← h1] at hy_eq; linarith
  have hy_lt : yopp < -4 / 5 := lt_of_le_of_ne hy_mem.2 fun h2 ↦ by rw [h2] at hy_eq; linarith
  have heq : paperAlpha * yopp * (1 - yopp ^ 2) = C * (xstar - yopp) := sub_eq_zero.mp hy_eq
  refine ⟨yopp, hy_gt, hy_lt, heq, by linarith, ?_⟩
  rw [isCoupledResponseSol_const_iff, isGlobalForwardODESol_iff]
  refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hzero : coupledDuffingResponseField μ paperAlpha C xstar
      (WithLp.toLp 2 ![yopp, 0]) = 0 := by
    ext i
    fin_cases i
    · simp
    · simp; linarith
  rw [hzero]
  exact hasDerivWithinAt_const t (Ici 0) (WithLp.toLp 2 ![yopp, 0])

/-- **Intended-domain joint witness theorem** verifying consistency across the standing paper
parameters: global delayed equilibrium trajectories `(±√(3/2), 0)`, non-stationary uncoupled and
`C = 0.06`-coupled global trajectories from `paperResponseInit = (0.5, 0.5)`, shifted `C = 0.06`
equilibria in both wells, stable foci `(±1, 0)`, and unstable saddle `(0, 0)`. -/
theorem exists_duffing_intendedDomain_witnesses :
    (∀ τ : ℝ, IsDriverDuffingSol paperMu paperAlpha paperGamma τ
      (fun _ ↦ WithLp.toLp 2 ![driverEqPlus paperAlpha paperGamma, 0])
      (fun _ ↦ WithLp.toLp 2 ![driverEqPlus paperAlpha paperGamma, 0])) ∧
    (∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGlobalForwardODESol (duffingVectorField paperMu paperAlpha) univ paperResponseInit y ∧
      y 0 = WithLp.toLp 2 ![1 / 2, 1 / 2]) ∧
    (∃ yc : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledResponseSol paperMu paperAlpha (6 / 100)
        (fun _ ↦ driverEqPlus paperAlpha paperGamma) paperResponseInit yc) ∧
    (IsLocallyAsymptoticallyStable (duffingVectorField paperMu paperAlpha) (WithLp.toLp 2 ![1, 0]) ∧
      IsLocallyAsymptoticallyStable (duffingVectorField paperMu paperAlpha)
        (WithLp.toLp 2 ![-1, 0]) ∧
      ¬ IsLyapunovStable (duffingVectorField paperMu paperAlpha) 0) := by
  have heq : paperGamma * driverEqPlus paperAlpha paperGamma +
      paperAlpha * driverEqPlus paperAlpha paperGamma *
        (1 - driverEqPlus paperAlpha paperGamma ^ 2) = 0 := by
    set x := driverEqPlus paperAlpha paperGamma
    have hsq : x ^ 2 = 3 / 2 := by
      dsimp [x]; rw [abs_driverEqPlus_sub_paperDecimal_lt.1, Real.sq_sqrt (by norm_num)]
    rw [paperGamma_def, paperAlpha_def]
    linear_combination x * hsq
  obtain ⟨y, hy, _, _⟩ := existsUnique_global_duffing_sol (μ := paperMu) (α := paperAlpha)
    (by rw [paperMu_def]; norm_num) (by rw [paperAlpha_def]; norm_num) paperResponseInit
  obtain ⟨yc, hyc, _, _⟩ := existsUnique_global_coupled_const_sol (μ := paperMu)
    (α := paperAlpha) (C := 6 / 100) (by rw [paperMu_def]; norm_num)
    (by rw [paperAlpha_def]; norm_num) (by norm_num) (driverEqPlus paperAlpha paperGamma)
    paperResponseInit
  refine ⟨fun τ ↦ const_isDriverDuffingSol heq, ⟨y, hy, ?_⟩, ⟨yc, hyc⟩,
    isLocallyAsymptoticallyStable_paperDuffing_eq (Or.inl rfl),
    isLocallyAsymptoticallyStable_paperDuffing_eq (Or.inr rfl),
    not_isLyapunovStable_duffing_zero paperMu (by rw [paperAlpha_def]; norm_num)⟩
  rw [hy.apply_zero, paperResponseInit_def, paperResponseInitPos_def, paperResponseInitVel_def]

end CoupledSteadyStates

end Papers.arxiv_2309_07512

end
