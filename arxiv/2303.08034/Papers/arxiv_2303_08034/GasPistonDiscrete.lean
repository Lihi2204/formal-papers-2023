module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, David Martín de
   Diego, Bernhard Maschke, "Discrete gradient methods for irreversible port-Hamiltonian
   systems", arXiv:2303.08034, https://arxiv.org/abs/2303.08034v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08034.Discrete
public import Papers.arxiv_2303_08034.GasPiston

import Mathlib.Data.Fin.VecNotation

/-!
# Discrete-Gradient Gas-Piston Irreversible Port-Hamiltonian System

Discrete-gradient formulation and thermodynamic balance laws for the ideal-gas piston example from
Sections 2.2, 2.3, 2.4, and 2.5 of *Discrete gradient methods for irreversible port-Hamiltonian
systems* (`arXiv:2303.08034`).

## Main declarations

- **Constant-structure IPHS instantiation and API**:
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS`,
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS_toIrreversiblePortHamiltonian`,
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS_isEntropyCasimir`,
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS_isReversiblePortCasimir`,
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS_isDiscreteEntropyCasimir`,
  `Papers.arxiv_2303_08034.gasPistonIdealConstIPHS_isDiscreteReversiblePortCasimir`.
- **Canonical open-domain discrete gradients & balance laws**:
  `Papers.arxiv_2303_08034.gasPistonIdeal_discrete_gradients`,
  `Papers.arxiv_2303_08034.gasPistonIdeal_discrete_balance_laws`,
  `Papers.arxiv_2303_08034.gasPistonIdeal_discrete_balance_canonical`.
- **Witness & Section 2.5 simulation specialization**:
  `Papers.arxiv_2303_08034.exists_gasPistonIdeal_discrete_step`,
  `Papers.arxiv_2303_08034.simGasPistonConstIPHS`,
  `Papers.arxiv_2303_08034.simGasPistonMonoatomicConstIPHS`,
  `Papers.arxiv_2303_08034.simGasPiston_discrete_balance`.
-/

public section

namespace Papers.arxiv_2303_08034

open PaperLib
open scoped Matrix

/-! ### Constant-Structure Ideal-Gas Piston IPHS -/

section GasPistonConstIPHS

/-- Constant-structure IPHS realization `ConstStructureIPHS 4 2 1 1 1 1` of the ideal-gas piston
system on `gasPistonStateDomain = {x | 0 < x 1}` and `gasPistonInputDomain = {u | u 0 ≠ 0}`. -/
@[expose] noncomputable def gasPistonIdealConstIPHS
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    ConstStructureIPHS 4 2 1 1 1 1 where
  stateDomain := gasPistonStateDomain
  inputDomain := gasPistonInputDomain
  isOpen_stateDomain := isOpen_gasPistonStateDomain
  isOpen_inputDomain := isOpen_gasPistonInputDomain
  H := gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g
  S := gasPistonEntropy
  J := fun _ ↦ gasPistonJ
  M := fun _ ↦ gasPistonM A
  gamma := fun _ x ↦ mu / idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1)
  g := fun _ ↦ gasPistonG
  gammaPort := fun _ x u ↦
    lambdaE / (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) * u 0 ^ 2)
  gS := fun _ ↦ gasPistonGS
  hH := contDiffOn_gasPistonIdealHamiltonian Uref Vref Sref c N0 R m g hVref
  hS := contDiff_gasPistonEntropy.contDiffOn
  hJ_skew := fun _ ↦ gasPistonJ_skew
  hM_skew := fun _ ↦ gasPistonM_skew A
  hgamma_smooth := (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda).hgamma_smooth
  hgamma_pos := (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda).hgamma_pos
  hgammaPort_smooth := (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda).hgammaPort_smooth
  hgammaPort_pos := (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda).hgammaPort_pos

section IdealConstSimp

variable (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
  (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
  (hmu : 0 < mu) (hlambda : 0 < lambdaE)

@[simp] theorem gasPistonIdealConstIPHS_stateDomain :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).stateDomain = gasPistonStateDomain := rfl

@[simp] theorem gasPistonIdealConstIPHS_inputDomain :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).inputDomain = gasPistonInputDomain := rfl

@[simp] theorem gasPistonIdealConstIPHS_H :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).H =
      gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g := rfl

@[simp] theorem gasPistonIdealConstIPHS_S :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).S = gasPistonEntropy := rfl

@[simp] theorem gasPistonIdealConstIPHS_J :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).J = fun _ ↦ gasPistonJ := rfl

@[simp] theorem gasPistonIdealConstIPHS_M :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).M = fun _ ↦ gasPistonM A := rfl

@[simp] theorem gasPistonIdealConstIPHS_gamma :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gamma =
      fun _ x ↦ mu / idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) := rfl

@[simp] theorem gasPistonIdealConstIPHS_g :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).g = fun _ ↦ gasPistonG := rfl

@[simp] theorem gasPistonIdealConstIPHS_gammaPort :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gammaPort =
      fun _ x u ↦
        lambdaE / (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) * u 0 ^ 2) := rfl

@[simp] theorem gasPistonIdealConstIPHS_gS :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gS = fun _ ↦ gasPistonGS := rfl

/-- The forgetful embedding of `gasPistonIdealConstIPHS` equals `gasPistonIdealIPHS`. -/
theorem gasPistonIdealConstIPHS_toIrreversiblePortHamiltonian :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).toIrreversiblePortHamiltonian =
      gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda := rfl

end IdealConstSimp

end GasPistonConstIPHS

/-! ### Continuous and Discrete Casimir Properties -/

section CasimirProperties

/-- Affine representation $S(z) = (1, 0, 0, 0)^{\mathsf{T}} \cdot z + 0$ of `gasPistonEntropy`. -/
theorem gasPistonEntropy_eq_dotProduct :
    gasPistonEntropy = fun z : Fin 4 → ℝ ↦ dotProduct ![1, 0, 0, 0] z + 0 := by
  ext z
  simp [gasPistonEntropy_def, dotProduct, Fin.sum_univ_four]

section CasimirParams

variable (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
  (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
  (hmu : 0 < mu) (hlambda : 0 < lambdaE)

/-- `gasPistonIdealConstIPHS` satisfies the continuous entropy Casimir condition. -/
theorem gasPistonIdealConstIPHS_isEntropyCasimir :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).toIrreversiblePortHamiltonian.IsEntropyCasimir := by
  rw [gasPistonIdealConstIPHS_toIrreversiblePortHamiltonian]
  exact gasPistonIdealIPHS_isEntropyCasimir Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda

/-- `gasPistonIdealConstIPHS` satisfies the continuous strong reversible-port Casimir condition for
`gasPistonTau = (1, 0)`. -/
theorem gasPistonIdealConstIPHS_isReversiblePortCasimir :
    (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).toIrreversiblePortHamiltonian.IsReversiblePortCasimir
      gasPistonTau := by
  rw [gasPistonIdealConstIPHS_toIrreversiblePortHamiltonian]
  exact gasPistonIdealIPHS_isReversiblePortCasimir Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda

/-- Any linear-gradient-preserving discrete gradient `dg` satisfies the discrete entropy Casimir
condition for `gasPistonIdealConstIPHS`. -/
theorem gasPistonIdealConstIPHS_isDiscreteEntropyCasimir
    (dg : ((Fin 4 → ℝ) → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hdgLin : NumericalAnalysis.IsLinearGradientPreserving dg) :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    sys.IsDiscreteEntropyCasimir (dg sys.S) := by
  intro sys α x hx x' _
  have hS_grad : dg sys.S x x' = Dynamics.grad sys.S x := by
    rw [gasPistonIdealConstIPHS_S, gasPistonEntropy_eq_dotProduct]
    obtain ⟨h1, h2⟩ := linear_entropy_discreteGrad_eq dg hdgLin ![1, 0, 0, 0] 0 x x'
    rw [h1, h2]
  rw [hS_grad]
  simpa [sys] using gasPistonIdealConstIPHS_isEntropyCasimir Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda α x hx

/-- Any linear-gradient-preserving discrete gradient `dg` satisfies the strong discrete
reversible-port Casimir condition for `gasPistonIdealConstIPHS` and `gasPistonTau = (1, 0)`. -/
theorem gasPistonIdealConstIPHS_isDiscreteReversiblePortCasimir
    (dg : ((Fin 4 → ℝ) → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hdgLin : NumericalAnalysis.IsLinearGradientPreserving dg) :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    sys.IsDiscreteReversiblePortCasimir (dg sys.S) gasPistonTau := by
  intro sys β x hx x' _
  have hS_grad : dg sys.S x x' = Dynamics.grad sys.S x := by
    rw [gasPistonIdealConstIPHS_S, gasPistonEntropy_eq_dotProduct]
    obtain ⟨h1, h2⟩ := linear_entropy_discreteGrad_eq dg hdgLin ![1, 0, 0, 0] 0 x x'
    rw [h1, h2]
  rw [hS_grad]
  simpa [sys] using gasPistonIdealConstIPHS_isReversiblePortCasimir Uref Vref Sref c N0 R m A g mu
    lambdaE hUref hVref hc hN0 hR hmu hlambda β x hx

end CasimirParams

end CasimirProperties

/-! ### Open-Domain Canonical Discrete Gradients and Balance Laws -/

section DiscreteGradientsAndBalance

section BalanceWithParams

variable (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
  (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
  (hmu : 0 < mu) (hlambda : 0 < lambdaE)

/-- The averaged vector field (`avgDiscreteGradient`), Gonzalez midpoint
(`midpointDiscreteGradient`), and Itoh–Abe (`coordDiscreteGradient`) constructions are all valid
open-domain discrete gradients of `sys.H` and `sys.S` on `gasPistonStateDomain`. -/
theorem gasPistonIdeal_discrete_gradients :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    NumericalAnalysis.IsDiscreteGradientOn sys.H
        (NumericalAnalysis.avgDiscreteGradient sys.H) gasPistonStateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.H
        (NumericalAnalysis.midpointDiscreteGradient sys.H) gasPistonStateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.H
        (NumericalAnalysis.coordDiscreteGradient sys.H) gasPistonStateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.S
        (NumericalAnalysis.avgDiscreteGradient sys.S) gasPistonStateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.S
        (NumericalAnalysis.midpointDiscreteGradient sys.S) gasPistonStateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.S
        (NumericalAnalysis.coordDiscreteGradient sys.S) gasPistonStateDomain := by
  intro sys
  have hH_cd : ContDiffOn ℝ 1 sys.H gasPistonStateDomain :=
    sys.hH.of_le (WithTop.coe_le_coe.mpr le_top)
  have hS_cd : ContDiffOn ℝ 1 sys.S gasPistonStateDomain :=
    sys.hS.of_le (WithTop.coe_le_coe.mpr le_top)
  have hH_coord : NumericalAnalysis.IsDiscreteGradientOn sys.H
      (NumericalAnalysis.coordDiscreteGradient sys.H) gasPistonStateDomain := by
    rw [gasPistonStateDomain_eq_pi]
    exact NumericalAnalysis.isDiscreteGradientOn_coordDiscreteGradient isOpen_gasPistonStateBox
      convex_gasPistonStateBox (by rwa [← gasPistonStateDomain_eq_pi])
  have hS_coord : NumericalAnalysis.IsDiscreteGradientOn sys.S
      (NumericalAnalysis.coordDiscreteGradient sys.S) gasPistonStateDomain := by
    rw [gasPistonStateDomain_eq_pi]
    exact NumericalAnalysis.isDiscreteGradientOn_coordDiscreteGradient isOpen_gasPistonStateBox
      convex_gasPistonStateBox (by rwa [← gasPistonStateDomain_eq_pi])
  exact
    ⟨NumericalAnalysis.isDiscreteGradientOn_avgDiscreteGradient
      isOpen_gasPistonStateDomain convex_gasPistonStateDomain hH_cd,
     NumericalAnalysis.isDiscreteGradientOn_midpointDiscreteGradient
      isOpen_gasPistonStateDomain convex_gasPistonStateDomain hH_cd,
     hH_coord,
     NumericalAnalysis.isDiscreteGradientOn_avgDiscreteGradient
      isOpen_gasPistonStateDomain convex_gasPistonStateDomain hS_cd,
     NumericalAnalysis.isDiscreteGradientOn_midpointDiscreteGradient
      isOpen_gasPistonStateDomain convex_gasPistonStateDomain hS_cd,
     hS_coord⟩

/-- General discrete energy and entropy balance laws for `gasPistonIdealConstIPHS` with any
discrete gradient `dgH` of `H` on `gasPistonStateDomain` and any linear-gradient-preserving
discrete gradient `dg` of `S` on `gasPistonStateDomain`. -/
theorem gasPistonIdeal_discrete_balance_laws
    (dg : ((Fin 4 → ℝ) → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hdgLin : NumericalAnalysis.IsLinearGradientPreserving dg)
    {dgH : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}
    (hdgH : NumericalAnalysis.IsDiscreteGradientOn
      (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).H dgH gasPistonStateDomain)
    (hdgS : NumericalAnalysis.IsDiscreteGradientOn
      (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).S
      (dg (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).S)
      gasPistonStateDomain)
    (hstep : (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).IsDiscreteStep
      (dg (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).S) dgH h x x' u y gasPistonTau) :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
    sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
      h * ((∑ i : Fin 1,
          sys.gamma i (midpointState x x') *
            (discreteBracket (sys.J i) (dg sys.S) dgH x x') ^ 2) +
        (∑ j : Fin 1,
          sys.gammaPort j (midpointState x x') u *
            (discretePortBracket (sys.g j) (dg sys.S) dgH x x' u gasPistonTau) ^ 2)) ∧
    0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau := by
  intro sys
  have hmid : midpointState x x' ∈ sys.stateDomain := by
    have hlin : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ gasPistonStateDomain :=
      convex_gasPistonStateDomain hstep.1 hstep.2.1 (by norm_num) (by norm_num) (by norm_num)
    rwa [← smul_add, ← midpointState_def] at hlin
  exact discrete_iphs_entropy_balance_of_linear_entropy sys dg hdgLin
    gasPistonEntropy_eq_dotProduct hh hdgH hdgS hstep
    (gasPistonIdealConstIPHS_isEntropyCasimir Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda)
    (gasPistonIdealConstIPHS_isReversiblePortCasimir Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda)
    hmid

/-- Discrete energy and entropy balance laws for `gasPistonIdealConstIPHS` across all three
canonical discrete gradient methods (AVF, Gonzalez midpoint, and Itoh–Abe). -/
theorem gasPistonIdeal_discrete_balance_canonical :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.avgDiscreteGradient sys.S)
        (NumericalAnalysis.avgDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.avgDiscreteGradient sys.S)
                (NumericalAnalysis.avgDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.avgDiscreteGradient sys.S)
                (NumericalAnalysis.avgDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) ∧
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.midpointDiscreteGradient sys.S)
                (NumericalAnalysis.midpointDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.midpointDiscreteGradient sys.S)
                (NumericalAnalysis.midpointDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) ∧
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.coordDiscreteGradient sys.S)
        (NumericalAnalysis.coordDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.coordDiscreteGradient sys.S)
                (NumericalAnalysis.coordDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.coordDiscreteGradient sys.S)
                (NumericalAnalysis.coordDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) := by
  have hdgs := gasPistonIdeal_discrete_gradients Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda
  refine ⟨fun hh hstep ↦ ?_, fun hh hstep ↦ ?_, fun hh hstep ↦ ?_⟩
  · exact gasPistonIdeal_discrete_balance_laws Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda NumericalAnalysis.avgDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient
      hh hdgs.1 hdgs.2.2.2.1 hstep
  · exact gasPistonIdeal_discrete_balance_laws Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda NumericalAnalysis.midpointDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient
      hh hdgs.2.1 hdgs.2.2.2.2.1 hstep
  · exact gasPistonIdeal_discrete_balance_laws Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda NumericalAnalysis.coordDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_coordDiscreteGradient
      hh hdgs.2.2.1 hdgs.2.2.2.2.2 hstep

end BalanceWithParams

end DiscreteGradientsAndBalance

/-! ### Non-Degenerate Discrete Step Witness and Section 2.5 Specialization -/

section WitnessAndSimulation

/-- Non-degenerate discrete-gradient step witness for `gasPistonIdealConstIPHS` using the Gonzalez
midpoint discrete gradient (`midpointDiscreteGradient`), with `x, x' ∈ gasPistonStateDomain`,
`x' ≠ x`, `0 < h`, `u ∈ gasPistonInputDomain`, exact discrete energy balance `= 0`, and strictly
positive discrete entropy creation. -/
theorem exists_gasPistonIdeal_discrete_step
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hm : m ≠ 0) (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    let sys := gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    ∃ (h : ℝ) (x x' : Fin 4 → ℝ) (u y : Fin 2 → ℝ),
      x ∈ gasPistonStateDomain ∧ x' ∈ gasPistonStateDomain ∧ x' ≠ x ∧
      0 < h ∧ u ∈ gasPistonInputDomain ∧
      sys.IsDiscreteStep
        (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H)
        h x x' u y gasPistonTau ∧
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      0 < sys.S x' - sys.S x - h * dotProduct y gasPistonTau := by
  intro sys
  let x : Fin 4 → ℝ := ![Sref, Vref, 1, 0]
  let x' : Fin 4 → ℝ := ![Sref + 1, Vref, 1, 0]
  let xMid : Fin 4 → ℝ := ![Sref + 1 / 2, Vref, 1, 0]
  let Tmid : ℝ := idealGasTemperature Uref Vref Sref c N0 R (Sref + 1 / 2) Vref
  let Pmid : ℝ := idealGasPressure Uref Vref Sref c N0 R (Sref + 1 / 2) Vref
  let Td : ℝ := sys.H x' - sys.H x
  have hx_mem : x ∈ gasPistonStateDomain := by simpa [x] using hVref
  have hx'_mem : x' ∈ gasPistonStateDomain := by simpa [x'] using hVref
  have hxMid_mem : xMid ∈ gasPistonStateDomain := by simpa [xMid] using hVref
  have hne : x' ≠ x := by
    intro h
    have h0 := congrArg (fun v : Fin 4 → ℝ ↦ v 0) h
    norm_num [x, x'] at h0
  have hTmid_pos : 0 < Tmid := idealGasTemperature_pos hUref hVref hc hN0 hR hVref
  have hTd_eq : Td = Uref * (Real.exp (1 / (c * N0 * R)) - 1) := by
    dsimp only [Td, sys]
    rw [gasPistonIdealConstIPHS_H, gasPistonHamiltonian_def, gasPistonHamiltonian_def]
    simp only [x, x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [idealGasInternalEnergy_def, idealGasInternalEnergy_def, div_self hVref.ne', Real.one_rpow,
      sub_self, zero_div, Real.exp_zero, mul_one, mul_one]
    have hsub : Sref + 1 - Sref = 1 := by ring
    rw [hsub]
    ring
  have hTd_pos : 0 < Td := by
    rw [hTd_eq]
    refine mul_pos hUref (sub_pos.mpr ?_)
    rw [Real.one_lt_exp_iff]
    positivity
  let u : Fin 2 → ℝ := ![2 * Td, m * g - A * Pmid]
  have hu_mem : u ∈ gasPistonInputDomain := by
    simp only [mem_gasPistonInputDomain_iff, u, Matrix.cons_val_zero]
    positivity
  let h : ℝ := 2 * Tmid / lambdaE
  have hh_pos : 0 < h := by positivity
  let dgS := NumericalAnalysis.midpointDiscreteGradient sys.S
  let dgH := NumericalAnalysis.midpointDiscreteGradient sys.H
  let y : Fin 2 → ℝ := sys.discreteOutput dgS dgH x x' u gasPistonTau
  have hdgS : dgS x x' = ![1, 0, 0, 0] := by
    dsimp only [dgS, sys]
    rw [gasPistonIdealConstIPHS_S, gasPistonEntropy_eq_dotProduct]
    exact NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient ![1, 0, 0, 0] 0 x x'
  have hmid_eq : midpointState x x' = xMid := by
    ext i; fin_cases i <;> simp [midpointState_apply, x, x', xMid] <;> ring
  have hhalf_eq : (1 / 2 : ℝ) • (x' + x) = xMid := by
    ext i; fin_cases i <;> simp [x, x', xMid] <;> ring
  have hgradH : Dynamics.grad sys.H xMid = ![Tmid, -Pmid, m * g, 0] := by
    dsimp only [sys]
    rw [gasPistonIdealConstIPHS_H,
      grad_gasPistonIdealHamiltonian hxMid_mem hm hVref hc.ne']
    simp [xMid, Tmid, Pmid]
  have hdiff_eq : x' - x = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [x, x']
  have hdgH : dgH x x' = ![Td, -Pmid, m * g, 0] := by
    dsimp only [dgH]
    rw [NumericalAnalysis.midpointDiscreteGradient_of_ne sys.H hne, hhalf_eq, hgradH, hdiff_eq]
    have hdot1 : dotProduct (![Tmid, -Pmid, m * g, 0] : Fin 4 → ℝ) ![1, 0, 0, 0] = Tmid := by
      simp [dotProduct, Fin.sum_univ_four]
    have hdot2 : dotProduct (![1, 0, 0, 0] : Fin 4 → ℝ) ![1, 0, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_four]
    rw [hdot1, hdot2, div_one]
    ext i; fin_cases i <;> simp [Td]
  have hbrJ : dotProduct (![1, 0, 0, 0] : Fin 4 → ℝ)
      (gasPistonJ.mulVec ![Td, -Pmid, m * g, 0]) = 0 :=
    gasPiston_bracket_J Td Pmid (m * g) 0
  have hbrG : dotProduct (gasPistonG.transpose.mulVec ![1, 0, 0, 0]) u -
      dotProduct gasPistonTau (gasPistonG.transpose.mulVec ![Td, -Pmid, m * g, 0]) = Td := by
    rw [gasPiston_portBracket_g Td Pmid (m * g) 0 u]
    simp only [u, Matrix.cons_val_zero]
    ring
  have hstep_eq : x' - x = h • sys.discreteStateRHS dgS dgH x x' u gasPistonTau := by
    rw [hdiff_eq, ConstStructureIPHS.discreteStateRHS_def, hmid_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      discreteBracket_def, discretePortBracket_def, hdgS, hdgH]
    dsimp only [sys]
    simp only [gasPistonIdealConstIPHS_J, gasPistonIdealConstIPHS_M,
      gasPistonIdealConstIPHS_gamma, gasPistonIdealConstIPHS_g,
      gasPistonIdealConstIPHS_gammaPort, gasPistonIdealConstIPHS_gS]
    have hM : (gasPistonM A).mulVec ![Td, -Pmid, m * g, 0] = ![0, 0, 0, A * Pmid - m * g] := by
      rw [gasPistonM_def]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hG : gasPistonG.mulVec u = ![2 * Td, 0, 0, 0] := by
      rw [gasPistonG_def]
      ext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hGS : gasPistonGS.mulVec u = ![0, 0, 0, m * g - A * Pmid] := by
      rw [gasPistonGS_def]
      ext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hT_eq : idealGasTemperature Uref Vref Sref c N0 R (xMid 0) (xMid 1) = Tmid := rfl
    rw [hbrJ, hbrG, hM, hG, hGS, hT_eq]
    ext i; fin_cases i
    · simp [u, h]; field_simp [hTmid_pos.ne', hTd_pos.ne', hlambda.ne']
    · simp
    · simp
    · simp
  have hstep : sys.IsDiscreteStep dgS dgH h x x' u y gasPistonTau :=
    ⟨hx_mem, hx'_mem, hu_mem, hstep_eq, rfl⟩
  obtain ⟨henergy, hent_id, _⟩ := (gasPistonIdeal_discrete_balance_canonical
    Uref Vref Sref c N0 R m A g mu lambdaE hUref hVref hc hN0 hR hmu hlambda).2.1 hh_pos.le hstep
  have hent_pos : 0 < sys.S x' - sys.S x - h * dotProduct y gasPistonTau := by
    rw [hent_id, hmid_eq]
    dsimp only [dgS, dgH, sys] at hdgS hdgH
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      discreteBracket_def, discretePortBracket_def, hdgS, hdgH,
      gasPistonIdealConstIPHS_J, gasPistonIdealConstIPHS_g, hbrJ, hbrG]
    have hgp : 0 < (gasPistonIdealConstIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).gammaPort 0 xMid u :=
      sys.hgammaPort_pos 0 xMid hxMid_mem u hu_mem
    rw [sq, mul_zero, mul_zero, zero_add]
    exact mul_pos hh_pos (mul_pos hgp (sq_pos_of_pos hTd_pos))
  exact ⟨h, x, x', u, y, hx_mem, hx'_mem, hne, hh_pos, hu_mem, hstep, henergy, hent_pos⟩

/-- Section 2.5 simulation `ConstStructureIPHS` specialization with $U_{\mathrm{ref}} = 1$,
$V_{\mathrm{ref}} = 1$, $S_{\mathrm{ref}} = 0$, $g = 10$, $\mu = 1/2$, and $\lambda_e = 1$. -/
@[expose] noncomputable def simGasPistonConstIPHS
    (c N0 R m A : ℝ) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R) :
    ConstStructureIPHS 4 2 1 1 1 1 :=
  gasPistonIdealConstIPHS 1 1 0 c N0 R m A 10 (1 / 2) 1
    zero_lt_one zero_lt_one hc hN0 hR (by norm_num) zero_lt_one

/-- Section 2.5 mono-atomic ideal-gas simulation specialization with $c = 3/2$. -/
@[expose] noncomputable def simGasPistonMonoatomicConstIPHS
    (N0 R m A : ℝ) (hN0 : 0 < N0) (hR : 0 < R) :
    ConstStructureIPHS 4 2 1 1 1 1 :=
  simGasPistonConstIPHS (3 / 2) N0 R m A (by norm_num) hN0 hR

/-- `simGasPistonInitialState = (2, 4, 1, 0)` belongs to `gasPistonStateDomain`. -/
theorem simGasPistonInitialState_mem_stateDomain :
    simGasPistonInitialState ∈ gasPistonStateDomain := by
  simp [simGasPistonInitialState_def]

/-- `simGasPistonInput = (10, -10)` belongs to `gasPistonInputDomain`. -/
theorem simGasPistonInput_mem_inputDomain :
    simGasPistonInput ∈ gasPistonInputDomain := by
  simp [simGasPistonInput_def]

/-- Section 2.5 discrete balance verification for `simGasPistonConstIPHS`: the simulation initial
state `simGasPistonInitialState` and input `simGasPistonInput` lie in the physical open domains,
and any discrete-gradient step using AVF (`avgDiscreteGradient`), Gonzalez midpoint
(`midpointDiscreteGradient`), or Itoh–Abe (`coordDiscreteGradient`) preserves energy exactly and
produces non-negative discrete entropy. -/
theorem simGasPiston_discrete_balance
    (c N0 R m A : ℝ) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R) :
    let sys := simGasPistonConstIPHS c N0 R m A hc hN0 hR
    simGasPistonInitialState ∈ sys.stateDomain ∧
    simGasPistonInput ∈ sys.inputDomain ∧
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.avgDiscreteGradient sys.S)
        (NumericalAnalysis.avgDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.avgDiscreteGradient sys.S)
                (NumericalAnalysis.avgDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.avgDiscreteGradient sys.S)
                (NumericalAnalysis.avgDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) ∧
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.midpointDiscreteGradient sys.S)
                (NumericalAnalysis.midpointDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.midpointDiscreteGradient sys.S)
                (NumericalAnalysis.midpointDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) ∧
    (∀ {h : ℝ} {x x' : Fin 4 → ℝ} {u y : Fin 2 → ℝ}, 0 ≤ h →
      sys.IsDiscreteStep (NumericalAnalysis.coordDiscreteGradient sys.S)
        (NumericalAnalysis.coordDiscreteGradient sys.H) h x x' u y gasPistonTau →
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      sys.S x' - sys.S x - h * dotProduct y gasPistonTau =
        h * ((∑ i : Fin 1, sys.gamma i (midpointState x x') *
              (discreteBracket (sys.J i) (NumericalAnalysis.coordDiscreteGradient sys.S)
                (NumericalAnalysis.coordDiscreteGradient sys.H) x x') ^ 2) +
          (∑ j : Fin 1, sys.gammaPort j (midpointState x x') u *
              (discretePortBracket (sys.g j) (NumericalAnalysis.coordDiscreteGradient sys.S)
                (NumericalAnalysis.coordDiscreteGradient sys.H) x x' u gasPistonTau) ^ 2)) ∧
      0 ≤ sys.S x' - sys.S x - h * dotProduct y gasPistonTau) := by
  refine ⟨simGasPistonInitialState_mem_stateDomain, simGasPistonInput_mem_inputDomain, ?_⟩
  exact gasPistonIdeal_discrete_balance_canonical 1 1 0 c N0 R m A 10 (1 / 2) 1
    zero_lt_one zero_lt_one hc hN0 hR (by norm_num) zero_lt_one

end WitnessAndSimulation

end Papers.arxiv_2303_08034
