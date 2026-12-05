module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticRatio
public import Papers.arxiv_2304_07161.Defs

import Mathlib.Tactic.Ring

/-!
# Surrogate Minorants, Penalized Lagrangians, and NAFD Feasibility Predicates

Formalizes the SCA concave minorants/majorants, penalized and approximate Lagrangian objectives,
and all binary, relaxed, compactified active-noise, SCA, and QoS-slack feasibility predicates for
NAFD spectral and energy efficiency optimization from Mohammadi, Vu, Ngo, and Matthaiou,
*Network-Assisted Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies*
(`arXiv:2304.07161v1`).

## Main declarations

- **Surrogates, SCA minorants/majorants, and Lagrangians**: `ulSurrogateNum`, `ulSurrogateDenom`,
  `ulSurrogateSE`, `modePenalty`, `modePenaltyMajorant`, `dlSEMinorant`, `ulSEMinorant`,
  `sePenaltyLagrangian`, `seApproxLagrangian`, `eePenaltyLagrangian`, `eeApproxLagrangian`,
  `printedEtahatConvex`, `repairedEtahatConvex`, `printedTphatConvex`, `repairedTphatConvex`.
- **Feasibility predicates**: `IsBinaryMode`, `IsRelaxedMode`, `IsNonnegAux`, `IsFeasibleBase`,
  `IsFeasibleRelaxedBase`, `IsUplinkAuxFeasible`, `IsUplinkAuxApproxFeasible`, `IsCompactAuxBox`,
  `IsFeasibleSE`, `IsFeasibleSEEqui`, `IsFeasibleSERelax`, `IsFeasibleSEBinary`,
  `IsFeasibleSERelaxCompact`, `IsFeasibleSEBinaryCompact`, `IsFeasibleSEApproxBase`,
  `IsFeasibleSEApprox`, `IsFeasibleSESlackApprox`, `IsFeasibleEE`, `IsFeasibleEEFullBH`,
  `IsFeasibleEEEqui`, `IsFeasibleEERelax`, `IsFeasibleEEBinary`, `IsFeasibleEERelaxCompact`,
  `IsFeasibleEEBinaryCompact`, `IsFeasibleEEApprox`, `IsFeasibleEESlackApprox`.

## Source correspondence & formalization notes

Sections III–IV of `arXiv:2304.07161v1` (`ArXiv.tex`):
`\eqref{P:SE}`–`\eqref{s:cons}` and `\eqref{P:EE}`–`\eqref{P:EE:equi:relax:approx:s}`, including
both printed and repaired convexification constraints for `\eqref{etahat:convex}` and
`\eqref{tphat:convex}`; see `Papers/arxiv_2304_07161/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_07161

open Optimization

noncomputable section

/-! ### 1. Surrogate UL SE, Penalty, SCA Minorants, and Printed vs. Repaired Constraints -/

section SurrogateAndPenalty
variable {d : CellFreeDimensions}

/-- Surrogate UL numerator `\Psi_\ell(\tilde{\boldsymbol{\omega}})`. -/
def ulSurrogateNum (c : ChannelStatistics d) (aux : UplinkAuxVariables d)
    (l : Fin d.numULUsers) : ℝ :=
  Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ∑ m, aux.omegaTilde m l * gammaUL c m l

theorem ulSurrogateNum_def (c : ChannelStatistics d) (aux : UplinkAuxVariables d)
    (l : Fin d.numULUsers) :
    ulSurrogateNum c aux l = Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) *
      ∑ m, aux.omegaTilde m l * gammaUL c m l := by rfl

/-- Surrogate UL denominator `\Phi_\ell(\hat{\boldsymbol{\omega}}, \hat{\boldsymbol{\eta}},
\hat{\boldsymbol{\alpha}})`. -/
def ulSurrogateDenom (c : ChannelStatistics d) (aux : UplinkAuxVariables d)
    (l : Fin d.numULUsers) : ℝ :=
  c.ulMaxPower * (∑ m, ∑ q, (aux.omegaHat m l q) ^ 2 * c.betaUL m q * gammaUL c m l) +
    c.dlMaxPower * (d.numAntennas : ℝ) *
      (∑ m, ∑ i, ∑ k, aux.etaHat m i l k * c.betaAP m i * gammaUL c m l * gammaDL c i k) +
    ∑ m, aux.alphaHat m l * gammaUL c m l

theorem ulSurrogateDenom_def (c : ChannelStatistics d) (aux : UplinkAuxVariables d)
    (l : Fin d.numULUsers) :
    ulSurrogateDenom c aux l =
      c.ulMaxPower * (∑ m, ∑ q, (aux.omegaHat m l q) ^ 2 * c.betaUL m q * gammaUL c m l) +
        c.dlMaxPower * (d.numAntennas : ℝ) *
          (∑ m, ∑ i, ∑ k, aux.etaHat m i l k * c.betaAP m i * gammaUL c m l * gammaDL c i k) +
        ∑ m, aux.alphaHat m l * gammaUL c m l := by rfl

/-- Binary mode penalty `C(\mathbf{a}, \mathbf{b}) = \sum_m (a_m - a_m^2) +
\sum_m (b_m - b_m^2)`. -/
def modePenalty (x : NAFDVariables d) : ℝ :=
  (∑ m, (x.a m - (x.a m) ^ 2)) + (∑ m, (x.b m - (x.b m) ^ 2))

theorem modePenalty_def (x : NAFDVariables d) :
    modePenalty x = (∑ m, (x.a m - (x.a m) ^ 2)) + (∑ m, (x.b m - (x.b m) ^ 2)) := by rfl

/-- Linearized convex majorant `\widetilde{C}(\mathbf{a}, \mathbf{b})` expanded at `x0`. -/
def modePenaltyMajorant (x0 x : NAFDVariables d) : ℝ :=
  (∑ m, subSqMajorant (x0.a m) (x.a m)) + (∑ m, subSqMajorant (x0.b m) (x.b m))

theorem modePenaltyMajorant_def (x0 x : NAFDVariables d) :
    modePenaltyMajorant x0 x =
      (∑ m, subSqMajorant (x0.a m) (x.a m)) + (∑ m, subSqMajorant (x0.b m) (x.b m)) := by rfl

@[simp]
theorem modePenaltyMajorant_self (x0 : NAFDVariables d) :
    modePenaltyMajorant x0 x0 = modePenalty x0 := by
  rw [modePenaltyMajorant_def, modePenalty_def]
  simp only [subSqMajorant_self]

end SurrogateAndPenalty

/-- Surrogate UL spectral efficiency `\widetilde{\mathcal{S}}_{\ul,\ell}^{\vFD}`. -/
def ulSurrogateSE (d : CellFreeDimensions) (c : ChannelStatistics d)
    (aux : UplinkAuxVariables d) (l : Fin d.numULUsers) : ℝ :=
  prelogFactor d * Real.logb 2 (1 + (ulSurrogateNum c aux l) ^ 2 / ulSurrogateDenom c aux l)

theorem ulSurrogateSE_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (aux : UplinkAuxVariables d) (l : Fin d.numULUsers) :
    ulSurrogateSE d c aux l = prelogFactor d *
      Real.logb 2 (1 + (ulSurrogateNum c aux l) ^ 2 / ulSurrogateDenom c aux l) := by rfl

/-- SCA concave minorant `\widehat{\mathcal{S}}_{\dl,k}^{\vFD}` expanded at `x0`. -/
def dlSEMinorant (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x0 x : NAFDVariables d) (k : Fin d.numDLUsers) : ℝ :=
  (prelogFactor d / Real.log 2) *
    logRatioMinorant (dlSignalStrength c x0 k) (dlInterferencePlusNoise c x0 k)
      (dlSignalStrength c x k) (dlInterferencePlusNoise c x k)

theorem dlSEMinorant_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x0 x : NAFDVariables d) (k : Fin d.numDLUsers) :
    dlSEMinorant d c x0 x k = (prelogFactor d / Real.log 2) *
      logRatioMinorant (dlSignalStrength c x0 k) (dlInterferencePlusNoise c x0 k)
        (dlSignalStrength c x k) (dlInterferencePlusNoise c x k) := by rfl

/-- Exactness of `dlSEMinorant` at the expansion point `x0`. -/
theorem dlSEMinorant_self (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x0 : NAFDVariables d) (hvar : ∀ l, 0 ≤ x0.varsigma l) (k : Fin d.numDLUsers) :
    dlSEMinorant d c x0 x0 k = dlSE d c x0 k := by
  rw [dlSEMinorant_def, logRatioMinorant_self (dlInterferencePlusNoise_pos c x0 hvar k),
    dlSE_def, dlSINR_def, Real.logb]
  ring

/-- SCA concave minorant `\widehat{\mathcal{S}}_{\ul,\ell}^{\vFD}` expanded at `aux0`. -/
def ulSEMinorant (d : CellFreeDimensions) (c : ChannelStatistics d)
    (aux0 aux : UplinkAuxVariables d) (l : Fin d.numULUsers) : ℝ :=
  (prelogFactor d / Real.log 2) *
    logRatioMinorant (ulSurrogateNum c aux0 l) (ulSurrogateDenom c aux0 l)
      (ulSurrogateNum c aux l) (ulSurrogateDenom c aux l)

theorem ulSEMinorant_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (aux0 aux : UplinkAuxVariables d) (l : Fin d.numULUsers) :
    ulSEMinorant d c aux0 aux l = (prelogFactor d / Real.log 2) *
      logRatioMinorant (ulSurrogateNum c aux0 l) (ulSurrogateDenom c aux0 l)
        (ulSurrogateNum c aux l) (ulSurrogateDenom c aux l) := by rfl

/-- Exactness of `ulSEMinorant` at the expansion point `aux0` when `0 < \Phi_\ell`. -/
theorem ulSEMinorant_self (d : CellFreeDimensions) (c : ChannelStatistics d)
    (aux0 : UplinkAuxVariables d) (hden : ∀ l, 0 < ulSurrogateDenom c aux0 l)
    (l : Fin d.numULUsers) :
    ulSEMinorant d c aux0 aux0 l = ulSurrogateSE d c aux0 l := by
  rw [ulSEMinorant_def, logRatioMinorant_self (hden l), ulSurrogateSE_def, Real.logb]
  ring

/-- Penalized SE Lagrangian objective `\mathcal{L}_{\mathtt{SE}}(\widetilde{\mathbf{x}})`. -/
def sePenaltyLagrangian (d : CellFreeDimensions) (lam : ℝ) (p : SEPenaltyPoint d) : ℝ :=
  -(∑ l, p.qUL l) - (∑ k, p.qDL k) + lam * modePenalty p.x

theorem sePenaltyLagrangian_def (d : CellFreeDimensions) (lam : ℝ) (p : SEPenaltyPoint d) :
    sePenaltyLagrangian d lam p =
      -(∑ l, p.qUL l) - (∑ k, p.qDL k) + lam * modePenalty p.x := by rfl

/-- SCA approximate SE Lagrangian objective `\widehat{\mathcal{L}}_{\mathtt{SE}^{\vFD}}`. -/
def seApproxLagrangian (d : CellFreeDimensions) (lam : ℝ) (p0 p : SEPenaltyPoint d) : ℝ :=
  -(∑ l, p.qUL l) - (∑ k, p.qDL k) + lam * modePenaltyMajorant p0.x p.x

theorem seApproxLagrangian_def (d : CellFreeDimensions) (lam : ℝ) (p0 p : SEPenaltyPoint d) :
    seApproxLagrangian d lam p0 p =
      -(∑ l, p.qUL l) - (∑ k, p.qDL k) + lam * modePenaltyMajorant p0.x p.x := by rfl

/-- Penalized EE Lagrangian objective `\mathcal{L}_{\mathtt{EE}^{\vFD}}(\widehat{\mathbf{x}})`. -/
def eePenaltyLagrangian (d : CellFreeDimensions) (lam : ℝ) (p : EEPenaltyPoint d) : ℝ :=
  -p.t + lam * modePenalty p.se.x

theorem eePenaltyLagrangian_def (d : CellFreeDimensions) (lam : ℝ) (p : EEPenaltyPoint d) :
    eePenaltyLagrangian d lam p = -p.t + lam * modePenalty p.se.x := by rfl

/-- SCA approximate EE Lagrangian objective `\widehat{\mathcal{L}}_{\mathtt{EE}^{\vFD}}`. -/
def eeApproxLagrangian (d : CellFreeDimensions) (lam : ℝ) (p0 p : EEPenaltyPoint d) : ℝ :=
  -p.t + lam * modePenaltyMajorant p0.se.x p.se.x

theorem eeApproxLagrangian_def (d : CellFreeDimensions) (lam : ℝ) (p0 p : EEPenaltyPoint d) :
    eeApproxLagrangian d lam p0 p = -p.t + lam * modePenaltyMajorant p0.se.x p.se.x := by rfl

/-- Printed convexification of `\hat{\alpha}_{m\ell}\bar{\eta}_{ik} \le \hat{\eta}_{mi\ell k}`
with index typo `\hat{\alpha}_{mk}`. -/
def printedEtahatConvex {d : CellFreeDimensions} (hK : d.numDLUsers ≤ d.numULUsers)
    (aux0 aux : UplinkAuxVariables d) : Prop :=
  ∀ m i : Fin d.numAPs, ∀ l : Fin d.numULUsers, ∀ k : Fin d.numDLUsers,
    (1 / 4 : ℝ) * ((aux.alphaHat m l + aux.etaBar i k) ^ 2 -
      2 * (aux0.alphaHat m l - aux0.etaBar i k) *
        (aux.alphaHat m ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩ - aux.etaBar i k) +
      (aux0.alphaHat m l - aux0.etaBar i k) ^ 2) - aux.etaHat m i l k ≤ 0

@[simp] theorem printedEtahatConvex_iff {d : CellFreeDimensions} (hK : d.numDLUsers ≤ d.numULUsers)
    (aux0 aux : UplinkAuxVariables d) :
    printedEtahatConvex hK aux0 aux ↔
      ∀ m i : Fin d.numAPs, ∀ l : Fin d.numULUsers, ∀ k : Fin d.numDLUsers,
        (1 / 4 : ℝ) * ((aux.alphaHat m l + aux.etaBar i k) ^ 2 -
          2 * (aux0.alphaHat m l - aux0.etaBar i k) *
            (aux.alphaHat m ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩ - aux.etaBar i k) +
          (aux0.alphaHat m l - aux0.etaBar i k) ^ 2) - aux.etaHat m i l k ≤ 0 := by rfl

/-- Repaired convexification of `\hat{\alpha}_{m\ell}\bar{\eta}_{ik} \le \hat{\eta}_{mi\ell k}`. -/
def repairedEtahatConvex {d : CellFreeDimensions} (aux0 aux : UplinkAuxVariables d) : Prop :=
  ∀ m i : Fin d.numAPs, ∀ l : Fin d.numULUsers, ∀ k : Fin d.numDLUsers,
    quadProdMajorant (aux0.alphaHat m l) (aux0.etaBar i k) (aux.alphaHat m l) (aux.etaBar i k) -
      aux.etaHat m i l k ≤ 0

@[simp] theorem repairedEtahatConvex_iff {d : CellFreeDimensions}
    (aux0 aux : UplinkAuxVariables d) :
    repairedEtahatConvex aux0 aux ↔
      ∀ m i : Fin d.numAPs, ∀ l : Fin d.numULUsers, ∀ k : Fin d.numDLUsers,
        quadProdMajorant (aux0.alphaHat m l) (aux0.etaBar i k)
          (aux.alphaHat m l) (aux.etaBar i k) - aux.etaHat m i l k ≤ 0 := by rfl

/-- Printed convexification of `t\hat{p} \le \sum_\ell B q_{\ul,\ell} + \sum_k B q_{\dl,k}`
omitting bandwidth `B` on the DL sum. -/
def printedTphatConvex (d : CellFreeDimensions) (p0 p : EEPenaltyPoint d) : Prop :=
  quadProdMajorant p0.t p0.pHat p.t p.pHat ≤
    d.bandwidth * (∑ l, p.se.qUL l) + (∑ k, p.se.qDL k)

@[simp] theorem printedTphatConvex_iff (d : CellFreeDimensions) (p0 p : EEPenaltyPoint d) :
    printedTphatConvex d p0 p ↔
      quadProdMajorant p0.t p0.pHat p.t p.pHat ≤
        d.bandwidth * (∑ l, p.se.qUL l) + (∑ k, p.se.qDL k) := by rfl

/-- Repaired convexification of `t\hat{p} \le \sum_\ell B q_{\ul,\ell} + \sum_k B q_{\dl,k}`. -/
def repairedTphatConvex (d : CellFreeDimensions) (p0 p : EEPenaltyPoint d) : Prop :=
  quadProdMajorant p0.t p0.pHat p.t p.pHat ≤
    d.bandwidth * (∑ l, p.se.qUL l) + d.bandwidth * (∑ k, p.se.qDL k)

@[simp] theorem repairedTphatConvex_iff (d : CellFreeDimensions) (p0 p : EEPenaltyPoint d) :
    repairedTphatConvex d p0 p ↔
      quadProdMajorant p0.t p0.pHat p.t p.pHat ≤
        d.bandwidth * (∑ l, p.se.qUL l) + d.bandwidth * (∑ k, p.se.qDL k) := by rfl

/-! ### 2. NAFD Feasibility Predicates -/

section Feasibility
variable {d : CellFreeDimensions}

/-- Binary AP mode constraint `a_m, b_m \in \{0, 1\}`. -/
def IsBinaryMode (x : NAFDVariables d) : Prop :=
  ∀ m, (x.a m = 0 ∨ x.a m = 1) ∧ (x.b m = 0 ∨ x.b m = 1)

@[simp] theorem isBinaryMode_iff (x : NAFDVariables d) :
    IsBinaryMode x ↔ ∀ m, (x.a m = 0 ∨ x.a m = 1) ∧ (x.b m = 0 ∨ x.b m = 1) := by rfl

/-- Box relaxation `0 \le a_m, b_m \le 1` of the binary AP mode constraints. -/
def IsRelaxedMode (x : NAFDVariables d) : Prop :=
  ∀ m, (0 ≤ x.a m ∧ x.a m ≤ 1) ∧ (0 ≤ x.b m ∧ x.b m ≤ 1)

@[simp] theorem isRelaxedMode_iff (x : NAFDVariables d) :
    IsRelaxedMode x ↔ ∀ m, (0 ≤ x.a m ∧ x.a m ≤ 1) ∧ (0 ≤ x.b m ∧ x.b m ≤ 1) := by rfl

/-- Nonnegativity of all auxiliary variables in `UplinkAuxVariables`. -/
def IsNonnegAux (aux : UplinkAuxVariables d) : Prop :=
  (∀ m l, 0 ≤ aux.omega m l) ∧ (∀ m q, 0 ≤ aux.omegaBar m q) ∧
  (∀ m l, 0 ≤ aux.omegaTilde m l) ∧ (∀ m l q, 0 ≤ aux.omegaHat m l q) ∧
  (∀ m l, 0 ≤ aux.alphaTilde m l) ∧ (∀ m l, 0 ≤ aux.alphaHat m l) ∧
  (∀ i k, 0 ≤ aux.etaBar i k) ∧ (∀ m i l k, 0 ≤ aux.etaHat m i l k)

@[simp] theorem isNonnegAux_iff (aux : UplinkAuxVariables d) :
    IsNonnegAux aux ↔
      (∀ m l, 0 ≤ aux.omega m l) ∧ (∀ m q, 0 ≤ aux.omegaBar m q) ∧
      (∀ m l, 0 ≤ aux.omegaTilde m l) ∧ (∀ m l q, 0 ≤ aux.omegaHat m l q) ∧
      (∀ m l, 0 ≤ aux.alphaTilde m l) ∧ (∀ m l, 0 ≤ aux.alphaHat m l) ∧
      (∀ i k, 0 ≤ aux.etaBar i k) ∧ (∀ m i l k, 0 ≤ aux.etaHat m i l k) := by rfl

/-- Base physical and power constraints shared by the NAFD formulations. -/
def IsFeasibleBase (c : ChannelStatistics d) (x : NAFDVariables d) : Prop :=
  (∀ m, x.a m + x.b m = 1) ∧ (∀ m k, 0 ≤ x.theta m k) ∧
  (∀ m, x.a m = 0 → ∀ k, x.theta m k = 0) ∧
  (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
  (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1)

@[simp] theorem isFeasibleBase_iff (c : ChannelStatistics d) (x : NAFDVariables d) :
    IsFeasibleBase c x ↔
      (∀ m, x.a m + x.b m = 1) ∧ (∀ m k, 0 ≤ x.theta m k) ∧
      (∀ m, x.a m = 0 → ∀ k, x.theta m k = 0) ∧
      (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
      (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1) := by rfl

/-- Relaxed continuous base constraints (`\eqref{abrelax}`, `\eqref{sumab}`, `\eqref{theta}`,
`\eqref{etaa:relation:2}`, `\eqref{DL:power:cons}`, `\eqref{UL:power:cons}`,
`\eqref{eq:alphml}`). -/
def IsFeasibleRelaxedBase (c : ChannelStatistics d) (x : NAFDVariables d) : Prop :=
  IsRelaxedMode x ∧ (∀ m, x.a m + x.b m = 1) ∧ (∀ m k, 0 ≤ x.theta m k) ∧
  (∀ m k, (d.numAntennas : ℝ) * gammaDL c m k * (x.theta m k) ^ 2 ≤ x.a m) ∧
  (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
  (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1)

@[simp] theorem isFeasibleRelaxedBase_iff (c : ChannelStatistics d) (x : NAFDVariables d) :
    IsFeasibleRelaxedBase c x ↔
      IsRelaxedMode x ∧ (∀ m, x.a m + x.b m = 1) ∧ (∀ m k, 0 ≤ x.theta m k) ∧
      (∀ m k, (d.numAntennas : ℝ) * gammaDL c m k * (x.theta m k) ^ 2 ≤ x.a m) ∧
      (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
      (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1) := by rfl

/-- Exact uplink auxiliary constraints `\eqref{omega}`–`\eqref{etahat}`. -/
def IsUplinkAuxFeasible (x : NAFDVariables d) (aux : UplinkAuxVariables d) : Prop :=
  (∀ m l, (aux.omega m l) ^ 2 ≤ x.b m * x.varsigma l) ∧
  (∀ m q, (aux.omegaBar m q) ^ 2 ≥ x.b m * x.varsigma q) ∧
  (∀ m l, aux.omega m l * x.alpha m l ≥ aux.omegaTilde m l) ∧
  (∀ m l q, aux.omegaBar m q * x.alpha m l ≤ aux.omegaHat m l q) ∧
  (∀ m l, (x.alpha m l) ^ 2 ≤ aux.alphaTilde m l) ∧
  (∀ m l, x.b m * aux.alphaTilde m l ≤ aux.alphaHat m l) ∧
  (∀ i k, (x.theta i k) ^ 2 ≤ aux.etaBar i k) ∧
  (∀ m i l k, aux.alphaHat m l * aux.etaBar i k ≤ aux.etaHat m i l k)

@[simp] theorem isUplinkAuxFeasible_iff (x : NAFDVariables d) (aux : UplinkAuxVariables d) :
    IsUplinkAuxFeasible x aux ↔
      (∀ m l, (aux.omega m l) ^ 2 ≤ x.b m * x.varsigma l) ∧
      (∀ m q, (aux.omegaBar m q) ^ 2 ≥ x.b m * x.varsigma q) ∧
      (∀ m l, aux.omega m l * x.alpha m l ≥ aux.omegaTilde m l) ∧
      (∀ m l q, aux.omegaBar m q * x.alpha m l ≤ aux.omegaHat m l q) ∧
      (∀ m l, (x.alpha m l) ^ 2 ≤ aux.alphaTilde m l) ∧
      (∀ m l, x.b m * aux.alphaTilde m l ≤ aux.alphaHat m l) ∧
      (∀ i k, (x.theta i k) ^ 2 ≤ aux.etaBar i k) ∧
      (∀ m i l k, aux.alphaHat m l * aux.etaBar i k ≤ aux.etaHat m i l k) := by rfl

/-- Convexified uplink auxiliary constraints `\eqref{alphatilde}`, `\eqref{etatilde}`, and
`\eqref{omega:1:convex}`–`\eqref{etahat:convex}` expanded at `(x0, aux0)`. -/
def IsUplinkAuxApproxFeasible (x0 x : NAFDVariables d)
    (aux0 aux : UplinkAuxVariables d) : Prop :=
  (∀ m l, (x.alpha m l) ^ 2 ≤ aux.alphaTilde m l) ∧
  (∀ i k, (x.theta i k) ^ 2 ≤ aux.etaBar i k) ∧
  (∀ m l, (aux.omega m l) ^ 2 +
    negQuadProdMajorant (x0.b m) (x0.varsigma l) (x.b m) (x.varsigma l) ≤ 0) ∧
  (∀ m q, quadProdMajorant (x0.b m) (x0.varsigma q) (x.b m) (x.varsigma q) -
    2 * aux0.omegaBar m q * aux.omegaBar m q + (aux0.omegaBar m q) ^ 2 ≤ 0) ∧
  (∀ m l, aux.omegaTilde m l +
    negQuadProdMajorant (aux0.omega m l) (x0.alpha m l) (aux.omega m l) (x.alpha m l) ≤ 0) ∧
  (∀ m l q, quadProdMajorant (aux0.omegaBar m q) (x0.alpha m l) (aux.omegaBar m q) (x.alpha m l) -
    aux.omegaHat m l q ≤ 0) ∧
  (∀ m l, quadProdMajorant (x0.b m) (aux0.alphaTilde m l) (x.b m) (aux.alphaTilde m l) -
    aux.alphaHat m l ≤ 0) ∧
  repairedEtahatConvex aux0 aux

@[simp] theorem isUplinkAuxApproxFeasible_iff (x0 x : NAFDVariables d)
    (aux0 aux : UplinkAuxVariables d) :
    IsUplinkAuxApproxFeasible x0 x aux0 aux ↔
      (∀ m l, (x.alpha m l) ^ 2 ≤ aux.alphaTilde m l) ∧
      (∀ i k, (x.theta i k) ^ 2 ≤ aux.etaBar i k) ∧
      (∀ m l, (aux.omega m l) ^ 2 +
        negQuadProdMajorant (x0.b m) (x0.varsigma l) (x.b m) (x.varsigma l) ≤ 0) ∧
      (∀ m q, quadProdMajorant (x0.b m) (x0.varsigma q) (x.b m) (x.varsigma q) -
        2 * aux0.omegaBar m q * aux.omegaBar m q + (aux0.omegaBar m q) ^ 2 ≤ 0) ∧
      (∀ m l, aux.omegaTilde m l +
        negQuadProdMajorant (aux0.omega m l) (x0.alpha m l) (aux.omega m l) (x.alpha m l) ≤ 0) ∧
      (∀ m l q,
        quadProdMajorant (aux0.omegaBar m q) (x0.alpha m l) (aux.omegaBar m q) (x.alpha m l) -
          aux.omegaHat m l q ≤ 0) ∧
      (∀ m l, quadProdMajorant (x0.b m) (aux0.alphaTilde m l) (x.b m) (aux.alphaTilde m l) -
        aux.alphaHat m l ≤ 0) ∧
      repairedEtahatConvex aux0 aux := by rfl

/-- Upper box bound `R` on the unbounded power and upper-epigraph auxiliary coordinates. -/
def IsCompactAuxBox (R : ℝ) (p : SEPenaltyPoint d) : Prop :=
  (∀ m k, p.x.theta m k ≤ R) ∧ (∀ m q, p.aux.omegaBar m q ≤ R) ∧
  (∀ m l q, p.aux.omegaHat m l q ≤ R) ∧ (∀ m l, p.aux.alphaTilde m l ≤ R) ∧
  (∀ m l, p.aux.alphaHat m l ≤ R) ∧ (∀ i k, p.aux.etaBar i k ≤ R) ∧
  (∀ m i l k, p.aux.etaHat m i l k ≤ R)

@[simp] theorem isCompactAuxBox_iff (R : ℝ) (p : SEPenaltyPoint d) :
    IsCompactAuxBox R p ↔
      (∀ m k, p.x.theta m k ≤ R) ∧ (∀ m q, p.aux.omegaBar m q ≤ R) ∧
      (∀ m l q, p.aux.omegaHat m l q ≤ R) ∧ (∀ m l, p.aux.alphaTilde m l ≤ R) ∧
      (∀ m l, p.aux.alphaHat m l ≤ R) ∧ (∀ i k, p.aux.etaBar i k ≤ R) ∧
      (∀ m i l k, p.aux.etaHat m i l k ≤ R) := by rfl

end Feasibility

section ProblemFeasibility
variable (d : CellFreeDimensions) (c : ChannelStatistics d)

/-- Feasibility predicate for the original sum SE maximization problem `\eqref{P:SE}`. -/
def IsFeasibleSE (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop :=
  IsBinaryMode x ∧ IsFeasibleBase c x ∧
  (∀ l, ulSE d c x l ≥ sUL l) ∧ (∀ k, dlSE d c x k ≥ sDL k)

@[simp] theorem isFeasibleSE_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) :
    IsFeasibleSE d c sUL sDL x ↔ IsBinaryMode x ∧ IsFeasibleBase c x ∧
      (∀ l, ulSE d c x l ≥ sUL l) ∧ (∀ k, dlSE d c x k ≥ sDL k) := by rfl

/-- Feasibility predicate for the epigraph SE reformulation `\eqref{P:SE:equi}`. -/
def IsFeasibleSEEqui (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) (qUL : Fin d.numULUsers → ℝ) (qDL : Fin d.numDLUsers → ℝ) : Prop :=
  IsBinaryMode x ∧ IsFeasibleBase c x ∧
  (∀ l, ulSE d c x l ≥ qUL l) ∧ (∀ l, qUL l ≥ sUL l) ∧
  (∀ k, dlSE d c x k ≥ qDL k) ∧ (∀ k, qDL k ≥ sDL k)

@[simp] theorem isFeasibleSEEqui_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) (qUL : Fin d.numULUsers → ℝ) (qDL : Fin d.numDLUsers → ℝ) :
    IsFeasibleSEEqui d c sUL sDL x qUL qDL ↔ IsBinaryMode x ∧ IsFeasibleBase c x ∧
      (∀ l, ulSE d c x l ≥ qUL l) ∧ (∀ l, qUL l ≥ sUL l) ∧
      (∀ k, dlSE d c x k ≥ qDL k) ∧ (∀ k, qDL k ≥ sDL k) := by rfl

/-- Relaxed continuous feasible set `\widetilde{\mathcal{F}}` without penalty. -/
def IsFeasibleSERelax (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p : SEPenaltyPoint d) : Prop :=
  IsFeasibleRelaxedBase c p.x ∧ IsNonnegAux p.aux ∧ IsUplinkAuxFeasible p.x p.aux ∧
  (∀ l, ulSurrogateSE d c p.aux l ≥ p.qUL l) ∧ (∀ l, p.qUL l ≥ sUL l) ∧
  (∀ k, dlSE d c p.x k ≥ p.qDL k) ∧ (∀ k, p.qDL k ≥ sDL k)

@[simp] theorem isFeasibleSERelax_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p : SEPenaltyPoint d) :
    IsFeasibleSERelax d c sUL sDL p ↔
      IsFeasibleRelaxedBase c p.x ∧ IsNonnegAux p.aux ∧ IsUplinkAuxFeasible p.x p.aux ∧
      (∀ l, ulSurrogateSE d c p.aux l ≥ p.qUL l) ∧ (∀ l, p.qUL l ≥ sUL l) ∧
      (∀ k, dlSE d c p.x k ≥ p.qDL k) ∧ (∀ k, p.qDL k ≥ sDL k) := by rfl

/-- Exact augmented feasible set `\mathcal{F}` including `C(\mathbf{a}, \mathbf{b}) \le 0`. -/
def IsFeasibleSEBinary (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p : SEPenaltyPoint d) : Prop :=
  IsFeasibleSERelax d c sUL sDL p ∧ modePenalty p.x ≤ 0

@[simp] theorem isFeasibleSEBinary_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p : SEPenaltyPoint d) :
    IsFeasibleSEBinary d c sUL sDL p ↔
      IsFeasibleSERelax d c sUL sDL p ∧ modePenalty p.x ≤ 0 := by rfl

/-- Compactified active-noise relaxed feasible set `\widetilde{\mathcal{F}}_{\delta, R}` with
`∀ l, \delta \le \Phi_\ell` and box bound `R` (sharp repair domain for Proposition 1). -/
def IsFeasibleSERelaxCompact (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (δ R : ℝ) (p : SEPenaltyPoint d) : Prop :=
  IsFeasibleSERelax d c sUL sDL p ∧ (∀ l, δ ≤ ulSurrogateDenom c p.aux l) ∧ IsCompactAuxBox R p

@[simp] theorem isFeasibleSERelaxCompact_iff (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (δ R : ℝ) (p : SEPenaltyPoint d) :
    IsFeasibleSERelaxCompact d c sUL sDL δ R p ↔
      IsFeasibleSERelax d c sUL sDL p ∧ (∀ l, δ ≤ ulSurrogateDenom c p.aux l) ∧
        IsCompactAuxBox R p := by rfl

/-- Compactified active-noise binary feasible set `\mathcal{F}_{\delta, R}` for Proposition 1. -/
def IsFeasibleSEBinaryCompact (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (δ R : ℝ) (p : SEPenaltyPoint d) : Prop :=
  IsFeasibleSERelaxCompact d c sUL sDL δ R p ∧ modePenalty p.x ≤ 0

@[simp] theorem isFeasibleSEBinaryCompact_iff (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (δ R : ℝ) (p : SEPenaltyPoint d) :
    IsFeasibleSEBinaryCompact d c sUL sDL δ R p ↔
      IsFeasibleSERelaxCompact d c sUL sDL δ R p ∧ modePenalty p.x ≤ 0 := by rfl

/-- Convexified SCA feasible set `\widehat{\mathcal{F}}(\widetilde{\mathbf{x}}^{(n)})` without
QoS lower bounds. -/
def IsFeasibleSEApproxBase (p0 p : SEPenaltyPoint d) : Prop :=
  IsFeasibleRelaxedBase c p.x ∧ IsNonnegAux p.aux ∧
  IsUplinkAuxApproxFeasible p0.x p.x p0.aux p.aux ∧
  (∀ k, dlSEMinorant d c p0.x p.x k ≥ p.qDL k) ∧
  (∀ l, ulSEMinorant d c p0.aux p.aux l ≥ p.qUL l)

@[simp] theorem isFeasibleSEApproxBase_iff (p0 p : SEPenaltyPoint d) :
    IsFeasibleSEApproxBase d c p0 p ↔
      IsFeasibleRelaxedBase c p.x ∧ IsNonnegAux p.aux ∧
      IsUplinkAuxApproxFeasible p0.x p.x p0.aux p.aux ∧
      (∀ k, dlSEMinorant d c p0.x p.x k ≥ p.qDL k) ∧
      (∀ l, ulSEMinorant d c p0.aux p.aux l ≥ p.qUL l) := by rfl

/-- Convexified SCA feasible set `\widehat{\mathcal{F}}(\widetilde{\mathbf{x}}^{(n)})` for SE. -/
def IsFeasibleSEApprox (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p0 p : SEPenaltyPoint d) : Prop :=
  IsFeasibleSEApproxBase d c p0 p ∧ (∀ l, p.qUL l ≥ sUL l) ∧ (∀ k, p.qDL k ≥ sDL k)

@[simp] theorem isFeasibleSEApprox_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p0 p : SEPenaltyPoint d) :
    IsFeasibleSEApprox d c sUL sDL p0 p ↔
      IsFeasibleSEApproxBase d c p0 p ∧ (∀ l, p.qUL l ≥ sUL l) ∧ (∀ k, p.qDL k ≥ sDL k) := by
  rfl

/-- Slack-extended SCA feasible set for Remark 1 (infeasible SE maximization). -/
def IsFeasibleSESlackApprox (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p0 p : SEPenaltyPoint d) (z : QoSSlackExtension d) : Prop :=
  IsFeasibleSEApproxBase d c p0 p ∧
  (∀ l, p.qUL l + z.zUL l ≥ sUL l) ∧ (∀ k, p.qDL k + z.zDL k ≥ sDL k) ∧
  (∀ l, 0 ≤ z.zUL l) ∧ (∀ k, 0 ≤ z.zDL k)

@[simp] theorem isFeasibleSESlackApprox_iff (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p0 p : SEPenaltyPoint d) (z : QoSSlackExtension d) :
    IsFeasibleSESlackApprox d c sUL sDL p0 p z ↔
      IsFeasibleSEApproxBase d c p0 p ∧
      (∀ l, p.qUL l + z.zUL l ≥ sUL l) ∧ (∀ k, p.qDL k + z.zDL k ≥ sDL k) ∧
      (∀ l, 0 ≤ z.zUL l) ∧ (∀ k, 0 ≤ z.zDL k) := by rfl

/-- Feasibility predicate for the original EE maximization problem `\eqref{P:EE}`. -/
def IsFeasibleEE (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop :=
  IsFeasibleSE d c sUL sDL x

@[simp] theorem isFeasibleEE_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) :
    IsFeasibleEE d c sUL sDL x ↔ IsFeasibleSE d c sUL sDL x := by rfl

/-- Feasibility predicate for the full-backhaul EE maximization problem `\eqref{P:EE:fullbh}`. -/
def IsFeasibleEEFullBH (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop :=
  IsFeasibleSE d c sUL sDL x

@[simp] theorem isFeasibleEEFullBH_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) :
    IsFeasibleEEFullBH d c sUL sDL x ↔ IsFeasibleSE d c sUL sDL x := by rfl

/-- Feasibility predicate for the epigraph EE reformulation `\eqref{P:EE:fullbh:2}`. -/
def IsFeasibleEEEqui (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (x : NAFDVariables d) (qUL : Fin d.numULUsers → ℝ)
    (qDL : Fin d.numDLUsers → ℝ) (t pHat : ℝ) : Prop :=
  IsFeasibleSEEqui d c sUL sDL x qUL qDL ∧
  t * pHat ≤ (∑ l, d.bandwidth * qUL l) + (∑ k, d.bandwidth * qDL k) ∧
  pHat ≥ effectiveCircuitAndTxPower d c cp x

@[simp] theorem isFeasibleEEEqui_iff (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (x : NAFDVariables d) (qUL : Fin d.numULUsers → ℝ)
    (qDL : Fin d.numDLUsers → ℝ) (t pHat : ℝ) :
    IsFeasibleEEEqui d c cp sUL sDL x qUL qDL t pHat ↔
      IsFeasibleSEEqui d c sUL sDL x qUL qDL ∧
      t * pHat ≤ (∑ l, d.bandwidth * qUL l) + (∑ k, d.bandwidth * qDL k) ∧
      pHat ≥ effectiveCircuitAndTxPower d c cp x := by rfl

/-- Relaxed continuous feasible set `\widetilde{\mathcal{H}}` for EE maximization. -/
def IsFeasibleEERelax (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p : EEPenaltyPoint d) : Prop :=
  IsFeasibleSERelax d c sUL sDL p.se ∧
  p.t * p.pHat ≤ (∑ l, d.bandwidth * p.se.qUL l) + (∑ k, d.bandwidth * p.se.qDL k) ∧
  p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x

@[simp] theorem isFeasibleEERelax_iff (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p : EEPenaltyPoint d) :
    IsFeasibleEERelax d c cp sUL sDL p ↔
      IsFeasibleSERelax d c sUL sDL p.se ∧
      p.t * p.pHat ≤ (∑ l, d.bandwidth * p.se.qUL l) + (∑ k, d.bandwidth * p.se.qDL k) ∧
      p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x := by rfl

/-- Exact augmented feasible set `\mathcal{H}` for EE maximization. -/
def IsFeasibleEEBinary (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p : EEPenaltyPoint d) : Prop :=
  IsFeasibleEERelax d c cp sUL sDL p ∧ modePenalty p.se.x ≤ 0

@[simp] theorem isFeasibleEEBinary_iff (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p : EEPenaltyPoint d) :
    IsFeasibleEEBinary d c cp sUL sDL p ↔
      IsFeasibleEERelax d c cp sUL sDL p ∧ modePenalty p.se.x ≤ 0 := by rfl

/-- Compactified active-noise relaxed feasible set
`\widetilde{\mathcal{H}}_{\delta, R, \delta_P, R_P}` (sharp repair domain for Proposition 2). -/
def IsFeasibleEERelaxCompact (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (δ R δP RP : ℝ) (p : EEPenaltyPoint d) : Prop :=
  IsFeasibleEERelax d c cp sUL sDL p ∧ IsFeasibleSERelaxCompact d c sUL sDL δ R p.se ∧
  0 ≤ p.t ∧ δP ≤ p.pHat ∧ p.pHat ≤ RP

@[simp] theorem isFeasibleEERelaxCompact_iff (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (δ R δP RP : ℝ) (p : EEPenaltyPoint d) :
    IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p ↔
      IsFeasibleEERelax d c cp sUL sDL p ∧ IsFeasibleSERelaxCompact d c sUL sDL δ R p.se ∧
      0 ≤ p.t ∧ δP ≤ p.pHat ∧ p.pHat ≤ RP := by rfl

/-- Compactified active-noise binary feasible set `\mathcal{H}_{\delta, R, \delta_P, R_P}` for
Proposition 2. -/
def IsFeasibleEEBinaryCompact (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (δ R δP RP : ℝ) (p : EEPenaltyPoint d) : Prop :=
  IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p ∧ modePenalty p.se.x ≤ 0

@[simp] theorem isFeasibleEEBinaryCompact_iff (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (δ R δP RP : ℝ) (p : EEPenaltyPoint d) :
    IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p ↔
      IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p ∧ modePenalty p.se.x ≤ 0 := by rfl

/-- Convexified SCA feasible set `\widehat{\mathcal{H}}(\widehat{\mathbf{x}}^{(n)})` for EE. -/
def IsFeasibleEEApprox (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p0 p : EEPenaltyPoint d) : Prop :=
  IsFeasibleSEApprox d c sUL sDL p0.se p.se ∧
  repairedTphatConvex d p0 p ∧ p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x

@[simp] theorem isFeasibleEEApprox_iff (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p0 p : EEPenaltyPoint d) :
    IsFeasibleEEApprox d c cp sUL sDL p0 p ↔
      IsFeasibleSEApprox d c sUL sDL p0.se p.se ∧
      repairedTphatConvex d p0 p ∧ p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x := by rfl

/-- Slack-extended SCA feasible set for Remark 2 (infeasible EE maximization). -/
def IsFeasibleEESlackApprox (cp : CircuitPowerRates d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) (p0 p : EEPenaltyPoint d) (z : QoSSlackExtension d) : Prop :=
  IsFeasibleSESlackApprox d c sUL sDL p0.se p.se z ∧
  repairedTphatConvex d p0 p ∧ p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x

@[simp] theorem isFeasibleEESlackApprox_iff (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (p0 p : EEPenaltyPoint d) (z : QoSSlackExtension d) :
    IsFeasibleEESlackApprox d c cp sUL sDL p0 p z ↔
      IsFeasibleSESlackApprox d c sUL sDL p0.se p.se z ∧
      repairedTphatConvex d p0 p ∧ p.pHat ≥ effectiveCircuitAndTxPower d c cp p.se.x := by rfl

end ProblemFeasibility

end

end Papers.arxiv_2304_07161
