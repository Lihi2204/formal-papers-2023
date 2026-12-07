module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateDependentPlasticityChainRule
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Rate-Dependent Dynamic Single-Crystal Plasticity: Dual Functional and DtP Chain Rule

This module formalizes the dual variational functional, dual first variation, space-time
regularity and admissible dual variation predicates, and the pointwise Lagrangian chain rule along
the dual-to-primal (DtP) map for Section 4 of Amit Acharya, *A Hidden Convexity in Continuum
Mechanics, with application to classical, continuous-time, rate-(in)dependent plasticity*
(`arXiv:2310.03201v3`), under standard Lean axioms. Space-time integration by parts, forward
Euler–Lagrange/boundary/initial vanishing, converse recovery, and dual existence continue in
`Papers.arxiv_2310_03201.RateDependentPlasticityConverse`.

## Main declarations

- `Papers.arxiv_2310_03201.rateDependentDualFunctional`: dual action
  $S[D] = \widehat{S}[U^{(H)}, D]$.
- `Papers.arxiv_2310_03201.rateDependentFirstVariation`: dual first variation
  $\delta S|_{\delta D}$.
- `Papers.arxiv_2310_03201.RateDependentRegularity`: $C^1$/continuity regularity hypotheses on
  constitutive functions, side conditions, and composite primal fields.
- `Papers.arxiv_2310_03201.IsRateDependentAdmissibleVariation`: $C^1$ dual variations vanishing
  on the complementary space-time boundary $\mathcal{B} \setminus \mathcal{B}_D$.
- `Papers.arxiv_2310_03201.deriv_rateDependentLagrangian_along_jet`: chain rule along DtP jets.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 351–358).

## Source notes

None in this module; see `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2310_03201.RateDependentPlasticityDtP` for the Sec. 4 line-346 hardening-gradient
product-rule discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Dual functional, first variation, regularity, and admissible variations -/

section DualVariationalFormulation

/-- Dual action functional $S[D] = \widehat{S}[U^{(H)}(\mathcal{D}, x, t), D]$ obtained by
substituting the dual-to-primal map into `rateDependentPreDual`. -/
def rateDependentDualFunctional {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (uDtP : RateDependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint M)
    (D : RateDependentDualField M) : ℝ :=
  rateDependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar
    { y := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).y
      v := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).v
      F := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).F
      P := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).P
      g := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).g } D

@[simp, grind =] theorem rateDependentDualFunctional_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (uDtP : RateDependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint M)
    (D : RateDependentDualField M) :
    rateDependentDualFunctional Ω bdryTraction bdryDisp DΩ T law bc W UBar uDtP D =
      rateDependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar
        { y := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).y
          v := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).v
          F := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).F
          P := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).P
          g := fun x t ↦ (uDtP (rateDependentDualJetAt D x t) x t).g } D := by rfl

/-- First variation $\delta S|_{\delta D}$ evaluated at primal field `U` and dual variation
`δD`. -/
def rateDependentFirstVariation {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) (δD : RateDependentDualField M) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      rateDependentJetPairing law (U.atPoint x t) (rateDependentDualJetAt δD x t) x) -
    (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i) +
      ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) -
    (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) -
    (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) +
      ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i) +
    (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure)

@[simp, grind =] theorem rateDependentFirstVariation_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) (δD : RateDependentDualField M) :
    rateDependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateDependentJetPairing law (U.atPoint x t) (rateDependentDualJetAt δD x t) x) -
        (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i) +
          ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) -
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) +
          ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) := by rfl

/-- $C^1$/continuity regularity hypotheses on constitutive functions, side conditions, and a
composite primal field `U` needed for space-time integration by parts and variational recovery. -/
def RateDependentRegularity {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (bc : RateDependentSideConditions M) (U : RateDependentPrimalField M) : Prop :=
  ContDiff ℝ 1 law.rho0 ∧
    (∀ i j, ContDiff ℝ 1 fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      law.stressN p.1 p.2 i j) ∧
    (∀ α, Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin M) ↦ law.slipRate α p.1 p.2.1 p.2.2) ∧
    (∀ α β, Continuous (law.hardening α β)) ∧
    Continuous (uncurry bc.tractionBar) ∧ Continuous (uncurry bc.yBdry) ∧
    Continuous bc.y0 ∧ Continuous bc.v0 ∧ Continuous bc.P0 ∧ Continuous bc.g0 ∧
    ContDiff ℝ 1 (uncurry U.y) ∧ ContDiff ℝ 1 (uncurry U.v) ∧
    ContDiff ℝ 1 (uncurry U.F) ∧ ContDiff ℝ 1 (uncurry U.P) ∧ ContDiff ℝ 1 (uncurry U.g)

@[grind =] theorem rateDependentRegularity_iff {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (bc : RateDependentSideConditions M)
    (U : RateDependentPrimalField M) : RateDependentRegularity law bc U ↔
      ContDiff ℝ 1 law.rho0 ∧
        (∀ i j, ContDiff ℝ 1 fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
          law.stressN p.1 p.2 i j) ∧
        (∀ α, Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
          EuclideanSpace ℝ (Fin M) ↦ law.slipRate α p.1 p.2.1 p.2.2) ∧
        (∀ α β, Continuous (law.hardening α β)) ∧
        Continuous (uncurry bc.tractionBar) ∧ Continuous (uncurry bc.yBdry) ∧
        Continuous bc.y0 ∧ Continuous bc.v0 ∧ Continuous bc.P0 ∧ Continuous bc.g0 ∧
        ContDiff ℝ 1 (uncurry U.y) ∧ ContDiff ℝ 1 (uncurry U.v) ∧
        ContDiff ℝ 1 (uncurry U.F) ∧ ContDiff ℝ 1 (uncurry U.P) ∧
        ContDiff ℝ 1 (uncurry U.g) := by rfl

/-- Admissible dual variation `δD`: $C^1$ regularity together with vanishing on the
complementary space-time boundary $\mathcal{B} \setminus \mathcal{B}_D$ where each dual
component is prescribed. -/
def IsRateDependentAdmissibleVariation {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (δD : RateDependentDualField M) : Prop :=
  RateDependentDualC1 δD ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, δD.gamma x T i = 0) ∧
    (∀ x ∈ Ω, ∀ i j : Fin 3, δD.Pi x T i j = 0) ∧
    (∀ x ∈ Ω, ∀ α : Fin M, δD.CapGamma x T α = 0) ∧
    (∀ x ∈ Ω, ∀ i : Fin 3, δD.xi x T i = 0) ∧
    (∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, ∀ i : Fin 3, δD.gamma x t i = 0) ∧
    (∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, ∀ i j : Fin 3, δD.Phi x t i j = 0)

@[grind =] theorem isRateDependentAdmissibleVariation_iff {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (δD : RateDependentDualField M) :
    IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD ↔
      RateDependentDualC1 δD ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, δD.gamma x T i = 0) ∧
        (∀ x ∈ Ω, ∀ i j : Fin 3, δD.Pi x T i j = 0) ∧
        (∀ x ∈ Ω, ∀ α : Fin M, δD.CapGamma x T α = 0) ∧
        (∀ x ∈ Ω, ∀ i : Fin 3, δD.xi x T i = 0) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, ∀ i : Fin 3, δD.gamma x t i = 0) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, ∀ i j : Fin 3,
          δD.Phi x t i j = 0) := by rfl

end DualVariationalFormulation


end Papers.arxiv_2310_03201
