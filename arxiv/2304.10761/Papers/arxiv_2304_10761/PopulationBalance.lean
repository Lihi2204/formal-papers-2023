module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adeel Muneer, Tobias Schikarski, and Lukas Pflug, "Exact Method of Moments for multi-dimensional
population balance equations", arXiv:2304.10761 (2023-04-21), https://arxiv.org/abs/2304.10761v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PDE.ContinuityTransport

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Dimensional Population Balance Equations and Exact Method of Moments

Lean 4 formalization (under standard Lean axioms) of Sections 1–2 and Equation (16) of
Adeel Muneer, Tobias Schikarski, and Lukas Pflug, *Exact Method of Moments for multi-dimensional
population balance equations* (`main.tex`, `arXiv:2304.10761v1`),
built directly over `TauCeti.PDE` (`PaperLib.Analysis.PDE.ContinuityTransport`) and
`ODE.nonautFlow` (`PaperLib.Analysis.ODE.NonautonomousFlow`).

## Main declarations

- **Definition 1 (MD-PBE and mass balance)**:
  - `Papers.arxiv_2304_10761.IsMassBalanceOn`, `Papers.arxiv_2304_10761.isMassBalanceOn_def`,
    `Papers.arxiv_2304_10761.isMassBalanceOn_iff`,
    `Papers.arxiv_2304_10761.IsMassBalanceOn.mono`,
    `Papers.arxiv_2304_10761.IsMassBalanceOn.apply`,
    `Papers.arxiv_2304_10761.IsMassBalanceOn.congr_density`.
  - `Papers.arxiv_2304_10761.IsPopulationBalanceSolution`,
    `Papers.arxiv_2304_10761.isPopulationBalanceSolution_def`,
    `Papers.arxiv_2304_10761.isPopulationBalanceSolution_iff`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution.mono`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution.isClassicalContinuitySolution`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution.isClassicalContinuityEquation`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution.init`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution.isMassBalanceOn`.
- **Definition 2 (Integral fixed-point formulation for concentrations)**:
  - `Papers.arxiv_2304_10761.IsConcentrationFixedPoint`,
    `Papers.arxiv_2304_10761.isConcentrationFixedPoint_def`,
    `Papers.arxiv_2304_10761.isConcentrationFixedPoint_iff`,
    `Papers.arxiv_2304_10761.IsConcentrationFixedPoint.mono`,
    `Papers.arxiv_2304_10761.IsConcentrationFixedPoint.apply`.
- **Section 2 & Eq (16) (Method of characteristics, eMoM equivalence, and forward transport)**:
  - `Papers.arxiv_2304_10761.charDensity_solves_pbe_pde`,
    `Papers.arxiv_2304_10761.isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint`,
    `Papers.arxiv_2304_10761.isPopulationBalanceSolution_of_isConcentrationFixedPoint`,
    `Papers.arxiv_2304_10761.isConcentrationFixedPoint_of_isPopulationBalanceSolution`.
  - `Papers.arxiv_2304_10761.charDensity_forward_eq`,
    `Papers.arxiv_2304_10761.charDensity_forward_inv_det`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_div_det`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_of_isCharFlowOn`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_div_det_of_isCharFlowOn`.
  - `Papers.arxiv_2304_10761.isCharFlowOn_pbe_nonautFlow`,
    `Papers.arxiv_2304_10761.det_fderiv_nonautFlow_pos`,
    `Papers.arxiv_2304_10761.isMassBalanceOn_nonautFlow_iff_isConcentrationFixedPoint`.
- **Intended-domain non-vacuity witness**:
  - `Papers.arxiv_2304_10761.isPopulationBalanceSolution_radialScaling_witness`.

## Source correspondence

- `main.tex` (`arXiv:2304.10761v1`):
  - Section 1, Definition 1 (, , lines 32–55):
    `Papers.arxiv_2304_10761.IsMassBalanceOn`,
    `Papers.arxiv_2304_10761.IsPopulationBalanceSolution`.
  - Section 2 (, lines 63–91):
    - Characteristic solution  and ODE  (lines 65–79):
      `TauCeti.PDE.charDensity`, `TauCeti.PDE.IsCharFlowOn`,
      `Papers.arxiv_2304_10761.charDensity_solves_pbe_pde`,
      `Papers.arxiv_2304_10761.isCharFlowOn_pbe_nonautFlow`.
    - Definition 2 (, lines 80–91):
      `Papers.arxiv_2304_10761.IsConcentrationFixedPoint`,
      `Papers.arxiv_2304_10761.isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint`,
      `Papers.arxiv_2304_10761.isPopulationBalanceSolution_of_isConcentrationFixedPoint`,
      `Papers.arxiv_2304_10761.isConcentrationFixedPoint_of_isPopulationBalanceSolution`,
      `Papers.arxiv_2304_10761.isMassBalanceOn_nonautFlow_iff_isConcentrationFixedPoint`.
  - Section 5, forward characteristic density  (lines 252–256):
    `Papers.arxiv_2304_10761.charDensity_forward_eq`,
    `Papers.arxiv_2304_10761.charDensity_forward_inv_det`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_div_det`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_of_isCharFlowOn`,
    `Papers.arxiv_2304_10761.charDensity_forward_eq_div_det_of_isCharFlowOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10761

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Definition 1: Multi-Dimensional Population Balance Equation and Mass Balance -/

section ProblemDefinitions

variable {d : ℕ} {ι : Type*}

/-- Mass-balance coupling between educt concentrations `c` and particle number density `q` over
the admissible particle shape domain `shapeDomain`:
`c t i = (1 / reactorVol) * precipMass t i -`
`(speciesDensity i / reactorVol) * ∫ x in shapeDomain, componentVol i x * q t x`. -/
def IsMassBalanceOn
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ)
    (c : ℝ → ι → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i : ι,
    c t i = (1 / reactorVol) * precipMass t i -
      (speciesDensity i / reactorVol) *
        ∫ x in shapeDomain, componentVol i x * q t x

/-- Definitional equality unfolding `IsMassBalanceOn`. -/
theorem isMassBalanceOn_def
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ)
    (c : ℝ → ι → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q =
      (∀ t ∈ I, ∀ i : ι,
        c t i = (1 / reactorVol) * precipMass t i -
          (speciesDensity i / reactorVol) *
            ∫ x in shapeDomain, componentVol i x * q t x) := rfl

/-- Characterization of `IsMassBalanceOn`. -/
@[simp, grind =]
theorem isMassBalanceOn_iff
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q ↔
      ∀ t ∈ I, ∀ i : ι,
        c t i = (1 / reactorVol) * precipMass t i -
          (speciesDensity i / reactorVol) *
            ∫ x in shapeDomain, componentVol i x * q t x := Iff.rfl

/-- Time-domain monotonicity for `IsMassBalanceOn`. -/
theorem IsMassBalanceOn.mono
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I₁ I₂ : Set ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I₂ c q)
    (hI : I₁ ⊆ I₂) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I₁ c q :=
  fun t ht i ↦ h t (hI ht) i

/-- Pointwise mass-balance evaluation extracted from `IsMassBalanceOn`. -/
theorem IsMassBalanceOn.apply
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q)
    {t : ℝ} (ht : t ∈ I) (i : ι) :
    c t i = (1 / reactorVol) * precipMass t i -
      (speciesDensity i / reactorVol) *
        ∫ x in shapeDomain, componentVol i x * q t x :=
  h t ht i

/-- Congruence of `IsMassBalanceOn` under densities agreeing on `shapeDomain` at every `t ∈ I`. -/
theorem IsMassBalanceOn.congr_density
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    {c : ℝ → ι → ℝ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q₁)
    (h𝒳 : MeasurableSet shapeDomain)
    (hq : ∀ t ∈ I, EqOn (q₁ t) (q₂ t) shapeDomain) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q₂ := by
  intro t ht i
  rw [h t ht i]
  congr 2
  exact MeasureTheory.setIntegral_congr_fun h𝒳 fun x hx ↦ by rw [hq t ht hx]

/-- Coupled multidimensional population balance system on `I × U` with shape domain
`shapeDomain`: `q` is a classical continuity solution for velocity `(τ, x) ↦ growthRate (c τ) x`
and initial density `q₀`, and `(c, q)` satisfies `IsMassBalanceOn` on `shapeDomain`. -/
def IsPopulationBalanceSolution
    (growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ → ι → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalContinuitySolution (fun τ x ↦ growthRate (c τ) x) I U q₀ q ∧
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q

/-- Definitional equality unfolding `IsPopulationBalanceSolution`. -/
theorem isPopulationBalanceSolution_def
    (growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ → ι → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
        componentVol I U q₀ c q =
      (TauCeti.PDE.IsClassicalContinuitySolution (fun τ x ↦ growthRate (c τ) x) I U q₀ q ∧
        IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q) :=
  rfl

/-- Characterization of `IsPopulationBalanceSolution`. -/
@[simp, grind =]
theorem isPopulationBalanceSolution_iff
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
        componentVol I U q₀ c q ↔
      TauCeti.PDE.IsClassicalContinuitySolution (fun τ x ↦ growthRate (c τ) x) I U q₀ q ∧
        IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q :=
  Iff.rfl

/-- Space-time domain monotonicity for `IsPopulationBalanceSolution`. -/
theorem IsPopulationBalanceSolution.mono
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I₂ U₂ q₀ c q)
    (hI : I₁ ⊆ I₂) (hU : U₁ ⊆ U₂) :
    IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I₁ U₁ q₀ c q :=
  ⟨h.1.mono hI hU, h.2.mono hI⟩

/-- Extracting the classical continuity solution property from `IsPopulationBalanceSolution`. -/
theorem IsPopulationBalanceSolution.isClassicalContinuitySolution
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I U q₀ c q) :
    TauCeti.PDE.IsClassicalContinuitySolution (fun τ x ↦ growthRate (c τ) x) I U q₀ q :=
  h.1

/-- Extracting the classical continuity PDE from `IsPopulationBalanceSolution`. -/
theorem IsPopulationBalanceSolution.isClassicalContinuityEquation
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I U q₀ c q) :
    TauCeti.PDE.IsClassicalContinuityEquation (fun τ x ↦ growthRate (c τ) x) I U q :=
  h.1.isClassicalContinuityEquation

/-- Extracting the initial condition `q 0 x = q₀ x` on `U` from `IsPopulationBalanceSolution`. -/
theorem IsPopulationBalanceSolution.init
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I U q₀ c q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    q 0 x = q₀ x :=
  h.1.init hx

/-- Extracting the mass-balance relation from `IsPopulationBalanceSolution`. -/
theorem IsPopulationBalanceSolution.isMassBalanceOn
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I U q₀ c q) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c q :=
  h.2

/-! ### Definition 2: Concentration Integral Fixed-Point Problem -/

/-- Exact Method of Moments integral fixed-point equation for the concentrations `c` relative to
a characteristic flow `ξ`:
`c t i = (1 / reactorVol) * precipMass t i -`
`(speciesDensity i / reactorVol) * ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y`. -/
def IsConcentrationFixedPoint
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (c : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i : ι,
    c t i = (1 / reactorVol) * precipMass t i -
      (speciesDensity i / reactorVol) *
        ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y

/-- Definitional equality unfolding `IsConcentrationFixedPoint`. -/
theorem isConcentrationFixedPoint_def
    (shapeDomain : Set (EuclideanSpace ℝ (Fin d))) (reactorVol : ℝ)
    (speciesDensity : ι → ℝ) (precipMass : ℝ → ι → ℝ)
    (componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (c : ℝ → ι → ℝ) :
    IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I q₀ ξ
        c =
      (∀ t ∈ I, ∀ i : ι,
        c t i = (1 / reactorVol) * precipMass t i -
          (speciesDensity i / reactorVol) *
            ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y) :=
  rfl

/-- Characterization of `IsConcentrationFixedPoint`. -/
@[simp, grind =]
theorem isConcentrationFixedPoint_iff
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ} :
    IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I q₀ ξ
        c ↔
      ∀ t ∈ I, ∀ i : ι,
        c t i = (1 / reactorVol) * precipMass t i -
          (speciesDensity i / reactorVol) *
            ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y :=
  Iff.rfl

/-- Time-domain monotonicity for `IsConcentrationFixedPoint`. -/
theorem IsConcentrationFixedPoint.mono
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I₁ I₂ : Set ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ}
    (h : IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I₂
      q₀ ξ c)
    (hI : I₁ ⊆ I₂) :
    IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I₁ q₀ ξ
      c :=
  fun t ht i ↦ h t (hI ht) i

/-- Pointwise fixed-point equation evaluation extracted from `IsConcentrationFixedPoint`. -/
theorem IsConcentrationFixedPoint.apply
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ}
    (h : IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I
      q₀ ξ c)
    {t : ℝ} (ht : t ∈ I) (i : ι) :
    c t i = (1 / reactorVol) * precipMass t i -
      (speciesDensity i / reactorVol) *
        ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y :=
  h t ht i

end ProblemDefinitions

/-! ### eMoM Reformulation, Forward Characteristic Formula, and `ODE.nonautFlow` -/

section EmomReformulation

variable {d : ℕ} {ι : Type*}

/-- The Lagrangian pullback density `TauCeti.PDE.charDensity q₀ ξ` solves the classical
continuity equation with growth velocity `(τ, x) ↦ growthRate (c τ) x` and initial datum `q₀`
on `I × U`. -/
theorem charDensity_solves_pbe_pde
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ}
    (h0 : 0 ∈ I) (hU : IsOpen U)
    (hξ : TauCeti.PDE.IsCharFlowOn (fun τ x ↦ growthRate (c τ) x) I U ξ)
    (hcocycle : ∀ t ∈ I, ∀ x ∈ U, ∀ s ∈ I, ∀ᶠ y in 𝓝 x, ξ s (ξ t y s) 0 = ξ t y 0)
    (hξ_diff : ∀ t ∈ I, ∀ s ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y s) x)
    (hg_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (growthRate (c t)) x)
    (hq₀ : ∀ y ∈ U, DifferentiableAt ℝ q₀ y)
    (hξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ξ p.1 p.2 0) (I ×ˢ U))
    (hDξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2) (I ×ˢ U))
    (hvar : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ξ t y s) x)
        (fderiv ℝ (growthRate (c t)) x) I t) :
    TauCeti.PDE.IsClassicalContinuitySolution
      (fun τ x ↦ growthRate (c τ) x) I U q₀ (TauCeti.PDE.charDensity q₀ ξ) :=
  TauCeti.PDE.isClassicalContinuitySolution_charDensity_of_flow_differentiable
    h0 hU hξ hcocycle hξ_diff hg_diff hq₀ hξ0_diff hDξ0_diff hvar

/-- Equivalence between Eulerian mass balance for `TauCeti.PDE.charDensity q₀ ξ` and the
Lagrangian concentration fixed-point equation `IsConcentrationFixedPoint` on `shapeDomain ⊆ U`. -/
theorem isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ}
    (h0 : 0 ∈ I) (hU : IsOpen U) (hξ : TauCeti.PDE.IsCharFlowOn v I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ τ ∈ I, ∀ x ∈ U, ξ b (ξ a x b) τ = ξ a x τ)
    (h𝒳_meas : MeasurableSet shapeDomain) (h𝒳_sub : shapeDomain ⊆ U)
    (hξ_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ t ∈ I, ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ i : ι, ∀ x ∉ shapeDomain, componentVol i x = 0)
    (hq₀ : ∀ y ∉ shapeDomain, q₀ y = 0) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c
        (TauCeti.PDE.charDensity q₀ ξ) ↔
      IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I
        q₀ ξ c := by
  have hint_eq : ∀ t ∈ I, ∀ i : ι,
      ∫ x in shapeDomain, componentVol i x * TauCeti.PDE.charDensity q₀ ξ t x =
        ∫ y in shapeDomain, componentVol i (ξ 0 y t) * q₀ y := fun t ht i ↦
    TauCeti.PDE.integral_mul_charDensity_eq_of_isCharFlowOn h0 ht hU hξ hcocycle h𝒳_meas h𝒳_sub
      (hξ_diff t ht) (hdet t ht) (hV i) hq₀
  simp only [isMassBalanceOn_iff, isConcentrationFixedPoint_iff]
  exact forall₂_congr fun t ht ↦ forall_congr' fun i ↦ by rw [hint_eq t ht i]

/-- **eMoM Forward Theorem**: if `c` solves `IsConcentrationFixedPoint` for a differentiable
characteristic flow `ξ` of `(τ, x) ↦ growthRate (c τ) x`, then `(c, TauCeti.PDE.charDensity q₀ ξ)`
solves the coupled MD-PBE system `IsPopulationBalanceSolution`. -/
theorem isPopulationBalanceSolution_of_isConcentrationFixedPoint
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ}
    (h0 : 0 ∈ I) (hU : IsOpen U)
    (hξ : TauCeti.PDE.IsCharFlowOn (fun τ x ↦ growthRate (c τ) x) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ τ ∈ I, ∀ x ∈ U, ξ b (ξ a x b) τ = ξ a x τ)
    (hξ_diff : ∀ t ∈ I, ∀ s ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y s) x)
    (hg_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (growthRate (c t)) x)
    (hq₀_diff : ∀ y ∈ U, DifferentiableAt ℝ q₀ y)
    (hξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ξ p.1 p.2 0) (I ×ˢ U))
    (hDξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2) (I ×ˢ U))
    (hvar : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ξ t y s) x)
        (fderiv ℝ (growthRate (c t)) x) I t)
    (h𝒳_meas : MeasurableSet shapeDomain) (h𝒳_sub : shapeDomain ⊆ U)
    (hdet : ∀ t ∈ I, ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ i : ι, ∀ x ∉ shapeDomain, componentVol i x = 0)
    (hq₀_supp : ∀ y ∉ shapeDomain, q₀ y = 0)
    (hc : IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass
      componentVol I q₀ ξ c) :
    IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity precipMass
      componentVol I U q₀ c (TauCeti.PDE.charDensity q₀ ξ) := by
  refine ⟨charDensity_solves_pbe_pde h0 hU hξ ?_ hξ_diff hg_diff hq₀_diff hξ0_diff hDξ0_diff hvar,
    (isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint h0 hU hξ hcocycle h𝒳_meas h𝒳_sub
      (fun t ht x hx ↦ hξ_diff t ht 0 h0 x hx) hdet hV hq₀_supp).mpr hc⟩
  intro t ht x hx s hs
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hcocycle t ht s hs 0 h0 y hy

/-- **eMoM Converse Theorem**: if `(c, q)` solves `IsPopulationBalanceSolution` and `q` agrees
with `TauCeti.PDE.charDensity q₀ ξ` on `I × shapeDomain`, then `c` solves the concentration
fixed-point problem `IsConcentrationFixedPoint`. -/
theorem isConcentrationFixedPoint_of_isPopulationBalanceSolution
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPopulationBalanceSolution growthRate shapeDomain reactorVol speciesDensity
      precipMass componentVol I U q₀ c q)
    (hq_eq : ∀ t ∈ I, ∀ x ∈ shapeDomain, q t x = TauCeti.PDE.charDensity q₀ ξ t x)
    (h0 : 0 ∈ I) (hU : IsOpen U)
    (hξ : TauCeti.PDE.IsCharFlowOn (fun τ x ↦ growthRate (c τ) x) I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ τ ∈ I, ∀ x ∈ U, ξ b (ξ a x b) τ = ξ a x τ)
    (h𝒳_meas : MeasurableSet shapeDomain) (h𝒳_sub : shapeDomain ⊆ U)
    (hξ_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ t ∈ I, ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ i : ι, ∀ x ∉ shapeDomain, componentVol i x = 0)
    (hq₀ : ∀ y ∉ shapeDomain, q₀ y = 0) :
    IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I
      q₀ ξ c :=
  (isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint h0 hU hξ hcocycle h𝒳_meas h𝒳_sub
    hξ_diff hdet hV hq₀).mp (hsol.isMassBalanceOn.congr_density h𝒳_meas hq_eq)

/-- Forward characteristic evaluation of `TauCeti.PDE.charDensity` along `ξ 0 x t` when
`ξ t (ξ 0 x t) 0 = x`. -/
theorem charDensity_forward_eq
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinv : ξ t (ξ 0 x t) 0 = x) :
    TauCeti.PDE.charDensity q₀ ξ t (ξ 0 x t) =
      q₀ x * (fderiv ℝ (fun y ↦ ξ t y 0) (ξ 0 x t)).det := by
  rw [TauCeti.PDE.charDensity_apply, hinv]

/-- Inverse-determinant identity for the backward and forward spatial Jacobians along a
characteristic trajectory `ξ 0 x t` when `ξ t (ξ 0 y t) 0 = y` holds near `x`. -/
theorem charDensity_forward_inv_det
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ᶠ y in 𝓝 x, ξ t (ξ 0 y t) 0 = y)
    (hback_diff : DifferentiableAt ℝ (fun y ↦ ξ t y 0) (ξ 0 x t))
    (hfwd_diff : DifferentiableAt ℝ (fun y ↦ ξ 0 y t) x) :
    (fderiv ℝ (fun y ↦ ξ t y 0) (ξ 0 x t)).det * (fderiv ℝ (fun y ↦ ξ 0 y t) x).det = 1 := by
  have hcomp_at :
      HasFDerivAt ((fun z ↦ ξ t z 0) ∘ (fun y ↦ ξ 0 y t))
        ((fderiv ℝ (fun z ↦ ξ t z 0) (ξ 0 x t)).comp (fderiv ℝ (fun y ↦ ξ 0 y t) x)) x :=
    hback_diff.hasFDerivAt.comp x hfwd_diff.hasFDerivAt
  have hcomp :
      fderiv ℝ (fun y ↦ ξ t (ξ 0 y t) 0) x =
        (fderiv ℝ (fun z ↦ ξ t z 0) (ξ 0 x t)).comp (fderiv ℝ (fun y ↦ ξ 0 y t) x) :=
    hcomp_at.fderiv
  have hid :
      (fderiv ℝ (fun z ↦ ξ t z 0) (ξ 0 x t)).comp (fderiv ℝ (fun y ↦ ξ 0 y t) x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← hcomp, Filter.EventuallyEq.fderiv_eq hinv, fderiv_fun_id]
  change LinearMap.det (fderiv ℝ (fun y ↦ ξ t y 0) (ξ 0 x t)).toLinearMap *
      LinearMap.det (fderiv ℝ (fun y ↦ ξ 0 y t) x).toLinearMap = 1
  rw [← LinearMap.det_comp]
  change LinearMap.det
      ((fderiv ℝ (fun z ↦ ξ t z 0) (ξ 0 x t)).comp (fderiv ℝ (fun y ↦ ξ 0 y t) x)).toLinearMap =
    1
  rw [hid]
  exact LinearMap.det_id

/-- Forward characteristic density expressed as division by the forward Jacobian determinant
`(fderiv ℝ (fun y ↦ ξ 0 y t) x).det`. -/
theorem charDensity_forward_eq_div_det
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ᶠ y in 𝓝 x, ξ t (ξ 0 y t) 0 = y)
    (hback_diff : DifferentiableAt ℝ (fun y ↦ ξ t y 0) (ξ 0 x t))
    (hfwd_diff : DifferentiableAt ℝ (fun y ↦ ξ 0 y t) x) :
    TauCeti.PDE.charDensity q₀ ξ t (ξ 0 x t) =
      q₀ x / (fderiv ℝ (fun y ↦ ξ 0 y t) x).det := by
  have hdet := charDensity_forward_inv_det hinv hback_diff hfwd_diff
  have hne : (fderiv ℝ (fun y ↦ ξ 0 y t) x).det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hx_inv : ξ t (ξ 0 x t) 0 = x :=
    Filter.Eventually.self_of_nhds (p := fun y ↦ ξ t (ξ 0 y t) 0 = y) hinv
  rw [charDensity_forward_eq hx_inv, eq_div_of_mul_eq hne hdet, mul_one_div]

/-- Forward characteristic density evaluation derived from `TauCeti.PDE.IsCharFlowOn` and the
flow cocycle property. -/
theorem charDensity_forward_eq_of_isCharFlowOn
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h0 : 0 ∈ I) (ht : t ∈ I) (hξ : TauCeti.PDE.IsCharFlowOn v I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ τ ∈ I, ∀ y ∈ U, ξ b (ξ a y b) τ = ξ a y τ)
    (hx : x ∈ U) :
    TauCeti.PDE.charDensity q₀ ξ t (ξ 0 x t) =
      q₀ x * (fderiv ℝ (fun y ↦ ξ t y 0) (ξ 0 x t)).det :=
  charDensity_forward_eq (by rw [hcocycle 0 h0 t ht 0 h0 x hx, hξ.init h0 hx])

/-- Forward characteristic density quotient formula derived from `TauCeti.PDE.IsCharFlowOn` and
the flow cocycle property on an open domain `U`. -/
theorem charDensity_forward_eq_div_det_of_isCharFlowOn
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U) (hξ : TauCeti.PDE.IsCharFlowOn v I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ τ ∈ I, ∀ y ∈ U, ξ b (ξ a y b) τ = ξ a y τ)
    (hx : x ∈ U)
    (hback_diff : DifferentiableAt ℝ (fun y ↦ ξ t y 0) (ξ 0 x t))
    (hfwd_diff : DifferentiableAt ℝ (fun y ↦ ξ 0 y t) x) :
    TauCeti.PDE.charDensity q₀ ξ t (ξ 0 x t) =
      q₀ x / (fderiv ℝ (fun y ↦ ξ 0 y t) x).det := by
  refine charDensity_forward_eq_div_det ?_ hback_diff hfwd_diff
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [hcocycle 0 h0 t ht 0 h0 y hy, hξ.init h0 hy]

/-- Canonical `ODE.nonautFlow` characteristic flow instantiation for the PBE growth field
`(τ, x) ↦ growthRate (c τ) x` on `Icc 0 T ×ˢ univ`. -/
theorem isCharFlowOn_pbe_nonautFlow
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → ι → ℝ} {T K : ℝ}
    (hv_cont : ContinuousOn (uncurry fun τ x ↦ growthRate (c τ) x) (Icc 0 T ×ˢ univ))
    (hv_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖growthRate (c τ) x - growthRate (c τ) y‖ ≤ K * ‖x - y‖) :
    TauCeti.PDE.IsCharFlowOn (fun τ x ↦ growthRate (c τ) x) (Icc 0 T) univ
      (fun t x τ ↦ ODE.nonautFlow (fun s y ↦ growthRate (c s) y) 0 T t x τ) :=
  TauCeti.PDE.isCharFlowOn_nonautFlow hv_cont hv_lip

private lemma continuousOn_iteratedFDeriv_le_one
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ))
    (hF_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (F p.1) p.2) (Icc 0 T ×ˢ univ))
    {k : ℕ} (hk : (k : ℕ∞) ≤ (0 : ℕ∞) + 1) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (F p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  have hk' : k ≤ 1 := by simpa using hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with rfl | rfl
  · have hfun :
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
          (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).symm ∘ uncurry F := by
      ext p m
      simp [continuousMultilinearCurryFin0_symm_apply, uncurry]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hF_cont
  · have hfun :
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).symm ∘
            (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (F p.1) p.2) := by
      ext p v
      simp [continuousMultilinearCurryFin1_symm_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hF_fderiv

private lemma continuous_evalCLM_comp {a b : ℝ} {d : ℕ} :
    Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] C(Icc a b, EuclideanSpace ℝ (Fin d))) ×
        Icc a b ↦
      (ContinuousMap.evalCLM (R := ℝ) p.2).comp p.1) := by
  rw [continuous_iff_continuousAt]
  intro ⟨L₀, r₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ p : (EuclideanSpace ℝ (Fin d) →L[ℝ] C(Icc a b, EuclideanSpace ℝ (Fin d))) ×
      Icc a b in 𝓝 (L₀, r₀), ‖p.1 - L₀‖ < ε / 2 := by
    have htend : Tendsto
        (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] C(Icc a b, EuclideanSpace ℝ (Fin d))) ×
          Icc a b ↦ p.1)
        (𝓝 (L₀, r₀)) (𝓝 L₀) := continuous_fst.continuousAt
    filter_upwards [(Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)] with p hp
    rwa [← dist_eq_norm]
  have h2 : ∀ i : Fin d,
      ∀ᶠ p : (EuclideanSpace ℝ (Fin d) →L[ℝ] C(Icc a b, EuclideanSpace ℝ (Fin d))) ×
        Icc a b in 𝓝 (L₀, r₀),
        ‖L₀ (EuclideanSpace.single i (1 : ℝ)) p.2 -
          L₀ (EuclideanSpace.single i (1 : ℝ)) r₀‖ < ε / (2 * (d + 1)) := fun i ↦ by
    have hcont : Continuous
        (fun r : Icc a b ↦ L₀ (EuclideanSpace.single i (1 : ℝ)) r) :=
      (L₀ (EuclideanSpace.single i (1 : ℝ))).continuous
    have htend : Tendsto
        (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] C(Icc a b, EuclideanSpace ℝ (Fin d))) ×
          Icc a b ↦ L₀ (EuclideanSpace.single i (1 : ℝ)) p.2)
        (𝓝 (L₀, r₀)) (𝓝 (L₀ (EuclideanSpace.single i (1 : ℝ)) r₀)) :=
      (hcont.comp continuous_snd).continuousAt
    exact (Metric.tendsto_nhds.mp htend) (ε / (2 * (d + 1))) (by positivity)
  filter_upwards [h1, eventually_all.mpr h2] with ⟨L, r⟩ hp1 hp2
  rw [dist_eq_norm]
  have hop :
      ‖(ContinuousMap.evalCLM (R := ℝ) r).comp L -
          (ContinuousMap.evalCLM (R := ℝ) r₀).comp L₀‖ ≤
        ε / 2 + (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsplit :
        ((ContinuousMap.evalCLM (R := ℝ) r).comp L -
          (ContinuousMap.evalCLM (R := ℝ) r₀).comp L₀) v =
          (L v r - L₀ v r) + (L₀ v r - L₀ v r₀) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
      abel
    have hterm1 : ‖L v r - L₀ v r‖ ≤ (ε / 2) * ‖v‖ := by
      have hle : ‖L v r - L₀ v r‖ ≤ ‖(L - L₀) v‖ := by
        simpa only [sub_apply, ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm ((L - L₀) v) r
      exact hle.trans (((L - L₀).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hp1.le (norm_nonneg v)))
    have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hterm2 : ‖L₀ v r - L₀ v r₀‖ ≤ ((d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))) * ‖v‖ := by
      have hdiff : L₀ v r - L₀ v r₀ =
          ∑ i : Fin d, v i •
            (L₀ (EuclideanSpace.single i (1 : ℝ)) r -
              L₀ (EuclideanSpace.single i (1 : ℝ)) r₀) := by
        conv_lhs => rw [hv_sum]
        simp only [map_sum, map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
          Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, smul_sub]
      rw [hdiff]
      calc ‖∑ i : Fin d, v i •
              (L₀ (EuclideanSpace.single i (1 : ℝ)) r -
                L₀ (EuclideanSpace.single i (1 : ℝ)) r₀)‖
        _ ≤ ∑ i : Fin d, ‖v i •
              (L₀ (EuclideanSpace.single i (1 : ℝ)) r -
                L₀ (EuclideanSpace.single i (1 : ℝ)) r₀)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |v i| *
              ‖L₀ (EuclideanSpace.single i (1 : ℝ)) r -
                L₀ (EuclideanSpace.single i (1 : ℝ)) r₀‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin d, ‖v‖ * (ε / (2 * ((d : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hp2 i).le (norm_nonneg _)
              (norm_nonneg v)
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        _ = ((d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))) * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    calc ‖((ContinuousMap.evalCLM (R := ℝ) r).comp L -
            (ContinuousMap.evalCLM (R := ℝ) r₀).comp L₀) v‖
      _ ≤ ‖L v r - L₀ v r‖ + ‖L₀ v r - L₀ v r₀‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (ε / 2) * ‖v‖ + ((d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))) * ‖v‖ :=
          add_le_add hterm1 hterm2
      _ = (ε / 2 + (d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))) * ‖v‖ := by ring
  refine hop.trans_lt ?_
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd_lt : (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) < ε / 2 := by
    calc (d : ℝ) * (ε / (2 * ((d : ℝ) + 1)))
      _ = ((d : ℝ) / ((d : ℝ) + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := by gcongr; rw [div_lt_one hpos]; linarith
      _ = ε / 2 := one_mul _
  linarith

/-- **Positivity of the Jacobian determinant of `ODE.nonautFlow`** for `C¹` globally Lipschitz
velocity fields on `[0, T]` via `TauCeti.PDE.hasDerivWithinAt_fderiv_charFlow` and
`TauCeti.PDE.det_fderiv_charFlow_pos`. -/
theorem det_fderiv_nonautFlow_pos
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K : ℝ}
    (hT : 0 ≤ T)
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hF_c1 : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (F τ))
    (hF_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (F p.1) p.2) (Icc 0 T ×ˢ univ))
    {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    0 < (fderiv ℝ (fun y ↦ ODE.nonautFlow F 0 T t y τ) x).det := by
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := by simp
  have hF_smooth : ∀ s ∈ Icc 0 T, ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (F s) := by
    simpa only [h01] using hF_c1
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc 0 T ×ˢ univ) :=
    fun k hk ↦ continuousOn_iteratedFDeriv_le_one hF_cont hF_fderiv hk
  let Φ : EuclideanSpace ℝ (Fin d) → C(Icc 0 T, EuclideanSpace ℝ (Fin d)) := fun y ↦
    ⟨fun s : Icc 0 T ↦ ODE.nonautFlow F 0 T t y s,
      (ODE.continuousOn_nonautFlow ht hF_cont hF_lip y).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_c1 : ContDiff ℝ 1 Φ := by
    simpa only [h01] using ODE.contDiff_nonautFlow_path ht hF_cont hF_smooth hF_iter hF_lip
  have hDΦ_cont : Continuous (fun y ↦ fderiv ℝ Φ y) :=
    hΦ_c1.continuous_fderiv (by simp)
  have hξ_diff : ∀ y : EuclideanSpace ℝ (Fin d), ∀ s ∈ Icc 0 T,
      DifferentiableAt ℝ (fun z ↦ ODE.nonautFlow F 0 T t z s) y := fun y s hs ↦
    ((by simpa only [h01] using
      ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht hs hF_smooth hF_iter hF_lip :
      ContDiff ℝ 1 (fun z ↦ ODE.nonautFlow F 0 T t z s)).differentiable (by simp)) y
  have hξ : TauCeti.PDE.IsCharFlowOn F (Icc 0 T) univ (fun t x s ↦ ODE.nonautFlow F 0 T t x s) :=
    TauCeti.PDE.isCharFlowOn_nonautFlow hF_cont hF_lip
  refine TauCeti.PDE.det_fderiv_charFlow_pos ordConnected_Icc isOpen_univ hξ ht hτ (mem_univ x)
    (fun s hs ↦ ?_) ?_
  · refine TauCeti.PDE.hasDerivWithinAt_fderiv_charFlow (convex_Icc 0 T) isOpen_univ hξ ht hs
      (mem_univ x) (fun y _ r hr ↦ hξ_diff y r hr)
      (fun y _ r hr ↦ ((hF_c1 r hr).differentiable (by simp)) y) ?_
    have hflow_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ODE.nonautFlow F 0 T t p.1 p.2)
        (univ ×ˢ Icc 0 T) := by
      have hglob : Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Φ p.1 (projIcc 0 T hT p.2)) :=
        continuous_eval.comp
          ((hΦ_c1.continuous.comp continuous_fst).prodMk
            ((continuous_projIcc (h := hT)).comp continuous_snd))
      exact hglob.continuousOn.congr fun p hp ↦ by
        simp only [Φ, ContinuousMap.coe_mk, projIcc_of_mem hT hp.2]
    have hDF_cont : ContinuousWithinAt
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (F p.2) (ODE.nonautFlow F 0 T t p.1 p.2))
        (univ ×ˢ Icc 0 T) (x, s) := by
      have hmaps : MapsTo
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2, ODE.nonautFlow F 0 T t p.1 p.2))
          (univ ×ˢ Icc 0 T) (Icc 0 T ×ˢ univ) := fun p hp ↦ ⟨hp.2, mem_univ _⟩
      exact (hF_fderiv _ ⟨hs, mem_univ _⟩).comp
        (continuousWithinAt_snd.prodMk (hflow_cont (x, s) ⟨mem_univ x, hs⟩)) hmaps
    have hDflow_cont : ContinuousWithinAt
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          fderiv ℝ (fun z ↦ ODE.nonautFlow F 0 T t z p.2) p.1)
        (univ ×ˢ Icc 0 T) (x, s) := by
      have hglob : Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (ContinuousMap.evalCLM (R := ℝ) (projIcc 0 T hT p.2)).comp (fderiv ℝ Φ p.1)) :=
        continuous_evalCLM_comp.comp
          ((hDΦ_cont.comp continuous_fst).prodMk
            ((continuous_projIcc (h := hT)).comp continuous_snd))
      refine (hglob.continuousOn (s := univ ×ˢ Icc 0 T) (x, s)
        ⟨mem_univ x, hs⟩).congr (fun p hp ↦ ?_) ?_
      · have heq : (fun z ↦ ODE.nonautFlow F 0 T t z p.2) =
            (ContinuousMap.evalCLM (R := ℝ) (projIcc 0 T hT p.2)) ∘ Φ := by
          ext z i
          simp [Φ, projIcc_of_mem hT hp.2]
        rw [heq]
        exact ((ContinuousMap.evalCLM (R := ℝ) (projIcc 0 T hT p.2)).hasFDerivAt.comp p.1
          ((hΦ_c1.differentiable (by simp) p.1).hasFDerivAt)).fderiv
      · have heq : (fun z ↦ ODE.nonautFlow F 0 T t z s) =
            (ContinuousMap.evalCLM (R := ℝ) (projIcc 0 T hT s)) ∘ Φ := by
          ext z i
          simp [Φ, projIcc_of_mem hT hs]
        rw [heq]
        exact ((ContinuousMap.evalCLM (R := ℝ) (projIcc 0 T hT s)).hasFDerivAt.comp x
          ((hΦ_c1.differentiable (by simp) x).hasFDerivAt)).fderiv
    exact hDF_cont.clm_comp hDflow_cont
  · have hmaps : MapsTo (fun s : ℝ ↦ (s, ODE.nonautFlow F 0 T t x s)) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    exact hF_fderiv.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hF_cont hF_lip x))
      hmaps

/-- Canonical `ODE.nonautFlow` equivalence between Eulerian mass balance for
`TauCeti.PDE.charDensity` and the Lagrangian concentration fixed-point equation on `[0, T]`,
discharging flow cocycle, inverse, spatial differentiability, and determinant positivity from
`C¹` Lipschitz regularity of the PBE growth rate. -/
theorem isMassBalanceOn_nonautFlow_iff_isConcentrationFixedPoint
    {growthRate : (ι → ℝ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {shapeDomain : Set (EuclideanSpace ℝ (Fin d))} {reactorVol : ℝ}
    {speciesDensity : ι → ℝ} {precipMass : ℝ → ι → ℝ}
    {componentVol : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {T K : ℝ} {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hv_cont : ContinuousOn (uncurry fun τ x ↦ growthRate (c τ) x) (Icc 0 T ×ˢ univ))
    (hv_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖growthRate (c τ) x - growthRate (c τ) y‖ ≤ K * ‖x - y‖)
    (hv_c1 : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (growthRate (c τ)))
    (hv_fderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (growthRate (c p.1)) p.2)
      (Icc 0 T ×ˢ univ))
    (h𝒳_meas : MeasurableSet shapeDomain)
    (hV : ∀ i : ι, ∀ x ∉ shapeDomain, componentVol i x = 0)
    (hq₀ : ∀ y ∉ shapeDomain, q₀ y = 0) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol (Icc 0 T) c
        (TauCeti.PDE.charDensity q₀
          (fun t x τ ↦ ODE.nonautFlow (fun s y ↦ growthRate (c s) y) 0 T t x τ)) ↔
      IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol
        (Icc 0 T) q₀
        (fun t x τ ↦ ODE.nonautFlow (fun s y ↦ growthRate (c s) y) 0 T t x τ) c := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := by simp
  have hF_smooth : ∀ s ∈ Icc 0 T, ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (growthRate (c s)) := by
    simpa only [h01] using hv_c1
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k (growthRate (c p.1)) p.2)
        (Icc 0 T ×ˢ univ) :=
    fun k hk ↦ continuousOn_iteratedFDeriv_le_one hv_cont hv_fderiv_cont hk
  refine isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint h0 isOpen_univ
    (isCharFlowOn_pbe_nonautFlow hv_cont hv_lip)
    (fun a ha b hb τ hτ x _ ↦ ODE.nonautFlow_comp ha hb hτ hv_cont hv_lip x)
    h𝒳_meas (subset_univ shapeDomain) ?_ ?_ hV hq₀
  · intro t ht x _
    exact ((by simpa only [h01] using
      ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht h0 hF_smooth hF_iter hv_lip :
      ContDiff ℝ 1
        (fun y ↦ ODE.nonautFlow (fun s z ↦ growthRate (c s) z) 0 T t y 0)).differentiable
      (by simp)) x
  · intro t ht x _
    exact (det_fderiv_nonautFlow_pos hT hv_cont hv_lip hv_c1 hv_fderiv_cont ht h0 x).le

private lemma differentiable_max_one_sub_sq :
    Differentiable ℝ (fun r : ℝ ↦ (max (1 - r) 0) ^ 2) := by
  intro r
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) =ᶠ[𝓝 r] fun s ↦ (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      rw [max_eq_left (sub_nonneg.mpr hs.le)]
    exact (DifferentiableAt.pow
      ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id) 2).congr_of_eventuallyEq hev
  · have hderiv : HasDerivAt (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) 0 1 := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hc] with s hs
      simp only [Metric.mem_ball, Real.dist_eq] at hs
      have hmax : max (1 - s) 0 ^ 2 ≤ |s - 1| * |s - 1| := by
        rw [← sq, sq_abs]
        rcases le_total (1 - s) 0 with hle | hle
        · rw [max_eq_right hle, zero_pow two_ne_zero]
          exact sq_nonneg _
        · rw [max_eq_left hle]
          nlinarith
      have hnonneg : 0 ≤ max (1 - s) 0 ^ 2 := sq_nonneg _
      simpa only [sub_self, max_self, zero_pow two_ne_zero, sub_zero, smul_zero,
        Real.norm_eq_abs, abs_of_nonneg hnonneg] using
        hmax.trans (mul_le_mul_of_nonneg_right hs.le (abs_nonneg (s - 1)))
    exact hderiv.differentiableAt
  · have hev : (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [max_eq_right (sub_nonpos.mpr hs.le), zero_pow two_ne_zero]
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev

/-- **Intended-domain non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` with `2` species,
`shapeDomain = Metric.closedBall 0 1`, `U = univ`, time horizon `[0, 1]`, radial growth rate
`growthRate _ x = x`, compactly supported `C¹` initial density `q₀ y = (max (1 - ‖y‖ ^ 2) 0) ^ 2`,
and time-varying concentrations `c t i = Real.exp (-t)`. -/
theorem isPopulationBalanceSolution_radialScaling_witness :
    let shapeDomain : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (max (1 - ‖y‖ ^ 2) 0) ^ 2
    let componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ shapeDomain.indicator (fun z ↦ ‖z‖ ^ 2) x
    let c : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.exp (-t)
    let precipMass : ℝ → Fin 2 → ℝ := fun t i ↦
      c t i + ∫ y in shapeDomain, componentVol i (TauCeti.PDE.radialScalingFlow 0 y t) * q₀ y
    IsPopulationBalanceSolution (fun (_ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x)
      shapeDomain 1 (fun _ ↦ 1) precipMass componentVol (Icc 0 1) univ q₀ c
      (TauCeti.PDE.charDensity q₀ TauCeti.PDE.radialScalingFlow) := by
  intro shapeDomain q₀ componentVol c precipMass
  have hq₀_diff :
      ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ q₀ y := fun y _ ↦
    (differentiable_max_one_sub_sq _).comp y (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.differentiableAt
  have hξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ TauCeti.PDE.radialScalingFlow p.1 p.2 0)
      (Icc 0 1 ×ˢ univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.PDE.radialScalingFlow p.1 p.2 0) = fun p ↦ Real.exp (-p.1) • p.2 := by
      ext p i; simp [TauCeti.PDE.radialScalingFlow_apply]
    rw [hfun]
    exact ((Real.differentiable_exp.comp differentiable_fst.neg).smul
      differentiable_snd).differentiableOn
  have hDξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ TauCeti.PDE.radialScalingFlow p.1 z 0) p.2)
      (Icc 0 1 ×ˢ univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ TauCeti.PDE.radialScalingFlow p.1 z 0) p.2) =
        fun p ↦ Real.exp (-p.1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      funext p
      have hz : (fun z : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.PDE.radialScalingFlow p.1 z 0) =
          fun z ↦ Real.exp (-p.1) • z := by
        ext z i; simp [TauCeti.PDE.radialScalingFlow_apply]
      rw [hz]
      exact ((hasFDerivAt_id (𝕜 := ℝ) p.2).const_smul (Real.exp (-p.1))).fderiv
    rw [hfun]
    exact ((Real.differentiable_exp.comp differentiable_fst.neg).smul
      (differentiable_const _)).differentiableOn
  refine isPopulationBalanceSolution_of_isConcentrationFixedPoint
    ⟨le_rfl, zero_le_one⟩ isOpen_univ
    (TauCeti.PDE.isCharFlowOn_radialScaling.mono (subset_univ _))
    (fun a _ b _ τ _ x _ ↦ by
      simp only [TauCeti.PDE.radialScalingFlow_apply, smul_smul, ← Real.exp_add]
      ring_nf)
    (fun t _ s _ x _ ↦
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (s - t))).differentiableAt)
    (fun _ _ _ _ ↦ differentiableAt_id) hq₀_diff hξ0_diff hDξ0_diff ?_
    measurableSet_closedBall (subset_univ _) ?_
    (fun _ x hx ↦ indicator_of_notMem hx _) ?_ ?_
  · intro t _ x _
    have hfun : (fun s ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.PDE.radialScalingFlow t y s) x) =
        fun s ↦ Real.exp (s - t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      funext s
      exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (s - t))).fderiv
    rw [hfun]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - t)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const t).exp
    have hid : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fderiv_fun_id
    simpa only [one_smul, hid] using
      (hexp.smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).hasDerivWithinAt
  · intro t _ x _
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.PDE.radialScalingFlow t y 0) =
        fun y ↦ Real.exp (-t) • y := by
      ext y i; simp [TauCeti.PDE.radialScalingFlow_apply]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-t) • y)
        (Real.exp (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (-t))
    rw [hfun, hd.fderiv]
    change 0 ≤ LinearMap.det (Real.exp (-t) • (LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_nonneg (Real.exp_nonneg _) _
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hsq : 1 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    simp [q₀, max_eq_right (sub_nonpos.mpr hsq.le)]
  · intro t _ i
    simp [precipMass]

end EmomReformulation

end Papers.arxiv_2304_10761
