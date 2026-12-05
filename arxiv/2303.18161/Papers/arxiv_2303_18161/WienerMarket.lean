module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import Papers.arxiv_2303_18161.Defs

/-!
# Canonical Glued-Wiener Market Instantiations and Benchmark Parameters

Constructs concrete continuous-time Brownian price-impact markets on the canonical
infinite-product Wiener path space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` together
with the 12-investor benchmark preference parameters `figure1Params` from Section 3.2 and
Section 5.

## Main declarations

* `Papers.«arxiv-2303.18161».gluedWienerMarket` (on
  `ProbabilityTheory.gluedWienerNaturalFiltration`)
* `Papers.«arxiv-2303.18161».figure1Params`,
  `Papers.«arxiv-2303.18161».exists_nontrivial_priceImpactMarket_instance`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`):
  Section 2 (`\label{sec:price impact market}`), Section 3.2 (`\label{fig:pi_CARA}`), and
  Section 5 (`\label{fig:price_impact_power}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 5. Concrete Canonical Wiener-Space Instantiation & Figure Parameters -/

section ConcreteMarketWitnesses

/-- Concrete continuous filtered Brownian market on canonical Wiener space
`ℕ → C(unitInterval, ℝ)` with `n ≥ 1` agents and horizon `T > 0`. -/
def gluedWienerMarket (n : ℕ) (hn : 0 < n) (T : ℝ≥0) (hT : 0 < T) (μ σ α : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (x₀ : Fin n → ℝ) :
    PriceImpactMarket (ℕ → C(unitInterval, ℝ)) where
  filtration := gluedWienerNaturalFiltration
  prob := stdWienerInfinitePi
  brownian := gluedWienerProcess
  isFilteredPreBrownian := isFilteredPreBrownianReal_gluedWienerProcess
  ae_continuous_brownian := .of_forall continuous_gluedWienerProcess
  numAgents := n; numAgents_pos := hn; horizon := T; horizon_pos := hT
  drift := μ; drift_pos := hμ; volatility := σ; volatility_pos := hσ
  impact := α; initCapital := x₀

section GluedMarketAPI

variable (n : ℕ) (hn : 0 < n) (T : ℝ≥0) (hT : 0 < T) (μ σ α : ℝ)
  (hμ : 0 < μ) (hσ : 0 < σ) (x₀ : Fin n → ℝ)

/-- Filtration of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_filtration :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).filtration =
      gluedWienerNaturalFiltration := rfl

/-- Physical probability measure of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_prob :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).prob = stdWienerInfinitePi := rfl

/-- Driving Brownian motion of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_brownian :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).brownian = gluedWienerProcess := rfl

/-- Filtered pre-Brownian witness of `gluedWienerMarket`. -/
theorem gluedWienerMarket_isFilteredPreBrownian :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).isFilteredPreBrownian =
      isFilteredPreBrownianReal_gluedWienerProcess := rfl

/-- Number of agents in `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_numAgents :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).numAgents = n := rfl

/-- Time horizon of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_horizon :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).horizon = T := rfl

/-- Baseline drift of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_drift :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).drift = μ := rfl

/-- Stock volatility of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_volatility :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).volatility = σ := rfl

/-- Price impact parameter of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_impact :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).impact = α := rfl

/-- Initial capital vector of `gluedWienerMarket`. -/
@[simp] theorem gluedWienerMarket_initCapital :
    (gluedWienerMarket n hn T hT μ σ α hμ hσ x₀).initCapital = x₀ := rfl

end GluedMarketAPI

/-- Concrete `12`-investor benchmark preference parameters (`δ_1 ∈ {1, 4}`, `θ_1 = 0.3`,
and `θ_j = (j_1 - 2) / 10`, `δ_j = 0.5 + 0.2 (j_1 - 1)` in 1-based indexing `2 ≤ j_1 ≤ 12`). -/
def figure1Params (δ₁ : ℝ) (hδ₁ : 0 < δ₁) : RelativeInvestorParams 12 where
  riskTolerance := fun j ↦ if (j : ℕ) = 0 then δ₁ else (1 : ℝ) / 2 + ((j : ℕ) : ℝ) * ((1 : ℝ) / 5)
  riskTolerance_pos := fun j ↦ by split_ifs; exacts [hδ₁, by positivity]
  concernWeight := fun j ↦ if (j : ℕ) = 0 then (3 : ℝ) / 10 else (((j : ℕ) : ℝ) - 1) / 10
  concernWeight_nonneg := fun j ↦ by fin_cases j <;> norm_num
  concernWeight_le_one := fun j ↦ by fin_cases j <;> norm_num

/-- Risk tolerance vector of `figure1Params`. -/
@[simp] theorem figure1Params_riskTolerance (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    (figure1Params δ₁ hδ₁).riskTolerance = fun (j : Fin 12) ↦
      if (j : ℕ) = 0 then δ₁ else (1 : ℝ) / 2 + ((j : ℕ) : ℝ) * ((1 : ℝ) / 5) := rfl

/-- Concern weight vector of `figure1Params`. -/
@[simp] theorem figure1Params_concernWeight (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    (figure1Params δ₁ hδ₁).concernWeight =
      fun (j : Fin 12) ↦ if (j : ℕ) = 0 then (3 : ℝ) / 10 else (((j : ℕ) : ℝ) - 1) / 10 := rfl

/-- Non-vacuous concrete `Nontrivial` market instance using `figure1Params 4` on glued Wiener
space. -/
theorem exists_nontrivial_priceImpactMarket_instance :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 10)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm := figure1Params 4 (by norm_num)
    (2 ≤ M.numAgents) ∧ (∀ i, 0 < M.initCapital i) ∧
    (0 < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) := by
  refine ⟨inferInstance, ?_⟩
  simp only [gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
    gluedWienerMarket_initCapital]
  exact ⟨by norm_num, fun _ ↦ zero_lt_one, caraAlphaMax_pos 12 (by norm_num) (by norm_num) _⟩

end ConcreteMarketWitnesses

end Papers.arxiv_2303_18161

end
