module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Pulak Swain', 'Akshay Kumar Ojha'],
   "Chance Constrained Robust Portfolio Optimization when the Perturbations Follow Normal and
   Exponential Distributions", arXiv:2311.04577 (v1), https://arxiv.org/abs/2311.04577. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Probability.CDF

import TauCeti.MeasureTheory.Measure.Real

/-!
# Definitions and Preliminaries for Chance-Constrained Robust Portfolio Optimization

Core definitions and structural equivalences for Sections 1 and 2 of Swain and Ojha
(`arXiv:2311.04577v1`):
1. **Markowitz mean-variance portfolio model** (Section 1): sample asset returns and covariances
   (`sampleMeanReturn`, `sampleCovReturn`), portfolio expected return (`portfolioExpectedReturn`),
   and portfolio variance (`portfolioVariance`).
2. **Uncertain optimization and robust counterparts** (Subsection 2.1, Definitions 1--4): affine
   perturbation maps (`affinePerturb`), equivalent box and interval uncertainty sets
   (`affineBoxUncertaintySet`, `affineIntervalUncertaintySet`), robust feasibility
   (`IsRobustFeasible`), worst-case objective value (`robustValue`, `robustMaxValue`), robust
   counterpart feasible set (`robustCounterpartFeasibleSet`), and robust optimality
   (`IsRobustOptimal`).
3. **Probability chance constraints and uncertain portfolio formulation** (Subsections 2.2--2.3,
   Section 3 preamble): measure-theoretic chance constraints (`IsChanceConstraintFeasible`, bridged
   to `ChanceConstrained.IsMeasureJCCFeasible`), nominal and chance-constrained portfolio problems
   (`nominalPortfolioFeasibleSet`, `IsNominalPortfolioOptimal`, `chancePortfolioFeasibleSet`,
   `IsChancePortfolioOptimal`), diagonal-shift expansion, and complement-tail / CDF reformulation.

## Main declarations

* `Papers.«arxiv-2311.04577».sampleMeanReturn`, `Papers.«arxiv-2311.04577».sampleCovReturn`,
  `Papers.«arxiv-2311.04577».portfolioExpectedReturn`,
  `Papers.«arxiv-2311.04577».portfolioVariance`, `Papers.«arxiv-2311.04577».portfolioHalfVariance`.
* `Papers.«arxiv-2311.04577».affinePerturb`, `Papers.«arxiv-2311.04577».diagShiftVec`,
  `Papers.«arxiv-2311.04577».affineBoxUncertaintySet`,
  `Papers.«arxiv-2311.04577».affineIntervalUncertaintySet`,
  `Papers.«arxiv-2311.04577».affineBoxUncertaintySet_eq_affineIntervalUncertaintySet`.
* `Papers.«arxiv-2311.04577».IsRobustFeasible`, `Papers.«arxiv-2311.04577».robustValue`,
  `Papers.«arxiv-2311.04577».robustMaxValue`,
  `Papers.«arxiv-2311.04577».robustCounterpartFeasibleSet`,
  `Papers.«arxiv-2311.04577».IsRobustOptimal`, `Papers.«arxiv-2311.04577».robustValue_const`.
* `Papers.«arxiv-2311.04577».IsChanceConstraintFeasible`,
  `Papers.«arxiv-2311.04577».isChanceConstraintFeasible_iff_isMeasureJCCFeasible`.
* `Papers.«arxiv-2311.04577».uncertainPortfolioReturn`,
  `Papers.«arxiv-2311.04577».nominalPortfolioFeasibleSet`,
  `Papers.«arxiv-2311.04577».IsNominalPortfolioOptimal`,
  `Papers.«arxiv-2311.04577».chancePortfolioFeasibleSet`,
  `Papers.«arxiv-2311.04577».IsChancePortfolioOptimal`,
  `Papers.«arxiv-2311.04577».chancePortfolio_event_iff_tail_le`,
  `Papers.«arxiv-2311.04577».probReal_lt_eq_cdf_of_noAtoms`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2311.04577v1`):
* Section `\ref{sec1}` (lines 119--149): `sampleMeanReturn`, `sampleCovReturn`,
  `portfolioExpectedReturn`, `portfolioVariance`, `portfolioHalfVariance`.
* Section `\ref{sec2}`, Subsection 2.1 (`\eqref{eq0}`, `\label{def1}`--`\label{def4}`,
  lines 160--222): `affinePerturb`, `diagShiftVec`, `affineBoxUncertaintySet`,
  `affineIntervalUncertaintySet`, `affineBoxUncertaintySet_eq_affineIntervalUncertaintySet`,
  `IsRobustFeasible`, `robustValue`, `robustMaxValue`, `robustCounterpartFeasibleSet`,
  `IsRobustOptimal`, `robustValue_const`.
* Section `\ref{sec2}`, Subsection 2.2 (`\eqref{eq1}`--`\eqref{eq2}`, lines 225--236):
  `IsChanceConstraintFeasible`, `isChanceConstraintFeasible_iff_isMeasureJCCFeasible`.
* Section `\ref{sec2}`, Subsection 2.3 and Section `\ref{sec3}` preamble
  (`\eqref{eq3}`--`\eqref{eq7}`, lines 248--323): `uncertainPortfolioReturn`,
  `uncertainPortfolioReturn_diag_dotProduct`, `nominalPortfolioFeasibleSet`,
  `IsNominalPortfolioOptimal`, `chancePortfolioFeasibleSet`, `IsChancePortfolioOptimal`,
  `chancePortfolio_event_iff_tail_le`, `probReal_lt_eq_cdf_of_noAtoms`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Papers.arxiv_2311_04577

/-! ### 1. Markowitz Mean-Variance Portfolio Quantities (Section 1) -/

section SampleMoments

variable {ι τ : Type*} [Fintype τ]

/-- Sample expected return `\mu_i = (1 / |τ|) ∑_{t ∈ τ} r i t` of asset `i` over time horizon
`τ` (`0` when `τ` is empty). -/
noncomputable def sampleMeanReturn (r : ι → τ → ℝ) (i : ι) : ℝ :=
  (Fintype.card τ : ℝ)⁻¹ * ∑ t : τ, r i t

/-- Definitional unfolding of `sampleMeanReturn`. -/
theorem sampleMeanReturn_def (r : ι → τ → ℝ) (i : ι) :
    sampleMeanReturn r i = (Fintype.card τ : ℝ)⁻¹ * ∑ t : τ, r i t := rfl

/-- Sample return covariance `\sigma_{ij} = (1 / |τ|) ∑_{t ∈ τ} (r i t - \mu_i)(r j t - \mu_j)`
between assets `i` and `j` (`0` when `τ` is empty). -/
noncomputable def sampleCovReturn (r : ι → τ → ℝ) (i j : ι) : ℝ :=
  (Fintype.card τ : ℝ)⁻¹ * ∑ t : τ, (r i t - sampleMeanReturn r i) * (r j t - sampleMeanReturn r j)

/-- Definitional unfolding of `sampleCovReturn`. -/
theorem sampleCovReturn_def (r : ι → τ → ℝ) (i j : ι) :
    sampleCovReturn r i j =
      (Fintype.card τ : ℝ)⁻¹ *
        ∑ t : τ, (r i t - sampleMeanReturn r i) * (r j t - sampleMeanReturn r j) := rfl

/-- Symmetry of the sample return covariance matrix. -/
theorem sampleCovReturn_comm (r : ι → τ → ℝ) (i j : ι) :
    sampleCovReturn r i j = sampleCovReturn r j i := by
  simp only [sampleCovReturn_def, mul_comm (r i _ - _)]

end SampleMoments

section PortfolioQuantities

variable {ι : Type*} [Fintype ι]

/-- Expected portfolio return `\mu_p = \mu ⬝ᵥ x = ∑ i, \mu i * x i`. -/
def portfolioExpectedReturn (μ x : ι → ℝ) : ℝ :=
  μ ⬝ᵥ x

/-- Definitional unfolding of `portfolioExpectedReturn`. -/
theorem portfolioExpectedReturn_def (μ x : ι → ℝ) :
    portfolioExpectedReturn μ x = μ ⬝ᵥ x := rfl

/-- Portfolio return variance `\sigma_p^2 = xᵀ \Sigma x`. -/
def portfolioVariance (covMat : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (covMat *ᵥ x)

/-- Definitional unfolding of `portfolioVariance`. -/
theorem portfolioVariance_def (covMat : Matrix ι ι ℝ) (x : ι → ℝ) :
    portfolioVariance covMat x = x ⬝ᵥ (covMat *ᵥ x) := rfl

/-- Half portfolio variance `(1 / 2) * xᵀ \Sigma x` used as the Markowitz objective. -/
noncomputable def portfolioHalfVariance (covMat : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * portfolioVariance covMat x

/-- Definitional unfolding of `portfolioHalfVariance`. -/
theorem portfolioHalfVariance_def (covMat : Matrix ι ι ℝ) (x : ι → ℝ) :
    portfolioHalfVariance covMat x = (1 / 2 : ℝ) * portfolioVariance covMat x := rfl

end PortfolioQuantities

/-! ### 2. Affine Uncertainty Sets and Robust Counterpart Definitions (Subsection 2.1) -/

section AffinePerturbations

variable {ι κ : Type*}

/-- Affine perturbation parameterization `u(\zeta) = u^{(0)} + ∑_{j ∈ ι} \zeta_j • u^{(j)}`. -/
def affinePerturb [Fintype ι] (u₀ : κ → ℝ) (u_dir : ι → κ → ℝ) (ζ : ι → ℝ) : κ → ℝ :=
  fun k ↦ u₀ k + ∑ j : ι, ζ j * u_dir j k

/-- Definitional unfolding of `affinePerturb`. -/
theorem affinePerturb_def [Fintype ι] (u₀ : κ → ℝ) (u_dir : ι → κ → ℝ) (ζ : ι → ℝ) :
    affinePerturb u₀ u_dir ζ = fun k ↦ u₀ k + ∑ j : ι, ζ j * u_dir j k := rfl

/-- Coordinatewise evaluation of `affinePerturb`. -/
@[simp, grind =]
theorem affinePerturb_apply [Fintype ι] (u₀ : κ → ℝ) (u_dir : ι → κ → ℝ) (ζ : ι → ℝ) (k : κ) :
    affinePerturb u₀ u_dir ζ k = u₀ k + ∑ j : ι, ζ j * u_dir j k := rfl

/-- Diagonal basic shift vectors `j ↦ Pi.single j (\delta j)` perturbing coordinate `j` by
`\delta j`. -/
def diagShiftVec [DecidableEq ι] (δ : ι → ℝ) (j : ι) : ι → ℝ :=
  Pi.single j (δ j)

/-- Definitional unfolding of `diagShiftVec`. -/
theorem diagShiftVec_def [DecidableEq ι] (δ : ι → ℝ) (j : ι) :
    diagShiftVec δ j = Pi.single j (δ j) := rfl

/-- Coordinatewise evaluation of `affinePerturb` with diagonal shifts `diagShiftVec δ`. -/
theorem affinePerturb_diagShiftVec_apply [Fintype ι] [DecidableEq ι] (u₀ δ ζ : ι → ℝ) (i : ι) :
    affinePerturb u₀ (diagShiftVec δ) ζ i = u₀ i + ζ i * δ i := by
  simp [affinePerturb_apply, diagShiftVec_def, Pi.single_apply]

/-- Normalized affine uncertainty set
`{u^{(0)} + ∑_j \zeta_j \delta_j e_j | \forall j, \zeta_j ∈ [-1, 1]}`
(first display on p. 3 of `arXiv:2311.04577v1`). -/
def affineBoxUncertaintySet [Fintype ι] [DecidableEq ι] (u₀ δ : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∃ ζ : ι → ℝ, (∀ j, ζ j ∈ Icc (-1 : ℝ) 1) ∧ u = affinePerturb u₀ (diagShiftVec δ) ζ}

/-- Definitional unfolding of `affineBoxUncertaintySet`. -/
theorem affineBoxUncertaintySet_def [Fintype ι] [DecidableEq ι] (u₀ δ : ι → ℝ) :
    affineBoxUncertaintySet u₀ δ =
      {u | ∃ ζ : ι → ℝ, (∀ j, ζ j ∈ Icc (-1 : ℝ) 1) ∧ u = affinePerturb u₀ (diagShiftVec δ) ζ} :=
  rfl

/-- Unnormalized affine interval uncertainty set
`{u^{(0)} + ∑_j \zeta_j e_j | \forall j, \zeta_j ∈ [-\delta_j, \delta_j]}`
(second display on p. 3 of `arXiv:2311.04577v1`). -/
def affineIntervalUncertaintySet [Fintype ι] [DecidableEq ι] (u₀ δ : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∃ ζ : ι → ℝ,
    (∀ j, ζ j ∈ Icc (-δ j) (δ j)) ∧ u = affinePerturb u₀ (diagShiftVec (fun _ ↦ 1)) ζ}

/-- Definitional unfolding of `affineIntervalUncertaintySet`. -/
theorem affineIntervalUncertaintySet_def [Fintype ι] [DecidableEq ι] (u₀ δ : ι → ℝ) :
    affineIntervalUncertaintySet u₀ δ =
      {u | ∃ ζ : ι → ℝ,
        (∀ j, ζ j ∈ Icc (-δ j) (δ j)) ∧ u = affinePerturb u₀ (diagShiftVec (fun _ ↦ 1)) ζ} :=
  rfl

/-- Equivalence of the two affine uncertainty set parameterizations when `0 ≤ \delta j` for all
`j`. -/
theorem affineBoxUncertaintySet_eq_affineIntervalUncertaintySet [Fintype ι] [DecidableEq ι]
    {u₀ δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j) :
    affineBoxUncertaintySet u₀ δ = affineIntervalUncertaintySet u₀ δ := by
  ext u
  simp only [affineBoxUncertaintySet_def, affineIntervalUncertaintySet_def, mem_ofPred_eq,
    mem_Icc]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨fun j ↦ ζ j * δ j, fun j ↦ ?_, funext fun i ↦ ?_⟩
    · exact ⟨by nlinarith [(hζ j).1, hδ j], by nlinarith [(hζ j).2, hδ j]⟩
    · simp only [affinePerturb_diagShiftVec_apply, mul_one]
  · rintro ⟨η, hη, rfl⟩
    refine ⟨fun j ↦ if δ j = 0 then 0 else η j / δ j, fun j ↦ ?_, funext fun i ↦ ?_⟩
    · by_cases h0 : δ j = 0
      · simp [h0]
      · have hpos : 0 < δ j := lt_of_le_of_ne (hδ j) (Ne.symm h0)
        simp only [h0, ↓reduceIte, le_div_iff₀ hpos, div_le_iff₀ hpos]
        exact ⟨by linarith [(hη j).1], by linarith [(hη j).2]⟩
    · simp only [affinePerturb_diagShiftVec_apply, mul_one]
      by_cases h0 : δ i = 0
      · have hη0 : η i = 0 := by linarith [(hη i).1, (hη i).2]
        simp [h0, hη0]
      · simp [h0, div_mul_cancel₀ _ h0]

end AffinePerturbations

section RobustDefinitions

variable {X UCarrier : Type*}

/-- Definition 1 (`\label{def1}`): `x` is a robust feasible solution of the uncertain problem with
constraint `c x u ≤ 0` over uncertainty set `U` if `c x u ≤ 0` holds for every `u ∈ U`. -/
def IsRobustFeasible (c : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) : Prop :=
  ∀ u ∈ U, c x u ≤ 0

/-- Definitional unfolding of `IsRobustFeasible`. -/
theorem isRobustFeasible_def (c : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) :
    IsRobustFeasible c U x ↔ ∀ u ∈ U, c x u ≤ 0 := Iff.rfl

/-- Characterization of `IsRobustFeasible`. -/
@[simp, grind =]
theorem isRobustFeasible_iff {c : X → UCarrier → ℝ} {U : Set UCarrier} {x : X} :
    IsRobustFeasible c U x ↔ ∀ u ∈ U, c x u ≤ 0 := Iff.rfl

/-- Definition 2 (`\label{def2}`, minimization): the robust value
`\widehat{f}(x) = sup_{u ∈ U} f(x, u)` of objective `f` at candidate `x` over uncertainty set `U`.
-/
noncomputable def robustValue (f : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) : ℝ :=
  sSup ((fun u ↦ f x u) '' U)

/-- Definitional unfolding of `robustValue`. -/
theorem robustValue_def (f : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) :
    robustValue f U x = sSup ((fun u ↦ f x u) '' U) := rfl

/-- Definition 2 (`\label{def2}`, maximization remark): the robust value
`\widehat{f}(x) = inf_{u ∈ U} f(x, u)` when maximizing `f(x, u)` over `u ∈ U`. -/
noncomputable def robustMaxValue (f : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) : ℝ :=
  sInf ((fun u ↦ f x u) '' U)

/-- Definitional unfolding of `robustMaxValue`. -/
theorem robustMaxValue_def (f : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) :
    robustMaxValue f U x = sInf ((fun u ↦ f x u) '' U) := rfl

/-- When the objective `f(x, u) = f₀(x)` does not depend on the uncertain parameter `u` and `U` is
nonempty, its robust value coincides with `f₀(x)`. -/
theorem robustValue_const (f₀ : X → ℝ) {U : Set UCarrier} (hU : U.Nonempty) (x : X) :
    robustValue (fun x' _ ↦ f₀ x') U x = f₀ x := by
  rw [robustValue_def, hU.image_const, csSup_singleton]

/-- Definition 3 (`\label{def3}`): feasible set `{x ∈ X | IsRobustFeasible c U x}` of the robust
counterpart problem. -/
def robustCounterpartFeasibleSet (Xset : Set X) (c : X → UCarrier → ℝ) (U : Set UCarrier) :
    Set X :=
  {x ∈ Xset | IsRobustFeasible c U x}

/-- Definitional unfolding of `robustCounterpartFeasibleSet`. -/
theorem robustCounterpartFeasibleSet_def (Xset : Set X) (c : X → UCarrier → ℝ) (U : Set UCarrier) :
    robustCounterpartFeasibleSet Xset c U = {x ∈ Xset | IsRobustFeasible c U x} := rfl

/-- Membership characterization for `robustCounterpartFeasibleSet`. -/
@[simp, grind =]
theorem mem_robustCounterpartFeasibleSet_iff {Xset : Set X} {c : X → UCarrier → ℝ}
    {U : Set UCarrier} {x : X} :
    x ∈ robustCounterpartFeasibleSet Xset c U ↔ x ∈ Xset ∧ IsRobustFeasible c U x := Iff.rfl

/-- Definition 4 (`\label{def4}`): `x` is a robust optimal solution if it minimizes the robust
objective `robustValue f U` over `robustCounterpartFeasibleSet Xset c U`. -/
def IsRobustOptimal (Xset : Set X) (f c : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) : Prop :=
  IsMinOn (robustValue f U) (robustCounterpartFeasibleSet Xset c U) x

/-- Definitional unfolding of `IsRobustOptimal`. -/
theorem isRobustOptimal_def (Xset : Set X) (f c : X → UCarrier → ℝ) (U : Set UCarrier) (x : X) :
    IsRobustOptimal Xset f c U x ↔
      IsMinOn (robustValue f U) (robustCounterpartFeasibleSet Xset c U) x := Iff.rfl

end RobustDefinitions

/-! ### 3. Chance Constraints and Uncertain Portfolio Models (Subsections 2.2--2.3) -/

section ChancePortfolio

variable {Ω ι κ X : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Individual probability chance constraint (`\eqref{eq2}`):
`P.real {\omega | 0 ≤ c x (u^{(0)} + ∑_j \zeta_j(\omega) u^{(j)})} ≥ \beta`. -/
noncomputable def IsChanceConstraintFeasible (P : Measure Ω) (u₀ : κ → ℝ) (u_dir : ι → κ → ℝ)
    (ζ : ι → Ω → ℝ) (c : X → (κ → ℝ) → ℝ) (β : ℝ) (x : X) : Prop :=
  β ≤ P.real {ω | 0 ≤ c x (affinePerturb u₀ u_dir (fun j ↦ ζ j ω))}

/-- Definitional unfolding of `IsChanceConstraintFeasible`. -/
theorem isChanceConstraintFeasible_def (P : Measure Ω) (u₀ : κ → ℝ) (u_dir : ι → κ → ℝ)
    (ζ : ι → Ω → ℝ) (c : X → (κ → ℝ) → ℝ) (β : ℝ) (x : X) :
    IsChanceConstraintFeasible P u₀ u_dir ζ c β x ↔
      β ≤ P.real {ω | 0 ≤ c x (affinePerturb u₀ u_dir (fun j ↦ ζ j ω))} := Iff.rfl

/-- Bridge connecting `IsChanceConstraintFeasible` (`\eqref{eq2}`) with
`ChanceConstrained.IsMeasureJCCFeasible` for `m = 1` and risk budget `1 - \beta`. -/
theorem isChanceConstraintFeasible_iff_isMeasureJCCFeasible (P : Measure Ω) (u₀ : κ → ℝ)
    (u_dir : ι → κ → ℝ) (ζ : ι → Ω → ℝ) (c : X → (κ → ℝ) → ℝ) (β : ℝ) (x : X) :
    IsChanceConstraintFeasible P u₀ u_dir ζ c β x ↔
      ChanceConstrained.IsMeasureJCCFeasible P
        (fun (_ : Fin 1) x' ω ↦ -c x' (affinePerturb u₀ u_dir (fun j ↦ ζ j ω))) (1 - β) x := by
  rw [isChanceConstraintFeasible_def, ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  simp only [sub_sub_cancel, neg_nonpos]

/-- Uncertain expected asset return vector `\mu(\zeta) = \mu^{(0)} + ∑_j \zeta_j \mu^{(j)}`
(`\eqref{eq3}`). -/
def uncertainPortfolioReturn (μ₀ : ι → ℝ) (μ_dir : ι → ι → ℝ) (ζ : ι → ℝ) : ι → ℝ :=
  affinePerturb μ₀ μ_dir ζ

/-- Definitional unfolding of `uncertainPortfolioReturn`. -/
theorem uncertainPortfolioReturn_def (μ₀ : ι → ℝ) (μ_dir : ι → ι → ℝ) (ζ : ι → ℝ) :
    uncertainPortfolioReturn μ₀ μ_dir ζ = affinePerturb μ₀ μ_dir ζ := rfl

/-- Component expansion of `[\mu(\zeta)]ᵀ x` under diagonal perturbation shifts `diagShiftVec d`
(Section 3 preamble, pp. 4--5): `[\mu(\zeta)]ᵀ x = ∑_j \mu_j^{(0)} x_j + ∑_j (d_j x_j) \zeta_j`. -/
theorem uncertainPortfolioReturn_diag_dotProduct [DecidableEq ι] (μ₀ d ζ x : ι → ℝ) :
    uncertainPortfolioReturn μ₀ (diagShiftVec d) ζ ⬝ᵥ x =
      μ₀ ⬝ᵥ x + ∑ j : ι, (d j * x j) * ζ j := by
  simp only [uncertainPortfolioReturn_def, dotProduct, affinePerturb_diagShiftVec_apply,
    add_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Feasible set of the nominal Markowitz portfolio problem (`\eqref{eq3a}`): portfolio weights
`x` satisfying `IsProbDist x` (`x ≥ 0`, `∑ i, x i = 1`) and `τ ≤ \mu^{(0)} ⬝ᵥ x`. -/
def nominalPortfolioFeasibleSet (μ₀ : ι → ℝ) (τ : ℝ) : Set (ι → ℝ) :=
  {x | IsProbDist x ∧ τ ≤ μ₀ ⬝ᵥ x}

/-- Definitional unfolding of `nominalPortfolioFeasibleSet`. -/
theorem nominalPortfolioFeasibleSet_def (μ₀ : ι → ℝ) (τ : ℝ) :
    nominalPortfolioFeasibleSet μ₀ τ = {x | IsProbDist x ∧ τ ≤ μ₀ ⬝ᵥ x} := rfl

/-- Membership characterization for `nominalPortfolioFeasibleSet`. -/
@[simp, grind =]
theorem mem_nominalPortfolioFeasibleSet_iff {μ₀ : ι → ℝ} {τ : ℝ} {x : ι → ℝ} :
    x ∈ nominalPortfolioFeasibleSet μ₀ τ ↔ IsProbDist x ∧ τ ≤ μ₀ ⬝ᵥ x := Iff.rfl

/-- Optimality predicate for the nominal Markowitz portfolio problem (`\eqref{eq3a}`). -/
def IsNominalPortfolioOptimal (covMat : Matrix ι ι ℝ) (μ₀ : ι → ℝ) (τ : ℝ) (x : ι → ℝ) : Prop :=
  IsMinOn (portfolioHalfVariance covMat) (nominalPortfolioFeasibleSet μ₀ τ) x

/-- Definitional unfolding of `IsNominalPortfolioOptimal`. -/
theorem isNominalPortfolioOptimal_def (covMat : Matrix ι ι ℝ) (μ₀ : ι → ℝ) (τ : ℝ) (x : ι → ℝ) :
    IsNominalPortfolioOptimal covMat μ₀ τ x ↔
      IsMinOn (portfolioHalfVariance covMat) (nominalPortfolioFeasibleSet μ₀ τ) x := Iff.rfl

/-- Feasible set of the chance-constrained portfolio optimization problem (`\eqref{eq4}`):
portfolio weights `x` with `IsProbDist x` and
`P.real {\omega | τ ≤ [\mu(\zeta(\omega))]ᵀ x} ≥ \beta`. -/
noncomputable def chancePortfolioFeasibleSet (P : Measure Ω) (μ₀ : ι → ℝ) (μ_dir : ι → ι → ℝ)
    (ζ : ι → Ω → ℝ) (τ β : ℝ) : Set (ι → ℝ) :=
  {x | IsProbDist x ∧
    IsChanceConstraintFeasible P μ₀ μ_dir ζ (fun x' u ↦ u ⬝ᵥ x' - τ) β x}

/-- Definitional unfolding of `chancePortfolioFeasibleSet`. -/
theorem chancePortfolioFeasibleSet_def (P : Measure Ω) (μ₀ : ι → ℝ) (μ_dir : ι → ι → ℝ)
    (ζ : ι → Ω → ℝ) (τ β : ℝ) :
    chancePortfolioFeasibleSet P μ₀ μ_dir ζ τ β =
      {x | IsProbDist x ∧
        IsChanceConstraintFeasible P μ₀ μ_dir ζ (fun x' u ↦ u ⬝ᵥ x' - τ) β x} := rfl

/-- Membership characterization for `chancePortfolioFeasibleSet`. -/
@[simp, grind =]
theorem mem_chancePortfolioFeasibleSet_iff {P : Measure Ω} {μ₀ : ι → ℝ} {μ_dir : ι → ι → ℝ}
    {ζ : ι → Ω → ℝ} {τ β : ℝ} {x : ι → ℝ} :
    x ∈ chancePortfolioFeasibleSet P μ₀ μ_dir ζ τ β ↔
      IsProbDist x ∧
        β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ μ_dir (fun j ↦ ζ j ω) ⬝ᵥ x} := by
  simp [chancePortfolioFeasibleSet_def, IsChanceConstraintFeasible, uncertainPortfolioReturn_def,
    sub_nonneg]

/-- Optimality predicate for the chance-constrained portfolio optimization problem (`\eqref{eq4}`).
-/
def IsChancePortfolioOptimal (P : Measure Ω) (covMat : Matrix ι ι ℝ) (μ₀ : ι → ℝ)
    (μ_dir : ι → ι → ℝ) (ζ : ι → Ω → ℝ) (τ β : ℝ) (x : ι → ℝ) : Prop :=
  IsMinOn (portfolioHalfVariance covMat) (chancePortfolioFeasibleSet P μ₀ μ_dir ζ τ β) x

/-- Definitional unfolding of `IsChancePortfolioOptimal`. -/
theorem isChancePortfolioOptimal_def (P : Measure Ω) (covMat : Matrix ι ι ℝ) (μ₀ : ι → ℝ)
    (μ_dir : ι → ι → ℝ) (ζ : ι → Ω → ℝ) (τ β : ℝ) (x : ι → ℝ) :
    IsChancePortfolioOptimal P covMat μ₀ μ_dir ζ τ β x ↔
      IsMinOn (portfolioHalfVariance covMat) (chancePortfolioFeasibleSet P μ₀ μ_dir ζ τ β) x :=
  Iff.rfl

/-- Complement-tail equivalence (`\eqref{eq5}`--`\eqref{eq6}`): for diagonal shifts `diagShiftVec d`
and a measurable perturbation sum `Y \omega = ∑ j, (d j * x j) * \zeta j \omega`,
`P.real {\omega | τ ≤ [\mu(\zeta(\omega))]ᵀ x} ≥ \beta` holds iff
`P.real {\omega | Y \omega < τ - \mu^{(0)} ⬝ᵥ x} ≤ 1 - \beta`. -/
theorem chancePortfolio_event_iff_tail_le [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ₀ d : ι → ℝ) {ζ : ι → Ω → ℝ} (τ β : ℝ) (x : ι → ℝ)
    (hY : Measurable (fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω)) :
    β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} ↔
      P.real {ω | ∑ j : ι, (d j * x j) * ζ j ω < τ - μ₀ ⬝ᵥ x} ≤ 1 - β := by
  let Y : Ω → ℝ := fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω
  have hset :
      {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} =
        {ω | Y ω < τ - μ₀ ⬝ᵥ x}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt, uncertainPortfolioReturn_diag_dotProduct, Y]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet {ω | Y ω < τ - μ₀ ⬝ᵥ x} :=
    measurableSet_lt hY measurable_const
  rw [hset, measureReal_compl hmeas, probReal_univ]
  constructor <;> intro h <;> linarith

/-- When `P.map Y` has no atom at `z`, the strict left tail `P.real {\omega | Y \omega < z}` equals
`ProbabilityTheory.cdf (P.map Y) z` (`\eqref{eq7}`). -/
theorem probReal_lt_eq_cdf_of_noAtoms {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (z : ℝ) (hzero : (P.map Y) {z} = 0) :
    P.real {ω | Y ω < z} = ProbabilityTheory.cdf (P.map Y) z := by
  have hpre1 : {ω | Y ω < z} = Y ⁻¹' Iio z := rfl
  rw [hpre1, cdf_eq_real, ← map_measureReal_apply hY measurableSet_Iio,
    measureReal_def, measureReal_def]
  have hIic : Iic z = Iio z ∪ {z} := Iio_union_right.symm
  rw [hIic, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl z))
    (measurableSet_singleton z), hzero, add_zero]

end ChancePortfolio

end Papers.arxiv_2311_04577
