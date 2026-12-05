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

public import Papers.arxiv_2303_18161.Defs
public import Papers.arxiv_2303_18161.WienerMarket

import Papers.arxiv_2303_18161.CaraSensitivity

/-!
# Price-Impact Sensitivity in CRRA Linear Equilibrium

Formalizes the comparative-statics and Figure 3 analysis for the constant CRRA Nash equilibrium
in Section 5 (`\label{sec:power}`) of `arXiv:2303.18161v2`:

1. **Rational decomposition and Jacobian of condition (c)**: defines `crraDenom`,
   `crraFirstTerm`, `crraFeedbackCoeff`, and `crraHatS`, proves denominator positivity on
   `(-∞, α_max]` under `0 < n + θ_j (1 - 2 δ_j)`, computes the explicit positive derivative
   `HasDerivAt (crraHatS n σ Prm)`, and establishes continuity and strict monotonicity on
   `(-∞, α_max]`.
2. **Unique critical price-impact threshold `crraCriticalAlpha`**: intermediate-value existence
   and uniqueness of `α₀ < α_max` solving `crraHatS n σ Prm α₀ = 1`, together with sign
   equivalences for `1 - crraHatS` and `crraMatrixDetCond`.
3. **Figure 3 parameter verification (`δ₁ ∈ {1, 4}`)**: proves that conditions (a) and (b) of
   Theorem 5.1 hold across all `α < α_max`, localizes `α₀ ∈ (0.03, 0.035) ⊂ (-0.02, 0.06)`, and
   proves the exact sign flip `0 < crraOptimalStrategy ... 0 ↔ α < α₀` (and `< 0 ↔ α₀ < α`) for
   all `α < α_max` (`α ≠ α₀`).

## Main declarations

* `Papers.«arxiv-2303.18161».crraDenom`, `Papers.«arxiv-2303.18161».crraFirstTerm`,
  `Papers.«arxiv-2303.18161».crraFeedbackCoeff`, `Papers.«arxiv-2303.18161».crraHatS`
* `Papers.«arxiv-2303.18161».crraDenom_ge_of_le_alphaMax`,
  `Papers.«arxiv-2303.18161».crraDenom_pos_of_le_alphaMax`
* `Papers.«arxiv-2303.18161».crraDenomCond_of_le_alphaMax`
* `Papers.«arxiv-2303.18161».crraImpactBoundCond_iff_lt_alphaMax`
* `Papers.«arxiv-2303.18161».crraMatrixDetCond_iff_hatS_ne_one`
* `Papers.«arxiv-2303.18161».crraFeedbackCoeff_hasDerivAt`,
  `Papers.«arxiv-2303.18161».crraHatS_hasDerivAt`
* `Papers.«arxiv-2303.18161».crraHatS_continuousOn`,
  `Papers.«arxiv-2303.18161».crraHatS_strictMonoOn`
* `Papers.«arxiv-2303.18161».existsUnique_crraCriticalAlpha`,
  `Papers.«arxiv-2303.18161».crraCriticalAlpha`
* `Papers.«arxiv-2303.18161».crraCriticalAlpha_spec`,
  `Papers.«arxiv-2303.18161».crraCriticalAlpha_lt_alphaMax`
* `Papers.«arxiv-2303.18161».crraHatS_crraCriticalAlpha`,
  `Papers.«arxiv-2303.18161».crraCriticalAlpha_eq_of`
* `Papers.«arxiv-2303.18161».crraHatS_lt_one_iff`, `Papers.«arxiv-2303.18161».one_lt_crraHatS_iff`
* `Papers.«arxiv-2303.18161».crraMatrixDetCond_iff_ne_criticalAlpha`
* `Papers.«arxiv-2303.18161».crraOptimalStrategy_eq_div`
* `Papers.«arxiv-2303.18161».figure1Params_crra_pos_cond`
* `Papers.«arxiv-2303.18161».figure3CriticalAlphaFour`,
  `Papers.«arxiv-2303.18161».figure3CriticalAlphaOne`
* `Papers.«arxiv-2303.18161».figure1Params_crraCriticalAlpha_mem_Ioo_four`
* `Papers.«arxiv-2303.18161».figure1Params_crraCriticalAlpha_mem_Ioo_one`
* `Papers.«arxiv-2303.18161».figure1Params_crraOptimalStrategy_pos_iff_four`
* `Papers.«arxiv-2303.18161».figure1Params_crraOptimalStrategy_neg_iff_four`
* `Papers.«arxiv-2303.18161».figure1Params_crraOptimalStrategy_pos_iff_one`
* `Papers.«arxiv-2303.18161».figure1Params_crraOptimalStrategy_neg_iff_one`
* `Papers.«arxiv-2303.18161».figure1Params_crra_conds_four`
* `Papers.«arxiv-2303.18161».figure1Params_crra_conds_one`
* `Papers.«arxiv-2303.18161».exists_nontrivial_crraSensitivity_witness`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 5
  (`\label{sec:power}`): `\label{thm:price impact power constant}` and Figure 3
  (`\label{fig:price_impact_power}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Denominator Positivity, Rational Sum `crraHatS`, and Derivative -/

section CrraHatSDefs

/-- Individual matrix-system denominator `(n + θ_j)(n σ² - δ_j α) - n θ_j δ_j σ²`. -/
def crraDenom (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) (j : Fin n) : ℝ :=
  ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) -
    (n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraDenom`. -/
theorem crraDenom_def (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) (j : Fin n) :
    crraDenom n σ Prm α j =
      ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) -
        (n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2 := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraDenom`. -/
@[simp, grind =]
theorem crraDenom_apply (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) (j : Fin n) :
    crraDenom n σ Prm α j =
      ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) -
        (n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2 := rfl

/-- Direct drift term `n² δ_j μ / crraDenom n σ Prm α j` in the CRRA linear system. -/
def crraFirstTerm (n : ℕ) (μ σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) (j : Fin n) : ℝ :=
  ((n : ℝ) ^ 2 * Prm.riskTolerance j * μ) / crraDenom n σ Prm α j

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraFirstTerm`. -/
theorem crraFirstTerm_def (n : ℕ) (μ σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ)
    (j : Fin n) :
    crraFirstTerm n μ σ Prm α j =
      ((n : ℝ) ^ 2 * Prm.riskTolerance j * μ) / crraDenom n σ Prm α j := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraFirstTerm`. -/
@[simp, grind =]
theorem crraFirstTerm_apply (n : ℕ) (μ σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ)
    (j : Fin n) :
    crraFirstTerm n μ σ Prm α j =
      ((n : ℝ) ^ 2 * Prm.riskTolerance j * μ) / crraDenom n σ Prm α j := rfl

/-- Individual feedback coefficient
`((n - θ_j) α δ_j - n θ_j (δ_j - 1) σ²) / crraDenom n σ Prm α j`. -/
def crraFeedbackCoeff (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) (j : Fin n) :
    ℝ :=
  (((n : ℝ) - Prm.concernWeight j) * α * Prm.riskTolerance j -
      (n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2) /
    crraDenom n σ Prm α j

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraFeedbackCoeff`. -/
theorem crraFeedbackCoeff_def (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ)
    (j : Fin n) :
    crraFeedbackCoeff n σ Prm α j =
      (((n : ℝ) - Prm.concernWeight j) * α * Prm.riskTolerance j -
          (n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2) /
        crraDenom n σ Prm α j := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraFeedbackCoeff`. -/
@[simp, grind =]
theorem crraFeedbackCoeff_apply (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ)
    (j : Fin n) :
    crraFeedbackCoeff n σ Prm α j =
      (((n : ℝ) - Prm.concernWeight j) * α * Prm.riskTolerance j -
          (n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2) /
        crraDenom n σ Prm α j := rfl

/-- Determinant feedback sum `∑_{j=1}^n crraFeedbackCoeff n σ Prm α j`. -/
def crraHatS (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) : ℝ :=
  ∑ j : Fin n, crraFeedbackCoeff n σ Prm α j

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraHatS`. -/
theorem crraHatS_def (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) :
    crraHatS n σ Prm α = ∑ j : Fin n, crraFeedbackCoeff n σ Prm α j := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraHatS`. -/
@[simp, grind =]
theorem crraHatS_apply (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) :
    crraHatS n σ Prm α = ∑ j : Fin n, crraFeedbackCoeff n σ Prm α j := rfl

/-- Lower bound `((n * σ²) / 2) * (n + θ_j * (1 - 2 * δ_j)) ≤ crraDenom n σ Prm α j` for
all `α ≤ caraAlphaMax n hn σ Prm`. -/
theorem crraDenom_ge_of_le_alphaMax (n : ℕ) (hn : 0 < n) (σ : ℝ) (Prm : RelativeInvestorParams n)
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) (j : Fin n) :
    ((n : ℝ) * σ ^ 2 / 2) *
        ((n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j)) ≤
      crraDenom n σ Prm α j := by
  have hmul : Prm.riskTolerance j * α ≤ (n : ℝ) * σ ^ 2 / 2 :=
    riskTolerance_mul_le_half n hn σ Prm hα j
  have hθ_nn : 0 ≤ (n : ℝ) + Prm.concernWeight j :=
    add_nonneg (Nat.cast_nonneg n) (Prm.concernWeight_nonneg j)
  have hsub_ge : (n : ℝ) * σ ^ 2 / 2 ≤ (n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α := by linarith
  have hprod : ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 / 2) ≤
      ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * α) :=
    mul_le_mul_of_nonneg_left hsub_ge hθ_nn
  rw [crraDenom_def]
  have hid : ((n : ℝ) * σ ^ 2 / 2) *
      ((n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j)) =
      ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 / 2) -
        (n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2 := by ring
  linarith

/-- Positivity of `crraDenom n σ Prm α j` on `(-∞, α_max]` under `σ ≠ 0` and
`0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraDenom_pos_of_le_alphaMax (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) (j : Fin n)
    (hReg : 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    0 < crraDenom n σ Prm α j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns : 0 < (n : ℝ) * σ ^ 2 / 2 := by positivity
  exact lt_of_lt_of_le (mul_pos hns hReg) (crraDenom_ge_of_le_alphaMax n hn σ Prm hα j)

/-- Sufficient condition for `crraDenomCond M Prm`: `M.impact ≤ α_max` and
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraDenomCond_of_le_alphaMax {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hReg : ∀ j, 0 < (M.numAgents : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (hα : M.impact ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) :
    crraDenomCond M Prm :=
  (crraDenomCond_iff M Prm).mpr fun j ↦ by
    simpa only [crraDenom_def] using
      (crraDenom_pos_of_le_alphaMax M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
        j (hReg j) hα).ne'

/-- Equivalence between `crraImpactBoundCond M Prm` and `M.impact < caraAlphaMax`. -/
theorem crraImpactBoundCond_iff_lt_alphaMax {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    crraImpactBoundCond M Prm ↔
      M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm := by
  rw [crraImpactBoundCond_iff, lt_caraAlphaMax_iff]

/-- Reformulation of `crraMatrixDetCond M Prm` as `crraHatS ≠ 1`. -/
theorem crraMatrixDetCond_iff_hatS_ne_one {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    crraMatrixDetCond M Prm ↔ crraHatS M.numAgents M.volatility Prm M.impact ≠ 1 := by
  rw [crraMatrixDetCond_iff, crraHatS_def]
  simp only [crraFeedbackCoeff_def, crraDenom_def, mul_comm M.impact (Prm.riskTolerance _)]
  constructor <;> intro h heq <;> exact h (by linarith)

/-- Exact derivative of each CRRA feedback coefficient `crraFeedbackCoeff n σ Prm · j` whenever
`crraDenom n σ Prm α j ≠ 0`. -/
theorem crraFeedbackCoeff_hasDerivAt (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n)
    (j : Fin n) {α : ℝ} (hden : crraDenom n σ Prm α j ≠ 0) :
    HasDerivAt (fun x ↦ crraFeedbackCoeff n σ Prm x j)
      (((n : ℝ) ^ 2 * Prm.riskTolerance j * σ ^ 2 *
          ((n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))) /
        crraDenom n σ Prm α j ^ 2) α := by
  have heq : (fun x ↦ crraFeedbackCoeff n σ Prm x j) = fun x ↦
      (((n : ℝ) - Prm.concernWeight j) * x * Prm.riskTolerance j -
        (n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2) /
        crraDenom n σ Prm x j := funext fun x ↦ crraFeedbackCoeff_def n σ Prm x j
  rw [heq]
  have hnum : HasDerivAt
      (fun x ↦ ((n : ℝ) - Prm.concernWeight j) * x * Prm.riskTolerance j -
        (n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2)
      (((n : ℝ) - Prm.concernWeight j) * Prm.riskTolerance j) α := by
    simpa using (((hasDerivAt_id α).const_mul ((n : ℝ) - Prm.concernWeight j)).mul_const
      (Prm.riskTolerance j)).sub_const
      ((n : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * σ ^ 2)
  have hden_deriv : HasDerivAt (fun x ↦ crraDenom n σ Prm x j)
      (-(((n : ℝ) + Prm.concernWeight j) * Prm.riskTolerance j)) α := by
    have h1 : (fun x ↦ crraDenom n σ Prm x j) = fun x ↦
        ((n : ℝ) + Prm.concernWeight j) * ((n : ℝ) * σ ^ 2 - Prm.riskTolerance j * x) -
          (n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2 :=
      funext fun x ↦ crraDenom_def n σ Prm x j
    rw [h1]
    simpa using ((((hasDerivAt_id α).const_mul (Prm.riskTolerance j)).const_sub
      ((n : ℝ) * σ ^ 2)).const_mul ((n : ℝ) + Prm.concernWeight j)).sub_const
      ((n : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * σ ^ 2)
  have hdiv := hnum.div hden_deriv hden
  convert hdiv using 1
  rw [crraDenom_def]
  field_simp [by simpa only [crraDenom_def] using hden]
  ring

/-- Derivative of `crraHatS n σ Prm` at any `α ≤ α_max` under `σ ≠ 0` and
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraHatS_hasDerivAt (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    HasDerivAt (crraHatS n σ Prm)
      (∑ j : Fin n, ((n : ℝ) ^ 2 * Prm.riskTolerance j * σ ^ 2 *
          ((n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))) /
        crraDenom n σ Prm α j ^ 2) α := by
  have heq : crraHatS n σ Prm = fun x ↦ ∑ j : Fin n, crraFeedbackCoeff n σ Prm x j :=
    funext fun x ↦ crraHatS_def n σ Prm x
  rw [heq]
  exact HasDerivAt.fun_sum fun j _ ↦
    crraFeedbackCoeff_hasDerivAt n σ Prm j
      (crraDenom_pos_of_le_alphaMax n hn hσ Prm j (hReg j) hα).ne'

/-- Positivity of the derivative of `crraHatS` on `(-∞, α_max]` under `σ ≠ 0` and
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraHatS_deriv_pos (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    0 < ∑ j : Fin n, ((n : ℝ) ^ 2 * Prm.riskTolerance j * σ ^ 2 *
        ((n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))) /
      crraDenom n σ Prm α j ^ 2 := by
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 < Prm.riskTolerance j := Prm.riskTolerance_pos j
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hreg_j := hReg j
  have hden2 : 0 < crraDenom n σ Prm α j ^ 2 :=
    sq_pos_of_pos (crraDenom_pos_of_le_alphaMax n hn hσ Prm j hreg_j hα)
  positivity

/-- Continuity of `crraHatS n σ Prm` on `(-∞, α_max]` under `σ ≠ 0` and
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraHatS_continuousOn (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j)) :
    ContinuousOn (crraHatS n σ Prm) (Set.Iic (caraAlphaMax n hn σ Prm)) :=
  fun _ hα ↦ (crraHatS_hasDerivAt n hn hσ Prm hReg hα).continuousAt.continuousWithinAt

/-- Strict monotonicity of `crraHatS n σ Prm` on `(-∞, α_max]` under `σ ≠ 0` and
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)`. -/
theorem crraHatS_strictMonoOn (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j)) :
    StrictMonoOn (crraHatS n σ Prm) (Set.Iic (caraAlphaMax n hn σ Prm)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (crraHatS_continuousOn n hn hσ Prm hReg)
    fun x hx ↦ ?_
  rw [(crraHatS_hasDerivAt n hn hσ Prm hReg (interior_subset hx)).deriv]
  exact crraHatS_deriv_pos n hn hσ Prm hReg (interior_subset hx)

end CrraHatSDefs

/-! ### 2. Unique Critical Threshold `crraCriticalAlpha` and Rational Representation -/

section CrraCriticalAlpha

/-- Existence and uniqueness of `α₀ < α_max` solving `crraHatS n σ Prm α₀ = 1` whenever
`∀ j, 0 < n + θ_j * (1 - 2 * δ_j)` and `crraHatS` crosses `1` on `[α_lo, α_max]`. -/
theorem existsUnique_crraCriticalAlpha (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    {α_lo : ℝ} (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm)
    (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm)) :
    ∃! α₀, α₀ ∈ Set.Ioo α_lo (caraAlphaMax n hn σ Prm) ∧ crraHatS n σ Prm α₀ = 1 := by
  have hcont : ContinuousOn (crraHatS n σ Prm) (Set.Icc α_lo (caraAlphaMax n hn σ Prm)) :=
    (crraHatS_continuousOn n hn hσ Prm hReg).mono Set.Icc_subset_Iic_self
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := intermediate_value_Ioo hlo_le hcont ⟨hlo, hhi⟩
  refine ⟨α₀, ⟨hα₀_mem, hα₀_eq⟩, fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
  exact (crraHatS_strictMonoOn n hn hσ Prm hReg).injOn hβ_mem.2.le hα₀_mem.2.le
    (hβ_eq.trans hα₀_eq.symm)

/-- The unique critical price-impact threshold `α₀ ∈ (α_lo, α_max)` solving `crraHatS = 1`. -/
def crraCriticalAlpha (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm)) : ℝ :=
  Classical.choose
    (existsUnique_crraCriticalAlpha n hn hσ Prm hReg hlo_le hlo hhi).exists

/-- Specification of `crraCriticalAlpha`: it lies in `(α_lo, α_max)` and solves `crraHatS = 1`. -/
theorem crraCriticalAlpha_spec (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm)) :
    crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi ∈
        Set.Ioo α_lo (caraAlphaMax n hn σ Prm) ∧
      crraHatS n σ Prm (crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi) = 1 :=
  Classical.choose_spec
    (existsUnique_crraCriticalAlpha n hn hσ Prm hReg hlo_le hlo hhi).exists

/-- Strict upper bound `crraCriticalAlpha < α_max`. -/
theorem crraCriticalAlpha_lt_alphaMax (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm)) :
    crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi <
      caraAlphaMax n hn σ Prm :=
  (crraCriticalAlpha_spec n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).1.2

/-- Evaluation `crraHatS n σ Prm (crraCriticalAlpha ...) = 1`. -/
theorem crraHatS_crraCriticalAlpha (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm)) :
    crraHatS n σ Prm (crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi) = 1 :=
  (crraCriticalAlpha_spec n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).2

/-- Uniqueness characterization of `crraCriticalAlpha` on `(-∞, α_max]`. -/
theorem crraCriticalAlpha_eq_of (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) (hs : crraHatS n σ Prm α = 1) :
    α = crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi :=
  (crraHatS_strictMonoOn n hn hσ Prm hReg).injOn hα
    (crraCriticalAlpha_lt_alphaMax n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).le
    (hs.trans (crraHatS_crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).symm)

/-- On `(-∞, α_max]`, `crraHatS < 1` if and only if `α < crraCriticalAlpha`. -/
theorem crraHatS_lt_one_iff (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    crraHatS n σ Prm α < 1 ↔
      α < crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi := by
  have hle : crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi ≤
      caraAlphaMax n hn σ Prm :=
    (crraCriticalAlpha_lt_alphaMax n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).le
  rw [← crraHatS_crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi]
  exact (crraHatS_strictMonoOn n hn hσ Prm hReg).lt_iff_lt hα hle

/-- On `(-∞, α_max]`, `1 < crraHatS` if and only if `crraCriticalAlpha < α`. -/
theorem one_lt_crraHatS_iff (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n)
    (hReg : ∀ j, 0 < (n : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax n hn σ Prm) (hlo : crraHatS n σ Prm α_lo < 1)
    (hhi : 1 < crraHatS n σ Prm (caraAlphaMax n hn σ Prm))
    {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    1 < crraHatS n σ Prm α ↔
      crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi < α := by
  have hle : crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi ≤
      caraAlphaMax n hn σ Prm :=
    (crraCriticalAlpha_lt_alphaMax n hn σ hσ Prm hReg α_lo hlo_le hlo hhi).le
  rw [← crraHatS_crraCriticalAlpha n hn σ hσ Prm hReg α_lo hlo_le hlo hhi]
  exact (crraHatS_strictMonoOn n hn hσ Prm hReg).lt_iff_lt hle hα

/-- Under `∀ j, 0 < n + θ_j (1 - 2 δ_j)` and `M.impact ≤ α_max`, `crraMatrixDetCond M Prm` holds
if and only if `M.impact ≠ crraCriticalAlpha`. -/
theorem crraMatrixDetCond_iff_ne_criticalAlpha {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hReg : ∀ j, 0 < (M.numAgents : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hlo : crraHatS M.numAgents M.volatility Prm α_lo < 1)
    (hhi : 1 < crraHatS M.numAgents M.volatility Prm
      (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm))
    (hα : M.impact ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm) :
    crraMatrixDetCond M Prm ↔
      M.impact ≠ crraCriticalAlpha M.numAgents M.numAgents_pos M.volatility
        M.volatility_ne_zero Prm hReg α_lo hlo_le hlo hhi := by
  rw [crraMatrixDetCond_iff_hatS_ne_one]
  refine not_congr ⟨fun hs ↦ ?_, fun heq ↦ ?_⟩
  · exact crraCriticalAlpha_eq_of M.numAgents M.numAgents_pos M.volatility
      M.volatility_ne_zero Prm hReg α_lo hlo_le hlo hhi hα hs
  · rw [heq]
    exact crraHatS_crraCriticalAlpha M.numAgents M.numAgents_pos M.volatility
      M.volatility_ne_zero Prm hReg α_lo hlo_le hlo hhi

/-- Rational representation of `crraOptimalStrategy` collecting the off-diagonal cross terms
`crraFeedbackCoeff ... i * crraFirstTerm ... j - crraFeedbackCoeff ... j * crraFirstTerm ... i`
over `Finset.univ.erase i`. -/
theorem crraOptimalStrategy_eq_div {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (hs : crraHatS M.numAgents M.volatility Prm M.impact ≠ 1) :
    crraOptimalStrategy M Prm i =
      (crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i +
        ∑ j ∈ Finset.univ.erase i,
          (crraFeedbackCoeff M.numAgents M.volatility Prm M.impact i *
              crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact j -
            crraFeedbackCoeff M.numAgents M.volatility Prm M.impact j *
              crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i)) /
        (1 - crraHatS M.numAgents M.volatility Prm M.impact) := by
  let A (j : Fin M.numAgents) := crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact j
  let s (j : Fin M.numAgents) := crraFeedbackCoeff M.numAgents M.volatility Prm M.impact j
  have h1ms : 1 - crraHatS M.numAgents M.volatility Prm M.impact ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs_sum : crraHatS M.numAgents M.volatility Prm M.impact = ∑ j : Fin M.numAgents, s j :=
    crraHatS_def _ _ _ _
  have hcross : A i * (1 - ∑ j : Fin M.numAgents, s j) + s i * ∑ j : Fin M.numAgents, A j =
      A i + ∑ j ∈ Finset.univ.erase i, (s i * A j - s j * A i) := by
    have hsplit : ∑ j : Fin M.numAgents, (s i * A j - s j * A i) =
        ∑ j ∈ Finset.univ.erase i, (s i * A j - s j * A i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ s i * A j - s j * A i)
        (Finset.mem_univ i)]
      ring
    rw [← hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [crraOptimalStrategy_def]
  dsimp only
  have hA_eq (j : Fin M.numAgents) :
      ((M.numAgents : ℝ) ^ 2 * Prm.riskTolerance j * M.drift) /
        (((M.numAgents : ℝ) + Prm.concernWeight j) *
          ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
          (M.numAgents : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        A j := rfl
  have hs_eq (j : Fin M.numAgents) :
      (((M.numAgents : ℝ) - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        (M.numAgents : ℝ) * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
        (((M.numAgents : ℝ) + Prm.concernWeight j) *
          ((M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
          (M.numAgents : ℝ) * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        s j := rfl
  simp only [hA_eq, hs_eq]
  change A i + s i * ((1 - ∑ j, s j)⁻¹ * ∑ j, A j) =
    (A i + ∑ j ∈ Finset.univ.erase i, (s i * A j - s j * A i)) /
      (1 - crraHatS M.numAgents M.volatility Prm M.impact)
  have hcomm : ∑ j ∈ Finset.univ.erase i, (s i * A j - A i * s j) =
      ∑ j ∈ Finset.univ.erase i, (s i * A j - s j * A i) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs_sum] at h1ms ⊢
  field_simp [h1ms]
  rw [hcomm]
  linear_combination hcross

end CrraCriticalAlpha

/-! ### 3. Figure 3 Verification (`δ₁ ∈ {1, 4}`) -/

section Figure3Benchmark

/-- On `figure1Params δ₁ hδ₁` (`n = 12`) with `δ₁ ≤ 20`, every agent satisfies
`0 < 12 + θ_j * (1 - 2 * δ_j)`. -/
theorem figure1Params_crra_pos_cond {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ_hi : δ₁ ≤ 20) (j : Fin 12) :
    0 < (12 : ℝ) + (figure1Params δ₁ hδ₁).concernWeight j *
      (1 - 2 * (figure1Params δ₁ hδ₁).riskTolerance j) := by
  fin_cases j
  · simp only [figure1Params_riskTolerance, figure1Params_concernWeight]
    norm_num
    linarith
  all_goals (simp only [figure1Params_riskTolerance, figure1Params_concernWeight]; norm_num)

/-- Explicit evaluation `crraHatS 12 (1/5) (figure1Params 4 _) 0 < 1`,
`< 1` at `0.03`, `> 1` at `0.035`, and `> 1` at `α_max = 0.06`. -/
theorem figure1Params_crraHatS_bounds_four :
    let Prm := figure1Params 4 (by norm_num)
    crraHatS 12 (1 / 5) Prm 0 < 1 ∧
      crraHatS 12 (1 / 5) Prm (3 / 100) < 1 ∧
      1 < crraHatS 12 (1 / 5) Prm (7 / 200) ∧
      1 < crraHatS 12 (1 / 5) Prm (3 / 50) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [crraHatS_def]
    simp only [crraFeedbackCoeff_def, crraDenom_def, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Fin.val_zero, Fin.val_succ, figure1Params_riskTolerance,
      figure1Params_concernWeight]
    norm_num

/-- Explicit evaluation `crraHatS 12 (1/5) (figure1Params 1 _) 0 < 1`,
`< 1` at `0.03`, `> 1` at `0.035`, and `> 1` at `α_max = 4 / 45`. -/
theorem figure1Params_crraHatS_bounds_one :
    let Prm := figure1Params 1 (by norm_num)
    crraHatS 12 (1 / 5) Prm 0 < 1 ∧
      crraHatS 12 (1 / 5) Prm (3 / 100) < 1 ∧
      1 < crraHatS 12 (1 / 5) Prm (7 / 200) ∧
      1 < crraHatS 12 (1 / 5) Prm (4 / 45) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [crraHatS_def]
    simp only [crraFeedbackCoeff_def, crraDenom_def, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Fin.val_zero, Fin.val_succ, figure1Params_riskTolerance,
      figure1Params_concernWeight]
    norm_num

/-- Critical price-impact threshold `α₀` for the 12-investor benchmark with `δ₁ = 4`. -/
def figure3CriticalAlphaFour : ℝ :=
  crraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 4 (by norm_num))
    (figure1Params_crra_pos_cond (by norm_num) (by norm_num))
    0 (by rw [figure1Params_alphaMax_four]; norm_num)
    figure1Params_crraHatS_bounds_four.1
    (by rw [figure1Params_alphaMax_four]; exact figure1Params_crraHatS_bounds_four.2.2.2)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».figure3CriticalAlphaFour`. -/
theorem figure3CriticalAlphaFour_def :
    figure3CriticalAlphaFour =
      crraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 4 (by norm_num))
        (figure1Params_crra_pos_cond (by norm_num) (by norm_num))
        0 (by rw [figure1Params_alphaMax_four]; norm_num)
        figure1Params_crraHatS_bounds_four.1
        (by rw [figure1Params_alphaMax_four]; exact figure1Params_crraHatS_bounds_four.2.2.2) :=
  rfl

/-- Critical price-impact threshold `α₀` for the 12-investor benchmark with `δ₁ = 1`. -/
def figure3CriticalAlphaOne : ℝ :=
  crraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 1 (by norm_num))
    (figure1Params_crra_pos_cond (by norm_num) (by norm_num))
    0 (by rw [figure1Params_alphaMax_one]; norm_num)
    figure1Params_crraHatS_bounds_one.1
    (by rw [figure1Params_alphaMax_one]; exact figure1Params_crraHatS_bounds_one.2.2.2)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».figure3CriticalAlphaOne`. -/
theorem figure3CriticalAlphaOne_def :
    figure3CriticalAlphaOne =
      crraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 1 (by norm_num))
        (figure1Params_crra_pos_cond (by norm_num) (by norm_num))
        0 (by rw [figure1Params_alphaMax_one]; norm_num)
        figure1Params_crraHatS_bounds_one.1
        (by rw [figure1Params_alphaMax_one]; exact figure1Params_crraHatS_bounds_one.2.2.2) :=
  rfl

/-- Localization of the critical threshold `figure3CriticalAlphaFour` (`δ₁ = 4`):
`α₀ ∈ (0.03, 0.035)` (and `α₀ > 0`, `α₀ < α_max = 0.06`). -/
theorem figure1Params_crraCriticalAlpha_mem_Ioo_four :
    figure3CriticalAlphaFour ∈ Set.Ioo (3 / 100) (7 / 200) := by
  let Prm := figure1Params 4 (by norm_num)
  have hReg := figure1Params_crra_pos_cond (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have hmax : caraAlphaMax 12 (by norm_num) (1 / 5) Prm = 3 / 50 := figure1Params_alphaMax_four
  have hlo_le : (0 : ℝ) ≤ caraAlphaMax 12 (by norm_num) (1 / 5) Prm := by rw [hmax]; norm_num
  have hhi : 1 < crraHatS 12 (1 / 5) Prm (caraAlphaMax 12 (by norm_num) (1 / 5) Prm) := by
    rw [hmax]; exact figure1Params_crraHatS_bounds_four.2.2.2
  rw [figure3CriticalAlphaFour_def]
  exact ⟨(crraHatS_lt_one_iff 12 (by norm_num) (1 / 5) (by norm_num) Prm hReg 0 hlo_le
      figure1Params_crraHatS_bounds_four.1 hhi (by rw [hmax]; norm_num)).mp
      figure1Params_crraHatS_bounds_four.2.1,
    (one_lt_crraHatS_iff 12 (by norm_num) (1 / 5) (by norm_num) Prm hReg 0 hlo_le
      figure1Params_crraHatS_bounds_four.1 hhi (by rw [hmax]; norm_num)).mp
      figure1Params_crraHatS_bounds_four.2.2.1⟩

/-- Localization of the critical threshold `figure3CriticalAlphaOne` (`δ₁ = 1`):
`α₀ ∈ (0.03, 0.035)` (and `α₀ > 0`, `α₀ < α_max = 4 / 45`). -/
theorem figure1Params_crraCriticalAlpha_mem_Ioo_one :
    figure3CriticalAlphaOne ∈ Set.Ioo (3 / 100) (7 / 200) := by
  let Prm := figure1Params 1 (by norm_num)
  have hReg := figure1Params_crra_pos_cond (by norm_num : (0 : ℝ) < 1) (by norm_num)
  have hmax : caraAlphaMax 12 (by norm_num) (1 / 5) Prm = 4 / 45 := figure1Params_alphaMax_one
  have hlo_le : (0 : ℝ) ≤ caraAlphaMax 12 (by norm_num) (1 / 5) Prm := by rw [hmax]; norm_num
  have hhi : 1 < crraHatS 12 (1 / 5) Prm (caraAlphaMax 12 (by norm_num) (1 / 5) Prm) := by
    rw [hmax]; exact figure1Params_crraHatS_bounds_one.2.2.2
  rw [figure3CriticalAlphaOne_def]
  exact ⟨(crraHatS_lt_one_iff 12 (by norm_num) (1 / 5) (by norm_num) Prm hReg 0 hlo_le
      figure1Params_crraHatS_bounds_one.1 hhi (by rw [hmax]; norm_num)).mp
      figure1Params_crraHatS_bounds_one.2.1,
    (one_lt_crraHatS_iff 12 (by norm_num) (1 / 5) (by norm_num) Prm hReg 0 hlo_le
      figure1Params_crraHatS_bounds_one.1 hhi (by rw [hmax]; norm_num)).mp
      figure1Params_crraHatS_bounds_one.2.2.1⟩

private lemma figure1Params_crraNum_step {δ₁ a : ℝ} (hδ : δ₁ = 1 ∨ δ₁ = 4)
    (ha₁ : δ₁ = 1 → a ≤ 4 / 45) (ha₄ : δ₁ = 4 → a ≤ 3 / 50) {k : Fin 12} (hk : k ≠ 0) :
    let θi : ℝ := 3 / 10
    let δj : ℝ := (1 : ℝ) / 2 + ((k : ℕ) : ℝ) * ((1 : ℝ) / 5)
    let θj : ℝ := (((k : ℕ) : ℝ) - 1) / 10
    let Dj : ℝ := (12 + θj) * (12 * (1 / 5) ^ 2 - δj * a) - 12 * θj * δj * (1 / 5) ^ 2
    let Ni : ℝ := (12 - θi) * a * δ₁ - 12 * θi * (δ₁ - 1) * (1 / 5) ^ 2
    let Nj : ℝ := (12 - θj) * a * δj - 12 * θj * (δj - 1) * (1 / 5) ^ 2
    0 < δ₁ * Dj / 11 + Ni * δj - Nj * δ₁ := by
  rcases hδ with rfl | rfl
  · have ha := ha₁ rfl
    fin_cases k
    · exact absurd rfl hk
    all_goals (dsimp only; norm_num; linarith)
  · have ha := ha₄ rfl
    fin_cases k
    · exact absurd rfl hk
    all_goals (dsimp only; norm_num; linarith)

private lemma figure1Params_crraNum_pos_core {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : M.numAgents = 12) (hσ : M.volatility = 1 / 5)
    (Prm : RelativeInvestorParams M.numAgents) (δ₁ : ℝ) (hδ_cases : δ₁ = 1 ∨ δ₁ = 4)
    (hPrm : ∀ j : Fin 12,
      Prm.riskTolerance (Fin.cast hn.symm j) =
        (if (j : ℕ) = 0 then δ₁ else (1 : ℝ) / 2 + ((j : ℕ) : ℝ) * ((1 : ℝ) / 5)) ∧
      Prm.concernWeight (Fin.cast hn.symm j) =
        (if (j : ℕ) = 0 then (3 : ℝ) / 10 else (((j : ℕ) : ℝ) - 1) / 10))
    (hReg : ∀ j, 0 < (M.numAgents : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (hα_le : M.impact ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (ha₁ : δ₁ = 1 → M.impact ≤ 4 / 45) (ha₄ : δ₁ = 4 → M.impact ≤ 3 / 50) :
    let i0 : Fin M.numAgents := ⟨0, M.numAgents_pos⟩
    0 < crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i0 +
      ∑ j ∈ Finset.univ.erase i0,
        (crraFeedbackCoeff M.numAgents M.volatility Prm M.impact i0 *
            crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact j -
          crraFeedbackCoeff M.numAgents M.volatility Prm M.impact j *
            crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i0) := by
  intro i0
  let A (j : Fin M.numAgents) := crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact j
  let s (j : Fin M.numAgents) := crraFeedbackCoeff M.numAgents M.volatility Prm M.impact j
  have hcard : ((Finset.univ.erase i0 : Finset (Fin M.numAgents)).card : ℝ) = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin, hn]; norm_num
  have hsplit : A i0 + ∑ j ∈ Finset.univ.erase i0, (s i0 * A j - s j * A i0) =
      ∑ j ∈ Finset.univ.erase i0, (A i0 / 11 + s i0 * A j - s j * A i0) := by
    have hconst_sum : ∑ _j ∈ Finset.univ.erase i0, (A i0 / 11) = A i0 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hsum1 : ∑ j ∈ Finset.univ.erase i0, (A i0 / 11 + s i0 * A j - s j * A i0) =
        (∑ _j ∈ Finset.univ.erase i0, (A i0 / 11)) +
          ∑ j ∈ Finset.univ.erase i0, (s i0 * A j - s j * A i0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hsplit]
  have herase_ne : (Finset.univ.erase i0 : Finset (Fin M.numAgents)).Nonempty := by
    refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
    have hv := congrArg Fin.val h
    simp [i0] at hv
  refine Finset.sum_pos (fun j hj ↦ ?_) herase_ne
  have hj_ne : j ≠ i0 := Finset.ne_of_mem_erase hj
  have hdi : 0 < crraDenom M.numAgents M.volatility Prm M.impact i0 :=
    crraDenom_pos_of_le_alphaMax M.numAgents M.numAgents_pos M.volatility_ne_zero Prm i0
      (hReg i0) hα_le
  have hdj : 0 < crraDenom M.numAgents M.volatility Prm M.impact j :=
    crraDenom_pos_of_le_alphaMax M.numAgents M.numAgents_pos M.volatility_ne_zero Prm j
      (hReg j) hα_le
  let n : ℝ := M.numAgents
  let δi := Prm.riskTolerance i0; let θi := Prm.concernWeight i0
  let δj := Prm.riskTolerance j; let θj := Prm.concernWeight j
  let Di := crraDenom M.numAgents M.volatility Prm M.impact i0
  let Dj := crraDenom M.numAgents M.volatility Prm M.impact j
  let Ni := (n - θi) * M.impact * δi - n * θi * (δi - 1) * M.volatility ^ 2
  let Nj := (n - θj) * M.impact * δj - n * θj * (δj - 1) * M.volatility ^ 2
  have hfac : A i0 / 11 + s i0 * A j - s j * A i0 =
      ((n ^ 2 * M.drift) / (Di * Dj)) * (δi * Dj / 11 + Ni * δj - Nj * δi) := by
    change crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i0 / 11 +
        crraFeedbackCoeff M.numAgents M.volatility Prm M.impact i0 *
          crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact j -
        crraFeedbackCoeff M.numAgents M.volatility Prm M.impact j *
          crraFirstTerm M.numAgents M.drift M.volatility Prm M.impact i0 = _
    dsimp only [Di, Dj, Ni, Nj]
    simp only [crraFirstTerm_def, crraFeedbackCoeff_def]
    field_simp [hdi.ne', hdj.ne']
    ring
  rw [hfac]
  refine mul_pos (div_pos (mul_pos (sq_pos_of_pos M.numAgents_coe_pos) M.drift_pos)
    (mul_pos hdi hdj)) ?_
  obtain ⟨k, hk⟩ : ∃ k : Fin 12, Fin.cast hn j = k := ⟨Fin.cast hn j, rfl⟩
  have hj_cast : j = Fin.cast hn.symm k := by subst hk; ext; rfl
  have hi_cast : i0 = Fin.cast hn.symm (0 : Fin 12) := by ext; rfl
  have hk_ne : k ≠ 0 := fun h ↦ hj_ne (by rw [hj_cast, h]; exact hi_cast.symm)
  have hδi_eq : Prm.riskTolerance i0 = δ₁ := by simpa [hi_cast] using (hPrm 0).1
  have hθi_eq : Prm.concernWeight i0 = 3 / 10 := by simpa [hi_cast] using (hPrm 0).2
  have hδj_eq : Prm.riskTolerance j = (1 : ℝ) / 2 + ((k : ℕ) : ℝ) * ((1 : ℝ) / 5) := by
    have h1 := (hPrm k).1
    rw [← hj_cast] at h1
    simpa [hk_ne, Fin.val_eq_zero_iff] using h1
  have hθj_eq : Prm.concernWeight j = (((k : ℕ) : ℝ) - 1) / 10 := by
    have h1 := (hPrm k).2
    rw [← hj_cast] at h1
    simpa [hk_ne, Fin.val_eq_zero_iff] using h1
  have hM_n : (M.numAgents : ℝ) = 12 := by simp [hn]
  dsimp only [δi, θi, δj, θj, Dj, Ni, Nj, n]
  rw [crraDenom_def, hM_n, hσ, hδi_eq, hθi_eq, hδj_eq, hθj_eq]
  exact figure1Params_crraNum_step hδ_cases ha₁ ha₄ hk_ne

private lemma figure1Params_crraOptimalStrategy_sign_core {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : M.numAgents = 12) (hσ : M.volatility = 1 / 5)
    (Prm : RelativeInvestorParams M.numAgents) (δ₁ : ℝ) (hδ_cases : δ₁ = 1 ∨ δ₁ = 4)
    (hPrm : ∀ j : Fin 12,
      Prm.riskTolerance (Fin.cast hn.symm j) =
        (if (j : ℕ) = 0 then δ₁ else (1 : ℝ) / 2 + ((j : ℕ) : ℝ) * ((1 : ℝ) / 5)) ∧
      Prm.concernWeight (Fin.cast hn.symm j) =
        (if (j : ℕ) = 0 then (3 : ℝ) / 10 else (((j : ℕ) : ℝ) - 1) / 10))
    (hReg : ∀ j, 0 < (M.numAgents : ℝ) + Prm.concernWeight j * (1 - 2 * Prm.riskTolerance j))
    (α_lo : ℝ) (hlo_le : α_lo ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hlo : crraHatS M.numAgents M.volatility Prm α_lo < 1)
    (hhi : 1 < crraHatS M.numAgents M.volatility Prm
      (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm))
    (hα_lt : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ crraCriticalAlpha M.numAgents M.numAgents_pos M.volatility
      M.volatility_ne_zero Prm hReg α_lo hlo_le hlo hhi)
    (ha₁ : δ₁ = 1 → M.impact ≤ 4 / 45) (ha₄ : δ₁ = 4 → M.impact ≤ 3 / 50) :
    let α₀ := crraCriticalAlpha M.numAgents M.numAgents_pos M.volatility
      M.volatility_ne_zero Prm hReg α_lo hlo_le hlo hhi
    (0 < crraOptimalStrategy M Prm ⟨0, M.numAgents_pos⟩ ↔ M.impact < α₀) ∧
      (crraOptimalStrategy M Prm ⟨0, M.numAgents_pos⟩ < 0 ↔ α₀ < M.impact) ∧
      crraDenomCond M Prm ∧ crraImpactBoundCond M Prm ∧ crraMatrixDetCond M Prm := by
  intro α₀
  have hDet : crraMatrixDetCond M Prm :=
    (crraMatrixDetCond_iff_ne_criticalAlpha M Prm hReg α_lo hlo_le hlo hhi hα_lt.le).mpr hne
  have hs_ne : crraHatS M.numAgents M.volatility Prm M.impact ≠ 1 :=
    (crraMatrixDetCond_iff_hatS_ne_one M Prm).mp hDet
  have hnum_pos := figure1Params_crraNum_pos_core M hn hσ Prm δ₁ hδ_cases hPrm hReg hα_lt.le
    ha₁ ha₄
  rw [crraOptimalStrategy_eq_div M Prm ⟨0, M.numAgents_pos⟩ hs_ne]
  refine ⟨?_, ?_, crraDenomCond_of_le_alphaMax M Prm hReg hα_lt.le,
    (crraImpactBoundCond_iff_lt_alphaMax M Prm).mpr hα_lt, hDet⟩
  · rw [div_pos_iff_of_pos_left hnum_pos, sub_pos]
    exact crraHatS_lt_one_iff M.numAgents M.numAgents_pos M.volatility M.volatility_ne_zero Prm
      hReg α_lo hlo_le hlo hhi hα_lt.le
  · rw [div_neg_iff]
    constructor
    · rintro (⟨_, hden_neg⟩ | ⟨hnum_neg, _⟩)
      · rw [sub_neg] at hden_neg
        exact (one_lt_crraHatS_iff M.numAgents M.numAgents_pos M.volatility M.volatility_ne_zero Prm
          hReg α_lo hlo_le hlo hhi hα_lt.le).mp hden_neg
      · linarith
    · intro hlt
      refine Or.inl ⟨hnum_pos, sub_neg.mpr ?_⟩
      exact (one_lt_crraHatS_iff M.numAgents M.numAgents_pos M.volatility M.volatility_ne_zero Prm
        hReg α_lo hlo_le hlo hhi hα_lt.le).mpr hlt

private lemma figure1Params_crra_all_four {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaFour) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    (0 < crraOptimalStrategy M (figure1Params 4 (by norm_num)) ⟨0, M.numAgents_pos⟩ ↔
        α < figure3CriticalAlphaFour) ∧
      (crraOptimalStrategy M (figure1Params 4 (by norm_num)) ⟨0, M.numAgents_pos⟩ < 0 ↔
        figure3CriticalAlphaFour < α) ∧
      crraDenomCond M (figure1Params 4 (by norm_num)) ∧
      crraImpactBoundCond M (figure1Params 4 (by norm_num)) ∧
      crraMatrixDetCond M (figure1Params 4 (by norm_num)) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  have hReg := figure1Params_crra_pos_cond (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have hmax : caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)) = 3 / 50 :=
    figure1Params_alphaMax_four
  have hlo_le : (0 : ℝ) ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility
      (figure1Params 4 (by norm_num)) := by
    change 0 ≤ caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num))
    rw [hmax]; norm_num
  have hhi : 1 < crraHatS M.numAgents M.volatility (figure1Params 4 (by norm_num))
      (caraAlphaMax M.numAgents M.numAgents_pos M.volatility (figure1Params 4 (by norm_num))) := by
    change 1 < crraHatS 12 (1 / 5) (figure1Params 4 (by norm_num))
      (caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)))
    rw [hmax]; exact figure1Params_crraHatS_bounds_four.2.2.2
  rw [figure3CriticalAlphaFour_def] at hne ⊢
  exact figure1Params_crraOptimalStrategy_sign_core M rfl rfl (figure1Params 4 (by norm_num)) 4
    (Or.inr rfl) (fun j ↦ ⟨rfl, rfl⟩) hReg 0 hlo_le figure1Params_crraHatS_bounds_four.1 hhi
    hα hne (fun h ↦ by norm_num at h)
    (fun _ ↦ by dsimp only [M]; rw [gluedWienerMarket_impact]; exact hmax ▸ hα.le)

private lemma figure1Params_crra_all_one {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaOne) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    (0 < crraOptimalStrategy M (figure1Params 1 (by norm_num)) ⟨0, M.numAgents_pos⟩ ↔
        α < figure3CriticalAlphaOne) ∧
      (crraOptimalStrategy M (figure1Params 1 (by norm_num)) ⟨0, M.numAgents_pos⟩ < 0 ↔
        figure3CriticalAlphaOne < α) ∧
      crraDenomCond M (figure1Params 1 (by norm_num)) ∧
      crraImpactBoundCond M (figure1Params 1 (by norm_num)) ∧
      crraMatrixDetCond M (figure1Params 1 (by norm_num)) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  have hReg := figure1Params_crra_pos_cond (by norm_num : (0 : ℝ) < 1) (by norm_num)
  have hmax : caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)) = 4 / 45 :=
    figure1Params_alphaMax_one
  have hlo_le : (0 : ℝ) ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility
      (figure1Params 1 (by norm_num)) := by
    change 0 ≤ caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num))
    rw [hmax]; norm_num
  have hhi : 1 < crraHatS M.numAgents M.volatility (figure1Params 1 (by norm_num))
      (caraAlphaMax M.numAgents M.numAgents_pos M.volatility (figure1Params 1 (by norm_num))) := by
    change 1 < crraHatS 12 (1 / 5) (figure1Params 1 (by norm_num))
      (caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)))
    rw [hmax]; exact figure1Params_crraHatS_bounds_one.2.2.2
  rw [figure3CriticalAlphaOne_def] at hne ⊢
  exact figure1Params_crraOptimalStrategy_sign_core M rfl rfl (figure1Params 1 (by norm_num)) 1
    (Or.inl rfl) (fun j ↦ ⟨rfl, rfl⟩) hReg 0 hlo_le figure1Params_crraHatS_bounds_one.1 hhi
    hα hne (fun _ ↦ by dsimp only [M]; rw [gluedWienerMarket_impact]; exact hmax ▸ hα.le)
    (fun h ↦ by norm_num at h)

/-- Exact sign equivalence `0 < crraOptimalStrategy M Prm 0 ↔ α < figure3CriticalAlphaFour` for
all `α < α_max` (`α ≠ figure3CriticalAlphaFour`) on the 12-investor market with `δ₁ = 4`. -/
theorem figure1Params_crraOptimalStrategy_pos_iff_four {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaFour) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    0 < crraOptimalStrategy M (figure1Params 4 (by norm_num)) ⟨0, M.numAgents_pos⟩ ↔
      α < figure3CriticalAlphaFour :=
  (figure1Params_crra_all_four hα hne).1

/-- Exact sign equivalence `crraOptimalStrategy M Prm 0 < 0 ↔ figure3CriticalAlphaFour < α` for
all `α < α_max` (`α ≠ figure3CriticalAlphaFour`) on the 12-investor market with `δ₁ = 4`. -/
theorem figure1Params_crraOptimalStrategy_neg_iff_four {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaFour) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    crraOptimalStrategy M (figure1Params 4 (by norm_num)) ⟨0, M.numAgents_pos⟩ < 0 ↔
      figure3CriticalAlphaFour < α :=
  (figure1Params_crra_all_four hα hne).2.1

/-- Exact sign equivalence `0 < crraOptimalStrategy M Prm 0 ↔ α < figure3CriticalAlphaOne` for
all `α < α_max` (`α ≠ figure3CriticalAlphaOne`) on the 12-investor market with `δ₁ = 1`. -/
theorem figure1Params_crraOptimalStrategy_pos_iff_one {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaOne) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    0 < crraOptimalStrategy M (figure1Params 1 (by norm_num)) ⟨0, M.numAgents_pos⟩ ↔
      α < figure3CriticalAlphaOne :=
  (figure1Params_crra_all_one hα hne).1

/-- Exact sign equivalence `crraOptimalStrategy M Prm 0 < 0 ↔ figure3CriticalAlphaOne < α` for
all `α < α_max` (`α ≠ figure3CriticalAlphaOne`) on the 12-investor market with `δ₁ = 1`. -/
theorem figure1Params_crraOptimalStrategy_neg_iff_one {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaOne) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    crraOptimalStrategy M (figure1Params 1 (by norm_num)) ⟨0, M.numAgents_pos⟩ < 0 ↔
      figure3CriticalAlphaOne < α :=
  (figure1Params_crra_all_one hα hne).2.1

/-- For every `α < α_max` with `α ≠ figure3CriticalAlphaFour`, the 12-investor glued Wiener
market with `δ₁ = 4` satisfies all three CRRA equilibrium hypotheses. -/
theorem figure1Params_crra_conds_four {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaFour) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    crraDenomCond M (figure1Params 4 (by norm_num)) ∧
      crraImpactBoundCond M (figure1Params 4 (by norm_num)) ∧
      crraMatrixDetCond M (figure1Params 4 (by norm_num)) :=
  (figure1Params_crra_all_four hα hne).2.2

/-- For every `α < α_max` with `α ≠ figure3CriticalAlphaOne`, the 12-investor glued Wiener
market with `δ₁ = 1` satisfies all three CRRA equilibrium hypotheses. -/
theorem figure1Params_crra_conds_one {α : ℝ}
    (hα : α < caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)))
    (hne : α ≠ figure3CriticalAlphaOne) :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) α
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    crraDenomCond M (figure1Params 1 (by norm_num)) ∧
      crraImpactBoundCond M (figure1Params 1 (by norm_num)) ∧
      crraMatrixDetCond M (figure1Params 1 (by norm_num)) :=
  (figure1Params_crra_all_one hα hne).2.2

/-- Joint CRRA sensitivity witness on canonical glued Wiener space (`n = 12`, `μ = 0.03`,
`σ = 0.2`), realizing `α₁ = -0.02 < 0 < α₀ < α₂ = 0.04 < α_max` for both `δ₁ = 4` and `δ₁ = 1`,
verification of all equilibrium conditions, and the exact sign flip of `π^{1,*}` across `α₀`. -/
theorem exists_nontrivial_crraSensitivity_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    let M0 := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) 0
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Mneg := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) (-1 / 50)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Mpos := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) (1 / 25)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    (crraDenomCond Mneg (figure1Params 4 (by norm_num)) ∧
      crraImpactBoundCond Mneg (figure1Params 4 (by norm_num)) ∧
      crraMatrixDetCond Mneg (figure1Params 4 (by norm_num)) ∧
      0 < crraOptimalStrategy Mneg (figure1Params 4 (by norm_num)) ⟨0, Mneg.numAgents_pos⟩) ∧
    (0 < crraOptimalStrategy M0 (figure1Params 4 (by norm_num)) ⟨0, M0.numAgents_pos⟩) ∧
    (crraDenomCond Mpos (figure1Params 4 (by norm_num)) ∧
      crraImpactBoundCond Mpos (figure1Params 4 (by norm_num)) ∧
      crraMatrixDetCond Mpos (figure1Params 4 (by norm_num)) ∧
      crraOptimalStrategy Mpos (figure1Params 4 (by norm_num)) ⟨0, Mpos.numAgents_pos⟩ < 0) ∧
    (0 < crraOptimalStrategy M0 (figure1Params 1 (by norm_num)) ⟨0, M0.numAgents_pos⟩) ∧
    (crraOptimalStrategy Mpos (figure1Params 1 (by norm_num)) ⟨0, Mpos.numAgents_pos⟩ < 0) := by
  refine ⟨inferInstance, ?_⟩
  have hmax4 : caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 4 (by norm_num)) = 3 / 50 :=
    figure1Params_alphaMax_four
  have hmax1 : caraAlphaMax 12 (by norm_num) (1 / 5) (figure1Params 1 (by norm_num)) = 4 / 45 :=
    figure1Params_alphaMax_one
  have hmem4 := figure1Params_crraCriticalAlpha_mem_Ioo_four
  have hmem1 := figure1Params_crraCriticalAlpha_mem_Ioo_one
  have hc_neg4 := figure1Params_crra_conds_four (by rw [hmax4]; norm_num : (-1 : ℝ) / 50 < _)
    (by linarith [hmem4.1])
  have hc_pos4 := figure1Params_crra_conds_four (by rw [hmax4]; norm_num : (1 : ℝ) / 25 < _)
    (by linarith [hmem4.2])
  have hs_neg4 := (figure1Params_crraOptimalStrategy_pos_iff_four
    (by rw [hmax4]; norm_num : (-1 : ℝ) / 50 < _) (by linarith [hmem4.1])).mpr
    (by linarith [hmem4.1])
  have hs_04 := (figure1Params_crraOptimalStrategy_pos_iff_four
    (by rw [hmax4]; norm_num : (0 : ℝ) < _) (by linarith [hmem4.1])).mpr
    (by linarith [hmem4.1])
  have hs_pos4 := (figure1Params_crraOptimalStrategy_neg_iff_four
    (by rw [hmax4]; norm_num : (1 : ℝ) / 25 < _) (by linarith [hmem4.2])).mpr
    (by linarith [hmem4.2])
  have hs_01 := (figure1Params_crraOptimalStrategy_pos_iff_one
    (by rw [hmax1]; norm_num : (0 : ℝ) < _) (by linarith [hmem1.1])).mpr
    (by linarith [hmem1.1])
  have hs_pos1 := (figure1Params_crraOptimalStrategy_neg_iff_one
    (by rw [hmax1]; norm_num : (1 : ℝ) / 25 < _) (by linarith [hmem1.2])).mpr
    (by linarith [hmem1.2])
  exact ⟨⟨hc_neg4.1, hc_neg4.2.1, hc_neg4.2.2, hs_neg4⟩, hs_04,
    ⟨hc_pos4.1, hc_pos4.2.1, hc_pos4.2.2, hs_pos4⟩, hs_01, hs_pos1⟩

end Figure3Benchmark

end Papers.arxiv_2303_18161

end
