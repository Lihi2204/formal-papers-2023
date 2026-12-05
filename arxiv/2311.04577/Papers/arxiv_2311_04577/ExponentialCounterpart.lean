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

public import Papers.arxiv_2311_04577.Defs
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Deterministic Robust Counterpart under Exponentially Distributed Perturbations

Formalization of Subsection 3.2 of Swain and Ojha (`arXiv:2311.04577v1`):
1. **Density of a weighted sum of independent exponential random variables** (Theorem 2,
   `\label{theorem2}`, citing Biswal, Biswal, and Li 1998): for independent exponential random
   variables `a_j \sim \mathrm{Exp}(\lambda_j)` (`\lambda_j > 0`) and positive weights `x_j > 0`
   with pairwise distinct effective rates `\lambda_k / x_k \neq \lambda_l / x_l`
   (`x_k \lambda_l - x_l \lambda_k \neq 0` for `k \neq l`), the sum `Y = ∑_j a_j x_j` has
   hypoexponential law and probability density function `biswalHypoexponentialPDF lam x`.
2. **CDF integral and deterministic nonlinear robust counterpart** (Theorem 3, `\label{theorem3}`,
   `\eqref{eq17}`--`\eqref{eq19}`): for independent exponential perturbations
   `\zeta_j \sim \mathrm{Exp}(\lambda_j)` (`\lambda_j > 0`), positive shifts `d_j x_j > 0`, and
   pairwise distinct effective rates `d_k x_k \lambda_l - d_l x_l \lambda_k \neq 0` (`k \neq l`),
   when `\mu^{(0)} ⬝ᵥ x ≤ \tau` (so the upper integration limit `\tau - \mu^{(0)} ⬝ᵥ x` in
   `\eqref{eq17}` is nonnegative), the chance constraint
   `P.real {[\mu(\zeta)]ᵀ x ≥ \tau} ≥ \beta` is equivalent to the deterministic nonlinear constraint
   `\eqref{eq18}` (`expRobustCounterpartLHS \mu^{(0)} d \lambda x \tau ≤ 1 - \beta`). For general
   `\tau ∈ ℝ` without sign restriction, the exact equivalence holds with `0` in place of
   `expRobustCounterpartLHS` when `\tau < \mu^{(0)} ⬝ᵥ x`.
3. **Counterexample for negative return gap (`\tau < \mu^{(0)} ⬝ᵥ x`)**: explicit `Fin 2` witness
   (`expRobustCounterpartLHS_counterexample_of_neg_gap`) showing that `\eqref{eq18}` fails when
   `\tau < \mu^{(0)} ⬝ᵥ x`.

## Main declarations

* `Papers.«arxiv-2311.04577».biswalHypoexponentialPDF`,
  `Papers.«arxiv-2311.04577».hypoexponentialPDFReal_eq_biswalHypoexponentialPDF`,
  `Papers.«arxiv-2311.04577».hasLaw_weighted_exp_sum`,
  `Papers.«arxiv-2311.04577».hasPDF_weighted_exp_sum_biswal` (Theorem 2, `\label{theorem2}`).
* `Papers.«arxiv-2311.04577».expRobustCounterpartLHS`,
  `Papers.«arxiv-2311.04577».cdf_weighted_exp_sum_eq_expRobustCounterpartLHS`,
  `Papers.«arxiv-2311.04577».expChanceConstraint_iff_nonlinear_piecewise`,
  `Papers.«arxiv-2311.04577».expChanceConstraint_iff_nonlinear`,
  `Papers.«arxiv-2311.04577».expRobustCounterpartConstraint`,
  `Papers.«arxiv-2311.04577».expRobustCounterpartFeasibleSet`,
  `Papers.«arxiv-2311.04577».IsExpRobustCounterpartOptimal`,
  `Papers.«arxiv-2311.04577».expRobustCounterpart_feasible_iff_chancePortfolio`,
  `Papers.«arxiv-2311.04577».isExpRobustCounterpartOptimal_iff_isChancePortfolioOptimal`
  (Theorem 3, `\label{theorem3}`).
* `Papers.«arxiv-2311.04577».expRobustCounterpartLHS_counterexample_of_neg_gap`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2311.04577v1`), Section
`\ref{sec3}`, Subsection 3.2 (lines 479--553):
* Theorem `\ref{theorem2}` (lines 498--506): `biswalHypoexponentialPDF`,
  `hypoexponentialPDFReal_eq_biswalHypoexponentialPDF`, `hasLaw_weighted_exp_sum`,
  `hasPDF_weighted_exp_sum_biswal`.
* Equations `\eqref{eq17}`--`\eqref{eq19}` and Theorem `\ref{theorem3}` (lines 507--553):
  `expRobustCounterpartLHS`, `cdf_weighted_exp_sum_eq_expRobustCounterpartLHS`,
  `expChanceConstraint_iff_nonlinear_piecewise`, `expChanceConstraint_iff_nonlinear`,
  `expRobustCounterpartConstraint`, `expRobustCounterpartFeasibleSet`,
  `IsExpRobustCounterpartOptimal`, `expRobustCounterpart_feasible_iff_chancePortfolio`,
  `isExpRobustCounterpartOptimal_iff_isChancePortfolioOptimal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix BigOperators

namespace Papers.arxiv_2311_04577

/-! ### 1. Biswal et al. Density of Weighted Exponential Sums (Theorem 2) -/

section ExponentialDensity

private lemma injective_div_of_pairwise_sub_mul_ne_zero {ι : Type*} {lam x : ι → ℝ}
    (hx : ∀ j, x j ≠ 0) (hdiff : Pairwise fun k l ↦ x k * lam l - x l * lam k ≠ 0) :
    Function.Injective (fun j ↦ lam j / x j) := by
  intro k l hkl
  by_contra hne
  have h0 : x k * lam l - x l * lam k = 0 := by
    have hmul : lam k * x l = lam l * x k := (div_eq_div_iff (hx k) (hx l)).mp hkl
    linarith
  exact hdiff hne h0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Biswal et al. (1998) closed-form probability density function of `Y = ∑_{j ∈ ι} a_j x_j`
for independent `a_j \sim \mathrm{Exp}(\lambda_j)` (`\lambda_j > 0`) and positive weights `x_j > 0`
with pairwise distinct effective rates `\lambda_k / x_k` (`\label{theorem2}`). -/
noncomputable def biswalHypoexponentialPDF (lam x : ι → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then
    (∏ j : ι, lam j) *
      ∑ k : ι,
        (x k ^ ((Fintype.card ι : ℤ) - 2) * Real.exp (-(lam k * y / x k))) /
          ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k)
  else 0

/-- Definitional unfolding of `biswalHypoexponentialPDF`. -/
theorem biswalHypoexponentialPDF_def (lam x : ι → ℝ) (y : ℝ) :
    biswalHypoexponentialPDF lam x y =
      if 0 < y then
        (∏ j : ι, lam j) *
          ∑ k : ι,
            (x k ^ ((Fintype.card ι : ℤ) - 2) * Real.exp (-(lam k * y / x k))) /
              ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k)
      else 0 := rfl

/-- Evaluation of `biswalHypoexponentialPDF` for `0 < y`. -/
@[simp]
theorem biswalHypoexponentialPDF_of_pos (lam x : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    biswalHypoexponentialPDF lam x y =
      (∏ j : ι, lam j) *
        ∑ k : ι,
          (x k ^ ((Fintype.card ι : ℤ) - 2) * Real.exp (-(lam k * y / x k))) /
            ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k) := by
  rw [biswalHypoexponentialPDF_def, ite_eq_left hy]

/-- Evaluation of `biswalHypoexponentialPDF` for `y ≤ 0`. -/
@[simp]
theorem biswalHypoexponentialPDF_of_nonpos (lam x : ι → ℝ) {y : ℝ} (hy : y ≤ 0) :
    biswalHypoexponentialPDF lam x y = 0 := by
  rw [biswalHypoexponentialPDF_def, ite_eq_right (not_lt.mpr hy)]

private lemma prod_div_sub_rate_eq {lam x : ι → ℝ} (hx : ∀ j, 0 < x j)
    (hdiff : Pairwise fun k l ↦ x k * lam l - x l * lam k ≠ 0) (k : ι) :
    (lam k / x k) *
        ∏ l ∈ Finset.univ.erase k, (lam l / x l) / (lam l / x l - lam k / x k) =
      ((∏ j : ι, lam j) * x k ^ ((Fintype.card ι : ℤ) - 2)) /
        ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k) := by
  have hterm : ∀ l ∈ Finset.univ.erase k,
      (lam l / x l) / (lam l / x l - lam k / x k) =
        (lam l * x k) / (x k * lam l - x l * lam k) := by
    intro l hl
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    have hden : x k * lam l - x l * lam k ≠ 0 := hdiff hkl
    have hxk : x k ≠ 0 := (hx k).ne'
    have hxl : x l ≠ 0 := (hx l).ne'
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  have hlam_prod : lam k * ∏ l ∈ Finset.univ.erase k, lam l = ∏ j : ι, lam j :=
    Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k)
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
  have hxk_ne : x k ≠ 0 := (hx k).ne'
  have hzpow : (x k)⁻¹ * x k ^ (Fintype.card ι - 1) = x k ^ ((Fintype.card ι : ℤ) - 2) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hxk_ne]
    congr 1
    omega
  calc (lam k / x k) * (((∏ l ∈ Finset.univ.erase k, lam l) * x k ^ (Fintype.card ι - 1)) /
          ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k))
      = ((lam k * ∏ l ∈ Finset.univ.erase k, lam l) * ((x k)⁻¹ * x k ^ (Fintype.card ι - 1))) /
          ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k) := by ring
    _ = ((∏ j : ι, lam j) * x k ^ ((Fintype.card ι : ℤ) - 2)) /
          ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k) := by
        rw [hlam_prod, hzpow]

/-- Exact algebraic equivalence between TauCeti's distinct-rate hypoexponential PDF
`TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ lam j / x j)` and Biswal et al.'s formula
`biswalHypoexponentialPDF lam x` (`\label{theorem2}`). -/
theorem hypoexponentialPDFReal_eq_biswalHypoexponentialPDF {lam x : ι → ℝ}
    (hlam : ∀ j, 0 < lam j) (hx : ∀ j, 0 < x j)
    (hdiff : Pairwise fun k l ↦ x k * lam l - x l * lam k ≠ 0) (y : ℝ) :
    TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ lam j / x j) y =
      biswalHypoexponentialPDF lam x y := by
  by_cases hy : 0 < y
  · have hr : ∀ j, 0 < lam j / x j := fun j ↦ div_pos (hlam j) (hx j)
    have hinj : Function.Injective (fun j ↦ lam j / x j) :=
      injective_div_of_pairwise_sub_mul_ne_zero (fun j ↦ (hx j).ne') hdiff
    rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hr hinj hy,
      biswalHypoexponentialPDF_of_pos lam x hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : -(lam k / x k * y) = -(lam k * y / x k) := by ring
    rw [hexp]
    calc (lam k / x k) * Real.exp (-(lam k * y / x k)) *
            ∏ l ∈ Finset.univ.erase k, (lam l / x l) / (lam l / x l - lam k / x k)
        = ((lam k / x k) *
            ∏ l ∈ Finset.univ.erase k, (lam l / x l) / (lam l / x l - lam k / x k)) *
              Real.exp (-(lam k * y / x k)) := by ring
      _ = (((∏ j : ι, lam j) * x k ^ ((Fintype.card ι : ℤ) - 2)) /
            ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k)) *
              Real.exp (-(lam k * y / x k)) := by
          rw [prod_div_sub_rate_eq hx hdiff k]
      _ = (∏ j : ι, lam j) *
            ((x k ^ ((Fintype.card ι : ℤ) - 2) * Real.exp (-(lam k * y / x k))) /
              ∏ l ∈ Finset.univ.erase k, (x k * lam l - x l * lam k)) := by ring
  · have hle : y ≤ 0 := not_lt.mp hy
    rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hle,
      biswalHypoexponentialPDF_of_nonpos lam x hle]

omit [DecidableEq ι] in
/-- **Law of a positively weighted sum of independent exponential random variables**: if
`a_j \sim \mathrm{Exp}(\lambda_j)` are independent and `x_j > 0`, then `Y = ∑_{j ∈ ι} a_j x_j`
has hypoexponential law `hypoexponentialMeasure (fun j ↦ lam j / x j)`. -/
theorem hasLaw_weighted_exp_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam x : ι → ℝ} {a : ι → Ω → ℝ} (hindep : iIndepFun a P)
    (ha : ∀ j, HasLaw (a j) (expMeasure (lam j)) P) (hx : ∀ j, 0 < x j) :
    HasLaw (fun ω ↦ ∑ j : ι, a j ω * x j)
      (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ lam j / x j)) P := by
  have hindep_scaled : iIndepFun (fun j ω ↦ x j * a j ω) P :=
    hindep.comp (fun j u ↦ x j * u) (fun j ↦ measurable_const_mul _)
  have hscaled : ∀ j, HasLaw (fun ω ↦ x j * a j ω) (expMeasure (lam j / x j)) P := by
    intro j
    exact HasLaw.comp ⟨by fun_prop, TauCeti.Probability.expMeasure_map_const_mul (r := lam j)
      (hx j)⟩ (ha j)
  have hsum := hindep_scaled.hasLaw_sum_hypoexponentialMeasure hscaled
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ (mul_comm (x j) (a j ω)).symm

/-- **Theorem 2 (`\label{theorem2}`, Biswal et al. 1998)**: if `a_j` (`j ∈ ι`, `ι` nonempty) are
independent exponential random variables with rates `\lambda_j > 0` and `x_j > 0` satisfy
`x_k \lambda_l - x_l \lambda_k \neq 0` for `k \neq l`, then `Y = ∑_{j ∈ ι} a_j x_j` has
Lebesgue probability density function `biswalHypoexponentialPDF lam x`. -/
theorem hasPDF_weighted_exp_sum_biswal [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam x : ι → ℝ} {a : ι → Ω → ℝ} (hindep : iIndepFun a P)
    (ha : ∀ j, HasLaw (a j) (expMeasure (lam j)) P) (hlam : ∀ j, 0 < lam j)
    (hx : ∀ j, 0 < x j) (hdiff : Pairwise fun k l ↦ x k * lam l - x l * lam k ≠ 0) :
    HasPDF (fun ω ↦ ∑ j : ι, a j ω * x j) P ∧
      pdf (fun ω ↦ ∑ j : ι, a j ω * x j) P =ᵐ[volume]
        fun y ↦ ENNReal.ofReal (biswalHypoexponentialPDF lam x y) := by
  have hlaw := hasLaw_weighted_exp_sum (x := x) hindep ha hx
  refine ⟨TauCeti.Probability.hasPDF_of_hasLaw_hypoexponentialMeasure hlaw, ?_⟩
  filter_upwards [TauCeti.Probability.pdf_eq_hypoexponentialPDF_of_hasLaw_hypoexponentialMeasure
    hlaw] with y hy
  rw [hy, TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
    hypoexponentialPDFReal_eq_biswalHypoexponentialPDF hlam hx hdiff y]

end ExponentialDensity

/-! ### 2. Nonlinear Deterministic Robust Counterpart and Theorem 3 (`\label{theorem3}`) -/

section ExponentialTheorem3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-hand side of the nonlinear deterministic constraint (`\eqref{eq18}`--`\eqref{eq19}`) in
Theorem 3 (`\label{theorem3}`). -/
noncomputable def expRobustCounterpartLHS (μ₀ d lam x : ι → ℝ) (τ : ℝ) : ℝ :=
  (∏ i : ι, lam i) *
    ∑ k : ι,
      ((d k * x k) ^ ((Fintype.card ι : ℤ) - 1) *
        (Real.exp (-(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k))) - 1)) /
        (-lam k * ∏ l ∈ Finset.univ.erase k,
          (d k * x k * lam l - d l * x l * lam k))

/-- Definitional unfolding of `expRobustCounterpartLHS`. -/
theorem expRobustCounterpartLHS_def (μ₀ d lam x : ι → ℝ) (τ : ℝ) :
    expRobustCounterpartLHS μ₀ d lam x τ =
      (∏ i : ι, lam i) *
        ∑ k : ι,
          ((d k * x k) ^ ((Fintype.card ι : ℤ) - 1) *
            (Real.exp (-(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k))) - 1)) /
            (-lam k * ∏ l ∈ Finset.univ.erase k,
              (d k * x k * lam l - d l * x l * lam k)) := rfl

/-- Deterministic nonlinear constraint (`\eqref{eq18}`) in Theorem 3:
`expRobustCounterpartLHS \mu^{(0)} d \lambda x \tau ≤ 1 - \beta`. -/
noncomputable def expRobustCounterpartConstraint (μ₀ d lam : ι → ℝ) (τ β : ℝ) (x : ι → ℝ) : Prop :=
  expRobustCounterpartLHS μ₀ d lam x τ ≤ 1 - β

/-- Definitional unfolding of `expRobustCounterpartConstraint`. -/
theorem expRobustCounterpartConstraint_def (μ₀ d lam : ι → ℝ) (τ β : ℝ) (x : ι → ℝ) :
    expRobustCounterpartConstraint μ₀ d lam τ β x ↔
      expRobustCounterpartLHS μ₀ d lam x τ ≤ 1 - β := Iff.rfl

/-- Feasible set of the deterministic nonlinear robust counterpart (`\eqref{eq19}`) in Theorem 3,
incorporating the positivity, distinct-rate, and nonnegative return-gap (`\mu^{(0)} ⬝ᵥ x ≤ \tau`)
domain conditions required by `\eqref{eq17}`--`\eqref{eq18}`. -/
noncomputable def expRobustCounterpartFeasibleSet (μ₀ d lam : ι → ℝ) (τ β : ℝ) : Set (ι → ℝ) :=
  {x | IsProbDist x ∧ (∀ j, 0 < d j * x j) ∧
    (Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0) ∧
    μ₀ ⬝ᵥ x ≤ τ ∧ expRobustCounterpartConstraint μ₀ d lam τ β x}

/-- Definitional unfolding of `expRobustCounterpartFeasibleSet`. -/
theorem expRobustCounterpartFeasibleSet_def (μ₀ d lam : ι → ℝ) (τ β : ℝ) :
    expRobustCounterpartFeasibleSet μ₀ d lam τ β =
      {x | IsProbDist x ∧ (∀ j, 0 < d j * x j) ∧
        (Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0) ∧
        μ₀ ⬝ᵥ x ≤ τ ∧ expRobustCounterpartConstraint μ₀ d lam τ β x} := rfl

/-- Optimality predicate for the deterministic nonlinear robust counterpart (`\eqref{eq19}`). -/
def IsExpRobustCounterpartOptimal (covMat : Matrix ι ι ℝ) (μ₀ d lam : ι → ℝ) (τ β : ℝ)
    (x : ι → ℝ) : Prop :=
  IsMinOn (portfolioHalfVariance covMat) (expRobustCounterpartFeasibleSet μ₀ d lam τ β) x

/-- Definitional unfolding of `IsExpRobustCounterpartOptimal`. -/
theorem isExpRobustCounterpartOptimal_def (covMat : Matrix ι ι ℝ) (μ₀ d lam : ι → ℝ) (τ β : ℝ)
    (x : ι → ℝ) :
    IsExpRobustCounterpartOptimal covMat μ₀ d lam τ β x ↔
      IsMinOn (portfolioHalfVariance covMat) (expRobustCounterpartFeasibleSet μ₀ d lam τ β) x :=
  Iff.rfl

/-- Closed-form hypoexponential CDF identity (`\eqref{eq17}`--`\eqref{eq18}`): when `0 < \lambda_j`,
`0 < d_j x_j`, effective rates are pairwise distinct, and `\mu^{(0)} ⬝ᵥ x ≤ \tau`, the CDF of
`hypoexponentialMeasure (fun j ↦ lam j / (d j * x j))` at `z = \tau - \mu^{(0)} ⬝ᵥ x` equals
`expRobustCounterpartLHS \mu^{(0)} d \lambda x \tau`. -/
theorem cdf_weighted_exp_sum_eq_expRobustCounterpartLHS [Nonempty ι] {μ₀ d lam x : ι → ℝ}
    {τ : ℝ} (hlam : ∀ j, 0 < lam j) (hw : ∀ j, 0 < d j * x j)
    (hdiff : Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0)
    (hgap : μ₀ ⬝ᵥ x ≤ τ) :
    ProbabilityTheory.cdf
        (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ lam j / (d j * x j)))
        (τ - μ₀ ⬝ᵥ x) =
      expRobustCounterpartLHS μ₀ d lam x τ := by
  let w : ι → ℝ := fun j ↦ d j * x j
  let r : ι → ℝ := fun j ↦ lam j / w j
  let z : ℝ := τ - μ₀ ⬝ᵥ x
  have hr : ∀ j, 0 < r j := fun j ↦ div_pos (hlam j) (hw j)
  have hinj : Function.Injective r :=
    injective_div_of_pairwise_sub_mul_ne_zero (fun j ↦ (hw j).ne') hdiff
  have hz : 0 ≤ z := sub_nonneg.mpr hgap
  have hcdf_z := TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hr hinj hz
  have hcdf_0 := TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hr hinj le_rfl
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hr le_rfl] at hcdf_0
  have hsum_one : ∑ k : ι, ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) = 1 := by
    have h0 : 1 - ∑ k : ι, Real.exp (-(r k * 0)) *
        ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) = 0 := hcdf_0.symm
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h0
    linarith
  rw [hcdf_z, ← hsum_one, ← Finset.sum_sub_distrib, expRobustCounterpartLHS_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod_k := prod_div_sub_rate_eq hw hdiff k
  have hlam_k : lam k ≠ 0 := (hlam k).ne'
  have hwk_ne : w k ≠ 0 := (hw k).ne'
  have hden_ne : (∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    exact hdiff (Finset.ne_of_mem_erase hl).symm
  have hprod_simp : ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) =
      ((∏ j : ι, lam j) * w k ^ ((Fintype.card ι : ℤ) - 1)) /
        (lam k * ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k)) := by
    have hmul : (lam k / w k) * ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) =
        ((∏ j : ι, lam j) * w k ^ ((Fintype.card ι : ℤ) - 2)) /
          ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k) := hprod_k
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
    have hzpow1 : w k * w k ^ ((Fintype.card ι : ℤ) - 2) =
        w k ^ ((Fintype.card ι : ℤ) - 1) := by
      have h1 : w k ^ (1 : ℤ) * w k ^ ((Fintype.card ι : ℤ) - 2) =
          w k ^ ((Fintype.card ι : ℤ) - 1) := by
        rw [← zpow_add₀ hwk_ne]
        congr 1
        omega
      simpa only [zpow_one] using h1
    calc ∏ l ∈ Finset.univ.erase k, r l / (r l - r k)
        = (w k / lam k) * ((lam k / w k) * ∏ l ∈ Finset.univ.erase k, r l / (r l - r k)) := by
          field_simp
      _ = (w k / lam k) * (((∏ j : ι, lam j) * w k ^ ((Fintype.card ι : ℤ) - 2)) /
            ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k)) := by rw [hmul]
      _ = ((∏ j : ι, lam j) * (w k * w k ^ ((Fintype.card ι : ℤ) - 2))) /
            (lam k * ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k)) := by ring
      _ = ((∏ j : ι, lam j) * w k ^ ((Fintype.card ι : ℤ) - 1)) /
            (lam k * ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k)) := by rw [hzpow1]
  have hexp_eq : -(r k * z) = -(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k)) := by
    dsimp [r, w, z]; ring
  calc ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) -
          Real.exp (-(r k * z)) * ∏ l ∈ Finset.univ.erase k, r l / (r l - r k)
      = (1 - Real.exp (-(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k)))) *
          ∏ l ∈ Finset.univ.erase k, r l / (r l - r k) := by rw [hexp_eq]; ring
    _ = (1 - Real.exp (-(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k)))) *
          (((∏ j : ι, lam j) * w k ^ ((Fintype.card ι : ℤ) - 1)) /
            (lam k * ∏ l ∈ Finset.univ.erase k, (w k * lam l - w l * lam k))) := by
        rw [hprod_simp]
    _ = (∏ j : ι, lam j) *
          (((d k * x k) ^ ((Fintype.card ι : ℤ) - 1) *
            (Real.exp (-(lam k * (τ - μ₀ ⬝ᵥ x) / (d k * x k))) - 1)) /
            (-lam k * ∏ l ∈ Finset.univ.erase k,
              (d k * x k * lam l - d l * x l * lam k))) := by
        dsimp [w]; field_simp; ring

/-- General piecewise deterministic equivalence for exponential perturbations across all `\tau ∈ ℝ`:
the chance constraint `P.real {\omega | \tau ≤ [\mu(\zeta(\omega))]ᵀ x} ≥ \beta` holds iff
`(if \mu^{(0)} ⬝ᵥ x ≤ \tau then expRobustCounterpartLHS \mu^{(0)} d \lambda x \tau else 0)`
is at most `1 - \beta`.
-/
theorem expChanceConstraint_iff_nonlinear_piecewise [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ₀ d lam : ι → ℝ} {ζ : ι → Ω → ℝ} {τ β : ℝ}
    (hindep : iIndepFun ζ P) (ha : ∀ j, HasLaw (ζ j) (expMeasure (lam j)) P)
    (hlam : ∀ j, 0 < lam j) (x : ι → ℝ) (hw : ∀ j, 0 < d j * x j)
    (hdiff : Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0) :
    β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} ↔
      (if μ₀ ⬝ᵥ x ≤ τ then expRobustCounterpartLHS μ₀ d lam x τ else 0) ≤ 1 - β := by
  let w : ι → ℝ := fun j ↦ d j * x j
  let r : ι → ℝ := fun j ↦ lam j / w j
  let Y : Ω → ℝ := fun ω ↦ ∑ j : ι, ζ j ω * w j
  let z : ℝ := τ - μ₀ ⬝ᵥ x
  have hr : ∀ j, 0 < r j := fun j ↦ div_pos (hlam j) (hw j)
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hY_law : HasLaw Y (TauCeti.Probability.hypoexponentialMeasure r) P :=
    hasLaw_weighted_exp_sum (x := w) hindep ha hw
  have hset : {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} =
      {ω | z ≤ Y ω} := by
    ext ω
    have hsum_comm : ∑ j : ι, (d j * x j) * ζ j ω = Y ω :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp only [mem_ofPred_eq, uncertainPortfolioReturn_diag_dotProduct, hsum_comm, z]
    constructor <;> intro h <;> linarith
  have hprob_eq :
      P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} =
        (TauCeti.Probability.hypoexponentialMeasure r).real (Ici z) := by
    rw [hset, hY_law.measureReal_eq measurableSet_Ici]
    rfl
  have hnull : NullSingletonClass (TauCeti.Probability.hypoexponentialMeasure r) := by
    rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity r]
    infer_instance
  have hIic : (TauCeti.Probability.hypoexponentialMeasure r).real (Iio z) =
      ProbabilityTheory.cdf (TauCeti.Probability.hypoexponentialMeasure r) z := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, ← Iio_union_right,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl z))
        (measurableSet_singleton z), measure_singleton, add_zero]
  have htail : (TauCeti.Probability.hypoexponentialMeasure r).real (Ici z) =
      1 - ProbabilityTheory.cdf (TauCeti.Probability.hypoexponentialMeasure r) z := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, hIic]
  rw [hprob_eq, htail]
  by_cases hgap : μ₀ ⬝ᵥ x ≤ τ
  · rw [ite_eq_left hgap, cdf_weighted_exp_sum_eq_expRobustCounterpartLHS hlam hw hdiff hgap]
    constructor <;> intro h <;> linarith
  · rw [ite_eq_right hgap,
      TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hr (by dsimp [z]; linarith)]
    constructor <;> intro h <;> linarith

/-- **Theorem 3 (`\label{theorem3}`, constraint equivalence, `\eqref{eq18}`)**: when
`\mu^{(0)} ⬝ᵥ x ≤ \tau`, `0 < \lambda_j`, `0 < d_j x_j`, and effective rates are pairwise distinct,
the exponential chance constraint `P.real {\omega | \tau ≤ [\mu(\zeta(\omega))]ᵀ x} ≥ \beta` is
equivalent to `expRobustCounterpartConstraint \mu^{(0)} d \lambda x \tau \beta`. -/
theorem expChanceConstraint_iff_nonlinear [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ₀ d lam : ι → ℝ} {ζ : ι → Ω → ℝ} {τ β : ℝ}
    (hindep : iIndepFun ζ P) (ha : ∀ j, HasLaw (ζ j) (expMeasure (lam j)) P)
    (hlam : ∀ j, 0 < lam j) (x : ι → ℝ) (hw : ∀ j, 0 < d j * x j)
    (hdiff : Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0)
    (hgap : μ₀ ⬝ᵥ x ≤ τ) :
    β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} ↔
      expRobustCounterpartConstraint μ₀ d lam τ β x := by
  rw [expChanceConstraint_iff_nonlinear_piecewise hindep ha hlam x hw hdiff, ite_eq_left hgap,
    expRobustCounterpartConstraint_def]

/-- **Theorem 3 (`\label{theorem3}`, feasible-set membership equivalence)**: on the positive,
distinct-rate, nonnegative-return-gap domain, membership in `expRobustCounterpartFeasibleSet`
(`eqref{eq19}`) is equivalent to membership in `chancePortfolioFeasibleSet` (`\eqref{eq4}`). -/
theorem expRobustCounterpart_feasible_iff_chancePortfolio [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ₀ d lam : ι → ℝ} {ζ : ι → Ω → ℝ} {τ β : ℝ}
    (hindep : iIndepFun ζ P) (ha : ∀ j, HasLaw (ζ j) (expMeasure (lam j)) P)
    (hlam : ∀ j, 0 < lam j) {x : ι → ℝ} (hw : ∀ j, 0 < d j * x j)
    (hdiff : Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0)
    (hgap : μ₀ ⬝ᵥ x ≤ τ) :
    x ∈ expRobustCounterpartFeasibleSet μ₀ d lam τ β ↔
      x ∈ chancePortfolioFeasibleSet P μ₀ (diagShiftVec d) ζ τ β := by
  simp only [expRobustCounterpartFeasibleSet_def, mem_ofPred_eq,
    mem_chancePortfolioFeasibleSet_iff, hw, hdiff, hgap, forall_const, true_and]
  exact and_congr_right fun _ ↦
    (expChanceConstraint_iff_nonlinear hindep ha hlam x hw hdiff hgap).symm

/-- **Theorem 3 (`\label{theorem3}`, optimality equivalence, `\eqref{eq19}`)**: if a candidate
portfolio `x` satisfies the positivity, distinct-rate, and `\mu^{(0)} ⬝ᵥ x ≤ \tau` regime
hypotheses and all chance-feasible portfolios lie in that regime, then `x` is optimal for the
deterministic nonlinear problem (`\eqref{eq19}`) if and only if `x` is optimal for the
chance-constrained portfolio problem (`\eqref{eq4}`). -/
theorem isExpRobustCounterpartOptimal_iff_isChancePortfolioOptimal [Nonempty ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (covMat : Matrix ι ι ℝ) {μ₀ d lam : ι → ℝ}
    {ζ : ι → Ω → ℝ} {τ β : ℝ} (hindep : iIndepFun ζ P)
    (ha : ∀ j, HasLaw (ζ j) (expMeasure (lam j)) P) (hlam : ∀ j, 0 < lam j)
    (hreg : ∀ y ∈ chancePortfolioFeasibleSet P μ₀ (diagShiftVec d) ζ τ β,
      (∀ j, 0 < d j * y j) ∧ (Pairwise fun k l ↦ d k * y k * lam l - d l * y l * lam k ≠ 0) ∧
        μ₀ ⬝ᵥ y ≤ τ)
    (x : ι → ℝ) :
    IsExpRobustCounterpartOptimal covMat μ₀ d lam τ β x ↔
      IsChancePortfolioOptimal P covMat μ₀ (diagShiftVec d) ζ τ β x := by
  have hset : expRobustCounterpartFeasibleSet μ₀ d lam τ β =
      chancePortfolioFeasibleSet P μ₀ (diagShiftVec d) ζ τ β := by
    ext y
    constructor
    · intro hy
      exact (expRobustCounterpart_feasible_iff_chancePortfolio hindep ha hlam hy.2.1 hy.2.2.1
        hy.2.2.2.1).mp hy
    · intro hy
      obtain ⟨hw, hdiff, hgap⟩ := hreg y hy
      exact (expRobustCounterpart_feasible_iff_chancePortfolio hindep ha hlam hw hdiff hgap).mpr hy
  rw [isExpRobustCounterpartOptimal_def, isChancePortfolioOptimal_def, hset]

/-! ### 3. Counterexample for Negative Return Gap (`\tau < \mu^{(0)} ⬝ᵥ x`) -/

/-- Explicit `Fin 2` counterexample demonstrating that `\eqref{eq18}` (Theorem 3, line 549) can fail
when `\tau < \mu^{(0)} ⬝ᵥ x`: with `\mu^{(0)} = (10, 10)`, `d = (2, 1)`, `\lambda = (1, 1)`,
`x = (1 / 2, 1 / 2)`, `\tau = 8`, and `\beta = 19 / 20`, all standing assumptions, positive
weights, and distinct effective rates (`1 ≠ 2`) hold, and the chance constraint holds with
probability `1 ≥ \beta`, yet `expRobustCounterpartLHS = (exp 2 - 1)^2 > 1 - \beta = 1 / 20`. -/
theorem expRobustCounterpartLHS_counterexample_of_neg_gap :
    let μ₀ : Fin 2 → ℝ := ![10, 10]
    let d : Fin 2 → ℝ := ![2, 1]
    let lam : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let τ : ℝ := 8
    let β : ℝ := 19 / 20
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun j ↦ expMeasure (lam j)
    let ζ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
    IsProbDist x ∧
      (∀ j, 0 < d j * x j) ∧
      (Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0) ∧
      β ∈ Ioo (0 : ℝ) 1 ∧
      β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} ∧
      expRobustCounterpartLHS μ₀ d lam x τ = (Real.exp 2 - 1) ^ 2 ∧
      1 - β < expRobustCounterpartLHS μ₀ d lam x τ := by
  intro μ₀ d lam x τ β P ζ
  have hlam : ∀ j, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have _ : ∀ j, IsProbabilityMeasure (expMeasure (lam j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hlam j)
  have _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hindep : iIndepFun ζ P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have ha : ∀ j, HasLaw (ζ j) (expMeasure (lam j)) P :=
    fun j ↦ (measurePreserving_eval (fun i ↦ expMeasure (lam i)) j).hasLaw
  have hw : ∀ j, 0 < d j * x j := fun j ↦ by fin_cases j <;> norm_num [d, x]
  have hdiff : Pairwise fun k l ↦ d k * x k * lam l - d l * x l * lam k ≠ 0 := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [d, x, lam] <;> norm_num
  have hprob : IsProbDist x := by
    rw [isProbDist_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [x], by rw [Fin.sum_univ_two]; norm_num [x]⟩
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hchance :
      β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} := by
    rw [expChanceConstraint_iff_nonlinear_piecewise hindep ha hlam x hw hdiff]
    have hnot : ¬ μ₀ ⬝ᵥ x ≤ τ := by
      simp only [dotProduct, Fin.sum_univ_two, μ₀, x, τ, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [ite_eq_right hnot]
    norm_num [β]
  have hlhs : expRobustCounterpartLHS μ₀ d lam x τ = (Real.exp 2 - 1) ^ 2 := by
    rw [expRobustCounterpartLHS_def, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, μ₀, d, lam, x, τ]
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin, Nat.cast_ofNat]
    have hexp4 : Real.exp 4 = (Real.exp 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    norm_num
    rw [hexp4]
    ring
  have hgt : 1 - β < expRobustCounterpartLHS μ₀ d lam x τ := by
    rw [hlhs]
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have he4 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    dsimp [β]
    nlinarith
  exact ⟨hprob, hw, hdiff, hβ, hchance, hlhs, hgt⟩

end ExponentialTheorem3

end Papers.arxiv_2311_04577
