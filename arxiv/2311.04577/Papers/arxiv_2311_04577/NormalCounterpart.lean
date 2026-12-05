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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Deterministic Robust Counterpart under Normally Distributed Perturbations

Formalization of Subsection 3.1 of Swain and Ojha (`arXiv:2311.04577v1`):
1. **Moment-generating function and Gaussian distribution of the linear perturbation sum**
   (Lemma 1, `\label{lemma1}`, `\eqref{eq8}`--`\eqref{eq10}`): for independent normal
   perturbations `\zeta_j \sim \mathcal{N}(m_j, s_j^2)`, the weighted sum
   `Y = ∑_j (\mu_j^{(j)} x_j) \zeta_j` has MGF
   `exp (m z + (1 / 2) s^2 z^2)` and follows `\mathcal{N}(m, s^2)` with mean
   `m = ∑_j \mu_j^{(j)} x_j m_j` and standard deviation `s = √(∑_j (s_j \mu_j^{(j)} x_j)^2)`.
2. **Error-function and inverse-error-function deterministic SOCP reformulation**
   (Theorem 1, `\label{theorem1}`, `\eqref{eq11}`--`\eqref{eq16}`): for `\beta ∈ (0, 1)`, the
   chance constraint `P.real {[\mu(\zeta)]ᵀ x ≥ \tau} ≥ \beta` is equivalent to the second-order
   cone constraint
   `∑_j \mu_j^{(0)} x_j + ∑_j \mu_j^{(j)} x_j m_j + √2 * erfInv (1 - 2\beta) * s ≥ \tau`,
   holding both for positive variance `s > 0` and on the degenerate Dirac boundary `s = 0`.
3. **Zero-mean median reduction to the nominal Markowitz problem** (Corollary 1,
   `\eqref{eq16a}`--`\eqref{eq16b}`): when `m_j = 0` for all `j` and `\beta = 1 / 2`,
   `erfInv (1 - 2\beta) = erfInv 0 = 0`, so the deterministic SOCP coincides identically with the
   nominal portfolio problem `\eqref{eq3a}`.

## Main declarations

* `Papers.«arxiv-2311.04577».normalPerturbationMean`,
  `Papers.«arxiv-2311.04577».normalPerturbationVar`,
  `Papers.«arxiv-2311.04577».normalPerturbationStd`.
* `Papers.«arxiv-2311.04577».mgf_weighted_normal_sum`,
  `Papers.«arxiv-2311.04577».hasLaw_weighted_normal_sum` (Lemma 1, `\label{lemma1}`).
* `Papers.«arxiv-2311.04577».normalSOCPConstraint`,
  `Papers.«arxiv-2311.04577».normalRobustCounterpartFeasibleSet`,
  `Papers.«arxiv-2311.04577».IsNormalRobustCounterpartOptimal`.
* `Papers.«arxiv-2311.04577».normalChanceConstraint_iff_socp`,
  `Papers.«arxiv-2311.04577».normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet`,
  `Papers.«arxiv-2311.04577».isNormalRobustCounterpartOptimal_iff_isChancePortfolioOptimal`
  (Theorem 1, `\label{theorem1}`).
* `Papers.«arxiv-2311.04577».normalSOCPConstraint_zero_mean_half_iff`,
  `Papers.«arxiv-2311.04577».normalRobustCounterpartFeasibleSet_zero_mean_half`,
  `Papers.«arxiv-2311.04577».isNormalRobustCounterpartOptimal_iff_nominal_of_zero_mean_half`
  (Corollary 1).

## Source correspondence

Compiled source `template.tex` (`arXiv:2311.04577v1`), Section
`\ref{sec3}`, Subsection 3.1 (lines 325--478):
* Lemma `\ref{lemma1}` (`\eqref{eq8}`--`\eqref{eq10}`, lines 339--372): `normalPerturbationMean`,
  `normalPerturbationVar`, `normalPerturbationStd`, `mgf_weighted_normal_sum`,
  `hasLaw_weighted_normal_sum`, `integral_weighted_normal_sum`, `variance_weighted_normal_sum`.
* Theorem `\ref{theorem1}` (`\eqref{eq11}`--`\eqref{eq16}`, lines 390--448): `normalSOCPConstraint`,
  `normalRobustCounterpartFeasibleSet`, `IsNormalRobustCounterpartOptimal`,
  `normalChanceConstraint_iff_socp`,
  `normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet`,
  `isNormalRobustCounterpartOptimal_iff_isChancePortfolioOptimal`.
* Corollary 1 (`\eqref{eq16a}`--`\eqref{eq16b}`, lines 449--478):
  `normalSOCPConstraint_zero_mean_half_iff`, `normalRobustCounterpartFeasibleSet_zero_mean_half`,
  `isNormalRobustCounterpartOptimal_iff_nominal_of_zero_mean_half`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2311_04577

/-! ### 1. Mean, Variance, MGF, and Gaussian Law of Weighted Normal Sums (Lemma 1) -/

section NormalSum

variable {ι : Type*} [Fintype ι]

/-- Mean `m = ∑_{j ∈ ι} (d_j x_j) m_j` of the weighted perturbation sum
`Y = ∑_{j ∈ ι} (d_j x_j) \zeta_j` (`\eqref{eq10}`). -/
def normalPerturbationMean (d m x : ι → ℝ) : ℝ :=
  ∑ j : ι, (d j * x j) * m j

/-- Definitional unfolding of `normalPerturbationMean`. -/
theorem normalPerturbationMean_def (d m x : ι → ℝ) :
    normalPerturbationMean d m x = ∑ j : ι, (d j * x j) * m j := rfl

/-- Nonnegative variance `v = ∑_{j ∈ ι} (s_j d_j x_j)^2` of the weighted perturbation sum
`Y = ∑_{j ∈ ι} (d_j x_j) \zeta_j` (`\eqref{eq10}`). -/
noncomputable def normalPerturbationVar (d s x : ι → ℝ) : ℝ≥0 :=
  ⟨∑ j : ι, (s j * d j * x j) ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- Definitional unfolding of `normalPerturbationVar`. -/
theorem normalPerturbationVar_def (d s x : ι → ℝ) :
    (normalPerturbationVar d s x : ℝ) = ∑ j : ι, (s j * d j * x j) ^ 2 := rfl

/-- Standard deviation `s = √(∑_{j ∈ ι} (s_j d_j x_j)^2)` of the weighted perturbation sum
`Y = ∑_{j ∈ ι} (d_j x_j) \zeta_j` (`\eqref{eq10}`). -/
noncomputable def normalPerturbationStd (d s x : ι → ℝ) : ℝ :=
  √(∑ j : ι, (s j * d j * x j) ^ 2)

/-- Definitional unfolding of `normalPerturbationStd`. -/
theorem normalPerturbationStd_def (d s x : ι → ℝ) :
    normalPerturbationStd d s x = √(∑ j : ι, (s j * d j * x j) ^ 2) := rfl

/-- Nonnegativity of `normalPerturbationStd`. -/
theorem normalPerturbationStd_nonneg (d s x : ι → ℝ) :
    0 ≤ normalPerturbationStd d s x :=
  Real.sqrt_nonneg _

/-- Identity `(normalPerturbationStd d s x)^2 = normalPerturbationVar d s x`. -/
theorem normalPerturbationStd_sq (d s x : ι → ℝ) :
    normalPerturbationStd d s x ^ 2 = normalPerturbationVar d s x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equivalence `normalPerturbationVar d s x = 0 ↔ normalPerturbationStd d s x = 0`. -/
theorem normalPerturbationVar_eq_zero_iff_std_eq_zero (d s x : ι → ℝ) :
    normalPerturbationVar d s x = 0 ↔ normalPerturbationStd d s x = 0 := by
  rw [← NNReal.coe_inj, NNReal.coe_zero, normalPerturbationVar_def, normalPerturbationStd_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Moment-generating function of `Y = ∑_j (d_j x_j) \zeta_j` for independent Gaussian variables
`\zeta_j \sim \mathcal{N}(m_j, s_j^2)` (`\eqref{eq8}`--`\eqref{eq9}`, proof of Lemma 1). -/
theorem mgf_weighted_normal_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m s x : ι → ℝ} {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P) (z : ℝ) :
    mgf (fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω) P z =
      Real.exp (normalPerturbationMean d m x * z +
        (normalPerturbationVar d s x : ℝ) * z ^ 2 / 2) := by
  have hindep_scaled : iIndepFun (fun j ω ↦ (d j * x j) * ζ j ω) P :=
    hindep.comp (fun j u ↦ (d j * x j) * u) (fun j ↦ measurable_const_mul _)
  have hae : ∀ j, AEMeasurable (fun ω ↦ (d j * x j) * ζ j ω) P :=
    fun j ↦ (hζ j).aemeasurable.const_mul _
  have hsum_fn : (fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω) =
      ∑ j : ι, fun ω ↦ (d j * x j) * ζ j ω := by
    ext ω; simp
  rw [hsum_fn, hindep_scaled.mgf_sum₀ hae Finset.univ]
  have hterm : ∀ j : ι,
      mgf (fun ω ↦ (d j * x j) * ζ j ω) P z =
        Real.exp (((d j * x j) * m j) * z + (s j * d j * x j) ^ 2 * z ^ 2 / 2) := by
    intro j
    rw [mgf_const_mul, mgf_gaussianReal (hζ j) (d j * x j * z)]
    congr 1
    change m j * (d j * x j * z) + s j ^ 2 * (d j * x j * z) ^ 2 / 2 = _
    ring
  simp_rw [hterm, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    normalPerturbationMean_def, normalPerturbationVar_def]
  congr 1
  rw [← Finset.sum_mul]

/-- **Lemma 1 (`\label{lemma1}`, `\eqref{eq10}`)**: if `\zeta_j` (`j ∈ ι`) are independent normal
random variables with means `m_j` and standard deviations `s_j`, then
`Y = ∑_{j ∈ ι} (d_j x_j) \zeta_j` has Gaussian law
`gaussianReal (normalPerturbationMean d m x) (normalPerturbationVar d s x)`. -/
theorem hasLaw_weighted_normal_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m s x : ι → ℝ} {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P) :
    HasLaw (fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω)
      (gaussianReal (normalPerturbationMean d m x) (normalPerturbationVar d s x)) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun j ω ↦ (d j * x j) * ζ j ω
  let v : ι → ℝ≥0 := fun j ↦ ⟨(s j * d j * x j) ^ 2, sq_nonneg _⟩
  have hindep_scaled : iIndepFun Y P :=
    hindep.comp (fun j u ↦ (d j * x j) * u) (fun j ↦ measurable_const_mul _)
  have hscaled_law : ∀ j : ι, HasLaw (Y j) (gaussianReal ((d j * x j) * m j) (v j)) P := by
    intro j
    convert gaussianReal_const_mul (hζ j) (d j * x j) using 2
    ext
    change (s j * d j * x j) ^ 2 = (d j * x j) ^ 2 * s j ^ 2
    ring
  have key : ∀ t : Finset ι,
      HasLaw (∑ j ∈ t, Y j) (gaussianReal (∑ j ∈ t, (d j * x j) * m j) (∑ j ∈ t, v j)) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert j t hj ih =>
        have hind : IndepFun (∑ k ∈ t, Y k) (Y j) P :=
          hindep_scaled.indepFun_finsetSum_of_notMem₀ (fun k ↦ (hscaled_law k).aemeasurable) hj
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, add_comm (Y j)]
        refine ⟨(ih.aemeasurable.add (hscaled_law j).aemeasurable), ?_⟩
        rw [gaussianReal_add_gaussianReal_of_indepFun hind ih (hscaled_law j),
          add_comm (∑ k ∈ t, _), add_comm (∑ k ∈ t, v k)]
  have hv_eq : ∑ j : ι, v j = normalPerturbationVar d s x := by
    ext
    rw [NNReal.coe_sum]
    rfl
  have hfun : (fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω) = ∑ j : ι, Y j := by
    ext ω; simp [Y]
  rw [hfun, ← hv_eq]
  exact key Finset.univ

/-- Expectation of `Y = ∑_j (d_j x_j) \zeta_j` equals `normalPerturbationMean d m x`. -/
theorem integral_weighted_normal_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m s x : ι → ℝ} {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P) :
    ∫ ω, ∑ j : ι, (d j * x j) * ζ j ω ∂P = normalPerturbationMean d m x := by
  have hlaw := hasLaw_weighted_normal_sum (d := d) (x := x) hindep hζ
  rw [hlaw.integral_eq, integral_id_gaussianReal]

/-- Variance of `Y = ∑_j (d_j x_j) \zeta_j` equals `(normalPerturbationStd d s x)^2`. -/
theorem variance_weighted_normal_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m s x : ι → ℝ} {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P) :
    Var[fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω; P] = normalPerturbationStd d s x ^ 2 := by
  have hlaw := hasLaw_weighted_normal_sum (d := d) (x := x) hindep hζ
  rw [hlaw.variance_eq, variance_id_gaussianReal, normalPerturbationStd_sq]

end NormalSum

/-! ### 2. SOCP Robust Counterpart and Theorem 1 (`\label{theorem1}`) -/

section NormalTheorem1

variable {ι : Type*} [Fintype ι]

/-- Deterministic second-order cone constraint (`\eqref{eq15}`--`\eqref{eq16}`):
`∑_j \mu_j^{(0)} x_j + ∑_j d_j x_j m_j + √2 * erfInv (1 - 2\beta) * √(∑_j (s_j d_j x_j)^2) ≥ \tau`.
-/
noncomputable def normalSOCPConstraint (μ₀ d m s : ι → ℝ) (τ β : ℝ) (x : ι → ℝ) : Prop :=
  τ ≤ μ₀ ⬝ᵥ x + normalPerturbationMean d m x +
    √2 * Real.erfInv (1 - 2 * β) * normalPerturbationStd d s x

/-- Definitional unfolding of `normalSOCPConstraint`. -/
theorem normalSOCPConstraint_def (μ₀ d m s : ι → ℝ) (τ β : ℝ) (x : ι → ℝ) :
    normalSOCPConstraint μ₀ d m s τ β x ↔
      τ ≤ μ₀ ⬝ᵥ x + normalPerturbationMean d m x +
        √2 * Real.erfInv (1 - 2 * β) * normalPerturbationStd d s x := Iff.rfl

/-- Feasible set of the deterministic SOCP robust counterpart (`\eqref{eq16}`). -/
noncomputable def normalRobustCounterpartFeasibleSet (μ₀ d m s : ι → ℝ) (τ β : ℝ) :
    Set (ι → ℝ) :=
  {x | IsProbDist x ∧ normalSOCPConstraint μ₀ d m s τ β x}

/-- Definitional unfolding of `normalRobustCounterpartFeasibleSet`. -/
theorem normalRobustCounterpartFeasibleSet_def (μ₀ d m s : ι → ℝ) (τ β : ℝ) :
    normalRobustCounterpartFeasibleSet μ₀ d m s τ β =
      {x | IsProbDist x ∧ normalSOCPConstraint μ₀ d m s τ β x} := rfl

/-- Membership characterization for `normalRobustCounterpartFeasibleSet`. -/
@[simp, grind =]
theorem mem_normalRobustCounterpartFeasibleSet_iff {μ₀ d m s : ι → ℝ} {τ β : ℝ} {x : ι → ℝ} :
    x ∈ normalRobustCounterpartFeasibleSet μ₀ d m s τ β ↔
      IsProbDist x ∧ normalSOCPConstraint μ₀ d m s τ β x := Iff.rfl

/-- Optimality predicate for the deterministic SOCP robust counterpart (`\eqref{eq16}`). -/
def IsNormalRobustCounterpartOptimal (covMat : Matrix ι ι ℝ) (μ₀ d m s : ι → ℝ) (τ β : ℝ)
    (x : ι → ℝ) : Prop :=
  IsMinOn (portfolioHalfVariance covMat) (normalRobustCounterpartFeasibleSet μ₀ d m s τ β) x

/-- Definitional unfolding of `IsNormalRobustCounterpartOptimal`. -/
theorem isNormalRobustCounterpartOptimal_def (covMat : Matrix ι ι ℝ) (μ₀ d m s : ι → ℝ) (τ β : ℝ)
    (x : ι → ℝ) :
    IsNormalRobustCounterpartOptimal covMat μ₀ d m s τ β x ↔
      IsMinOn (portfolioHalfVariance covMat) (normalRobustCounterpartFeasibleSet μ₀ d m s τ β) x :=
  Iff.rfl

/-- Exact equivalence (`\eqref{eq11}`--`\eqref{eq15}`) between the normal chance constraint
`P.real {\omega | \tau ≤ [\mu(\zeta(\omega))]ᵀ x} ≥ \beta` and `normalSOCPConstraint` for every
`\beta ∈ (0, 1)`, covering both positive variance and the degenerate zero-variance boundary. -/
theorem normalChanceConstraint_iff_socp [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ₀ d m s : ι → ℝ} {ζ : ι → Ω → ℝ} {τ β : ℝ}
    (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (x : ι → ℝ) :
    β ≤ P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} ↔
      normalSOCPConstraint μ₀ d m s τ β x := by
  let Y : Ω → ℝ := fun ω ↦ ∑ j : ι, (d j * x j) * ζ j ω
  let mTot : ℝ := normalPerturbationMean d m x
  let vTot : ℝ≥0 := normalPerturbationVar d s x
  let sTot : ℝ := normalPerturbationStd d s x
  let z : ℝ := τ - μ₀ ⬝ᵥ x
  have hY_law : HasLaw Y (gaussianReal mTot vTot) P :=
    hasLaw_weighted_normal_sum (d := d) (x := x) hindep hζ
  have hset : {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} =
      {ω | z ≤ Y ω} := by
    ext ω
    simp only [mem_ofPred_eq, uncertainPortfolioReturn_diag_dotProduct, Y, z]
    constructor <;> intro h <;> linarith
  have hprob_eq :
      P.real {ω | τ ≤ uncertainPortfolioReturn μ₀ (diagShiftVec d) (fun j ↦ ζ j ω) ⬝ᵥ x} =
        (gaussianReal mTot vTot).real (Ici z) := by
    rw [hset, hY_law.measureReal_eq measurableSet_Ici]
    rfl
  rw [hprob_eq, normalSOCPConstraint_def]
  by_cases hv : vTot = 0
  · have hs0 : normalPerturbationStd d s x = 0 :=
      (normalPerturbationVar_eq_zero_iff_std_eq_zero d s x).mp hv
    rw [hv, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, hs0]
    simp only [mul_zero, add_zero]
    by_cases hzm : z ≤ mTot
    · simp only [mem_Ici, hzm, indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
      have hge : τ ≤ μ₀ ⬝ᵥ x + mTot := by dsimp [z] at hzm; linarith
      exact iff_of_true hβ.2.le hge
    · simp only [mem_Ici, hzm, not_false_eq_true, indicator_of_notMem, ENNReal.toReal_zero]
      have hnge : ¬ τ ≤ μ₀ ⬝ᵥ x + mTot := by dsimp [z] at hzm; linarith
      exact iff_of_false (not_le.mpr hβ.1) hnge
  · have hv_pos : 0 < (vTot : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hs_pos : 0 < sTot := Real.sqrt_pos.mpr hv_pos
    have hsqrt : √(2 * (vTot : ℝ)) = √2 * sTot := by
      rw [Real.sqrt_mul zero_le_two]
      rfl
    have hnull := nullSingletonClass_gaussianReal (μ := mTot) hv
    have hIic : (gaussianReal mTot vTot).real (Iio z) = cdf (gaussianReal mTot vTot) z := by
      rw [cdf_eq_real, measureReal_def, measureReal_def, ← Iio_union_right,
        measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl z))
          (measurableSet_singleton z), measure_singleton, add_zero]
    have htail : (gaussianReal mTot vTot).real (Ici z) =
        1 - (1 + TauCeti.Real.erf ((z - mTot) / (√2 * sTot))) / 2 := by
      rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, hIic,
        TauCeti.Probability.cdf_gaussianReal_eq mTot hv z, hsqrt]
    have hy : 1 - 2 * β ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
    have hmul : Real.erfInv (1 - 2 * β) * (√2 * sTot) = √2 * Real.erfInv (1 - 2 * β) * sTot := by
      ring
    rw [htail]
    calc β ≤ 1 - (1 + TauCeti.Real.erf ((z - mTot) / (√2 * sTot))) / 2
        ↔ TauCeti.Real.erf ((z - mTot) / (√2 * sTot)) ≤ 1 - 2 * β := by
          constructor <;> intro h <;> linarith
      _ ↔ (z - mTot) / (√2 * sTot) ≤ Real.erfInv (1 - 2 * β) :=
          (Real.le_erfInv_iff hy).symm
      _ ↔ z - mTot ≤ Real.erfInv (1 - 2 * β) * (√2 * sTot) :=
          div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs_pos)
      _ ↔ τ ≤ μ₀ ⬝ᵥ x + mTot + √2 * Real.erfInv (1 - 2 * β) * sTot := by
          dsimp [z]; rw [hmul]; constructor <;> intro h <;> linarith

/-- **Theorem 1 (`\label{theorem1}`, feasible-set equivalence)**: under independent Gaussian
perturbations `\zeta_j \sim \mathcal{N}(m_j, s_j^2)` and `\beta ∈ (0, 1)`, the feasible set of
the chance-constrained portfolio problem (`\eqref{eq4}`) equals the feasible set of the
deterministic SOCP (`\eqref{eq16}`). -/
theorem normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ₀ d m s : ι → ℝ} {ζ : ι → Ω → ℝ}
    {τ β : ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P)
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    normalRobustCounterpartFeasibleSet μ₀ d m s τ β =
      chancePortfolioFeasibleSet P μ₀ (diagShiftVec d) ζ τ β := by
  ext x
  simp only [mem_normalRobustCounterpartFeasibleSet_iff, mem_chancePortfolioFeasibleSet_iff]
  exact and_congr_right fun _ ↦ (normalChanceConstraint_iff_socp hindep hζ hβ x).symm

/-- **Theorem 1 (`\label{theorem1}`, optimality equivalence)**: under independent Gaussian
perturbations `\zeta_j \sim \mathcal{N}(m_j, s_j^2)` and `\beta ∈ (0, 1)`, `x` is optimal for
the chance-constrained portfolio problem (`\eqref{eq4}`) if and only if `x` is optimal for the
deterministic SOCP (`\eqref{eq16}`). -/
theorem isNormalRobustCounterpartOptimal_iff_isChancePortfolioOptimal [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (covMat : Matrix ι ι ℝ) {μ₀ d m s : ι → ℝ}
    {ζ : ι → Ω → ℝ} {τ β : ℝ} (hindep : iIndepFun ζ P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal (m j) ⟨(s j) ^ 2, sq_nonneg (s j)⟩) P)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (x : ι → ℝ) :
    IsNormalRobustCounterpartOptimal covMat μ₀ d m s τ β x ↔
      IsChancePortfolioOptimal P covMat μ₀ (diagShiftVec d) ζ τ β x := by
  rw [isNormalRobustCounterpartOptimal_def, isChancePortfolioOptimal_def,
    normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet hindep hζ hβ]

/-! ### 3. Zero-Mean Median Reduction to the Nominal Problem (Corollary 1) -/

/-- When all perturbation means vanish (`m_j = 0`) and `\beta = 1 / 2`, `erfInv (1 - 2\beta) = 0`,
so `normalSOCPConstraint` reduces to the nominal linear return constraint `\tau ≤ \mu^{(0)} ⬝ᵥ x`.
-/
theorem normalSOCPConstraint_zero_mean_half_iff {μ₀ d m s : ι → ℝ} (hm : ∀ j, m j = 0)
    (τ : ℝ) (x : ι → ℝ) :
    normalSOCPConstraint μ₀ d m s τ (1 / 2 : ℝ) x ↔ τ ≤ μ₀ ⬝ᵥ x := by
  have hmean : normalPerturbationMean d m x = 0 := by
    simp [normalPerturbationMean_def, hm]
  rw [normalSOCPConstraint_def, hmean]
  norm_num [Real.erfInv_zero]

/-- **Corollary 1 (feasible-set reduction, `\eqref{eq16a}`--`\eqref{eq16b}`)**: when `m_j = 0` for
all `j` and `\beta = 1 / 2`, the deterministic SOCP feasible set coincides with the nominal
portfolio feasible set (`\eqref{eq3a}`). -/
theorem normalRobustCounterpartFeasibleSet_zero_mean_half {μ₀ d m s : ι → ℝ} (hm : ∀ j, m j = 0)
    (τ : ℝ) :
    normalRobustCounterpartFeasibleSet μ₀ d m s τ (1 / 2 : ℝ) =
      nominalPortfolioFeasibleSet μ₀ τ := by
  ext x
  simp only [mem_normalRobustCounterpartFeasibleSet_iff, mem_nominalPortfolioFeasibleSet_iff,
    normalSOCPConstraint_zero_mean_half_iff hm]

/-- **Corollary 1 (optimality reduction)**: when `m_j = 0` for all `j` and `\beta = 1 / 2`,
optimality for the normal robust counterpart (`\eqref{eq16}`) is identical to optimality for the
nominal portfolio problem (`\eqref{eq3a}`). -/
theorem isNormalRobustCounterpartOptimal_iff_nominal_of_zero_mean_half (covMat : Matrix ι ι ℝ)
    {μ₀ d m s : ι → ℝ} (hm : ∀ j, m j = 0) (τ : ℝ) (x : ι → ℝ) :
    IsNormalRobustCounterpartOptimal covMat μ₀ d m s τ (1 / 2 : ℝ) x ↔
      IsNominalPortfolioOptimal covMat μ₀ τ x := by
  rw [isNormalRobustCounterpartOptimal_def, isNominalPortfolioOptimal_def,
    normalRobustCounterpartFeasibleSet_zero_mean_half hm]

end NormalTheorem1

end Papers.arxiv_2311_04577
