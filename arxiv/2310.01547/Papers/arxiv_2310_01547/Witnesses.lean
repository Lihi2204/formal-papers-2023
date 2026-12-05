module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.LimitingWidthBettingChain
public import Papers.arxiv_2310_01547.LowerBoundInstantiations
public import Papers.arxiv_2310_01547.MixtureStrategy
public import Papers.arxiv_2310_01547.NonasympCIUpperDet
public import Papers.arxiv_2310_01547.NonasympCS
public import Papers.arxiv_2310_01547.NonasympCSUpperMain
public import Papers.arxiv_2310_01547.SamplingWithoutReplacementMain
public import Papers.arxiv_2310_01547.SecondOrderPrPl

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Active Joint Non-Vacuity Witnesses (arXiv:2310.01547)

Active joint non-vacuity witnesses instantiating all main theorems of Shekhar and Ramdas (2023)
on concrete non-degenerate distributions (positive variance, standard Lean axioms only):
- **Theorem 1** (`witness_theorem1_bernoulliHalf`): i.i.d. `Bernoulli(1/2)` at `α = 1/10`.
- **Prop. 1 & Multivariate** (`witness_prop1_univariate`, `witness_prop1_multivariate`):
  `Bernoulli(1/2)`, `N(0, 1)`, and a 2D two-point law at `n = 10`, `α = 1/10`.
- **Theorem 2** (`witness_theorem2_bernoulliHalf`): i.i.d. `Bernoulli(1/2)` at `α = 1/10`.
- **Prop. 2 & Theorem 3** (`witness_prop2_and_theorem3_interiorTwoPoint`): interior two-point
  law `(1/2) δ_{3/4} + (1/2) δ_{1/4}` on `[1/4, 3/4]` at `α = 1/10`.
- **Section 6.3 WoR** (`witness_wor_alternatingPop`): alternating population `x_M(i) = i mod 2`
  with product uniform permutations at `ρ = 1/2`, `α = 1/10`.
- **Section 6.4 Second-Order** (`witness_secondOrder_bernoulliQuarter`): i.i.d. `Bernoulli(1/4)`
  at `α = 1/2`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 0. Shared Concrete Distributions and Finite-Sample Hoeffding CI -/

private noncomputable def bernoulliBoolMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p

private local instance instIsProbBernoulliBool (p : unitInterval) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by dsimp [bernoulliBoolMeasure]; infer_instance

/-- Canonical i.i.d. `Bernoulli(1/2)` product measure on `ℕ → Bool`. -/
noncomputable def bernoulliHalfMeasure : Measure (ℕ → Bool) :=
  bernoulliBoolMeasure ⟨1 / 2, by norm_num⟩

local instance instIsProbBernoulliHalf : IsProbabilityMeasure bernoulliHalfMeasure := by
  dsimp [bernoulliHalfMeasure]; infer_instance

/-- Real-valued `{0, 1}` coordinate process on `ℕ → Bool`. -/
def boolCoordSeq (k : ℕ) (ω : ℕ → Bool) : ℝ := if ω k then 1 else 0

@[simp] lemma boolCoordSeq_apply (k : ℕ) (ω : ℕ → Bool) :
    boolCoordSeq k ω = if ω k then 1 else 0 := by rfl

private lemma measurable_boolCoordSeq (k : ℕ) : Measurable (boolCoordSeq k) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply k)

private lemma iIndepFun_boolCoordSeq (p : unitInterval) :
    iIndepFun boolCoordSeq (bernoulliBoolMeasure p) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)
    (X := fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)

private lemma map_boolCoordSeq (p : unitInterval) (k : ℕ) :
    (bernoulliBoolMeasure p).map (boolCoordSeq k) =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p := by
  change (bernoulliBoolMeasure p).map ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘
    fun ω : ℕ → Bool ↦ ω k) = _
  rw [← Measure.map_map (μ := bernoulliBoolMeasure p) Measurable.of_discrete
    (measurable_pi_apply k), bernoulliBoolMeasure, Measure.infinitePi_map_eval,
    ProbabilityTheory.map_bernoulliMeasure]; rfl

private lemma identDistrib_boolCoordSeq_id (p : unitInterval) (k : ℕ) :
    IdentDistrib (boolCoordSeq k) id (bernoulliBoolMeasure p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) :=
  ⟨(measurable_boolCoordSeq k).aemeasurable, measurable_id.aemeasurable, by
    rw [Measure.map_id, map_boolCoordSeq]⟩

private lemma identDistrib_boolCoordSeq (p : unitInterval) (k : ℕ) :
    IdentDistrib (boolCoordSeq k) (boolCoordSeq 0)
      (bernoulliBoolMeasure p) (bernoulliBoolMeasure p) :=
  ⟨(measurable_boolCoordSeq k).aemeasurable, (measurable_boolCoordSeq 0).aemeasurable, by
    rw [map_boolCoordSeq, map_boolCoordSeq]⟩

private lemma ae_mem_Icc_boolCoordSeq (p : unitInterval) (k : ℕ) :
    ∀ᵐ ω ∂bernoulliBoolMeasure p, boolCoordSeq k ω ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun ω ↦ by simp only [boolCoordSeq_apply]; cases ω k <;> norm_num

private lemma memLp_boolCoordSeq (p : unitInterval) (q : ℝ≥0∞) :
    MemLp (boolCoordSeq 0) q (bernoulliBoolMeasure p) :=
  MemLp.of_bound (measurable_boolCoordSeq 0).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by simp only [boolCoordSeq_apply]; cases ω 0 <;> norm_num)

private lemma integral_boolCoordSeq (p : unitInterval) :
    ∫ ω, boolCoordSeq 0 ω ∂bernoulliBoolMeasure p = (p : ℝ) := by
  simpa [integral_id_bernoulliMeasure] using (identDistrib_boolCoordSeq_id p 0).integral_eq

private lemma variance_boolCoordSeq (p : unitInterval) :
    variance (boolCoordSeq 0) (bernoulliBoolMeasure p) = (p : ℝ) * (1 - p) := by
  simpa [TauCeti.Probability.variance_id_bernoulliMeasure] using
    (identDistrib_boolCoordSeq_id p 0).variance_eq

private lemma measurableSet_const_prop {Ω : Type*} (m : MeasurableSpace Ω) (P : Prop) :
    MeasurableSet[m] {_ω : Ω | P} := by by_cases hP : P <;> simp [hP]

/-- Finite-sample Hoeffding confidence interval on `Fin k → ℝ` for `[0, 1]`-bounded means. -/
noncomputable def finHoeffdingCI (k : ℕ) (α : ℝ) (x : Fin k → ℝ) : Set ℝ :=
  let xbar := (∑ i : Fin k, x i) / k
  Set.Icc (xbar - hoeffdingWidth α k / 2) (xbar + hoeffdingWidth α k / 2)

lemma finHoeffdingCI_def (k : ℕ) (α : ℝ) (x : Fin k → ℝ) :
    finHoeffdingCI k α x = Set.Icc ((∑ i : Fin k, x i) / k - hoeffdingWidth α k / 2)
      ((∑ i : Fin k, x i) / k + hoeffdingWidth α k / 2) := by rfl

private lemma measurableSet_finHoeffdingCI (n : ℕ) (α m : ℝ) :
    MeasurableSet {x : Fin n → ℝ | m ∈ finHoeffdingCI n α x} := by
  have heq : {x : Fin n → ℝ | m ∈ finHoeffdingCI n α x} =
      (fun x : Fin n → ℝ ↦ (∑ i, x i) / (n : ℝ)) ⁻¹'
        Set.Icc (m - hoeffdingWidth α n / 2) (m + hoeffdingWidth α n / 2) := by
    ext x; simp only [finHoeffdingCI_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  rw [heq]; exact (by fun_prop : Measurable fun x : Fin n → ℝ ↦ (∑ i, x i) / n) measurableSet_Icc

private lemma finHoeffdingCI_cov {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ y ∂Q, y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real
      {x : Fin n → ℝ | (∫ y, y ∂Q) ∈ finHoeffdingCI n α x} := by
  set Pn := Measure.pi fun _ : Fin n ↦ Q; set μ := ∫ y, y ∂Q; set r := hoeffdingWidth α n / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
  have hr_eq : r = Real.sqrt (Real.log (2 / α) / (2 * n)) := by
    dsimp [r]; rw [hoeffdingWidth_def]; ring
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) Pn :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ Q) (X := fun _ y ↦ y)
      (fun _ ↦ measurable_id.aemeasurable)
  have hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun x : Fin n → ℝ ↦ x i - μ) (1 / 4) Pn := fun i ↦ by
    have hmap : Pn.map (fun x : Fin n → ℝ ↦ x i) = Q :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq
    have hae := (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mp (hmap ▸ hQ)
    have hint : ∫ x, x i ∂Pn = μ := by
      have h := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
      rw [hmap] at h; exact h.symm
    have h := hasSubgaussianMGF_of_mem_Icc (measurable_pi_apply i).aemeasurable hae
    rw [hint] at h; convert h using 1; ext; norm_num
  have hexp : Real.exp (-((n : ℝ) * r) ^ 2 / (2 * (∑ _ : Fin n, (1 / 4 : ℝ≥0) : ℝ≥0))) =
      α / 2 := by
    have hsc : ((∑ _ : Fin n, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
      rw [NNReal.coe_sum]; simp [div_eq_mul_inv]
    rw [hsc, hr_eq, mul_pow, Real.sq_sqrt (by positivity),
      show -((n : ℝ) ^ 2 * (Real.log (2 / α) / (2 * n))) / (2 * (n / 4)) = -Real.log (2 / α) by
        field_simp [hn_pos.ne']; ring,
      Real.exp_neg, Real.exp_log (div_pos two_pos hα0), inv_div]
  have hr_nn : 0 ≤ (n : ℝ) * r := mul_nonneg hn_pos.le (hr_eq ▸ Real.sqrt_nonneg _)
  have hup := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun _ y ↦ y - μ) (fun _ ↦ by fun_prop)) (s := Finset.univ)
    (fun i _ ↦ hsubG i) hr_nn).trans_eq hexp
  have hlo := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun _ y ↦ -(y - μ)) (fun _ ↦ by fun_prop)) (s := Finset.univ)
    (fun i _ ↦ (hsubG i).neg) hr_nn).trans_eq hexp
  dsimp only [Function.comp_apply] at hup hlo
  have hsub : {x : Fin n → ℝ | μ ∈ finHoeffdingCI n α x}ᶜ ⊆
      {x | (n : ℝ) * r ≤ ∑ i : Fin n, (x i - μ)} ∪
        {x | (n : ℝ) * r ≤ ∑ i : Fin n, -(x i - μ)} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, finHoeffdingCI_def, Set.mem_Icc,
      not_and_or, not_le] at hx
    have hss : ∑ i : Fin n, (x i - μ) = (∑ i : Fin n, x i) - n * μ := by
      simp [Finset.sum_sub_distrib]
    rcases hx with h1 | h2
    · left; change (n : ℝ) * r ≤ ∑ i : Fin n, (x i - μ); rw [hss]
      linarith [(lt_div_iff₀ hn_pos).mp (show μ + r < (∑ i, x i) / n by dsimp [r]; linarith)]
    · right; change (n : ℝ) * r ≤ ∑ i : Fin n, -(x i - μ); rw [Finset.sum_neg_distrib, hss]
      linarith [(div_lt_iff₀ hn_pos).mp (show (∑ i, x i) / n < μ - r by dsimp [r]; linarith)]
  have htail := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (show Pn.real _ + Pn.real _ ≤ α by linarith))
  have hcompl := measureReal_add_measureReal_compl (μ := Pn) (measurableSet_finHoeffdingCI n α μ)
  rw [probReal_univ] at hcompl; linarith

/-! ### 1. Theorem 1 Witnesses -/

/-- Active joint non-vacuity witness for **Theorem 1** (`bettingCI_vs_ebCI`,
`bettingCI_vs_ebCI_trunc`, `gammaLt_betting_mpeb`, `gammaEq_prpl_bernstein`) on i.i.d.
`Bernoulli(1/2)` (`σ² = 1/4 > 0`) at `α = 1/10` and truncation `c = 1/2`. -/
theorem witness_theorem1_bernoulliHalf :
    let X := boolCoordSeq; let P := bernoulliHalfMeasure
    let b := fun n ↦ prplBet X (1 / 10) n; let bt := fun n ↦ prplBetTrunc X (1 / 2) (1 / 10) n
    let wB := fun (f : ℕ → ℕ → (ℕ → Bool) → ℝ) n ω ↦
      ciWidth (bettingCI (symmBettingWealth X (f n)) (1 / 10) n ω)
    variance (X 0) P = 1 / 4 ∧
    (firstOrderWidth (wB b) ≤ᵐ[P] firstOrderWidth (fun n ω ↦ prplWidth X (b n) (1 / 10) n ω) ∧
      firstOrderWidth (wB b) ≤ᵐ[P] fun _ ↦ ((Real.sqrt (2 * Real.log 20) : ℝ) : EReal)) ∧
    firstOrderWidth (wB bt) ≤ᵐ[P] firstOrderWidth (fun n ω ↦ prplWidth X (bt n) (1 / 10) n ω) ∧
    gammaLt P (wB b) (fun n ω ↦ ciWidth (mpebCI X (1 / 10) n ω)) ∧
    gammaEq P (fun n ω ↦ ciWidth (prplCI X (b n) (1 / 10) n ω))
      (fun n ω ↦ ciWidth (bernsteinCI X (Real.sqrt (variance (X 0) P)) (1 / 10) n ω)) := by
  intro X P b bt wB; let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hvar_eq : variance (X 0) P = 1 / 4 := by
    change variance (boolCoordSeq 0) (bernoulliBoolMeasure p) = 1 / 4
    rw [variance_boolCoordSeq p]; norm_num [p]
  have hvar : 0 < variance (X 0) P := by rw [hvar_eq]; norm_num
  have hX := measurable_boolCoordSeq; have hind : iIndepFun X P := iIndepFun_boolCoordSeq p
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := identDistrib_boolCoordSeq p
  have h01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_boolCoordSeq p
  have h1 := bettingCI_vs_ebCI (α := 1 / 10) hX hind hident h01 hvar (by norm_num) (by norm_num)
  have hconst : 2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (2 / (1 / 10 : ℝ))) =
      Real.sqrt (2 * Real.log 20) := by
    rw [hvar_eq, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hvar_eq, ⟨h1.1, by filter_upwards [h1.2] with ω hω; rwa [hconst] at hω⟩,
    (bettingCI_vs_ebCI_trunc hX hind hident h01 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1,
    gammaLt_betting_mpeb hX hind hident h01 hvar (by norm_num) (by norm_num),
    gammaEq_prpl_bernstein hX hind hident (memLp_boolCoordSeq p 2) hvar
      (by norm_num) (by norm_num)⟩

/-! ### 2. Proposition 1 and Multivariate Lower Bound Witnesses -/

/-- Active joint non-vacuity witness for **Proposition 1** (`prop_lower_bound_1`,
`prop_lower_bound_1_bernoulli`, and `prop_lower_bound_1_gaussian`) at `n = 10`, `α = 1/10`,
instantiated on `Bernoulli(1/2)` with `finHoeffdingCI` and on `N(0, 1)` with `gaussianOracleCI`. -/
theorem witness_prop1_univariate :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let Pbern := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 pHalf
    let r := lowerBoundRate 10 (1 / 10)
    Pbern ∈ probUnitInterval ∧ Pbern ∈ bernoulliClass ∧
    ProbabilityTheory.gaussianReal (0 : ℝ) 1 ∈ gaussianVarClass 1 ∧ 0 < r ∧
    max (klInfPlusInv Pbern probUnitInterval (ENNReal.ofReal r) - 1 / 2)
      (1 / 2 - klInfMinusInv Pbern probUnitInterval (ENNReal.ofReal r)) ≤
      hoeffdingWidth (1 / 10) 10 ∧
    max (klInfPlusUnitInv Pbern r - 1 / 2) (1 / 2 - klInfMinusUnitInv Pbern r) ≤
      hoeffdingWidth (1 / 10) 10 ∧
    2 * 1 * Real.sqrt (r / 2) ≤ gaussianOracleWidth 1 10 (1 / 10) := by
  intro pHalf Pbern r
  have hprob := bernoulliMeasure_mem_probUnitInterval pHalf
  have hr : 0 < r := lowerBoundRate_pos_of_mem_Ioc (by norm_num) (by norm_num)
  have hmean : ∫ y, y ∂Pbern = 1 / 2 := by rw [integral_id_bernoulliMeasure]
  have hwidth : ∀ x : Fin 10 → ℝ, BddBelow (finHoeffdingCI 10 (1 / 10) x) ∧
      BddAbove (finHoeffdingCI 10 (1 / 10) x) ∧
      ciWidth (finHoeffdingCI 10 (1 / 10) x) ≤ hoeffdingWidth (1 / 10) 10 := fun x ↦ by
    rw [finHoeffdingCI_def]
    exact ⟨bddBelow_Icc, bddAbove_Icc, by
      rw [ciWidth_Icc (by linarith [hoeffdingWidth_nonneg (1 / 10) 10])]; linarith⟩
  let wH : ℕ → Measure ℝ → ℝ → ℝ := fun k _ a ↦ hoeffdingWidth a k
  have hlb_unit := prop_lower_bound_1 (𝒫₀ := probUnitInterval) (P := Pbern) hprob
    (ProbabilityTheory.integrable_bernoulliMeasure 1 0 pHalf id)
    (by norm_num) (by norm_num) (by norm_num) hr (C := finHoeffdingCI) (w := wH)
    (measurableSet_finHoeffdingCI 10 (1 / 10))
    (fun Q hQ _ _ ↦ finHoeffdingCI_cov (mem_probUnitInterval_iff.mp hQ).2
      (by norm_num) (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall hwidth)
  have hlb_bern := prop_lower_bound_1_bernoulli pHalf (n := 10) (by norm_num)
    (by norm_num) (by norm_num) hr (C := finHoeffdingCI) (w := wH)
    (measurableSet_finHoeffdingCI 10 (1 / 10))
    (fun q ↦ by
      have h := finHoeffdingCI_cov (n := 10) (α := 1 / 10) (ae_mem_Icc_bernoulliMeasure q)
        (by norm_num) (by norm_num) (by norm_num)
      rwa [integral_id_bernoulliMeasure] at h)
    (Filter.Eventually.of_forall hwidth)
  obtain ⟨hmeasG, hcovG, hwG⟩ := isConfidenceInterval_gaussianOracleCI
    (σ := 1) (n := 10) (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let wG : ℕ → Measure ℝ → ℝ → ℝ := fun k _ a ↦ gaussianOracleWidth 1 k a
  exact ⟨hprob, bernoulliMeasure_mem_bernoulliClass pHalf, gaussianReal_mem_gaussianVarClass 0 1,
    hr, by simpa [hmean, wH, r] using hlb_unit, by simpa [Pbern, wH, r, pHalf] using hlb_bern,
    prop_lower_bound_1_gaussian (w := wG) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr hmeasG hcovG (Filter.Eventually.of_forall hwG)⟩

/-- Probability measures on `EuclideanSpace ℝ (Fin 2)` supported in the closed unit ball. -/
def probUnitBall2 : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {Q | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}

/-- Active joint non-vacuity witness for **Multivariate Proposition 1**
(`prop_multivariate_lower_bound_1`) in dimension `d = 2` on the non-degenerate two-point law
`(1/2) δ_{(1, 0)} + (1/2) δ_{(0, 1)}` at `n = 10`, `α = 1/10`. -/
theorem witness_prop1_multivariate :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.bernoulliMeasure e₀ e₁ ⟨1 / 2, by norm_num⟩
    P2 ∈ probUnitBall2 ∧
    klInfMultiInv P2 probUnitBall2 (ENNReal.ofReal (lowerBoundRate 10 (1 / 10))) ≤ 2 := by
  intro e₀ e₁ P2
  have hP2_mem : P2 ∈ probUnitBall2 := ⟨inferInstance, by
    rw [ae_iff]
    refine ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
      measurableSet_closedBall.compl ?_ ?_ <;>
      (refine not_not.mpr ?_; rw [Metric.mem_closedBall, dist_zero_right])
    · have : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e₀]
      nlinarith [norm_nonneg e₀]
    · have : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e₁]
      nlinarith [norm_nonneg e₁]⟩
  let C : (k : ℕ) → ℝ → (Fin k → EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun _ _ _ ↦ Metric.closedBall 0 1
  let w : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ := fun _ _ _ ↦ 2
  have hcov : ∀ Q ∈ probUnitBall2, IsProbabilityMeasure Q → Integrable id Q →
      1 - (1 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin 10 ↦ Q).real
        {x | (∫ y, y ∂Q) ∈ C 10 (1 / 10) x} := fun Q hQ _ hQint ↦ by
    have hmem : (∫ y, y ∂Q) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hQint.norm
        (integrable_const 1) (hQ.2.mono fun y hy ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans_eq (by simp))
    rw [show {x : Fin 10 → EuclideanSpace ℝ (Fin 2) | (∫ y, y ∂Q) ∈ C 10 (1 / 10) x} = Set.univ by
      ext; simp [C, hmem], probReal_univ]; norm_num
  exact ⟨hP2_mem, prop_multivariate_lower_bound_1 (𝒫₀ := probUnitBall2) (P := P2) hP2_mem
    (ProbabilityTheory.integrable_bernoulliMeasure e₀ e₁ ⟨1 / 2, by norm_num⟩ id)
    (by norm_num) (by norm_num) (by norm_num) (C := C) (w := w)
    (fun _ ↦ measurableSet_const_prop _ _) hcov
    (Filter.Eventually.of_forall fun _ ↦
      ⟨Metric.isBounded_closedBall, (Metric.diam_closedBall (by norm_num)).trans (by norm_num)⟩)⟩

/-! ### 3. Theorem 2 Witnesses -/

/-- Active joint non-vacuity witness for **Theorem 2** (`prop_betting_ci_width_random` and
`prop_betting_ci_width_deterministic_eventually`) on i.i.d. `Bernoulli(1/2)` (`σ² = 1/4 > 0`) at
`α = 1/10`. -/
theorem witness_theorem2_bernoulliHalf :
    let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩
    P ∈ probUnitInterval ∧ 0 < variance id P ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ ω : ℕ → Bool,
      let Phat := empiricalSampleMeasure boolCoordSeq n ω
      let x := Real.log (3 * (n : ℝ) ^ 2 / (1 / 10))
      ciWidth (bettingCIExt (mixtureWealthExt boolCoordSeq) ((1 / 10) / 3) n ω) ≤
        2 * max (klInfPlusUnitInv Phat x - 1 / 2) (1 / 2 - klInfMinusUnitInv Phat x)) ∧
    (∀ᶠ n in Filter.atTop,
      1 - (1 / 10 : ℝ) ≤ bernoulliHalfMeasure.real
        {ω | ciWidth (bettingCIExt (mixtureWealthExt boolCoordSeq) ((1 / 10) / 3) n ω) ≤
          2 * max (klInfPlusUnitInv P (bDet n (1 / 10) (1 / 4)) - 1 / 2)
            (1 / 2 - klInfMinusUnitInv P (bDet n (1 / 10) (1 / 4))) + 2 / (n : ℝ) ^ 2}) := by
  intro P; let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hvar_eq : variance id P = 1 / 4 := by
    rw [TauCeti.Probability.variance_id_bernoulliMeasure]; norm_num [p]
  have hvar : 0 < variance id P := by rw [hvar_eq]; norm_num
  have hmean : ∫ x, x ∂P = 1 / 2 := by rw [integral_id_bernoulliMeasure]
  have hdet := prop_betting_ci_width_deterministic_eventually
    (PΩ := bernoulliHalfMeasure) (P := P) (ae_mem_Icc_bernoulliMeasure p) hvar
    measurable_boolCoordSeq (iIndepFun_boolCoordSeq p) (identDistrib_boolCoordSeq_id p)
    (by norm_num : (1 / 10 : ℝ) ∈ Set.Ioo 0 1)
  rw [hmean, hvar_eq] at hdet
  exact ⟨bernoulliMeasure_mem_probUnitInterval p, hvar, fun n hn ω ↦
    prop_betting_ci_width_random boolCoordSeq hn (by norm_num : (1 / 10 : ℝ) ∈ Set.Ioo 0 1)
      (fun t _ ↦ by simp only [boolCoordSeq_apply]; cases ω t <;> norm_num) (1 / 2), hdet⟩

/-! ### 4. Proposition 2 and Theorem 3 Witnesses (Interior Law on `[1/4, 3/4]`) -/

/-- Non-degenerate interior two-point probability measure `(1/2) δ_{3/4} + (1/2) δ_{1/4}` supported
on `[1/4, 3/4] ⊂ (0, 1)`, with mean `1/2` and variance `1/16 > 0`. -/
noncomputable def interiorTwoPointLaw : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (3 / 4 : ℝ) (1 / 4) ⟨1 / 2, by norm_num⟩

local instance instIsProbInteriorTwoPoint : IsProbabilityMeasure interiorTwoPointLaw := by
  dsimp [interiorTwoPointLaw]; infer_instance

lemma strictSupportIcc_interiorTwoPointLaw :
    StrictSupportIcc interiorTwoPointLaw (1 / 4) (3 / 4) := by
  rw [strictSupportIcc_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, by
    rw [interiorTwoPointLaw, ae_iff]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
      measurableSet_Icc.compl (by norm_num) (by norm_num)⟩

lemma integral_interiorTwoPointLaw : ∫ x, x ∂interiorTwoPointLaw = 1 / 2 := by
  rw [interiorTwoPointLaw, ProbabilityTheory.integral_bernoulliMeasure]; norm_num

lemma variance_interiorTwoPointLaw : variance id interiorTwoPointLaw = 1 / 16 := by
  have hmem : MemLp id 2 interiorTwoPointLaw := MemLp.of_bound aestronglyMeasurable_id 1
    (strictSupportIcc_interiorTwoPointLaw.ae_mem_Icc.mono fun x hx ↦ by
      rw [id_eq, Real.norm_of_nonneg hx.1]; exact hx.2)
  rw [variance_eq_sub hmem, interiorTwoPointLaw]
  simp only [Pi.pow_apply, id_eq, ProbabilityTheory.integral_bernoulliMeasure]; norm_num

/-- Active joint non-vacuity witness for **Proposition 2** (`prop_lower_bound_2_infinitePi`) and
**Theorem 3** (`prop_betting_cs_width`) on `interiorTwoPointLaw = (1/2) δ_{3/4} + (1/2) δ_{1/4}`
(`StrictSupportIcc` on `[1/4, 3/4]`, mean `1/2`, variance `1/16 > 0`) at `α = 1/10`, `n = 10`. -/
theorem witness_prop2_and_theorem3_interiorTwoPoint :
    let P := interiorTwoPointLaw; let PΩ := Measure.infinitePi (fun _ : ℕ ↦ P)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let CS := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) (1 / 10))
    let r := lowerBoundRate 10 (1 / 10)
    StrictSupportIcc P (1 / 4) (3 / 4) ∧ ∫ x, x ∂P = 1 / 2 ∧ variance id P = 1 / 16 ∧
    max (klInfPlusInv P probUnitInterval (ENNReal.ofReal r) - 1 / 2)
      (1 / 2 - klInfMinusInv P probUnitInterval (ENNReal.ofReal r)) ≤
      effectiveWidth PΩ (fun _ _ ↦ Set.Icc (0 : ℝ) 1) 10 ∧
    (∀ n : ℕ, 1 ≤ n →
      let b := (2 * Real.log ((n : ℝ) ^ 2 / (1 / 10)) + 2 * bettingCSConst (1 / 4) (3 / 4)) / n
      effectiveWidth PΩ CS n ≤
        2 * max (klInfPlusUnitInv P b - 1 / 2) (1 / 2 - klInfMinusUnitInv P b)) := by
  intro P PΩ X CS r
  have hsupp := strictSupportIcc_interiorTwoPointLaw; have hmean := integral_interiorTwoPointLaw
  have hP_mem : P ∈ probUnitInterval :=
    mem_probUnitInterval_iff.mpr ⟨inferInstance, hsupp.ae_mem_Icc⟩
  have hr : 0 < r := lowerBoundRate_pos_of_mem_Ioc (by norm_num) (by norm_num)
  let C0 : ℕ → (ℕ → ℝ) → Set ℝ := fun _ _ ↦ Set.Icc 0 1
  have hC0_cov : ∀ Q ∈ probUnitInterval, IsProbabilityMeasure Q → Integrable id Q →
      (Measure.infinitePi (fun _ : ℕ ↦ Q)).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C0 k ω} ≤ 1 / 10 := by
    intro Q hQ _ hQint
    have hmem : ∫ y, y ∂Q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨integral_nonneg_of_ae ((mem_probUnitInterval_iff.mp hQ).2.mono fun _ hy ↦ hy.1),
        (integral_mono_ae hQint (integrable_const 1)
          ((mem_probUnitInterval_iff.mp hQ).2.mono fun _ hy ↦ hy.2)).trans_eq (by simp)⟩
    rw [show {ω : ℕ → ℝ | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C0 k ω} = ∅ by ext; simp [C0, hmem],
      measureReal_empty]; norm_num
  have hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C0 w ω) ∂PΩ ≤ (10 : ℝ≥0∞)}.Nonempty :=
    ⟨1, by norm_num, (lintegral_mono fun ω ↦ (ENat.toENNReal_mono (stoppingTimeWidth_le (n := 1)
      le_rfl bddBelow_Icc bddAbove_Icc (by simp [C0, ciWidth_Icc]) :
      stoppingTimeWidth C0 1 ω ≤ (1 : ℕ∞))).trans_eq ENat.toENNReal_one).trans (by simp)⟩
  have hlb := prop_lower_bound_2_infinitePi (𝒫₀ := probUnitInterval) (P₀ := P)
    hP_mem hsupp.integrable_id (n := 10) (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num) hr
    (fun _ _ ↦ measurableSet_const_prop _ _) (fun _ _ ↦ measurableSet_const_prop _ _) hC0_cov hne
  rw [hmean] at hlb
  have hind : iIndepFun X PΩ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hident : ∀ k, IdentDistrib (X k) id PΩ P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) k⟩
  exact ⟨hsupp, hmean, variance_interiorTwoPointLaw, hlb, fun n hn ↦ by
    simpa [hmean, CS] using prop_betting_cs_width (α := 1 / 10) hsupp
      (fun k ↦ measurable_pi_apply k) hind hident (by norm_num) (by norm_num) hn⟩

/-! ### 5. Section 6.3 Sampling Without Replacement Witnesses -/

/-- Explicit alternating `{0, 1}` finite-population sequence `x_M(i) = i mod 2`. -/
def alternatingPop (M : ℕ) (i : Fin M) : ℝ := if i.1 % 2 = 0 then 0 else 1

@[simp] lemma alternatingPop_apply (M : ℕ) (i : Fin M) :
    alternatingPop M i = if i.1 % 2 = 0 then 0 else 1 := by rfl

private lemma sum_alternatingPop (M : ℕ) :
    ∑ i : Fin M, alternatingPop M i = ((M / 2 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin m, alternatingPop (m + 1) i.castSucc = alternatingPop m i from
      fun _ ↦ rfl, ih, alternatingPop_apply, Fin.val_last]
    split_ifs with he
    · rw [add_zero, show (m + 1) / 2 = m / 2 by omega]
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, Nat.cast_add, Nat.cast_one]

lemma worLimitingAssumption_alternatingPop : WorLimitingAssumption alternatingPop (1 / 2) := by
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmean : Tendsto (fun M : ℕ ↦ worPopMean (alternatingPop M)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hinv)
      tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_ge_atTop 1] with M hM
    · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      rw [worPopMean_def, sum_alternatingPop, le_div_iff₀ hM_pos]
      have h1 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M ≤ 2 * (M / 2) + 1)
      have h2 : ((2 : ℝ)⁻¹ - (M : ℝ)⁻¹) * M = (M : ℝ) / 2 - 1 := by field_simp [hM_pos.ne']
      linarith
    · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      rw [worPopMean_def, sum_alternatingPop, div_le_iff₀ hM_pos]
      have h1 : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * (M / 2) ≤ M)
      linarith
  rw [worLimitingAssumption_iff]
  refine ⟨fun M i ↦ by simp only [alternatingPop_apply]; split_ifs <;> norm_num, by norm_num, ?_⟩
  have htend : Tendsto (fun M : ℕ ↦ worPopMean (alternatingPop M) *
      (1 - worPopMean (alternatingPop M))) atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) := by
    convert hmean.mul (tendsto_const_nhds.sub hmean) using 1; norm_num
  refine htend.congr' ?_; filter_upwards [eventually_ge_atTop 1] with M hM; symm
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; set μ := worPopMean (alternatingPop M)
  have hsum1 : ∑ i : Fin M, alternatingPop M i = (M : ℝ) * μ := by
    dsimp [μ]; rw [worPopMean_def]; field_simp [hM_pos.ne']
  have hsq : ∀ i : Fin M, alternatingPop M i ^ 2 = alternatingPop M i := fun i ↦ by
    simp only [alternatingPop_apply]; split_ifs <;> norm_num
  rw [worPopVar_def, Finset.sum_congr rfl fun i _ ↦ show (alternatingPop M i - μ) ^ 2 =
        alternatingPop M i ^ 2 - 2 * μ * alternatingPop M i + μ ^ 2 by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_congr rfl fun i _ ↦ hsq i, hsum1]
  field_simp [hM_pos.ne']; ring

/-- Discrete measurable space on finite permutations `Equiv.Perm (Fin M)`. -/
local instance instMeasurableSpacePerm (M : ℕ) : MeasurableSpace (Equiv.Perm (Fin M)) := ⊤

private noncomputable def uniformPermMeasure (M : ℕ) : Measure (Equiv.Perm (Fin M)) :=
  ((Fintype.card (Equiv.Perm (Fin M)) : ℝ≥0∞)⁻¹) • Measure.count

private local instance instIsProbUniformPerm (M : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure M) := ⟨by
  rw [uniformPermMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)⟩

/-- Canonical product uniform measure on `(M : ℕ) → Equiv.Perm (Fin M)`. -/
noncomputable def uniformPermProductMeasure : Measure ((M : ℕ) → Equiv.Perm (Fin M)) :=
  Measure.infinitePi uniformPermMeasure

local instance instIsProbUniformPermProduct : IsProbabilityMeasure uniformPermProductMeasure := by
  dsimp [uniformPermProductMeasure]; infer_instance

lemma isUniformFintype_eval_uniformPermProduct (M : ℕ) :
    IsUniformFintype (fun ω : (k : ℕ) → Equiv.Perm (Fin k) ↦ ω M) uniformPermProductMeasure := by
  rw [isUniformFintype_iff]
  refine ⟨fun _ ↦ (measurable_pi_apply M) MeasurableSet.of_discrete, fun a ↦ ?_⟩
  rw [← Measure.map_apply (measurable_pi_apply M) MeasurableSet.of_discrete,
    uniformPermProductMeasure, Measure.infinitePi_map_eval, uniformPermMeasure,
    smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Active joint non-vacuity witness for **Section 6.3 WoR Proposition**
(`prop_wor_limiting_width_ceil` and `prop_wor_limiting_width_floor`) on `alternatingPop` (`σ = 1/2`)
with product uniform permutations at `ρ = 1/2`, `α = 1/10`. -/
theorem witness_wor_alternatingPop :
    let π : (M : ℕ) → ((k : ℕ) → Equiv.Perm (Fin k)) → Equiv.Perm (Fin M) := fun M ω ↦ ω M
    let obs := fun M ↦ worObs (alternatingPop M) (π M)
    let wB := fun (n : ℕ → ℕ) M ω ↦ ciWidth (worBettingCI
      (worSymmBettingWealth (obs M) (prplBet (obs M) (1 / 10) (n M)) M) (1 / 10) (n M) ω)
    let wP := fun (n : ℕ → ℕ) M ω ↦ ciWidth (worPrplCI
      (obs M) (prplBet (obs M) (1 / 10) (n M)) (1 / 10) M (n M) ω)
    let nC : ℕ → ℕ := fun M ↦ ⌈(1 / 2 : ℝ) * (M : ℝ)⌉₊
    let nF : ℕ → ℕ := fun M ↦ ⌊(1 / 2 : ℝ) * (M : ℝ)⌋₊
    let L : EReal := (worPrplLimitingWidth (1 / 2) (1 / 10) (1 / 2) : EReal)
    WorLimitingAssumption alternatingPop (1 / 2) ∧
    (∀ᵐ ω ∂uniformPermProductMeasure,
      worFirstOrderWidth nC (wB nC) ω ≤ worFirstOrderWidth nC (wP nC) ω ∧
      worFirstOrderWidth nC (wP nC) ω = L) ∧
    (∀ᵐ ω ∂uniformPermProductMeasure,
      worFirstOrderWidth nF (wB nF) ω ≤ worFirstOrderWidth nF (wP nF) ω ∧
      worFirstOrderWidth nF (wP nF) ω = L) := by
  intro π obs wB wP nC nF L; have hA := worLimitingAssumption_alternatingPop
  have hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) uniformPermProductMeasure :=
    fun M _ ↦ isUniformFintype_eval_uniformPermProduct M
  exact ⟨hA,
    prop_wor_limiting_width_ceil hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) hπ,
    prop_wor_limiting_width_floor hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) hπ⟩

/-! ### 6. Section 6.4 Second-Order Width Witnesses -/

/-- Canonical i.i.d. `Bernoulli(1/4)` product measure on `ℕ → Bool` (`σ² = 3/16`, `μ₄ = 21/256`). -/
noncomputable def bernoulliQuarterMeasure : Measure (ℕ → Bool) :=
  bernoulliBoolMeasure ⟨1 / 4, by norm_num⟩

local instance instIsProbBernoulliQuarter : IsProbabilityMeasure bernoulliQuarterMeasure := by
  dsimp [bernoulliQuarterMeasure]; infer_instance

/-- Active joint non-vacuity witness for **Section 6.4 Second-Order Proposition**
(`prop_second_order_mpeb`, `prop_second_order_prpl`) on i.i.d. `Bernoulli(1/4)` (`σ² = 3/16 > 0`,
`μ₄ = 21/256`) at `α = 1/2`. -/
theorem witness_secondOrder_bernoulliQuarter :
    let P := bernoulliQuarterMeasure; let X := boolCoordSeq; let σ := Real.sqrt (3 / 16 : ℝ)
    let γ₁M := 2 * σ * Real.sqrt (2 * Real.log 8); let γ₁P := 2 * σ * Real.sqrt (2 * Real.log 4)
    let Plim : Measure ℝ := ProbabilityTheory.gaussianReal 0 (Real.log 8 / 2).toNNReal
    let T := prplSecondOrderT X (1 / 4) σ (1 / 2)
    let R := prplSecondOrderRem X (prplBet X (1 / 2)) (1 / 4) σ (1 / 2)
    variance (X 0) P = 3 / 16 ∧ (∫ ω, (X 0 ω - 1 / 4) ^ 4 ∂P) = 21 / 256 ∧
    ((∀ n ≥ 2, ∀ ω, secondOrderStat (mpebWidth X (1 / 2)) γ₁M n ω =
        14 * Real.log 8 / 3 + mpebSecondOrderT X σ (1 / 2) n ω + mpebSecondOrderRem (1 / 2) n) ∧
      Tendsto (mpebSecondOrderRem (1 / 2)) atTop (𝓝 0) ∧
      TendstoInDistribution (mpebSecondOrderT X σ (1 / 2)) atTop id (fun _ ↦ P) Plim) ∧
    ((∀ n ≥ 1, ∀ ω,
        secondOrderStat (fun k ω' ↦ prplWidth X (prplBet X (1 / 2) k) (1 / 2) k ω') γ₁P n ω =
          4 * Real.log 4 / 3 + T n ω + R n ω) ∧
      (∀ n, Integrable (T n) P ∧ ∫ ω, T n ω ∂P = 0) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0))) := by
  intro P X σ γ₁M γ₁P Plim T R; let p : unitInterval := ⟨1 / 4, by norm_num⟩
  have hX := measurable_boolCoordSeq; have hind : iIndepFun X P := iIndepFun_boolCoordSeq p
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := identDistrib_boolCoordSeq p
  have h01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_boolCoordSeq p
  have hμ : ∫ ω, X 0 ω ∂P = 1 / 4 := integral_boolCoordSeq p
  have hσ2 : variance (X 0) P = 3 / 16 := by
    change variance (boolCoordSeq 0) (bernoulliBoolMeasure p) = 3 / 16
    rw [variance_boolCoordSeq p]; norm_num [p]
  have hvar : 0 < variance (X 0) P := by rw [hσ2]; norm_num
  have hμ4 : ∫ ω, (X 0 ω - 1 / 4) ^ 4 ∂P = 21 / 256 := by
    have h := (integral_map (μ := P) (hX 0).aemeasurable
      (f := fun y : ℝ ↦ (y - 1 / 4) ^ 4) (by fun_prop)).symm
    rw [h, show P.map (X 0) = bernoulliMeasure (1 : ℝ) 0 p from map_boolCoordSeq p 0,
      integral_bernoulliMeasure]; norm_num [p]
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (2 * Real.log (4 / (1 / 2 : ℝ)) *
      ((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - (variance (X 0) P) ^ 2) /
      variance (X 0) P).toNNReal) Plim := by
    convert HasLaw.id (μ := Plim) using 1; dsimp only [Plim]
    congr 2; rw [hμ, hσ2, hμ4]; norm_num; ring
  have hmpeb := prop_second_order_mpeb hX hind hident (memLp_boolCoordSeq p 4) hvar
    (α := 1 / 2) (by norm_num) (by norm_num) hZ
  have hprpl := prop_second_order_prpl hX hind hident h01 hvar (α := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hσ2, show (4 : ℝ) / (1 / 2) = 8 by norm_num] at hmpeb
  rw [hμ, hσ2, show (2 : ℝ) / (1 / 2) = 4 by norm_num] at hprpl
  exact ⟨hσ2, hμ4, ⟨hmpeb.1, hmpeb.2.1, hmpeb.2.2.2⟩, ⟨hprpl.2.2.1, hprpl.2.2.2.1, hprpl.2.2.2.2⟩⟩

end Papers.arxiv_2310_01547
