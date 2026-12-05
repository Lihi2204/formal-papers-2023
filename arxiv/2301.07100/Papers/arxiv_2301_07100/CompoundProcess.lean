/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Nick Laskin, "A New Family of Fractional Counting Probability Distributions",
   arXiv:2301.07100 (v1), https://arxiv.org/abs/2301.07100. Copyright (c) 2023 Nick Laskin
   (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_07100.BellStirling
public import Papers.arxiv_2301_07100.Distribution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Fractional Generalized Compound Process and Bell-Stirling Moment Expansions

Formalizes Sections 6.1 (`\label{eq4.1}`–`\label{eq4.9}`) and 6.3.1
(`\label{eq8.12}`–`\label{eq8.13}`) of Nick Laskin, *A New Family of Fractional Counting
Probability Distributions* (`arXiv:2301.07100v1`), constructing the fractional generalized
compound random variable `X_{\mu,\nu}^{\gamma,\sigma}(t) = \sum_{i=0}^{N(t)-1} Y_i` on canonical
`Mathlib.ProbabilityTheory` carriers, establishing its moment generating function series and
closed Prabhakar form, recovering higher-order moments and first moment by differentiation at `0`,
and expressing the `m`-th raw moment of the fractional generalized counting distribution in terms
of fractional generalized Bell polynomials and fractional generalized Stirling numbers of the second
kind.

## Main declarations

- **Compound random variable and MGF (`\label{eq4.1}`–`\label{eq4.9}`)**:
  `frGenCompoundRV`, `frGenCompoundRV_def`, `measurable_frGenCompoundRV`,
  `integrable_exp_mul_frGenCompoundRV`, `hasSum_mgf_frGenCompoundRV`, `mgf_frGenCompoundRV`,
  `zero_mem_interior_integrableExpSet_frGenCompoundRV`,
  `iteratedDeriv_mgf_frGenCompoundRV_zero`, `integral_frGenCompoundRV`,
  `integral_frGenCompoundRV_eq`.
- **Non-degenerate intended-domain witness**:
  `compoundWitnessMeasure`, `compoundWitnessN`, `compoundWitnessY`,
  `compoundWitness_isProbabilityMeasure`, `compoundWitness_map_N`,
  `compoundWitness_iIndepFun_Y`, `compoundWitness_identDistrib_Y`,
  `compoundWitness_indepFun_N_Y`, `compoundWitness_mgf_Y`,
  `compoundWitness_mgf_frGenCompoundRV`, `compoundWitness_integral_frGenCompoundRV`.
- **Bell-Stirling moment identities (`\label{eq8.12}`–`\label{eq8.13}`)**:
  `integral_natCast_pow_eq_frGenBellPoly_eval`,
  `integral_natCast_pow_eq_sum_frGenStirlingSecond`,
  `hasSum_natCast_pow_mul_frGenCountProb_eq_sum_frGenStirlingSecond`.

## Source correspondence

- `main.tex` (`arXiv:2301.07100v1`):
  - Section 6.1 (`\label{eq4.1}`–`\label{eq4.9}`):
    - `\label{eq4.1}`: `frGenCompoundRV`, `frGenCompoundRV_def`, `measurable_frGenCompoundRV`.
    - `\label{eq4.2}`–`\label{eq4.4}`, `\label{eq4.7}`:
      `integrable_exp_mul_frGenCompoundRV`, `hasSum_mgf_frGenCompoundRV`.
    - `\label{eq.4.8}`: `mgf_frGenCompoundRV`.
    - `\label{eq4.5}`: `zero_mem_interior_integrableExpSet_frGenCompoundRV`,
      `iteratedDeriv_mgf_frGenCompoundRV_zero`.
    - `\label{eq4.9}`: `integral_frGenCompoundRV`, `integral_frGenCompoundRV_eq`.
  - Section 6.3.1 (`\label{eq8.12}`–`\label{eq8.13}`):
    - `\label{eq8.12}`: `integral_natCast_pow_eq_frGenBellPoly_eval`.
    - `\label{eq8.13}`: `integral_natCast_pow_eq_sum_frGenStirlingSecond`,
      `hasSum_natCast_pow_mul_frGenCountProb_eq_sum_frGenStirlingSecond`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07100

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

/-! ### Section 6.1: Fractional Generalized Compound Process -/

/-- Fractional generalized compound random variable
`X_{\mu,\nu}^{\gamma,\sigma}(t) = \sum_{i=0}^{N_{\mu,\nu}^{\gamma,\sigma}(t) - 1} Y_i`
indexed over `Finset.range (N ω)`. -/
def frGenCompoundRV {Ω : Type*} (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (N ω), Y i ω

/-- Definitional unfolding of `frGenCompoundRV`. -/
lemma frGenCompoundRV_def {Ω : Type*} (N : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    frGenCompoundRV N Y ω = ∑ i ∈ Finset.range (N ω), Y i ω :=
  rfl

/-- Evaluation of `frGenCompoundRV` when the count `N ω` vanishes. -/
@[simp]
theorem frGenCompoundRV_eq_zero_of_eq_zero {Ω : Type*} {N : Ω → ℕ} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (hN : N ω = 0) :
    frGenCompoundRV N Y ω = 0 := by
  simp [frGenCompoundRV_def, hN]

private lemma measurable_finsetRangeSum :
    Measurable (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i) := by
  intro s hs
  have heq : (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i) ⁻¹' s =
      ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ ((fun y : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, y i) ⁻¹' s) := by
    ext ⟨n, y⟩
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod ?_
  exact (Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i) hs

/-- Measurability of the compound random variable `frGenCompoundRV N Y`. -/
theorem measurable_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω] {N : Ω → ℕ}
    {Y : ℕ → Ω → ℝ} (hN : Measurable N) (hY : ∀ i, Measurable (Y i)) :
    Measurable (frGenCompoundRV N Y) :=
  measurable_finsetRangeSum.comp (hN.prodMk (measurable_pi_iff.mpr hY))

private lemma integrable_exp_mul_rangeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {s : ℝ} (hs : s ∈ integrableExpSet (Y 0) P) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (s * ∑ i ∈ Finset.range n, Y i ω)) P := by
  have hint_i : ∀ i : ℕ, Integrable (fun ω ↦ Real.exp (s * Y i ω)) P := fun i ↦
    ((hY_ident i).comp (measurable_const_mul s).exp).integrable_iff.mpr hs
  have hsum := hY_indep.integrable_exp_mul_sum hY_meas (s := Finset.range n) (fun i _ ↦ hint_i i)
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [Finset.sum_apply]

private lemma integral_exp_mul_rangeSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (s : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (s * ∑ i ∈ Finset.range n, Y i ω) ∂P = (mgf (Y 0) P s) ^ n := by
  cases n with
  | zero =>
    simp
  | succ n =>
    have hident : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        IdentDistrib (Y i) (Y j) P P :=
      fun i _ j _ ↦ (hY_ident i).trans (hY_ident j).symm
    have hmgf := mgf_sum_of_identDistrib hY_meas hY_indep hident
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)) s
    simpa [mgf, Finset.sum_apply] using hmgf

private lemma setIntegral_exp_mul_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P) (s : ℝ) (n : ℕ) :
    ∫ ω in N ⁻¹' {n}, Real.exp (s * frGenCompoundRV N Y ω) ∂P =
      (mgf (Y 0) P s) ^ n * frGenCountProb μ ν γ σ lam t n := by
  have hA_meas : MeasurableSet (N ⁻¹' {n}) := hN_meas (measurableSet_singleton n)
  have hcongr : ∫ ω in N ⁻¹' {n}, Real.exp (s * frGenCompoundRV N Y ω) ∂P =
      ∫ ω in N ⁻¹' {n}, Real.exp (s * ∑ i ∈ Finset.range n, Y i ω) ∂P := by
    refine setIntegral_congr_fun hA_meas fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [frGenCompoundRV_def, hω]
  rw [hcongr, ← integral_indicator hA_meas]
  let indN : ℕ → ℝ := ({n} : Set ℕ).indicator 1
  let expSum : (ℕ → ℝ) → ℝ := fun y ↦ Real.exp (s * ∑ i ∈ Finset.range n, y i)
  have hindN_meas : Measurable indN := measurable_one.indicator (measurableSet_singleton n)
  have hexpSum_meas : Measurable expSum :=
    ((Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i).const_mul s).exp
  have hprod_eq : (N ⁻¹' {n}).indicator (fun ω ↦ Real.exp (s * ∑ i ∈ Finset.range n, Y i ω)) =
      fun ω ↦ indN (N ω) * expSum (fun i ↦ Y i ω) := by
    ext ω
    by_cases hω : N ω = n <;> simp [indN, expSum, hω]
  rw [hprod_eq, hNY_indep.integral_fun_comp_mul_comp hN_meas.aemeasurable
    (measurable_pi_iff.mpr hY_meas).aemeasurable hindN_meas.aestronglyMeasurable
    hexpSum_meas.aestronglyMeasurable]
  have hN_int : ∫ ω, indN (N ω) ∂P = frGenCountProb μ ν γ σ lam t n := by
    have h1 : (fun ω ↦ indN (N ω)) = (N ⁻¹' {n}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : N ω = n <;> simp [indN, hω]
    rw [h1, integral_indicator_one hA_meas, measureReal_def,
      ← Measure.map_apply hN_meas (measurableSet_singleton n), hN_law,
      ← measureReal_def, frGenCountMeasure_real_singleton hμ0 hμ1 hγ hν hlam ht σ n]
  rw [hN_int, mul_comm]
  congr 1
  exact integral_exp_mul_rangeSum hY_meas hY_indep hY_ident s n

/-- Exponential integrability of `frGenCompoundRV N Y` at any `s ∈ integrableExpSet (Y 0) P`. -/
theorem integrable_exp_mul_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    {s : ℝ} (hs : s ∈ integrableExpSet (Y 0) P) :
    s ∈ integrableExpSet (frGenCompoundRV N Y) P := by
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  refine ⟨((measurable_frGenCompoundRV hN_meas hY_meas).const_mul s).exp.aestronglyMeasurable, ?_⟩
  have huniv : (⋃ n : ℕ, N ⁻¹' {n}) = Set.univ := by
    ext ω
    simp
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (N ⁻¹' {m}) (N ⁻¹' {n}) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn ↦ hmn ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm hn
    exact hm.symm.trans hn
  have hmeas : ∀ n : ℕ, MeasurableSet (N ⁻¹' {n}) := fun n ↦ hN_meas (measurableSet_singleton n)
  have hnonneg : ∀ ω, 0 ≤ Real.exp (s * frGenCompoundRV N Y ω) := fun ω ↦ (Real.exp_pos _).le
  rw [HasFiniteIntegral]
  simp_rw [Real.eNorm_eq_ofReal (hnonneg _)]
  rw [← setLIntegral_univ, ← huniv, lintegral_iUnion hmeas hdisj]
  have hterm : ∀ n : ℕ,
      (∫⁻ ω in N ⁻¹' {n}, ENNReal.ofReal (Real.exp (s * frGenCompoundRV N Y ω)) ∂P) =
        ENNReal.ofReal ((mgf (Y 0) P s) ^ n * frGenCountProb μ ν γ σ lam t n) := by
    intro n
    have hint_n : IntegrableOn (fun ω ↦ Real.exp (s * frGenCompoundRV N Y ω)) (N ⁻¹' {n}) P := by
      refine (integrable_exp_mul_rangeSum hY_meas hY_indep hY_ident hs n).integrableOn.congr_fun
        (fun ω hω ↦ ?_) (hmeas n)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [frGenCompoundRV_def, hω]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall hnonneg),
      setIntegral_exp_mul_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas
        hY_indep hY_ident hNY_indep s n]
  simp_rw [hterm]
  have hsum_pos := hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t (mgf (Y 0) P s)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (pow_nonneg mgf_nonneg n)
      (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n)) hsum_pos.summable]
  exact ENNReal.ofReal_lt_top

/-- Conditioning series expansion for the moment generating function of
`frGenCompoundRV N Y`:
`J_{\mu,\nu}^{\gamma,\sigma}(s, t) = \sum_{n=0}^\infty g(s)^n P_{\mu,\nu}^{\gamma,\sigma}(n, t)`
where `g(s) = mgf (Y 0) P s`. -/
theorem hasSum_mgf_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    {s : ℝ} (hs : s ∈ integrableExpSet (Y 0) P) :
    HasSum (fun n : ℕ ↦ (mgf (Y 0) P s) ^ n * frGenCountProb μ ν γ σ lam t n)
      (mgf (frGenCompoundRV N Y) P s) := by
  have huniv : (⋃ n : ℕ, N ⁻¹' {n}) = Set.univ := by
    ext ω
    simp
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (N ⁻¹' {m}) (N ⁻¹' {n}) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn ↦ hmn ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm hn
    exact hm.symm.trans hn
  have hint := integrable_exp_mul_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law
    hY_meas hY_indep hY_ident hNY_indep hs
  have hseries := hasSum_integral_iUnion (fun n ↦ hN_meas (measurableSet_singleton n)) hdisj
    hint.integrableOn
  rw [huniv, setIntegral_univ] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  exact (setIntegral_exp_mul_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas
    hY_indep hY_ident hNY_indep s n).symm

/-- Closed-form Prabhakar expression for the moment generating function of
`frGenCompoundRV N Y`:
`mgf (frGenCompoundRV N Y) P s = \Gamma(\nu) E_{\mu,\nu}^\gamma(\lambda t^\sigma (g(s) - 1))`. -/
theorem mgf_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    {s : ℝ} (hs : s ∈ integrableExpSet (Y 0) P) :
    mgf (frGenCompoundRV N Y) P s =
      Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (mgf (Y 0) P s - 1)) :=
  (hasSum_mgf_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas hY_indep hY_ident
    hNY_indep hs).unique (hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t (mgf (Y 0) P s))

/-- Interior exponential-integrability at `0` transfers from `Y 0` to `frGenCompoundRV N Y`. -/
theorem zero_mem_interior_integrableExpSet_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    (h0 : 0 ∈ interior (integrableExpSet (Y 0) P)) :
    0 ∈ interior (integrableExpSet (frGenCompoundRV N Y) P) :=
  interior_mono (fun _ hs ↦ integrable_exp_mul_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas
    hN_law hY_meas hY_indep hY_ident hNY_indep hs) h0

/-- Higher-order moment recovery from derivatives of the compound MGF at `0`:
when `0 ∈ interior (integrableExpSet (Y 0) P)`, `0 ∈ interior (integrableExpSet X P)` and
`\frac{d^k}{ds^k} J_{\mu,\nu}^{\gamma,\sigma}(s, t)|_{s=0} = \int X^k\, d\mathbb{P}`. -/
theorem iteratedDeriv_mgf_frGenCompoundRV_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    (h0 : 0 ∈ interior (integrableExpSet (Y 0) P)) (k : ℕ) :
    0 ∈ interior (integrableExpSet (frGenCompoundRV N Y) P) ∧
      iteratedDeriv k (mgf (frGenCompoundRV N Y) P) 0 =
        ∫ ω, (frGenCompoundRV N Y ω) ^ k ∂P := by
  have h0X := zero_mem_interior_integrableExpSet_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas
    hN_law hY_meas hY_indep hY_ident hNY_indep h0
  exact ⟨h0X, iteratedDeriv_mgf_zero h0X k⟩

/-- Mean of the fractional generalized compound process:
`\int X_{\mu,\nu}^{\gamma,\sigma}(t)\, d\mathbb{P} = \frac{d}{ds} J(s, t)|_{s=0} =
(\int Y_0\, d\mathbb{P}) \gamma \Gamma(\nu) \frac{\lambda t^\sigma}{\Gamma(\mu + \nu)}`. -/
theorem integral_frGenCompoundRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    (h0 : 0 ∈ interior (integrableExpSet (Y 0) P)) :
    ∫ ω, frGenCompoundRV N Y ω ∂P = deriv (mgf (frGenCompoundRV N Y) P) 0 ∧
      deriv (mgf (frGenCompoundRV N Y) P) 0 =
        (∫ ω, Y 0 ω ∂P) * (γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν)) := by
  have h0X := zero_mem_interior_integrableExpSet_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas
    hN_law hY_meas hY_indep hY_ident hNY_indep h0
  refine ⟨(deriv_mgf_zero h0X).symm, ?_⟩
  have hev : mgf (frGenCompoundRV N Y) P =ᶠ[𝓝 0]
      fun u ↦ Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (mgf (Y 0) P u - 1)) := by
    filter_upwards [isOpen_interior.eventually_mem h0] with u hu
    exact mgf_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas hY_indep hY_ident
      hNY_indep (interior_subset hu)
  rw [hev.deriv_eq]
  have hg : HasDerivAt (mgf (Y 0) P) (∫ ω, Y 0 ω ∂P) 0 := by
    simpa using hasDerivAt_mgf h0
  have harg : HasDerivAt (fun u ↦ lam * t ^ σ * (mgf (Y 0) P u - 1))
      (lam * t ^ σ * (∫ ω, Y 0 ω ∂P)) 0 :=
    (hg.sub_const 1).const_mul (lam * t ^ σ)
  have harg0 : lam * t ^ σ * (mgf (Y 0) P 0 - 1) = 0 := by
    simp
  have hprab : HasDerivAt (Real.prabhakar μ ν γ)
      (γ * Real.prabhakar μ (μ + ν) (γ + 1) (lam * t ^ σ * (mgf (Y 0) P 0 - 1)))
      (lam * t ^ σ * (mgf (Y 0) P 0 - 1)) :=
    Real.hasDerivAt_prabhakar hμ0 ν γ _
  have hcomp := (hprab.comp 0 harg).const_mul (Real.Gamma ν)
  change deriv (fun y ↦ Real.Gamma ν * (Real.prabhakar μ ν γ ∘
    fun u ↦ lam * t ^ σ * (mgf (Y 0) P u - 1)) y) 0 = _
  rw [hcomp.deriv, harg0, Real.prabhakar_zero]
  ring

/-- Direct Wald-type expectation identity for the fractional generalized compound process. -/
theorem integral_frGenCompoundRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    {N : Ω → ℕ} (hN_meas : Measurable N) (hN_law : P.map N = frGenCountMeasure μ ν γ σ lam t)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hNY_indep : IndepFun N (fun ω i ↦ Y i ω) P)
    (h0 : 0 ∈ interior (integrableExpSet (Y 0) P)) :
    ∫ ω, frGenCompoundRV N Y ω ∂P =
      (∫ ω, Y 0 ω ∂P) * (γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν)) :=
  (integral_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas hY_indep hY_ident
    hNY_indep h0).1.trans
    (integral_frGenCompoundRV hμ0 hμ1 hγ hν hlam ht σ hN_meas hN_law hY_meas hY_indep hY_ident
      hNY_indep h0).2

/-! ### Non-Degenerate Intended-Domain Witness Probability Space -/

/-- Product probability measure on `ℕ × (ℕ → Bool)` combining the non-Poisson fractional
generalized counting law `(1/2, 2, 3, 1/2, 2, 4)` with an i.i.d. Rademacher sequence. -/
def compoundWitnessMeasure : Measure (ℕ × (ℕ → Bool)) :=
  (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4).prod
    (Measure.infinitePi fun _ : ℕ ↦
      bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval))

/-- Counting component `N(ω) = ω.1` on the witness space `ℕ × (ℕ → Bool)`. -/
def compoundWitnessN (ω : ℕ × (ℕ → Bool)) : ℕ :=
  ω.1

/-- i.i.d. Rademacher step sequence `Y_i(ω) = if ω.2 i then 1 else -1` on `ℕ × (ℕ → Bool)`. -/
def compoundWitnessY (i : ℕ) (ω : ℕ × (ℕ → Bool)) : ℝ :=
  if ω.2 i then 1 else -1

/-- `compoundWitnessMeasure` is a probability measure. -/
theorem compoundWitness_isProbabilityMeasure :
    IsProbabilityMeasure compoundWitnessMeasure := by
  have hcount : IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
    witness_isProbabilityMeasure
  unfold compoundWitnessMeasure
  infer_instance

/-- The counting variable `compoundWitnessN` has law `frGenCountMeasure (1/2) 2 3 (1/2) 2 4`. -/
theorem compoundWitness_map_N :
    compoundWitnessMeasure.map compoundWitnessN = frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4 := by
  have hcount : IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
    witness_isProbabilityMeasure
  unfold compoundWitnessMeasure compoundWitnessN
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma compoundWitness_map_Y (i : ℕ) :
    compoundWitnessMeasure.map (compoundWitnessY i) =
      (bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)).map
        (fun b : Bool ↦ if b then (1 : ℝ) else -1) := by
  have hcount : IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
    witness_isProbabilityMeasure
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hstep_meas : Measurable step := measurable_of_finite step
  have hsnd : compoundWitnessMeasure.map Prod.snd =
      Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval) := by
    unfold compoundWitnessMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hcomp : compoundWitnessY i = (step ∘ Function.eval i) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (hstep_meas.comp (measurable_pi_apply i)) measurable_snd, hsnd,
    ← Measure.map_map hstep_meas (measurable_pi_apply i), Measure.infinitePi_map_eval]

/-- The step sequence `compoundWitnessY` is mutually independent (`iIndepFun`). -/
theorem compoundWitness_iIndepFun_Y :
    iIndepFun compoundWitnessY compoundWitnessMeasure := by
  have hprob := compoundWitness_isProbabilityMeasure
  have hcount : IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
    witness_isProbabilityMeasure
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hstep_meas : Measurable step := measurable_of_finite step
  have hY_meas : ∀ i, Measurable (compoundWitnessY i) := fun i ↦
    hstep_meas.comp ((measurable_pi_apply i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas]
  have hsnd : compoundWitnessMeasure.map Prod.snd =
      Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval) := by
    unfold compoundWitnessMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hcomp1 : (fun ω : ℕ × (ℕ → Bool) ↦ fun i ↦ compoundWitnessY i ω) =
      (fun y : ℕ → Bool ↦ fun i ↦ (step ∘ Function.eval i) y) ∘ Prod.snd := rfl
  have hindep_pi := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval))
    (X := fun _ b ↦ step b) (fun _ ↦ hstep_meas)
  have hindep_pi' :
      Measure.map (fun y : ℕ → Bool ↦ fun i ↦ (step ∘ Function.eval i) y)
        (Measure.infinitePi fun _ : ℕ ↦
          bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)) =
      Measure.infinitePi fun i ↦
        Measure.map (step ∘ Function.eval i)
          (Measure.infinitePi fun _ : ℕ ↦
            bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i ↦ hstep_meas.comp (measurable_pi_apply i))).mp hindep_pi
  rw [hcomp1, ← Measure.map_map (measurable_pi_iff.mpr fun i ↦ hstep_meas.comp
    (measurable_pi_apply i)) measurable_snd, hsnd, hindep_pi']
  congrm Measure.infinitePi fun i ↦ ?_
  rw [← Measure.map_map hstep_meas (measurable_pi_apply i), Measure.infinitePi_map_eval,
    ← compoundWitness_map_Y i]

/-- Every step `compoundWitnessY i` is identically distributed to `compoundWitnessY 0`. -/
theorem compoundWitness_identDistrib_Y (i : ℕ) :
    IdentDistrib (compoundWitnessY i) (compoundWitnessY 0)
      compoundWitnessMeasure compoundWitnessMeasure := by
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hstep_meas : Measurable step := measurable_of_finite step
  refine ⟨(hstep_meas.comp ((measurable_pi_apply i).comp measurable_snd)).aemeasurable,
    (hstep_meas.comp ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable, ?_⟩
  rw [compoundWitness_map_Y i, compoundWitness_map_Y 0]

/-- The counting variable `compoundWitnessN` is independent of the step sequence
`compoundWitnessY`. -/
theorem compoundWitness_indepFun_N_Y :
    IndepFun compoundWitnessN (fun ω i ↦ compoundWitnessY i ω) compoundWitnessMeasure := by
  have hcount : IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
    witness_isProbabilityMeasure
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hstep_meas : Measurable step := measurable_of_finite step
  exact indepFun_prod measurable_id
    (measurable_pi_iff.mpr fun i ↦ hstep_meas.comp (measurable_pi_apply i))

/-- Exponential integrability of `compoundWitnessY 0` holds for every `s : ℝ`. -/
theorem compoundWitness_integrableExpSet_Y_eq_univ :
    integrableExpSet (compoundWitnessY 0) compoundWitnessMeasure = Set.univ := by
  have hprob := compoundWitness_isProbabilityMeasure
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hY0_meas : Measurable (compoundWitnessY 0) :=
    (measurable_of_finite step).comp ((measurable_pi_apply 0).comp measurable_snd)
  ext s
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine Integrable.of_bound ((hY0_meas.const_mul s).exp.aestronglyMeasurable) (Real.exp |s|) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have habs : |compoundWitnessY 0 ω| ≤ 1 := by
    unfold compoundWitnessY
    split_ifs <;> norm_num
  calc
    s * compoundWitnessY 0 ω ≤ |s * compoundWitnessY 0 ω| := le_abs_self _
    _ = |s| * |compoundWitnessY 0 ω| := abs_mul _ _
    _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |s| := mul_one _

/-- Moment generating function of a Rademacher step `compoundWitnessY 0`:
`mgf (compoundWitnessY 0) compoundWitnessMeasure s = Real.cosh s`. -/
theorem compoundWitness_mgf_Y (s : ℝ) :
    mgf (compoundWitnessY 0) compoundWitnessMeasure s = Real.cosh s := by
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hstep_meas : Measurable step := measurable_of_finite step
  have hY0_meas : Measurable (compoundWitnessY 0) :=
    hstep_meas.comp ((measurable_pi_apply 0).comp measurable_snd)
  rw [← mgf_id_map hY0_meas.aemeasurable, compoundWitness_map_Y 0,
    mgf_id_map hstep_meas.aemeasurable, mgf, integral_bernoulliMeasure]
  simp only [smul_eq_mul, step, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg_one, Real.cosh_eq]
  ring

/-- Closed-form MGF of the witness fractional generalized compound process:
`mgf (frGenCompoundRV compoundWitnessN compoundWitnessY) compoundWitnessMeasure s =
E_{1/2, 2}^3(4 (\cosh s - 1))`. -/
theorem compoundWitness_mgf_frGenCompoundRV (s : ℝ) :
    mgf (frGenCompoundRV compoundWitnessN compoundWitnessY) compoundWitnessMeasure s =
      Real.prabhakar (1 / 2) 2 3 (4 * (Real.cosh s - 1)) := by
  have hprob := compoundWitness_isProbabilityMeasure
  have hN_meas : Measurable compoundWitnessN := measurable_fst
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hY_meas : ∀ i, Measurable (compoundWitnessY i) := fun i ↦
    (measurable_of_finite step).comp ((measurable_pi_apply i).comp measurable_snd)
  have hs : s ∈ integrableExpSet (compoundWitnessY 0) compoundWitnessMeasure := by
    rw [compoundWitness_integrableExpSet_Y_eq_univ]
    trivial
  rw [mgf_frGenCompoundRV (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (1 / 2) hN_meas compoundWitness_map_N hY_meas
    compoundWitness_iIndepFun_Y compoundWitness_identDistrib_Y compoundWitness_indepFun_N_Y hs,
    compoundWitness_mgf_Y, Real.Gamma_two, one_mul]
  have h4 : (2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h4]

/-- Exact mean `0` of the symmetric Rademacher witness fractional generalized compound process. -/
theorem compoundWitness_integral_frGenCompoundRV :
    ∫ ω, frGenCompoundRV compoundWitnessN compoundWitnessY ω ∂compoundWitnessMeasure = 0 := by
  have hprob := compoundWitness_isProbabilityMeasure
  have hN_meas : Measurable compoundWitnessN := measurable_fst
  let step : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hY_meas : ∀ i, Measurable (compoundWitnessY i) := fun i ↦
    (measurable_of_finite step).comp ((measurable_pi_apply i).comp measurable_snd)
  have h0 : 0 ∈ interior (integrableExpSet (compoundWitnessY 0) compoundWitnessMeasure) := by
    rw [compoundWitness_integrableExpSet_Y_eq_univ]
    simp
  rw [integral_frGenCompoundRV_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (1 / 2) hN_meas compoundWitness_map_N hY_meas
    compoundWitness_iIndepFun_Y compoundWitness_identDistrib_Y compoundWitness_indepFun_N_Y h0]
  have hY0_mean : ∫ ω, compoundWitnessY 0 ω ∂compoundWitnessMeasure = 0 := by
    have h0' : 0 ∈ interior (integrableExpSet (compoundWitnessY 0) compoundWitnessMeasure) := h0
    rw [← deriv_mgf_zero h0']
    have hfun : mgf (compoundWitnessY 0) compoundWitnessMeasure = Real.cosh :=
      funext compoundWitness_mgf_Y
    rw [hfun, (Real.hasDerivAt_cosh 0).deriv, Real.sinh_zero]
  rw [hY0_mean, zero_mul]

/-! ### Section 6.3.1: Moments via Fractional Generalized Bell Polynomials and Stirling Numbers -/

/-- `m`-th raw moment of `frGenCountMeasure` expressed as the evaluation of the fractional
generalized Bell polynomial `B_{\mu,\nu}^\gamma(\lambda t^\sigma, m)`. -/
theorem integral_natCast_pow_eq_frGenBellPoly_eval {μ ν γ lam t : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    (m : ℕ) :
    ∫ n : ℕ, (n : ℝ) ^ m ∂frGenCountMeasure μ ν γ σ lam t =
      (frGenBellPoly μ ν γ m).eval (lam * t ^ σ) := by
  refine (hasSum_natCast_pow_mul_frGenCountProb hμ0 hμ1 hγ hν hlam ht σ m).unique ?_
  refine (hasSum_frGenBellPoly_eval hμ0 ν γ (lam * t ^ σ) m).congr_fun fun n ↦ ?_
  rw [frGenCountProb_def, neg_neg]

/-- `m`-th raw moment of `frGenCountMeasure` expanded in powers of `\lambda t^\sigma` with
fractional generalized Stirling numbers of the second kind as coefficients:
`\langle (n_{\mu,\nu}^{\gamma,\sigma})^m \rangle =
\sum_{l=0}^m S_{\mu,\nu}^\gamma(m, l) (\lambda t^\sigma)^l`. -/
theorem integral_natCast_pow_eq_sum_frGenStirlingSecond {μ ν γ lam t : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    (m : ℕ) :
    ∫ n : ℕ, (n : ℝ) ^ m ∂frGenCountMeasure μ ν γ σ lam t =
      ∑ l ∈ Finset.range (m + 1), frGenStirlingSecond μ ν γ m l * (lam * t ^ σ) ^ l := by
  rw [integral_natCast_pow_eq_frGenBellPoly_eval hμ0 hμ1 hγ hν hlam ht σ m, frGenBellPoly_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- Weighted series form of the Bell-Stirling moment identity (`\label{eq8.12}`–`\label{eq8.13}`)
holding for all `0 < \mu`:
`\sum_{n=0}^\infty n^m P_{\mu,\nu}^{\gamma,\sigma}(n, t) =
\sum_{l=0}^m S_{\mu,\nu}^\gamma(m, l) (\lambda t^\sigma)^l`. -/
theorem hasSum_natCast_pow_mul_frGenCountProb_eq_sum_frGenStirlingSecond {μ : ℝ} (hμ0 : 0 < μ)
    (ν γ σ lam t : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ m * frGenCountProb μ ν γ σ lam t n)
      (∑ l ∈ Finset.range (m + 1), frGenStirlingSecond μ ν γ m l * (lam * t ^ σ) ^ l) := by
  have hs := hasSum_frGenBellPoly_eval hμ0 ν γ (lam * t ^ σ) m
  have hrhs : (frGenBellPoly μ ν γ m).eval (lam * t ^ σ) =
      ∑ l ∈ Finset.range (m + 1), frGenStirlingSecond μ ν γ m l * (lam * t ^ σ) ^ l := by
    rw [frGenBellPoly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  rw [hrhs] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [frGenCountProb_def, neg_neg]

end Papers.arxiv_2301_07100
