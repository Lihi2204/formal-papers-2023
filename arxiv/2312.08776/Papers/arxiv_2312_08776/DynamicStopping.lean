module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunjing Ge, "Approximate Integer Solution
   Counts over Linear Arithmetic Constraints", arXiv:2312.08776,
   https://arxiv.org/abs/2312.08776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08776.PolytopeChain
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Stopping Criterion and `(ε, δ)`-Approximation Guarantees

This module formalizes Section 3.3 (Dynamic Stopping Criterion, `main.tex:595-750`) of Cunjing Ge,
*"Approximate Integer Solution Counts over Linear Arithmetic Constraints"* (`arXiv:2312.08776`).

## Main definitions

* `Papers.arxiv_2312_08776.exactStoppingCriterion` and `approxStoppingCriterion`: Equations (4)
  (`eqn:bound`, `main.tex:617`) and (5) (`eqn:bound_approx`, `main.tex:638`).
* `Papers.arxiv_2312_08776.groupMean` and `sampleVarOfMean`: group-average estimator
  `rᵢ = (1 / N) ∑ⱼ rᵢⱼ` and variance estimator `vᵢ = ∑ⱼ (rᵢⱼ - rᵢ)² / (N (N - 1))`
  (`main.tex:625-635`).
* `Papers.arxiv_2312_08776.IsUniformLatticeSample` and `empiricalRatio`: uniform lattice
  sampling on `Pᵢ ∩ ℤⁿ` (as established by Theorem 1) and empirical hit ratio
  `rᵢ = |Pᵢ₊₁ ∩ Sᵢ| / |Sᵢ|`.

## Main results

* `Papers.arxiv_2312_08776.variance_prod_of_iIndepFun` and `relative_variance_prod_eq`:
  Equation (3) (`eqn:varr`, `main.tex:609-613`) for the variance of a product of mutually
  independent `L²` random variables.
* `Papers.arxiv_2312_08776.eps_delta_bound_of_variance_le`: Equation (4) Chebyshev guarantee
  (`eqn:bound`, `main.tex:614-621`).
* `Papers.arxiv_2312_08776.variance_groupMean_eq` and
  `integral_sampleVarOfMean_eq_variance_groupMean`: group-mean variance `Var(Rᵢ₁) / N` and
  exact unbiasedness `E[Vᵢ] = Var(Rᵢ)` (`main.tex:628-635`).
* `Papers.arxiv_2312_08776.empiricalRatio_tendsto_ae` and `empiricalProductRatio_tendsto_ae`:
  **Lemma 2** (`lem:bound1`, `main.tex:717-725`) — almost-sure convergence of `rᵢ` and
  `r = ∏ᵢ rᵢ` via the Strong Law of Large Numbers.
* `Papers.arxiv_2312_08776.stoppingCriterion_iff_of_scaled`,
  `approxStoppingRatio_div_exact_tendsto_ae`, and `exact_relVar_le_of_approxStoppingCriterion`:
  **Lemma 3** (`lem:bound2`, `main.tex:727-743`) — exact scale-invariance, almost-sure asymptotic
  equivalence of Equations (4) and (5), and quantitative perturbation stability.
* `Papers.arxiv_2312_08776.alc_eps_delta_bound_exact`, `alc_eps_delta_bound_approx`,
  `alc_bernoulli_eps_delta_bound`, and `alc_bernoulli_eps_delta_bound_of_ratioBounds`:
  **Theorem 3** (`thm:bound2`, `main.tex:746-749`) — exact and approximate `(ε, δ)`-bounds for
  the ALC estimator `|P₀ ∩ ℤⁿ| · ∏ᵢ Rᵢ`.
* `Papers.arxiv_2312_08776.alg3_pseudocode_sq_typo_witness`,
  `finite_sample_approx_stopping_gap_witness`, and `alc_exampleChain_witness`: formalization-note
  and joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2312_08776

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal

/-! ### Equation (3): Variance of a product of independent random variables (`main.tex:609-613`) -/

section ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem memLp_two_finset_prod_of_iIndepFun {ι : Type*}
    {R : ι → Ω → ℝ} (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ) (s : Finset ι) :
    MemLp (fun ω ↦ ∏ i ∈ s, R i ω) 2 μ := by
  classical
  have hSqIndep : iIndepFun (fun i ω ↦ (R i ω) ^ 2) μ :=
    hIndep.comp (fun _ (x : ℝ) ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hSqMeas : ∀ i, AEMeasurable (fun ω ↦ (R i ω) ^ 2) μ := fun i ↦
    (hL2 i).aestronglyMeasurable.aemeasurable.pow_const 2
  induction s using Finset.induction_on with
  | empty =>
    simpa using memLp_const (1 : ℝ)
  | @insert i s hi ih =>
    have hProdMeas : AEStronglyMeasurable (fun ω ↦ ∏ j ∈ insert i s, R j ω) μ := by
      have heq : (fun ω ↦ ∏ j ∈ insert i s, R j ω) =
          fun ω ↦ R i ω * ∏ j ∈ s, R j ω := by
        ext ω
        exact Finset.prod_insert hi
      rw [heq]
      exact (hL2 i).aestronglyMeasurable.mul ih.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hProdMeas]
    have hSqEq : (fun ω ↦ (∏ j ∈ insert i s, R j ω) ^ 2) =
        fun ω ↦ (∏ j ∈ s, (R j ω) ^ 2) * (R i ω) ^ 2 := by
      ext ω
      rw [Finset.prod_insert hi, mul_pow, mul_comm, Finset.prod_pow]
    rw [hSqEq]
    have hIndStep : IndepFun (∏ j ∈ s, fun ω ↦ (R j ω) ^ 2) (fun ω ↦ (R i ω) ^ 2) μ :=
      hSqIndep.indepFun_finsetProd_of_notMem₀ hSqMeas hi
    have hIntS : Integrable (∏ j ∈ s, fun ω ↦ (R j ω) ^ 2) μ := by
      have hfun : (∏ j ∈ s, fun ω ↦ (R j ω) ^ 2) = fun ω ↦ (∏ j ∈ s, R j ω) ^ 2 := by
        ext ω
        simp [Finset.prod_pow]
      rw [hfun]
      exact ih.integrable_sq
    have hIntI : Integrable (fun ω ↦ (R i ω) ^ 2) μ := (hL2 i).integrable_sq
    have hMul := hIndStep.integrable_mul hIntS hIntI
    have hFunEq : ((∏ j ∈ s, fun ω ↦ (R j ω) ^ 2) * fun ω ↦ (R i ω) ^ 2) =
        fun ω ↦ (∏ j ∈ s, (R j ω) ^ 2) * (R i ω) ^ 2 := by
      ext ω
      simp [Finset.prod_apply]
    rwa [hFunEq] at hMul

/-- The finite product of mutually independent `L²` real random variables lies in `L²`. -/
theorem memLp_two_prod_of_iIndepFun {l : ℕ} {R : Fin l → Ω → ℝ}
    (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ) :
    MemLp (fun ω ↦ ∏ i : Fin l, R i ω) 2 μ :=
  memLp_two_finset_prod_of_iIndepFun hIndep hL2 Finset.univ

private theorem prod_add_sq_sub_sq_div_sq {l : ℕ} (v e : Fin l → ℝ) (he : ∀ i, e i ≠ 0) :
    ((∏ i : Fin l, (v i + e i ^ 2)) - (∏ i : Fin l, e i) ^ 2) / (∏ i : Fin l, e i) ^ 2 =
      (∏ i : Fin l, (1 + v i / e i ^ 2)) - 1 := by
  have hProdNe : (∏ i : Fin l, e i) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ he i)
  rw [sub_div, div_self hProdNe, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi2 : e i ^ 2 ≠ 0 := pow_ne_zero 2 (he i)
  rw [add_div, div_self hi2, add_comm]

/-- **Equation (3)** (`eqn:varr`, `main.tex:609-613`): for mutually independent `L²` random
variables `R₀, ..., R_{l-1}` with `R = ∏ᵢ Rᵢ`,
`Var(R) = ∏ᵢ (Var(Rᵢ) + E(Rᵢ)²) - ∏ᵢ E(Rᵢ)²`. -/
theorem variance_prod_of_iIndepFun {l : ℕ} {R : Fin l → Ω → ℝ}
    (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ) :
    Var[fun ω ↦ ∏ i : Fin l, R i ω; μ] =
      (∏ i : Fin l, (Var[R i; μ] + μ[R i] ^ 2)) - ∏ i : Fin l, μ[R i] ^ 2 := by
  have hProdL2 : MemLp (fun ω ↦ ∏ i : Fin l, R i ω) 2 μ :=
    memLp_two_prod_of_iIndepFun hIndep hL2
  have hSqIndep : iIndepFun (fun i ω ↦ (R i ω) ^ 2) μ :=
    hIndep.comp (fun _ (x : ℝ) ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hMeas : ∀ i, AEStronglyMeasurable (R i) μ := fun i ↦ (hL2 i).aestronglyMeasurable
  have hSqMeas : ∀ i, AEStronglyMeasurable (fun ω ↦ (R i ω) ^ 2) μ := fun i ↦
    ((hL2 i).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
  have hEProd : μ[fun ω ↦ ∏ i : Fin l, R i ω] = ∏ i : Fin l, μ[R i] :=
    hIndep.integral_fun_prod_eq_prod_integral hMeas
  have hESqProd : μ[fun ω ↦ (∏ i : Fin l, R i ω) ^ 2] =
      ∏ i : Fin l, μ[fun ω ↦ (R i ω) ^ 2] := by
    have hpow : (fun ω ↦ (∏ i : Fin l, R i ω) ^ 2) = fun ω ↦ ∏ i : Fin l, (R i ω) ^ 2 := by
      ext ω
      exact (Finset.prod_pow (s := Finset.univ) (f := fun i ↦ R i ω) (n := 2)).symm
    rw [hpow]
    exact hSqIndep.integral_fun_prod_eq_prod_integral hSqMeas
  have hFactor : ∀ i : Fin l, μ[fun ω ↦ (R i ω) ^ 2] = Var[R i; μ] + μ[R i] ^ 2 := fun i ↦ by
    have hv := variance_eq_sub (hL2 i)
    have hsq : μ[R i ^ 2] = μ[fun ω ↦ (R i ω) ^ 2] := rfl
    linarith
  rw [variance_eq_sub hProdL2]
  have hsq_eq : μ[(fun ω ↦ ∏ i : Fin l, R i ω) ^ 2] = μ[fun ω ↦ (∏ i : Fin l, R i ω) ^ 2] := rfl
  rw [hsq_eq, hESqProd, hEProd, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ hFactor i

/-- Relative-variance factorization of Equation (3): when `E(Rᵢ) ≠ 0` for all `i`,
`Var(R) / E(R)² = ∏ᵢ (1 + Var(Rᵢ) / E(Rᵢ)²) - 1`. -/
theorem relative_variance_prod_eq {l : ℕ} {R : Fin l → Ω → ℝ}
    (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ) (hMean : ∀ i, μ[R i] ≠ 0) :
    Var[fun ω ↦ ∏ i : Fin l, R i ω; μ] / (μ[fun ω ↦ ∏ i : Fin l, R i ω]) ^ 2 =
      (∏ i : Fin l, (1 + Var[R i; μ] / μ[R i] ^ 2)) - 1 := by
  have hEProd : μ[fun ω ↦ ∏ i : Fin l, R i ω] = ∏ i : Fin l, μ[R i] :=
    hIndep.integral_fun_prod_eq_prod_integral fun i ↦ (hL2 i).aestronglyMeasurable
  rw [variance_prod_of_iIndepFun hIndep hL2, hEProd, Finset.prod_pow]
  exact prod_add_sq_sub_sq_div_sq (fun i ↦ Var[R i; μ]) (fun i ↦ μ[R i]) hMean

end ProductVariance

/-! ### Equation (4): Chebyshev inequality & exact stopping criterion (`main.tex:614-621`) -/

section ChebyshevCriterion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact stopping criterion of Equation (4) (`eqn:bound`, `main.tex:617`):
`∏ᵢ (vᵢ + eᵢ²) - (∏ᵢ eᵢ)² ≤ δ · ε² · (∏ᵢ eᵢ)²`. -/
def exactStoppingCriterion {l : ℕ} (vTrue eTrue : Fin l → ℝ) (ε δ : ℝ) : Prop :=
  (∏ i : Fin l, (vTrue i + eTrue i ^ 2)) - (∏ i : Fin l, eTrue i) ^ 2 ≤
    δ * ε ^ 2 * (∏ i : Fin l, eTrue i) ^ 2

/-- Approximate stopping criterion of Equation (5) (`eqn:bound_approx`, `main.tex:638`):
`∏ᵢ (vᵢ + rᵢ²) - (∏ᵢ rᵢ)² ≤ δ · ε² · (∏ᵢ rᵢ)²`. -/
def approxStoppingCriterion {l : ℕ} (vEst rEst : Fin l → ℝ) (ε δ : ℝ) : Prop :=
  (∏ i : Fin l, (vEst i + rEst i ^ 2)) - (∏ i : Fin l, rEst i) ^ 2 ≤
    δ * ε ^ 2 * (∏ i : Fin l, rEst i) ^ 2

/-- Chebyshev's relative-error tail inequality (`main.tex:616`):
`Prob(|(R - E(R)) / E(R)| ≥ ε) ≤ Var(R) / (ε² · E(R)²)`. -/
theorem chebyshev_rel_error_le {R : Ω → ℝ} (hL2 : MemLp R 2 μ) {ε : ℝ} (hε : 0 < ε)
    (hMean : 0 < μ[R]) :
    μ.real {ω | ε ≤ |(R ω - μ[R]) / μ[R]|} ≤ Var[R; μ] / (ε ^ 2 * μ[R] ^ 2) := by
  have hc_pos : 0 < ε * μ[R] := mul_pos hε hMean
  have hset : {ω | ε ≤ |(R ω - μ[R]) / μ[R]|} = {ω | ε * μ[R] ≤ |R ω - μ[R]|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hMean, le_div_iff₀ hMean]
  rw [hset, Measure.real_def]
  have hcheb := meas_ge_le_variance_div_sq hL2 hc_pos
  have hnonneg : 0 ≤ Var[R; μ] / (ε * μ[R]) ^ 2 :=
    div_nonneg (variance_nonneg R μ) (sq_nonneg _)
  have hreal := ENNReal.toReal_le_of_le_ofReal hnonneg hcheb
  have hsq : (ε * μ[R]) ^ 2 = ε ^ 2 * μ[R] ^ 2 := mul_pow ε μ[R] 2
  rwa [hsq] at hreal

/-- **Equation (4)** `(ε, δ)`-guarantee (`eqn:bound`, `main.tex:616-620`): if
`Var(R) ≤ δ · ε² · E(R)²`, then `R` lies in `[(1 - ε) E(R), (1 + ε) E(R)]` with probability at
least `1 - δ`. -/
theorem eps_delta_bound_of_variance_le {R : Ω → ℝ} (hL2 : MemLp R 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hMean : 0 < μ[R])
    (hVar : Var[R; μ] ≤ δ * ε ^ 2 * μ[R] ^ 2) :
    1 - δ ≤ μ.real {ω | (1 - ε) * μ[R] ≤ R ω ∧ R ω ≤ (1 + ε) * μ[R]} := by
  have hbad_le : μ.real {ω | ε ≤ |(R ω - μ[R]) / μ[R]|} ≤ δ := by
    calc
      μ.real {ω | ε ≤ |(R ω - μ[R]) / μ[R]|}
          ≤ Var[R; μ] / (ε ^ 2 * μ[R] ^ 2) := chebyshev_rel_error_le hL2 hε hMean
      _ ≤ (δ * ε ^ 2 * μ[R] ^ 2) / (ε ^ 2 * μ[R] ^ 2) :=
        div_le_div_of_nonneg_right hVar (by positivity)
      _ = δ := by
        have hpos : ε ^ 2 * μ[R] ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hMean)).ne'
        field_simp [hpos]
  let good : Set Ω := {ω | (1 - ε) * μ[R] ≤ R ω ∧ R ω ≤ (1 + ε) * μ[R]}
  let bad : Set Ω := {ω | ε ≤ |(R ω - μ[R]) / μ[R]|}
  have hcov : Set.univ ⊆ good ∪ bad := by
    intro ω _
    by_cases h : ε ≤ |(R ω - μ[R]) / μ[R]|
    · exact Or.inr h
    · left
      push Not at h
      rw [abs_div, abs_of_pos hMean, div_lt_iff₀ hMean, abs_lt] at h
      exact ⟨by linarith, by linarith⟩
  have hmeas_sum : 1 ≤ μ.real good + μ.real bad := by
    have h1 : (1 : ℝ≥0∞) ≤ μ good + μ bad := by
      calc
        (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ ≤ μ (good ∪ bad) := measure_mono hcov
        _ ≤ μ good + μ bad := measure_union_le good bad
    have hfin_good : μ good ≠ ⊤ := measure_ne_top μ good
    have hfin_bad : μ bad ≠ ⊤ := measure_ne_top μ bad
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_good, hfin_bad⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add hfin_good hfin_bad] at hto
    simpa [Measure.real_def] using hto
  linarith

end ChebyshevCriterion

/-! ### Group-splitting variance and unbiased estimator (`main.tex:625-635`) -/

section GroupVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Average `Rᵢ = (1 / N) ∑_{j=1}^N Rᵢⱼ` of `N` group estimators (`main.tex:625-630`). -/
noncomputable def groupMean {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j : Fin N, X j ω) / N

/-- Sample-variance estimator of the mean `vᵢ = ∑_{j=1}^N (rᵢⱼ - rᵢ)² / (N (N - 1))`
(`main.tex:635`). -/
noncomputable def sampleVarOfMean {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j : Fin N, (X j ω - groupMean X ω) ^ 2) / ((N : ℝ) * ((N : ℝ) - 1))

private theorem sum_sq_sub_mean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    let m : ℝ := (∑ j : Fin N, x j) / N
    ∑ j : Fin N, (x j - m) ^ 2 = (∑ j : Fin N, x j ^ 2) - (N : ℝ) * m ^ 2 := by
  intro m
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_eq : ∑ j : Fin N, x j = (N : ℝ) * m := by
    simp [m, mul_div_cancel₀ _ hN0]
  calc
    ∑ j : Fin N, (x j - m) ^ 2
        = ∑ j : Fin N, (x j ^ 2 - 2 * m * x j + m ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin N, x j ^ 2) - 2 * m * (∑ j : Fin N, x j) + (N : ℝ) * m ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ j : Fin N, x j ^ 2) - (N : ℝ) * m ^ 2 := by
          rw [hsum_eq]
          ring

omit [IsProbabilityMeasure μ] in
/-- Variance of the mean of `N ≥ 1` pairwise independent identically distributed `L²` group
estimators (`main.tex:628-631`): `Var(Rᵢ) = Var(Rᵢ₁) / N`. -/
theorem variance_groupMean_eq {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hL2 : MemLp (X ⟨0, hN⟩) 2 μ)
    (hPair : Pairwise fun j k ↦ X j ⟂ᵢ[μ] X k)
    (hIdent : ∀ j : Fin N, IdentDistrib (X j) (X ⟨0, hN⟩) μ μ) :
    Var[groupMean X; μ] = Var[X ⟨0, hN⟩; μ] / N := by
  have hAllL2 : ∀ j : Fin N, MemLp (X j) 2 μ := fun j ↦ (hIdent j).symm.memLp_snd hL2
  have hVarEq : ∀ j : Fin N, Var[X j; μ] = Var[X ⟨0, hN⟩; μ] := fun j ↦ (hIdent j).variance_eq
  have hGroupEq : groupMean X = fun ω ↦ ((N : ℝ)⁻¹) * (∑ j : Fin N, X j) ω := by
    ext ω
    simp [groupMean, div_eq_inv_mul]
  rw [hGroupEq, variance_const_mul, IndepFun.variance_sum (fun j _ ↦ hAllL2 j)
    (fun j _ k _ hjk ↦ hPair hjk)]
  simp_rw [hVarEq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Exact unbiasedness of the group sample-variance estimator `Vᵢ` (`main.tex:631-635`):
for `N ≥ 2` pairwise independent identically distributed `L²` group estimators,
`E[∑ⱼ (Rᵢⱼ - Rᵢ)² / (N (N - 1))] = Var(Rᵢ) = Var(Rᵢ₁) / N`. -/
theorem integral_sampleVarOfMean_eq_variance_groupMean {N : ℕ} (hN : 2 ≤ N)
    {X : Fin N → Ω → ℝ} (hL2 : MemLp (X ⟨0, by omega⟩) 2 μ)
    (hPair : Pairwise fun j k ↦ X j ⟂ᵢ[μ] X k)
    (hIdent : ∀ j : Fin N, IdentDistrib (X j) (X ⟨0, by omega⟩) μ μ) :
    μ[sampleVarOfMean X] = Var[groupMean X; μ] := by
  have hNpos : 0 < N := by omega
  have hAllL2 : ∀ j : Fin N, MemLp (X j) 2 μ := fun j ↦ (hIdent j).symm.memLp_snd hL2
  have hMeanEq : ∀ j : Fin N, μ[X j] = μ[X ⟨0, hNpos⟩] := fun j ↦ (hIdent j).integral_eq
  have hSqInt : ∀ j : Fin N, Integrable (fun ω ↦ (X j ω) ^ 2) μ := fun j ↦ (hAllL2 j).integrable_sq
  have hSqEq : ∀ j : Fin N, μ[fun ω ↦ (X j ω) ^ 2] =
      Var[X ⟨0, hNpos⟩; μ] + μ[X ⟨0, hNpos⟩] ^ 2 := fun j ↦ by
    have hv := variance_eq_sub (hAllL2 j)
    have hve : Var[X j; μ] = Var[X ⟨0, hNpos⟩; μ] := (hIdent j).variance_eq
    have hme : μ[X j] = μ[X ⟨0, hNpos⟩] := hMeanEq j
    have hsq : μ[X j ^ 2] = μ[fun ω ↦ (X j ω) ^ 2] := rfl
    rw [hve, hme, hsq] at hv
    linarith
  have hBarL2 : MemLp (groupMean X) 2 μ := by
    have hsum : MemLp (∑ j : Fin N, X j) 2 μ := memLp_finsetSum' Finset.univ fun j _ ↦ hAllL2 j
    have heq : groupMean X = (N : ℝ)⁻¹ • (∑ j : Fin N, X j) := by
      ext ω
      simp [groupMean, div_eq_inv_mul]
    rw [heq]
    exact hsum.const_smul _
  have hBarMean : μ[groupMean X] = μ[X ⟨0, hNpos⟩] := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    calc
      μ[groupMean X] = (∫ ω, ∑ j : Fin N, X j ω ∂μ) / N := by
        unfold groupMean
        exact integral_div _ _
      _ = (∑ j : Fin N, μ[X j]) / N := by
        rw [integral_finsetSum _ fun j _ ↦ (hAllL2 j).integrable one_le_two]
      _ = ((N : ℝ) * μ[X ⟨0, hNpos⟩]) / N := by
        simp [hMeanEq]
      _ = μ[X ⟨0, hNpos⟩] := mul_div_cancel_left₀ _ hN0
  have hBarVar : Var[groupMean X; μ] = Var[X ⟨0, hNpos⟩; μ] / N :=
    variance_groupMean_eq hNpos hL2 hPair hIdent
  have hBarSq : μ[fun ω ↦ (groupMean X ω) ^ 2] =
      Var[X ⟨0, hNpos⟩; μ] / N + μ[X ⟨0, hNpos⟩] ^ 2 := by
    have hv := variance_eq_sub hBarL2
    have hsq : μ[groupMean X ^ 2] = μ[fun ω ↦ (groupMean X ω) ^ 2] := rfl
    rw [hBarVar, hBarMean, hsq] at hv
    linarith
  have hFunEq : sampleVarOfMean X =
      fun ω ↦ ((∑ j : Fin N, (X j ω) ^ 2) - (N : ℝ) * (groupMean X ω) ^ 2) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
    ext ω
    unfold sampleVarOfMean groupMean
    rw [sum_sq_sub_mean hNpos (fun j ↦ X j ω)]
  rw [hFunEq, integral_div,
    integral_sub (integrable_finsetSum _ fun j _ ↦ hSqInt j)
      (hBarL2.integrable_sq.const_mul (N : ℝ)),
    integral_finsetSum _ fun j _ ↦ hSqInt j, integral_const_mul]
  simp_rw [hSqEq]
  rw [hBarSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hBarVar]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hN0, hN1]
  ring

end GroupVariance

/-! ### Lemma 2 (`lem:bound1`, `main.tex:717-725`): SLLN for uniform lattice ratio estimators -/

section Lemma2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Predicate expressing that `X : Ω → ℤⁿ` is a uniform lattice sample on `P ∩ ℤⁿ`
(matching the output distribution of Algorithm 1 proved in Theorem 1). -/
def IsUniformLatticeSample {n : ℕ} (P : Set (Fin n → ℝ))
    (X : Ω → (Fin n → ℤ)) (μ : Measure Ω) : Prop :=
  AEMeasurable X μ ∧
  (∀ᵐ ω ∂μ, X ω ∈ latticePoints P) ∧
  ∀ p ∈ latticePoints P, μ {ω | X ω = p} = (latticeCount P : ℝ≥0∞)⁻¹

/-- Empirical hit ratio `rᵢ = |Pᵢ₊₁ ∩ Sᵢ| / |Sᵢ|` computed from the first `M` lattice samples
(`main.tex:598, 655`). -/
noncomputable def empiricalRatio {n : ℕ} (Q : Set (Fin n → ℝ))
    (X : ℕ → Ω → (Fin n → ℤ)) (M : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range M, (latticePoints Q).indicator (fun _ ↦ (1 : ℝ)) (X k ω)) / M

private noncomputable def hitIndicator {n : ℕ} (Q : Set (Fin n → ℝ))
    (X : Ω → (Fin n → ℤ)) (ω : Ω) : ℝ :=
  (latticePoints Q).indicator (fun _ ↦ (1 : ℝ)) (X ω)

private theorem measurable_hitIndicator_map {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQfin : (latticePoints Q).Finite) :
    Measurable (fun p : Fin n → ℤ ↦ (latticePoints Q).indicator (fun _ ↦ (1 : ℝ)) p) :=
  measurable_const.indicator hQfin.countable.measurableSet

omit [IsProbabilityMeasure μ] in
private theorem nullMeasurableSet_preimage_of_aemeasurable {β : Type*} [MeasurableSpace β]
    {f : Ω → β} (hf : AEMeasurable f μ) {s : Set β} (hs : MeasurableSet s) :
    NullMeasurableSet (f ⁻¹' s) μ := by
  refine ⟨(hf.mk f) ⁻¹' s, hf.measurable_mk hs, ?_⟩
  filter_upwards [hf.ae_eq_mk] with ω hω
  change f ω ∈ s ↔ hf.mk f ω ∈ s
  rw [hω]

private theorem memLp_two_hitIndicator {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQfin : (latticePoints Q).Finite) {X : Ω → (Fin n → ℤ)} (hX : AEMeasurable X μ) :
    MemLp (hitIndicator Q X) 2 μ := by
  have hm : AEStronglyMeasurable (hitIndicator Q X) μ :=
    ((measurable_hitIndicator_map hQfin).comp_aemeasurable hX).aestronglyMeasurable
  refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all μ fun ω ↦ ?_) hm 2
  unfold hitIndicator
  by_cases h : X ω ∈ latticePoints Q
  · rw [Set.indicator_of_mem h]
    norm_num
  · rw [Set.indicator_of_notMem h]
    norm_num

omit [IsProbabilityMeasure μ] in
private theorem measure_preimage_latticePoints {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : Ω → (Fin n → ℤ)}
    (hUnif : IsUniformLatticeSample P X μ) :
    μ (X ⁻¹' latticePoints Q) = (latticeCount Q : ℝ≥0∞) / latticeCount P := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hpre_eq : X ⁻¹' latticePoints Q = ⋃ p ∈ hQfin.toFinset, {ω | X ω = p} := by
    ext ω
    simp
  rw [hpre_eq]
  have hmeas_fib : ∀ p ∈ hQfin.toFinset, NullMeasurableSet {ω | X ω = p} μ := fun p _ ↦
    nullMeasurableSet_preimage_of_aemeasurable hUnif.1 (MeasurableSet.singleton p)
  have hdisj :
      (hQfin.toFinset : Set (Fin n → ℤ)).Pairwise
        (Function.onFun (AEDisjoint μ) fun p ↦ {ω | X ω = p}) := by
    intro p _ q _ hpq
    have hd : Disjoint {ω | X ω = p} {ω | X ω = q} :=
      Set.disjoint_left.mpr fun ω hωp hωq ↦ hpq (hωp.symm.trans hωq)
    exact hd.aedisjoint
  rw [measure_biUnion_finset₀ hdisj hmeas_fib]
  have hsum : ∑ p ∈ hQfin.toFinset, μ {ω | X ω = p} =
      ∑ _p ∈ hQfin.toFinset, (latticeCount P : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun p hp ↦
      hUnif.2.2 p (latticePoints_mono hQP (hQfin.mem_toFinset.mp hp))
  rw [hsum, Finset.sum_const, nsmul_eq_mul, latticeCount_eq_toFinset_card hQfin, ← div_eq_mul_inv]

omit [IsProbabilityMeasure μ] in
private theorem integral_hitIndicator_eq_ratio {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : Ω → (Fin n → ℤ)}
    (hUnif : IsUniformLatticeSample P X μ) :
    μ[hitIndicator Q X] = (latticeCount Q : ℝ) / latticeCount P := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hQmeas : MeasurableSet (latticePoints Q) := hQfin.countable.measurableSet
  have hpre_meas : MeasurableSet (hUnif.1.mk X ⁻¹' latticePoints Q) :=
    hUnif.1.measurable_mk hQmeas
  have hae : hitIndicator Q X =ᵐ[μ]
      Set.indicator (hUnif.1.mk X ⁻¹' latticePoints Q) (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hUnif.1.ae_eq_mk] with ω hω
    classical
    simp [hitIndicator, Set.indicator, hω]
  have hmeas_eq : μ (hUnif.1.mk X ⁻¹' latticePoints Q) = μ (X ⁻¹' latticePoints Q) := by
    refine measure_congr ?_
    filter_upwards [hUnif.1.ae_eq_mk] with ω hω
    change hUnif.1.mk X ω ∈ latticePoints Q ↔ X ω ∈ latticePoints Q
    rw [hω]
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) hpre_meas, smul_eq_mul, mul_one,
    Measure.real_def, hmeas_eq, measure_preimage_latticePoints hQP hPfin hUnif,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private theorem variance_hitIndicator_eq {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : Ω → (Fin n → ℤ)}
    (hUnif : IsUniformLatticeSample P X μ) :
    let p : ℝ := (latticeCount Q : ℝ) / latticeCount P
    Var[hitIndicator Q X; μ] = p * (1 - p) := by
  intro p
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hL2 : MemLp (hitIndicator Q X) 2 μ := memLp_two_hitIndicator hQfin hUnif.1
  have hsq : hitIndicator Q X ^ 2 = hitIndicator Q X := by
    ext ω
    classical
    simp only [Pi.pow_apply, hitIndicator, Set.indicator]
    by_cases h : X ω ∈ latticePoints Q <;> simp [h]
  have hmean : μ[hitIndicator Q X] = p := integral_hitIndicator_eq_ratio hQP hPfin hUnif
  rw [variance_eq_sub hL2, hsq, hmean]
  ring

private theorem identDistrib_hitIndicator {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite)
    {X Y : Ω → (Fin n → ℤ)}
    (hX : IsUniformLatticeSample P X μ) (hY : IsUniformLatticeSample P Y μ) :
    IdentDistrib (hitIndicator Q X) (hitIndicator Q Y) μ μ := by
  classical
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hXm : AEMeasurable (hitIndicator Q X) μ :=
    (measurable_hitIndicator_map hQfin).comp_aemeasurable hX.1
  have hYm : AEMeasurable (hitIndicator Q Y) μ :=
    (measurable_hitIndicator_map hQfin).comp_aemeasurable hY.1
  refine ⟨hXm, hYm, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hXm hs, Measure.map_apply_of_aemeasurable hYm hs]
  have hpre_eq_meas : μ (X ⁻¹' latticePoints Q) = μ (Y ⁻¹' latticePoints Q) :=
    (measure_preimage_latticePoints hQP hPfin hX).trans
      (measure_preimage_latticePoints hQP hPfin hY).symm
  have hcompl_eq : μ (X ⁻¹' latticePoints Q)ᶜ = μ (Y ⁻¹' latticePoints Q)ᶜ := by
    have hXmQ : NullMeasurableSet (X ⁻¹' latticePoints Q) μ :=
      nullMeasurableSet_preimage_of_aemeasurable hX.1 hQfin.countable.measurableSet
    have hYmQ : NullMeasurableSet (Y ⁻¹' latticePoints Q) μ :=
      nullMeasurableSet_preimage_of_aemeasurable hY.1 hQfin.countable.measurableSet
    rw [prob_compl_eq_one_sub₀ hXmQ, prob_compl_eq_one_sub₀ hYmQ, hpre_eq_meas]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
  · have hEqX : hitIndicator Q X ⁻¹' s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_univ, iff_true]
      by_cases h : X ω ∈ latticePoints Q <;> simp [h, h1, h0]
    have hEqY : hitIndicator Q Y ⁻¹' s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_univ, iff_true]
      by_cases h : Y ω ∈ latticePoints Q <;> simp [h, h1, h0]
    rw [hEqX, hEqY]
  · have hEqX : hitIndicator Q X ⁻¹' s = X ⁻¹' latticePoints Q := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator]
      by_cases h : X ω ∈ latticePoints Q <;> simp [h, h1, h0]
    have hEqY : hitIndicator Q Y ⁻¹' s = Y ⁻¹' latticePoints Q := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator]
      by_cases h : Y ω ∈ latticePoints Q <;> simp [h, h1, h0]
    rw [hEqX, hEqY, hpre_eq_meas]
  · have hEqX : hitIndicator Q X ⁻¹' s = (X ⁻¹' latticePoints Q)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_compl_iff]
      by_cases h : X ω ∈ latticePoints Q <;> simp [h, h1, h0]
    have hEqY : hitIndicator Q Y ⁻¹' s = (Y ⁻¹' latticePoints Q)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_compl_iff]
      by_cases h : Y ω ∈ latticePoints Q <;> simp [h, h1, h0]
    rw [hEqX, hEqY, hcompl_eq]
  · have hEqX : hitIndicator Q X ⁻¹' s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_empty_iff_false, iff_false]
      by_cases h : X ω ∈ latticePoints Q <;> simp [h, h1, h0]
    have hEqY : hitIndicator Q Y ⁻¹' s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, hitIndicator, Set.indicator, Set.mem_empty_iff_false, iff_false]
      by_cases h : Y ω ∈ latticePoints Q <;> simp [h, h1, h0]
    rw [hEqX, hEqY]

/-- Exact unbiasedness of the empirical ratio estimator `rᵢ` for any `M ≥ 1` uniform lattice
samples in `Pᵢ ∩ ℤⁿ`. -/
theorem empiricalRatio_mean_eq {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : ℕ → Ω → (Fin n → ℤ)}
    (hUnif : ∀ k, IsUniformLatticeSample P (X k) μ) {M : ℕ} (hM : 0 < M) :
    μ[empiricalRatio Q X M] = (latticeCount Q : ℝ) / latticeCount P := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have heq : empiricalRatio Q X M =
      fun ω ↦ (∑ k ∈ Finset.range M, hitIndicator Q (X k) ω) / M := rfl
  rw [heq, integral_div, integral_finsetSum _ fun k _ ↦
    (memLp_two_hitIndicator hQfin (hUnif k).1).integrable one_le_two]
  simp_rw [integral_hitIndicator_eq_ratio hQP hPfin (hUnif _)]
  simp [mul_div_cancel_left₀ _ hM0]

/-- Exact `L²` membership of `empiricalRatio Q X M`. -/
theorem empiricalRatio_memLp_two {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : ℕ → Ω → (Fin n → ℤ)}
    (hMeas : ∀ k, AEMeasurable (X k) μ) (M : ℕ) :
    MemLp (empiricalRatio Q X M) 2 μ := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hsum : MemLp (∑ k ∈ Finset.range M, hitIndicator Q (X k)) 2 μ :=
    memLp_finsetSum' _ fun k _ ↦ memLp_two_hitIndicator hQfin (hMeas k)
  have heq : empiricalRatio Q X M = (M : ℝ)⁻¹ • (∑ k ∈ Finset.range M, hitIndicator Q (X k)) := by
    ext ω
    simp [empiricalRatio, hitIndicator, div_eq_inv_mul]
  rw [heq]
  exact hsum.const_smul _

/-- Exact Bernoulli variance of the empirical ratio estimator `rᵢ` over `M ≥ 1` pairwise
independent uniform lattice samples: `Var(rᵢ) = p (1 - p) / M`. -/
theorem empiricalRatio_variance_eq {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : ℕ → Ω → (Fin n → ℤ)}
    (hUnif : ∀ k, IsUniformLatticeSample P (X k) μ)
    (hIndep : Pairwise fun j k ↦ X j ⟂ᵢ[μ] X k) {M : ℕ} (hM : 0 < M) :
    let p : ℝ := (latticeCount Q : ℝ) / latticeCount P
    Var[empiricalRatio Q X M; μ] = p * (1 - p) / M := by
  intro p
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hIndHit : Pairwise fun j k ↦ hitIndicator Q (X j) ⟂ᵢ[μ] hitIndicator Q (X k) := fun j k hjk ↦
    (hIndep hjk).comp (measurable_hitIndicator_map hQfin) (measurable_hitIndicator_map hQfin)
  have heq : empiricalRatio Q X M =
      fun ω ↦ (M : ℝ)⁻¹ * (∑ k ∈ Finset.range M, hitIndicator Q (X k)) ω := by
    ext ω
    simp [empiricalRatio, hitIndicator, div_eq_inv_mul]
  rw [heq, variance_const_mul,
    IndepFun.variance_sum (fun k _ ↦ memLp_two_hitIndicator hQfin (hUnif k).1)
      (fun j _ k _ hjk ↦ hIndHit hjk)]
  have hvar : ∀ k, Var[hitIndicator Q (X k); μ] = p * (1 - p) := fun k ↦
    variance_hitIndicator_eq hQP hPfin (hUnif k)
  simp_rw [hvar]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- **Lemma 2** (`lem:bound1`, part 1, `main.tex:717-725`): if lattice samples in `Pᵢ ∩ ℤⁿ` are
pairwise independent and uniform (Theorem 1), then `rᵢ → |Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|` almost surely
as `|Sᵢ| → ∞`. -/
theorem empiricalRatio_tendsto_ae {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) {X : ℕ → Ω → (Fin n → ℤ)}
    (hUnif : ∀ k, IsUniformLatticeSample P (X k) μ)
    (hIndep : Pairwise fun j k ↦ X j ⟂ᵢ[μ] X k) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ empiricalRatio Q X M ω) atTop
      (𝓝 ((latticeCount Q : ℝ) / latticeCount P)) := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hYint : Integrable (hitIndicator Q (X 0)) μ :=
    (memLp_two_hitIndicator hQfin (hUnif 0).1).integrable one_le_two
  have hYind : Pairwise (Function.onFun (fun f g ↦ f ⟂ᵢ[μ] g) fun k ↦ hitIndicator Q (X k)) :=
    fun j k hjk ↦
      (hIndep hjk).comp (measurable_hitIndicator_map hQfin) (measurable_hitIndicator_map hQfin)
  have hYid : ∀ k, IdentDistrib (hitIndicator Q (X k)) (hitIndicator Q (X 0)) μ μ := fun k ↦
    identDistrib_hitIndicator hQP hPfin (hUnif k) (hUnif 0)
  have hslln := strong_law_ae_real (fun k ↦ hitIndicator Q (X k)) hYint hYind hYid
  rw [integral_hitIndicator_eq_ratio hQP hPfin (hUnif 0)] at hslln
  exact hslln

/-- **Lemma 2** (`lem:bound1`, part 2, `main.tex:717-725`): for a polytope chain
`P₀ ⊇ ... ⊇ Pₗ = P` with pairwise-independent uniform lattice sampling at each phase `i`,
`∏_{i=0}^{l-1} rᵢ → |P ∩ ℤⁿ| / |P₀ ∩ ℤⁿ|` almost surely as all sample counts `|Sᵢ| → ∞`. -/
theorem empiricalProductRatio_tendsto_ae {n : ℕ} (C : PolytopeChain n)
    {X : Fin C.length → ℕ → Ω → (Fin n → ℤ)}
    (hUnif : ∀ i k, IsUniformLatticeSample (C.poly i.castSucc) (X i k) μ)
    (hIndep : ∀ i, Pairwise fun j k ↦ X i j ⟂ᵢ[μ] X i k)
    {s : Fin C.length → ℕ → ℕ} (hs : ∀ i, Tendsto (s i) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ ∏ i : Fin C.length, empiricalRatio (C.poly i.succ) (X i) (s i t) ω) atTop
      (𝓝 ((latticeCount (C.poly (Fin.last C.length)) : ℝ) / latticeCount (C.poly 0))) := by
  have hall : ∀ i : Fin C.length, ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ ↦ empiricalRatio (C.poly i.succ) (X i) (s i t) ω) atTop
        (𝓝 (C.ratio i)) := fun i ↦ by
    filter_upwards [empiricalRatio_tendsto_ae (C.antitone i) (C.latticePoints_finite i.castSucc)
      (hUnif i) (hIndep i)] with ω hω
    rw [C.ratio_eq i]
    exact hω.comp (hs i)
  rw [← C.prod_ratios_eq]
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  exact tendsto_finsetProd Finset.univ fun i _ ↦ hω i

end Lemma2

/-! ### Lemma 3 (`lem:bound2`, `main.tex:727-743`): Scale-invariance, asymptotic & stable bounds -/

section Lemma3

/-- **Lemma 3** (`lem:bound2`, exact scale-invariance, `main.tex:733-742`): if `rᵢ = cᵢ · E(Rᵢ)`
and `vᵢ = cᵢ² · Var(Rᵢ)` for arbitrary nonzero scale factors `cᵢ ≠ 0` (regardless of how far
`r = ∏ᵢ rᵢ` differs from `E(R) = ∏ᵢ E(Rᵢ)`), then Equations (4) and (5) are identically
equivalent. -/
theorem stoppingCriterion_iff_of_scaled {l : ℕ} {vTrue eTrue vEst rEst c : Fin l → ℝ} {ε δ : ℝ}
    (hc : ∀ i, c i ≠ 0) (hr : ∀ i, rEst i = c i * eTrue i)
    (hv : ∀ i, vEst i = c i ^ 2 * vTrue i) :
    exactStoppingCriterion vTrue eTrue ε δ ↔ approxStoppingCriterion vEst rEst ε δ := by
  have hC_pos : 0 < (∏ i : Fin l, c i) ^ 2 :=
    sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i)
  have hprod_r :
      (∏ i : Fin l, rEst i) ^ 2 = (∏ i : Fin l, c i) ^ 2 * (∏ i : Fin l, eTrue i) ^ 2 := by
    have : ∏ i : Fin l, rEst i = (∏ i : Fin l, c i) * (∏ i : Fin l, eTrue i) := by
      simp_rw [hr]
      exact Finset.prod_mul_distrib
    rw [this, mul_pow]
  have hprod_v :
      ∏ i : Fin l, (vEst i + rEst i ^ 2) =
        (∏ i : Fin l, c i) ^ 2 * ∏ i : Fin l, (vTrue i + eTrue i ^ 2) := by
    have hfac : ∀ i : Fin l, vEst i + rEst i ^ 2 = c i ^ 2 * (vTrue i + eTrue i ^ 2) := fun i ↦ by
      rw [hv i, hr i]
      ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  unfold exactStoppingCriterion approxStoppingCriterion
  rw [hprod_v, hprod_r, ← mul_sub,
    show δ * ε ^ 2 * ((∏ i : Fin l, c i) ^ 2 * (∏ i : Fin l, eTrue i) ^ 2) =
      (∏ i : Fin l, c i) ^ 2 * (δ * ε ^ 2 * (∏ i : Fin l, eTrue i) ^ 2) by ring]
  exact (mul_le_mul_iff_right₀ hC_pos).symm

/-- Elementary Bernoulli inequality for real exponents `K ≥ 1`: `1 + K * x ≤ (1 + x) ^ K` for
`x ≥ 0`. -/
private theorem one_add_mul_le_rpow_of_one_le {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) :
    1 + K * x ≤ (1 + x) ^ K := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ K - (1 + K * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (K * ((1 + t) ^ (K - 1) - 1)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ K) (K * (1 + t) ^ (K - 1)) t := by
      have hcomp := HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (p := K)
        (Or.inl hpos.ne')
      simpa using hcomp
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + K * s) K t := by
      have hmul := (hasDerivAt_id t).const_mul K
      simpa using hmul.const_add 1
    have hsub := h1.sub h2
    have hval : K * (1 + t) ^ (K - 1) - K = K * ((1 + t) ^ (K - 1) - 1) := by ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      have h1le : (1 : ℝ) ≤ 1 + t := by linarith
      have hrpow_ge1 : (1 : ℝ) ≤ (1 + t) ^ (K - 1) :=
        Real.one_le_rpow h1le (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
  have h0le : g 0 ≤ g x := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [g, add_zero, Real.one_rpow, mul_zero, sub_self] at h0le
  linarith

private theorem finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (K : ℝ) :
    (∏ i ∈ s, f i) ^ K = ∏ i ∈ s, (f i) ^ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Lemma 3** (`lem:bound2`, quantitative perturbation stability): if each empirical relative
variance satisfies `vTrue i / eTrue i ^ 2 ≤ K * (vEst i / rEst i ^ 2)` for some `K ≥ 1`, then
the approximate stopping criterion (Equation (5)) implies an explicit upper bound
`(1 + δ · ε²) ^ K - 1` on the exact relative variance in Equation (4). -/
theorem exact_relVar_le_of_approxStoppingCriterion {l : ℕ}
    {vTrue eTrue vEst rEst : Fin l → ℝ} {ε δ K : ℝ}
    (hK : 1 ≤ K) (hvTrue : ∀ i, 0 ≤ vTrue i) (hvEst : ∀ i, 0 ≤ vEst i)
    (heTrue : ∀ i, eTrue i ≠ 0) (hrEst : ∀ i, rEst i ≠ 0)
    (hRel : ∀ i, vTrue i / eTrue i ^ 2 ≤ K * (vEst i / rEst i ^ 2))
    (hApprox : approxStoppingCriterion vEst rEst ε δ) :
    ((∏ i : Fin l, (vTrue i + eTrue i ^ 2)) - (∏ i : Fin l, eTrue i) ^ 2) /
        (∏ i : Fin l, eTrue i) ^ 2 ≤
      (1 + δ * ε ^ 2) ^ K - 1 := by
  have hProdR_pos : 0 < (∏ i : Fin l, rEst i) ^ 2 :=
    sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hrEst i)
  have hLHS :
      ((∏ i : Fin l, (vTrue i + eTrue i ^ 2)) - (∏ i : Fin l, eTrue i) ^ 2) /
          (∏ i : Fin l, eTrue i) ^ 2 =
        (∏ i : Fin l, (1 + vTrue i / eTrue i ^ 2)) - 1 :=
    prod_add_sq_sub_sq_div_sq vTrue eTrue heTrue
  have hEstProd :
      ∏ i : Fin l, (1 + vEst i / rEst i ^ 2) ≤ 1 + δ * ε ^ 2 := by
    have hdiv :
        ((∏ i : Fin l, (vEst i + rEst i ^ 2)) - (∏ i : Fin l, rEst i) ^ 2) /
            (∏ i : Fin l, rEst i) ^ 2 ≤ δ * ε ^ 2 := by
      rw [div_le_iff₀ hProdR_pos]
      exact hApprox
    have hrew := prod_add_sq_sub_sq_div_sq vEst rEst hrEst
    linarith
  have hEstNonneg : ∀ i : Fin l, 0 ≤ 1 + vEst i / rEst i ^ 2 := fun i ↦ by
    have : 0 ≤ vEst i / rEst i ^ 2 := div_nonneg (hvEst i) (sq_nonneg _)
    linarith
  have hStep :
      ∏ i : Fin l, (1 + vTrue i / eTrue i ^ 2) ≤
        (∏ i : Fin l, (1 + vEst i / rEst i ^ 2)) ^ K := by
    rw [finset_prod_rpow_eq Finset.univ _ (fun i _ ↦ hEstNonneg i) K]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · have : 0 ≤ vTrue i / eTrue i ^ 2 := div_nonneg (hvTrue i) (sq_nonneg _)
      linarith
    · calc
        1 + vTrue i / eTrue i ^ 2 ≤ 1 + K * (vEst i / rEst i ^ 2) := by linarith [hRel i]
        _ ≤ (1 + vEst i / rEst i ^ 2) ^ K :=
          one_add_mul_le_rpow_of_one_le hK (div_nonneg (hvEst i) (sq_nonneg _))
  have hProdNonneg : 0 ≤ ∏ i : Fin l, (1 + vEst i / rEst i ^ 2) :=
    Finset.prod_nonneg fun i _ ↦ hEstNonneg i
  have hPowMono :
      (∏ i : Fin l, (1 + vEst i / rEst i ^ 2)) ^ K ≤ (1 + δ * ε ^ 2) ^ K :=
    Real.rpow_le_rpow hProdNonneg hEstProd (by linarith)
  rw [hLHS]
  linarith

/-- First-order linearization of `N · (∏ᵢ (1 + aᵢ(N)) - 1)` when `N · aᵢ(N) → αᵢ`. -/
private theorem tendsto_nat_mul_prod_one_add_sub_one {ι : Type*}
    (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i ∈ s, Tendsto (fun N : ℕ ↦ (N : ℝ) * a i N) atTop (𝓝 (α i))) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ((∏ i ∈ s, (1 + a i N)) - 1)) atTop
      (𝓝 (∑ i ∈ s, α i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hs := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hi_lim := ha i (Finset.mem_insert_self i s)
    have hPs_sub : Tendsto (fun N : ℕ ↦ (∏ j ∈ s, (1 + a j N)) - 1) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) * ((N : ℝ) * ((∏ j ∈ s, (1 + a j N)) - 1)))
          atTop (𝓝 (0 * ∑ j ∈ s, α j)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hs
      rw [zero_mul] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    have hPs_one : Tendsto (fun N : ℕ ↦ ∏ j ∈ s, (1 + a j N)) atTop (𝓝 1) := by
      simpa using hPs_sub.add tendsto_const_nhds (b := (1 : ℝ))
    have hsum : Tendsto (fun N : ℕ ↦
        (N : ℝ) * ((∏ j ∈ s, (1 + a j N)) - 1) + ((N : ℝ) * a i N) * ∏ j ∈ s, (1 + a j N))
        atTop (𝓝 ((∑ j ∈ s, α j) + α i * 1)) :=
      hs.add (hi_lim.mul hPs_one)
    rw [mul_one, add_comm] at hsum
    rw [Finset.sum_insert hi]
    refine hsum.congr fun N ↦ ?_
    rw [Finset.prod_insert hi]
    ring

/-- Almost-sure convergence of `N · V(N) → Var(G₀)` for an i.i.d. `L²` sequence of group
estimators `G : ℕ → Ω → ℝ`. -/
theorem tendsto_nat_mul_sampleVarOfMean_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → ℝ} (hL2 : MemLp (G 0) 2 μ)
    (hIndep : Pairwise fun j k ↦ G j ⟂ᵢ[μ] G k)
    (hIdent : ∀ j, IdentDistrib (G j) (G 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ (N : ℝ) * sampleVarOfMean (fun j : Fin N ↦ G j.1) ω)
      atTop (𝓝 (Var[G 0; μ])) := by
  have hSLLN1 := strong_law_ae_real G (hL2.integrable one_le_two) hIndep hIdent
  have hSqIndep : Pairwise (Function.onFun (fun f g ↦ f ⟂ᵢ[μ] g) fun j ω ↦ (G j ω) ^ 2) :=
    fun j k hjk ↦ (hIndep hjk).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hSqIdent : ∀ j, IdentDistrib (fun ω ↦ (G j ω) ^ 2) (fun ω ↦ (G 0 ω) ^ 2) μ μ := fun j ↦
    (hIdent j).comp (measurable_id.pow_const 2)
  have hSLLN2 := strong_law_ae_real (fun j ω ↦ (G j ω) ^ 2) hL2.integrable_sq hSqIndep hSqIdent
  have hRatio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    simp only [sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp [hN0, hN1]
  filter_upwards [hSLLN1, hSLLN2] with ω hω1 hω2
  have hDiff : Tendsto
      (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) - 1)) *
        (((∑ j ∈ Finset.range N, (G j ω) ^ 2) / N) -
          ((∑ j ∈ Finset.range N, G j ω) / N) ^ 2))
      atTop (𝓝 (1 * (μ[fun ω ↦ (G 0 ω) ^ 2] - μ[G 0] ^ 2))) :=
    hRatio.mul (hω2.sub (hω1.pow 2))
  have hVar : 1 * (μ[fun ω ↦ (G 0 ω) ^ 2] - μ[G 0] ^ 2) = Var[G 0; μ] := by
    rw [one_mul, variance_eq_sub hL2]
    rfl
  rw [hVar] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsum1 : ∑ j : Fin N, G j.1 ω = ∑ j ∈ Finset.range N, G j ω :=
    Fin.sum_univ_eq_sum_range (fun j ↦ G j ω) N
  have hsum2 : ∑ j : Fin N, (G j.1 ω) ^ 2 = ∑ j ∈ Finset.range N, (G j ω) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ (G j ω) ^ 2) N
  unfold sampleVarOfMean groupMean
  dsimp only
  rw [sum_sq_sub_mean hNpos (fun j : Fin N ↦ G j.1 ω), hsum1, hsum2]
  field_simp [hN0, hN1]

/-- **Lemma 3** (`lem:bound2`, asymptotic almost-sure equivalence, `main.tex:727-743`):
for `l` phases with i.i.d. `L²` group estimators `G i : ℕ → Ω → ℝ` having positive means
`μᵢ = E[Gᵢ₀] > 0` and positive total relative variance `∑ᵢ Var(Gᵢ₀) / μᵢ² > 0`, as the number of
groups `N → ∞`, the ratio of the empirical stopping statistic in Equation (5) to the true relative
variance in Equation (4) converges almost surely to `1`. -/
theorem approxStoppingRatio_div_exact_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} {G : Fin l → ℕ → Ω → ℝ}
    (hL2 : ∀ i, MemLp (G i 0) 2 μ)
    (hIndep : ∀ i, Pairwise fun j k ↦ G i j ⟂ᵢ[μ] G i k)
    (hIdent : ∀ i j, IdentDistrib (G i j) (G i 0) μ μ)
    (hMean : ∀ i, 0 < μ[G i 0])
    (hVarPos : 0 < ∑ i : Fin l, Var[G i 0; μ] / μ[G i 0] ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦
        let rEst : Fin l → ℝ := fun i ↦ groupMean (fun j : Fin N ↦ G i j.1) ω
        let vEst : Fin l → ℝ := fun i ↦ sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω
        let empRel : ℝ :=
          ((∏ i : Fin l, (vEst i + rEst i ^ 2)) - (∏ i : Fin l, rEst i) ^ 2) /
            (∏ i : Fin l, rEst i) ^ 2
        let trueRel : ℝ :=
          (∏ i : Fin l, (1 + (Var[G i 0; μ] / N) / μ[G i 0] ^ 2)) - 1
        empRel / trueRel)
      atTop (𝓝 1) := by
  let α : Fin l → ℝ := fun i ↦ Var[G i 0; μ] / μ[G i 0] ^ 2
  have hDenLim : Tendsto
      (fun N : ℕ ↦ (N : ℝ) * ((∏ i : Fin l, (1 + (Var[G i 0; μ] / N) / μ[G i 0] ^ 2)) - 1))
      atTop (𝓝 (∑ i : Fin l, α i)) := by
    refine tendsto_nat_mul_prod_one_add_sub_one Finset.univ fun i _ ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [α]
    field_simp [hN0]
  have hPhase : ∀ i : Fin l, ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ groupMean (fun j : Fin N ↦ G i j.1) ω) atTop (𝓝 (μ[G i 0])) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω) atTop
        (𝓝 (Var[G i 0; μ])) := fun i ↦ by
    have h1 := strong_law_ae_real (G i) ((hL2 i).integrable one_le_two) (hIndep i) (hIdent i)
    have h2 := tendsto_nat_mul_sampleVarOfMean_ae (hL2 i) (hIndep i) (hIdent i)
    filter_upwards [h1, h2] with ω hω1 hω2
    refine ⟨?_, hω2⟩
    refine hω1.congr fun N ↦ ?_
    unfold groupMean
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ G i j ω) N]
  filter_upwards [ae_all_iff.mpr hPhase] with ω hω
  have hNumLim : Tendsto
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ i : Fin l, (1 + sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω /
          (groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2)) - 1))
      atTop (𝓝 (∑ i : Fin l, α i)) := by
    refine tendsto_nat_mul_prod_one_add_sub_one Finset.univ fun i _ ↦ ?_
    have hSq : Tendsto (fun N : ℕ ↦ (groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2) atTop
        (𝓝 (μ[G i 0] ^ 2)) := (hω i).1.pow 2
    have hDiv := (hω i).2.div hSq (pow_ne_zero 2 (hMean i).ne')
    refine hDiv.congr fun N ↦ ?_
    dsimp only [Pi.div_apply]
    rw [mul_div_assoc]
  have hQuot := hNumLim.div hDenLim hVarPos.ne'
  rw [div_self hVarPos.ne'] at hQuot
  have hEvR : ∀ᶠ N : ℕ in atTop, ∀ i : Fin l,
      groupMean (fun j : Fin N ↦ G i j.1) ω ≠ 0 := by
    have heach : ∀ i : Fin l, ∀ᶠ N : ℕ in atTop,
        groupMean (fun j : Fin N ↦ G i j.1) ω ≠ 0 := fun i ↦
      ((hω i).1.eventually (lt_mem_nhds (hMean i))).mono fun _ h ↦ h.ne'
    exact eventually_all.mpr heach
  refine hQuot.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hEvR] with N hN hRne
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEmpEq :
      ((∏ i : Fin l, (sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω +
        (groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2)) -
          (∏ i : Fin l, groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2) /
            (∏ i : Fin l, groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2 =
        (∏ i : Fin l, (1 + sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω /
          (groupMean (fun j : Fin N ↦ G i j.1) ω) ^ 2)) - 1 :=
    prod_add_sq_sub_sq_div_sq
      (fun i ↦ sampleVarOfMean (fun j : Fin N ↦ G i j.1) ω)
      (fun i ↦ groupMean (fun j : Fin N ↦ G i j.1) ω) hRne
  dsimp only [Pi.div_apply]
  rw [hEmpEq, mul_div_mul_left _ _ hN0]

end Lemma3

/-! ### Theorem 3 (`thm:bound2`, `main.tex:746-749`): ALC `(ε, δ)`-bounds -/

section Theorem3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 3** (`thm:bound2`, exact form under Equation (4), `main.tex:746-749`):
given a polytope chain `P₀ ⊇ ... ⊇ Pₗ = P` and mutually independent unbiased `L²` ratio estimators
`R₀, ..., R_{l-1}` satisfying the exact stopping criterion (Equation (4)), the ALC output
`|P₀ ∩ ℤⁿ| · ∏ᵢ Rᵢ` lies in `[(1 - ε) |P ∩ ℤⁿ|, (1 + ε) |P ∩ ℤⁿ|]` with probability at least
`1 - δ`. -/
theorem alc_eps_delta_bound_exact {n : ℕ} (C : PolytopeChain n)
    {R : Fin C.length → Ω → ℝ}
    (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ)
    (hUnbiased : ∀ i, μ[R i] = C.ratio i)
    {ε δ : ℝ} (hε : 0 < ε)
    (hStop : exactStoppingCriterion (fun i ↦ Var[R i; μ]) (fun i ↦ μ[R i]) ε δ) :
    1 - δ ≤ μ.real {ω |
      (1 - ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ) ≤
        (latticeCount (C.poly 0) : ℝ) * (∏ i : Fin C.length, R i ω) ∧
      (latticeCount (C.poly 0) : ℝ) * (∏ i : Fin C.length, R i ω) ≤
        (1 + ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ)} := by
  let Rprod : Ω → ℝ := fun ω ↦ ∏ i : Fin C.length, R i ω
  have hProdL2 : MemLp Rprod 2 μ := memLp_two_prod_of_iIndepFun hIndep hL2
  have hMean : μ[Rprod] =
      (latticeCount (C.poly (Fin.last C.length)) : ℝ) / latticeCount (C.poly 0) := by
    calc
      μ[Rprod] = ∏ i : Fin C.length, μ[R i] :=
        hIndep.integral_fun_prod_eq_prod_integral fun i ↦ (hL2 i).aestronglyMeasurable
      _ = ∏ i : Fin C.length, C.ratio i := Finset.prod_congr rfl fun i _ ↦ hUnbiased i
      _ = (latticeCount (C.poly (Fin.last C.length)) : ℝ) / latticeCount (C.poly 0) :=
        C.prod_ratios_eq
  have hCnt0_pos : (0 : ℝ) < latticeCount (C.poly 0) :=
    Nat.cast_pos.mpr (C.latticeCount_pos 0)
  have hMean_pos : 0 < μ[Rprod] := by
    rw [hMean]
    exact div_pos (Nat.cast_pos.mpr (C.latticeCount_pos (Fin.last C.length))) hCnt0_pos
  have hVar : Var[Rprod; μ] ≤ δ * ε ^ 2 * μ[Rprod] ^ 2 := by
    have hEProd : μ[Rprod] = ∏ i : Fin C.length, μ[R i] :=
      hIndep.integral_fun_prod_eq_prod_integral fun i ↦ (hL2 i).aestronglyMeasurable
    rw [variance_prod_of_iIndepFun hIndep hL2, hEProd, Finset.prod_pow]
    exact hStop
  have hBound := eps_delta_bound_of_variance_le hProdL2 hε hMean_pos hVar
  have hEventEq :
      {ω | (1 - ε) * μ[Rprod] ≤ Rprod ω ∧ Rprod ω ≤ (1 + ε) * μ[Rprod]} =
      {ω | (1 - ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ) ≤
          (latticeCount (C.poly 0) : ℝ) * Rprod ω ∧
        (latticeCount (C.poly 0) : ℝ) * Rprod ω ≤
          (1 + ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hMean]
    have hmul : (latticeCount (C.poly 0) : ℝ) *
        ((latticeCount (C.poly (Fin.last C.length)) : ℝ) / latticeCount (C.poly 0)) =
        latticeCount (C.poly (Fin.last C.length)) :=
      mul_div_cancel₀ _ hCnt0_pos.ne'
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · have h1' := mul_le_mul_of_nonneg_left h1 hCnt0_pos.le
        have hEq : (latticeCount (C.poly 0) : ℝ) *
            ((1 - ε) * ((latticeCount (C.poly (Fin.last C.length)) : ℝ) /
              latticeCount (C.poly 0))) =
            (1 - ε) * latticeCount (C.poly (Fin.last C.length)) := by
          rw [mul_left_comm, hmul]
        linarith
      · have h2' := mul_le_mul_of_nonneg_left h2 hCnt0_pos.le
        have hEq : (latticeCount (C.poly 0) : ℝ) *
            ((1 + ε) * ((latticeCount (C.poly (Fin.last C.length)) : ℝ) /
              latticeCount (C.poly 0))) =
            (1 + ε) * latticeCount (C.poly (Fin.last C.length)) := by
          rw [mul_left_comm, hmul]
        linarith
    · refine ⟨?_, ?_⟩
      · have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCnt0_pos.le)
        have hR : (latticeCount (C.poly 0) : ℝ)⁻¹ *
            ((latticeCount (C.poly 0) : ℝ) * Rprod ω) = Rprod ω := by
          rw [← mul_assoc, inv_mul_cancel₀ hCnt0_pos.ne', one_mul]
        have hL : (latticeCount (C.poly 0) : ℝ)⁻¹ *
            ((1 - ε) * latticeCount (C.poly (Fin.last C.length))) =
            (1 - ε) * ((latticeCount (C.poly (Fin.last C.length)) : ℝ) /
              latticeCount (C.poly 0)) := by ring
        linarith
      · have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hCnt0_pos.le)
        have hL : (latticeCount (C.poly 0) : ℝ)⁻¹ *
            ((latticeCount (C.poly 0) : ℝ) * Rprod ω) = Rprod ω := by
          rw [← mul_assoc, inv_mul_cancel₀ hCnt0_pos.ne', one_mul]
        have hR : (latticeCount (C.poly 0) : ℝ)⁻¹ *
            ((1 + ε) * latticeCount (C.poly (Fin.last C.length))) =
            (1 + ε) * ((latticeCount (C.poly (Fin.last C.length)) : ℝ) /
              latticeCount (C.poly 0)) := by ring
        linarith
  rwa [← hEventEq]

/-- **Theorem 3** (`thm:bound2`, approximate form under Equation (5), `main.tex:746-749`):
under the approximate stopping criterion (Equation (5)) with relative-variance estimation factor
`K ≥ 1`, the ALC output satisfies an `(ε, δ')`-bound with
`δ' = ((1 + δ · ε²) ^ K - 1) / ε²`, which recovers `δ' → δ` as `K → 1`. -/
theorem alc_eps_delta_bound_approx {n : ℕ} (C : PolytopeChain n)
    {R : Fin C.length → Ω → ℝ}
    (hIndep : iIndepFun R μ) (hL2 : ∀ i, MemLp (R i) 2 μ)
    (hUnbiased : ∀ i, μ[R i] = C.ratio i)
    {vEst rEst : Fin C.length → ℝ} {ε δ K : ℝ}
    (hε : 0 < ε) (hK : 1 ≤ K)
    (hvEst : ∀ i, 0 ≤ vEst i) (hrEst : ∀ i, rEst i ≠ 0)
    (hRel : ∀ i, Var[R i; μ] / μ[R i] ^ 2 ≤ K * (vEst i / rEst i ^ 2))
    (hApprox : approxStoppingCriterion vEst rEst ε δ) :
    1 - ((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2 ≤ μ.real {ω |
      (1 - ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ) ≤
        (latticeCount (C.poly 0) : ℝ) * (∏ i : Fin C.length, R i ω) ∧
      (latticeCount (C.poly 0) : ℝ) * (∏ i : Fin C.length, R i ω) ≤
        (1 + ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ)} := by
  have heTrue : ∀ i : Fin C.length, μ[R i] ≠ 0 := fun i ↦ by
    rw [hUnbiased i]
    exact (C.ratio_pos i).ne'
  have hRelBound := exact_relVar_le_of_approxStoppingCriterion hK
    (fun i ↦ variance_nonneg (R i) μ) hvEst heTrue hrEst hRel hApprox
  have hProdE_pos : 0 < (∏ i : Fin C.length, μ[R i]) ^ 2 :=
    sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ heTrue i)
  have hExactStop :
      exactStoppingCriterion (fun i ↦ Var[R i; μ]) (fun i ↦ μ[R i]) ε
        (((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2) := by
    unfold exactStoppingCriterion
    have hmul := (div_le_iff₀ hProdE_pos).mp hRelBound
    have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    have hsimp : (((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2) * ε ^ 2 = (1 + δ * ε ^ 2) ^ K - 1 :=
      div_mul_cancel₀ _ hε2
    rw [hsimp]
    exact hmul
  exact alc_eps_delta_bound_exact C hIndep hL2 hUnbiased hε hExactStop

/-- Continuity of the approximate confidence parameter `δ'(K) = ((1 + δ · ε²) ^ K - 1) / ε²`
at `K = 1`: `δ'(K) → δ` as `K → 1`. -/
theorem approxDelta_tendsto {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    Tendsto (fun K : ℝ ↦ ((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2) (𝓝 1) (𝓝 δ) := by
  have hbase_pos : 0 < 1 + δ * ε ^ 2 := by positivity
  have hcont : ContinuousAt (fun K : ℝ ↦ ((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2) 1 :=
    (((continuousAt_const.rpow continuousAt_id (Or.inl hbase_pos.ne')).sub
      continuousAt_const).div_const _)
  have hval : ((1 + δ * ε ^ 2) ^ (1 : ℝ) - 1) / ε ^ 2 = δ := by
    rw [Real.rpow_one]
    have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    field_simp [hε2]
    ring
  have hlim : Tendsto (fun K : ℝ ↦ ((1 + δ * ε ^ 2) ^ K - 1) / ε ^ 2) (𝓝 1)
      (𝓝 (((1 + δ * ε ^ 2) ^ (1 : ℝ) - 1) / ε ^ 2)) := hcont.tendsto
  rwa [hval] at hlim

/-- **End-to-end Bernoulli ALC theorem**: connecting Theorem 1 (uniform lattice sampling in each
`Pᵢ`), Equation (2) (polytope chain), Equation (3) (product variance), and Equation (4)
(Chebyshev), whenever per-phase sample sizes `M i ≥ 1` satisfy
`∏ᵢ (1 + (1 - pᵢ) / (Mᵢ · pᵢ)) - 1 ≤ δ · ε²`, the ALC product estimator satisfies the exact
`(ε, δ)`-bound. -/
theorem alc_bernoulli_eps_delta_bound {n : ℕ} (C : PolytopeChain n)
    {X : Fin C.length → ℕ → Ω → (Fin n → ℤ)} {M : Fin C.length → ℕ}
    (hM : ∀ i, 0 < M i)
    (hUnif : ∀ i k, IsUniformLatticeSample (C.poly i.castSucc) (X i k) μ)
    (hWithin : ∀ i, Pairwise fun j k ↦ X i j ⟂ᵢ[μ] X i k)
    (hAcross : iIndepFun (fun i ↦ empiricalRatio (C.poly i.succ) (X i) (M i)) μ)
    {ε δ : ℝ} (hε : 0 < ε)
    (hSample : (∏ i : Fin C.length, (1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i))) - 1 ≤
      δ * ε ^ 2) :
    1 - δ ≤ μ.real {ω |
      (1 - ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ) ≤
        (latticeCount (C.poly 0) : ℝ) *
          (∏ i : Fin C.length, empiricalRatio (C.poly i.succ) (X i) (M i) ω) ∧
      (latticeCount (C.poly 0) : ℝ) *
          (∏ i : Fin C.length, empiricalRatio (C.poly i.succ) (X i) (M i) ω) ≤
        (1 + ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ)} := by
  let R : Fin C.length → Ω → ℝ := fun i ↦ empiricalRatio (C.poly i.succ) (X i) (M i)
  have hL2 : ∀ i, MemLp (R i) 2 μ := fun i ↦
    empiricalRatio_memLp_two (C.antitone i) (C.latticePoints_finite i.castSucc)
      (fun k ↦ (hUnif i k).1) (M i)
  have hUnbiased : ∀ i, μ[R i] = C.ratio i := fun i ↦ by
    rw [C.ratio_eq i]
    exact empiricalRatio_mean_eq (C.antitone i) (C.latticePoints_finite i.castSucc)
      (hUnif i) (hM i)
  have hVar : ∀ i, Var[R i; μ] = C.ratio i * (1 - C.ratio i) / (M i : ℝ) := fun i ↦ by
    rw [C.ratio_eq i]
    exact empiricalRatio_variance_eq (C.antitone i) (C.latticePoints_finite i.castSucc)
      (hUnif i) (hWithin i) (hM i)
  have hStop : exactStoppingCriterion (fun i ↦ Var[R i; μ]) (fun i ↦ μ[R i]) ε δ := by
    unfold exactStoppingCriterion
    have hProdPos : 0 < (∏ i : Fin C.length, μ[R i]) ^ 2 :=
      sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [hUnbiased i]
        exact (C.ratio_pos i).ne')
    rw [← div_le_iff₀ hProdPos]
    have hLHS :
        ((∏ i : Fin C.length, (Var[R i; μ] + μ[R i] ^ 2)) - (∏ i : Fin C.length, μ[R i]) ^ 2) /
            (∏ i : Fin C.length, μ[R i]) ^ 2 =
          (∏ i : Fin C.length, (1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i))) - 1 := by
      rw [prod_add_sq_sub_sq_div_sq (fun i ↦ Var[R i; μ]) (fun i ↦ μ[R i]) fun i ↦ by
        rw [hUnbiased i]
        exact (C.ratio_pos i).ne']
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hVar i, hUnbiased i]
      have hp : C.ratio i ≠ 0 := (C.ratio_pos i).ne'
      have hMi : (M i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM i).ne'
      field_simp [hp, hMi]
    rw [hLHS]
    exact hSample
  exact alc_eps_delta_bound_exact C hAcross hL2 hUnbiased hε hStop

/-- Explicit sufficient per-phase sample complexity for a chain satisfying Equation (2)
(`HasRatioBounds rMin rMax`): choosing `M i ≥ l · (1 - rMin) / (rMin · log (1 + δ · ε²))`
guarantees the exact `(ε, δ)`-bound unconditionally. -/
theorem alc_bernoulli_eps_delta_bound_of_ratioBounds {n : ℕ} (C : PolytopeChain n)
    {rMin rMax : ℝ} (hrMin_pos : 0 < rMin) (hBounds : C.HasRatioBounds rMin rMax)
    {X : Fin C.length → ℕ → Ω → (Fin n → ℤ)} {M : Fin C.length → ℕ}
    (hM : ∀ i, 0 < M i)
    (hUnif : ∀ i k, IsUniformLatticeSample (C.poly i.castSucc) (X i k) μ)
    (hWithin : ∀ i, Pairwise fun j k ↦ X i j ⟂ᵢ[μ] X i k)
    (hAcross : iIndepFun (fun i ↦ empiricalRatio (C.poly i.succ) (X i) (M i)) μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hSize : ∀ i : Fin C.length,
      (C.length : ℝ) * (1 - rMin) / (rMin * Real.log (1 + δ * ε ^ 2)) ≤ (M i : ℝ)) :
    1 - δ ≤ μ.real {ω |
      (1 - ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ) ≤
        (latticeCount (C.poly 0) : ℝ) *
          (∏ i : Fin C.length, empiricalRatio (C.poly i.succ) (X i) (M i) ω) ∧
      (latticeCount (C.poly 0) : ℝ) *
          (∏ i : Fin C.length, empiricalRatio (C.poly i.succ) (X i) (M i) ω) ≤
        (1 + ε) * (latticeCount (C.poly (Fin.last C.length)) : ℝ)} := by
  refine alc_bernoulli_eps_delta_bound C hM hUnif hWithin hAcross hε ?_
  have hlog_pos : 0 < Real.log (1 + δ * ε ^ 2) :=
    Real.log_pos (by nlinarith [mul_pos hδ (sq_pos_of_pos hε)])
  by_cases hl : C.length = 0
  · have hprod1 : (∏ i : Fin C.length, (1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      exact absurd i.2 (by omega)
    rw [hprod1, sub_self]
    positivity
  · have hl_pos : (0 : ℝ) < C.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
    have hfactor : ∀ i : Fin C.length,
        1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i) ≤
          Real.exp (Real.log (1 + δ * ε ^ 2) / C.length) := fun i ↦ by
      have hge_rMin : rMin ≤ C.ratio i := hBounds.le_ratio i
      have hMi_pos : (0 : ℝ) < M i := Nat.cast_pos.mpr (hM i)
      have h1 : (1 - C.ratio i) / ((M i : ℝ) * C.ratio i) ≤
          (1 - rMin) / ((M i : ℝ) * rMin) := by
        rw [div_le_div_iff₀ (mul_pos hMi_pos (C.ratio_pos i)) (mul_pos hMi_pos hrMin_pos)]
        nlinarith
      have h2 : (1 - rMin) / ((M i : ℝ) * rMin) ≤ Real.log (1 + δ * ε ^ 2) / C.length := by
        rw [div_le_div_iff₀ (mul_pos hMi_pos hrMin_pos) hl_pos]
        have hsz := (div_le_iff₀ (mul_pos hrMin_pos hlog_pos)).mp (hSize i)
        linarith
      calc
        1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i)
            ≤ 1 + Real.log (1 + δ * ε ^ 2) / C.length := by linarith
        _ ≤ Real.exp (Real.log (1 + δ * ε ^ 2) / C.length) := by
          linarith [Real.add_one_le_exp (Real.log (1 + δ * ε ^ 2) / C.length)]
    have hprod_le :
        ∏ i : Fin C.length, (1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i)) ≤
          1 + δ * ε ^ 2 := by
      calc
        ∏ i : Fin C.length, (1 + (1 - C.ratio i) / ((M i : ℝ) * C.ratio i))
            ≤ ∏ _i : Fin C.length, Real.exp (Real.log (1 + δ * ε ^ 2) / C.length) := by
              refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ hfactor i)
              have : 0 ≤ (1 - C.ratio i) / ((M i : ℝ) * C.ratio i) :=
                div_nonneg (by linarith [C.ratio_le_one i])
                  (mul_nonneg (Nat.cast_nonneg _) (C.ratio_pos i).le)
              linarith
        _ = (Real.exp (Real.log (1 + δ * ε ^ 2) / C.length)) ^ C.length := by
              simp
        _ = Real.exp ((C.length : ℝ) * (Real.log (1 + δ * ε ^ 2) / C.length)) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp (Real.log (1 + δ * ε ^ 2)) := by
              rw [mul_div_cancel₀ _ hl_pos.ne']
        _ = 1 + δ * ε ^ 2 := Real.exp_log (by positivity)
    linarith

end Theorem3

/-! ### Formalization-note witnesses & concrete joint non-vacuity witness -/

/-- Formalization-note witness for Algorithm 3 line 13 (`main.tex:661`): the printed pseudocode
expression `(vᵢ + rᵢ)²` differs from Equation (5) (`main.tex:638`) `vᵢ + rᵢ²`. -/
theorem alg3_pseudocode_sq_typo_witness :
    ∃ v r : ℝ, 0 < v ∧ 0 < r ∧ (v + r) ^ 2 ≠ v + r ^ 2 :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num⟩

/-- Formalization-note witness for finite-sample Equation (5) vs Equation (4) (`main.tex:727-743`):
for `l = 1`, `N = 2` independent Bernoulli(`1/2`) groups of size `1`, on the positive-probability
event `(1, 1)` (probability `1/4`), the empirical values `r₀ = 1, v₀ = 0` satisfy
`approxStoppingCriterion` for `ε = 0.1, δ = 0.1`, whereas `exactStoppingCriterion` fails
(`Var(R) / E(R)² = 1/2 > 0.001`). -/
theorem finite_sample_approx_stopping_gap_witness :
    let vTrue : Fin 1 → ℝ := fun _ ↦ 1 / 8
    let eTrue : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let vEst : Fin 1 → ℝ := fun _ ↦ 0
    let rEst : Fin 1 → ℝ := fun _ ↦ 1
    approxStoppingCriterion vEst rEst 0.1 0.1 ∧ ¬exactStoppingCriterion vTrue eTrue 0.1 0.1 := by
  intro vTrue eTrue vEst rEst
  constructor
  · unfold approxStoppingCriterion
    simp [vEst, rEst]
    norm_num
  · unfold exactStoppingCriterion
    simp [vTrue, eTrue]
    norm_num

/-- Joint non-vacuity witness for Section 3.3 (`alc_bernoulli_eps_delta_bound` and
`alc_eps_delta_bound_exact`) on `exampleChain` (`15, 8, 4` lattice points) with an explicit
finite product probability measure and `M = 10` i.i.d. uniform lattice samples per phase
(`ε = 0.5, δ = 0.8`). -/
theorem alc_exampleChain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin exampleChain.length → ℕ → Ω → (Fin 2 → ℤ)) (M : Fin exampleChain.length → ℕ),
      (∀ i, 0 < M i) ∧
      (∀ i k, IsUniformLatticeSample (exampleChain.poly i.castSucc) (X i k) μ) ∧
      (∀ i, Pairwise fun j k ↦ X i j ⟂ᵢ[μ] X i k) ∧
      iIndepFun (fun i ↦ empiricalRatio (exampleChain.poly i.succ) (X i) (M i)) μ ∧
      (1 : ℝ) - 0.8 ≤ μ.real {ω |
        (1 - 0.5) * (latticeCount (exampleChain.poly (Fin.last 2)) : ℝ) ≤
          (latticeCount (exampleChain.poly 0) : ℝ) *
            (∏ i : Fin exampleChain.length,
              empiricalRatio (exampleChain.poly i.succ) (X i) (M i) ω) ∧
        (latticeCount (exampleChain.poly 0) : ℝ) *
            (∏ i : Fin exampleChain.length,
              empiricalRatio (exampleChain.poly i.succ) (X i) (M i) ω) ≤
          (1 + 0.5) * (latticeCount (exampleChain.poly (Fin.last 2)) : ℝ)} := by
  classical
  -- Build an explicit product probability space for the 2 phases × ℕ i.i.d. samples
  -- using `Measure.pi` and `Measure.infinitePi`.
  let phaseMeas : Fin exampleChain.length → Measure (Fin 2 → ℤ) := fun i ↦
    ((latticeCount (exampleChain.poly i.castSucc) : ℝ≥0∞)⁻¹) •
      Measure.count.restrict (latticePoints (exampleChain.poly i.castSucc))
  have hPhaseProb : ∀ i, IsProbabilityMeasure (phaseMeas i) := fun i ↦ by
    refine ⟨?_⟩
    simp only [phaseMeas, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ]
    rw [Measure.count_apply (exampleChain.latticePoints_finite i.castSucc).countable.measurableSet]
    have hfin := exampleChain.latticePoints_finite i.castSucc
    have hcard : (latticePoints (exampleChain.poly i.castSucc)).encard =
        (latticeCount (exampleChain.poly i.castSucc) : ℝ≥0∞) := by
      rw [hfin.encard_eq_coe_toFinset_card, latticeCount_eq_toFinset_card hfin]
      rfl
    rw [hcard]
    have hpos : (latticeCount (exampleChain.poly i.castSucc) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (exampleChain.latticeCount_pos i.castSucc).ne'
    exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)
  let Ω := (i : Fin exampleChain.length) → (k : ℕ) → (Fin 2 → ℤ)
  have : ∀ i, IsProbabilityMeasure (phaseMeas i) := hPhaseProb
  let rowMeas : (i : Fin exampleChain.length) → Measure (ℕ → (Fin 2 → ℤ)) := fun i ↦
    Measure.infinitePi (fun _ : ℕ ↦ phaseMeas i)
  have : ∀ i, IsProbabilityMeasure (rowMeas i) := fun i ↦ inferInstance
  let μ : Measure Ω := Measure.pi rowMeas
  let X : Fin exampleChain.length → ℕ → Ω → (Fin 2 → ℤ) := fun i k ω ↦ ω i k
  let M : Fin exampleChain.length → ℕ := fun _ ↦ 10
  have hEvalRow : ∀ i, MeasurePreserving (fun ω : Ω ↦ ω i) μ (rowMeas i) := fun i ↦
    measurePreserving_eval rowMeas i
  have hEvalCell : ∀ i k, MeasurePreserving (X i k) μ (phaseMeas i) := fun i k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ phaseMeas i) k).comp (hEvalRow i)
  have hUnif : ∀ i k, IsUniformLatticeSample (exampleChain.poly i.castSucc) (X i k) μ :=
    fun i k ↦ by
    have hmp := hEvalCell i k
    refine ⟨hmp.measurable.aemeasurable, ?_, ?_⟩
    · have hmeas : MeasurableSet (latticePoints (exampleChain.poly i.castSucc)) :=
        (exampleChain.latticePoints_finite i.castSucc).countable.measurableSet
      rw [ae_iff]
      have hpre : {ω : Ω | ¬X i k ω ∈ latticePoints (exampleChain.poly i.castSucc)} =
          X i k ⁻¹' (latticePoints (exampleChain.poly i.castSucc))ᶜ := rfl
      rw [hpre, hmp.measure_preimage hmeas.compl.nullMeasurableSet]
      simp [phaseMeas, Measure.restrict_apply hmeas.compl]
    · intro p hp
      have hpre : {ω : Ω | X i k ω = p} = X i k ⁻¹' {p} := rfl
      rw [hpre, hmp.measure_preimage (MeasurableSet.singleton p).nullMeasurableSet]
      simp [phaseMeas, Measure.restrict_apply (MeasurableSet.singleton p),
        Set.singleton_inter_of_mem hp]
  have hWithin : ∀ i, Pairwise fun j k ↦ X i j ⟂ᵢ[μ] X i k := fun i j k hjk ↦ by
    have hpi : iIndepFun (fun k (r : ℕ → Fin 2 → ℤ) ↦ r k) (rowMeas i) :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hpair : (fun r : ℕ → Fin 2 → ℤ ↦ r j) ⟂ᵢ[rowMeas i] (fun r ↦ r k) := hpi.indepFun hjk
    dsimp only
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hpair ⊢
    intro s t hs ht
    have hmp := hEvalRow i
    have h1 : X i j ⁻¹' s = (fun ω : Ω ↦ ω i) ⁻¹' ((fun r : ℕ → Fin 2 → ℤ ↦ r j) ⁻¹' s) := rfl
    have h2 : X i k ⁻¹' t = (fun ω : Ω ↦ ω i) ⁻¹' ((fun r : ℕ → Fin 2 → ℤ ↦ r k) ⁻¹' t) := rfl
    have h12 : X i j ⁻¹' s ∩ X i k ⁻¹' t =
        (fun ω : Ω ↦ ω i) ⁻¹' ((fun r : ℕ → Fin 2 → ℤ ↦ r j) ⁻¹' s ∩
          (fun r : ℕ → Fin 2 → ℤ ↦ r k) ⁻¹' t) := rfl
    have hms : MeasurableSet ((fun r : ℕ → Fin 2 → ℤ ↦ r j) ⁻¹' s) :=
      (measurable_pi_apply j) hs
    have hmt : MeasurableSet ((fun r : ℕ → Fin 2 → ℤ ↦ r k) ⁻¹' t) :=
      (measurable_pi_apply k) ht
    rw [h12, h1, h2, hmp.measure_preimage (hms.inter hmt).nullMeasurableSet,
      hmp.measure_preimage hms.nullMeasurableSet, hmp.measure_preimage hmt.nullMeasurableSet]
    exact hpair s t hs ht
  have hAcross : iIndepFun (fun i ↦ empiricalRatio (exampleChain.poly i.succ) (X i) (M i)) μ := by
    have hpi : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hg : ∀ i : Fin exampleChain.length,
        Measurable (fun r : ℕ → Fin 2 → ℤ ↦
          (∑ k ∈ Finset.range (M i),
            (latticePoints (exampleChain.poly i.succ)).indicator (fun _ ↦ (1 : ℝ)) (r k)) /
            M i) :=
      fun i ↦ by
        refine (Finset.measurable_sum _ fun k _ ↦ ?_).div_const _
        exact (measurable_hitIndicator_map (exampleChain.latticePoints_finite i.succ)).comp
          (measurable_pi_apply k)
    exact hpi.comp _ hg
  have hSample :
      (∏ i : Fin exampleChain.length,
        (1 + (1 - exampleChain.ratio i) / ((M i : ℝ) * exampleChain.ratio i))) - 1 ≤
        0.8 * 0.5 ^ 2 := by
    have hw := exampleChain_witness
    have hr0 : exampleChain.ratio ⟨0, by decide⟩ = 8 / 15 := by
      rw [exampleChain.ratio_eq]
      change (latticeCount (exampleChain.poly 1) : ℝ) /
        latticeCount (exampleChain.poly 0) = 8 / 15
      rw [hw.1, hw.2.1]
      norm_num
    have hr1 : exampleChain.ratio ⟨1, by decide⟩ = 1 / 2 := by
      rw [exampleChain.ratio_eq]
      change (latticeCount (exampleChain.poly (Fin.last 2)) : ℝ) /
        latticeCount (exampleChain.poly 1) = 1 / 2
      rw [hw.2.1, hw.2.2.1]
      norm_num
    change (∏ i : Fin 2,
      (1 + (1 - exampleChain.ratio i) / ((10 : ℝ) * exampleChain.ratio i))) - 1 ≤
      0.8 * 0.5 ^ 2
    rw [Fin.prod_univ_two]
    change (1 + (1 - exampleChain.ratio ⟨0, by decide⟩) /
        ((10 : ℝ) * exampleChain.ratio ⟨0, by decide⟩)) *
      (1 + (1 - exampleChain.ratio ⟨1, by decide⟩) /
        ((10 : ℝ) * exampleChain.ratio ⟨1, by decide⟩)) - 1 ≤ 0.8 * 0.5 ^ 2
    rw [hr0, hr1]
    norm_num
  have hBound := alc_bernoulli_eps_delta_bound exampleChain (fun _ ↦ by decide)
    hUnif hWithin hAcross (ε := 0.5) (δ := 0.8) (by norm_num) hSample
  exact ⟨Ω, inferInstance, μ, inferInstance, X, M, fun _ ↦ by decide,
    hUnif, hWithin, hAcross, hBound⟩

end Papers.arxiv_2312_08776

end
