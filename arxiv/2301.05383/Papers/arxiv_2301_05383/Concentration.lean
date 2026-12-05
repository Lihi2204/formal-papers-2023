module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Edge Constrained Eulerian Extensions",
arXiv:2301.05383 (v1), https://arxiv.org/abs/2301.05383.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative Chernoff Deviation Bounds for Heterogeneous Bernoulli Sums

This module develops two-sided and upper-tail multiplicative Chernoff deviation bounds for finite
sums of mutually independent `[0, 1]`-valued and heterogeneous `{0, 1}`-valued Bernoulli random
variables on arbitrary probability spaces:

- **Expectation and two-sided `[0, 1]` sum deviation bound**: integrability and linearity of
  expectation for finite sums of a.e. measurable `[0, 1]`-valued random variables, and the
  two-sided multiplicative Chernoff inequality
  `μ.real {ω | ε * m ≤ |(∑ i ∈ s, Z i ω) - m|} ≤ 2 * exp (-(ε ^ 2 / 4) * m)` for all `ε ∈ [0, 1]`
  where `m = μ[fun ω ↦ ∑ i ∈ s, Z i ω]`.
- **Heterogeneous Bernoulli concentration**: single-variable support (`Z = 0 ∨ Z = 1` a.e.),
  unit-interval membership, and expectation formulas deduced solely from the mass relations
  `μ.real {ω | Z ω = 1} = p` and `p = 1 - μ.real {ω | Z ω = 0}` without extra bounds on `p`,
  together with the two-sided deviation bound for independent heterogeneous Bernoulli sums
  `∑ i : Fin t, Z i ω` across `0 < ε < 1 / 2`.
- **High-threshold upper-tail Chernoff estimates**: upper-tail `2 * m` bound
  `μ.real {ω | 2 * m ≤ ∑ i ∈ s, Z i ω} ≤ 2 * exp (-m / 16)` and logarithmic high-probability
  bounds `μ.real {ω | max (2 * m) (C * log n) ≤ ∑ i ∈ s, Z i ω} ≤ 1 / n ^ 2` for `n ≥ 1` and
  `C ≥ 15` (including `C = 100` and `C = 100 / 3`).
- **Concrete heterogeneous product-space witness**: non-identically-distributed two-coordinate
  Bernoulli product law on `Fin 2 → ℕ` with probabilities `1 / 4` and `1 / 2` and relative
  deviation parameter `ε = 1 / 4`, witnessing joint satisfiability and positive deviation mass.

## Main declarations

- `Papers.«arxiv-2301.05383».integrable_sum_of_ae_mem_Icc`,
  `Papers.«arxiv-2301.05383».integral_sum_of_ae_mem_Icc`: integrability and linearity of
  expectation for finite `[0, 1]` sums on a probability space.
- `Papers.«arxiv-2301.05383».measureReal_abs_sum_sub_ge_mul_le_two_mul_exp`: general two-sided
  `[0, 1]`-sum multiplicative Chernoff bound for `ε ∈ [0, 1]`.
- `Papers.«arxiv-2301.05383».mem_Icc_of_measureReal_eq`,
  `Papers.«arxiv-2301.05383».ae_eq_zero_or_one_of_measureReal_bernoulli`,
  `Papers.«arxiv-2301.05383».ae_mem_Icc_of_measureReal_bernoulli`,
  `Papers.«arxiv-2301.05383».integral_eq_of_measureReal_bernoulli`,
  `Papers.«arxiv-2301.05383».integral_bernoulli_sum_eq`: support, range, and expectation of
  `{0, 1}` Bernoulli random variables and their finite sums.
- `Papers.«arxiv-2301.05383».measureReal_abs_bernoulli_sum_sub_ge_le_two_mul_exp`: two-sided
  exponential deviation inequality for independent heterogeneous Bernoulli sums on `Fin t`.
- `Papers.«arxiv-2301.05383».measureReal_sum_ge_two_mul_le_two_mul_exp`,
  `Papers.«arxiv-2301.05383».measureReal_sum_ge_of_max_le`,
  `Papers.«arxiv-2301.05383».measureReal_sum_ge_hundred_log_le`,
  `Papers.«arxiv-2301.05383».measureReal_sum_ge_max_two_mul_hundred_log_le`: upper-tail `2 * m`
  and logarithmic `1 / n ^ 2` Chernoff bounds.
- `Papers.«arxiv-2301.05383».exists_heterogeneous_bernoulli_sum_deviation_witness`: concrete
  non-identically-distributed Bernoulli product-measure witness on `Fin 2 → ℕ`.

## Source correspondence

- `ICMC_127_svproc.tex` (`arXiv:2301.05383v1`):
  - Appendix, `\label{conc_est_f}` (Alon–Spencer Corollary A.1.14):
    `Papers.«arxiv-2301.05383».mem_Icc_of_measureReal_eq`,
    `Papers.«arxiv-2301.05383».ae_eq_zero_or_one_of_measureReal_bernoulli`,
    `Papers.«arxiv-2301.05383».ae_mem_Icc_of_measureReal_bernoulli`,
    `Papers.«arxiv-2301.05383».integral_eq_of_measureReal_bernoulli`,
    `Papers.«arxiv-2301.05383».integral_bernoulli_sum_eq`,
    `Papers.«arxiv-2301.05383».measureReal_abs_sum_sub_ge_mul_le_two_mul_exp`,
    `Papers.«arxiv-2301.05383».measureReal_abs_bernoulli_sum_sub_ge_le_two_mul_exp`,
    `Papers.«arxiv-2301.05383».exists_heterogeneous_bernoulli_sum_deviation_witness`.
  - Section 2, `\label{dv_est}`:
    `Papers.«arxiv-2301.05383».integrable_sum_of_ae_mem_Icc`,
    `Papers.«arxiv-2301.05383».integral_sum_of_ae_mem_Icc`,
    `Papers.«arxiv-2301.05383».measureReal_sum_ge_two_mul_le_two_mul_exp`.
  - Section 2, `\label{dv_est_p}` and `\label{dv_est_pp}` (formalizing the low-mean tilted MGF
    bound on `m ≤ 50 * log n` where `max (2 * m) (100 * log n) = 100 * log n`, together with the
    unconditional `max` bound across all `m ≥ 0` and general constant `C ≥ 15`):
    `Papers.«arxiv-2301.05383».measureReal_sum_ge_of_max_le`,
    `Papers.«arxiv-2301.05383».measureReal_sum_ge_hundred_log_le`,
    `Papers.«arxiv-2301.05383».measureReal_sum_ge_max_two_mul_hundred_log_le`.
-/

public section

namespace Papers.arxiv_2301_05383

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

/-! ### Expectation and two-sided multiplicative Chernoff bound for `[0, 1]` sums -/

section BoundedSum

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a probability space, any finite sum of a.e. measurable random variables taking values in
`[0, 1]` a.e. is `μ`-integrable. -/
theorem integrable_sum_of_ae_mem_Icc [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {s : Finset ι}
    (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ ∑ i ∈ s, Z i ω) μ :=
  integrable_finsetSum s fun i hi ↦ Integrable.of_mem_Icc 0 1 (hZ i hi) (h01 i hi)

/-- Linearity of expectation for a finite sum of a.e. measurable `[0, 1]`-valued random variables
on a probability space. -/
theorem integral_sum_of_ae_mem_Icc [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {s : Finset ι}
    (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ[fun ω ↦ ∑ i ∈ s, Z i ω] = ∑ i ∈ s, μ[Z i] :=
  integral_finsetSum s fun i hi ↦ Integrable.of_mem_Icc 0 1 (hZ i hi) (h01 i hi)

private lemma sum_integral_nonneg_of_Icc {Z : ι → Ω → ℝ} {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ i ∈ s, μ[Z i] :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)

/-- **Two-sided multiplicative Chernoff bound for independent `[0, 1]` sums**: if `(Z i)` is a
mutually independent family on `(Ω, μ)` with each `Z i` (`i ∈ s`) a.e. measurable and valued in
`[0, 1]` a.e., then for every `ε ∈ [0, 1]`,
`μ.real {ω | ε * m ≤ |(∑ i ∈ s, Z i ω) - m|} ≤ 2 * exp (-(ε ^ 2 / 4) * m)` where
`m = μ[fun ω' ↦ ∑ i ∈ s, Z i ω']`. -/
theorem measureReal_abs_sum_sub_ge_mul_le_two_mul_exp
    {Z : ι → Ω → ℝ} {s : Finset ι} {ε : ℝ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    μ.real {ω | ε * μ[fun ω' ↦ ∑ i ∈ s, Z i ω'] ≤
        |(∑ i ∈ s, Z i ω) - μ[fun ω' ↦ ∑ i ∈ s, Z i ω']|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * μ[fun ω' ↦ ∑ i ∈ s, Z i ω']) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [integral_sum_of_ae_mem_Icc hZ h01]
  set m : ℝ := ∑ i ∈ s, μ[Z i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_Icc h01
  have hsub : {ω | ε * m ≤ |(∑ i ∈ s, Z i ω) - m|} ⊆
      {ω | (1 + ε) * m ≤ ∑ i ∈ s, Z i ω} ∪ {ω | ∑ i ∈ s, Z i ω ≤ (1 - ε) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with hhi | hlo
    · left; linarith
    · right; linarith
  have hmono : μ.real {ω | ε * m ≤ |(∑ i ∈ s, Z i ω) - m|} ≤
      μ.real {ω | (1 + ε) * m ≤ ∑ i ∈ s, Z i ω} +
        μ.real {ω | ∑ i ∈ s, Z i ω ≤ (1 - ε) * m} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hup : μ.real {ω | (1 + ε) * m ≤ ∑ i ∈ s, Z i ω} ≤ Real.exp (-(ε ^ 2 / 4) * m) := by
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hZ h01 hε₀ hε₁).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ m * ε ^ 2 := by positivity
    linarith
  have hlo : μ.real {ω | ∑ i ∈ s, Z i ω ≤ (1 - ε) * m} ≤ Real.exp (-(ε ^ 2 / 4) * m) := by
    refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hZ h01 hε₀).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ m * ε ^ 2 := by positivity
    linarith
  linarith

end BoundedSum

/-! ### Heterogeneous `{0, 1}` Bernoulli variables and two-sided deviation bound -/

section HeterogeneousBernoulli

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, any parameter `p` satisfying `μ.real {ω | Z ω = 1} = p` lies in
`[0, 1]`. -/
theorem mem_Icc_of_measureReal_eq {Z : Ω → ℝ} {p : ℝ}
    (hp₁ : μ.real {ω | Z ω = 1} = p) : p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← hp₁]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- If `Z` is a.e. measurable on a probability space `(Ω, μ)` with `μ.real {ω | Z ω = 1} = p` and
`p = 1 - μ.real {ω | Z ω = 0}`, then `Z ω = 0 ∨ Z ω = 1` almost everywhere. -/
theorem ae_eq_zero_or_one_of_measureReal_bernoulli {Z : Ω → ℝ} {p : ℝ}
    (hZ : AEMeasurable Z μ) (hp₁ : μ.real {ω | Z ω = 1} = p)
    (hp₀ : p = 1 - μ.real {ω | Z ω = 0}) :
    ∀ᵐ ω ∂μ, Z ω = 0 ∨ Z ω = 1 := by
  let A₀ : Set Ω := {ω | Z ω = 0}
  let A₁ : Set Ω := {ω | Z ω = 1}
  have hA₀ : NullMeasurableSet A₀ μ :=
    hZ.nullMeasurableSet_preimage (measurableSet_singleton (0 : ℝ))
  have hA₁ : NullMeasurableSet A₁ μ :=
    hZ.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
  have hdisj : Disjoint A₀ A₁ := by
    rw [Set.disjoint_left]
    intro ω h₀ h₁
    change Z ω = 0 at h₀
    change Z ω = 1 at h₁
    linarith
  have hunion_meas : μ (A₀ ∪ A₁) = μ A₀ + μ A₁ := measure_union₀ hA₁ hdisj.aedisjoint
  have hunion_real : (μ (A₀ ∪ A₁)).toReal = 1 := by
    rw [hunion_meas, ENNReal.toReal_add (measure_ne_top μ A₀) (measure_ne_top μ A₁)]
    change μ.real A₀ + μ.real A₁ = 1
    linarith [hp₁, hp₀]
  have hunion_eq_one : μ (A₀ ∪ A₁) = 1 :=
    (ENNReal.toReal_eq_one_iff (μ (A₀ ∪ A₁))).mp hunion_real
  have hcompl_zero : μ (A₀ ∪ A₁)ᶜ = 0 := by
    rw [measure_compl₀ (hA₀.union hA₁) (measure_ne_top μ _), measure_univ, hunion_eq_one, tsub_self]
  exact ae_iff.mpr hcompl_zero

/-- If `Z` is a.e. measurable on a probability space `(Ω, μ)` with `μ.real {ω | Z ω = 1} = p` and
`p = 1 - μ.real {ω | Z ω = 0}`, then `Z ω ∈ [0, 1]` almost everywhere. -/
theorem ae_mem_Icc_of_measureReal_bernoulli {Z : Ω → ℝ} {p : ℝ}
    (hZ : AEMeasurable Z μ) (hp₁ : μ.real {ω | Z ω = 1} = p)
    (hp₀ : p = 1 - μ.real {ω | Z ω = 0}) :
    ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_eq_zero_or_one_of_measureReal_bernoulli hZ hp₁ hp₀] with ω hω
  rcases hω with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- If `Z` is a.e. measurable on a probability space `(Ω, μ)` with `μ.real {ω | Z ω = 1} = p` and
`p = 1 - μ.real {ω | Z ω = 0}`, then `μ[Z] = p`. -/
theorem integral_eq_of_measureReal_bernoulli {Z : Ω → ℝ} {p : ℝ}
    (hZ : AEMeasurable Z μ) (hp₁ : μ.real {ω | Z ω = 1} = p)
    (hp₀ : p = 1 - μ.real {ω | Z ω = 0}) :
    μ[Z] = p := by
  let Y : Ω → ℝ := hZ.mk Z
  have hmY : Measurable Y := hZ.measurable_mk
  have haeZY : Z =ᵐ[μ] Y := hZ.ae_eq_mk
  let B₁ : Set Ω := {ω | Y ω = 1}
  have hmB₁ : MeasurableSet B₁ := hmY (measurableSet_singleton (1 : ℝ))
  have hae_ind : Z =ᵐ[μ] B₁.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_eq_zero_or_one_of_measureReal_bernoulli hZ hp₁ hp₀, haeZY] with ω h01 hZY
    rcases h01 with h0 | h1
    · have hnB : ω ∉ B₁ := by
        change Y ω ≠ 1
        linarith
      rw [h0, Set.indicator_of_notMem hnB]
    · have hB : ω ∈ B₁ := by
        change Y ω = 1
        linarith
      rw [h1, Set.indicator_of_mem hB]
  have hset_ae : B₁ =ᵐ[μ] {ω | Z ω = 1} := by
    filter_upwards [haeZY] with ω hZY
    change Y ω = 1 ↔ Z ω = 1
    exact ⟨fun hY ↦ hZY.trans hY, fun hZ1 ↦ hZY.symm.trans hZ1⟩
  calc
    μ[Z] = ∫ ω, B₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := integral_congr_ae hae_ind
    _ = ∫ _ in B₁, (1 : ℝ) ∂μ := integral_indicator hmB₁
    _ = μ.real B₁ := by simp
    _ = μ.real {ω | Z ω = 1} := measureReal_congr hset_ae
    _ = p := hp₁

/-- Expectation of a finite sum of heterogeneous `{0, 1}` Bernoulli random variables `(Z i)` on
`Fin t`: if `μ.real {ω | Z i ω = 1} = p i` and `p i = 1 - μ.real {ω | Z i ω = 0}` for each `i`,
then `μ[fun ω ↦ ∑ i : Fin t, Z i ω] = ∑ i : Fin t, p i`. -/
theorem integral_bernoulli_sum_eq {t : ℕ} {Z : Fin t → Ω → ℝ} {p : Fin t → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) μ)
    (hp₁ : ∀ i, μ.real {ω | Z i ω = 1} = p i)
    (hp₀ : ∀ i, p i = 1 - μ.real {ω | Z i ω = 0}) :
    μ[fun ω ↦ ∑ i : Fin t, Z i ω] = ∑ i : Fin t, p i := by
  rw [integral_sum_of_ae_mem_Icc (fun i _ ↦ hZ i)
    (fun i _ ↦ ae_mem_Icc_of_measureReal_bernoulli (hZ i) (hp₁ i) (hp₀ i))]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_eq_of_measureReal_bernoulli (hZ i) (hp₁ i) (hp₀ i)

/-- **Two-sided deviation bound for independent heterogeneous Bernoulli sums**: let
`Z : Fin t → Ω → ℝ` be mutually independent a.e. measurable random variables on a probability
space `(Ω, μ)` satisfying `μ.real {ω | Z i ω = 1} = p i` and `p i = 1 - μ.real {ω | Z i ω = 0}`
for every `i : Fin t`. Then for any `0 < ε < 1 / 2`, setting
`μ_t = μ[fun ω' ↦ ∑ i : Fin t, Z i ω']`,
`μ.real {ω | ε * μ_t ≤ |(∑ i : Fin t, Z i ω) - μ_t|} ≤ 2 * exp (-(ε ^ 2 / 4) * μ_t)`. -/
theorem measureReal_abs_bernoulli_sum_sub_ge_le_two_mul_exp
    {t : ℕ} {Z : Fin t → Ω → ℝ} {p : Fin t → ℝ} {ε : ℝ}
    (h_indep : iIndepFun Z μ)
    (hZ : ∀ i, AEMeasurable (Z i) μ)
    (hp₁ : ∀ i, μ.real {ω | Z i ω = 1} = p i)
    (hp₀ : ∀ i, p i = 1 - μ.real {ω | Z i ω = 0})
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    μ.real {ω | ε * μ[fun ω' ↦ ∑ i : Fin t, Z i ω'] ≤
        |(∑ i : Fin t, Z i ω) - μ[fun ω' ↦ ∑ i : Fin t, Z i ω']|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * μ[fun ω' ↦ ∑ i : Fin t, Z i ω']) :=
  measureReal_abs_sum_sub_ge_mul_le_two_mul_exp h_indep
    (fun i _ ↦ hZ i)
    (fun i _ ↦ ae_mem_Icc_of_measureReal_bernoulli (hZ i) (hp₁ i) (hp₀ i))
    hε₀.le
    (hε₁.le.trans (by norm_num))

end HeterogeneousBernoulli

/-! ### High-threshold upper-tail Chernoff estimates -/

section HighThresholdChernoff

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Upper-tail `2 * m` exponential Chernoff bound**: for mutually independent `[0, 1]`-valued
random variables `(Z i)_{i ∈ s}` with total expectation `m = ∑ i ∈ s, μ[Z i]`,
`μ.real {ω | 2 * m ≤ ∑ i ∈ s, Z i ω} ≤ 2 * exp (-m / 16)`. -/
theorem measureReal_sum_ge_two_mul_le_two_mul_exp
    {Z : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun Z μ) (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | 2 * (∑ i ∈ s, μ[Z i]) ≤ ∑ i ∈ s, Z i ω} ≤
      2 * Real.exp (-(∑ i ∈ s, μ[Z i]) / 16) := by
  set m : ℝ := ∑ i ∈ s, μ[Z i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_Icc h01
  have h1 : (2 : ℝ) * m = (1 + 1) * m := by ring
  rw [h1]
  have h3 := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hZ h01 zero_le_one le_rfl
  have hexp_le : Real.exp (-m * (1 : ℝ) ^ 2 / 3) ≤ Real.exp (-m / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-m / 16) := (Real.exp_pos _).le
  linarith

private lemma exp_neg_two_mul_log_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hlog : -2 * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 2) := by
    rw [Real.log_pow]; ring
  rw [hlog, Real.exp_neg, Real.exp_log hsq_pos, one_div]

/-- **High-probability upper-tail Chernoff bound above `max (2 * m) (C * log n)`**: for mutually
independent `[0, 1]`-valued random variables `(Z i)_{i ∈ s}` with mean `m = ∑ i ∈ s, μ[Z i]`,
every integer `n ≥ 1`, every constant `C ≥ 15`, and every threshold
`a ≥ max (2 * m) (C * log n)`, `μ.real {ω | a ≤ ∑ i ∈ s, Z i ω} ≤ 1 / n ^ 2`. -/
theorem measureReal_sum_ge_of_max_le
    {Z : ι → Ω → ℝ} {s : Finset ι} {n : ℕ} {C a : ℝ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ n) (hC : 15 ≤ C)
    (ha : max (2 * (∑ i ∈ s, μ[Z i])) (C * Real.log (n : ℝ)) ≤ a) :
    μ.real {ω | a ≤ ∑ i ∈ s, Z i ω} ≤ 1 / (n : ℝ) ^ 2 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[Z i]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rcases le_or_gt ((C / 2) * Real.log (n : ℝ)) m with hm_ge | hm_lt
  · have h2m_le : (1 + 1) * m ≤ a := by
      linarith [le_max_left (2 * m) (C * Real.log (n : ℝ)), ha]
    have hsub : {ω | a ≤ ∑ i ∈ s, Z i ω} ⊆ {ω | (1 + 1) * m ≤ ∑ i ∈ s, Z i ω} :=
      fun _ hω ↦ h2m_le.trans hω
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hZ h01 zero_le_one le_rfl).trans
      ?_
    rw [← exp_neg_two_mul_log_eq hn]
    refine Real.exp_le_exp.mpr ?_
    have hC_log : (15 / 2) * Real.log (n : ℝ) ≤ (C / 2) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) hlog_nn
    linarith
  · have hCl_le : C * Real.log (n : ℝ) ≤ a :=
      (le_max_right (2 * m) (C * Real.log (n : ℝ))).trans ha
    have hsub : {ω | a ≤ ∑ i ∈ s, Z i ω} ⊆ {ω | C * Real.log (n : ℝ) ≤ ∑ i ∈ s, Z i ω} :=
      fun _ hω ↦ hCl_le.trans hω
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    calc
      μ.real {ω | C * Real.log (n : ℝ) ≤ ∑ i ∈ s, Z i ω}
        ≤ Real.exp (-1 * (C * Real.log (n : ℝ))) *
            mgf (fun ω ↦ ∑ i ∈ s, Z i ω) μ 1 :=
          measure_ge_le_exp_mul_mgf (C * Real.log (n : ℝ)) zero_le_one
            (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hZ h01 1)
      _ ≤ Real.exp (-1 * (C * Real.log (n : ℝ))) *
            Real.exp (m * (Real.exp 1 - 1)) := by
          gcongr
          exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hZ h01 1
      _ = Real.exp (-C * Real.log (n : ℝ) + m * (Real.exp 1 - 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-2 * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hexp1_gt : 0 < Real.exp 1 - 1 := by
            linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          have hexp1_lt : Real.exp 1 - 1 < 43 / 25 := by
            linarith [Real.exp_one_lt_d9]
          have hm_mul : m * (Real.exp 1 - 1) ≤
              ((C / 2) * Real.log (n : ℝ)) * (Real.exp 1 - 1) :=
            mul_le_mul_of_nonneg_right hm_lt.le hexp1_gt.le
          have hC_nn : 0 ≤ (C / 2) * Real.log (n : ℝ) := by positivity
          have hrate_mul : ((C / 2) * Real.log (n : ℝ)) * (Real.exp 1 - 1) ≤
              ((C / 2) * Real.log (n : ℝ)) * (43 / 25) :=
            mul_le_mul_of_nonneg_left hexp1_lt.le hC_nn
          have hC_log : (21 / 10 : ℝ) * Real.log (n : ℝ) ≤
              (7 / 50 : ℝ) * C * Real.log (n : ℝ) := by
            have h7 : (21 / 10 : ℝ) ≤ (7 / 50 : ℝ) * C := by linarith [hC]
            exact mul_le_mul_of_nonneg_right h7 hlog_nn
          linarith
      _ = 1 / (n : ℝ) ^ 2 := exp_neg_two_mul_log_eq hn

/-- **Low-mean logarithmic upper-tail Chernoff bound**: for mutually independent `[0, 1]`-valued
random variables `(Z i)_{i ∈ s}` and every integer `n ≥ 1`, if `∑ i ∈ s, μ[Z i] ≤ 50 * log n`, then
`μ.real {ω | 100 * log n ≤ ∑ i ∈ s, Z i ω} ≤ 1 / n ^ 2`. -/
theorem measureReal_sum_ge_hundred_log_le
    {Z : ι → Ω → ℝ} {s : Finset ι} {n : ℕ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ n) (hm : ∑ i ∈ s, μ[Z i] ≤ 50 * Real.log (n : ℝ)) :
    μ.real {ω | 100 * Real.log (n : ℝ) ≤ ∑ i ∈ s, Z i ω} ≤ 1 / (n : ℝ) ^ 2 :=
  measureReal_sum_ge_of_max_le h_indep hZ h01 hn (C := 100) (by norm_num)
    (max_le (by linarith [hm]) le_rfl)

/-- **Combined `max (2 * m) (100 * log n)` upper-tail Chernoff bound**: for mutually independent
`[0, 1]`-valued random variables `(Z i)_{i ∈ s}` and every integer `n ≥ 1`,
`μ.real {ω | max (2 * (∑ i ∈ s, μ[Z i])) (100 * log n) ≤ ∑ i ∈ s, Z i ω} ≤ 1 / n ^ 2`. -/
theorem measureReal_sum_ge_max_two_mul_hundred_log_le
    {Z : ι → Ω → ℝ} {s : Finset ι} {n : ℕ}
    (h_indep : iIndepFun Z μ) (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ n) :
    μ.real {ω | max (2 * (∑ i ∈ s, μ[Z i])) (100 * Real.log (n : ℝ)) ≤
        ∑ i ∈ s, Z i ω} ≤ 1 / (n : ℝ) ^ 2 :=
  measureReal_sum_ge_of_max_le h_indep hZ h01 hn (C := 100) (by norm_num) le_rfl

end HighThresholdChernoff

/-! ### Concrete heterogeneous Bernoulli product-measure witness -/

section Witness

/-- **Non-vacuity witness on a heterogeneous Bernoulli product space**: on `Ω = Fin 2 → ℕ`
equipped with `μ = Measure.pi fun i : Fin 2 ↦ Ber((1 : ℕ), 0, q i)` where `(q 0 : ℝ) = 1 / 4` and
`(q 1 : ℝ) = 1 / 2`, the non-identically-distributed Bernoulli coordinates `Z i ω = (ω i : ℝ)` and
relative deviation parameter `ε = 1 / 4 ∈ (0, 1 / 2)` satisfy all hypotheses of
`Papers.«arxiv-2301.05383».measureReal_abs_bernoulli_sum_sub_ge_le_two_mul_exp` simultaneously,
with mean `3 / 4`, strictly positive deviation probability, and the two-sided exponential bound. -/
theorem exists_heterogeneous_bernoulli_sum_deviation_witness :
    ∃ (q : Fin 2 → unitInterval),
      let μ : Measure (Fin 2 → ℕ) := Measure.pi fun i : Fin 2 ↦ Ber((1 : ℕ), 0, q i)
      let Z : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
      let p : Fin 2 → ℝ := fun i ↦ (q i : ℝ)
      Nontrivial (Fin 2 → ℕ) ∧
        IsProbabilityMeasure μ ∧
        iIndepFun Z μ ∧
        (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, μ.real {ω | Z i ω = 1} = p i) ∧
        (∀ i, p i = 1 - μ.real {ω | Z i ω = 0}) ∧
        p 0 = 1 / 4 ∧ p 1 = 1 / 2 ∧ p 0 ≠ p 1 ∧
        0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
        μ[fun ω ↦ ∑ i : Fin 2, Z i ω] = 3 / 4 ∧
        0 < μ.real {ω | (1 / 4) * μ[fun ω' ↦ ∑ i : Fin 2, Z i ω'] ≤
            |(∑ i : Fin 2, Z i ω) - μ[fun ω' ↦ ∑ i : Fin 2, Z i ω']|} ∧
        μ.real {ω | (1 / 4) * μ[fun ω' ↦ ∑ i : Fin 2, Z i ω'] ≤
            |(∑ i : Fin 2, Z i ω) - μ[fun ω' ↦ ∑ i : Fin 2, Z i ω']|} ≤
          2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 4) * μ[fun ω' ↦ ∑ i : Fin 2, Z i ω']) := by
  let q : Fin 2 → unitInterval :=
    ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun i : Fin 2 ↦ Ber((1 : ℕ), 0, q i)
  let Z : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  let p : Fin 2 → ℝ := fun i ↦ (q i : ℝ)
  have hp0_val : p 0 = 1 / 4 := rfl
  have hp1_val : p 1 = 1 / 2 := rfl
  have hp_ne : p 0 ≠ p 1 := by rw [hp0_val, hp1_val]; norm_num
  have h_indep : iIndepFun Z μ :=
    iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  have hZ : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_pi_apply i)).aemeasurable
  have hp₁ : ∀ i, μ.real {ω | Z i ω = 1} = p i := fun i ↦ by
    have hlaw : HasLaw (fun ω : Fin 2 → ℕ ↦ ω i) Ber((1 : ℕ), 0, q i) μ :=
      (measurePreserving_eval (fun j : Fin 2 ↦ Ber((1 : ℕ), 0, q j)) i).hasLaw
    have hset : ({ω : Fin 2 → ℕ | Z i ω = 1} : Set (Fin 2 → ℕ)) = {ω | ω i = 1} := by
      ext ω; simp [Z]
    rw [hset]
    exact measureReal_eq_one_of_hasLaw_bernoulliMeasure hlaw
  have hp₀ : ∀ i, p i = 1 - μ.real {ω | Z i ω = 0} := fun i ↦ by
    have hlaw : HasLaw (fun ω : Fin 2 → ℕ ↦ ω i) Ber((1 : ℕ), 0, q i) μ :=
      (measurePreserving_eval (fun j : Fin 2 ↦ Ber((1 : ℕ), 0, q j)) i).hasLaw
    have hset : ({ω : Fin 2 → ℕ | Z i ω = 0} : Set (Fin 2 → ℕ)) = {ω | ω i = 0} := by
      ext ω; simp [Z]
    rw [hset, measureReal_eq_zero_of_hasLaw_bernoulliMeasure hlaw]
    dsimp only [p]
    ring
  have hmean : μ[fun ω ↦ ∑ i : Fin 2, Z i ω] = 3 / 4 := by
    rw [integral_bernoulli_sum_eq hZ hp₁ hp₀, Fin.sum_univ_two, hp0_val, hp1_val]
    norm_num
  have hdev_pos :
      0 < μ.real {ω | (1 / 4) * μ[fun ω' ↦ ∑ i : Fin 2, Z i ω'] ≤
          |(∑ i : Fin 2, Z i ω) - μ[fun ω' ↦ ∑ i : Fin 2, Z i ω']|} := by
    let E₀ : Set (Fin 2 → ℕ) := Set.univ.pi fun _ : Fin 2 ↦ ({0} : Set ℕ)
    have hsub : E₀ ⊆ {ω | (1 / 4) * μ[fun ω' ↦ ∑ i : Fin 2, Z i ω'] ≤
        |(∑ i : Fin 2, Z i ω) - μ[fun ω' ↦ ∑ i : Fin 2, Z i ω']|} := by
      intro ω hω
      have h0 : ω 0 = 0 := by simpa [E₀] using hω 0 (Set.mem_univ 0)
      have h1 : ω 1 = 0 := by simpa [E₀] using hω 1 (Set.mem_univ 1)
      rw [Set.mem_ofPred_eq, hmean]
      simp only [Fin.sum_univ_two, Z, h0, h1, Nat.cast_zero, add_zero, zero_sub, abs_neg]
      norm_num
    have hE₀_val : μ.real E₀ = 3 / 8 := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
      have hb0 : (Ber((1 : ℕ), 0, q 0) {0}).toReal = 1 - p 0 :=
        bernoulliMeasure_real_apply_of_notMem_of_mem (q 0) (measurableSet_singleton 0)
          (by simp) rfl
      have hb1 : (Ber((1 : ℕ), 0, q 1) {0}).toReal = 1 - p 1 :=
        bernoulliMeasure_real_apply_of_notMem_of_mem (q 1) (measurableSet_singleton 0)
          (by simp) rfl
      rw [hb0, hb1, hp0_val, hp1_val]
      norm_num
    have hle := measureReal_mono hsub (measure_ne_top μ _)
    linarith
  have hbound :=
    measureReal_abs_bernoulli_sum_sub_ge_le_two_mul_exp h_indep hZ hp₁ hp₀
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨q, inferInstance, inferInstance, h_indep, hZ, hp₁, hp₀, hp0_val, hp1_val, hp_ne,
    by norm_num, by norm_num, hmean, hdev_pos, hbound⟩

end Witness

end Papers.arxiv_2301_05383
