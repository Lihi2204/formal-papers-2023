module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Analysis.Convolution.BoundaryHolder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Additive Chernoff Bounds, Maximal ODE Solutions, and Fiber Helpers

Additive-deviation Chernoff bounds for independent `[0, 1]`, Bernoulli, and binomial sums,
maximal ODE existence and boundary approach on bounded open domains in `ℝ × (Fin a → ℝ)`, and
discrete-fiber conditional expectation and truncation helpers under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330v2`).

## Main declarations

* `chernoff_sum_ge_le_exp`, `chernoff_sum_le_le_exp_of_pos`, `chernoff_sum_le_le_exp`,
  `chernoff_sum_bernoulli_ge_le_exp`, `chernoff_sum_bernoulli_le_le_exp_of_pos`,
  `chernoff_sum_bernoulli_le_le_exp`, `integral_natCast_of_hasLaw_binomial`,
  `chernoff_binomial_ge_le_exp`, `chernoff_binomial_le_le_exp_of_pos`,
  `chernoff_binomial_le_le_exp`: additive Chernoff bounds for independent `[0, 1]`, Bernoulli,
  and binomial sums.
* `compl_nonempty_of_isBounded`, `infDist_compl_eq_infDist_frontier_of_isBounded`,
  `IsODESystemSolOn`, `IsMaximalODESystemSol`, `exists_maximal_ode_solution`,
  `exists_maximal_ode_solution_of_lipschitzOnWith`,
  `IsMaximalODESystemSol.isODESystemSolOn_of_infDist_frontier_ge`: maximal ODE solution existence,
  uniqueness, and boundary approach on bounded open domains in $\mathbb{R} \times \mathbb{R}^a$.
* `condExp_comap_fintype_ae_eq`, `abs_condExp_sub_le_of_fiber_bound`,
  `abs_condExp_sub_le_of_fiber_bound_top`, `abs_condExp_indicator_sub_le`,
  `abs_condExp_indicator_sub_le_of_trend`, `abs_fiber_indicator_sub_le`: finite-fiber conditional
  expectation and truncation-error helpers.

## Source correspondence

Source file: `main.tex`:
* Section 2.2 (lines 191--201): additive Chernoff bounds.
* Section 2.3 (lines 203--239, Remark 2.2): maximal ODE solution on bounded open domains.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 1: Additive Chernoff Bounds (Section 2.2) -/

section Concentration

/-- **Additive upper-tail Chernoff bound for independent `[0, 1]` sums**: for mutually independent
`[0, 1]`-valued random variables `(X i)_{i ∈ s}` on `(Ω, μ)` and every `t ≥ 0`,
`μ.real {ω | (∑ i ∈ s, μ[X i]) + t ≤ ∑ i ∈ s, X i ω} ≤
  Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, μ[X i]) + t / 3)))`. -/
theorem chernoff_sum_ge_le_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ i ∈ s, μ[X i]) + t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, μ[X i]) + t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hae_zero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
        have h_each : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 := fun i hi ↦ by
          have hint_i : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
          have hnn_i : 0 ≤ᵐ[μ] X i := (h01 i hi).mono fun _ hω ↦ hω.1
          have hsum_zero : ∑ j ∈ s, μ[X j] = 0 := hm0.symm
          have hi0 : μ[X i] = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦
              integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1))).mp hsum_zero i hi
          exact (integral_eq_zero_iff_of_nonneg_ae hnn_i hint_i).mp hi0
        filter_upwards [(Filter.eventually_all_finset s).mpr h_each] with ω hω
        exact Finset.sum_eq_zero hω
      have hnull : μ {ω | (0 : ℝ) + t ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_zero)
        simp only [Set.mem_ofPred_eq, zero_add] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ : ℝ := t / m
    have hδ : 0 ≤ δ := div_nonneg ht hm_pos.le
    have hset : {ω | m + t ≤ ∑ i ∈ s, X i ω} = {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} := by
      have h1 : (1 + δ) * m = m + t := by dsimp [δ]; field_simp [hm_pos.ne']
      rw [h1]
    rw [hset]
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ).trans_eq ?_
    congr 1
    dsimp [δ]
    have hden1 : (2 + 2 * (t / m) / 3 : ℝ) ≠ 0 := by positivity
    have hden2 : (2 * (m + t / 3) : ℝ) ≠ 0 := by positivity
    change -m * (t / m) ^ 2 / (2 + 2 * (t / m) / 3) = -t ^ 2 / (2 * (m + t / 3))
    field_simp [hm_pos.ne', hden1, hden2]

/-- **Additive lower-tail Chernoff bound for independent `[0, 1]` sums (positive mean)**: for
mutually independent `[0, 1]`-valued random variables `(X i)_{i ∈ s}` with `0 < ∑ i ∈ s, μ[X i]`
and every `t ≥ 0`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, μ[X i]) - t} ≤
  Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, μ[X i]))`. -/
theorem chernoff_sum_le_le_exp_of_pos {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 < ∑ i ∈ s, μ[X i]) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, μ[X i]) - t} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, μ[X i])) := by
  set m : ℝ := ∑ i ∈ s, μ[X i]
  set δ : ℝ := t / m
  have hδ : 0 ≤ δ := div_nonneg ht hm.le
  have hset : {ω | ∑ i ∈ s, X i ω ≤ m - t} = {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m} := by
    have h1 : (1 - δ) * m = m - t := by dsimp [δ]; field_simp [hm.ne']
    rw [h1]
  rw [hset]
  refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ).trans_eq ?_
  congr 1
  dsimp [δ]
  change -m * (t / m) ^ 2 / 2 = -t ^ 2 / (2 * m)
  field_simp [hm.ne']

/-- **Unconditional additive lower-tail Chernoff bound for independent `[0, 1]` sums**: guards the
degenerate zero-mean case `∑ i ∈ s, μ[X i] = 0` cleanly (where the tail is `0` for `t > 0` and
`≤ 1` at `t = 0`). -/
theorem chernoff_sum_le_le_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, μ[X i]) - t} ≤
      if 0 < ∑ i ∈ s, μ[X i] then Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, μ[X i]))
      else if t = 0 then 1 else 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  split_ifs with hm_pos ht0
  · exact chernoff_sum_le_le_exp_of_pos h_indep hX h01 hm_pos ht
  · exact measureReal_le_one
  · have hm0 : m = 0 := le_antisymm (not_lt.mp hm_pos) hm
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, X i ω := by
      filter_upwards [(Filter.eventually_all_finset s).mpr h01] with ω hω
      exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
    have hnull : μ {ω | ∑ i ∈ s, X i ω ≤ m - t} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_nn)
      simp only [Set.mem_ofPred_eq, hm0, zero_sub] at hω ⊢
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma ae_mem_Icc_cast_of_hasLaw_bernoulli {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : Ω → ℕ} {p : unitInterval} (hZ : HasLaw Z Ber((1 : ℕ), 0, p) μ) :
    ∀ᵐ ω ∂μ, (Z ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun k : ℕ ↦ (k : ℝ) ∈ Set.Icc (0 : ℝ) 1) :=
    Measurable.of_discrete
  rw [hZ.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
    (by simp) (by simp)

private lemma integral_cast_of_hasLaw_bernoulli {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : Ω → ℕ} {p : unitInterval} (hZ : HasLaw Z Ber((1 : ℕ), 0, p) μ) :
    ∫ ω, (Z ω : ℝ) ∂μ = (p : ℝ) := by
  rw [← integral_map hZ.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hZ.map_eq,
    integral_bernoulliMeasure]
  simp

private lemma bernoulli_cast_chernoff_setup {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, p i) μ) :
    iIndepFun (fun i ω ↦ (X i ω : ℝ)) μ ∧
      (∀ i ∈ s, AEMeasurable (fun ω ↦ (X i ω : ℝ)) μ) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i ∈ s, ∫ ω, (X i ω : ℝ) ∂μ) = ∑ i ∈ s, (p i : ℝ) := by
  refine ⟨?_, fun i hi ↦ Measurable.of_discrete.comp_aemeasurable (hX i hi).aemeasurable,
    fun i hi ↦ ae_mem_Icc_cast_of_hasLaw_bernoulli (hX i hi),
    Finset.sum_congr rfl fun i hi ↦ integral_cast_of_hasLaw_bernoulli (hX i hi)⟩
  simpa [Function.comp_def] using
    h_indep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

/-- **Additive upper-tail Chernoff bound for heterogeneous Bernoulli sums**: for mutually
independent `X i ~ Bernoulli(p i)` (`i ∈ s`) and every `t ≥ 0`,
`μ.real {ω | (∑ i ∈ s, (p i : ℝ)) + t ≤ ((∑ i ∈ s, X i ω : ℕ) : ℝ)} ≤
  Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, (p i : ℝ)) + t / 3)))`. -/
theorem chernoff_sum_bernoulli_ge_le_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, p i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | (∑ i ∈ s, (p i : ℝ)) + t ≤ ((∑ i ∈ s, X i ω : ℕ) : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, (p i : ℝ)) + t / 3))) := by
  obtain ⟨hind', hmeas', h01', hmean⟩ := bernoulli_cast_chernoff_setup h_indep hX
  have h := chernoff_sum_ge_le_exp hind' hmeas' h01' ht
  simpa only [hmean, Nat.cast_sum] using h

/-- **Additive lower-tail Chernoff bound for heterogeneous Bernoulli sums (positive mean)**. -/
theorem chernoff_sum_bernoulli_le_le_exp_of_pos {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, p i) μ)
    (hm : 0 < ∑ i ∈ s, (p i : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ((∑ i ∈ s, X i ω : ℕ) : ℝ) ≤ (∑ i ∈ s, (p i : ℝ)) - t} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (p i : ℝ))) := by
  obtain ⟨hind', hmeas', h01', hmean⟩ := bernoulli_cast_chernoff_setup h_indep hX
  have h := chernoff_sum_le_le_exp_of_pos hind' hmeas' h01' (hmean.symm ▸ hm) ht
  simpa only [hmean, Nat.cast_sum] using h

/-- **Unconditional additive lower-tail Chernoff bound for heterogeneous Bernoulli sums**. -/
theorem chernoff_sum_bernoulli_le_le_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, HasLaw (X i) Ber((1 : ℕ), 0, p i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | ((∑ i ∈ s, X i ω : ℕ) : ℝ) ≤ (∑ i ∈ s, (p i : ℝ)) - t} ≤
      if 0 < ∑ i ∈ s, (p i : ℝ) then Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (p i : ℝ)))
      else if t = 0 then 1 else 0 := by
  obtain ⟨hind', hmeas', h01', hmean⟩ := bernoulli_cast_chernoff_setup h_indep hX
  have h := chernoff_sum_le_le_exp hind' hmeas' h01' ht
  simpa only [hmean, Nat.cast_sum] using h

/-- Expectation `P[fun ω ↦ (X ω : ℝ)] = (p : ℝ) * n` for `HasLaw X Bin(n, p) P`. -/
theorem integral_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    P[fun ω ↦ (X ω : ℝ)] = (p : ℝ) * n := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial (hcast.fun_comp hX)

private lemma measureReal_binomial_eq_bernoulli_pi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    {q : ℝ → Prop} (hq : MeasurableSet {y : ℝ | q y}) :
    P.real {ω | q (X ω : ℝ)} =
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real
        {ω : Fin n → ℕ | q ((∑ i ∈ Finset.univ, ω i : ℕ) : ℝ)} := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsum_nat : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  rw [(hcast.fun_comp hX).measureReal_eq hq, (hcast.fun_comp hsum_nat).measureReal_eq hq]

/-- **Binomial upper-tail Chernoff bound**: for `HasLaw X Bin(n, p) P` and any
`t ≥ 0`, `P.real {ω | P[X] + t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (P[X] + t / 3)))`. -/
theorem chernoff_binomial_ge_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | P[fun ω' ↦ (X ω' : ℝ)] + t ≤ (X ω : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (P[fun ω' ↦ (X ω' : ℝ)] + t / 3))) := by
  rw [integral_natCast_of_hasLaw_binomial hX,
    measureReal_binomial_eq_bernoulli_pi hX measurableSet_Ici]
  have h := chernoff_sum_bernoulli_ge_le_exp
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p)
    (s := Finset.univ) (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure p i) ht
  have hmean : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (p : ℝ)) = (p : ℝ) * n := by
    simp [mul_comm]
  rwa [hmean] at h

/-- **Binomial lower-tail Chernoff bound (positive mean)**: for
`HasLaw X Bin(n, p) P` with `0 < P[X]` and any `t ≥ 0`,
`P.real {ω | X ω ≤ P[X] - t} ≤ Real.exp (-t ^ 2 / (2 * P[X]))`. -/
theorem chernoff_binomial_le_le_exp_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    (hm : 0 < P[fun ω' ↦ (X ω' : ℝ)]) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (X ω : ℝ) ≤ P[fun ω' ↦ (X ω' : ℝ)] - t} ≤
      Real.exp (-t ^ 2 / (2 * P[fun ω' ↦ (X ω' : ℝ)])) := by
  rw [integral_natCast_of_hasLaw_binomial hX] at hm ⊢
  rw [measureReal_binomial_eq_bernoulli_pi hX measurableSet_Iic]
  have hmean : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (p : ℝ)) = (p : ℝ) * n := by
    simp [mul_comm]
  have h := chernoff_sum_bernoulli_le_le_exp_of_pos
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p)
    (s := Finset.univ) (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure p i) (hmean.symm ▸ hm) ht
  rwa [hmean] at h

/-- **Unconditional binomial lower-tail Chernoff bound**: guards the degenerate
`P[X] = 0` case cleanly (giving `0` when `t > 0` and `1` at `t = 0`). -/
theorem chernoff_binomial_le_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (X ω : ℝ) ≤ P[fun ω' ↦ (X ω' : ℝ)] - t} ≤
      if 0 < P[fun ω' ↦ (X ω' : ℝ)] then
        Real.exp (-t ^ 2 / (2 * P[fun ω' ↦ (X ω' : ℝ)]))
      else if t = 0 then 1 else 0 := by
  rw [integral_natCast_of_hasLaw_binomial hX,
    measureReal_binomial_eq_bernoulli_pi hX measurableSet_Iic]
  have hmean : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (p : ℝ)) = (p : ℝ) * n := by
    simp [mul_comm]
  have h := chernoff_sum_bernoulli_le_le_exp
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p)
    (s := Finset.univ) (fun i _ ↦ hasLaw_eval_pi_bernoulliMeasure p i) ht
  rwa [hmean] at h

end Concentration

/-! ### Section 2: Maximal ODE Solution on Bounded Open Domains (Section 2.3, Remark 2.2) -/

section MaximalODE

/-- Every bounded subset `𝒟` of `ℝ × (Fin a → ℝ)` has nonempty complement (in particular
`𝒟 ≠ Set.univ`). -/
theorem compl_nonempty_of_isBounded {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    (h𝒟 : Bornology.IsBounded 𝒟) : 𝒟ᶜ.Nonempty := by
  obtain ⟨C, hC⟩ := h𝒟.subset_closedBall (0 : ℝ × (Fin a → ℝ))
  refine ⟨(max C 0 + 1, 0), fun hmem ↦ ?_⟩
  have hle : dist (max C 0 + 1, (0 : Fin a → ℝ)) 0 ≤ C := mem_closedBall.mp (hC hmem)
  have hge : max C 0 + 1 ≤ dist (max C 0 + 1, (0 : Fin a → ℝ)) 0 := by
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    change max C 0 + 1 ≤ dist (max C 0 + 1) (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right C 0])]
  linarith [le_max_left C 0]

/-- On a bounded subset `𝒟 ⊆ ℝ × (Fin a → ℝ)`, the `ℓ^∞`-distance from any `x ∈ 𝒟` to `𝒟ᶜ`
coincides with the `ℓ^∞`-distance `Metric.infDist x (frontier 𝒟)` to `∂𝒟`. -/
theorem infDist_compl_eq_infDist_frontier_of_isBounded {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    (h𝒟 : Bornology.IsBounded 𝒟) {x : ℝ × (Fin a → ℝ)} (hx : x ∈ 𝒟) :
    Metric.infDist x 𝒟ᶜ = Metric.infDist x (frontier 𝒟) :=
  Metric.infDist_compl_eq_infDist_frontier
    (fun h ↦ let ⟨p, hp⟩ := compl_nonempty_of_isBounded h𝒟; hp (by rw [h]; trivial)) hx

/-- `IsODESystemSolOn F 𝒟 y₀ σ₀ y` states that `y : ℝ → Fin a → ℝ` solves the ODE system
`y_k'(s) = F_k(s, y(s))` (`1 ≤ k ≤ a`) with `y(0) = y₀`, continuous on `[0, σ₀]`, and remaining in
`𝒟` with right-derivative `F_k(s, y(s))` throughout `[0, σ₀)`. -/
def IsODESystemSolOn {a : ℕ} (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
    (𝒟 : Set (ℝ × (Fin a → ℝ))) (y₀ : Fin a → ℝ) (σ₀ : ℝ) (y : ℝ → Fin a → ℝ) : Prop :=
  0 ≤ σ₀ ∧ y 0 = y₀ ∧ ContinuousOn y (Set.Icc 0 σ₀) ∧
    (∀ s ∈ Set.Ico 0 σ₀, (s, y s) ∈ 𝒟) ∧
    ∀ s ∈ Set.Ico 0 σ₀, ∀ k : Fin a,
      HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ₀) s

/-- Unfolding definition of `IsODESystemSolOn`. -/
theorem isODESystemSolOn_def {a : ℕ} (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
    (𝒟 : Set (ℝ × (Fin a → ℝ))) (y₀ : Fin a → ℝ) (σ₀ : ℝ) (y : ℝ → Fin a → ℝ) :
    IsODESystemSolOn F 𝒟 y₀ σ₀ y =
      (0 ≤ σ₀ ∧ y 0 = y₀ ∧ ContinuousOn y (Set.Icc 0 σ₀) ∧
        (∀ s ∈ Set.Ico 0 σ₀, (s, y s) ∈ 𝒟) ∧
        ∀ s ∈ Set.Ico 0 σ₀, ∀ k : Fin a,
          HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ₀) s) := (rfl)

@[simp, grind =]
theorem isODESystemSolOn_iff {a : ℕ} {F : Fin a → ℝ × (Fin a → ℝ) → ℝ}
    {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ} {σ₀ : ℝ} {y : ℝ → Fin a → ℝ} :
    IsODESystemSolOn F 𝒟 y₀ σ₀ y ↔ 0 ≤ σ₀ ∧ y 0 = y₀ ∧ ContinuousOn y (Set.Icc 0 σ₀) ∧
      (∀ s ∈ Set.Ico 0 σ₀, (s, y s) ∈ 𝒟) ∧
      ∀ s ∈ Set.Ico 0 σ₀, ∀ k : Fin a,
        HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ₀) s := (Iff.rfl)

/-- `IsMaximalODESystemSol F 𝒟 y₀ σ_max y` states that `σ_max > 0` and `y : ℝ → Fin a → ℝ` form a
maximal forward solution of `y_k'(s) = F_k(s, y(s))`, `y(0) = y₀` on `[0, σ_max)` in `𝒟` that
approaches `∂𝒟` (`Metric.infDist (s, y s) (frontier 𝒟) → 0`) as `s → σ_max⁻`. -/
def IsMaximalODESystemSol {a : ℕ} (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
    (𝒟 : Set (ℝ × (Fin a → ℝ))) (y₀ : Fin a → ℝ) (σ_max : ℝ) (y : ℝ → Fin a → ℝ) : Prop :=
  0 < σ_max ∧ y 0 = y₀ ∧ (∀ s ∈ Set.Ico 0 σ_max, (s, y s) ∈ 𝒟) ∧
    (∀ s ∈ Set.Ico 0 σ_max, ∀ k : Fin a,
      HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ_max) s) ∧
    Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟)) (𝓝[<] σ_max) (nhds 0)

/-- Unfolding definition of `IsMaximalODESystemSol`. -/
theorem isMaximalODESystemSol_def {a : ℕ} (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
    (𝒟 : Set (ℝ × (Fin a → ℝ))) (y₀ : Fin a → ℝ) (σ_max : ℝ) (y : ℝ → Fin a → ℝ) :
    IsMaximalODESystemSol F 𝒟 y₀ σ_max y =
      (0 < σ_max ∧ y 0 = y₀ ∧ (∀ s ∈ Set.Ico 0 σ_max, (s, y s) ∈ 𝒟) ∧
        (∀ s ∈ Set.Ico 0 σ_max, ∀ k : Fin a,
          HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ_max) s) ∧
        Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟)) (𝓝[<] σ_max) (nhds 0)) :=
  (rfl)

@[simp, grind =]
theorem isMaximalODESystemSol_iff {a : ℕ} {F : Fin a → ℝ × (Fin a → ℝ) → ℝ}
    {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ} {σ_max : ℝ} {y : ℝ → Fin a → ℝ} :
    IsMaximalODESystemSol F 𝒟 y₀ σ_max y ↔
      0 < σ_max ∧ y 0 = y₀ ∧ (∀ s ∈ Set.Ico 0 σ_max, (s, y s) ∈ 𝒟) ∧
        (∀ s ∈ Set.Ico 0 σ_max, ∀ k : Fin a,
          HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ_max) s) ∧
        Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟)) (𝓝[<] σ_max) (nhds 0) :=
  (Iff.rfl)

/-- If a maximal ODE solution stays at positive distance `r > 0` from `∂𝒟` throughout `[0, σ₀)`
with `0 < σ₀`, then necessarily `σ₀ < σ_max`. -/
theorem IsMaximalODESystemSol.lt_of_infDist_frontier_ge {a : ℕ}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ}
    {σ_max σ₀ r : ℝ} {y : ℝ → Fin a → ℝ}
    (hy : IsMaximalODESystemSol F 𝒟 y₀ σ_max y) (_hσ : 0 < σ₀) (hr : 0 < r)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀, r ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    σ₀ < σ_max := by
  by_contra! hge
  have hev1 : ∀ᶠ s in 𝓝[<] σ_max, Metric.infDist (s, y s) (frontier 𝒟) < r :=
    hy.2.2.2.2.eventually (gt_mem_nhds hr)
  have hev2 : ∀ᶠ s in 𝓝[<] σ_max, s ∈ Set.Ioo 0 σ_max := Ioo_mem_nhdsLT hy.1
  obtain ⟨s, hs_lt, hs_mem⟩ := (hev1.and hev2).exists
  exact absurd (hdist s ⟨hs_mem.1.le, hs_mem.2.trans_le hge⟩) (not_le_of_gt hs_lt)

/-- Any horizon `σ₀ ≥ 0` on which a maximal ODE solution stays at positive distance `r > 0` from
`∂𝒟` yields an `IsODESystemSolOn F 𝒟 y₀ σ₀ y`. -/
theorem IsMaximalODESystemSol.isODESystemSolOn_of_infDist_frontier_ge {a : ℕ}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ}
    {σ_max σ₀ r : ℝ} {y : ℝ → Fin a → ℝ}
    (hy : IsMaximalODESystemSol F 𝒟 y₀ σ_max y) (hσ : 0 ≤ σ₀) (hr : 0 < r)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀, r ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    IsODESystemSolOn F 𝒟 y₀ σ₀ y := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · refine ⟨le_rfl, hy.2.1, ?_, fun _ hs ↦ absurd hs.2 (not_lt_of_ge hs.1),
      fun _ hs ↦ absurd hs.2 (not_lt_of_ge hs.1)⟩
    rw [Set.Icc_self]
    exact continuousOn_singleton y 0
  · have hlt : σ₀ < σ_max := hy.lt_of_infDist_frontier_ge hσ_pos hr hdist
    have hsub : Set.Icc 0 σ₀ ⊆ Set.Ico 0 σ_max := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hlt⟩
    have hcont_ico : ContinuousOn y (Set.Ico 0 σ_max) := by
      rw [continuousOn_pi]
      intro k s hs
      exact (hy.2.2.2.1 s hs k).continuousWithinAt
    refine ⟨hσ_pos.le, hy.2.1, hcont_ico.mono hsub,
      fun s hs ↦ hy.2.2.1 s ⟨hs.1, hs.2.trans hlt⟩, fun s hs k ↦ ?_⟩
    exact (hy.2.2.2.1 s ⟨hs.1, hs.2.trans hlt⟩ k).mono
      (fun _ hu ↦ ⟨hu.1, hu.2.trans hlt⟩)

private def autonField {a : ℕ} (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
    (p : ℝ × (Fin a → ℝ)) : ℝ × (Fin a → ℝ) :=
  (1, fun k ↦ F k p)

private lemma locallyLipschitzOn_autonField {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ}
    (hF : ∀ k : Fin a, LocallyLipschitzOn 𝒟 (F k)) :
    LocallyLipschitzOn 𝒟 (autonField F) := by
  intro z hz
  choose K U hU hLip using fun k : Fin a ↦ hF k hz
  refine ⟨Finset.univ.sup K, ⋂ k : Fin a, U k, Filter.iInter_mem.mpr hU, ?_⟩
  intro p hp q hq
  rw [Prod.edist_eq]
  change max (edist (1 : ℝ) 1) (edist (fun k ↦ F k p) (fun k ↦ F k q)) ≤ _
  rw [edist_self, zero_max, edist_pi_def]
  refine Finset.sup_le fun k _ ↦ ?_
  have hk := hLip k (Set.mem_iInter.mp hp k) (Set.mem_iInter.mp hq k)
  exact hk.trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ k)))
      zero_le)

private lemma fst_eq_of_isForwardODESolIco_autonField {a : ℕ}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ}
    {T : ℝ} {x : ℝ → ℝ × (Fin a → ℝ)}
    (hx : ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) T x) :
    ∀ s ∈ Set.Ico 0 T, (x s).1 = s := by
  intro s hs
  let g : ℝ → ℝ := fun u ↦ (x u).1 - u
  have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    exact continuous_fst.comp_continuousOn
      (hx.continuousOn.mono fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hs.2⟩)
  have hg_deriv : ∀ u ∈ Set.Ico 0 s, HasDerivWithinAt g 0 (Set.Ici u) u := fun u hu ↦ by
    have h1 := hx.hasDerivWithinAt_Ici ⟨hu.1, hu.2.trans hs.2⟩
    have hfst : HasDerivWithinAt (fun w ↦ (x w).1) 1 (Set.Ici u) u :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin a → ℝ)).hasFDerivAt.comp_hasDerivWithinAt u h1
    have hsub := hfst.sub (hasDerivWithinAt_id u (Set.Ici u))
    rw [sub_self] at hsub
    exact hsub
  have hnorm := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont hg_deriv
    (C := 0) (fun _ _ ↦ by simp) s ⟨hs.1, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g, hx.apply_zero]
  rw [hg0, sub_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hnorm
  dsimp [g] at hnorm
  linarith

private lemma isForwardODESolIco_autonField_of_components {a : ℕ}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {𝒟 : Set (ℝ × (Fin a → ℝ))} {y₀ : Fin a → ℝ}
    {T : ℝ} {z : ℝ → Fin a → ℝ} (hT : 0 < T) (hz0 : z 0 = y₀)
    (hmem : ∀ s ∈ Set.Ico 0 T, (s, z s) ∈ 𝒟)
    (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ k : Fin a,
      HasDerivWithinAt (fun u ↦ z u k) (F k (s, z s)) (Set.Ico 0 T) s) :
    ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) T (fun s ↦ (s, z s)) := by
  refine ⟨hT, Prod.ext rfl hz0, hmem, fun s hs ↦ ?_⟩
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_id s (Set.Ico 0 T)) ?_
  rw [hasDerivWithinAt_pi]
  exact hderiv s hs

/-- **Maximal ODE existence, uniqueness, and boundary approach on bounded open domains**
(Remark 2.2): for open bounded `𝒟 ⊆ ℝ × (Fin a → ℝ)`, `(0, y₀) ∈ 𝒟`, and locally Lipschitz
`F : Fin a → ℝ × (Fin a → ℝ) → ℝ` on `𝒟`, there exist a unique maximal existence time `σ_max > 0`
and a unique solution `y : ℝ → Fin a → ℝ` on `[0, σ_max)` such that `(s, y s)` exits every compact
subset of `𝒟` and approaches `∂𝒟` in `ℓ^∞`-distance as `s → σ_max⁻`. -/
theorem exists_maximal_ode_solution {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {y₀ : Fin a → ℝ} (hy₀ : (0, y₀) ∈ 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} (hF : ∀ k : Fin a, LocallyLipschitzOn 𝒟 (F k)) :
    ∃ (σ_max : ℝ) (y : ℝ → Fin a → ℝ),
      IsMaximalODESystemSol F 𝒟 y₀ σ_max y ∧
      (∀ s ∈ Set.Ioo 0 σ_max, ∀ k : Fin a, HasDerivAt (fun u ↦ y u k) (F k (s, y s)) s) ∧
      (∀ K : Set (ℝ × (Fin a → ℝ)), IsCompact K → K ⊆ 𝒟 →
        ∀ᶠ s in 𝓝[<] σ_max, (s, y s) ∉ K) ∧
      Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) 𝒟ᶜ) (𝓝[<] σ_max) (nhds 0) ∧
      (∀ (σ₀ : ℝ) (z : ℝ → Fin a → ℝ), IsODESystemSolOn F 𝒟 y₀ σ₀ z →
        σ₀ ≤ σ_max ∧ Set.EqOn z y (Set.Ico 0 σ₀)) ∧
      (∀ (σ' : ℝ) (z : ℝ → Fin a → ℝ), IsMaximalODESystemSol F 𝒟 y₀ σ' z →
        σ' = σ_max ∧ Set.EqOn z y (Set.Ico 0 σ_max)) := by
  have hv_lip : LocallyLipschitzOn 𝒟 (autonField F) := locallyLipschitzOn_autonField hF
  rcases ODE.exists_globalForwardODESol_or_compact_exit h𝒟_open hv_lip hy₀ with
    ⟨x, hx, _⟩ | ⟨σ_max, hσ_pos, x, hS_eq, hx_sol, _, hexit⟩
  · exfalso
    obtain ⟨C, hC⟩ := h𝒟_bdd.subset_closedBall (0 : ℝ × (Fin a → ℝ))
    let T₀ : ℝ := max C 0 + 1
    have hT₀ : 0 < T₀ := by positivity
    have hx_ico : ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) (T₀ + 1) x :=
      hx.restrict_Ico (by positivity)
    have hfst : (x T₀).1 = T₀ :=
      fst_eq_of_isForwardODESolIco_autonField hx_ico T₀ ⟨hT₀.le, by linarith⟩
    have hmem : x T₀ ∈ closedBall (0 : ℝ × (Fin a → ℝ)) C := hC (hx.mem_domain hT₀.le)
    have hle : |(x T₀).1| ≤ C := by
      have hd : dist (x T₀) 0 ≤ C := mem_closedBall.mp hmem
      rw [Prod.dist_eq] at hd
      have h1 : dist (x T₀).1 0 ≤ C := (le_max_left _ _).trans hd
      simpa only [Real.dist_eq, sub_zero] using h1
    rw [hfst, abs_of_pos hT₀] at hle
    linarith [le_max_left C 0]
  · let y : ℝ → Fin a → ℝ := fun s ↦ (x s).2
    have hx_pair : ∀ s ∈ Set.Ico 0 σ_max, x s = (s, y s) := fun s hs ↦
      Prod.ext (fst_eq_of_isForwardODESolIco_autonField hx_sol s hs) rfl
    have hy0 : y 0 = y₀ := congrArg Prod.snd hx_sol.apply_zero
    have hy_mem : ∀ s ∈ Set.Ico 0 σ_max, (s, y s) ∈ 𝒟 := fun s hs ↦
      hx_pair s hs ▸ hx_sol.mem_domain hs
    have hy_deriv : ∀ s ∈ Set.Ico 0 σ_max, ∀ k : Fin a,
        HasDerivWithinAt (fun u ↦ y u k) (F k (s, y s)) (Set.Ico 0 σ_max) s := by
      intro s hs k
      have hd := hx_sol.hasDerivWithinAt hs
      rw [hx_pair s hs] at hd
      have hsnd : HasDerivWithinAt y (fun j ↦ F j (s, y s)) (Set.Ico 0 σ_max) s :=
        (ContinuousLinearMap.snd ℝ ℝ (Fin a → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hd
      exact hasDerivWithinAt_pi.mp hsnd k
    have hy_derivAt : ∀ s ∈ Set.Ioo 0 σ_max, ∀ k : Fin a,
        HasDerivAt (fun u ↦ y u k) (F k (s, y s)) s := fun s hs k ↦
      (hy_deriv s ⟨hs.1.le, hs.2⟩ k).hasDerivAt (Ico_mem_nhds hs.1 hs.2)
    have hexit_ev : ∀ K : Set (ℝ × (Fin a → ℝ)), IsCompact K → K ⊆ 𝒟 →
        ∀ᶠ s in 𝓝[<] σ_max, (s, y s) ∉ K := fun K hK hK𝒟 ↦ by
      filter_upwards [ODE.eventually_not_mem_of_compact_exit (hexit K hK hK𝒟),
        Ioo_mem_nhdsLT hσ_pos] with s hs_out hs_ioo
      rw [← hx_pair s ⟨hs_ioo.1.le, hs_ioo.2⟩]
      exact hs_out
    have htend_compl : Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) 𝒟ᶜ)
        (𝓝[<] σ_max) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : Set (ℝ × (Fin a → ℝ)) :=
        closure 𝒟 ∩ {p | ε / 2 ≤ Metric.infDist p 𝒟ᶜ}
      have hK_closed : IsClosed K :=
        isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt 𝒟ᶜ))
      have hK_bdd : Bornology.IsBounded K := h𝒟_bdd.closure.subset Set.inter_subset_left
      have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
      have hK_sub : K ⊆ 𝒟 := fun p hp ↦ by
        by_contra hp_not
        have hzero : Metric.infDist p 𝒟ᶜ = 0 := Metric.infDist_zero_of_mem hp_not
        have hp2 : ε / 2 ≤ Metric.infDist p 𝒟ᶜ := hp.2
        linarith
      filter_upwards [hexit_ev K hK_comp hK_sub, Ioo_mem_nhdsLT hσ_pos] with s hs_not hs_ioo
      have hs_mem : (s, y s) ∈ 𝒟 := hy_mem s ⟨hs_ioo.1.le, hs_ioo.2⟩
      have hlt : Metric.infDist (s, y s) 𝒟ᶜ < ε / 2 := by
        by_contra! hge
        exact hs_not ⟨subset_closure hs_mem, hge⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      linarith
    have htend_front : Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟))
        (𝓝[<] σ_max) (nhds 0) := by
      refine htend_compl.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hσ_pos] with s hs
      exact infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd (hy_mem s ⟨hs.1.le, hs.2⟩)
    have hmax : IsMaximalODESystemSol F 𝒟 y₀ σ_max y :=
      ⟨hσ_pos, hy0, hy_mem, hy_deriv, htend_front⟩
    have huniq_on : ∀ (σ₀ : ℝ) (z : ℝ → Fin a → ℝ), IsODESystemSolOn F 𝒟 y₀ σ₀ z →
        σ₀ ≤ σ_max ∧ Set.EqOn z y (Set.Ico 0 σ₀) := by
      intro σ₀ z hz
      rcases hz.1.eq_or_lt with rfl | hσ_pos'
      · exact ⟨hσ_pos.le, fun _ hs ↦ absurd hs.2 (not_lt_of_ge hs.1)⟩
      · have hz_ico :
            ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) σ₀ (fun s ↦ (s, z s)) :=
          isForwardODESolIco_autonField_of_components hσ_pos' hz.2.1 hz.2.2.2.1 hz.2.2.2.2
        have hσ_le : σ₀ ≤ σ_max := by
          by_contra! hgt
          have hmem_S : σ_max ∈ ODE.forwardExistenceSet (autonField F) 𝒟 (0, y₀) :=
            ⟨fun s ↦ (s, z s), hz_ico.restrict_Icc hσ_pos.le hgt⟩
          rw [hS_eq] at hmem_S
          exact lt_irrefl σ_max hmem_S.2
        have hx_sub : ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) σ₀ x :=
          ⟨hσ_pos', hx_sol.apply_zero, fun s hs ↦ hx_sol.mem_domain ⟨hs.1, hs.2.trans_le hσ_le⟩,
            fun s hs ↦ (hx_sol.hasDerivWithinAt ⟨hs.1, hs.2.trans_le hσ_le⟩).mono
              (fun _ hu ↦ ⟨hu.1, hu.2.trans_le hσ_le⟩)⟩
        have heq_pair := ODE.eqOn_Ico_of_locallyLipschitzOn hv_lip hz_ico hx_sub
        exact ⟨hσ_le, fun s hs ↦ congrArg Prod.snd (heq_pair hs)⟩
    have huniq_max : ∀ (σ' : ℝ) (z : ℝ → Fin a → ℝ), IsMaximalODESystemSol F 𝒟 y₀ σ' z →
        σ' = σ_max ∧ Set.EqOn z y (Set.Ico 0 σ_max) := by
      intro σ' z hz
      have hz_ico :
          ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) σ' (fun s ↦ (s, z s)) :=
        isForwardODESolIco_autonField_of_components hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
      have hσ'_le : σ' ≤ σ_max := by
        by_contra! hgt
        have hmem_S : σ_max ∈ ODE.forwardExistenceSet (autonField F) 𝒟 (0, y₀) :=
          ⟨fun s ↦ (s, z s), hz_ico.restrict_Icc hσ_pos.le hgt⟩
        rw [hS_eq] at hmem_S
        exact lt_irrefl σ_max hmem_S.2
      have hx_sub : ODE.IsForwardODESolIco (autonField F) 𝒟 (0, y₀) σ' x :=
        ⟨hz.1, hx_sol.apply_zero, fun s hs ↦ hx_sol.mem_domain ⟨hs.1, hs.2.trans_le hσ'_le⟩,
          fun s hs ↦ (hx_sol.hasDerivWithinAt ⟨hs.1, hs.2.trans_le hσ'_le⟩).mono
            (fun _ hu ↦ ⟨hu.1, hu.2.trans_le hσ'_le⟩)⟩
      have heq_pair := ODE.eqOn_Ico_of_locallyLipschitzOn hv_lip hz_ico hx_sub
      have hσ'_eq : σ' = σ_max := by
        rcases hσ'_le.eq_or_lt with heq | hlt
        · exact heq
        · exfalso
          have hmem_end : (σ', y σ') ∈ 𝒟 := hy_mem σ' ⟨hz.1.le, hlt⟩
          have hr_pos : 0 < Metric.infDist (σ', y σ') 𝒟ᶜ :=
            (Metric.infDist_pos_iff_notMem_closure (compl_nonempty_of_isBounded h𝒟_bdd)).mp
              (by rw [h𝒟_open.isClosed_compl.closure_eq]; exact not_not.mpr hmem_end)
          have hcont_pt : ContinuousWithinAt (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟))
              (Set.Iio σ') σ' := by
            have hc1 : ContinuousWithinAt (fun s ↦ Metric.infDist (s, y s) 𝒟ᶜ)
                (Set.Iio σ') σ' := by
              have hc_x : ContinuousWithinAt x (Set.Ico 0 σ_max) σ' :=
                hx_sol.continuousOn σ' ⟨hz.1.le, hlt⟩
              have hc_x' : ContinuousWithinAt (fun s ↦ (s, y s)) (Set.Iio σ') σ' := by
                have hc_pair : ContinuousWithinAt (fun s ↦ (s, y s)) (Set.Ico 0 σ_max) σ' :=
                  hc_x.congr (fun s hs ↦ (hx_pair s hs).symm) (hx_pair σ' ⟨hz.1.le, hlt⟩).symm
                exact hc_pair.mono_of_mem_nhdsWithin <|
                  Filter.mem_of_superset (Ioo_mem_nhdsLT hz.1)
                    fun s hs ↦ ⟨hs.1.le, hs.2.trans hlt⟩
              exact (Metric.continuous_infDist_pt 𝒟ᶜ).continuousAt.comp_continuousWithinAt hc_x'
            refine hc1.congr_of_eventuallyEq ?_
              (infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd hmem_end).symm
            filter_upwards [Ioo_mem_nhdsLT hz.1] with s hs
            exact (infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd
              (hy_mem s ⟨hs.1.le, hs.2.trans hlt⟩)).symm
          have htend_z : Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) (frontier 𝒟))
              (𝓝[<] σ') (nhds 0) := by
            refine hz.2.2.2.2.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hz.1] with s hs
            have hzy : z s = y s := congrArg Prod.snd (heq_pair ⟨hs.1.le, hs.2⟩)
            rw [hzy]
          have hlim_eq : Metric.infDist (σ', y σ') (frontier 𝒟) = 0 :=
            tendsto_nhds_unique hcont_pt.tendsto htend_z
          rw [← infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd hmem_end] at hlim_eq
          linarith
      subst hσ'_eq
      exact ⟨rfl, fun s hs ↦ congrArg Prod.snd (heq_pair hs)⟩
    exact ⟨σ_max, y, hmax, hy_derivAt, hexit_ev, htend_compl, huniq_on, huniq_max⟩

/-- Specialization of `exists_maximal_ode_solution` when each `F k` is globally `K`-Lipschitz on
`𝒟`. -/
theorem exists_maximal_ode_solution_of_lipschitzOnWith {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {y₀ : Fin a → ℝ} (hy₀ : (0, y₀) ∈ 𝒟)
    {K : ℝ≥0} {F : Fin a → ℝ × (Fin a → ℝ) → ℝ}
    (hF : ∀ k : Fin a, LipschitzOnWith K (F k) 𝒟) :
    ∃ (σ_max : ℝ) (y : ℝ → Fin a → ℝ),
      IsMaximalODESystemSol F 𝒟 y₀ σ_max y ∧
      (∀ s ∈ Set.Ioo 0 σ_max, ∀ k : Fin a, HasDerivAt (fun u ↦ y u k) (F k (s, y s)) s) ∧
      Filter.Tendsto (fun s ↦ Metric.infDist (s, y s) 𝒟ᶜ) (𝓝[<] σ_max) (nhds 0) ∧
      (∀ (σ' : ℝ) (z : ℝ → Fin a → ℝ), IsMaximalODESystemSol F 𝒟 y₀ σ' z →
        σ' = σ_max ∧ Set.EqOn z y (Set.Ico 0 σ_max)) := by
  have hloc : ∀ k : Fin a, LocallyLipschitzOn 𝒟 (F k) := fun k _ _ ↦
    ⟨K, 𝒟, self_mem_nhdsWithin, hF k⟩
  obtain ⟨σ_max, y, hmax, hderivAt, _, htend, _, huniq⟩ :=
    exists_maximal_ode_solution h𝒟_open h𝒟_bdd hy₀ hloc
  exact ⟨σ_max, y, hmax, hderivAt, htend, huniq⟩

end MaximalODE

/-! ### Section 3: Finite-Fiber Conditional Expectation and Truncation Helpers -/

section FiberCondExp

/-- **Exact finite-fiber conditional expectation formula**: on a finite-measure space `(Ω, μ)`,
if `proj : Ω → α` is measurable into a finite discrete measurable space `α`, then
`μ[g | MeasurableSpace.comap proj mα]` agrees `μ`-a.e. with the fiber average
`ω ↦ (μ.real (proj ⁻¹' {proj ω}))⁻¹ * ∫ ω' in proj ⁻¹' {proj ω}, g ω' ∂μ`. -/
theorem condExp_comap_fintype_ae_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {proj : Ω → α} (hproj : Measurable proj)
    {g : Ω → ℝ} (hg : Integrable g μ) :
    μ[g | MeasurableSpace.comap proj mα] =ᵐ[μ]
      fun ω ↦ (μ.real (proj ⁻¹' {proj ω}))⁻¹ * ∫ ω' in proj ⁻¹' {proj ω}, g ω' ∂μ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let m₀ : MeasurableSpace Ω := MeasurableSpace.comap proj mα
  have hm₀ : m₀ ≤ mΩ := hproj.comap_le
  let H : α → ℝ := fun x ↦ (μ.real (proj ⁻¹' {x}))⁻¹ * ∫ ω' in proj ⁻¹' {x}, g ω' ∂μ
  let h : Ω → ℝ := H ∘ proj
  have hH_meas : StronglyMeasurable H := Measurable.of_discrete.stronglyMeasurable
  have hh_meas : StronglyMeasurable[m₀] h :=
    hH_meas.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hh_int : Integrable h μ := by
    refine Integrable.of_bound (hh_meas.mono hm₀).aestronglyMeasurable
      (∑ x : α, |H x|) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (H x)) (Finset.mem_univ (proj ω))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hg
    (fun s _ _ ↦ hh_int.integrableOn) (fun s hs _ ↦ ?_) hh_meas.aestronglyMeasurable
  obtain ⟨A, _, rfl⟩ := hs
  let S_fin : Finset α := Finset.univ.filter (· ∈ A)
  have hpre : proj ⁻¹' A = ⋃ x ∈ S_fin, proj ⁻¹' ({x} : Set α) := by
    ext ω
    simp [S_fin]
  have hdisj : Set.Pairwise (S_fin : Set α)
      (Function.onFun Disjoint fun x : α ↦ proj ⁻¹' ({x} : Set α)) :=
    fun x _ y _ hxy ↦ Disjoint.preimage proj (Set.disjoint_singleton.mpr hxy)
  have hmeas_fib : ∀ x ∈ S_fin, MeasurableSet[mΩ] (proj ⁻¹' ({x} : Set α)) :=
    fun x _ ↦ (MeasurableSet.of_discrete (s := ({x} : Set α))).preimage hproj
  change ∫ ω in proj ⁻¹' A, h ω ∂μ = ∫ ω in proj ⁻¹' A, g ω ∂μ
  rw [hpre, integral_biUnion_finset S_fin hmeas_fib hdisj (fun _ _ ↦ hh_int.integrableOn),
    integral_biUnion_finset S_fin hmeas_fib hdisj (fun _ _ ↦ hg.integrableOn)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let F : Set Ω := proj ⁻¹' ({x} : Set α)
  have hconst_on : EqOn h (fun _ ↦ H x) F := fun ω hω ↦ by
    change H (proj ω) = H x
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [hω]
  have hF_meas : MeasurableSet[mΩ] F :=
    (MeasurableSet.of_discrete (s := ({x} : Set α))).preimage hproj
  rw [setIntegral_congr_fun hF_meas hconst_on, setIntegral_const, smul_eq_mul]
  by_cases hμ0 : μ F = 0
  · have hμ_zero : μ.real F = 0 := by simp [Measure.real, hμ0]
    have hg0 : ∫ ω in F, g ω ∂μ = 0 := setIntegral_measure_zero g hμ0
    rw [hμ_zero, zero_mul, hg0]
  · have hpos : 0 < μ.real F := ENNReal.toReal_pos hμ0 (measure_ne_top μ F)
    dsimp [H, F]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **Finite-fiber conditional expectation bound**: if `proj : Ω → α` (`[Finite α]`, discrete
`mα`) is measurable and on every fiber `proj ⁻¹' {x}` of nonzero `μ`-measure intersecting
`ActiveSet`, the fiber average of `g` is within `δ` of `target x`, then
`|μ[g | MeasurableSpace.comap proj mα] ω - target (proj ω)| ≤ δ` for `μ`-a.e. `ω ∈ ActiveSet`. -/
theorem abs_condExp_sub_le_of_fiber_bound {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {proj : Ω → α} (hproj : Measurable proj)
    {g : Ω → ℝ} (hg : Integrable g μ) {target : α → ℝ} {ActiveSet : Set Ω} {δ : ℝ}
    (hfiber : ∀ x : α, μ (proj ⁻¹' {x}) ≠ 0 → (∃ ω ∈ ActiveSet, proj ω = x) →
      |(μ.real (proj ⁻¹' {x}))⁻¹ * (∫ ω in proj ⁻¹' {x}, g ω ∂μ) - target x| ≤ δ) :
    ∀ᵐ ω ∂μ, ω ∈ ActiveSet →
      |μ[g | MeasurableSpace.comap proj mα] ω - target (proj ω)| ≤ δ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hae_fib : ∀ᵐ ω ∂μ, μ (proj ⁻¹' {proj ω}) ≠ 0 := by
    rw [ae_iff]
    let Z : Finset α := Finset.univ.filter fun x : α ↦ μ (proj ⁻¹' {x}) = 0
    have hsub : {ω : Ω | ¬ μ (proj ⁻¹' {proj ω}) ≠ 0} ⊆
        ⋃ x ∈ Z, proj ⁻¹' ({x} : Set α) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_not] at hω
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩) rfl
    exact measure_mono_null hsub
      ((measure_biUnion_null_iff Z.countable_toSet).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2)
  filter_upwards [condExp_comap_fintype_ae_eq hproj hg, hae_fib] with ω hce hne hact
  rw [hce]
  exact hfiber (proj ω) hne ⟨ω, hact, rfl⟩

/-- Specialization of `abs_condExp_sub_le_of_fiber_bound` directly on
`MeasurableSpace.comap proj ⊤` without requiring an ambient `MeasurableSpace α` instance. -/
theorem abs_condExp_sub_le_of_fiber_bound_top {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [Finite α] {μ : Measure Ω} [IsFiniteMeasure μ] {proj : Ω → α}
    (hproj : ∀ x : α, MeasurableSet (proj ⁻¹' {x}))
    {g : Ω → ℝ} (hg : Integrable g μ) {target : α → ℝ} {ActiveSet : Set Ω} {δ : ℝ}
    (hfiber : ∀ x : α, μ (proj ⁻¹' {x}) ≠ 0 → (∃ ω ∈ ActiveSet, proj ω = x) →
      |(μ.real (proj ⁻¹' {x}))⁻¹ * (∫ ω in proj ⁻¹' {x}, g ω ∂μ) - target x| ≤ δ) :
    ∀ᵐ ω ∂μ, ω ∈ ActiveSet →
      |μ[g | MeasurableSpace.comap proj ⊤] ω - target (proj ω)| ≤ δ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have hm : Measurable proj := fun A _ ↦ by
    have hA : proj ⁻¹' A = ⋃ x ∈ Finset.univ.filter (· ∈ A), proj ⁻¹' ({x} : Set α) := by
      ext ω; simp
    rw [hA]
    exact Finset.measurableSet_biUnion _ fun x _ ↦ hproj x
  exact abs_condExp_sub_le_of_fiber_bound (mα := ⊤) hm hg hfiber

/-- **Conditional-expectation truncation error bound**: if `|Z ω| ≤ M_max` `μ`-a.e. outside `B`,
then `|μ[B.indicator Z | m] ω - μ[Z | m] ω| ≤ M_max * μ[Bᶜ.indicator 1 | m] ω` `μ`-a.e. -/
theorem abs_condExp_indicator_sub_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} (_hm : m ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ)
    {B : Set Ω} (hB : MeasurableSet B) {M_max : ℝ} (_hM : 0 ≤ M_max)
    (hbdd : ∀ᵐ ω ∂μ, ω ∉ B → |Z ω| ≤ M_max) :
    ∀ᵐ ω ∂μ, |μ[B.indicator Z | m] ω - μ[Z | m] ω| ≤
      M_max * μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
  have hZB_int : Integrable (B.indicator Z) μ := hZ.indicator hB
  have hZBc_int : Integrable (Bᶜ.indicator Z) μ := hZ.indicator hB.compl
  have h1Bc_int : Integrable (Bᶜ.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB.compl
  have hsplit : B.indicator Z - Z = -(Bᶜ.indicator Z) := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  have hupper : Bᶜ.indicator Z ≤ᵐ[μ] M_max • Bᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hbdd] with ω hω
    by_cases hmem : ω ∈ B
    · simp [hmem]
    · simp only [Pi.smul_apply, smul_eq_mul, Set.mem_compl_iff, hmem, not_false_eq_true,
        Set.indicator_of_mem, mul_one]
      exact (le_abs_self _).trans (hω hmem)
  have hlower : -(M_max • Bᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[μ] Bᶜ.indicator Z := by
    filter_upwards [hbdd] with ω hω
    by_cases hmem : ω ∈ B
    · simp [hmem]
    · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Set.mem_compl_iff, hmem,
        not_false_eq_true, Set.indicator_of_mem, mul_one]
      linarith [(abs_le.mp (hω hmem)).1]
  have hce_sub : μ[B.indicator Z - Z | m] =ᵐ[μ] μ[B.indicator Z | m] - μ[Z | m] :=
    condExp_sub hZB_int hZ m
  rw [hsplit] at hce_sub
  have hce_neg : μ[-(Bᶜ.indicator Z) | m] =ᵐ[μ] -μ[Bᶜ.indicator Z | m] :=
    condExp_neg (Bᶜ.indicator Z) m
  have hce_up := condExp_mono (m := m) hZBc_int (h1Bc_int.smul M_max) hupper
  have hce_low := condExp_mono (m := m) (h1Bc_int.smul M_max).neg hZBc_int hlower
  have hce_mul : μ[M_max • Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      M_max • μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m] :=
    condExp_smul M_max (Bᶜ.indicator (fun _ ↦ (1 : ℝ))) m
  have hce_mul_neg : μ[-(M_max • Bᶜ.indicator (fun _ ↦ (1 : ℝ))) | m] =ᵐ[μ]
      -(M_max • μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m]) :=
    (condExp_neg (M_max • Bᶜ.indicator (fun _ ↦ (1 : ℝ))) m).trans
      (hce_mul.mono fun _ h ↦ by simp only [Pi.neg_apply]; rw [h])
  filter_upwards [hce_sub, hce_neg, hce_up, hce_low, hce_mul, hce_mul_neg] with
    ω h1 h2 hup hlow hm1 hm2
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 hm1 hm2
  have heq : μ[B.indicator Z | m] ω - μ[Z | m] ω = -μ[Bᶜ.indicator Z | m] ω := h1.symm.trans h2
  rw [heq, abs_neg, abs_le]
  exact ⟨hm2 ▸ hlow, hup.trans_eq hm1⟩

/-- **Combined trend-plus-truncation helper**: converts an untruncated conditional-expectation
trend bound `|μ[Z | m] - target| ≤ δ₀` and conditional bad-step probability bound
`μ[Bᶜ.indicator 1 | m] ≤ p_bad` on `ActiveSet` into the truncated trend bound
`|μ[B.indicator Z | m] - target| ≤ δ₀ + M_max * p_bad`. -/
theorem abs_condExp_indicator_sub_le_of_trend {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ] {Z target : Ω → ℝ} (hZ : Integrable Z μ)
    {ActiveSet B : Set Ω} (hB : MeasurableSet B) {δ₀ M_max p_bad : ℝ} (hM : 0 ≤ M_max)
    (hbdd : ∀ᵐ ω ∂μ, ω ∉ B → |Z ω| ≤ M_max)
    (htrend : ∀ᵐ ω ∂μ, ω ∈ ActiveSet → |μ[Z | m] ω - target ω| ≤ δ₀)
    (hbad : ∀ᵐ ω ∂μ, ω ∈ ActiveSet → μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ p_bad) :
    ∀ᵐ ω ∂μ, ω ∈ ActiveSet → |μ[B.indicator Z | m] ω - target ω| ≤ δ₀ + M_max * p_bad := by
  filter_upwards [abs_condExp_indicator_sub_le hm hZ hB hM hbdd, htrend, hbad] with
    ω htrunc htr hbd hact
  calc
    |μ[B.indicator Z | m] ω - target ω|
      = |(μ[B.indicator Z | m] ω - μ[Z | m] ω) + (μ[Z | m] ω - target ω)| := by ring_nf
    _ ≤ |μ[B.indicator Z | m] ω - μ[Z | m] ω| + |μ[Z | m] ω - target ω| := abs_add_le _ _
    _ ≤ M_max * μ[Bᶜ.indicator (fun _ ↦ (1 : ℝ)) | m] ω + δ₀ := add_le_add htrunc (htr hact)
    _ ≤ M_max * p_bad + δ₀ := by gcongr; exact hbd hact
    _ = δ₀ + M_max * p_bad := by ring

/-- **Fiber-average truncation error bound**: on any measurable fiber `F` (`μ F ≠ 0`), truncating
`Z` to a measurable good event `B` shifts the fiber expectation by at most
`M_max * (μ.real (F ∩ Bᶜ) / μ.real F)` whenever `|Z ω| ≤ M_max` on `F \ B`. -/
theorem abs_fiber_indicator_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {F B : Set Ω} (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hμF : μ F ≠ 0) {Z : Ω → ℝ} (hZ : IntegrableOn Z F μ) {M_max : ℝ} (_hM : 0 ≤ M_max)
    (hbdd : ∀ ω ∈ F \ B, |Z ω| ≤ M_max) :
    |(μ.real F)⁻¹ * (∫ ω in F, B.indicator Z ω ∂μ) -
        (μ.real F)⁻¹ * (∫ ω in F, Z ω ∂μ)| ≤
      M_max * (μ.real (F ∩ Bᶜ) / μ.real F) := by
  have hpos : 0 < μ.real F := ENNReal.toReal_pos hμF (measure_ne_top μ F)
  have hZB : IntegrableOn (B.indicator Z) F μ := hZ.indicator hB
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← integral_sub hZB hZ]
  have hsub_eq : EqOn (fun ω ↦ B.indicator Z ω - Z ω) (fun ω ↦ -(Bᶜ.indicator Z ω)) F := by
    intro ω _
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [setIntegral_congr_fun hF hsub_eq, integral_neg, abs_neg]
  have hind_int : IntegrableOn (Bᶜ.indicator Z) F μ := hZ.indicator hB.compl
  have hnorm_le : |∫ ω in F, Bᶜ.indicator Z ω ∂μ| ≤ ∫ ω in F, |Bᶜ.indicator Z ω| ∂μ :=
    abs_integral_le_integral_abs
  have hdom : ∀ ω ∈ F, |Bᶜ.indicator Z ω| ≤ M_max * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω hωF
    by_cases hωB : ω ∈ B
    · simp [hωB]
    · simp only [Set.mem_compl_iff, hωB, not_false_eq_true, Set.indicator_of_mem, mul_one]
      exact hbdd ω ⟨hωF, hωB⟩
  have hrhs_int : IntegrableOn (fun ω ↦ M_max * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) F μ :=
    ((integrableOn_const (hs := measure_ne_top μ F)).indicator hB.compl).const_mul M_max
  have hint_le : ∫ ω in F, |Bᶜ.indicator Z ω| ∂μ ≤
      ∫ ω in F, M_max * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    setIntegral_mono_on hind_int.norm hrhs_int hF hdom
  have hrhs_eq : (∫ ω in F, M_max * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      M_max * μ.real (F ∩ Bᶜ) := by
    rw [integral_const_mul, setIntegral_indicator hB.compl, setIntegral_const, smul_eq_mul,
      mul_one]
  calc
    (μ.real F)⁻¹ * |∫ ω in F, Bᶜ.indicator Z ω ∂μ|
      ≤ (μ.real F)⁻¹ * (M_max * μ.real (F ∩ Bᶜ)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans (hint_le.trans_eq hrhs_eq))
          (inv_pos.mpr hpos).le
    _ = M_max * (μ.real (F ∩ Bᶜ) / μ.real F) := by ring

end FiberCondExp

end Papers.arxiv_2302_13330
