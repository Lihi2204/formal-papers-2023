module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06478.Defs

import Mathlib.Data.PNat.Interval
import Papers.arxiv_2304_06478.FundamentalLemma
import Papers.arxiv_2304_06478.RecurrenceTransience

/-!
# Eventually Bounded Generation Drops and Infinitely-Often Attainment

This module formalizes the fine pathwise analysis of generation drops in the fast-rescue regime of
the single-migrant population Markov chain introduced by Ben-Ari and Schinazi
(`arXiv:2304.06478v1`, Section 3.2).

Given a size-dependent mortality sequence `c : ℕ+ → unitInterval` with `0 < c(k) < 1` for every
`k : ℕ+`, assume:
1. the summability condition $\sum_{k \ge 1} (k c(k))^{1 + \gamma} < \infty$ for some real
   $\gamma \ge 0$, which automatically implies $\lim_{k \to \infty} k c(k) = 0$ and the existence
   of a minimal nonnegative integer $\gamma_0 \in \mathbb{N}$ (`minDropBound c`) with
   $\sum_{k \ge 1} (k c(k))^{1 + \gamma_0} < \infty$; and
2. the adjacent-ratio regularity condition $\limsup_{k \to \infty} c(k) / c(k + 1) < \infty$.

Under these hypotheses, almost surely:
* there exists a random time $n_0$ such that every generation drop satisfies $Y_n \le \gamma_0$ for
  all $n \ge n_0$; and
* for every integer $0 \le k \le \gamma_0$, $Y_n = k$ occurs infinitely often.

Both statements are proved on canonical path space `markovChainLaw ν (migrantKernel c)` in terms of
`pathDrop` and transferred to arbitrary filtered realizations `(X, Y)` satisfying
$X_{n + 1} = X_n - Y_{n + 1} + 1$.

## Main declarations

* `Papers.«arxiv-2304.06478».tendsto_mul_zero_of_summable_rpow`: convergence $k c(k) \to 0$
  whenever $\sum_{k \in \mathbb{N}_+} (k c(k))^{1 + \gamma} < \infty$ with $\gamma \ge 0$.
* `Papers.«arxiv-2304.06478».exists_nat_summable_pow_of_summable_rpow`,
  `Papers.«arxiv-2304.06478».exists_summable_rpow_iff_exists_nat_summable_pow`: existence of a
  nonnegative integer exponent $m \in \mathbb{N}$ with
  $\sum_{k \in \mathbb{N}_+} (k c(k))^{1 + m} < \infty$.
* `Papers.«arxiv-2304.06478».minDropBound`: the minimal nonnegative integer
  $\gamma_0 \in \mathbb{N}$ such that
  $\sum_{k \in \mathbb{N}_+} (k c(k))^{1 + \gamma_0} < \infty$, together with
  `summable_pow_one_add_minDropBound`, `not_summable_pow_one_add_of_lt_minDropBound`,
  `not_summable_pow_of_le_minDropBound`, `minDropBound_eq_of_summable_of_forall_lt`, and
  `minDropBound_eq_zero_of_summable`.
* `Papers.«arxiv-2304.06478».ae_eventually_pathDrop_le_minDropBound`,
  `Papers.«arxiv-2304.06478».ae_infinite_pathDrop_eq_of_le_minDropBound`,
  `Papers.«arxiv-2304.06478».ae_eventually_le_and_infinite_eq_pathDrop`: almost-sure eventual
  upper bound `pathDrop ω n ≤ minDropBound c` and infinitely-often attainment
  `pathDrop ω n = k` for all `k ≤ minDropBound c` under `markovChainLaw ν (migrantKernel c)`.
* `Papers.«arxiv-2304.06478».IsMarkovChain.ae_eventually_drop_le_minDropBound`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.ae_infinite_drop_eq_of_le_minDropBound`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.ae_eventually_le_and_infinite_eq_drop`: corresponding
  almost-sure results for any filtered Markov chain `(X, Y)` satisfying
  $X_{n + 1} = X_n - Y_{n + 1} + 1$.

## Source correspondence

* `main.tex` (`arXiv:2304.06478v1`):
  * Section 3.2 (`\label{eq:convergence}` and line 269):
    `tendsto_mul_zero_of_summable_rpow`, `exists_nat_summable_pow_of_summable_rpow`,
    `exists_summable_rpow_iff_exists_nat_summable_pow`, `minDropBound`,
    `summable_pow_one_add_minDropBound`, `not_summable_pow_one_add_of_lt_minDropBound`,
    `not_summable_pow_of_le_minDropBound`, `minDropBound_eq_of_summable_of_forall_lt`,
    `minDropBound_eq_zero_of_summable`.
  * Section 3.2 (`\label{eq:regularity}`, `\label{thm:fine}`):
    `ae_eventually_pathDrop_le_minDropBound`, `ae_infinite_pathDrop_eq_of_le_minDropBound`,
    `ae_eventually_le_and_infinite_eq_pathDrop`,
    `IsMarkovChain.ae_eventually_drop_le_minDropBound`,
    `IsMarkovChain.ae_infinite_drop_eq_of_le_minDropBound`,
    `IsMarkovChain.ae_eventually_le_and_infinite_eq_drop`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat BigOperators Topology unitInterval Papers.arxiv_2304_06478

/-! ### 1. Summability of `(k c(k))^{1 + γ}` and minimal integer exponent `minDropBound` -/

private lemma atTop_le_cofinite_pnat : (atTop : Filter ℕ+) ≤ cofinite := by
  intro s hs
  rw [mem_cofinite] at hs
  obtain ⟨B, hB⟩ := hs.bddAbove
  refine mem_atTop_sets.mpr ⟨B + 1, fun k hk ↦ ?_⟩
  by_contra hnot
  have hle : k ≤ B := hB hnot
  have hlt : B < B + 1 := PNat.lt_add_right B 1
  exact (hlt.trans_le hk).not_ge hle

/-- If `∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` for some `γ ≥ 0`, then `k c(k) → 0` as `k → ∞`. -/
theorem tendsto_mul_zero_of_summable_rpow {c : ℕ+ → unitInterval} {γ : ℝ} (hγ : 0 ≤ γ)
    (hs : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ))) :
    Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)) atTop (𝓝 0) :=
    hs.tendsto_cofinite_zero.mono_left atTop_le_cofinite_pnat
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε ^ (1 + γ) := Real.rpow_pos_of_pos hε (1 + γ)
  filter_upwards [hrpow0.eventually_lt_const hδ] with k hk
  have hu0 : 0 ≤ (k : ℝ) * (c k : ℝ) := mul_nonneg (Nat.cast_nonneg _) (c k).2.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]
  by_contra! hge
  have hle : ε ^ (1 + γ) ≤ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ) :=
    Real.rpow_le_rpow hε.le hge (by linarith)
  exact hk.not_ge hle

/-- If `∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` for some `γ ≥ 0`, then there exists a natural number
`m : ℕ` such that `∑_{k ∈ ℕ+} (k c(k))^{1 + m} < ∞`. -/
theorem exists_nat_summable_pow_of_summable_rpow {c : ℕ+ → unitInterval} {γ : ℝ} (hγ : 0 ≤ γ)
    (hs : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ))) :
    ∃ m : ℕ, Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m)) := by
  refine ⟨⌈γ⌉₊, ?_⟩
  set m : ℕ := ⌈γ⌉₊
  have h0 := tendsto_mul_zero_of_summable_rpow hγ hs
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h0.eventually_lt_const one_pos)
  refine Summable.of_norm_bounded_eventually hs ?_
  have hfin : {k : ℕ+ | k < K}.Finite := Set.finite_Iio K
  refine Filter.mem_cofinite.mpr (hfin.subset fun k hk ↦ ?_)
  change ¬ ‖((k : ℝ) * (c k : ℝ)) ^ (1 + m)‖ ≤ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ) at hk
  by_contra hnotlt
  have hge : K ≤ k := not_lt.mp hnotlt
  set u : ℝ := (k : ℝ) * (c k : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (c k).2.1
  have hu1 : u ≤ 1 := (hK k hge).le
  have hnorm : ‖u ^ (1 + m)‖ = u ^ (1 + m) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _)]
  have hle : u ^ (1 + m) ≤ u ^ (1 + γ) := by
    rcases eq_or_lt_of_le hu0 with h0_eq | hupos
    · rw [← h0_eq, zero_pow (by omega)]
      exact Real.rpow_nonneg le_rfl _
    · rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hupos hu1 ?_
      have hm_ge : γ ≤ (m : ℝ) := Nat.le_ceil γ
      push_cast
      linarith
  exact hk (by rw [hnorm]; exact hle)

/-- Equivalence between real-exponent summability `∃ γ ≥ 0, ∑ (k c(k))^{1 + γ} < ∞` and
integer-exponent summability `∃ m : ℕ, ∑ (k c(k))^{1 + m} < ∞`. -/
theorem exists_summable_rpow_iff_exists_nat_summable_pow {c : ℕ+ → unitInterval} :
    (∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ))) ↔
      ∃ m : ℕ, Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m)) := by
  constructor
  · rintro ⟨γ, hγ, hs⟩
    exact exists_nat_summable_pow_of_summable_rpow hγ hs
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℝ), Nat.cast_nonneg m, ?_⟩
    convert hm using 1
    ext k
    have hexp : (1 : ℝ) + (m : ℝ) = ((1 + m : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]

/-- Minimal nonnegative integer `m : ℕ` satisfying `∑_{k ∈ ℕ+} (k c(k))^{1 + m} < ∞`
(corresponding to `γ₀ ∈ ℤ_+` when `∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` holds for some `γ ≥ 0`). -/
noncomputable def minDropBound (c : ℕ+ → unitInterval) : ℕ :=
  sInf {m : ℕ | Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m))}

theorem minDropBound_def (c : ℕ+ → unitInterval) :
    minDropBound c =
      sInf {m : ℕ | Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m))} := by
  rw [minDropBound]

/-- When `∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` holds for some `γ ≥ 0`, `minDropBound c` satisfies
`∑_{k ∈ ℕ+} (k c(k))^{1 + minDropBound c} < ∞`. -/
theorem summable_pow_one_add_minDropBound {c : ℕ+ → unitInterval}
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ))) :
    Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + minDropBound c)) := by
  obtain ⟨γ, hγ, hs⟩ := hconv
  have hne : {m : ℕ | Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m))}.Nonempty :=
    exists_nat_summable_pow_of_summable_rpow hγ hs
  exact Nat.sInf_mem hne

/-- No nonnegative integer strictly smaller than `minDropBound c` makes
`k ↦ (k c(k))^{1 + m}` summable. -/
theorem not_summable_pow_one_add_of_lt_minDropBound {c : ℕ+ → unitInterval} {m : ℕ}
    (hm : m < minDropBound c) :
    ¬ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m)) :=
  fun hs ↦ hm.not_ge (Nat.sInf_le hs)

/-- For every integer `k ≤ minDropBound c`, the series `∑_{l ∈ ℕ+} (l c(l))^k` diverges. -/
theorem not_summable_pow_of_le_minDropBound {c : ℕ+ → unitInterval} {k : ℕ}
    (hk : k ≤ minDropBound c) :
    ¬ Summable (fun l : ℕ+ ↦ ((l : ℝ) * (c l : ℝ)) ^ k) := by
  cases k with
  | zero =>
    simp only [pow_zero]
    intro hs
    have h0 : Tendsto (fun _ : ℕ+ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hs.tendsto_cofinite_zero.mono_left atTop_le_cofinite_pnat
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  | succ m =>
    have hm : m < minDropBound c := Nat.lt_of_succ_le hk
    simpa [Nat.add_comm 1 m] using not_summable_pow_one_add_of_lt_minDropBound hm

/-- Uniqueness characterization of `minDropBound c`: if `k ↦ (k c(k))^{1 + m}` is summable and
`k ↦ (k c(k))^{1 + j}` is not summable for every `j < m`, then `minDropBound c = m`. -/
theorem minDropBound_eq_of_summable_of_forall_lt {c : ℕ+ → unitInterval} {m : ℕ}
    (hs : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + m)))
    (hmin : ∀ j < m, ¬ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + j))) :
    minDropBound c = m := by
  have hne : {j : ℕ | Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + j))}.Nonempty := ⟨m, hs⟩
  have hmem : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + minDropBound c)) :=
    Nat.sInf_mem hne
  exact le_antisymm (Nat.sInf_le hs) (le_of_not_gt fun hlt ↦ hmin (minDropBound c) hlt hmem)

/-- When `∑_{k ∈ ℕ+} k c(k) < ∞`, the minimal drop bound `minDropBound c` equals `0`. -/
theorem minDropBound_eq_zero_of_summable {c : ℕ+ → unitInterval}
    (hs : Summable (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ))) :
    minDropBound c = 0 := by
  refine minDropBound_eq_of_summable_of_forall_lt ?_ (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
  simpa using hs

/-! ### 2. Pathwise hitting times, skip-free intermediate values, and disintegration -/

private lemma ae_apply_zero_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c), ω 0 = x₀ := by
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x₀) (migrantKernel c)
    ((fun ω : ℕ → ℕ+ ↦ ω 0) ⁻¹' ({x₀} : Set ℕ+)ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x₀).compl,
    Measure.markovChainLaw_map_eval, pow_zero, Measure.dirac_bind (Kernel.measurable _),
    Kernel.one_def, Kernel.id_apply]
  simp

private lemma ae_markovChainLaw_of_forall_dirac {c : ℕ+ → unitInterval}
    (ν : Measure ℕ+) [IsFiniteMeasure ν] {E : Set (ℕ → ℕ+)} (hE : MeasurableSet E)
    (hdirac : ∀ x₀ : ℕ+, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c), ω ∈ E) :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c), ω ∈ E := by
  have hfin : IsFiniteMeasure (markovChainLaw ν (migrantKernel c)) := by
    rw [Measure.markovChainLaw_eq_comp]
    infer_instance
  rw [ae_iff]
  have hreal : (markovChainLaw ν (migrantKernel c)).real Eᶜ = 0 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply_real (Kernel.aemeasurable _) hE.compl
        (ae_of_all _ fun x₀ ↦ measure_ne_top _ _)]
    have hzero : (fun a : ℕ+ ↦ ((migrantKernel c).markovChainKernel a).real Eᶜ) = fun _ ↦ 0 := by
      ext x₀
      have hx₀ : markovChainLaw (Measure.dirac x₀) (migrantKernel c) Eᶜ = 0 :=
        ae_iff.mp (hdirac x₀)
      rw [Kernel.markovChainKernel_apply, Measure.real, hx₀, ENNReal.toReal_zero]
    rw [hzero, integral_zero]
  change markovChainLaw ν (migrantKernel c) Eᶜ = 0
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ Eᶜ), ← Measure.real, hreal, ENNReal.ofReal_zero]

private lemma measurableSet_eventually_pathDrop_le (g : ℕ) :
    MeasurableSet {ω : ℕ → ℕ+ | ∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ g} := by
  have heq : {ω : ℕ → ℕ+ | ∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ g} =
      ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : n₀ ≤ n), (fun ω : ℕ → ℕ+ ↦ pathDrop ω n) ⁻¹' Set.Iic g := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [heq]
  exact MeasurableSet.iUnion fun n₀ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iic g)).preimage (measurable_pathDrop n)

private lemma nat_set_infinite_iff {S : Set ℕ} :
    S.Infinite ↔ ∀ M : ℕ, ∃ n ≥ M, n ∈ S := by
  constructor
  · intro hinf M
    by_contra! hlt
    exact hinf ((Set.finite_Iio M).subset fun n hn ↦ by
      by_contra hge
      exact hlt n (not_lt.mp hge) hn)
  · intro hall hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨n, hn, hnS⟩ := hall (B + 1)
    exact (Nat.lt_succ_self B).not_ge (hn.trans (hB hnS))

private lemma measurableSet_infinite_pathDrop_eq (k : ℕ) :
    MeasurableSet {ω : ℕ → ℕ+ | {n : ℕ | pathDrop ω n = k}.Infinite} := by
  have heq : {ω : ℕ → ℕ+ | {n : ℕ | pathDrop ω n = k}.Infinite} =
      ⋂ M : ℕ, ⋃ n : ℕ, ⋃ (_ : n ≥ M), (fun ω : ℕ → ℕ+ ↦ pathDrop ω n) ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, nat_set_infinite_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_singleton k).preimage (measurable_pathDrop n)

private lemma exists_hit_le_of_step_lt :
    ∀ (t : ℕ) {ω : ℕ → ℕ+} {z : ℕ+},
      (∀ j < t, ω (j + 1) ≤ ω j + 1) → ω 0 ≤ z → z ≤ ω t → ∃ s ≤ t, ω s = z
  | 0, _, _, _, h0, ht => ⟨0, le_rfl, le_antisymm h0 ht⟩
  | t + 1, ω, z, hstep, h0, ht1 => by
    by_cases hz : z ≤ ω t
    · obtain ⟨s, hs, hseq⟩ :=
        exists_hit_le_of_step_lt t (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) h0 hz
      exact ⟨s, hs.trans t.le_succ, hseq⟩
    · have hgt : (ω t : ℕ) < (z : ℕ) := not_le.mp hz
      have hle1 : (ω (t + 1) : ℕ) ≤ (ω t : ℕ) + 1 := by
        simpa [PNat.add_coe] using
          (show (ω (t + 1) : ℕ) ≤ (ω t + 1 : ℕ+) from hstep t (Nat.lt_succ_self t))
      have hz_le : (z : ℕ) ≤ (ω (t + 1) : ℕ) := ht1
      exact ⟨t + 1, le_rfl, PNat.eq (by omega)⟩

private lemma coe_apply_le_add_of_step {ω : ℕ → ℕ+} (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1) :
    ∀ t : ℕ, (ω t : ℕ) ≤ (ω 0 : ℕ) + t
  | 0 => by simp
  | t + 1 => by
    have ih := coe_apply_le_add_of_step hstep t
    have h1 : (ω (t + 1) : ℕ) ≤ (ω t : ℕ) + 1 := by
      simpa [PNat.add_coe] using (show (ω (t + 1) : ℕ) ≤ (ω t + 1 : ℕ+) from hstep t)
    omega

private lemma hittingAfter_singleton_ne_top_of_tendsto {ω : ℕ → ℕ+}
    (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1)
    (htend : Tendsto (fun n : ℕ ↦ ω n) atTop atTop)
    {z : ℕ+} (hz : ω 0 ≤ z) :
    hittingAfter (fun n w ↦ w n) {z} 0 ω ≠ ⊤ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually_ge_atTop z)
  obtain ⟨s, _, hs_eq⟩ :=
    exists_hit_le_of_step_lt K (fun j _ ↦ hstep j) hz (hK K le_rfl)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top
    (hittingAfter_le_of_mem (Nat.zero_le s) (Set.mem_singleton_iff.mpr hs_eq))

private lemma stoppedValue_coord_hittingAfter_singleton {ω : ℕ → ℕ+} {z : ℕ+}
    (hne : hittingAfter (fun n w ↦ w n) {z} 0 ω ≠ ⊤) :
    stoppedValue (fun n x ↦ x n) (hittingAfter (fun n w ↦ w n) {z} 0) ω = z := by
  set τ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {z} 0
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
  have hm := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne)
  have huntop : (τ ω).untopA = T := by rw [← hT]; rfl
  simpa [stoppedValue, ← hT] using (huntop ▸ hm)

private lemma pnat_le_succPNat {x : ℕ+} {m : ℕ} (h : (x : ℕ) ≤ m + 1) : x ≤ m.succPNat := h

private lemma succPNat_lt_succPNat {m n : ℕ} (h : m < n) : m.succPNat < n.succPNat :=
  Nat.succ_lt_succ h

private lemma succPNat_add_one (n : ℕ) : (n + 1).succPNat = n.succPNat + 1 :=
  PNat.eq (by simp [Nat.succPNat_coe, PNat.add_coe])

private lemma untopA_hittingAfter_lt_succ {ω : ℕ → ℕ+}
    (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1) (htend : Tendsto (fun n : ℕ ↦ ω n) atTop atTop)
    {z : ℕ+} (hz : ω 0 ≤ z) :
    (hittingAfter (fun n w ↦ w n) {z} 0 ω).untopA <
      (hittingAfter (fun n w ↦ w n) {z + 1} 0 ω).untopA := by
  have hne_z := hittingAfter_singleton_ne_top_of_tendsto hstep htend hz
  have hne_z1 :=
    hittingAfter_singleton_ne_top_of_tendsto hstep htend (hz.trans (PNat.lt_add_right z 1).le)
  set t₁ := (hittingAfter (fun n w ↦ w n) {z + 1} 0 ω).untopA
  have ht₁_eq : ω t₁ = z + 1 := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne_z1)
  obtain ⟨s, hs_le, hs_eq⟩ := exists_hit_le_of_step_lt t₁ (fun j _ ↦ hstep j) hz
    (ht₁_eq ▸ (PNat.lt_add_right z 1).le)
  have hs_lt : s < t₁ := lt_of_le_of_ne hs_le fun h ↦ by
    have hne_val : (z : ℕ) ≠ ((z + 1 : ℕ+) : ℕ) := by simp [PNat.add_coe]
    exact hne_val (congrArg PNat.val (hs_eq.symm.trans (h ▸ ht₁_eq)))
  obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hne_z
  have huntop₀ : (hittingAfter (fun n w ↦ w n) {z} 0 ω).untopA = t₀ := by rw [← ht₀]; rfl
  have ht₀_le_s : t₀ ≤ s := WithTop.coe_le_coe.mp <|
    ht₀ ▸ hittingAfter_le_of_mem (Nat.zero_le s) (Set.mem_singleton_iff.mpr hs_eq)
  omega

/-! ### 3. Eventual upper bound on drops (`pathDrop ω n ≤ minDropBound c`) -/

private lemma unsafe_hit_measure_le (c : ℕ+ → unitInterval) (x₀ l : ℕ+) (g : ℕ) :
    markovChainLaw (Measure.dirac x₀) (migrantKernel c)
        ({ω : ℕ → ℕ+ | hittingAfter (fun n w ↦ w n) {l} 0 ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift ℕ+)^[n])
            (hittingAfter (fun n w ↦ w n) {l} 0) ⁻¹' (stepUpSafeEvent g l)ᶜ) ≤
      ENNReal.ofReal (1 - stepUpSafeProb c g l) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  let τ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {l} 0
  let hτ := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
    (n := 0) (measurableSet_singleton l)
  let B := (stepUpSafeEvent g l)ᶜ
  have hB : MeasurableSet B := (measurableSet_stepUpSafeEvent g l).compl
  have heq : {ω : ℕ → ℕ+ | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift ℕ+)^[n]) τ ⁻¹' B =
      Set.univ ∩ {ω : ℕ → ℕ+ | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift ℕ+)^[n]) τ ⁻¹' B := by
    rw [Set.univ_inter]
  rw [heq, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac x₀) (migrantKernel c) hτ MeasurableSet.univ hB, Set.univ_inter]
  have hS_meas : MeasurableSet {ω : ℕ → ℕ+ | τ ω ≠ ⊤} :=
    ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hcongr :
      ∫⁻ ω in {ω : ℕ → ℕ+ | τ ω ≠ ⊤},
          markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ ω))
            (migrantKernel c) B ∂P₀ =
        ∫⁻ _ω in {ω : ℕ → ℕ+ | τ ω ≠ ⊤},
          markovChainLaw (Measure.dirac l) (migrantKernel c) B ∂P₀ :=
    setLIntegral_congr_fun hS_meas fun ω hω ↦ by
      rw [stoppedValue_coord_hittingAfter_singleton hω]
  rw [hcongr, lintegral_const, Measure.restrict_apply_univ]
  have hle1 : markovChainLaw (Measure.dirac l) (migrantKernel c) B * P₀ {ω | τ ω ≠ ⊤} ≤
      markovChainLaw (Measure.dirac l) (migrantKernel c) B * 1 :=
    mul_le_mul_right prob_le_one _
  rw [mul_one] at hle1
  refine hle1.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ B), ← Measure.real,
    probReal_compl_eq_one_sub (measurableSet_stepUpSafeEvent g l), stepUpSafeProb_def]

private lemma pathDrop_le_on_hitting_interval {ω : ℕ → ℕ+} {g : ℕ} {l : ℕ+}
    (hne_l : hittingAfter (fun n w ↦ w n) {l} 0 ω ≠ ⊤)
    (hne_l1 : hittingAfter (fun n w ↦ w n) {l + 1} 0 ω ≠ ⊤)
    (hsafe : stoppedValue (fun n ↦ (shift ℕ+)^[n])
      (hittingAfter (fun n w ↦ w n) {l} 0) ω ∈ stepUpSafeEvent g l) :
    ∀ n : ℕ, (hittingAfter (fun n w ↦ w n) {l} 0 ω).untopA + 1 ≤ n →
      n ≤ (hittingAfter (fun n w ↦ w n) {l + 1} 0 ω).untopA → pathDrop ω n ≤ g := by
  set τ_l := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {l} 0
  set τ_l1 := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {l + 1} 0
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne_l
  have huntop_l : (τ_l ω).untopA = T := by rw [← hT]; rfl
  simp only [stoppedValue, ← hT, WithTop.untopD_coe, mem_stepUpSafeEvent_iff] at hsafe
  obtain ⟨N, hN_eq, hN_drop⟩ := hsafe
  rw [shift_iterate_apply] at hN_eq
  have hτ_l1_le : τ_l1 ω ≤ ((N + T : ℕ) : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le _) (Set.mem_singleton_iff.mpr hN_eq)
  obtain ⟨T₁, hT₁⟩ := WithTop.ne_top_iff_exists.mp hne_l1
  have huntop_l1 : (τ_l1 ω).untopA = T₁ := by rw [← hT₁]; rfl
  have hT₁_le : T₁ ≤ N + T := WithTop.coe_le_coe.mp (hT₁ ▸ hτ_l1_le)
  rw [huntop_l, huntop_l1]
  intro n hn_lo hn_hi
  have hr_pos : 1 ≤ n - T := by omega
  have hbound := hN_drop (n - T) hr_pos (by omega)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hr_pos
  rw [hs, pathDrop_succ, shift_iterate_apply, shift_iterate_apply] at hbound
  have hidx : s + T = n - 1 ∧ s + 1 + T = n := by omega
  rw [hidx.1, hidx.2] at hbound
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  simpa [pathDrop_succ] using hbound

private lemma ae_dirac_eventually_pathDrop_le_minDropBound
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞)
    (x₀ : ℕ+) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ minDropBound c := by
  set g := minDropBound c
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  obtain ⟨γ, hγ, hs_rpow⟩ := hconv
  have hρ0 : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 0) :=
    tendsto_mul_zero_of_summable_rpow hγ hs_rpow
  have htrans : ∀ y : ℕ+, (migrantKernel c).IsTransient y :=
    isTransient_migrantKernel_of_tendsto_real hc hρ0 zero_lt_one
  obtain ⟨H, hH_pos, hH⟩ := exists_stepUpSafeProb_ge hc hρ0 hreg g
  have hs_g : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + g)) :=
    summable_pow_one_add_minDropBound ⟨γ, hγ, hs_rpow⟩
  let F : ℕ+ → Set (ℕ → ℕ+) := fun l ↦
    {ω | hittingAfter (fun n w ↦ w n) {l} 0 ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift ℕ+)^[n])
        (hittingAfter (fun n w ↦ w n) {l} 0) ⁻¹' (stepUpSafeEvent g l)ᶜ
  have htsum_ne_top : (∑' r : ℕ, P₀ (F (r + g).succPNat)) ≠ ∞ := by
    have hinj : Function.Injective (fun r : ℕ ↦ (r + g).succPNat) := fun r₁ r₂ h ↦ by
      have hval := congrArg PNat.val h; simp only [Nat.succPNat_coe] at hval; omega
    have hs_shift := (hs_g.comp_injective hinj).mul_left H
    have hnn (r : ℕ) : 0 ≤ H * (((r + g).succPNat : ℝ) * (c (r + g).succPNat : ℝ)) ^ (1 + g) := by
      have := (c (r + g).succPNat).2.1; positivity
    have hofReal_ne_top : (∑' r : ℕ, ENNReal.ofReal
        (H * (((r + g).succPNat : ℝ) * (c (r + g).succPNat : ℝ)) ^ (1 + g))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs_shift]; exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hofReal_ne_top (tsum_le_tsum fun r ↦ ?_)
    have hprob := hH (r + g).succPNat (by simp [Nat.succPNat_coe]; omega)
    rw [Nat.add_comm g 1] at hprob
    exact (unsafe_hit_measure_le c x₀ (r + g).succPNat g).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  filter_upwards [ae_apply_zero_dirac c x₀,
    ae_step_le_add_one_markovChainLaw (Measure.dirac x₀) c,
    ae_tendsto_atTop_of_forall_isTransient htrans (Measure.dirac x₀),
    MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω h0 hstep htend hbc
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hbc
  set M₁ : ℕ := max (r₀ + g) (x₀ : ℕ)
  let T : ℕ+ → ℕ := fun z ↦ (hittingAfter (fun n w ↦ w n) {z} 0 ω).untopA
  have hT_lt (k : ℕ) : T (M₁ + k).succPNat < T (M₁ + (k + 1)).succPNat := by
    have hx₀_le : ω 0 ≤ (M₁ + k).succPNat :=
      h0 ▸ pnat_le_succPNat (by have := le_max_right (r₀ + g) (x₀ : ℕ); omega)
    rw [← Nat.add_assoc, succPNat_add_one]
    exact untopA_hittingAfter_lt_succ hstep htend hx₀_le
  have hT_growth : ∀ k : ℕ, T M₁.succPNat + k ≤ T (M₁ + k).succPNat := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have := hT_lt k; omega
  have hcover : ∀ (K n : ℕ),
      T M₁.succPNat + 1 ≤ n → n ≤ T (M₁ + K).succPNat → pathDrop ω n ≤ g := by
    intro K
    induction K with
    | zero => intro n hn_lo hn_hi; simp only [Nat.add_zero] at hn_hi; omega
    | succ k ih =>
      intro n hn_lo hn_hi
      by_cases hle : n ≤ T (M₁ + k).succPNat
      · exact ih n hn_lo hle
      · set l := (M₁ + k).succPNat
        have hl_ge_x₀ : ω 0 ≤ l :=
          h0 ▸ pnat_le_succPNat (by have := le_max_right (r₀ + g) (x₀ : ℕ); omega)
        have hne_l := hittingAfter_singleton_ne_top_of_tendsto hstep htend hl_ge_x₀
        have hne_l1 := hittingAfter_singleton_ne_top_of_tendsto hstep htend
          (hl_ge_x₀.trans (PNat.lt_add_right l 1).le)
        have hM₁_ge : r₀ + g ≤ M₁ := le_max_left _ _
        have hnotF : ω ∉ F l := by
          have hl_eq : l = ((M₁ + k - g) + g).succPNat :=
            congrArg Nat.succPNat (Nat.sub_add_cancel (by omega)).symm
          exact hl_eq ▸ hr₀ (M₁ + k - g) (by omega)
        have hsafe : stoppedValue (fun n ↦ (shift ℕ+)^[n])
            (hittingAfter (fun n w ↦ w n) {l} 0) ω ∈ stepUpSafeEvent g l :=
          by_contra fun hnsafe ↦ hnotF ⟨hne_l, hnsafe⟩
        rw [← Nat.add_assoc, succPNat_add_one] at hn_hi
        have hgt : T l + 1 ≤ n := by omega
        exact pathDrop_le_on_hitting_interval hne_l hne_l1 hsafe n hgt hn_hi
  exact ⟨T M₁.succPNat + 1, fun n hn ↦ hcover n n hn (by have := hT_growth n; omega)⟩

/-- Under the summability condition `∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` and the ratio
regularity condition `limsup_{k → ∞} c(k) / c(k + 1) < ∞`, almost every trajectory under
`markovChainLaw ν (migrantKernel c)` eventually has all generation drops bounded by
`minDropBound c`. -/
theorem ae_eventually_pathDrop_le_minDropBound
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ minDropBound c :=
  ae_markovChainLaw_of_forall_dirac ν (measurableSet_eventually_pathDrop_le (minDropBound c))
    (ae_dirac_eventually_pathDrop_le_minDropBound hc hconv hreg)

/-! ### 4. Infinitely-often attainment of every drop `k ≤ minDropBound c` -/

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ (k l : ℕ), 2 * k ≤ l → l ^ k ≤ 2 ^ k * l.descFactorial k
  | 0, _, _ => by simp
  | k + 1, l, hkl => by
    have ih := pow_le_two_pow_mul_descFactorial k l (by omega)
    have hfactor : l ≤ 2 * (l - k) := by omega
    rw [pow_succ', pow_succ', Nat.descFactorial_succ]
    calc
      l * l ^ k ≤ (2 * (l - k)) * (2 ^ k * l.descFactorial k) := Nat.mul_le_mul hfactor ih
      _ = 2 * 2 ^ k * ((l - k) * l.descFactorial k) := by ring

private lemma one_sub_mul_le_pow {p : ℝ} (hp1 : p ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * p ≤ (1 - p) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow hp1 n
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hstep : 1 - ((n + 1 : ℕ) : ℝ) * p ≤ (1 - (n : ℝ) * p) * (1 - p) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith [sq_nonneg p]
    exact hstep.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1p)

private lemma not_summable_binomial_real_singleton_of_le_minDropBound
    {c : ℕ+ → unitInterval}
    (hρ0 : Tendsto (fun l : ℕ+ ↦ (l : ℝ) * (c l : ℝ)) atTop (𝓝 0))
    {k : ℕ} (hk : k ≤ minDropBound c) :
    ¬ Summable (fun m : ℕ ↦ Bin(m + 1, c m.succPNat).real {k}) := by
  intro hsum
  have hnot_pnat := not_summable_pow_of_le_minDropBound hk
  have hnot_nat : ¬ Summable (fun m : ℕ ↦ ((m.succPNat : ℝ) * (c m.succPNat : ℝ)) ^ k) := by
    intro hs
    exact hnot_pnat ((Equiv.pnatEquivNat.symm.summable_iff).mp hs)
  obtain ⟨L₀, hL₀⟩ :=
    eventually_atTop.mp (hρ0.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2))
  set M₀ : ℕ := max (2 * k) (L₀ : ℕ)
  set D : ℝ := 2 ^ (k + 1) * (k ! : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hdom (r : ℕ) :
      (((r + M₀).succPNat : ℝ) * (c (r + M₀).succPNat : ℝ)) ^ k ≤
        D * Bin(r + M₀ + 1, c (r + M₀).succPNat).real {k} := by
    set l : ℕ+ := (r + M₀).succPNat
    have hl_coe : (l : ℕ) = r + M₀ + 1 := rfl
    have h2k : 2 * k ≤ (l : ℕ) := by have := le_max_left (2 * k) (L₀ : ℕ); omega
    have hl_L₀ : L₀ ≤ l := pnat_le_succPNat (by have := le_max_right (2 * k) (L₀ : ℕ); omega)
    have hlc_half : (l : ℝ) * (c l : ℝ) ≤ 1 / 2 := (hL₀ l hl_L₀).le
    have hdesc_nat : (l : ℕ) ^ k ≤ 2 ^ k * ((l : ℕ).choose k * k !) := by
      rw [mul_comm ((l : ℕ).choose k) (k !), ← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_le_two_pow_mul_descFactorial k (l : ℕ) h2k
    have hdesc_real : (l : ℝ) ^ k ≤ 2 ^ k * (((l : ℕ).choose k : ℝ) * (k ! : ℝ)) := by
      exact_mod_cast hdesc_nat
    have hsurv : (1 : ℝ) / 2 ≤ (1 - (c l : ℝ)) ^ ((l : ℕ) - k) := by
      have hbern := one_sub_mul_le_pow (c l).2.2 ((l : ℕ) - k)
      have hsub_le : (((l : ℕ) - k : ℕ) : ℝ) * (c l : ℝ) ≤ (l : ℝ) * (c l : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (c l).2.1
        exact_mod_cast Nat.sub_le (l : ℕ) k
      linarith
    rw [← hl_coe, binomial_real_singleton]
    have hp_nn : 0 ≤ (c l : ℝ) ^ k := pow_nonneg (c l).2.1 k
    calc
      ((l : ℝ) * (c l : ℝ)) ^ k = (l : ℝ) ^ k * (c l : ℝ) ^ k := mul_pow _ _ _
      _ ≤ (2 ^ k * (((l : ℕ).choose k : ℝ) * (k ! : ℝ))) * (c l : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hdesc_real hp_nn
      _ = (2 ^ (k + 1) * (k ! : ℝ)) *
            (((l : ℕ).choose k : ℝ) * (c l : ℝ) ^ k * (1 / 2)) := by
            rw [pow_succ]; ring
      _ ≤ D * (((l : ℕ).choose k : ℝ) * (c l : ℝ) ^ k * (1 - (c l : ℝ)) ^ ((l : ℕ) - k)) := by
            dsimp only [D]
            refine mul_le_mul_of_nonneg_left ?_ hD_pos.le
            exact mul_le_mul_of_nonneg_left hsurv (by positivity)
  have hsum_shift : Summable (fun r : ℕ ↦ D * Bin(r + M₀ + 1, c (r + M₀).succPNat).real {k}) :=
    ((summable_nat_add_iff M₀).mpr hsum).mul_left D
  have hpow_shift : Summable (fun r : ℕ ↦
      (((r + M₀).succPNat : ℝ) * (c (r + M₀).succPNat : ℝ)) ^ k) :=
    Summable.of_nonneg_of_le
      (fun r ↦ pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (c _).2.1) k) hdom hsum_shift
  exact hnot_nat ((summable_nat_add_iff M₀).mp hpow_shift)

private def avoidDropEvent (x₀ : ℕ+) (k M N : ℕ) : Set (ℕ → ℕ+) :=
  {ω | ω 0 = x₀ ∧
    hittingAfter (fun n w ↦ w n) {N.succPNat} 0 ω ≠ ⊤ ∧
    (∀ j < (hittingAfter (fun n w ↦ w n) {N.succPNat} 0 ω).untopA, ω (j + 1) ≤ ω j + 1) ∧
    ∀ m ∈ Finset.Ico M N,
      hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω ≠ ⊤ ∧
        pathDrop ω ((hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω).untopA + 1) ≠ k}

private lemma hittingAfter_singleton_eq_coe_iff {ω : ℕ → ℕ+} {z : ℕ+} {t : ℕ} :
    hittingAfter (fun n w ↦ w n) {z} 0 ω = (t : WithTop ℕ) ↔
      ω t = z ∧ ∀ i < t, ω i ≠ z := by
  set τ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {z} 0
  constructor
  · intro h
    have hne : τ ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
    have huntop : (τ ω).untopA = t := by rw [h]; rfl
    refine ⟨huntop ▸ Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne), fun i hi ↦ ?_⟩
    have hilt : (i : WithTop ℕ) < τ ω := by rw [h]; exact WithTop.coe_lt_coe.mpr hi
    exact Set.mem_singleton_iff.not.mp (notMem_of_lt_hittingAfter hilt (Nat.zero_le i))
  · rintro ⟨ht, hlt⟩
    have hle : τ ω ≤ (t : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le t) (Set.mem_singleton_iff.mpr ht)
    cases hτ : τ ω with
    | top =>
      rw [hτ] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top t))
    | coe r =>
      have hne : τ ω ≠ ⊤ := by rw [hτ]; exact WithTop.coe_ne_top
      have huntop : (τ ω).untopA = r := by rw [hτ]; rfl
      have hωr : ω r = z := huntop ▸ Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne)
      have hr_le : r ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hle)
      have hr_eq : r = t := le_antisymm hr_le (not_lt.mp fun hrt ↦ hlt r hrt hωr)
      exact congrArg WithTop.some hr_eq

private lemma measurableSet_piLE_coord_eq (t i : ℕ) (hi : i ≤ t) (z : ℕ+) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t] {ω : ℕ → ℕ+ | ω i = z} :=
  ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono hi) _
    ((measurableSet_singleton z).preimage (Filtration.adapted_piLE i))

private lemma measurableSet_piLE_step_le (t j : ℕ) (hj : j + 1 ≤ t) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t]
      {ω : ℕ → ℕ+ | ω (j + 1) ≤ ω j + 1} := by
  have hm1 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t] (fun ω : ℕ → ℕ+ ↦ ω (j + 1)) :=
    (Filtration.adapted_piLE (j + 1)).mono ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono hj) le_rfl
  have hm0 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t] (fun ω : ℕ → ℕ+ ↦ ω j + 1) :=
    ((Filtration.adapted_piLE j).mono
      ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono ( Nat.le_of_succ_le hj)) le_rfl).add_const 1
  exact measurableSet_le hm1 hm0

private lemma measurableSet_piLE_drop_ne (t r : ℕ) (hr : r + 1 ≤ t) (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t]
      {ω : ℕ → ℕ+ | (ω r : ℕ) + 1 - (ω (r + 1) : ℕ) ≠ k} := by
  have hm0 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t] (fun ω : ℕ → ℕ+ ↦ (ω r : ℕ)) :=
    Measurable.of_discrete.comp
      ((Filtration.adapted_piLE r).mono
        ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono (Nat.le_of_succ_le hr)) le_rfl)
  have hm1 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℕ+) t]
      (fun ω : ℕ → ℕ+ ↦ (ω (r + 1) : ℕ)) :=
    Measurable.of_discrete.comp
      ((Filtration.adapted_piLE (r + 1)).mono
        ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono hr) le_rfl)
  exact ((measurableSet_singleton k).preimage ((hm0.add_const 1).sub hm1)).compl

private lemma measurableSet_stoppingTime_avoidDropEvent
    {x₀ : ℕ+} {k M N : ℕ} (hx₀M : (x₀ : ℕ) ≤ M) :
    MeasurableSet[((Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
      (n := 0) (measurableSet_singleton N.succPNat)).measurableSpace]
      (avoidDropEvent x₀ k M N) := by
  set τ_N := hittingAfter (fun i (x : ℕ → ℕ+) ↦ x i) {N.succPNat} 0
  let hτ_N := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
    (n := 0) (measurableSet_singleton N.succPNat)
  have hunion : avoidDropEvent x₀ k M N =
      ⋃ t : ℕ, (avoidDropEvent x₀ k M N ∩ {ω | τ_N ω = (t : WithTop ℕ)}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ?_, fun ⟨_, hω, _⟩ ↦ hω⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω.2.1
    exact ⟨t, hω, ht.symm⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun t ↦ (hτ_N.measurableSet_inter_eq_iff _ t).mpr ?_
  let S_base : Set (ℕ → ℕ+) :=
    {ω | ω 0 = x₀} ∩ {ω | τ_N ω = (t : WithTop ℕ)} ∩
      ⋂ j ∈ Finset.range t, {ω | ω (j + 1) ≤ ω j + 1}
  let S_m (m : ℕ) : Set (ℕ → ℕ+) :=
    ⋃ r ∈ Finset.range t,
      ({ω | ω r = m.succPNat} ∩
        (⋂ i ∈ Finset.range r, {ω | ω i ≠ m.succPNat}) ∩
        {ω | (ω r : ℕ) + 1 - (ω (r + 1) : ℕ) ≠ k})
  have hslice_eq :
      avoidDropEvent x₀ k M N ∩ {ω | τ_N ω = (t : WithTop ℕ)} =
        S_base ∩ ⋂ m ∈ Finset.Ico M N, S_m m := by
    ext ω
    simp only [avoidDropEvent, S_base, S_m, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨h0, _, hstep, havoid⟩, hτt⟩
      have huntop : (τ_N ω).untopA = t := by rw [hτt]; rfl
      change ∀ j < (τ_N ω).untopA, ω (j + 1) ≤ ω j + 1 at hstep
      rw [huntop] at hstep
      refine ⟨⟨⟨h0, hτt⟩, hstep⟩, fun m hm ↦ ?_⟩
      obtain ⟨hne_m, hdrop_m⟩ := havoid m hm
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_m
      have hr_iff := hittingAfter_singleton_eq_coe_iff.mp hr.symm
      have huntop_m : (hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω).untopA = r := by
        rw [← hr]; rfl
      have hωt : ω t = N.succPNat := (hittingAfter_singleton_eq_coe_iff.mp hτt).1
      obtain ⟨hMm, hmN⟩ := Finset.mem_Ico.mp hm
      have hx₀_le_m : ω 0 ≤ m.succPNat := h0 ▸ pnat_le_succPNat (by omega)
      have hm_lt_N : m.succPNat < ω t := hωt ▸ succPNat_lt_succPNat hmN
      obtain ⟨s, hs_le, hs_eq⟩ := exists_hit_le_of_step_lt t hstep hx₀_le_m hm_lt_N.le
      have hs_lt : s < t := lt_of_le_of_ne hs_le fun hst ↦ hm_lt_N.ne (hst ▸ hs_eq).symm
      have hr_le_s : r ≤ s := WithTop.coe_le_coe.mp <|
        hr ▸ hittingAfter_le_of_mem (Nat.zero_le s) (Set.mem_singleton_iff.mpr hs_eq)
      refine ⟨r, lt_of_le_of_lt hr_le_s hs_lt, ⟨hr_iff.1, hr_iff.2⟩, ?_⟩
      simpa [huntop_m, pathDrop_succ] using hdrop_m
    · rintro ⟨⟨⟨h0, hτt⟩, hstep⟩, hm_all⟩
      have huntop : (τ_N ω).untopA = t := by rw [hτt]; rfl
      have hne_N : τ_N ω ≠ ⊤ := by rw [hτt]; exact WithTop.coe_ne_top
      refine ⟨⟨h0, hne_N, huntop ▸ hstep, fun m hm ↦ ?_⟩, hτt⟩
      obtain ⟨r, _, ⟨hωr, hir⟩, hdrop⟩ := hm_all m hm
      have hτm_eq : hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω = (r : WithTop ℕ) :=
        hittingAfter_singleton_eq_coe_iff.mpr ⟨hωr, hir⟩
      have huntop_m : (hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω).untopA = r := by
        rw [hτm_eq]; rfl
      exact ⟨by rw [hτm_eq]; exact WithTop.coe_ne_top,
        by simpa [huntop_m, pathDrop_succ] using hdrop⟩
  change MeasurableSet[Filtration.piLE t]
    (avoidDropEvent x₀ k M N ∩ {ω | τ_N ω = (t : WithTop ℕ)})
  rw [hslice_eq]
  have hm_base : MeasurableSet[Filtration.piLE t] S_base := by
    refine ((measurableSet_piLE_coord_eq t 0 (Nat.zero_le t) x₀).inter
      (hτ_N.measurableSet_eq t)).inter ?_
    exact Finset.measurableSet_biInter _ fun j hj ↦
      measurableSet_piLE_step_le t j (Finset.mem_range.mp hj)
  refine hm_base.inter (Finset.measurableSet_biInter _ fun m _ ↦ ?_)
  refine Finset.measurableSet_biUnion _ fun r hr ↦ ?_
  have hrt : r + 1 ≤ t := Finset.mem_range.mp hr
  refine ((measurableSet_piLE_coord_eq t r (Nat.le_of_succ_le hrt) m.succPNat).inter ?_).inter
    (measurableSet_piLE_drop_ne t r hrt k)
  exact Finset.measurableSet_biInter _ fun i hi ↦
    (measurableSet_piLE_coord_eq t i
      ((Nat.le_of_lt (Finset.mem_range.mp hi)).trans (Nat.le_of_succ_le hrt)) m.succPNat).compl

private lemma prob_real_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma markovChainLaw_dirac_real_pathDrop_one_ne (c : ℕ+ → unitInterval) (l : ℕ+) (k : ℕ) :
    (markovChainLaw (Measure.dirac l) (migrantKernel c)).real {w : ℕ → ℕ+ | pathDrop w 1 ≠ k} =
      1 - Bin((l : ℕ), c l).real {k} := by
  set Q := markovChainLaw (Measure.dirac l) (migrantKernel c)
  have hm_eq : MeasurableSet {w : ℕ → ℕ+ | pathDrop w 1 = k} :=
    (measurableSet_singleton k).preimage (measurable_pathDrop 1)
  have hcompl : {w : ℕ → ℕ+ | pathDrop w 1 ≠ k} = {w : ℕ → ℕ+ | pathDrop w 1 = k}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hm_eq]
  congr 1
  by_cases hkl : k ≤ (l : ℕ)
  · set x₁ : ℕ+ := migrantNextState l k
    have hae_eq : {w : ℕ → ℕ+ | pathDrop w 1 = k} =ᵐ[Q] {w : ℕ → ℕ+ | w 1 = x₁} := by
      filter_upwards [ae_apply_zero_dirac c l,
        ae_step_le_add_one_markovChainLaw (Measure.dirac l) c] with w hw0 hwstep
      have hw1_le : (w 1 : ℕ) ≤ (l : ℕ) + 1 := by
        have h := hwstep 0
        rw [hw0] at h
        simpa [PNat.add_coe] using (show (w 1 : ℕ) ≤ (l + 1 : ℕ+) from h)
      have hw1_pos : 1 ≤ (w 1 : ℕ) := (w 1).pos
      have hx₁_coe : (x₁ : ℕ) = (l : ℕ) + 1 - k := coe_migrantNextState_of_le hkl
      refine ⟨fun hdrop ↦ ?_, fun hw1 ↦ ?_⟩
      · rw [pathDrop_succ, Nat.zero_add, hw0] at hdrop
        exact PNat.eq (by rw [hx₁_coe]; omega)
      · rw [pathDrop_succ, Nat.zero_add, hw0, hw1, hx₁_coe]
        omega
    have hmeas1 : Q {w : ℕ → ℕ+ | w 1 = x₁} = Bin((l : ℕ), c l) {k} := by
      change Q ((fun w : ℕ → ℕ+ ↦ w 1) ⁻¹' {x₁}) = Bin((l : ℕ), c l) {k}
      rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton x₁),
        Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (migrantKernel c).measurable,
        migrantKernel_apply_singleton_of_le c (migrantNextState_le_add_one l k),
        coe_migrantNextState_of_le hkl]
      have hsub : (l : ℕ) + 1 - ((l : ℕ) + 1 - k) = k := by omega
      rw [hsub]
    rw [Measure.real, measure_congr hae_eq, hmeas1, ← Measure.real]
  · have hgt : (l : ℕ) < k := not_le.mp hkl
    have hae_empty : {w : ℕ → ℕ+ | pathDrop w 1 = k} =ᵐ[Q] (∅ : Set (ℕ → ℕ+)) := by
      filter_upwards [ae_apply_zero_dirac c l] with w hw0
      change (pathDrop w 1 = k) ↔ False
      simp only [iff_false]
      rw [pathDrop_succ, Nat.zero_add, hw0]
      have hw1_pos : 1 ≤ (w 1 : ℕ) := (w 1).pos
      omega
    rw [Measure.real, measure_congr hae_empty, measure_empty, ENNReal.toReal_zero,
      binomial_real_singleton, Nat.choose_eq_zero_of_lt hgt]
    simp

private lemma avoidDropEvent_succ_subset {x₀ : ℕ+} {k M N : ℕ} (hx₀M : (x₀ : ℕ) ≤ M)
    (hMN : M ≤ N) :
    avoidDropEvent x₀ k M (N + 1) ⊆
      avoidDropEvent x₀ k M N ∩
        {ω | hittingAfter (fun n w ↦ w n) {N.succPNat} 0 ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift ℕ+)^[n])
          (hittingAfter (fun n w ↦ w n) {N.succPNat} 0) ⁻¹' {w | pathDrop w 1 ≠ k} := by
  rintro ω ⟨h0, hne_N1, hstep_N1, havoid_N1⟩
  obtain ⟨hne_N, hdrop_N⟩ := havoid_N1 N (Finset.mem_Ico.mpr ⟨hMN, Nat.lt_succ_self N⟩)
  set t₁ := (hittingAfter (fun n w ↦ w n) {(N + 1).succPNat} 0 ω).untopA
  have ht₁_eq : ω t₁ = (N + 1).succPNat :=
    Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne_N1)
  have hx₀_le_N : ω 0 ≤ N.succPNat := h0 ▸ pnat_le_succPNat (by omega)
  have hN_lt_t₁ : N.succPNat < ω t₁ := ht₁_eq ▸ succPNat_lt_succPNat (Nat.lt_succ_self N)
  obtain ⟨s, hs_le, hs_eq⟩ := exists_hit_le_of_step_lt t₁ hstep_N1 hx₀_le_N hN_lt_t₁.le
  have hs_lt : s < t₁ := lt_of_le_of_ne hs_le fun hst ↦ hN_lt_t₁.ne (hst ▸ hs_eq).symm
  obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hne_N
  have huntop₀ : (hittingAfter (fun n w ↦ w n) {N.succPNat} 0 ω).untopA = t₀ := by
    rw [← ht₀]; rfl
  have ht₀_le_s : t₀ ≤ s := WithTop.coe_le_coe.mp <|
    ht₀ ▸ hittingAfter_le_of_mem (Nat.zero_le s) (Set.mem_singleton_iff.mpr hs_eq)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_lt ht₀_le_s hs_lt
  refine ⟨⟨⟨h0, hne_N, ?_, fun m hm ↦ havoid_N1 m ?_⟩, hne_N⟩, ?_⟩
  · rw [huntop₀]
    exact fun j hj ↦ hstep_N1 j (hj.trans ht₀_lt_t₁)
  · exact Finset.Ico_subset_Ico_right (Nat.le_succ N) hm
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, stoppedValue, ← ht₀, WithTop.untopD_coe,
      pathDrop_succ, shift_iterate_apply, zero_add]
    rw [Nat.add_comm 1 t₀]
    simpa [huntop₀, pathDrop_succ] using hdrop_N

private lemma real_avoidDropEvent_le_exp {c : ℕ+ → unitInterval} {x₀ : ℕ+} {k M : ℕ}
    (hx₀M : (x₀ : ℕ) ≤ M) :
    ∀ {N : ℕ}, M ≤ N →
      (markovChainLaw (Measure.dirac x₀) (migrantKernel c)).real (avoidDropEvent x₀ k M N) ≤
        exp (- ∑ m ∈ Finset.Ico M N, Bin(m + 1, c m.succPNat).real {k}) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, neg_zero, exp_zero]
    exact prob_real_le_one P₀ _
  | succ N hMN ih =>
    let τ_N := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {N.succPNat} 0
    let hτ_N := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
      (n := 0) (measurableSet_singleton N.succPNat)
    have hA_meas : MeasurableSet[hτ_N.measurableSpace] (avoidDropEvent x₀ k M N) :=
      measurableSet_stoppingTime_avoidDropEvent hx₀M
    let B : Set (ℕ → ℕ+) := {w | pathDrop w 1 ≠ k}
    have hB_meas : MeasurableSet B :=
      ((measurableSet_singleton k).preimage (measurable_pathDrop 1)).compl
    have hsub := avoidDropEvent_succ_subset (k := k) hx₀M hMN
    have hmono := measure_mono (μ := P₀) hsub
    rw [Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac x₀) (migrantKernel c) hτ_N hA_meas hB_meas] at hmono
    have hA_fin : avoidDropEvent x₀ k M N ∩ {ω | τ_N ω ≠ ⊤} = avoidDropEvent x₀ k M N :=
      Set.inter_eq_self_of_subset_left fun _ hω ↦ hω.2.1
    have hA_amb : MeasurableSet (avoidDropEvent x₀ k M N) :=
      hτ_N.measurableSpace_le _ hA_meas
    have hcongr :
        ∫⁻ ω in avoidDropEvent x₀ k M N ∩ {ω | τ_N ω ≠ ⊤},
            markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ_N ω))
              (migrantKernel c) B ∂P₀ =
          ∫⁻ _ω in avoidDropEvent x₀ k M N,
            markovChainLaw (Measure.dirac N.succPNat) (migrantKernel c) B ∂P₀ := by
      rw [hA_fin]
      exact setLIntegral_congr_fun hA_amb fun ω hω ↦ by
        rw [stoppedValue_coord_hittingAfter_singleton hω.2.1]
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ] at hmono
    have hreal_step :
        P₀.real (avoidDropEvent x₀ k M (N + 1)) ≤
          P₀.real (avoidDropEvent x₀ k M N) * (1 - Bin(N + 1, c N.succPNat).real {k}) := by
      have hfin_rhs :
          markovChainLaw (Measure.dirac N.succPNat) (migrantKernel c) B *
            P₀ (avoidDropEvent x₀ k M N) ≠ ∞ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      have htr := ENNReal.toReal_mono hfin_rhs hmono
      rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
        markovChainLaw_dirac_real_pathDrop_one_ne, mul_comm] at htr
      exact htr
    set pN : ℝ := Bin(N + 1, c N.succPNat).real {k}
    have hpN_le1 : pN ≤ 1 := prob_real_le_one (Bin(N + 1, c N.succPNat)) {k}
    have h1pN_nn : 0 ≤ 1 - pN := sub_nonneg.mpr hpN_le1
    have hexp_pN : 1 - pN ≤ exp (-pN) := by linarith [add_one_le_exp (-pN)]
    calc
      P₀.real (avoidDropEvent x₀ k M (N + 1))
        ≤ P₀.real (avoidDropEvent x₀ k M N) * (1 - pN) := hreal_step
      _ ≤ exp (- ∑ m ∈ Finset.Ico M N, Bin(m + 1, c m.succPNat).real {k}) * exp (-pN) :=
          mul_le_mul ih hexp_pN h1pN_nn (exp_pos _).le
      _ = exp (- ∑ m ∈ Finset.Ico M (N + 1), Bin(m + 1, c m.succPNat).real {k}) := by
          rw [← exp_add, Finset.sum_Ico_succ_top hMN]
          congr 1
          dsimp only [pN]
          ring

private lemma ae_dirac_infinite_pathDrop_eq_of_le_minDropBound
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    {k : ℕ} (hk : k ≤ minDropBound c) (x₀ : ℕ+) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c),
      {n : ℕ | pathDrop ω n = k}.Infinite := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  obtain ⟨γ, hγ, hs_rpow⟩ := hconv
  have hρ0 : Tendsto (fun l : ℕ+ ↦ (l : ℝ) * (c l : ℝ)) atTop (𝓝 0) :=
    tendsto_mul_zero_of_summable_rpow hγ hs_rpow
  have htrans : ∀ y : ℕ+, (migrantKernel c).IsTransient y :=
    isTransient_migrantKernel_of_tendsto_real hc hρ0 zero_lt_one
  have hdiv : ¬ Summable (fun m : ℕ ↦ Bin(m + 1, c m.succPNat).real {k}) :=
    not_summable_binomial_real_singleton_of_le_minDropBound hρ0 hk
  have hrange_atTop :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, Bin(m + 1, c m.succPNat).real {k})
        atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ measureReal_nonneg) |>.mp hdiv
  have hae_M (M : ℕ) : ∀ᵐ ω ∂P₀, (x₀ : ℕ) ≤ M → ∃ N ≥ M, ω ∉ avoidDropEvent x₀ k M N := by
    by_cases hx₀M : (x₀ : ℕ) ≤ M
    · set S := ⋂ N : ℕ, ⋂ (_ : M ≤ N), avoidDropEvent x₀ k M N
      have hnull : P₀ S = 0 := by
        have hIco_atTop :
            Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico M N, Bin(m + 1, c m.succPNat).real {k})
              atTop atTop := by
          set C_M := ∑ m ∈ Finset.range M, Bin(m + 1, c m.succPNat).real {k}
          have hsub_atTop :
              Tendsto (fun N : ℕ ↦
                  (∑ m ∈ Finset.range N, Bin(m + 1, c m.succPNat).real {k}) - C_M)
                atTop atTop :=
            Tendsto.atTop_add hrange_atTop tendsto_const_nhds
          refine hsub_atTop.congr' ?_
          filter_upwards [eventually_ge_atTop M] with N hMN
          exact (Finset.sum_Ico_eq_sub _ hMN).symm
        have hexp_zero :
            Tendsto (fun N : ℕ ↦ exp (- ∑ m ∈ Finset.Ico M N, Bin(m + 1, c m.succPNat).real {k}))
              atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hIco_atTop)
        have hle_zero : P₀.real S ≤ 0 := ge_of_tendsto hexp_zero <| by
          filter_upwards [eventually_ge_atTop M] with N hMN
          exact (measureReal_mono ((Set.iInter_subset _ N).trans (Set.iInter_subset _ hMN))).trans
            (real_avoidDropEvent_le_exp hx₀M hMN)
        have hreal0 : P₀.real S = 0 := le_antisymm hle_zero measureReal_nonneg
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← Measure.real, hreal0,
          ENNReal.ofReal_zero]
      have hae_notS : ∀ᵐ ω ∂P₀, ω ∉ S := ae_iff.mpr (by convert hnull using 2; ext ω; simp)
      filter_upwards [hae_notS] with ω hω _
      simp only [S, Set.mem_iInter, not_forall] at hω
      obtain ⟨N, hMN, hnot⟩ := hω
      exact ⟨N, hMN, hnot⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h hx₀M
  filter_upwards [ae_apply_zero_dirac c x₀,
    ae_step_le_add_one_markovChainLaw (Measure.dirac x₀) c,
    ae_tendsto_atTop_of_forall_isTransient htrans (Measure.dirac x₀),
    ae_all_iff.mpr hae_M] with ω h0 hstep htend hallM
  rw [nat_set_infinite_iff]
  intro L
  set M : ℕ := (x₀ : ℕ) + L
  obtain ⟨N, hMN, hnotG⟩ := hallM M (Nat.le_add_right _ _)
  have hx₀_le_N : ω 0 ≤ N.succPNat :=
    h0 ▸ pnat_le_succPNat (x := x₀) (m := N) (by dsimp only [M] at hMN; omega)
  have hne_N := hittingAfter_singleton_ne_top_of_tendsto hstep htend hx₀_le_N
  have hnot_all : ¬ ∀ m ∈ Finset.Ico M N,
      hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω ≠ ⊤ ∧
        pathDrop ω ((hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω).untopA + 1) ≠ k :=
    fun hall ↦ hnotG ⟨h0, hne_N, fun j _ ↦ hstep j, hall⟩
  push Not at hnot_all
  obtain ⟨m, hm_mem, hm_imp⟩ := hnot_all
  have hMm : M ≤ m := (Finset.mem_Ico.mp hm_mem).1
  have hx₀_le_m : ω 0 ≤ m.succPNat :=
    h0 ▸ pnat_le_succPNat (x := x₀) (m := m) (by dsimp only [M] at hMm; omega)
  have hne_m := hittingAfter_singleton_ne_top_of_tendsto hstep htend hx₀_le_m
  set t := (hittingAfter (fun n w ↦ w n) {m.succPNat} 0 ω).untopA
  have hωt : ω t = m.succPNat := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne_m)
  have hgrowth := coe_apply_le_add_of_step hstep t
  rw [hωt, h0, Nat.succPNat_coe] at hgrowth
  exact ⟨t + 1, by dsimp only [M] at hMm; omega, hm_imp hne_m⟩

/-- Under the summability condition `∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞` with
`0 < c(k) < 1` for all `k : ℕ+`, for every integer `k ≤ minDropBound c`, almost every trajectory
under `markovChainLaw ν (migrantKernel c)` attains `pathDrop ω n = k` infinitely often. -/
theorem ae_infinite_pathDrop_eq_of_le_minDropBound
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    {k : ℕ} (hk : k ≤ minDropBound c)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c),
      {n : ℕ | pathDrop ω n = k}.Infinite :=
  ae_markovChainLaw_of_forall_dirac ν (measurableSet_infinite_pathDrop_eq k)
    (ae_dirac_infinite_pathDrop_eq_of_le_minDropBound hc hconv hk)

/-- Combined path-space form of the eventually bounded drops theorem: under
`0 < c(k) < 1`, `∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞`, and
`limsup_{k → ∞} c(k) / c(k + 1) < ∞`, almost surely under `markovChainLaw ν (migrantKernel c)`
the drops `pathDrop ω n` are eventually at most `minDropBound c` and attain every value
`k ≤ minDropBound c` infinitely often. -/
theorem ae_eventually_le_and_infinite_eq_pathDrop
    {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c),
      (∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ minDropBound c) ∧
        ∀ k ≤ minDropBound c, {n : ℕ | pathDrop ω n = k}.Infinite := by
  have hae1 := ae_eventually_pathDrop_le_minDropBound hc hconv hreg ν
  have hae2 : ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c),
      ∀ k ∈ Set.Iic (minDropBound c), {n : ℕ | pathDrop ω n = k}.Infinite :=
    (ae_ball_iff (Set.to_countable _)).mpr fun k hk ↦
      ae_infinite_pathDrop_eq_of_le_minDropBound hc hconv hk ν
  filter_upwards [hae1, hae2] with ω h1 h2
  exact ⟨h1, fun k hk ↦ h2 k hk⟩

/-! ### 5. Transfer to arbitrary filtered realizations `(X, Y)` -/

/-- Filtered-process eventual upper bound on generation drops: for any filtered Markov chain `X`
with kernel `migrantKernel c` and coupled drop process `Y` satisfying
`X_{n + 1} = X_n - Y_{n + 1} + 1`, under `0 < c(k) < 1`,
`∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞`, and `limsup_{k → ∞} c(k) / c(k + 1) < ∞`, almost
surely `Y n ω ≤ minDropBound c` for all sufficiently large `n`. -/
theorem IsMarkovChain.ae_eventually_drop_le_minDropBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω → ℕ} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hstep : ∀ (n : ℕ) (ω : Ω),
      ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, Y n ω ≤ minDropBound c := by
  have hlaw := hasLaw_markovChainLaw_of_isMarkovChain hMC
  have hae := ae_eventually_pathDrop_le_minDropBound hc hconv hreg (P.map (X 0))
  rw [← hlaw.map_eq] at hae
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hae] with ω ⟨n₀, hn₀⟩
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_right n₀ 1).trans hn)
  have hY : Y (m + 1) ω = pathDrop (fun j ↦ X j ω) (m + 1) :=
    (eq_migrantNextState_of_intCast_step (hstep m ω)).2.1
  rw [hY]
  exact hn₀ (m + 1) ((le_max_left n₀ 1).trans hn)

/-- Filtered-process infinitely-often attainment of generation drops: for any filtered Markov chain
`X` with kernel `migrantKernel c` and coupled drop process `Y` satisfying
`X_{n + 1} = X_n - Y_{n + 1} + 1`, under `0 < c(k) < 1` and
`∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞`, for every `k ≤ minDropBound c` almost surely
`Y n ω = k` holds for infinitely many `n`. -/
theorem IsMarkovChain.ae_infinite_drop_eq_of_le_minDropBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω → ℕ} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hstep : ∀ (n : ℕ) (ω : Ω),
      ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    {k : ℕ} (hk : k ≤ minDropBound c) :
    ∀ᵐ ω ∂P, {n : ℕ | Y n ω = k}.Infinite := by
  have hlaw := hasLaw_markovChainLaw_of_isMarkovChain hMC
  have hae := ae_infinite_pathDrop_eq_of_le_minDropBound hc hconv hk (P.map (X 0))
  rw [← hlaw.map_eq] at hae
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hae] with ω hω
  rw [nat_set_infinite_iff] at hω ⊢
  intro L
  obtain ⟨n, hn, hdrop⟩ := hω (max L 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_right L 1).trans hn)
  have hY : Y (m + 1) ω = pathDrop (fun j ↦ X j ω) (m + 1) :=
    (eq_migrantNextState_of_intCast_step (hstep m ω)).2.1
  exact ⟨m + 1, (le_max_left L 1).trans hn, hY.trans hdrop⟩

/-- Combined filtered-process form of the eventually bounded drops theorem: for any filtered Markov
chain `X` with kernel `migrantKernel c` and coupled drop process `Y` satisfying
`X_{n + 1} = X_n - Y_{n + 1} + 1`, under `0 < c(k) < 1`,
`∃ γ ≥ 0, ∑_{k ∈ ℕ+} (k c(k))^{1 + γ} < ∞`, and `limsup_{k → ∞} c(k) / c(k + 1) < ∞`, almost
surely `Y n ω ≤ minDropBound c` eventually and `Y n ω = k` occurs infinitely often for every
`k ≤ minDropBound c`. -/
theorem IsMarkovChain.ae_eventually_le_and_infinite_eq_drop
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω → ℕ} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hstep : ∀ (n : ℕ) (ω : Ω),
      ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hconv : ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (c k : ℝ)) ^ (1 + γ)))
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞) :
    ∀ᵐ ω ∂P,
      (∃ n₀ : ℕ, ∀ n ≥ n₀, Y n ω ≤ minDropBound c) ∧
        ∀ k ≤ minDropBound c, {n : ℕ | Y n ω = k}.Infinite := by
  have hae1 :=
    Papers.arxiv_2304_06478.IsMarkovChain.ae_eventually_drop_le_minDropBound
      hMC hstep hc hconv hreg
  have hae2 : ∀ᵐ ω ∂P, ∀ k ∈ Set.Iic (minDropBound c), {n : ℕ | Y n ω = k}.Infinite :=
    (ae_ball_iff (Set.to_countable _)).mpr fun k hk ↦
      Papers.arxiv_2304_06478.IsMarkovChain.ae_infinite_drop_eq_of_le_minDropBound
        hMC hstep hc hconv hk
  filter_upwards [hae1, hae2] with ω h1 h2
  exact ⟨h1, fun k hk ↦ h2 k hk⟩

end Papers.arxiv_2304_06478
