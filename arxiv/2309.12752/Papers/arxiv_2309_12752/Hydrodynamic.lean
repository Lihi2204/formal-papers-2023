module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2309_12752.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Prelimit Moment Equations and Hydrodynamic Limits for Simplicial SIS Contagion

This module formalizes the exact prelimit first-moment differential equations and the
hydrodynamic (mean-field) scaling limits for Susceptible-Infected-Susceptible (SIS) contagion
dynamics on complete simplicial complexes of order `2`, `3`, and general `M ≥ 1`.

## Main declarations

- `statePMF`, `expectedInfected`, `expectedFraction`, `fluctuationError`, `rawFractionMoment`:
  probability distribution and empirical fraction moments on `{0, ..., N}`.
- `sum_fluctuationError_mul_eq_zero`, `abs_fluctuationError_le_one`,
  `abs_moment_fluctuation_le_first`: exact centering and moment bounds for the fluctuation
  process `η^N_t = I^N_t / N - m^N(t) / N`.
- `hasDerivAt_expectedInfected_of_isKolmogorovSolution`,
  `hasDerivAt_expectedInfected_twoSimplex`, `hasDerivAt_expectedFraction_twoSimplex`,
  `hasDerivAt_expectedFraction_threeSimplex`, `hasDerivAt_expectedFraction_mSimplex`:
  exact prelimit first-moment drift identities.
- `hasDerivWithinAt_of_tendsto_deriv_uniformly`, `hasDerivAt_of_tendsto_deriv_uniformly`:
  derivative-limit exchange lemmas for uniformly convergent sequences of derivatives on `[0, T]`.
- `twoSimplex_hydrodynamicLimit`, `threeSimplex_hydrodynamicLimit`,
  `mSimplex_hydrodynamicLimit`: hydrodynamic ODE limits and concentration in probability.
- `theorem_2_1_uncentered_fluctuation_counterexample`: bimodal fluctuation counterexample
  demonstrating that centered expectation alone does not control higher moments.
-/

public section

namespace Papers.arxiv_2309_12752

open Finset Filter Topology
open scoped ENNReal NNReal

/-! ### Probability Distribution, Moments, and Fluctuation Bounds on `{0, ..., N}` -/

/-- Probability mass function on `Fin (N + 1)` induced by a nonnegative normalized sequence
`q : ℕ → ℝ` on `{0, ..., N}`. -/
noncomputable def statePMF (N : ℕ) (q : ℕ → ℝ) (hq_nonneg : ∀ k ≤ N, 0 ≤ q k)
    (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) : PMF (Fin (N + 1)) :=
  PMF.ofFintype (fun k : Fin (N + 1) => ENNReal.ofReal (q k.1)) <| by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ q k.1 := fun k _ =>
      hq_nonneg k.1 (Nat.lt_succ_iff.mp k.2)
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, Fin.sum_univ_eq_sum_range, hq_sum,
      ENNReal.ofReal_one]

@[simp]
theorem statePMF_apply (N : ℕ) (q : ℕ → ℝ) (hq_nonneg : ∀ k ≤ N, 0 ≤ q k)
    (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) (k : Fin (N + 1)) :
    statePMF N q hq_nonneg hq_sum k = ENNReal.ofReal (q k.1) := by
  rw [statePMF, PMF.ofFintype_apply]

/-- Expected number of infected individuals `m^N = ∑_{k=0}^N k q_k`. -/
@[expose] def expectedInfected (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) * q k

/-- Expected fraction of infected individuals `m^N / N`. -/
@[expose] noncomputable def expectedFraction (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  expectedInfected N q / (N : ℝ)

/-- Fluctuation `η^N_k = k / N - m^N / N` around the expected infected fraction. -/
noncomputable def fluctuationError (N : ℕ) (q : ℕ → ℝ) (k : Fin (N + 1)) : ℝ :=
  (k.1 : ℝ) / (N : ℝ) - expectedFraction N q

/-- Uncentered `r`-th empirical fraction moment `∑_{k=0}^N (k / N)^r q_k`. -/
noncomputable def rawFractionMoment (N : ℕ) (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ r * q k

@[simp]
theorem rawFractionMoment_zero {N : ℕ} {q : ℕ → ℝ}
    (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    rawFractionMoment N q 0 = 1 := by
  simp [rawFractionMoment, hq_sum]

theorem rawFractionMoment_one_eq_expectedFraction (N : ℕ) (q : ℕ → ℝ) :
    rawFractionMoment N q 1 = expectedFraction N q := by
  simp only [rawFractionMoment, pow_one, expectedFraction, expectedInfected, div_mul_eq_mul_div,
    ← Finset.sum_div]

theorem expectedFraction_nonneg {N : ℕ} {q : ℕ → ℝ} (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) :
    0 ≤ expectedFraction N q := by
  unfold expectedFraction expectedInfected
  refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (Nat.cast_nonneg N)
  exact mul_nonneg (Nat.cast_nonneg k) (hq_nonneg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

theorem expectedFraction_le_one {N : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    expectedFraction N q ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [expectedFraction, div_le_one hN_pos]
  calc
    expectedInfected N q = ∑ k ∈ Finset.range (N + 1), (k : ℝ) * q k := rfl
    _ ≤ ∑ k ∈ Finset.range (N + 1), (N : ℝ) * q k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (hq_nonneg k hkN)
    _ = (N : ℝ) * ∑ k ∈ Finset.range (N + 1), q k := by rw [← Finset.mul_sum]
    _ = (N : ℝ) := by rw [hq_sum, mul_one]

/-- The fluctuation `η^N_t = I^N_t / N - m^N(t) / N` automatically has mean zero for every
normalized state distribution on `{0, ..., N}`. -/
theorem sum_fluctuationError_mul_eq_zero {N : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ) - expectedFraction N q) * q k = 0 := by
  have _ := hN
  simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
    ← Finset.mul_sum, hq_sum, mul_one]
  change expectedFraction N q - expectedFraction N q = 0
  ring

/-- Almost-sure unit bound `|η^N_k| ≤ 1` for every state `k ∈ {0, ..., N}`. -/
theorem abs_fluctuationError_le_one {N : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1)
    (k : Fin (N + 1)) :
    |fluctuationError N q k| ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_nonneg : (0 : ℝ) ≤ (k.1 : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg k.1) (le_of_lt hN_pos)
  have hk_le_one : (k.1 : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  have hm_nonneg : 0 ≤ expectedFraction N q := expectedFraction_nonneg hq_nonneg
  have hm_le_one : expectedFraction N q ≤ 1 := expectedFraction_le_one hN hq_nonneg hq_sum
  unfold fluctuationError
  rw [abs_le]
  constructor <;> linarith

/-- Higher fluctuation moments are bounded in magnitude by the first absolute fluctuation
moment whenever `1 ≤ r`. -/
theorem abs_moment_fluctuation_le_first {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ) - expectedFraction N q) ^ r * q k| ≤
      ∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : 0 ≤ q k := hq_nonneg k hkN
  have hfluct : |(k : ℝ) / (N : ℝ) - expectedFraction N q| ≤ 1 :=
    abs_fluctuationError_le_one hN hq_nonneg hq_sum ⟨k, Finset.mem_range.mp hk⟩
  rw [abs_mul, abs_pow, abs_of_nonneg hqk]
  refine mul_le_mul_of_nonneg_right ?_ hqk
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [pow_succ']
  calc
    |(k : ℝ) / (N : ℝ) - expectedFraction N q| *
        |(k : ℝ) / (N : ℝ) - expectedFraction N q| ^ m
      ≤ |(k : ℝ) / (N : ℝ) - expectedFraction N q| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hfluct) (abs_nonneg _)
    _ = |(k : ℝ) / (N : ℝ) - expectedFraction N q| := mul_one _

/-! ### Prelimit First-Moment Differential Identities -/

/-- Discrete summation-by-parts identity for the first moment of the forward Kolmogorov
operator whenever `b N = 0` and `d 0 = 0`. -/
theorem sum_mul_kolmogorovRhs_eq {N : ℕ} {b d : ℕ → ℝ} (hbN : b N = 0) (hd0 : d 0 = 0)
    (q : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * kolmogorovRhs N b d q k =
      ∑ k ∈ Finset.range (N + 1), (b k - d k) * q k := by
  simp_rw [kolmogorovRhs_apply]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hb :
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (if k = 0 then 0 else b (k - 1) * q (k - 1)) =
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * b k * q k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel_right]
    rw [Finset.sum_range_succ, hbN, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.cast_add, Nat.cast_one]
    ring
  have hd :
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (if k = N then 0 else d (k + 1) * q (k + 1)) =
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - 1) * d k * q k := by
    rw [Finset.sum_range_succ]
    simp only [ite_true, mul_zero, add_zero]
    rw [Finset.sum_range_succ', hd0, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≠ N := Nat.ne_of_lt (Finset.mem_range.mp hk)
    simp only [hkN, ite_false, Nat.cast_add, Nat.cast_one]
    ring
  rw [hb, hd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact prelimit derivative of `m^N(t) = ∑_{k=0}^N k p_k(t)` for any solution of the forward
Kolmogorov equations with `b N = 0` and `d 0 = 0`. -/
theorem hasDerivAt_expectedInfected_of_isKolmogorovSolution {N : ℕ} {b d : ℕ → ℝ}
    (hbN : b N = 0) (hd0 : d 0 = 0) {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N b d p) (t : ℝ) :
    HasDerivAt (fun s => expectedInfected N (fun k => p k s))
      (∑ k ∈ Finset.range (N + 1), (b k - d k) * p k t) t := by
  have hsum :
      HasDerivAt (fun s => ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k s)
        (∑ k ∈ Finset.range (N + 1), (k : ℝ) * kolmogorovRhs N b d (fun j => p j t) k) t :=
    HasDerivAt.fun_sum fun k hk =>
      (hp t k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (k : ℝ)
  rwa [sum_mul_kolmogorovRhs_eq hbN hd0] at hsum

private lemma cast_choose_two (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma cast_choose_three (k : ℕ) :
    (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, cast_choose_two, Nat.cast_add, Nat.cast_one]
    ring

private lemma cast_choose_mul_factorial (k i : ℕ) :
    (Nat.choose k i : ℝ) * (Nat.factorial i : ℝ) =
      ∏ j ∈ Finset.range i, ((k : ℝ) - (j : ℝ)) := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hdesc : Nat.factorial (m + 1) * Nat.choose k (m + 1) =
        (Nat.factorial m * Nat.choose k m) * (k - m) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_succ, mul_comm]
    have hcomm : Nat.choose k (m + 1) * Nat.factorial (m + 1) =
        Nat.choose k m * Nat.factorial m * (k - m) := by
      linarith [mul_comm (Nat.factorial (m + 1)) (Nat.choose k (m + 1)),
        mul_comm (Nat.factorial m) (Nat.choose k m)]
    have hcast :
        ((Nat.choose k (m + 1) * Nat.factorial (m + 1) : ℕ) : ℝ) =
          (((Nat.choose k m * Nat.factorial m) * (k - m) : ℕ) : ℝ) := by
      exact_mod_cast hcomm
    rw [Finset.prod_range_succ, ← ih]
    rcases le_or_gt m k with hmk | hkm
    · push_cast [Nat.cast_sub hmk] at hcast
      linarith
    · have h0 : Nat.choose k m = 0 := Nat.choose_eq_zero_of_lt hkm
      have h1 : Nat.choose k (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1]

/-- Finite-`N` moment approximation to the `2`-simplex mean-field drift (`Appendix A.1`). -/
noncomputable def twoSimplexMeanFieldRhs_moment_approx (N : ℕ) (γ lam μ : ℝ)
    (q : ℕ → ℝ) : ℝ :=
  (lam - γ) * rawFractionMoment N q 1 +
    (μ / 2 - lam) * rawFractionMoment N q 2 -
    (μ / 2) * rawFractionMoment N q 3 -
    (μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2)

/-- Exact unscaled first-moment ODE for the complete simplicial `2`-complex (`Eq. (2.9)` and
`Appendix A.1`). -/
theorem hasDerivAt_expectedInfected_twoSimplex {N : ℕ} (τ β γ : ℝ) {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N
      (fun k => pairwiseBirthRate N τ k + triangleBirthRate N β k) (recoveryRate γ) p)
    (t : ℝ) :
    HasDerivAt (fun s => expectedInfected N (fun k => p k s))
      ((τ * (N : ℝ) - γ - (N : ℝ) * β / 2) *
          (∑ k ∈ Finset.range (N + 1), (k : ℝ) * p k t) +
        (-τ + β * ((N : ℝ) + 1) / 2) *
          (∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * p k t) -
        (β / 2) * (∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 3 * p k t)) t := by
  have hbN : pairwiseBirthRate N τ N + triangleBirthRate N β N = 0 := by simp
  have hd0 : recoveryRate γ 0 = 0 := recoveryRate_zero γ
  have hbase := hasDerivAt_expectedInfected_of_isKolmogorovSolution hbN hd0 hp t
  convert hbase using 1
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [pairwiseBirthRate_apply, triangleBirthRate_apply, recoveryRate_apply, cast_choose_two,
    Nat.cast_sub hkN]
  ring

/-- Exact rescaled drift of the expected infected fraction `m^N(t) / N` for the complete
simplicial `2`-complex under `τ = λ N⁻¹`, `β = μ N⁻²` (`Appendix A.1`). -/
theorem hasDerivAt_expectedFraction_twoSimplex {N : ℕ} (hN : 1 ≤ N) (γ lam μ : ℝ)
    {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N
      (fun k => pairwiseBirthRate N (lam * (N : ℝ)⁻¹) k +
        triangleBirthRate N (μ * ((N : ℝ) ^ 2)⁻¹) k)
      (recoveryRate γ) p) (t : ℝ) :
    HasDerivAt (fun s => expectedFraction N (fun k => p k s))
      (twoSimplexMeanFieldRhs_moment_approx N γ lam μ (fun k => p k t)) t := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (hasDerivAt_expectedInfected_twoSimplex
    (lam * (N : ℝ)⁻¹) (μ * ((N : ℝ) ^ 2)⁻¹) γ hp t).div_const (N : ℝ)
  convert h using 1
  · rfl
  · unfold twoSimplexMeanFieldRhs_moment_approx rawFractionMoment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hN_ne]
    ring

/-- Finite-`N` moment approximation to the `3`-simplex mean-field drift (`Appendix A.2`). -/
noncomputable def threeSimplexMeanFieldRhs_moment_approx (N : ℕ) (γ lam μ θ : ℝ)
    (q : ℕ → ℝ) : ℝ :=
  twoSimplexMeanFieldRhs_moment_approx N γ lam μ q +
    (θ / 6) * rawFractionMoment N q 3 - (θ / 6) * rawFractionMoment N q 4 +
    (θ / 6) * ((3 / (N : ℝ)) * rawFractionMoment N q 3 -
      ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2 +
      (2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1)

/-- Exact rescaled drift of the expected infected fraction `m^N(t) / N` for the complete
simplicial `3`-complex under `τ = λ N⁻¹`, `β = μ N⁻²`, `δ = θ N⁻³` (`Eq. (2.27)` and
`Appendix A.2`). -/
theorem hasDerivAt_expectedFraction_threeSimplex {N : ℕ} (hN : 1 ≤ N) (γ lam μ θ : ℝ)
    {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N
      (fun k => pairwiseBirthRate N (lam * (N : ℝ)⁻¹) k +
        triangleBirthRate N (μ * ((N : ℝ) ^ 2)⁻¹) k +
        tetrahedronBirthRate N (θ * ((N : ℝ) ^ 3)⁻¹) k)
      (recoveryRate γ) p) (t : ℝ) :
    HasDerivAt (fun s => expectedFraction N (fun k => p k s))
      (threeSimplexMeanFieldRhs_moment_approx N γ lam μ θ (fun k => p k t)) t := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbN :
      pairwiseBirthRate N (lam * (N : ℝ)⁻¹) N +
        triangleBirthRate N (μ * ((N : ℝ) ^ 2)⁻¹) N +
        tetrahedronBirthRate N (θ * ((N : ℝ) ^ 3)⁻¹) N = 0 := by simp
  have hd0 : recoveryRate γ 0 = 0 := recoveryRate_zero γ
  have h := (hasDerivAt_expectedInfected_of_isKolmogorovSolution hbN hd0 hp t).div_const (N : ℝ)
  convert h using 1
  · rfl
  · unfold threeSimplexMeanFieldRhs_moment_approx twoSimplexMeanFieldRhs_moment_approx
      rawFractionMoment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [pairwiseBirthRate_apply, triangleBirthRate_apply, tetrahedronBirthRate_apply,
      recoveryRate_apply, cast_choose_two, cast_choose_three, Nat.cast_sub hkN]
    field_simp [hN_ne]
    ring

/-- Exact prelimit drift of `m^N / N` for the general complete simplicial `M`-complex under
`r_i = s_i N^{-i}`. -/
noncomputable def mSimplexPrelimitDrift (N M : ℕ) (γ : ℝ) (s : ℕ → ℝ) (q : ℕ → ℝ) : ℝ :=
  -γ * rawFractionMoment N q 1 +
    ∑ k ∈ Finset.range (N + 1),
      (∑ i ∈ Finset.Icc 1 M,
        (s i / (Nat.factorial i : ℝ)) * (1 - (k : ℝ) / (N : ℝ)) *
          ∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k

/-- Exact rescaled drift of the expected infected fraction `m^N(t) / N` for the complete
simplicial `M`-complex under `r_i = s_i N^{-i}` (`1 ≤ i ≤ M`). -/
theorem hasDerivAt_expectedFraction_mSimplex {N M : ℕ} (hN : 1 ≤ N) (γ : ℝ)
    (s : ℕ → ℝ) {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N
      (simplexBirthRate N M (fun i => s i * ((N : ℝ) ^ i)⁻¹)) (recoveryRate γ) p) (t : ℝ) :
    HasDerivAt (fun u => expectedFraction N (fun k => p k u))
      (mSimplexPrelimitDrift N M γ s (fun k => p k t)) t := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbN : simplexBirthRate N M (fun i => s i * ((N : ℝ) ^ i)⁻¹) N = 0 :=
    simplexBirthRate_self N M _
  have hd0 : recoveryRate γ 0 = 0 := recoveryRate_zero γ
  have h := (hasDerivAt_expectedInfected_of_isKolmogorovSolution hbN hd0 hp t).div_const (N : ℝ)
  convert h using 1
  · rfl
  · unfold mSimplexPrelimitDrift rawFractionMoment
    simp only [pow_one, Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [simplexBirthRate_apply, recoveryRate_apply, Nat.cast_sub hkN]
    simp only [sub_mul, Finset.sum_mul, Finset.mul_sum]
    rw [sub_div, Finset.sum_div, sub_eq_add_neg, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hfac_ne : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hprod :
          ∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) =
            (∏ j ∈ Finset.range i, ((k : ℝ) - (j : ℝ))) / (N : ℝ) ^ i := by
        simp_rw [← sub_div]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [hprod, ← cast_choose_mul_factorial]
      field_simp [hN_ne, hfac_ne]
      ring
    · ring

/-! ### Rudin Derivative-Limit Exchange Lemma -/

/-- Uniform convergence of derivatives on `[0, T]` with continuous limit derivative and
pointwise convergence of primitives permits interchanging limit and derivative within `[0, T]`. -/
theorem hasDerivWithinAt_of_tendsto_deriv_uniformly {T : ℝ}
    {f : ℕ → ℝ → ℝ} {f_lim : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {g_lim : ℝ → ℝ}
    (hf : ∀ N t, t ∈ Set.Icc 0 T → HasDerivAt (f N) (g N t) t)
    (hf_lim : ∀ t ∈ Set.Icc 0 T, Filter.Tendsto (fun N => f N t) Filter.atTop (nhds (f_lim t)))
    (hg_cont : ContinuousOn g_lim (Set.Icc 0 T))
    (hg_unif : TendstoUniformlyOn g g_lim Filter.atTop (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f_lim (g_lim t) (Set.Icc 0 T) t := by
  intro t ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, _⟩ := Metric.continuousOn_iff.mp hg_cont t ht (c / 4) (by linarith)
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg_unif (c / 4) (by linarith))
  have hN₁t : |g N₁ t - g_lim t| < c / 4 := by
    rw [abs_sub_comm]
    exact hN₁ N₁ le_rfl t ht
  have hN₁_iso := Asymptotics.isLittleO_iff.mp
    (((hf N₁ t ht).hasDerivWithinAt (s := Set.Icc 0 T)).isLittleO)
    (show 0 < c / 4 by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hN₁_iso
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hN₁_iso
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hdist hx => ?_⟩
  have hdist₂ : dist x t < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hseg_sub : segment ℝ t x ⊆ Set.Icc 0 T := (convex_Icc 0 T).segment_subset ht hx
  have hdiff_bound : ∀ N ≥ N₁, ∀ M ≥ N₁,
      |(f N x - f M x) - (f N t - f M t)| ≤ (c / 2) * |x - t| := by
    intro N hN M hM
    have h := (convex_segment t x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => f N y - f M y) (f' := fun y => g N y - g M y) (C := c / 2)
      (fun y hy => ((hf N y (hseg_sub hy)).sub (hf M y (hseg_sub hy))).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        have hyIcc : y ∈ Set.Icc 0 T := hseg_sub hy
        have h1 : |g N y - g_lim y| < c / 4 := by
          rw [abs_sub_comm]; exact hN₁ N hN y hyIcc
        have h2 : |g_lim y - g M y| < c / 4 := hN₁ M hM y hyIcc
        linarith [abs_sub_le (g N y) (g_lim y) (g M y)])
      (right_mem_segment ℝ t x) (left_mem_segment ℝ t x)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using h
  have hlim_diff : |(f N₁ x - f_lim x) - (f N₁ t - f_lim t)| ≤ (c / 2) * |x - t| := by
    have htend : Filter.Tendsto (fun M => |(f N₁ x - f M x) - (f N₁ t - f M t)|)
        Filter.atTop (nhds |(f N₁ x - f_lim x) - (f N₁ t - f_lim t)|) :=
      (((tendsto_const_nhds.sub (hf_lim x hx)).sub
        (tendsto_const_nhds.sub (hf_lim t ht))).abs)
    exact le_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨N₁, fun M hM => hdiff_bound N₁ le_rfl M hM⟩)
  have hN₁_taylor : |f N₁ x - f N₁ t - (x - t) * g N₁ t| ≤ (c / 4) * |x - t| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hδ₂ hdist₂ hx
  simp only [Real.norm_eq_abs, smul_eq_mul]
  calc
    |f_lim x - f_lim t - (x - t) * g_lim t|
      = |((f_lim x - f N₁ x) - (f_lim t - f N₁ t)) +
          (f N₁ x - f N₁ t - (x - t) * g N₁ t) +
          (x - t) * (g N₁ t - g_lim t)| := by ring_nf
    _ ≤ |(f_lim x - f N₁ x) - (f_lim t - f N₁ t)| +
          |f N₁ x - f N₁ t - (x - t) * g N₁ t| +
          |(x - t) * (g N₁ t - g_lim t)| := by
        linarith [abs_add_le
          (((f_lim x - f N₁ x) - (f_lim t - f N₁ t)) + (f N₁ x - f N₁ t - (x - t) * g N₁ t))
          ((x - t) * (g N₁ t - g_lim t)),
          abs_add_le ((f_lim x - f N₁ x) - (f_lim t - f N₁ t))
            (f N₁ x - f N₁ t - (x - t) * g N₁ t)]
    _ = |(f N₁ x - f_lim x) - (f N₁ t - f_lim t)| +
          |f N₁ x - f N₁ t - (x - t) * g N₁ t| +
          |x - t| * |g N₁ t - g_lim t| := by
        rw [abs_mul, abs_sub_comm (f_lim x - f N₁ x)]
        ring_nf
    _ ≤ (c / 2) * |x - t| + (c / 4) * |x - t| + |x - t| * (c / 4) := by gcongr
    _ = c * |x - t| := by ring

/-- Interior two-sided version of the derivative-limit exchange theorem on `(0, T)`. -/
theorem hasDerivAt_of_tendsto_deriv_uniformly {T : ℝ}
    {f : ℕ → ℝ → ℝ} {f_lim : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {g_lim : ℝ → ℝ}
    (hf : ∀ N t, t ∈ Set.Icc 0 T → HasDerivAt (f N) (g N t) t)
    (hf_lim : ∀ t ∈ Set.Icc 0 T, Filter.Tendsto (fun N => f N t) Filter.atTop (nhds (f_lim t)))
    (hg_cont : ContinuousOn g_lim (Set.Icc 0 T))
    (hg_unif : TendstoUniformlyOn g g_lim Filter.atTop (Set.Icc 0 T)) :
    ∀ t ∈ Set.Ioo 0 T, HasDerivAt f_lim (g_lim t) t := by
  intro t ht
  exact (hasDerivWithinAt_of_tendsto_deriv_uniformly hf hf_lim hg_cont hg_unif t
    ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-! ### Moment Difference Estimates, Markov Concentration, and General Hydrodynamic Limit -/

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (r : ℕ) :
    |a ^ r - b ^ r| ≤ (r : ℝ) * |a - b| := by
  induction r with
  | zero => simp
  | succ m ih =>
    calc
      |a ^ (m + 1) - b ^ (m + 1)|
        = |a * (a ^ m - b ^ m) + (a - b) * b ^ m| := by ring_nf
      _ ≤ |a * (a ^ m - b ^ m)| + |(a - b) * b ^ m| := abs_add_le _ _
      _ = |a| * |a ^ m - b ^ m| + |a - b| * |b| ^ m := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 1 * ((m : ℝ) * |a - b|) + |a - b| * 1 ^ m := by
          gcongr
          · rwa [abs_of_nonneg ha0]
          · rwa [abs_of_nonneg hb0]
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma abs_rawFractionMoment_sub_pow_le {N r : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |rawFractionMoment N q r - (expectedFraction N q) ^ r| ≤
      (r : ℝ) * ∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 ≤ expectedFraction N q := expectedFraction_nonneg hq_nonneg
  have hm1 : expectedFraction N q ≤ 1 := expectedFraction_le_one hN hq_nonneg hq_sum
  have hrewrite :
      rawFractionMoment N q r - (expectedFraction N q) ^ r =
        ∑ k ∈ Finset.range (N + 1),
          (((k : ℝ) / (N : ℝ)) ^ r - (expectedFraction N q) ^ r) * q k := by
    simp_rw [rawFractionMoment, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hq_sum, mul_one]
  rw [hrewrite, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : 0 ≤ q k := hq_nonneg k hkN
  have hx0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos)
  have hx1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
  rw [abs_mul, abs_of_nonneg hqk, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_pow_sub_pow_le hx0 hx1 hm0 hm1 r) hqk

private lemma abs_rawFractionMoment_le_one {N r : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |rawFractionMoment N q r| ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold rawFractionMoment
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (N + 1), |((k : ℝ) / (N : ℝ)) ^ r * q k|
      ≤ ∑ k ∈ Finset.range (N + 1), 1 * q k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hqk : 0 ≤ q k := hq_nonneg k hkN
        have hx0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos)
        have hx1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
        rw [abs_mul, abs_pow, abs_of_nonneg hx0, abs_of_nonneg hqk]
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1) hqk
    _ = 1 := by simp [hq_sum]

private lemma abs_prod_sub_pow_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {i : ℕ} (hi : i ≤ N) :
    |(∏ j ∈ Finset.range i, (x - (j : ℝ) / (N : ℝ))) - x ^ i| ≤ (i ^ 2 : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  induction i with
  | zero => simp
  | succ m ih =>
    have hm_le_N : m ≤ N := by omega
    have hm_factor : |x - (m : ℝ) / (N : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hm_le_one : (m : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr hm_le_N)
      have hm_nonneg : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) hN_pos.le
      constructor <;> linarith
    have hx_pow_le : |x| ^ m ≤ 1 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_one₀ hx0 hx1
    rw [Finset.prod_range_succ, pow_succ]
    have hsplit_id :
        (∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) * (x - (m : ℝ) / (N : ℝ)) - x ^ m * x =
          ((∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) - x ^ m) * (x - (m : ℝ) / (N : ℝ)) +
            x ^ m * ((x - (m : ℝ) / (N : ℝ)) - x) := by ring
    calc
      |(∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) * (x - (m : ℝ) / (N : ℝ)) - x ^ m * x|
        = |((∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) - x ^ m) * (x - (m : ℝ) / (N : ℝ)) +
            x ^ m * ((x - (m : ℝ) / (N : ℝ)) - x)| := by rw [hsplit_id]
      _ ≤ |((∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) - x ^ m) * (x - (m : ℝ) / (N : ℝ))| +
            |x ^ m * ((x - (m : ℝ) / (N : ℝ)) - x)| := abs_add_le _ _
      _ = |(∏ j ∈ Finset.range m, (x - (j : ℝ) / (N : ℝ))) - x ^ m| * |x - (m : ℝ) / (N : ℝ)| +
            |x| ^ m * |(m : ℝ) / (N : ℝ)| := by
          rw [abs_mul, abs_mul, abs_pow]
          congr 2
          have : (x - (m : ℝ) / (N : ℝ)) - x = -((m : ℝ) / (N : ℝ)) := by ring
          rw [this, abs_neg]
      _ ≤ ((m ^ 2 : ℝ) / (N : ℝ)) * 1 + 1 * ((m : ℝ) / (N : ℝ)) := by
          have hih := ih hm_le_N
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) hN_pos.le)]
          gcongr
      _ ≤ ((m + 1 : ℕ) ^ 2 : ℝ) / (N : ℝ) := by
          rw [mul_one, one_mul, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Markov's inequality for the empirical infected fraction `k / N` under `statePMF`. -/
theorem statePMF_prob_abs_sub_ge_le {N : ℕ} (hN : 1 ≤ N) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (statePMF N q hq_nonneg hq_sum).toMeasure
      {ω : Fin (N + 1) | ε ≤ |(ω.1 : ℝ) / (N : ℝ) - x|} ≤
      ENNReal.ofReal ((∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - x| * q k) / ε) := by
  have _ := hN
  let S : Set (Fin (N + 1)) := {ω : Fin (N + 1) | ε ≤ |(ω.1 : ℝ) / (N : ℝ) - x|}
  have hS_meas : MeasurableSet S := S.toFinite.measurableSet
  rw [(statePMF N q hq_nonneg hq_sum).toMeasure_apply_eq_toOuterMeasure_apply hS_meas,
    PMF.toOuterMeasure_apply_fintype]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
      0 ≤ (|(k.1 : ℝ) / (N : ℝ) - x| / ε) * q k.1 := fun k _ =>
    mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt hε))
      (hq_nonneg k.1 (Nat.lt_succ_iff.mp k.2))
  have hsum_eq :
      ∑ k : Fin (N + 1), ENNReal.ofReal ((|(k.1 : ℝ) / (N : ℝ) - x| / ε) * q k.1) =
        ENNReal.ofReal ((∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - x| * q k) / ε) := by
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg,
      Fin.sum_univ_eq_sum_range (fun k => (|(k : ℝ) / (N : ℝ) - x| / ε) * q k)]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← hsum_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk, statePMF_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    have hqk : 0 ≤ q k.1 := hq_nonneg k.1 (Nat.lt_succ_iff.mp k.2)
    have hratio : 1 ≤ |(k.1 : ℝ) / (N : ℝ) - x| / ε := (one_le_div hε).mpr hk
    nlinarith
  · rw [Set.indicator_of_notMem hk]
    exact bot_le

/-- Vanishing $L^1$ fluctuations around `m^N(t) / N` together with pointwise convergence
`m^N(t) / N → m_I(t)` implies convergence in probability of `I^N_t / N` to `m_I(t)`. -/
theorem tendsto_prob_fraction_sub_ge_zero {p : ℕ → ℕ → ℝ → ℝ} {m_I : ℝ → ℝ}
    {t : ℝ}
    (hp_nonneg : ∀ N, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t)
    (hp_sum : ∀ N, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1)
    (hm_tendsto : Filter.Tendsto
      (fun N => expectedFraction (N + 1) (fun k => p (N + 1) k t)) Filter.atTop (nhds (m_I t)))
    (hfluct_tendsto : Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N => (statePMF (N + 1) (fun k => p (N + 1) k t) (hp_nonneg N) (hp_sum N)).toMeasure
        {ω : Fin (N + 2) | ε ≤ |(ω.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t|})
      Filter.atTop (nhds 0) := by
  have hub_tendsto :
      Filter.Tendsto
        (fun N => ENNReal.ofReal
          (((∑ k ∈ Finset.range (N + 2),
            |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
              expectedFraction (N + 1) (fun j => p (N + 1) j t)| * p (N + 1) k t) +
            |expectedFraction (N + 1) (fun j => p (N + 1) j t) - m_I t|) / ε))
        Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hdiff0 : Filter.Tendsto
        (fun N => |expectedFraction (N + 1) (fun j => p (N + 1) j t) - m_I t|)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using (hm_tendsto.sub (tendsto_const_nhds (x := m_I t))).abs
    simpa [zero_add, zero_div] using (hfluct_tendsto.add hdiff0).div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_tendsto
    (fun _ => bot_le) (fun N => ?_)
  refine (statePMF_prob_abs_sub_ge_le (by omega) (hp_nonneg N) (hp_sum N) (m_I t) hε).trans ?_
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (le_of_lt hε))
  calc
    ∑ k ∈ Finset.range (N + 2), |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t| * p (N + 1) k t
      ≤ ∑ k ∈ Finset.range (N + 2),
          (|(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
              expectedFraction (N + 1) (fun j => p (N + 1) j t)| +
            |expectedFraction (N + 1) (fun j => p (N + 1) j t) - m_I t|) * p (N + 1) k t := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkN : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (hp_nonneg N k hkN)
    _ = (∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
            expectedFraction (N + 1) (fun j => p (N + 1) j t)| * p (N + 1) k t) +
          |expectedFraction (N + 1) (fun j => p (N + 1) j t) - m_I t| := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, hp_sum N, mul_one]

private lemma hydrodynamicLimit_of_drift_bound {T : ℝ} (rhs : ℝ → ℝ)
    (prelimitDrift : ℕ → (ℕ → ℝ) → ℝ) (N_min : ℕ) (L_rhs C_fluct C_N : ℝ)
    (hL_rhs : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |rhs y - rhs x| ≤ L_rhs * |y - x|)
    (hdrift_approx : ∀ N ≥ max 1 N_min, ∀ q : ℕ → ℝ, (∀ k ≤ N, 0 ≤ q k) →
      (∑ k ∈ Finset.range (N + 1), q k = 1) →
      |prelimitDrift N q - rhs (expectedFraction N q)| ≤
        C_fluct * (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
          C_N / (N : ℝ))
    {p : ℕ → ℕ → ℝ → ℝ} {m_I : ℝ → ℝ}
    (hp_deriv : ∀ N t,
      HasDerivAt (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s))
        (prelimitDrift (N + 1) (fun k => p (N + 1) k t)) t)
    (hp_nonneg : ∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t)
    (hp_sum : ∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1)
    (hm_unif : TendstoUniformlyOn
      (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
      m_I Filter.atTop (Set.Icc 0 T))
    (hfluct : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t < ε) :
    TendstoUniformlyOn
      (fun N t => deriv (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s)) t)
      (fun t => rhs (m_I t)) Filter.atTop (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt m_I (rhs (m_I t)) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt m_I (rhs (m_I t)) t) ∧
    (∀ t (ht : t ∈ Set.Icc 0 T), ∀ ε > 0, Filter.Tendsto
      (fun N =>
        (statePMF (N + 1) (fun k => p (N + 1) k t)
          (hp_nonneg N t ht) (hp_sum N t ht)).toMeasure
          {ω : Fin (N + 2) | ε ≤ |(ω.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t|})
      Filter.atTop (nhds 0)) := by
  have hm_maps : ∀ t ∈ Set.Icc 0 T, m_I t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ge_of_tendsto' (hm_unif.tendsto_at ht) fun n => expectedFraction_nonneg (hp_nonneg n t ht),
     le_of_tendsto' (hm_unif.tendsto_at ht) fun n =>
       expectedFraction_le_one (by omega) (hp_nonneg n t ht) (hp_sum n t ht)⟩
  have hm_cont : ContinuousOn m_I (Set.Icc 0 T) :=
    hm_unif.continuousOn (Filter.Eventually.of_forall fun N =>
      (continuous_iff_continuousAt.mpr fun t =>
        (hp_deriv N t).differentiableAt.continuousAt).continuousOn).frequently
  have hrhs_cont : ContinuousOn rhs (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (|L_rhs| + 1), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hL_le : L_rhs ≤ |L_rhs| := le_abs_self L_rhs
    have h1 : |rhs y - rhs x| ≤ |L_rhs| * |y - x| :=
      (hL_rhs x hx y hy).trans (mul_le_mul_of_nonneg_right hL_le (abs_nonneg _))
    calc
      |rhs y - rhs x| ≤ |L_rhs| * |y - x| := h1
      _ < (|L_rhs| + 1) * (ε / (|L_rhs| + 1)) := by
          nlinarith [abs_nonneg L_rhs, abs_nonneg (y - x)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hg_cont : ContinuousOn (fun t => rhs (m_I t)) (Set.Icc 0 T) :=
    hrhs_cont.comp hm_cont hm_maps
  have hg_unif : TendstoUniformlyOn
      (fun N t => deriv (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s)) t)
      (fun t => rhs (m_I t)) Filter.atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hm_unif (ε / (3 * (|L_rhs| + 1))) (by positivity))
    obtain ⟨N₂, hN₂⟩ := hfluct (ε / (3 * (|C_fluct| + 1))) (by positivity)
    let N₃ : ℕ := max (Nat.ceil (|C_N| / (ε / 3)) + 1) N_min
    refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) N₃, fun N hN t ht => ?_⟩
    have hN_ge1 : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans hN)
    have hN_ge2 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans hN)
    have hN_ge3 : N₃ ≤ N := (le_max_right _ N₃).trans hN
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_in : expectedFraction (N + 1) (fun k => p (N + 1) k t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨expectedFraction_nonneg (hp_nonneg N t ht),
       expectedFraction_le_one (by omega) (hp_nonneg N t ht) (hp_sum N t ht)⟩
    have h1 : |expectedFraction (N + 1) (fun k => p (N + 1) k t) - m_I t| <
        ε / (3 * (|L_rhs| + 1)) := by
      rw [abs_sub_comm]
      exact hN₁ N hN_ge1 t ht
    have h2 : ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t < ε / (3 * (|C_fluct| + 1)) := hN₂ N hN_ge2 t ht
    have h3 : |C_N| / ((N + 1 : ℕ) : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ hN1_pos]
      have hceil : |C_N| / (ε / 3) ≤ (Nat.ceil (|C_N| / (ε / 3)) : ℝ) := Nat.le_ceil _
      have hN3_le : (Nat.ceil (|C_N| / (ε / 3)) + 1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        have hle : Nat.ceil (|C_N| / (ε / 3)) + 1 ≤ N + 1 :=
          (le_max_left _ N_min).trans (hN_ge3.trans (Nat.le_succ N))
        exact_mod_cast hle
      have hlt : |C_N| / (ε / 3) < ((N + 1 : ℕ) : ℝ) := by linarith
      have hmul := (div_lt_iff₀ (show 0 < ε / 3 by linarith)).mp hlt
      linarith
    have hN_min_le : max 1 N_min ≤ N + 1 := by
      have : N_min ≤ N + 1 := (le_max_right _ N_min).trans (hN_ge3.trans (Nat.le_succ N))
      omega
    have happrox := hdrift_approx (N + 1) hN_min_le (fun k => p (N + 1) k t)
      (hp_nonneg N t ht) (hp_sum N t ht)
    have hlip := hL_rhs (m_I t) (hm_maps t ht)
      (expectedFraction (N + 1) (fun k => p (N + 1) k t)) hf_in
    have hfluct_nonneg : 0 ≤ ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t :=
      Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _)
        (hp_nonneg N t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hterm_lip : |rhs (expectedFraction (N + 1) (fun k => p (N + 1) k t)) - rhs (m_I t)| <
        ε / 3 := by
      calc
        |rhs (expectedFraction (N + 1) (fun k => p (N + 1) k t)) - rhs (m_I t)|
          ≤ |L_rhs| * |expectedFraction (N + 1) (fun k => p (N + 1) k t) - m_I t| :=
            hlip.trans (mul_le_mul_of_nonneg_right (le_abs_self L_rhs) (abs_nonneg _))
        _ < (|L_rhs| + 1) * (ε / (3 * (|L_rhs| + 1))) := by
            nlinarith [abs_nonneg L_rhs,
              abs_nonneg (expectedFraction (N + 1) (fun k => p (N + 1) k t) - m_I t)]
        _ = ε / 3 := by field_simp
    have hterm_fluct : C_fluct * (∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t) < ε / 3 := by
      calc
        C_fluct * (∑ k ∈ Finset.range (N + 2),
            |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
              p (N + 1) k t)
          ≤ |C_fluct| * (∑ k ∈ Finset.range (N + 2),
              |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
                p (N + 1) k t) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_fluct) hfluct_nonneg
        _ < (|C_fluct| + 1) * (ε / (3 * (|C_fluct| + 1))) := by
            nlinarith [abs_nonneg C_fluct]
        _ = ε / 3 := by field_simp
    have hterm_N : C_N / ((N + 1 : ℕ) : ℝ) < ε / 3 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self C_N) hN1_pos.le) h3
    rw [Real.dist_eq, abs_sub_comm, (hp_deriv N t).deriv]
    have htri := abs_sub_le (prelimitDrift (N + 1) (fun k => p (N + 1) k t))
      (rhs (expectedFraction (N + 1) (fun k => p (N + 1) k t))) (rhs (m_I t))
    linarith
  exact ⟨hg_unif,
    hasDerivWithinAt_of_tendsto_deriv_uniformly
      (fun N t _ => by rw [(hp_deriv N t).deriv]; exact hp_deriv N t)
      (fun t ht => hm_unif.tendsto_at ht) hg_cont hg_unif,
    hasDerivAt_of_tendsto_deriv_uniformly
      (fun N t _ => by rw [(hp_deriv N t).deriv]; exact hp_deriv N t)
      (fun t ht => hm_unif.tendsto_at ht) hg_cont hg_unif,
    fun t ht ε hε => tendsto_prob_fraction_sub_ge_zero
      (fun N => hp_nonneg N t ht) (fun N => hp_sum N t ht)
      (hm_unif.tendsto_at ht)
      (Metric.tendsto_atTop.mpr fun η hη => by
        obtain ⟨N₀, hN₀⟩ := hfluct η hη
        refine ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k hk =>
          mul_nonneg (abs_nonneg _)
            (hp_nonneg N t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
        exact hN₀ N hN t ht)
      hε⟩

private lemma twoSimplexMeanFieldRhs_lipschitz (γ lam μ : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |twoSimplexMeanFieldRhs γ lam μ y - twoSimplexMeanFieldRhs γ lam μ x| ≤
        (|lam - γ| + 2 * |μ / 2 - lam| + 3 * |μ / 2|) * |y - x| := by
  intro x hx y hy
  rw [twoSimplexMeanFieldRhs_apply, twoSimplexMeanFieldRhs_apply]
  have hid :
      ((lam - γ) * y + (μ / 2 - lam) * y ^ 2 - (μ / 2) * y ^ 3) -
        ((lam - γ) * x + (μ / 2 - lam) * x ^ 2 - (μ / 2) * x ^ 3) =
      ((lam - γ) * (y ^ 1 - x ^ 1) + (μ / 2 - lam) * (y ^ 2 - x ^ 2)) -
        (μ / 2) * (y ^ 3 - x ^ 3) := by ring
  rw [hid]
  have h1 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 1
  have h2 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 2
  have h3 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 3
  push_cast at h1 h2 h3
  have htri1 := abs_sub ((lam - γ) * (y ^ 1 - x ^ 1) + (μ / 2 - lam) * (y ^ 2 - x ^ 2))
    ((μ / 2) * (y ^ 3 - x ^ 3))
  have htri2 := abs_add_le ((lam - γ) * (y ^ 1 - x ^ 1)) ((μ / 2 - lam) * (y ^ 2 - x ^ 2))
  simp only [abs_mul] at htri1 htri2
  nlinarith [abs_nonneg (lam - γ), abs_nonneg (μ / 2 - lam), abs_nonneg (μ / 2)]

private lemma twoSimplex_drift_approx {N : ℕ} (hN : 1 ≤ N) (γ lam μ : ℝ) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |twoSimplexMeanFieldRhs_moment_approx N γ lam μ q -
        twoSimplexMeanFieldRhs γ lam μ (expectedFraction N q)| ≤
      (2 * |μ / 2 - lam| + 3 * |μ / 2|) *
        (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
      |μ| / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid :
      twoSimplexMeanFieldRhs_moment_approx N γ lam μ q -
        twoSimplexMeanFieldRhs γ lam μ (expectedFraction N q) =
      ((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) -
        (μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3)) -
        (μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2) := by
    rw [twoSimplexMeanFieldRhs_moment_approx, twoSimplexMeanFieldRhs_apply,
      ← rawFractionMoment_one_eq_expectedFraction]
    ring
  rw [hid]
  have hm2 := abs_rawFractionMoment_sub_pow_le (r := 2) hN hq_nonneg hq_sum
  have hm3 := abs_rawFractionMoment_sub_pow_le (r := 3) hN hq_nonneg hq_sum
  have hb1 := abs_rawFractionMoment_le_one (r := 1) hN hq_nonneg hq_sum
  have hb2 := abs_rawFractionMoment_le_one (r := 2) hN hq_nonneg hq_sum
  push_cast at hm2 hm3
  have htri1 := abs_sub
    ((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) -
      (μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3))
    ((μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2))
  have htri2 := abs_sub
    ((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2))
    ((μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3))
  have htri3 := abs_sub (rawFractionMoment N q 1) (rawFractionMoment N q 2)
  simp only [abs_mul] at htri1 htri2
  have hN_term : |μ / (2 * (N : ℝ))| * |rawFractionMoment N q 1 - rawFractionMoment N q 2| ≤
      |μ| / (N : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    calc
      |μ| / (2 * (N : ℝ)) * |rawFractionMoment N q 1 - rawFractionMoment N q 2|
        ≤ |μ| / (2 * (N : ℝ)) * 2 := by
          gcongr
          linarith
      _ = |μ| / (N : ℝ) := by field_simp [hN_pos.ne']
  nlinarith [abs_nonneg (μ / 2 - lam), abs_nonneg (μ / 2), hN_term]

/-- Hydrodynamic limit for `2`-simplex contagion on a complete simplicial `2`-complex
(`arXiv:2309.12752v1`, Theorem 2.1 / `\label{thm:hydroKn}`). -/
theorem twoSimplex_hydrodynamicLimit {T : ℝ} (γ lam μ : ℝ)
    {p : ℕ → ℕ → ℝ → ℝ} {m_I : ℝ → ℝ}
    (hp_sol : ∀ N, IsKolmogorovSolution (N + 1)
      (fun k => pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k +
        triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k)
      (recoveryRate γ) (p (N + 1)))
    (hp_nonneg : ∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t)
    (hp_sum : ∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1)
    (hm_unif : TendstoUniformlyOn
      (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
      m_I Filter.atTop (Set.Icc 0 T))
    (hfluct : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t < ε) :
    TendstoUniformlyOn
      (fun N t => deriv (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s)) t)
      (fun t => twoSimplexMeanFieldRhs γ lam μ (m_I t)) Filter.atTop (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t) ∧
    (∀ t (ht : t ∈ Set.Icc 0 T), ∀ ε > 0, Filter.Tendsto
      (fun N =>
        (statePMF (N + 1) (fun k => p (N + 1) k t)
          (hp_nonneg N t ht) (hp_sum N t ht)).toMeasure
          {ω : Fin (N + 2) | ε ≤ |(ω.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t|})
      Filter.atTop (nhds 0)) :=
  hydrodynamicLimit_of_drift_bound (twoSimplexMeanFieldRhs γ lam μ)
    (fun N q => twoSimplexMeanFieldRhs_moment_approx N γ lam μ q) 1
    (|lam - γ| + 2 * |μ / 2 - lam| + 3 * |μ / 2|)
    (2 * |μ / 2 - lam| + 3 * |μ / 2|) |μ|
    (twoSimplexMeanFieldRhs_lipschitz γ lam μ)
    (fun _ hN _ hq_nonneg hq_sum => twoSimplex_drift_approx (by omega) γ lam μ hq_nonneg hq_sum)
    (fun N t => hasDerivAt_expectedFraction_twoSimplex (by omega) γ lam μ (hp_sol N) t)
    hp_nonneg hp_sum hm_unif hfluct

private lemma threeSimplexMeanFieldRhs_lipschitz (γ lam μ θ : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |threeSimplexMeanFieldRhs γ lam μ θ y - threeSimplexMeanFieldRhs γ lam μ θ x| ≤
        (|lam - γ| + 2 * |μ / 2 - lam| + 3 * |θ / 6 - μ / 2| + 4 * |θ / 6|) * |y - x| := by
  intro x hx y hy
  rw [threeSimplexMeanFieldRhs_apply, threeSimplexMeanFieldRhs_apply]
  have hid :
      ((lam - γ) * y + (μ / 2 - lam) * y ^ 2 + (θ / 6 - μ / 2) * y ^ 3 - (θ / 6) * y ^ 4) -
        ((lam - γ) * x + (μ / 2 - lam) * x ^ 2 + (θ / 6 - μ / 2) * x ^ 3 - (θ / 6) * x ^ 4) =
      ((lam - γ) * (y ^ 1 - x ^ 1) + (μ / 2 - lam) * (y ^ 2 - x ^ 2)) +
        ((θ / 6 - μ / 2) * (y ^ 3 - x ^ 3) - (θ / 6) * (y ^ 4 - x ^ 4)) := by ring
  rw [hid]
  have h1 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 1
  have h2 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 2
  have h3 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 3
  have h4 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 4
  push_cast at h1 h2 h3 h4
  have htri0 := abs_add_le
    ((lam - γ) * (y ^ 1 - x ^ 1) + (μ / 2 - lam) * (y ^ 2 - x ^ 2))
    ((θ / 6 - μ / 2) * (y ^ 3 - x ^ 3) - (θ / 6) * (y ^ 4 - x ^ 4))
  have htri1 := abs_add_le ((lam - γ) * (y ^ 1 - x ^ 1)) ((μ / 2 - lam) * (y ^ 2 - x ^ 2))
  have htri2 := abs_sub ((θ / 6 - μ / 2) * (y ^ 3 - x ^ 3)) ((θ / 6) * (y ^ 4 - x ^ 4))
  simp only [abs_mul] at htri1 htri2
  nlinarith [abs_nonneg (lam - γ), abs_nonneg (μ / 2 - lam),
    abs_nonneg (θ / 6 - μ / 2), abs_nonneg (θ / 6)]

private lemma threeSimplex_drift_approx {N : ℕ} (hN : 1 ≤ N) (γ lam μ θ : ℝ) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |threeSimplexMeanFieldRhs_moment_approx N γ lam μ θ q -
        threeSimplexMeanFieldRhs γ lam μ θ (expectedFraction N q)| ≤
      (2 * |μ / 2 - lam| + 3 * |θ / 6 - μ / 2| + 4 * |θ / 6|) *
        (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
      (|μ| + 2 * |θ|) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hid :
      threeSimplexMeanFieldRhs_moment_approx N γ lam μ θ q -
        threeSimplexMeanFieldRhs γ lam μ θ (expectedFraction N q) =
      (((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) +
          (θ / 6 - μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3)) -
        (θ / 6) * (rawFractionMoment N q 4 - (expectedFraction N q) ^ 4)) -
      (μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2) +
      (θ / 6) * ((3 / (N : ℝ)) * rawFractionMoment N q 3 -
        ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2 +
        (2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1) := by
    rw [threeSimplexMeanFieldRhs_moment_approx, twoSimplexMeanFieldRhs_moment_approx,
      threeSimplexMeanFieldRhs_apply, ← rawFractionMoment_one_eq_expectedFraction]
    ring
  rw [hid]
  have hm2 := abs_rawFractionMoment_sub_pow_le (r := 2) hN hq_nonneg hq_sum
  have hm3 := abs_rawFractionMoment_sub_pow_le (r := 3) hN hq_nonneg hq_sum
  have hm4 := abs_rawFractionMoment_sub_pow_le (r := 4) hN hq_nonneg hq_sum
  have hb1 := abs_rawFractionMoment_le_one (r := 1) hN hq_nonneg hq_sum
  have hb2 := abs_rawFractionMoment_le_one (r := 2) hN hq_nonneg hq_sum
  have hb3 := abs_rawFractionMoment_le_one (r := 3) hN hq_nonneg hq_sum
  push_cast at hm2 hm3 hm4
  have hmu_term :
      |(μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2)| ≤
        |μ| / (N : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    have h12 := abs_sub (rawFractionMoment N q 1) (rawFractionMoment N q 2)
    calc
      |μ| / (2 * (N : ℝ)) * |rawFractionMoment N q 1 - rawFractionMoment N q 2|
        ≤ |μ| / (2 * (N : ℝ)) * 2 := by gcongr; linarith
      _ = |μ| / (N : ℝ) := by field_simp [hN_pos.ne']
  have hrem_bound :
      |(θ / 6) * ((3 / (N : ℝ)) * rawFractionMoment N q 3 -
        ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2 +
        (2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1)| ≤ 2 * |θ| / (N : ℝ) := by
    rw [abs_mul]
    have h1 := abs_add_le
      ((3 / (N : ℝ)) * rawFractionMoment N q 3 -
        ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2)
      ((2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1)
    have h2' := abs_sub ((3 / (N : ℝ)) * rawFractionMoment N q 3)
      (((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2)
    simp only [abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 3 / (N : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)),
      abs_of_pos (by positivity : (0 : ℝ) < 2 / ((N : ℝ) ^ 2))] at h1 h2'
    have hinner :
        3 / (N : ℝ) * |rawFractionMoment N q 3| +
          (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2) * |rawFractionMoment N q 2| +
          2 / ((N : ℝ) ^ 2) * |rawFractionMoment N q 1| ≤ 12 / (N : ℝ) := by
      have hsum_le :
          3 / (N : ℝ) * |rawFractionMoment N q 3| +
            (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2) * |rawFractionMoment N q 2| +
            2 / ((N : ℝ) ^ 2) * |rawFractionMoment N q 1| ≤
          3 / (N : ℝ) + (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2) + 2 / ((N : ℝ) ^ 2) := by
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hN_pos,
          div_pos (by positivity : (0 : ℝ) < 3 * (N : ℝ) + 2) (sq_pos_of_pos hN_pos),
          div_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hN_pos)]
      have hfrac : 3 / (N : ℝ) + (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2) + 2 / ((N : ℝ) ^ 2) ≤
          12 / (N : ℝ) := by
        have hcomb : 3 / (N : ℝ) + (3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2) + 2 / ((N : ℝ) ^ 2) =
            (6 * (N : ℝ) + 4) / ((N : ℝ) ^ 2) := by field_simp [hN_pos.ne']; ring
        rw [hcomb, div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
        nlinarith
      linarith
    calc
      |θ / 6| * |(3 / (N : ℝ)) * rawFractionMoment N q 3 -
          ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2 +
          (2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1|
        ≤ (|θ| / 6) * (12 / (N : ℝ)) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * |θ| / (N : ℝ) := by ring
  have htriA := abs_add_le
    ((((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) +
        (θ / 6 - μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3)) -
      (θ / 6) * (rawFractionMoment N q 4 - (expectedFraction N q) ^ 4)) -
      (μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2))
    ((θ / 6) * ((3 / (N : ℝ)) * rawFractionMoment N q 3 -
      ((3 * (N : ℝ) + 2) / ((N : ℝ) ^ 2)) * rawFractionMoment N q 2 +
      (2 / ((N : ℝ) ^ 2)) * rawFractionMoment N q 1))
  have htriB := abs_sub
    (((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) +
        (θ / 6 - μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3)) -
      (θ / 6) * (rawFractionMoment N q 4 - (expectedFraction N q) ^ 4))
    ((μ / (2 * (N : ℝ))) * (rawFractionMoment N q 1 - rawFractionMoment N q 2))
  have htriC := abs_sub
    ((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2) +
      (θ / 6 - μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3))
    ((θ / 6) * (rawFractionMoment N q 4 - (expectedFraction N q) ^ 4))
  have htriD := abs_add_le
    ((μ / 2 - lam) * (rawFractionMoment N q 2 - (expectedFraction N q) ^ 2))
    ((θ / 6 - μ / 2) * (rawFractionMoment N q 3 - (expectedFraction N q) ^ 3))
  simp only [abs_mul] at htriC htriD
  have hdiv_add : |μ| / (N : ℝ) + 2 * |θ| / (N : ℝ) = (|μ| + 2 * |θ|) / (N : ℝ) := by ring
  nlinarith [abs_nonneg (μ / 2 - lam), abs_nonneg (θ / 6 - μ / 2), abs_nonneg (θ / 6)]

/-- Hydrodynamic limit for `3`-simplex contagion on a complete simplicial `3`-complex
(`arXiv:2309.12752v1`, Theorem 2.2 / `\label{thm:3-simplexHydro}`). -/
theorem threeSimplex_hydrodynamicLimit {T : ℝ} (γ lam μ θ : ℝ)
    {p : ℕ → ℕ → ℝ → ℝ} {m_I : ℝ → ℝ}
    (hp_sol : ∀ N, IsKolmogorovSolution (N + 1)
      (fun k => pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k +
        triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k +
        tetrahedronBirthRate (N + 1) (θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹) k)
      (recoveryRate γ) (p (N + 1)))
    (hp_nonneg : ∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t)
    (hp_sum : ∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1)
    (hm_unif : TendstoUniformlyOn
      (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
      m_I Filter.atTop (Set.Icc 0 T))
    (hfluct : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t < ε) :
    TendstoUniformlyOn
      (fun N t => deriv (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s)) t)
      (fun t => threeSimplexMeanFieldRhs γ lam μ θ (m_I t)) Filter.atTop (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt m_I (threeSimplexMeanFieldRhs γ lam μ θ (m_I t)) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt m_I (threeSimplexMeanFieldRhs γ lam μ θ (m_I t)) t) ∧
    (∀ t (ht : t ∈ Set.Icc 0 T), ∀ ε > 0, Filter.Tendsto
      (fun N =>
        (statePMF (N + 1) (fun k => p (N + 1) k t)
          (hp_nonneg N t ht) (hp_sum N t ht)).toMeasure
          {ω : Fin (N + 2) | ε ≤ |(ω.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t|})
      Filter.atTop (nhds 0)) :=
  hydrodynamicLimit_of_drift_bound (threeSimplexMeanFieldRhs γ lam μ θ)
    (fun N q => threeSimplexMeanFieldRhs_moment_approx N γ lam μ θ q) 1
    (|lam - γ| + 2 * |μ / 2 - lam| + 3 * |θ / 6 - μ / 2| + 4 * |θ / 6|)
    (2 * |μ / 2 - lam| + 3 * |θ / 6 - μ / 2| + 4 * |θ / 6|) (|μ| + 2 * |θ|)
    (threeSimplexMeanFieldRhs_lipschitz γ lam μ θ)
    (fun _ hN _ hq_nonneg hq_sum =>
      threeSimplex_drift_approx (by omega) γ lam μ θ hq_nonneg hq_sum)
    (fun N t => hasDerivAt_expectedFraction_threeSimplex (by omega) γ lam μ θ (hp_sol N) t)
    hp_nonneg hp_sum hm_unif hfluct

/-- Telescoping identity rewriting `mSimplexMeanFieldRhs M γ s x` (`M ≥ 1`) as a sum of
active-simplex pressure terms `(s_i / i!) (1 - x) x^i`. -/
theorem mSimplexMeanFieldRhs_eq_sum {M : ℕ} (hM : 1 ≤ M) (γ : ℝ) (s : ℕ → ℝ) (x : ℝ) :
    mSimplexMeanFieldRhs M γ s x =
      -γ * x + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - x) * x ^ i := by
  rw [mSimplexMeanFieldRhs_apply]
  have hsplit1 :
      ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * x ^ i =
        s 1 * x + ∑ i ∈ Finset.Icc 1 (M - 1),
          (s (i + 1) / (Nat.factorial (i + 1) : ℝ)) * x ^ (i + 1) := by
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    congr 1
    refine Finset.sum_bij (fun (i : ℕ) (_ : i ∈ Finset.Icc 2 M) => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hi1 : i - 1 + 1 = i := by omega
      rw [hi1]
  have hsplit2 :
      ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * x ^ (i + 1) =
        (∑ i ∈ Finset.Icc 1 (M - 1), (s i / (Nat.factorial i : ℝ)) * x ^ (i + 1)) +
          (s M / (Nat.factorial M : ℝ)) * x ^ (M + 1) := by
    have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hcomb :
      ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - x) * x ^ i =
        (∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * x ^ i) -
          (∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * x ^ (i + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hcomb, hsplit1, hsplit2]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

private lemma mSimplexMeanFieldRhs_lipschitz {M : ℕ} (hM : 1 ≤ M) (γ : ℝ) (s : ℕ → ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |mSimplexMeanFieldRhs M γ s y - mSimplexMeanFieldRhs M γ s x| ≤
        (|γ| + ∑ i ∈ Finset.Icc 1 M,
          (|s i| / (Nat.factorial i : ℝ)) * (2 * (i : ℝ) + 1)) * |y - x| := by
  intro x hx y hy
  rw [mSimplexMeanFieldRhs_eq_sum hM, mSimplexMeanFieldRhs_eq_sum hM]
  have hid :
      (-γ * y + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - y) * y ^ i) -
        (-γ * x + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - x) * x ^ i) =
      -γ * (y - x) + ∑ i ∈ Finset.Icc 1 M,
        (s i / (Nat.factorial i : ℝ)) * ((y ^ i - x ^ i) - (y ^ (i + 1) - x ^ (i + 1))) := by
    have hsub_sum :
        (∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - y) * y ^ i) -
          (∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - x) * x ^ i) =
        ∑ i ∈ Finset.Icc 1 M,
          (s i / (Nat.factorial i : ℝ)) * ((y ^ i - x ^ i) - (y ^ (i + 1) - x ^ (i + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, add_mul]
  gcongr
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  rw [abs_mul, abs_div, abs_of_pos hfac_pos, mul_assoc]
  have hi1 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 i
  have hi2 := abs_pow_sub_pow_le hy.1 hy.2 hx.1 hx.2 (i + 1)
  push_cast at hi2
  have hdiff : |(y ^ i - x ^ i) - (y ^ (i + 1) - x ^ (i + 1))| ≤ (2 * (i : ℝ) + 1) * |y - x| := by
    linarith [abs_sub (y ^ i - x ^ i) (y ^ (i + 1) - x ^ (i + 1))]
  exact mul_le_mul_of_nonneg_left hdiff (div_nonneg (abs_nonneg _) hfac_pos.le)

private lemma mSimplex_drift_approx {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) (γ : ℝ)
    (s : ℕ → ℝ) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k ≤ N, 0 ≤ q k) (hq_sum : ∑ k ∈ Finset.range (N + 1), q k = 1) :
    |mSimplexPrelimitDrift N M γ s q - mSimplexMeanFieldRhs M γ s (expectedFraction N q)| ≤
      (∑ i ∈ Finset.Icc 1 M, (|s i| / (Nat.factorial i : ℝ)) * (2 * (i : ℝ) + 1)) *
        (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
      (∑ i ∈ Finset.Icc 1 M, (|s i| / (Nat.factorial i : ℝ)) * (i ^ 2 : ℝ)) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mSimplexPrelimitDrift, mSimplexMeanFieldRhs_eq_sum hM,
    rawFractionMoment_one_eq_expectedFraction]
  have hswap :
      ∑ k ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.Icc 1 M,
          (s i / (Nat.factorial i : ℝ)) * (1 - (k : ℝ) / (N : ℝ)) *
            ∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k =
      ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) *
        ∑ k ∈ Finset.range (N + 1),
          (1 - (k : ℝ) / (N : ℝ)) *
            (∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hsub :
      (-γ * expectedFraction N q + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) *
        ∑ k ∈ Finset.range (N + 1),
          (1 - (k : ℝ) / (N : ℝ)) *
            (∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k) -
      (-γ * expectedFraction N q + ∑ i ∈ Finset.Icc 1 M,
        (s i / (Nat.factorial i : ℝ)) * (1 - expectedFraction N q) * (expectedFraction N q) ^ i) =
      ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) *
        ((∑ k ∈ Finset.range (N + 1),
          (1 - (k : ℝ) / (N : ℝ)) *
            ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
              ((k : ℝ) / (N : ℝ)) ^ i) * q k) +
         ((rawFractionMoment N q i - (expectedFraction N q) ^ i) -
          (rawFractionMoment N q (i + 1) - (expectedFraction N q) ^ (i + 1)))) := by
    have hsum_diff :
        (∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) *
          ∑ k ∈ Finset.range (N + 1),
            (1 - (k : ℝ) / (N : ℝ)) *
              (∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k) -
        (∑ i ∈ Finset.Icc 1 M,
          (s i / (Nat.factorial i : ℝ)) * (1 - expectedFraction N q) * (expectedFraction N q) ^ i) =
        ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) *
          ((∑ k ∈ Finset.range (N + 1),
            (1 - (k : ℝ) / (N : ℝ)) *
              ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
                ((k : ℝ) / (N : ℝ)) ^ i) * q k) +
           ((rawFractionMoment N q i - (expectedFraction N q) ^ i) -
            (rawFractionMoment N q (i + 1) - (expectedFraction N q) ^ (i + 1)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold rawFractionMoment
      have hrhs_sum :
          (∑ k ∈ Finset.range (N + 1),
            (1 - (k : ℝ) / (N : ℝ)) *
              ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
                ((k : ℝ) / (N : ℝ)) ^ i) * q k) +
          ((∑ k ∈ Finset.range (N + 1),
              ((k : ℝ) / (N : ℝ)) ^ i * q k - (expectedFraction N q) ^ i) -
           (∑ k ∈ Finset.range (N + 1),
             ((k : ℝ) / (N : ℝ)) ^ (i + 1) * q k - (expectedFraction N q) ^ (i + 1))) =
          (∑ k ∈ Finset.range (N + 1),
            ((1 - (k : ℝ) / (N : ℝ)) *
              ∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) * q k) -
          ((expectedFraction N q) ^ i - (expectedFraction N q) ^ (i + 1)) := by
        let A := fun k : ℕ => (1 - (k : ℝ) / (N : ℝ)) *
          ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
            ((k : ℝ) / (N : ℝ)) ^ i) * q k
        let B := fun k : ℕ => ((k : ℝ) / (N : ℝ)) ^ i * q k
        let C := fun k : ℕ => ((k : ℝ) / (N : ℝ)) ^ (i + 1) * q k
        have hreassoc :
            (∑ k ∈ Finset.range (N + 1), A k) +
              ((∑ k ∈ Finset.range (N + 1), B k - (expectedFraction N q) ^ i) -
               (∑ k ∈ Finset.range (N + 1), C k - (expectedFraction N q) ^ (i + 1))) =
            ((∑ k ∈ Finset.range (N + 1), A k) +
              (∑ k ∈ Finset.range (N + 1), B k) - (∑ k ∈ Finset.range (N + 1), C k)) -
            ((expectedFraction N q) ^ i - (expectedFraction N q) ^ (i + 1)) := by ring
        rw [hreassoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [A, B, C]; ring
      rw [hrhs_sum]
      ring
    linarith
  rw [hsub, Finset.sum_mul, Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
  have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  rw [abs_mul, abs_div, abs_of_pos hfac_pos]
  have hprod_sum :
      |∑ k ∈ Finset.range (N + 1),
        (1 - (k : ℝ) / (N : ℝ)) *
          ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
            ((k : ℝ) / (N : ℝ)) ^ i) * q k| ≤ (i ^ 2 : ℝ) / (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.range (N + 1),
          |(1 - (k : ℝ) / (N : ℝ)) *
            ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
              ((k : ℝ) / (N : ℝ)) ^ i) * q k|
        ≤ ∑ k ∈ Finset.range (N + 1), ((i ^ 2 : ℝ) / (N : ℝ)) * q k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hqk : 0 ≤ q k := hq_nonneg k hkN
          have hx0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_pos.le
          have hx1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonneg hqk]
          have h1x : 1 - (k : ℝ) / (N : ℝ) ≤ 1 := by linarith
          have hp := abs_prod_sub_pow_le hN hx0 hx1 (hiM.trans hMN)
          have hstep1 :
              (1 - (k : ℝ) / (N : ℝ)) *
                |(∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
                  ((k : ℝ) / (N : ℝ)) ^ i| ≤ (i ^ 2 : ℝ) / (N : ℝ) := by
            nlinarith [abs_nonneg ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
              ((k : ℝ) / (N : ℝ)) ^ i)]
          exact mul_le_mul_of_nonneg_right hstep1 hqk
      _ = ((i ^ 2 : ℝ) / (N : ℝ)) * ∑ k ∈ Finset.range (N + 1), q k := by rw [← Finset.mul_sum]
      _ = (i ^ 2 : ℝ) / (N : ℝ) := by rw [hq_sum, mul_one]
  have hm1 := abs_rawFractionMoment_sub_pow_le (r := i) hN hq_nonneg hq_sum
  have hm2 := abs_rawFractionMoment_sub_pow_le (r := i + 1) hN hq_nonneg hq_sum
  push_cast at hm2
  have htri1 := abs_add_le
    (∑ k ∈ Finset.range (N + 1),
      (1 - (k : ℝ) / (N : ℝ)) *
        ((∏ j ∈ Finset.range i, ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))) -
          ((k : ℝ) / (N : ℝ)) ^ i) * q k)
    ((rawFractionMoment N q i - (expectedFraction N q) ^ i) -
      (rawFractionMoment N q (i + 1) - (expectedFraction N q) ^ (i + 1)))
  have htri2 := abs_sub (rawFractionMoment N q i - (expectedFraction N q) ^ i)
    (rawFractionMoment N q (i + 1) - (expectedFraction N q) ^ (i + 1))
  have hrhs_eq :
      (|s i| / (Nat.factorial i : ℝ)) * (2 * (i : ℝ) + 1) *
          (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
        (|s i| / (Nat.factorial i : ℝ)) * (i ^ 2 : ℝ) / (N : ℝ) =
      (|s i| / (Nat.factorial i : ℝ)) *
        ((2 * (i : ℝ) + 1) *
            (∑ k ∈ Finset.range (N + 1), |(k : ℝ) / (N : ℝ) - expectedFraction N q| * q k) +
          (i ^ 2 : ℝ) / (N : ℝ)) := by ring
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Hydrodynamic limit for general `M`-simplex contagion on a complete simplicial `M`-complex
(`M ≥ 1`, `arXiv:2309.12752v1`, Theorem 2.3 / `\label{thm:FullHydro}`). -/
theorem mSimplex_hydrodynamicLimit {T : ℝ} {M : ℕ} (hM : 1 ≤ M) (γ : ℝ) (s : ℕ → ℝ)
    {p : ℕ → ℕ → ℝ → ℝ} {m_I : ℝ → ℝ}
    (hp_sol : ∀ N, IsKolmogorovSolution (N + 1)
      (simplexBirthRate (N + 1) M (fun i => s i * (((N + 1 : ℕ) : ℝ) ^ i)⁻¹))
      (recoveryRate γ) (p (N + 1)))
    (hp_nonneg : ∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t)
    (hp_sum : ∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1)
    (hm_unif : TendstoUniformlyOn
      (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
      m_I Filter.atTop (Set.Icc 0 T))
    (hfluct : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
          p (N + 1) k t < ε) :
    TendstoUniformlyOn
      (fun N t => deriv (fun s => expectedFraction (N + 1) (fun k => p (N + 1) k s)) t)
      (fun t => mSimplexMeanFieldRhs M γ s (m_I t)) Filter.atTop (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt m_I (mSimplexMeanFieldRhs M γ s (m_I t)) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt m_I (mSimplexMeanFieldRhs M γ s (m_I t)) t) ∧
    (∀ t (ht : t ∈ Set.Icc 0 T), ∀ ε > 0, Filter.Tendsto
      (fun N =>
        (statePMF (N + 1) (fun k => p (N + 1) k t)
          (hp_nonneg N t ht) (hp_sum N t ht)).toMeasure
          {ω : Fin (N + 2) | ε ≤ |(ω.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - m_I t|})
      Filter.atTop (nhds 0)) :=
  hydrodynamicLimit_of_drift_bound (mSimplexMeanFieldRhs M γ s)
    (fun N q => mSimplexPrelimitDrift N M γ s q) M
    (|γ| + ∑ i ∈ Finset.Icc 1 M, (|s i| / (Nat.factorial i : ℝ)) * (2 * (i : ℝ) + 1))
    (∑ i ∈ Finset.Icc 1 M, (|s i| / (Nat.factorial i : ℝ)) * (2 * (i : ℝ) + 1))
    (∑ i ∈ Finset.Icc 1 M, (|s i| / (Nat.factorial i : ℝ)) * (i ^ 2 : ℝ))
    (mSimplexMeanFieldRhs_lipschitz hM γ s)
    (fun _ hN _ hq_nonneg hq_sum =>
      mSimplex_drift_approx (by omega) hM ((le_max_right 1 M).trans hN) γ s hq_nonneg hq_sum)
    (fun N t => hasDerivAt_expectedFraction_mSimplex (by omega) γ s (hp_sol N) t)
    hp_nonneg hp_sum hm_unif hfluct

/-! ### Bimodal Fluctuation Counterexample -/

/-- Counterexample demonstrating why `arXiv:2309.12752v1` Eq. `(2.16)` requires
absolute-value / `L^1` fluctuation control rather than uncentered `E[η^N] → 0`: for a bimodal
distribution putting mass `1/2` at `k = 0` and mass `1/2` at `k = N` (`N ≥ 1`), the expected
fraction is `1/2` and the uncentered fluctuation expectation `E[η^N]` vanishes identically, yet
the prelimit drift at `(γ, λ, μ) = (1, 2, 4)` converges to `-1/2 ≠ 1/4 = F_{1,2,4}(1/2)`. -/
theorem theorem_2_1_uncentered_fluctuation_counterexample :
    let q : ℕ → ℕ → ℝ := fun N k => if k = 0 ∨ k = N then (1 : ℝ) / 2 else 0
    (∀ N ≥ 1, ∀ k ≤ N, 0 ≤ q N k) ∧
    (∀ N ≥ 1, ∑ k ∈ Finset.range (N + 1), q N k = 1) ∧
    (∀ N ≥ 1, expectedFraction N (q N) = 1 / 2) ∧
    (∀ N ≥ 1, ∑ k ∈ Finset.range (N + 1),
      ((k : ℝ) / (N : ℝ) - expectedFraction N (q N)) * q N k = 0) ∧
    Filter.Tendsto (fun N => twoSimplexMeanFieldRhs_moment_approx (N + 1) 1 2 4 (q (N + 1)))
      Filter.atTop (nhds (-1 / 2)) ∧
    twoSimplexMeanFieldRhs 1 2 4 (1 / 2) = 1 / 4 := by
  dsimp only
  have hmid : ∀ (M : ℕ) (w : ℕ → ℝ), ∑ i ∈ Finset.range M,
      w i * (if i + 1 = 0 ∨ i + 1 = M + 1 then (1 : ℝ) / 2 else 0) = 0 := fun M w =>
    Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi
      rw [ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
  have hsum : ∀ N ≥ 1, ∑ k ∈ Finset.range (N + 1),
      (if k = 0 ∨ k = N then (1 : ℝ) / 2 else 0) = 1 := by
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [true_or, or_true, ite_true]
    have h0 := hmid M (fun _ => 1)
    simp only [one_mul] at h0
    rw [h0]
    norm_num
  have hexp : ∀ N ≥ 1,
      expectedFraction N (fun k => if k = 0 ∨ k = N then (1 : ℝ) / 2 else 0) = 1 / 2 := by
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hN_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold expectedFraction expectedInfected
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, or_true, ite_true]
    rw [hmid M (fun i => ((i + 1 : ℕ) : ℝ)), zero_add]
    field_simp [hN_ne]
  have hmom : ∀ r ≥ 1, ∀ N ≥ 1,
      rawFractionMoment N (fun k => if k = 0 ∨ k = N then (1 : ℝ) / 2 else 0) r = 1 / 2 := by
    intro r hr N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hN_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold rawFractionMoment
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, zero_pow (by omega : r ≠ 0), zero_mul, add_zero,
      or_true, ite_true, div_self hN_ne, one_pow, one_mul]
    rw [hmid M (fun i => (((i + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ r), zero_add]
  refine ⟨fun _ _ _ _ => by split_ifs <;> norm_num, hsum, hexp,
    fun N hN => sum_fluctuationError_mul_eq_zero hN (hsum N hN), ?_, ?_⟩
  · have hconst : ∀ N : ℕ,
        twoSimplexMeanFieldRhs_moment_approx (N + 1) 1 2 4
          (fun k => if k = 0 ∨ k = N + 1 then (1 : ℝ) / 2 else 0) = -1 / 2 := by
      intro N
      unfold twoSimplexMeanFieldRhs_moment_approx
      rw [hmom 1 le_rfl (N + 1) (by omega), hmom 2 (by omega) (N + 1) (by omega),
        hmom 3 (by omega) (N + 1) (by omega)]
      ring
    simp_rw [hconst]
    exact tendsto_const_nhds
  · rw [twoSimplexMeanFieldRhs_apply]
    norm_num

end Papers.arxiv_2309_12752
