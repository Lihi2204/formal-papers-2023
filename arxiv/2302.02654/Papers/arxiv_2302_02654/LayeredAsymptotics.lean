module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02654.ExponentialRegime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Exponential-Regime Asymptotics (Appendix A.2) and Non-Vacuity Witnesses

This module formalizes Appendix A.2 and the layered-circuit exponential-regime discussion in
Section 4.2 (`main.tex:722, 825-827`) of *Extending Matchgate Simulation Methods to Universal
Quantum Circuits* (`arXiv:2302.02654`), together with concrete joint non-vacuity witnesses for the
main Gaussian and circuit-simulation theorems:

* **Exact binomial identity & Stirling asymptotic** (`choose_two_mul_pred_eq`,
  `tendsto_centralBinom_asymptotic`, `main.tex:826`).
* **Odd-$n$, $m = m_c$ layered regime** (`one_sub_geomRatio_odd_critical`,
  `two_mul_weightedEvenBinomPartialSum_odd_critical`, `tendsto_chiLayered_odd_critical`, and
  asymptotic disproof `not_chiLayered_odd_critical_isBigO_claimed`, `main.tex:722, 826`).
* **Full $m = n - 2$ layered regime** (`weightedEvenBinomPartialSum_full`,
  `tendsto_chiLayered_full`, and asymptotic disproof `not_chiLayered_full_isBigO_claimed`,
  `main.tex:722, 826`).
* **Joint non-vacuity witnesses** (`nonvacuity_gaussian_theorem1_theorem2`,
  `nonvacuity_matchgateZZ_circuit`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate
open Filter Topology Asymptotics

/-! ### Appendix A.2: Exact binomial identity and Stirling asymptotic (`main.tex:826`) -/

/-- Exact binomial identity used in Appendix A.2 (`main.tex:826`):
$\binom{2n}{n-1} = \frac{n}{n+1} \binom{2n}{n}$ for $n \ge 1$. -/
theorem choose_two_mul_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose (n - 1) : ℝ) = (n : ℝ) / ((n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  have hnat : (2 * n).choose n * n = (2 * n).choose (n - 1) * (n + 1) := by
    have h := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rwa [show n - 1 + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at h
  have hR : ((2 * n).choose n : ℝ) * (n : ℝ) = ((2 * n).choose (n - 1) : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hnat
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  linarith

private lemma tendsto_two_mul_nat : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- Stirling asymptotic for the central binomial coefficient (`main.tex:826`):
$$\frac{\binom{2n}{n}}{4^n / \sqrt{\pi n}} \longrightarrow 1 \quad \text{as } n \to \infty.$$ -/
theorem tendsto_centralBinom_asymptotic :
    Tendsto (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))))
      atTop (𝓝 1) := by
  have hst := Stirling.factorial_isEquivalent_stirling
  have h2n : (fun n : ℕ ↦ ((2 * n).factorial : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) *
        (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) :=
    hst.comp_tendsto tendsto_two_mul_nat
  have hnsq : (fun n : ℕ ↦ ((n.factorial : ℝ) ^ 2)) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
    have hmul := hst.mul hst
    have hL : (fun n : ℕ ↦ (n.factorial : ℝ) ^ 2) =
        ((fun n : ℕ ↦ (n.factorial : ℝ)) * (fun n : ℕ ↦ (n.factorial : ℝ))) := by
      ext n; simp [pow_two]
    have hR : (fun n : ℕ ↦ (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 2) =
        ((fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
          (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) := by
      ext n; simp [pow_two]
    rw [hL, hR]
    exact hmul
  have hdiv := h2n.div hnsq
  have hch_eq : (fun n : ℕ ↦ ((2 * n).choose n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2)) := by
    filter_upwards with n
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hnat
    have hR : ((2 * n).choose n : ℝ) * ((n.factorial : ℝ) ^ 2) = ((2 * n).factorial : ℝ) := by
      have : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
          ((2 * n).factorial : ℝ) := by exact_mod_cast hnat
      linarith
    have hfac_ne : (n.factorial : ℝ) ^ 2 ≠ 0 := by positivity
    exact eq_div_of_mul_eq hfac_ne hR
  have hrhs_eq : (fun n : ℕ ↦
      Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) /
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 2) =ᶠ[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsq_num : Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) =
        2 * Real.sqrt (Real.pi * (n : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [show 2 * (2 * (n : ℝ)) * Real.pi = 2 ^ 2 * (Real.pi * (n : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq_den : (Real.sqrt (2 * (n : ℝ) * Real.pi)) ^ 2 = 2 * (Real.pi * (n : ℝ)) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hpow_num : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
        (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm 2 n, pow_mul]
    have hpow_ne : (((n : ℝ) / Real.exp 1) ^ n) ^ 2 ≠ 0 := by positivity
    rw [hsq_num, hpow_num, mul_pow, hsq_den]
    have hsq_pin : Real.sqrt (Real.pi * (n : ℝ)) ^ 2 = Real.pi * (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hpin_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpow_ne, hpin_ne]
    nlinarith [hsq_pin]
  have hequiv : (fun n : ℕ ↦ ((2 * n).choose n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) :=
    (hch_eq.isEquivalent.trans hdiv).trans hrhs_eq.isEquivalent
  exact (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity)).mp hequiv

/-! ### Appendix A.2: Odd-$n$, $m = m_c$ layered regime (`main.tex:722, 826`) -/

/-- At odd $n = 2k + 1$ and $m = m_c(2k + 1) = k - 1$, $1 - r(2k+1, k-1) = \frac{12k+9}{(2k+3)^2}$,
so $(1 - r)^{-2} = \Theta(k^2)$ rather than $\mathcal{O}(1)$ (`main.tex:826`). -/
theorem one_sub_geomRatio_odd_critical {k : ℕ} (hk : 1 ≤ k) :
    1 - geomRatio (2 * k + 1) (k - 1) = (12 * (k : ℝ) + 9) / (2 * (k : ℝ) + 3) ^ 2 := by
  rw [geomRatio_eq_sq]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [hcast]
  have hden : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have h1 : 2 * ((k : ℝ) - 1) + 2 = 2 * (k : ℝ) := by ring
  have h2 : 2 * ((2 * k + 1 : ℕ) : ℝ) - 2 * ((k : ℝ) - 1) - 1 = 2 * (k : ℝ) + 3 := by
    push_cast; ring
  rw [h1, h2]
  field_simp [hden]
  ring

private lemma sum_Icc_choose_pair (M m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (M.choose (2 * j - 2) + M.choose (2 * j - 1)) =
      ∑ r ∈ Finset.range (2 * m), M.choose r := by
  induction m with
  | zero => simp
  | succ t iht =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), iht,
      show 2 * (t + 1) - 2 = 2 * t by omega, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
    conv_rhs =>
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ]
    ring

private theorem two_mul_weighted_half_odd (k : ℕ) :
    2 * ∑ j ∈ Finset.range (k + 1), (k + 1 - j) * (4 * k + 2).choose (2 * j) =
      2 ^ (4 * k) + (2 * k + 1) * (4 * k).choose (2 * k) := by
  have hB : ∑ j ∈ Finset.range (k + 1), (2 * j) * (4 * k + 2).choose (2 * j) =
      (2 * k + 1) * (2 ^ (4 * k) - (4 * k).choose (2 * k)) := by
    have hsplit0 : ∑ j ∈ Finset.range (k + 1), (2 * j) * (4 * k + 2).choose (2 * j) =
        ∑ j ∈ Finset.Icc 1 k, (2 * j) * (4 * k + 2).choose (2 * j) := by
      have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 k) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_singleton] at hx1
        simp only [Finset.mem_Icc] at hx2; omega
      have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 k = Finset.range (k + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc,
          Finset.mem_range]; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp
    have habs : ∀ j ∈ Finset.Icc 1 k,
        (2 * j) * (4 * k + 2).choose (2 * j) = (4 * k + 2) * (4 * k + 1).choose (2 * j - 1) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have h := Nat.add_one_mul_choose_eq (4 * k + 1) (2 * j - 1)
      have h1 : 2 * j - 1 + 1 = 2 * j := by omega
      rw [h1] at h
      linarith
    have hodd_sum : ∑ j ∈ Finset.Icc 1 k, (4 * k + 1).choose (2 * j - 1) =
        ∑ r ∈ Finset.range (2 * k), (4 * k).choose r := by
      have hpascal : ∀ j ∈ Finset.Icc 1 k,
          (4 * k + 1).choose (2 * j - 1) =
            (4 * k).choose (2 * j - 2) + (4 * k).choose (2 * j - 1) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have h1 : 2 * j - 2 + 1 = 2 * j - 1 := by omega
        simpa [Nat.succ_eq_add_one, h1] using Nat.choose_succ_succ (4 * k) (2 * j - 2)
      rw [Finset.sum_congr rfl hpascal]
      exact sum_Icc_choose_pair (4 * k) k
    have hsym : 2 * (∑ r ∈ Finset.range (2 * k), (4 * k).choose r) + (4 * k).choose (2 * k) =
        2 ^ (4 * k) := by
      have htot := Nat.sum_range_choose (4 * k)
      have hsplit : ∑ r ∈ Finset.range (4 * k + 1), (4 * k).choose r =
          (∑ r ∈ Finset.range (2 * k), (4 * k).choose r) +
          (4 * k).choose (2 * k) +
          (∑ r ∈ Finset.Icc (2 * k + 1) (4 * k), (4 * k).choose r) := by
        have h1 : Finset.range (2 * k + 1) ∪ Finset.Icc (2 * k + 1) (4 * k) =
            Finset.range (4 * k + 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        have hd : Disjoint (Finset.range (2 * k + 1)) (Finset.Icc (2 * k + 1) (4 * k)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Icc] at hx2; omega
        rw [← h1, Finset.sum_union hd, Finset.sum_range_succ]
      have hhi : ∑ r ∈ Finset.Icc (2 * k + 1) (4 * k), (4 * k).choose r =
          ∑ r ∈ Finset.range (2 * k), (4 * k).choose r := by
        refine Finset.sum_bij (fun r _ ↦ 4 * k - r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_Icc] at hr₁ hr₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨4 * k - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact (Nat.choose_symm (by omega)).symm
      rw [hsplit, hhi] at htot
      omega
    rw [hsplit0, Finset.sum_congr rfl habs, ← Finset.mul_sum, hodd_sum]
    have hmul : (4 * k + 2) * ∑ r ∈ Finset.range (2 * k), (4 * k).choose r =
        (2 * k + 1) * (2 * ∑ r ∈ Finset.range (2 * k), (4 * k).choose r) := by ring
    rw [hmul, show 2 * ∑ r ∈ Finset.range (2 * k), (4 * k).choose r =
      2 ^ (4 * k) - (4 * k).choose (2 * k) by omega]
  have hA := sum_even_choose_half_odd k
  have hident :
      2 * ∑ j ∈ Finset.range (k + 1), (k + 1 - j) * (4 * k + 2).choose (2 * j) +
        ∑ j ∈ Finset.range (k + 1), (2 * j) * (4 * k + 2).choose (2 * j) =
      (2 * k + 2) * ∑ j ∈ Finset.range (k + 1), (4 * k + 2).choose (2 * j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : 2 * (k + 1 - j) + 2 * j = 2 * k + 2 := by omega
    calc
      2 * ((k + 1 - j) * (4 * k + 2).choose (2 * j)) + 2 * j * (4 * k + 2).choose (2 * j)
        = (2 * (k + 1 - j) + 2 * j) * (4 * k + 2).choose (2 * j) := by ring
      _ = (2 * k + 2) * (4 * k + 2).choose (2 * j) := by rw [this]
  have hcle : (4 * k).choose (2 * k) ≤ 2 ^ (4 * k) := by
    have htot := Nat.sum_range_choose (4 * k)
    have hmem : 2 * k ∈ Finset.range (4 * k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun r ↦ (4 * k).choose r) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  rw [hA, hB] at hident
  zify [hcle] at hident ⊢
  linarith

/-- Exact closed form for `weightedEvenBinomPartialSum (2 * k + 1) (k - 1)` ($k \ge 2$). -/
theorem two_mul_weightedEvenBinomPartialSum_odd_critical {k : ℕ} (hk : 2 ≤ k) :
    2 * weightedEvenBinomPartialSum (2 * k + 1) (k - 1) +
      2 * (k + 1) + 2 * k * (4 * k + 2).choose 2 =
      2 ^ (4 * k) + (2 * k + 1) * (4 * k).choose (2 * k) := by
  have hreidx : weightedEvenBinomPartialSum (2 * k + 1) (k - 1) =
      ∑ j ∈ Finset.Icc 2 k, (k + 1 - j) * (4 * k + 2).choose (2 * j) := by
    rw [weightedEvenBinomPartialSum_eq_sum]
    refine Finset.sum_bij (fun s _ ↦ k + 1 - s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨k + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; simp only [Finset.mem_Icc] at hs
      have h1 : k + 1 - (k + 1 - s) = s := by omega
      have h2 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      have h3 : 2 * (k - 1) + 4 - 2 * s = 2 * (k + 1 - s) := by omega
      rw [h1, h2, h3]
  have hsplit : ∑ j ∈ Finset.range (k + 1), (k + 1 - j) * (4 * k + 2).choose (2 * j) =
      (k + 1) + k * (4 * k + 2).choose 2 +
        ∑ j ∈ Finset.Icc 2 k, (k + 1 - j) * (4 * k + 2).choose (2 * j) := by
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 k) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Icc] at hx2; omega
    have hunion : ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 k = Finset.range (k + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_range]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    simp
  have hfull := two_mul_weighted_half_odd k
  rw [hreidx]
  linarith

/-- Sharp asymptotic of the layered bound at odd $n = 2k + 1$, $m = m_c(n) = k - 1$:
$\chi_t^{(layered)}(1, 2k+1, k-1) / (4^{2k+1} / \sqrt{\pi(2k+1)}) \to 1 / 4$. -/
theorem tendsto_chiLayered_odd_critical :
    Tendsto (fun k : ℕ ↦
      chiLayered 1 (2 * k + 1) (k - 1) /
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hst2k : Tendsto (fun k : ℕ ↦
      ((4 * k).choose (2 * k) : ℝ) /
        ((4 : ℝ) ^ (2 * k) / Real.sqrt (Real.pi * ((2 * k : ℕ) : ℝ))))
      atTop (𝓝 1) := by
    have h := tendsto_centralBinom_asymptotic.comp tendsto_two_mul_nat
    refine h.congr fun k ↦ ?_
    simp [show 2 * (2 * k) = 4 * k by omega]
  have ht1 : Tendsto (fun k : ℕ ↦
      (2 : ℝ) ^ (4 * k) / (2 * (k : ℝ)) /
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hsimp : (fun k : ℕ ↦
        (2 : ℝ) ^ (4 * k) / (2 * (k : ℝ)) /
          ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)))) =ᶠ[atTop]
        (fun k : ℕ ↦ Real.sqrt (Real.pi * (2 + 1 / (k : ℝ))) / (8 * Real.sqrt (k : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hpow : (2 : ℝ) ^ (4 * k) = (4 : ℝ) ^ (2 * k) := by
        rw [show 4 * k = 2 * (2 * k) by omega, pow_mul]; norm_num
      have h4 : (4 : ℝ) ^ (2 * k + 1) = 4 * (4 : ℝ) ^ (2 * k) := by rw [pow_succ]; ring
      have hsq : Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) =
          Real.sqrt (Real.pi * (2 + 1 / (k : ℝ))) * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; field_simp [hk_pos.ne']
      rw [hpow, h4, hsq]
      have h4ne : (4 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have hksq_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      field_simp [h4ne, hk_pos.ne', hksq_ne]
      nlinarith [hksq]
    refine Tendsto.congr' hsimp.symm ?_
    have hnum : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.pi * (2 + 1 / (k : ℝ))))
        atTop (𝓝 (Real.sqrt (Real.pi * 2))) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 := ((h1.const_add 2).const_mul Real.pi).sqrt
      simpa using h2
    have hden : Tendsto (fun k : ℕ ↦ 8 * Real.sqrt (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact hnum.div_atTop hden
  have ht2 : Tendsto (fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) * ((4 * k).choose (2 * k) : ℝ) / (2 * (k : ℝ))) /
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))))
      atTop (𝓝 (1 / 4 : ℝ)) := by
    have hfac : Tendsto (fun k : ℕ ↦
        (1 / 4 : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) *
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ))) atTop (𝓝 (1 / 4 : ℝ)) := by
      have hratio : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / (2 * (k : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        have h1' : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (2 * (k : ℝ))) atTop (𝓝 1) := by
          simpa using h1.const_add 1
        refine h1'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        field_simp [hk_pos.ne']
      have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
          atTop (𝓝 1) := by
        have h := hratio.sqrt
        rw [Real.sqrt_one] at h
        refine h.congr fun k ↦ ?_
        push_cast; rfl
      simpa using ((hratio.const_mul (1 / 4 : ℝ)).mul hsq)
    have hprod := hfac.mul hst2k
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h4 : (4 : ℝ) ^ (2 * k + 1) = 4 * (4 : ℝ) ^ (2 * k) := by rw [pow_succ]; ring
    have hsq_split : Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
        Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / Real.sqrt (Real.pi * ((2 * k : ℕ) : ℝ)) := by
      rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ hpi_pos.ne']
    rw [h4, hsq_split]
    have h4ne : (4 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have hsq2k : Real.sqrt (Real.pi * ((2 * k : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2k1 : Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hk_pos.ne', h4ne, hsq2k, hsq2k1]
  have ht3 : Tendsto (fun k : ℕ ↦
      (((k : ℝ) + 1 + (k : ℝ) * ((4 * k + 2).choose 2 : ℝ)) / (k : ℝ)) /
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 3) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 4)
    refine squeeze_zero' ?_ ?_ (by simpa using hpow.const_mul 100)
    · filter_upwards with k; positivity
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hch : ((4 * k + 2).choose 2 : ℝ) = (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ (4 * k + 2) * (4 * k + 2 - 1) :=
          dvd_mul_of_dvd_left ⟨2 * k + 1, by omega⟩ _
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, show 4 * k + 2 - 1 = 4 * k + 1 by omega]
        push_cast; ring
      have hnum_le : ((k : ℝ) + 1 + (k : ℝ) * ((4 * k + 2).choose 2 : ℝ)) / (k : ℝ) ≤
          20 * (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ hk_pos, hch]
        nlinarith
      have hsq_le : Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) ≤ 5 * (k : ℝ) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        push_cast
        nlinarith
      have h4le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc
        (((k : ℝ) + 1 + (k : ℝ) * ((4 * k + 2).choose 2 : ℝ)) / (k : ℝ)) /
            ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)))
          = (((k : ℝ) + 1 + (k : ℝ) * ((4 * k + 2).choose 2 : ℝ)) / (k : ℝ)) *
              Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / (4 : ℝ) ^ (2 * k + 1) := by
            rw [div_div_eq_mul_div]
        _ ≤ (20 * (k : ℝ) ^ 2) * (5 * (k : ℝ)) / (4 : ℝ) ^ k := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul hnum_le hsq_le (Real.sqrt_nonneg _) (by positivity))
              (by positivity) h4le
        _ = 100 * ((k : ℝ) ^ 3 / (4 : ℝ) ^ k) := by ring
  have hcomb := (ht1.add ht2).sub ht3
  rw [zero_add, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hclosed := two_mul_weightedEvenBinomPartialSum_odd_critical hk
  have hclosedR : 2 * (weightedEvenBinomPartialSum (2 * k + 1) (k - 1) : ℝ) +
      2 * ((k : ℝ) + 1) + 2 * (k : ℝ) * ((4 * k + 2).choose 2 : ℝ) =
      (2 : ℝ) ^ (4 * k) + (2 * (k : ℝ) + 1) * ((4 * k).choose (2 * k) : ℝ) := by
    exact_mod_cast hclosed
  have hm_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  rw [chiLayered_eq_div_mul_sum, hm_cast]
  have hW : (weightedEvenBinomPartialSum (2 * k + 1) (k - 1) : ℝ) =
      ((2 : ℝ) ^ (4 * k) + (2 * (k : ℝ) + 1) * ((4 * k).choose (2 * k) : ℝ) -
        2 * ((k : ℝ) + 1) - 2 * (k : ℝ) * ((4 * k + 2).choose 2 : ℝ)) / 2 := by
    linarith
  rw [hW]
  have hden : (4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    positivity
  field_simp [hk_pos.ne', hden]
  ring

/-- **Asymptotic disproof of the odd-$n$, $m = m_c$ layered $\mathcal{O}$ claim**
(`main.tex:722, 826`): because
$\chi_t^{(layered)}(1, 2k+1, k-1) \sim \frac{1}{4} \frac{4^{2k+1}}{\sqrt{\pi(2k+1)}}$, it is
**not** $\mathcal{O}(\frac{1}{(2k+1)+1} \frac{4^{2k+1}}{\sqrt{\pi(2k+1)}})$. -/
theorem not_chiLayered_odd_critical_isBigO_claimed :
    ¬ ((fun k : ℕ ↦ chiLayered 1 (2 * k + 1) (k - 1)) =O[atTop]
      (fun k : ℕ ↦
        (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
          ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hlim := tendsto_chiLayered_odd_critical
  have hev : ∀ᶠ k : ℕ in atTop,
      (1 / 8 : ℝ) < chiLayered 1 (2 * k + 1) (k - 1) /
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  have hbig : ∀ᶠ k : ℕ in atTop, 8 * max C 0 < (((2 * k + 1 : ℕ) : ℝ) + 1) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (8 * max C 0)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    linarith
  obtain ⟨k, ⟨hkC, hklb⟩, hkbig⟩ := ((hC.and hev).and hbig).exists
  have hden_pos : 0 < (4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) := by
    have : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    positivity
  have hchi_nn : 0 ≤ chiLayered 1 (2 * k + 1) (k - 1) := chiLayered_nonneg zero_le_one _ _
  have hrhs_nn : 0 ≤ (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
      ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) := by positivity
  rw [Real.norm_of_nonneg hchi_nn, Real.norm_of_nonneg hrhs_nn] at hkC
  have h1 : (1 / 8 : ℝ) * ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) <
      chiLayered 1 (2 * k + 1) (k - 1) :=
    (lt_div_iff₀ hden_pos).mp hklb
  have h2 : chiLayered 1 (2 * k + 1) (k - 1) ≤
      (max C 0 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
        ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) := by
    calc
      chiLayered 1 (2 * k + 1) (k - 1)
        ≤ C * ((1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
            ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)))) := hkC
      _ ≤ max C 0 * ((1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
            ((4 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_nn
      _ = _ := by ring
  have h3 : (1 / 8 : ℝ) < max C 0 / (((2 * k + 1 : ℕ) : ℝ) + 1) :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2) hden_pos.le
  rw [lt_div_iff₀ (by positivity)] at h3
  linarith

/-! ### Appendix A.2: Full $m = n - 2$ layered regime (`main.tex:722, 826`) -/

/-- Exact closed form for `weightedEvenBinomPartialSum n (n - 2)` ($n \ge 3$):
$$\sum_{s=1}^{n-2} s \binom{2n}{2n - 2s} + n + (n - 1) \binom{2n}{2} = n \cdot 2^{2n - 2}.$$ -/
theorem weightedEvenBinomPartialSum_full {n : ℕ} (hn : 3 ≤ n) :
    weightedEvenBinomPartialSum n (n - 2) + n + (n - 1) * (2 * n).choose 2 =
      n * 2 ^ (2 * n - 2) := by
  have hfull : ∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s) = n * 2 ^ (2 * n - 2) := by
    have hsym : ∑ s ∈ Finset.range (n + 1), (n - s) * (2 * n).choose (2 * s) =
        ∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s) := by
      refine Finset.sum_bij (fun s _ ↦ n - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_range] at hs₁ hs₂; omega
      · intro s hs; simp only [Finset.mem_range] at hs
        exact ⟨n - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs; simp only [Finset.mem_range] at hs
        have hch : (2 * n).choose (2 * (n - s)) = (2 * n).choose (2 * s) := by
          rw [show 2 * (n - s) = 2 * n - 2 * s by omega]
          exact Nat.choose_symm (by omega)
        rw [hch]
    have hadd : 2 * ∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s) =
        n * ∑ s ∈ Finset.range (n + 1), (2 * n).choose (2 * s) := by
      calc
        2 * ∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s)
          = (∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s)) +
              (∑ s ∈ Finset.range (n + 1), (n - s) * (2 * n).choose (2 * s)) := by
            rw [hsym, two_mul]
        _ = ∑ s ∈ Finset.range (n + 1), (s + (n - s)) * (2 * n).choose (2 * s) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ s ∈ Finset.range (n + 1), n * (2 * n).choose (2 * s) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            rw [Nat.add_sub_of_le hs']
        _ = n * ∑ s ∈ Finset.range (n + 1), (2 * n).choose (2 * s) := by
            rw [← Finset.mul_sum]
    have heven_tot : ∑ s ∈ Finset.range (n + 1), (2 * n).choose (2 * s) = 2 ^ (2 * n - 1) := by
      have h1 := sum_even_choose_eq_sum_choose_pred (by omega : 1 ≤ n) n
      rw [h1, show 2 * n + 1 = (2 * n - 1) + 2 by omega, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (by omega), add_zero]
      exact Nat.sum_range_choose (2 * n - 1)
    rw [heven_tot] at hadd
    have hpow : 2 ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow] at hadd
    linarith
  have hsym_w : weightedEvenBinomPartialSum n (n - 2) =
      ∑ s ∈ Finset.Icc 1 (n - 2), s * (2 * n).choose (2 * s) := by
    rw [weightedEvenBinomPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    congr 1
    rw [show 2 * (n - 2) + 4 - 2 * s = 2 * n - 2 * s by omega]
    exact Nat.choose_symm (by omega)
  have hsplit : ∑ s ∈ Finset.range (n + 1), s * (2 * n).choose (2 * s) =
      (∑ s ∈ Finset.Icc 1 (n - 2), s * (2 * n).choose (2 * s)) +
        (n - 1) * (2 * n).choose (2 * (n - 1)) + n * (2 * n).choose (2 * n) := by
    have h1 : Finset.range (n + 1) =
        insert n (insert (n - 1) (insert 0 (Finset.Icc 1 (n - 2)))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp)]
    simp only [zero_mul, zero_add]
    ring
  have hch_n1 : (2 * n).choose (2 * (n - 1)) = (2 * n).choose 2 := by
    rw [show 2 * (n - 1) = 2 * n - 2 by omega]
    exact Nat.choose_symm (by omega)
  rw [hsplit, hch_n1, Nat.choose_self, mul_one, ← hsym_w] at hfull
  linarith

/-- Sharp asymptotic of the layered bound at $m = n - 2$:
$$\frac{\chi_t^{(layered)}(1, n, n - 2)}{4^n} \longrightarrow \frac{1}{4}.$$ -/
theorem tendsto_chiLayered_full :
    Tendsto (fun n : ℕ ↦ chiLayered 1 n (n - 2) / (4 : ℝ) ^ n) atTop (𝓝 (1 / 4 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)))
      atTop (𝓝 (1 / 4 : ℝ)) := by
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv' : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
        simpa using hinv.const_add 1
      refine hinv'.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hne]; ring
    simpa using hratio.const_mul (1 / 4 : ℝ)
  have h2 : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / ((n : ℝ) - 1) + ((2 * n).choose 2 : ℝ)) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 4)
    refine squeeze_zero' ?_ ?_ (by simpa using hpoly.const_mul 4)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hch : ((2 * n).choose 2 : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ 2 * n * (2 * n - 1) := dvd_mul_of_dvd_left ⟨n, rfl⟩ _
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ 2 * n)]
        push_cast; ring
      have hdiv_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hnum_le : (n : ℝ) / ((n : ℝ) - 1) + ((2 * n).choose 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        rw [hch]; nlinarith
      calc
        ((n : ℝ) / ((n : ℝ) - 1) + ((2 * n).choose 2 : ℝ)) / (4 : ℝ) ^ n
          ≤ (4 * (n : ℝ) ^ 2) / (4 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 4 * ((n : ℝ) ^ 2 / (4 : ℝ) ^ n) := by ring
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hclosed := weightedEvenBinomPartialSum_full hn
  have hclosedR : (weightedEvenBinomPartialSum n (n - 2) : ℝ) + (n : ℝ) +
      ((n : ℝ) - 1) * ((2 * n).choose 2 : ℝ) = (n : ℝ) * (2 : ℝ) ^ (2 * n - 2) := by
    have h := (show ((weightedEvenBinomPartialSum n (n - 2) + n +
        (n - 1) * (2 * n).choose 2 : ℕ) : ℝ) = ((n * 2 ^ (2 * n - 2) : ℕ) : ℝ) by
      exact_mod_cast hclosed)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
    exact h
  have hpow : (2 : ℝ) ^ (2 * n - 2) = (4 : ℝ) ^ n / 4 := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h4, show 2 * n = (2 * n - 2) + 2 by omega, pow_add]
    norm_num
  have hne1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_cast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  rw [chiLayered_eq_div_mul_sum, hm_cast]
  rw [hpow] at hclosedR
  have hW : (weightedEvenBinomPartialSum n (n - 2) : ℝ) =
      (n : ℝ) * ((4 : ℝ) ^ n / 4) - (n : ℝ) - ((n : ℝ) - 1) * ((2 * n).choose 2 : ℝ) := by
    linarith
  rw [hW]
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne1, h4ne]
  ring

/-- **Asymptotic disproof of the $m = n - 2$ layered $\mathcal{O}$ claim** (`main.tex:722, 826`):
because $\chi_t^{(layered)}(1, n, n - 2) \sim \frac{1}{4} 4^n$, it is **not**
$\mathcal{O}(4^n / \sqrt{\pi n})$. -/
theorem not_chiLayered_full_isBigO_claimed :
    ¬ ((fun n : ℕ ↦ chiLayered 1 n (n - 2)) =O[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hlim := tendsto_chiLayered_full
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 8 : ℝ) < chiLayered 1 n (n - 2) / (4 : ℝ) ^ n :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  have hbig : ∀ᶠ n : ℕ in atTop, 8 * max C 0 < Real.sqrt (Real.pi * (n : ℝ)) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop)
    exact hsq.eventually (eventually_gt_atTop _)
  obtain ⟨n, ⟨hn1, hnC⟩, ⟨hnlb, hnbig⟩⟩ :=
    (((eventually_ge_atTop 1).and hC).and (hev.and hbig)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (Real.pi * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hchi_nn : 0 ≤ chiLayered 1 n (n - 2) := chiLayered_nonneg zero_le_one _ _
  have hrhs_nn : 0 ≤ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hchi_nn, Real.norm_of_nonneg hrhs_nn] at hnC
  have h1 : (1 / 8 : ℝ) * (4 : ℝ) ^ n < chiLayered 1 n (n - 2) := (lt_div_iff₀ h4pos).mp hnlb
  have h2 : chiLayered 1 n (n - 2) ≤ (max C 0 / Real.sqrt (Real.pi * (n : ℝ))) * (4 : ℝ) ^ n := by
    calc
      chiLayered 1 n (n - 2)
        ≤ C * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) := hnC
      _ ≤ max C 0 * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_nn
      _ = _ := by ring
  have h3 : (1 / 8 : ℝ) < max C 0 / Real.sqrt (Real.pi * (n : ℝ)) :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2) h4pos.le
  rw [lt_div_iff₀ hsq_pos] at h3
  linarith

/-! ### Counterexample witness for Pauli transfer normalization (`main.tex:240, 515`) -/

/-- Counterexample witness for `main.tex:240, 515`: omitting the $2^{-n}$ normalization factor in
$R_{p,q} = \mathrm{Tr}(U^\dagger \sigma_p U \sigma_q)$ fails orthogonality already for $n = 1$ and
$U = I$ (where the unnormalized transfer matrix equals $2 I_4 \notin O(4)$). -/
theorem not_unnormalized_pauliTransfer_orthogonal :
    let Rraw : Matrix (Fin 1 → PauliLabel) (Fin 1 → PauliLabel) ℝ :=
      Matrix.of fun p q ↦ ((1 : QubitMat 1)ᴴ * pauliString 1 p * 1 * pauliString 1 q).trace.re
    Rraw ∉ Matrix.orthogonalGroup (Fin 1 → PauliLabel) ℝ := by
  intro Rraw hmem
  have hmul := (Matrix.mem_orthogonalGroup_iff _ _).mp hmem
  let p0 : Fin 1 → PauliLabel := fun _ ↦ .I
  have h00 := congr_fun (congr_fun hmul p0) p0
  have hRraw : ∀ q : Fin 1 → PauliLabel, Rraw p0 q = if q = p0 then 2 else 0 := by
    intro q
    simp only [Rraw, Matrix.of_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have htr := trace_pauliString_mul 1 p0 q
    rw [htr]
    by_cases hqp : q = p0
    · subst hqp
      simp
    · have hpq : p0 ≠ q := Ne.symm hqp
      simp [hqp, hpq]
  have hsum : (Rraw * Rrawᵀ) p0 p0 = 4 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hRraw]
    rw [Finset.sum_eq_single p0]
    · norm_num
    · intro q _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ p0)).elim
  rw [hsum, Matrix.one_apply_eq] at h00
  norm_num at h00

/-! ### Joint non-vacuity witnesses on concrete non-degenerate intended-domain objects -/

/-- Joint non-vacuity witness for **Theorems 1 and 2** (`gaussianUnitary_conj_majorana`,
`gaussianUnitary_conj_monomial`, `compoundMatrix_mem_specialOrthogonalGroup`): on $n = 2$ qubits,
the concrete nonzero skew-symmetric generator $\alpha \in \mathfrak{so}(4)$ with
$\alpha_{0,1} = \pi/8, \alpha_{1,0} = -\pi/8$ produces a nontrivial rotation
$R = \exp(4\alpha) \in SO(4)$ ($R \neq 1$), a unitary $U(\alpha) \in U(4)$ rotating
$c_0 \mapsto c_1 \neq c_0$, and a special orthogonal $2$-compound matrix in $SO(6)$. -/
theorem nonvacuity_gaussian_theorem1_theorem2 :
    ∃ α : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      α ≠ 0 ∧ αᵀ = -α ∧
      NormedSpace.exp ((4 : ℝ) • α) ∈ Matrix.specialOrthogonalGroup (Fin (2 * 2)) ℝ ∧
      NormedSpace.exp ((4 : ℝ) • α) ≠ 1 ∧
      gaussianUnitary 2 α ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
      (gaussianUnitary 2 α)ᴴ * majoranaOp 2 0 * gaussianUnitary 2 α = majoranaOp 2 1 ∧
      majoranaOp 2 1 ≠ majoranaOp 2 0 ∧
      compoundMatrix 2 2 (NormedSpace.exp ((4 : ℝ) • α)) ∈
        Matrix.specialOrthogonalGroup (Fin ((2 * 2).choose 2)) ℝ := by
  let E : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let P : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  let α : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := (Real.pi / 8) • E
  have hE_skew : Eᵀ = -E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hα_skew : αᵀ = -α := by
    simp only [α, Matrix.transpose_smul, hE_skew, smul_neg]
  have hα_ne : α ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp only [α, E, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul,
      and_self, ↓reduceIte, mul_one] at h01
    linarith [Real.pi_pos]
  let f (t : ℝ) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
    (1 - P) + Real.cos t • P + Real.sin t • E
  have hsum4 : ∀ g : Fin (2 * 2) → ℝ, ∑ x : Fin (2 * 2), g x = g 0 + g 1 + g 2 + g 3 := by
    intro g
    rw [show (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} by decide]
    simp [add_assoc]
  have hf_mul_neg : ∀ t : ℝ, f (-t) * f t = 1 := by
    intro t
    ext i j
    have htrig : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      simpa [pow_two] using Real.cos_sq_add_sin_sq t
    fin_cases i <;> fin_cases j <;>
      simp only [f, P, E, Matrix.mul_apply, hsum4, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Real.cos_neg,
        Real.sin_neg] <;>
      norm_num <;>
      linarith [htrig]
  have hf_neg_entry_deriv : ∀ (t : ℝ) (i j : Fin (2 * 2)),
      HasDerivAt (fun s ↦ f (-s) i j) (-(f (-t) * E) i j) t := by
    intro t i j
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (-s)) (-Real.sin t) t := by
      simpa [Real.cos_neg] using Real.hasDerivAt_cos t
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (-s)) (-Real.cos t) t := by
      simpa [Real.sin_neg] using (Real.hasDerivAt_sin t).fun_neg
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - P) i j + Real.cos (-s) * P i j +
        Real.sin (-s) * E i j) ((-Real.sin t) * P i j + (-Real.cos t) * E i j) t := by
      have ha := (hasDerivAt_const t ((1 - P) i j)).fun_add (hc.mul_const (P i j))
      have hb := ha.fun_add (hs.mul_const (E i j))
      simpa using hb
    have hval : (-(f (-t) * E) i j) = (-Real.sin t) * P i j + (-Real.cos t) * E i j := by
      fin_cases i <;> fin_cases j <;>
        simp [f, P, E, Matrix.mul_apply, hsum4, Real.cos_neg, Real.sin_neg]
    rw [hval]
    exact h1
  have hexp_E : ∀ t : ℝ, NormedSpace.exp (t • E) = f t := by
    intro t
    have hprod_const : f (-t) * NormedSpace.exp (t • E) = 1 := by
      ext i j
      let g : ℝ → ℝ := fun s ↦ (f (-s) * NormedSpace.exp (s • E)) i j
      have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
        have hsum : HasDerivAt (fun u : ℝ ↦ ∑ k : Fin (2 * 2),
            f (-u) i k * NormedSpace.exp (u • E) k j)
            (∑ k : Fin (2 * 2),
              ((-(f (-s) * E) i k) * NormedSpace.exp (s • E) k j +
                f (-s) i k * ((E * NormedSpace.exp (s • E)) k j))) s := by
          refine HasDerivAt.fun_sum fun k _ ↦ ?_
          have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • E) k j)
              ((E * NormedSpace.exp (s • E)) k j) s := by
            rw [matrix_mul_exp_smul_comm E s]
            exact hasDerivAt_matrix_exp_smul E s k j
          exact (hf_neg_entry_deriv s i k).mul h2
        have hzero : ∑ k : Fin (2 * 2),
            ((-(f (-s) * E) i k) * NormedSpace.exp (s • E) k j +
              f (-s) i k * ((E * NormedSpace.exp (s • E)) k j)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hL : ∑ k : Fin (2 * 2), (-(f (-s) * E) i k) * NormedSpace.exp (s • E) k j =
              -((f (-s) * E * NormedSpace.exp (s • E)) i j) := by
            simp only [neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply]
          have hR : ∑ k : Fin (2 * 2), f (-s) i k * ((E * NormedSpace.exp (s • E)) k j) =
              (f (-s) * (E * NormedSpace.exp (s • E))) i j := by
            simp only [Matrix.mul_apply]
          rw [hL, hR, Matrix.mul_assoc, neg_add_cancel]
        rw [hzero] at hsum
        exact hsum
      have hconst : g t = g 0 :=
        is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
          (fun s ↦ (hg_deriv s).deriv) t 0
      have hg0 : g 0 = (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) i j := by
        simp [g, f]
      exact hconst.trans hg0
    have hft_inv : f t * f (-t) = 1 := by simpa [neg_neg] using hf_mul_neg (-t)
    calc
      NormedSpace.exp (t • E) = (f t * f (-t)) * NormedSpace.exp (t • E) := by
        rw [hft_inv, one_mul]
      _ = f t * (f (-t) * NormedSpace.exp (t • E)) := by rw [Matrix.mul_assoc]
      _ = f t := by rw [hprod_const, mul_one]
  have h4α : (4 : ℝ) • α = (Real.pi / 2) • E := by
    simp only [α, smul_smul]; congr 1; ring
  have hR_eq : NormedSpace.exp ((4 : ℝ) • α) = (1 - P) + E := by
    rw [h4α, hexp_E]
    simp [f, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hthm1 := gaussianUnitary_conj_majorana 2 hα_skew
  have hR_so : NormedSpace.exp ((4 : ℝ) • α) ∈ Matrix.specialOrthogonalGroup (Fin (2 * 2)) ℝ :=
    hthm1.1
  have hR_ne1 : NormedSpace.exp ((4 : ℝ) • α) ≠ 1 := by
    intro h1
    have h01 := congr_fun (congr_fun h1 0) 1
    rw [hR_eq] at h01
    simp [P, E] at h01
  have hconj : (gaussianUnitary 2 α)ᴴ * majoranaOp 2 0 * gaussianUnitary 2 α = majoranaOp 2 1 := by
    rw [hthm1.2 0, hR_eq, show (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} by decide]
    simp [P, E]
  have hc10 : majoranaOp 2 1 ≠ majoranaOp 2 0 := by
    intro heq
    have hanti := majoranaOp_anticomm 2 0 1
    have hne : (0 : Fin (2 * 2)) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, heq, majoranaOp_mul_self] at hanti
    have h00 := congr_fun (congr_fun hanti (fun _ ↦ false)) (fun _ ↦ false)
    simp at h00
  refine ⟨α, hα_ne, hα_skew, hR_so, hR_ne1, gaussianUnitary_mem_unitaryGroup 2 hα_skew,
    hconj, hc10, compoundMatrix_mem_specialOrthogonalGroup 2 2 hR_so⟩

/-- Joint non-vacuity witness for **Section 3 & Theorem 7** (`MatchgateZZCircuit`,
`pauliRank_matchgateZZ_lt_geomBound`, `chiGeneral_lt_bound`, `chiLayered_lt_bound`):
on $n = 6$ qubits with $m = 1 < m_c(6) = 2$ non-matchgate $ZZ$ rotation $U_{ZZ}(\pi/4)$ on
qubits $(0, 1)$, all circuit, unitarity, Pauli-rank, and Theorem 7 polynomial-bound hypotheses
and conclusions are jointly inhabited on a concrete non-degenerate circuit. -/
theorem nonvacuity_matchgateZZ_circuit :
    ∃ C : MatchgateZZCircuit 6 1,
      1 < criticalM 6 ∧
      C.qubitA 0 ≠ C.qubitB 0 ∧
      C.theta 0 ≠ 0 ∧
      C.unitary ∈ Matrix.unitaryGroup (Fin 6 → Bool) ℂ ∧
      (pauliRank 6 (C.unitaryᴴ * qubitZ 6 0 * C.unitary) : ℝ) <
        ((2 * 6).choose (2 * 1 + 2) : ℝ) / (1 - geomRatio 6 1) ∧
      chiGeneral 10 6 1 <
        10 * ((2 * 6).choose (2 * 1 + 2) : ℝ) / (1 - geomRatio 6 1) ∧
      chiLayered 10 6 1 <
        10 / ((1 : ℝ) + 1) * ((2 * 6).choose (2 * 1 + 2) : ℝ) / (1 - geomRatio 6 1) ^ 2 := by
  let C : MatchgateZZCircuit 6 1 :=
    { alpha := fun _ ↦ 0
      skew := fun _ ↦ by simp
      qubitA := fun _ ↦ 0
      qubitB := fun _ ↦ 1
      theta := fun _ ↦ Real.pi / 4 }
  have hmc : 1 < criticalM 6 := by rw [criticalM_eq_div_sub_one]; decide
  have hm_half : 1 + 1 ≤ 6 / 2 := by decide
  have htheta : C.theta 0 ≠ 0 := by
    change Real.pi / 4 ≠ 0
    positivity
  refine ⟨C, hmc, by decide, htheta, C.unitary_mem_unitaryGroup,
    pauliRank_matchgateZZ_lt_geomBound (by decide) (le_of_lt hmc) C 0,
    chiGeneral_lt_bound (by norm_num : (0 : ℝ) < 10) hm_half,
    by simpa using chiLayered_lt_bound (by norm_num : (0 : ℝ) < 10) hm_half⟩

end Papers.arxiv_2302_02654
