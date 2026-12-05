module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11461.Preliminaries

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adversarial Two-Point Example (Example 2.2)

This module formalizes Example 2.2 and the counterexample $\mathrm{SAM} \not\le_{\mathcal{I}}
\mathrm{RND}$ from Section 2 of Puck te Rietmole and Marc Uetz, *Sequencing Stochastic Jobs with
a Single Sample* (`arXiv:2308.11461v1`), inside `namespace Papers.«arxiv-2308.11461»` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».wouterInstance`: the genuine $n$-job stochastic scheduling instance
  with unit weights $w_j = 1$, $n - 1$ deterministic $\varepsilon$-jobs, and one two-point job
  taking value $0$ with probability $1 - 1/M$ and $M^2$ with probability $1/M$.
* `Papers.«arxiv-2308.11461».optCost_wouterInstance`,
  `Papers.«arxiv-2308.11461».maxCost_wouterInstance`,
  `Papers.«arxiv-2308.11461».offlineOptCost_wouterInstance`: exact closed-form expressions for
  $L_I$, $H_I$, and the offline optimum $\mathbb{E}_{p \sim P}[\mathrm{WSPT}(p)]$.
* `Papers.«arxiv-2308.11461».cost_wouterInstance_SAM`,
  `Papers.«arxiv-2308.11461».cost_wouterInstance_SAM_sub_offlineOptCost`,
  `Papers.«arxiv-2308.11461».cost_wouterInstance_RND`,
  `Papers.«arxiv-2308.11461».cost_wouterInstance_SAM_sub_RND`: exact expected costs and regrets
  $(n - 1)(M - 1)$ over $\mathrm{WSPT}(p)$ and $\frac{(n - 1)(M - 2)}{2M}(M - \varepsilon)$ over
  $\mathrm{RND}$.
* `Papers.«arxiv-2308.11461».cost_wouterInstance_RND_lt_SAM`,
  `Papers.«arxiv-2308.11461».tendsto_cost_wouterInstance_SAM_nhdsWithin_zero`,
  `Papers.«arxiv-2308.11461».not_algLe_univ_SAM_RND`: asymptotic limit $nM - (n - 1)$ as
  $\varepsilon \to 0^+$ and proof that $\neg (\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND})$ over
  all instances.

## Source correspondence

* Section 2, Example 2.2 (`OneSample.tex`, `\label{ex:wouter_example}`, lines 167–218):
  adversarial two-point instance, regret over $\mathrm{WSPT}(p)$ and $\mathrm{RND}$, and failure
  of $\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2308_11461

/-- Genuine $n$-job adversarial stochastic instance `wouterInstance` (Example 2.2): unit weights
$w_j = 1$, $n - 1$ jobs with deterministic size $\varepsilon > 0$, and job $n - 1$ taking value
$0$ with probability $1 - 1/M$ and $M^2$ with probability $1/M$. -/
noncomputable def wouterInstance (n : ℕ) (_hn : 2 ≤ n) (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) :
    Instance n where
  w _ := 1
  P j := if (j : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2)
  w_pos _ := zero_lt_one
  isProb j := by
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_twoPointMeasure (by positivity)
        ((div_le_one (by linarith)).mpr hM.le) 0 (M ^ 2)
  P_nonneg j := by
    split_ifs
    · have hnot : ε ∉ Set.Iio (0 : ℝ) := not_lt.mpr hε.le
      rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem hnot]
    · have h0 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := not_lt.mpr le_rfl
      have hM2 : M ^ 2 ∉ Set.Iio (0 : ℝ) := not_lt.mpr (sq_nonneg M)
      rw [twoPointMeasure_apply, Measure.dirac_apply' _ measurableSet_Iio,
        Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem h0,
        Set.indicator_of_notMem hM2, mul_zero, mul_zero, add_zero]
  mean_integrable j := by
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_twoPointMeasure (1 / M) 0 (M ^ 2) id
  mean_pos j := by
    split_ifs
    · rw [integral_dirac]; exact hε
    · rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
      have hval : (1 - 1 / M) * 0 + 1 / M * M ^ 2 = M := by
        have hM0 : M ≠ 0 := by linarith
        field_simp; ring
      rw [hval]
      linarith

@[simp]
theorem wouterInstance_w (n : ℕ) (hn : 2 ≤ n) (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) (j : Fin n) :
    (wouterInstance n hn M ε hM hε).w j = 1 := by
  rfl

theorem expectedProcTime_wouterInstance_lt {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) {j : Fin n} (hj : (j : ℕ) < n - 1) :
    (wouterInstance n hn M ε hM hε).expectedProcTime j = ε := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂(if (j : ℕ) < n - 1 then Measure.dirac ε
    else twoPointMeasure (1 / M) 0 (M ^ 2)) = ε
  rw [ite_eq_left hj, integral_dirac]

theorem expectedProcTime_wouterInstance_last {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) :
    (wouterInstance n hn M ε hM hε).expectedProcTime ⟨n - 1, by omega⟩ = M := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂(if ((⟨n - 1, by omega⟩ : Fin n) : ℕ) < n - 1 then Measure.dirac ε
    else twoPointMeasure (1 / M) 0 (M ^ 2)) = M
  rw [ite_eq_right (by simp),
    integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

private theorem sum_fin_pred_sub_lt {n : ℕ} (hn : 2 ≤ n) :
    (∑ j : Fin n, if (j : ℕ) < n - 1 then ((n - 2 - (j : ℕ) : ℕ) : ℝ) else 0) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  have hnat : (∑ j : Fin n, if (j : ℕ) < n - 1 then n - 2 - (j : ℕ) else 0) =
      (n - 1) * (n - 2) / 2 := by
    have h1 : (∑ j : Fin n, if (j : ℕ) < n - 1 then n - 2 - (j : ℕ) else 0) =
        ∑ k ∈ Finset.range (n - 1), (n - 2 - k) := by
      change (∑ j : Fin n, (fun k : ℕ ↦ if k < n - 1 then n - 2 - k else 0) (j : ℕ)) = _
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < n - 1 then n - 2 - k else 0) n,
        ← Finset.sum_filter]
      have hfilt : (Finset.range n).filter (fun j ↦ j < n - 1) = Finset.range (n - 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    have h2 : ∑ k ∈ Finset.range (n - 1), (n - 2 - k) = ∑ k ∈ Finset.range (n - 1), k := by
      rw [← Finset.sum_range_reflect (fun k ↦ k) (n - 1)]
      exact Finset.sum_congr rfl fun k hk ↦ by have := Finset.mem_range.mp hk; omega
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [h1, h2, Finset.sum_range_id, hsub]
  have heven : 2 ∣ (n - 1) * (n - 2) := by
    simpa [Nat.sub_sub] using (Nat.even_mul_pred_self (n - 1)).two_dvd
  have hcast : (∑ j : Fin n,
      if (j : ℕ) < n - 1 then ((n - 2 - (j : ℕ) : ℕ) : ℝ) else 0) =
      ((∑ j : Fin n, if (j : ℕ) < n - 1 then n - 2 - (j : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hmul := Nat.mul_div_cancel' heven
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, h2cast]
  have h2 : (2 : ℝ) * (∑ j : Fin n,
      if (j : ℕ) < n - 1 then ((n - 2 - (j : ℕ) : ℕ) : ℝ) else 0) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    rw [hcast, hnat]
    calc
      (2 : ℝ) * (((n - 1) * (n - 2) / 2 : ℕ) : ℝ) =
          ((2 * ((n - 1) * (n - 2) / 2) : ℕ) : ℝ) := by push_cast; rfl
      _ = (((n - 1) * (n - 2) : ℕ) : ℝ) := by rw [hmul]
      _ = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by rw [Nat.cast_mul, hn1, hn2]
  linarith

private theorem sum_diag_add_upperTri_wouter {n : ℕ} (hn : 2 ≤ n) (a ε : ℝ) :
    scheduleCost (fun _ : Fin n ↦ 1) (fun j : Fin n ↦ if (j : ℕ) < n - 1 then ε else a) 1 =
      a + ((n : ℝ) - 1) * ε + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
  let p : Fin n → ℝ := fun j ↦ if (j : ℕ) < n - 1 then ε else a
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  change scheduleCost (fun _ ↦ 1) p 1 = _
  rw [scheduleCost_one]
  have hdiag : (∑ j : Fin n, (1 : ℝ) * p j) = a + ((n : ℝ) - 1) * ε := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj₀ : p j₀ = a := by simp [p, j₀]
    have herase : ∑ j ∈ Finset.univ.erase j₀, (1 : ℝ) * p j = ((n : ℝ) - 1) * ε := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, (1 : ℝ) * p j =
          ∑ _ ∈ Finset.univ.erase j₀, ε := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : (j : ℕ) < n - 1 := by
          have : (j : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          omega
        simp [p, hlt]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [one_mul, hj₀, herase]
  have htri : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), (1 : ℝ) * p j) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
    have hterm : ∀ j : Fin n,
        (∑ k ∈ Finset.univ.filter (fun k ↦ j < k), (1 : ℝ) * p j) =
          if (j : ℕ) < n - 1 then (1 : ℝ) * ε + ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε else 0 :=
      fun j ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun k : Fin n ↦ j < k)).card = n - 1 - (j : ℕ) := by
          have hset : Finset.univ.filter (fun k : Fin n ↦ j < k) = Finset.Ioi j := by ext k; simp
          rw [hset, Fin.card_Ioi]
        rw [hcard]
        by_cases hj : (j : ℕ) < n - 1
        · rw [ite_eq_left hj]
          have hsplit : n - 1 - (j : ℕ) = 1 + (n - 2 - (j : ℕ)) := by omega
          simp [p, hj, hsplit, add_mul]
        · rw [ite_eq_right hj]
          have h0 : n - 1 - (j : ℕ) = 0 := by omega
          simp [h0]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_add_distrib, Finset.sum_const_zero, add_zero]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1)).card = n - 1 := by
      have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = Finset.Iio j₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, j₀,
          Fin.lt_def]
      rw [hset, Fin.card_Iio]
    have h1 : (∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), (1 : ℝ) * ε) =
        ((n : ℝ) - 1) * ε := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, one_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * ε := by
      rw [Finset.sum_filter]
      simp_rw [← ite_zero_mul, ← Finset.sum_mul, sum_fin_pred_sub_lt hn]
    rw [h1, h2]; ring
  rw [hdiag, htri]

private theorem sum_diag_add_upperTri_wouter_rev {n : ℕ} (hn : 2 ≤ n) (a ε : ℝ) :
    scheduleCost (fun _ : Fin n ↦ 1) (fun j : Fin n ↦ if (j : ℕ) < n - 1 then ε else a)
        Fin.revPerm =
      (n : ℝ) * a + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
  let p : Fin n → ℝ := fun j ↦ if (j : ℕ) < n - 1 then ε else a
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have h1 := sum_diag_add_upperTri_wouter hn a ε
  have hdiff : scheduleCost (fun _ ↦ 1) p Fin.revPerm - scheduleCost (fun _ ↦ 1) p 1 =
      ((n : ℝ) - 1) * (a - ε) := by
    rw [scheduleCost_revPerm, scheduleCost_one, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, one_mul]
    have hsplit : ∀ j : Fin n,
        (∑ k ∈ Finset.univ.filter (fun k ↦ j < k), (p k - p j)) =
          if (j : ℕ) < n - 1 then a - ε else 0 := fun j ↦ by
      by_cases hj : (j : ℕ) < n - 1
      · rw [ite_eq_left hj]
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun k : Fin n ↦ j < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀, Fin.lt_def]; exact hj
        rw [← Finset.add_sum_erase _ _ hj₀_mem]
        have hpj : p j = ε := by simp [p, hj]
        have hpj₀ : p j₀ = a := by simp [p, j₀]
        have hzero : ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀,
            (p k - p j) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hlt : (k : ℕ) < n - 1 := by
            have : (k : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
            omega
          simp [p, hlt, hpj]
        rw [hzero, add_zero, hpj₀, hpj]
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        simp only [Fin.lt_def] at hjk
        omega
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1)).card = n - 1 := by
      have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = Finset.Iio j₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, j₀,
          Fin.lt_def]
      rw [hset, Fin.card_Iio]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  change scheduleCost (fun _ ↦ 1) p Fin.revPerm = _
  linarith

private theorem antitone_wouterInstance {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    Antitone (fun j ↦
      (wouterInstance n hn M ε hM hε).w j /
        (wouterInstance n hn M ε hM hε).expectedProcTime j) := by
  intro a b hab
  dsimp only
  simp only [Fin.le_def] at hab
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  by_cases ha : (a : ℕ) < n - 1 <;> by_cases hb : (b : ℕ) < n - 1
  · rw [wouterInstance_w, wouterInstance_w,
      expectedProcTime_wouterInstance_lt hn hM hε ha,
      expectedProcTime_wouterInstance_lt hn hM hε hb]
  · have hb_eq : b = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hb_eq, wouterInstance_w, wouterInstance_w,
      expectedProcTime_wouterInstance_lt hn hM hε ha,
      expectedProcTime_wouterInstance_last hn hM hε]
    exact one_div_le_one_div_of_le hε hεM.le
  · omega
  · have hab_eq : a = b := Fin.ext (by omega)
    rw [hab_eq]

private theorem wouterInstance_expectedProcTime_eq {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) :
    (wouterInstance n hn M ε hM hε).expectedProcTime =
      fun j : Fin n ↦ if (j : ℕ) < n - 1 then ε else M := by
  ext j
  have hj_lt := j.isLt
  by_cases hj : (j : ℕ) < n - 1
  · rw [ite_eq_left hj]; exact expectedProcTime_wouterInstance_lt hn hM hε hj
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj_eq, ite_eq_right (by simp), expectedProcTime_wouterInstance_last hn hM hε]

/-- Exact optimal WSEPT expected cost $L_I$ in Example 2.2 for $0 < \varepsilon < M$. -/
theorem optCost_wouterInstance {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    optCost (wouterInstance n hn M ε hM hε) =
      M + ((n : ℝ) + 2) * ((n : ℝ) - 1) / 2 * ε := by
  let I := wouterInstance n hn M ε hM hε
  rw [optCost_def, wsptCost_eq_scheduleCost_one_of_antitone_ratio I.w_pos I.expectedProcTime_pos
    (antitone_wouterInstance hn hM hε hεM)]
  have hw : I.w = fun _ : Fin n ↦ (1 : ℝ) := funext (wouterInstance_w n hn M ε hM hε)
  rw [hw, wouterInstance_expectedProcTime_eq hn hM hε, sum_diag_add_upperTri_wouter hn M ε]
  ring

/-- Exact worst-case expected cost $H_I$ in Example 2.2 for $0 < \varepsilon < M$. -/
theorem maxCost_wouterInstance {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    maxCost (wouterInstance n hn M ε hM hε) =
      (n : ℝ) * M + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
  let I := wouterInstance n hn M ε hM hε
  rw [maxCost_def, maxScheduleCost_eq_scheduleCost_revPerm_of_antitone_ratio
    I.w_pos I.expectedProcTime_pos (antitone_wouterInstance hn hM hε hεM)]
  have hw : I.w = fun _ : Fin n ↦ (1 : ℝ) := funext (wouterInstance_w n hn M ε hM hε)
  rw [hw, wouterInstance_expectedProcTime_eq hn hM hε, sum_diag_add_upperTri_wouter_rev hn M ε]

/-- Exact offline optimal expected cost $\mathbb{E}_{p \sim P}[\mathrm{WSPT}(p)]$ in Example 2.2
for $0 < \varepsilon < M^2$. -/
theorem offlineOptCost_wouterInstance {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM2 : ε < M ^ 2) :
    offlineOptCost (wouterInstance n hn M ε hM hε) =
      M + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε + ((n : ℝ) - 1) / M * ε := by
  let I := wouterInstance n hn M ε hM hε
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  let pZero : Fin n → ℝ := fun j ↦ if (j : ℕ) < n - 1 then ε else 0
  let pLarge : Fin n → ℝ := fun j ↦ if (j : ℕ) < n - 1 then ε else M ^ 2
  have := I.isProb
  have hpi : I.jointMeasure.map (Function.eval j₀) = I.P j₀ := by
    rw [Instance.jointMeasure_def]
    exact (MeasureTheory.measurePreserving_eval I.P j₀).map_eq
  have hcoords : ∀ j : Fin n, (j : ℕ) < n - 1 → ∀ᵐ p : Fin n → ℝ ∂I.jointMeasure, p j = ε := by
    intro j hj
    rw [ae_iff]
    change I.jointMeasure (Function.eval j ⁻¹' ({ε}ᶜ : Set ℝ)) = 0
    rw [Instance.jointMeasure_def]
    refine Measure.pi_eval_preimage_null (μ := I.P) (i := j) (s := ({ε}ᶜ : Set ℝ)) ?_
    change (if (j : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2))
      ({ε}ᶜ : Set ℝ) = 0
    rw [ite_eq_left hj, Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
    simp
  have hlast : ∀ᵐ p : Fin n → ℝ ∂I.jointMeasure, p j₀ = 0 ∨ p j₀ = M ^ 2 := by
    rw [ae_iff]
    change I.jointMeasure (Function.eval j₀ ⁻¹' ({0, M ^ 2} : Set ℝ)ᶜ) = 0
    rw [Instance.jointMeasure_def]
    refine Measure.pi_eval_preimage_null (μ := I.P) (i := j₀) (s := ({0, M ^ 2} : Set ℝ)ᶜ) ?_
    change (if (j₀ : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2))
      ({0, M ^ 2} : Set ℝ)ᶜ = 0
    rw [ite_eq_right (by simp [j₀]), twoPointMeasure_apply,
      Measure.dirac_apply' _ (MeasurableSet.compl (by measurability)),
      Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
    have h0 : (0 : ℝ) ∉ ({0, M ^ 2} : Set ℝ)ᶜ := by simp
    have hM2 : M ^ 2 ∉ ({0, M ^ 2} : Set ℝ)ᶜ := by simp
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem hM2, mul_zero, mul_zero, add_zero]
  have hall : ∀ᵐ p : Fin n → ℝ ∂I.jointMeasure, ∀ j : Fin n, (j : ℕ) < n - 1 → p j = ε :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hj : (j : ℕ) < n - 1
      · filter_upwards [hcoords j hj] with p hp _
        exact hp
      · exact ae_of_all _ fun _ h ↦ absurd h hj
  have hcongr : (fun p : Fin n → ℝ ↦ wsptCost I.w p) =ᵐ[I.jointMeasure]
      fun p : Fin n → ℝ ↦ if p j₀ = 0 then wsptCost I.w pZero else wsptCost I.w pLarge := by
    filter_upwards [hall, hlast] with p hp1 hp2
    have heq_case : p = pZero ∨ p = pLarge := by
      rcases hp2 with h0 | hM2
      · left; ext j; by_cases hj : (j : ℕ) < n - 1
        · simp [pZero, hj, hp1 j hj]
        · have hj_eq : j = j₀ := Fin.ext (by simp [j₀]; omega)
          rw [hj_eq]; simp [pZero, j₀, h0]
      · right; ext j; by_cases hj : (j : ℕ) < n - 1
        · simp [pLarge, hj, hp1 j hj]
        · have hj_eq : j = j₀ := Fin.ext (by simp [j₀]; omega)
          rw [hj_eq]; simp [pLarge, j₀, hM2]
    rcases heq_case with rfl | rfl
    · simp [pZero, j₀]
    · have hne : M ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      simp [pLarge, j₀, hne]
  have hmap : ∫ p : Fin n → ℝ,
        (if p j₀ = 0 then wsptCost I.w pZero else wsptCost I.w pLarge) ∂I.jointMeasure =
      (1 - 1 / M) * wsptCost I.w pZero + (1 / M) * wsptCost I.w pLarge := by
    let g : ℝ → ℝ := fun x ↦ if x = 0 then wsptCost I.w pZero else wsptCost I.w pLarge
    have hsm : StronglyMeasurable g :=
      stronglyMeasurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
        stronglyMeasurable_const
    have hPj₀ : I.P j₀ = twoPointMeasure (1 / M) 0 (M ^ 2) := by
      change (if (j₀ : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2)) = _
      exact ite_eq_right (by simp [j₀])
    change ∫ p : Fin n → ℝ, g (Function.eval j₀ p) ∂I.jointMeasure = _
    rw [← integral_map (measurable_pi_apply j₀).aemeasurable hsm.aestronglyMeasurable, hpi, hPj₀,
      integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
    have hne : M ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    simp [g, hne]
  have hzero_cost : wsptCost I.w pZero = (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
    have hrev_cost : scheduleCost I.w pZero Fin.revPerm = (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
      simpa [I, pZero] using sum_diag_add_upperTri_wouter_rev hn 0 ε
    refine le_antisymm ?_ ?_
    · rw [← hrev_cost]; exact wsptCost_le_scheduleCost I.w_pos pZero Fin.revPerm
    · rw [wsptCost_def, scheduleCost_eq_diag_add_offDiag, ← hrev_cost, scheduleCost_revPerm]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ ?_)
      have hjk : j < k := (Finset.mem_filter.mp hk).2
      have hjk_nat : (j : ℕ) < (k : ℕ) := Fin.lt_def.mp hjk
      have hj : (j : ℕ) < n - 1 := by omega
      simp only [I, wouterInstance_w, one_mul]
      by_cases hklt : (k : ℕ) < n - 1
      · have hpjk : pZero j = pZero k := by simp [pZero, hj, hklt]
        rw [hpjk]; split_ifs <;> exact le_rfl
      · have hk_eq : k = j₀ := Fin.ext (by simp [j₀]; omega)
        rw [hk_eq]
        have hpj₀ : pZero j₀ = 0 := by simp [pZero, j₀]
        have hpj : pZero j = ε := by simp [pZero, hj]
        rw [hpj₀, hpj]
        split_ifs <;> linarith
  have hlarge_cost : wsptCost I.w pLarge =
      M ^ 2 + ((n : ℝ) - 1) * ε + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε := by
    have hmono : Antitone (fun j ↦ I.w j / pLarge j) := by
      intro a b hab
      simp only [Fin.le_def] at hab
      by_cases ha : (a : ℕ) < n - 1 <;> by_cases hb : (b : ℕ) < n - 1
      · simp [I, pLarge, ha, hb]
      · have hb_eq : b = j₀ := Fin.ext (by simp [j₀]; omega)
        rw [hb_eq]
        simp only [I, pLarge, wouterInstance_w, ha, ↓reduceIte, j₀, lt_self_iff_false]
        exact one_div_le_one_div_of_le hε hεM2.le
      · omega
      · have hab_eq : a = b := Fin.ext (by omega)
        rw [hab_eq]
    have hpos : ∀ j, 0 < pLarge j := fun j ↦ by
      by_cases hj : (j : ℕ) < n - 1
      · simpa [pLarge, hj] using hε
      · simpa [pLarge, hj] using sq_pos_of_pos (by linarith)
    rw [wsptCost_eq_scheduleCost_one_of_antitone_ratio I.w_pos hpos hmono]
    simpa [I, pLarge] using sum_diag_add_upperTri_wouter hn (M ^ 2) ε
  rw [offlineOptCost_def, integral_congr_ae hcongr, hmap, hzero_cost, hlarge_cost]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- Exact expected regret of $L_I$ over $\mathbb{E}[\mathrm{WSPT}(p)]$ in Example 2.2:
$(1 - 1/M)(n - 1)\varepsilon$ for $0 < \varepsilon < M$. -/
theorem optCost_sub_offlineOptCost_wouterInstance {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    optCost (wouterInstance n hn M ε hM hε) -
        offlineOptCost (wouterInstance n hn M ε hM hε) =
      (1 - 1 / M) * ((n : ℝ) - 1) * ε := by
  have hεM2 : ε < M ^ 2 := lt_trans hεM (by nlinarith)
  rw [optCost_wouterInstance hn hM hε hεM, offlineOptCost_wouterInstance hn hM hε hεM2]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- Exact pairwise ordering probability $\mathbb{P}[\mathrm{SAM} : j \to j_0] = 1/M$ for any
$\varepsilon$-job $j < n - 1$ against the last job $j_0 = n - 1$ in Example 2.2. -/
theorem probOrder_SAM_wouterInstance_lt_last {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM2 : ε < M ^ 2) {j : Fin n} (hj : (j : ℕ) < n - 1) :
    SAM.probOrder (wouterInstance n hn M ε hM hε) j ⟨n - 1, by omega⟩ = 1 / M := by
  let I := wouterInstance n hn M ε hM hε
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hne : j ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀]; omega)
  have hj₀_not : ¬ ((j₀ : ℕ) < n - 1) := by simp [j₀]
  have hprob_j₀ := I.isProb j₀
  rw [probOrder_SAM_eq_prod_measure_real I hne]
  have hPj : I.P j = Measure.dirac ε := by
    change (if (j : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2)) = _
    exact ite_eq_left hj
  have hPj₀ : I.P j₀ = twoPointMeasure (1 / M) 0 (M ^ 2) := by
    change (if (j₀ : ℕ) < n - 1 then Measure.dirac ε else twoPointMeasure (1 / M) 0 (M ^ 2)) = _
    exact ite_eq_right hj₀_not
  rw [measureReal_def, hPj, Measure.dirac_prod]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w j₀ ∨ (p.1 / I.w j = p.2 / I.w j₀ ∧ j < j₀)}
  have hS_eq : S = {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w j₀} ∪
      ({p : ℝ × ℝ | p.1 / I.w j = p.2 / I.w j₀} ∩ {p : ℝ × ℝ | j < j₀}) := by
    ext p; simp [S]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.union
      (measurableSet_lt (measurable_fst.div_const (I.w j)) (measurable_snd.div_const (I.w j₀))) ?_
    exact (measurableSet_eq_fun (measurable_fst.div_const (I.w j))
      (measurable_snd.div_const (I.w j₀))).inter (by simp)
  rw [Measure.map_apply (measurable_const.prodMk measurable_id : Measurable (Prod.mk ε)) hS]
  have hpre : Prod.mk ε ⁻¹' S =ᵐ[I.P j₀] ({M ^ 2} : Set ℝ) := by
    have hsupp : ∀ᵐ y : ℝ ∂I.P j₀, y = 0 ∨ y = M ^ 2 := by
      rw [ae_iff, hPj₀, twoPointMeasure_apply,
        Measure.dirac_apply' _
          (show MeasurableSet {a : ℝ | ¬(a = 0 ∨ a = M ^ 2)} from by measurability),
        Measure.dirac_apply' _
          (show MeasurableSet {a : ℝ | ¬(a = 0 ∨ a = M ^ 2)} from by measurability)]
      have h0 : (0 : ℝ) ∉ {a : ℝ | ¬(a = 0 ∨ a = M ^ 2)} := by simp
      have hM2 : M ^ 2 ∉ {a : ℝ | ¬(a = 0 ∨ a = M ^ 2)} := by simp
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem hM2, mul_zero, mul_zero, add_zero]
    filter_upwards [hsupp] with y hy
    rcases hy with rfl | rfl
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, wouterInstance_w, div_one,
        Set.mem_singleton_iff]
      exact ⟨by rintro (h | ⟨h, _⟩) <;> linarith, fun h ↦ by linarith⟩
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, wouterInstance_w, div_one,
        Set.mem_singleton_iff]
      exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl hεM2⟩
  rw [measure_congr hpre, hPj₀, twoPointMeasure_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h0_not : (0 : ℝ) ∉ ({M ^ 2} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]; nlinarith
  have hM2_mem : M ^ 2 ∈ ({M ^ 2} : Set ℝ) := rfl
  rw [Set.indicator_of_notMem h0_not, Set.indicator_of_mem hM2_mem, Pi.one_apply, mul_zero,
    mul_one, zero_add, ENNReal.toReal_ofReal (by positivity)]

/-- Exact expected cost of `SAM` on Example 2.2 (`wouterInstance`) for $0 < \varepsilon < M^2$. -/
theorem cost_wouterInstance_SAM {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM2 : ε < M ^ 2) :
    cost (wouterInstance n hn M ε hM hε) SAM =
      (n : ℝ) * M - ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε + ((n : ℝ) - 1) / M * ε := by
  let I := wouterInstance n hn M ε hM hε
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  rw [cost_eq_diag_add_upperTri]
  have hdiag : (∑ j : Fin n, I.w j * I.expectedProcTime j) = M + ((n : ℝ) - 1) * ε := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj₀ : I.w j₀ * I.expectedProcTime j₀ = M := by
      simp only [I, j₀, wouterInstance_w, one_mul]
      exact expectedProcTime_wouterInstance_last hn hM hε
    have herase : ∑ j ∈ Finset.univ.erase j₀, I.w j * I.expectedProcTime j = ((n : ℝ) - 1) * ε := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, I.w j * I.expectedProcTime j =
          ∑ _ ∈ Finset.univ.erase j₀, ε := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : (j : ℕ) < n - 1 := by
          have : (j : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          omega
        simp only [I, wouterInstance_w, one_mul]
        exact expectedProcTime_wouterInstance_lt hn hM hε hlt
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hj₀, herase]
  have htri : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (SAM.probOrder I j k * (I.w k * I.expectedProcTime j) +
          SAM.probOrder I k j * (I.w j * I.expectedProcTime k))) =
      ((n : ℝ) - 1) * ((1 / M) * ε + (1 - 1 / M) * M) +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * ε := by
    have hrow : ∀ j : Fin n,
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
          (SAM.probOrder I j k * (I.w k * I.expectedProcTime j) +
            SAM.probOrder I k j * (I.w j * I.expectedProcTime k))) =
          if (j : ℕ) < n - 1 then
            ((1 / M) * ε + (1 - 1 / M) * M) + ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε
          else 0 := fun j ↦ by
      by_cases hj : (j : ℕ) < n - 1
      · rw [ite_eq_left hj]
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun k : Fin n ↦ j < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀, Fin.lt_def]; exact hj
        rw [← Finset.add_sum_erase _ _ hj₀_mem]
        have hj₀_term :
            SAM.probOrder I j j₀ * (I.w j₀ * I.expectedProcTime j) +
              SAM.probOrder I j₀ j * (I.w j * I.expectedProcTime j₀) =
              (1 / M) * ε + (1 - 1 / M) * M := by
          have hne : j ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀]; omega)
          have hsum := SAM.probOrder_add_probOrder_eq_one I hne
          have hp := probOrder_SAM_wouterInstance_lt_last hn hM hε hεM2 hj
          have hp' : SAM.probOrder I j₀ j = 1 - 1 / M := by linarith
          dsimp only [I, j₀] at hp hp' ⊢
          rw [hp, hp', wouterInstance_w, wouterInstance_w, one_mul, one_mul,
            expectedProcTime_wouterInstance_lt hn hM hε hj,
            expectedProcTime_wouterInstance_last hn hM hε]
        have hrest :
            ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀,
              (SAM.probOrder I j k * (I.w k * I.expectedProcTime j) +
                SAM.probOrder I k j * (I.w j * I.expectedProcTime k)) =
              ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε := by
          have hcongr :
              ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀,
                (SAM.probOrder I j k * (I.w k * I.expectedProcTime j) +
                  SAM.probOrder I k j * (I.w j * I.expectedProcTime k)) =
                ∑ _ ∈ (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀, ε := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hjk_lt : j < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
            have hk_lt : (k : ℕ) < n - 1 := by
              have : (k : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
              omega
            have hsum := SAM.probOrder_add_probOrder_eq_one I hjk_lt.ne
            dsimp only [I] at hsum ⊢
            rw [wouterInstance_w, wouterInstance_w, one_mul, one_mul,
              expectedProcTime_wouterInstance_lt hn hM hε hj,
              expectedProcTime_wouterInstance_lt hn hM hε hk_lt,
              ← add_mul, hsum, one_mul]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : ((Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀).card =
              n - 2 - (j : ℕ) := by
            have hset : (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀ =
                Finset.Ioo j j₀ := by
              ext k
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ioo, j₀, Fin.lt_def]
              have hk_lt : (k : ℕ) < n := k.isLt
              refine ⟨fun ⟨hne, hlt⟩ ↦ ⟨hlt, ?_⟩,
                fun ⟨hlt1, hlt2⟩ ↦ ⟨fun h ↦ by subst h; simp at hlt2, hlt1⟩⟩
              exact lt_of_le_of_ne (by omega) fun h ↦ hne (Fin.ext (by simpa [j₀] using h))
            rw [hset, Fin.card_Ioo]
            dsimp only [j₀]
            omega
          rw [hcard]
        rw [hj₀_term, hrest]
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        simp only [Fin.lt_def] at hjk
        have hk_lt := k.isLt
        omega
    simp_rw [hrow]
    have hsplit : (∑ j : Fin n,
          if (j : ℕ) < n - 1 then ((1 / M) * ε + (1 - 1 / M) * M) + ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε
          else 0) =
        (∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          ((1 / M) * ε + (1 - 1 / M) * M)) +
          ∑ j : Fin n, if (j : ℕ) < n - 1 then ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1)).card = n - 1 := by
      have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = Finset.Iio j₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, j₀,
          Fin.lt_def]
      rw [hset, Fin.card_Iio]
    have h1 : (∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          ((1 / M) * ε + (1 - 1 / M) * M)) = ((n : ℝ) - 1) * ((1 / M) * ε + (1 - 1 / M) * M) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (∑ j : Fin n, if (j : ℕ) < n - 1 then ((n - 2 - (j : ℕ) : ℕ) : ℝ) * ε else 0) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 * ε := by
      simp_rw [← ite_zero_mul, ← Finset.sum_mul, sum_fin_pred_sub_lt hn]
    rw [h1, h2]
  rw [hdiag, htri]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- Exact expected regret of `SAM` over the offline optimum $\mathbb{E}[\mathrm{WSPT}(p)]$ in
Example 2.2: $\mathrm{cost}_I(\mathrm{SAM}) - \mathbb{E}[\mathrm{WSPT}(p)] = (n - 1)(M - 1)$
for all $0 < \varepsilon < M^2$. -/
theorem cost_wouterInstance_SAM_sub_offlineOptCost {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM2 : ε < M ^ 2) :
    cost (wouterInstance n hn M ε hM hε) SAM - offlineOptCost (wouterInstance n hn M ε hM hε) =
      ((n : ℝ) - 1) * (M - 1) := by
  rw [cost_wouterInstance_SAM hn hM hε hεM2, offlineOptCost_wouterInstance hn hM hε hεM2]
  ring

/-- Exact expected cost of `RND` on Example 2.2 (`wouterInstance`) for $0 < \varepsilon < M$. -/
theorem cost_wouterInstance_RND {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    cost (wouterInstance n hn M ε hM hε) RND =
      ((n : ℝ) + 1) / 2 * M + ((n : ℝ) * ((n : ℝ) - 1) / 2 + ((n : ℝ) - 1) / 2) * ε := by
  let I := wouterInstance n hn M ε hM hε
  have havg : cost I RND = (optCost I + maxCost I) / 2 := by
    have hanti := antitone_wouterInstance hn hM hε hεM
    rw [cost_eq_diag_add_upperTri, optCost_eq_of_antitone_ratio I hanti,
      maxCost_eq_of_antitone_ratio I hanti]
    have hprob : ∀ j k : Fin n, j < k →
        RND.probOrder I j k * (I.w k * I.expectedProcTime j) +
          RND.probOrder I k j * (I.w j * I.expectedProcTime k) =
          (I.w k * I.expectedProcTime j + I.w j * I.expectedProcTime k) / 2 := fun j k hjk ↦ by
      rw [probOrder_RND I hjk.ne, probOrder_RND I hjk.ne.symm]
      ring
    calc
      (∑ j : Fin n, I.w j * I.expectedProcTime j) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
            (RND.probOrder I j k * (I.w k * I.expectedProcTime j) +
              RND.probOrder I k j * (I.w j * I.expectedProcTime k))
          = (∑ j : Fin n, I.w j * I.expectedProcTime j) +
              ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
                (I.w k * I.expectedProcTime j + I.w j * I.expectedProcTime k) / 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦
          hprob j k (Finset.mem_filter.mp hk).2
      _ = ((∑ j : Fin n, I.w j * I.expectedProcTime j +
              ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
                I.w k * I.expectedProcTime j) +
            (∑ j : Fin n, I.w j * I.expectedProcTime j +
              ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
                I.w j * I.expectedProcTime k)) / 2 := by
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
        ring
  rw [havg, optCost_wouterInstance hn hM hε hεM, maxCost_wouterInstance hn hM hε hεM]
  ring

/-- Exact expected regret of `SAM` relative to `RND` in Example 2.2:
$\mathrm{cost}_I(\mathrm{SAM}) - \mathrm{cost}_I(\mathrm{RND}) =
\frac{(n - 1)(M - 2)}{2M}(M - \varepsilon)$ for $0 < \varepsilon < M$. -/
theorem cost_wouterInstance_SAM_sub_RND {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    cost (wouterInstance n hn M ε hM hε) SAM - cost (wouterInstance n hn M ε hM hε) RND =
      ((n : ℝ) - 1) * (M - 2) / (2 * M) * (M - ε) := by
  have hεM2 : ε < M ^ 2 := lt_trans hεM (by nlinarith)
  rw [cost_wouterInstance_SAM hn hM hε hεM2, cost_wouterInstance_RND hn hM hε hεM]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- For $n \ge 2$, $M > 2$, and $0 < \varepsilon < M$, `SAM` has strictly larger expected cost than
`RND` on `wouterInstance`. -/
theorem cost_wouterInstance_RND_lt_SAM {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 2 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    cost (wouterInstance n hn M ε (by linarith) hε) RND <
      cost (wouterInstance n hn M ε (by linarith) hε) SAM := by
  rw [← sub_pos, cost_wouterInstance_SAM_sub_RND hn (by linarith) hε hεM]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hM2 : 0 < M - 2 := by linarith
  have hM0 : 0 < M := by linarith
  have hMeps : 0 < M - ε := by linarith
  positivity

/-- As $\varepsilon \to 0^+$, the expected cost of `SAM` on `wouterInstance` converges to
$n M - (n - 1)$. -/
theorem tendsto_cost_wouterInstance_SAM_nhdsWithin_zero {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M) :
    Tendsto (fun ε : ℝ ↦
        if h : 0 < ε then cost (wouterInstance n hn M ε hM h) SAM else 0)
      (𝓝[>] 0) (𝓝 ((n : ℝ) * M - ((n : ℝ) - 1))) := by
  have hcont : Continuous (fun ε : ℝ ↦
      (n : ℝ) * M - ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε + ((n : ℝ) - 1) / M * ε) := by
    fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦
      (n : ℝ) * M - ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε + ((n : ℝ) - 1) / M * ε)
      (𝓝[>] 0) (𝓝 ((n : ℝ) * M - ((n : ℝ) - 1))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hlt : Set.Ioo (0 : ℝ) (M ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (sq_pos_of_pos (by linarith))
  filter_upwards [hlt] with ε ⟨hε0, hεM2⟩
  rw [dite_eq_left hε0, cost_wouterInstance_SAM hn hM hε0 hεM2]

/-- For any $n \ge 2$, algorithm `SAM` does not dominate `RND` over all instances:
$\neg (\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND})$. -/
theorem not_algLe_univ_SAM_RND {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlgLe (Set.univ : Set (Instance n)) SAM RND := by
  intro hle
  rw [algLe_iff] at hle
  have hlt := cost_wouterInstance_RND_lt_SAM hn (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have h := hle _ (Set.mem_univ (wouterInstance n hn 3 1 (by norm_num) (by norm_num)))
  linarith

end Papers.arxiv_2308_11461
