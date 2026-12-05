module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_04800.LatticePassage

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2301_04800.PivotalVariance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Almost-Sure Scaling Asymptotics for Constrained Lattice Passage Times

This module formalizes the second assertion of Theorem 1 (`\label{thm1}`(b)) from Section 3 of
Ghurumuruhan Ganesan, *Minimum Weight Random Graphs with Edge Constraints* (`arXiv:2301.04800`),
establishing almost-sure convergence $(T_n(k_n) - \mathbb{E}[T_n(k_n)]) / n \to 0$ and
$(T_n - \mathbb{E}[T_n]) / n \to 0$ whenever $k_n \ge n^{1+\varepsilon}$ eventually.

## Main declarations

- `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_sub_expectation_div_ae`:
  almost-sure scaling convergence of centered $k_n$-constrained passage times.
- `Papers.arxiv_2301_04800.tendsto_integral_abs_constrainedPassageTime_sub_div`:
  $L^1$ convergence $\mathbb{E}[|T_n(k_n) - T_n|] / n \to 0$.
- `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_sub_unconstrainedPassageTime_div_ae`:
  almost-sure convergence $(T_n(k_n) - T_n) / n \to 0$.
- `Papers.arxiv_2301_04800.tendsto_unconstrainedPassageTime_sub_expectation_div_ae_of_constraint`:
  almost-sure scaling convergence of centered unconstrained passage times given
  $k_n \ge n^{1+\varepsilon}$.
- `Papers.arxiv_2301_04800.tendsto_unconstrainedPassageTime_sub_expectation_div_ae`:
  parameter-free almost-sure scaling convergence $(T_n - \mathbb{E}[T_n]) / n \to 0$.

## Source correspondence

- `main.tex`:
  - Theorem `\label{thm1}`(b), second assertion (lines 353 and 411–449):
    `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_sub_expectation_div_ae`,
    `Papers.arxiv_2301_04800.tendsto_integral_abs_constrainedPassageTime_sub_div`,
    `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_sub_unconstrainedPassageTime_div_ae`,
  `Papers.arxiv_2301_04800.tendsto_unconstrainedPassageTime_sub_expectation_div_ae_of_constraint`,
    `Papers.arxiv_2301_04800.tendsto_unconstrainedPassageTime_sub_expectation_div_ae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open Combinatorics.Grid SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal

/-! ### Shared helpers -/

private lemma tendsto_const_div_nat_rpow {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-r))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ r)⁻¹) atTop (nhds 0) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _), mul_zero] using h0.const_mul C
  simpa [div_eq_mul_inv] using h1

private lemma summable_const_div_nat_rpow {r : ℝ} (hr : 1 < r) (C : ℝ) :
    Summable (fun n : ℕ ↦ C / (n : ℝ) ^ r) := by
  simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_rpow.mpr hr).mul_left C


private lemma ae_eventually_notMem_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ → Set Ω} {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf_sum : Summable f) {N₀ : ℕ} (hbound : ∀ n ≥ N₀, P (s n) ≤ ENNReal.ofReal (f n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  let g : ℕ → ℝ := fun n ↦ (if n < N₀ then (1 : ℝ) else 0) + f n
  have hfin : Summable (fun n : ℕ ↦ if n < N₀ then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      simp [not_lt.mpr hn]
  have hg_sum : Summable g := hfin.add hf_sum
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp [g]; split_ifs <;> linarith [hf0 n]
  have hP_le : ∀ n, P (s n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    by_cases hn : n < N₀
    · have h1 : (1 : ℝ) ≤ g n := by dsimp [g]; simp [hn, hf0 n]
      exact (measure_mono (Set.subset_univ _)).trans
        (by rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
    · have hge : N₀ ≤ n := Nat.le_of_not_lt hn
      have hg_eq : g n = f n := by dsimp [g]; simp [hn]
      rw [hg_eq]
      exact hbound n hge
  have htsum_ne_top : ∑' n : ℕ, P (s n) ≠ ∞ := by
    have hle : ∑' n : ℕ, P (s n) ≤ ∑' n : ℕ, ENNReal.ofReal (g n) := tsum_le_tsum hP_le
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg_sum] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact ae_eventually_notMem htsum_ne_top

/-! ### Section 1: Almost-Sure Convergence of Centered Passage Times (Theorem 1(b)) -/

section AlmostSureAsymptotics

private lemma bddAbove_first_moment_of_sq {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, t e ω ∂P) ∧
      0 ≤ (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P) := by
  obtain ⟨M, hM⟩ := hμ₂
  have hsq_ge : ∀ e, (∫ ω, t e ω ∂P) ^ 2 ≤ ∫ ω, (t e ω) ^ 2 ∂P := fun e ↦ by
    have hv := variance_eq_sub (ht_sq e)
    have hv0 : 0 ≤ variance (t e) P := variance_nonneg _ _
    simp only [Pi.pow_apply] at hv
    linarith
  have hbdd₁ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, t e ω ∂P) := by
    refine ⟨1 + max M 0, ?_⟩
    rintro _ ⟨e, rfl⟩
    have h1 : ∫ ω, t e ω ∂P ≤ 1 + (∫ ω, t e ω ∂P) ^ 2 := by
      nlinarith [sq_nonneg (∫ ω, t e ω ∂P - 1 / 2)]
    have h2 : ∫ ω, (t e ω) ^ 2 ∂P ≤ max M 0 := (hM ⟨e, rfl⟩).trans (le_max_left M 0)
    linarith [hsq_ge e]
  have hnonneg : 0 ≤ ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_ciSup ⟨M, hM⟩ (horizEdge d hd 0))
  exact ⟨hbdd₁, hnonneg⟩

private lemma eventually_constrained_ge_const_mul {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ n ≤ k n ∧ C * (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
      (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hk
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend.eventually_ge_atTop C)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hrpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hrpow_mul : C * (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm (n : ℝ) ((n : ℝ) ^ ε)]
    exact mul_le_mul_of_nonneg_right (hN₂ n h2) hn_pos.le
  exact ⟨hn1, by exact_mod_cast hrpow_ge.trans (hN₁ n h1), hrpow_mul, hN₁ n h1⟩

private lemma ae_tendsto_constrainedPassageTime_sq_subseq {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      (constrainedPassageTime d hd (m ^ 2) (k (m ^ 2)) (fun e ↦ t e ω) -
        ∫ ω', constrainedPassageTime d hd (m ^ 2) (k (m ^ 2)) (fun e ↦ t e ω') ∂P) /
        ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
  obtain ⟨C_v, _, hvar⟩ :=
    exists_variance_constrainedPassageTime_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨N₀, hN₀⟩ := eventually_constrained_ge_const_mul hε hk 1
  let U : ℕ → Ω → ℝ := fun n ω ↦ constrainedPassageTime d hd n (k n) (fun e ↦ t e ω)
  have hsingle : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      (1 / ((q : ℝ) + 1)) ≤ |U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P| / ((m ^ 2 : ℕ) : ℝ) →
        False := by
    intro q
    let δ : ℝ := 1 / ((q : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let s : ℕ → Set Ω := fun m ↦
      {ω | δ ≤ |U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P| / ((m ^ 2 : ℕ) : ℝ)}
    have hf_sum : Summable (fun m : ℕ ↦ (C_v / δ ^ 2) / (m : ℝ) ^ (2 : ℝ)) :=
      summable_const_div_nat_rpow (by norm_num) (C_v / δ ^ 2)
    have hbound : ∀ m ≥ N₀,
        P (s m) ≤ ENNReal.ofReal ((C_v / δ ^ 2) / (m : ℝ) ^ (2 : ℝ)) := by
      intro m hm
      have hm2 : N₀ ≤ m ^ 2 := hm.trans (Nat.le_self_pow two_ne_zero m)
      obtain ⟨hm1, hmk, _, _⟩ := hN₀ (m ^ 2) hm2
      have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
      have hU2 : MemLp (U (m ^ 2)) 2 P :=
        memLp_constrainedPassageTime hd (m ^ 2) (k (m ^ 2)) ht_meas ht_sq
      have hcheb := meas_ge_le_variance_div_sq hU2 (mul_pos hδ hm2_pos)
      have hsub : s m ⊆ {ω | δ * ((m ^ 2 : ℕ) : ℝ) ≤ |U (m ^ 2) ω - P[U (m ^ 2)]|} := by
        intro ω hω
        dsimp [s] at hω ⊢
        exact (le_div_iff₀ hm2_pos).mp hω
      refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
      have hcalc : variance (U (m ^ 2)) P / (δ * ((m ^ 2 : ℕ) : ℝ)) ^ 2 ≤
          (C_v * ((m ^ 2 : ℕ) : ℝ)) / (δ * ((m ^ 2 : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (hvar hmk) (sq_nonneg _)
      refine hcalc.trans_eq ?_
      have hm_ne : (m : ℝ) ≠ 0 := by
        have : m ≠ 0 := by
          intro h0
          rw [h0] at hm1
          simp at hm1
        exact_mod_cast this
      rw [Real.rpow_two]
      push_cast
      field_simp [hm_ne, hδ.ne']
    filter_upwards [ae_eventually_notMem_of_bound (fun _ ↦ by positivity) hf_sum hbound] with
      ω hω
    exact hω.mono fun m hm hle ↦ hm hle
  filter_upwards [ae_all_iff.mpr hsingle] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hω q)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (m ^ 2) : (0 : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ))]
  exact (lt_of_not_ge fun hle ↦ hM m hm hle).trans hq

private lemma ae_tendsto_horizBlock_div_zero {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    let A : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), t (horizEdge d hd i) ω
    Tendsto (fun m : ℕ ↦ (∫ ω, A m ω ∂P) / ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ A m ω / ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
  intro A
  obtain ⟨hbdd₁, hM₂_nonneg⟩ := bddAbove_first_moment_of_sq hd ht_sq hμ₂
  set μ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hμ_le : ∀ e, ∫ ω, t e ω ∂P ≤ μ := le_ciSup hbdd₁
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  have hcard : ∀ m : ℕ, 1 ≤ m → (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card ≤ 3 * m := fun m hm ↦ by
    rw [Nat.card_Ico]
    have hdiff : (m + 1) ^ 2 - m ^ 2 = 2 * m + 1 := by
      have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      omega
    omega
  have hEA_le : ∀ m : ℕ, 1 ≤ m → ∫ ω, A m ω ∂P ≤ 3 * μ * (m : ℝ) := fun m hm ↦ by
    have hint : ∀ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
        Integrable (t (horizEdge d hd i)) P :=
      fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two
    calc ∫ ω, A m ω ∂P = ∑ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), ∫ ω, t (horizEdge d hd i) ω ∂P :=
          integral_finsetSum _ hint
      _ ≤ ∑ _i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), μ :=
          Finset.sum_le_sum fun i _ ↦ hμ_le (horizEdge d hd i)
      _ = ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) * μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (m : ℝ)) * μ := by
          have hμ_nonneg : 0 ≤ μ :=
            (integral_nonneg_of_ae ((ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono
              fun _ h ↦ h _)).trans (hμ_le (horizEdge d hd 0))
          have hcard_r : ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) ≤ 3 * (m : ℝ) := by
            exact_mod_cast hcard m hm
          exact mul_le_mul_of_nonneg_right hcard_r hμ_nonneg
      _ = 3 * μ * (m : ℝ) := by ring
  have hEA_nonneg : ∀ m : ℕ, 0 ≤ ∫ ω, A m ω ∂P := fun m ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ hω _
  have hEA_tend : Tendsto (fun m : ℕ ↦ (∫ ω, A m ω ∂P) / ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hb : Tendsto (fun m : ℕ ↦ (3 * μ) / (m : ℝ)) atTop (nhds 0) := by
      simpa using tendsto_const_div_nat_rpow zero_lt_one (3 * μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (eventually_atTop.mpr ⟨1, fun m _ ↦ div_nonneg (hEA_nonneg m) (Nat.cast_nonneg _)⟩)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (∫ ω, A m ω ∂P) / ((m ^ 2 : ℕ) : ℝ)
        ≤ (3 * μ * (m : ℝ)) / ((m : ℝ) ^ 2) := by
          push_cast
          exact div_le_div_of_nonneg_right (hEA_le m hm) (sq_nonneg _)
      _ = (3 * μ) / (m : ℝ) := by field_simp
  refine ⟨hEA_tend, ?_⟩
  have hsingle : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      A m ω < ∫ ω', A m ω' ∂P + (1 / ((q : ℝ) + 1)) * ((m ^ 2 : ℕ) : ℝ) := by
    intro q
    let δ : ℝ := 1 / ((q : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let s : ℕ → Set Ω := fun m ↦
      {ω | (∑ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), ∫ ω', t (horizEdge d hd i) ω' ∂P) +
        δ * ((m ^ 2 : ℕ) : ℝ) ≤ A m ω}
    have hf_sum : Summable (fun m : ℕ ↦ (3 * M₂ / δ ^ 2) / (m : ℝ) ^ (3 : ℝ)) :=
      summable_const_div_nat_rpow (by norm_num) (3 * M₂ / δ ^ 2)
    have hbound : ∀ m ≥ 1,
        P (s m) ≤ ENNReal.ofReal ((3 * M₂ / δ ^ 2) / (m : ℝ) ^ (3 : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm2_pos : (0 : ℝ) < δ * ((m ^ 2 : ℕ) : ℝ) := by push_cast; positivity
      have hcheb := measureReal_horizEdge_sum_ge_le hd ht_indep ht_sq hM₂_le
        (Finset.Ico (m ^ 2) ((m + 1) ^ 2)) hm2_pos
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (hcheb.trans ?_)
      have hcard_r : ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast hcard m hm
      calc ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) * M₂ / (δ * ((m ^ 2 : ℕ) : ℝ)) ^ 2
          ≤ (3 * (m : ℝ)) * M₂ / (δ * ((m ^ 2 : ℕ) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_r hM₂_nonneg) (sq_nonneg _)
        _ = (3 * M₂ / δ ^ 2) / (m : ℝ) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            push_cast
            field_simp [hm_pos.ne', hδ.ne']
    filter_upwards [ae_eventually_notMem_of_bound (fun _ ↦ by positivity) hf_sum hbound] with
      ω hω
    refine hω.mono fun m hm ↦ ?_
    have hint : ∀ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
        Integrable (t (horizEdge d hd i)) P :=
      fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two
    have heq_int : ∫ ω', A m ω' ∂P =
        ∑ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), ∫ ω', t (horizEdge d hd i) ω' ∂P :=
      integral_finsetSum _ hint
    rw [heq_int]
    exact lt_of_not_ge hm
  filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos, ae_all_iff.mpr hsingle] with
    ω hω0 hω_all
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (by positivity : 0 < η / 2)
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp (hEA_tend.eventually (gt_mem_nhds (by positivity : 0 < η / 2)))
  obtain ⟨M₂', hM₂'⟩ := eventually_atTop.mp (hω_all q)
  refine ⟨max 1 (max M₁ M₂'), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmM₁ : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmM₂ : M₂' ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
  have hA_nonneg : 0 ≤ A m ω := Finset.sum_nonneg fun i _ ↦ hω0 _
  have hA_lt := hM₂' m hmM₂
  have hdiv_lt : A m ω / ((m ^ 2 : ℕ) : ℝ) <
      (∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) + 1 / ((q : ℝ) + 1) := by
    rw [div_lt_iff₀ hm2_pos]
    calc A m ω < ∫ ω', A m ω' ∂P + 1 / ((q : ℝ) + 1) * ((m ^ 2 : ℕ) : ℝ) := hA_lt
      _ = ((∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) + 1 / ((q : ℝ) + 1)) * ((m ^ 2 : ℕ) : ℝ) := by
          field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hA_nonneg hm2_pos.le)]
  linarith [hM₁ m hmM₁]

private lemma ae_tendsto_truncEvent_and_indicator {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    let E_tot : ℕ → Set Ω := fun m ↦ {ω | ∃ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
      unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
        constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)}
    let J : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range ((m + 1) ^ 2), t (horizEdge d hd i) ω
    (∀ m : ℕ, MeasurableSet (E_tot m)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ E_tot m) ∧
      Tendsto (fun m : ℕ ↦ (∫ ω, (E_tot m).indicator (J m) ω ∂P) / ((m ^ 2 : ℕ) : ℝ))
        atTop (nhds 0) := by
  intro E_tot J
  obtain ⟨_, hM₂_nonneg⟩ := bddAbove_first_moment_of_sq hd ht_sq hμ₂
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  obtain ⟨C₃, hC₃, htrunc⟩ :=
    exists_measureReal_unconstrained_ne_constrained_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨N₀, hN₀⟩ := eventually_constrained_ge_const_mul hε hk C₃
  have hE_meas : ∀ m : ℕ, MeasurableSet (E_tot m) := fun m ↦ by
    have hEq : E_tot m = ⋃ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
        {ω | unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
          constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)} := by
      ext ω; simp [E_tot]
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_unconstrainedPassageTime_comp hd j ht_meas)
      (measurable_constrainedPassageTime_comp hd j (k j) ht_meas)).compl
  have hP_E : ∀ m ≥ N₀,
      P (E_tot m) ≤ ENNReal.ofReal ((3 * C₃) / (m : ℝ) ^ (1 + 2 * ε)) := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have hm2 : N₀ ≤ m ^ 2 := hm.trans (Nat.le_self_pow two_ne_zero m)
      have h1 := (hN₀ (m ^ 2) hm2).1
      nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hcard : (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card ≤ 3 * m := by
      rw [Nat.card_Ico]
      have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      omega
    have hEq : E_tot m = ⋃ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
        {ω | unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
          constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)} := by
      ext ω; simp [E_tot]
    rw [hEq]
    have hsingle : ∀ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
        P {ω | unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
          constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)} ≤
          ENNReal.ofReal (C₃ / (m : ℝ) ^ (2 + 2 * ε)) := by
      intro j hj
      have hm2_le_j : m ^ 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjN : N₀ ≤ j := hm.trans ((Nat.le_self_pow two_ne_zero m).trans hm2_le_j)
      obtain ⟨hj1, hjk, hC₃j, hkj⟩ := hN₀ j hjN
      have hk1 : 1 ≤ k j := hj1.trans hjk
      have hprob := htrunc hk1 (hC₃j.trans hkj)
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (hprob.trans ?_)
      have hm2_r_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
      have hm2_r_le_j : ((m ^ 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm2_le_j
      have hrpow_mono : ((m ^ 2 : ℕ) : ℝ) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow hm2_r_pos.le hm2_r_le_j (by linarith)
      have hm_pow_eq : ((m ^ 2 : ℕ) : ℝ) ^ (1 + ε) = (m : ℝ) ^ (2 + 2 * ε) := by
        have hsq : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℝ) := by norm_cast
        rw [hsq, ← Real.rpow_mul hm_pos.le]
        congr 1; ring
      rw [← hm_pow_eq]
      exact div_le_div_of_nonneg_left hC₃.le (Real.rpow_pos_of_pos hm2_r_pos _)
        (hrpow_mono.trans hkj)
    calc P (⋃ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
          {ω | unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
            constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)})
        ≤ ∑ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
            P {ω | unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠
              constrainedPassageTime d hd j (k j) (fun e ↦ t e ω)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
            ENNReal.ofReal (C₃ / (m : ℝ) ^ (2 + 2 * ε)) := Finset.sum_le_sum hsingle
      _ = ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ≥0∞) *
            ENNReal.ofReal (C₃ / (m : ℝ) ^ (2 + 2 * ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (3 * (m : ℝ)) * ENNReal.ofReal (C₃ / (m : ℝ) ^ (2 + 2 * ε)) := by
          have hcast : ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ≥0∞) =
              ENNReal.ofReal ((Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card : ℝ) := by simp
          rw [hcast]
          gcongr
          exact_mod_cast hcard
      _ = ENNReal.ofReal ((3 * (m : ℝ)) * (C₃ / (m : ℝ) ^ (2 + 2 * ε))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((3 * C₃) / (m : ℝ) ^ (1 + 2 * ε)) := by
          congr 1
          have hadd : (m : ℝ) ^ (2 + 2 * ε) = (m : ℝ) * (m : ℝ) ^ (1 + 2 * ε) := by
            conv_lhs => rw [show (2 + 2 * ε : ℝ) = 1 + (1 + 2 * ε) by ring]
            rw [Real.rpow_add hm_pos, Real.rpow_one]
          rw [hadd]
          field_simp
  have hf_sum : Summable (fun m : ℕ ↦ (3 * C₃) / (m : ℝ) ^ (1 + 2 * ε)) :=
    summable_const_div_nat_rpow (by linarith) (3 * C₃)
  have hae_not : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ E_tot m :=
    ae_eventually_notMem_of_bound (fun _ ↦ by positivity) hf_sum hP_E
  have hInd_tend : Tendsto (fun m : ℕ ↦ (∫ ω, (E_tot m).indicator (J m) ω ∂P) /
      ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hsq_tend : Tendsto (fun m : ℕ ↦
        ((∫ ω, (E_tot m).indicator (J m) ω ∂P) / ((m ^ 2 : ℕ) : ℝ)) ^ 2) atTop (nhds 0) := by
      let u : ℕ → ℝ := fun m ↦ (16 * M₂ * (3 * C₃)) / (m : ℝ) ^ (1 + 2 * ε)
      have hu_tend : Tendsto u atTop (nhds 0) :=
        tendsto_const_div_nat_rpow (by linarith : 0 < 1 + 2 * ε) (16 * M₂ * (3 * C₃))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_tend
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_atTop.mpr ⟨max 1 N₀, fun m hm ↦ ?_⟩)
      have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
      have hmN : N₀ ≤ m := le_trans (le_max_right _ _) hm
      have hJ_lp : MemLp (J m) 2 P := by
        have h := memLp_finsetSum' (Finset.range ((m + 1) ^ 2)) fun i _ ↦
          ht_sq (horizEdge d hd i)
        convert h using 1; ext ω; simp [J]
      have h1_lp : MemLp ((E_tot m).indicator (fun _ ↦ (1 : ℝ))) 2 P :=
        (memLp_const (1 : ℝ)).indicator (hE_meas m).nullMeasurableSet
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hJ_lp h1_lp
      have hmul_eq : (fun ω ↦ J m ω * (E_tot m).indicator (fun _ ↦ (1 : ℝ)) ω) =
          (E_tot m).indicator (J m) := by
        ext ω
        by_cases hmem : ω ∈ E_tot m <;> simp [hmem]
      rw [hmul_eq] at hcs
      have hJ2_le : ∫ ω, (J m ω) ^ 2 ∂P ≤ (((m + 1) ^ 2 : ℕ) : ℝ) ^ 2 * M₂ := by
        have hpt : ∀ ω, (J m ω) ^ 2 ≤
            (((m + 1) ^ 2 : ℕ) : ℝ) * ∑ i ∈ Finset.range ((m + 1) ^ 2),
              (t (horizEdge d hd i) ω) ^ 2 := fun ω ↦ by
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range ((m + 1) ^ 2))
            (f := fun i ↦ t (horizEdge d hd i) ω)
          rw [Finset.card_range] at hcs
          exact hcs
        have hJ2_int : Integrable (fun ω ↦ (J m ω) ^ 2) P := by simpa using hJ_lp.integrable_sq
        have hsum_int : Integrable (fun ω ↦ (((m + 1) ^ 2 : ℕ) : ℝ) *
            ∑ i ∈ Finset.range ((m + 1) ^ 2), (t (horizEdge d hd i) ω) ^ 2) P :=
          (integrable_finsetSum _ fun i _ ↦ by
            simpa using (ht_sq (horizEdge d hd i)).integrable_sq).const_mul _
        calc ∫ ω, (J m ω) ^ 2 ∂P
            ≤ ∫ ω, (((m + 1) ^ 2 : ℕ) : ℝ) *
                ∑ i ∈ Finset.range ((m + 1) ^ 2), (t (horizEdge d hd i) ω) ^ 2 ∂P :=
              integral_mono hJ2_int hsum_int hpt
          _ = (((m + 1) ^ 2 : ℕ) : ℝ) * ∑ i ∈ Finset.range ((m + 1) ^ 2),
                ∫ ω, (t (horizEdge d hd i) ω) ^ 2 ∂P := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ by
                simpa using (ht_sq (horizEdge d hd i)).integrable_sq]
          _ ≤ (((m + 1) ^ 2 : ℕ) : ℝ) * ∑ _i ∈ Finset.range ((m + 1) ^ 2), M₂ := by
              gcongr with i _
              exact hM₂_le (horizEdge d hd i)
          _ = (((m + 1) ^ 2 : ℕ) : ℝ) ^ 2 * M₂ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h1_sq_eq : ∫ ω, ((E_tot m).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real (E_tot m) := by
        have hfun : (fun ω ↦ ((E_tot m).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
            (E_tot m).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases hmem : ω ∈ E_tot m <;> simp [hmem]
        rw [hfun, integral_indicator_const _ (hE_meas m), smul_eq_mul, mul_one]
      have hP_real_le : P.real (E_tot m) ≤ (3 * C₃) / (m : ℝ) ^ (1 + 2 * ε) := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hP_E m hmN)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hm_step : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        linarith
      have hratio_le : (((m + 1) ^ 2 : ℕ) : ℝ) ^ 2 / ((m ^ 2 : ℕ) : ℝ) ^ 2 ≤ 16 := by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        have hpow4 : ((m : ℝ) + 1) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hm_step 4
        nlinarith [show (((m : ℝ) + 1) ^ 2) ^ 2 = ((m : ℝ) + 1) ^ 4 by ring,
          show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 by ring,
          show (2 * (m : ℝ)) ^ 4 = 16 * (m : ℝ) ^ 4 by ring]
      rw [div_pow]
      calc (∫ ω, (E_tot m).indicator (J m) ω ∂P) ^ 2 / ((m ^ 2 : ℕ) : ℝ) ^ 2
          ≤ ((((m + 1) ^ 2 : ℕ) : ℝ) ^ 2 * M₂ * P.real (E_tot m)) / ((m ^ 2 : ℕ) : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right (hcs.trans ?_) (sq_nonneg _)
            rw [h1_sq_eq]
            exact mul_le_mul hJ2_le le_rfl measureReal_nonneg (by positivity)
        _ = ((((m + 1) ^ 2 : ℕ) : ℝ) ^ 2 / ((m ^ 2 : ℕ) : ℝ) ^ 2) * M₂ * P.real (E_tot m) := by
            ring
        _ ≤ 16 * M₂ * ((3 * C₃) / (m : ℝ) ^ (1 + 2 * ε)) := by
            gcongr
        _ = u m := by dsimp [u]; ring
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_tend
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
    have hnn : 0 ≤ ∫ ω, (E_tot m).indicator (J m) ω ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      by_cases hmem : ω ∈ E_tot m
      · rw [Set.indicator_of_mem hmem]
        exact Finset.sum_nonneg fun i _ ↦ hω _
      · simp [Set.indicator_of_notMem hmem]
    exact Real.sqrt_sq (div_nonneg hnn (Nat.cast_nonneg _))
  exact ⟨hE_meas, hae_not, hInd_tend⟩

/-- **Theorem 1(b), second assertion (constrained passage time)**: under uniform non-atomicity at
$0$ and uniformly bounded second moments, if $k_n \ge n^{1+\varepsilon}$ for some $\varepsilon > 0$
eventually as $n \to \infty$, then $(T_n(k_n) - \mathbb{E}[T_n(k_n)]) / n \to 0$ almost surely as
$n \to \infty$. -/
theorem tendsto_constrainedPassageTime_sub_expectation_div_ae {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
        ∫ ω', constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') ∂P) / (n : ℝ))
      atTop (nhds 0) := by
  let U : ℕ → Ω → ℝ := fun n ω ↦ constrainedPassageTime d hd n (k n) (fun e ↦ t e ω)
  let A : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2), t (horizEdge d hd i) ω
  let E_tot : ℕ → Set Ω := fun m ↦ {ω | ∃ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
    unconstrainedPassageTime d hd j (fun e ↦ t e ω) ≠ U j ω}
  let J : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range ((m + 1) ^ 2), t (horizEdge d hd i) ω
  have hae_sub := ae_tendsto_constrainedPassageTime_sq_subseq hd ht_meas ht_indep ht_pos ht_sq
    hμ₂ hε hk
  obtain ⟨hEA_tend, hae_A⟩ := ae_tendsto_horizBlock_div_zero hd ht_indep ht_pos ht_sq hμ₂
  obtain ⟨hE_meas, hae_notE, hEInd_tend⟩ :=
    ae_tendsto_truncEvent_and_indicator hd ht_meas ht_indep ht_pos ht_sq hμ₂ hε hk
  obtain ⟨N_k, hN_k⟩ := eventually_constrained_ge_const_mul hε hk 1
  have hsqrt_tend : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M ^ 2, fun n hn ↦ Nat.le_sqrt'.mpr hn⟩
  have hE_ind_ae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦
      (E_tot m).indicator (J m) ω / ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
    filter_upwards [hae_notE] with ω hω
    refine tendsto_nhds_of_eventually_eq (hω.mono fun m hm ↦ ?_)
    have hm' : ω ∉ E_tot m := hm
    simp [Set.indicator_of_notMem hm']
  filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos, hae_sub, hae_A, hE_ind_ae] with
    ω hω0 hsub_ω hA_ω hEInd_ω
  have hosc_bound : ∀ m ≥ N_k, ∀ j ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2),
      |(U j ω - ∫ ω', U j ω' ∂P) - (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P)| ≤
        A m ω + (E_tot m).indicator (J m) ω +
          (∫ ω', A m ω' ∂P) + ∫ ω', (E_tot m).indicator (J m) ω' ∂P := by
    intro m hm j hj
    have hpt_bnd : ∀ ω' : Ω, (∀ e, 0 ≤ t e ω') →
        |U j ω' - U (m ^ 2) ω'| ≤ A m ω' + (E_tot m).indicator (J m) ω' := by
      intro ω' hω'
      have hj_lo : m ^ 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < (m + 1) ^ 2 := (Finset.mem_Ico.mp hj).2
      have hm2_mem : m ^ 2 ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2) :=
        Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩
      by_cases hmem : ω' ∈ E_tot m
      · rw [Set.indicator_of_mem hmem]
        have hjk : j ≤ k j := (hN_k j (hm.trans ((Nat.le_self_pow two_ne_zero m).trans hj_lo))).2.1
        have hm2k : m ^ 2 ≤ k (m ^ 2) :=
          (hN_k (m ^ 2) (hm.trans (Nat.le_self_pow two_ne_zero m))).2.1
        have hUj0 : 0 ≤ U j ω' := constrainedPassageTime_nonneg d hd j (k j) hω'
        have hUm0 : 0 ≤ U (m ^ 2) ω' := constrainedPassageTime_nonneg d hd (m ^ 2) (k (m ^ 2)) hω'
        have hUj_le : U j ω' ≤ J m ω' :=
          (constrainedPassageTime_le_horizSum d hd hjk (fun e ↦ t e ω')).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_hi.le)
              fun _ _ _ ↦ hω' _)
        have hUm_le : U (m ^ 2) ω' ≤ J m ω' :=
          (constrainedPassageTime_le_horizSum d hd hm2k (fun e ↦ t e ω')).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
              fun _ _ _ ↦ hω' _)
        have hA0 : 0 ≤ A m ω' := Finset.sum_nonneg fun _ _ ↦ hω' _
        rw [abs_sub_le_iff]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hmem, add_zero]
        have hT_j : U j ω' = unconstrainedPassageTime d hd j (fun e ↦ t e ω') := by
          by_contra hne
          exact hmem ⟨j, hj, Ne.symm hne⟩
        have hT_m : U (m ^ 2) ω' = unconstrainedPassageTime d hd (m ^ 2) (fun e ↦ t e ω') := by
          by_contra hne
          exact hmem ⟨m ^ 2, hm2_mem, Ne.symm hne⟩
        rw [hT_j, hT_m]
        have hsub := abs_unconstrainedPassageTime_sub_le d hd (m ^ 2) j hω'
        have hhor := axisPassageTime_le_horizSum d hd hj_lo hω'
        have hsum_le : ∑ i ∈ Finset.Ico (m ^ 2) j, t (horizEdge d hd i) ω' ≤ A m ω' :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico le_rfl hj_hi.le) fun _ _ _ ↦ hω' _
        exact hsub.trans (hhor.trans hsum_le)
    have hUj_int : Integrable (U j) P :=
      integrable_constrainedPassageTime hd j (k j) ht_meas
        fun e ↦ (ht_sq e).integrable one_le_two
    have hUm_int : Integrable (U (m ^ 2)) P :=
      integrable_constrainedPassageTime hd (m ^ 2) (k (m ^ 2)) ht_meas
        fun e ↦ (ht_sq e).integrable one_le_two
    have hA_int : Integrable (A m) P :=
      integrable_finsetSum _ fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two
    have hJ_int : Integrable (J m) P :=
      integrable_finsetSum _ fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two
    have hInd_int : Integrable ((E_tot m).indicator (J m)) P := hJ_int.indicator (hE_meas m)
    have hE_abs : ∫ ω', |U j ω' - U (m ^ 2) ω'| ∂P ≤
        (∫ ω', A m ω' ∂P) + ∫ ω', (E_tot m).indicator (J m) ω' ∂P := by
      calc ∫ ω', |U j ω' - U (m ^ 2) ω'| ∂P
          ≤ ∫ ω', (A m ω' + (E_tot m).indicator (J m) ω') ∂P :=
            integral_mono_ae (hUj_int.sub hUm_int).abs (hA_int.add hInd_int)
              ((ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ hpt_bnd _ h)
        _ = (∫ ω', A m ω' ∂P) + ∫ ω', (E_tot m).indicator (J m) ω' ∂P :=
            integral_add hA_int hInd_int
    have htri : |(U j ω - ∫ ω', U j ω' ∂P) - (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P)| ≤
        |U j ω - U (m ^ 2) ω| + ∫ ω', |U j ω' - U (m ^ 2) ω'| ∂P := by
      have hre : (U j ω - ∫ ω', U j ω' ∂P) - (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) =
          (U j ω - U (m ^ 2) ω) - ∫ ω', (U j ω' - U (m ^ 2) ω') ∂P := by
        rw [integral_sub hUj_int hUm_int]; ring
      rw [hre]
      exact (abs_sub _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)
    linarith [hpt_bnd ω hω0]
  have hRHS_tend : Tendsto (fun m : ℕ ↦
      |(U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ)| +
        A m ω / ((m ^ 2 : ℕ) : ℝ) +
        (E_tot m).indicator (J m) ω / ((m ^ 2 : ℕ) : ℝ) +
        (∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) +
        (∫ ω', (E_tot m).indicator (J m) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ)) atTop (nhds 0) := by
    dsimp only [U, A, E_tot, J]
    simpa only [add_zero, abs_zero] using
      ((((hsub_ω.abs.add hA_ω).add hEInd_ω).add hEA_tend).add hEInd_tend)
  have hcomp_tend := hRHS_tend.comp hsqrt_tend
  rw [Metric.tendsto_atTop] at hcomp_tend ⊢
  intro η hη
  obtain ⟨N₁, hN₁⟩ := hcomp_tend η hη
  refine ⟨max (max 1 (N_k ^ 2)) N₁, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hjN_k : N_k ≤ Nat.sqrt j :=
    Nat.le_sqrt'.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj)
  have hjN₁ : N₁ ≤ j := le_trans (le_max_right _ _) hj
  have hdist := hN₁ j hjN₁
  set m : ℕ := Nat.sqrt j
  have hm2_le : m ^ 2 ≤ j := Nat.sqrt_le' j
  have hj_lt : j < (m + 1) ^ 2 := Nat.lt_succ_sqrt' j
  have hm1 : 1 ≤ m := Nat.le_sqrt'.mpr hj1
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hm2_le_r : ((m ^ 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm2_le
  have hosc := hosc_bound m hjN_k j (Finset.mem_Ico.mpr ⟨hm2_le, hj_lt⟩)
  have htri_j : |U j ω - ∫ ω', U j ω' ∂P| ≤
      |U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P| +
        |(U j ω - ∫ ω', U j ω' ∂P) - (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P)| := by
    have : U j ω - ∫ ω', U j ω' ∂P = (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) +
        ((U j ω - ∫ ω', U j ω' ∂P) - (U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P)) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  have hbound_div : |(U j ω - ∫ ω', U j ω' ∂P) / (j : ℝ)| ≤
      |(U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ)| +
        A m ω / ((m ^ 2 : ℕ) : ℝ) +
        (E_tot m).indicator (J m) ω / ((m ^ 2 : ℕ) : ℝ) +
        (∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) +
        (∫ ω', (E_tot m).indicator (J m) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_nonneg hj_pos.le]
    calc |U j ω - ∫ ω', U j ω' ∂P| / (j : ℝ)
        ≤ |U j ω - ∫ ω', U j ω' ∂P| / ((m ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm2_pos hm2_le_r
      _ ≤ (|U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P| +
            (A m ω + (E_tot m).indicator (J m) ω +
              (∫ ω', A m ω' ∂P) + ∫ ω', (E_tot m).indicator (J m) ω' ∂P)) /
            ((m ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hm2_pos.le
      _ = |(U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ)| +
            A m ω / ((m ^ 2 : ℕ) : ℝ) +
            (E_tot m).indicator (J m) ω / ((m ^ 2 : ℕ) : ℝ) +
            (∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) +
            (∫ ω', (E_tot m).indicator (J m) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_nonneg hm2_pos.le]; ring
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have hRHS_nn : 0 ≤ |(U (m ^ 2) ω - ∫ ω', U (m ^ 2) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ)| +
      A m ω / ((m ^ 2 : ℕ) : ℝ) +
      (E_tot m).indicator (J m) ω / ((m ^ 2 : ℕ) : ℝ) +
      (∫ ω', A m ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) +
      (∫ ω', (E_tot m).indicator (J m) ω' ∂P) / ((m ^ 2 : ℕ) : ℝ) :=
    (abs_nonneg _).trans hbound_div
  dsimp only [Function.comp_def] at hdist
  rw [abs_of_nonneg hRHS_nn] at hdist
  exact hbound_div.trans_lt hdist

/-- **$L^1$ convergence of the truncation gap (Theorem 1(b), Step 2)**: if
$k_n \ge n^{1+\varepsilon}$ for some $\varepsilon > 0$ eventually as $n \to \infty$, then
$\mathbb{E}[|T_n(k_n) - T_n|] / n \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_constrainedPassageTime_sub_div {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, |constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
        unconstrainedPassageTime d hd n (fun e ↦ t e ω)| ∂P) / (n : ℝ)) atTop (nhds 0) := by
  obtain ⟨_, hM₂_nonneg⟩ := bddAbove_first_moment_of_sq hd ht_sq hμ₂
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  obtain ⟨C₃, hC₃, htrunc⟩ :=
    exists_measureReal_unconstrained_ne_constrained_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨N₀, hN₀⟩ := eventually_constrained_ge_const_mul hε hk C₃
  let D : ℕ → Ω → ℝ := fun n ω ↦
    |constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
      unconstrainedPassageTime d hd n (fun e ↦ t e ω)|
  have hsq_tend : Tendsto (fun n : ℕ ↦ ((∫ ω, D n ω ∂P) / (n : ℝ)) ^ 2) atTop (nhds 0) := by
    have hu_tend : Tendsto (fun n : ℕ ↦ M₂ * C₃ / (n : ℝ) ^ (1 + ε)) atTop (nhds 0) :=
      tendsto_const_div_nat_rpow (by linarith) (M₂ * C₃)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_tend
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    obtain ⟨hn1, hnk, hC₃n, hkn⟩ := hN₀ n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let H : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω
    let Diff : Set Ω := {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
      constrainedPassageTime d hd n (k n) (fun e ↦ t e ω)}
    have hDiff_meas : MeasurableSet Diff :=
      (measurableSet_eq_fun (measurable_unconstrainedPassageTime_comp hd n ht_meas)
        (measurable_constrainedPassageTime_comp hd n (k n) ht_meas)).compl
    have hH_lp : MemLp H 2 P := by
      have h := memLp_finsetSum' (Finset.range n) fun i _ ↦ ht_sq (horizEdge d hd i)
      convert h using 1; ext ω; simp [H]
    have h1_lp : MemLp (Diff.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
      (memLp_const (1 : ℝ)).indicator hDiff_meas.nullMeasurableSet
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hH_lp h1_lp
    have hae_le : ∀ᵐ ω ∂P, D n ω ≤ H ω * Diff.indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      by_cases hmem : ω ∈ Diff
      · rw [Set.indicator_of_mem hmem, mul_one]
        have hTu0 : 0 ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) :=
          unconstrainedPassageTime_nonneg d hd n hω
        have hTu_le : unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) :=
          unconstrainedPassageTime_le_constrainedPassageTime d hd hnk hω
        have hTc_le : constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) ≤ H ω :=
          constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)
        dsimp [D]
        rw [abs_of_nonneg (sub_nonneg.mpr hTu_le)]
        linarith
      · have heq : unconstrainedPassageTime d hd n (fun e ↦ t e ω) =
            constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) := by
          simpa [Diff] using hmem
        simp [D, heq, Set.indicator_of_notMem hmem]
    have hD_int : Integrable (D n) P :=
      ((integrable_constrainedPassageTime hd n (k n) ht_meas
        fun e ↦ (ht_sq e).integrable one_le_two).sub
        (integrable_unconstrainedPassageTime hd n ht_meas
          (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e)
          fun e ↦ (ht_sq e).integrable one_le_two)).abs
    have hProd_int : Integrable (fun ω ↦ H ω * Diff.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
      have hmul_eq : (fun ω ↦ H ω * Diff.indicator (fun _ ↦ (1 : ℝ)) ω) = Diff.indicator H := by
        ext ω; by_cases hmem : ω ∈ Diff <;> simp [hmem]
      rw [hmul_eq]
      exact (hH_lp.integrable one_le_two).indicator hDiff_meas
    have hD_le_int : ∫ ω, D n ω ∂P ≤ ∫ ω, H ω * Diff.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      integral_mono_ae hD_int hProd_int hae_le
    have hD_nn : 0 ≤ ∫ ω, D n ω ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    have hH2_le : ∫ ω, (H ω) ^ 2 ∂P ≤ (n : ℝ) ^ 2 * M₂ := by
      have hpt : ∀ ω, (H ω) ^ 2 ≤
          (n : ℝ) * ∑ i ∈ Finset.range n, (t (horizEdge d hd i) ω) ^ 2 := fun ω ↦ by
        simpa [H, Finset.card_range] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ t (horizEdge d hd i) ω))
      have hH2_int : Integrable (fun ω ↦ (H ω) ^ 2) P := by simpa using hH_lp.integrable_sq
      have hsum_int : Integrable (fun ω ↦
          (n : ℝ) * ∑ i ∈ Finset.range n, (t (horizEdge d hd i) ω) ^ 2) P :=
        (integrable_finsetSum _ fun i _ ↦ by
          simpa using (ht_sq (horizEdge d hd i)).integrable_sq).const_mul _
      calc ∫ ω, (H ω) ^ 2 ∂P
          ≤ ∫ ω, (n : ℝ) * ∑ i ∈ Finset.range n, (t (horizEdge d hd i) ω) ^ 2 ∂P :=
            integral_mono hH2_int hsum_int hpt
        _ = (n : ℝ) * ∑ i ∈ Finset.range n, ∫ ω, (t (horizEdge d hd i) ω) ^ 2 ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ by
              simpa using (ht_sq (horizEdge d hd i)).integrable_sq]
        _ ≤ (n : ℝ) * ∑ _i ∈ Finset.range n, M₂ := by
            gcongr with i _; exact hM₂_le (horizEdge d hd i)
        _ = (n : ℝ) ^ 2 * M₂ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h1_eq : ∫ ω, (Diff.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real Diff := by
      have hfun : (fun ω ↦ (Diff.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
          Diff.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hmem : ω ∈ Diff <;> simp [hmem]
      rw [hfun, integral_indicator_const _ hDiff_meas, smul_eq_mul, mul_one]
    have hP_le : P.real Diff ≤ C₃ / (n : ℝ) ^ (1 + ε) :=
      (htrunc (hn1.trans hnk) (hC₃n.trans hkn)).trans
        (div_le_div_of_nonneg_left hC₃.le (by positivity) hkn)
    rw [div_pow]
    calc (∫ ω, D n ω ∂P) ^ 2 / (n : ℝ) ^ 2
        ≤ (∫ ω, H ω * Diff.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hD_nn hD_le_int 2) (sq_nonneg _)
      _ ≤ ((n : ℝ) ^ 2 * M₂ * P.real Diff) / (n : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right (hcs.trans ?_) (sq_nonneg _)
          rw [h1_eq]
          exact mul_le_mul hH2_le le_rfl measureReal_nonneg (by positivity)
      _ = M₂ * P.real Diff := by field_simp [hn_pos.ne']
      _ ≤ M₂ * (C₃ / (n : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hP_le hM₂_nonneg
      _ = M₂ * C₃ / (n : ℝ) ^ (1 + ε) := by ring
  have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_tend
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Nat.cast_nonneg _))

/-- **Almost-sure convergence of the truncation gap (Theorem 1(b), Step 2)**: if
$k_n \ge n^{1+\varepsilon}$ for some $\varepsilon > 0$ eventually as $n \to \infty$, then
$(T_n(k_n) - T_n) / n \to 0$ almost surely as $n \to \infty$. -/
theorem tendsto_constrainedPassageTime_sub_unconstrainedPassageTime_div_ae {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
        unconstrainedPassageTime d hd n (fun e ↦ t e ω)) / (n : ℝ)) atTop (nhds 0) := by
  obtain ⟨C₃, hC₃, htrunc⟩ :=
    exists_measureReal_unconstrained_ne_constrained_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨N₀, hN₀⟩ := eventually_constrained_ge_const_mul hε hk C₃
  let s : ℕ → Set Ω := fun n ↦ {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
    constrainedPassageTime d hd n (k n) (fun e ↦ t e ω)}
  have hf_sum : Summable (fun n : ℕ ↦ C₃ / (n : ℝ) ^ (1 + ε)) :=
    summable_const_div_nat_rpow (by linarith) C₃
  have hbound : ∀ n ≥ N₀, P (s n) ≤ ENNReal.ofReal (C₃ / (n : ℝ) ^ (1 + ε)) := by
    intro n hn
    obtain ⟨hn1, hnk, hC₃n, hkn⟩ := hN₀ n hn
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      ((htrunc (hn1.trans hnk) (hC₃n.trans hkn)).trans
        (div_le_div_of_nonneg_left hC₃.le (by positivity) hkn))
  filter_upwards [ae_eventually_notMem_of_bound (fun _ ↦ by positivity) hf_sum hbound] with ω hω
  refine tendsto_nhds_of_eventually_eq (hω.mono fun n hn ↦ ?_)
  have heq : unconstrainedPassageTime d hd n (fun e ↦ t e ω) =
      constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) := by
    simpa [s] using hn
  simp [heq]

/-- **Theorem 1(b), second assertion (unconstrained passage time)**: under uniform non-atomicity at
$0$ and uniformly bounded second moments, if $k_n \ge n^{1+\varepsilon}$ for some $\varepsilon > 0$
eventually as $n \to \infty$ (the unconstrained conclusion itself does not depend on
$(k, \varepsilon)$), then $(T_n - \mathbb{E}[T_n]) / n \to 0$ almost surely as $n \to \infty$. -/
theorem tendsto_unconstrainedPassageTime_sub_expectation_div_ae_of_constraint {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε) ≤ (k n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        ∫ ω', unconstrainedPassageTime d hd n (fun e ↦ t e ω') ∂P) / (n : ℝ))
      atTop (nhds 0) := by
  have h1 := tendsto_constrainedPassageTime_sub_expectation_div_ae hd ht_meas ht_indep ht_pos
    ht_sq hμ₂ hε hk
  have h2 := tendsto_constrainedPassageTime_sub_unconstrainedPassageTime_div_ae hd ht_meas ht_indep
    ht_pos ht_sq hμ₂ hε hk
  have h3 := tendsto_integral_abs_constrainedPassageTime_sub_div hd ht_meas ht_indep ht_pos
    ht_sq hμ₂ hε hk
  have hdiff_exp : Tendsto (fun n : ℕ ↦
      (∫ ω', constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') ∂P -
        ∫ ω', unconstrainedPassageTime d hd n (fun e ↦ t e ω') ∂P) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h3 (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hc_int : Integrable (fun ω' ↦ constrainedPassageTime d hd n (k n) (fun e ↦ t e ω')) P :=
      integrable_constrainedPassageTime hd n (k n) ht_meas
        fun e ↦ (ht_sq e).integrable one_le_two
    have hu_int : Integrable (fun ω' ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω')) P :=
      integrable_unconstrainedPassageTime hd n ht_meas
        (fun e ↦ (ae_forall_nonneg_of_tendsto_iSup_le ht_pos).mono fun _ h ↦ h e)
        fun e ↦ (ht_sq e).integrable one_le_two
    have habs_le : |∫ ω', (constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') -
        unconstrainedPassageTime d hd n (fun e ↦ t e ω')) ∂P| ≤
        ∫ ω', |constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') -
          unconstrainedPassageTime d hd n (fun e ↦ t e ω')| ∂P :=
      abs_integral_le_integral_abs
    rw [integral_sub hc_int hu_int] at habs_le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right habs_le (Nat.cast_nonneg _)
  filter_upwards [h1, h2] with ω hω1 hω2
  have hcomb : Tendsto (fun n : ℕ ↦
      (constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
          ∫ ω', constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') ∂P) / (n : ℝ) -
        (constrainedPassageTime d hd n (k n) (fun e ↦ t e ω) -
          unconstrainedPassageTime d hd n (fun e ↦ t e ω)) / (n : ℝ) +
        (∫ ω', constrainedPassageTime d hd n (k n) (fun e ↦ t e ω') ∂P -
          ∫ ω', unconstrainedPassageTime d hd n (fun e ↦ t e ω') ∂P) / (n : ℝ))
      atTop (nhds ((0 - 0) + 0)) := (hω1.sub hω2).add hdiff_exp
  rw [sub_zero, add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  ring

/-- **Theorem 1(b), unconstrained almost-sure centering** (parameter-free corollary): under uniform
non-atomicity at $0$ and uniformly bounded second moments, $(T_n - \mathbb{E}[T_n]) / n \to 0$
almost surely as $n \to \infty$. -/
theorem tendsto_unconstrainedPassageTime_sub_expectation_div_ae {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (unconstrainedPassageTime d hd n (fun e ↦ t e ω) -
        ∫ ω', unconstrainedPassageTime d hd n (fun e ↦ t e ω') ∂P) / (n : ℝ))
      atTop (nhds 0) :=
  tendsto_unconstrainedPassageTime_sub_expectation_div_ae_of_constraint hd ht_meas ht_indep
    ht_pos ht_sq hμ₂ (ε := 1) zero_lt_one (k := fun n ↦ n ^ 2)
    (Eventually.of_forall fun n ↦ by norm_num)

end AlmostSureAsymptotics

end Papers.arxiv_2301_04800
