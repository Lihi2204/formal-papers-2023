module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2303_04728.Norms
public import Papers.arxiv_2303_04728.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotic Estimates for Power Sums, Cumulative Weights, and Lorentz Volume Radii

This module proves the deterministic asymptotic estimates needed for the volume-radius asymptotics
and downstream probabilistic limit theorems:
- Power-sum and harmonic-sum bounds (`exists_abs_sum_rpow_sub_le`,
  `exists_abs_harmonic_sub_log_le`, `exists_sum_rpow_Icc_le_of_lt_neg_one`),
- Cumulative weight asymptotics for `kappa q j` (`exists_abs_kappa_sub_le`,
  `exists_abs_kappa_top_sub_log_le`, `kappa_div_rpow_tendsto_one`, `kappa_top_div_log_tendsto_one`,
  `kappa_pos_bound`, `kappa_top_pos_bound`),
- Cesàro and iterated-logarithm average helpers (`tendsto_inv_mul_sum_Icc`,
  `tendsto_inv_mul_sum_log_sub_log`, `exists_abs_inv_mul_sum_log_log_sub_le`,
  `tendsto_inv_mul_sum_log_log_sub_log_log`),
- Volume-radius product asymptotics (`tendsto_two_mul_prod_inv_kappa_rpow_inv`).

## Source correspondence

Corresponds to the deterministic asymptotic estimates in Section 2 and Section 3.1 of Zakhar
Kabluchko, Joscha Prochno, and Mathias Sonnleitner, "A probabilistic approach to Lorentz balls
$\ell_{q,1}^n$" (`arXiv:2303.04728`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_04728

/-! ### 1. Summation Shifting and Cesàro Helpers -/

private lemma sum_Icc_one_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ, ih]

private lemma sum_Icc_one_split_bot {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, f i = f 1 + ∑ i ∈ Finset.Ico 1 n, f (i + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm, add_assoc]

private lemma sum_Icc_one_split_top {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, f i = (∑ i ∈ Finset.Ico 1 n, f i) + f n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hn]

private lemma sum_Icc_three_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ}
    (hn : 3 ≤ n) :
    ∑ i ∈ Finset.Icc 3 n, f i = f 3 + ∑ i ∈ Finset.Ico 3 n, f (i + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm, add_assoc]

private lemma sum_Icc_one_shift {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f (i + 1) = ∑ i ∈ Finset.Icc 2 (n + 1), f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]

private lemma sum_Icc_two_eq_add {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ}
    (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 2 n, f i = f 2 + ∑ i ∈ Finset.Icc 3 n, f i := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih, add_assoc]

/-- Cesàro limit for averages over `Finset.Icc 1 n`. -/
theorem tendsto_inv_mul_sum_Icc {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, u i) atTop (𝓝 l) := by
  simpa only [sum_Icc_one_eq_sum_range_succ, Function.comp_def] using
    (h.comp (tendsto_add_atTop_nat 1)).cesaro

private lemma exists_bounds_of_pos_of_tendsto_pos {u : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < u j) (hu : Tendsto u atTop (𝓝 L)) :
    ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ j : ℕ, 1 ≤ j → c₁ ≤ u j ∧ u j ≤ c₂ := by
  obtain ⟨N, hN⟩ :=
    (hu.eventually (Ioo_mem_nhds (half_lt_self hL) (lt_add_one L))).exists_forall_of_atTop
  let M := max N 1
  let S := Finset.Ico 1 (M + 1)
  have hS : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c₁ := min (L / 2) (S.inf' hS u)
  let c₂ := max (L + 1) (S.sup' hS u)
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hL) ((Finset.lt_inf'_iff hS).mpr fun j hj ↦
    hpos j (Finset.mem_Ico.mp hj).1)
  have hc₁_le : c₁ ≤ c₂ := by
    refine le_trans (min_le_left _ _) ?_
    exact le_trans (by linarith) (le_max_left _ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le, fun j hj ↦ ?_⟩
  by_cases hjM : j ≤ M
  · have hjS : j ∈ S := Finset.mem_Ico.mpr ⟨hj, by omega⟩
    exact ⟨(min_le_right _ _).trans (Finset.inf'_le u hjS),
      (Finset.le_sup' u hjS).trans (le_max_right _ _)⟩
  · have hjN : N ≤ j := by omega
    have hmem := hN j hjN
    exact ⟨(min_le_left _ _).trans hmem.1.le, hmem.2.le.trans (le_max_left _ _)⟩

/-! ### 2. Power-Sum and Harmonic-Sum Asymptotics -/

/-- Quantitative error bound comparing $\sum_{i=1}^n i^\alpha$ to
$(\alpha + 1)^{-1} n^{\alpha+1}$ for $\alpha > -1$ and $n \ge 1$. -/
theorem abs_sum_rpow_sub_le {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    |∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α - (α + 1)⁻¹ * (n : ℝ) ^ (α + 1)| ≤
      max 1 (α + 1)⁻¹ * (n : ℝ) ^ max 0 α := by
  have hα1 : 0 < α + 1 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt 0 α with h0 | hneg
  · have hmax : max 0 α = α := max_eq_right h0
    have hc : 1 ≤ max 1 (α + 1)⁻¹ := le_max_left _ _
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc (0 : ℝ) (0 + (n : ℕ))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow hx.1 hxy h0
    have hint_val : ∫ x in (0 : ℝ)..0 + (n : ℕ), x ^ α = (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) := by
      rw [zero_add, integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero, div_eq_inv_mul]
    have hlow : (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) ≤ ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α := by
      have h := hmono.integral_le_sum
      rw [hint_val] at h
      refine h.trans_eq ?_
      rw [sum_Icc_one_eq_sum_range_succ]
      simp [zero_add]
    have hmono1 : MonotoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℕ)) :=
      hmono.mono (Set.Icc_subset_Icc (by norm_num) (by simp))
    have hint1 : ∫ x in ((1 : ℕ) : ℝ)..(n : ℕ), x ^ α =
        (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) - (α + 1)⁻¹ := by
      rw [integral_rpow (Or.inl hα), Nat.cast_one, Real.one_rpow, div_eq_inv_mul, mul_sub, mul_one]
    have hup : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α ≤
        (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) + (n : ℝ) ^ α := by
      rw [sum_Icc_one_split_top _ hn]
      have hsum := hmono1.sum_le_integral_Ico hn
      rw [hint1] at hsum
      have hinv_pos : 0 < (α + 1)⁻¹ := inv_pos.mpr hα1
      linarith
    rw [hmax, abs_le]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ max 1 (α + 1)⁻¹ * (n : ℝ) ^ α :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
      linarith
    · have hpow_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_pos.le _
      calc ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α - (α + 1)⁻¹ * (n : ℝ) ^ (α + 1)
          ≤ (n : ℝ) ^ α := by linarith
        _ = 1 * (n : ℝ) ^ α := (one_mul _).symm
        _ ≤ max 1 (α + 1)⁻¹ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hc hpow_nn
  · have hmax : max 0 α = 0 := max_eq_left hneg.le
    have hc : (α + 1)⁻¹ ≤ max 1 (α + 1)⁻¹ := le_max_right _ _
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℕ)) := by
      intro x hx y hy hxy
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (by simpa using hx.1)
      exact Real.rpow_le_rpow_of_nonpos hx_pos hxy hneg.le
    have hint1 : ∫ x in ((1 : ℕ) : ℝ)..(n : ℕ), x ^ α =
        (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) - (α + 1)⁻¹ := by
      rw [integral_rpow (Or.inl hα), Nat.cast_one, Real.one_rpow, div_eq_inv_mul, mul_sub, mul_one]
    have hlow : (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) - (α + 1)⁻¹ ≤
        ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α := by
      have h := hanti.integral_le_sum_Ico hn
      rw [hint1] at h
      rw [sum_Icc_one_split_top _ hn]
      have hpow_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_pos.le _
      linarith
    have hup : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α ≤
        (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) + (1 - (α + 1)⁻¹) := by
      rw [sum_Icc_one_split_bot _ hn, Nat.cast_one, Real.one_rpow]
      have h := hanti.sum_le_integral_Ico hn
      rw [hint1] at h
      linarith
    have hinv_gt : 1 < (α + 1)⁻¹ := (one_lt_inv₀ hα1).mpr (by linarith)
    rw [hmax, Real.rpow_zero, mul_one, abs_le]
    refine ⟨?_, ?_⟩
    · linarith
    · linarith

/-- Sum-integral asymptotic for $\sum_{i=1}^n i^\alpha$ when $\alpha > -1$. -/
theorem exists_abs_sum_rpow_sub_le {α : ℝ} (hα : -1 < α) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      |∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α - (α + 1)⁻¹ * (n : ℝ) ^ (α + 1)| ≤
        c * (n : ℝ) ^ max 0 α :=
  ⟨max 1 (α + 1)⁻¹, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun _ hn ↦ abs_sum_rpow_sub_le hα hn⟩

/-- Quantitative error bound comparing the harmonic sum $\sum_{i=1}^n i^{-1}$ to $\log n$. -/
theorem abs_harmonic_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    |∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ - Real.log n| ≤ 1 := by
  have h_eq : ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [h_eq]
  have hlow : Real.log n ≤ (harmonic n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    exact (Real.log_le_log hn_pos hle).trans (by simpa using log_add_one_le_harmonic n)
  have hup : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  rw [abs_le]
  constructor <;> linarith

/-- Harmonic-sum logarithmic asymptotic $\bigl|\sum_{i=1}^n i^{-1} - \log n\bigr| \le c$. -/
theorem exists_abs_harmonic_sub_log_le :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → |∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ - Real.log n| ≤ c :=
  ⟨1, one_pos, fun _ hn ↦ abs_harmonic_sub_log_le hn⟩

/-- Uniform upper bound on $\sum_{i=1}^n i^\alpha$ for $\alpha < -1$. -/
theorem exists_sum_rpow_Icc_le_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ∃ C > 0, ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α ≤ C := by
  have hneg : 0 < -(α + 1) := by linarith
  let C : ℝ := 1 + (-(α + 1))⁻¹
  refine ⟨C, by dsimp only [C]; positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, C]
    positivity
  · rw [sum_Icc_one_split_bot _ hn, Nat.cast_one, Real.one_rpow]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℕ)) := by
      intro x hx y hy hxy
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (by simpa using hx.1)
      exact Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith)
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ((1 : ℕ) : ℝ) (n : ℕ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hn)]
      intro h0
      norm_num at h0
    have hint : ∫ x in ((1 : ℕ) : ℝ)..(n : ℕ), x ^ α =
        ((n : ℝ) ^ (α + 1) - 1) / (α + 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩), Nat.cast_one, Real.one_rpow]
    have hle : ∑ i ∈ Finset.Ico 1 n, ((i + 1 : ℕ) : ℝ) ^ α ≤
        ((n : ℝ) ^ (α + 1) - 1) / (α + 1) := by
      simpa only [hint] using hanti.sum_le_integral_Ico hn
    have hbound : ((n : ℝ) ^ (α + 1) - 1) / (α + 1) ≤ (-(α + 1))⁻¹ := by
      have hdiv : ((n : ℝ) ^ (α + 1) - 1) / (α + 1) =
          (1 - (n : ℝ) ^ (α + 1)) / (-(α + 1)) := by
        field_simp [hneg.ne']
        ring
      rw [hdiv, div_le_iff₀ hneg, inv_mul_cancel₀ hneg.ne']
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (α + 1)]
    dsimp only [C]
    linarith

/-! ### 3. Cumulative Weight Asymptotics for $\kappa_q(j)$ -/

/-- Asymptotic approximation of $\kappa_q(j)$ by $q j^{1/q}$ for $1 \le q < \infty$. -/
theorem exists_abs_kappa_sub_le_of_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → |kappa q j - q.toReal * (j : ℝ) ^ invExp q| ≤ c := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · refine ⟨1, one_pos, fun j _ ↦ ?_⟩
    simp [kappa_one_eq_natCast]
  · have hinv_pos : 0 < invExp q := invExp_pos (zero_lt_one.trans hq_gt).ne' hqt
    have hinv_lt : invExp q < 1 := invExp_lt_one hq_gt
    have hα : -1 < invExp q - 1 := by linarith
    obtain ⟨c, hc, hbound⟩ := exists_abs_sum_rpow_sub_le hα
    refine ⟨c, hc, fun j hj ↦ ?_⟩
    have hα_max : max 0 (invExp q - 1) = 0 := max_eq_left (by linarith)
    have hα_add : invExp q - 1 + 1 = invExp q := sub_add_cancel _ _
    have hα_inv : (invExp q - 1 + 1)⁻¹ = q.toReal := by
      rw [hα_add, invExp_eq_inv_toReal, inv_inv]
    have hspec := hbound j hj
    rw [← kappa_def, hα_inv, hα_add, hα_max, Real.rpow_zero, mul_one] at hspec
    exact hspec

/-- Asymptotic approximation of $\kappa_q(j)$ by $q j^{1/q}$ for $1 < q < \infty$. -/
theorem exists_abs_kappa_sub_le {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ⊤) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → |kappa q j - q.toReal * (j : ℝ) ^ invExp q| ≤ c :=
  exists_abs_kappa_sub_le_of_one_le hq.le hqt

/-- Quantitative error bound $|\kappa_\infty(j) - \log(j + 1)| \le 1$ for $j \ge 1$. -/
theorem abs_kappa_top_sub_log_le {j : ℕ} (hj : 1 ≤ j) :
    |kappa ⊤ j - Real.log (j + 1)| ≤ 1 := by
  rw [kappa_top_eq_harmonic]
  have h_eq : ∑ i ∈ Finset.Icc 1 j, (i : ℝ)⁻¹ = (harmonic j : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [h_eq]
  have hlow : Real.log (j + 1 : ℝ) ≤ (harmonic j : ℝ) := by
    simpa using log_add_one_le_harmonic j
  have hlog_le : Real.log (j : ℝ) ≤ Real.log (j + 1 : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hj) (by linarith)
  have hup : (harmonic j : ℝ) ≤ 1 + Real.log (j + 1 : ℝ) :=
    (harmonic_le_one_add_log j).trans (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic approximation of $\kappa_\infty(j)$ by $\log(j + 1)$. -/
theorem exists_abs_kappa_top_sub_log_le :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → |kappa ⊤ j - Real.log (j + 1)| ≤ c :=
  ⟨1, one_pos, fun _ hj ↦ abs_kappa_top_sub_log_le hj⟩

/-- Ratio limit $\kappa_q(j) / (q j^{1/q}) \to 1$ as $j \to \infty$ for $1 \le q < \infty$. -/
theorem kappa_div_rpow_tendsto_one {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    Tendsto (fun j : ℕ ↦ kappa q j / (q.toReal * (j : ℝ) ^ invExp q)) atTop (𝓝 1) := by
  obtain ⟨c, _, hbound⟩ := exists_abs_kappa_sub_le_of_one_le hq hqt
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hinv_pos : 0 < invExp q := invExp_pos hq0 hqt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ ↦ c / (q.toReal * (j : ℝ) ^ invExp q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_rpow_atTop hinv_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hq_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < (j : ℝ) ^ invExp q := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  have hden_pos : 0 < q.toReal * (j : ℝ) ^ invExp q := mul_pos hq_pos hj_pos
  rw [Real.norm_eq_abs, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right (hbound j hj) hden_pos.le

/-- Ratio limit $\kappa_\infty(j) / \log(j + 1) \to 1$ as $j \to \infty$. -/
theorem kappa_top_div_log_tendsto_one :
    Tendsto (fun j : ℕ ↦ kappa ⊤ j / Real.log (j + 1)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog_atTop : Tendsto (fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun j : ℕ ↦ (1 : ℝ) / Real.log (j + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hlog_pos : 0 < Real.log ((j : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
  rw [Real.norm_eq_abs, div_sub_one hlog_pos.ne', abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right (abs_kappa_top_sub_log_le hj) hlog_pos.le

/-- Two-sided equivalence $\kappa_q(j) \asymp_q j^{1/q}$ for $j \ge 1$ and $1 \le q < \infty$. -/
theorem kappa_pos_bound {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ j : ℕ, 1 ≤ j →
      c₁ * (j : ℝ) ^ invExp q ≤ kappa q j ∧ kappa q j ≤ c₂ * (j : ℝ) ^ invExp q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  let u : ℕ → ℝ := fun j ↦ kappa q j / (j : ℝ) ^ invExp q
  have hu_pos : ∀ j : ℕ, 1 ≤ j → 0 < u j := fun j hj ↦
    div_pos (kappa_pos q hj) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _)
  have hu_lim : Tendsto u atTop (𝓝 q.toReal) := by
    have h1 := (kappa_div_rpow_tendsto_one hq hqt).mul_const q.toReal
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j _
    simp only [u]
    field_simp [hq_pos.ne']
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbound⟩ := exists_bounds_of_pos_of_tendsto_pos hq_pos hu_pos hu_lim
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun j hj ↦ ?_⟩
  have hj_pos : 0 < (j : ℝ) ^ invExp q := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  obtain ⟨hl, hu⟩ := hbound j hj
  exact ⟨(le_div_iff₀ hj_pos).mp hl, (div_le_iff₀ hj_pos).mp hu⟩

/-- Two-sided equivalence $\kappa_\infty(j) \asymp \log(j + 1)$ for all $j \ge 1$. -/
theorem kappa_top_pos_bound :
    ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ j : ℕ, 1 ≤ j →
      c₁ * Real.log (j + 1) ≤ kappa ⊤ j ∧ kappa ⊤ j ≤ c₂ * Real.log (j + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1, 1 + (Real.log 2)⁻¹, one_pos, le_add_of_nonneg_right (by positivity), fun j hj ↦ ?_⟩
  have h1j : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hlog_le : Real.log 2 ≤ Real.log ((j : ℝ) + 1) := Real.log_le_log zero_lt_two h1j
  have hlog_pos : 0 < Real.log ((j : ℝ) + 1) := lt_of_lt_of_le hlog2 hlog_le
  have hkappa_ge : Real.log ((j : ℝ) + 1) ≤ kappa ⊤ j := by
    rw [kappa_top_eq_harmonic]
    have h_eq : ∑ i ∈ Finset.Icc 1 j, (i : ℝ)⁻¹ = (harmonic j : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    rw [h_eq]
    simpa using log_add_one_le_harmonic j
  have hkappa_le : kappa ⊤ j ≤ Real.log ((j : ℝ) + 1) + 1 := by
    have h := abs_kappa_top_sub_log_le hj
    linarith [(abs_le.mp h).2]
  have hone_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((j : ℝ) + 1) := by
    conv_lhs => rw [← inv_mul_cancel₀ hlog2.ne']
    exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog2.le)
  refine ⟨by linarith, ?_⟩
  calc kappa ⊤ j ≤ Real.log ((j : ℝ) + 1) + 1 := hkappa_le
    _ ≤ Real.log ((j : ℝ) + 1) + (Real.log 2)⁻¹ * Real.log ((j : ℝ) + 1) := by linarith
    _ = (1 + (Real.log 2)⁻¹) * Real.log ((j : ℝ) + 1) := by ring

/-- Convergence of $\kappa_\infty(n) - \log n$ to the Euler--Mascheroni constant $\gamma$. -/
theorem tendsto_kappa_top_sub_log :
    Tendsto (fun n : ℕ ↦ kappa ⊤ n - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have heq : (fun n : ℕ ↦ kappa ⊤ n - Real.log n) = fun n : ℕ ↦ (harmonic n : ℝ) - Real.log n := by
    ext n
    simp [kappa_top_eq_harmonic, harmonic_eq_sum_Icc]
  rw [heq]
  exact Real.tendsto_harmonic_sub_log

/-! ### 4. Logarithmic Averages and Volume Radius Asymptotics -/

/-- Bounds on $n^{-1} \sum_{i=1}^n \log i$ for $n \ge 1$. -/
theorem inv_mul_sum_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - 1 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i ≤ Real.log n - 1 + (Real.log n + 1) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hIoc_eq : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext i
    simp [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
  have hlow_sum : (n : ℝ) * Real.log n - n ≤ ∑ i ∈ Finset.Icc 1 n, Real.log i := by
    rw [← hIoc_eq]
    exact Real.le_sum_log_nat n
  have hup_sum : ∑ i ∈ Finset.Icc 1 n, Real.log i ≤
      (n : ℝ) * Real.log n - n + Real.log n + 1 := by
    have hsum := Real.sum_log_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    rw [Nat.floor_natCast, hIoc_eq] at hsum
    exact hsum
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlow_sum (inv_nonneg.mpr hn_pos.le)
    refine le_trans ?_ h1
    field_simp [hn_pos.ne']
    ring_nf
    exact le_rfl
  · have h2 := mul_le_mul_of_nonneg_left hup_sum (inv_nonneg.mpr hn_pos.le)
    refine h2.trans ?_
    field_simp [hn_pos.ne']
    ring_nf
    exact le_rfl

/-- Convergence $n^{-1} \sum_{i=1}^n \log i - \log n \to -1$ as $n \to \infty$. -/
theorem tendsto_inv_mul_sum_log_sub_log :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i - Real.log n)
      atTop (𝓝 (-1)) := by
  have h0 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i - (Real.log n - 1)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (Real.log n + 1) / n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 := (h1.add h2).comp tendsto_natCast_atTop_atTop
      rw [add_zero] at h3
      refine h3.congr (fun n ↦ ?_)
      simp [add_div]
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact sub_nonneg.mpr (inv_mul_sum_log_bounds hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [(inv_mul_sum_log_bounds hn).2]
  have h1 := h0.sub_const 1
  rw [zero_sub] at h1
  refine h1.congr (fun n ↦ ?_)
  ring

private lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

private lemma integral_inv_log_le {n : ℕ} (hn : 3 ≤ n) :
    ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ ≤ (4 / Real.log 3 + 2) * n / Real.log n := by
  have hlog3 : 1 < Real.log 3 := log_three_gt_one
  have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans hlog3
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hn_ge3)
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ (Real.log x)⁻¹) (Set.Icc 3 n) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hx_log : Real.log x ≠ 0 :=
      (lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)).ne'
    exact (Real.continuousAt_log hx_pos.ne').inv₀ hx_log |>.continuousWithinAt
  have hint_full : IntervalIntegrable (fun x : ℝ ↦ (Real.log x)⁻¹) volume 3 n :=
    hcont_inv.intervalIntegrable_of_Icc hn_ge3
  rcases lt_or_ge n 9 with hn9 | hn9
  · have hbound : ∀ x ∈ Set.Icc (3 : ℝ) n, (Real.log x)⁻¹ ≤ (Real.log 3)⁻¹ := fun x hx ↦
      inv_anti₀ hlog3_pos (Real.log_le_log (by norm_num) hx.1)
    have hint_le : ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ ≤ ((n : ℝ) - 3) * (Real.log 3)⁻¹ := by
      calc ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹
          ≤ ∫ _ in (3 : ℝ)..n, (Real.log 3)⁻¹ :=
            intervalIntegral.integral_mono_on hn_ge3 hint_full intervalIntegrable_const hbound
        _ = ((n : ℝ) - 3) * (Real.log 3)⁻¹ := by simp [intervalIntegral.integral_const]
    have hlogn_le : Real.log n ≤ 4 := by
      have hn9_real : (n : ℝ) ≤ 9 := by exact_mod_cast hn9.le
      have hlog9 : Real.log 9 = Real.log (3 * 3) := by norm_num
      have hlog3_le : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      calc Real.log n ≤ Real.log 9 := Real.log_le_log (by positivity) hn9_real
        _ = Real.log 3 + Real.log 3 := by rw [hlog9, Real.log_mul (by norm_num) (by norm_num)]
        _ ≤ 4 := by linarith
    calc ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹
        ≤ (n : ℝ) * (Real.log 3)⁻¹ :=
          hint_le.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlog3_pos.le))
      _ = (n : ℝ) * (Real.log 3)⁻¹ * Real.log n / Real.log n := by
          field_simp [hlogn_pos.ne']
      _ ≤ (n : ℝ) * (Real.log 3)⁻¹ * 4 / Real.log n := by
          gcongr
      _ ≤ (4 / Real.log 3 + 2) * n / Real.log n := by
          have h1 : (n : ℝ) * (Real.log 3)⁻¹ * 4 ≤ (4 / Real.log 3 + 2) * n := by
            have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have h2n : (0 : ℝ) ≤ 2 * n := by positivity
            have heq : (n : ℝ) * (Real.log 3)⁻¹ * 4 = (4 / Real.log 3) * n := by ring
            rw [heq, add_mul]
            linarith
          exact div_le_div_of_nonneg_right h1 hlogn_pos.le
  · let s : ℝ := Real.sqrt n
    have hs_ge3 : 3 ≤ s := by
      have h3 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h3]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn9)
    have hs_pos : 0 < s := by linarith
    have hs_le_n : s ≤ n := by
      have hn1 : (1 : ℝ) ≤ n := by linarith
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by nlinarith⟩
    have hsplit : ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ =
        (∫ x in (3 : ℝ)..s, (Real.log x)⁻¹) + ∫ x in s..n, (Real.log x)⁻¹ := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_n⟩)))
      · exact hint_full.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_n⟩)) Set.right_mem_uIcc)
    have hint1 : ∫ x in (3 : ℝ)..s, (Real.log x)⁻¹ ≤ s * (Real.log 3)⁻¹ := by
      have hi1 := hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_n⟩)))
      have hbound1 : ∀ x ∈ Set.Icc (3 : ℝ) s, (Real.log x)⁻¹ ≤ (Real.log 3)⁻¹ := fun x hx ↦
        inv_anti₀ hlog3_pos (Real.log_le_log (by norm_num) hx.1)
      calc ∫ x in (3 : ℝ)..s, (Real.log x)⁻¹
          ≤ ∫ _ in (3 : ℝ)..s, (Real.log 3)⁻¹ :=
            intervalIntegral.integral_mono_on hs_ge3 hi1 intervalIntegrable_const hbound1
        _ = (s - 3) * (Real.log 3)⁻¹ := by simp [intervalIntegral.integral_const]
        _ ≤ s * (Real.log 3)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlog3_pos.le)
    have hlogs : Real.log s = (1 / 2 : ℝ) * Real.log n := by
      rw [show s = (n : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow n,
        Real.log_rpow (by positivity)]
    have hlogs_pos : 0 < Real.log s := by
      rw [hlogs]
      positivity
    have hint2 : ∫ x in s..n, (Real.log x)⁻¹ ≤ ((n : ℝ) - s) * (2 / Real.log n) := by
      have hi2 := hint_full.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_n⟩)) Set.right_mem_uIcc)
      have hbound2 : ∀ x ∈ Set.Icc s n, (Real.log x)⁻¹ ≤ 2 / Real.log n := fun x hx ↦ by
        have hle := inv_anti₀ hlogs_pos (Real.log_le_log hs_pos hx.1)
        refine hle.trans_eq ?_
        rw [hlogs]
        field_simp [hlogn_pos.ne']
      calc ∫ x in s..n, (Real.log x)⁻¹
          ≤ ∫ _ in s..n, 2 / Real.log n :=
            intervalIntegral.integral_mono_on hs_le_n hi2 intervalIntegrable_const hbound2
        _ = ((n : ℝ) - s) * (2 / Real.log n) := by
            simp [intervalIntegral.integral_const, mul_div_assoc']
    have hlog_le_sqrt : Real.log n ≤ 2 * s := by
      have h1 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
      rw [hlogs] at h1
      linarith
    have hs_bound : s * (Real.log 3)⁻¹ ≤ (2 / Real.log 3) * n / Real.log n := by
      have hs_sq : s * s = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      rw [le_div_iff₀ hlogn_pos]
      calc s * (Real.log 3)⁻¹ * Real.log n
          ≤ s * (Real.log 3)⁻¹ * (2 * s) := by gcongr
        _ = (2 / Real.log 3) * (s * s) := by ring
        _ = (2 / Real.log 3) * n := by rw [hs_sq]
    have hrem : ((n : ℝ) - s) * (2 / Real.log n) ≤ 2 * n / Real.log n := by
      have hnn : (n : ℝ) - s ≤ n := by linarith
      calc ((n : ℝ) - s) * (2 / Real.log n)
          ≤ (n : ℝ) * (2 / Real.log n) :=
            mul_le_mul_of_nonneg_right hnn (by positivity)
        _ = 2 * n / Real.log n := by ring
    calc ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹
        = (∫ x in (3 : ℝ)..s, (Real.log x)⁻¹) + ∫ x in s..n, (Real.log x)⁻¹ := hsplit
      _ ≤ (2 / Real.log 3) * n / Real.log n + 2 * n / Real.log n :=
          add_le_add (hint1.trans hs_bound) (hint2.trans hrem)
      _ = (2 / Real.log 3 + 2) * n / Real.log n := by ring
      _ ≤ (4 / Real.log 3 + 2) * n / Real.log n := by
          have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          gcongr
          linarith

/-- Quantitative $O(1 / \log n)$ approximation of $n^{-1} \sum_{i=3}^n \log(\log i)$ by
$\log(\log n)$ for $n \ge 3$. -/
theorem exists_abs_inv_mul_sum_log_log_sub_le :
    ∃ c > 0, ∀ n : ℕ, 3 ≤ n →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) - Real.log (Real.log n)| ≤
        c / Real.log n := by
  have hlog3 : 1 < Real.log 3 := log_three_gt_one
  have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans hlog3
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3
  let c : ℝ := 3 * Real.log (Real.log 3) + (4 / Real.log 3 + 2)
  refine ⟨c, by dsimp only [c]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hn_ge3)
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.log (Real.log x)) (Set.Icc (3 : ℝ) n) := by
    intro x hx y hy hxy
    have hx_log : 0 < Real.log x := lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)
    exact Real.log_le_log hx_log (Real.log_le_log (by linarith [hx.1]) hxy)
  have hup : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) ≤ Real.log (Real.log n) := by
    have hterm : ∀ i ∈ Finset.Icc 3 n, Real.log (Real.log i) ≤ Real.log (Real.log n) := fun i hi ↦
      hmono ⟨by exact_mod_cast (Finset.mem_Icc.mp hi).1, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩
        ⟨hn_ge3, le_rfl⟩ (by exact_mod_cast (Finset.mem_Icc.mp hi).2)
    have hsum_le : ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) ≤
        ((Finset.Icc 3 n).card : ℝ) * Real.log (Real.log n) := by
      calc ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i)
          ≤ ∑ _i ∈ Finset.Icc 3 n, Real.log (Real.log n) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 3 n).card : ℝ) * Real.log (Real.log n) := by simp
    have hcard_le : ((Finset.Icc 3 n).card : ℝ) ≤ n := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : n + 1 - 3 ≤ n)
    have hlln_nn : 0 ≤ Real.log (Real.log n) :=
      hll3_pos.le.trans (hmono ⟨le_rfl, hn_ge3⟩ ⟨hn_ge3, le_rfl⟩ hn_ge3)
    have hmul : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) ≤
        (n : ℝ)⁻¹ * ((n : ℝ) * Real.log (Real.log n)) := by
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hlln_nn)) (inv_nonneg.mpr hn_pos.le)
    simpa [inv_mul_cancel_left₀ hn_pos.ne'] using hmul
  have hint_le_sum : ∫ x in (3 : ℝ)..n, Real.log (Real.log x) ≤
      ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) := by
    have hcmp := hmono.integral_le_sum_Ico (a := 3) (b := n) hn
    rw [Nat.cast_ofNat] at hcmp
    have hshift : ∑ i ∈ Finset.Ico 3 n, Real.log (Real.log ((i + 1 : ℕ) : ℝ)) ≤
        ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) := by
      rw [sum_Icc_three_eq (fun k : ℕ ↦ Real.log (Real.log k)) hn]
      norm_num
      exact hll3_pos.le
    exact hcmp.trans hshift
  have hderiv : ∀ x ∈ Set.uIcc (3 : ℝ) n,
      HasDerivAt (fun t : ℝ ↦ t * Real.log (Real.log t))
        (Real.log (Real.log x) + (Real.log x)⁻¹) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hn_ge3] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hx_log : Real.log x ≠ 0 :=
      (lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)).ne'
    have hll : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) (x⁻¹ / Real.log x) x :=
      (hasDerivAt_log hx_pos.ne').log hx_log
    have hprod := (hasDerivAt_id x).mul hll
    refine hprod.congr_deriv ?_
    simp only [id_eq, one_mul]
    rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
  have hcont_ll : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log x)) (Set.Icc 3 n) :=
    fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hx_log : Real.log x ≠ 0 :=
        (lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)).ne'
      exact ((Real.continuousAt_log hx_log).comp
        (Real.continuousAt_log hx_pos.ne')).continuousWithinAt
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ (Real.log x)⁻¹) (Set.Icc 3 n) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hx_log : Real.log x ≠ 0 :=
      (lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)).ne'
    exact ((Real.continuousAt_log hx_pos.ne').inv₀ hx_log).continuousWithinAt
  have hint_ll : IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.log x)) volume 3 n :=
    hcont_ll.intervalIntegrable_of_Icc hn_ge3
  have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (Real.log x)⁻¹) volume 3 n :=
    hcont_inv.intervalIntegrable_of_Icc hn_ge3
  have hftc : (∫ x in (3 : ℝ)..n, Real.log (Real.log x)) + ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ =
      (n : ℝ) * Real.log (Real.log n) - 3 * Real.log (Real.log 3) := by
    rw [← intervalIntegral.integral_add hint_ll hint_inv]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_ll.add hint_inv)
  have hlow_sum : (n : ℝ) * Real.log (Real.log n) - 3 * Real.log (Real.log 3) -
      ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ ≤ ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) := by
    linarith [hint_le_sum, hftc]
  have hlogn_le_n : Real.log n ≤ n :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hinv_n_le : (n : ℝ)⁻¹ ≤ 1 / Real.log n := by
    rw [one_div, inv_le_inv₀ hn_pos hlogn_pos]
    exact hlogn_le_n
  have hli := integral_inv_log_le hn
  have hlow : Real.log (Real.log n) - c / Real.log n ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) := by
    have hmul := mul_le_mul_of_nonneg_left hlow_sum (inv_nonneg.mpr hn_pos.le)
    have h1 : (n : ℝ)⁻¹ * (3 * Real.log (Real.log 3)) ≤ 3 * Real.log (Real.log 3) / Real.log n := by
      rw [div_eq_mul_inv, mul_comm (3 * Real.log (Real.log 3)) (Real.log n)⁻¹]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv_n_le) (by positivity)
    have h2 : (n : ℝ)⁻¹ * ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ ≤
        (4 / Real.log 3 + 2) / Real.log n := by
      calc (n : ℝ)⁻¹ * ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹
          ≤ (n : ℝ)⁻¹ * ((4 / Real.log 3 + 2) * n / Real.log n) :=
            mul_le_mul_of_nonneg_left hli (inv_nonneg.mpr hn_pos.le)
        _ = (4 / Real.log 3 + 2) / Real.log n := by
            field_simp [hn_pos.ne', hlogn_pos.ne']
    have h3 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log (Real.log n) - 3 * Real.log (Real.log 3) -
        ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹) =
        Real.log (Real.log n) - (n : ℝ)⁻¹ * (3 * Real.log (Real.log 3)) -
          (n : ℝ)⁻¹ * ∫ x in (3 : ℝ)..n, (Real.log x)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [h3] at hmul
    have hc_eq : c / Real.log n = 3 * Real.log (Real.log 3) / Real.log n +
        (4 / Real.log 3 + 2) / Real.log n := by
      simp only [c, add_div]
    linarith
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  have hc_pos : 0 ≤ c / Real.log n := div_nonneg (by dsimp only [c]; positivity) hlogn_pos.le
  linarith

/-- Convergence $n^{-1} \sum_{i=3}^n \log(\log i) - \log(\log n) \to 0$ as $n \to \infty$. -/
theorem tendsto_inv_mul_sum_log_log_sub_log_log :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) - Real.log (Real.log n))
      atTop (𝓝 0) := by
  obtain ⟨c, _, hbound⟩ := exists_abs_inv_mul_sum_log_log_sub_le
  have hlim : Tendsto (fun n : ℕ ↦ c / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn
  simpa only [sub_zero, Real.norm_eq_abs] using hbound n hn

/-- Asymptotic volume-radius convergence for the $n$-th root of $2^n \prod_{i=1}^n \kappa_q(i)^{-1}$
when $1 \le q < \infty$. -/
theorem tendsto_two_mul_prod_inv_kappa_rpow_inv_of_ne_top {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦
      ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) ^ (n : ℝ)⁻¹ /
        ((2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)))
      atTop (𝓝 1) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  let err : ℕ → ℝ := fun n ↦
    -((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log (kappa q i / (q.toReal * (i : ℝ) ^ invExp q))) -
      q.toReal⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i - Real.log n + 1)
  have herr_cesaro : Tendsto
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log (kappa q i / (q.toReal * (i : ℝ) ^ invExp q)))
      atTop (𝓝 0) := by
    refine tendsto_inv_mul_sum_Icc ?_
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (kappa_div_rpow_tendsto_one hq hqt)
  have herr_stirling : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i - Real.log n + 1)
      atTop (𝓝 0) := by
    simpa using tendsto_inv_mul_sum_log_sub_log.add_const 1
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using herr_cesaro.neg.sub (herr_stirling.const_mul q.toReal⁻¹)
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (err n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp herr_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkappa_pos : ∀ i ∈ Finset.Icc 1 n, 0 < kappa q i := fun i hi ↦
    kappa_pos q (Finset.mem_Icc.mp hi).1
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ :=
    Finset.prod_pos fun i hi ↦ inv_pos.mpr (hkappa_pos i hi)
  have hP_pos : 0 < (2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ :=
    mul_pos (pow_pos two_pos n) hprod_pos
  have hpow_pos : 0 < ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) ^ (n : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos hP_pos _
  have hD_pos : 0 < (2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q) :=
    mul_pos (mul_pos (div_pos two_pos hq_pos) (Real.exp_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have hratio_pos : 0 < ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) ^ (n : ℝ)⁻¹ /
      ((2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)) := div_pos hpow_pos hD_pos
  rw [← Real.exp_log hratio_pos]
  congr 1
  rw [Real.log_div hpow_pos.ne' hD_pos.ne', Real.log_rpow hP_pos,
    Real.log_mul (pow_pos two_pos n).ne' hprod_pos.ne', Real.log_pow,
    Real.log_prod (fun i hi ↦ (inv_pos.mpr (hkappa_pos i hi)).ne')]
  simp_rw [Real.log_inv]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, mul_sub,
    ← mul_assoc (n : ℝ)⁻¹ (n : ℝ) (Real.log 2), inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hlogD : Real.log ((2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)) =
      Real.log 2 - Real.log q.toReal + q.toReal⁻¹ - q.toReal⁻¹ * Real.log n := by
    rw [Real.log_mul (mul_pos (div_pos two_pos hq_pos) (Real.exp_pos _)).ne'
        (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_mul (div_pos two_pos hq_pos).ne' (Real.exp_pos _).ne',
      Real.log_div two_pos.ne' hq_pos.ne', Real.log_exp, Real.log_rpow hn_pos,
      invExp_eq_inv_toReal q, neg_mul, ← sub_eq_add_neg]
  have hsum_split : ∑ i ∈ Finset.Icc 1 n, Real.log (kappa q i) =
      (∑ i ∈ Finset.Icc 1 n, Real.log (kappa q i / (q.toReal * (i : ℝ) ^ invExp q))) +
        (n : ℝ) * Real.log q.toReal + q.toReal⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log i := by
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        Real.log (kappa q i) =
          Real.log (kappa q i / (q.toReal * (i : ℝ) ^ invExp q)) +
            (Real.log q.toReal + q.toReal⁻¹ * Real.log i) := fun i hi ↦ by
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
      have hir_pos : 0 < (i : ℝ) ^ invExp q := Real.rpow_pos_of_pos hi_pos _
      have hden_pos : 0 < q.toReal * (i : ℝ) ^ invExp q := mul_pos hq_pos hir_pos
      rw [Real.log_div (hkappa_pos i hi).ne' hden_pos.ne',
        Real.log_mul hq_pos.ne' hir_pos.ne', Real.log_rpow hi_pos, invExp_eq_inv_toReal q]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
      ← Finset.mul_sum, add_assoc]
  rw [hlogD, hsum_split, mul_add, mul_add, ← mul_assoc (n : ℝ)⁻¹ (n : ℝ) (Real.log q.toReal),
    inv_mul_cancel₀ hn_pos.ne', one_mul]
  dsimp only [err]
  ring

/-- Asymptotic volume-radius convergence for the $n$-th root of
$2^n \prod_{i=1}^n \kappa_\infty(i)^{-1}$. -/
theorem tendsto_two_mul_prod_inv_kappa_rpow_inv_top :
    Tendsto (fun n : ℕ ↦
      ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa ⊤ i)⁻¹) ^ (n : ℝ)⁻¹ /
        (2 * (Real.log n)⁻¹))
      atTop (𝓝 1) := by
  let err : ℕ → ℝ := fun n ↦
    -((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log (kappa ⊤ i / Real.log (i + 1))) -
      (n : ℝ)⁻¹ * Real.log (Real.log 2) -
      (n : ℝ)⁻¹ * Real.log (Real.log (n + 1)) -
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i) - Real.log (Real.log n))
  have herr_cesaro : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.log (kappa ⊤ i / Real.log (i + 1)))
      atTop (𝓝 0) := by
    refine tendsto_inv_mul_sum_Icc ?_
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp kappa_top_div_log_tendsto_one
  have herr_const : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.log 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [one_div, zero_mul] using hdiv.mul_const (Real.log (Real.log 2))
  have herr_tail : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.log (n + 1))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      have h2 : Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        field_simp [(by linarith : x ≠ 0)]
      have h3 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
        have hmul := h1.mul h2
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : x ≠ 0 := by linarith
        have hx1 : x + 1 ≠ 0 := by linarith
        field_simp [hx0, hx1]
      exact h3.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
      have hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 1)) :=
        (Real.log_pos (log_three_gt_one.trans_le (Real.log_le_log (by norm_num) h3))).le
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hle : Real.log (Real.log ((n : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using
      ((herr_cesaro.neg.sub herr_const).sub herr_tail).sub tendsto_inv_mul_sum_log_log_sub_log_log
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (err n)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp herr_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlogn_pos : 0 < Real.log n :=
    lt_of_lt_of_le (zero_lt_one.trans log_three_gt_one)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hkappa_pos : ∀ i ∈ Finset.Icc 1 n, 0 < kappa ⊤ i := fun i hi ↦
    kappa_pos ⊤ (Finset.mem_Icc.mp hi).1
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 n, (kappa ⊤ i)⁻¹ :=
    Finset.prod_pos fun i hi ↦ inv_pos.mpr (hkappa_pos i hi)
  have hP_pos : 0 < (2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa ⊤ i)⁻¹ :=
    mul_pos (pow_pos two_pos n) hprod_pos
  have hpow_pos : 0 < ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa ⊤ i)⁻¹) ^ (n : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos hP_pos _
  have hD_pos : 0 < 2 * (Real.log n)⁻¹ := mul_pos two_pos (inv_pos.mpr hlogn_pos)
  have hratio_pos : 0 < ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa ⊤ i)⁻¹) ^ (n : ℝ)⁻¹ /
      (2 * (Real.log n)⁻¹) := div_pos hpow_pos hD_pos
  rw [← Real.exp_log hratio_pos]
  congr 1
  rw [Real.log_div hpow_pos.ne' hD_pos.ne', Real.log_rpow hP_pos,
    Real.log_mul (pow_pos two_pos n).ne' hprod_pos.ne', Real.log_pow,
    Real.log_prod (fun i hi ↦ (inv_pos.mpr (hkappa_pos i hi)).ne')]
  simp_rw [Real.log_inv]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, mul_sub,
    ← mul_assoc (n : ℝ)⁻¹ (n : ℝ) (Real.log 2), inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hlogD : Real.log (2 * (Real.log n)⁻¹) = Real.log 2 - Real.log (Real.log n) := by
    rw [Real.log_mul two_pos.ne' (inv_pos.mpr hlogn_pos).ne', Real.log_inv, ← sub_eq_add_neg]
  have hsum_split : ∑ i ∈ Finset.Icc 1 n, Real.log (kappa ⊤ i) =
      (∑ i ∈ Finset.Icc 1 n, Real.log (kappa ⊤ i / Real.log (i + 1))) +
        (Real.log (Real.log 2) + (∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i)) +
          Real.log (Real.log (n + 1))) := by
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        Real.log (kappa ⊤ i) =
          Real.log (kappa ⊤ i / Real.log (i + 1)) + Real.log (Real.log (i + 1)) := fun i hi ↦ by
      have hi_pos : (2 : ℝ) ≤ (i : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hi).1
      have hlog_pos : 0 < Real.log ((i : ℝ) + 1) :=
        lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hi_pos)
      rw [Real.log_div (hkappa_pos i hi).ne' hlog_pos.ne', sub_add_cancel]
    have hshift : ∑ i ∈ Finset.Icc 1 n, Real.log (Real.log ((i : ℝ) + 1)) =
        Real.log (Real.log 2) + (∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i)) +
          Real.log (Real.log (n + 1)) := by
      have h1 := sum_Icc_one_shift (fun k : ℕ ↦ Real.log (Real.log k)) n
      have h2 := sum_Icc_two_eq_add (fun k : ℕ ↦ Real.log (Real.log k)) (by omega : 2 ≤ n)
      calc ∑ i ∈ Finset.Icc 1 n, Real.log (Real.log ((i : ℝ) + 1))
          = ∑ i ∈ Finset.Icc 1 n, Real.log (Real.log ((i + 1 : ℕ) : ℝ)) := by norm_cast
        _ = ∑ i ∈ Finset.Icc 2 (n + 1), Real.log (Real.log i) := h1
        _ = (∑ i ∈ Finset.Icc 2 n, Real.log (Real.log i)) +
              Real.log (Real.log ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_Icc_succ_top (by omega) (fun k : ℕ ↦ Real.log (Real.log k))
        _ = Real.log (Real.log 2) + (∑ i ∈ Finset.Icc 3 n, Real.log (Real.log i)) +
              Real.log (Real.log (n + 1)) := by
            rw [h2]
            norm_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hshift]
  rw [hlogD, hsum_split]
  dsimp only [err]
  ring

/-- Unified asymptotic volume-radius convergence for the $n$-th root of
$2^n \prod_{i=1}^n \kappa_q(i)^{-1}$ across all $1 \le q \le \infty$. -/
theorem tendsto_two_mul_prod_inv_kappa_rpow_inv {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ ↦
      ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) ^ (n : ℝ)⁻¹ /
        (if q = ⊤ then 2 * (Real.log n)⁻¹
          else (2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)))
      atTop (𝓝 1) := by
  by_cases hqt : q = ⊤
  · subst hqt
    simpa only [↓reduceIte] using tendsto_two_mul_prod_inv_kappa_rpow_inv_top
  · simp only [hqt, ↓reduceIte]
    exact tendsto_two_mul_prod_inv_kappa_rpow_inv_of_ne_top hq hqt

end Papers.arxiv_2303_04728
