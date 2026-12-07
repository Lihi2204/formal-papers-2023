module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.LimitingWidth

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Outer Fan Enclosure and Concentration Events for Betting CIs (arXiv:2310.01547, App. B.1–B.2)

Formalizes Appendix B.1 (`lemma:betting-CI-1`) and Appendix B.2 (`lemma:betting-CI-2`) from
Shekhar and Ramdas (2023, arXiv:2310.01547v2):
- Fan-inequality outer enclosure `bettingCI ⊆ fanCI` and `O(1/√n)` limiting-width bound `2 c₁`
  (`lemma_betting_CI_1`, `lemma_betting_CI_1_trunc`).
- Concentration of the empirical mean, empirical variance, and PrPl-EB weighted mean
  `weightedSampleMean` with summable failure probability `8 / t^2` (`lemma_betting_CI_2`).

Band enclosure (`lemma:betting-CI-3`), Theorem 1 (`prop:betting-CI-vs-EB-CI`), and the §2.1
first-order ordering chain live in `LimitingWidthBettingChain`.

## Source correspondence

* `lemma:betting-CI-1`: `fanHalfWidth`, `fanCI`, `bettingLimC1`, `bettingCI_subset_fanCI`,
  `firstOrderWidth_fanCI`, `firstOrderWidth_fanCI_trunc`, `lemma_betting_CI_1`,
  `lemma_betting_CI_1_trunc`.
* `lemma:betting-CI-2`: `weightedSampleMean`, `weightedSampleMean_eq_prplMean`, `bettingConstE3`,
  `eventE1`, `eventE2`, `eventE3`, `eventE`, `lemma_betting_CI_2`.

## Formalization notes

* `lemma:betting-CI-1` (`newMain.tex:707`, `843`, `847`, `854`) omits the factor `4` before `ψ_E`
  in `C_n^†`, and `newMain.tex:711` defines `c₁ = √(log(2/α)/2) (σ + 1/σ)` while
  `newMain.tex:873` compares `limsup √n |C_n^bet|` with `2 c₁`; formalized with the exact
  `4 * ψ_E` enclosure `fanCI` and limiting width `2 * bettingLimC1 σ α`.
* `lemma:betting-CI-2` (`newMain.tex:725`, `896`) states `O((1/σ²) √(log t / t))` informally
  and mixes `μ` with `μ̂_t`; formalized on `|weightedSampleMean X t ω - sampleMeanPrefix X t ω|`
  with an explicit constant `bettingConstE3 σ² / σ²` yielding `P(E_t^c) ≤ 8 / t^2` for `t ≥ 1`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 0. Auxiliary probability and calculus lemmas -/

private lemma memLp_two_of_ae_mem_Icc' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) : MemLp Y 2 P :=
  MemLp.of_bound hY.aestronglyMeasurable 1
    (hY01.mono fun _ hω ↦ by rw [Real.norm_of_nonneg hω.1]; exact hω.2)

private lemma variance_le_one_fourth_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) : variance Y P ≤ 1 / 4 := by
  have hL2 := memLp_two_of_ae_mem_Icc' hY hY01
  have hsq : ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, Y ω ∂P := integral_mono_ae hL2.integrable_sq
    (hL2.integrable one_le_two) (hY01.mono fun _ hω ↦ by nlinarith [hω.1, hω.2])
  have hv : variance Y P = ∫ ω, Y ω ^ 2 ∂P - (∫ ω, Y ω ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hL2
  linarith [hv, hsq, sq_nonneg (∫ ω, Y ω ∂P - 1 / 2)]

private lemma sum_inv_le_one_add_log (i : ℕ) :
    ∑ j ∈ Finset.Ico 1 i, (1 : ℝ) / j ≤ 1 + Real.log i := by
  have hind : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / j ≤ 1 + Real.log m := by
    intro m hm; induction m with
    | zero => omega
    | succ k ih =>
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hle := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hk) hk1)
        rw [Real.log_div (Nat.cast_pos.mpr hk).ne' hk1.ne', show (k : ℝ) / (k + 1) - 1 =
          -((1 : ℝ) / (k + 1)) by field_simp [hk1.ne']; ring] at hle
        rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        push_cast; linarith [ih hk]
  rcases i with _ | _ | k
  · simp
  · simp
  · exact (hind (k + 1) (by omega)).trans (by
      linarith [Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ (k + 1)))])

private lemma sum_inv_sqrt_le_two_mul_sqrt (i : ℕ) :
    ∑ j ∈ Finset.Ico 1 i, (1 : ℝ) / Real.sqrt j ≤ 2 * Real.sqrt i := by
  have hind : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / Real.sqrt j ≤ 2 * Real.sqrt m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (2 * Real.sqrt k * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity)]
        push_cast; nlinarith
      have hprod := (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hdiv := div_le_div_of_nonneg_right (by push_cast at hprod ⊢; linarith :
        2 * Real.sqrt k * Real.sqrt ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ)) hk1.le
      rw [add_div, mul_div_cancel_right₀ _ hk1.ne', show 2 * ((k + 1 : ℕ) : ℝ) /
        Real.sqrt ((k + 1 : ℕ) : ℝ) = 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) by
          rw [div_eq_iff hk1.ne', mul_assoc, Real.mul_self_sqrt (by positivity)]] at hdiv
      rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      linarith [ih]
  rcases i with _ | m
  · simp
  · exact (hind m).trans (by gcongr; exact_mod_cast m.le_succ)

private lemma one_le_sqrt_log_of_le {t : ℕ} (ht16 : 16 ≤ t) : 1 ≤ Real.sqrt (Real.log t) :=
  Real.le_sqrt_of_sq_le (by
    have h : 1 < Real.log t := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)).trans_le
          (by exact_mod_cast ht16))
    nlinarith)

/-! ### 1. Outer Fan enclosure (`lemma:betting-CI-1`) -/

/-- Half-width `(log(2/α) + 4 ∑_{t < n} ψ_E(λ_{t,n})) / ∑_{t < n} λ_{t,n}` of the Fan
outer CI `fanCI` (repaired from `newMain.tex:707` by restoring the factor `4` before `ψ_E`). -/
noncomputable def fanHalfWidth {Ω : Type*} (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (lam t ω)) / ∑ t ∈ Finset.range n, lam t ω

lemma fanHalfWidth_def {Ω : Type*} (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    fanHalfWidth lam α n ω = (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (lam t ω)) /
      ∑ t ∈ Finset.range n, lam t ω := by rfl

lemma fanHalfWidth_nonneg {Ω : Type*} (lam : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} {ω : Ω} (hlam0 : ∀ t < n, 0 ≤ lam t ω) (hlam1 : ∀ t < n, lam t ω < 1) :
    0 ≤ fanHalfWidth lam α n ω := by
  rw [fanHalfWidth_def]
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have h1 : 0 ≤ ∑ t ∈ Finset.range n, lam t ω :=
    Finset.sum_nonneg fun t ht ↦ hlam0 t (Finset.mem_range.mp ht)
  have h2 : 0 ≤ ∑ t ∈ Finset.range n, psiE (lam t ω) :=
    Finset.sum_nonneg fun t ht ↦ psiE_nonneg (hlam1 t (Finset.mem_range.mp ht))
  positivity

/-- Fan-inequality outer confidence interval `C_n^† = [μ̃_n ± fanHalfWidth]`
(`lemma:betting-CI-1`, `newMain.tex:707`). -/
noncomputable def fanCI {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ)
    (ω : Ω) : Set ℝ :=
  Set.Icc (prplMean X lam n ω - fanHalfWidth lam α n ω)
    (prplMean X lam n ω + fanHalfWidth lam α n ω)

lemma fanCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    fanCI X lam α n ω = Set.Icc (prplMean X lam n ω - fanHalfWidth lam α n ω)
      (prplMean X lam n ω + fanHalfWidth lam α n ω) := by rfl

lemma ciWidth_fanCI {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {n : ℕ} {ω : Ω} (hlam0 : ∀ t < n, 0 ≤ lam t ω)
    (hlam1 : ∀ t < n, lam t ω < 1) :
    ciWidth (fanCI X lam α n ω) = 2 * fanHalfWidth lam α n ω := by
  rw [fanCI_def, ciWidth_Icc (by linarith [fanHalfWidth_nonneg lam hα0 hα1 hlam0 hlam1])]; ring

/-- Constant `c₁ = √(log(2/α)/2) * (σ + σ⁻¹)` from `lemma:betting-CI-1` (`newMain.tex:711`). -/
noncomputable def bettingLimC1 (σ α : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 / α) / 2) * (σ + σ⁻¹)

lemma bettingLimC1_def (σ α : ℝ) :
    bettingLimC1 σ α = Real.sqrt (Real.log (2 / α) / 2) * (σ + σ⁻¹) := by rfl

lemma mem_symmBetting_quadratic_bounds {Ω : Type*} {X : ℕ → Ω → ℝ} {lam : ℕ → Ω → ℝ}
    {α : ℝ} {n : ℕ} {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : ∀ t < n, 0 ≤ lam t ω) (hlam1 : ∀ t < n, lam t ω < 1)
    (hsum_pos : 0 < ∑ t ∈ Finset.range n, lam t ω) {m : ℝ}
    (hm : m ∈ bettingCI (symmBettingWealth X lam) α n ω) :
    prplMean X lam n ω - (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
        psiE (lam t ω) * (X t ω - m) ^ 2) / ∑ t ∈ Finset.range n, lam t ω ≤ m ∧
      m ≤ prplMean X lam n ω + (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n,
        psiE (lam t ω) * (X t ω - m) ^ 2) / ∑ t ∈ Finset.range n, lam t ω := by
  obtain ⟨hm01, hw⟩ := mem_bettingCI_iff.mp hm
  rw [symmBettingWealth_def] at hw
  have hfac : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ t ∈ Finset.range n,
      0 < 1 + s * lam t ω * (X t ω - m) := fun s hs t ht ↦ by
    have ht_lt := Finset.mem_range.mp ht
    rcases hs with rfl | rfl <;>
      nlinarith [(hX t ht_lt).1, (hX t ht_lt).2, hlam0 t ht_lt, hlam1 t ht_lt, hm01.1, hm01.2]
  have hQ_eq : ∑ t ∈ Finset.range n, 4 * psiE (lam t ω) * (X t ω - m) ^ 2 =
      4 * ∑ t ∈ Finset.range n, psiE (lam t ω) * (X t ω - m) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (∑ t ∈ Finset.range n, lam t ω * X t ω - m * ∑ t ∈ Finset.range n, lam t ω) -
        4 * ∑ t ∈ Finset.range n, psiE (lam t ω) * (X t ω - m) ^ 2 < Real.log (2 / α) :=
    fun s hs ↦ by
      have hWp : bettingWealth X (fun _ ↦ lam) m n ω =
          ∏ t ∈ Finset.range n, (1 + 1 * lam t ω * (X t ω - m)) := by
        rw [bettingWealth_eq_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hWm : bettingWealth X (fun _ t ω' ↦ -lam t ω') m n ω =
          ∏ t ∈ Finset.range n, (1 + -1 * lam t ω * (X t ω - m)) := by
        rw [bettingWealth_eq_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
      have hW_lt : ∏ t ∈ Finset.range n, (1 + s * lam t ω * (X t ω - m)) < 2 / α := by
        have hpos_p := Finset.prod_pos (hfac 1 (Or.inl rfl))
        have hpos_m := Finset.prod_pos (hfac (-1) (Or.inr rfl))
        rw [hWp, hWm] at hw
        rcases hs with rfl | rfl <;> linarith [show 2 * (1 / α) = 2 / α by ring]
      have hlog_s : ∑ t ∈ Finset.range n, Real.log (1 + s * lam t ω * (X t ω - m)) <
          Real.log (2 / α) := by
        rw [← Real.log_prod fun t ht ↦ (hfac s hs t ht).ne']
        exact Real.log_lt_log (Finset.prod_pos (hfac s hs)) hW_lt
      have h1 := (Finset.sum_le_sum (f := fun t ↦
          s * lam t ω * (X t ω - m) - 4 * psiE (lam t ω) * (X t ω - m) ^ 2) fun t ht ↦ by
        have ht_lt := Finset.mem_range.mp ht
        have hsq : (s * (X t ω - m)) ^ 2 = (X t ω - m) ^ 2 := by
          rcases hs with rfl | rfl <;> ring
        have hx : -1 ≤ s * (X t ω - m) := by
          rcases hs with rfl | rfl <;> linarith [(hX t ht_lt).1, (hX t ht_lt).2, hm01.1, hm01.2]
        have hf := fan_inequality hx (hlam0 t ht_lt) (hlam1 t ht_lt)
        rwa [hsq, show lam t ω * (s * (X t ω - m)) = s * lam t ω * (X t ω - m) by ring] at hf
        ).trans_lt hlog_s
      rwa [Finset.sum_sub_distrib, hQ_eq, Finset.sum_congr rfl (fun t _ ↦ show
          s * lam t ω * (X t ω - m) = s * (lam t ω * X t ω - m * lam t ω) by ring),
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have hfp := hhalf 1 (Or.inl rfl); have hfm := hhalf (-1) (Or.inr rfl)
  rw [prplMean_def]
  exact ⟨by rw [← sub_div, div_le_iff₀ hsum_pos]; linarith,
    by rw [← add_div, le_div_iff₀ hsum_pos]; linarith⟩

/-- Containment `C_n^(bet) ⊆ C_n^†` (`lemma:betting-CI-1`, `newMain.tex:707`). -/
theorem bettingCI_subset_fanCI {Ω : Type*} {X : ℕ → Ω → ℝ} {lam : ℕ → Ω → ℝ} {α : ℝ}
    {n : ℕ} {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : ∀ t < n, 0 ≤ lam t ω) (hlam1 : ∀ t < n, lam t ω < 1)
    (hsum_pos : 0 < ∑ t ∈ Finset.range n, lam t ω) :
    bettingCI (symmBettingWealth X lam) α n ω ⊆ fanCI X lam α n ω := fun m hm ↦ by
  have hm01 := (mem_bettingCI_iff.mp hm).1
  have hq := mem_symmBetting_quadratic_bounds hX hlam0 hlam1 hsum_pos hm
  have hQ_le : 4 * ∑ t ∈ Finset.range n, psiE (lam t ω) * (X t ω - m) ^ 2 ≤
      4 * ∑ t ∈ Finset.range n, psiE (lam t ω) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ mul_le_of_le_one_right
      (psiE_nonneg (hlam1 t (Finset.mem_range.mp ht)))
      (by nlinarith [(hX t (Finset.mem_range.mp ht)).1, (hX t (Finset.mem_range.mp ht)).2,
        hm01.1, hm01.2])) (by norm_num)
  have hdiv : (Real.log (2 / α) + 4 * ∑ t ∈ Finset.range n, psiE (lam t ω) * (X t ω - m) ^ 2) /
      ∑ t ∈ Finset.range n, lam t ω ≤ fanHalfWidth lam α n ω :=
    fanHalfWidth_def lam α n ω ▸ div_le_div_of_nonneg_right (by linarith) hsum_pos.le
  rw [fanCI_def]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private lemma fanHalfWidth_lim_eq {L s2 : ℝ} (hL : 0 < L) (hs2 : 0 < s2) :
    (L + 4 * (L / (4 * s2))) / Real.sqrt (2 * L / s2) =
      Real.sqrt (L / 2) * (Real.sqrt s2 + (Real.sqrt s2)⁻¹) := by
  have hs : Real.sqrt s2 ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
  have hsq : Real.sqrt (L / 2) * Real.sqrt (2 * L) = L := by
    rw [← Real.sqrt_mul (by positivity), show L / 2 * (2 * L) = L ^ 2 by ring, Real.sqrt_sq hL.le]
  rw [div_eq_iff (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hL) hs2)).ne',
    Real.sqrt_div (mul_pos two_pos hL).le]
  calc L + 4 * (L / (4 * s2)) = L * (1 + (Real.sqrt s2 * Real.sqrt s2)⁻¹) := by
        rw [Real.mul_self_sqrt hs2.le]; field_simp [hs2.ne']
    _ = (Real.sqrt (L / 2) * Real.sqrt (2 * L)) *
          ((Real.sqrt s2 + (Real.sqrt s2)⁻¹) / Real.sqrt s2) := by rw [hsq]; field_simp [hs]
    _ = _ := by ring

/-- First-order limiting width of `fanCI` with truncated bets `prplBetTrunc` equals
`2 * bettingLimC1 (√(Var(X₀))) α` almost surely (`lemma:betting-CI-1`). -/
theorem firstOrderWidth_fanCI_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ ciWidth (fanCI X (prplBetTrunc X c α n) α n ω)) =ᵐ[P]
      fun _ ↦ ((2 * bettingLimC1 (Real.sqrt (variance (X 0) P)) α : ℝ) : EReal) := by
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  filter_upwards [prplBetTrunc_sum_tendsto_ae hX hindep hident hL2 hvar hc0 hc1 hα0 hα1,
    psiE_prplBetTrunc_sum_tendsto_ae hX hindep hident hL2 hvar hc0 hc1 hα0 hα1]
    with ω hden hpsi
  refine firstOrderWidth_of_tendsto ?_
  have hq := (((tendsto_const_nhds (x := Real.log (2 / α))).add (hpsi.const_mul 4)).const_mul
    2).div hden (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog) hvar)).ne'
  rw [show 2 * (Real.log (2 / α) + 4 * (Real.log (2 / α) / (4 * variance (X 0) P))) /
      Real.sqrt (2 * Real.log (2 / α) / variance (X 0) P) =
      2 * bettingLimC1 (Real.sqrt (variance (X 0) P)) α by
    rw [bettingLimC1_def, ← fanHalfWidth_lim_eq hlog hvar]; ring] at hq
  refine hq.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp only [Pi.div_apply]
  rw [ciWidth_fanCI X _ hα0 hα1 (fun _ _ ↦ prplBetTrunc_nonneg X hc0.le α n _ ω)
    (fun _ _ ↦ (prplBetTrunc_le X c α n _ ω).trans_lt hc1), fanHalfWidth_def]
  field_simp [hsqrt_ne]

/-- First-order limiting width of `fanCI` with untruncated `prplBet` when `Var(X₀) > 0`. -/
theorem firstOrderWidth_fanCI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    firstOrderWidth (fun n ω ↦ ciWidth (fanCI X (prplBet X α n) α n ω)) =ᵐ[P]
      fun _ ↦ ((2 * bettingLimC1 (Real.sqrt (variance (X 0) P)) α : ℝ) : EReal) := by
  have hL : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  filter_upwards [firstOrderWidth_fanCI_trunc hX hindep hident hL2 hvar
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα0 hα1,
    predVar_tendsto_variance_ae hX hindep hident hL2] with ω hω hv
  obtain ⟨_, _, _, heq⟩ := det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hv hvar hL
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← hω, firstOrderWidth_def, firstOrderWidth_def]
  refine Filter.limsup_congr (heq.mono fun n hn ↦ ?_)
  have heq_t : ∀ t, prplBetTrunc X (1 / 2) α n t ω = prplBet X α n t ω := fun t ↦ by
    rw [prplBetTrunc_def, prplBet_def, min_eq_right (hn t)]
  simp only [fanCI_def, prplMean_def, fanHalfWidth_def, heq_t]

private lemma firstOrderWidth_bettingCI_le_fanCI {Ω : Type*} {X : ℕ → Ω → ℝ}
    {lam : ℕ → ℕ → Ω → ℝ} {α : ℝ} {ω : Ω} {L : ℝ}
    (hfan : firstOrderWidth (fun n ω' ↦ ciWidth (fanCI X (lam n) α n ω')) ω = (L : EReal))
    (hsub : ∀ᶠ n : ℕ in atTop,
      bettingCI (symmBettingWealth X (lam n)) α n ω ⊆ fanCI X (lam n) α n ω) :
    firstOrderWidth (fun n ω' ↦ ciWidth (bettingCI (symmBettingWealth X (lam n)) α n ω')) ω ≤
      (L : EReal) := by
  rw [← hfan, firstOrderWidth_def, firstOrderWidth_def]
  refine Filter.limsup_le_limsup (hsub.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (ciWidth_mono_of_bdd hn
      (fanCI_def X (lam n) α n ω ▸ ⟨_, fun _ h ↦ h.1⟩)
      (fanCI_def X (lam n) α n ω ▸ ⟨_, fun _ h ↦ h.2⟩)) (Real.sqrt_nonneg _)))

/-- `lemma:betting-CI-1` (truncated bets): `bettingCI ⊆ fanCI` for all `n ≥ 1`, and the
first-order limiting width of `bettingCI` is almost surely at most
`2 * bettingLimC1 (√(Var(X₀))) α` when `Var(X₀) > 0`. -/
theorem lemma_betting_CI_1_trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ᵐ ω ∂P, ∀ n ≥ 1, bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω ⊆
        fanCI X (prplBetTrunc X c α n) α n ω) ∧
      firstOrderWidth
          (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω))
        ≤ᵐ[P] fun _ ↦ ((2 * bettingLimC1 (Real.sqrt (variance (X 0) P)) α : ℝ) : EReal) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hsub : ∀ ω, (∀ k, X k ω ∈ Set.Icc (0 : ℝ) 1) → ∀ n ≥ 1,
      bettingCI (symmBettingWealth X (prplBetTrunc X c α n)) α n ω ⊆
        fanCI X (prplBetTrunc X c α n) α n ω := fun ω hω n hn ↦
    bettingCI_subset_fanCI (fun t _ ↦ hω t) (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω)
      (fun t _ ↦ (prplBetTrunc_le X c α n t ω).trans_lt hc1)
      (Finset.sum_pos' (fun t _ ↦ prplBetTrunc_nonneg X hc0.le α n t ω)
        ⟨0, Finset.mem_range.mpr hn, by
          rw [prplBetTrunc_def, prplBet_def]
          exact lt_min hc0 (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog)
            (mul_pos (Nat.cast_pos.mpr hn) (predVar_pos X 0 ω))))⟩)
  refine ⟨(ae_all_iff.mpr hX01).mono fun ω hω n hn ↦ hsub ω hω n hn, ?_⟩
  filter_upwards [ae_all_iff.mpr hX01,
    firstOrderWidth_fanCI_trunc hX hindep hident hL2 hvar hc0 hc1 hα0 hα1] with ω hω hfan
  exact firstOrderWidth_bettingCI_le_fanCI hfan
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hsub ω hω n hn⟩)

/-- `lemma:betting-CI-1` (untruncated `prplBet` when `Var(X₀) > 0`): eventually `bettingCI ⊆ fanCI`
and `firstOrderWidth (ciWidth ∘ bettingCI) ≤ 2 * bettingLimC1 (√(Var(X₀))) α` almost surely. -/
theorem lemma_betting_CI_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        bettingCI (symmBettingWealth X (prplBet X α n)) α n ω ⊆
          fanCI X (prplBet X α n) α n ω) ∧
      firstOrderWidth
          (fun n ω ↦ ciWidth (bettingCI (symmBettingWealth X (prplBet X α n)) α n ω))
        ≤ᵐ[P] fun _ ↦ ((2 * bettingLimC1 (Real.sqrt (variance (X 0) P)) α : ℝ) : EReal) := by
  have hL2 : MemLp (X 0) 2 P := memLp_two_of_ae_mem_Icc' (hX 0) (hX01 0)
  have hL : 0 < 2 * Real.log (2 / α) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hα0).mpr (by linarith)))
  have hsub_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      bettingCI (symmBettingWealth X (prplBet X α n)) α n ω ⊆ fanCI X (prplBet X α n) α n ω := by
    filter_upwards [ae_all_iff.mpr hX01, predVar_tendsto_variance_ae hX hindep hident hL2]
      with ω hω hv
    obtain ⟨_, _, _, heq⟩ := det_eventually_bet_le (fun t ↦ predVar_pos X t ω) hv hvar hL
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [heq, eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩] with n hn hn1
    exact bettingCI_subset_fanCI (fun t _ ↦ hω t) (fun t _ ↦ prplBet_nonneg X α n t ω)
      (fun t _ ↦ by rw [prplBet_def]; exact (hn t).trans_lt (by norm_num))
      (Finset.sum_pos' (fun t _ ↦ prplBet_nonneg X α n t ω) ⟨0, Finset.mem_range.mpr hn1, by
        rw [prplBet_def]; exact Real.sqrt_pos.mpr (div_pos hL (mul_pos (Nat.cast_pos.mpr hn1)
          (predVar_pos X 0 ω)))⟩)
  refine ⟨hsub_ev, ?_⟩
  filter_upwards [hsub_ev, firstOrderWidth_fanCI hX hindep hident hL2 hvar hα0 hα1] with ω hsub
    hfan
  exact firstOrderWidth_bettingCI_le_fanCI hfan hsub

/-! ### 2. Concentration of mean, variance, and weighted mean (`lemma:betting-CI-2`) -/

/-- Inverse-standard-deviation weighted empirical mean
`μ̃_t = (∑_{i < t} X_i / √V_i) / (∑_{i < t} 1 / √V_i)`. -/
noncomputable def weightedSampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range t, X i ω / Real.sqrt (predVar X i ω)) /
    ∑ i ∈ Finset.range t, 1 / Real.sqrt (predVar X i ω)

lemma weightedSampleMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    weightedSampleMean X t ω = (∑ i ∈ Finset.range t, X i ω / Real.sqrt (predVar X i ω)) /
      ∑ i ∈ Finset.range t, 1 / Real.sqrt (predVar X i ω) := by rfl

/-- When `lam i ω = prplBet X α n i ω` for all `i < t`, `prplMean X lam t ω` coincides with
`weightedSampleMean X t ω`. -/
lemma weightedSampleMean_eq_prplMean {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {n t : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (hlam : ∀ i < t, lam i ω = prplBet X α n i ω) :
    prplMean X lam t ω = weightedSampleMean X t ω := by
  have hlog : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℝ := Real.sqrt (2 * Real.log (2 / α) / n)
  have hbet : ∀ i < t, lam i ω = k * (1 / Real.sqrt (predVar X i ω)) := fun i hi ↦ by
    rw [hlam i hi, prplBet_def, show 2 * Real.log (2 / α) / (n * predVar X i ω) =
      (2 * Real.log (2 / α) / n) * (predVar X i ω)⁻¹ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, one_div]
  rw [prplMean_def, weightedSampleMean_def,
    show ∑ i ∈ Finset.range t, lam i ω * X i ω =
        k * ∑ i ∈ Finset.range t, X i ω / Real.sqrt (predVar X i ω) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hbet i (Finset.mem_range.mp hi)]; ring,
    show ∑ i ∈ Finset.range t, lam i ω = k * ∑ i ∈ Finset.range t, 1 / Real.sqrt (predVar X i ω)
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hbet i (Finset.mem_range.mp hi),
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma weightedSampleMean_mem_Icc {Ω : Type*} {X : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω}
    (ht : 1 ≤ t) (hX01 : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1) :
    weightedSampleMean X t ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedSampleMean_def]
  have hw_pos : 0 < ∑ i ∈ Finset.range t, 1 / Real.sqrt (predVar X i ω) :=
    Finset.sum_pos (fun i _ ↦ div_pos one_pos (Real.sqrt_pos.mpr (predVar_pos X i ω)))
      ⟨0, Finset.mem_range.mpr ht⟩
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg (hX01 i).1 (Real.sqrt_nonneg _))
      hw_pos.le, (div_le_one hw_pos).mpr (Finset.sum_le_sum fun i _ ↦
      (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (predVar_pos X i ω))).mpr (hX01 i).2)⟩

private lemma hoeffding_deviation_two_div_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hZ01 : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = ν) {t : ℕ} (ht : 1 ≤ t) :
    P.real {ω | Real.sqrt (Real.log t / t) < |sampleMeanPrefix Z t ω - ν|} ≤ 2 / (t : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans (by simp)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsub : {ω | Real.sqrt (Real.log t / t) < |sampleMeanPrefix Z t ω - ν|} ⊆
      {ω | Real.sqrt (Real.log t / t) ≤ |empiricalSampleMean Z t ω - ν|} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢; rw [← sampleMeanPrefix_def]; exact hω.le
  have hhoeff := ProbabilityTheory.measureReal_abs_empiricalSampleMean_sub_ge_le hindep ht
    (fun i _ ↦ (hZ i).aemeasurable) (fun i _ ↦ hZ01 i) (fun i _ ↦ hZ_mean i)
    (Real.sqrt_nonneg (Real.log t / t))
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hhoeff.trans_eq ?_)
  rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast ht2.le)) ht_pos.le),
    show -2 * (t : ℝ) * (Real.log t / t) = Real.log (((t : ℝ) ^ 2)⁻¹) by
      rw [Real.log_inv, Real.log_pow]; field_simp [ht_pos.ne']; ring,
    Real.exp_log (by positivity), div_eq_mul_inv]

private lemma measureReal_exists_sum_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hZ01 : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    {ν a b : ℝ} (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = ν) (hb : 0 ≤ b) :
    P.real {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, (Z k ω - ν)} ≤
      Real.exp (-8 * a * b) := by
  set ℱ := prefixFiltration Z hZ
  have hY_int : ∀ k, Integrable (fun ω ↦ Real.exp ((2 * b / (1 / 4 : ℝ)) * (Z k ω - ν))) P :=
    fun k ↦ by
      have hν := hZ_mean k ▸ integral_mem_Icc_of_ae_mem_Icc (hZ k) (hZ01 k)
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hZ k).sub_const ν))).aestronglyMeasurable)
        (Real.exp |2 * b / (1 / 4 : ℝ)|) (hZ01 k |>.mono fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hω.1, hν.2], by linarith [hω.2, hν.1]⟩)
  have hmgf : ∀ k, P[fun ω ↦ Real.exp ((2 * b / (1 / 4 : ℝ)) * (Z k ω - ν)) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp ((1 / 4 : ℝ) * (2 * b / (1 / 4 : ℝ)) ^ 2 / 2) := fun k ↦ by
    have hcond := ProbabilityTheory.condExp_comp_of_indep
      (fun j ↦ (measurable_prefixFiltration_succ Z hZ j).stronglyMeasurable)
      (fun j ↦ hindep.indep_prefixFiltration hZ j)
      (fun x : ℝ ↦ Real.exp ((2 * b / (1 / 4 : ℝ)) * (x - ν)))
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub_const ν))) k
    have hmgf_k := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P)
      (hZ k).aemeasurable (hZ01 k)).mgf_le (2 * b / (1 / 4 : ℝ))
    simp only [ProbabilityTheory.mgf, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, NNReal.coe_one, hZ_mean k] at hmgf_k
    rw [show ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) by norm_num] at hmgf_k
    filter_upwards [hcond] with ω hω
    change P[fun ω' ↦ Real.exp ((2 * b / (1 / 4 : ℝ)) * (Z k ω' - ν)) | ℱ k] ω ≤ _; rwa [hω]
  exact (ProbabilityTheory.measureReal_exists_sum_ge_le_of_condExp_exp_le_at (c := (1 / 4 : ℝ))
    (a := a) (b := b) (by norm_num) hb
    (fun k ↦ ((measurable_prefixFiltration_succ Z hZ k).sub_const ν).stronglyMeasurable)
    hY_int hmgf).trans_eq (by congr 1; ring)

private lemma peeling_block_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hZ01 : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    {ν L δ : ℝ} (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = ν) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hL_eq : Real.log (2 / δ) = L) (j : ℕ) :
    P.real {ω | ∃ i : ℕ, Real.sqrt (L / (8 * (2 ^ j : ℝ))) * (2 ^ j : ℝ) +
        Real.sqrt (L / (8 * (2 ^ j : ℝ))) * i ≤ ∑ r ∈ Finset.range i, (Z r ω - ν)} ≤ δ / 2 := by
  have hm_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hpow : -8 * (Real.sqrt (L / (8 * (2 ^ j : ℝ))) * (2 ^ j : ℝ)) *
      Real.sqrt (L / (8 * (2 ^ j : ℝ))) = -L := by
    rw [show -8 * (Real.sqrt (L / (8 * (2 ^ j : ℝ))) * (2 ^ j : ℝ)) *
        Real.sqrt (L / (8 * (2 ^ j : ℝ))) = -8 * (2 ^ j : ℝ) *
        (Real.sqrt (L / (8 * (2 ^ j : ℝ))) * Real.sqrt (L / (8 * (2 ^ j : ℝ)))) by ring,
      Real.mul_self_sqrt (by positivity)]; field_simp [hm_pos.ne']
  exact (measureReal_exists_sum_sub_ge_le hZ hindep hZ01 hZ_mean (Real.sqrt_nonneg _)).trans_eq
    (by rw [hpow, ← hL_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div])

private lemma peeling_uniform_deviation_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hZ01 : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    {ν : ℝ} (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = ν) {t : ℕ} (ht : 1 ≤ t) :
    P.real {ω | ∃ i ∈ Finset.Icc 1 t,
        Real.sqrt (3 * Real.log t / i) < |sampleMeanPrefix Z i ω - ν|} ≤ 2 / (t : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans (by simp)
  let k : ℕ := Nat.log 2 t + 1
  have hk_ge2 : 2 ≤ k := Nat.succ_le_succ (Nat.log_pos (by norm_num) ht2)
  have hk_le : k ≤ t := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (by omega)).trans_lt Nat.lt_two_pow_self)
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let δ : ℝ := 2 / ((t : ℝ) ^ 2 * k)
  have hδ_pos : 0 < δ := by positivity
  have h2δ_eq : 2 / δ = (t : ℝ) ^ 2 * k := by dsimp [δ]; field_simp [ht_pos.ne', hk_pos_real.ne']
  have h2δ_ge : 8 ≤ 2 / δ := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    rw [h2δ_eq]; nlinarith
  have hL_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
  have hL_le : Real.log (2 / δ) ≤ 3 * Real.log t := by
    have : (k : ℝ) ≤ t := by exact_mod_cast hk_le
    have h := Real.log_le_log (by linarith) (h2δ_eq ▸ (by nlinarith [sq_nonneg (t : ℝ)] :
      (t : ℝ) ^ 2 * k ≤ (t : ℝ) ^ 3))
    rwa [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
  let L : ℝ := Real.log (2 / δ)
  let U : ℕ → Set Ω := fun j ↦ {ω | ∃ i : ℕ, Real.sqrt (L / (8 * (2 ^ j : ℝ))) * (2 ^ j : ℝ) +
    Real.sqrt (L / (8 * (2 ^ j : ℝ))) * i ≤ ∑ r ∈ Finset.range i, (Z r ω - ν)}
  let V : ℕ → Set Ω := fun j ↦ {ω | ∃ i : ℕ, Real.sqrt (L / (8 * (2 ^ j : ℝ))) * (2 ^ j : ℝ) +
    Real.sqrt (L / (8 * (2 ^ j : ℝ))) * i ≤ ∑ r ∈ Finset.range i, ((1 - Z r ω) - (1 - ν))}
  have hcover : {ω | ∃ i ∈ Finset.Icc 1 t,
      Real.sqrt (3 * Real.log t / i) < |sampleMeanPrefix Z i ω - ν|} ⊆
      ⋃ j ∈ Finset.range k, (U j ∪ V j) := by
    rintro ω ⟨i, hi, hdev⟩; rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
    let j : ℕ := Nat.log 2 i
    have hj_pow_le : 2 ^ j ≤ i := Nat.pow_log_le_self 2 (by omega)
    refine Set.mem_biUnion (Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right
      (by norm_num : 1 < 2)).mp (hj_pow_le.trans_lt
      (hit.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) t))))) ?_
    let m : ℝ := (2 ^ j : ℝ); let b : ℝ := Real.sqrt (L / (8 * m)); let a : ℝ := b * m
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have hmi : m ≤ i := by dsimp [m]; exact_mod_cast hj_pow_le
    have him2 : (i : ℝ) < 2 * m := by
      have hc : (i : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) :=
        by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) i
      dsimp [m]; push_cast [pow_succ'] at hc ⊢; linarith
    have hab_sq : ((a + b * i) / i) ^ 2 ≤ 3 * Real.log t / i := calc
      _ = b ^ 2 * (m + i) ^ 2 / i ^ 2 := by dsimp [a]; ring
      _ ≤ b ^ 2 * (2 * i) ^ 2 / i ^ 2 := by gcongr; linarith
      _ = L / (2 * m) := by
          rw [show b ^ 2 * (2 * i) ^ 2 / i ^ 2 = 4 * b ^ 2 by field_simp [hi_pos.ne']; ring,
            Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']; ring
      _ ≤ L / i := div_le_div_of_nonneg_left hL_pos.le hi_pos him2.le
      _ ≤ 3 * Real.log t / i := div_le_div_of_nonneg_right hL_le hi_pos.le
    have hsum_gt : a + b * i < |∑ r ∈ Finset.range i, (Z r ω - ν)| := by
      have h1 : a + b * i < i * |sampleMeanPrefix Z i ω - ν| :=
        (div_lt_iff₀' hi_pos).mp ((Real.le_sqrt_of_sq_le hab_sq).trans_lt hdev)
      have h2 : (i : ℝ) * |sampleMeanPrefix Z i ω - ν| = |∑ r ∈ Finset.range i, (Z r ω - ν)| := by
        conv_lhs => rw [← abs_of_pos hi_pos]
        rw [← abs_mul, sampleMeanPrefix_apply, mul_sub, mul_div_cancel₀ _ hi_pos.ne',
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    rcases le_or_gt 0 (∑ r ∈ Finset.range i, (Z r ω - ν)) with hnn | hneg
    · left; rw [abs_of_nonneg hnn] at hsum_gt; exact ⟨i, hsum_gt.le⟩
    · right; rw [abs_of_neg hneg] at hsum_gt
      exact ⟨i, (show ∑ r ∈ Finset.range i, ((1 - Z r ω) - (1 - ν)) =
        -∑ r ∈ Finset.range i, (Z r ω - ν) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).symm ▸
        hsum_gt.le⟩
  have hU : ∀ j ∈ Finset.range k, P.real (U j) ≤ δ / 2 := fun j _ ↦
    peeling_block_prob_le hZ hindep hZ01 hZ_mean hL_pos.le hδ_pos rfl j
  have hV : ∀ j ∈ Finset.range k, P.real (V j) ≤ δ / 2 := fun j _ ↦
    peeling_block_prob_le (Z := fun r ω ↦ 1 - Z r ω) (fun r ↦ measurable_const.sub (hZ r))
      (hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id))
      (fun r ↦ (hZ01 r).mono fun _ hω ↦ ⟨by linarith [hω.2], by linarith [hω.1]⟩) (fun r ↦ by
        rw [integral_sub (integrable_const 1) ((memLp_two_of_ae_mem_Icc' (hZ r)
          (hZ01 r)).integrable one_le_two), integral_const, probReal_univ, smul_eq_mul, mul_one,
          hZ_mean r]) hL_pos.le hδ_pos rfl j
  refine (measureReal_mono hcover (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum (g := fun _ ↦ δ) fun j hj ↦ (measureReal_union_le _ _).trans
    (by linarith [hU j hj, hV j hj])).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [δ]
    field_simp [ht_pos.ne', hk_pos_real.ne'])

/-- Explicit leading constant used in the event `E_{t,3}` (`lemma:betting-CI-2`). -/
noncomputable def bettingConstE3 (σ2 : ℝ) : ℝ :=
  max 157364 (σ2 * Real.sqrt (((Nat.ceil ((4732 / σ2) ^ 16) + 16 : ℕ) : ℝ) / Real.log 2))

lemma bettingConstE3_def (σ2 : ℝ) :
    bettingConstE3 σ2 =
      max 157364 (σ2 * Real.sqrt (((Nat.ceil ((4732 / σ2) ^ 16) + 16 : ℕ) : ℝ) / Real.log 2)) :=
  by rfl

private lemma predVar_dev_bound_of_peeling {Ω : Type*} {X : ℕ → Ω → ℝ} {μ σ2 : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ω : Ω) (hX01 : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hG1 : ∀ i ∈ Finset.Icc 1 t,
      |(∑ j ∈ Finset.range i, (X j ω - μ) ^ 2) / i - σ2| ≤ Real.sqrt (3 * Real.log t / i))
    (hG2 : ∀ i ∈ Finset.Icc 1 t,
      |sampleMeanPrefix X i ω - μ| ≤ Real.sqrt (3 * Real.log t / i))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 t) :
    |predVar X i ω - σ2| ≤ 9 * Real.sqrt (Real.log t / i) + 4 * (1 + Real.log t) ^ 2 / i := by
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast hi1.trans hit)
  have hsplit : Finset.range i = insert 0 (Finset.Ico 1 i) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hdecomp : predVar X i ω - σ2 = ((∑ j ∈ Finset.range i, (X j ω - μ) ^ 2) / i - σ2) +
      (1 / 4 + ∑ j ∈ Finset.range i, (μ - sampleMeanPrefix X j ω) ^ 2 +
        2 * ∑ j ∈ Finset.range i, (X j ω - μ) * (μ - sampleMeanPrefix X j ω)) / i := by
    rw [predVar_def, ite_eq_right_iff.mpr (by omega), Finset.sum_congr rfl (fun j _ ↦ show
      (X j ω - sampleMeanPrefix X j ω) ^ 2 = (X j ω - μ) ^ 2 + (μ - sampleMeanPrefix X j ω) ^ 2 +
        2 * ((X j ω - μ) * (μ - sampleMeanPrefix X j ω)) by ring),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hG2' : ∀ j ∈ Finset.Ico 1 i, |μ - sampleMeanPrefix X j ω| ≤ Real.sqrt (3 * Real.log t / j) :=
    fun j hj ↦ abs_sub_comm (sampleMeanPrefix X j ω) μ ▸ hG2 j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le.trans hit⟩)
  have hsum_sq : ∑ j ∈ Finset.range i, (μ - sampleMeanPrefix X j ω) ^ 2 ≤
      1 + 3 * Real.log t * (1 + Real.log t) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : (μ - sampleMeanPrefix X 0 ω) ^ 2 ≤ 1 := by
      rw [sampleMeanPrefix_zero, sub_zero]; nlinarith [hμ.1, hμ.2]
    have hico1 : ∑ j ∈ Finset.Ico 1 i, (μ - sampleMeanPrefix X j ω) ^ 2 ≤
        ∑ j ∈ Finset.Ico 1 i, 3 * Real.log t * ((1 : ℝ) / j) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [← sq_abs]
        exact ((pow_le_pow_left₀ (abs_nonneg _) (hG2' j hj) 2).trans_eq
          (Real.sq_sqrt (by positivity))).trans_eq (by ring)
    rw [← Finset.mul_sum] at hico1
    have hico : ∑ j ∈ Finset.Ico 1 i, (μ - sampleMeanPrefix X j ω) ^ 2 ≤
        3 * Real.log t * (1 + Real.log t) :=
      hico1.trans (mul_le_mul_of_nonneg_left ((sum_inv_le_one_add_log i).trans (by
        linarith [Real.log_le_log hi_pos (Nat.cast_le.mpr hit)])) (by positivity))
    linarith
  have hsum_cross : |∑ j ∈ Finset.range i, (X j ω - μ) * (μ - sampleMeanPrefix X j ω)| ≤
      1 + 2 * Real.sqrt (3 * Real.log t * i) := calc
    _ ≤ ∑ j ∈ Finset.range i, |(X j ω - μ) * (μ - sampleMeanPrefix X j ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, |μ - sampleMeanPrefix X j ω| := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_sub_le_iff.mpr ⟨by linarith [(hX01 j).2, hμ.1], by linarith [(hX01 j).1, hμ.2]⟩)
    _ ≤ 1 + ∑ j ∈ Finset.Ico 1 i, Real.sqrt (3 * Real.log t / j) := by
        rw [hsplit, Finset.sum_insert (by simp)]
        exact add_le_add (by rw [sampleMeanPrefix_zero, sub_zero, abs_of_nonneg hμ.1]; exact hμ.2)
          (Finset.sum_le_sum hG2')
    _ ≤ 1 + Real.sqrt (3 * Real.log t) * (2 * Real.sqrt i) := by
        rw [show ∑ j ∈ Finset.Ico 1 i, Real.sqrt (3 * Real.log t / j) =
            Real.sqrt (3 * Real.log t) * ∑ j ∈ Finset.Ico 1 i, (1 : ℝ) / Real.sqrt j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Real.sqrt_div (by positivity)]; ring]
        gcongr; exact sum_inv_sqrt_le_two_mul_sqrt i
    _ = 1 + 2 * Real.sqrt (3 * Real.log t * i) := by
        rw [← mul_left_comm, ← Real.sqrt_mul (by positivity)]
  have h4sqrt : 4 * Real.sqrt (3 * Real.log t * i) / i = 4 * Real.sqrt (3 * Real.log t / i) := by
    rw [mul_div_assoc]; congr 1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      div_eq_div_iff hi_pos.ne' (Real.sqrt_pos.mpr hi_pos).ne', mul_assoc,
      Real.mul_self_sqrt hi_pos.le]
  have h5sqrt : 5 * Real.sqrt (3 * Real.log t / i) ≤ 9 * Real.sqrt (Real.log t / i) := by
    rw [show 3 * Real.log t / i = 3 * (Real.log t / i) by ring, Real.sqrt_mul (by norm_num),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
      (Real.sqrt_nonneg _)
  have hdiv_le : |1 / 4 + ∑ j ∈ Finset.range i, (μ - sampleMeanPrefix X j ω) ^ 2 +
        2 * ∑ j ∈ Finset.range i, (X j ω - μ) * (μ - sampleMeanPrefix X j ω)| / (i : ℝ) ≤
      (1 / 4 + (1 + 3 * Real.log t * (1 + Real.log t)) +
        2 * (1 + 2 * Real.sqrt (3 * Real.log t * i))) / i := by
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hi_pos.le
    rw [abs_of_nonneg (add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      abs_mul, abs_of_pos two_pos]
    gcongr
  have habs := hdecomp ▸ abs_add_le ((∑ j ∈ Finset.range i, (X j ω - μ) ^ 2) / i - σ2)
    ((1 / 4 + ∑ j ∈ Finset.range i, (μ - sampleMeanPrefix X j ω) ^ 2 +
      2 * ∑ j ∈ Finset.range i, (X j ω - μ) * (μ - sampleMeanPrefix X j ω)) / i)
  rw [abs_div, abs_of_pos hi_pos] at habs
  have hrem : (1 / 4 + (1 + 3 * Real.log t * (1 + Real.log t)) + 2) / (i : ℝ) ≤
      4 * (1 + Real.log t) ^ 2 / i := div_le_div_of_nonneg_right (by nlinarith [hlog_nn]) hi_pos.le
  have hring : (1 / 4 + (1 + 3 * Real.log t * (1 + Real.log t)) +
        2 * (1 + 2 * Real.sqrt (3 * Real.log t * i))) / (i : ℝ) =
      4 * Real.sqrt (3 * Real.log t * i) / i +
        (1 / 4 + (1 + 3 * Real.log t * (1 + Real.log t)) + 2) / i := by ring
  linarith [habs, hG1 i hi, hdiv_le, h4sqrt, h5sqrt, hrem, hring]

private lemma weighted_dev_tail_bound {Ω : Type*} {X : ℕ → Ω → ℝ} {σ2 y : ℝ} {it t : ℕ}
    (ω : Ω) (hσ2_pos : 0 < σ2) (ht16 : 16 ≤ t) (hit1 : 1 ≤ it)
    (hy_pos : 0 < y) (hy_ge1 : 1 ≤ y) (hy16 : y ^ 16 = t) (h1log_y : 1 + Real.log t ≤ 17 * y)
    (htail_half : ∀ i ∈ Finset.Ico it t, |predVar X i ω - σ2| ≤ σ2 / 2)
    (hpred_stepA : ∀ i ∈ Finset.Icc 1 t,
      |predVar X i ω - σ2| ≤ 9 * Real.sqrt (Real.log t / i) + 4 * (1 + Real.log t) ^ 2 / i) :
    ∑ j ∈ Finset.Ico it t, |Real.sqrt σ2 / Real.sqrt (predVar X j ω) - 1| ≤
      (39340 / σ2) * Real.sqrt (t * Real.log t) := by
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hcube : (1 + Real.log t) ^ 3 ≤ 4913 * Real.sqrt t := by
    have hy8 : y ^ 8 = Real.sqrt t := by
      rw [← Real.sqrt_sq (pow_nonneg hy_pos.le 8), show (y ^ 8) ^ 2 = y ^ 16 by ring, hy16]
    exact (pow_le_pow_left₀ (by positivity) h1log_y 3).trans (by
      rw [mul_pow, ← hy8, show (17 : ℝ) ^ 3 = 4913 by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy_ge1 (by norm_num : 3 ≤ 8))
        (by norm_num))
  have hpt : ∀ j ∈ Finset.Ico it t, |σ / Real.sqrt (predVar X j ω) - 1| ≤
      (18 * Real.sqrt (Real.log t) * ((1 : ℝ) / Real.sqrt j) +
        8 * (1 + Real.log t) ^ 2 * ((1 : ℝ) / j)) / σ2 := fun j hj ↦ by
    have hpv_ge : σ2 / 2 ≤ predVar X j ω := by
      have := (abs_sub_le_iff.mp (htail_half j hj)).2; linarith
    have hsp : 0 < Real.sqrt (predVar X j ω) := Real.sqrt_pos.mpr (predVar_pos X j ω)
    have hsqrt_ge : σ / 2 ≤ Real.sqrt (predVar X j ω) :=
      (by rw [Real.sqrt_div hσ2_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)] : σ / 2 = Real.sqrt (σ2 / 4)) ▸ Real.sqrt_le_sqrt (by linarith)
    have hfac : |σ - Real.sqrt (predVar X j ω)| * (Real.sqrt (predVar X j ω) + σ) =
        |predVar X j ω - σ2| := by
      rw [← abs_of_pos (add_pos hsp hσ_pos), ← abs_mul, ← abs_neg (predVar X j ω - σ2)]
      congr 1; nlinarith [Real.sq_sqrt hσ2_pos.le, Real.sq_sqrt (predVar_pos X j ω).le]
    have hr_id : |σ / Real.sqrt (predVar X j ω) - 1| =
        |predVar X j ω - σ2| / (Real.sqrt (predVar X j ω) * (Real.sqrt (predVar X j ω) + σ)) := by
      rw [show σ / Real.sqrt (predVar X j ω) - 1 =
          (σ - Real.sqrt (predVar X j ω)) / Real.sqrt (predVar X j ω) by field_simp [hsp.ne'],
        abs_div, abs_of_pos hsp, ← hfac]; field_simp [hsp.ne', (add_pos hsp hσ_pos).ne']
    have hden_ge : σ2 / 2 ≤ Real.sqrt (predVar X j ω) * (Real.sqrt (predVar X j ω) + σ) :=
      (by have := Real.mul_self_sqrt hσ2_pos.le; linarith : σ2 / 2 = (σ / 2) * σ).symm ▸
        mul_le_mul hsqrt_ge (by linarith [hsp.le]) hσ_pos.le hsp.le
    have hstepA := hpred_stepA j (Finset.mem_Icc.mpr ⟨hit1.trans (Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.le⟩)
    rw [Real.sqrt_div hlog_nn, show Real.sqrt (Real.log t) / Real.sqrt j =
      Real.sqrt (Real.log t) * ((1 : ℝ) / Real.sqrt j) by ring] at hstepA
    calc |σ / Real.sqrt (predVar X j ω) - 1|
        ≤ 2 * |predVar X j ω - σ2| / σ2 := hr_id ▸
          (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge).trans_eq (by ring)
      _ ≤ 2 * (9 * (Real.sqrt (Real.log t) * ((1 : ℝ) / Real.sqrt j)) +
            4 * (1 + Real.log t) ^ 2 / j) / σ2 := by gcongr
      _ = _ := by ring
  calc ∑ j ∈ Finset.Ico it t, |σ / Real.sqrt (predVar X j ω) - 1|
      ≤ (18 * Real.sqrt (Real.log t) * (∑ j ∈ Finset.Ico it t, (1 : ℝ) / Real.sqrt j) +
          8 * (1 + Real.log t) ^ 2 * (∑ j ∈ Finset.Ico it t, (1 : ℝ) / j)) / σ2 :=
        (Finset.sum_le_sum hpt).trans_eq (by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    _ ≤ (36 * Real.sqrt (t * Real.log t) + 8 * (4913 * Real.sqrt (t * Real.log t))) / σ2 := by
        rw [Real.sqrt_mul ht_pos.le]
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hit1)
          fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_le_two_mul_sqrt t)
        have h2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hit1)
          fun _ _ _ ↦ by positivity).trans (sum_inv_le_one_add_log t)
        have h3 : (1 + Real.log t) ^ 3 ≤ 4913 * (Real.sqrt t * Real.sqrt (Real.log t)) :=
          hcube.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _)
            (one_le_sqrt_log_of_le ht16)) (by norm_num))
        have h4 : 18 * Real.sqrt (Real.log t) * (∑ j ∈ Finset.Ico it t, (1 : ℝ) / Real.sqrt j) ≤
            36 * (Real.sqrt t * Real.sqrt (Real.log t)) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 18 * Real.sqrt (Real.log t))
          linarith
        have h5 : 8 * (1 + Real.log t) ^ 2 * (∑ j ∈ Finset.Ico it t, (1 : ℝ) / j) ≤
            8 * (4913 * (Real.sqrt t * Real.sqrt (Real.log t))) := by
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * (1 + Real.log t) ^ 2)
          linarith [show 8 * (1 + Real.log t) ^ 2 * (1 + Real.log t) = 8 * (1 + Real.log t) ^ 3
            by ring]
        exact div_le_div_of_nonneg_right (add_le_add h4 h5) hσ2_pos.le
    _ = (39340 / σ2) * Real.sqrt (t * Real.log t) := by ring

private lemma e3_of_peeling {Ω : Type*} {X : ℕ → Ω → ℝ} {μ σ2 : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hσ2_pos : 0 < σ2) (hσ2_le : σ2 ≤ 1 / 4)
    {t : ℕ} (ht : 1 ≤ t) {ω : Ω} (hX01 : ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hG1 : ∀ i ∈ Finset.Icc 1 t,
      |(∑ j ∈ Finset.range i, (X j ω - μ) ^ 2) / i - σ2| ≤ Real.sqrt (3 * Real.log t / i))
    (hG2 : ∀ i ∈ Finset.Icc 1 t,
      |sampleMeanPrefix X i ω - μ| ≤ Real.sqrt (3 * Real.log t / i)) :
    |weightedSampleMean X t ω - sampleMeanPrefix X t ω| ≤
      (bettingConstE3 σ2 / σ2) * Real.sqrt (Real.log t / t) := by
  let t₀ : ℕ := Nat.ceil ((4732 / σ2) ^ 16) + 16
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp [weightedSampleMean_def, sampleMeanPrefix_apply]
  have hμhat_mem := sampleMeanPrefix_mem_Icc hX01 t
  rcases lt_or_ge t t₀ with ht_lt | ht_ge
  · have hwt := weightedSampleMean_mem_Icc ht hX01
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr (by omega)
    have hconst_ge : Real.sqrt (t₀ / Real.log 2) ≤ bettingConstE3 σ2 / σ2 := by
      rw [le_div_iff₀ hσ2_pos, mul_comm, bettingConstE3_def]; exact le_max_right _ _
    have hlog_ge : Real.log 2 / t₀ ≤ Real.log t / t :=
      (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast ht2))
        ht₀_pos.le).trans (div_le_div_of_nonneg_left hlog_nn ht_pos (by exact_mod_cast ht_lt.le))
    have hprod : 1 ≤ Real.sqrt ((t₀ : ℝ) / Real.log 2) * Real.sqrt (Real.log 2 / t₀) := by
      rw [← Real.sqrt_mul (by positivity), show ((t₀ : ℝ) / Real.log 2) * (Real.log 2 / t₀) = 1
        by field_simp [hlog2.ne', ht₀_pos.ne'], Real.sqrt_one]
    exact (abs_sub_le_iff.mpr ⟨by linarith [hwt.2, hμhat_mem.1],
      by linarith [hwt.1, hμhat_mem.2]⟩).trans (hprod.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hlog_ge) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hconst_ge (Real.sqrt_nonneg _))))
  have ht16 : 16 ≤ t := (by omega : 16 ≤ t₀).trans ht_ge
  let it : ℕ := Nat.sqrt (Nat.sqrt t)
  have hit2 : 2 ≤ it := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega : 16 ≤ t) : 4 ≤ Nat.sqrt t)
  have hit1 : 1 ≤ it := by omega
  have hit_pos : (0 : ℝ) < it := Nat.cast_pos.mpr hit1
  have hit4_le : it ^ 4 ≤ t := by
    have h1 : it ^ 2 ≤ Nat.sqrt t := by simpa [sq] using Nat.sqrt_le' (Nat.sqrt t)
    have h2 : (Nat.sqrt t) ^ 2 ≤ t := by simpa [sq] using Nat.sqrt_le' t
    rw [show it ^ 4 = (it ^ 2) ^ 2 by ring]; exact (Nat.pow_le_pow_left h1 2).trans h2
  have hit_le_t : it ≤ t := (Nat.le_self_pow (by omega : 4 ≠ 0) it).trans hit4_le
  let y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt t)))
  have hy_pos : 0 < y := by positivity
  have hy16 : y ^ 16 = t := by
    rw [show y ^ 16 = (((y ^ 2) ^ 2) ^ 2) ^ 2 by ring]; dsimp [y]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht_pos.le]
  have hy_ge1 : 1 ≤ y := by
    by_contra hlt; push Not at hlt
    have := pow_le_one₀ (n := 16) hy_pos.le hlt.le
    have : (16 : ℝ) ≤ t := by exact_mod_cast ht16
    linarith
  have hlog_y : Real.log t ≤ 16 * y := by
    rw [← hy16, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hy_pos]
  have h1log_y : 1 + Real.log t ≤ 17 * y := by linarith
  have hy4_lt : y ^ 4 / 2 < it := by
    have hs1 : Nat.sqrt t < (it + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt t)
    have hs2 : t < (Nat.sqrt t + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt t
    have hs3 : t < (2 * it) ^ 4 := hs2.trans_le ((Nat.pow_le_pow_left hs1 2).trans (by
      rw [show ((it + 1) ^ 2) ^ 2 = (it + 1) ^ 4 by ring]
      exact Nat.pow_le_pow_left (by omega) 4))
    have hreal : (y ^ 4) ^ 4 < (2 * (it : ℝ)) ^ 4 := by
      rw [show (y ^ 4) ^ 4 = y ^ 16 by ring, hy16]; exact_mod_cast hs3
    linarith [lt_of_pow_lt_pow_left₀ 4 (by positivity) hreal]
  have h4732 : 4732 / σ2 ≤ y := le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) hy_pos.le
    (hy16.symm ▸ (Nat.le_ceil _).trans (by
      exact_mod_cast (by omega : Nat.ceil ((4732 / σ2) ^ 16) ≤ t)))
  have hpred_stepA : ∀ i ∈ Finset.Icc 1 t,
      |predVar X i ω - σ2| ≤ 9 * Real.sqrt (Real.log t / i) + 4 * (1 + Real.log t) ^ 2 / i :=
    fun _ hi ↦ predVar_dev_bound_of_peeling hμ ω hX01 hG1 hG2 hi
  have htail_half : ∀ i ∈ Finset.Ico it t, |predVar X i ω - σ2| ≤ σ2 / 2 := fun i hi ↦ by
    have hi_mem : i ∈ Finset.Icc 1 t :=
      Finset.mem_Icc.mpr ⟨hit1.trans (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩
    have hi_gt : y ^ 4 / 2 < (i : ℝ) := hy4_lt.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hi).1)
    have hsq : Real.sqrt (Real.log t / i) ≤ 6 / y := (Real.sqrt_le_sqrt
      ((div_le_div₀ (by positivity) hlog_y (by positivity) hi_gt.le).trans
        ((show (16 * y) / (y ^ 4 / 2) = 32 / y ^ 3 by field_simp [hy_pos.ne']; ring) ▸
          (div_le_div_iff₀ (pow_pos hy_pos 3) (pow_pos hy_pos 2)).mpr
            (by nlinarith [sq_nonneg y])))).trans_eq
      (by rw [show (36 : ℝ) / y ^ 2 = (6 / y) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have hquad_le : 4 * (1 + Real.log t) ^ 2 / i ≤ 2312 / y :=
      (((div_le_div₀ (by positivity) (by nlinarith [h1log_y] :
          4 * (1 + Real.log t) ^ 2 ≤ 1156 * y ^ 2) (by positivity) hi_gt.le).trans_eq
        (show (1156 * y ^ 2) / (y ^ 4 / 2) = 2312 / y ^ 2 by
          field_simp [hy_pos.ne']; ring)).trans
        (div_le_div_of_nonneg_left (by norm_num) hy_pos (by nlinarith : y ≤ y ^ 2)))
    have hσ2_bd : 2366 / y ≤ σ2 / 2 := by
      rw [div_le_div_iff₀ hy_pos two_pos, ← div_le_iff₀' hσ2_pos]; linarith
    linarith [hpred_stepA i hi_mem, show 9 * (6 / y) + 2312 / y = 2366 / y by ring]
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_le_half : σ ≤ 1 / 2 := (Real.sqrt_le_sqrt hσ2_le).trans_eq
    (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  let w : ℕ → ℝ := fun j ↦ σ / Real.sqrt (predVar X j ω)
  have hhead_le : ∑ j ∈ Finset.range it, |w j - 1| ≤ 2 * Real.sqrt t := by
    have h1 : (1 : ℝ) ≤ Real.sqrt it := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hit1)
    have hpt : ∀ j ∈ Finset.range it, |w j - 1| ≤ 2 * Real.sqrt it := fun j hj ↦ by
      have hw_j : w j ≤ Real.sqrt it := by
        rcases j.eq_zero_or_pos with rfl | hj_pos
        · have hw0 : w 0 = 2 * σ := by
            dsimp [w]; rw [predVar_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]; ring
          linarith
        · have hsq : 1 / (2 * Real.sqrt j) ≤ Real.sqrt (predVar X j ω) :=
            (by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show 4 * (j : ℝ) =
              (2 * Real.sqrt j) ^ 2 by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]; ring,
              Real.sqrt_sq (by positivity)] :
                1 / (2 * Real.sqrt j) = Real.sqrt (1 / (4 * (j : ℝ)))) ▸
              Real.sqrt_le_sqrt (one_div_four_mul_le_predVar X hj_pos ω)
          have hwj : w j ≤ 2 * σ * Real.sqrt j :=
            (div_le_div_of_nonneg_left hσ_pos.le (by positivity) hsq).trans_eq
              (by rw [div_div_eq_mul_div, div_one]; ring)
          have hsqrt_j : Real.sqrt j ≤ Real.sqrt it :=
            Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_range.mp hj).le)
          nlinarith [Real.sqrt_nonneg j]
      exact abs_sub_le_iff.mpr ⟨by linarith,
        by linarith [div_nonneg hσ_pos.le (Real.sqrt_nonneg (predVar X j ω))]⟩
    have hit_sqrt_le : (it : ℝ) * Real.sqrt it ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by
      rw [mul_pow, Real.sq_sqrt hit_pos.le,
        show (it : ℝ) ^ 2 * it = ((it ^ 3 : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast (Nat.pow_le_pow_right hit1 (by omega : 3 ≤ 4)).trans hit4_le)
    exact (Finset.sum_le_sum hpt).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; nlinarith)
  have htail_den : (t : ℝ) / 4 ≤ ∑ j ∈ Finset.range t, w j := by
    have hpt : ∀ j ∈ Finset.Ico it t, (1 / 2 : ℝ) ≤ w j := fun j hj ↦ by
      have hpv_le : predVar X j ω ≤ 4 * σ2 := by
        have := (abs_sub_le_iff.mp (htail_half j hj)).1; linarith
      have hsqrt_le : Real.sqrt (predVar X j ω) ≤ 2 * σ := (Real.sqrt_le_sqrt hpv_le).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
      dsimp [w]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (predVar_pos X j ω))]; linarith
    have h2le : (2 : ℝ) * it ≤ t := by
      exact_mod_cast ((Nat.mul_le_mul_right it hit2).trans
        ((Nat.le_mul_self (it * it)).trans_eq (by ring))).trans hit4_le
    have hcard : (t : ℝ) / 2 ≤ ((t - it : ℕ) : ℝ) := by rw [Nat.cast_sub hit_le_t]; linarith
    exact ((mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq'
      (by ring)).trans ((by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] :
        ((t - it : ℕ) : ℝ) * (1 / 2) = ∑ _j ∈ Finset.Ico it t, (1 / 2 : ℝ)) ▸
      ((Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        fun _ _ _ ↦ div_nonneg hσ_pos.le (Real.sqrt_nonneg _))))
  have hnum_tot : ∑ j ∈ Finset.range t, |w j - 1| ≤ (39341 / σ2) * Real.sqrt (t * Real.log t) := by
    have hhead_scale : 2 * Real.sqrt t ≤ (1 / σ2) * Real.sqrt (t * Real.log t) := by
      rw [Real.sqrt_mul ht_pos.le]
      exact (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hσ2_pos]; linarith)
        (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (Real.sqrt_nonneg _) (one_le_sqrt_log_of_le ht16)) (by positivity))
    have hsplit := (Finset.sum_range_add_sum_Ico (fun j ↦ |w j - 1|) hit_le_t).symm
    have htail := weighted_dev_tail_bound ω hσ2_pos ht16 hit1 hy_pos hy_ge1 hy16 h1log_y htail_half
      hpred_stepA
    linarith [hhead_le.trans hhead_scale, show (1 / σ2) * Real.sqrt (t * Real.log t) +
      (39340 / σ2) * Real.sqrt (t * Real.log t) = (39341 / σ2) * Real.sqrt (t * Real.log t)
      by ring]
  have hden_pos : 0 < ∑ j ∈ Finset.range t, w j := by linarith
  have hrew : weightedSampleMean X t ω - sampleMeanPrefix X t ω =
      (∑ j ∈ Finset.range t, (w j - 1) * (X j ω - sampleMeanPrefix X t ω)) /
        ∑ j ∈ Finset.range t, w j := by
    have hwt_σ : weightedSampleMean X t ω =
        (∑ j ∈ Finset.range t, w j * X j ω) / ∑ j ∈ Finset.range t, w j := by
      rw [weightedSampleMean_def, Finset.sum_div,
        show ∑ j ∈ Finset.range t, w j * X j ω =
            σ * ∑ j ∈ Finset.range t, X j ω / Real.sqrt (predVar X j ω) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [w]; ring,
        show ∑ j ∈ Finset.range t, w j = σ * ∑ j ∈ Finset.range t, 1 / Real.sqrt (predVar X j ω) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [w]; ring,
        mul_div_mul_left _ _ hσ_pos.ne', ← Finset.sum_div]
    have hnum_id : ∑ j ∈ Finset.range t, (w j - 1) * (X j ω - sampleMeanPrefix X t ω) =
        (∑ j ∈ Finset.range t, w j * X j ω) -
          sampleMeanPrefix X t ω * ∑ j ∈ Finset.range t, w j := by
      rw [Finset.sum_congr rfl (fun j _ ↦ show (w j - 1) * (X j ω - sampleMeanPrefix X t ω) =
          w j * X j ω - sampleMeanPrefix X t ω * w j - X j ω + sampleMeanPrefix X t ω by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ∑ j ∈ Finset.range t, X j ω = t * sampleMeanPrefix X t ω by
          rw [sampleMeanPrefix_apply, mul_div_cancel₀ _ ht_pos.ne']]; ring
    rw [hwt_σ, hnum_id, sub_div, mul_div_cancel_right₀ _ hden_pos.ne']
  have hnum_abs : |∑ j ∈ Finset.range t, (w j - 1) * (X j ω - sampleMeanPrefix X t ω)| ≤
      ∑ j ∈ Finset.range t, |w j - 1| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.mpr
        ⟨by linarith [(hX01 j).2, hμhat_mem.1], by linarith [(hX01 j).1, hμhat_mem.2]⟩))
  have hsqrt_quot : Real.sqrt (t * Real.log t) / t = Real.sqrt (Real.log t / t) := by
    rw [Real.sqrt_div hlog_nn, Real.sqrt_mul ht_pos.le, div_eq_div_iff ht_pos.ne'
      (Real.sqrt_pos.mpr ht_pos).ne', mul_right_comm, Real.mul_self_sqrt ht_pos.le, mul_comm]
  have hconst_le : 4 * 39341 ≤ bettingConstE3 σ2 :=
    (by norm_num : 4 * 39341 ≤ (157364 : ℝ)).trans (bettingConstE3_def σ2 ▸ le_max_left _ _)
  rw [hrew, abs_div, abs_of_pos hden_pos]
  calc |∑ j ∈ Finset.range t, (w j - 1) * (X j ω - sampleMeanPrefix X t ω)| /
          ∑ j ∈ Finset.range t, w j
      ≤ ((39341 / σ2) * Real.sqrt (t * Real.log t)) / ((t : ℝ) / 4) :=
        div_le_div₀ (by positivity) (hnum_abs.trans hnum_tot) (by positivity) htail_den
    _ = ((4 * 39341) / σ2) * (Real.sqrt (t * Real.log t) / t) := by ring
    _ ≤ (bettingConstE3 σ2 / σ2) * Real.sqrt (Real.log t / t) := by rw [hsqrt_quot]; gcongr

/-- Deviation event `E_{t,1} = {|μ̂_t - μ| ≤ √(log t / t)}` (`lemma:betting-CI-2`). -/
def eventE1 {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) : Set Ω :=
  {ω | |sampleMeanPrefix X t ω - μ| ≤ Real.sqrt (Real.log t / t)}

/-- Deviation event `E_{t,2} = {|σ̃_t² - σ²| ≤ √(log t / t)}` (`lemma:betting-CI-2`). -/
def eventE2 {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) (t : ℕ) : Set Ω :=
  {ω | |(∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) / t - σ2| ≤ Real.sqrt (Real.log t / t)}

/-- Deviation event `E_{t,3} = {|μ̃_t - μ̂_t| ≤ (c_e3 σ² / σ²) √(log t / t)}`
(`lemma:betting-CI-2`). -/
def eventE3 {Ω : Type*} (X : ℕ → Ω → ℝ) (σ2 : ℝ) (t : ℕ) : Set Ω :=
  {ω | |weightedSampleMean X t ω - sampleMeanPrefix X t ω| ≤
    (bettingConstE3 σ2 / σ2) * Real.sqrt (Real.log t / t)}

/-- Combined good event `E_t = E_{t,1} ∩ E_{t,2} ∩ E_{t,3}` for `t ≥ 1` and `E_0 = univ`
(`lemma:betting-CI-2`, `lemma:betting-CI-3`). -/
def eventE {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) (t : ℕ) : Set Ω :=
  if t = 0 then Set.univ else eventE1 X μ t ∩ eventE2 X μ σ2 t ∩ eventE3 X σ2 t

lemma eventE1_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) :
    eventE1 X μ t = {ω | |sampleMeanPrefix X t ω - μ| ≤ Real.sqrt (Real.log t / t)} := by rfl

lemma eventE2_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) (t : ℕ) :
    eventE2 X μ σ2 t =
      {ω | |(∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) / t - σ2| ≤ Real.sqrt (Real.log t / t)} := by
  rfl

lemma eventE3_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ2 : ℝ) (t : ℕ) :
    eventE3 X σ2 t =
      {ω | |weightedSampleMean X t ω - sampleMeanPrefix X t ω| ≤
        (bettingConstE3 σ2 / σ2) * Real.sqrt (Real.log t / t)} := by rfl

lemma eventE_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) (t : ℕ) :
    eventE X μ σ2 t =
      if t = 0 then Set.univ else eventE1 X μ t ∩ eventE2 X μ σ2 t ∩ eventE3 X σ2 t := by rfl

lemma eventE_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) : eventE X μ σ2 0 = Set.univ := by
  simp [eventE]

lemma eventE_of_ne_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ2 : ℝ) {t : ℕ} (ht : t ≠ 0) :
    eventE X μ σ2 t = eventE1 X μ t ∩ eventE2 X μ σ2 t ∩ eventE3 X σ2 t := by
  simp [eventE, ht]

/-- `lemma:betting-CI-2`: for `Var(X₀) > 0` and all `t ≥ 1`, `P(E_t^c) ≤ 8 / t^2`. -/
theorem lemma_betting_CI_2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < variance (X 0) P)
    {t : ℕ} (ht : 1 ≤ t) :
    P.real (eventE X (∫ ω, X 0 ω ∂P) (variance (X 0) P) t)ᶜ ≤ 8 / (t : ℝ) ^ 2 := by
  set μ : ℝ := ∫ ω, X 0 ω ∂P
  set σ2 : ℝ := variance (X 0) P
  have hμ_mem := integral_mem_Icc_of_ae_mem_Icc (hX 0) (hX01 0)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - μ) ^ 2
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ ((hX k).sub_const μ).pow_const 2
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ x ↦ (x - μ) ^ 2) (fun _ ↦ (measurable_id.sub_const μ).pow_const 2)
  have hZ_01 : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    (hX01 k).mono fun _ hω ↦ ⟨sq_nonneg _, by nlinarith [hω.1, hω.2, hμ_mem.1, hμ_mem.2]⟩
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = σ2 := fun k ↦ by
    change ∫ ω, ((fun x : ℝ ↦ (id x - μ) ^ 2) ∘ X k) ω ∂P = σ2
    rw [((hident k).comp ((measurable_id.sub_const μ).pow_const 2)).integral_eq]
    exact (variance_eq_integral (hX 0).aemeasurable).symm
  have hE1 : P.real (eventE1 X μ t)ᶜ ≤ 2 / (t : ℝ) ^ 2 :=
    (by ext ω; simp [eventE1] : (eventE1 X μ t)ᶜ =
      {ω | Real.sqrt (Real.log t / t) < |sampleMeanPrefix X t ω - μ|}) ▸
      hoeffding_deviation_two_div_sq hX hindep hX01 (fun k ↦ (hident k).integral_eq) ht
  have hE2 : P.real (eventE2 X μ σ2 t)ᶜ ≤ 2 / (t : ℝ) ^ 2 :=
    (by ext ω; simp [eventE2, sampleMeanPrefix_apply, Z] : (eventE2 X μ σ2 t)ᶜ =
      {ω | Real.sqrt (Real.log t / t) < |sampleMeanPrefix Z t ω - σ2|}) ▸
      hoeffding_deviation_two_div_sq hZ_meas hZ_indep hZ_01 hZ_mean ht
  let G1c :=
    {ω | ∃ i ∈ Finset.Icc 1 t, Real.sqrt (3 * Real.log t / i) < |sampleMeanPrefix Z i ω - σ2|}
  let G2c :=
    {ω | ∃ i ∈ Finset.Icc 1 t, Real.sqrt (3 * Real.log t / i) < |sampleMeanPrefix X i ω - μ|}
  let B0 : Set Ω := {ω | ¬ ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1}
  have hG1c : P.real G1c ≤ 2 / (t : ℝ) ^ 2 :=
    peeling_uniform_deviation_le hZ_meas hZ_indep hZ_01 hZ_mean ht
  have hG2c : P.real G2c ≤ 2 / (t : ℝ) ^ 2 :=
    peeling_uniform_deviation_le hX hindep hX01 (fun k ↦ (hident k).integral_eq) ht
  have hB0 : P.real B0 = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ B0 := (ae_all_iff.mpr hX01).mono fun _ h ↦ not_not.mpr h
    rw [measureReal_def, show P B0 = 0 by simpa [B0] using ae_iff.mp hae, ENNReal.toReal_zero]
  have hE3_sub : (eventE3 X σ2 t)ᶜ ⊆ G1c ∪ G2c ∪ B0 := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, G1c, G2c, B0, Set.mem_ofPred_eq, not_exists, not_and,
      not_lt, not_not] at hnot
    exact hω (e3_of_peeling hμ_mem hvar (variance_le_one_fourth_of_ae_mem_Icc (hX 0) (hX01 0))
      ht hnot.2 (fun i hi ↦ by have h := hnot.1.1 i hi; rwa [sampleMeanPrefix_apply] at h)
      hnot.1.2)
  have hE3 : P.real (eventE3 X σ2 t)ᶜ ≤ 4 / (t : ℝ) ^ 2 := by
    linarith [measureReal_mono hE3_sub (measure_ne_top P _),
      measureReal_union_le (μ := P) (G1c ∪ G2c) B0, measureReal_union_le (μ := P) G1c G2c,
      show 2 / (t : ℝ) ^ 2 + 2 / (t : ℝ) ^ 2 + 0 = 4 / (t : ℝ) ^ 2 by ring]
  have ht0 : t ≠ 0 := by omega
  rw [show (eventE X μ σ2 t)ᶜ = (eventE1 X μ t)ᶜ ∪ (eventE2 X μ σ2 t)ᶜ ∪ (eventE3 X σ2 t)ᶜ by
    simp only [eventE, ht0, ↓reduceIte, Set.compl_inter]]
  linarith [measureReal_union_le (μ := P) ((eventE1 X μ t)ᶜ ∪ (eventE2 X μ σ2 t)ᶜ)
    (eventE3 X σ2 t)ᶜ, measureReal_union_le (μ := P) (eventE1 X μ t)ᶜ (eventE2 X μ σ2 t)ᶜ,
    show 2 / (t : ℝ) ^ 2 + 2 / (t : ℝ) ^ 2 + 4 / (t : ℝ) ^ 2 = 8 / (t : ℝ) ^ 2 by ring]

end Papers.arxiv_2310_01547

