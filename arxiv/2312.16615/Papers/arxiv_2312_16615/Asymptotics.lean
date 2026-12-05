module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16615.TwoSide

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Constrained Quantization Dimension, Coefficient, and Unconstrained Comparison

This module formalizes under standard Lean axioms the asymptotic quantization analysis from
Section 4 of Biteng, Caguiat, Deb, Roychowdhury, and Villanueva, *Constrained quantization for a
uniform distribution* (`arXiv:2312.16615v1`).

## Main declarations

- `existsUnique_even_bracket`, `paperQuantError_even_sandwiched`,
  `paperQuantError_even_sandwiched_of_bracket`, `paperQuantError_sub_quarter_sandwiched`,
  `tendsto_paperQuantError`, `paperLimQuantError_eq`, `paperQuantError_sub_lim_pos`: unique even
  bracketing $2\ell(n) \le n < 2(\ell(n)+1)$, monotonicity sandwich
  $V_{2(\ell(n)+1)}(P) \le V_n(P) \le V_{2\ell(n)}(P)$, asymptotic quantization error
  $V_\infty(P) = 1/4$, and sharp inverse-square bounds on $V_n(P) - V_\infty(P)$.
- `tendsto_quantDimSeq_baseUniformMeasure`, `hasConstrainedQuantDim_baseUniformMeasure`,
  `constrainedQuantDim_baseUniformMeasure`: existence and evaluation $D(P) = 1$ of the constrained
  quantization dimension for `baseUniformMeasure` on `constraintSet`.
- `quantCoeffSeq_one_baseUniformMeasure_eq`, `quantCoeffSeq_one_baseUniformMeasure_sandwiched`,
  `tendsto_quantCoeffSeq_one_baseUniformMeasure`, `hasConstrainedQuantCoeff_one_baseUniformMeasure`,
  `hasConstrainedQuantCoeff_baseUniformMeasure`, `constrainedQuantCoeff_one_baseUniformMeasure`,
  `constrainedQuantCoeff_baseUniformMeasure`, `constrainedQuantCoeff_baseUniformMeasure_pos`:
  existence, positivity, and exact evaluation $1/12$ of the $D(P)$-dimensional constrained
  quantization coefficient.
- `support_baseUniformMeasure`, `paperDistortion_univ_ge_and_eq_iff`,
  `constrainedQuantError_univ_baseUniformMeasure`, `isOptimalPointSet_univ_iff`,
  `tendsto_constrainedQuantError_univ_baseUniformMeasure`, `limQuantError_univ_baseUniformMeasure`,
  `hasConstrainedQuantDim_univ_baseUniformMeasure`, `constrainedQuantDim_univ_baseUniformMeasure`,
  `hasConstrainedQuantCoeff_univ_baseUniformMeasure`,
  `constrainedQuantCoeff_univ_baseUniformMeasure`,
  `constrained_vs_unconstrained_baseUniformMeasure`:
  exact unconstrained quantization ($S = \mathbb{R}^2$) of `baseUniformMeasure` and comparison with
  the constrained regime on `constraintSet`.

## Source correspondence

- Section 4 (`main.tex`, lines 793–836):
  - Even-index sandwich and $V_\infty(P) = 1/4$ (lines 802–804): `existsUnique_even_bracket`,
    `paperQuantError_even_sandwiched`, `paperQuantError_sub_quarter_sandwiched`,
    `tendsto_paperQuantError`, `paperLimQuantError_eq`.
  - Theorem 4.1 (`\label{theo3}`, lines 797–817): `tendsto_quantDimSeq_baseUniformMeasure`,
    `hasConstrainedQuantDim_baseUniformMeasure`, `constrainedQuantDim_baseUniformMeasure`.
  - Theorem 4.2 (`\label{theo4}`, lines 820–831):
    `quantCoeffSeq_one_baseUniformMeasure_sandwiched`,
    `hasConstrainedQuantCoeff_one_baseUniformMeasure`,
    `hasConstrainedQuantCoeff_baseUniformMeasure`, `constrainedQuantCoeff_baseUniformMeasure`,
    `constrainedQuantCoeff_baseUniformMeasure_pos`.
  - Remark 4.3 (`\label{rem1}`, lines 833–835): `support_baseUniformMeasure`,
    `constrainedQuantError_univ_baseUniformMeasure`, `limQuantError_univ_baseUniformMeasure`,
    `constrainedQuantDim_univ_baseUniformMeasure`, `constrainedQuantCoeff_univ_baseUniformMeasure`,
    `constrained_vs_unconstrained_baseUniformMeasure`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2312_16615

/-! ### 1. Asymptotic Quantization Error $V_\infty(P) = 1 / 4$ and Even Bracketing -/

private lemma asymp_split_constraint_finset {α : Finset Plane}
    (hαS : (α : Set Plane) ⊆ constraintSet) :
    ∃ A B : Finset Plane,
      (A : Set Plane) ⊆ sideS1 ∧ (B : Set Plane) ⊆ sideS2 ∧
      A ∪ B = α ∧ A.card + B.card = α.card := by
  classical
  let A : Finset Plane := α.filter (fun p : Plane ↦ p 0 ≤ 1)
  let B : Finset Plane := α.filter (fun p : Plane ↦ ¬ p 0 ≤ 1)
  have hAB : A ∪ B = α := Finset.filter_union_filter_not_eq (fun p : Plane ↦ p 0 ≤ 1) α
  have hdisj : Disjoint A B := Finset.disjoint_left.2 fun _ hp1 hp2 ↦
    (Finset.mem_filter.1 hp2).2 (Finset.mem_filter.1 hp1).2
  refine ⟨A, B, fun p hp ↦ ?_, fun q hq ↦ ?_, hAB,
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hAB)⟩
  · obtain ⟨hpα, hp1⟩ := Finset.mem_filter.1 hp
    rcases (hαS hpα : p ∈ sideS1 ∪ sideS2) with hs1 | hs2
    · exact hs1
    · obtain ⟨h1p, _, hpy⟩ := mem_sideS2_iff.1 hs2
      have hx1 : p 0 = 1 := le_antisymm hp1 h1p
      exact mem_sideS1_iff.2 ⟨by linarith, hp1, by rw [hpy, hx1]; ring⟩
  · obtain ⟨hqα, hq1⟩ := Finset.mem_filter.1 hq
    rcases (hαS hqα : q ∈ sideS1 ∪ sideS2) with hs1 | hs2
    · exact absurd (mem_sideS1_iff.1 hs1).2.1 hq1
    · exact hs2

private lemma asymp_twoSideError_diag_eq {k : ℕ} (hk : 1 ≤ k) :
    twoSideError k k = 1 / 4 + 1 / (48 * (k : ℝ) ^ 2) := by
  rw [twoSideError_diag hk]; ring

private lemma asymp_twoSideError_diag_lt_one {k : ℕ} (hk : 1 ≤ k) :
    twoSideError k k < 1 := by
  rw [asymp_twoSideError_diag_eq hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    nlinarith
  have hle : 1 / (48 * (k : ℝ) ^ 2) ≤ 1 / 48 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma asymp_paperDistortion_constraint_cases {n : ℕ} (hn : 1 ≤ n) {α : Finset Plane}
    (hαS : (α : Set Plane) ⊆ constraintSet) (h1 : 1 ≤ α.card) (hcard : α.card ≤ n) :
    1 + 1 / (12 * (n : ℝ) ^ 2) ≤ paperDistortion (α : Set Plane) ∨
      ∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ l + m ≤ n ∧
        twoSideError l m ≤ paperDistortion (α : Set Plane) := by
  obtain ⟨A, B, hAS1, hBS2, hAB, hsum⟩ := asymp_split_constraint_finset hαS
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [Finset.empty_union] at hAB; subst hAB
    exact Or.inl (paperDistortion_sideS2_ge_and_eq_iff hn (Finset.card_pos.1 h1) hBS2 hcard).1
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · rw [Finset.union_empty] at hAB; subst hAB
      exact Or.inl (paperDistortion_sideS1_ge_and_eq_iff hn hAne hAS1 hcard).1
    · subst hAB
      have hl : 1 ≤ A.card := Finset.card_pos.2 hAne
      have hm : 1 ≤ B.card := Finset.card_pos.2 hBne
      exact Or.inr ⟨A.card, B.card, hl, hm, by omega,
        (paperDistortion_twoSide_ge_and_eq_iff hl hm hAne hBne hAS1 hBS2 le_rfl le_rfl).1⟩

private lemma asymp_paperQuantError_one : paperQuantError 1 = 13 / 12 := by
  let A₀ : Finset Plane := gridS1Set 1 (1 / (2 * ((1 : ℕ) : ℝ)))
  have hA₀_sub : (A₀ : Set Plane) ⊆ sideS1 := gridS1Set_subset_sideS1 (by norm_num) (by norm_num)
  have hA₀_card : A₀.card = 1 := card_gridS1Set (by norm_num)
  have hA₀_dist : paperDistortion (A₀ : Set Plane) = 13 / 12 := by
    rw [(paperDistortion_sideS1_ge_and_eq_iff le_rfl
      (gridS1Set_nonempty le_rfl _) hA₀_sub hA₀_card.le).2.2 rfl]; norm_num
  refine le_antisymm ((constrainedQuantError_le_of_finset (hA₀_sub.trans Set.subset_union_left)
      hA₀_card.symm.le hA₀_card.le).trans_eq hA₀_dist)
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      le_rfl) ?_)
  rintro _ ⟨α, hαS, h1, hn, rfl⟩
  rcases asymp_paperDistortion_constraint_cases le_rfl hαS h1 hn with hge | ⟨l, m, hl, hm, hlm, _⟩
  · norm_num at hge; exact hge
  · omega

private lemma asymp_paperQuantError_even {k : ℕ} (hk : 1 ≤ k) :
    paperQuantError (2 * k) = twoSideError k k := by
  refine le_antisymm ?_
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      (by omega)) ?_)
  · have hcard : (twoSideSet k k).card = 2 * k := by rw [card_twoSideSet hk hk]; omega
    exact (constrainedQuantError_le_of_finset (twoSideSet_subset_constraintSet hk hk)
      (by omega) hcard.le).trans_eq (paperDistortion_twoSideSet hk hk)
  · rintro _ ⟨α, hαS, h1, hn, rfl⟩
    rcases asymp_paperDistortion_constraint_cases (n := 2 * k) (by omega) hαS h1 hn with hge1 |
      ⟨l, m, hl, hm, hlm, hge⟩
    · have hnn : (0 : ℝ) ≤ 1 / (12 * ((2 * k : ℕ) : ℝ) ^ 2) := by positivity
      linarith [asymp_twoSideError_diag_lt_one hk]
    · exact (twoSideError_even_min_iff hk hl hm hlm).1.trans hge

private lemma asymp_paperQuantError_odd {k : ℕ} (hk : 1 ≤ k) :
    paperQuantError (2 * k + 1) = twoSideError (k + 1) k := by
  refine le_antisymm ?_
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      (by omega)) ?_)
  · have hcard : (twoSideSet (k + 1) k).card = 2 * k + 1 := by
      rw [card_twoSideSet (by omega) hk]; omega
    exact (constrainedQuantError_le_of_finset (twoSideSet_subset_constraintSet (by omega) hk)
      (by omega) hcard.le).trans_eq (paperDistortion_twoSideSet (by omega) hk)
  · rintro _ ⟨α, hαS, h1, hn, rfl⟩
    rcases asymp_paperDistortion_constraint_cases (n := 2 * k + 1) (by omega) hαS h1 hn with hge1 |
      ⟨l, m, hl, hm, hlm, hge⟩
    · have hnn : (0 : ℝ) ≤ 1 / (12 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by positivity
      linarith [twoSideError_strict_anti_left hk (by omega : k < k + 1) hk,
        asymp_twoSideError_diag_lt_one hk]
    · exact (twoSideError_odd_min_iff hk hl hm hlm).1.trans hge

private lemma asymp_paperQuantError_strict_anti {n : ℕ} (hn : 1 ≤ n) :
    paperQuantError (n + 1) < paperQuantError n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h2 : (1 + 1 : ℕ) = 2 * 1 := rfl
    rw [asymp_paperQuantError_one, h2, asymp_paperQuantError_even le_rfl, twoSideError_one_one]
    norm_num
  · have hk : 1 ≤ n / 2 := by omega
    rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with hn_eq | hn_eq
    · rw [hn_eq, asymp_paperQuantError_odd hk, asymp_paperQuantError_even hk]
      exact twoSideError_strict_anti_left hk (by omega) hk
    · have hnext : 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) := by omega
      rw [hn_eq, hnext, asymp_paperQuantError_even (by omega), asymp_paperQuantError_odd hk]
      exact twoSideError_strict_anti_right (by omega) hk (by omega)

private lemma asymp_tendsto_div_two_atTop : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun _ hn ↦ by omega⟩

/-- Every natural number $n$ admits a unique natural number $\ell$ satisfying
$2\ell \le n < 2(\ell + 1)$, namely $\ell = \lfloor n / 2 \rfloor$. -/
theorem existsUnique_even_bracket (n : ℕ) :
    ∃! l : ℕ, 2 * l ≤ n ∧ n < 2 * (l + 1) :=
  ⟨n / 2, ⟨by omega, by omega⟩, fun _ ⟨_, _⟩ ↦ by omega⟩

/-- For any $n$ bracketed between $2\ell$ and $2(\ell + 1)$ with $\ell \ge 1$, the constrained
quantization error satisfies $V_{2(\ell + 1)}(P) \le V_n(P) \le V_{2\ell}(P)$. -/
theorem paperQuantError_even_sandwiched_of_bracket {n l : ℕ} (hl : 1 ≤ l)
    (hlo : 2 * l ≤ n) (hhi : n < 2 * (l + 1)) :
    paperQuantError (2 * (l + 1)) ≤ paperQuantError n ∧
      paperQuantError n ≤ paperQuantError (2 * l) :=
  ⟨constrainedQuantError_antitone baseUniformMeasure (by omega) (by omega) constraintSet_nonempty,
    constrainedQuantError_antitone baseUniformMeasure (by omega) hlo constraintSet_nonempty⟩

/-- Even-index sandwich
$V_{2(\lfloor n/2 \rfloor + 1)}(P) \le V_n(P) \le V_{2\lfloor n/2 \rfloor}(P)$ for all $n \ge 2$. -/
theorem paperQuantError_even_sandwiched {n : ℕ} (hn : 2 ≤ n) :
    paperQuantError (2 * (n / 2 + 1)) ≤ paperQuantError n ∧
      paperQuantError n ≤ paperQuantError (2 * (n / 2)) :=
  paperQuantError_even_sandwiched_of_bracket (by omega) (by omega) (by omega)

/-- Sharp inverse-square bounds on $V_n(P) - 1/4$ for all $n \ge 2$:
$\frac{1}{48(\lfloor n/2 \rfloor + 1)^2} \le V_n(P) - \frac{1}{4} \le
\frac{1}{48 \lfloor n/2 \rfloor^2}$. -/
theorem paperQuantError_sub_quarter_sandwiched {n : ℕ} (hn : 2 ≤ n) :
    1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) ≤ paperQuantError n - 1 / 4 ∧
      paperQuantError n - 1 / 4 ≤ 1 / (48 * ((n / 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := paperQuantError_even_sandwiched hn
  rw [asymp_paperQuantError_even (by omega), asymp_twoSideError_diag_eq (by omega)] at hlo
  rw [asymp_paperQuantError_even (by omega), asymp_twoSideError_diag_eq (by omega)] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma asymp_tendsto_inv_natCast :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma asymp_tendsto_inv_const_mul_sq (c : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / (c * (k : ℝ) ^ 2)) atTop (nhds 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ c⁻¹ * ((k : ℝ)⁻¹) ^ 2) atTop (nhds (c⁻¹ * 0 ^ 2)) :=
    tendsto_const_nhds.mul (asymp_tendsto_inv_natCast.pow 2)
  have hlim0 : c⁻¹ * (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hlim0] at h0
  exact h0.congr fun k ↦ by rw [one_div, mul_inv, inv_pow]

/-- Convergence $\lim_{n \to \infty} V_n(P) = 1/4$ of the constrained quantization error for
`baseUniformMeasure` on `constraintSet`. -/
theorem tendsto_paperQuantError :
    Tendsto paperQuantError atTop (nhds (1 / 4 : ℝ)) := by
  have hsub : Tendsto (fun n : ℕ ↦ paperQuantError n - 1 / 4) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((asymp_tendsto_inv_const_mul_sq 48).comp asymp_tendsto_div_two_atTop)
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
      ((eventually_ge_atTop 2).mono fun n hn ↦ (paperQuantError_sub_quarter_sandwiched hn).2)
    have hlo := (paperQuantError_sub_quarter_sandwiched hn).1
    have hnn : (0 : ℝ) ≤ 1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  have hadd := hsub.add (tendsto_const_nhds (x := (1 / 4 : ℝ)))
  norm_num at hadd
  exact hadd.congr fun n ↦ by ring

/-- Exact asymptotic constrained quantization error $V_\infty(P) = 1/4$ for `baseUniformMeasure` on
`constraintSet`. -/
theorem paperLimQuantError_eq :
    limQuantError baseUniformMeasure constraintSet = 1 / 4 :=
  tendsto_nhds_unique (tendsto_constrainedQuantError baseUniformMeasure constraintSet_nonempty)
    tendsto_paperQuantError

/-- For every $n \ge 1$, the constrained quantization error strictly exceeds $V_\infty(P) = 1/4$. -/
theorem paperQuantError_sub_lim_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < paperQuantError n - limQuantError baseUniformMeasure constraintSet := by
  rw [paperLimQuantError_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [asymp_paperQuantError_one]; norm_num
  · have hlo := (paperQuantError_sub_quarter_sandwiched hn2).1
    have hpos : (0 : ℝ) < 1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith

/-! ### 2. Constrained Quantization Dimension $D(P) = 1$ -/

private lemma asymp_neg_log_inv_const_mul_sq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    -Real.log (1 / (c * m ^ 2)) = Real.log c + 2 * Real.log m := by
  rw [one_div, Real.log_inv, neg_neg, Real.log_mul hc.ne' (pow_ne_zero 2 hm.ne'),
    Real.log_pow, Nat.cast_ofNat]

private lemma asymp_neg_log_paperQuantError_sandwiched {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log 48 + 2 * Real.log ((n / 2 : ℕ) : ℝ) ∧
      Real.log 48 + 2 * Real.log ((n / 2 : ℕ) : ℝ) ≤
        -Real.log (paperQuantError n - limQuantError baseUniformMeasure constraintSet) ∧
      -Real.log (paperQuantError n - limQuantError baseUniformMeasure constraintSet) ≤
        Real.log 48 + 2 * Real.log ((n / 2 + 1 : ℕ) : ℝ) := by
  rw [paperLimQuantError_eq]
  obtain ⟨hlo, hhi⟩ := paperQuantError_sub_quarter_sandwiched hn
  have hl1 : 1 ≤ n / 2 := by omega
  have hl_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.2 hl1
  have hl1_pos : (0 : ℝ) < ((n / 2 + 1 : ℕ) : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < 1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hlog_lo := Real.log_le_log ha_pos hlo
  have hlog_hi := Real.log_le_log (lt_of_lt_of_le ha_pos hlo) hhi
  have hL := asymp_neg_log_inv_const_mul_sq (by norm_num : (0 : ℝ) < 48) hl_pos
  have hR := asymp_neg_log_inv_const_mul_sq (by norm_num : (0 : ℝ) < 48) hl1_pos
  have hpos_48 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  have hnn_l : 0 ≤ Real.log ((n / 2 : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 hl1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma asymp_quantDimSeq_sandwiched {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.log (2 * ((n / 2 : ℕ) : ℝ)) /
        (Real.log 48 + 2 * Real.log ((n / 2 + 1 : ℕ) : ℝ)) ≤
      quantDimSeq baseUniformMeasure constraintSet n ∧
    quantDimSeq baseUniformMeasure constraintSet n ≤
      2 * Real.log (2 * ((n / 2 + 1 : ℕ) : ℝ)) /
        (Real.log 48 + 2 * Real.log ((n / 2 : ℕ) : ℝ)) := by
  obtain ⟨hden_lo_pos, hden_lo, hden_hi⟩ := asymp_neg_log_paperQuantError_sandwiched hn
  have h2l_le_n : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hn_le_2l1 : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
  have h2l_gt1 : (1 : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) := by
    linarith [(Nat.one_le_cast (α := ℝ)).2 (by omega : 1 ≤ n / 2)]
  have hlog_2l_pos : 0 < Real.log (2 * ((n / 2 : ℕ) : ℝ)) := Real.log_pos h2l_gt1
  have hnum_lo : 2 * Real.log (2 * ((n / 2 : ℕ) : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2l_le_n) (by norm_num)
  have hnum_hi : 2 * Real.log (n : ℝ) ≤ 2 * Real.log (2 * ((n / 2 + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hn_le_2l1) (by norm_num)
  have hden_mid_pos := lt_of_lt_of_le hden_lo_pos hden_lo
  change _ ≤ 2 * Real.log (n : ℝ) /
      (-Real.log (paperQuantError n - limQuantError baseUniformMeasure constraintSet)) ∧
    2 * Real.log (n : ℝ) /
      (-Real.log (paperQuantError n - limQuantError baseUniformMeasure constraintSet)) ≤ _
  exact ⟨(div_le_div_of_nonneg_left (by linarith) hden_mid_pos hden_hi).trans
      (div_le_div_of_nonneg_right hnum_lo hden_mid_pos.le),
    (div_le_div_of_nonneg_right hnum_hi hden_mid_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith) hden_lo_pos hden_lo)⟩

private lemma asymp_tendsto_inv_log_nat :
    Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma asymp_tendsto_log_succ_sub :
    Tendsto (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add asymp_tendsto_inv_natCast
  rw [add_zero] at h1
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((1 : ℝ) + (k : ℝ)⁻¹)) atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at hlog
  refine hlog.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hmul : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by push_cast; field_simp [hk0.ne']
  rw [hmul, Real.log_mul hk0.ne' (by positivity), add_sub_cancel_left]

private lemma asymp_tendsto_log_lin_term (c : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ c * (Real.log (k : ℝ))⁻¹ + 1 + u k * (Real.log (k : ℝ))⁻¹)
      atTop (nhds 1) := by
  have h := ((tendsto_const_nhds (x := c).mul asymp_tendsto_inv_log_nat).add
    (tendsto_const_nhds (x := (1 : ℝ)))).add (hu.mul asymp_tendsto_inv_log_nat)
  have h1 : c * 0 + 1 + 0 * 0 = (1 : ℝ) := by norm_num
  rwa [h1] at h

private lemma asymp_log_ratio_congr {k : ℕ} (hk : 2 ≤ k) (c u v : ℝ) :
    (c * (Real.log (k : ℝ))⁻¹ + 1 + u * (Real.log (k : ℝ))⁻¹) /
        (Real.log 48 / 2 * (Real.log (k : ℝ))⁻¹ + 1 + v * (Real.log (k : ℝ))⁻¹) =
      (2 * c + 2 * Real.log (k : ℝ) + 2 * u) /
        (Real.log 48 + 2 * Real.log (k : ℝ) + 2 * v) := by
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have h1 : c * (Real.log (k : ℝ))⁻¹ + 1 + u * (Real.log (k : ℝ))⁻¹ =
      (2 * c + 2 * Real.log (k : ℝ) + 2 * u) / (2 * Real.log (k : ℝ)) := by
    simp only [inv_eq_one_div]; field_simp [hlog_pos.ne']
  have h2 : Real.log 48 / 2 * (Real.log (k : ℝ))⁻¹ + 1 + v * (Real.log (k : ℝ))⁻¹ =
      (Real.log 48 + 2 * Real.log (k : ℝ) + 2 * v) / (2 * Real.log (k : ℝ)) := by
    simp only [inv_eq_one_div]; field_simp [hlog_pos.ne']
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hlog_pos.ne')]

private lemma asymp_tendsto_dim_lower :
    Tendsto (fun k : ℕ ↦
      2 * Real.log (2 * (k : ℝ)) / (Real.log 48 + 2 * Real.log ((k + 1 : ℕ) : ℝ)))
      atTop (nhds 1) := by
  have hlim := (asymp_tendsto_log_lin_term (Real.log 2) tendsto_const_nhds).div
    (asymp_tendsto_log_lin_term (Real.log 48 / 2) asymp_tendsto_log_succ_sub) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  rw [Pi.div_apply]; dsimp only
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [asymp_log_ratio_congr hk, Real.log_mul two_ne_zero hk_pos.ne']
  congr 1 <;> ring

private lemma asymp_tendsto_dim_upper :
    Tendsto (fun k : ℕ ↦
      2 * Real.log (2 * ((k + 1 : ℕ) : ℝ)) / (Real.log 48 + 2 * Real.log (k : ℝ)))
      atTop (nhds 1) := by
  have hlim := (asymp_tendsto_log_lin_term (Real.log 2) asymp_tendsto_log_succ_sub).div
    (asymp_tendsto_log_lin_term (Real.log 48 / 2) tendsto_const_nhds) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  rw [Pi.div_apply]; dsimp only
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [asymp_log_ratio_congr hk, Real.log_mul two_ne_zero hk1_pos.ne']
  congr 1 <;> ring

/-- Convergence $\lim_{n \to \infty} \frac{2 \log n}{-\log(V_n(P) - V_\infty(P))} = 1$ of the
constrained quantization dimension sequence for `baseUniformMeasure` on `constraintSet`. -/
theorem tendsto_quantDimSeq_baseUniformMeasure :
    Tendsto (quantDimSeq baseUniformMeasure constraintSet) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (asymp_tendsto_dim_lower.comp asymp_tendsto_div_two_atTop)
    (asymp_tendsto_dim_upper.comp asymp_tendsto_div_two_atTop)
    ((eventually_ge_atTop 2).mono fun _ hn ↦ (asymp_quantDimSeq_sandwiched hn).1)
    ((eventually_ge_atTop 2).mono fun _ hn ↦ (asymp_quantDimSeq_sandwiched hn).2)

/-- The constrained quantization dimension $D(P)$ of `baseUniformMeasure` on `constraintSet` exists
and equals $1$. -/
theorem hasConstrainedQuantDim_baseUniformMeasure :
    HasConstrainedQuantDim baseUniformMeasure constraintSet 1 :=
  hasConstrainedQuantDim_iff.2
    ⟨(eventually_ge_atTop 1).mono fun _ hn ↦ asymp_paperQuantError_strict_anti hn,
      tendsto_quantDimSeq_baseUniformMeasure⟩

/-- Evaluation $D(P) = 1$ of the constrained quantization dimension for `baseUniformMeasure` on
`constraintSet`. -/
theorem constrainedQuantDim_baseUniformMeasure :
    constrainedQuantDim baseUniformMeasure constraintSet = 1 :=
  hasConstrainedQuantDim_baseUniformMeasure.constrainedQuantDim_eq

/-! ### 3. $D(P)$-Dimensional Constrained Quantization Coefficient $= 1 / 12$ -/

/-- Explicit form $n^2 (V_n(P) - 1/4)$ of the $1$-dimensional constrained quantization coefficient
sequence for `baseUniformMeasure` on `constraintSet`. -/
theorem quantCoeffSeq_one_baseUniformMeasure_eq (n : ℕ) :
    quantCoeffSeq baseUniformMeasure constraintSet 1 n =
      (n : ℝ) ^ 2 * (paperQuantError n - 1 / 4) := by
  change (n : ℝ) ^ (2 / (1 : ℝ)) *
      (paperQuantError n - limQuantError baseUniformMeasure constraintSet) = _
  rw [div_one, Real.rpow_two, paperLimQuantError_eq]

/-- Rational squeeze bounds on $n^2 (V_n(P) - V_\infty(P))$ for all $n \ge 2$:
$\frac{1}{12}\left(\frac{\lfloor n/2 \rfloor}{\lfloor n/2 \rfloor + 1}\right)^2 \le
n^2 (V_n(P) - V_\infty(P)) \le \frac{1}{12}\left(1 + \frac{1}{\lfloor n/2 \rfloor}\right)^2$. -/
theorem quantCoeffSeq_one_baseUniformMeasure_sandwiched {n : ℕ} (hn : 2 ≤ n) :
    (1 / 12 : ℝ) * (((n / 2 : ℕ) : ℝ) / (((n / 2 : ℕ) : ℝ) + 1)) ^ 2 ≤
        quantCoeffSeq baseUniformMeasure constraintSet 1 n ∧
      quantCoeffSeq baseUniformMeasure constraintSet 1 n ≤
        (1 / 12 : ℝ) * (1 + 1 / ((n / 2 : ℕ) : ℝ)) ^ 2 := by
  rw [quantCoeffSeq_one_baseUniformMeasure_eq]
  obtain ⟨hlo, hhi⟩ := paperQuantError_sub_quarter_sandwiched hn
  have hl_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hl1_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) + 1 := by positivity
  have h2l_le_n : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hn_le_2l1 : (n : ℝ) ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
  have ha_pos : (0 : ℝ) < 1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul (by nlinarith : (2 * ((n / 2 : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2)
      hlo ha_pos.le (sq_nonneg _)
    have hid : (2 * ((n / 2 : ℕ) : ℝ)) ^ 2 * (1 / (48 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2)) =
        (1 / 12 : ℝ) * (((n / 2 : ℕ) : ℝ) / (((n / 2 : ℕ) : ℝ) + 1)) ^ 2 := by
      push_cast; field_simp [hl1_pos.ne']; ring
    linarith
  · have hmul := mul_le_mul (by nlinarith : (n : ℝ) ^ 2 ≤ (2 * (((n / 2 : ℕ) : ℝ) + 1)) ^ 2)
      hhi (lt_of_lt_of_le ha_pos hlo).le (sq_nonneg _)
    have hid : (2 * (((n / 2 : ℕ) : ℝ) + 1)) ^ 2 * (1 / (48 * ((n / 2 : ℕ) : ℝ) ^ 2)) =
        (1 / 12 : ℝ) * (1 + 1 / ((n / 2 : ℕ) : ℝ)) ^ 2 := by
      field_simp [hl_pos.ne']; ring
    linarith

private lemma asymp_tendsto_coeff_lower :
    Tendsto (fun k : ℕ ↦ (1 / 12 : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (nhds (1 / 12)) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add asymp_tendsto_inv_natCast
  rw [add_zero] at h1
  have hlim := tendsto_const_nhds (x := (1 / 12 : ℝ)).mul ((h1.inv₀ one_ne_zero).pow 2)
  norm_num at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  congr 2; field_simp [hk0.ne', hk1.ne']

private lemma asymp_tendsto_coeff_upper :
    Tendsto (fun k : ℕ ↦ (1 / 12 : ℝ) * (1 + 1 / (k : ℝ)) ^ 2) atTop (nhds (1 / 12)) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (nhds 0) :=
    asymp_tendsto_inv_natCast.congr fun k ↦ (one_div (k : ℝ)).symm
  have hlim := tendsto_const_nhds (x := (1 / 12 : ℝ)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).add hinv).pow 2)
  have h12 : (1 / 12 : ℝ) * (1 + 0) ^ 2 = 1 / 12 := by norm_num
  rwa [h12] at hlim

/-- Convergence $\lim_{n \to \infty} n^2 (V_n(P) - V_\infty(P)) = 1/12$ of the $1$-dimensional
constrained quantization coefficient sequence for `baseUniformMeasure` on `constraintSet`. -/
theorem tendsto_quantCoeffSeq_one_baseUniformMeasure :
    Tendsto (quantCoeffSeq baseUniformMeasure constraintSet 1) atTop (nhds (1 / 12 : ℝ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (asymp_tendsto_coeff_lower.comp asymp_tendsto_div_two_atTop)
    (asymp_tendsto_coeff_upper.comp asymp_tendsto_div_two_atTop)
    ((eventually_ge_atTop 2).mono fun _ hn ↦
      (quantCoeffSeq_one_baseUniformMeasure_sandwiched hn).1)
    ((eventually_ge_atTop 2).mono fun _ hn ↦
      (quantCoeffSeq_one_baseUniformMeasure_sandwiched hn).2)

/-- The $1$-dimensional constrained quantization coefficient of `baseUniformMeasure` on
`constraintSet` exists and equals $1/12$. -/
theorem hasConstrainedQuantCoeff_one_baseUniformMeasure :
    HasConstrainedQuantCoeff baseUniformMeasure constraintSet 1 (1 / 12) :=
  hasConstrainedQuantCoeff_iff.2 ⟨one_pos, tendsto_quantCoeffSeq_one_baseUniformMeasure⟩

/-- The $D(P)$-dimensional constrained quantization coefficient of `baseUniformMeasure` on
`constraintSet` exists and equals $1/12$. -/
theorem hasConstrainedQuantCoeff_baseUniformMeasure :
    HasConstrainedQuantCoeff baseUniformMeasure constraintSet
      (constrainedQuantDim baseUniformMeasure constraintSet) (1 / 12) :=
  constrainedQuantDim_baseUniformMeasure ▸ hasConstrainedQuantCoeff_one_baseUniformMeasure

/-- Evaluation of the $1$-dimensional constrained quantization coefficient for `baseUniformMeasure`
on `constraintSet`. -/
theorem constrainedQuantCoeff_one_baseUniformMeasure :
    constrainedQuantCoeff baseUniformMeasure constraintSet 1 = 1 / 12 :=
  hasConstrainedQuantCoeff_one_baseUniformMeasure.constrainedQuantCoeff_eq

/-- Evaluation of the $D(P)$-dimensional constrained quantization coefficient for
`baseUniformMeasure` on `constraintSet`. -/
theorem constrainedQuantCoeff_baseUniformMeasure :
    constrainedQuantCoeff baseUniformMeasure constraintSet
      (constrainedQuantDim baseUniformMeasure constraintSet) = 1 / 12 :=
  hasConstrainedQuantCoeff_baseUniformMeasure.constrainedQuantCoeff_eq

/-- Strict positivity of the $D(P)$-dimensional constrained quantization coefficient for
`baseUniformMeasure` on `constraintSet`. -/
theorem constrainedQuantCoeff_baseUniformMeasure_pos :
    0 < constrainedQuantCoeff baseUniformMeasure constraintSet
      (constrainedQuantDim baseUniformMeasure constraintSet) := by
  rw [constrainedQuantCoeff_baseUniformMeasure]; norm_num

/-! ### 4. Unconstrained Quantization ($S = \mathbb{R}^2$) and Comparison -/

/-- Topological support of `baseUniformMeasure` in `Plane` is the embedded base segment
$[0, 2] \times \{0\}$. -/
theorem support_baseUniformMeasure :
    baseUniformMeasure.support = embedBase '' Set.Icc 0 2 := by
  have hclosed : IsClosed (embedBase '' Set.Icc 0 2) :=
    (isCompact_Icc.image isometry_embedBase.continuous).isClosed
  have hae : embedBase '' Set.Icc 0 2 ∈ ae baseUniformMeasure :=
    mem_ae_iff.2 baseUniformMeasure_compl_base_eq_zero
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hclosed hae) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU_open
  have hx_supp : x ∈ baseUniformMeasure1D.support := by rwa [support_baseUniformMeasure1D]
  rw [Measure.support_eq_forall_isOpen] at hx_supp
  have hpre_pos : 0 < baseUniformMeasure1D (embedBase ⁻¹' U) :=
    hx_supp (embedBase ⁻¹' U) hxU (hU_open.preimage isometry_embedBase.continuous)
  have hmap : baseUniformMeasure U = baseUniformMeasure1D (embedBase ⁻¹' U) :=
    Measure.map_apply isometry_embedBase.continuous.measurable hU_open.measurableSet
  exact hmap ▸ hpre_pos

private lemma asymp_midpointGrid1D_two_subset_Icc {n : ℕ} :
    (midpointGrid1D n 2 : Set ℝ) ⊆ Set.Icc 0 2 := by
  intro z hz
  rw [Finset.mem_coe, midpointGrid1D_def, Finset.mem_image] at hz
  rcases hz with ⟨k, -, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_le k.1 |>.trans_lt k.2)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
  have hk_lt : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  rw [Set.mem_Icc]
  exact ⟨div_nonneg (by positivity) (by positivity),
    (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩

private lemma asymp_continuous_zero_on_Icc_of_integral_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f x)
    (hint : ∫ x in (0 : ℝ)..2, f x = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 2) :
    f x₀ = 0 := by
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const hf_cont) x₀ (by linarith : f x₀ / 2 < f x₀)
  let a : ℝ := max 0 (x₀ - δ / 2); let b : ℝ := min 2 (x₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _; have hb2 : b ≤ 2 := min_le_left _ _
  have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [hx₀.1]))
    (lt_min (by linarith [hx₀.2]) (by linarith))
  have hsub_ball : ∀ x ∈ Set.Icc a b, f x₀ / 2 ≤ f x := fun x hx ↦ (hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (x₀ - δ / 2), hx.1],
      by linarith [min_le_right 2 (x₀ + δ / 2), hx.2]⟩).le
  have hint_0a : 0 ≤ ∫ x in (0 : ℝ)..a, f x :=
    intervalIntegral.integral_nonneg ha0 fun x hx ↦ hf_nn x ⟨hx.1, hx.2.trans (hab.le.trans hb2)⟩
  have hint_b2 : 0 ≤ ∫ x in b..2, f x :=
    intervalIntegral.integral_nonneg hb2 fun x hx ↦ hf_nn x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩
  have hint_ab : (b - a) * (f x₀ / 2) ≤ ∫ x in a..b, f x := by
    have hmono := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (μ := volume)) (hf_cont.intervalIntegrable a b) hsub_ball
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 a) (hf_cont.intervalIntegrable (μ := volume) a b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 b) (hf_cont.intervalIntegrable (μ := volume) b 2)
  linarith [mul_pos (sub_pos.2 hab) (by linarith : 0 < f x₀ / 2)]

/-- Exact unconstrained distortion lower bound and global uniqueness on `Plane` ($n \ge 1$): for
any nonempty finite $\alpha \subseteq \mathbb{R}^2$ with $\mathrm{card}(\alpha) \le n$,
`paperDistortion α` is at least $\frac{1}{3 n^2}$, with equality if and only if $\alpha$ is the
embedded $n$-point midpoint grid on $[0, 2] \times \{0\}$. -/
theorem paperDistortion_univ_ge_and_eq_iff {n : ℕ} (hn : 1 ≤ n) {α : Finset Plane}
    (hα : α.Nonempty) (hcard : α.card ≤ n) :
    1 / (3 * (n : ℝ) ^ 2) ≤ paperDistortion (α : Set Plane) ∧
      (paperDistortion (α : Set Plane) = 1 / (3 * (n : ℝ) ^ 2) ↔
        α = (midpointGrid1D n 2).image embedBase) := by
  let Z : Finset ℝ := α.image (fun p : Plane ↦ p 0)
  have hZ : Z.Nonempty := hα.image _
  let f : ℝ → ℝ := fun x ↦ Z.inf' hZ (fun z ↦ (x - z) ^ 2)
  let g : ℝ → ℝ := fun x ↦ α.inf' hα (fun p ↦ sqDistBase x p)
  have hf_cont : Continuous f :=
    continuous_finset_inf'_real hZ fun _ _ ↦ (continuous_id.sub continuous_const).pow 2
  have hg_cont : Continuous g :=
    continuous_finset_inf'_real hα fun p _ ↦ continuous_sqDistBase_left p
  have hf_le_g : ∀ x : ℝ, f x ≤ g x := fun x ↦ by
    dsimp [f, g]; rw [finset_inf'_map_eq hα (fun p : Plane ↦ p 0) (fun z : ℝ ↦ (x - z) ^ 2)]
    refine Finset.le_inf' hα _ fun p hp ↦
      (Finset.inf'_le (fun q : Plane ↦ (x - q 0) ^ 2) hp).trans ?_
    rw [sqDistBase_eq_dist_sq, dist_sq_plane, embedBase_zero, embedBase_one, zero_sub, neg_sq]
    linarith [sq_nonneg (p 1)]
  have hint_le : ∫ x in (0 : ℝ)..2, f x ≤ ∫ x in (0 : ℝ)..2, g x :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hf_cont.intervalIntegrable 0 2) (hg_cont.intervalIntegrable 0 2) fun x _ ↦ hf_le_g x
  obtain ⟨hZ_ge, hZ_eq_iff⟩ := intervalIntegral_inf_sq_ge_and_eq_iff hn (by norm_num : (0 : ℝ) ≤ 2)
    hZ (Finset.card_image_le.trans hcard)
  have hdist_eq : paperDistortion (α : Set Plane) = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..2, g x :=
    distortionError_baseUniformMeasure_finset hα
  have hval : (1 / 2 : ℝ) * ((2 : ℝ) ^ 3 / (12 * (n : ℝ) ^ 2)) = 1 / (3 * (n : ℝ) ^ 2) := by ring
  refine ⟨by linarith [hdist_eq, hval, hZ_ge, hint_le], ⟨fun heq ↦ ?_, fun hα_eq ↦ ?_⟩⟩
  · have hZ_grid : Z = midpointGrid1D n 2 :=
      (hZ_eq_iff.1 (by linarith [hdist_eq, hval, hZ_ge, hint_le, heq])).resolve_left (by norm_num)
    have hZ_card_n : Z.card = n := hZ_grid ▸ card_midpointGrid1D (by norm_num)
    have hinj : Set.InjOn (fun p : Plane ↦ p 0) (α : Set Plane) :=
      Finset.injOn_of_card_image_eq
        (le_antisymm Finset.card_image_le (hcard.trans_eq hZ_card_n.symm))
    have hint_diff : ∫ x in (0 : ℝ)..2, (g x - f x) = 0 := by
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 2)
        (hf_cont.intervalIntegrable 0 2)]
      linarith [hdist_eq, hval, hZ_ge, hint_le, heq]
    have hp_emb : ∀ p ∈ α, p = embedBase (p 0) := fun p hp ↦ by
      have hp0_Z : p 0 ∈ Z := Finset.mem_image_of_mem _ hp
      have hdiff0 : g (p 0) - f (p 0) = 0 :=
        asymp_continuous_zero_on_Icc_of_integral_zero (hg_cont.sub hf_cont)
          (fun x _ ↦ sub_nonneg.2 (hf_le_g x)) hint_diff
          (asymp_midpointGrid1D_two_subset_Icc (hZ_grid ▸ hp0_Z))
      have hf0_le : f (p 0) ≤ (p 0 - p 0) ^ 2 := Finset.inf'_le (fun z : ℝ ↦ (p 0 - z) ^ 2) hp0_Z
      have hf0 : f (p 0) = 0 := le_antisymm (by linarith [hf0_le])
        (Finset.le_inf' hZ _ fun _ _ ↦ sq_nonneg _)
      obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_inf' hα (fun q ↦ sqDistBase (p 0) q)
      have hq_sq0 : (p 0 - q 0) ^ 2 + q 1 ^ 2 = 0 := by
        have h1 : sqDistBase (p 0) q = 0 := hq_eq.symm.trans (by linarith [hdiff0, hf0])
        rwa [sqDistBase_eq_dist_sq, dist_sq_plane, embedBase_zero, embedBase_one, zero_sub,
          neg_sq] at h1
      have hqp : q = p := hinj hq hp (by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (q 1)])
      subst hqp
      have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0 - q 0)]
      rw [← pt_eta q, hq1]; rfl
    rw [← hZ_grid]; ext w; simp only [Z, Finset.mem_image]
    exact ⟨fun hw ↦ ⟨w 0, ⟨w, hw, rfl⟩, (hp_emb w hw).symm⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hpw⟩ ↦ by rwa [← hpw, ← hp_emb p hp]⟩
  · subst hα_eq; rw [hdist_eq]
    have hgrid_ne := midpointGrid1D_nonempty hn 2
    have hcongr : ∀ x : ℝ, g x = (midpointGrid1D n 2).inf' hgrid_ne (fun z ↦ (x - z) ^ 2) :=
      fun x ↦ by
        dsimp [g]; rw [finset_inf'_map_eq hgrid_ne embedBase (fun p ↦ sqDistBase x p)]
        refine Finset.inf'_congr hgrid_ne rfl fun z _ ↦ ?_
        rw [sqDistBase_eq_dist_sq, dist_sq_plane, embedBase_zero, embedBase_one,
          embedBase_zero, embedBase_one]; ring
    have hint_grid := (intervalIntegral_inf_sq_ge_and_eq_iff hn (by norm_num : (0 : ℝ) ≤ 2)
      hgrid_ne (card_midpointGrid1D (by norm_num : (2 : ℝ) ≠ 0)).le).2.2 (Or.inr rfl)
    rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x, hint_grid, hval]

private lemma asymp_card_image_midpointGrid1D (n : ℕ) :
    ((midpointGrid1D n 2).image embedBase).card = n := by
  rw [Finset.card_image_of_injective _ isometry_embedBase.injective]
  exact card_midpointGrid1D (by norm_num)

/-- Exact $n$-th unconstrained quantization error
$V_{n, \mathrm{unconstrained}}(P) = \frac{1}{3 n^2}$ for `baseUniformMeasure` on $S = \mathbb{R}^2$
($n \ge 1$). -/
theorem constrainedQuantError_univ_baseUniformMeasure {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantError baseUniformMeasure Set.univ n = 1 / (3 * (n : ℝ) ^ 2) := by
  have hne := (midpointGrid1D_nonempty hn 2).image embedBase
  have hcard := asymp_card_image_midpointGrid1D n
  refine le_antisymm
    ((constrainedQuantError_le_of_finset (Set.subset_univ _) (by omega) hcard.le).trans_eq
      ((paperDistortion_univ_ge_and_eq_iff hn hne hcard.le).2.2 rfl))
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure Set.univ_nonempty hn) ?_)
  rintro _ ⟨α, -, h1, hle, rfl⟩
  exact (paperDistortion_univ_ge_and_eq_iff hn (Finset.card_pos.1 h1) hle).1

/-- Unique optimal $n$-point set for unconstrained quantization of `baseUniformMeasure` on
$S = \mathbb{R}^2$ ($n \ge 1$): a finite set $\alpha$ is optimal if and only if it is the embedded
$n$-point midpoint grid on $[0, 2] \times \{0\}$. -/
theorem isOptimalPointSet_univ_iff {n : ℕ} (hn : 1 ≤ n) {α : Finset Plane} :
    IsOptimalPointSet baseUniformMeasure Set.univ n (α : Set Plane) ↔
      α = (midpointGrid1D n 2).image embedBase := by
  rw [isOptimalPointSet_coe_finset_iff, constrainedQuantError_univ_baseUniformMeasure hn]
  refine ⟨fun ⟨_, h1, hle, heq⟩ ↦
    (paperDistortion_univ_ge_and_eq_iff hn (Finset.card_pos.1 h1) hle).2.1 heq, fun hα ↦ ?_⟩
  subst hα
  have hne := (midpointGrid1D_nonempty hn 2).image embedBase
  have hcard := asymp_card_image_midpointGrid1D n
  exact ⟨Set.subset_univ _, by omega, hcard.le,
    (paperDistortion_univ_ge_and_eq_iff hn hne hcard.le).2.2 rfl⟩

/-- Convergence $\lim_{n \to \infty} V_{n, \mathrm{unconstrained}}(P) = 0$ for `baseUniformMeasure`
on $S = \mathbb{R}^2$. -/
theorem tendsto_constrainedQuantError_univ_baseUniformMeasure :
    Tendsto (constrainedQuantError baseUniformMeasure Set.univ) atTop (nhds 0) :=
  (asymp_tendsto_inv_const_mul_sq 3).congr'
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      (constrainedQuantError_univ_baseUniformMeasure hn).symm)

/-- Asymptotic unconstrained quantization error $V_{\infty, \mathrm{unconstrained}}(P) = 0$ for
`baseUniformMeasure` on $S = \mathbb{R}^2$. -/
theorem limQuantError_univ_baseUniformMeasure :
    limQuantError baseUniformMeasure Set.univ = 0 :=
  tendsto_nhds_unique (tendsto_constrainedQuantError baseUniformMeasure Set.univ_nonempty)
    tendsto_constrainedQuantError_univ_baseUniformMeasure

/-- Unconstrained quantization dimension $D_{\mathrm{unconstrained}}(P) = 1$ for
`baseUniformMeasure` on $S = \mathbb{R}^2$. -/
theorem hasConstrainedQuantDim_univ_baseUniformMeasure :
    HasConstrainedQuantDim baseUniformMeasure Set.univ 1 := by
  refine hasConstrainedQuantDim_iff.2 ⟨(eventually_ge_atTop 1).mono fun n hn ↦ ?_, ?_⟩
  · rw [constrainedQuantError_univ_baseUniformMeasure (by omega),
      constrainedQuantError_univ_baseUniformMeasure hn]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; nlinarith)
  · have hlim := tendsto_const_nhds (x := (1 : ℝ)).div
      (asymp_tendsto_log_lin_term (Real.log 3 / 2) tendsto_const_nhds) one_ne_zero
    rw [div_one] at hlim
    refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    change 1 / (Real.log 3 / 2 * (Real.log (n : ℝ))⁻¹ + 1 + 0 * (Real.log (n : ℝ))⁻¹) =
      2 * Real.log (n : ℝ) / (-Real.log (constrainedQuantError baseUniformMeasure Set.univ n -
        limQuantError baseUniformMeasure Set.univ))
    rw [constrainedQuantError_univ_baseUniformMeasure (by omega),
      limQuantError_univ_baseUniformMeasure, sub_zero]
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    rw [asymp_neg_log_inv_const_mul_sq (by norm_num) (by linarith)]
    have hden : Real.log 3 + 2 * Real.log (n : ℝ) ≠ 0 := by
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
    simp only [inv_eq_one_div]; field_simp [hlog_pos.ne', hden]; ring

/-- Evaluation $D_{\mathrm{unconstrained}}(P) = 1$ of the unconstrained quantization dimension for
`baseUniformMeasure` on $S = \mathbb{R}^2$. -/
theorem constrainedQuantDim_univ_baseUniformMeasure :
    constrainedQuantDim baseUniformMeasure Set.univ = 1 :=
  hasConstrainedQuantDim_univ_baseUniformMeasure.constrainedQuantDim_eq

/-- Unconstrained $1$-dimensional quantization coefficient $1/3$ for `baseUniformMeasure` on
$S = \mathbb{R}^2$. -/
theorem hasConstrainedQuantCoeff_univ_baseUniformMeasure :
    HasConstrainedQuantCoeff baseUniformMeasure Set.univ 1 (1 / 3) :=
  hasConstrainedQuantCoeff_iff.2 ⟨one_pos, (tendsto_const_nhds (x := (1 / 3 : ℝ))).congr' <|
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      change 1 / 3 = (n : ℝ) ^ (2 / (1 : ℝ)) *
        (constrainedQuantError baseUniformMeasure Set.univ n -
          limQuantError baseUniformMeasure Set.univ)
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [div_one, Real.rpow_two, constrainedQuantError_univ_baseUniformMeasure hn,
        limQuantError_univ_baseUniformMeasure, sub_zero]
      field_simp [hn0.ne']⟩

/-- Evaluation $1/3$ of the unconstrained quantization coefficient at the unconstrained quantization
dimension for `baseUniformMeasure` on $S = \mathbb{R}^2$. -/
theorem constrainedQuantCoeff_univ_baseUniformMeasure :
    constrainedQuantCoeff baseUniformMeasure Set.univ
      (constrainedQuantDim baseUniformMeasure Set.univ) = 1 / 3 :=
  constrainedQuantDim_univ_baseUniformMeasure ▸
    hasConstrainedQuantCoeff_univ_baseUniformMeasure.constrainedQuantCoeff_eq

/-- Summary comparison between constrained quantization on $S = S_1 \cup S_2$ and unconstrained
quantization on $\mathbb{R}^2$ for `baseUniformMeasure` supported on $[0, 2] \times \{0\}$:
both quantization dimensions equal $1$, while the asymptotic quantization error increases from $0$
to $1/4$ and the $1$-dimensional quantization coefficient shifts from $1/3$ to $1/12$. -/
theorem constrained_vs_unconstrained_baseUniformMeasure :
    baseUniformMeasure.support = embedBase '' Set.Icc 0 2 ∧
      constrainedQuantDim baseUniformMeasure constraintSet = 1 ∧
      constrainedQuantDim baseUniformMeasure Set.univ = 1 ∧
      limQuantError baseUniformMeasure constraintSet = 1 / 4 ∧
      limQuantError baseUniformMeasure Set.univ = 0 ∧
      constrainedQuantCoeff baseUniformMeasure constraintSet
        (constrainedQuantDim baseUniformMeasure constraintSet) = 1 / 12 ∧
      constrainedQuantCoeff baseUniformMeasure Set.univ
        (constrainedQuantDim baseUniformMeasure Set.univ) = 1 / 3 :=
  ⟨support_baseUniformMeasure, constrainedQuantDim_baseUniformMeasure,
    constrainedQuantDim_univ_baseUniformMeasure, paperLimQuantError_eq,
    limQuantError_univ_baseUniformMeasure, constrainedQuantCoeff_baseUniformMeasure,
    constrainedQuantCoeff_univ_baseUniformMeasure⟩

end Papers.arxiv_2312_16615
