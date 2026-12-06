/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Dolce, "A note on some Diophantine
   inequalities over adelic curves", arXiv:2308.02998, https://arxiv.org/abs/2308.02998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02998.FirstGapPrinciple
public import Papers.arxiv_2308_02998.SecondGapPrinciple
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Diophantine Inequalities over Adelic Curves: Main Finiteness Theorem

This module formalizes Section 3.3 (combination of the two gap principles and interval pigeonhole
counting) and the repaired quantitative main theorem (`\label{thm:main_th}`) of Paolo Dolce,
*A note on some Diophantine inequalities over adelic curves*
(`Dioph_Inequalities.tex`), together with an intended-domain
joint non-vacuity witness on the non-Northcott rational function-field adelic curve
`RatFunc.adelicCurve ℚ`.

## Main declarations

* `Papers.arxiv_2308_02998.gap_seq_card_lt_of_mem_Ico`: interval pigeonhole bound showing that any
  finite sequence `x : Fin r → ℝ` in `Set.Ico a (Γ * a)` (`a > 0`, `Γ > 1`) with multiplicative
  steps `γ * x j ≤ x (j + 1)` (`γ > 1`) satisfies `r < 1 + Real.log Γ / Real.log γ`.
* `Papers.arxiv_2308_02998.finite_bigApproxSolSet_inter_logHeight_le`: finiteness of
  height-bounded subsets `bigApproxSolSet X α A S θ (Real.log A) ∩ {β | X.logHeight β ≤ C}` on
  any proper normalized adelic curve when `0 < A`, `0 < ε`, and `Real.log 2 ≤ Real.log A`, proved
  without assuming Northcott's property.
* `Papers.arxiv_2308_02998.exists_min_of_subset_image_logHeight`: minimum attainment for nonempty
  subsets of `X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)`.
* `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_inter_Ico_lt`: finiteness and sharp
  cardinality bound `< 1 + Real.log Γ / Real.log (1 + ε / 2)` on each height interval
  `Set.Ico a (Γ * a)`.
* `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_log_lt`: quantitative finiteness theorem
  for `bigApproxSolSet X α A S θ (Real.log A)` combining the minimum-attainment covering lemma of
  the second gap principle with the single-interval bound.
* `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_mainThreshold_lt`: repaired main
  theorem (`\label{thm:main_th}`) for `bigApproxSolSet X α A S θ (mainThreshold X A ε)`.
* `Papers.arxiv_2308_02998.ratFunc_main_theorem_joint_witness`: concrete non-vacuity witness
  simultaneously satisfying every hypothesis and the quantitative conclusion of
  `finite_and_ncard_bigApproxSolSet_mainThreshold_lt` on the non-Northcott curve
  `RatFunc.adelicCurve ℚ`.

## Source correspondence

* `Dioph_Inequalities.tex`:
  * Section 3.3 (interval pigeonhole counting, lines 421–426):
    `Papers.arxiv_2308_02998.gap_seq_card_lt_of_mem_Ico`,
    `Papers.arxiv_2308_02998.finite_bigApproxSolSet_inter_logHeight_le`,
    `Papers.arxiv_2308_02998.exists_min_of_subset_image_logHeight`,
    `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_inter_Ico_lt`.
  * `\label{thm:main_th}` (lines 155–165 and 421–430):
    `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_log_lt`,
    `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_mainThreshold_lt`,
    `Papers.arxiv_2308_02998.ratFunc_main_theorem_joint_witness`.

## Formalization notes

* In `\label{thm:main_th}` (`Dioph_Inequalities.tex`), the parameter
  inequality is stated as `A ≤ 4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n)`; the repaired theorem uses
  the opposite inequality `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A` required by the second gap
  principle (forcing `16 ≤ A` and hence `Real.log 2 ≤ Real.log A ≤ mainThreshold X A ε` and
  `sharpGap1Threshold X A ε < 0`).
* In Section 3.3 (lines 422–426), the proof appeals to `1 / Γ ≤ log x₁ / log x_r` on an interval
  of logarithmic length `Γ` (which can fail near `x₁ = 1⁺`); replacing logarithmic-length intervals
  by half-open ratio intervals `[a, Γ * a)` directly yields `x_{r-1} < Γ * x₀` and the target
  bound `(r : ℝ) < 1 + Real.log Γ / Real.log (1 + ε / 2)` without changing the final numerical
  estimate.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2308_02998

section IntervalCounting

private lemma pow_mul_le_of_step {r : ℕ} {x : Fin r → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hstep : ∀ j : Fin r, (hj : j.1 + 1 < r) → γ * x j ≤ x ⟨j.1 + 1, hj⟩)
    (k : ℕ) (hk : k < r) (hr : 0 < r) :
    γ ^ k * x ⟨0, hr⟩ ≤ x ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < r := Nat.lt_of_succ_lt hk
    have h1 : γ * (γ ^ k * x ⟨0, hr⟩) ≤ γ * x ⟨k, hk_lt⟩ :=
      mul_le_mul_of_nonneg_left (ih hk_lt) hγ
    have h2 : γ * x ⟨k, hk_lt⟩ ≤ x ⟨k + 1, hk⟩ := hstep ⟨k, hk_lt⟩ hk
    have hpow_eq : γ ^ (k + 1) * x ⟨0, hr⟩ = γ * (γ ^ k * x ⟨0, hr⟩) := by ring
    linarith

/-- **Interval pigeonhole bound**: any finite sequence `x : Fin r → ℝ` taking values in
`Set.Ico a (Γ * a)` (`0 < a`, `1 < Γ`) and satisfying `γ * x j ≤ x (j + 1)` (`1 < γ`) for
consecutive indices has length `r < 1 + Real.log Γ / Real.log γ`. -/
theorem gap_seq_card_lt_of_mem_Ico {r : ℕ} {x : Fin r → ℝ} {a Γ γ : ℝ} (ha : 0 < a)
    (hΓ : 1 < Γ) (hγ : 1 < γ) (hx_mem : ∀ j : Fin r, x j ∈ Set.Ico a (Γ * a))
    (hx_gap : ∀ j : Fin r, (hj : j.1 + 1 < r) → γ * x j ≤ x ⟨j.1 + 1, hj⟩) :
    (r : ℝ) < 1 + Real.log Γ / Real.log γ := by
  have hlogΓ_pos : 0 < Real.log Γ := Real.log_pos hΓ
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hdiv_pos : 0 < Real.log Γ / Real.log γ := div_pos hlogΓ_pos hlogγ_pos
    linarith
  · have hγ_pos : 0 < γ := zero_lt_one.trans hγ
    have hlast_lt : x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ < Γ * a :=
      (hx_mem ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).2
    have h0_ge : a ≤ x ⟨0, hr⟩ := (hx_mem ⟨0, hr⟩).1
    have hx0_pos : 0 < x ⟨0, hr⟩ := ha.trans_le h0_ge
    have hΓ_pos : 0 < Γ := zero_lt_one.trans hΓ
    have hpow_lt : γ ^ (r - 1) * x ⟨0, hr⟩ < Γ * x ⟨0, hr⟩ := by
      have h1 := pow_mul_le_of_step hγ_pos.le hx_gap (r - 1) (Nat.sub_lt hr Nat.one_pos) hr
      have h2 : Γ * a ≤ Γ * x ⟨0, hr⟩ := mul_le_mul_of_nonneg_left h0_ge hΓ_pos.le
      linarith
    have hdiv_lt : γ ^ (r - 1) < Γ := (mul_lt_mul_iff_left₀ hx0_pos).mp hpow_lt
    have hlog_lt : Real.log (γ ^ (r - 1)) < Real.log Γ :=
      Real.log_lt_log (pow_pos hγ_pos _) hdiv_lt
    rw [Real.log_pow, Nat.cast_sub hr, Nat.cast_one] at hlog_lt
    have hsub_lt : (r : ℝ) - 1 < Real.log Γ / Real.log γ :=
      (lt_div_iff₀ hlogγ_pos).mpr hlog_lt
    linarith

end IntervalCounting

section BoundedFiniteness

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- **Bounded-height finiteness of large solutions**: on any proper normalized adelic curve `X`,
if `1 ≤ n`, `0 < A`, `0 < ε`, `Real.log 2 ≤ Real.log A`, `S` is measurable, `0 ≤ θ` on `S`, and
`2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, then for every `C : ℝ` the height-bounded set
`bigApproxSolSet X α A S θ (Real.log A) ∩ {β : K | X.logHeight β ≤ C}` is finite (without
assuming Northcott's property). -/
theorem finite_bigApproxSolSet_inter_logHeight_le (X : AdelicCurve K Ω) [X.IsProper]
    [X.IsNormalized] {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA2 : Real.log 2 ≤ Real.log A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) (C : ℝ) :
    (bigApproxSolSet X α A S θ (Real.log A) ∩ {β : K | X.logHeight β ≤ C}).Finite := by
  classical
  by_contra hinf
  change Set.Infinite _ at hinf
  have hlogA_pos : 0 < Real.log A := (Real.log_pos one_lt_two).trans_le hA2
  have hγ : 1 < 1 + ε / 2 := by linarith
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (C / Real.log A) hγ
  have hC_lt : C < (1 + ε / 2) ^ K₀ * Real.log A := (div_lt_iff₀ hlogA_pos).mp hK₀
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (K₀ + 1)
  have hs_sol : ∀ β ∈ s, β ∈ bigApproxSolSet X α A S θ (Real.log A) ∧ X.logHeight β ≤ C :=
    fun β hβ ↦ hs_sub hβ
  have hinj_s : Set.InjOn X.logHeight (s : Set K) :=
    (logHeight_injOn_of_log_two_le_log X hn hA hε hA2 hS hθ_nn hθ_ge (α := α)).mono
      fun β hβ ↦ (hs_sol β hβ).1
  let t : Finset ℝ := s.image X.logHeight
  have ht_card : t.card = K₀ + 1 := by
    rw [Finset.card_image_of_injOn hinj_s, hs_card]
  let e : Fin (K₀ + 1) ↪o ℝ := t.orderEmbOfFin ht_card
  have hchoose : ∀ j : Fin (K₀ + 1), ∃ β ∈ s, X.logHeight β = e j := by
    intro j
    have he_mem : e j ∈ t := t.orderEmbOfFin_mem ht_card j
    exact Finset.mem_image.mp he_mem
  let β : Fin (K₀ + 1) → K := fun j ↦ Classical.choose (hchoose j)
  have hβ_mem : ∀ j : Fin (K₀ + 1), β j ∈ s := fun j ↦ (Classical.choose_spec (hchoose j)).1
  have hβ_eq : ∀ j : Fin (K₀ + 1), X.logHeight (β j) = e j :=
    fun j ↦ (Classical.choose_spec (hchoose j)).2
  have hstep : ∀ j : Fin (K₀ + 1), (hj : j.1 + 1 < K₀ + 1) →
      (1 + ε / 2) * e j ≤ e ⟨j.1 + 1, hj⟩ := by
    intro j hj
    have hlt_e : e j < e ⟨j.1 + 1, hj⟩ := e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
    have hne : β j ≠ β ⟨j.1 + 1, hj⟩ := by
      intro heq
      have h1 := congrArg X.logHeight heq
      rw [hβ_eq j, hβ_eq ⟨j.1 + 1, hj⟩] at h1
      exact hlt_e.ne h1
    have hsol1 := (mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp (hs_sol (β j) (hβ_mem j)).1
    have hsol2 := (mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp
      (hs_sol (β ⟨j.1 + 1, hj⟩) (hβ_mem ⟨j.1 + 1, hj⟩)).1
    have hdiv := logHeight_div_ge_of_log_two_le_log X hn hA hε hA2 hS hθ_nn hθ_ge hsol1.1 hsol2.1
      hne (by rw [hβ_eq, hβ_eq]; exact hlt_e.le) hsol1.2
    rw [hβ_eq j, hβ_eq ⟨j.1 + 1, hj⟩] at hdiv
    have he_pos : 0 < e j := by
      rw [← hβ_eq j]
      exact hlogA_pos.trans_le hsol1.2
    exact (le_div_iff₀ he_pos).mp hdiv
  have hpow := pow_mul_le_of_step (by linarith) hstep K₀ (Nat.lt_succ_self K₀) (Nat.succ_pos K₀)
  have h0_ge : Real.log A ≤ e ⟨0, Nat.succ_pos K₀⟩ := by
    rw [← hβ_eq ⟨0, Nat.succ_pos K₀⟩]
    exact ((mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp
      (hs_sol (β ⟨0, Nat.succ_pos K₀⟩) (hβ_mem ⟨0, Nat.succ_pos K₀⟩)).1).2
  have hK₀_le : e ⟨K₀, Nat.lt_succ_self K₀⟩ ≤ C := by
    rw [← hβ_eq ⟨K₀, Nat.lt_succ_self K₀⟩]
    exact (hs_sol (β ⟨K₀, Nat.lt_succ_self K₀⟩) (hβ_mem ⟨K₀, Nat.lt_succ_self K₀⟩)).2
  have hpow_ge : (1 + ε / 2) ^ K₀ * Real.log A ≤ e ⟨K₀, Nat.lt_succ_self K₀⟩ :=
    le_trans (mul_le_mul_of_nonneg_left h0_ge (pow_nonneg (by linarith) K₀)) hpow
  linarith

/-- **Minimum attainment for logarithmic heights of large solutions**: on a proper normalized adelic
curve `X`, if `1 ≤ n`, `0 < A`, `0 < ε`, `Real.log 2 ≤ Real.log A`, `S` is measurable, `0 ≤ θ`
on `S`, and `2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, then every nonempty subset
`U ⊆ X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)` attains a minimum element. -/
theorem exists_min_of_subset_image_logHeight (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA2 : Real.log 2 ≤ Real.log A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure)
    {U : Set ℝ} (hU : U ⊆ X.logHeight '' bigApproxSolSet X α A S θ (Real.log A))
    (hU_ne : U.Nonempty) :
    ∃ m ∈ U, ∀ x ∈ U, m ≤ x := by
  obtain ⟨y₀, hy₀⟩ := hU_ne
  let V : Set ℝ := U ∩ Set.Iic y₀
  have hV_sub : V ⊆ X.logHeight ''
      (bigApproxSolSet X α A S θ (Real.log A) ∩ {β : K | X.logHeight β ≤ y₀}) := by
    rintro y ⟨hyU, hy_le⟩
    obtain ⟨β, hβ, rfl⟩ := hU hyU
    exact ⟨β, ⟨hβ, hy_le⟩, rfl⟩
  have hV_fin : V.Finite :=
    ((finite_bigApproxSolSet_inter_logHeight_le X hn hA hε hA2 hS hθ_nn hθ_ge y₀).image
      X.logHeight).subset hV_sub
  have hV_ne : V.Nonempty := ⟨y₀, hy₀, le_rfl⟩
  let m : ℝ := hV_fin.toFinset.min' (hV_fin.toFinset_nonempty.mpr hV_ne)
  have hm_mem : m ∈ V := (hV_fin.mem_toFinset).mp (Finset.min'_mem _ _)
  refine ⟨m, hm_mem.1, fun x hxU ↦ ?_⟩
  rcases le_or_gt x y₀ with hx_le | hx_gt
  · exact Finset.min'_le _ _ ((hV_fin.mem_toFinset).mpr ⟨hxU, hx_le⟩)
  · exact hm_mem.2.trans hx_gt.le

/-- **Single-interval cardinality bound**: on any proper normalized adelic curve `X`, if `1 ≤ n`,
`0 < A`, `0 < ε`, `Real.log 2 ≤ Real.log A`, `S` is measurable, `0 ≤ θ` on `S`,
`2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, `0 < a`, and `1 < Γ`, then the subset `B_Ico` of solutions in
`bigApproxSolSet X α A S θ (Real.log A)` with `X.logHeight β ∈ Set.Ico a (Γ * a)` is finite and
satisfies `(B_Ico.ncard : ℝ) < 1 + Real.log Γ / Real.log (1 + ε / 2)`. -/
theorem finite_and_ncard_bigApproxSolSet_inter_Ico_lt (X : AdelicCurve K Ω) [X.IsProper]
    [X.IsNormalized] {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA2 : Real.log 2 ≤ Real.log A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure)
    {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 < Γ) :
    let B_Ico := {β ∈ bigApproxSolSet X α A S θ (Real.log A) |
      X.logHeight β ∈ Set.Ico a (Γ * a)}
    B_Ico.Finite ∧ (B_Ico.ncard : ℝ) < 1 + Real.log Γ / Real.log (1 + ε / 2) := by
  classical
  intro B_Ico
  have hsub_le : B_Ico ⊆ bigApproxSolSet X α A S θ (Real.log A) ∩ {β : K | X.logHeight β ≤ Γ * a} :=
    fun β hβ ↦ ⟨hβ.1, hβ.2.2.le⟩
  have hfin : B_Ico.Finite :=
    (finite_bigApproxSolSet_inter_logHeight_le X hn hA hε hA2 hS hθ_nn hθ_ge (Γ * a)).subset
      hsub_le
  refine ⟨hfin, ?_⟩
  let r : ℕ := B_Ico.ncard
  let s : Finset K := hfin.toFinset
  have hs_card : s.card = r := (Set.ncard_eq_toFinset_card B_Ico hfin).symm
  have hinj_s : Set.InjOn X.logHeight (s : Set K) :=
    (logHeight_injOn_of_log_two_le_log X hn hA hε hA2 hS hθ_nn hθ_ge (α := α)).mono
      fun β hβ ↦ ((hfin.mem_toFinset).mp hβ).1
  let t : Finset ℝ := s.image X.logHeight
  have ht_card : t.card = r := by
    rw [Finset.card_image_of_injOn hinj_s, hs_card]
  let x : Fin r → ℝ := t.orderEmbOfFin ht_card
  have hchoose : ∀ j : Fin r, ∃ β ∈ s, X.logHeight β = x j := fun j ↦
    Finset.mem_image.mp (t.orderEmbOfFin_mem ht_card j)
  let β : Fin r → K := fun j ↦ Classical.choose (hchoose j)
  have hβ_mem : ∀ j : Fin r, β j ∈ B_Ico := fun j ↦
    (hfin.mem_toFinset).mp (Classical.choose_spec (hchoose j)).1
  have hβ_eq : ∀ j : Fin r, X.logHeight (β j) = x j :=
    fun j ↦ (Classical.choose_spec (hchoose j)).2
  have hx_mem : ∀ j : Fin r, x j ∈ Set.Ico a (Γ * a) := fun j ↦ by
    rw [← hβ_eq j]
    exact (hβ_mem j).2
  have hx_gap : ∀ j : Fin r, (hj : j.1 + 1 < r) →
      (1 + ε / 2) * x j ≤ x ⟨j.1 + 1, hj⟩ := by
    intro j hj
    have hlt_x : x j < x ⟨j.1 + 1, hj⟩ :=
      (t.orderEmbOfFin ht_card).strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
    have hne : β j ≠ β ⟨j.1 + 1, hj⟩ := by
      intro heq
      have h1 := congrArg X.logHeight heq
      rw [hβ_eq j, hβ_eq ⟨j.1 + 1, hj⟩] at h1
      exact hlt_x.ne h1
    have hsol1 := (mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp (hβ_mem j).1
    have hsol2 := (mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp (hβ_mem ⟨j.1 + 1, hj⟩).1
    have hdiv := logHeight_div_ge_of_log_two_le_log X hn hA hε hA2 hS hθ_nn hθ_ge hsol1.1 hsol2.1
      hne (by rw [hβ_eq, hβ_eq]; exact hlt_x.le) hsol1.2
    rw [hβ_eq j, hβ_eq ⟨j.1 + 1, hj⟩] at hdiv
    have hx_pos : 0 < x j := ha.trans_le (hx_mem j).1
    exact (le_div_iff₀ hx_pos).mp hdiv
  exact gap_seq_card_lt_of_mem_Ico ha hΓ (by linarith) hx_mem hx_gap

end BoundedFiniteness

section MainTheorem

/-- **Quantitative finiteness for `bigApproxSolSet` at logarithmic height `Real.log A`**: on a
proper normalized adelic curve `X` over a characteristic-zero field `K`, given `1 ≤ n`, injective
centers `α : Fin n → K`, `0 < ε`, a measurable place set `S` with `0 ≤ θ` on `S`,
`2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, and `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A`, the set
`B := bigApproxSolSet X α A S θ (Real.log A)` is finite and
`(B.ncard : ℝ) < (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2))`. -/
theorem finite_and_ncard_bigApproxSolSet_log_lt {K Ω : Type*} [Field K] [CharZero K]
    [MeasurableSpace Ω] (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    let B := bigApproxSolSet X α A S θ (Real.log A)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      B.Finite ∧ (B.ncard : ℝ) < (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2)) := by
  classical
  intro N Γ B hA_ge
  have h16_le_A : 16 ≤ A := (sixteen_le_dysonScale_threshold X α ε).trans hA_ge
  have hA_pos : 0 < A := by linarith
  have hA2 : Real.log 2 ≤ Real.log A := Real.log_le_log zero_lt_two (by linarith)
  have hmin : ∀ U ⊆ X.logHeight '' B, U.Nonempty → ∃ m ∈ U, ∀ x ∈ U, m ≤ x :=
    fun U hU hU_ne ↦ exists_min_of_subset_image_logHeight X hn hA_pos hε hA2 hS hθ_nn hθ_ge hU hU_ne
  obtain ⟨M, a, hMN, ha_mem, hcov⟩ :=
    exists_Ico_cover_of_isApproxSol_of_min X hn hα_inj hε hS hθ_nn hθ_ge hA_ge hmin
  let B_Ico : Fin M → Set K := fun k ↦ {β ∈ B | X.logHeight β ∈ Set.Ico (a k) (Γ * a k)}
  have hΓ : 1 < Γ := one_lt_gammaScale hn ε
  have ha_pos : ∀ k : Fin M, 0 < a k := fun k ↦ by
    obtain ⟨β, hβ, hEq⟩ := ha_mem k
    rw [← hEq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact hlog2.trans_le (hA2.trans ((mem_bigApproxSolSet_iff X α A S θ (Real.log A)).mp hβ).2)
  have hIco : ∀ k : Fin M, (B_Ico k).Finite ∧
      ((B_Ico k).ncard : ℝ) < 1 + Real.log Γ / Real.log (1 + ε / 2) := fun k ↦
    finite_and_ncard_bigApproxSolSet_inter_Ico_lt X hn hA_pos hε hA2 hS hθ_nn hθ_ge (ha_pos k) hΓ
  have hB_sub : B ⊆ ⋃ k : Fin M, B_Ico k := fun β hβ ↦ by
    obtain ⟨k, hk⟩ := hcov β hβ
    exact Set.mem_iUnion.mpr ⟨k, hβ, hk⟩
  have hB_fin : B.Finite := (Set.finite_iUnion fun k ↦ (hIco k).1).subset hB_sub
  refine ⟨hB_fin, ?_⟩
  have hN306 : 306 ≤ N := three_hundred_six_le_dysonDim hn ε
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have hN_real : (306 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN306
    linarith
  let Q : ℝ := 1 + Real.log Γ / Real.log (1 + ε / 2)
  have hQ_pos : 0 < Q := by
    have h1 : 0 < Real.log Γ := Real.log_pos hΓ
    have h2 : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
    have h3 : 0 < Real.log Γ / Real.log (1 + ε / 2) := div_pos h1 h2
    dsimp only [Q]
    linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have hB_empty : B = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun β hβ ↦ ?_
      have hu := hB_sub hβ
      rw [Set.mem_iUnion] at hu
      exact hu.elim fun k ↦ k.elim0
    rw [hB_empty, Set.ncard_empty, Nat.cast_zero]
    exact mul_pos hN_sub_pos hQ_pos
  · have hfin_sub :
        hB_fin.toFinset ⊆ Finset.univ.biUnion fun k : Fin M ↦ (hIco k).1.toFinset := by
      intro β hβ
      rw [hB_fin.mem_toFinset] at hβ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hB_sub hβ)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ((hIco k).1.mem_toFinset).mpr hk⟩
    have hcard_le : B.ncard ≤ ∑ k : Fin M, (B_Ico k).ncard := by
      calc
        B.ncard = hB_fin.toFinset.card := Set.ncard_eq_toFinset_card B hB_fin
        _ ≤ (Finset.univ.biUnion fun k : Fin M ↦ (hIco k).1.toFinset).card :=
          Finset.card_le_card hfin_sub
        _ ≤ ∑ k : Fin M, ((hIco k).1.toFinset).card := Finset.card_biUnion_le
        _ = ∑ k : Fin M, (B_Ico k).ncard := Finset.sum_congr rfl fun k _ ↦
          (Set.ncard_eq_toFinset_card (B_Ico k) (hIco k).1).symm
    have hcard_real : (B.ncard : ℝ) ≤ ∑ k : Fin M, ((B_Ico k).ncard : ℝ) := by
      exact_mod_cast hcard_le
    have hne_univ : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ k : Fin M, ((B_Ico k).ncard : ℝ) < ∑ _k : Fin M, Q :=
      Finset.sum_lt_sum_of_nonempty hne_univ fun k _ ↦ (hIco k).2
    have hsum_eq : ∑ _k : Fin M, Q = (M : ℝ) * Q := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hM_le_real : (M : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (M : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hMN
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
      exact h1
    have hmul_le : (M : ℝ) * Q ≤ ((N : ℝ) - 1) * Q :=
      mul_le_mul_of_nonneg_right hM_le_real hQ_pos.le
    linarith

/-- **Repaired Main Theorem** (`\label{thm:main_th}`): on a proper normalized adelic curve `X` over
a characteristic-zero field `K`, given `1 ≤ n`, injective centers `α : Fin n → K`, `0 < ε`, a
measurable place set `S` with `0 ≤ θ` on `S`, `2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, and
`4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A`, the set
`B := bigApproxSolSet X α A S θ (mainThreshold X A ε)` is finite and
`(B.ncard : ℝ) < (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2))`. -/
theorem finite_and_ncard_bigApproxSolSet_mainThreshold_lt {K Ω : Type*} [Field K] [CharZero K]
    [MeasurableSpace Ω] (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    let B := bigApproxSolSet X α A S θ (mainThreshold X A ε)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      B.Finite ∧ (B.ncard : ℝ) < (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2)) := by
  intro N Γ B hA_ge
  obtain ⟨hfin_log, hcard_log⟩ :=
    finite_and_ncard_bigApproxSolSet_log_lt X hn hα_inj hε hS hθ_nn hθ_ge hA_ge
  have hsub : B ⊆ bigApproxSolSet X α A S θ (Real.log A) :=
    bigApproxSolSet_anti X α A S θ (log_le_mainThreshold X A ε)
  refine ⟨hfin_log.subset hsub, ?_⟩
  have hncard : (B.ncard : ℝ) ≤ ((bigApproxSolSet X α A S θ (Real.log A)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin_log)
  exact hncard.trans_lt hcard_log

end MainTheorem

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: instantiates
`finite_and_ncard_bigApproxSolSet_mainThreshold_lt` on the proper, normalized, characteristic-zero,
non-Northcott rational function-field adelic curve `RatFunc.adelicCurve ℚ` with `n = 2`, distinct
nonzero centers `![1, RatFunc.X]`, `ε = 1`, three-place set `S = {∞, (X), (X - 1)}` of finite
measure `3`, constant exponent `θ = 1`, and threshold scale
`A = 4 ^ (2 * N!) * ∏ i, X.mulHeight (α i) ^ (2 * N! / 2) = 4 ^ (2 * N!) * exp (N!)`, verifying
all standing hypotheses and the quantitative finiteness conclusion simultaneously. -/
theorem ratFunc_main_theorem_joint_witness :
    let X := RatFunc.adelicCurve ℚ
    let α : Fin 2 → RatFunc ℚ := ![1, RatFunc.X]
    let ε : ℝ := 1
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (2 : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (2 : ℝ)) / ε ^ 2))
    let Γ := 8 * (2 : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    let A : ℝ := (4 : ℝ) ^ (2 * N.factorial) *
      ∏ i : Fin 2, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / (2 : ℝ))
    let P₀ := TauCeti.Place.infty ℚ
    let P₁ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
    let P₂ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
    let S : Set _ := {P₀, P₁, P₂}
    let θ := fun _ ↦ (1 : ℝ)
    let B := bigApproxSolSet X α A S θ (mainThreshold X A ε)
    X.IsProper ∧ X.IsNormalized ∧ ¬ X.HasNorthcott ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ 0 < A ∧
      MeasurableSet S ∧ X.measure S = 3 ∧ X.measure S < ⊤ ∧
      Measurable θ ∧ (∀ ω ∈ S, 0 ≤ θ ω) ∧ 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure ∧
      A = (4 : ℝ) ^ (2 * N.factorial) * Real.exp (N.factorial : ℝ) ∧
      B.Finite ∧ (B.ncard : ℝ) < (N - 1 : ℝ) * (1 + Real.log Γ / Real.log (1 + ε / 2)) := by
  dsimp only
  classical
  set X := RatFunc.adelicCurve ℚ
  set α : Fin 2 → RatFunc ℚ := ![1, RatFunc.X]
  set N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (2 : ℝ))))
    (Nat.ceil (49 * Real.log (2 * (2 : ℝ)) / (1 : ℝ) ^ 2))
  set Γ := 8 * (2 : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
  set A : ℝ := (4 : ℝ) ^ (2 * N.factorial) *
    ∏ i : Fin 2, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / (2 : ℝ))
  set P₀ := TauCeti.Place.infty ℚ
  set P₁ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
  set P₂ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
  set S : Set _ := {P₀, P₁, P₂}
  set θ := fun _ ↦ (1 : ℝ)
  have hinj : Function.Injective α := by
    intro i j hij
    have hneq : (1 : RatFunc ℚ) ≠ RatFunc.X := by
      intro heq
      have hlog := congrArg X.logHeight heq
      dsimp only [X] at hlog
      rw [AdelicCurve.logHeight_one, RatFunc.logHeight_adelicCurve_eq, RatFunc.logHeight₁_X] at hlog
      norm_num at hlog
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hneq
    · exact absurd hij.symm hneq
    · rfl
  have hα0 : ∀ i : Fin 2, α i ≠ 0 := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact RatFunc.X_ne_zero
  have hP₁₀ : P₁ ≠ P₀ := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hP₂₀ : P₂ ≠ P₀ := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hP₁₂ : P₁ ≠ P₂ := by
    intro h
    have hass := (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h
    have heq := Polynomial.eq_of_monic_of_associated Polynomial.monic_X
      (Polynomial.monic_X_sub_C (1 : ℚ)) hass
    have hev := congrArg (Polynomial.eval (0 : ℚ)) heq
    norm_num at hev
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_measure : X.measure S = 3 := by
    let sFin : Finset _ := {P₀, P₁, P₂}
    have hS_eq : S = (↑sFin : Set _) := by
      simp [S, sFin]
    have hcard : sFin.card = 3 := by
      have h0 : P₀ ∉ ({P₁, P₂} : Finset _) := by simp [hP₁₀.symm, hP₂₀.symm]
      have h1 : P₁ ∉ ({P₂} : Finset _) := by simp [hP₁₂]
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    rw [RatFunc.adelicCurve_measure, hS_eq, Measure.count_apply_finset' MeasurableSet.of_discrete,
      hcard]
    norm_num
  have hS_fin : X.measure S < ⊤ := by
    rw [hS_measure]
    exact ENNReal.ofNat_lt_top
  have hθ_int : ∫ ω in S, θ ω ∂X.measure = 3 := by
    rw [setIntegral_const, Measure.real, hS_measure, ENNReal.toReal_ofNat, smul_eq_mul, mul_one]
  have hθ_ge : (2 : ℝ) + 1 ≤ ∫ ω in S, θ ω ∂X.measure := by linarith
  have hA_eq : A = (4 : ℝ) ^ (2 * N.factorial) * Real.exp (N.factorial : ℝ) := by
    have hH0 : X.mulHeight (α 0) = 1 := by simp [α]
    have hH1 : X.mulHeight (α 1) = Real.exp 1 := by
      dsimp only [X, α]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, AdelicCurve.mulHeight_def,
        RatFunc.logHeight_adelicCurve_eq, RatFunc.logHeight₁_X]
    have hexp_eq : 2 * (N.factorial : ℝ) / (2 : ℝ) = (N.factorial : ℝ) := by ring
    dsimp only [A]
    rw [Fin.prod_univ_two, hH0, hH1, hexp_eq, Real.one_rpow, one_mul,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hA_pos : 0 < A := by
    rw [hA_eq]
    positivity
  have hmain := finite_and_ncard_bigApproxSolSet_mainThreshold_lt X (n := 2) (by norm_num) hinj
    zero_lt_one hS_meas (fun _ _ ↦ zero_le_one) hθ_ge (A := A) le_rfl
  exact ⟨RatFunc.isProper_adelicCurve ℚ, RatFunc.isNormalized_adelicCurve ℚ,
    RatFunc.not_hasNorthcott_adelicCurve_rat, hinj, hα0, hA_pos, hS_meas, hS_measure, hS_fin,
    measurable_const, fun _ _ ↦ zero_le_one, hθ_ge, hA_eq, hmain⟩

end NonVacuity

end Papers.arxiv_2308_02998
