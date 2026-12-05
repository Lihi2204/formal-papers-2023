/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.GrowthConditions
public import Papers.arxiv_2301_11594.FunctionComparison
public import Papers.arxiv_2301_11594.WeightExamples

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The $\Delta_2$- and $\nabla_2$-Conditions for Weight Sequences

Formalization of Sections 7.1 and 7.2 of Gerhard Schindl, *On Orlicz classes defined in terms of
associated weight functions* (`arXiv:2301.11594`).

## Main declarations

* **Section 7.1 ($\Delta_2$)**: `HasDelta2Omega`, `HasOmega7`, `HasOm7Seq`, `delta2_charact_tfae`
  (`Theorem \ref{delta2lemma}`), `not_hasModerateGrowth_and_hasOm7Seq`, `hasOm7Seq_qPowSeq`,
  `comparison_four_way_iff_of_mg_and_om7` (`Example \ref{Delta2rem}`),
  `satisfiesDelta2Cond_weightMul_and_weightConv` (`Corollary \ref{delta2lemmacor0}`),
  `delta2_assocWeightSeq_tfae` (`Corollary \ref{delta2lemmacor}`).
* **Section 7.2 ($\nabla_2$)**: `HasNabla2Omega`, `HasNabla2OmegaAdd`, `HasNabla2Seq`,
  `hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp`, `nabla2_charact_tfae`
  (`Theorem \ref{nabla2charact}`), `hasModerateGrowth_iff_diag`, `HasModerateGrowth.hasNabla2Seq`,
  `hasNabla2Seq_qPowSeq`, `not_hasModerateGrowth_qPowSeq` (`Example \ref{mgstrongerrem}`),
  `satisfiesNabla2Cond_weightMul_and_weightConv` (`Corollary \ref{nabla2charactcor0}`),
  `nabla2_assocWeightSeq_tfae` (`Corollary \ref{nabla2charactcor}`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology
open Ultradifferentiable (assocWeight assocWeight_def weightQuot weightQuot_succ IsWeightSeq
  HasModerateGrowth hasModerateGrowth_iff isProperWeight_iff)

namespace Papers.arxiv_2301_11594

public noncomputable section

private lemma assocWeight_nonneg_of_nonneg {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ assocWeight M t :=
  (eq_or_lt_of_le ht).elim (fun h ↦ by rw [← h, assocWeight_zero hM.zero_eq])
    (hM.1.assocWeight_nonneg hM.2)

private lemma assocWeight_monotoneOn_Ici {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MonotoneOn (assocWeight M) (Ici 0) := fun _ ha _ hb hab ↦ by
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using
    hM.isWeightFunW0_assocWeight.1.monotoneOn ha hb hab

/-! ### Section 7.1: The $\Delta_2$-condition for weight sequences -/

section Delta2WeightSeq

/-- Weight-function $\Delta_2$ condition (`\eqref{delta2foromega}`). -/
def HasDelta2Omega (ω : ℝ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (t ^ 2) ≤ C * ω t
theorem hasDelta2Omega_def (ω : ℝ → ℝ) :
    HasDelta2Omega ω = (∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (t ^ 2) ≤ C * ω t) := by rfl
@[simp, grind =] theorem hasDelta2Omega_iff {ω : ℝ → ℝ} :
    HasDelta2Omega ω ↔ ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, ω (t ^ 2) ≤ C * ω t := by rfl

/-- Condition `(\omega_7)` (`\eqref{om7equ}`). -/
def HasOmega7 (ω : ℝ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ H > (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (t ^ 2) ≤ C * ω (H * t) + C
theorem hasOmega7_def (ω : ℝ → ℝ) :
    HasOmega7 ω = (∃ C > (0 : ℝ), ∃ H > (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (t ^ 2) ≤ C * ω (H * t) + C) :=
  by rfl
@[simp, grind =] theorem hasOmega7_iff {ω : ℝ → ℝ} :
    HasOmega7 ω ↔ ∃ C > (0 : ℝ), ∃ H > (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (t ^ 2) ≤ C * ω (H * t) + C :=
  by rfl

/-- Weight-sequence characterization of `(\omega_7)` (`\eqref{om7equforM}`). -/
def HasOm7Seq (M : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ j : ℕ, (M j) ^ (2 * k) ≤ A * B ^ j * M (k * j)
theorem hasOm7Seq_def (M : ℕ → ℝ) :
    HasOm7Seq M = (∃ k : ℕ, 0 < k ∧ ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ j : ℕ, (M j) ^ (2 * k) ≤ A * B ^ j * M (k * j)) := by rfl
@[simp, grind =] theorem hasOm7Seq_iff {M : ℕ → ℝ} :
    HasOm7Seq M ↔ ∃ k : ℕ, 0 < k ∧ ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ j : ℕ, (M j) ^ (2 * k) ≤ A * B ^ j * M (k * j) := by rfl

/-- When `ω` is eventually positive, `HasDelta2Omega ω` is equivalent to
`limsup (ω (t ^ 2) / ω t) < ⊤` (`\eqref{delta2foromega}`). -/
theorem hasDelta2Omega_iff_limsup_lt_top {ω : ℝ → ℝ} (hpos : ∀ᶠ t in atTop, 0 < ω t) :
    HasDelta2Omega ω ↔
      Filter.limsup (fun t : ℝ ↦ ((ω (t ^ 2) / ω t : ℝ) : EReal)) atTop < ⊤ := by
  constructor
  · rintro ⟨C, _, t₀, _, hC⟩
    refine (Filter.limsup_le_of_le (by isBoundedDefault) ?_).trans_lt (EReal.coe_lt_top C)
    filter_upwards [hpos, eventually_ge_atTop t₀] with t ht ht₀
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ ht).mpr (hC t ht₀))
  · intro hlt
    have hex : ∃ C : ℝ, 0 < C ∧
        Filter.limsup (fun t : ℝ ↦ ((ω (t ^ 2) / ω t : ℝ) : EReal)) atTop < (C : EReal) := by
      cases hL : Filter.limsup (fun t : ℝ ↦ ((ω (t ^ 2) / ω t : ℝ) : EReal)) atTop using EReal.rec
      · exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
      · rename_i r
        exact ⟨max r 0 + 1, by positivity, EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])⟩
      · exact (lt_irrefl (⊤ : EReal) (hL ▸ hlt)).elim
    rcases hex with ⟨C, hC0, hLC⟩
    rcases eventually_atTop.mp ((eventually_lt_of_limsup_lt hLC).and
      (hpos.and (eventually_ge_atTop (1 : ℝ)))) with ⟨t₀, ht₀⟩
    refine ⟨C, hC0, max t₀ 1, by positivity, fun t ht ↦ ?_⟩
    obtain ⟨hdiv, htpos, _⟩ := ht₀ t ((le_max_left t₀ 1).trans ht)
    exact (div_le_iff₀ htpos).mp (EReal.coe_lt_coe_iff.mp hdiv).le

private lemma absorb_const_of_monotoneOn {ω f : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ ω t) (hf : ∀ t ≥ (0 : ℝ), 0 ≤ f t) {A B T₀ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hbound : ∀ u ≥ T₀, 0 ≤ u → ω (f u) ≤ A * ω u + B) :
    ∃ K > (0 : ℝ), ∃ T > (0 : ℝ), ∀ u ≥ T, ω (f u) ≤ K * ω u := by
  by_cases hall : ∀ t ≥ (0 : ℝ), ω t = 0
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun u hu ↦ by
      rw [hall (f u) (hf u (by linarith)), hall u (by linarith), mul_zero]⟩
  · push Not at hall; obtain ⟨t₁, ht₁, hne⟩ := hall
    have hpos : 0 < ω t₁ := lt_of_le_of_ne (hnn t₁ ht₁) (Ne.symm hne)
    let T : ℝ := max T₀ (max t₁ 1)
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right t₁ 1).trans (le_max_right _ _))
    refine ⟨A + B / ω t₁, by positivity, T, hT, fun u hu ↦ ?_⟩
    have hu0 : 0 ≤ u := hT.le.trans hu
    have hB_le : B ≤ (B / ω t₁) * ω u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left
        (hmono ht₁ hu0 (((le_max_left t₁ 1).trans (le_max_right _ _)).trans hu)) hB
    linarith [hbound u ((le_max_left _ _).trans hu) hu0]

/-- Every nonnegative nondecreasing function on `[0, ∞)` satisfying `(\omega_7)` also satisfies
`(\omega_1)`. -/
theorem HasOmega7.hasOmega1 {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ ω t) (h7 : HasOmega7 ω) : HasOmega1 ω := by
  obtain ⟨C, hC, H, hH, hle⟩ := hasOmega7_iff.mp h7
  refine (hasOmega1_iff ω).mpr (absorb_const_of_monotoneOn hmono hnn
    (fun t ht ↦ mul_nonneg zero_le_two ht) hC hC.le (T₀ := 2 * H ^ 2) fun u hu hu0 ↦ ?_)
  have hsq : 2 * u ≤ (u / H) ^ 2 := by rw [div_pow, le_div_iff₀ (sq_pos_of_pos hH)]; nlinarith
  have h7u := hle (u / H) (div_nonneg hu0 hH.le); rw [mul_div_cancel₀ u hH.ne'] at h7u
  exact (hmono (mul_nonneg zero_le_two hu0) (sq_nonneg _) hsq).trans h7u

/-- Every nonnegative nondecreasing function on `[0, ∞)` satisfying `(\omega_7)` also satisfies
`HasDelta2Omega`. -/
theorem HasOmega7.hasDelta2Omega {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ ω t) (h7 : HasOmega7 ω) : HasDelta2Omega ω := by
  obtain ⟨C, hC, H, hH, hle⟩ := hasOmega7_iff.mp h7
  refine hasDelta2Omega_iff.mpr (absorb_const_of_monotoneOn hmono hnn (fun t _ ↦ sq_nonneg t)
    (sq_pos_of_pos hC) (by positivity : 0 ≤ C ^ 2 + C) (T₀ := H ^ 3) fun u hu hu0 ↦ ?_)
  have hsq : H * u ≤ (u / H) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hH)]
    nlinarith [sq_nonneg H, show H * u * H ^ 2 = H ^ 3 * u by ring]
  have h3 : ω ((u / H) ^ 2) ≤ C * ω u + C := by
    have h := hle (u / H) (div_nonneg hu0 hH.le); rwa [mul_div_cancel₀ u hH.ne'] at h
  have h2 := (hmono (mul_nonneg hH.le hu0) (sq_nonneg _) hsq).trans h3
  nlinarith [hle u hu0, mul_le_mul_of_nonneg_left h2 hC.le]

/-- Every nonnegative nondecreasing function on `[0, ∞)` satisfying `HasDelta2Omega` also
satisfies `(\omega_7)` (with `H = 1`). -/
theorem HasDelta2Omega.hasOmega7 {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ ω t) (hΔ : HasDelta2Omega ω) : HasOmega7 ω := by
  obtain ⟨C, hC, t₀, ht₀, hle⟩ := hasDelta2Omega_iff.mp hΔ
  let C' : ℝ := max C (ω (t₀ ^ 2))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine hasOmega7_iff.mpr ⟨C', hC', 1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [one_mul]; have hnt := hnn t ht
  rcases le_or_gt t₀ t with htt₀ | htt₀
  · nlinarith [hle t htt₀, le_max_left C (ω (t₀ ^ 2))]
  · have h1 := hmono (sq_nonneg t) (sq_nonneg t₀) (sq_le_sq' (by linarith) htt₀.le)
    have h2 : ω (t₀ ^ 2) ≤ C' := le_max_right _ _
    nlinarith

/-- Preservation of `HasDelta2Omega` under `OrliczEquiv`. -/
theorem HasDelta2Omega.of_orliczEquiv {ω₁ ω₂ : ℝ → ℝ} (heq : OrliczEquiv ω₁ ω₂)
    (hΔ : HasDelta2Omega ω₁) : HasDelta2Omega ω₂ := by
  obtain ⟨C, hC, t₀, _, hle⟩ := hasDelta2Omega_iff.mp hΔ
  obtain ⟨t₁, _, K₁, hK₁, h12⟩ := heq.1; obtain ⟨t₂, _, K₂, hK₂, h21⟩ := heq.2
  refine hasDelta2Omega_iff.mpr ⟨K₁ * C * K₂, by positivity, max (max t₀ 1) (max t₁ t₂),
    lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans (le_max_left _ _)), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ((le_max_right t₀ 1).trans (le_max_left _ _)).trans ht
  calc ω₂ (t ^ 2) ≤ K₁ * ω₁ (t ^ 2) :=
        h12 (t ^ 2) (((le_max_left t₁ t₂).trans (le_max_right _ _)).trans (ht.trans (by nlinarith)))
    _ ≤ K₁ * (C * ω₁ t) := mul_le_mul_of_nonneg_left
        (hle t (((le_max_left t₀ 1).trans (le_max_left _ _)).trans ht)) (by linarith)
    _ ≤ K₁ * (C * (K₂ * ω₂ t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h21 t (((le_max_right t₁ t₂).trans (le_max_right _ _)).trans ht)) hC.le) (by linarith)
    _ = K₁ * C * K₂ * ω₂ t := by ring

/-- Preservation of `HasOmega7` under `OrliczEquiv` for nonnegative nondecreasing functions on
`[0, ∞)`. -/
theorem HasOmega7.of_orliczEquiv {ω₁ ω₂ : ℝ → ℝ} (hmono₁ : MonotoneOn ω₁ (Ici 0))
    (hnn₁ : ∀ t ≥ (0 : ℝ), 0 ≤ ω₁ t) (hmono₂ : MonotoneOn ω₂ (Ici 0))
    (hnn₂ : ∀ t ≥ (0 : ℝ), 0 ≤ ω₂ t) (heq : OrliczEquiv ω₁ ω₂) (h7 : HasOmega7 ω₁) :
    HasOmega7 ω₂ :=
  ((h7.hasDelta2Omega hmono₁ hnn₁).of_orliczEquiv heq).hasOmega7 hmono₂ hnn₂

/-- Limsup characterization of `HasDelta2Omega` for the associated weight of any
`IsLCWeight` sequence (`\eqref{delta2foromega}`). -/
theorem hasDelta2Omega_assocWeight_iff_limsup {M : ℕ → ℝ} (hM : IsLCWeight M) :
    HasDelta2Omega (assocWeight M) ↔
      Filter.limsup (fun t : ℝ ↦ ((assocWeight M (t ^ 2) / assocWeight M t : ℝ) : EReal))
        atTop < ⊤ :=
  hasDelta2Omega_iff_limsup_lt_top ((hM.1.tendsto_assocWeight_atTop hM.2).eventually_gt_atTop 0)

private lemma hasOm7Seq_of_hasOmega7_ge {M : ℕ → ℝ} (hM : IsLCWeight M) {C H : ℝ} (hC : 0 < C)
    (hH : 0 < H) (hle : ∀ t ≥ (0 : ℝ), assocWeight M (t ^ 2) ≤ C * assocWeight M (H * t) + C)
    {k : ℕ} (hk : 0 < k) (hCk : C ≤ 2 * (k : ℝ)) :
    ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ j : ℕ, (M j) ^ (2 * k) ≤ A * B ^ j * M (k * j) := by
  let H' : ℝ := max H 1; have hH'1 : 1 ≤ H' := le_max_right H 1
  have hH'0 : 0 < H' := zero_lt_one.trans_le hH'1
  let A : ℝ := Real.exp C; let B : ℝ := H' ^ (2 * k)
  have hA1 : 1 ≤ A := Real.one_le_exp hC.le; have hB1 : 1 ≤ B := one_le_pow₀ hH'1
  refine ⟨A, hA1, B, hB1, fun j ↦ ?_⟩
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hk
  have hRHS_pos : 0 < A * B ^ j * M (k * j) :=
    mul_pos (mul_pos (Real.exp_pos C) (pow_pos (pow_pos hH'0 (2 * k)) j)) (hM.pos (k * j))
  have hsup : M j ≤ (A * B ^ j * M (k * j)) ^ (((2 * k : ℕ) : ℝ)⁻¹) := by
    rw [weight_eq_sSup_Ici_zero hM j]
    refine csSup_le ⟨1 ^ j / Real.exp (assocWeight M 1), 1, zero_le_one, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hterm_nn : 0 ≤ u ^ j / Real.exp (assocWeight M u) :=
      div_nonneg (pow_nonneg hu j) (Real.exp_pos _).le
    have hpow_le : (u ^ j / Real.exp (assocWeight M u)) ^ (2 * k) ≤ A * B ^ j * M (k * j) := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [assocWeight_zero hM.zero_eq, Real.exp_zero, div_one]
        have h0j : ((0 : ℝ) ^ j) ^ (2 * k) ≤ 1 := by
          cases j with | zero => simp | succ m => simp [zero_pow (Nat.mul_pos two_pos hk).ne']
        exact h0j.trans (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hB1)) (hM.one_le (k * j)))
      · let t : ℝ := u / H'; have ht_pos : 0 < t := div_pos hu_pos hH'0
        have hHt : H' * t = u := mul_div_cancel₀ u hH'0.ne'
        have hexp :
            Real.exp (assocWeight M (t ^ 2)) ≤ A * (Real.exp (assocWeight M u)) ^ (2 * k) := by
          have hm := assocWeight_monotoneOn_Ici hM (mul_nonneg hH.le ht_pos.le)
            (mul_nonneg hH'0.le ht_pos.le) (mul_le_mul_of_nonneg_right (le_max_left H 1) ht_pos.le)
          rw [hHt] at hm; have hnn := assocWeight_nonneg_of_nonneg hM hu_pos.le
          have h := Real.exp_le_exp.mpr (show assocWeight M (t ^ 2) ≤
            ((2 * k : ℕ) : ℝ) * assocWeight M u + C by
              rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith [hle t ht_pos.le])
          rw [Real.exp_add, Real.exp_nat_mul] at h; linarith
        have hnum : (u ^ j) ^ (2 * k) = B ^ j * (t ^ 2) ^ (k * j) := by
          dsimp only [B]; rw [← hHt, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1 <;> congr 1 <;> ring
        rw [div_pow, hnum]
        have h1 : B ^ j * (t ^ 2) ^ (k * j) / (Real.exp (assocWeight M u)) ^ (2 * k) ≤
            A * B ^ j * ((t ^ 2) ^ (k * j) / Real.exp (assocWeight M (t ^ 2))) := by
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos (Real.exp_pos _) (2 * k)) (Real.exp_pos _)]
          calc B ^ j * (t ^ 2) ^ (k * j) * Real.exp (assocWeight M (t ^ 2))
              ≤ B ^ j * (t ^ 2) ^ (k * j) * (A * (Real.exp (assocWeight M u)) ^ (2 * k)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = _ := by ring
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [div_eq_mul_inv, ← Real.exp_neg]
        exact hM.1.pow_mul_exp_neg_assocWeight_le hM.2 (sq_pos_of_pos ht_pos) (k * j)
    have hr := Real.rpow_le_rpow (pow_nonneg hterm_nn (2 * k)) hpow_le (inv_nonneg.mpr h2k_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hterm_nn, mul_inv_cancel₀ h2k_pos.ne',
      Real.rpow_one] at hr
  have hr := Real.rpow_le_rpow (hM.pos j).le hsup h2k_pos.le
  rwa [← Real.rpow_mul hRHS_pos.le, inv_mul_cancel₀ h2k_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hr

private lemma hasOmega7_of_hasOm7Seq {M : ℕ → ℝ} (hM : IsLCWeight M) (hseq : HasOm7Seq M) :
    HasOmega7 (assocWeight M) := by
  obtain ⟨k, hk, A, hA1, B, hB1, hle⟩ := hasOm7Seq_iff.mp hseq
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hk
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1; have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let H : ℝ := B ^ (((2 * k : ℕ) : ℝ)⁻¹)
  have hH1 : 1 ≤ H := Real.one_le_rpow hB1 (inv_nonneg.mpr h2k_pos.le)
  have hH_pos : 0 < H := zero_lt_one.trans_le hH1
  have hH_pow : H ^ (2 * k) = B := by
    dsimp only [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ h2k_pos.ne', Real.rpow_one]
  let C : ℝ := max (4 * (k : ℝ)) (Real.log (A * (M 1) ^ (2 * k)) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * (k : ℝ)) (le_max_left _ _)
  refine hasOmega7_iff.mpr ⟨C, hC_pos, H, hH_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [assocWeight_eq_zero_of_le_one hM.1 (sq_nonneg t) (by nlinarith)]
    nlinarith [assocWeight_nonneg_of_nonneg hM (mul_nonneg hH_pos.le ht)]
  · have ht_pos : 0 < t := zero_lt_one.trans ht1; have hHt_pos : 0 < H * t := mul_pos hH_pos ht_pos
    have hAM1_pos : 0 < A * (M 1) ^ (2 * k) := mul_pos hA_pos (pow_pos (hM.pos 1) (2 * k))
    rw [assocWeight_def]; refine ciSup_le fun n ↦ ?_
    let q : ℕ := n / k
    have hn_le : n ≤ k * q + k := by
      have := Nat.lt_mul_div_succ n hk; dsimp only [q]; rw [mul_add, mul_one] at this; omega
    have htsq_pow : (t ^ 2) ^ n ≤ t ^ (2 * k * q) * t ^ (2 * k) :=
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ t ^ 2) hn_le).trans_eq
        (by rw [pow_add, ← pow_mul, ← pow_mul]; ring_nf)
    have hpart1 : t ^ (2 * k * q) / M (k * q) ≤ A * ((H * t) ^ q / M q) ^ (2 * k) := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (hM.pos (k * q)) (pow_pos (hM.pos q) (2 * k))]
      calc t ^ (2 * k * q) * (M q) ^ (2 * k)
          ≤ t ^ (2 * k * q) * (A * B ^ q * M (k * q)) :=
            mul_le_mul_of_nonneg_left (hle q) (pow_nonneg ht_pos.le _)
        _ = A * ((H ^ (2 * k)) ^ q * t ^ (2 * k * q)) * M (k * q) := by rw [hH_pow]; ring
        _ = A * ((H * t) ^ q) ^ (2 * k) * M (k * q) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 2; congr 1 <;> congr 1 <;> ring
    have hpart2 : t ^ (2 * k) ≤ (M 1) ^ (2 * k) * ((H * t) ^ 1 / M 1) ^ (2 * k) := by
      rw [pow_one, div_pow, mul_div_cancel₀ _ (pow_pos (hM.pos 1) (2 * k)).ne']
      exact pow_le_pow_left₀ ht_pos.le (le_mul_of_one_le_left ht_pos.le hH1) (2 * k)
    have hq_pos : 0 < (H * t) ^ q / M q := div_pos (pow_pos hHt_pos q) (hM.pos q)
    have h1_pos : 0 < (H * t) ^ 1 / M 1 := div_pos (pow_pos hHt_pos 1) (hM.pos 1)
    have hquot_le : (t ^ 2) ^ n / M n ≤ (A * (M 1) ^ (2 * k)) *
        (((H * t) ^ q / M q) ^ (2 * k) * ((H * t) ^ 1 / M 1) ^ (2 * k)) := calc
      (t ^ 2) ^ n / M n ≤ (t ^ (2 * k * q) / M (k * q)) * t ^ (2 * k) := by
          rw [← mul_div_right_comm]
          exact div_le_div₀ (by positivity) htsq_pow (hM.pos _) (hM.monotone (Nat.mul_div_le n k))
      _ ≤ (A * ((H * t) ^ q / M q) ^ (2 * k)) *
            ((M 1) ^ (2 * k) * ((H * t) ^ 1 / M 1) ^ (2 * k)) :=
          mul_le_mul hpart1 hpart2 (pow_nonneg ht_pos.le _) (by positivity)
      _ = _ := by ring
    have hlog := Real.log_le_log (div_pos (pow_pos (sq_pos_of_pos ht_pos) n) (hM.pos n)) hquot_le
    rw [Real.log_mul hAM1_pos.ne' (mul_pos (pow_pos hq_pos (2 * k)) (pow_pos h1_pos (2 * k))).ne',
      Real.log_mul (pow_pos hq_pos (2 * k)).ne' (pow_pos h1_pos (2 * k)).ne',
      Real.log_pow, Real.log_pow, show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring] at hlog
    nlinarith [le_max_left (4 * (k : ℝ)) (Real.log (A * (M 1) ^ (2 * k)) + 1),
      le_max_right (4 * (k : ℝ)) (Real.log (A * (M 1) ^ (2 * k)) + 1),
      hM.1.le_assocWeight hM.2 hHt_pos q, hM.1.le_assocWeight hM.2 hHt_pos 1,
      assocWeight_nonneg_of_nonneg hM hHt_pos.le]

/-- **`Theorem \ref{delta2lemma}`**: five-way characterization of the $\Delta_2$-condition for
the associated $N$-function `assocNFunction M` of a log-convex proper weight sequence `M`. -/
theorem delta2_charact_tfae {M : ℕ → ℝ} (hM : IsLCWeight M) :
    [SatisfiesDelta2Cond (assocNFunction M), SatisfiesDelta2Cond (phiAssocWeight M),
      HasDelta2Omega (assocWeight M), HasOmega7 (assocWeight M), HasOm7Seq M].TFAE := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm,
      fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM)⟩
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨C, hC, s₀, hs₀, hle⟩ := satisfiesDelta2Cond_iff.mp h
    refine hasDelta2Omega_iff.mpr ⟨C, hC, Real.exp s₀, Real.exp_pos s₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos s₀) ht
    have hs : s₀ ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
    have h1 := hle (Real.log t) hs
    rwa [phiAssocWeight_of_nonneg M (by linarith), phiAssocWeight_of_nonneg M (hs₀.le.trans hs),
      Real.exp_log ht_pos, show Real.exp (2 * Real.log t) = t ^ 2 by
        rw [mul_comm, Real.exp_mul, Real.exp_log ht_pos, Real.rpow_two]] at h1
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨C, hC, t₀, ht₀, hle⟩ := hasDelta2Omega_iff.mp h
    refine satisfiesDelta2Cond_iff.mpr ⟨C, hC, max (Real.log t₀) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
    have hs_nn : 0 ≤ s := (le_trans zero_le_one (le_max_right _ _)).trans hs
    rw [phiAssocWeight_of_nonneg M (by linarith), phiAssocWeight_of_nonneg M hs_nn,
      show Real.exp (2 * s) = (Real.exp s) ^ 2 by rw [two_mul, Real.exp_add, sq]]
    exact hle (Real.exp s) ((Real.log_le_iff_le_exp ht₀).mp ((le_max_left _ _).trans hs))
  tfae_have 3 ↔ 4 :=
    ⟨fun h ↦ h.hasOmega7 (assocWeight_monotoneOn_Ici hM) fun _ ht ↦
        assocWeight_nonneg_of_nonneg hM ht,
      fun h ↦ h.hasDelta2Omega (assocWeight_monotoneOn_Ici hM) fun _ ht ↦
        assocWeight_nonneg_of_nonneg hM ht⟩
  tfae_have 4 → 5 := fun h ↦ by
    obtain ⟨C, hC, H, hH, hle⟩ := hasOmega7_iff.mp h
    let k : ℕ := max 1 (Nat.ceil (C / 2))
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact hasOm7Seq_iff.mpr ⟨k, hk, hasOm7Seq_of_hasOmega7_ge hM hC hH hle hk
      (by linarith [(Nat.le_ceil (C / 2)).trans (Nat.cast_le.mpr (le_max_right 1 _))])⟩
  tfae_have 5 → 4 := hasOmega7_of_hasOm7Seq hM
  tfae_finish

private lemma hasModerateGrowth_mul_index {M : ℕ → ℝ} (hM : IsWeightSeq M)
    (hmg : HasModerateGrowth M) (k : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ j : ℕ, M (k * j) ≤ D ^ j * (M j) ^ k := by
  obtain ⟨H, hH1, hH⟩ := (hasModerateGrowth_iff M).mp hmg
  refine ⟨H ^ (k ^ 2), one_le_pow₀ hH1, fun j ↦ ?_⟩
  induction k with
  | zero => simp [hM.zero_eq]
  | succ m ih =>
    rw [show (m + 1) * j = m * j + j by ring, pow_succ]
    have ih_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (hM.pos j).le)
      (pow_nonneg (zero_le_one.trans hH1) (m * j + j))
    rw [← mul_assoc] at ih_mul
    have hpow_le : H ^ (m * j + j) * (H ^ m ^ 2) ^ j ≤ (H ^ (m + 1) ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hH1 (by nlinarith : m * j + j + m ^ 2 * j ≤ (m + 1) ^ 2 * j)
    calc M (m * j + j) ≤ (H ^ (m * j + j) * (H ^ m ^ 2) ^ j) * ((M j) ^ m * M j) :=
          by linarith [(hH (m * j) j).trans ih_mul]
      _ ≤ (H ^ (m + 1) ^ 2) ^ j * ((M j) ^ m * M j) := mul_le_mul_of_nonneg_right hpow_le
          (mul_nonneg (pow_nonneg (hM.pos j).le m) (hM.pos j).le)

/-- **`Example \ref{Delta2rem}` (first bullet)**: no `IsLCWeight` sequence can satisfy both
moderate growth and `\eqref{om7equforM}`. -/
theorem not_hasModerateGrowth_and_hasOm7Seq {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ¬ (HasModerateGrowth M ∧ HasOm7Seq M) := by
  rintro ⟨hmg, hom7⟩
  obtain ⟨k, hk, A, hA1, B, hB1, hle⟩ := hasOm7Seq_iff.mp hom7
  obtain ⟨D, hD1, hD⟩ := hasModerateGrowth_mul_index hM.1 hmg k
  let K : ℝ := A * (B * D)
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hA1 (one_le_mul_of_one_le_of_one_le hB1 hD1)
  have hbound : ∀ j ≥ 1, (M j) ^ ((j : ℝ)⁻¹) ≤ K := fun j hj ↦ by
    have h1 : (M j) ^ k * (M j) ^ k ≤ A * (B * D) ^ j * (M j) ^ k := calc
      (M j) ^ k * (M j) ^ k = (M j) ^ (2 * k) := by rw [two_mul, pow_add]
      _ ≤ A * B ^ j * M (k * j) := hle j
      _ ≤ A * B ^ j * (D ^ j * (M j) ^ k) := mul_le_mul_of_nonneg_left (hD j) (by positivity)
      _ = A * (B * D) ^ j * (M j) ^ k := by rw [mul_pow]; ring
    have hMj_le : M j ≤ K ^ j := calc
      M j ≤ (M j) ^ k := by simpa using pow_le_pow_right₀ (hM.one_le j) hk
      _ ≤ A * (B * D) ^ j := le_of_mul_le_mul_right h1 (pow_pos (hM.pos j) k)
      _ ≤ A ^ j * (B * D) ^ j :=
          mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hA1 hj) (by positivity)
      _ = K ^ j := by rw [← mul_pow]
    have hr := Real.rpow_le_rpow (hM.pos j).le hMj_le (inv_nonneg.mpr (Nat.cast_nonneg j))
    rwa [← Real.rpow_natCast K j, ← Real.rpow_mul (zero_le_one.trans hK1),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hr
  obtain ⟨j, hj1, hj2⟩ :=
    ((((isProperWeight_iff M).mp hM.2).eventually_gt_atTop K).and (eventually_ge_atTop 1)).exists
  linarith [hbound j hj2]

/-- **`Example \ref{Delta2rem}` (first bullet, Gevrey case)**: `gevreySeq s` (`s > 0`) violates
`\eqref{om7equforM}`. -/
theorem not_hasOm7Seq_gevreySeq {s : ℝ} (hs : 0 < s) : ¬ HasOm7Seq (gevreySeq s) := fun h ↦
  not_hasModerateGrowth_and_hasOm7Seq (isLCWeight_gevreySeq hs)
    ⟨hasModerateGrowth_gevreySeq hs.le, h⟩

/-- **`Example \ref{Delta2rem}` (first bullet, Gevrey case)**: for `s > 0`,
`assocNFunction (gevreySeq s)` does not satisfy the $\Delta_2$-condition. -/
theorem not_satisfiesDelta2Cond_assocNFunction_gevreySeq {s : ℝ} (hs : 0 < s) :
    ¬ SatisfiesDelta2Cond (assocNFunction (gevreySeq s)) := fun h ↦
  not_hasOm7Seq_gevreySeq hs (((delta2_charact_tfae (isLCWeight_gevreySeq hs)).out 1 5).mp h)

/-- **`Example \ref{Delta2rem}` (second bullet)**: for `q > 1` and `n > 1`, `qPowSeq q n` satisfies
`\eqref{om7equforM}` (with `A = B = 1` and `k ≥ 2 ^ (1 / (n - 1))`). -/
theorem hasOm7Seq_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) : HasOm7Seq (qPowSeq q n) := by
  have hn1 : 0 < n - 1 := sub_pos.mpr hn; have hq0 : 0 < q := zero_lt_one.trans hq
  let k : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ (n - 1)⁻¹))
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge : (2 : ℝ) ^ (n - 1)⁻¹ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h2_le : (2 : ℝ) ≤ (k : ℝ) ^ (n - 1) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hk_ge hn1.le
    rwa [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hn1.ne', Real.rpow_one] at hr
  have h2k_le : 2 * (k : ℝ) ≤ (k : ℝ) ^ n := by
    have hmul := mul_le_mul_of_nonneg_right h2_le hk_pos.le
    rwa [show (k : ℝ) ^ (n - 1) * (k : ℝ) = (k : ℝ) ^ n by
      nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos, sub_add_cancel]] at hmul
  refine hasOm7Seq_iff.mpr ⟨k, hk, 1, le_rfl, 1, le_rfl, fun j ↦ ?_⟩
  rw [one_pow, mul_one, one_mul, qPowSeq_apply, qPowSeq_apply,
    ← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq0.le]
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
  rw [Nat.cast_mul k j, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg j),
    Nat.cast_mul, Nat.cast_ofNat, mul_comm ((j : ℝ) ^ n)]
  exact mul_le_mul_of_nonneg_right h2k_le (Real.rpow_nonneg (Nat.cast_nonneg j) n)

/-- **`Example \ref{Delta2rem}` (second bullet)**: for `q > 1` and `n > 1`,
`assocNFunction (qPowSeq q n)` satisfies the $\Delta_2$-condition. -/
theorem satisfiesDelta2Cond_assocNFunction_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    SatisfiesDelta2Cond (assocNFunction (qPowSeq q n)) :=
  ((delta2_charact_tfae (isLCWeight_qPowSeq hq hn)).out 5 1).mp (hasOm7Seq_qPowSeq hq hn)

/-- **`Example \ref{Delta2rem}` (third bullet)**: when `M, L ∈ \mathcal{LC}`, at least one has
moderate growth, and at least one satisfies `\eqref{om7equforM}`, all four comparison conditions of
`Remark \ref{diffrelrem}` are equivalent. -/
theorem comparison_four_way_iff_of_mg_and_om7 {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hmg : HasModerateGrowth M ∨ HasModerateGrowth L) (hom7 : HasOm7Seq M ∨ HasOm7Seq L) :
    [(∃ A ≥ (1 : ℝ), ∃ c : ℕ, 0 < c ∧ ∀ j : ℕ, M j ≤ A * (L (c * j)) ^ ((c : ℝ)⁻¹)),
      OrliczPreceq (assocNFunction M) (assocNFunction L),
      OrliczPreceqC (assocNFunction L) (assocNFunction M),
      (∃ c : ℕ, 0 < c ∧ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ A * L (c * j))].TFAE := by
  have hΔ : SatisfiesDelta2Cond (assocNFunction L) ∨ SatisfiesDelta2Cond (assocNFunction M) :=
    hom7.elim (fun h ↦ Or.inr (((delta2_charact_tfae hM).out 5 1).mp h))
      (fun h ↦ Or.inl (((delta2_charact_tfae hL).out 5 1).mp h))
  tfae_have 1 ↔ 2 := (diffrel_chain hL hM).1
  tfae_have 2 ↔ 3 := (IsNFunction.orliczPreceqC_iff_orliczPreceq_of_delta2
    (assocNFunction_isNFunction hL) (assocNFunction_isNFunction hM) hΔ).symm
  tfae_have 3 ↔ 4 := (orliczPreceqC_iff_weight_mul_of_hasModerateGrowth hL hM hmg.symm).symm
  tfae_finish

/-- **`Corollary \ref{delta2lemmacor0}`**: if `assocNFunction M` and `assocNFunction L` both
satisfy $\Delta_2$, then so do `assocNFunction (weightMul M L)` and
`assocNFunction (weightConv M L)`. -/
theorem satisfiesDelta2Cond_weightMul_and_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) (hΔM : SatisfiesDelta2Cond (assocNFunction M))
    (hΔL : SatisfiesDelta2Cond (assocNFunction L)) :
    SatisfiesDelta2Cond (assocNFunction (weightMul M L)) ∧
      SatisfiesDelta2Cond (assocNFunction (weightConv M L)) := by
  obtain ⟨CM, hCM, HM, hHM, hleM⟩ := hasOmega7_iff.mp (((delta2_charact_tfae hM).out 1 4).mp hΔM)
  obtain ⟨CL, hCL, HL, hHL, hleL⟩ := hasOmega7_iff.mp (((delta2_charact_tfae hL).out 1 4).mp hΔL)
  constructor
  · let k : ℕ := max 1 (Nat.ceil (max CM CL / 2))
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have h2k_ge : max CM CL ≤ 2 * (k : ℝ) := by
      have h1 : max CM CL / 2 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      linarith
    obtain ⟨AM, hAM1, BM, hBM1, hseqM⟩ :=
      hasOm7Seq_of_hasOmega7_ge hM hCM hHM hleM hk ((le_max_left CM CL).trans h2k_ge)
    obtain ⟨AL, hAL1, BL, hBL1, hseqL⟩ :=
      hasOm7Seq_of_hasOmega7_ge hL hCL hHL hleL hk ((le_max_right CM CL).trans h2k_ge)
    refine ((delta2_charact_tfae (isLCWeight_weightMul hM hL)).out 5 1).mp (hasOm7Seq_iff.mpr
      ⟨k, hk, AM * AL, one_le_mul_of_one_le_of_one_le hAM1 hAL1,
        BM * BL, one_le_mul_of_one_le_of_one_le hBM1 hBL1, fun j ↦ ?_⟩)
    simp only [weightMul_apply, mul_pow]
    calc (M j) ^ (2 * k) * (L j) ^ (2 * k)
        ≤ (AM * BM ^ j * M (k * j)) * (AL * BL ^ j * L (k * j)) :=
          mul_le_mul (hseqM j) (hseqL j) (pow_nonneg (hL.pos j).le _)
            (mul_nonneg (mul_nonneg (zero_le_one.trans hAM1)
              (pow_nonneg (zero_le_one.trans hBM1) j)) (hM.pos _).le)
      _ = AM * AL * (BM ^ j * BL ^ j) * (M (k * j) * L (k * j)) := by ring
  · let H : ℝ := max HM HL; have hH : 0 < H := lt_of_lt_of_le hHM (le_max_left _ _)
    refine ((delta2_charact_tfae (isLCWeight_weightConv hM hL)).out 4 1).mp
      (hasOmega7_iff.mpr ⟨CM + CL, add_pos hCM hCL, H, hH, fun t ht ↦ ?_⟩)
    rw [assocWeight_weightConv hM hL (sq_nonneg t),
      assocWeight_weightConv hM hL (mul_nonneg hH.le ht)]
    nlinarith [hleM t ht, hleL t ht,
      assocWeight_monotoneOn_Ici hM (mul_nonneg hHM.le ht) (mul_nonneg hH.le ht)
        (mul_le_mul_of_nonneg_right (le_max_left HM HL) ht),
      assocWeight_monotoneOn_Ici hL (mul_nonneg hHL.le ht) (mul_nonneg hH.le ht)
        (mul_le_mul_of_nonneg_right (le_max_right HM HL) ht),
      assocWeight_nonneg_of_nonneg hM (mul_nonneg hH.le ht),
      assocWeight_nonneg_of_nonneg hL (mul_nonneg hH.le ht)]

/-- Equivalence of `HasDelta2Omega` between `weightFromN G` and
`assocWeight (assocWeightSeq G)` for any $N$-function `G`. -/
theorem hasDelta2Omega_weightFromN_iff_assocWeight {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasDelta2Omega (weightFromN G) ↔ HasDelta2Omega (assocWeight (assocWeightSeq G)) :=
  let heq := IsNFunction.orliczEquiv_weightFromN_assocWeight hG
  ⟨fun h ↦ h.of_orliczEquiv heq, fun h ↦ h.of_orliczEquiv heq.symm⟩

/-- Equivalence of `HasOmega7` between `weightFromN G` and
`assocWeight (assocWeightSeq G)` for any $N$-function `G`. -/
theorem hasOmega7_weightFromN_iff_assocWeight {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasOmega7 (weightFromN G) ↔ HasOmega7 (assocWeight (assocWeightSeq G)) := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG
  have hW := IsNFunction.isWeightFunW0_weightFromN hG
  have heq := IsNFunction.orliczEquiv_weightFromN_assocWeight hG
  exact ⟨fun h ↦ h.of_orliczEquiv hW.1.monotoneOn (fun _ ht ↦ hW.1.nonneg ht)
      (assocWeight_monotoneOn_Ici hMG) (fun _ ht ↦ assocWeight_nonneg_of_nonneg hMG ht) heq,
    fun h ↦ h.of_orliczEquiv (assocWeight_monotoneOn_Ici hMG)
      (fun _ ht ↦ assocWeight_nonneg_of_nonneg hMG ht) hW.1.monotoneOn
      (fun _ ht ↦ hW.1.nonneg ht) heq.symm⟩

/-- **`Corollary \ref{delta2lemmacor}`**: seven-way characterization of the $\Delta_2$-condition
for an $N$-function `G` via `assocWeightSeq G`, `weightFromN G`, and any maximizer `tseq`. -/
theorem delta2_assocWeightSeq_tfae {G : ℝ → ℝ} (hG : IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j : ℕ, IsWeightFromNMaxPoint G j (tseq j)) :
    [SatisfiesDelta2Cond G,
      SatisfiesDelta2Cond (assocNFunction (assocWeightSeq G)),
      SatisfiesDelta2Cond (phiAssocWeight (assocWeightSeq G)),
      SatisfiesDelta2Cond (phiFromN tseq),
      HasDelta2Omega (weightFromN G),
      HasOmega7 (weightFromN G),
      HasOm7Seq (assocWeightSeq G)].TFAE := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG
  have hchain := phiFromN_equiv_chain hG
    (IsNFunction.le_one_of_isWeightFromNMaxPoint_zero hG (ht 0)) (fun j _ ↦ ht j)
  have hbase := delta2_charact_tfae hMG
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h.of_orliczEquiv hchain.2.2.2.1,
    fun h ↦ h.of_orliczEquiv hchain.2.2.2.1.symm⟩
  tfae_have 2 ↔ 3 := hbase.out 1 2
  tfae_have 3 ↔ 4 := ⟨fun h ↦ h.of_orliczEquiv hchain.2.2.2.2.2,
    fun h ↦ h.of_orliczEquiv hchain.2.2.2.2.2.symm⟩
  tfae_have 3 ↔ 5 := (hbase.out 2 3).trans (hasDelta2Omega_weightFromN_iff_assocWeight hG).symm
  tfae_have 5 ↔ 6 := (hasDelta2Omega_weightFromN_iff_assocWeight hG).trans
    ((hbase.out 3 4).trans (hasOmega7_weightFromN_iff_assocWeight hG).symm)
  tfae_have 6 ↔ 7 := (hasOmega7_weightFromN_iff_assocWeight hG).trans (hbase.out 4 5)
  tfae_finish

end Delta2WeightSeq

/-! ### Section 7.2: The $\nabla_2$-condition for weight sequences -/

section Nabla2WeightSeq

/-- Weight-function $\nabla_2$ condition (`\eqref{Delta2complementary1}`). -/
def HasNabla2Omega (ω : ℝ → ℝ) : Prop :=
  ∃ ℓ > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, 2 * ℓ * ω s ≤ ω (s ^ ℓ)
theorem hasNabla2Omega_def (ω : ℝ → ℝ) :
    HasNabla2Omega ω = (∃ ℓ > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, 2 * ℓ * ω s ≤ ω (s ^ ℓ)) := by rfl
@[simp, grind =] theorem hasNabla2Omega_iff {ω : ℝ → ℝ} :
    HasNabla2Omega ω ↔ ∃ ℓ > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, 2 * ℓ * ω s ≤ ω (s ^ ℓ) := by rfl

/-- Additive weight-function $\nabla_2$ condition (`\eqref{Delta2complementary2}`). -/
def HasNabla2OmegaAdd (ω : ℝ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ), ∀ s ≥ (0 : ℝ), 2 * ℓ * ω s ≤ ω (s ^ ℓ) + 2 * ℓ * C
theorem hasNabla2OmegaAdd_def (ω : ℝ → ℝ) :
    HasNabla2OmegaAdd ω = (∃ C ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ),
      ∀ s ≥ (0 : ℝ), 2 * ℓ * ω s ≤ ω (s ^ ℓ) + 2 * ℓ * C) := by rfl
@[simp, grind =] theorem hasNabla2OmegaAdd_iff {ω : ℝ → ℝ} :
    HasNabla2OmegaAdd ω ↔ ∃ C ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ),
      ∀ s ≥ (0 : ℝ), 2 * ℓ * ω s ≤ ω (s ^ ℓ) + 2 * ℓ * C := by rfl

/-- Weight-sequence $\nabla_2$ condition (`\eqref{Delta2complementary3}`). -/
def HasNabla2Seq (M : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ), ∀ j : ℕ, M (2 * j) ≤ A * (M j) ^ (2 * ℓ)
theorem hasNabla2Seq_def (M : ℕ → ℝ) :
    HasNabla2Seq M = (∃ A ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ), ∀ j : ℕ, M (2 * j) ≤ A * (M j) ^ (2 * ℓ)) :=
  by rfl
@[simp, grind =] theorem hasNabla2Seq_iff {M : ℕ → ℝ} :
    HasNabla2Seq M ↔ ∃ A ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ), ∀ j : ℕ, M (2 * j) ≤ A * (M j) ^ (2 * ℓ) :=
  by rfl

private lemma hasNabla2Omega_iff_of_comp_exp {F ω : ℝ → ℝ}
    (hF : ∀ t ≥ (0 : ℝ), F t = ω (Real.exp t)) : HasNabla2Omega ω ↔ SatisfiesNabla2Cond F := by
  constructor
  · intro h; obtain ⟨ℓ, hℓ, s₀, hs₀, hle⟩ := hasNabla2Omega_iff.mp h
    refine satisfiesNabla2Cond_iff.mpr ⟨ℓ, hℓ, Real.log s₀, Real.log_pos hs₀, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (Real.log_pos hs₀).le.trans ht
    rw [hF t ht_nn, hF (ℓ * t) (mul_nonneg (zero_le_one.trans hℓ.le) ht_nn),
      mul_comm ℓ, Real.exp_mul]
    exact hle (Real.exp t) ((Real.log_le_iff_le_exp (zero_lt_one.trans hs₀)).mp ht)
  · intro h; obtain ⟨ℓ, hℓ, t₀, ht₀, hle⟩ := satisfiesNabla2Cond_iff.mp h
    refine hasNabla2Omega_iff.mpr ⟨ℓ, hℓ, Real.exp t₀, Real.one_lt_exp_iff.mpr ht₀, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr ht₀).trans_le hs)
    have ht_ge : t₀ ≤ Real.log s := (Real.le_log_iff_exp_le hs_pos).mpr hs
    have ht_nn : 0 ≤ Real.log s := ht₀.le.trans ht_ge
    have h1 := hle (Real.log s) ht_ge
    rwa [hF _ ht_nn, hF _ (mul_nonneg (zero_le_one.trans hℓ.le) ht_nn),
      Real.exp_log hs_pos, mul_comm ℓ, Real.exp_mul, Real.exp_log hs_pos] at h1

private lemma hasNabla2OmegaAdd_iff_of_comp_exp {F ω : ℝ → ℝ}
    (hF : ∀ t ≥ (0 : ℝ), F t = ω (Real.exp t)) (h0 : ∀ s, 0 ≤ s → s ≤ 1 → ω s = 0)
    (hω_nn : ∀ s ≥ (0 : ℝ), 0 ≤ ω s) (hmono : MonotoneOn F (Ici 0))
    (hF_nn : ∀ t ≥ (0 : ℝ), 0 ≤ F t) (htend : Tendsto F atTop atTop) :
    HasNabla2OmegaAdd ω ↔ SatisfiesNabla2Cond F := by
  rw [satisfiesNabla2Cond_iff_exists_add hmono hF_nn htend]
  constructor
  · intro h; obtain ⟨C, hC1, ℓ, hℓ, hle⟩ := hasNabla2OmegaAdd_iff.mp h
    refine ⟨C, hC1, ℓ, hℓ, fun t ht ↦ ?_⟩
    rw [hF t ht, hF (ℓ * t) (mul_nonneg (zero_le_one.trans hℓ.le) ht), mul_comm ℓ, Real.exp_mul]
    exact hle (Real.exp t) (Real.exp_pos t).le
  · rintro ⟨C, hC1, ℓ, hℓ, hle⟩
    refine hasNabla2OmegaAdd_iff.mpr ⟨C, hC1, ℓ, hℓ, fun s hs ↦ ?_⟩
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [h0 s hs hs1, mul_zero]; nlinarith [hω_nn (s ^ ℓ) (Real.rpow_nonneg hs ℓ)]
    · have hs_pos : 0 < s := zero_lt_one.trans hs1
      have ht_nn : 0 ≤ Real.log s := (Real.log_pos hs1).le
      have h1 := hle (Real.log s) ht_nn
      rwa [hF _ ht_nn, hF _ (mul_nonneg (zero_le_one.trans hℓ.le) ht_nn),
        Real.exp_log hs_pos, mul_comm ℓ, Real.exp_mul, Real.exp_log hs_pos] at h1

/-- Quantitative same-exponent equivalence between `\eqref{Delta2complementary2}` and
`\eqref{Delta2complementary3}` with `A = Real.exp (2 * ℓ * C)` (`Theorem \ref{nabla2charact}`). -/
theorem hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp {M : ℕ → ℝ} (hM : IsLCWeight M)
    {ℓ : ℝ} (hℓ : 1 < ℓ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ s ≥ (0 : ℝ), 2 * ℓ * assocWeight M s ≤ assocWeight M (s ^ ℓ) + 2 * ℓ * C) ↔
      ∀ j : ℕ, M (2 * j) ≤ Real.exp (2 * ℓ * C) * (M j) ^ (2 * ℓ) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ; have h2ℓ0 : 0 < 2 * ℓ := by positivity
  constructor
  · intro hω j; rw [weight_eq_sSup_Ici_zero hM (2 * j)]
    refine csSup_le ⟨1 ^ (2 * j) / Real.exp (assocWeight M 1), 1, zero_le_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [assocWeight_zero hM.zero_eq, Real.exp_zero, div_one]
      have h0 : (0 : ℝ) ^ (2 * j) ≤ 1 := by cases j <;> simp
      exact h0.trans (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (by positivity)) (Real.one_le_rpow (hM.one_le j) h2ℓ0.le))
    · let s : ℝ := t ^ ℓ⁻¹; have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
      have hsℓ : s ^ ℓ = t := by
        dsimp only [s]; rw [← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hℓ0.ne', Real.rpow_one]
      have hωs := hω s hs_pos.le; rw [hsℓ] at hωs
      have hnum : t ^ (2 * j) = (s ^ j) ^ (2 * ℓ) := by
        rw [← hsℓ, ← Real.rpow_natCast (s ^ ℓ), ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_natCast s j, ← Real.rpow_mul hs_pos.le]; congr 1; push_cast; ring
      have hstep : t ^ (2 * j) / Real.exp (assocWeight M t) ≤
          Real.exp (2 * ℓ * C) * (s ^ j / Real.exp (assocWeight M s)) ^ (2 * ℓ) := by
        rw [Real.div_rpow (pow_nonneg hs_pos.le j) (Real.exp_pos _).le, ← Real.exp_mul,
          mul_comm (assocWeight M s) (2 * ℓ), ← hnum, mul_div_assoc',
          div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
        have hexp : Real.exp (2 * ℓ * assocWeight M s) ≤
            Real.exp (2 * ℓ * C) * Real.exp (assocWeight M t) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc t ^ (2 * j) * Real.exp (2 * ℓ * assocWeight M s)
            ≤ t ^ (2 * j) * (Real.exp (2 * ℓ * C) * Real.exp (assocWeight M t)) :=
              mul_le_mul_of_nonneg_left hexp (pow_nonneg ht_pos.le _)
          _ = _ := by ring
      refine hstep.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (pow_nonneg hs_pos.le j) (Real.exp_pos _).le) ?_ h2ℓ0.le) (Real.exp_pos _).le)
      rw [div_eq_mul_inv, ← Real.exp_neg]; exact hM.1.pow_mul_exp_neg_assocWeight_le hM.2 hs_pos j
  · intro hseq s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [Real.zero_rpow hℓ0.ne', assocWeight_zero hM.zero_eq]; nlinarith
    · let t : ℝ := s ^ ℓ; have ht_pos : 0 < t := Real.rpow_pos_of_pos hs_pos ℓ
      have ht_inv : t ^ (1 / ℓ) = s := by
        dsimp only [t]
        rw [← Real.rpow_mul hs_pos.le, one_div, mul_inv_cancel₀ hℓ0.ne', Real.rpow_one]
      have hpow_le : assocWeight (weightPow M ℓ) t ≤ 2⁻¹ * assocWeight M t + ℓ * C := by
        rw [assocWeight_def]; refine ciSup_le fun j ↦ ?_
        have hsq_eq : (weightPow M ℓ j) ^ 2 = (M j) ^ (2 * ℓ) := by
          rw [weightPow_apply, ← Real.rpow_natCast ((M j) ^ ℓ) 2, ← Real.rpow_mul (hM.pos j).le]
          congr 1; push_cast; ring
        have hdiv : (t ^ j / weightPow M ℓ j) ^ 2 ≤
            Real.exp (2 * ℓ * C) * (t ^ (2 * j) / M (2 * j)) := by
          rw [div_pow, hsq_eq, ← pow_mul, mul_comm j 2, mul_div_assoc',
            div_le_div_iff₀ (Real.rpow_pos_of_pos (hM.pos j) _) (hM.pos (2 * j))]
          calc t ^ (2 * j) * M (2 * j) ≤ t ^ (2 * j) * (Real.exp (2 * ℓ * C) * (M j) ^ (2 * ℓ)) :=
                mul_le_mul_of_nonneg_left (hseq j) (pow_nonneg ht_pos.le _)
            _ = _ := by ring
        have hlog := Real.log_le_log
          (pow_pos (div_pos (pow_pos ht_pos j) (Real.rpow_pos_of_pos (hM.pos j) ℓ)) 2) hdiv
        rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne'
          (div_pos (pow_pos ht_pos _) (hM.pos _)).ne', Real.log_exp] at hlog
        rw [weightPow_apply]; norm_num at hlog; linarith [hM.1.le_assocWeight hM.2 ht_pos (2 * j)]
      have h1 := assocWeight_weightPow hM hℓ0 ht_pos.le; rw [ht_inv] at h1; linarith

/-- Monotonicity in the exponent `ℓ` for `\eqref{Delta2complementary2}` with the same additive
constant `C` (`Theorem \ref{nabla2charact}`). -/
theorem hasNabla2OmegaAdd_mono_exp {M : ℕ → ℝ} (hM : IsLCWeight M) {ℓ ℓ' C : ℝ} (hℓ : 1 < ℓ)
    (hℓℓ' : ℓ ≤ ℓ') (hC : 0 ≤ C)
    (h : ∀ s ≥ (0 : ℝ), 2 * ℓ * assocWeight M s ≤ assocWeight M (s ^ ℓ) + 2 * ℓ * C) :
    ∀ s ≥ (0 : ℝ), 2 * ℓ' * assocWeight M s ≤ assocWeight M (s ^ ℓ') + 2 * ℓ' * C :=
  (hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp hM (hℓ.trans_le hℓℓ') hC).mpr fun j ↦
    ((hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp hM hℓ hC).mp h j).trans
      (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_le_rpow_of_exponent_le (hM.one_le j) (by linarith))
        (Real.rpow_nonneg (hM.pos j).le _) (Real.exp_pos _).le)

/-- **`Theorem \ref{nabla2charact}`**: five-way characterization of the $\nabla_2$-condition for
the associated $N$-function `assocNFunction M` of a log-convex proper weight sequence `M`. -/
theorem nabla2_charact_tfae {M : ℕ → ℝ} (hM : IsLCWeight M) :
    [SatisfiesNabla2Cond (assocNFunction M),
      SatisfiesNabla2Cond (phiAssocWeight M),
      HasNabla2Omega (assocWeight M),
      HasNabla2OmegaAdd (assocWeight M),
      HasNabla2Seq M].TFAE := by
  tfae_have 1 → 2 := fun h ↦
    h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm
  tfae_have 2 → 1 := fun h ↦
    h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM)
  tfae_have 2 ↔ 3 :=
    (hasNabla2Omega_iff_of_comp_exp (fun _ ht ↦ phiAssocWeight_of_nonneg M ht)).symm
  tfae_have 2 ↔ 4 := (hasNabla2OmegaAdd_iff_of_comp_exp (fun _ ht ↦ phiAssocWeight_of_nonneg M ht)
    (fun _ hs hs1 ↦ assocWeight_eq_zero_of_le_one hM.1 hs hs1)
    (fun _ hs ↦ assocWeight_nonneg_of_nonneg hM hs) (phiAssocWeight_monotoneOn hM)
    (fun t _ ↦ phiAssocWeight_nonneg hM t) (phiAssocWeight_tendsto_atTop hM)).symm
  tfae_have 4 → 5 := fun h ↦ by
    obtain ⟨C, hC1, ℓ, hℓ, hle⟩ := hasNabla2OmegaAdd_iff.mp h
    exact hasNabla2Seq_iff.mpr ⟨Real.exp (2 * ℓ * C), Real.one_le_exp (by positivity), ℓ, hℓ,
      (hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp hM hℓ (zero_le_one.trans hC1)).mp hle⟩
  tfae_have 5 → 4 := fun h ↦ by
    obtain ⟨A, hA1, ℓ, hℓ, hle⟩ := hasNabla2Seq_iff.mp h
    let C : ℝ := max (Real.log A / (2 * ℓ)) 1; have hC1 : 1 ≤ C := le_max_right _ _
    have hA_le : A ≤ Real.exp (2 * ℓ * C) := by
      have h1 : Real.log A ≤ 2 * ℓ * C := by
        have h := mul_le_mul_of_nonneg_left (le_max_left (Real.log A / (2 * ℓ)) 1)
          (by linarith : (0 : ℝ) ≤ 2 * ℓ)
        rwa [mul_div_cancel₀ _ (by linarith : 2 * ℓ ≠ 0)] at h
      simpa [Real.exp_log (zero_lt_one.trans_le hA1)] using Real.exp_le_exp.mpr h1
    refine hasNabla2OmegaAdd_iff.mpr ⟨C, hC1, ℓ, hℓ,
      (hasNabla2OmegaAdd_iff_hasNabla2Seq_same_exp hM hℓ (zero_le_one.trans hC1)).mpr fun j ↦
        (hle j).trans (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (hM.pos j).le _))⟩
  tfae_finish

private lemma sq_add_le_mul_double {M : ℕ → ℝ} (hM : IsWeightSeq M) (i j : ℕ) :
    (M (i + j)) ^ 2 ≤ M (2 * i) * M (2 * j) := by
  have hstep : ∀ u d : ℕ, (M (u + d)) ^ 2 ≤ M u * M (u + 2 * d) := fun u d ↦ by
    induction d with
    | zero => rw [add_zero, mul_zero, add_zero, sq]
    | succ m ih =>
      have h1 : M (u + (m + 1)) = M (u + m) * weightQuot M (u + m + 1) := by
        rw [← add_assoc, weightQuot_succ, mul_div_cancel₀ _ (hM.ne_zero _)]
      have h2 : M (u + 2 * (m + 1)) =
          M (u + 2 * m) * weightQuot M (u + 2 * m + 1) * weightQuot M (u + 2 * m + 2) := by
        rw [show u + 2 * (m + 1) = (u + 2 * m + 1) + 1 by omega, weightQuot_succ,
          mul_div_cancel₀ _ (hM.ne_zero _), weightQuot_succ, mul_div_cancel₀ _ (hM.ne_zero _)]
      rw [h1, h2, mul_pow, sq (weightQuot M (u + m + 1))]
      calc (M (u + m)) ^ 2 * (weightQuot M (u + m + 1) * weightQuot M (u + m + 1))
          ≤ (M u * M (u + 2 * m)) * (weightQuot M (u + 2 * m + 1) * weightQuot M (u + 2 * m + 2)) :=
            mul_le_mul ih (mul_le_mul (hM.weightQuot_mono (by omega) (by omega))
              (hM.weightQuot_mono (by omega) (by omega)) (hM.weightQuot_pos _).le
              (hM.weightQuot_pos _).le) (mul_nonneg (hM.weightQuot_pos _).le
              (hM.weightQuot_pos _).le) (mul_nonneg (hM.pos _).le (hM.pos _).le)
        _ = _ := by ring
  rcases le_total i j with hij | hji
  · simpa [show 2 * i + (j - i) = i + j by omega, show 2 * i + 2 * (j - i) = 2 * j by omega]
      using hstep (2 * i) (j - i)
  · have h := hstep (2 * j) (i - j)
    rwa [show 2 * j + (i - j) = i + j by omega, show 2 * j + 2 * (i - j) = 2 * i by omega,
      mul_comm (M (2 * j))] at h

/-- **`Example \ref{mgstrongerrem}` (`\eqref{diagmg}`)**: for `IsLCWeight M`, moderate growth is
equivalent to `∃ B ≥ 1, ∀ j, M (2 * j) ≤ B ^ j * (M j) ^ 2`. -/
theorem hasModerateGrowth_iff_diag {M : ℕ → ℝ} (hM : IsLCWeight M) :
    HasModerateGrowth M ↔ ∃ B ≥ (1 : ℝ), ∀ j : ℕ, M (2 * j) ≤ B ^ j * (M j) ^ 2 := by
  rw [hasModerateGrowth_iff]
  constructor
  · rintro ⟨H, hH1, hH⟩; refine ⟨H ^ 2, one_le_pow₀ hH1, fun j ↦ ?_⟩
    calc M (2 * j) = M (j + j) := by rw [two_mul]
      _ ≤ H ^ (j + j) * M j * M j := hH j j
      _ = (H ^ 2) ^ j * (M j) ^ 2 := by rw [← two_mul, pow_mul, sq]; ring
  · rintro ⟨B, hB1, hB⟩; refine ⟨B, hB1, fun j k ↦ ?_⟩
    have hsq : (M (j + k)) ^ 2 ≤ (B ^ (j + k) * M j * M k) ^ 2 := calc
      (M (j + k)) ^ 2 ≤ M (2 * j) * M (2 * k) := sq_add_le_mul_double hM.1 j k
      _ ≤ (B ^ j * (M j) ^ 2) * (B ^ k * (M k) ^ 2) :=
          mul_le_mul (hB j) (hB k) (hM.pos _).le (by positivity)
      _ = B ^ (j + k) * (M j * M k) ^ 2 := by rw [pow_add]; ring
      _ ≤ (B ^ (j + k)) ^ 2 * (M j * M k) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [one_le_pow₀ hB1 (n := j + k)]) (sq_nonneg _)
      _ = _ := by ring
    nlinarith [hM.pos (j + k),
      mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hB1) (j + k)) (hM.pos j).le)
        (hM.pos k).le]

/-- **`Example \ref{mgstrongerrem}` `(i)`**: moderate growth implies `\eqref{Delta2complementary3}`
for any `IsLCWeight` sequence. -/
theorem HasModerateGrowth.hasNabla2Seq {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hmg : HasModerateGrowth M) : HasNabla2Seq M := by
  obtain ⟨B, hB1, hB⟩ := (hasModerateGrowth_iff_diag hM).mp hmg
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (((isProperWeight_iff M).mp hM.2).eventually_ge_atTop B)
  refine hasNabla2Seq_iff.mpr ⟨B ^ J, one_le_pow₀ hB1, 2, one_lt_two, fun j ↦ ?_⟩
  rw [show (M j) ^ (2 * (2 : ℝ)) = (M j) ^ 2 * (M j) ^ 2 by
    rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  rcases le_or_gt J j with hJj | hJj
  · have hBj : B ^ j ≤ M j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [hM.zero_eq]
      · have hr := Real.rpow_le_rpow (zero_le_one.trans hB1) (hJ j hJj) (Nat.cast_nonneg j)
        rwa [← Real.rpow_mul (hM.pos j).le, inv_mul_cancel₀ (Nat.cast_pos.mpr hj_pos).ne',
          Real.rpow_one, Real.rpow_natCast] at hr
    calc M (2 * j) ≤ B ^ j * (M j) ^ 2 := hB j
      _ ≤ (M j) ^ 2 * (M j) ^ 2 :=
          mul_le_mul_of_nonneg_right (hBj.trans (by nlinarith [hM.one_le j])) (sq_nonneg _)
      _ ≤ B ^ J * ((M j) ^ 2 * (M j) ^ 2) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB1)
  · calc M (2 * j) ≤ B ^ j * (M j) ^ 2 := hB j
      _ ≤ B ^ J * (M j) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hJj.le) (sq_nonneg _)
      _ ≤ B ^ J * ((M j) ^ 2 * (M j) ^ 2) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hM.one_le j))) (by positivity)

/-- **`Example \ref{mgstrongerrem}` `(i)`**: Gevrey sequences satisfy
`\eqref{Delta2complementary3}`. -/
theorem hasNabla2Seq_gevreySeq {s : ℝ} (hs : 0 < s) : HasNabla2Seq (gevreySeq s) :=
  HasModerateGrowth.hasNabla2Seq (isLCWeight_gevreySeq hs) (hasModerateGrowth_gevreySeq hs.le)

/-- **`Example \ref{mgstrongerrem}` `(i)`**: `assocNFunction (gevreySeq s)` (`s > 0`) satisfies
$\nabla_2$. -/
theorem satisfiesNabla2Cond_assocNFunction_gevreySeq {s : ℝ} (hs : 0 < s) :
    SatisfiesNabla2Cond (assocNFunction (gevreySeq s)) :=
  ((nabla2_charact_tfae (isLCWeight_gevreySeq hs)).out 5 1).mp (hasNabla2Seq_gevreySeq hs)

/-- **`Example \ref{mgstrongerrem}` `(ii)`**: for `q > 1` and `n > 1`, `qPowSeq q n` satisfies
`\eqref{Delta2complementary3}` (with `A = 1` and `ℓ = 2 ^ (n - 1)`). -/
theorem hasNabla2Seq_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) : HasNabla2Seq (qPowSeq q n) := by
  refine hasNabla2Seq_iff.mpr
    ⟨1, le_rfl, (2 : ℝ) ^ (n - 1), Real.one_lt_rpow one_lt_two (sub_pos.mpr hn), fun j ↦ ?_⟩
  rw [one_mul, qPowSeq_apply, qPowSeq_apply, ← Real.rpow_mul (zero_lt_one.trans hq).le]
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (Nat.cast_nonneg j),
    show (j : ℝ) ^ n * (2 * (2 : ℝ) ^ (n - 1)) = (2 : ℝ) ^ n * (j : ℝ) ^ n by
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add zero_lt_two]; ring_nf
      rw [h2, mul_comm]]

/-- **`Example \ref{mgstrongerrem}` `(ii)`**: for `q > 1` and `n > 1`,
`assocNFunction (qPowSeq q n)` satisfies $\nabla_2$. -/
theorem satisfiesNabla2Cond_assocNFunction_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    SatisfiesNabla2Cond (assocNFunction (qPowSeq q n)) :=
  ((nabla2_charact_tfae (isLCWeight_qPowSeq hq hn)).out 5 1).mp (hasNabla2Seq_qPowSeq hq hn)

/-- **`Example \ref{mgstrongerrem}` `(ii)`**: for `q > 1` and `n > 1`, `qPowSeq q n` does not have
moderate growth (showing that `\eqref{Delta2complementary3}` is strictly weaker than `(mg)`). -/
theorem not_hasModerateGrowth_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    ¬ HasModerateGrowth (qPowSeq q n) := by
  intro hmg; obtain ⟨B, hB1, hB⟩ := (hasModerateGrowth_iff_diag (isLCWeight_qPowSeq hq hn)).mp hmg
  have hq0 : 0 < q := zero_lt_one.trans hq; have hlogq : 0 < Real.log q := Real.log_pos hq
  have h2n : 2 < (2 : ℝ) ^ n := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hn
  have hc_pos : 0 < ((2 : ℝ) ^ n - 2) * Real.log q := mul_pos (sub_pos.mpr h2n) hlogq
  obtain ⟨j, hj1, hj2⟩ := ((((tendsto_rpow_atTop (sub_pos.mpr hn)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (Real.log B / (((2 : ℝ) ^ n - 2) *
      Real.log q))).and (eventually_ge_atTop 1)).exists
  dsimp only [Function.comp_def] at hj1; have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj2
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hq0 _) (by simpa [qPowSeq_apply] using hB j)
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hB1) j).ne'
    (pow_pos (Real.rpow_pos_of_pos hq0 _) 2).ne', Real.log_pow, Real.log_pow,
    Real.log_rpow hq0, Real.log_rpow hq0, Real.mul_rpow zero_le_two hj_pos.le] at h1
  have hmul := mul_lt_mul_of_pos_left (show Real.log B < ((2 : ℝ) ^ n - 2) * Real.log q *
    (j : ℝ) ^ (n - 1) by linarith [(div_lt_iff₀ hc_pos).mp hj1]) hj_pos
  have hj_pow : (j : ℝ) * (j : ℝ) ^ (n - 1) = (j : ℝ) ^ n := by
    nth_rw 1 [← Real.rpow_one (j : ℝ)]; rw [← Real.rpow_add hj_pos]; ring_nf
  rw [show (j : ℝ) * (((2 : ℝ) ^ n - 2) * Real.log q * (j : ℝ) ^ (n - 1)) =
    ((2 : ℝ) ^ n - 2) * (j : ℝ) ^ n * Real.log q by
      calc _ = ((2 : ℝ) ^ n - 2) * ((j : ℝ) * (j : ℝ) ^ (n - 1)) * Real.log q := by ring
        _ = _ := by rw [hj_pow]] at hmul
  norm_num at h1; linarith

/-- **`Corollary \ref{nabla2charactcor0}`**: if `assocNFunction M` and `assocNFunction L` both
satisfy $\nabla_2$, then so do `assocNFunction (weightMul M L)` and
`assocNFunction (weightConv M L)`. -/
theorem satisfiesNabla2Cond_weightMul_and_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) (hNM : SatisfiesNabla2Cond (assocNFunction M))
    (hNL : SatisfiesNabla2Cond (assocNFunction L)) :
    SatisfiesNabla2Cond (assocNFunction (weightMul M L)) ∧
      SatisfiesNabla2Cond (assocNFunction (weightConv M L)) := by
  constructor
  · obtain ⟨AM, hAM1, ℓM, hℓM, hseqM⟩ :=
      hasNabla2Seq_iff.mp (((nabla2_charact_tfae hM).out 1 5).mp hNM)
    obtain ⟨AL, hAL1, ℓL, hℓL, hseqL⟩ :=
      hasNabla2Seq_iff.mp (((nabla2_charact_tfae hL).out 1 5).mp hNL)
    let ℓ : ℝ := max ℓM ℓL; have hℓ : 1 < ℓ := lt_of_lt_of_le hℓM (le_max_left _ _)
    refine ((nabla2_charact_tfae (isLCWeight_weightMul hM hL)).out 5 1).mp
      (hasNabla2Seq_iff.mpr ⟨AM * AL, one_le_mul_of_one_le_of_one_le hAM1 hAL1, ℓ, hℓ, fun j ↦ ?_⟩)
    simp only [weightMul_apply, Real.mul_rpow (hM.pos j).le (hL.pos j).le]
    have h1 : M (2 * j) ≤ AM * (M j) ^ (2 * ℓ) := (hseqM j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hM.one_le j) (by linarith [le_max_left ℓM ℓL]))
      (zero_le_one.trans hAM1))
    have h2 : L (2 * j) ≤ AL * (L j) ^ (2 * ℓ) := (hseqL j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hL.one_le j) (by linarith [le_max_right ℓM ℓL]))
      (zero_le_one.trans hAL1))
    calc M (2 * j) * L (2 * j) ≤ (AM * (M j) ^ (2 * ℓ)) * (AL * (L j) ^ (2 * ℓ)) :=
          mul_le_mul h1 h2 (hL.pos _).le (mul_nonneg (zero_le_one.trans hAM1)
            (Real.rpow_nonneg (hM.pos j).le _))
      _ = AM * AL * ((M j) ^ (2 * ℓ) * (L j) ^ (2 * ℓ)) := by ring
  · obtain ⟨CM, hCM1, ℓM, hℓM, hωM⟩ :=
      hasNabla2OmegaAdd_iff.mp (((nabla2_charact_tfae hM).out 1 4).mp hNM)
    obtain ⟨CL, hCL1, ℓL, hℓL, hωL⟩ :=
      hasNabla2OmegaAdd_iff.mp (((nabla2_charact_tfae hL).out 1 4).mp hNL)
    let ℓ : ℝ := max ℓM ℓL; have hℓ : 1 < ℓ := lt_of_lt_of_le hℓM (le_max_left _ _)
    have hM' := hasNabla2OmegaAdd_mono_exp hM hℓM (le_max_left ℓM ℓL) (zero_le_one.trans hCM1) hωM
    have hL' := hasNabla2OmegaAdd_mono_exp hL hℓL (le_max_right ℓM ℓL) (zero_le_one.trans hCL1) hωL
    refine ((nabla2_charact_tfae (isLCWeight_weightConv hM hL)).out 4 1).mp
      (hasNabla2OmegaAdd_iff.mpr ⟨CM + CL, by linarith, ℓ, hℓ, fun s hs ↦ ?_⟩)
    rw [assocWeight_weightConv hM hL hs, assocWeight_weightConv hM hL (Real.rpow_nonneg hs ℓ)]
    linarith [hM' s hs, hL' s hs]

/-- Equivalence `SatisfiesDelta2Cond (phiComplement M) ↔ SatisfiesNabla2Cond (phiAssocWeight M)`
for any `IsLCWeight` sequence `M`. -/
theorem satisfiesDelta2Cond_phiComplement_iff_nabla2 {M : ℕ → ℝ} (hM : IsLCWeight M) :
    SatisfiesDelta2Cond (phiComplement M) ↔ SatisfiesNabla2Cond (phiAssocWeight M) := by
  have hFM := assocNFunction_isNFunction hM; have heq := (phiComplement_nComplement_bounds hM).2.2
  exact ⟨fun h ↦ ((nabla2_charact_tfae hM).out 1 2).mp
      ((IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2 hFM).mp (h.of_orliczEquiv heq)),
    fun h ↦ ((IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2 hFM).mpr
      (((nabla2_charact_tfae hM).out 2 1).mp h)).of_orliczEquiv heq.symm⟩

private lemma hasNabla2Omega_weightFromN_iff {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasNabla2Omega (weightFromN G) ↔ SatisfiesNabla2Cond G :=
  hasNabla2Omega_iff_of_comp_exp (fun _ ht ↦ (weightFromN_exp_of_nonneg hG.map_zero ht).symm)

private lemma hasNabla2OmegaAdd_weightFromN_iff {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasNabla2OmegaAdd (weightFromN G) ↔ SatisfiesNabla2Cond G :=
  hasNabla2OmegaAdd_iff_of_comp_exp (fun _ ht ↦ (weightFromN_exp_of_nonneg hG.map_zero ht).symm)
    (fun _ _ hs1 ↦ weightFromN_of_le_one G hs1)
    (fun _ hs ↦ (IsNFunction.isWeightFunW0_weightFromN hG).1.nonneg hs)
    hG.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hG.nonneg t) hG.tendsto_atTop

/-- Equivalence of `HasNabla2Omega` between `weightFromN G` and
`assocWeight (assocWeightSeq G)` for any $N$-function `G`. -/
theorem hasNabla2Omega_weightFromN_iff_assocWeight {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasNabla2Omega (weightFromN G) ↔ HasNabla2Omega (assocWeight (assocWeightSeq G)) := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG; have hFM := assocNFunction_isNFunction hMG
  have heq := (assocNFunction_assocWeightSeq_equiv hG).2.2.1
  have h13 := (nabla2_charact_tfae hMG).out 1 3; rw [hasNabla2Omega_weightFromN_iff hG, ← h13]
  exact ⟨fun h ↦ h.of_orliczEquivC hG.strictMonoOn_Ici.monotoneOn hFM.strictMonoOn_Ici.monotoneOn
      (fun t _ ↦ hFM.nonneg t) heq,
    fun h ↦ h.of_orliczEquivC hFM.strictMonoOn_Ici.monotoneOn hG.strictMonoOn_Ici.monotoneOn
      (fun t _ ↦ hG.nonneg t) heq.symm⟩

/-- Equivalence of `HasNabla2OmegaAdd` between `weightFromN G` and
`assocWeight (assocWeightSeq G)` for any $N$-function `G`. -/
theorem hasNabla2OmegaAdd_weightFromN_iff_assocWeight {G : ℝ → ℝ} (hG : IsNFunction G) :
    HasNabla2OmegaAdd (weightFromN G) ↔ HasNabla2OmegaAdd (assocWeight (assocWeightSeq G)) := by
  rw [hasNabla2OmegaAdd_weightFromN_iff hG, ← hasNabla2Omega_weightFromN_iff hG,
    hasNabla2Omega_weightFromN_iff_assocWeight hG]
  exact (nabla2_charact_tfae (IsNFunction.isLCWeight_assocWeightSeq hG)).out 3 4

/-- **`Corollary \ref{nabla2charactcor}`**: seven-way characterization of the $\nabla_2$-condition
for an $N$-function `G` via `assocWeightSeq G`, `weightFromN G`, `phiFromN tseq`, and the
complementary $\Delta_2$-equivalences for `nComplement G`,
`nComplement (assocNFunction (assocWeightSeq G))`, and `phiComplement (assocWeightSeq G)`. -/
theorem nabla2_assocWeightSeq_tfae {G : ℝ → ℝ} (hG : IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j : ℕ, IsWeightFromNMaxPoint G j (tseq j)) :
    [SatisfiesNabla2Cond G,
      SatisfiesNabla2Cond (assocNFunction (assocWeightSeq G)),
      SatisfiesNabla2Cond (phiAssocWeight (assocWeightSeq G)),
      SatisfiesNabla2Cond (phiFromN tseq),
      HasNabla2Omega (weightFromN G),
      HasNabla2OmegaAdd (weightFromN G),
      HasNabla2Seq (assocWeightSeq G)].TFAE ∧
      (SatisfiesNabla2Cond G ↔ SatisfiesDelta2Cond (nComplement G)) ∧
      (SatisfiesNabla2Cond (assocNFunction (assocWeightSeq G)) ↔
        SatisfiesDelta2Cond (nComplement (assocNFunction (assocWeightSeq G)))) ∧
      (SatisfiesNabla2Cond (phiAssocWeight (assocWeightSeq G)) ↔
        SatisfiesDelta2Cond (phiComplement (assocWeightSeq G))) := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG; have hFM := assocNFunction_isNFunction hMG
  have hchain := phiFromN_equiv_chain hG
    (IsNFunction.le_one_of_isWeightFromNMaxPoint_zero hG (ht 0)) (fun j _ ↦ ht j)
  have hbase := nabla2_charact_tfae hMG
  have hphi_nn : ∀ t ≥ (0 : ℝ), 0 ≤ phiFromN tseq t := fun t ht0 ↦ by
    rw [phiFromN_of_nonneg tseq ht0]
    exact intervalIntegral.integral_nonneg ht0 fun _ _ ↦ Nat.cast_nonneg _
  have hphi_mono : MonotoneOn (phiFromN tseq) (Ici 0) := fun a ha b hb hab ↦ by
    rw [phiFromN_of_nonneg tseq ha, phiFromN_of_nonneg tseq hb]
    have hq_mono : Monotone (fun u : ℝ ↦ (countingFromN tseq (Real.exp u) : ℝ)) := fun x y hxy ↦ by
      dsimp only; exact_mod_cast (Nat.eq_zero_or_pos (countingFromN tseq (Real.exp x))).elim
        (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦
        (le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp y) hpos).mpr
          (((le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp x) hpos).mp le_rfl).trans
            (Real.exp_le_exp.mpr hxy))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := 0) (b := a) (c := b) ((hq_mono.monotoneOn _).intervalIntegrable)
      ((hq_mono.monotoneOn _).intervalIntegrable)
    have hnn : 0 ≤ ∫ u in a..b, (countingFromN tseq (Real.exp u) : ℝ) :=
      intervalIntegral.integral_nonneg hab fun u _ ↦ Nat.cast_nonneg _
    linarith
  refine ⟨?_, (IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2 hG).symm,
    (IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2 hFM).symm,
    (satisfiesDelta2Cond_phiComplement_iff_nabla2 hMG).symm⟩
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h.of_orliczEquivC hG.strictMonoOn_Ici.monotoneOn
      hFM.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hFM.nonneg t) hchain.1,
    fun h ↦ h.of_orliczEquivC hFM.strictMonoOn_Ici.monotoneOn
      hG.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hG.nonneg t) hchain.1.symm⟩
  tfae_have 2 ↔ 3 := hbase.out 1 2
  tfae_have 3 ↔ 4 := ⟨fun h ↦ h.of_orliczEquivC (phiAssocWeight_monotoneOn hMG) hphi_mono hphi_nn
      hchain.2.2.1,
    fun h ↦ h.of_orliczEquivC hphi_mono (phiAssocWeight_monotoneOn hMG)
      (fun t _ ↦ phiAssocWeight_nonneg hMG t) hchain.2.2.1.symm⟩
  tfae_have 1 ↔ 5 := (hasNabla2Omega_weightFromN_iff hG).symm
  tfae_have 1 ↔ 6 := (hasNabla2OmegaAdd_weightFromN_iff hG).symm
  tfae_have 5 ↔ 7 := (hasNabla2Omega_weightFromN_iff_assocWeight hG).trans (hbase.out 3 5)
  tfae_finish

end Nabla2WeightSeq

end
end Papers.arxiv_2301_11594
