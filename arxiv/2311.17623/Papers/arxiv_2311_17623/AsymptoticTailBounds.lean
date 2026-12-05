module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ExponentialBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Asymptotic Supremal Tail Bounds and Tightness for Convex M-Estimators

This module formalizes Section 5 Corollary 4 (`\label{atb}`, `(1)`–`(3)`) and the tightness
Remark of Ferger (`arXiv:2311.17623v1`) in full `EReal` generality
`δ : ℝ → [-∞, ∞]` (covering Smirnov Types 1, 2, 3, and 4) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_17623.limsup_sup_tail_bound_of_scaled_rightDeriv`: Corollary 4(1)
  upper-tail `limsup` bound for `a_n sup_{k ≥ n} (m̂_k - m)`.
* `Papers.arxiv_2311_17623.limsup_inf_tail_bound_of_scaled_rightDeriv`: Corollary 4(2)
  lower-tail `limsup` bound for `a_n inf_{k ≥ n} (m̂_k - m)`.
* `Papers.arxiv_2311_17623.limsup_sup_abs_tail_bound_of_scaled_rightDeriv`: Corollary 4(3)
  two-sided `limsup` bound for `a_n sup_{k ≥ n} |m̂_k - m|`.
* `Papers.arxiv_2311_17623.tight_sup_abs_of_tendsto_atTop`,
  `Papers.arxiv_2311_17623.tight_sup_and_inf_of_tendsto_atTop`: Remark `\label{conj}` two-sided
  tightness for `a_n sup |m̂_k - m|`, `a_n sup (m̂_k - m)`, and `a_n inf (m̂_k - m)` as `x → ∞`.

## Source correspondence

* `supremal.tex`, Section 5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Asymptotic supremal tail bounds (`Corollary 4`, and `Remark \label{conj}`) -/

section AsymptoticTailBounds

private lemma limsup_le_of_eventually_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hu_le : ∀ n, u n ≤ 1)
    (huv : ∀ᶠ n in atTop, u n ≤ v n) (hv : Tendsto v atTop (𝓝 L)) :
    limsup u atTop ≤ L := by
  have hb_above : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hu_le n⟩⟩
  have hb_below : IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun a ha ↦ by
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ha
      exact (hu_nn n₀).trans (hn₀ n₀ le_rfl)⟩
  have h1 : limsup u atTop ≤ limsup v atTop :=
    limsup_le_limsup huv hb_below hv.isBoundedUnder_le
  rwa [hv.limsup_eq] at h1

private lemma limsup_probReal_le_of_eventually_le_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {v : ℕ → ℝ} {L : ℝ}
    (huv : ∀ᶠ n in atTop, P.real (E n) ≤ v n) (hv : Tendsto v atTop (𝓝 L)) :
    limsup (fun n : ℕ ↦ P.real (E n)) atTop ≤ L :=
  limsup_le_of_eventually_le_tendsto (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))) huv hv

private lemma limsup_probReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} :
    limsup (fun n : ℕ ↦ P.real (E n)) atTop ≤ 1 :=
  limsup_probReal_le_of_eventually_le_tendsto
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P)))
    tendsto_const_nhds

private lemma tendsto_width_nhdsGT_zero_atb {a b : ℝ → ℝ} {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus)) :
    Tendsto (fun x ↦ max (b x - a x) (b (-x) - a (-x))) (𝓝[>] 0)
      (𝓝 (max (b_plus - a_plus) (b_minus - a_minus))) := by
  have hneg0 : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg0, eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_zero.mpr hx⟩
  exact (hb_plus.sub ha_plus).max ((hb_minus.comp hneg).sub (ha_minus.comp hneg))

private lemma tendsto_sq_atTop_of_tendsto_ereal_top_or_bot {u : ℕ → ℝ} {L : EReal}
    (hL : L = ⊤ ∨ L = ⊥) (hu : Tendsto (fun n : ℕ ↦ (u n : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (u n) ^ 2) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hB2 : M ≤ B ^ 2 := by
    have h1 : B ≤ B ^ 2 := le_self_pow₀ (le_max_right M 1) (by norm_num)
    exact (le_max_left M 1).trans h1
  rcases hL with rfl | rfl
  · have hev := (EReal.tendsto_nhds_top_iff_real.mp hu) B
    refine hev.mono fun n hn ↦ ?_
    have hBu : B < u n := EReal.coe_lt_coe_iff.mp hn
    exact hB2.trans (pow_le_pow_left₀ hB_pos.le hBu.le 2)
  · have hev := (EReal.tendsto_nhds_bot_iff_real.mp hu) (-B)
    refine hev.mono fun n hn ↦ ?_
    have huB : u n < -B := EReal.coe_lt_coe_iff.mp hn
    have hB_abs : B < -u n := by linarith
    have hsq : B ^ 2 ≤ (-u n) ^ 2 := pow_le_pow_left₀ hB_pos.le hB_abs.le 2
    rw [neg_sq] at hsq
    exact hB2.trans hsq

private lemma tendsto_exp_neg_div_sq_zero {w s : ℕ → ℝ} {L_w : ℝ}
    (hw_pos : ∀ n, 0 < w n) (hw_lim : Tendsto w atTop (𝓝 L_w))
    (hs_top : Tendsto (fun n : ℕ ↦ (s n) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.exp (-2 * (w n) ^ (-2 : ℝ) * (s n) ^ 2)) atTop (𝓝 0) := by
  set B : ℝ := max (L_w + 1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hB_gt : L_w < B := lt_of_lt_of_le (lt_add_one L_w) (le_max_left _ 1)
  have hev_w : ∀ᶠ n in atTop, w n ≤ B := hw_lim.eventually (eventually_le_nhds hB_gt)
  have hc_pos : 0 < 2 * B ^ (-2 : ℝ) := by positivity
  have harg_bot : Tendsto (fun n : ℕ ↦ -2 * (w n) ^ (-2 : ℝ) * (s n) ^ 2) atTop atBot := by
    have hlow : Tendsto (fun n : ℕ ↦ -(2 * B ^ (-2 : ℝ) * (s n) ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos hs_top)
    refine tendsto_atBot_mono' atTop ?_ hlow
    refine hev_w.mono fun n hn ↦ ?_
    have hinv : B ^ (-2 : ℝ) ≤ (w n) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (hw_pos n) hn (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg (s n))
    linarith
  exact Real.tendsto_exp_atBot.comp harg_bot

private lemma tendsto_exp_neg_div_sq_zero_of_width_zero {w s : ℕ → ℝ} {c : ℝ}
    (hw_pos : ∀ n, 0 < w n) (hw_zero : Tendsto w atTop (𝓝 0))
    (hc : c ≠ 0) (hs_lim : Tendsto s atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-2 * (w n) ^ (-2 : ℝ) * (s n) ^ 2)) atTop (𝓝 0) := by
  have hw2_nhdsGT : Tendsto (fun n : ℕ ↦ (w n) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(zero_pow (by norm_num : 2 ≠ 0) : (0 : ℝ) ^ 2 = 0) ▸ hw_zero.pow 2,
        Eventually.of_forall fun n ↦ sq_pos_of_pos (hw_pos n)⟩
  have hinv_top : Tendsto (fun n : ℕ ↦ (w n) ^ (-2 : ℝ)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hw2_nhdsGT).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_two, ← Real.rpow_neg (hw_pos n).le 2]
  have hmul_top : Tendsto (fun n : ℕ ↦ (w n) ^ (-2 : ℝ) * (s n) ^ 2) atTop atTop :=
    hinv_top.atTop_mul_pos (sq_pos_of_ne_zero hc) (hs_lim.pow 2)
  have harg_bot : Tendsto (fun n : ℕ ↦ -2 * (w n) ^ (-2 : ℝ) * (s n) ^ 2) atTop atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hmul_top)
    exact h1.congr fun n ↦ by dsimp only [Function.comp_def]; ring
  exact Real.tendsto_exp_atBot.comp harg_bot

/-- **Corollary 4(1)** (Ferger `arXiv:2311.17623v1`): asymptotic upper-tail bound
for `a_n sup_{k ≥ n} (m̂_k - m)` under `√n D^+ M(m + x / a_n) → δ(x)` in `[-∞, ∞]` (`EReal`). -/
theorem limsup_sup_tail_bound_of_scaled_rightDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    {x : ℝ} (hx : 0 < x) :
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)}) atTop ≤
      if δ x = ⊤ ∨ δ x = ⊥ ∨ (β_plus = α_plus ∧ δ x ≠ 0) then 0
      else if β_plus = α_plus then 1
      else Real.exp (-2 * (β_plus - α_plus) ^ (-2 : ℝ) * (δ x).toReal ^ 2) := by
  let y : ℕ → ℝ := fun n ↦ x / a_seq n
  have hy_pos : ∀ n, 0 < y n := fun n ↦ div_pos hx (ha_pos n)
  have hy_nhdsGT : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ha_top, Eventually.of_forall hy_pos⟩
  have hba_tend : Tendsto (fun n ↦ b (y n) - a (y n)) atTop (𝓝 (β_plus - α_plus)) :=
    (hb_plus.sub ha_plus).comp hy_nhdsGT
  have hba_pos_ev : ∀ n, 0 < b (y n) - a (y n) := fun n ↦ sub_pos.mpr (hbdd (y n) (hy_pos n).ne').1
  have htail_ev : ∀ᶠ n in atTop,
      P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)} ≤
        Real.exp (-2 * (b (y n) - a (y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hev : {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)} =
        {ω | ∃ k ≥ n, y n < smallestConvexMEstimator h t₀ X k ω - m} := by
      ext ω; simp only [mem_ofPred_eq, y, div_lt_iff₀' (ha_pos n)]
    rw [hev]
    exact sup_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw hemp
      hbdd hn (hy_pos n)
  split_ifs with hzero hwidth
  · have hlim_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-2 * (b (y n) - a (y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2)) atTop (𝓝 0) := by
      by_cases hinf : δ x = ⊤ ∨ δ x = ⊥
      · have hs_top : Tendsto (fun n : ℕ ↦
            (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2)
            atTop atTop :=
          tendsto_sq_atTop_of_tendsto_ereal_top_or_bot hinf (hδ x)
        exact (tendsto_exp_neg_div_sq_zero hba_pos_ev hba_tend hs_top).congr fun n ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring_nf
      · have hnot_inf : δ x ≠ ⊤ ∧ δ x ≠ ⊥ := by push Not at hinf; exact hinf
        have hw_ne : β_plus = α_plus ∧ δ x ≠ 0 := by
          rcases hzero with htop | hbot | hw
          · exact absurd htop hnot_inf.1
          · exact absurd hbot hnot_inf.2
          · exact hw
        have hδ_real : Tendsto (fun n : ℕ ↦
            Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
            atTop (𝓝 (δ x).toReal) :=
          EReal.tendsto_coe.mp ((EReal.coe_toReal hnot_inf.1 hnot_inf.2).symm ▸ hδ x)
        have htoReal_ne : (δ x).toReal ≠ 0 := fun h0 ↦ by
          rcases EReal.toReal_eq_zero_iff.mp h0 with h | h | h
          · exact hw_ne.2 h
          · exact hnot_inf.1 h
          · exact hnot_inf.2 h
        have hba_zero : Tendsto (fun n ↦ b (y n) - a (y n)) atTop (𝓝 0) := by
          rwa [hw_ne.1, sub_self] at hba_tend
        exact (tendsto_exp_neg_div_sq_zero_of_width_zero hba_pos_ev hba_zero htoReal_ne
          hδ_real).congr fun n ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring_nf
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs
  · exact limsup_probReal_le_one
  · have hinf : δ x ≠ ⊤ ∧ δ x ≠ ⊥ :=
      ⟨fun h ↦ hzero (Or.inl h), fun h ↦ hzero (Or.inr (Or.inl h))⟩
    have hδ_real : Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n))
        atTop (𝓝 (δ x).toReal) :=
      EReal.tendsto_coe.mp ((EReal.coe_toReal hinf.1 hinf.2).symm ▸ hδ x)
    have hba_nn : 0 ≤ β_plus - α_plus :=
      ge_of_tendsto' hba_tend fun n ↦ (hba_pos_ev n).le
    have hpos : 0 < β_plus - α_plus :=
      lt_of_le_of_ne hba_nn (sub_ne_zero.mpr hwidth).symm
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-2 * (b (y n) - a (y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2)) atTop
        (𝓝 (Real.exp (-2 * (β_plus - α_plus) ^ (-2 : ℝ) * (δ x).toReal ^ 2))) := by
      have hsq : Tendsto (fun n : ℕ ↦
          (n : ℝ) * (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2)
          atTop (𝓝 ((δ x).toReal ^ 2)) := by
        have heq : (fun n : ℕ ↦ (n : ℝ) * (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ 2) =
            fun n : ℕ ↦ (Real.sqrt (n : ℝ) *
              rightDeriv (criterionFun Q h t₀) (m + x / a_seq n)) ^ 2 :=
          funext fun n ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [heq]; exact hδ_real.pow 2
      have harg := ((tendsto_const_nhds (x := (-2 : ℝ))).mul
        (hba_tend.rpow_const (p := (-2 : ℝ)) (Or.inl hpos.ne'))).mul hsq
      exact (Real.continuous_exp.continuousAt.tendsto.comp harg).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [← mul_assoc]
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs

/-- **Corollary 4(2)** (Ferger `arXiv:2311.17623v1`): asymptotic lower-tail bound
for `a_n inf_{k ≥ n} (m̂_k - m)` under `√n D^+ M(m + x / a_n) → δ(x)` in `[-∞, ∞]` (`EReal`). -/
theorem limsup_inf_tail_bound_of_scaled_rightDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_minus β_minus : ℝ}
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    {x : ℝ} (hx : x < 0) :
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x}) atTop ≤
      if δ x = ⊤ ∨ δ x = ⊥ ∨ (β_minus = α_minus ∧ δ x ≠ 0) then 0
      else if β_minus = α_minus then 1
      else Real.exp (-2 * (β_minus - α_minus) ^ (-2 : ℝ) * (δ x).toReal ^ 2) := by
  let y : ℕ → ℝ := fun n ↦ (-x) / a_seq n
  have hy_pos : ∀ n, 0 < y n := fun n ↦ div_pos (neg_pos.mpr hx) (ha_pos n)
  have hneg_y : ∀ n, -y n = x / a_seq n := fun n ↦ by dsimp [y]; ring
  have hneg_y_tend : Tendsto (fun n ↦ -y n) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ha_top).congr fun n ↦ (hneg_y n).symm
  have hneg_y_nhdsLT : Tendsto (fun n ↦ -y n) atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg_y_tend, Eventually.of_forall fun n ↦ neg_lt_zero.mpr (hy_pos n)⟩
  have hba_tend : Tendsto (fun n ↦ b (-y n) - a (-y n)) atTop (𝓝 (β_minus - α_minus)) :=
    (hb_minus.sub ha_minus).comp hneg_y_nhdsLT
  have hba_pos_ev : ∀ n, 0 < b (-y n) - a (-y n) := fun n ↦
    sub_pos.mpr (hbdd (-y n) (neg_ne_zero.mpr (hy_pos n).ne')).1
  have htail_ev : ∀ᶠ n in atTop,
      P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x} ≤
        Real.exp (-2 * (b (-y n) - a (-y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hev : {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x} =
        {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -y n} := by
      ext ω; simp only [mem_ofPred_eq, y]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [← lt_div_iff₀' (ha_pos n)]; ring_nf
    rw [hev]
    exact inf_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw hemp
      hbdd hn (hy_pos n)
  split_ifs with hzero hwidth
  · have hlim_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-2 * (b (-y n) - a (-y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2)) atTop (𝓝 0) := by
      by_cases hinf : δ x = ⊤ ∨ δ x = ⊥
      · have hδ_eq : (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
            rightDeriv (criterionFun Q h t₀) (m - y n) : ℝ) : EReal)) =
            fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
              rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal) :=
          funext fun n ↦ by rw [← hneg_y n, sub_eq_add_neg]
        have hs_top : Tendsto (fun n : ℕ ↦
            (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2) atTop atTop :=
          tendsto_sq_atTop_of_tendsto_ereal_top_or_bot hinf (hδ_eq ▸ hδ x)
        exact (tendsto_exp_neg_div_sq_zero hba_pos_ev hba_tend hs_top).congr fun n ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring_nf
      · have hnot_inf : δ x ≠ ⊤ ∧ δ x ≠ ⊥ := by push Not at hinf; exact hinf
        have hw_ne : β_minus = α_minus ∧ δ x ≠ 0 := by
          rcases hzero with htop | hbot | hw
          · exact absurd htop hnot_inf.1
          · exact absurd hbot hnot_inf.2
          · exact hw
        have hδ_real : Tendsto (fun n : ℕ ↦
            Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n))
            atTop (𝓝 (δ x).toReal) := by
          have h1 : Tendsto (fun n : ℕ ↦
              Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n))
              atTop (𝓝 (δ x).toReal) :=
            EReal.tendsto_coe.mp ((EReal.coe_toReal hnot_inf.1 hnot_inf.2).symm ▸ hδ x)
          exact h1.congr fun n ↦ by rw [← hneg_y n, sub_eq_add_neg]
        have htoReal_ne : (δ x).toReal ≠ 0 := fun h0 ↦ by
          rcases EReal.toReal_eq_zero_iff.mp h0 with h | h | h
          · exact hw_ne.2 h
          · exact hnot_inf.1 h
          · exact hnot_inf.2 h
        have hba_zero : Tendsto (fun n ↦ b (-y n) - a (-y n)) atTop (𝓝 0) := by
          rwa [hw_ne.1, sub_self] at hba_tend
        exact (tendsto_exp_neg_div_sq_zero_of_width_zero hba_pos_ev hba_zero htoReal_ne
          hδ_real).congr fun n ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring_nf
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs
  · exact limsup_probReal_le_one
  · have hinf : δ x ≠ ⊤ ∧ δ x ≠ ⊥ :=
      ⟨fun h ↦ hzero (Or.inl h), fun h ↦ hzero (Or.inr (Or.inl h))⟩
    have hδ_real : Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n))
        atTop (𝓝 (δ x).toReal) :=
      EReal.tendsto_coe.mp ((EReal.coe_toReal hinf.1 hinf.2).symm ▸ hδ x)
    have hba_nn : 0 ≤ β_minus - α_minus :=
      ge_of_tendsto' hba_tend fun n ↦ (hba_pos_ev n).le
    have hpos : 0 < β_minus - α_minus :=
      lt_of_le_of_ne hba_nn (sub_ne_zero.mpr hwidth).symm
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-2 * (b (-y n) - a (-y n)) ^ (-2 : ℝ) * (n : ℝ) *
          (rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2)) atTop
        (𝓝 (Real.exp (-2 * (β_minus - α_minus) ^ (-2 : ℝ) * (δ x).toReal ^ 2))) := by
      have hsq : Tendsto (fun n : ℕ ↦
          (n : ℝ) * (rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2)
          atTop (𝓝 ((δ x).toReal ^ 2)) := by
        have heq : (fun n : ℕ ↦ (n : ℝ) * (rightDeriv (criterionFun Q h t₀) (m - y n)) ^ 2) =
            fun n : ℕ ↦ (Real.sqrt (n : ℝ) *
              rightDeriv (criterionFun Q h t₀) (m + x / a_seq n)) ^ 2 :=
          funext fun n ↦ by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← hneg_y n, sub_eq_add_neg]
        rw [heq]; exact hδ_real.pow 2
      have harg := ((tendsto_const_nhds (x := (-2 : ℝ))).mul
        (hba_tend.rpow_const (p := (-2 : ℝ)) (Or.inl hpos.ne'))).mul hsq
      exact (Real.continuous_exp.continuousAt.tendsto.comp harg).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [← mul_assoc]
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs

private lemma ereal_coe_neg_tendsto {u : ℕ → ℝ} {L : EReal}
    (hu : Tendsto (fun n : ℕ ↦ (u n : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ((-u n : ℝ) : EReal)) atTop (𝓝 (-L)) := by
  have heq : (fun n : ℕ ↦ ((-u n : ℝ) : EReal)) = fun n : ℕ ↦ -(u n : EReal) :=
    funext fun n ↦ EReal.coe_neg (u n)
  rw [heq]
  exact hu.neg

private lemma min_ereal_coe (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

/-- **Corollary 4(3)** (Ferger `arXiv:2311.17623v1`): asymptotic two-sided tail
bound for `a_n sup_{k ≥ n} |m̂_k - m|` with `δ : ℝ → EReal`. -/
theorem limsup_sup_abs_tail_bound_of_scaled_rightDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    {x : ℝ} (hx : 0 < x) :
    let Δ : EReal := min (δ x) (-δ (-x))
    limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop ≤
      if Δ = ⊤ ∨ Δ = ⊥ ∨ (max (β_plus - α_plus) (β_minus - α_minus) = 0 ∧ Δ ≠ 0) then 0
      else if max (β_plus - α_plus) (β_minus - α_minus) = 0 then 2
      else 2 * Real.exp (-2 * (max (β_plus - α_plus) (β_minus - α_minus)) ^ (-2 : ℝ) *
        Δ.toReal ^ 2) := by
  dsimp only
  let y : ℕ → ℝ := fun n ↦ x / a_seq n
  have hy_pos : ∀ n, 0 < y n := fun n ↦ div_pos hx (ha_pos n)
  have hy_nhdsGT : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ha_top, Eventually.of_forall hy_pos⟩
  set τ : ℝ := max (β_plus - α_plus) (β_minus - α_minus)
  set Δ : EReal := min (δ x) (-δ (-x))
  have hA_tend : Tendsto (fun n ↦ max (b (y n) - a (y n)) (b (-y n) - a (-y n))) atTop (𝓝 τ) :=
    (tendsto_width_nhdsGT_zero_atb ha_plus ha_minus hb_plus hb_minus).comp hy_nhdsGT
  have hA_pos_ev : ∀ n, 0 < max (b (y n) - a (y n)) (b (-y n) - a (-y n)) := fun n ↦
    lt_max_of_lt_left (sub_pos.mpr (hbdd (y n) (hy_pos n).ne').1)
  have hΔ_tend : Tendsto (fun n : ℕ ↦
      ((min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
        (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n))) : ℝ) : EReal))
      atTop (𝓝 Δ) := by
    have heq : (fun n : ℕ ↦
        ((min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
          (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n))) : ℝ) : EReal)) =
        fun n : ℕ ↦ min
          ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal)
          ((-((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀)
            (m + (-x) / a_seq n)) : ℝ) : ℝ) : EReal) := by
      ext n
      rw [min_ereal_coe, show m - y n = m + (-x) / a_seq n by dsimp [y]; ring]
    rw [heq]
    exact (hδ x).min (ereal_coe_neg_tendsto (hδ (-x)))
  have htail_ev : ∀ᶠ n in atTop,
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|} ≤
        2 * Real.exp (-2 * (max (b (y n) - a (y n)) (b (-y n) - a (-y n))) ^ (-2 : ℝ) * (n : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + y n))
            (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hev : {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|} =
        {ω | ∃ k ≥ n, y n < |smallestConvexMEstimator h t₀ X k ω - m|} := by
      ext ω; simp only [mem_ofPred_eq, y, div_lt_iff₀' (ha_pos n)]
    rw [hev]
    exact sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw hemp
      hbdd hn (hy_pos n)
  have hd_prod : ∀ n : ℕ,
      (min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
        (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n)))) ^ 2 =
        (n : ℝ) * (min (rightDeriv (criterionFun Q h t₀) (m + y n))
          (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2 := fun n ↦ by
    rw [← mul_neg, ← mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  split_ifs with hzero hτ0
  · have hlim_rhs : Tendsto (fun n : ℕ ↦
        2 * Real.exp (-2 * (max (b (y n) - a (y n)) (b (-y n) - a (-y n))) ^ (-2 : ℝ) * (n : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + y n))
            (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2)) atTop (𝓝 0) := by
      by_cases hinf : Δ = ⊤ ∨ Δ = ⊥
      · have hs_top := tendsto_sq_atTop_of_tendsto_ereal_top_or_bot hinf hΔ_tend
        have hlim_zero := tendsto_exp_neg_div_sq_zero hA_pos_ev hA_tend hs_top
        have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hlim_zero
        rw [mul_zero] at h2
        exact h2.congr fun n ↦ by rw [hd_prod n]; ring_nf
      · have hnot_inf : Δ ≠ ⊤ ∧ Δ ≠ ⊥ := by push Not at hinf; exact hinf
        have hw_ne : τ = 0 ∧ Δ ≠ 0 := by
          rcases hzero with htop | hbot | hw
          · exact absurd htop hnot_inf.1
          · exact absurd hbot hnot_inf.2
          · exact hw
        have hΔ_real : Tendsto (fun n : ℕ ↦
            min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
              (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n))))
            atTop (𝓝 Δ.toReal) :=
          EReal.tendsto_coe.mp ((EReal.coe_toReal hnot_inf.1 hnot_inf.2).symm ▸ hΔ_tend)
        have hΔ_toReal_ne : Δ.toReal ≠ 0 := fun h0 ↦ by
          rcases EReal.toReal_eq_zero_iff.mp h0 with h | h | h
          · exact hw_ne.2 h
          · exact hnot_inf.1 h
          · exact hnot_inf.2 h
        have hA_zero : Tendsto (fun n ↦ max (b (y n) - a (y n)) (b (-y n) - a (-y n)))
            atTop (𝓝 0) := by
          rwa [hw_ne.1] at hA_tend
        have hlim_zero := tendsto_exp_neg_div_sq_zero_of_width_zero hA_pos_ev hA_zero
          hΔ_toReal_ne hΔ_real
        have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hlim_zero
        rw [mul_zero] at h2
        exact h2.congr fun n ↦ by rw [hd_prod n]; ring_nf
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs
  · exact limsup_probReal_le_one.trans (by norm_num)
  · have hinf : Δ ≠ ⊤ ∧ Δ ≠ ⊥ :=
      ⟨fun h ↦ hzero (Or.inl h), fun h ↦ hzero (Or.inr (Or.inl h))⟩
    have hΔ_real : Tendsto (fun n : ℕ ↦
        min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
          (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n))))
        atTop (𝓝 Δ.toReal) :=
      EReal.tendsto_coe.mp ((EReal.coe_toReal hinf.1 hinf.2).symm ▸ hΔ_tend)
    have hτ_nn : 0 ≤ τ := ge_of_tendsto' hA_tend fun n ↦ (hA_pos_ev n).le
    have hpos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        2 * Real.exp (-2 * (max (b (y n) - a (y n)) (b (-y n) - a (-y n))) ^ (-2 : ℝ) * (n : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + y n))
            (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2)) atTop
        (𝓝 (2 * Real.exp (-2 * τ ^ (-2 : ℝ) * Δ.toReal ^ 2))) := by
      have hsq : Tendsto (fun n : ℕ ↦
          (n : ℝ) * (min (rightDeriv (criterionFun Q h t₀) (m + y n))
            (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2)
          atTop (𝓝 (Δ.toReal ^ 2)) := by
        have heq : (fun n : ℕ ↦ (n : ℝ) * (min (rightDeriv (criterionFun Q h t₀) (m + y n))
              (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ 2) =
            fun n : ℕ ↦ (min (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
              (-(Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m - y n)))) ^ 2 :=
          funext fun n ↦ (hd_prod n).symm
        rw [heq]; exact hΔ_real.pow 2
      have harg := ((tendsto_const_nhds (x := (-2 : ℝ))).mul
        (hA_tend.rpow_const (p := (-2 : ℝ)) (Or.inl hpos.ne'))).mul hsq
      exact ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (Real.continuous_exp.continuousAt.tendsto.comp harg)).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [← mul_assoc]
    exact limsup_probReal_le_of_eventually_le_tendsto htail_ev hlim_rhs

/-- **Remark** (Ferger `arXiv:2311.17623v1`): if `δ(x) → +∞` as `x → +∞` and
`δ(x) → -∞` as `x → -∞` in `EReal`, then
`lim_{x → ∞} limsup_{n → ∞} P(a_n sup_{k ≥ n} |m̂_k - m| > x) = 0`. -/
theorem tight_sup_abs_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop)
      atTop (𝓝 0) := by
  let b' : ℝ → ℝ := fun x ↦ b x + 1
  have hbdd' : HasBoundedRightDeriv Q h m a b' := fun x hx ↦ by
    obtain ⟨hab, hae⟩ := hbdd x hx
    exact ⟨by linarith, hae.mono fun _ hs ↦ ⟨hs.1, hs.2.trans (by linarith)⟩⟩
  have hb'_plus : Tendsto b' (𝓝[>] 0) (𝓝 (β_plus + 1)) := hb_plus.add tendsto_const_nhds
  have hb'_minus : Tendsto b' (𝓝[<] 0) (𝓝 (β_minus + 1)) := hb_minus.add tendsto_const_nhds
  set τ : ℝ := max ((β_plus + 1) - α_plus) ((β_minus + 1) - α_minus)
  have hba_nn : 0 ≤ β_plus - α_plus := by
    refine ge_of_tendsto (hb_plus.sub ha_plus) (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    exact (sub_pos.mpr (hbdd x (ne_of_gt hx)).1).le
  have hτ : 0 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hΔ_top : Tendsto (fun x : ℝ ↦ min (δ x) (-δ (-x))) atTop (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro B
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((EReal.tendsto_nhds_top_iff_real.mp hδ_top) B)
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((EReal.tendsto_nhds_bot_iff_real.mp hδ_bot) (-B))
    refine eventually_atTop.mpr ⟨max R₁ (-R₂), fun x hx ↦ lt_min ?_ ?_⟩
    · exact hR₁ x ((le_max_left _ _).trans hx)
    · have h1 : δ (-x) < ((-B : ℝ) : EReal) :=
        hR₂ (-x) (by linarith [(le_max_right R₁ (-R₂)).trans hx])
      rw [EReal.coe_neg] at h1
      exact EReal.lt_neg_comm.mp h1
  have hB_lim : Tendsto (fun B : ℝ ↦ 2 * Real.exp (-2 * τ ^ (-2 : ℝ) * B ^ 2)) atTop (𝓝 0) := by
    have hc_pos : 0 < 2 * τ ^ (-2 : ℝ) := by positivity
    have hsq : Tendsto (fun B : ℝ ↦ B ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Tendsto (fun B : ℝ ↦ -2 * τ ^ (-2 : ℝ) * B ^ 2) atTop atBot := by
      have heq : (fun B : ℝ ↦ -2 * τ ^ (-2 : ℝ) * B ^ 2) =
          fun B : ℝ ↦ -((2 * τ ^ (-2 : ℝ)) * B ^ 2) := funext fun B ↦ by ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos hsq)
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hneg)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hB_lim.eventually (eventually_lt_nhds hε))
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hB_bound : 2 * Real.exp (-2 * τ ^ (-2 : ℝ) * B ^ 2) < ε := hB₀ B (le_max_left B₀ 1)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((EReal.tendsto_nhds_top_iff_real.mp hΔ_top) B)
  refine ⟨max R 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hx)
  have hΔ_gt : (B : EReal) < min (δ x) (-δ (-x)) := hR x ((le_max_left R 1).trans hx)
  have hls_nn : 0 ≤ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop := by
    let u : ℕ → ℝ := fun n ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}
    have hu : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨1, eventually_atTop.mpr ⟨0, fun _ _ ↦
        (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
    exact le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg) hu
  have hls_le := limsup_sup_abs_tail_bound_of_scaled_rightDeriv hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd' ha_pos ha_top hδ ha_plus hb'_plus ha_minus hb'_minus hx_pos
  have hls_lt : limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop < ε := by
    dsimp only at hls_le
    split_ifs at hls_le with hzero hτ0
    · exact hls_le.trans_lt (by linarith)
    · exact absurd hτ0 hτ.ne'
    · have hne_top : min (δ x) (-δ (-x)) ≠ ⊤ := fun h ↦ hzero (Or.inl h)
      have hne_bot : min (δ x) (-δ (-x)) ≠ ⊥ := fun h ↦ hzero (Or.inr (Or.inl h))
      have hB_le_Δ : B ≤ (min (δ x) (-δ (-x))).toReal := by
        have hlt : B < (min (δ x) (-δ (-x))).toReal := by
          have h1 := hΔ_gt
          rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_lt_coe_iff] at h1
          exact h1
        exact hlt.le
      have hsq_le : B ^ 2 ≤ (min (δ x) (-δ (-x))).toReal ^ 2 :=
        pow_le_pow_left₀ hB_pos.le hB_le_Δ 2
      have hexp_le :
          2 * Real.exp (-2 * τ ^ (-2 : ℝ) * (min (δ x) (-δ (-x))).toReal ^ 2) ≤
            2 * Real.exp (-2 * τ ^ (-2 : ℝ) * B ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hc_nn : 0 ≤ 2 * τ ^ (-2 : ℝ) := by positivity
        nlinarith
      exact (hls_le.trans hexp_le).trans_lt hB_bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nn]
  exact hls_lt

/-- **Remark** (Ferger `arXiv:2311.17623v1`, lines 611–615): under the same
assumptions as `tight_sup_abs_of_tendsto_atTop`, both `a_n sup_{k ≥ n} (m̂_k - m)` and
`a_n inf_{k ≥ n} (m̂_k - m)` are two-sided tight (vanishing upper and lower tail `limsup`s as
`x → ∞`). -/
theorem tight_sup_and_inf_of_tendsto_atTop
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x)))
    {α_plus β_plus α_minus β_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 α_plus)) (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 β_plus))
    (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 α_minus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 β_minus))
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) ∨
        (∀ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x)}) atTop)
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x) ∨
        (∀ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m))}) atTop)
      atTop (𝓝 0) := by
  have htight := tight_sup_abs_of_tendsto_atTop hmeas hcvx hint hm hX hindep hlaw hemp hbdd
    ha_pos ha_top hδ ha_plus hb_plus ha_minus hb_minus hδ_top hδ_bot
  have hbound_abs : ∀ x : ℝ, IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) := fun x ↦
    ⟨1, eventually_atTop.mpr ⟨0, fun _ _ ↦
      (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htight
      (Eventually.of_forall fun x ↦ ?_) (eventually_atTop.mpr ⟨1, fun x _ ↦ ?_⟩)
    · have hu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
          P.real {ω | (∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) ∨
            (∀ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x)}) :=
        ⟨1, eventually_atTop.mpr ⟨0, fun _ _ ↦
          (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
      exact le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg) hu
    · have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
          P.real {ω | (∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) ∨
            (∀ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x)}) :=
        ⟨0, fun a ha ↦ by
          obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ha
          exact measureReal_nonneg.trans (hn₀ n₀ le_rfl)⟩
      refine limsup_le_limsup (Eventually.of_forall fun n ↦ measureReal_mono ?_) hcob
        (hbound_abs x)
      rintro ω (⟨k, hk, hlt⟩ | hall)
      · exact ⟨k, hk, hlt.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (ha_pos n).le)⟩
      · refine ⟨n, le_rfl, ?_⟩
        have hlt := hall n le_rfl
        have h1 : x < -(a_seq n * (smallestConvexMEstimator h t₀ X n ω - m)) := by linarith
        have h2 : -(a_seq n * (smallestConvexMEstimator h t₀ X n ω - m)) =
            a_seq n * -(smallestConvexMEstimator h t₀ X n ω - m) := by ring
        rw [h2] at h1
        exact h1.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) (ha_pos n).le)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htight
      (Eventually.of_forall fun x ↦ ?_) (eventually_atTop.mpr ⟨1, fun x _ ↦ ?_⟩)
    · have hu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
          P.real {ω | (∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x) ∨
            (∀ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m))}) :=
        ⟨1, eventually_atTop.mpr ⟨0, fun _ _ ↦
          (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
      exact le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg) hu
    · have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
          P.real {ω | (∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x) ∨
            (∀ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m))}) :=
        ⟨0, fun a ha ↦ by
          obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ha
          exact measureReal_nonneg.trans (hn₀ n₀ le_rfl)⟩
      refine limsup_le_limsup (Eventually.of_forall fun n ↦ measureReal_mono ?_) hcob
        (hbound_abs x)
      rintro ω (⟨k, hk, hlt⟩ | hall)
      · refine ⟨k, hk, ?_⟩
        have h1 : x < -(a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) := by linarith
        have h2 : -(a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) =
            a_seq n * -(smallestConvexMEstimator h t₀ X k ω - m) := by ring
        rw [h2] at h1
        exact h1.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) (ha_pos n).le)
      · exact ⟨n, le_rfl,
          (hall n le_rfl).trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (ha_pos n).le)⟩

end AsymptoticTailBounds

end Papers.arxiv_2311_17623
