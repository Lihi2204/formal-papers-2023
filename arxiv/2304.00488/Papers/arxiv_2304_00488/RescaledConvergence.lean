module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v2),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Algorithm
public import Papers.arxiv_2304_00488.SaddlePlateaus

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Arc-Length Saddle-to-Saddle Heteroclinic Convergence (Theorem 2)

This module formalizes Theorem 2 (`th:rescaled_time`, `Appendix/appendix.tex` §E, lines 617–679)
from Scott Pesme and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v2`) under standard Lean axioms, together with the counterexample and repair for
the supremum vs. infimum departure-time formula in the proof (`Appendix/appendix.tex` line 642):

1. **Theorem 2 (`rescaled_time_convergence`, `exists_rescaled_time_convergence`)**: under
   `GeneralPosition X`, along every `RescaledSubseqLimit X y α φ tHat betaHat`, with
   `p = s2sNumSteps X y`, there exist strictly interleaved arrival times
   `τArrive : Fin (p + 1) → ℝ` (`τArrive 0 = 0`) and departure times `τLeave : Fin p → ℝ`
   (`τArrive k.castSucc < τLeave k < τArrive k.succ`) such that:
   - on each saddle interval `[τArrive k.castSucc, τLeave k]` (`k : Fin p`), `betaHat` equals the
     Algorithm 1 saddle `(s2sState X y k.1).β`, `quadLoss X y (betaHat τ)` is constant, and `tHat`
     advances at unit speed from `(s2sState X y k.1).t` to `(s2sState X y (k.1 + 1)).t`;
   - on the terminal interval `[τArrive (Fin.last p), +∞)`, `betaHat` equals `betaStarL1 X y` and
     `tHat τ = (s2sState X y p).t + (τ - τArrive (Fin.last p))`;
   - on each orbit interval `[τLeave k, τArrive k.succ]` (`k : Fin p`), `tHat` is constant and
     equal to `(s2sState X y (k.1 + 1)).t`, `quadLoss X y ∘ betaHat` is strictly decreasing
     (`StrictAntiOn`), and `betaHat` follows the normalized Hadamard gradient flow classically at
     all points outside a finite subset of `(τLeave k, τArrive k.succ)` of cardinality `≤ 2^d`
     (hence almost everywhere on `[τLeave k, τArrive k.succ]` and in Bochner integral form).
2. **Proof counterexample (`erratum_thm2_proof_sup_eq_arrival_gt_leave`,
   `erratum_thm2_proof_example2d`)**: in `Appendix/appendix.tex` line 642, defining
   `τ_k := sup {τ | tHat τ ≤ t_k}` yields `τArrive k.succ` rather than the departure time
   `τLeave k = inf {τ ≥ 0 | tHat τ = t_k}`, because `tHat` is constant (`= t_k`) across the
   non-degenerate orbit interval `[τLeave k, τArrive k.succ]`, and `betaHat` is constant on a
   right-neighborhood of `τArrive k.succ`.

## Main declarations

* `Papers.arxiv_2304_00488.RescaledTrajectoryDecomposition`
* `Papers.arxiv_2304_00488.rescaled_time_convergence`
* `Papers.arxiv_2304_00488.exists_rescaled_time_convergence`
* `Papers.arxiv_2304_00488.erratum_thm2_proof_sup_eq_arrival_gt_leave`
* `Papers.arxiv_2304_00488.erratum_thm2_proof_example2d`

## Source correspondence

- `Appendix/appendix.tex` §E, Theorem 2 (`th:rescaled_time`, lines 617–679).
- `Sections/rescaled.tex` §2.2 (lines 1–35).

## Formalization Notes

In `Appendix/appendix.tex` line 642 (`arXiv:2304.00488v2`), the proof of Theorem 2 defines the
saddle departure time as `τ_k := sup {τ | tHat τ ≤ t_k}` and asserts that `betaHat` cannot remain
constant on `(τ_k, τ_k + ε)` for any `ε > 0`. Because `tHat = t_k` throughout the heteroclinic
interval `[τ_k, τ'_k]` (`τ_k < τ'_k`), `sup {τ ≥ 0 | tHat τ ≤ t_k} = τ'_k > τ_k`, and `betaHat`
is constant (`= β_k`) on `[τ'_k, τ'_k + ε₀]` (`erratum_thm2_proof_sup_eq_arrival_gt_leave`,
`erratum_thm2_proof_example2d`). Using `inf {τ ≥ 0 | tHat τ = t_k}` (equivalently
`τ'_{k-1} + Δ_{k-1}`) repairs the step.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### 1. Plateau Dual Evolution and KKT Stability Before the Next Hitting Time -/

private lemma limitDual_eq_of_const_betaHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {β_c : EuclideanSpace ℝ (Fin d)} {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) (hconst : ∀ τ ∈ Set.Icc τ₁ τ₂, betaHat τ = β_c) :
    limitDual X y tHat betaHat τ₂ =
      limitDual X y tHat betaHat τ₁ - (τ₂ - τ₁) • quadGrad X y β_c := by
  have ht_ac : AbsolutelyContinuousOnInterval tHat τ₁ τ₂ :=
    (hlim.lipschitzWith_tHat.lipschitzOnWith (s := Set.uIcc τ₁ τ₂)).absolutelyContinuousOnInterval
  have hdt_int : IntervalIntegrable (deriv tHat) volume τ₁ τ₂ :=
    ht_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hftc_t : ∫ s in τ₁..τ₂, deriv tHat s = τ₂ - τ₁ :=
    ht_ac.integral_deriv_eq_sub_of_finiteDimensional.trans
      (tHat_sub_eq_of_const_betaHat hlim hτ₁ hle hconst)
  have hcongr : ∫ s in τ₁..τ₂, deriv tHat s • quadGrad X y (betaHat s) =
      ∫ s in τ₁..τ₂, deriv tHat s • quadGrad X y β_c := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hle]
    refine (ae_of_all _ fun s hs ↦ ?_)
    rw [hconst s (Set.Ioc_subset_Icc_self hs)]
  have hsmul : ∫ s in τ₁..τ₂, deriv tHat s • quadGrad X y β_c =
      (∫ s in τ₁..τ₂, deriv tHat s) • quadGrad X y β_c := by
    ext i
    let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : IntervalIntegrable (fun s ↦ deriv tHat s • quadGrad X y β_c) volume τ₁ τ₂ :=
      ⟨hdt_int.1.smul_const _, hdt_int.2.smul_const _⟩
    change pr (∫ s in τ₁..τ₂, deriv tHat s • quadGrad X y β_c) =
      ((∫ s in τ₁..τ₂, deriv tHat s) • quadGrad X y β_c) i
    rw [← pr.intervalIntegral_comp_comm hi]
    simp [pr, PiLp.smul_apply, smul_eq_mul, intervalIntegral.integral_mul_const]
  have hsub := hlim.limitDual_sub τ₁ τ₂
  rw [hcongr, hsmul, hftc_t] at hsub
  rw [sub_eq_iff_eq_add] at hsub
  rw [hsub]
  abel

private lemma kkt_sub_of_lt_stepGap {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {s β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ algConstraintSet s)
    (hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : quadGrad X y β ≠ 0 → δ < stepGap X y β s) :
    let s' := s - δ • quadGrad X y β
    β ∈ algConstraintSet s' ∧ IsMinOn (quadLoss X y) (algConstraintSet s') β := by
  intro s'
  have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y s β).1 ⟨hβ, hmin⟩).2
  have hmem' : β ∈ algConstraintSet s' := by
    rw [mem_algConstraintSet_iff]
    intro j
    by_cases hbj : β j = 0
    · simp [hbj]
    · have hg0 : quadGrad X y β j = 0 := (hkkt j).2.2 hbj
      have hsj : s' j = s j := by
        change s j - δ * quadGrad X y β j = s j
        rw [hg0, mul_zero, sub_zero]
      rw [hsj]
      exact (mem_algConstraintSet_iff s β).1 hβ j
  rw [isMinOn_algConstraintSet_iff_kkt]
  refine ⟨hmem', fun j ↦ ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, (hkkt j).2.2⟩⟩
  · by_cases hj : quadGrad X y β j = 0
    · rw [hj]
    · have hgrad : quadGrad X y β ≠ 0 := fun h0 ↦ hj (by simp [h0])
      rcases eq_or_lt_of_le hδ_nn with rfl | _
      · exact (hkkt j).1 (by simpa [s'] using h1)
      · have hδ_coord := (hδ_lt hgrad).trans_le (stepGap_le_coordHitTime X y β s hj)
        have hhit := sub_coordHitTime_mul_eq (s := s j) hj
        rcases lt_or_gt_of_ne hj with hgn | hgp'
        · rw [Real.sign_of_neg hgn] at hhit
          have hlt1 : s' j < 1 := by change s j - δ * quadGrad X y β j < 1; nlinarith
          exact absurd h1 hlt1.ne
        · exact hgp'.le
  · by_cases hj : quadGrad X y β j = 0
    · rw [hj]
    · have hgrad : quadGrad X y β ≠ 0 := fun h0 ↦ hj (by simp [h0])
      rcases eq_or_lt_of_le hδ_nn with rfl | _
      · exact (hkkt j).2.1 (by simpa [s'] using hm1)
      · have hδ_coord := (hδ_lt hgrad).trans_le (stepGap_le_coordHitTime X y β s hj)
        have hhit := sub_coordHitTime_mul_eq (s := s j) hj
        rcases lt_or_gt_of_ne hj with hgn | hgp'
        · exact hgn.le
        · rw [Real.sign_of_pos hgp'] at hhit
          have hgt_m1 : -1 < s' j := by change -1 < s j - δ * quadGrad X y β j; nlinarith
          exact absurd hm1 hgt_m1.ne'

private lemma eventually_mem_algConstraintSet_limitDual {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} {φ : ℕ → ℕ} {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Set.Icc τ₀ (τ₀ + δ),
      betaHat u ∈ algConstraintSet (limitDual X y tHat betaHat τ₀) := by
  set s₀ := limitDual X y tHat betaHat τ₀
  have hsub₀ := (subdifferential_l1Norm_iff s₀ (betaHat τ₀)).1
    (limitDual_mem_subdifferential hlim hτ₀)
  have hev_coord : ∀ i : Fin d, ∀ᶠ u in 𝓝 τ₀,
      (s₀ i = 1 → -1 < limitDual X y tHat betaHat u i) ∧
      (s₀ i = -1 → limitDual X y tHat betaHat u i < 1) ∧
      (s₀ i ≠ 1 → s₀ i ≠ -1 → limitDual X y tHat betaHat u i ∈ Set.Ioo (-1 : ℝ) 1) := by
    intro i
    have hci : ContinuousAt (fun u ↦ limitDual X y tHat betaHat u i) τ₀ :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hlim.continuous_limitDual).continuousAt
    by_cases h1 : s₀ i = 1
    · filter_upwards [hci.eventually (Ioi_mem_nhds (by linarith : (-1 : ℝ) < s₀ i))] with u hu
      exact ⟨fun _ ↦ hu, fun hm1 ↦ absurd (h1.symm.trans hm1) (by norm_num),
        fun hne1 _ ↦ absurd h1 hne1⟩
    · by_cases hm1 : s₀ i = -1
      · filter_upwards [hci.eventually (Iio_mem_nhds (by linarith : s₀ i < 1))] with u hu
        exact ⟨fun hp1 ↦ absurd (hm1.symm.trans hp1) (by norm_num), fun _ ↦ hu,
          fun _ hnem1 ↦ absurd hm1 hnem1⟩
      · have hoo : s₀ i ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨lt_of_le_of_ne (hsub₀ i).1.1 (Ne.symm hm1), lt_of_le_of_ne (hsub₀ i).1.2 h1⟩
        filter_upwards [hci.eventually (Ioo_mem_nhds hoo.1 hoo.2)] with u hu
        exact ⟨fun hp1 ↦ absurd hp1 h1, fun hneg1 ↦ absurd hneg1 hm1, fun _ _ ↦ hu⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hev_coord)
  refine ⟨r / 2, half_pos hr_pos, fun u hu ↦ ?_⟩
  have hdist : dist u τ₀ < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    linarith [hu.2]
  have h_all := hr hdist
  have hsub_u := (subdifferential_l1Norm_iff _ (betaHat u)).1
    (limitDual_mem_subdifferential hlim (hτ₀.trans hu.1))
  rw [mem_algConstraintSet_iff]
  intro i
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, fun hne1 hnem1 ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hum1 := (hsub_u i).2.2.1 hlt
    linarith [(h_all i).1 h1]
  · by_contra hgt
    push Not at hgt
    have hup1 := (hsub_u i).2.1 hgt
    linarith [(h_all i).2.1 hm1]
  · exact (hsub_u i).2.2.2.2.2 ((h_all i).2.2 hne1 hnem1)

private lemma plateau_holds_and_departs {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {k : ℕ} (hk : k < s2sNumSteps X y) {τ_arr : ℝ} (hτ_arr : 0 ≤ τ_arr)
    (hβ_arr : betaHat τ_arr = (s2sState X y k).β)
    (ht_arr : tHat τ_arr = (s2sState X y k).t)
    (hs_arr : limitDual X y tHat betaHat τ_arr = (s2sState X y k).s) :
    let Δ := stepGap X y (s2sState X y k).β (s2sState X y k).s
    let τ_dep := τ_arr + Δ
    τ_arr < τ_dep ∧
      (∀ τ ∈ Set.Icc τ_arr τ_dep,
        betaHat τ = (s2sState X y k).β ∧
          tHat τ = (s2sState X y k).t + (τ - τ_arr) ∧
          quadLoss X y (betaHat τ) = quadLoss X y (s2sState X y k).β) ∧
      tHat τ_dep = (s2sState X y (k + 1)).t ∧
      limitDual X y tHat betaHat τ_dep = (s2sState X y (k + 1)).s ∧
      (∀ ε > (0 : ℝ), ∃ u ∈ Set.Ioo τ_dep (τ_dep + ε), betaHat u ≠ (s2sState X y k).β) := by
  intro Δ τ_dep
  have hterm := s2s_terminates_and_props hgp y
  have hstep_k := hterm.2.2.1 k hk
  have hgrad_k : quadGrad X y (s2sState X y k).β ≠ 0 := hstep_k.1
  have hΔ_pos : 0 < Δ := hstep_k.2.1
  have hsucc_eq : s2sState X y (k + 1) =
      ⟨(s2sState X y k).t + Δ,
        constrainedQuadMin X y ((s2sState X y k).s - Δ • quadGrad X y (s2sState X y k).β),
        (s2sState X y k).s - Δ • quadGrad X y (s2sState X y k).β⟩ := by
    have hs := s2sState_succ X y k
    dsimp only at hs
    rwa [ite_eq_right hgrad_k] at hs
  have inv_k := s2sState_invariants hgp y k
  have hconst_β : ∀ τ ∈ Set.Icc τ_arr τ_dep, betaHat τ = (s2sState X y k).β := by
    let B : Set ℝ := {u ∈ Set.Icc τ_arr τ_dep | betaHat u ≠ (s2sState X y k).β}
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hnot_all
    have hB_ne : B.Nonempty := ⟨u₀, hu₀_mem, hu₀_ne⟩
    have hB_bdd : BddBelow B := ⟨τ_arr, fun _ hu ↦ hu.1.1⟩
    set u_star := sInf B
    have hustar_ge : τ_arr ≤ u_star := le_csInf hB_ne fun _ hu ↦ hu.1.1
    have hustar_le : u_star ≤ τ_dep := (csInf_le hB_bdd ⟨hu₀_mem, hu₀_ne⟩).trans hu₀_mem.2
    have hβ_ustar : betaHat u_star = (s2sState X y k).β := by
      by_contra hne_star
      have hgt_arr : τ_arr < u_star := lt_of_le_of_ne hustar_ge fun heq ↦
        hne_star (heq ▸ hβ_arr)
      have hopen : IsOpen {w : ℝ | betaHat w ≠ (s2sState X y k).β} :=
        isOpen_ne_fun hlim.lipschitzWith_betaHat.continuous continuous_const
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen u_star hne_star
      let w := max τ_arr (u_star - r / 2)
      have hw_lt : w < u_star := max_lt hgt_arr (by linarith)
      have hw_dist : dist w u_star < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hw_lt)]
        have hge : u_star - r / 2 ≤ w := le_max_right _ _
        linarith
      have hw_B : w ∈ B := ⟨⟨le_max_left _ _, hw_lt.le.trans hustar_le⟩, hr_sub hw_dist⟩
      exact not_le.2 hw_lt (csInf_le hB_bdd hw_B)
    have hconst_pre : ∀ w ∈ Set.Icc τ_arr u_star, betaHat w = (s2sState X y k).β := by
      intro w hw
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · exact hβ_ustar
      · by_contra hne_w
        exact not_le.2 hlt (csInf_le hB_bdd ⟨⟨hw.1, hlt.le.trans hustar_le⟩, hne_w⟩)
    have hustar_lt : u_star < τ_dep := lt_of_le_of_ne hustar_le fun heq ↦ by
      have h_only : u₀ = τ_dep := le_antisymm hu₀_mem.2 (heq ▸ csInf_le hB_bdd ⟨hu₀_mem, hu₀_ne⟩)
      exact hu₀_ne (h_only ▸ heq ▸ hβ_ustar)
    have hs_ustar : limitDual X y tHat betaHat u_star =
        (s2sState X y k).s - (u_star - τ_arr) • quadGrad X y (s2sState X y k).β := by
      rw [limitDual_eq_of_const_betaHat hlim hτ_arr hustar_ge hconst_pre, hs_arr]
    have hkkt_ustar := kkt_sub_of_lt_stepGap X y inv_k.2.2.2.2.2.1 inv_k.2.2.2.2.2.2.1
      (sub_nonneg.2 hustar_ge) (fun _ ↦ by dsimp [τ_dep] at hustar_lt; linarith)
    rw [← hs_ustar] at hkkt_ustar
    obtain ⟨δ, hδ_pos, hδ_mem⟩ :=
      eventually_mem_algConstraintSet_limitDual hlim (hτ_arr.trans hustar_ge)
    let bound := min τ_dep (u_star + δ)
    have hlt_bd : u_star < bound := lt_min hustar_lt (by linarith)
    obtain ⟨u, hu_B, hu_lt⟩ := exists_lt_of_csInf_lt hB_ne hlt_bd
    have hu_gt : u_star < u := lt_of_le_of_ne (csInf_le hB_bdd hu_B) fun heq ↦
      hu_B.2 (heq ▸ hβ_ustar)
    have hu_alg : betaHat u ∈ algConstraintSet (limitDual X y tHat betaHat u_star) :=
      hδ_mem u ⟨hu_gt.le, hu_lt.le.trans (min_le_right _ _)⟩
    have hne_pair : betaHat u_star ≠ betaHat u := fun heq ↦ hu_B.2 (heq.symm.trans hβ_ustar)
    have hloss_lt := quadLoss_betaHat_lt_of_ne hgp hlim (hτ_arr.trans hustar_ge) hu_gt.le hne_pair
    rw [hβ_ustar] at hloss_lt
    exact not_le.2 hloss_lt (hkkt_ustar.2 hu_alg)
  have ht_on : ∀ τ ∈ Set.Icc τ_arr τ_dep, tHat τ = (s2sState X y k).t + (τ - τ_arr) := by
    intro τ hτ
    have hsub := tHat_sub_eq_of_const_betaHat hlim hτ_arr hτ.1
      (fun s hs ↦ hconst_β s ⟨hs.1, hs.2.trans hτ.2⟩)
    linarith [ht_arr]
  have ht_dep : tHat τ_dep = (s2sState X y (k + 1)).t := by
    rw [ht_on τ_dep ⟨by dsimp [τ_dep]; linarith, le_rfl⟩, hsucc_eq]
    dsimp [τ_dep]
    ring
  have hs_dep : limitDual X y tHat betaHat τ_dep = (s2sState X y (k + 1)).s := by
    rw [limitDual_eq_of_const_betaHat hlim hτ_arr (by dsimp [τ_dep]; linarith) hconst_β,
      hs_arr, hsucc_eq]
    dsimp [τ_dep]
    rw [add_sub_cancel_left]
  have hdepart : ∀ ε > (0 : ℝ), ∃ u ∈ Set.Ioo τ_dep (τ_dep + ε),
      betaHat u ≠ (s2sState X y k).β := by
    intro ε hε
    by_contra hstay
    push Not at hstay
    let u₁ : ℝ := τ_dep + ε / 2
    have hconst_ext : ∀ u ∈ Set.Icc τ_arr u₁, betaHat u = (s2sState X y k).β := by
      intro u hu
      rcases le_or_gt u τ_dep with hle | hgt
      · exact hconst_β u ⟨hu.1, hle⟩
      · exact hstay u ⟨hgt, by dsimp [u₁] at hu; linarith [hu.2]⟩
    have hs_u₁ : limitDual X y tHat betaHat u₁ =
        (s2sState X y k).s - (Δ + ε / 2) • quadGrad X y (s2sState X y k).β := by
      rw [limitDual_eq_of_const_betaHat hlim hτ_arr (by dsimp [u₁, τ_dep]; linarith) hconst_ext,
        hs_arr]
      congr 1
      have hdiff : u₁ - τ_arr = Δ + ε / 2 := by dsimp [u₁, τ_dep]; ring
      rw [hdiff]
    have hkkt_k := ((isMinOn_algConstraintSet_iff_kkt X y (s2sState X y k).s
      (s2sState X y k).β).1 ⟨inv_k.2.2.2.2.2.1, inv_k.2.2.2.2.2.2.1⟩).2
    have hgap := stepGap_eq_sInf hgrad_k inv_k.2.2.1 fun j ↦ ⟨(hkkt_k j).1, (hkkt_k j).2.1⟩
    obtain ⟨j₀, hj₀_act, hj₀_hit⟩ := hgap.2.2.2.2
    have hj₀_ne : quadGrad X y (s2sState X y k).β j₀ ≠ 0 := (mem_activeSet_iff _ _ _ j₀).1 hj₀_act
    have hsub_u₁ := (subdifferential_l1Norm_iff _ (betaHat u₁)).1
      (limitDual_mem_subdifferential hlim (by dsimp [u₁, τ_dep]; linarith)) j₀
    have hIcc_j₀ := hsub_u₁.1
    rw [hs_u₁] at hIcc_j₀
    change (s2sState X y k).s j₀ - (Δ + ε / 2) * quadGrad X y (s2sState X y k).β j₀ ∈
      Set.Icc (-1 : ℝ) 1 at hIcc_j₀
    rcases hj₀_hit with hp1 | hm1
    · change (s2sState X y k).s j₀ - Δ * quadGrad X y (s2sState X y k).β j₀ = 1 at hp1
      have hg_neg : quadGrad X y (s2sState X y k).β j₀ < 0 := by
        rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
        · exact hlt
        · exfalso; nlinarith [(inv_k.2.2.1 j₀).2, hΔ_pos, hgt]
      nlinarith [hIcc_j₀.2]
    · change (s2sState X y k).s j₀ - Δ * quadGrad X y (s2sState X y k).β j₀ = -1 at hm1
      have hg_pos : 0 < quadGrad X y (s2sState X y k).β j₀ := by
        rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
        · exfalso; nlinarith [(inv_k.2.2.1 j₀).1, hΔ_pos, hlt]
        · exact hgt
      nlinarith [hIcc_j₀.1]
  refine ⟨by dsimp [τ_dep]; linarith, fun τ hτ ↦ ?_, ht_dep, hs_dep, hdepart⟩
  exact ⟨hconst_β τ hτ, ht_on τ hτ, congrArg (quadLoss X y) (hconst_β τ hτ)⟩

/-! ### 2. Heteroclinic Transit and Landing Identification -/

private lemma separation_visitedSaddles {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (b₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ δ_sep > (0 : ℝ), ∀ b ∈ visitedSaddles X y betaHat, dist b b₀ < δ_sep → b = b₀ := by
  classical
  obtain ⟨_, F, hF_eq, _, _⟩ := finite_visited_saddles hgp hlim
  let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.filter fun b ↦ b ≠ b₀
  by_cases hne : F'.Nonempty
  · let δ_sep : ℝ := F'.inf' hne fun b ↦ dist b b₀
    have hδ_pos : 0 < δ_sep := (Finset.lt_inf'_iff hne).2 fun b hb ↦
      dist_pos.2 (Finset.mem_filter.1 hb).2
    refine ⟨δ_sep, hδ_pos, fun b hb hlt ↦ ?_⟩
    by_contra hne_b
    have hbF : b ∈ F := by rwa [hF_eq, Finset.mem_coe] at hb
    have hbF' : b ∈ F' := Finset.mem_filter.2 ⟨hbF, hne_b⟩
    exact not_le.2 hlt (Finset.inf'_le _ hbF')
  · refine ⟨1, zero_lt_one, fun b hb _ ↦ ?_⟩
    by_contra hne_b
    have hbF : b ∈ F := by rwa [hF_eq, Finset.mem_coe] at hb
    exact hne ⟨b, Finset.mem_filter.2 ⟨hbF, hne_b⟩⟩

private lemma finite_saddle_hits_of_no_dwell {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {a b : ℝ} (ha : 0 ≤ a)
    (hno_dwell : ∀ τ ∈ Set.Ioo a b,
      ¬ ∃ ε₀ > (0 : ℝ), ∀ u ∈ Set.Icc τ (τ + ε₀), isSaddlePoint X y (betaHat u)) :
    ∃ F_hits : Finset ℝ,
      (F_hits : Set ℝ) = {τ ∈ Set.Ioo a b | isSaddlePoint X y (betaHat τ)} ∧
        F_hits.card ≤ 2 ^ d := by
  classical
  obtain ⟨_, F_sad, hFsad_eq, _, hFsad_card⟩ := finite_visited_saddles hgp hlim
  let D : Set ℝ := {τ ∈ Set.Ioo a b | isSaddlePoint X y (betaHat τ)}
  have hmaps : Set.MapsTo betaHat D (F_sad : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro τ ⟨hτ_oo, hsad⟩
    have hmem : betaHat τ ∈ visitedSaddles X y betaHat :=
      (mem_visitedSaddles_iff X y betaHat _).2 ⟨τ, ha.trans hτ_oo.1.le, rfl, hsad⟩
    rwa [hFsad_eq, Finset.mem_coe] at hmem
  have hinj : Set.InjOn betaHat D := by
    rintro u₁ ⟨hu₁_oo, hs₁⟩ u₂ ⟨hu₂_oo, hs₂⟩ heq
    rcases lt_trichotomy u₁ u₂ with hlt | hsame | hgt
    · exfalso
      refine hno_dwell u₁ hu₁_oo ⟨u₂ - u₁, sub_pos.2 hlt, fun w hw ↦ ?_⟩
      have hw_eq : betaHat w = betaHat u₁ :=
        eq_of_betaHat_eq_endpoints hgp hlim (ha.trans hu₁_oo.1.le) hw.1
          (by linarith [hw.2]) rfl heq.symm
      rw [hw_eq]
      exact hs₁
    · exact hsame
    · exfalso
      refine hno_dwell u₂ hu₂_oo ⟨u₁ - u₂, sub_pos.2 hgt, fun w hw ↦ ?_⟩
      have hw_eq : betaHat w = betaHat u₂ :=
        eq_of_betaHat_eq_endpoints hgp hlim (ha.trans hu₂_oo.1.le) hw.1
          (by linarith [hw.2]) rfl heq
      rw [hw_eq]
      exact hs₂
  have hfin : D.Finite := F_sad.finite_toSet.of_injOn hmaps hinj
  let F_hits : Finset ℝ := hfin.toFinset
  have hcard : F_hits.card ≤ F_sad.card :=
    Finset.card_le_card_of_injOn betaHat
      (fun τ hτ ↦ hmaps (hfin.mem_toFinset.1 hτ))
      (fun τ₁ hτ₁ τ₂ hτ₂ ↦ hinj (hfin.mem_toFinset.1 hτ₁) (hfin.mem_toFinset.1 hτ₂))
  exact ⟨F_hits, hfin.coe_toFinset, hcard.trans hFsad_card⟩

private def dwellAfter {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d))
    (τ_dep : ℝ) : Set ℝ :=
  {τ : ℝ | τ_dep < τ ∧ ∃ ε₀ > (0 : ℝ), ∀ u ∈ Set.Icc τ (τ + ε₀), isSaddlePoint X y (betaHat u)}

private lemma heteroclinic_arrives_at_next_saddle {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {k : ℕ} (hk : k < s2sNumSteps X y) {τ_dep : ℝ} (hτ_dep : 0 < τ_dep)
    (hβ_dep : betaHat τ_dep = (s2sState X y k).β)
    (ht_dep : tHat τ_dep = (s2sState X y (k + 1)).t)
    (hs_dep : limitDual X y tHat betaHat τ_dep = (s2sState X y (k + 1)).s)
    (hdepart : ∀ ε > (0 : ℝ), ∃ u ∈ Set.Ioo τ_dep (τ_dep + ε),
      betaHat u ≠ (s2sState X y k).β) :
    let τ_next := sInf (dwellAfter X y betaHat τ_dep)
    τ_dep < τ_next ∧
      betaHat τ_next = (s2sState X y (k + 1)).β ∧
      tHat τ_next = (s2sState X y (k + 1)).t ∧
      limitDual X y tHat betaHat τ_next = (s2sState X y (k + 1)).s ∧
      (∀ τ ∈ Set.Icc τ_dep τ_next, tHat τ = (s2sState X y (k + 1)).t) ∧
      StrictAntiOn (fun τ ↦ quadLoss X y (betaHat τ)) (Set.Icc τ_dep τ_next) ∧
      (∃ F_k : Finset ℝ,
        (F_k : Set ℝ) ⊆ Set.Ioo τ_dep τ_next ∧
          F_k.card ≤ 2 ^ d ∧
          ∀ τ ∈ Set.Ioo τ_dep τ_next, τ ∉ F_k →
            let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
            r ≠ 0 ∧ HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧ HasDerivAt tHat 0 τ) ∧
      (∀ᵐ τ ∂volume.restrict (Set.Icc τ_dep τ_next),
        let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
        r ≠ 0 ∧ deriv betaHat τ = -‖r‖⁻¹ • r ∧ deriv tHat τ = 0) ∧
      (∀ τ ∈ Set.Icc τ_dep τ_next,
        betaHat τ - betaHat τ_dep =
          ∫ s in τ_dep..τ,
            (-‖hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))‖⁻¹ •
              hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s)))) := by
  intro τ_next
  set D_set := dwellAfter X y betaHat τ_dep
  have hD_bdd : BddBelow D_set := ⟨τ_dep, fun _ hτ ↦ hτ.1.le⟩
  have hD_ne : D_set.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨C, hC_pos, hpath⟩ := integral_norm_deriv_betaHat_le hgp y
    obtain ⟨_, hT_bd, _⟩ := hpath hlim
    let T : ℝ := τ_dep + C + 1
    have hT_gt : τ_dep < T := by dsimp [T]; linarith
    have hno : ∀ τ ∈ Set.Ioo τ_dep T,
        ¬ ∃ ε₀ > (0 : ℝ), ∀ u ∈ Set.Icc τ (τ + ε₀), isSaddlePoint X y (betaHat u) := by
      intro τ hτ hex
      have hmem : τ ∈ D_set := ⟨hτ.1, hex⟩
      rw [hempty] at hmem
      exact hmem
    obtain ⟨F_hits, hF_eq, _⟩ := finite_saddle_hits_of_no_dwell hgp hlim hτ_dep.le hno
    have hae_one : ∀ᵐ s : ℝ, s ∈ Set.Ioo τ_dep T → ‖deriv betaHat s‖ = 1 := by
      have hnull : volume (F_hits : Set ℝ) = 0 := (Finset.finite_toSet F_hits).measure_zero volume
      have hcompl : ∀ᵐ s : ℝ, s ∉ (F_hits : Set ℝ) := by rw [ae_iff]; simp [hnull]
      refine hcompl.mono fun s hsnot hs_oo ↦ ?_
      have hnot_sad : ¬ isSaddlePoint X y (betaHat s) := fun hsad ↦ by
        have : s ∈ (F_hits : Set ℝ) := by rw [hF_eq]; exact ⟨hs_oo, hsad⟩
        exact hsnot this
      rw [isSaddlePoint_def] at hnot_sad
      have hh := hasDerivAt_heteroclinic_of_ne_zero hlim hnot_sad
      rw [hh.2.1.deriv]
      have hr_pos : 0 < ‖hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))‖ :=
        norm_pos_iff.2 hnot_sad
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hint_eq : ∫ s in τ_dep..T, ‖deriv betaHat s‖ = T - τ_dep := by
      rw [intervalIntegral.integral_of_le hT_gt.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
        setIntegral_congr_ae measurableSet_Ioo hae_one]
      simp [sub_nonneg.2 hT_gt.le]
    have hle_tot : ∫ s in τ_dep..T, ‖deriv betaHat s‖ ≤ ∫ s in (0 : ℝ)..T, ‖deriv betaHat s‖ := by
      have hi1 : IntervalIntegrable (fun s ↦ ‖deriv betaHat s‖) volume 0 τ_dep :=
        ((hlim.lipschitzWith_betaHat.lipschitzOnWith
          (s := Set.uIcc 0 τ_dep)).absolutelyContinuousOnInterval).integrableOn_deriv_Ioc.norm
          |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_dep.le).2
      have hi2 : IntervalIntegrable (fun s ↦ ‖deriv betaHat s‖) volume τ_dep T :=
        ((hlim.lipschitzWith_betaHat.lipschitzOnWith
          (s := Set.uIcc τ_dep T)).absolutelyContinuousOnInterval).integrableOn_deriv_Ioc.norm
          |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_gt.le).2
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..τ_dep, ‖deriv betaHat s‖ :=
        intervalIntegral.integral_nonneg hτ_dep.le fun _ _ ↦ norm_nonneg _
      linarith
    have hbd_T := hT_bd T (by dsimp [T]; positivity)
    dsimp [T] at hint_eq
    linarith
  have hlt_next : τ_dep < τ_next := by
    obtain ⟨δ_sep, hδ_pos, hsep⟩ := separation_visitedSaddles hgp hlim (s2sState X y k).β
    have hlb : ∀ τ ∈ D_set, τ_dep + δ_sep / 4 ≤ τ := by
      rintro τ ⟨hτ_gt, ε₀, hε₀_pos, hdwell⟩
      by_contra hlt
      push Not at hlt
      let u₂ := min (τ + ε₀) (τ_dep + δ_sep / 2)
      have hu₂_gt : τ < u₂ := lt_min (by linarith) (by linarith)
      have hu₂_sad : isSaddlePoint X y (betaHat u₂) :=
        hdwell u₂ ⟨hu₂_gt.le, min_le_left _ _⟩
      have hu₂_vis : betaHat u₂ ∈ visitedSaddles X y betaHat :=
        (mem_visitedSaddles_iff X y betaHat _).2
          ⟨u₂, (hτ_dep.trans hτ_gt).le.trans hu₂_gt.le, rfl, hu₂_sad⟩
      have hdist_u₂ : dist (betaHat u₂) (s2sState X y k).β < δ_sep := by
        rw [← hβ_dep]
        have hlip := (lipschitzWith_iff_dist_le_mul.1 hlim.lipschitzWith_betaHat) u₂ τ_dep
        rw [NNReal.coe_one, one_mul, Real.dist_eq,
          abs_of_pos (sub_pos.2 (hτ_gt.trans hu₂_gt))] at hlip
        have hle_half : u₂ ≤ τ_dep + δ_sep / 2 := min_le_right _ _
        linarith
      have hu₂_eq : betaHat u₂ = (s2sState X y k).β := hsep _ hu₂_vis hdist_u₂
      have hconst_on : ∀ u ∈ Set.Ioo τ_dep (u₂ - τ_dep + τ_dep),
          betaHat u = (s2sState X y k).β := by
        intro u hu
        rw [sub_add_cancel] at hu
        exact eq_of_betaHat_eq_endpoints hgp hlim hτ_dep.le hu.1.le hu.2.le hβ_dep hu₂_eq
      obtain ⟨u, hu_oo, hu_ne⟩ := hdepart (u₂ - τ_dep) (sub_pos.2 (hτ_gt.trans hu₂_gt))
      rw [add_comm τ_dep] at hu_oo
      exact hu_ne (hconst_on u hu_oo)
    linarith [le_csInf hD_ne hlb]
  have h_dwell_next : ∃ ε₁ > (0 : ℝ), ∀ u ∈ Set.Icc τ_next (τ_next + ε₁),
      betaHat u = betaHat τ_next ∧ isSaddlePoint X y (betaHat u) := by
    obtain ⟨δ_sep, hδ_pos, hsep⟩ := separation_visitedSaddles hgp hlim (betaHat τ_next)
    obtain ⟨τ₁, hτ₁_D, hτ₁_lt⟩ := exists_lt_of_csInf_lt hD_ne
      (by linarith : τ_next < τ_next + δ_sep / 4)
    have hτ₁_ge : τ_next ≤ τ₁ := csInf_le hD_bdd hτ₁_D
    obtain ⟨_, ε₀, hε₀_pos, hdwell₁⟩ := hτ₁_D
    let u₂ : ℝ := min (τ₁ + ε₀) (τ_next + δ_sep / 2)
    have hu₂_gt : τ₁ < u₂ := lt_min (by linarith) (by linarith)
    have hu₂_sad : isSaddlePoint X y (betaHat u₂) :=
      hdwell₁ u₂ ⟨hu₂_gt.le, min_le_left _ _⟩
    have hu₂_vis : betaHat u₂ ∈ visitedSaddles X y betaHat :=
      (mem_visitedSaddles_iff X y betaHat _).2
        ⟨u₂, (hτ_dep.trans hlt_next).le.trans (hτ₁_ge.trans hu₂_gt.le), rfl, hu₂_sad⟩
    have hdist_u₂ : dist (betaHat u₂) (betaHat τ_next) < δ_sep := by
      have hlip := (lipschitzWith_iff_dist_le_mul.1 hlim.lipschitzWith_betaHat) u₂ τ_next
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        abs_of_pos (sub_pos.2 (lt_of_le_of_lt hτ₁_ge hu₂_gt))] at hlip
      have hle_half : u₂ ≤ τ_next + δ_sep / 2 := min_le_right _ _
      linarith
    have hu₂_eq : betaHat u₂ = betaHat τ_next := hsep _ hu₂_vis hdist_u₂
    refine ⟨u₂ - τ_next, sub_pos.2 (lt_of_le_of_lt hτ₁_ge hu₂_gt), fun u hu ↦ ?_⟩
    have hu_le : u ≤ u₂ := by linarith [hu.2]
    have heq_u : betaHat u = betaHat τ_next :=
      eq_of_betaHat_eq_endpoints hgp hlim (hτ_dep.trans hlt_next).le hu.1 hu_le rfl hu₂_eq
    exact ⟨heq_u, heq_u ▸ hu₂_eq ▸ hu₂_sad⟩
  have hno_dwell_ioo : ∀ τ ∈ Set.Ioo τ_dep τ_next,
      ¬ ∃ ε₀ > (0 : ℝ), ∀ u ∈ Set.Icc τ (τ + ε₀), isSaddlePoint X y (betaHat u) := by
    intro τ hτ hex
    exact not_le.2 hτ.2 (csInf_le hD_bdd ⟨hτ.1, hex⟩)
  obtain ⟨F_k, hFk_eq, hFk_card⟩ :=
    finite_saddle_hits_of_no_dwell hgp hlim hτ_dep.le hno_dwell_ioo
  have hFk_sub : (F_k : Set ℝ) ⊆ Set.Ioo τ_dep τ_next := by
    rw [hFk_eq]; exact fun _ h ↦ h.1
  have hclass_ode : ∀ τ ∈ Set.Ioo τ_dep τ_next, τ ∉ F_k →
      let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
      r ≠ 0 ∧ HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧ HasDerivAt tHat 0 τ := by
    intro τ hτ hnot
    have hnot_sad : ¬ isSaddlePoint X y (betaHat τ) := fun hsad ↦ by
      have hmem : τ ∈ (F_k : Set ℝ) := by rw [hFk_eq]; exact ⟨hτ, hsad⟩
      exact hnot hmem
    rw [isSaddlePoint_def] at hnot_sad
    have hh := hasDerivAt_heteroclinic_of_ne_zero hlim hnot_sad
    exact ⟨hnot_sad, hh.2.1, hh.2.2.1⟩
  have hcompl_Fk : ∀ᵐ s : ℝ, s ∉ (F_k : Set ℝ) := by
    have hnull : volume (F_k : Set ℝ) = 0 := (Finset.finite_toSet F_k).measure_zero volume
    rw [ae_iff]; simp [hnull]
  have hae_icc : ∀ᵐ τ ∂volume.restrict (Set.Icc τ_dep τ_next),
      let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
      r ≠ 0 ∧ deriv betaHat τ = -‖r‖⁻¹ • r ∧ deriv tHat τ = 0 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine hcompl_Fk.mono fun τ hnot hτ_oo ↦ ?_
    obtain ⟨hr_ne, hdb, hdt⟩ := hclass_ode τ hτ_oo hnot
    exact ⟨hr_ne, hdb.deriv, hdt.deriv⟩
  have ht_const : ∀ τ ∈ Set.Icc τ_dep τ_next, tHat τ = (s2sState X y (k + 1)).t := by
    intro τ hτ
    have ht_ac : AbsolutelyContinuousOnInterval tHat τ_dep τ :=
      (hlim.lipschitzWith_tHat.lipschitzOnWith
        (s := Set.uIcc τ_dep τ)).absolutelyContinuousOnInterval
    have hftc := ht_ac.integral_deriv_eq_sub_of_finiteDimensional
    have hint0 : ∫ s in τ_dep..τ, deriv tHat s = 0 := by
      rw [intervalIntegral.integral_of_le hτ.1, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_eq_zero_of_ae_eq_zero (hcompl_Fk.mono fun s hsnot hs_oo ↦ ?_)
      exact (hclass_ode s ⟨hs_oo.1, hs_oo.2.trans_le hτ.2⟩ hsnot).2.2.deriv
    linarith [ht_dep]
  have hs_const : limitDual X y tHat betaHat τ_next = (s2sState X y (k + 1)).s := by
    have hsub := hlim.limitDual_sub τ_dep τ_next
    have hint0 : ∫ s in τ_dep..τ_next, deriv tHat s • quadGrad X y (betaHat s) = 0 := by
      rw [intervalIntegral.integral_of_le hlt_next.le,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_eq_zero_of_ae_eq_zero (hcompl_Fk.mono fun s hsnot hs_oo ↦ ?_)
      rw [(hclass_ode s hs_oo hsnot).2.2.deriv, zero_smul]
    rw [hint0, neg_zero, sub_eq_zero] at hsub
    exact hsub.trans hs_dep
  have hint_ode : ∀ τ ∈ Set.Icc τ_dep τ_next,
      betaHat τ - betaHat τ_dep =
        ∫ s in τ_dep..τ,
          (-‖hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))‖⁻¹ •
            hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))) := by
    intro τ hτ
    have hb_ac : AbsolutelyContinuousOnInterval betaHat τ_dep τ :=
      (hlim.lipschitzWith_betaHat.lipschitzOnWith
        (s := Set.uIcc τ_dep τ)).absolutelyContinuousOnInterval
    rw [← hb_ac.integral_deriv_eq_sub_of_finiteDimensional]
    rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo (hcompl_Fk.mono fun s hsnot hs_oo ↦ ?_)
    exact (hclass_ode s ⟨hs_oo.1, hs_oo.2.trans_le hτ.2⟩ hsnot).2.1.deriv
  have hstrict_anti : StrictAntiOn (fun τ ↦ quadLoss X y (betaHat τ))
      (Set.Icc τ_dep τ_next) := by
    intro u₁ hu₁ u₂ hu₂ hlt_u
    have hne_u : betaHat u₁ ≠ betaHat u₂ := by
      intro heq_u
      let mid := (u₁ + u₂) / 2
      have hmid_oo : mid ∈ Set.Ioo τ_dep τ_next :=
        ⟨by dsimp [mid]; linarith [hu₁.1], by dsimp [mid]; linarith [hu₂.2]⟩
      have hconst_mid : ∀ w ∈ Set.Icc u₁ u₂, betaHat w = betaHat u₁ := fun w hw ↦
        eq_of_betaHat_eq_endpoints hgp hlim (hτ_dep.le.trans hu₁.1) hw.1 hw.2 rfl heq_u.symm
      have hd_zero : HasDerivAt betaHat 0 mid :=
        (hasDerivAt_const mid (betaHat u₁)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds (by dsimp [mid]; linarith : u₁ < mid)
            (by dsimp [mid]; linarith : mid < u₂)] with w hw
          exact hconst_mid w (Set.Ioo_subset_Icc_self hw))
      have hsad_u₁ : isSaddlePoint X y (betaHat u₁) := by
        by_contra hnot_sad
        rw [isSaddlePoint_def] at hnot_sad
        rw [← hconst_mid mid ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩] at hnot_sad
        have hh := hasDerivAt_heteroclinic_of_ne_zero hlim hnot_sad
        have heq_d := hh.2.1.unique hd_zero
        have hnorm1 : ‖-‖hadamard (vecAbs (betaHat mid)) (quadGrad X y (betaHat mid))‖⁻¹ •
            hadamard (vecAbs (betaHat mid)) (quadGrad X y (betaHat mid))‖ = 1 := by
          have hp := norm_pos_iff.2 hnot_sad
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hp.le),
            inv_mul_cancel₀ hp.ne']
        rw [heq_d, norm_zero] at hnorm1
        norm_num at hnorm1
      refine hno_dwell_ioo mid hmid_oo ⟨(u₂ - u₁) / 2, by linarith, fun w hw ↦ ?_⟩
      rw [hconst_mid w ⟨by dsimp [mid] at hw; linarith [hw.1],
        by dsimp [mid] at hw; linarith [hw.2]⟩]
      exact hsad_u₁
    exact quadLoss_betaHat_lt_of_ne hgp hlim (hτ_dep.le.trans hu₁.1) hlt_u.le hne_u
  have hβ_next : betaHat τ_next = (s2sState X y (k + 1)).β := by
    obtain ⟨ε₁, hε₁_pos, hdwell_next⟩ := h_dwell_next
    set b' := betaHat τ_next
    set s' := (s2sState X y (k + 1)).s
    have hconst_b' : ∀ u ∈ Set.Icc τ_next (τ_next + ε₁), betaHat u = b' :=
      fun u hu ↦ (hdwell_next u hu).1
    have hs_shift : limitDual X y tHat betaHat (τ_next + ε₁) =
        s' - ε₁ • quadGrad X y b' := by
      have hl := limitDual_eq_of_const_betaHat hlim (hτ_dep.trans hlt_next).le
        (by linarith) hconst_b'
      rw [hs_const, add_sub_cancel_left] at hl
      exact hl
    have hsub0 := (subdifferential_l1Norm_iff s' b').1
      (hs_const ▸ limitDual_mem_subdifferential hlim (hτ_dep.trans hlt_next).le)
    have hbd_mem : limitDual X y tHat betaHat (τ_next + ε₁) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) b' := by
      have h_nn : 0 ≤ τ_next + ε₁ := by linarith [hτ_dep, hlt_next]
      rw [← (hdwell_next (τ_next + ε₁) ⟨by linarith, le_rfl⟩).1]
      exact limitDual_mem_subdifferential hlim h_nn
    have hsub1 := (subdifferential_l1Norm_iff (s' - ε₁ • quadGrad X y b') b').1
      (hs_shift ▸ hbd_mem)
    have hb'_mem : b' ∈ algConstraintSet s' := by
      rw [mem_algConstraintSet_iff]
      intro i
      exact ⟨(hsub0 i).2.2.2.1, (hsub0 i).2.2.2.2.1, fun h1 hm1 ↦
        (hsub0 i).2.2.2.2.2
          ⟨lt_of_le_of_ne (hsub0 i).1.1 (Ne.symm hm1), lt_of_le_of_ne (hsub0 i).1.2 h1⟩⟩
    have hb'_min : IsMinOn (quadLoss X y) (algConstraintSet s') b' := by
      refine ((isMinOn_algConstraintSet_iff_kkt X y s' b').2 ⟨hb'_mem, fun i ↦ ?_⟩).2
      have hcoord : (s' - ε₁ • quadGrad X y b') i = s' i - ε₁ * quadGrad X y b' i := rfl
      refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, fun hne0 ↦ ?_⟩
      · have hle1 : s' i - ε₁ * quadGrad X y b' i ≤ 1 := hcoord ▸ (hsub1 i).1.2
        rw [h1] at hle1
        by_contra hneg; push Not at hneg; nlinarith
      · have hge_m1 : -1 ≤ s' i - ε₁ * quadGrad X y b' i := hcoord ▸ (hsub1 i).1.1
        rw [hm1] at hge_m1
        by_contra hpos; push Not at hpos; nlinarith
      · exact ((isSaddlePoint_iff X y b').1
          (hdwell_next τ_next ⟨le_rfl, by linarith⟩).2 i).resolve_left hne0
    have inv_next := s2sState_invariants hgp y (k + 1)
    have hgrad_k : quadGrad X y (s2sState X y k).β ≠ 0 :=
      ((s2s_terminates_and_props hgp y).2.2.1 k hk).1
    have hsucc := s2sState_succ X y k
    dsimp only at hsucc
    rw [ite_eq_right hgrad_k] at hsucc
    have hβ_succ_eq : (s2sState X y (k + 1)).β = constrainedQuadMin X y s' := by
      dsimp [s']
      rw [hsucc]
    rw [hβ_succ_eq]
    exact eq_constrainedQuadMin_of_isMinOn X y inv_next.2.2.2.1 hb'_mem hb'_min
  exact ⟨hlt_next, hβ_next, ht_const τ_next ⟨hlt_next.le, le_rfl⟩, hs_const, ht_const,
    hstrict_anti, ⟨F_k, hFk_sub, hFk_card, hclass_ode⟩, hae_icc, hint_ode⟩

/-! ### 3. Recursive Construction of Arrival/Departure Times and Theorem 2 -/

private noncomputable def rescaledArrivalAux {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let τ_arr := rescaledArrivalAux X y betaHat k
    let Δ := stepGap X y (s2sState X y k).β (s2sState X y k).s
    sInf (dwellAfter X y betaHat (τ_arr + Δ))

private noncomputable def rescaledLeaveAux {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  rescaledArrivalAux X y betaHat k + stepGap X y (s2sState X y k).β (s2sState X y k).s

private lemma rescaledArrivalAux_props {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    ∀ m ≤ s2sNumSteps X y,
      0 ≤ rescaledArrivalAux X y betaHat m ∧
        betaHat (rescaledArrivalAux X y betaHat m) = (s2sState X y m).β ∧
        tHat (rescaledArrivalAux X y betaHat m) = (s2sState X y m).t ∧
        limitDual X y tHat betaHat (rescaledArrivalAux X y betaHat m) = (s2sState X y m).s := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨le_rfl, hlim.betaHat_zero, hlim.tHat_zero, limitDual_zero X y tHat betaHat⟩
  | succ k ih =>
    intro hsucc_le
    have hk_lt : k < s2sNumSteps X y := Nat.lt_of_succ_le hsucc_le
    obtain ⟨hτ_nn, hβ_k, ht_k, hs_k⟩ := ih hk_lt.le
    have hplat := plateau_holds_and_departs hgp hlim hk_lt hτ_nn hβ_k ht_k hs_k
    have hτ_dep_pos : 0 < rescaledLeaveAux X y betaHat k :=
      lt_of_le_of_lt hτ_nn hplat.1
    have hβ_dep : betaHat (rescaledLeaveAux X y betaHat k) = (s2sState X y k).β :=
      (hplat.2.1 _ ⟨hplat.1.le, le_rfl⟩).1
    have horb := heteroclinic_arrives_at_next_saddle hgp hlim hk_lt hτ_dep_pos hβ_dep
      hplat.2.2.1 hplat.2.2.2.1 hplat.2.2.2.2
    change 0 ≤ sInf (dwellAfter X y betaHat (rescaledLeaveAux X y betaHat k)) ∧ _
    exact ⟨(hτ_dep_pos.trans horb.1).le, horb.2.1, horb.2.2.1, horb.2.2.2.1⟩

/-- Complete saddle-plateau and heteroclinic-orbit decomposition of a limiting rescaled trajectory
`(tHat, betaHat)` into `p = s2sNumSteps X y` transitions between the Algorithm 1 saddles. -/
structure RescaledTrajectoryDecomposition {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (tHat : ℝ → ℝ)
    (betaHat : ℝ → EuclideanSpace ℝ (Fin d))
    (τArrive : Fin (s2sNumSteps X y + 1) → ℝ)
    (τLeave : Fin (s2sNumSteps X y) → ℝ) : Prop where
  /-- Initial arrival time `τ'_0 = 0`. -/
  arrive_zero : τArrive 0 = 0
  /-- Strict interleaving `τ'_k < τ_{k+1} < τ'_{k+1}` for every `0 ≤ k < p`. -/
  interleaved : ∀ k : Fin (s2sNumSteps X y),
    τArrive k.castSucc < τLeave k ∧ τLeave k < τArrive k.succ
  /-- Saddle plateau regime on `[τ'_k, τ_{k+1}]` for `0 ≤ k < p`: `betaHat = β_k`, unit-speed
  clock `tHat`, and constant loss `L(betaHat τ) = L(β_k)`. -/
  saddle_plateau : ∀ (k : Fin (s2sNumSteps X y)), ∀ τ ∈ Set.Icc (τArrive k.castSucc) (τLeave k),
    betaHat τ = (s2sState X y k.1).β ∧
      tHat τ = (s2sState X y k.1).t + (τ - τArrive k.castSucc) ∧
      quadLoss X y (betaHat τ) = quadLoss X y (s2sState X y k.1).β
  /-- Terminal saddle plateau on `[τ'_p, +∞)`: `betaHat = betaStarL1 X y`, unit-speed clock
  `tHat`, and constant globally minimal loss. -/
  terminal_plateau : ∀ τ ≥ τArrive (Fin.last (s2sNumSteps X y)),
    betaHat τ = betaStarL1 X y ∧
      tHat τ = (s2sState X y (s2sNumSteps X y)).t +
        (τ - τArrive (Fin.last (s2sNumSteps X y))) ∧
      quadLoss X y (betaHat τ) = quadLoss X y (betaStarL1 X y)
  /-- Subsequence-independent jump-time matching `tHat τ = t_{k+1}` across `[τ_{k+1}, τ'_{k+1}]`
  (in particular `tHat (τLeave k) = tHat (τArrive k.succ) = t_{k+1}`). -/
  orbit_tHat_eq : ∀ (k : Fin (s2sNumSteps X y)),
    ∀ τ ∈ Set.Icc (τLeave k) (τArrive k.succ), tHat τ = (s2sState X y (k.1 + 1)).t
  /-- Strict decrease of `quadLoss X y ∘ betaHat` along each heteroclinic orbit
  `[τ_{k+1}, τ'_{k+1}]`. -/
  orbit_loss_strictAntiOn : ∀ (k : Fin (s2sNumSteps X y)),
    StrictAntiOn (fun τ ↦ quadLoss X y (betaHat τ)) (Set.Icc (τLeave k) (τArrive k.succ))
  /-- Classical heteroclinic ODE outside at most `2^d` isolated critical-point hits in
  `(τ_{k+1}, τ'_{k+1})`, with explicit nonzero denominator guard `r ≠ 0`. -/
  orbit_hasDerivAt : ∀ (k : Fin (s2sNumSteps X y)),
    ∃ F_k : Finset ℝ,
      (F_k : Set ℝ) ⊆ Set.Ioo (τLeave k) (τArrive k.succ) ∧
        F_k.card ≤ 2 ^ d ∧
        ∀ τ ∈ Set.Ioo (τLeave k) (τArrive k.succ), τ ∉ F_k →
          let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
          r ≠ 0 ∧ HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧ HasDerivAt tHat 0 τ
  /-- Almost-everywhere normalized Hadamard gradient ODE on `[τ_{k+1}, τ'_{k+1}]` with explicit
  nonzero denominator guard. -/
  orbit_deriv_ae : ∀ (k : Fin (s2sNumSteps X y)),
    ∀ᵐ τ ∂volume.restrict (Set.Icc (τLeave k) (τArrive k.succ)),
      let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
      r ≠ 0 ∧ deriv betaHat τ = -‖r‖⁻¹ • r ∧ deriv tHat τ = 0
  /-- Integral form of the heteroclinic ODE across `[τ_{k+1}, τ'_{k+1}]`. -/
  orbit_integral_eq : ∀ (k : Fin (s2sNumSteps X y)),
    ∀ τ ∈ Set.Icc (τLeave k) (τArrive k.succ),
      betaHat τ - betaHat (τLeave k) =
        ∫ s in (τLeave k)..τ,
          (-‖hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))‖⁻¹ •
            hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s)))

/-- Characterization of any rescaled subsequence limit `(tHat, betaHat)` under `GeneralPosition X`
as a alternating sequence of Algorithm 1 saddle plateaus and normalized Hadamard heteroclinic
orbits, together with uniform convergence on `[0, T]` for every `T ≥ 0`. -/
theorem rescaled_time_convergence {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    ∃ (τArrive : Fin (s2sNumSteps X y + 1) → ℝ) (τLeave : Fin (s2sNumSteps X y) → ℝ),
      RescaledTrajectoryDecomposition X y tHat betaHat τArrive τLeave ∧
        ∀ T ≥ (0 : ℝ),
          TendstoUniformlyOn (fun k τ ↦ slowBeta X y (α (φ k)) τ) betaHat atTop (Set.Icc 0 T) := by
  set p := s2sNumSteps X y
  let τArrive : Fin (p + 1) → ℝ := fun m ↦ rescaledArrivalAux X y betaHat m.1
  let τLeave : Fin p → ℝ := fun k ↦ rescaledLeaveAux X y betaHat k.1
  have hstep_all : ∀ k : Fin p,
      τArrive k.castSucc < τLeave k ∧
      τLeave k < τArrive k.succ ∧
      (∀ τ ∈ Set.Icc (τArrive k.castSucc) (τLeave k),
        betaHat τ = (s2sState X y k.1).β ∧
          tHat τ = (s2sState X y k.1).t + (τ - τArrive k.castSucc) ∧
          quadLoss X y (betaHat τ) = quadLoss X y (s2sState X y k.1).β) ∧
      (∀ τ ∈ Set.Icc (τLeave k) (τArrive k.succ), tHat τ = (s2sState X y (k.1 + 1)).t) ∧
      StrictAntiOn (fun τ ↦ quadLoss X y (betaHat τ)) (Set.Icc (τLeave k) (τArrive k.succ)) ∧
      (∃ F_k : Finset ℝ,
        (F_k : Set ℝ) ⊆ Set.Ioo (τLeave k) (τArrive k.succ) ∧
          F_k.card ≤ 2 ^ d ∧
          ∀ τ ∈ Set.Ioo (τLeave k) (τArrive k.succ), τ ∉ F_k →
            let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
            r ≠ 0 ∧ HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧ HasDerivAt tHat 0 τ) ∧
      (∀ᵐ τ ∂volume.restrict (Set.Icc (τLeave k) (τArrive k.succ)),
        let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
        r ≠ 0 ∧ deriv betaHat τ = -‖r‖⁻¹ • r ∧ deriv tHat τ = 0) ∧
      (∀ τ ∈ Set.Icc (τLeave k) (τArrive k.succ),
        betaHat τ - betaHat (τLeave k) =
          ∫ s in (τLeave k)..τ,
            (-‖hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))‖⁻¹ •
              hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s)))) := by
    intro k
    obtain ⟨hτ_nn, hβ_k, ht_k, hs_k⟩ := rescaledArrivalAux_props hgp hlim k.1 k.2.le
    have hplat := plateau_holds_and_departs hgp hlim k.2 hτ_nn hβ_k ht_k hs_k
    have hτ_dep_pos : 0 < τLeave k := lt_of_le_of_lt hτ_nn hplat.1
    have hβ_dep : betaHat (τLeave k) = (s2sState X y k.1).β :=
      (hplat.2.1 (τLeave k) ⟨hplat.1.le, le_rfl⟩).1
    have horb := heteroclinic_arrives_at_next_saddle hgp hlim k.2 hτ_dep_pos hβ_dep
      hplat.2.2.1 hplat.2.2.2.1 hplat.2.2.2.2
    exact ⟨hplat.1, horb.1, hplat.2.1, horb.2.2.2.2.1, horb.2.2.2.2.2.1,
      horb.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2.2⟩
  have hterm_plat : ∀ τ ≥ τArrive (Fin.last p),
      betaHat τ = betaStarL1 X y ∧
        tHat τ = (s2sState X y p).t + (τ - τArrive (Fin.last p)) ∧
        quadLoss X y (betaHat τ) = quadLoss X y (betaStarL1 X y) := by
    obtain ⟨hτp_nn, hβ_p, ht_p, _⟩ := rescaledArrivalAux_props hgp hlim p le_rfl
    have hmin_p : IsMinOn (quadLoss X y) univ (betaStarL1 X y) :=
      betaStarL1_isMinOn_quadLoss hgp y
    have hconst_tail : ∀ u ≥ τArrive (Fin.last p), betaHat u = betaStarL1 X y := by
      intro u hu
      by_contra hne
      have hne' : betaHat (τArrive (Fin.last p)) ≠ betaHat u := by
        change betaHat (rescaledArrivalAux X y betaHat p) ≠ betaHat u
        rw [hβ_p, ← betaStarL1_def]
        exact Ne.symm hne
      have hlt := quadLoss_betaHat_lt_of_ne hgp hlim hτp_nn hu hne'
      change quadLoss X y (betaHat u) < quadLoss X y (betaHat (rescaledArrivalAux X y betaHat p))
        at hlt
      rw [hβ_p, ← betaStarL1_def] at hlt
      exact not_le.2 hlt (hmin_p (Set.mem_univ _))
    intro τ hτ
    have hb_eq := hconst_tail τ hτ
    have ht_eq : tHat τ = (s2sState X y p).t + (τ - τArrive (Fin.last p)) := by
      have hsub := tHat_sub_eq_of_const_betaHat hlim hτp_nn hτ
        (fun u hu ↦ hconst_tail u hu.1)
      change tHat τ - tHat (rescaledArrivalAux X y betaHat p) =
        τ - τArrive (Fin.last p) at hsub
      linarith [ht_p]
    exact ⟨hb_eq, ht_eq, congrArg (quadLoss X y) hb_eq⟩
  refine ⟨τArrive, τLeave,
    { arrive_zero := rfl
      interleaved := fun k ↦ ⟨(hstep_all k).1, (hstep_all k).2.1⟩
      saddle_plateau := fun k ↦ (hstep_all k).2.2.1
      terminal_plateau := hterm_plat
      orbit_tHat_eq := fun k ↦ (hstep_all k).2.2.2.1
      orbit_loss_strictAntiOn := fun k ↦ (hstep_all k).2.2.2.2.1
      orbit_hasDerivAt := fun k ↦ (hstep_all k).2.2.2.2.2.1
      orbit_deriv_ae := fun k ↦ (hstep_all k).2.2.2.2.2.2.1
      orbit_integral_eq := fun k ↦ (hstep_all k).2.2.2.2.2.2.2 },
    hlim.tendstoUniformlyOn_betaHat⟩

/-- Standalone subsequence extraction + saddle-to-saddle heteroclinic convergence starting directly
from any initialization sequence `α : ℕ → ℝ` converging to `0⁺` under `GeneralPosition X`. -/
theorem exists_rescaled_time_convergence {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d))
      (τArrive : Fin (s2sNumSteps X y + 1) → ℝ) (τLeave : Fin (s2sNumSteps X y) → ℝ),
      RescaledSubseqLimit X y α φ tHat betaHat ∧
      RescaledTrajectoryDecomposition X y tHat betaHat τArrive τLeave ∧
      ∀ T ≥ (0 : ℝ),
        TendstoUniformlyOn (fun k τ ↦ slowBeta X y (α (φ k)) τ) betaHat atTop (Set.Icc 0 T) := by
  obtain ⟨φ, tHat, betaHat, hlim⟩ := exists_rescaledSubseqLimit X y hα
  obtain ⟨τArrive, τLeave, hdec, hunif⟩ := rescaled_time_convergence hgp hlim
  exact ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, hunif⟩

/-! ### 4. Proof Counterexample: Supremum vs. Infimum Formula for `τ_k` -/

/-- Monotonicity `τArrive a ≤ τArrive b` for `a ≤ b` in any `RescaledTrajectoryDecomposition`. -/
theorem RescaledTrajectoryDecomposition.monotone_arrive {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    {τArrive : Fin (s2sNumSteps X y + 1) → ℝ} {τLeave : Fin (s2sNumSteps X y) → ℝ}
    (hdec : RescaledTrajectoryDecomposition X y tHat betaHat τArrive τLeave) :
    StrictMono τArrive := by
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  exact (hdec.interleaved k).1.trans (hdec.interleaved k).2

/-- General refutation and repair of the departure-time formula in the proof of Theorem 2:
for every step `k : Fin (s2sNumSteps X y)` and `t_next = (s2sState X y (k.1 + 1)).t`,
`sSup {τ ≥ 0 | tHat τ ≤ t_next} = τArrive k.succ` whereas
`sInf {τ ≥ 0 | tHat τ = t_next} = τLeave k < τArrive k.succ`, and `betaHat` is constant on a
positive right-neighborhood `[τArrive k.succ, τArrive k.succ + δ₀]` (`δ₀ > 0`), refuting the claim
that `betaHat` cannot remain constant on `(sup {τ | tHat τ ≤ t_next}, sup ... + ε)`. -/
theorem erratum_thm2_proof_sup_eq_arrival_gt_leave {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {τArrive : Fin (s2sNumSteps X y + 1) → ℝ} {τLeave : Fin (s2sNumSteps X y) → ℝ}
    (hdec : RescaledTrajectoryDecomposition X y tHat betaHat τArrive τLeave)
    (k : Fin (s2sNumSteps X y)) :
    let t_next := (s2sState X y (k.1 + 1)).t
    let S_le : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ tHat τ ≤ t_next}
    let S_eq : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ tHat τ = t_next}
    S_le.Nonempty ∧ BddAbove S_le ∧ S_eq.Nonempty ∧ BddBelow S_eq ∧
      sSup S_le = τArrive k.succ ∧
      sInf S_eq = τLeave k ∧
      sInf S_eq < sSup S_le ∧
      ∃ δ₀ > (0 : ℝ), ∀ τ ∈ Set.Icc (sSup S_le) (sSup S_le + δ₀),
        betaHat τ = (s2sState X y (k.1 + 1)).β := by
  intro t_next S_le S_eq
  have hmono_arr := hdec.monotone_arrive
  have h0_le_arr : ∀ m : Fin (s2sNumSteps X y + 1), 0 ≤ τArrive m := fun m ↦ by
    rw [← hdec.arrive_zero]
    exact hmono_arr.monotone (Fin.zero_le m)
  have h0_le_leave : 0 ≤ τLeave k :=
    (h0_le_arr k.castSucc).trans (hdec.interleaved k).1.le
  have h0_le_succ : 0 ≤ τArrive k.succ :=
    h0_le_leave.trans (hdec.interleaved k).2.le
  have ht_leave : tHat (τLeave k) = t_next :=
    hdec.orbit_tHat_eq k (τLeave k) ⟨le_rfl, (hdec.interleaved k).2.le⟩
  have ht_succ : tHat (τArrive k.succ) = t_next :=
    hdec.orbit_tHat_eq k (τArrive k.succ) ⟨(hdec.interleaved k).2.le, le_rfl⟩
  have hgt_after_succ : ∀ τ > τArrive k.succ, t_next < tHat τ := by
    intro τ hτ_gt
    by_cases hkp : k.1 + 1 < s2sNumSteps X y
    · let k' : Fin (s2sNumSteps X y) := ⟨k.1 + 1, hkp⟩
      have hcast_eq : k'.castSucc = k.succ := by ext; rfl
      rcases le_or_gt τ (τLeave k') with hle_l | hgt_l
      · have hplat := (hdec.saddle_plateau k' τ ⟨hcast_eq ▸ hτ_gt.le, hle_l⟩).2.1
        rw [hcast_eq] at hplat
        dsimp [k', t_next] at hplat ⊢
        linarith
      · have hplat_end := (hdec.saddle_plateau k' (τLeave k')
          ⟨(hdec.interleaved k').1.le, le_rfl⟩).2.1
        have hmono_t := hlim.monotone_tHat hgt_l.le
        have hdiff_pos : 0 < τLeave k' - τArrive k'.castSucc :=
          sub_pos.2 (hdec.interleaved k').1
        have ht_k' : (s2sState X y k'.1).t = t_next := rfl
        rw [ht_k'] at hplat_end
        linarith
    · have hk_eq : k.1 + 1 = s2sNumSteps X y := by omega
      have hsucc_last : k.succ = Fin.last (s2sNumSteps X y) := by ext; exact hk_eq
      have hge_last : τArrive (Fin.last (s2sNumSteps X y)) ≤ τ := by
        rw [← hsucc_last]; exact hτ_gt.le
      have hterm := (hdec.terminal_plateau τ hge_last).2.1
      have ht_last_eq : (s2sState X y (s2sNumSteps X y)).t = t_next := by
        dsimp [t_next]; rw [hk_eq]
      have harr_last_eq : τArrive (Fin.last (s2sNumSteps X y)) = τArrive k.succ := by
        rw [hsucc_last]
      rw [ht_last_eq, harr_last_eq] at hterm
      linarith
  have hlt_before_leave : ∀ τ : ℝ, 0 ≤ τ → τ < τLeave k → tHat τ < t_next := by
    intro τ hτ0 hτ_lt
    rcases le_or_gt (τArrive k.castSucc) τ with hge_arr | hlt_arr
    · have hplat := (hdec.saddle_plateau k τ ⟨hge_arr, hτ_lt.le⟩).2.1
      have hplat_end := (hdec.saddle_plateau k (τLeave k)
        ⟨(hdec.interleaved k).1.le, le_rfl⟩).2.1
      rw [ht_leave] at hplat_end
      linarith
    · have hmono_t := hlim.monotone_tHat hlt_arr.le
      have hplat0 := (hdec.saddle_plateau k (τArrive k.castSucc)
        ⟨le_rfl, (hdec.interleaved k).1.le⟩).2.1
      have hplat_end := (hdec.saddle_plateau k (τLeave k)
        ⟨(hdec.interleaved k).1.le, le_rfl⟩).2.1
      rw [ht_leave] at hplat_end
      have hdiff_pos : 0 < τLeave k - τArrive k.castSucc :=
        sub_pos.2 (hdec.interleaved k).1
      linarith
  have hSle_ne : S_le.Nonempty := ⟨τArrive k.succ, h0_le_succ, ht_succ.le⟩
  have hSle_bdd : BddAbove S_le := ⟨τArrive k.succ, fun τ hτ ↦ by
    by_contra hgt
    exact not_lt.2 hτ.2 (hgt_after_succ τ (lt_of_not_ge hgt))⟩
  have hsup_eq : sSup S_le = τArrive k.succ :=
    le_antisymm (csSup_le hSle_ne fun τ hτ ↦ by
      by_contra hgt
      exact not_lt.2 hτ.2 (hgt_after_succ τ (lt_of_not_ge hgt)))
      (le_csSup hSle_bdd ⟨h0_le_succ, ht_succ.le⟩)
  have hSeq_ne : S_eq.Nonempty := ⟨τLeave k, h0_le_leave, ht_leave⟩
  have hSeq_bdd : BddBelow S_eq := ⟨τLeave k, fun τ hτ ↦ by
    by_contra hlt
    exact (hlt_before_leave τ hτ.1 (lt_of_not_ge hlt)).ne hτ.2⟩
  have hinf_eq : sInf S_eq = τLeave k :=
    le_antisymm (csInf_le hSeq_bdd ⟨h0_le_leave, ht_leave⟩)
      (le_csInf hSeq_ne fun τ hτ ↦ by
        by_contra hlt
        exact (hlt_before_leave τ hτ.1 (lt_of_not_ge hlt)).ne hτ.2)
  have hconst_right : ∃ δ₀ > (0 : ℝ), ∀ τ ∈ Set.Icc (τArrive k.succ) (τArrive k.succ + δ₀),
      betaHat τ = (s2sState X y (k.1 + 1)).β := by
    by_cases hkp : k.1 + 1 < s2sNumSteps X y
    · let k' : Fin (s2sNumSteps X y) := ⟨k.1 + 1, hkp⟩
      have hcast_eq : k'.castSucc = k.succ := by ext; rfl
      refine ⟨τLeave k' - τArrive k.succ, sub_pos.2 (hcast_eq ▸ (hdec.interleaved k').1),
        fun τ hτ ↦ ?_⟩
      exact (hdec.saddle_plateau k' τ ⟨hcast_eq ▸ hτ.1, by linarith [hτ.2]⟩).1
    · have hk_eq : k.1 + 1 = s2sNumSteps X y := by omega
      have hsucc_last : k.succ = Fin.last (s2sNumSteps X y) := by ext; exact hk_eq
      refine ⟨1, zero_lt_one, fun τ hτ ↦ ?_⟩
      have hge_last : τArrive (Fin.last (s2sNumSteps X y)) ≤ τ := by
        rw [← hsucc_last]; exact hτ.1
      have ht := (hdec.terminal_plateau τ hge_last).1
      rwa [betaStarL1_def, ← hk_eq] at ht
  refine ⟨hSle_ne, hSle_bdd, hSeq_ne, hSeq_bdd, hsup_eq, hinf_eq, ?_, ?_⟩
  · rw [hinf_eq, hsup_eq]
    exact (hdec.interleaved k).2
  · rw [hsup_eq]
    exact hconst_right

/-- Concrete instantiation of the Theorem 2 proof counterexample on the genuine 2D domain object
`(example2dMatrix, example2dY)` at the first jump `t₁ = 10`: along an extracted subsequence of
`α m = (m + 2 : ℝ)⁻¹ → 0⁺`, `sInf {τ ≥ 0 | tHat τ = 10} = 10 < sSup {τ ≥ 0 | tHat τ ≤ 10}`, and
`betaHat` is constant (`= (1/5, 0)`) on a positive right-interval starting at `sSup`. -/
theorem erratum_thm2_proof_example2d :
    ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin 2)),
      RescaledSubseqLimit example2dMatrix example2dY (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) φ
        tHat betaHat ∧
      sInf {τ : ℝ | 0 ≤ τ ∧ tHat τ = 10} = 10 ∧
      10 < sSup {τ : ℝ | 0 ≤ τ ∧ tHat τ ≤ 10} ∧
      ∃ δ₀ > (0 : ℝ),
        ∀ τ ∈ Set.Icc (sSup {τ : ℝ | 0 ≤ τ ∧ tHat τ ≤ 10})
            (sSup {τ : ℝ | 0 ≤ τ ∧ tHat τ ≤ 10} + δ₀),
          betaHat τ = WithLp.toLp 2 ![(1 / 5 : ℝ), 0] := by
  have hgp := generalPosition_example2dMatrix
  have hα : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ Set.mem_Ioi.2 (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  obtain ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, _⟩ :=
    exists_rescaled_time_convergence hgp example2dY hα
  have hex := s2sState_example2d
  have hp3 : s2sNumSteps example2dMatrix example2dY = 3 := hex.2.2.2.2.2.2.2.2.2.2
  let k₀ : Fin (s2sNumSteps example2dMatrix example2dY) := ⟨0, by omega⟩
  have herr := erratum_thm2_proof_sup_eq_arrival_gt_leave hlim hdec k₀
  dsimp only [k₀] at herr
  rw [hex.2.1, hex.2.2.1] at herr
  have hleave0_eq : τLeave k₀ = 10 := by
    have hplat := (hdec.saddle_plateau k₀ (τLeave k₀)
      ⟨(hdec.interleaved k₀).1.le, le_rfl⟩).2.1
    have ht_eq := hdec.orbit_tHat_eq k₀ (τLeave k₀) ⟨le_rfl, (hdec.interleaved k₀).2.le⟩
    have harr0 : τArrive k₀.castSucc = 0 := hdec.arrive_zero
    have ht0 : (s2sState example2dMatrix example2dY k₀.1).t = 0 := rfl
    have ht1 : (s2sState example2dMatrix example2dY (k₀.1 + 1)).t = 10 := hex.2.1
    rw [harr0, ht0] at hplat
    rw [ht1] at ht_eq
    linarith
  refine ⟨φ, tHat, betaHat, hlim, herr.2.2.2.2.2.1.trans hleave0_eq, ?_, herr.2.2.2.2.2.2.2⟩
  have hlt := herr.2.2.2.2.2.2.1
  rwa [herr.2.2.2.2.2.1, hleave0_eq] at hlt

end Papers.arxiv_2304_00488
