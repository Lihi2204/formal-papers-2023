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

public import Papers.arxiv_2301_11594.NFunctionTheory

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Principal Parts of $N$-Functions

Formalization of the general principal-part results in Section 3.2 (`\label{principaldef}`,
lines 457–500) of Gerhard
Schindl, *On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

## Main declarations

* `IsPrincipalPart`, `isPrincipalPart_def`, `isPrincipalPart_iff`: principal-part relation
  `∃ t₀ > 0, ∀ t ≥ t₀, Q t = F t`.
* `counterexample_princthm_zero_repr`: counterexample `Q t = 1 + t ^ 2` showing that a convex
  nonnegative superlinear function on `[0, ∞)` need not vanish anywhere on `[0, ∞)`.
* `principalPart_exists`, `principalPart_exists_of_exists_zero`: existence of an $N$-function
  with prescribed convex superlinear principal part (`Theorem \ref{princthm}`).
* `principalPart_equiv_bounds`: additive bounds and equivalence `F ∼_c Q`, `F ∼ Q`, `F / Q → 1`
  (`Proposition \ref{princprop}`).
* `tendsto_div_atTop_of_integral_rightContinuous`: converse superlinearity of integrals of
  unbounded monotone densities (`Remark \ref{convexdivrem}`).

## Source correspondence

* `Definition \ref{principaldef}`, `Theorem \ref{princthm}`, `Proposition \ref{princprop}`,
  `Remark \ref{convexdivrem}` (lines 457–500 of `Orlicz.tex`): `IsPrincipalPart`,
  `principalPart_exists`, `principalPart_exists_of_exists_zero`, `principalPart_equiv_bounds`,
  `tendsto_div_atTop_of_integral_rightContinuous`.

## Formalization Notes

* `\label{princthm}` (`\eqref{Qrepr}`, lines 474–477 of `Orlicz.tex`, `arXiv:2301.11594`):
  The stated representation `Q(t) = ∫ a..t, q s` with `a ≥ 0` and `Q a = 0` assumes `Q` has a zero
  on `[0, ∞)`, which does not follow from convexity, nonnegativity, and `Q(t) / t → ∞` alone
  (`counterexample_princthm_zero_repr`: `Q t = 1 + t ^ 2`). The repaired theorem
  `principalPart_exists` constructs the $N$-function `F` unconditionally without requiring a zero of
  `Q`, while `principalPart_exists_of_exists_zero` retains the full representation when
  `∃ a ≥ 0, Q a = 0` and `ContinuousOn Q (Set.Ici 0)` hold.
-/

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2301_11594

section PrincipalPart

/-- A function `Q : ℝ → ℝ` is the *principal part* of `F : ℝ → ℝ` if `Q t = F t` for all
sufficiently large `t`. -/
def IsPrincipalPart (Q F : ℝ → ℝ) : Prop :=
  ∃ t₀ > 0, ∀ t ≥ t₀, Q t = F t
theorem isPrincipalPart_def (Q F : ℝ → ℝ) :
    IsPrincipalPart Q F = (∃ t₀ > 0, ∀ t ≥ t₀, Q t = F t) := rfl
@[simp, grind =] theorem isPrincipalPart_iff {Q F : ℝ → ℝ} :
    IsPrincipalPart Q F ↔ ∃ t₀ > 0, ∀ t ≥ t₀, Q t = F t := Iff.rfl

/-- Counterexample showing that a convex nonnegative function `Q` on `[0, ∞)` with
`Q t / t → +∞` need not vanish anywhere on `[0, ∞)`. -/
theorem counterexample_princthm_zero_repr :
    let Q : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    (∀ t ≥ 0, 0 ≤ Q t) ∧ ConvexOn ℝ (Set.Ici 0) Q ∧
      Tendsto (fun t ↦ Q t / t) atTop atTop ∧ ¬ ∃ a ≥ 0, Q a = 0 := by
  intro Q
  refine ⟨fun t _ ↦ by positivity, ?_, ?_, fun ⟨a, _, ha⟩ ↦ by nlinarith [sq_nonneg a]⟩
  · exact (convexOn_const (1 : ℝ) (convex_Ici (0 : ℝ))).add (convexOn_pow 2)
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Q, id_eq]; rw [le_div_iff₀ ht]; nlinarith

/-- **Existence of an N-function with a given convex superlinear principal part** (unconditional
without assuming a zero of `Q`): for any `Q : ℝ → ℝ` nonnegative and convex on `[0, ∞)` with
`Q t / t → +∞`, there exists an N-function `F` such that `IsPrincipalPart Q F` and
`nRightDeriv F t = nRightDeriv Q t` for all sufficiently large `t > 0`. -/
theorem principalPart_exists {Q : ℝ → ℝ} (hQ_nn : ∀ t ≥ 0, 0 ≤ Q t)
    (hQ_conv : ConvexOn ℝ (Set.Ici 0) Q) (hQ_sup : Tendsto (fun t ↦ Q t / t) atTop atTop) :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ IsPrincipalPart Q F ∧
      ∃ t₀ > 0, ∀ t ≥ t₀, nRightDeriv F t = nRightDeriv Q t := by
  let q := nRightDeriv Q
  have hmem : ∀ t : ℝ, 0 < t → t ∈ interior (Set.Ici (0 : ℝ)) := fun t ht ↦ by
    simpa [interior_Ici] using ht
  have hq_mono : MonotoneOn q (Set.Ioi 0) := fun a ha b hb hab ↦
    hQ_conv.monotoneOn_rightDeriv (hmem a ha) (hmem b hb) hab
  have hq_rc : ∀ t > 0, ContinuousWithinAt q (Set.Ici t) t := fun t ht ↦
    convexOn_continuousWithinAt_nRightDeriv hQ_conv (hmem t ht)
  have hq_deriv : ∀ t > 0, HasDerivWithinAt Q (q t) (Set.Ioi t) t := fun t ht ↦
    hQ_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (hmem t ht)
  have hslope_le : ∀ t > 1, (Q t - Q 1) / (t - 1) ≤ q t := fun t ht ↦ by
    have h1 := hQ_conv.slope_le_leftDeriv_of_mem_interior (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (hmem t (zero_lt_one.trans ht)) ht
    have h2 := hQ_conv.leftDeriv_le_rightDeriv_of_mem_interior (hmem t (zero_lt_one.trans ht))
    simpa [slope_def_field, q, nRightDeriv_apply] using h1.trans h2
  have hQ_top : Tendsto Q atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      div_le_self (hQ_nn t (zero_le_one.trans ht)) ht) hQ_sup
  have hq_top : Tendsto q atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hQ_sup.atTop_add (((tendsto_const_nhds (x := Q 1)).div_atTop tendsto_id).neg))
    filter_upwards [eventually_gt_atTop (1 : ℝ), hQ_top.eventually_ge_atTop (Q 1)] with t ht hQ1
    have h1 : (Q t - Q 1) / t ≤ (Q t - Q 1) / (t - 1) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 hQ1) (sub_pos.2 ht) (by linarith)
    rw [sub_div] at h1; exact h1.trans (hslope_le t ht)
  have hdiff_top : Tendsto (fun t ↦ t * q t - Q t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hq_top.atTop_add (tendsto_const_nhds (x := -Q 1)))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h1 := (div_le_iff₀ (sub_pos.2 ht)).1 (hslope_le t ht); linarith
  obtain ⟨t₀, ht₀_gt1, hQt₀_pos, hqt₀_pos, hdiff_pos⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and
      ((hQ_top.eventually_gt_atTop 0).and
        ((hq_top.eventually_gt_atTop 0).and (hdiff_top.eventually_gt_atTop 0)))).exists
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt1
  let p : ℝ := (t₀ * q t₀) / Q t₀ - 1
  have hp_pos : 0 < p := by dsimp [p]; rw [sub_pos, one_lt_div hQt₀_pos]; linarith
  let f : ℝ → ℝ := fun s ↦ if s < t₀ then q t₀ * (s / t₀) ^ p else q s
  have hf_rd : IsNFunctionRightDensity f := by
    refine ⟨fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_, ?_, fun s hs ↦ ?_, ?_⟩
    · rcases lt_or_ge s t₀ with hst | hst
      · have hcont : ContinuousAt (fun u : ℝ ↦ q t₀ * (u / t₀) ^ p) s :=
          continuousAt_const.mul ((Real.continuous_rpow_const hp_pos.le).comp
            (continuous_id.div_const t₀)).continuousAt
        have heq : f =ᶠ[𝓝 s] fun u ↦ q t₀ * (u / t₀) ^ p :=
          Filter.eventually_of_mem (Iio_mem_nhds hst) fun u (hu : u < t₀) ↦ by
            simp only [f, ite_eq_left_iff]; exact fun h ↦ absurd hu h
        exact (hcont.congr heq.symm).continuousWithinAt
      · exact (hq_rc s (ht₀_pos.trans_le hst)).congr
          (fun u hu ↦ by simp [f, not_lt.2 (hst.trans hu)]) (by simp [f, not_lt.2 hst])
    · simp only [f]; split_ifs with ha_lt hb_lt hb_lt
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ha ht₀_pos.le)
          (div_le_div_of_nonneg_right hab ht₀_pos.le) hp_pos.le) hqt₀_pos.le
      · have h1 := Real.rpow_le_one (div_nonneg ha ht₀_pos.le)
          ((div_le_one ht₀_pos).2 ha_lt.le) hp_pos.le
        exact (mul_le_of_le_one_right hqt₀_pos.le h1).trans
          (hq_mono ht₀_pos (ht₀_pos.trans_le (not_lt.1 hb_lt)) (not_lt.1 hb_lt))
      · exact absurd ((not_lt.1 ha_lt).trans hab) (not_le.2 hb_lt)
      · exact hq_mono (ht₀_pos.trans_le (not_lt.1 ha_lt)) (ht₀_pos.trans_le (not_lt.1 hb_lt)) hab
    · simp [f, ht₀_pos, hp_pos.ne']
    · simp only [f]; split_ifs with hst
      · exact mul_pos hqt₀_pos (Real.rpow_pos_of_pos (div_pos hs ht₀_pos) p)
      · exact lt_of_lt_of_le hqt₀_pos
          (hq_mono ht₀_pos (ht₀_pos.trans_le (not_lt.1 hst)) (not_lt.1 hst))
    · refine hq_top.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      simp [f, not_lt.2 ht]
  let F := nFunctionOfRightDensity f
  have hF_t₀ : F t₀ = Q t₀ := by
    dsimp only [F]
    rw [nFunctionOfRightDensity_of_nonneg f ht₀_pos.le]
    have hcongr : ∫ s in (0 : ℝ)..t₀, f s = ∫ s in (0 : ℝ)..t₀, (q t₀ / t₀ ^ p) * s ^ p := by
      refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
      rw [uIoo_of_le ht₀_pos.le] at hs
      simp only [f, hs.2, ↓reduceIte, Real.div_rpow hs.1.le ht₀_pos.le]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    have hp1 : p + 1 = t₀ * q t₀ / Q t₀ := by dsimp [p]; ring
    have hpow : t₀ ^ (p + 1) / t₀ ^ p = t₀ := by
      rw [Real.rpow_add ht₀_pos, Real.rpow_one,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht₀_pos p).ne']
    calc
      q t₀ / t₀ ^ p * (t₀ ^ (p + 1) / (p + 1)) = q t₀ * (t₀ ^ (p + 1) / t₀ ^ p) / (p + 1) := by
        ring
      _ = q t₀ * t₀ / (t₀ * q t₀ / Q t₀) := by rw [hpow, hp1]
      _ = Q t₀ := by field_simp [hQt₀_pos.ne', hqt₀_pos.ne', ht₀_pos.ne']
  have hFQ : ∀ t ≥ t₀, Q t = F t := fun t ht ↦ by
    have hint_q : IntervalIntegrable q volume t₀ t :=
      (hq_mono.mono fun _ hs ↦ ht₀_pos.trans_le (uIcc_of_le ht ▸ hs).1).intervalIntegrable
    have hQ_sub : ∫ s in t₀..t, q s = Q t - Q t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
        (hQ_conv.continuousOn_interior.mono fun _ hs ↦ hmem _ (ht₀_pos.trans_le hs.1))
        (fun _ hs ↦ hq_deriv _ (ht₀_pos.trans hs.1)) hint_q
    have hF_sub : F t = F t₀ + ∫ s in t₀..t, q s := by
      dsimp only [F]
      rw [nFunctionOfRightDensity_of_nonneg f (ht₀_pos.le.trans ht),
        nFunctionOfRightDensity_of_nonneg f ht₀_pos.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_rd.intervalIntegrable le_rfl ht₀_pos.le)
          (hf_rd.intervalIntegrable ht₀_pos.le (ht₀_pos.le.trans ht))]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs; simp [f, not_lt.2 hs.1]
    linarith
  refine ⟨F, hf_rd.isNFunction, ⟨t₀, ht₀_pos, hFQ⟩, t₀, ht₀_pos, fun t ht ↦ ?_⟩
  rw [hf_rd.nRightDeriv_eq (ht₀_pos.le.trans ht)]
  change f t = q t
  simp [f, not_lt.2 ht]

/-- Repaired principal-part theorem when a zero `a ≥ 0` with `Q a = 0` and continuity on
`[0, ∞)` are additionally assumed. -/
theorem principalPart_exists_of_exists_zero {Q : ℝ → ℝ} (hQ_nn : ∀ t ≥ 0, 0 ≤ Q t)
    (hQ_conv : ConvexOn ℝ (Set.Ici 0) Q) (hQ_cont : ContinuousOn Q (Set.Ici 0))
    (hQ_sup : Tendsto (fun t ↦ Q t / t) atTop atTop) (hzero : ∃ a ≥ 0, Q a = 0) :
    ∃ a ≥ 0, Q a = 0 ∧ (∀ t ≥ a, Q t = ∫ s in a..t, nRightDeriv Q s) ∧
      ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ IsPrincipalPart Q F ∧
        ∃ t₀ > a, 0 < t₀ ∧ ∀ t ≥ t₀, nRightDeriv F t = nRightDeriv Q t := by
  obtain ⟨a, ha, hQa⟩ := hzero
  have hQ_int : ∀ t ≥ a, Q t = ∫ s in a..t, nRightDeriv Q s := fun t ht ↦ by
    have hcont : ContinuousOn Q (Set.Icc a t) := hQ_cont.mono fun _ hs ↦ ha.trans hs.1
    have hderiv : ∀ x ∈ Set.Ioo a t, HasDerivWithinAt Q (nRightDeriv Q x) (Set.Ioi x) x :=
      fun _ hx ↦ hQ_conv.hasDerivWithinAt_rightDeriv_of_mem_interior
        (by simpa [interior_Ici] using ha.trans_lt hx.1)
    have hq_nn : ∀ x ∈ Set.Ioo a t, 0 ≤ nRightDeriv Q x := fun x hx ↦ by
      have hx_int : x ∈ interior (Set.Ici (0 : ℝ)) := by
        simpa [interior_Ici] using ha.trans_lt hx.1
      have h1 := hQ_conv.slope_le_leftDeriv_of_mem_interior ha hx_int hx.1
      have h2 := hQ_conv.leftDeriv_le_rightDeriv_of_mem_interior hx_int
      have hslope_nn : 0 ≤ slope Q a x := by
        rw [slope_def_field, hQa, sub_zero]
        exact div_nonneg (hQ_nn x (ha.trans hx.1.le)) (sub_pos.2 hx.1).le
      exact hslope_nn.trans (h1.trans h2)
    have hint : IntervalIntegrable (nRightDeriv Q) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
        (intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv hq_nn)
    linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint]
  obtain ⟨F, hF, hprinc, t₀', ht₀', hderiv_eq⟩ := principalPart_exists hQ_nn hQ_conv hQ_sup
  exact ⟨a, ha, hQa, hQ_int, F, hF, hprinc, max t₀' (a + 1),
    by linarith [le_max_right t₀' (a + 1)], lt_of_lt_of_le ht₀' (le_max_left _ _),
    fun t ht ↦ hderiv_eq t ((le_max_left _ _).trans ht)⟩

/-- **Principal-part equivalence and uniform bounds**: for any nonnegative convex function `Q` on
`[0, ∞)` with `Q t / t → +∞` and any N-function `F` with `IsPrincipalPart Q F`, `Q` and `F`
differ by bounded constants on `[0, ∞)`, `F t / Q t → 1`, and both `OrliczEquivC F Q` and
`OrliczEquiv F Q` hold. -/
theorem principalPart_equiv_bounds {Q F : ℝ → ℝ} (hQ_nn : ∀ t ≥ 0, 0 ≤ Q t)
    (hQ_conv : ConvexOn ℝ (Set.Ici 0) Q) (hQ_sup : Tendsto (fun t ↦ Q t / t) atTop atTop)
    (hF : MeasureTheory.IsNFunction F) (hprinc : IsPrincipalPart Q F) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ t ≥ 0, Q t - C ≤ F t ∧ F t ≤ Q t + D) ∧
      Tendsto (fun t ↦ F t / Q t) atTop (𝓝 1) ∧ OrliczEquivC F Q ∧ OrliczEquiv F Q := by
  obtain ⟨t₀, ht₀, hFQ⟩ := hprinc
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht₀.le⟩
    hF.continuous.continuousOn
  have hQ_bdd : ∃ M₁ ≥ 0, ∀ t ∈ Set.Icc 0 t₀, Q t ≤ M₁ := by
    have hcont_top : ContinuousOn Q (Set.Icc (t₀ / 2) t₀) :=
      hQ_conv.continuousOn_interior.mono fun _ hs ↦ by
        simpa [interior_Ici] using lt_of_lt_of_le (half_pos ht₀) hs.1
    obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t₀ / 2, left_mem_Icc.2 (half_le_self ht₀.le)⟩ hcont_top
    refine ⟨max (max (Q 0) (Q (t₀ / 2))) (max 0 (Q x₁)),
      le_trans (le_max_left 0 (Q x₁)) (le_max_right _ _), fun t ht ↦ ?_⟩
    rcases le_or_gt t (t₀ / 2) with hlt | hgt
    · let s := t / (t₀ / 2)
      have hs0 : 0 ≤ s := div_nonneg ht.1 (half_pos ht₀).le
      have hs1 : s ≤ 1 := (div_le_one (half_pos ht₀)).2 hlt
      have hconv := hQ_conv.2 self_mem_Ici (mem_Ici.2 (half_pos ht₀).le)
        (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
      rw [show (1 - s) • (0 : ℝ) + s • (t₀ / 2) = t by
        simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t (half_pos ht₀).ne']
        at hconv
      have hle_max : (1 - s) * Q 0 + s * Q (t₀ / 2) ≤ max (Q 0) (Q (t₀ / 2)) :=
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hs1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)).trans_eq (by ring)
      exact hconv.trans (hle_max.trans (le_max_left _ _))
    · exact ((hx₁ ⟨hgt.le, ht.2⟩).trans (le_max_right 0 (Q x₁))).trans (le_max_right _ _)
  obtain ⟨M₁, _, hQ_le⟩ := hQ_bdd
  let C := max 1 M₁; let D := max 1 (max 0 (F x₂))
  have hCD : ∀ t ≥ 0, Q t - C ≤ F t ∧ F t ≤ Q t + D := fun t ht ↦ by
    rcases le_or_gt t t₀ with hlt | hgt
    · have h1 := (hQ_le t ⟨ht, hlt⟩).trans (le_max_right 1 M₁)
      have h2 := ((hx₂ ⟨ht, hlt⟩).trans (le_max_right 0 (F x₂))).trans (le_max_right 1 _)
      exact ⟨by linarith [hF.nonneg t], by linarith [hQ_nn t ht]⟩
    · rw [hFQ t hgt.le]
      exact ⟨by linarith [le_max_left (1 : ℝ) M₁], by linarith [le_max_left (1 : ℝ) (max 0 (F x₂))]⟩
  have hQ_top : Tendsto Q atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      div_le_self (hQ_nn t (zero_le_one.trans ht)) ht) hQ_sup
  exact ⟨⟨C, le_max_left _ _, D, le_max_left _ _, hCD⟩,
    (tendsto_div_one_of_abs_diff_le hQ_top hCD).2,
    ⟨⟨1, zero_lt_one, t₀, ht₀, fun t ht ↦ by rw [one_mul, hFQ t ht]⟩,
      ⟨1, zero_lt_one, t₀, ht₀, fun t ht ↦ by rw [one_mul, hFQ t ht]⟩⟩,
    ⟨⟨t₀, ht₀, 1, le_rfl, fun t ht ↦ by rw [one_mul, hFQ t ht]⟩,
      ⟨t₀, ht₀, 1, le_rfl, fun t ht ↦ by rw [one_mul, hFQ t ht]⟩⟩⟩

/-- If `Q t = ∫ s in a..t, q s` for all `t ≥ a` with `q` nondecreasing, nonnegative on `[a, ∞)`,
and tending to `+∞` at `+∞`, then `Q t / t → +∞` as `t → +∞`. (Right-continuity of `q` is not
needed for this growth bound.) -/
theorem tendsto_div_atTop_of_integral_rightContinuous {a : ℝ} {Q q : ℝ → ℝ}
    (hq_mono : MonotoneOn q (Set.Ici a)) (hq_nn : ∀ t ≥ a, 0 ≤ q t)
    (hq_top : Tendsto q atTop atTop) (hQ : ∀ t ≥ a, Q t = ∫ s in a..t, q s) :
    Tendsto (fun t ↦ Q t / t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((hq_top.comp (tendsto_id.atTop_div_const zero_lt_two)).atTop_div_const zero_lt_two)
  filter_upwards [eventually_ge_atTop (max (2 * a) 2)] with u hu
  have hu_pos : 0 < u := by linarith [le_max_right (2 * a) 2]
  have ht_ge_a : a ≤ u / 2 := by linarith [le_max_left (2 * a) 2]
  have ht_le_u : u / 2 ≤ u := half_le_self hu_pos.le
  have hint₁ : IntervalIntegrable q volume a (u / 2) :=
    (hq_mono.mono fun _ hs ↦ (uIcc_of_le ht_ge_a ▸ hs).1).intervalIntegrable
  have hint₂ : IntervalIntegrable q volume (u / 2) u :=
    (hq_mono.mono fun _ hs ↦ ht_ge_a.trans (uIcc_of_le ht_le_u ▸ hs).1).intervalIntegrable
  have h1 : 0 ≤ ∫ s in a..(u / 2), q s :=
    intervalIntegral.integral_nonneg ht_ge_a fun s hs ↦ hq_nn s hs.1
  have h2 : (u / 2) * q (u / 2) ≤ ∫ s in (u / 2)..u, q s :=
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      (u / 2) * q (u / 2) = ∫ _ in (u / 2)..u, q (u / 2)).trans_le
      (integral_mono_on ht_le_u intervalIntegrable_const hint₂ fun s hs ↦
        hq_mono ht_ge_a (ht_ge_a.trans hs.1) hs.1)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  rw [← hQ u (ht_ge_a.trans ht_le_u)] at hadj
  change q (u / 2) / 2 ≤ Q u / u
  rw [le_div_iff₀ hu_pos]; nlinarith

end PrincipalPart

end Papers.arxiv_2301_11594
