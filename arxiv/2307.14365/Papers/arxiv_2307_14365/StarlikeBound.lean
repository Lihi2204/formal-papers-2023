module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14365.Coefficients

import Mathlib.Analysis.Complex.RemovableSingularity
import Papers.arxiv_2307_14365.ChoKimSugawa
import Papers.arxiv_2307_14365.Extremals
import Papers.arxiv_2307_14365.Preliminaries

/-!
# Sharp Hankel Determinant Bound for Starlike Functions of Order $1/2$

This module formalizes Section 3 (Theorem 3.1, `\eqref{eq-3.1}`) of
Sanju Mandal and Molla Basir Ahamed, *Second Hankel determinant of logarithmic coefficients of
inverse functions in certain classes of univalent functions* (`arXiv:2307.14365`), under standard
Lean axioms.

## Main declarations

- `isNormalizedCaratheodory_of_isStarlikeOfOrder_half` (`\eqref{eq-3.2}`): Carathéodory
  membership of `z ↦ 2 * Complex.logDerivNormalized f z - 1`.
- `taylorCoeffZero_of_isStarlikeOfOrder_half` (`\eqref{eq-3.3}`): formulas for `a₂, a₃, a₄`.
- `hankel21InvLogCoeff_of_isStarlikeOfOrder_half` (`\eqref{eq-3.4}`): Carathéodory formula for
  `hankel21InvLogCoeff f`.
- `exists_liberaZlotkiewicz_hankel21InvLogCoeff_of_isStarlikeOfOrder_half` (`\eqref{eq-3.5}`):
  Libera–Złotkiewicz parameterization of `hankel21InvLogCoeff f`.
- `norm_hankel21InvLogCoeff_le_of_isStarlikeOfOrder_half` (`\label{th-3.1}`, `\eqref{eq-3.1}`):
  upper bound `‖hankel21InvLogCoeff f‖ ≤ 19 / 288`.
- `sharp_hankel21InvLogCoeff_isStarlikeOfOrder_half`: sharp bound with
  extremal witness `starlikeHalfExtremal`.

## Formalization Notes

See `Papers/arxiv_2307_14365/Extremals.lean` and `README.md#formalization-notes` regarding the
paper's proposed sharpness function in `main.tex:531-535` (superseded here by
`starlikeHalfExtremal`).
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2307_14365

/-! ### Carathéodory coefficient bridge for $\mathcal{S}^*(1/2)$ -/

section CaratheodoryBridge

private lemma hasDerivAt_iteratedDeriv_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F) (ball 0 1) := fun k ↦ by
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv isOpen_ball
  rw [iteratedDeriv_succ]
  exact ((hdiff n).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma taylorCoeffZero_id_mul_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * g z) (n + 1) = taylorCoeffZero g n := by
  let a : ℕ → ℂ
    | 0 => 0
    | k + 1 => taylorCoeffZero g k
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (z * g z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    simpa [a] using
      ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z).congr_fun fun _ ↦ by ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

private lemma ne_zero_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hu
  exact zero_ne_one hu

private lemma deriv_comp_mul_const {u : ℂ} (hu : u ≠ 0) (g : ℂ → ℂ) (z : ℂ) :
    deriv (fun w ↦ g (u * w)) z = u * deriv g (u * z) := by
  by_cases hg : DifferentiableAt ℂ g (u * z)
  · have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hcomp : HasDerivAt (fun w ↦ g (u * w)) (deriv g (u * z) * u) z :=
      hg.hasDerivAt.comp z hlin
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℂ (fun w ↦ g (u * w)) z := fun hcomp ↦ by
      have hcomp' : DifferentiableAt ℂ ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) (u * z) := by
        have hz' : u⁻¹ * (u * z) = z := inv_mul_cancel_left₀ hu z
        rw [← hz'] at hcomp
        exact hcomp.comp (u * z) (differentiableAt_id.const_mul u⁻¹)
      have hfun : ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) = g :=
        funext fun w ↦ by simp [mul_inv_cancel_left₀ hu]
      rw [hfun] at hcomp'
      exact hg hcomp'
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma logDerivNormalized_rotMap {u : ℂ} (hu : ‖u‖ = 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (z : ℂ) :
    Complex.logDerivNormalized (rotMap u f) z = Complex.logDerivNormalized f (u * z) := by
  have hu0 := ne_zero_of_norm_eq_one hu
  have hnorm : Complex.IsNormalizedAnalytic (rotMap u f) := IsNormalizedAnalytic.rot hu hf
  have hdslope : dslope (rotMap u f) 0 = fun w ↦ dslope f 0 (u * w) := by
    ext w
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, hnorm.deriv_zero, mul_zero, dslope_same, hf.deriv_zero]
    · have huw : u * w ≠ 0 := mul_ne_zero hu0 hw0
      rw [dslope_of_ne _ hw0, dslope_of_ne _ huw, slope_def_field, slope_def_field,
        hnorm.map_zero, hf.map_zero, sub_zero, sub_zero, sub_zero, sub_zero, rotMap_apply]
      field_simp [hu0, hw0]
  rw [logDerivNormalized_def, logDerivNormalized_def, hdslope, deriv_comp_mul_const hu0]
  ring

/-- For `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, the function
`z ↦ 2 * Complex.logDerivNormalized f z - 1` belongs to `Complex.IsNormalizedCaratheodory`
(`\eqref{eq-3.2}`). -/
theorem isNormalizedCaratheodory_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f) :
    Complex.IsNormalizedCaratheodory (fun z ↦ 2 * Complex.logDerivNormalized f z - 1) := by
  convert hf.isNormalizedCaratheodory using 1
  ext z
  push_cast
  ring

/-- Taylor coefficient relations `\eqref{eq-3.3}` expressing `a₂`, `a₃`, `a₄` of
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)` in terms of the Carathéodory coefficients
`c₁ = p'(0)`, `c₂ = p''(0)/2`, `c₃ = p'''(0)/6` where `p = 2 * z f'/f - 1` on `ball 0 1`. -/
theorem taylorCoeffZero_of_isStarlikeOfOrder_half {f p : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f)
    (hp : Set.EqOn p (fun z ↦ 2 * Complex.logDerivNormalized f z - 1) (Metric.ball 0 1)) :
    taylorCoeffZero f 2 = deriv p 0 / 2 ∧
      taylorCoeffZero f 3 = (2 * (iteratedDeriv 2 p 0 / 2) + (deriv p 0) ^ 2) / 8 ∧
      taylorCoeffZero f 4 =
        (8 * (iteratedDeriv 3 p 0 / 6) + 6 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          (deriv p 0) ^ 3) / 48 := by
  let p₀ : ℂ → ℂ := fun z ↦ 2 * Complex.logDerivNormalized f z - 1
  have hp₀_car : Complex.IsNormalizedCaratheodory p₀ :=
    isNormalizedCaratheodory_of_isStarlikeOfOrder_half hf
  have hp₀_diff : DifferentiableOn ℂ p₀ (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp₀_car).1).1
  have hp₀_zero : p₀ 0 = 1 := (isNormalizedCaratheodory_iff.mp hp₀_car).2
  have hnorm : Complex.IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := hnorm.differentiableOn_dslope
  have hq_zero : q 0 = 1 := hnorm.dslope_zero
  have hq_ne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := hf.2.1
  have hf_eq : f = fun z ↦ z * q z := funext hnorm.eq_mul_dslope
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let H : ℂ → ℂ := fun z ↦ (p₀ z + 1) / 2
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    (hp₀_diff.add (differentiableOn_const 1)).div_const 2
  have hH_zero : H 0 = 1 := by simp [H, hp₀_zero]
  have hd_q := hasDerivAt_iteratedDeriv_ball hq_diff
  have hd_H := hasDerivAt_iteratedDeriv_ball hH_diff
  have hd1_ev : iteratedDeriv 1 f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z * H z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hq_at : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf_at : HasDerivAt f (1 * q z + z * deriv q z) z := by
      rw [hf_eq]
      exact (hasDerivAt_id' z).fun_mul hq_at
    have hlog : Complex.logDerivNormalized f z = H z := by
      dsimp only [H, p₀]
      ring
    rw [iteratedDeriv_one, hf_at.deriv, one_mul, ← hlog, Complex.logDerivNormalized_def]
    change q z + z * deriv q z = q z * (1 + z * deriv q z / q z)
    field_simp [hq_ne z hz]
  have hd2_ev : iteratedDeriv 2 f =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 1 q z * H z + q z * iteratedDeriv 1 H z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1_ev.eventuallyEq_nhds] with z hz heq
    have hR := (hd_q z hz 0).fun_mul (hd_H z hz 0)
    simp only [iteratedDeriv_zero, zero_add] at hR
    rw [iteratedDeriv_succ, heq.deriv_eq, hR.deriv]
  have hd3_ev : iteratedDeriv 3 f =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 2 q z * H z + 2 * iteratedDeriv 1 q z * iteratedDeriv 1 H z +
        q z * iteratedDeriv 2 H z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd2_ev.eventuallyEq_nhds] with z hz heq
    have ht1 := (hd_q z hz 1).fun_mul (hd_H z hz 0)
    have ht2 := (hd_q z hz 0).fun_mul (hd_H z hz 1)
    have hEq := (ht1.fun_add ht2).deriv.symm.trans (heq.deriv_eq.symm.trans (by
      rw [← iteratedDeriv_succ]))
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at hEq
    linear_combination -hEq
  have hd4_0 : iteratedDeriv 4 f 0 =
      iteratedDeriv 3 q 0 * H 0 + 3 * iteratedDeriv 2 q 0 * iteratedDeriv 1 H 0 +
        3 * iteratedDeriv 1 q 0 * iteratedDeriv 2 H 0 + q 0 * iteratedDeriv 3 H 0 := by
    have ht1 := (hd_q 0 h0 2).fun_mul (hd_H 0 h0 0)
    have ht2 := ((hd_q 0 h0 1).const_mul 2).fun_mul (hd_H 0 h0 1)
    have ht3 := (hd_q 0 h0 0).fun_mul (hd_H 0 h0 2)
    have hEq := ((ht1.fun_add ht2).fun_add ht3).deriv.symm.trans (hd3_ev.deriv_eq.symm.trans (by
      rw [← iteratedDeriv_succ]))
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at hEq
    linear_combination -hEq
  have hq_rel : ∀ n : ℕ, iteratedDeriv n q 0 = (n.factorial : ℂ) * taylorCoeffZero f (n + 1) :=
    fun n ↦ by
      have h := taylorCoeffZero_id_mul_succ hq_diff n
      rw [← hf_eq, taylorCoeffZero_def q n] at h
      have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [h, mul_div_cancel₀ _ hne]
  have hf_rel : ∀ n : ℕ, iteratedDeriv n f 0 = (n.factorial : ℂ) * taylorCoeffZero f n :=
    fun n ↦ by
      rw [taylorCoeffZero_def]
      have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hne]
  have hq1 : iteratedDeriv 1 q 0 = taylorCoeffZero f 2 := by simpa using hq_rel 1
  have hq2 : iteratedDeriv 2 q 0 = 2 * taylorCoeffZero f 3 := by
    simpa [Nat.factorial] using hq_rel 2
  have hq3 : iteratedDeriv 3 q 0 = 6 * taylorCoeffZero f 4 := by
    simpa [Nat.factorial] using hq_rel 3
  have hf2_eq : iteratedDeriv 2 f 0 = 2 * taylorCoeffZero f 2 := by
    simpa [Nat.factorial] using hf_rel 2
  have hf3_eq : iteratedDeriv 3 f 0 = 6 * taylorCoeffZero f 3 := by
    simpa [Nat.factorial] using hf_rel 3
  have hf4_eq : iteratedDeriv 4 f 0 = 24 * taylorCoeffZero f 4 := by
    simpa [Nat.factorial] using hf_rel 4
  have hH_succ : ∀ m : ℕ, iteratedDeriv (m + 1) H 0 = iteratedDeriv (m + 1) p 0 / 2 := fun m ↦ by
    have hHev : deriv H =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 / 2 : ℂ) * deriv p z := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      have hpeq : p =ᶠ[𝓝 z] p₀ := hp.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      have hpz : DifferentiableAt ℂ p z :=
        (hp₀_diff.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq hpeq
      have hH_eq : H =ᶠ[𝓝 z] fun w ↦ (1 / 2 : ℂ) * p w + 1 / 2 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        dsimp only [H]
        rw [hp hw]
        ring
      rw [hH_eq.deriv_eq,
        ((hpz.hasDerivAt.const_mul (1 / 2 : ℂ)).add_const (1 / 2 : ℂ)).deriv]
    rw [iteratedDeriv_succ', hHev.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      ← iteratedDeriv_succ']
    ring
  have hH1 : iteratedDeriv 1 H 0 = deriv p 0 / 2 := by
    simpa [iteratedDeriv_one] using hH_succ 0
  have hH2 : iteratedDeriv 2 H 0 = iteratedDeriv 2 p 0 / 2 := hH_succ 1
  have hH3 : iteratedDeriv 3 H 0 = iteratedDeriv 3 p 0 / 2 := hH_succ 2
  have ha2 : taylorCoeffZero f 2 = deriv p 0 / 2 := by
    have h := hd2_ev.self_of_nhds
    dsimp only at h
    rw [hf2_eq, hq1, hq_zero, hH_zero, hH1] at h
    linear_combination h
  have ha3 : taylorCoeffZero f 3 = (2 * (iteratedDeriv 2 p 0 / 2) + (deriv p 0) ^ 2) / 8 := by
    have h := hd3_ev.self_of_nhds
    dsimp only at h
    rw [hf3_eq, hq2, hq1, hq_zero, hH_zero, hH1, hH2, ha2] at h
    linear_combination h / 4
  have ha4 : taylorCoeffZero f 4 =
      (8 * (iteratedDeriv 3 p 0 / 6) + 6 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        (deriv p 0) ^ 3) / 48 := by
    rw [hf4_eq, hq3, hq2, hq1, hq_zero, hH_zero, hH1, hH2, hH3, ha2, ha3] at hd4_0
    linear_combination hd4_0 / 18
  exact ⟨ha2, ha3, ha4⟩

/-- Expression `\eqref{eq-3.4}` for `hankel21InvLogCoeff f` in terms of the Carathéodory
coefficients of `p = 2 * z f'/f - 1` when `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem hankel21InvLogCoeff_of_isStarlikeOfOrder_half {f p : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f)
    (hp : Set.EqOn p (fun z ↦ 2 * Complex.logDerivNormalized f z - 1) (Metric.ball 0 1)) :
    hankel21InvLogCoeff f =
      (3 * (deriv p 0) ^ 4 - 6 * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
        6 * (iteratedDeriv 2 p 0 / 2) ^ 2 +
        8 * deriv p 0 * (iteratedDeriv 3 p 0 / 6)) / 384 := by
  have hnorm : Complex.IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_of_isStarlikeOfOrder_half hf hp
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero hnorm, ha2, ha3, ha4]
  ring

/-- Libera–Złotkiewicz parametric representation `\eqref{eq-3.5}` of `hankel21InvLogCoeff f`
for `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` normalized so that `(deriv p 0).im = 0` and
`0 ≤ (deriv p 0).re`. -/
theorem exists_liberaZlotkiewicz_hankel21InvLogCoeff_of_isStarlikeOfOrder_half {f p : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f)
    (hp : Set.EqOn p (fun z ↦ 2 * Complex.logDerivNormalized f z - 1) (Metric.ball 0 1))
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), 0 ≤ τ₁ ∧ τ₁ ≤ 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      hankel21InvLogCoeff f =
        (1 / 48 : ℂ) *
          ((τ₁ : ℂ) ^ 4 - 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
            4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp₀_car := isNormalizedCaratheodory_of_isStarlikeOfOrder_half hf
  have hp_car : Complex.IsNormalizedCaratheodory p := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    have hcar0 := isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp₀_car).1
    refine ⟨⟨hcar0.1.congr hp, fun z hz ↦ ?_⟩, ?_⟩
    · rw [hp hz]; exact hcar0.2 z hz
    · rw [hp h0]; exact (isNormalizedCaratheodory_iff.mp hp₀_car).2
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hc1, hc2, hc3⟩ :=
    exists_liberaZlotkiewicz_params hp_car him hre
  refine ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, ?_⟩
  rw [hankel21InvLogCoeff_of_isStarlikeOfOrder_half hf hp, hc1, hc2, hc3]
  push_cast
  ring

end CaratheodoryBridge

/-! ### Case analysis via the Cho–Kim–Sugawa lemma -/

section CaseAnalysis

private lemma norm_hankel_le_case_three_obj {f : ℂ → ℂ} {τ₁ : ℝ} {τ₂ τ₃ : ℂ}
    (hτ₁0 : 0 < τ₁) (hτ₁1 : τ₁ < 1) (hτ₂ : ‖τ₂‖ ≤ 1) (hτ₃ : ‖τ₃‖ ≤ 1)
    (heq : hankel21InvLogCoeff f =
      (1 / 48 : ℂ) *
        ((τ₁ : ℂ) ^ 4 - 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
          4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))) :
    let A : ℝ := τ₁ ^ 3 / (4 * (1 - τ₁ ^ 2))
    let B : ℝ := -τ₁
    let C : ℝ := -(3 + τ₁ ^ 2) / (4 * τ₁)
    ‖hankel21InvLogCoeff f‖ ≤
      (τ₁ * (1 - τ₁ ^ 2) / 12) * choKimSugawaObj A B C τ₂ := by
  intro A B C
  have h1t : 0 < 1 - τ₁ ^ 2 := by nlinarith
  have h1t_ne : (1 - τ₁ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
  have ht_ne : (τ₁ : ℂ) ≠ 0 := by exact_mod_cast hτ₁0.ne'
  have hfac : (τ₁ : ℂ) ^ 4 - 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
      ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 =
      4 * (τ₁ : ℂ) * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
        ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) := by
    dsimp only [A, B, C]
    push_cast
    field_simp [ht_ne, h1t_ne]
    ring
  have htri := norm_add_le
    ((τ₁ : ℂ) ^ 4 - 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
      ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2)
    (4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))
  have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  have hrem : ‖4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖ ≤
      4 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by
    have hnorm4 : ‖4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖ =
        4 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hτ₁0.le, Real.norm_of_nonneg h1t.le,
        Real.norm_of_nonneg h1τ₂]
      ring
    rw [hnorm4]
    exact mul_le_of_le_one_right (by positivity) hτ₃
  have hscale : ‖4 * (τ₁ : ℂ) * ((1 - τ₁ ^ 2 : ℝ) : ℂ)‖ = 4 * τ₁ * (1 - τ₁ ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hτ₁0.le, Real.norm_of_nonneg h1t.le]
  rw [heq, hfac, norm_mul, show ‖(1 / 48 : ℂ)‖ = (1 / 48 : ℝ) by norm_num]
  rw [hfac, norm_mul, hscale] at htri
  rw [choKimSugawaObj_apply]
  calc (1 / 48 : ℝ) * ‖4 * (τ₁ : ℂ) * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
        ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
        4 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / 48 : ℝ) * (4 * τ₁ * (1 - τ₁ ^ 2) *
          ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ +
          4 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2)) := by gcongr; linarith
    _ = (τ₁ * (1 - τ₁ ^ 2) / 12) *
          (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by ring

private lemma case_three_param_conds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let A : ℝ := t ^ 3 / (4 * (1 - t ^ 2))
    let B : ℝ := -t
    let C : ℝ := -(3 + t ^ 2) / (4 * t)
    A * C < 0 ∧
      2 * (1 - |C|) ≤ |B| ∧
      -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧
      |A * B| < |C| * (|B| + 4 * |A|) ∧
      (|A * B| ≤ |C| * (|B| - 4 * |A|) ↔ 3 * t ^ 4 + 5 * t ^ 2 - 3 ≤ 0) := by
  intro A B C
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : C < 0 := by dsimp [C]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA hC
  have hAbsA : |A| = A := abs_of_pos hA
  have hAbsB : |B| = t := by dsimp [B]; rw [abs_neg, abs_of_pos ht0]
  have hAbsC : |C| = (3 + t ^ 2) / (4 * t) := by
    dsimp [C]
    rw [abs_of_neg hC]
    ring
  have hB1 : 2 * (1 - |C|) ≤ |B| := by
    rw [hAbsB, hAbsC, ← sub_nonneg]
    have hid : t - 2 * (1 - (3 + t ^ 2) / (4 * t)) = (3 * t ^ 2 - 4 * t + 3) / (2 * t) := by
      field_simp [ht0.ne']
      ring
    have hquad : 0 < 3 * t ^ 2 - 4 * t + 3 := by nlinarith [sq_nonneg (3 * t - 2)]
    rw [hid]
    exact div_nonneg hquad.le (by positivity)
  have hB2 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 := by
    have hC_lt : C < -1 := by
      dsimp [C]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hCsq : 1 < C ^ 2 := by nlinarith
    have hinv : C⁻¹ ^ 2 < 1 := by
      rw [inv_pow]
      exact inv_lt_one_of_one_lt₀ hCsq
    have hprod : -4 * A * C * (C⁻¹ ^ 2 - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hinv)
    exact hprod.le.trans (sq_nonneg B)
  have hR1 : |A * B| < |C| * (|B| + 4 * |A|) := by
    rw [abs_mul, hAbsA, hAbsB, hAbsC, ← sub_pos]
    have hid : (3 + t ^ 2) / (4 * t) * (t + 4 * A) - A * t =
        (3 + t ^ 2 - t ^ 4) / (4 * (1 - t ^ 2)) := by
      dsimp [A]
      field_simp [ht0.ne', h1t.ne']
      ring
    rw [hid]
    have hnum : 0 < 3 + t ^ 2 - t ^ 4 := by nlinarith [sq_nonneg t]
    exact div_pos hnum (by positivity)
  have hR2 : |A * B| ≤ |C| * (|B| - 4 * |A|) ↔ 3 * t ^ 4 + 5 * t ^ 2 - 3 ≤ 0 := by
    rw [abs_mul, hAbsA, hAbsB, hAbsC, ← sub_nonpos]
    have hid : A * t - (3 + t ^ 2) / (4 * t) * (t - 4 * A) =
        (3 * t ^ 4 + 5 * t ^ 2 - 3) / (4 * (1 - t ^ 2)) := by
      dsimp [A]
      field_simp [ht0.ne', h1t.ne']
      ring
    rw [hid]
    exact div_nonpos_iff.trans ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) fun h2 ↦ h2.1,
      fun h ↦ Or.inr ⟨h, by positivity⟩⟩
  exact ⟨hAC, hB1, hB2, hR1, hR2⟩

private lemma case_three_d_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hle : 3 * t ^ 4 + 5 * t ^ 2 - 3 ≤ 0) :
    let A : ℝ := t ^ 3 / (4 * (1 - t ^ 2))
    let B : ℝ := -t
    let C : ℝ := -(3 + t ^ 2) / (4 * t)
    (t * (1 - t ^ 2) / 12) * (-|A| + |B| + |C|) ≤ 19 / 288 := by
  intro A B C
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : C < 0 := by dsimp [C]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hid : (t * (1 - t ^ 2) / 12) * (-|A| + |B| + |C|) =
      (3 + 2 * t ^ 2 - 6 * t ^ 4) / 48 := by
    rw [abs_of_pos hA, show |B| = t by dsimp [B]; rw [abs_neg, abs_of_pos ht0], abs_of_neg hC]
    dsimp [A, C]
    field_simp [ht0.ne', h1t.ne']
    ring
  rw [hid]
  have hsq : 19 / 288 - (3 + 2 * t ^ 2 - 6 * t ^ 4) / 48 = (1 - 6 * t ^ 2) ^ 2 / 288 := by ring
  linarith [show 0 ≤ (1 - 6 * t ^ 2) ^ 2 / 288 by positivity]

private lemma case_three_e_aux_anti {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    (3 - 2 * s₂) / 48 * Real.sqrt ((7 - 3 * s₂) / (3 + s₂)) ≤
      (3 - 2 * s₁) / 48 * Real.sqrt ((7 - 3 * s₁) / (3 + s₁)) := by
  have hlin : (3 - 2 * s₂) / 48 ≤ (3 - 2 * s₁) / 48 := by linarith
  have hrad : (7 - 3 * s₂) / (3 + s₂) ≤ (7 - 3 * s₁) / (3 + s₁) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact mul_le_mul hlin (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by linarith)

private lemma case_three_e_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlt : 0 < 3 * t ^ 4 + 5 * t ^ 2 - 3) :
    let A : ℝ := t ^ 3 / (4 * (1 - t ^ 2))
    let B : ℝ := -t
    let C : ℝ := -(3 + t ^ 2) / (4 * t)
    (t * (1 - t ^ 2) / 12) * ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) ≤ 19 / 288 := by
  intro A B C
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : C < 0 := by dsimp [C]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hfac1 : (t * (1 - t ^ 2) / 12) * (|C| + |A|) = (3 - 2 * t ^ 2) / 48 := by
    rw [abs_of_pos hA, abs_of_neg hC]
    dsimp [A, C]
    field_simp [ht0.ne', h1t.ne']
    ring
  have hfac2 : 1 - B ^ 2 / (4 * A * C) = (7 - 3 * t ^ 2) / (3 + t ^ 2) := by
    dsimp [A, B, C]
    field_simp [ht0.ne', h1t.ne', show (3 + t ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  rw [← mul_assoc, hfac1, hfac2]
  set s : ℝ := t ^ 2
  set s₀ : ℝ := (-5 + Real.sqrt 61) / 6
  have hs0 : 0 ≤ s := sq_nonneg t
  have hs1 : s ≤ 1 := by nlinarith
  have hs₀_root : 3 * s₀ ^ 2 + 5 * s₀ - 3 = 0 := by
    dsimp [s₀]
    have hsq : Real.sqrt 61 ^ 2 = 61 := Real.sq_sqrt (by norm_num)
    linear_combination hsq / 12
  have hs₀_gt : 4 / 9 < s₀ := by
    have h23 : (23 / 3 : ℝ) < Real.sqrt 61 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    dsimp [s₀]
    linarith
  have hs₀_le : s₀ ≤ s := by
    have hdiff : 3 * s ^ 2 + 5 * s - 3 - (3 * s₀ ^ 2 + 5 * s₀ - 3) =
        (s - s₀) * (3 * (s + s₀) + 5) := by ring
    have hpos : 0 < 3 * (s + s₀) + 5 := by linarith
    have hmul : 0 < (s - s₀) * (3 * (s + s₀) + 5) := by linarith
    exact (sub_pos.mp ((mul_pos_iff_of_pos_right hpos).mp hmul)).le
  have hstep1 := case_three_e_aux_anti (by linarith : 0 ≤ s₀) hs₀_le hs1
  have hstep2 := case_three_e_aux_anti (by norm_num : (0 : ℝ) ≤ 4 / 9) hs₀_gt.le
    (by linarith [show Real.sqrt 61 < 11 by rw [Real.sqrt_lt' (by norm_num)]; norm_num] :
      s₀ ≤ 1)
  have hval : (3 - 2 * (4 / 9 : ℝ)) / 48 * Real.sqrt ((7 - 3 * (4 / 9 : ℝ)) / (3 + 4 / 9)) ≤
      19 / 288 := by
    have hsqrt : Real.sqrt ((7 - 3 * (4 / 9 : ℝ)) / (3 + 4 / 9)) ≤ 3 / 2 := by
      rw [show (7 - 3 * (4 / 9 : ℝ)) / (3 + 4 / 9) = (51 / 31 : ℝ) by norm_num]
      calc Real.sqrt (51 / 31) ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    nlinarith
  exact hstep1.trans (hstep2.trans hval)

end CaseAnalysis

/-! ### Theorem 3.1: Sharp upper bound for $\mathcal{S}^*(1/2)$ -/

section MainTheorem

/-- **Theorem 3.1 (`\label{th-3.1}`, `\eqref{eq-3.1}`).**
For every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, `‖hankel21InvLogCoeff f‖ ≤ 19 / 288`. -/
theorem norm_hankel21InvLogCoeff_le_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder (1 / 2) f) :
    ‖hankel21InvLogCoeff f‖ ≤ 19 / 288 := by
  have hnorm : Complex.IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  let p₀ : ℂ → ℂ := fun z ↦ 2 * Complex.logDerivNormalized f z - 1
  have hp₀ : Complex.IsNormalizedCaratheodory p₀ :=
    isNormalizedCaratheodory_of_isStarlikeOfOrder_half hf
  obtain ⟨u, hu, him, hre⟩ := exists_unit_rot_caratheodory_im_zero_re_nonneg hp₀
  let g : ℂ → ℂ := rotMap u f
  have hg : Complex.IsStarlikeOfOrder (1 / 2) g := IsStarlikeOfOrder.rotMap hf hu
  let p : ℂ → ℂ := fun z ↦ p₀ (u * z)
  have hp_eq : Set.EqOn p (fun z ↦ 2 * Complex.logDerivNormalized g z - 1) (ball 0 1) :=
    fun z _ ↦ by dsimp only [p, p₀, g]; rw [logDerivNormalized_rotMap hu hnorm]
  rw [← norm_hankel21InvLogCoeff_rotMap hu hnorm]
  obtain ⟨τ₁, τ₂, τ₃, hτ₁0, hτ₁1, hτ₂, hτ₃, hrep⟩ :=
    exists_liberaZlotkiewicz_hankel21InvLogCoeff_of_isStarlikeOfOrder_half hg hp_eq him hre
  rcases hτ₁0.eq_or_lt with rfl | ht0
  · have hg_val : hankel21InvLogCoeff g = -(1 / 16 : ℂ) * τ₂ ^ 2 := by rw [hrep]; push_cast; ring
    rw [hg_val, norm_mul, show ‖-(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num, norm_pow]
    nlinarith [show ‖τ₂‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg τ₂]]
  · rcases hτ₁1.eq_or_lt with rfl | ht1
    · have hg_val : hankel21InvLogCoeff g = (1 / 48 : ℂ) := by rw [hrep]; push_cast; ring
      rw [hg_val, show ‖(1 / 48 : ℂ)‖ = (1 / 48 : ℝ) by norm_num]
      norm_num
    · have hobj := norm_hankel_le_case_three_obj ht0 ht1 hτ₂ hτ₃ hrep
      dsimp only at hobj
      set A : ℝ := τ₁ ^ 3 / (4 * (1 - τ₁ ^ 2))
      set B : ℝ := -τ₁
      set C : ℝ := -(3 + τ₁ ^ 2) / (4 * τ₁)
      obtain ⟨hAC, hB1, hB2, hR1, hR2⟩ := case_three_param_conds ht0 ht1
      have hscale_pos : 0 ≤ τ₁ * (1 - τ₁ ^ 2) / 12 := by
        have h1t : 0 < 1 - τ₁ ^ 2 := by nlinarith
        positivity
      rcases le_or_gt (3 * τ₁ ^ 4 + 5 * τ₁ ^ 2 - 3) 0 with hle | hlt
      · have hcks := choKimSugawaObj_le_neg_add_of_mul_neg hτ₂ hAC hB1 hB2 (hR2.mpr hle)
        exact hobj.trans ((mul_le_mul_of_nonneg_left hcks hscale_pos).trans
          (case_three_d_bound ht0 ht1 hle))
      · have hR2' : |C| * (|B| - 4 * |A|) < |A * B| := by
          by_contra hcon
          exact hlt.not_ge (hR2.mp (not_lt.mp hcon))
        have hcks := choKimSugawaObj_le_sqrt_of_mul_neg hτ₂ hAC hB1 hB2 hR1 hR2'
        exact hobj.trans ((mul_le_mul_of_nonneg_left hcks hscale_pos).trans
          (case_three_e_bound ht0 ht1 hlt))

/-- **Theorem 3.1 (`\label{th-3.1}`, sharpness).**
The bound `‖hankel21InvLogCoeff f‖ ≤ 19 / 288` holds for all
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)` and is attained by `starlikeHalfExtremal`. -/
theorem sharp_hankel21InvLogCoeff_isStarlikeOfOrder_half :
    (∀ f : ℂ → ℂ, Complex.IsStarlikeOfOrder (1 / 2) f →
      ‖hankel21InvLogCoeff f‖ ≤ 19 / 288) ∧
    ∃ f : ℂ → ℂ, Complex.IsStarlikeOfOrder (1 / 2) f ∧
      ‖hankel21InvLogCoeff f‖ = 19 / 288 :=
  ⟨fun _ hf ↦ norm_hankel21InvLogCoeff_le_of_isStarlikeOfOrder_half hf,
    starlikeHalfExtremal, isStarlikeOfOrder_half_starlikeHalfExtremal,
    norm_hankel21InvLogCoeff_starlikeHalfExtremal⟩

end MainTheorem

end Papers.arxiv_2307_14365
