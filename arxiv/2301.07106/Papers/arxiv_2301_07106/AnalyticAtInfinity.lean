module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.DiscreteSubset

/-!
# Analytic-at-Infinity Finiteness and Eventual Monotonicity Criteria

This module formalizes the analytic-at-infinity zero-finiteness, non-oscillation, and eventual
monotonicity criteria from Lemma 0.12 of Tristram de Piro's paper.

## Main declarations

* `analytic_analyticAtInfinity_finite_zeroes`: an analytic, analytic-at-infinity nonzero
  function `f : ℝ → ℝ` has finitely many zeroes.
* `analytic_deriv_analyticAtInfinity_isNonOscillatory`: if `deriv f` is analytic and analytic at
  infinity and `f` is non-constant, then `f` is non-oscillatory.
* `analyticOn_abs_gt_analyticAtInfinity_finite_zeroes`: if `f` is analytic on `{x | a < |x|}`
  and analytic at infinity with `f` not vanishing identically on `{x | a < |x|}`, then `f` has
  finitely many zeroes in `{x | a + 1 < |x|}`.
* `analyticOn_abs_gt_deriv_analyticAtInfinity_isEventuallyMonotone`: if `f` is differentiable on
  `{x | a < |x|}` and `deriv f` is analytic on `{x | a < |x|}` and analytic at infinity, then `f`
  is eventually monotone (strictly generalizing Part 4 without needing non-constancy).
* `finitely`: bundled four-part formalization of Lemma 0.12.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * Lemma 0.12: `analytic_analyticAtInfinity_finite_zeroes`,
    `analytic_deriv_analyticAtInfinity_isNonOscillatory`,
    `analyticOn_abs_gt_analyticAtInfinity_finite_zeroes`,
    `analyticOn_abs_gt_deriv_analyticAtInfinity_isEventuallyMonotone`, `finitely`.

## Formalization notes

Part 4 is strictly generalized by removing the redundant non-constancy assumption
`f|_{|x|>a} ≠ c`, which holds even when `deriv f ≡ 0` on each ray makes `f` constant on
`(a, ∞)` and `(-∞, -a)`.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

private lemma analyticAtInfinity_eventually_eqOn_zero_or_ne_zero {f : ℝ → ℝ}
    (hf_inf : IsAnalyticAtInfinity f) :
    ∃ R > 0, (∀ x : ℝ, R < |x| → f x = 0) ∨ (∀ x : ℝ, R < |x| → f x ≠ 0) := by
  rcases hf_inf with ⟨g, ε, hε, hg, hagree⟩
  have hg_or := (hg 0 (Metric.mem_ball_self hε)).eventually_eq_zero_or_eventually_ne_zero
  rcases hg_or with hzero | hne
  · rw [Metric.eventually_nhds_iff] at hzero
    rcases hzero with ⟨δ, hδ, hzero_ball⟩
    let r : ℝ := min ε δ
    have hr : 0 < r := lt_min hε hδ
    refine ⟨r⁻¹, inv_pos.mpr hr, Or.inl fun x hx ↦ ?_⟩
    have hx_pos : 0 < |x| := lt_trans (inv_pos.mpr hr) hx
    have hx_inv_pos : 0 < |x⁻¹| := by rw [abs_inv]; exact inv_pos.mpr hx_pos
    have hx_inv_lt : |x⁻¹| < r := by
      rw [abs_inv]
      exact (inv_lt_comm₀ hx_pos hr).mpr hx
    have hx_eps : |x⁻¹| < ε := lt_of_lt_of_le hx_inv_lt (min_le_left _ _)
    have hx_del : dist x⁻¹ 0 < δ := by
      simpa [Real.dist_eq, sub_zero] using lt_of_lt_of_le hx_inv_lt (min_le_right _ _)
    have h1 := hagree x⁻¹ hx_inv_pos hx_eps
    rw [inv_inv] at h1
    exact h1.trans (hzero_ball hx_del)
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    rcases hne with ⟨δ, hδ, hne_ball⟩
    let r : ℝ := min ε δ
    have hr : 0 < r := lt_min hε hδ
    refine ⟨r⁻¹, inv_pos.mpr hr, Or.inr fun x hx ↦ ?_⟩
    have hx_pos : 0 < |x| := lt_trans (inv_pos.mpr hr) hx
    have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
    have hx_inv_pos : 0 < |x⁻¹| := by rw [abs_inv]; positivity
    have hx_inv_lt : |x⁻¹| < r := by
      rw [abs_inv]
      exact (inv_lt_comm₀ hx_pos hr).mpr hx
    have hx_eps : |x⁻¹| < ε := lt_of_lt_of_le hx_inv_lt (min_le_left _ _)
    have hx_del : dist x⁻¹ 0 < δ := by
      simpa [Real.dist_eq, sub_zero] using lt_of_lt_of_le hx_inv_lt (min_le_right _ _)
    have h1 := hagree x⁻¹ hx_inv_pos hx_eps
    rw [inv_inv] at h1
    rw [h1]
    exact hne_ball hx_del (inv_ne_zero hx_ne)

private lemma analyticAtInfinity_not_all_zero_on_tail {f : ℝ → ℝ}
    (hf_inf : IsAnalyticAtInfinity f) {U : Set ℝ} (hU_conn : IsConnected U)
    (hf_an : AnalyticOnNhd ℝ f U) (h_ne : ∃ x ∈ U, f x ≠ 0)
    (h_tail : ∃ R > 0, Set.Ioi R ⊆ U ∨ Set.Iio (-R) ⊆ U) :
    ∃ R > 0, ∀ x : ℝ, R < |x| → f x ≠ 0 := by
  rcases analyticAtInfinity_eventually_eqOn_zero_or_ne_zero hf_inf with ⟨R₀, hR₀, hzero | hne⟩
  · exfalso
    rcases h_tail with ⟨R₁, _, hsub | hsub⟩
    · let R := max R₀ R₁
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀ (le_max_left _ _)
      have hz0 : R + 1 ∈ U := hsub (show R₁ < R + 1 by linarith [le_max_right R₀ R₁])
      have hfreq : ∃ᶠ y in 𝓝[≠] (R + 1), f y = 0 := by
        refine Filter.Eventually.frequently ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Ioi_mem_nhds (show R < R + 1 by linarith))] with y hy
        refine hzero y ?_
        have hy_pos : 0 < y := hR_pos.trans hy
        rw [abs_of_pos hy_pos]
        exact lt_of_le_of_lt (le_max_left _ _) hy
      have h_eq0 := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn.isPreconnected
        hz0 hfreq
      rcases h_ne with ⟨x, hxU, hfx⟩
      exact hfx (h_eq0 hxU)
    · let R := max R₀ R₁
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀ (le_max_left _ _)
      have hz0 : -(R + 1) ∈ U := hsub (show -(R + 1) < -R₁ by linarith [le_max_right R₀ R₁])
      have hfreq : ∃ᶠ y in 𝓝[≠] (-(R + 1)), f y = 0 := by
        refine Filter.Eventually.frequently ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Iio_mem_nhds (show -(R + 1) < -R by linarith))] with y hy
        refine hzero y ?_
        have hy_neg : y < 0 := lt_trans hy (neg_lt_zero.mpr hR_pos)
        rw [abs_of_neg hy_neg]
        linarith [le_max_left R₀ R₁]
      have h_eq0 := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn.isPreconnected
        hz0 hfreq
      rcases h_ne with ⟨x, hxU, hfx⟩
      exact hfx (h_eq0 hxU)
  · exact ⟨R₀, hR₀, hne⟩

private lemma finite_zeroes_on_Icc_of_preimage_mem_codiscrete {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hsub : Set.Icc a b ⊆ U) (hmem : f ⁻¹' {0}ᶜ ∈ codiscreteWithin U) :
    {x ∈ Set.Icc a b | f x = 0}.Finite := by
  have hcod : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (Set.Icc a b) :=
    (Filter.codiscreteWithin_mono hsub) hmem
  have hfin := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod
  have heq : {x ∈ Set.Icc a b | f x = 0} = Set.Icc a b \ f ⁻¹' {0}ᶜ := by
    ext x
    simp
  rwa [heq]

/-- **Lemma `finitely`, Part 1** (`main.tex`):
a nonzero analytic function `f : ℝ → ℝ` that is analytic at infinity has finitely many zeroes. -/
theorem analytic_analyticAtInfinity_finite_zeroes {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f Set.univ) (hf_inf : IsAnalyticAtInfinity f) (hf_ne : f ≠ 0) :
    {x : ℝ | f x = 0}.Finite := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, f x₀ ≠ 0 := Function.ne_iff.mp hf_ne
  obtain ⟨R, _, htail⟩ := analyticAtInfinity_not_all_zero_on_tail hf_inf isConnected_univ
    hf_an ⟨x₀, trivial, hx₀⟩ ⟨1, zero_lt_one, Or.inl (Set.subset_univ _)⟩
  have hcod : f ⁻¹' {0}ᶜ ∈ codiscreteWithin Set.univ :=
    hf_an.preimage_zero_mem_codiscreteWithin hx₀ trivial isConnected_univ
  have hfin_Icc :=
    finite_zeroes_on_Icc_of_preimage_mem_codiscrete (Set.subset_univ (Set.Icc (-R) R)) hcod
  refine hfin_Icc.subset fun x hx ↦ ⟨?_, hx⟩
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have hxR : R < |x| := by
    rcases hnot with hx_lt | hx_gt
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
    · exact lt_of_lt_of_le hx_gt (le_abs_self x)
  exact htail x hxR hx

private lemma isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ}
    {s : Set ℝ} (hs_conv : Convex ℝ s) (hf_cont : ContinuousOn f s)
    (hf_deriv : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hs_ne : ∀ x ∈ s, f' x ≠ 0) :
    IsPiecewiseMonotoneOn f s := by
  have hhas : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x := fun x hx ↦
    (hf_deriv x hx).hasDerivWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs_conv hhas hs_ne with hneg | hpos
  · right
    exact antitoneOn_of_deriv_nonpos hs_conv hf_cont
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hf_deriv x (interior_subset hx)).deriv]
        exact (hneg x (interior_subset hx)).le
  · left
    exact monotoneOn_of_deriv_nonneg hs_conv hf_cont
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hf_deriv x (interior_subset hx)).deriv]
        exact (hpos x (interior_subset hx)).le

private lemma isNonOscillatory_of_finite_zeros_deriv {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hfin : {x : ℝ | deriv f x = 0}.Finite) : IsNonOscillatory f := by
  by_cases h_empty : {x : ℝ | deriv f x = 0} = ∅
  · refine isNonOscillatory_of_isPiecewiseMonotoneOn_univ hf_diff.continuous
      (isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero convex_univ hf_diff.continuous.continuousOn
        (fun x _ ↦ (hf_diff x).hasDerivAt) fun x _ ↦ ?_)
    intro h0
    have : x ∈ ({x : ℝ | deriv f x = 0} : Set ℝ) := h0
    rw [h_empty] at this
    exact this
  · obtain ⟨x_ne, hx_ne⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
    let S : Finset ℝ := hfin.toFinset
    have hS_ne : S.Nonempty := ⟨x_ne, hfin.mem_toFinset.mpr hx_ne⟩
    let k : ℕ := S.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
    let n : ℕ := k - 1
    have hkn : k = n + 1 := (Nat.succ_pred_eq_of_pos hk_pos).symm
    let e := S.orderIsoOfFin hkn
    let y : Fin (n + 1) → ℝ := fun i ↦ (e i).1
    have hy_strict : StrictMono y := fun i j hij ↦ e.strictMono hij
    have hy_mem : ∀ x : ℝ, deriv f x = 0 → ∃ i : Fin (n + 1), y i = x := by
      intro x hx
      have hxS : x ∈ S := hfin.mem_toFinset.mpr hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hxS⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    refine ⟨hf_diff.continuous, n, y, hy_strict, ?_, ?_, ?_⟩
    · refine isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero (convex_Iio (y 0))
        hf_diff.continuous.continuousOn (fun x _ ↦ (hf_diff x).hasDerivAt) fun x hx h0 ↦ ?_
      obtain ⟨i, hi⟩ := hy_mem x h0
      have h0_le : y 0 ≤ y i := hy_strict.monotone (Fin.zero_le i)
      rw [hi] at h0_le
      linarith [Set.mem_Iio.mp hx]
    · intro i
      refine isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero (convex_Ioo (y i.castSucc) (y i.succ))
        hf_diff.continuous.continuousOn (fun x _ ↦ (hf_diff x).hasDerivAt) fun x hx h0 ↦ ?_
      obtain ⟨j, hj⟩ := hy_mem x h0
      have hj_lt_or_ge : j ≤ i.castSucc ∨ i.succ ≤ j := by
        have : (j : ℕ) ≤ (i : ℕ) ∨ (i : ℕ) + 1 ≤ (j : ℕ) := by omega
        rcases this with h | h
        · left; exact h
        · right; exact h
      rcases hj_lt_or_ge with hle | hge
      · have : y j ≤ y i.castSucc := hy_strict.monotone hle
        rw [hj] at this
        linarith [hx.1]
      · have : y i.succ ≤ y j := hy_strict.monotone hge
        rw [hj] at this
        linarith [hx.2]
    · refine isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero (convex_Ioi (y (Fin.last n)))
        hf_diff.continuous.continuousOn (fun x _ ↦ (hf_diff x).hasDerivAt) fun x hx h0 ↦ ?_
      obtain ⟨i, hi⟩ := hy_mem x h0
      have hle_last : y i ≤ y (Fin.last n) := hy_strict.monotone (Fin.le_last i)
      rw [hi] at hle_last
      linarith [Set.mem_Ioi.mp hx]

/-- **Lemma `finitely`, Part 2** (`main.tex`):
if `deriv f` is analytic on `ℝ` and analytic at infinity, and `f` is non-constant, then `f` is
non-oscillatory. -/
theorem analytic_deriv_analyticAtInfinity_isNonOscillatory {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f)
    (hf'_an : AnalyticOnNhd ℝ (deriv f) Set.univ)
    (hf'_inf : IsAnalyticAtInfinity (deriv f))
    (hf_nc : ∀ c : ℝ, f ≠ fun _ ↦ c) :
    IsNonOscillatory f := by
  have hf'_ne : deriv f ≠ 0 := by
    intro hzero
    refine hf_nc (f 0) (funext fun x ↦ ?_)
    exact is_const_of_deriv_eq_zero hf_diff (fun t ↦ congrFun hzero t) x 0
  exact isNonOscillatory_of_finite_zeros_deriv hf_diff
    (analytic_analyticAtInfinity_finite_zeroes hf'_an hf'_inf hf'_ne)

/-- **Lemma `finitely`, Part 3** (`main.tex`):
if `f` is analytic on `{x | a < |x|}` (`0 ≤ a`) and analytic at infinity, and `f` does not vanish
identically on `{x | a < |x|}`, then `f` has finitely many zeroes in `{x | a + 1 < |x|}`.
Note: because `IsAnalyticAtInfinity f` glues the two rays via `x ↦ f (x⁻¹)` around `0`,
nonvanishing at any point of `{x | a < |x|}` rules out vanishing on either ray. -/
theorem analyticOn_abs_gt_analyticAtInfinity_finite_zeroes {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf_an : AnalyticOnNhd ℝ f {x : ℝ | a < |x|})
    (hf_inf : IsAnalyticAtInfinity f)
    (hf_ne : ∃ x : ℝ, a < |x| ∧ f x ≠ 0) :
    {x : ℝ | a + 1 < |x| ∧ f x = 0}.Finite := by
  obtain ⟨x₀, hx₀_gt, hx₀_ne⟩ := hf_ne
  have hIoi_sub : Set.Ioi a ⊆ {x : ℝ | a < |x|} := fun x hx ↦
    lt_of_lt_of_le (Set.mem_Ioi.mp hx) (le_abs_self x)
  have hIio_sub : Set.Iio (-a) ⊆ {x : ℝ | a < |x|} := fun x hx ↦ by
    have hx_neg : x < 0 := lt_of_lt_of_le (Set.mem_Iio.mp hx) (neg_nonpos.mpr ha)
    change a < |x|
    rw [abs_of_neg hx_neg]
    linarith [Set.mem_Iio.mp hx]
  have htail : ∃ R > 0, ∀ x : ℝ, R < |x| → f x ≠ 0 := by
    rcases le_total 0 x₀ with hx₀_nn | hx₀_neg
    · have hx₀_pos : a < x₀ := by rwa [abs_of_nonneg hx₀_nn] at hx₀_gt
      exact analyticAtInfinity_not_all_zero_on_tail hf_inf isConnected_Ioi (hf_an.mono hIoi_sub)
        ⟨x₀, hx₀_pos, hx₀_ne⟩ ⟨a + 1, by positivity, Or.inl fun x hx ↦ by
          have : a + 1 < x := Set.mem_Ioi.mp hx
          change a < x; linarith⟩
    · have hx₀_neg' : x₀ < -a := by
        have h1 := hx₀_gt
        rw [abs_of_nonpos hx₀_neg] at h1
        linarith
      exact analyticAtInfinity_not_all_zero_on_tail hf_inf isConnected_Iio (hf_an.mono hIio_sub)
        ⟨x₀, hx₀_neg', hx₀_ne⟩ ⟨a + 1, by positivity, Or.inr fun x hx ↦ by
          have : x < -(a + 1) := Set.mem_Iio.mp hx
          change x < -a; linarith⟩
  obtain ⟨R, hR, h_nz⟩ := htail
  let R' := max R (a + 1)
  have h_pos_ne : ∃ x : ℝ, a < x ∧ f x ≠ 0 := by
    refine ⟨R' + 1, by linarith [le_max_right R (a + 1)], h_nz (R' + 1) ?_⟩
    have h1 : 0 < R' + 1 := by linarith [le_max_left R (a + 1), hR]
    rw [abs_of_pos h1]
    linarith [le_max_left R (a + 1)]
  have h_neg_ne : ∃ x : ℝ, x < -a ∧ f x ≠ 0 := by
    refine ⟨-(R' + 1), by linarith [le_max_right R (a + 1)], h_nz (-(R' + 1)) ?_⟩
    have h1 : -(R' + 1) < 0 := by linarith [le_max_left R (a + 1), hR]
    rw [abs_of_neg h1]
    linarith [le_max_left R (a + 1)]
  obtain ⟨xp, hxp_gt, hxp_ne⟩ := h_pos_ne
  obtain ⟨xn, hxn_lt, hxn_ne⟩ := h_neg_ne
  have hcod_pos : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (Set.Ioi a) :=
    (hf_an.mono hIoi_sub).preimage_zero_mem_codiscreteWithin hxp_ne hxp_gt isConnected_Ioi
  have hcod_neg : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (Set.Iio (-a)) :=
    (hf_an.mono hIio_sub).preimage_zero_mem_codiscreteWithin hxn_ne hxn_lt isConnected_Iio
  have hfin_pos := finite_zeroes_on_Icc_of_preimage_mem_codiscrete
    (show Set.Icc (a + 1) R' ⊆ Set.Ioi a from fun x hx ↦ by
      have h1 : a + 1 ≤ x := hx.1
      change a < x; linarith) hcod_pos
  have hfin_neg := finite_zeroes_on_Icc_of_preimage_mem_codiscrete
    (show Set.Icc (-R') (-(a + 1)) ⊆ Set.Iio (-a) from fun x hx ↦ by
      have h1 : x ≤ -(a + 1) := hx.2
      change x < -a; linarith) hcod_neg
  refine (hfin_pos.union hfin_neg).subset fun x ⟨hx_gt, hx_zero⟩ ↦ ?_
  have hx_le : |x| ≤ R' := by
    by_contra hnot
    push Not at hnot
    exact h_nz x (lt_of_le_of_lt (le_max_left R (a + 1)) hnot) hx_zero
  rcases le_total 0 x with hx_nn | hx_np
  · left
    rw [abs_of_nonneg hx_nn] at hx_gt hx_le
    exact ⟨⟨hx_gt.le, hx_le⟩, hx_zero⟩
  · right
    rw [abs_of_nonpos hx_np] at hx_gt hx_le
    exact ⟨⟨by linarith, by linarith⟩, hx_zero⟩

/-- **Lemma `finitely`, Part 4** (`main.tex`):
if `f` is differentiable on `{x | a < |x|}` (`0 ≤ a`) and `deriv f` is analytic on `{x | a < |x|}`
and analytic at infinity, then `f` is eventually monotone (strictly generalizing the paper's
assumption `f|_{|x|>a} ≠ c`, since a function with `deriv f ≡ 0` on `{x | a < |x|}` is constant
and hence monotone on each outer ray). -/
theorem analyticOn_abs_gt_deriv_analyticAtInfinity_isEventuallyMonotone {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a)
    (hf_diff : ∀ x : ℝ, a < |x| → DifferentiableAt ℝ f x)
    (hf'_an : AnalyticOnNhd ℝ (deriv f) {x : ℝ | a < |x|})
    (hf'_inf : IsAnalyticAtInfinity (deriv f)) :
    IsEventuallyMonotone f := by
  by_cases hf'_ne : ∃ x : ℝ, a < |x| ∧ deriv f x ≠ 0
  · have hfin := analyticOn_abs_gt_analyticAtInfinity_finite_zeroes ha hf'_an hf'_inf hf'_ne
    obtain ⟨y₀, hy₀_gt, hy₀_bound⟩ : ∃ y₀ : ℝ, a + 1 < y₀ ∧
        ∀ x : ℝ, a + 1 < |x| → deriv f x = 0 → |x| < y₀ := by
      by_cases h_empty : {x : ℝ | a + 1 < |x| ∧ deriv f x = 0} = ∅
      · refine ⟨a + 2, by linarith, fun x hx h0 ↦ ?_⟩
        have : x ∈ ({x : ℝ | a + 1 < |x| ∧ deriv f x = 0} : Set ℝ) := ⟨hx, h0⟩
        rw [h_empty] at this
        exact this.elim
      · let S : Finset ℝ := hfin.toFinset
        let B : ℝ := S.sup' (by
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
          exact ⟨x, hfin.mem_toFinset.mpr hx⟩) fun x ↦ |x|
        refine ⟨max (a + 2) (B + 1), by linarith [le_max_left (a + 2) (B + 1)], fun x hx h0 ↦ ?_⟩
        have hxB : |x| ≤ B := Finset.le_sup' (f := fun t : ℝ ↦ |t|) (hfin.mem_toFinset.mpr ⟨hx, h0⟩)
        exact lt_of_le_of_lt (by linarith)
          (lt_of_lt_of_le (by linarith) (le_max_right (a + 2) (B + 1)))
    have hy₀_pos : 0 < y₀ := by linarith
    refine ⟨y₀, hy₀_pos, ?_, ?_⟩
    · refine isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero (convex_Iio (-y₀))
        (continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_))
        (fun x hx ↦ (hf_diff x ?_).hasDerivAt) fun x hx h0 ↦ ?_
      · have hx_neg : (x : ℝ) < 0 := lt_trans x.2 (neg_lt_zero.mpr hy₀_pos)
        have hx_gt : a < |(x : ℝ)| := by rw [abs_of_neg hx_neg]; linarith [Set.mem_Iio.mp x.2]
        exact (hf_diff x hx_gt).continuousAt.comp continuous_subtype_val.continuousAt
      · have hx_neg : x < 0 := lt_trans (Set.mem_Iio.mp hx) (neg_lt_zero.mpr hy₀_pos)
        rw [abs_of_neg hx_neg]
        linarith [Set.mem_Iio.mp hx]
      · have hx_neg : x < 0 := lt_trans (Set.mem_Iio.mp hx) (neg_lt_zero.mpr hy₀_pos)
        have hx_gt : a + 1 < |x| := by rw [abs_of_neg hx_neg]; linarith [Set.mem_Iio.mp hx]
        have hlt := hy₀_bound x hx_gt h0
        rw [abs_of_neg hx_neg] at hlt
        linarith [Set.mem_Iio.mp hx]
    · refine isPiecewiseMonotoneOn_of_hasDerivAt_ne_zero (convex_Ioi y₀)
        (continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_))
        (fun x hx ↦ (hf_diff x ?_).hasDerivAt) fun x hx h0 ↦ ?_
      · have hx_gt : a < |(x : ℝ)| := by
          rw [abs_of_pos (lt_trans hy₀_pos (Set.mem_Ioi.mp x.2))]
          linarith [Set.mem_Ioi.mp x.2]
        exact (hf_diff x hx_gt).continuousAt.comp continuous_subtype_val.continuousAt
      · have hx_pos : 0 < x := lt_trans hy₀_pos (Set.mem_Ioi.mp hx)
        rw [abs_of_pos hx_pos]
        linarith [Set.mem_Ioi.mp hx]
      · have hx_pos : 0 < x := lt_trans hy₀_pos (Set.mem_Ioi.mp hx)
        have hx_gt : a + 1 < |x| := by rw [abs_of_pos hx_pos]; linarith [Set.mem_Ioi.mp hx]
        have hlt := hy₀_bound x hx_gt h0
        rw [abs_of_pos hx_pos] at hlt
        linarith [Set.mem_Ioi.mp hx]
  · push Not at hf'_ne
    have hy₀_pos : 0 < a + 1 := by linarith
    refine ⟨a + 1, hy₀_pos, Or.inl ?_, Or.inl ?_⟩
    · refine monotoneOn_of_deriv_nonneg (convex_Iio (-(a + 1)))
        (continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_))
        (fun x hx ↦ (hf_diff x ?_).differentiableWithinAt) fun x hx ↦ ?_
      · have hx_neg : (x : ℝ) < 0 := lt_trans x.2 (neg_lt_zero.mpr hy₀_pos)
        have hx_gt : a < |(x : ℝ)| := by rw [abs_of_neg hx_neg]; linarith [Set.mem_Iio.mp x.2]
        exact (hf_diff x hx_gt).continuousAt.comp continuous_subtype_val.continuousAt
      · have hx_neg : x < 0 := lt_trans (interior_subset hx) (neg_lt_zero.mpr hy₀_pos)
        rw [abs_of_neg hx_neg]
        linarith [Set.mem_Iio.mp (interior_subset hx)]
      · have hx_neg : x < 0 := lt_trans (interior_subset hx) (neg_lt_zero.mpr hy₀_pos)
        have hx_gt : a < |x| := by
          rw [abs_of_neg hx_neg]
          linarith [Set.mem_Iio.mp (interior_subset hx)]
        rw [hf'_ne x hx_gt]
    · refine monotoneOn_of_deriv_nonneg (convex_Ioi (a + 1))
        (continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_))
        (fun x hx ↦ (hf_diff x ?_).differentiableWithinAt) fun x hx ↦ ?_
      · have hx_pos : 0 < (x : ℝ) := lt_trans hy₀_pos x.2
        have hx_gt : a < |(x : ℝ)| := by rw [abs_of_pos hx_pos]; linarith [Set.mem_Ioi.mp x.2]
        exact (hf_diff x hx_gt).continuousAt.comp continuous_subtype_val.continuousAt
      · have hx_pos : 0 < x := lt_trans hy₀_pos (interior_subset hx)
        rw [abs_of_pos hx_pos]
        linarith [Set.mem_Ioi.mp (interior_subset hx)]
      · have hx_pos : 0 < x := lt_trans hy₀_pos (interior_subset hx)
        have hx_gt : a < |x| := by
          rw [abs_of_pos hx_pos]
          linarith [Set.mem_Ioi.mp (interior_subset hx)]
        rw [hf'_ne x hx_gt]

/-- Bundled statement of **Lemma `finitely`** (`main.tex`), combining all four criteria (with
Part 4 strictly generalized by omitting the
unnecessary condition `f|_{|x|>a} ≠ c`). -/
theorem finitely :
    (∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ → IsAnalyticAtInfinity f → f ≠ 0 →
      {x : ℝ | f x = 0}.Finite) ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ f → AnalyticOnNhd ℝ (deriv f) Set.univ →
      IsAnalyticAtInfinity (deriv f) → (∀ c : ℝ, f ≠ fun _ ↦ c) → IsNonOscillatory f) ∧
    (∀ (f : ℝ → ℝ) (a : ℝ), 0 ≤ a → AnalyticOnNhd ℝ f {x : ℝ | a < |x|} →
      IsAnalyticAtInfinity f → (∃ x : ℝ, a < |x| ∧ f x ≠ 0) →
      {x : ℝ | a + 1 < |x| ∧ f x = 0}.Finite) ∧
    (∀ (f : ℝ → ℝ) (a : ℝ), 0 ≤ a → (∀ x : ℝ, a < |x| → DifferentiableAt ℝ f x) →
      AnalyticOnNhd ℝ (deriv f) {x : ℝ | a < |x|} → IsAnalyticAtInfinity (deriv f) →
      IsEventuallyMonotone f) :=
  ⟨fun _ ↦ analytic_analyticAtInfinity_finite_zeroes,
   fun _ ↦ analytic_deriv_analyticAtInfinity_isNonOscillatory,
   fun _ _ ↦ analyticOn_abs_gt_analyticAtInfinity_finite_zeroes,
   fun _ _ ↦ analyticOn_abs_gt_deriv_analyticAtInfinity_isEventuallyMonotone⟩

end Papers.arxiv_2301_07106
