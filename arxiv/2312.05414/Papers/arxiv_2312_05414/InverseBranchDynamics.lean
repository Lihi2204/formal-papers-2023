module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05414/README.md.
-/

public import Papers.arxiv_2312_05414.HarmonicEstimates

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Section 5 (Part II): Dynamical Performance of the Inverse Branch

Formalization of the second half of Section 5 (Lemma 5.4 and Theorem 5.1) of Shaosong Liu,
*Fisher Zeros and its Critical Behavior for the Ising Model on Sierpinski Gasket*
(`arXiv:2312.05414`), under standard Lean axioms.

Building on `Papers.arxiv_2312_05414.HarmonicEstimates`, we construct the principal inverse
branch $h$ of the renormalization rational map $f(x) = (x^2 - x + 4)/(x + 3)$ on
$\mathbb{C} \setminus [-15, 1]$ satisfying $h(x) - x - 4 \to 0$ as $x \to \infty$, prove its
uniqueness (Lemma 5.4), and establish forward invariance of
$\mathbb{H}_0 = \{\Re(x) > 10\}$, linear real-part drift $\Re(h^{\circ n}(x)) > \Re(x) + 3n$,
the logarithmic error bound
$|h^{\circ n}(x) - x - 4n + 4\log((x + 4n)/x)| < C \log \Re(x) / \Re(x)$, and
$\lim_{n \to \infty} \Im(\log(h^{\circ n}(x))) = 0$ (Theorem 5.1).

## Main declarations

- `Papers.arxiv_2312_05414.invBranchH` and `eq_invBranchH_of_right_inv`: construction,
  holomorphicity, right-inverse property, asymptotic translation behavior, and uniqueness of $h$
  (Lemma 5.4).
- `Papers.arxiv_2312_05414.iterate_invBranchH_mem_rightHalfPlaneTen`,
  `re_iterate_invBranchH_gt`, `exists_const_iterate_invBranchH_bound`,
  `tendsto_im_log_iterate_invBranchH`: forward invariance, drift, logarithmic error bound,
  and vanishing argument of iterates $h^{\circ n}(x)$ on $\mathbb{H}_0$ (Theorem 5.1, equations
  (5.1)–(5.2)).

## Source correspondence

- `\label{iteration of h}` (Theorem 5.1, eqs. (5.1)–(5.2)):
  `iterate_invBranchH_mem_rightHalfPlaneTen`, `re_iterate_invBranchH_gt`,
  `exists_const_iterate_invBranchH_bound`, `tendsto_im_log_iterate_invBranchH`.
- `\label{def of h}` (Lemma 5.4): `invBranchH`, `differentiableOn_invBranchH`,
  `invBranchH_ne_neg_three`, `ratF_invBranchH`, `tendsto_invBranchH_sub_add_four`,
  `eq_invBranchH_of_right_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_05414

open Complex Filter Topology Set

/-! ### Lemma 5.4: Construction, Right-Inverse Property, and Uniqueness of $h$ -/

/-- The principal inverse branch $h(x) = \frac{x + 1 + (x + 7) s(\mathfrak{a}(x))}{2}$ of $f$. -/
noncomputable def invBranchH (x : ℂ) : ℂ :=
  (x + 1 + (x + 7) * principalSqrt (quadDiscrA x)) / 2

theorem invBranchH_def (x : ℂ) :
    invBranchH x = (x + 1 + (x + 7) * principalSqrt (quadDiscrA x)) / 2 := rfl

/-- `invBranchH` is complex-differentiable on $\mathbb{C} \setminus [-15, 1]$
(Lemma 5.4). -/
theorem differentiableOn_invBranchH :
    DifferentiableOn ℂ invBranchH closedSegmentNegFifteenOneᶜ := by
  have ha_diff : DifferentiableOn ℂ quadDiscrA closedSegmentNegFifteenOneᶜ := fun x hx ↦
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (64 : ℂ)).div
        ((differentiableAt_id.add (differentiableAt_const (7 : ℂ))).pow 2)
        (pow_ne_zero 2 (add_seven_ne_zero_of_notMem hx)))).differentiableWithinAt
  have hcomp : DifferentiableOn ℂ (fun x ↦ principalSqrt (quadDiscrA x))
      closedSegmentNegFifteenOneᶜ :=
    differentiableOn_principalSqrt.comp ha_diff (fun _ hx ↦ quadDiscrA_mem_slitPlane hx)
  intro x hx
  have hd1 : DifferentiableWithinAt ℂ (fun z ↦ z + 1) closedSegmentNegFifteenOneᶜ x :=
    (differentiableAt_id.add (differentiableAt_const 1)).differentiableWithinAt
  have hd2 : DifferentiableWithinAt ℂ (fun z ↦ (z + 7) * principalSqrt (quadDiscrA z))
      closedSegmentNegFifteenOneᶜ x :=
    ((differentiableAt_id.add (differentiableAt_const 7)).differentiableWithinAt).mul (hcomp x hx)
  exact (hd1.add hd2).div_const 2

/-- For $x \in \mathbb{C} \setminus [-15, 1]$, $h(x) \neq -3$ (Lemma 5.4). -/
theorem invBranchH_ne_neg_three {x : ℂ} (hx : x ∉ closedSegmentNegFifteenOne) :
    invBranchH x ≠ -3 := by
  intro h
  have hmul : (x + 7) * (principalSqrt (quadDiscrA x) + 1) = 0 := by
    rw [invBranchH_def] at h; linear_combination 2 * h
  rcases mul_eq_zero.mp hmul with h0 | hs1
  · exact add_seven_ne_zero_of_notMem hx h0
  · have hs_re : (principalSqrt (quadDiscrA x)).re = -1 := by
      have := congr_arg Complex.re hs1; simp only [add_re, one_re, zero_re] at this; linarith
    linarith [principalSqrt_re_pos (quadDiscrA_mem_slitPlane hx)]

/-- $h$ is a right inverse of $f$ on $\mathbb{C} \setminus [-15, 1]$: $f(h(x)) = x$
(Lemma 5.4). -/
theorem ratF_invBranchH {x : ℂ} (hx : x ∉ closedSegmentNegFifteenOne) :
    ratF (invBranchH x) = x := by
  have hx7 : x + 7 ≠ 0 := add_seven_ne_zero_of_notMem hx
  have hy3 : invBranchH x + 3 ≠ 0 := fun h ↦
    invBranchH_ne_neg_three hx (eq_neg_of_add_eq_zero_left h)
  have hsq : principalSqrt (quadDiscrA x) ^ 2 = quadDiscrA x :=
    principalSqrt_sq (quadDiscrA_mem_slitPlane hx)
  have hquad : (x + 7) ^ 2 * principalSqrt (quadDiscrA x) ^ 2 = (x + 7) ^ 2 - 64 := by
    rw [hsq, quadDiscrA_def]; field_simp [hx7]
  have hpoly : invBranchH x ^ 2 - invBranchH x + 4 = x * (invBranchH x + 3) := by
    rw [invBranchH_def]; linear_combination (1 / 4 : ℂ) * hquad
  rw [ratF_apply, hpoly, mul_div_cancel_right₀ x hy3]

private lemma invBranchH_sub_add_four_eq {x : ℂ} (hx : x ∉ closedSegmentNegFifteenOne) :
    invBranchH x - x - 4 = -32 / ((x + 7) * (principalSqrt (quadDiscrA x) + 1)) := by
  have hx7 : x + 7 ≠ 0 := add_seven_ne_zero_of_notMem hx
  have hs1 : principalSqrt (quadDiscrA x) + 1 ≠ 0 := by
    intro h
    have hs_re : (principalSqrt (quadDiscrA x)).re = -1 := by
      have := congr_arg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
    linarith [principalSqrt_re_pos (quadDiscrA_mem_slitPlane hx)]
  have hsq : principalSqrt (quadDiscrA x) ^ 2 = quadDiscrA x :=
    principalSqrt_sq (quadDiscrA_mem_slitPlane hx)
  have hdiff : (x + 7) ^ 2 * (principalSqrt (quadDiscrA x) ^ 2 - 1) = -64 := by
    rw [hsq, quadDiscrA_def]; field_simp [hx7]; ring
  rw [invBranchH_def, eq_div_iff (mul_ne_zero hx7 hs1)]
  linear_combination (1 / 2 : ℂ) * hdiff

/-- $h(x) - x - 4 \to 0$ as $x \to \infty$ (Lemma 5.4). -/
theorem tendsto_invBranchH_sub_add_four :
    Filter.Tendsto (fun x : ℂ ↦ invBranchH x - x - 4) (Bornology.cobounded ℂ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hev : ∀ᶠ x : ℂ in Bornology.cobounded ℂ,
      ‖invBranchH x - x - 4‖ ≤ 32 / (‖x‖ - 7) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (15 : ℝ))]
      with x hx
    have hx_not : x ∉ closedSegmentNegFifteenOne := notMem_closedSegmentNegFifteenOne_of_norm_gt hx
    have hs_pos : 0 < (principalSqrt (quadDiscrA x)).re :=
      principalSqrt_re_pos (quadDiscrA_mem_slitPlane hx_not)
    have hs1_gt : 1 < ‖principalSqrt (quadDiscrA x) + 1‖ := by
      have hre : 1 < (principalSqrt (quadDiscrA x) + 1).re := by simp; linarith
      exact lt_of_lt_of_le hre (Complex.re_le_norm _)
    have hx7_ge : ‖x‖ - 7 ≤ ‖x + 7‖ := by simpa using norm_sub_norm_le x (-7)
    have hx7_pos : 0 < ‖x‖ - 7 := by linarith
    rw [invBranchH_sub_add_four_eq hx_not, norm_div, norm_mul,
      show (-32 : ℂ) = ((-32 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonpos (by norm_num), neg_neg]
    have hdenom : ‖x‖ - 7 ≤ ‖x + 7‖ * ‖principalSqrt (quadDiscrA x) + 1‖ := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) hx7_pos hdenom
  have hlim : Filter.Tendsto (fun x : ℂ ↦ 32 / (‖x‖ - 7)) (Bornology.cobounded ℂ) (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_norm_cobounded_atTop tendsto_const_nhds)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim

/-- Uniqueness of the inverse branch $h$ on $\mathbb{C} \setminus [-15, 1]$: any holomorphic right
inverse $g$ of $f$ on $\mathbb{C} \setminus [-15, 1]$ satisfying $g(x) - x - 4 \to 0$ as
$x \to \infty$ coincides with `invBranchH` everywhere on $\mathbb{C} \setminus [-15, 1]$
(Lemma 5.4). -/
theorem eq_invBranchH_of_right_inv {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g closedSegmentNegFifteenOneᶜ)
    (hg_inv : ∀ x ∉ closedSegmentNegFifteenOne, ratF (g x) = x)
    (hg_asymp : Filter.Tendsto (fun x : ℂ ↦ g x - x - 4) (Bornology.cobounded ℂ) (nhds 0)) :
    Set.EqOn g invBranchH closedSegmentNegFifteenOneᶜ := by
  have hev_eq : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, g x = invBranchH x := by
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hg_asymp
    have h2 := tendsto_zero_iff_norm_tendsto_zero.mp tendsto_invBranchH_sub_add_four
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (20 : ℝ)),
      h1.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
      h2.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with x hx20 hg1 hh1
    have hx_not : x ∉ closedSegmentNegFifteenOne :=
      notMem_closedSegmentNegFifteenOne_of_norm_gt (by linarith)
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx20; linarith
    have hgx3 : g x + 3 ≠ 0 := fun h0 ↦ by
      have hrat := hg_inv x hx_not; rw [ratF_apply, h0, div_zero] at hrat; exact hx0 hrat.symm
    have hg_poly : g x ^ 2 - g x + 4 = x * (g x + 3) := by
      have hrat := hg_inv x hx_not; rw [ratF_apply, div_eq_iff hgx3] at hrat; exact hrat
    have hh_poly : invBranchH x ^ 2 - invBranchH x + 4 = x * (invBranchH x + 3) := by
      have hrat := ratF_invBranchH hx_not
      have hy3 : invBranchH x + 3 ≠ 0 := fun h0 ↦
        invBranchH_ne_neg_three hx_not (eq_neg_of_add_eq_zero_left h0)
      rw [ratF_apply, div_eq_iff hy3] at hrat; exact hrat
    have hfac : (g x - invBranchH x) * (g x + invBranchH x - x - 1) = 0 := by
      linear_combination hg_poly - hh_poly
    rcases mul_eq_zero.mp hfac with heq | hother
    · exact eq_of_sub_eq_zero heq
    · exfalso
      have hsum : (g x - x - 4) + (invBranchH x - x - 4) = -(x + 7) := by
        linear_combination hother
      have hnorm_sum : ‖(g x - x - 4) + (invBranchH x - x - 4)‖ < 2 :=
        lt_of_le_of_lt (norm_add_le _ _) (by linarith)
      rw [hsum, norm_neg] at hnorm_sum
      have hx7 : ‖x‖ - 7 ≤ ‖x + 7‖ := by simpa using norm_sub_norm_le x (-7)
      linarith
  rw [Metric.cobounded_eq_cocompact, Filter.eventually_iff, Filter.mem_cocompact] at hev_eq
  obtain ⟨K, hK_comp, hK_sub⟩ := hev_eq
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  let R₀ := max R 20
  let z₀ : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ closedSegmentNegFifteenOneᶜ := by
    apply notMem_closedSegmentNegFifteenOne_of_re_pos
    simp only [z₀, ofReal_re]; linarith [le_max_right R 20]
  have hopen : IsOpen closedSegmentNegFifteenOneᶜ :=
    isClosed_closedSegmentNegFifteenOne.isOpen_compl
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, g z = invBranchH z := by
    have hwithin : Metric.ball z₀ 1 ∈ nhdsWithin z₀ {z₀}ᶜ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one)
    refine Filter.Frequently.mono (Filter.Eventually.frequently hwithin) fun z hz ↦ ?_
    apply hK_sub; intro hzK
    have hnormK : ‖z‖ ≤ R := by simpa using hR hzK
    have hdist : dist z z₀ < 1 := Metric.mem_ball.mp hz
    have hz₀_norm : ‖z₀‖ = R₀ + 1 := by
      simp only [z₀, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_max_right R 20] : 0 ≤ R₀ + 1)]
    have htri : ‖z₀‖ - ‖z‖ ≤ dist z z₀ := by
      rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le z₀ z
    linarith [le_max_left R 20]
  exact (hg_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (differentiableOn_invBranchH.analyticOnNhd hopen)
    isPreconnected_compl_closedSegmentNegFifteenOne hz₀_mem hfreq

/-! ### Theorem 5.1: Iteration Dynamics and Asymptotic Expansion on $\mathbb{H}_0$ -/

private lemma norm_invBranchH_sub_add_four_lt_seventeen_div {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    ‖invBranchH x - x - 4‖ < 17 / (x.re + 7) := by
  have hx_not : x ∉ closedSegmentNegFifteenOne := notMem_closedSegmentNegFifteenOne_of_re_pos
    (lt_trans (by norm_num) (mem_rightHalfPlaneTen.mp hx))
  have hx7_norm : x.re + 7 ≤ ‖x + 7‖ := by
    have : (x + 7).re = x.re + 7 := by simp
    rw [← this]; exact Complex.re_le_norm (x + 7)
  have hs1_gt : 32 / 17 < ‖principalSqrt (quadDiscrA x) + 1‖ := by
    have hre : 32 / 17 < (principalSqrt (quadDiscrA x) + 1).re := by
      simp only [add_re, one_re]; linarith [re_principalSqrt_quadDiscrA_gt hx]
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  rw [invBranchH_sub_add_four_eq hx_not, norm_div, norm_mul,
    show (-32 : ℂ) = ((-32 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonpos (by norm_num), neg_neg]
  have hdenom : (32 / 17) * (x.re + 7) < ‖x + 7‖ * ‖principalSqrt (quadDiscrA x) + 1‖ := by
    nlinarith [mem_rightHalfPlaneTen.mp hx]
  calc 32 / (‖x + 7‖ * ‖principalSqrt (quadDiscrA x) + 1‖)
      < 32 / ((32 / 17) * (x.re + 7)) :=
        div_lt_div_of_pos_left (by norm_num) (by linarith [mem_rightHalfPlaneTen.mp hx]) hdenom
    _ = 17 / (x.re + 7) := by field_simp

private lemma re_invBranchH_gt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    x.re + 3 < (invBranchH x).re := by
  have hx10 := mem_rightHalfPlaneTen.mp hx
  have h1 := norm_invBranchH_sub_add_four_lt_seventeen_div hx
  have h2 : 17 / (x.re + 7) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have habs : |(invBranchH x - x - 4).re| < 1 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm _) (lt_trans h1 h2)
  rw [abs_lt] at habs; simp only [sub_re] at habs; norm_num at habs; linarith

private lemma invBranchH_mem_rightHalfPlaneTen {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    invBranchH x ∈ rightHalfPlaneTen := by
  have hgt := re_invBranchH_gt hx; rw [mem_rightHalfPlaneTen] at hx ⊢; linarith

/-- Forward invariance of $\mathbb{H}_0$ under all iterates $h^{\circ n}$
(Theorem 5.1). -/
theorem iterate_invBranchH_mem_rightHalfPlaneTen {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (n : ℕ) :
    invBranchH^[n] x ∈ rightHalfPlaneTen := by
  induction n with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact invBranchH_mem_rightHalfPlaneTen ih

/-- Strict linear growth of $\Re(h^{\circ n}(x))$ on $\mathbb{H}_0$ for $n \ge 1$
(Theorem 5.1, eq. (5.12)). -/
theorem re_iterate_invBranchH_gt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {n : ℕ} (hn : 1 ≤ n) :
    x.re + 3 * n < (invBranchH^[n] x).re := by
  induction n, hn using Nat.le_induction with
  | base => simpa using re_invBranchH_gt hx
  | succ k hk ih =>
    rw [Function.iterate_succ_apply']
    have hstep := re_invBranchH_gt (iterate_invBranchH_mem_rightHalfPlaneTen hx k)
    push_cast; linarith

private lemma re_iterate_invBranchH_ge {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (n : ℕ) :
    x.re + 3 * n ≤ (invBranchH^[n] x).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · exact (re_iterate_invBranchH_gt hx hpos).le

private lemma iterate_invBranchH_sub_eq_sum (x : ℂ) (n : ℕ) :
    invBranchH^[n] x - x - 4 * (n : ℂ) =
      ∑ j ∈ Finset.range n, (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']; push_cast; ring

private lemma norm_iterate_invBranchH_sub_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {j : ℕ}
    (hj : 1 ≤ j) :
    ‖invBranchH^[j] x - x - 4 * (j : ℂ)‖ < (34 / 3) * Real.log (x.re + 3 * j + 7) := by
  rw [iterate_invBranchH_sub_eq_sum]
  have hsum1 : ‖∑ k ∈ Finset.range j, (invBranchH (invBranchH^[k] x) - invBranchH^[k] x - 4)‖ <
      ∑ k ∈ Finset.range j, 17 / (x.re + 3 * k + 7) := by
    calc ‖∑ k ∈ Finset.range j, (invBranchH (invBranchH^[k] x) - invBranchH^[k] x - 4)‖
        ≤ ∑ k ∈ Finset.range j, ‖invBranchH (invBranchH^[k] x) - invBranchH^[k] x - 4‖ :=
          norm_sum_le _ _
      _ < ∑ k ∈ Finset.range j, 17 / (x.re + 3 * k + 7) := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          intro k _
          have h1 := norm_invBranchH_sub_add_four_lt_seventeen_div
            (iterate_invBranchH_mem_rightHalfPlaneTen hx k)
          have hre := re_iterate_invBranchH_ge hx k
          have h2 : 17 / ((invBranchH^[k] x).re + 7) ≤ 17 / (x.re + 3 * k + 7) :=
            div_le_div_of_nonneg_left (by norm_num)
              (by linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) k]) (by linarith)
          linarith
  have hx7_mem : ((x.re + 7 : ℝ) : ℂ) ∈ rightHalfPlaneTen := by
    rw [mem_rightHalfPlaneTen, ofReal_re]; linarith [mem_rightHalfPlaneTen.mp hx]
  have hharm := norm_sum_inv_lt hx7_mem (p := 3) (by norm_num) (by norm_num) hj
  have hreal_sum :
      ‖∑ k ∈ Finset.range j, (1 : ℂ) / (((x.re + 7 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * k)‖ =
        ∑ k ∈ Finset.range j, 1 / (x.re + 3 * k + 7) := by
    have hcast : (∑ k ∈ Finset.range j, (1 : ℂ) / (((x.re + 7 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * k)) =
        ((∑ k ∈ Finset.range j, 1 / (x.re + 3 * k + 7) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun k _ ↦ by
      have : 0 < x.re + 3 * (k : ℝ) + 7 := by
        linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) k]
      positivity
  have hreal_log :
      ‖Complex.log (((x.re + 7 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * j)‖ = Real.log (x.re + 3 * j + 7) := by
    have hge1 : 1 ≤ x.re + 3 * (j : ℝ) + 7 := by
      linarith [mem_rightHalfPlaneTen.mp hx, Nat.cast_nonneg (α := ℝ) j]
    rw [show ((x.re + 7 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * j = ((x.re + 3 * j + 7 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_log (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hge1)]
  rw [hreal_sum, hreal_log] at hharm
  have hmul : ∑ k ∈ Finset.range j, 17 / (x.re + 3 * k + 7) =
      17 * ∑ k ∈ Finset.range j, 1 / (x.re + 3 * k + 7) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma norm_invBranchH_second_order_lt {y : ℂ} (hy : y ∈ rightHalfPlaneTen) :
    ‖invBranchH y - y - 4 + 16 / (y + 7)‖ < 1024 / ‖y + 7‖ ^ 3 := by
  have hy_not : y ∉ closedSegmentNegFifteenOne := by
    apply notMem_closedSegmentNegFifteenOne_of_re_pos
    linarith [mem_rightHalfPlaneTen.mp hy]
  have hy7 : y + 7 ≠ 0 := add_seven_ne_zero_of_notMem hy_not
  have hslit : quadDiscrA y ∈ Complex.slitPlane := quadDiscrA_mem_slitPlane hy_not
  have hs_pos : 0 < (principalSqrt (quadDiscrA y)).re := principalSqrt_re_pos hslit
  have hsq_raw : principalSqrt (quadDiscrA y) ^ 2 = quadDiscrA y := principalSqrt_sq hslit
  rw [invBranchH_sub_add_four_eq hy_not]
  set s := principalSqrt (quadDiscrA y)
  clear_value s
  have hs1 : s + 1 ≠ 0 := by
    intro h; have hs_re : s.re = -1 := by
      have := congr_arg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
    linarith
  have hdiff : (y + 7) ^ 2 * (s ^ 2 - 1) = -64 := by
    rw [hsq_raw, quadDiscrA_def]; field_simp [hy7]; ring
  have hnum_eq : -32 / ((y + 7) * (s + 1)) + 16 / (y + 7) =
      16 * ((y + 7) ^ 2 * (s ^ 2 - 1)) / ((s + 1) ^ 2 * (y + 7) ^ 3) := by
    field_simp [hy7, hs1]; ring
  have hid : -32 / ((y + 7) * (s + 1)) + 16 / (y + 7) = -1024 / ((s + 1) ^ 2 * (y + 7) ^ 3) := by
    rw [hnum_eq, hdiff]; norm_num
  have hs1_gt : 1 < ‖s + 1‖ := by
    have hre : 1 < (s + 1).re := by simp only [add_re, one_re]; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hy7_pos : 0 < ‖y + 7‖ := norm_pos_iff.mpr hy7
  rw [hid, norm_div, norm_mul, norm_pow, norm_pow,
    show (-1024 : ℂ) = ((-1024 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonpos (by norm_num), neg_neg]
  have hdenom : ‖y + 7‖ ^ 3 < ‖s + 1‖ ^ 2 * ‖y + 7‖ ^ 3 := by
    have : 1 < ‖s + 1‖ ^ 2 := by nlinarith
    nlinarith [pow_pos hy7_pos 3]
  exact div_lt_div_of_pos_left (by norm_num) (pow_pos hy7_pos 3) hdenom

private lemma norm_piece1_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ j ∈ Finset.range n,
        (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))‖ <
      (10240 / 3) * Real.log x.re / x.re := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have h1 : ‖∑ j ∈ Finset.range n,
        (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))‖ <
      1024 * ∑ j ∈ Finset.range n, (1 : ℝ) / (x.re + 7 + 3 * j) ^ 3 := by
    rw [Finset.mul_sum]
    calc ‖∑ j ∈ Finset.range n,
          (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))‖
        ≤ ∑ j ∈ Finset.range n,
            ‖invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7)‖ :=
          norm_sum_le _ _
      _ < ∑ j ∈ Finset.range n, 1024 * ((1 : ℝ) / (x.re + 7 + 3 * j) ^ 3) := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          intro j _
          have hstep := norm_invBranchH_second_order_lt
            (iterate_invBranchH_mem_rightHalfPlaneTen hx j)
          have hre := re_iterate_invBranchH_ge hx j
          have hnorm_ge : x.re + 7 + 3 * (j : ℝ) ≤ ‖invBranchH^[j] x + 7‖ := by
            have : (invBranchH^[j] x + 7).re = (invBranchH^[j] x).re + 7 := by simp
            linarith [Complex.re_le_norm (invBranchH^[j] x + 7)]
          have hpos : 0 < x.re + 7 + 3 * (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have hcube : (x.re + 7 + 3 * (j : ℝ)) ^ 3 ≤ ‖invBranchH^[j] x + 7‖ ^ 3 := by gcongr
          calc ‖invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 +
                16 / (invBranchH^[j] x + 7)‖
              < 1024 / ‖invBranchH^[j] x + 7‖ ^ 3 := hstep
            _ ≤ 1024 / (x.re + 7 + 3 * (j : ℝ)) ^ 3 :=
                div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 3) hcube
            _ = 1024 * ((1 : ℝ) / (x.re + 7 + 3 * (j : ℝ)) ^ 3) := by ring
  have hcube_sum := sum_inv_cube_lt (x := x.re + 7) (p := 3) (by linarith) (by norm_num)
    (by norm_num) hn
  have hlog_gt : 2 < Real.log x.re :=
    lt_trans real_log_ten_gt_two (Real.log_lt_log (by norm_num) hx_re)
  have hdiv : 1 / (x.re + 7) ^ 2 < 1 / x.re :=
    div_lt_div_of_pos_left zero_lt_one (by linarith) (by nlinarith)
  have hmul : 1 / (x.re + 7) ^ 2 < Real.log x.re * (1 / x.re) := by
    nlinarith [show (0 : ℝ) < 1 / x.re by positivity]
  have h1' : 1024 * (10 / (3 * (x.re + 7) ^ 2)) = (10240 / 3) * (1 / (x.re + 7) ^ 2) := by
    field_simp; ring
  have h2' : (10240 / 3) * Real.log x.re / x.re = (10240 / 3) * (Real.log x.re * (1 / x.re)) := by
    ring
  linarith

private lemma norm_piece2_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))‖ <
      (10880 / 9) * Real.log x.re / x.re := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hle_sum : ‖∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))‖ ≤
      (544 / 3) * ∑ j ∈ Finset.range n,
        Real.log (x.re + 7 + 3 * j) / (x.re + 7 + 3 * j) ^ 2 := by
    rw [Finset.mul_sum]
    calc ‖∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))‖
        ≤ ∑ j ∈ Finset.range n, ‖16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n,
            (544 / 3) * (Real.log (x.re + 7 + 3 * j) / (x.re + 7 + 3 * j) ^ 2) := by
          apply Finset.sum_le_sum; intro j _
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, add_zero, sub_self,
              norm_zero]
            exact mul_nonneg (by norm_num)
              (div_nonneg (Real.log_pos (by linarith)).le (sq_nonneg _))
          · have hre_j := re_iterate_invBranchH_ge hx j
            have hpos_j : 0 < x.re + 7 + 3 * (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
            have hnorm1 : x.re + 7 + 3 * (j : ℝ) ≤ ‖invBranchH^[j] x + 7‖ := by
              have : (invBranchH^[j] x + 7).re = (invBranchH^[j] x).re + 7 := by simp
              linarith [Complex.re_le_norm (invBranchH^[j] x + 7)]
            have hnorm2 : x.re + 7 + 3 * (j : ℝ) ≤ ‖x + 4 * j + 7‖ := by
              have : (x + 4 * j + 7).re = x.re + 4 * (j : ℝ) + 7 := by simp
              linarith [Complex.re_le_norm (x + 4 * j + 7), Nat.cast_nonneg (α := ℝ) j]
            have hy7 : invBranchH^[j] x + 7 ≠ 0 := by intro h; simp [h] at hnorm1; linarith
            have hx4j7 : x + 4 * j + 7 ≠ 0 := by intro h; simp [h] at hnorm2; linarith
            have hdiff : 16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7) =
                16 * (invBranchH^[j] x - x - 4 * (j : ℂ)) /
                  ((invBranchH^[j] x + 7) * (x + 4 * j + 7)) := by field_simp [hy7, hx4j7]; ring
            rw [hdiff, norm_div, norm_mul, norm_mul,
              show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.norm_real,
              Real.norm_of_nonneg (by norm_num)]
            have hnum := norm_iterate_invBranchH_sub_lt hx hj
            have hnum' : 16 * ‖invBranchH^[j] x - x - 4 * (j : ℂ)‖ ≤
                (544 / 3) * Real.log (x.re + 7 + 3 * j) := by
              rw [show x.re + 7 + 3 * (j : ℝ) = x.re + 3 * (j : ℝ) + 7 by ring]; linarith
            have hdenom : (x.re + 7 + 3 * (j : ℝ)) ^ 2 ≤
                ‖invBranchH^[j] x + 7‖ * ‖x + 4 * j + 7‖ := by nlinarith
            calc 16 * ‖invBranchH^[j] x - x - 4 * (j : ℂ)‖ /
                  (‖invBranchH^[j] x + 7‖ * ‖x + 4 * j + 7‖)
                ≤ (544 / 3) * Real.log (x.re + 7 + 3 * j) /
                    (‖invBranchH^[j] x + 7‖ * ‖x + 4 * j + 7‖) :=
                  div_le_div_of_nonneg_right hnum' (by positivity)
              _ ≤ (544 / 3) * Real.log (x.re + 7 + 3 * j) / (x.re + 7 + 3 * j) ^ 2 :=
                  div_le_div_of_nonneg_left
                    (mul_nonneg (by norm_num) (Real.log_pos (by linarith)).le)
                    (pow_pos hpos_j 2) hdenom
              _ = (544 / 3) * (Real.log (x.re + 7 + 3 * j) / (x.re + 7 + 3 * j) ^ 2) := by ring
  have hlog_sum := sum_log_div_sq_lt (x := x.re + 7) (p := 3) (by linarith) (by norm_num)
    (by norm_num) hn
  have hlog_sq : Real.log (x.re + 7) < 2 * Real.log x.re := by
    calc Real.log (x.re + 7) < Real.log (x.re ^ 2) := Real.log_lt_log (by linarith) (by nlinarith)
      _ = 2 * Real.log x.re := by rw [Real.log_pow]; norm_num
  have hlog_pos : (0 : ℝ) < Real.log x.re := Real.log_pos (by linarith)
  have hdiv1 : 10 * Real.log (x.re + 7) / (3 * (x.re + 7)) < 20 * Real.log x.re / (3 * x.re) :=
    lt_trans (div_lt_div_of_pos_right (by linarith) (by linarith))
      (div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith))
  have hprod_eq : (544 / 3) * (20 * Real.log x.re / (3 * x.re)) =
      (10880 / 9) * Real.log x.re / x.re := by ring
  linarith

private lemma norm_piece3_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) {n : ℕ} (hn : 1 ≤ n) :
    ‖4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) -
        ∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7)‖ <
      160 * Real.log x.re / x.re := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hx7_re : 0 < (x + 7).re := by simp; linarith
  have hfac : 4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) -
        ∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7) =
      -16 * ((∑ j ∈ Finset.range n, (1 : ℂ) / ((x + 7) + (4 : ℂ) * j)) -
        (1 / (4 : ℂ)) * Complex.log (((x + 7) + (4 : ℂ) * n) / (x + 7))) := by
    have h1 : (∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7)) =
        16 * ∑ j ∈ Finset.range n, (1 : ℂ) / ((x + 7) + (4 : ℂ) * j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [h1, show ((x + 7) + (4 : ℂ) * n) / (x + 7) = (x + 4 * (n : ℂ) + 7) / (x + 7) by ring]
    ring
  rw [hfac, norm_mul, show (-16 : ℂ) = ((-16 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonpos (by norm_num), neg_neg]
  have hharm := norm_sum_inv_sub_log_lt hx7_re (p := 4) (by norm_num) hn
  norm_num at hharm
  simp only [one_div] at hharm ⊢
  have hsum_le : ∑ j ∈ Finset.range n, (4 : ℝ) / ‖(x + 7) + (4 : ℂ) * j‖ ^ 2 ≤
      4 * ∑ j ∈ Finset.range n, (1 : ℝ) / (x.re + 7 + 4 * j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpos : 0 < x.re + 7 + 4 * (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hnorm : x.re + 7 + 4 * (j : ℝ) ≤ ‖(x + 7) + (4 : ℂ) * j‖ := by
      have : ((x + 7) + (4 : ℂ) * j).re = x.re + 7 + 4 * (j : ℝ) := by simp
      linarith [Complex.re_le_norm ((x + 7) + (4 : ℂ) * j)]
    have hsq : (x.re + 7 + 4 * (j : ℝ)) ^ 2 ≤ ‖(x + 7) + (4 : ℂ) * j‖ ^ 2 := by gcongr
    calc (4 : ℝ) / ‖(x + 7) + (4 : ℂ) * j‖ ^ 2
        ≤ 4 / (x.re + 7 + 4 * (j : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 2) hsq
      _ = 4 * ((1 : ℝ) / (x.re + 7 + 4 * (j : ℝ)) ^ 2) := by ring
  have hsq_sum := sum_inv_sq_lt (x := x.re + 7) (p := 4) (by linarith) (by norm_num)
    (by norm_num) hn
  have hlog_gt : 2 < Real.log x.re :=
    lt_trans real_log_ten_gt_two (Real.log_lt_log (by norm_num) hx_re)
  have h1' : 16 * (4 * (10 / (4 * (x.re + 7)))) = 160 / (x.re + 7) := by field_simp; ring
  have h2' : 160 / (x.re + 7) < 160 * Real.log x.re / x.re :=
    lt_trans (div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith))
      (div_lt_div_of_pos_right (by linarith) (by linarith))
  linarith

private lemma norm_piece4_lt {x : ℂ} (hx : x ∈ rightHalfPlaneTen) (n : ℕ) :
    ‖4 * Complex.log ((x + 4 * (n : ℂ)) / x) -
        4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7))‖ <
      168 * Real.log x.re / x.re := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hx_pos : 0 < x.re := by linarith
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx_pos
  have hx4n_re : x.re ≤ (x + 4 * (n : ℂ)).re := by simp
  have hx4n_pos : 0 < (x + 4 * (n : ℂ)).re := by linarith
  have hx4n0 : x + 4 * (n : ℂ) ≠ 0 := by intro h; simp [h] at hx4n_pos
  have hx7_re : 0 < (x + 7).re := by simp; linarith
  have hx4n7_re : 0 < (x + 4 * (n : ℂ) + 7).re := by simp; linarith
  have hid : Complex.log ((x + 4 * (n : ℂ)) / x) -
        Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) =
      Complex.log (1 + 7 / x) - Complex.log (1 + 7 / (x + 4 * (n : ℂ))) := by
    rw [show 1 + 7 / x = (x + 7) / x by field_simp [hx0],
      show 1 + 7 / (x + 4 * (n : ℂ)) = (x + 4 * (n : ℂ) + 7) / (x + 4 * (n : ℂ)) by
        field_simp [hx4n0],
      complex_log_div_of_re_pos hx_pos hx4n_pos, complex_log_div_of_re_pos hx7_re hx4n7_re,
      complex_log_div_of_re_pos hx_pos hx7_re, complex_log_div_of_re_pos hx4n_pos hx4n7_re]
    ring
  have hbound_log : ∀ z : ℂ, ‖z‖ ≤ 7 / 10 → ‖Complex.log (1 + z)‖ ≤ 3 * ‖z‖ := by
    intro z hz
    have h1 := Complex.norm_log_one_add_le (by linarith : ‖z‖ < 1)
    have hinv : (1 - ‖z‖)⁻¹ ≤ 10 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hquad : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ 2 * ‖z‖ := by nlinarith [norm_nonneg z]
    linarith
  have hz1_div : ‖7 / x‖ ≤ 7 / x.re := by
    rw [norm_div, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    exact div_le_div_of_nonneg_left (by norm_num) hx_pos (Complex.re_le_norm x)
  have hz2_div : ‖7 / (x + 4 * (n : ℂ))‖ ≤ 7 / x.re := by
    rw [norm_div, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    exact div_le_div_of_nonneg_left (by norm_num) hx_pos (le_trans hx4n_re (Complex.re_le_norm _))
  have hz1_le : ‖7 / x‖ ≤ 7 / 10 :=
    le_trans hz1_div (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx_re.le)
  have hz2_le : ‖7 / (x + 4 * (n : ℂ))‖ ≤ 7 / 10 :=
    le_trans hz2_div (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx_re.le)
  rw [← mul_sub, hid, norm_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  have hlog_gt : 2 < Real.log x.re :=
    lt_trans real_log_ten_gt_two (Real.log_lt_log (by norm_num) hx_re)
  calc 4 * ‖Complex.log (1 + 7 / x) - Complex.log (1 + 7 / (x + 4 * (n : ℂ)))‖
      ≤ 4 * (‖Complex.log (1 + 7 / x)‖ + ‖Complex.log (1 + 7 / (x + 4 * (n : ℂ)))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 4 * (3 * (7 / x.re) + 3 * (7 / x.re)) := by
        linarith [hbound_log _ hz1_le, hbound_log _ hz2_le]
    _ = 168 / x.re := by ring
    _ < 168 * Real.log x.re / x.re := div_lt_div_of_pos_right (by linarith) hx_pos

/-- Main asymptotic bound on iterates $h^{\circ n}(x)$ in $\mathbb{H}_0$
(Theorem 5.1, eq. (5.1)). -/
theorem exists_const_iterate_invBranchH_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ rightHalfPlaneTen, ∀ n : ℕ, 1 ≤ n →
      ‖invBranchH^[n] x - x - 4 * (n : ℂ) + 4 * Complex.log ((x + 4 * (n : ℂ)) / x)‖ <
        C * Real.log x.re / x.re := by
  refine ⟨10240 / 3 + 10880 / 9 + 160 + 168, by norm_num, fun x hx n hn ↦ ?_⟩
  have hsplit : invBranchH^[n] x - x - 4 * (n : ℂ) + 4 * Complex.log ((x + 4 * (n : ℂ)) / x) =
      (∑ j ∈ Finset.range n,
        (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))) +
      (∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))) +
      (4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) -
        ∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7)) +
      (4 * Complex.log ((x + 4 * (n : ℂ)) / x) -
        4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7))) := by
    rw [iterate_invBranchH_sub_eq_sum]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have htri : ‖(∑ j ∈ Finset.range n,
          (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))) +
        (∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))) +
        (4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) -
          ∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7)) +
        (4 * Complex.log ((x + 4 * (n : ℂ)) / x) -
          4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)))‖ ≤
      ‖∑ j ∈ Finset.range n,
          (invBranchH (invBranchH^[j] x) - invBranchH^[j] x - 4 + 16 / (invBranchH^[j] x + 7))‖ +
        ‖∑ j ∈ Finset.range n, (16 / (x + 4 * j + 7) - 16 / (invBranchH^[j] x + 7))‖ +
        ‖4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7)) -
          ∑ j ∈ Finset.range n, 16 / (x + 4 * j + 7)‖ +
        ‖4 * Complex.log ((x + 4 * (n : ℂ)) / x) -
          4 * Complex.log ((x + 4 * (n : ℂ) + 7) / (x + 7))‖ := by
    calc _ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖_ + _‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
  have hp1 := norm_piece1_lt hx hn; have hp2 := norm_piece2_lt hx hn
  have hp3 := norm_piece3_lt hx hn; have hp4 := norm_piece4_lt hx n
  rw [show (10240 / 3 + 10880 / 9 + 160 + 168) * Real.log x.re / x.re =
      (10240 / 3) * Real.log x.re / x.re + (10880 / 9) * Real.log x.re / x.re +
        160 * Real.log x.re / x.re + 168 * Real.log x.re / x.re by ring]
  linarith

private lemma tendsto_real_log_linear_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (a + b * n) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ Real.log (a + b * n) / (n : ℝ) ∧
        Real.log (a + b * n) / (n : ℝ) ≤ 2 * Real.sqrt (a + b) * Real.sqrt (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / b) + 1)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.one_le_cast.mpr (by omega : 1 ≤ Nat.ceil (1 / b) + 1)) (Nat.cast_le.mpr hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hab_ge_one : 1 ≤ a + b * (n : ℝ) := by
      have hceil : 1 / b ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have hbn : 1 ≤ b * (n : ℝ) := by rwa [div_le_iff₀ hb, mul_comm] at hceil
      linarith
    have hsqrt_pos : 0 < Real.sqrt (a + b * n) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (a + b * n) ≤ 2 * Real.sqrt (a + b * n) := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (a + b * n) = 2 * Real.log (Real.sqrt (a + b * n)) := by
        conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ a + b * n), Real.log_pow]
        norm_num
      linarith
    have hsqrt_le : Real.sqrt (a + b * n) / (n : ℝ) ≤
        Real.sqrt (a + b) * Real.sqrt (1 / (n : ℝ)) := by
      have h1 : Real.sqrt (a + b * n) ≤ Real.sqrt (a + b) * Real.sqrt n := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by nlinarith)
      calc Real.sqrt (a + b * n) / (n : ℝ)
          ≤ Real.sqrt (a + b) * Real.sqrt n / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
        _ = Real.sqrt (a + b) * (Real.sqrt n / (n : ℝ)) := by ring
        _ = Real.sqrt (a + b) * Real.sqrt (1 / (n : ℝ)) := by
            congr 1
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
              div_eq_div_iff hn_pos.ne' (Real.sqrt_ne_zero'.mpr hn_pos),
              one_mul, Real.mul_self_sqrt hn_pos.le]
    have hmul_le : 2 * Real.sqrt (a + b * n) / (n : ℝ) ≤
        2 * Real.sqrt (a + b) * Real.sqrt (1 / (n : ℝ)) := by
      rw [mul_div_assoc]; nlinarith [Real.sqrt_nonneg (a + b)]
    exact ⟨div_nonneg (Real.log_nonneg hab_ge_one) hn_pos.le,
      le_trans (div_le_div_of_nonneg_right hlog_le hn_pos.le) hmul_le⟩
  have hupper : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (a + b) * Real.sqrt (1 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsqrt0 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    simpa using hsqrt0.const_mul (2 * Real.sqrt (a + b))
  exact squeeze_zero' (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2) hupper

private lemma tendsto_div_nat_zero_of_sub_bound {u g : ℕ → ℝ} {c : ℝ}
    (hg : Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop (nhds 0))
    (hb : ∀ n : ℕ, 1 ≤ n → |u n - c| ≤ g n) :
    Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Filter.Tendsto (fun n : ℕ ↦ c * ((1 : ℝ) / (n : ℝ)) - g n / (n : ℝ))
      Filter.atTop (nhds 0) := by simpa using (h1.const_mul c).sub hg
  have hhigh : Filter.Tendsto (fun n : ℕ ↦ c * ((1 : ℝ) / (n : ℝ)) + g n / (n : ℝ))
      Filter.atTop (nhds 0) := by simpa using (h1.const_mul c).add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbi := (abs_le.mp (hb n hn)).1
    rw [le_div_iff₀ hn_pos]
    have hmul : (c * ((1 : ℝ) / (n : ℝ)) - g n / (n : ℝ)) * (n : ℝ) = c - g n := by
      field_simp [hn_pos.ne']
    rw [hmul]; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbi := (abs_le.mp (hb n hn)).2
    rw [div_le_iff₀ hn_pos]
    have hmul : (c * ((1 : ℝ) / (n : ℝ)) + g n / (n : ℝ)) * (n : ℝ) = c + g n := by
      field_simp [hn_pos.ne']
    rw [hmul]; linarith

/-- Vanishing of the argument $\Im(\log(h^{\circ n}(x))) \to 0$ as $n \to \infty$ for
$x \in \mathbb{H}_0$ (Theorem 5.1, eq. (5.2)). -/
theorem tendsto_im_log_iterate_invBranchH {x : ℂ} (hx : x ∈ rightHalfPlaneTen) :
    Filter.Tendsto (fun n : ℕ ↦ (Complex.log (invBranchH^[n] x)).im) Filter.atTop (nhds 0) := by
  have hx_re : 10 < x.re := mem_rightHalfPlaneTen.mp hx
  have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (x.re + 3 * n + 7) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_assoc, add_left_comm, add_comm] using
      tendsto_real_log_linear_div (x.re + 7) 3 (by linarith) (by norm_num)
  have hg_div : Filter.Tendsto
      (fun n : ℕ ↦ ((34 / 3) * Real.log (x.re + 3 * n + 7)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using hlog_div.const_mul (34 / 3)
  have hre_sub : Filter.Tendsto (fun n : ℕ ↦ ((invBranchH^[n] x).re - 4 * (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_div_nat_zero_of_sub_bound (c := x.re) hg_div fun n hn ↦ ?_
    have h := lt_of_le_of_lt (Complex.abs_re_le_norm _) (norm_iterate_invBranchH_sub_lt hx hn)
    simp only [sub_re, mul_re, natCast_re, natCast_im] at h; norm_num at h
    have heq : (invBranchH^[n] x).re - 4 * (n : ℝ) - x.re =
        (invBranchH^[n] x).re - x.re - 4 * (n : ℝ) := by ring
    rw [heq]; exact h.le
  have hre_div : Filter.Tendsto (fun n : ℕ ↦ (invBranchH^[n] x).re / (n : ℝ))
      Filter.atTop (nhds 4) := by
    have hadd : Filter.Tendsto
        (fun n : ℕ ↦ ((invBranchH^[n] x).re - 4 * (n : ℝ)) / (n : ℝ) + 4)
        Filter.atTop (nhds 4) := by
      simpa using hre_sub.add (tendsto_const_nhds (x := (4 : ℝ)))
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]; ring
  have him_div : Filter.Tendsto (fun n : ℕ ↦ (invBranchH^[n] x).im / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_div_nat_zero_of_sub_bound (c := x.im) hg_div fun n hn ↦ ?_
    have h := lt_of_le_of_lt (Complex.abs_im_le_norm _) (norm_iterate_invBranchH_sub_lt hx hn)
    simp only [sub_im, mul_im, natCast_re, natCast_im] at h; norm_num at h; exact h.le
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (invBranchH^[n] x).im / (invBranchH^[n] x).re)
      Filter.atTop (nhds 0) := by
    have hdiv := him_div.div hre_div (by norm_num : (4 : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]; field_simp [hn_ne]
  have hsin_ratio : Filter.Tendsto (fun n : ℕ ↦ (invBranchH^[n] x).im / ‖invBranchH^[n] x‖)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, |(invBranchH^[n] x).im / ‖invBranchH^[n] x‖| ≤
        |(invBranchH^[n] x).im / (invBranchH^[n] x).re| := fun n ↦ by
      have hre_pos : 0 < (invBranchH^[n] x).re := lt_trans (by norm_num)
        (mem_rightHalfPlaneTen.mp (iterate_invBranchH_mem_rightHalfPlaneTen hx n))
      have hnorm_ge : (invBranchH^[n] x).re ≤ ‖invBranchH^[n] x‖ := Complex.re_le_norm _
      rw [abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hre_pos hnorm_ge), abs_of_pos hre_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hre_pos hnorm_ge
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hratio.abs.neg)
      (by simpa using hratio.abs)
      (fun n ↦ by linarith [neg_abs_le ((invBranchH^[n] x).im / ‖invBranchH^[n] x‖), hbound n])
      (fun n ↦ by linarith [le_abs_self ((invBranchH^[n] x).im / ‖invBranchH^[n] x‖), hbound n])
  have harcsin : Filter.Tendsto
      (fun n : ℕ ↦ Real.arcsin ((invBranchH^[n] x).im / ‖invBranchH^[n] x‖))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.arcsin_zero] using
      Real.continuous_arcsin.continuousAt.tendsto.comp hsin_ratio
  refine harcsin.congr fun n ↦ ?_
  have hre_pos : 0 < (invBranchH^[n] x).re := lt_trans (by norm_num)
    (mem_rightHalfPlaneTen.mp (iterate_invBranchH_mem_rightHalfPlaneTen hx n))
  rw [Complex.log_im, arg_of_re_pos_eq_arcsin hre_pos]

end Papers.arxiv_2312_05414

end
