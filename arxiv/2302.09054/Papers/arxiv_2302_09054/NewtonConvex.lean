module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, "Hanging cables and
   spider threads", arXiv:2302.09054 (v1), https://arxiv.org/abs/2302.09054v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# One-Dimensional Newton Iteration for Convex Functions

Defines one-dimensional Newton iteration and establishes global monotone convergence theorems
for twice-differentiable convex functions on real intervals, supporting both right-sided initial
guesses above a simple root and inflection-point initial guesses for decreasing convex functions.

## Main declarations

- `Papers.arxiv_2302_09054.newtonStep`: single scalar Newton step $x - f(x) / f'(x)$.
- `Papers.arxiv_2302_09054.newtonIter`: sequence of scalar Newton iterates starting at $x_0$.
- `Papers.arxiv_2302_09054.tendsto_newtonIter_of_convex_right`: strictly decreasing convergence
  of Newton's method to a root $r$ from any initial guess $x_0 > r$ when $f' > 0$ and $f'' > 0$
  on $(r, x_0]$.
- `Papers.arxiv_2302_09054.tendsto_newtonIter_of_convex_left`: strictly increasing convergence
  of Newton's method to a root $r$ from any initial guess $x_0 < r$ when $f' < 0$ and $f'' > 0$
  on $[x_0, r)$.
- `Papers.arxiv_2302_09054.tendsto_newtonIter_of_convex_inflection`: convergence of Newton's
  method to a root $r \le x_0$ when $f' < 0$ on $(-\infty, x_0]$ and $f'' > 0$ on $(-\infty, x_0)$,
  jumping left of $r$ on the first step when $r < x_0$ and increasing monotonically thereafter.

## Source correspondence

- `hanging_chains.tex`, Proposition 1
  (, lines 288--313) and Proposition 2 (,
  lines 515--578), together with Figures 3B and 5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09054

open Filter Topology

/-- One scalar Newton step $x \mapsto x - f(x) / f'(x)$. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / deriv f x

/-- The sequence of scalar Newton iterates $x_0, x_1, \dots$ defined by
$x_{n+1} = x_n - f(x_n) / f'(x_n)$. -/
noncomputable def newtonIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => newtonStep f (newtonIter f x₀ n)

/-- Unfolding lemma for `newtonStep`. -/
theorem newtonStep_def (f : ℝ → ℝ) (x : ℝ) :
    newtonStep f x = x - f x / deriv f x :=
  rfl

@[simp]
theorem newtonStep_apply (f : ℝ → ℝ) (x : ℝ) :
    newtonStep f x = x - f x / deriv f x :=
  rfl

@[simp]
theorem newtonIter_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    newtonIter f x₀ 0 = x₀ :=
  rfl

@[simp]
theorem newtonIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    newtonIter f x₀ (n + 1) = newtonStep f (newtonIter f x₀ n) :=
  rfl

/-- A root of $f$ is a fixed point of `newtonStep f`. -/
theorem newtonStep_eq_self {f : ℝ → ℝ} {x : ℝ} (hx : f x = 0) :
    newtonStep f x = x := by
  simp [newtonStep, hx]

theorem newtonIter_eq_const_of_root {f : ℝ → ℝ} {x₀ : ℝ} (hx : f x₀ = 0) (n : ℕ) :
    newtonIter f x₀ n = x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, hx]

/-! ### Taylor tangent inequalities under strict convexity -/

/-- Strict tangent-line lower bound on the left of a basepoint: if $r < x$ and $f'' > 0$ on
$(r, x)$, then $f(x) + f'(x)(r - x) < f(r)$. -/
theorem tangent_lt_of_convex_left {f : ℝ → ℝ} {r x : ℝ} (hrx : r < x)
    (hf : DifferentiableOn ℝ f (Set.Icc r x))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc r x))
    (hf'' : ∀ t ∈ Set.Ioo r x, 0 < deriv (deriv f) t) :
    f x + deriv f x * (r - x) < f r := by
  let g₁ : ℝ → ℝ := fun t ↦ f t - f x - deriv f x * (t - x)
  let g₂ : ℝ → ℝ := fun t ↦ (t - x) ^ 2
  have hg₁_cont : ContinuousOn g₁ (Set.Icc r x) :=
    (hf.continuousOn.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg₂_cont : ContinuousOn g₂ (Set.Icc r x) :=
    (continuousOn_id.sub continuousOn_const).pow 2
  have hg₁_deriv : ∀ t ∈ Set.Ioo r x, HasDerivAt g₁ (deriv f t - deriv f x) t := by
    intro t ht
    have hft : HasDerivAt f (deriv f t) t :=
      (hf.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have hlin : HasDerivAt (fun s ↦ deriv f x * (s - x)) (deriv f x * 1) t :=
      ((hasDerivAt_id t).sub_const x).const_mul (deriv f x)
    have hsub := (hft.sub_const (f x)).fun_sub hlin
    simpa [g₁] using hsub
  have hg₂_deriv : ∀ t ∈ Set.Ioo r x, HasDerivAt g₂ (2 * (t - x)) t := by
    intro t _
    have hmul : HasDerivAt (fun s ↦ (s - x) * (s - x)) (1 * (t - x) + (t - x) * 1) t :=
      ((hasDerivAt_id t).sub_const x).mul ((hasDerivAt_id t).sub_const x)
    simpa [g₂, sq, two_mul] using hmul
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    g₁ (fun t ↦ deriv f t - deriv f x) hrx hg₁_cont hg₁_deriv
    g₂ (fun t ↦ 2 * (t - x)) hg₂_cont hg₂_deriv
  have hg₁x : g₁ x = 0 := by simp [g₁]
  have hg₂x : g₂ x = 0 := by simp [g₂]
  rw [hg₁x, hg₂x] at hratio
  have hcx : 0 < x - c := sub_pos.mpr hc.2
  have hrx_sq : 0 < (x - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrx)
  have hf'_cont : ContinuousOn (deriv f) (Set.Icc c x) :=
    hf'.continuousOn.mono (Set.Icc_subset_Icc_left hc.1.le)
  have hf'_deriv : ∀ t ∈ Set.Ioo c x, HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    intro t ht
    have hmem : t ∈ Set.Ioo r x := ⟨hc.1.trans ht.1, ht.2⟩
    exact (hf'.differentiableAt (Icc_mem_nhds hmem.1 hmem.2)).hasDerivAt
  obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f))
    hc.2 hf'_cont hf'_deriv
  have hd_mem : d ∈ Set.Ioo r x := ⟨hc.1.trans hd.1, hd.2⟩
  have hf'_diff : 0 < deriv f x - deriv f c := by
    have h1 : deriv f x - deriv f c = deriv (deriv f) d * (x - c) := by
      have hne : x - c ≠ 0 := hcx.ne'
      field_simp [hne] at hslope
      linarith
    rw [h1]
    exact mul_pos (hf'' d hd_mem) hcx
  have hg₁r_pos : 0 < g₁ r := by
    have hsym : (0 - g₁ r) * (2 * (c - x)) = (0 - g₂ r) * (deriv f c - deriv f x) := hratio.symm
    have hg₂r : g₂ r = (x - r) ^ 2 := by simp [g₂]; ring
    have heq : g₁ r * (2 * (x - c)) = (x - r) ^ 2 * (deriv f x - deriv f c) := by
      calc g₁ r * (2 * (x - c))
          = (0 - g₁ r) * (2 * (c - x)) := by ring
        _ = (0 - g₂ r) * (deriv f c - deriv f x) := hsym
        _ = (x - r) ^ 2 * (deriv f x - deriv f c) := by rw [hg₂r]; ring
    have hpos : 0 < g₁ r * (2 * (x - c)) := by
      rw [heq]
      exact mul_pos hrx_sq hf'_diff
    have h2xc : 0 < 2 * (x - c) := by linarith
    exact (mul_pos_iff_of_pos_right h2xc).mp hpos
  dsimp [g₁] at hg₁r_pos
  linarith

/-- Strict tangent-line lower bound on the right of a basepoint: if $x < r$ and $f'' > 0$ on
$(x, r)$, then $f(x) + f'(x)(r - x) < f(r)$. -/
theorem tangent_lt_of_convex_right {f : ℝ → ℝ} {x r : ℝ} (hxr : x < r)
    (hf : DifferentiableOn ℝ f (Set.Icc x r))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc x r))
    (hf'' : ∀ t ∈ Set.Ioo x r, 0 < deriv (deriv f) t) :
    f x + deriv f x * (r - x) < f r := by
  let g₁ : ℝ → ℝ := fun t ↦ f t - f x - deriv f x * (t - x)
  let g₂ : ℝ → ℝ := fun t ↦ (t - x) ^ 2
  have hg₁_cont : ContinuousOn g₁ (Set.Icc x r) := by
    refine (hf.continuousOn.sub continuousOn_const).sub ?_
    exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc x r) :=
    (continuousOn_id.sub continuousOn_const).pow 2
  have hg₁_deriv : ∀ t ∈ Set.Ioo x r, HasDerivAt g₁ (deriv f t - deriv f x) t := by
    intro t ht
    have hft : HasDerivAt f (deriv f t) t :=
      (hf.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have hlin : HasDerivAt (fun s ↦ deriv f x * (s - x)) (deriv f x * 1) t :=
      ((hasDerivAt_id t).sub_const x).const_mul (deriv f x)
    have hsub := (hft.sub_const (f x)).fun_sub hlin
    simpa [g₁] using hsub
  have hg₂_deriv : ∀ t ∈ Set.Ioo x r, HasDerivAt g₂ (2 * (t - x)) t := by
    intro t _
    have hmul : HasDerivAt (fun s ↦ (s - x) * (s - x)) (1 * (t - x) + (t - x) * 1) t :=
      ((hasDerivAt_id t).sub_const x).mul ((hasDerivAt_id t).sub_const x)
    simpa [g₂, sq, two_mul] using hmul
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    g₁ (fun t ↦ deriv f t - deriv f x) hxr hg₁_cont hg₁_deriv
    g₂ (fun t ↦ 2 * (t - x)) hg₂_cont hg₂_deriv
  have hg₁x : g₁ x = 0 := by simp [g₁]
  have hg₂x : g₂ x = 0 := by simp [g₂]
  rw [hg₁x, hg₂x] at hratio
  have hcx : 0 < c - x := sub_pos.mpr hc.1
  have hxr_sq : 0 < (r - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxr)
  have hf'_cont : ContinuousOn (deriv f) (Set.Icc x c) :=
    hf'.continuousOn.mono (Set.Icc_subset_Icc_right hc.2.le)
  have hf'_deriv : ∀ t ∈ Set.Ioo x c, HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    intro t ht
    have hmem : t ∈ Set.Ioo x r := ⟨ht.1, ht.2.trans hc.2⟩
    exact (hf'.differentiableAt (Icc_mem_nhds hmem.1 hmem.2)).hasDerivAt
  obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f))
    hc.1 hf'_cont hf'_deriv
  have hd_mem : d ∈ Set.Ioo x r := ⟨hd.1, hd.2.trans hc.2⟩
  have hf'_diff : 0 < deriv f c - deriv f x := by
    have h1 : deriv f c - deriv f x = deriv (deriv f) d * (c - x) := by
      have hne : c - x ≠ 0 := hcx.ne'
      field_simp [hne] at hslope
      linarith
    rw [h1]
    exact mul_pos (hf'' d hd_mem) hcx
  have hg₁r_pos : 0 < g₁ r := by
    have hprod : g₁ r * (2 * (c - x)) = g₂ r * (deriv f c - deriv f x) := by
      simpa [sub_zero] using hratio.symm
    have hpos : 0 < g₁ r * (2 * (c - x)) := by
      have hg₂r : g₂ r = (r - x) ^ 2 := rfl
      rw [hprod, hg₂r]
      exact mul_pos hxr_sq hf'_diff
    have h2cx : 0 < 2 * (c - x) := by linarith
    exact (mul_pos_iff_of_pos_right h2cx).mp hpos
  dsimp [g₁] at hg₁r_pos
  linarith

/-! ### Single-step contraction bounds for Newton's method -/

/-- For an increasing convex function with $f(r) = 0$ and $x > r$, one Newton step remains strictly
above $r$ and strictly below $x$. -/
theorem newtonStep_mem_Ioo_of_convex_right {f : ℝ → ℝ} {r x : ℝ} (hrx : r < x)
    (hfr : f r = 0)
    (hf : DifferentiableOn ℝ f (Set.Icc r x))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc r x))
    (hf'_pos : ∀ t ∈ Set.Ioo r x, 0 < deriv f t)
    (hf'_pos_x : 0 < deriv f x)
    (hf'' : ∀ t ∈ Set.Ioo r x, 0 < deriv (deriv f) t) :
    newtonStep f x ∈ Set.Ioo r x := by
  have hfx_pos : 0 < f x := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hrx hf.continuousOn
      (fun t ht ↦ (hf.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt)
    have hne : x - r ≠ 0 := (sub_pos.mpr hrx).ne'
    have h1 : f x - f r = deriv f c * (x - r) := by
      field_simp [hne] at hslope
      linarith
    rw [hfr, sub_zero] at h1
    rw [h1]
    exact mul_pos (hf'_pos c hc) (sub_pos.mpr hrx)
  have htan := tangent_lt_of_convex_left hrx hf hf' hf''
  rw [hfr] at htan
  refine ⟨?_, ?_⟩
  · rw [newtonStep_apply]
    have hdiv : f x / deriv f x < x - r := by
      rw [div_lt_iff₀ hf'_pos_x]
      linarith
    linarith
  · rw [newtonStep_apply]
    have hdiv_pos : 0 < f x / deriv f x := div_pos hfx_pos hf'_pos_x
    linarith

/-- For a decreasing convex function with $f(r) = 0$ and $x < r$, one Newton step remains strictly
above $x$ and strictly below $r$. -/
theorem newtonStep_mem_Ioo_of_convex_left {f : ℝ → ℝ} {x r : ℝ} (hxr : x < r)
    (hfr : f r = 0)
    (hf : DifferentiableOn ℝ f (Set.Icc x r))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc x r))
    (hf'_neg : ∀ t ∈ Set.Ioo x r, deriv f t < 0)
    (hf'_neg_x : deriv f x < 0)
    (hf'' : ∀ t ∈ Set.Ioo x r, 0 < deriv (deriv f) t) :
    newtonStep f x ∈ Set.Ioo x r := by
  have hfx_pos : 0 < f x := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxr hf.continuousOn
      (fun t ht ↦ (hf.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt)
    have hne : r - x ≠ 0 := (sub_pos.mpr hxr).ne'
    have h1 : f r - f x = deriv f c * (r - x) := by
      field_simp [hne] at hslope
      linarith
    rw [hfr, zero_sub] at h1
    have hneg : f x = (-deriv f c) * (r - x) := by linarith
    rw [hneg]
    exact mul_pos (neg_pos.mpr (hf'_neg c hc)) (sub_pos.mpr hxr)
  have htan := tangent_lt_of_convex_right hxr hf hf' hf''
  rw [hfr] at htan
  refine ⟨?_, ?_⟩
  · rw [newtonStep_apply]
    have hdiv_neg : f x / deriv f x < 0 := div_neg_of_pos_of_neg hfx_pos hf'_neg_x
    linarith
  · rw [newtonStep_apply]
    have hdiv : -(f x / deriv f x) < r - x := by
      have hpos : 0 < -deriv f x := neg_pos.mpr hf'_neg_x
      have hmul : f x < (r - x) * (-deriv f x) := by
        have hring : (r - x) * (-deriv f x) = -(deriv f x * (r - x)) := by ring
        linarith
      rw [← div_neg, div_lt_iff₀ hpos]
      exact hmul
    linarith

/-! ### Global monotone convergence theorems -/

/-- **Right-sided convex Newton convergence**: if $r < x_0$, $f(r) = 0$, $f$ is $C^2$ on $[r, x_0]$,
$f' > 0$ on $(r, x_0]$, and $f'' > 0$ on $(r, x_0)$, then the Newton iterates starting at $x_0$
decrease strictly and converge to $r$. -/
theorem tendsto_newtonIter_of_convex_right {f : ℝ → ℝ} {r x₀ : ℝ} (hrx₀ : r < x₀)
    (hfr : f r = 0)
    (hf : DifferentiableOn ℝ f (Set.Icc r x₀))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc r x₀))
    (hf'_pos : ∀ t ∈ Set.Ioc r x₀, 0 < deriv f t)
    (hf'' : ∀ t ∈ Set.Ioo r x₀, 0 < deriv (deriv f) t) :
    StrictAnti (newtonIter f x₀) ∧
      (∀ n, newtonIter f x₀ n ∈ Set.Ioc r x₀) ∧
      Tendsto (newtonIter f x₀) atTop (𝓝 r) := by
  have hmem : ∀ n, newtonIter f x₀ n ∈ Set.Ioc r x₀ := by
    intro n
    induction n with
    | zero => exact ⟨hrx₀, le_rfl⟩
    | succ n ih =>
      have hsub : Set.Icc r (newtonIter f x₀ n) ⊆ Set.Icc r x₀ :=
        Set.Icc_subset_Icc_right ih.2
      have hstep := newtonStep_mem_Ioo_of_convex_right ih.1 hfr
        (hf.mono hsub) (hf'.mono hsub)
        (fun t ht ↦ hf'_pos t ⟨ht.1, ht.2.le.trans ih.2⟩)
        (hf'_pos _ ih)
        (fun t ht ↦ hf'' t ⟨ht.1, ht.2.trans_le ih.2⟩)
      exact ⟨hstep.1, hstep.2.le.trans ih.2⟩
  have hanti : StrictAnti (newtonIter f x₀) := by
    refine strictAnti_nat_of_succ_lt (fun n ↦ ?_)
    have ihn := hmem n
    have hsub : Set.Icc r (newtonIter f x₀ n) ⊆ Set.Icc r x₀ :=
      Set.Icc_subset_Icc_right ihn.2
    exact (newtonStep_mem_Ioo_of_convex_right ihn.1 hfr
      (hf.mono hsub) (hf'.mono hsub)
      (fun t ht ↦ hf'_pos t ⟨ht.1, ht.2.le.trans ihn.2⟩)
      (hf'_pos _ ihn)
      (fun t ht ↦ hf'' t ⟨ht.1, ht.2.trans_le ihn.2⟩)).2
  refine ⟨hanti, hmem, ?_⟩
  have hbdd : BddBelow (Set.range (newtonIter f x₀)) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmem n).1.le
  let L := ⨅ n, newtonIter f x₀ n
  have hL : Tendsto (newtonIter f x₀) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti.antitone hbdd
  have hLr : r ≤ L := le_ciInf (fun n ↦ (hmem n).1.le)
  have hLx₀ : L ≤ x₀ := ciInf_le_of_le hbdd 0 le_rfl
  by_cases h_eq : L = r
  · exact h_eq ▸ hL
  · exfalso
    have hL_mem : L ∈ Set.Ioc r x₀ := ⟨lt_of_le_of_ne hLr (Ne.symm h_eq), hLx₀⟩
    have hf_cont : ContinuousWithinAt f (Set.Icc r x₀) L :=
      hf.continuousOn L ⟨hLr, hLx₀⟩
    have hf'_cont : ContinuousWithinAt (deriv f) (Set.Icc r x₀) L :=
      hf'.continuousOn L ⟨hLr, hLx₀⟩
    have hL_in : ∀ n, newtonIter f x₀ n ∈ Set.Icc r x₀ :=
      fun n ↦ ⟨(hmem n).1.le, (hmem n).2⟩
    have h_tend_within : Tendsto (newtonIter f x₀) atTop (𝓝[Set.Icc r x₀] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL (Eventually.of_forall hL_in)
    have hf_lim : Tendsto (fun n ↦ f (newtonIter f x₀ n)) atTop (𝓝 (f L)) :=
      hf_cont.tendsto.comp h_tend_within
    have hf'_lim : Tendsto (fun n ↦ deriv f (newtonIter f x₀ n)) atTop (𝓝 (deriv f L)) :=
      hf'_cont.tendsto.comp h_tend_within
    have hf'_ne : deriv f L ≠ 0 := (hf'_pos L hL_mem).ne'
    have hstep_lim : Tendsto (fun n ↦ newtonIter f x₀ (n + 1)) atTop
        (𝓝 (L - f L / deriv f L)) :=
      hL.sub (hf_lim.div hf'_lim hf'_ne)
    have hsucc_lim : Tendsto (fun n ↦ newtonIter f x₀ (n + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have heq_lim : L - f L / deriv f L = L := tendsto_nhds_unique hstep_lim hsucc_lim
    have hdiv_zero : f L / deriv f L = 0 := by linarith
    have hfL_zero : f L = 0 := (div_eq_zero_iff.mp hdiv_zero).resolve_right hf'_ne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hL_mem.1
      (hf.continuousOn.mono (Set.Icc_subset_Icc_right hLx₀))
      (fun t ht ↦ (hf.differentiableAt (Icc_mem_nhds ht.1 (ht.2.trans_le hLx₀))).hasDerivAt)
    have hne : L - r ≠ 0 := (sub_pos.mpr hL_mem.1).ne'
    have h1 : f L - f r = deriv f c * (L - r) := by
      field_simp [hne] at hslope
      linarith
    rw [hfL_zero, hfr, sub_zero] at h1
    have hpos : 0 < deriv f c * (L - r) :=
      mul_pos (hf'_pos c ⟨hc.1, hc.2.le.trans hLx₀⟩) (sub_pos.mpr hL_mem.1)
    linarith

/-- **Left-sided convex Newton convergence**: if $x_0 < r$, $f(r) = 0$, $f$ is $C^2$ on $[x_0, r]$,
$f' < 0$ on $[x_0, r)$, and $f'' > 0$ on $(x_0, r)$, then the Newton iterates starting at $x_0$
increase strictly and converge to $r$. -/
theorem tendsto_newtonIter_of_convex_left {f : ℝ → ℝ} {x₀ r : ℝ} (hx₀r : x₀ < r)
    (hfr : f r = 0)
    (hf : DifferentiableOn ℝ f (Set.Icc x₀ r))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Icc x₀ r))
    (hf'_neg : ∀ t ∈ Set.Ico x₀ r, deriv f t < 0)
    (hf'' : ∀ t ∈ Set.Ioo x₀ r, 0 < deriv (deriv f) t) :
    StrictMono (newtonIter f x₀) ∧
      (∀ n, newtonIter f x₀ n ∈ Set.Ico x₀ r) ∧
      Tendsto (newtonIter f x₀) atTop (𝓝 r) := by
  have hmem : ∀ n, newtonIter f x₀ n ∈ Set.Ico x₀ r := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hx₀r⟩
    | succ n ih =>
      have hsub : Set.Icc (newtonIter f x₀ n) r ⊆ Set.Icc x₀ r :=
        Set.Icc_subset_Icc_left ih.1
      have hstep := newtonStep_mem_Ioo_of_convex_left ih.2 hfr
        (hf.mono hsub) (hf'.mono hsub)
        (fun t ht ↦ hf'_neg t ⟨ih.1.trans ht.1.le, ht.2⟩)
        (hf'_neg _ ih)
        (fun t ht ↦ hf'' t ⟨ih.1.trans_lt ht.1, ht.2⟩)
      exact ⟨ih.1.trans hstep.1.le, hstep.2⟩
  have hmono : StrictMono (newtonIter f x₀) := by
    refine strictMono_nat_of_lt_succ (fun n ↦ ?_)
    have ihn := hmem n
    have hsub : Set.Icc (newtonIter f x₀ n) r ⊆ Set.Icc x₀ r :=
      Set.Icc_subset_Icc_left ihn.1
    exact (newtonStep_mem_Ioo_of_convex_left ihn.2 hfr
      (hf.mono hsub) (hf'.mono hsub)
      (fun t ht ↦ hf'_neg t ⟨ihn.1.trans ht.1.le, ht.2⟩)
      (hf'_neg _ ihn)
      (fun t ht ↦ hf'' t ⟨ihn.1.trans_lt ht.1, ht.2⟩)).1
  refine ⟨hmono, hmem, ?_⟩
  have hbdd : BddAbove (Set.range (newtonIter f x₀)) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hmem n).2.le
  let L := ⨆ n, newtonIter f x₀ n
  have hL : Tendsto (newtonIter f x₀) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono.monotone hbdd
  have hx₀L : x₀ ≤ L := le_ciSup_of_le hbdd 0 le_rfl
  have hLr : L ≤ r := ciSup_le (fun n ↦ (hmem n).2.le)
  by_cases h_eq : L = r
  · exact h_eq ▸ hL
  · exfalso
    have hL_mem : L ∈ Set.Ico x₀ r := ⟨hx₀L, lt_of_le_of_ne hLr h_eq⟩
    have hf_cont : ContinuousWithinAt f (Set.Icc x₀ r) L :=
      hf.continuousOn L ⟨hx₀L, hLr⟩
    have hf'_cont : ContinuousWithinAt (deriv f) (Set.Icc x₀ r) L :=
      hf'.continuousOn L ⟨hx₀L, hLr⟩
    have hL_in : ∀ n, newtonIter f x₀ n ∈ Set.Icc x₀ r :=
      fun n ↦ ⟨(hmem n).1, (hmem n).2.le⟩
    have h_tend_within : Tendsto (newtonIter f x₀) atTop (𝓝[Set.Icc x₀ r] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL (Eventually.of_forall hL_in)
    have hf_lim : Tendsto (fun n ↦ f (newtonIter f x₀ n)) atTop (𝓝 (f L)) :=
      hf_cont.tendsto.comp h_tend_within
    have hf'_lim : Tendsto (fun n ↦ deriv f (newtonIter f x₀ n)) atTop (𝓝 (deriv f L)) :=
      hf'_cont.tendsto.comp h_tend_within
    have hf'_ne : deriv f L ≠ 0 := (hf'_neg L hL_mem).ne
    have hstep_lim : Tendsto (fun n ↦ newtonIter f x₀ (n + 1)) atTop
        (𝓝 (L - f L / deriv f L)) :=
      hL.sub (hf_lim.div hf'_lim hf'_ne)
    have hsucc_lim : Tendsto (fun n ↦ newtonIter f x₀ (n + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have heq_lim : L - f L / deriv f L = L := tendsto_nhds_unique hstep_lim hsucc_lim
    have hdiv_zero : f L / deriv f L = 0 := by linarith
    have hfL_zero : f L = 0 := (div_eq_zero_iff.mp hdiv_zero).resolve_right hf'_ne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hL_mem.2
      (hf.continuousOn.mono (Set.Icc_subset_Icc_left hx₀L))
      (fun t ht ↦ (hf.differentiableAt (Icc_mem_nhds (hx₀L.trans_lt ht.1) ht.2)).hasDerivAt)
    have hne : r - L ≠ 0 := (sub_pos.mpr hL_mem.2).ne'
    have h1 : f r - f L = deriv f c * (r - L) := by
      field_simp [hne] at hslope
      linarith
    rw [hfr, hfL_zero, sub_zero] at h1
    have hneg : deriv f c * (r - L) < 0 :=
      mul_neg_of_neg_of_pos (hf'_neg c ⟨hx₀L.trans hc.1.le, hc.2⟩) (sub_pos.mpr hL_mem.2)
    linarith

/-- **Inflection-start convex Newton convergence**: if $r \le x_0$, $f(r) = 0$, $f$ is $C^2$ on
$(-\infty, x_0]$, $f' < 0$ on $(-\infty, x_0]$, and $f'' > 0$ on $(-\infty, x_0)$, then the Newton
iterates starting at $x_0$ converge to $r$. When $r = x_0$ the sequence is constant; when
$r < x_0$ the first step jumps strictly below $r$ and subsequent iterates strictly increase
to $r$. -/
theorem tendsto_newtonIter_of_convex_inflection {f : ℝ → ℝ} {r x₀ : ℝ} (hrx₀ : r ≤ x₀)
    (hfr : f r = 0)
    (hf : DifferentiableOn ℝ f (Set.Iic x₀))
    (hf' : DifferentiableOn ℝ (deriv f) (Set.Iic x₀))
    (hf'_neg : ∀ t ∈ Set.Iic x₀, deriv f t < 0)
    (hf'' : ∀ t ∈ Set.Iio x₀, 0 < deriv (deriv f) t) :
    Tendsto (newtonIter f x₀) atTop (𝓝 r) := by
  rcases eq_or_lt_of_le hrx₀ with rfl | hlt
  · have hconst : newtonIter f r = fun _ ↦ r := funext (newtonIter_eq_const_of_root hfr)
    rw [hconst]
    exact tendsto_const_nhds
  · have hsub : Set.Icc r x₀ ⊆ Set.Iic x₀ := Set.Icc_subset_Iic_self
    have htan := tangent_lt_of_convex_left hlt (hf.mono hsub) (hf'.mono hsub)
      (fun t ht ↦ hf'' t ht.2)
    rw [hfr] at htan
    have hf'_x₀ : deriv f x₀ < 0 := hf'_neg x₀ le_rfl
    have hx₁_lt : newtonIter f x₀ 1 < r := by
      rw [newtonIter_succ, newtonIter_zero, newtonStep_apply]
      have hpos : 0 < -deriv f x₀ := neg_pos.mpr hf'_x₀
      have hmul : f x₀ < (r - x₀) * (-deriv f x₀) := by
        have hring : (r - x₀) * (-deriv f x₀) = -(deriv f x₀ * (r - x₀)) := by ring
        linarith
      have hdiv : -(f x₀ / deriv f x₀) < r - x₀ := by
        rw [← div_neg, div_lt_iff₀ hpos]
        exact hmul
      linarith
    have hsub₁ : Set.Icc (newtonIter f x₀ 1) r ⊆ Set.Iic x₀ :=
      fun t ht ↦ ht.2.trans hlt.le
    have hconv₁ := tendsto_newtonIter_of_convex_left hx₁_lt hfr
      (hf.mono hsub₁) (hf'.mono hsub₁)
      (fun t ht ↦ hf'_neg t (ht.2.le.trans hlt.le))
      (fun t ht ↦ hf'' t (ht.2.trans hlt))
    have hshift : ∀ n, newtonIter f x₀ (n + 1) = newtonIter f (newtonIter f x₀ 1) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [newtonIter_succ, ih]
        rfl
    have hfun : (fun n ↦ newtonIter f x₀ (n + 1)) = newtonIter f (newtonIter f x₀ 1) :=
      funext hshift
    rw [← hfun] at hconv₁
    exact (tendsto_add_atTop_iff_nat 1).mp hconv₁.2.2

end Papers.arxiv_2302_09054
