module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2302_01710.UncertaintyRegularAndProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Monotone.Union

/-!
# Single-Fold and Two-Fold Parametric Uncertainty Distributions

This module formalizes under standard Lean axioms the parametric single-fold uncertainty
distributions (linear, triangular, and trapezoidal), their regularity, uncertainty-distribution
realizability, quantile inverses, critical values (optimistic, pessimistic, and expected values) on
genuine uncertain variables, and the triangular and trapezoidal two-fold uncertainty distributions
together with their open-value supports and canonical secondary-space band realizations.

## Main declarations

* `Papers.arxiv_2302_01710.linearUD`, `Papers.arxiv_2302_01710.isRegularUD_linearUD`,
  `Papers.arxiv_2302_01710.invUD_linearUD`, `Papers.arxiv_2302_01710.optimisticVal_of_linearUD`,
  `Papers.arxiv_2302_01710.pessimisticVal_of_linearUD`,
  `Papers.arxiv_2302_01710.expectedVal_of_linearUD`: Linear single-fold uncertainty distribution,
  regularity, quantile inverse, and critical values.
* `Papers.arxiv_2302_01710.triangularUD`, `Papers.arxiv_2302_01710.isRegularUD_triangularUD`,
  `Papers.arxiv_2302_01710.invUD_triangularUD`,
  `Papers.arxiv_2302_01710.optimisticVal_of_triangularUD`,
  `Papers.arxiv_2302_01710.pessimisticVal_of_triangularUD`,
  `Papers.arxiv_2302_01710.expectedVal_of_triangularUD`,
  `Papers.arxiv_2302_01710.exists_triangularUD_optimisticVal_ne_printed`: Triangular single-fold
  uncertainty distribution, regularity, quantile inverse, critical values, and counterexample to
  the unreversed optimistic-value branch formula.
* `Papers.arxiv_2302_01710.trapezoidalUD`, `Papers.arxiv_2302_01710.isRegularUD_trapezoidalUD`,
  `Papers.arxiv_2302_01710.invUD_trapezoidalUD`,
  `Papers.arxiv_2302_01710.optimisticVal_of_trapezoidalUD`,
  `Papers.arxiv_2302_01710.pessimisticVal_of_trapezoidalUD`,
  `Papers.arxiv_2302_01710.expectedVal_of_trapezoidalUD`,
  `Papers.arxiv_2302_01710.exists_trapezoidalUD_optimisticVal_ne_printed`: Trapezoidal
  single-fold uncertainty distribution, regularity, quantile inverse, critical values, and
  counterexample to the unreversed optimistic-value branch formula.
* `Papers.arxiv_2302_01710.triangularTwoFoldUD`,
  `Papers.arxiv_2302_01710.trapezoidalTwoFoldUD`,
  `Papers.arxiv_2302_01710.bandRealization`,
  `Papers.arxiv_2302_01710.triTwoFoldRealization`,
  `Papers.arxiv_2302_01710.traTwoFoldRealization`: Triangular and trapezoidal two-fold
  uncertainty distributions, open-value supports, and canonical secondary-space realizations.

## Source correspondence

* `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v2`):
  - Single-fold linear, triangular, and trapezoidal distributions: `\label{def.4}`, and critical
    values in `\label{thm.3}`, `\label{thm.5}`.
  - Triangular and trapezoidal two-fold distributions: `\label{def.11}` and `\label{def.12}`.

## Formalization Notes

* In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v2`, `\label{thm.4}` part I,
  lines 383–388 and proof lines 402–413), $\xi_{\sup}(\alpha)$ for $\xi \sim \mathcal{TRI}(a, b, c)$
  is written with threshold $\frac{b-a}{c-a}$ and first branch $a + \sqrt{(1-\alpha)(b-a)(c-a)}$ for
  $0 < \alpha \le \frac{b-a}{c-a}$. Since $\xi_{\sup}(\alpha) = \Phi^{-1}(1 - \alpha)$, the
  condition $\Phi(r) \le 1 - \alpha$ lies in $[a, b]$ when $\alpha \ge \frac{c-b}{c-a}$ and in
  $[b, c]$ when $0 < \alpha \le \frac{c-b}{c-a}$. For $(a, b, c) = (0, 1, 5)$ at
  $\alpha = \frac{1}{5} \in (0, \frac{1}{5}]$, $\xi_{\sup}(\frac{1}{5}) = 3$, whereas the printed
  first-branch expression equals $2 \ne 3$ (`exists_triangularUD_optimisticVal_ne_printed`). The
  repaired formula is proved in `optimisticVal_of_triangularUD`.
* Analogously, in `\label{thm.5}` part I (`arXiv:2302.01710v2`, lines 448–454),
  $\xi_{\sup}(\alpha) = \Phi^{-1}(1 - \alpha)$ for $\xi \sim \mathcal{TRA}(a, b, c, d)$ switches at
  $\frac{d-c}{d+c-a-b}$ and $\frac{d+c-2b}{d+c-a-b}$ with reversed outer branches rather than
  $\frac{b-a}{d+c-a-b}$ and $\frac{2c-a-b}{d+c-a-b}$. For $(a, b, c, d) = (0, 1, 2, 3)$ at
  $\alpha = \frac{1}{4} \in (0, \frac{1}{4}]$, $\xi_{\sup}(\frac{1}{4}) = 2$, whereas the printed
  first-branch expression equals $\sqrt{3} \ne 2$
  (`exists_trapezoidalUD_optimisticVal_ne_printed`). The repaired three-branch formula is proved in
  `optimisticVal_of_trapezoidalUD`.
-/

@[expose] public section

namespace Papers.arxiv_2302_01710

/-! ### Analytical and Order-Gluing Helpers -/

private lemma clamped_continuous {f : ℝ → ℝ} {a z : ℝ} (haz : a ≤ z)
    (hcont : ContinuousOn f (Set.Icc a z)) (h_left : ∀ x ≤ a, f x = 0)
    (h_right : ∀ x, z ≤ x → f x = 1) : Continuous f := by
  have h1 : ContinuousOn f (Set.Iic a) := continuousOn_const.congr fun x hx => h_left x hx
  have h2 : ContinuousOn f (Set.Iic z) := by
    have heq : Set.Iic a ∪ Set.Icc a z = Set.Iic z := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => h.elim (fun h1 => h1.trans haz) And.right,
        fun h => (le_total x a).imp id fun hax => ⟨hax, h⟩⟩
    rw [← heq]; exact h1.union_of_isClosed hcont isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := z)]
  exact h2.union_of_isClosed (continuousOn_const.congr fun x hx => h_right x hx)
    isClosed_Iic isClosed_Ici

private lemma continuousOn_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Icc b c)) :
    ContinuousOn f (Set.Icc a c) := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]; exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma strictMonoOn_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  exact StrictMonoOn.union h1 h2 (isGreatest_Icc hab) (isLeast_Icc hbc)

private lemma clamped_monotone {f : ℝ → ℝ} {a z : ℝ} (haz : a ≤ z)
    (hs : StrictMonoOn f (Set.Icc a z)) (ha : f a = 0) (hz : f z = 1)
    (h_left : ∀ x ≤ a, f x = 0) (h_right : ∀ x, z ≤ x → f x = 1) : Monotone f := by
  intro x y hxy
  rcases le_or_gt x a with hxa | hax
  · rw [h_left x hxa]
    rcases le_or_gt y a with hya | hay
    · rw [h_left y hya]
    · rcases le_or_gt z y with hzy | hyz
      · rw [h_right y hzy]; norm_num
      · rw [← ha]; exact hs.monotoneOn ⟨le_rfl, haz⟩ ⟨hay.le, hyz.le⟩ hay.le
  · rcases le_or_gt z x with hzx | hxz
    · rw [h_right x hzx, h_right y (hzx.trans hxy)]
    · rcases le_or_gt z y with hzy | hyz
      · rw [h_right y hzy, ← hz]; exact hs.monotoneOn ⟨hax.le, hxz.le⟩ ⟨haz, le_rfl⟩ hxz.le
      · exact hs.monotoneOn ⟨hax.le, hxz.le⟩ ⟨(hax.trans_le hxy).le, hyz.le⟩ hxy

private lemma clamped_mem_Icc {f : ℝ → ℝ} {a z : ℝ} (hmono : Monotone f) (ha : f a = 0)
    (hz : f z = 1) (h_left : ∀ x ≤ a, f x = 0) (h_right : ∀ x, z ≤ x → f x = 1) (x : ℝ) :
    f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(le_total x a).elim (fun h => by rw [h_left x h]) (fun h => ha ▸ hmono h),
   (le_total z x).elim (fun h => by rw [h_right x h]) (fun h => hz ▸ hmono h)⟩

private lemma clamped_open_support {f : ℝ → ℝ} {a z : ℝ} (haz : a < z)
    (hs : StrictMonoOn f (Set.Icc a z)) (ha : f a = 0) (hz : f z = 1)
    (h_left : ∀ x ≤ a, f x = 0) (h_right : ∀ x, z ≤ x → f x = 1) :
    {x | 0 < f x ∧ f x < 1} = Set.Ioo a z := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨h0, h1⟩ =>
      ⟨by by_contra h; push Not at h; rw [h_left x h] at h0; exact lt_irrefl 0 h0,
       by by_contra h; push Not at h; rw [h_right x h] at h1; exact lt_irrefl 1 h1⟩,
    fun ⟨hax, hxz⟩ => ⟨ha ▸ hs ⟨le_rfl, haz.le⟩ ⟨hax.le, hxz.le⟩ hax,
      hz ▸ hs ⟨hax.le, hxz.le⟩ ⟨haz.le, le_rfl⟩ hxz⟩⟩

private lemma clamped_tendsto_atBot {f : ℝ → ℝ} {a : ℝ} (h_left : ∀ x ≤ a, f x = 0) :
    Filter.Tendsto f Filter.atBot (nhds 0) :=
  tendsto_const_nhds.congr' <|
    Filter.eventuallyEq_of_mem (Filter.Iic_mem_atBot a) fun x hx => (h_left x hx).symm

private lemma clamped_tendsto_atTop {f : ℝ → ℝ} {z : ℝ} (h_right : ∀ x, z ≤ x → f x = 1) :
    Filter.Tendsto f Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr' <|
    Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop z) fun x hx => (h_right x hx).symm

private lemma strictMonoOn_sq_shift {a k c0 : ℝ} (hk : 0 < k) :
    StrictMonoOn (fun x => c0 + k * (x - a) ^ 2) (Set.Ici a) := fun x hx y _ hxy => by
  have := sub_nonneg.mpr hx; have := sub_lt_sub_right hxy a
  have : (x - a) ^ 2 < (y - a) ^ 2 := by nlinarith
  nlinarith

private lemma strictMonoOn_neg_sq_shift {z k c0 : ℝ} (hk : 0 < k) :
    StrictMonoOn (fun x => c0 - k * (z - x) ^ 2) (Set.Iic z) := fun x _ y hy hxy => by
  have := sub_nonneg.mpr hy; have := sub_lt_sub_left hxy z
  have : (z - y) ^ 2 < (z - x) ^ 2 := by nlinarith
  nlinarith

private lemma sqrt_le_of_sq {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v ^ 2) : Real.sqrt u ≤ v :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hv)

private lemma integral_sub_sq (u v a : ℝ) :
    ∫ r in u..v, (r - a) ^ 2 = ((v - a) ^ 3 - (u - a) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) a, integral_pow]; norm_num

private lemma integral_const_sub_sq (u v c : ℝ) :
    ∫ r in u..v, (c - r) ^ 2 = ((c - u) ^ 3 - (c - v) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) c, integral_pow]; norm_num

/-! ### 1. Single-Fold Parametric Uncertainty Distributions and Quantile Inverses -/

/-- Single-fold linear uncertainty distribution $\mathcal{L}(a, b)$ on $\mathbb{R}$. -/
noncomputable def linearUD (a b x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1
theorem linearUD_def (a b x : ℝ) :
    linearUD a b x = if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1 := rfl
@[grind =] theorem linearUD_apply (a b x : ℝ) :
    linearUD a b x = if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1 := rfl
/-- Left tail evaluation of `linearUD` for `x ≤ a`. -/
@[simp, grind =] theorem linearUD_of_le_left {a b x : ℝ} (hx : x ≤ a) : linearUD a b x = 0 := by
  simp [linearUD, hx]
/-- Boundary evaluation `linearUD a b a = 0`. -/
@[grind =] theorem linearUD_left (a b : ℝ) : linearUD a b a = 0 := by simp [linearUD]
/-- Evaluation of `linearUD` on `[a, b]`. -/
theorem linearUD_of_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    linearUD a b x = (x - a) / (b - a) := by
  rcases hx with ⟨hax, _⟩; simp only [linearUD]; split_ifs with h1
  · rw [le_antisymm h1 hax]; simp
  · rfl
/-- Right tail evaluation of `linearUD` for `b ≤ x` when `a < b`. -/
@[simp, grind =] theorem linearUD_of_ge_right {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    linearUD a b x = 1 := by
  simp only [linearUD, not_le.mpr (hab.trans_le hx), ↓reduceIte]; split_ifs with hxb
  · rw [le_antisymm hxb hx]; exact div_self (sub_ne_zero.mpr hab.ne')
  · rfl
/-- Boundary evaluation `linearUD a b b = 1` when `a < b`. -/
@[grind =] theorem linearUD_right {a b : ℝ} (hab : a < b) : linearUD a b b = 1 :=
  linearUD_of_ge_right hab le_rfl

/-- Strict monotonicity of `linearUD a b` on `[a, b]` when `a < b`. -/
theorem strictMonoOn_Icc_linearUD {a b : ℝ} (hab : a < b) :
    StrictMonoOn (linearUD a b) (Set.Icc a b) := fun _ hx _ hy hxy => by
  rw [linearUD_of_Icc hx, linearUD_of_Icc hy]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hab)

/-- Continuity of `linearUD a b` when `a < b`. -/
theorem continuous_linearUD {a b : ℝ} (hab : a < b) : Continuous (linearUD a b) :=
  clamped_continuous hab.le
    (((continuous_id.sub continuous_const).div_const (b - a)).continuousOn.congr
      fun _ hx => linearUD_of_Icc hx)
    (fun _ hx => linearUD_of_le_left hx) (fun _ hx => linearUD_of_ge_right hab hx)
/-- Monotonicity of `linearUD a b` when `a < b`. -/
theorem monotone_linearUD {a b : ℝ} (hab : a < b) : Monotone (linearUD a b) :=
  clamped_monotone hab.le (strictMonoOn_Icc_linearUD hab) (linearUD_left a b) (linearUD_right hab)
    (fun _ hx => linearUD_of_le_left hx) (fun _ hx => linearUD_of_ge_right hab hx)
/-- Values of `linearUD a b` lie in `[0, 1]` when `a < b`. -/
theorem linearUD_mem_Icc {a b : ℝ} (hab : a < b) (x : ℝ) : linearUD a b x ∈ Set.Icc (0 : ℝ) 1 :=
  clamped_mem_Icc (monotone_linearUD hab) (linearUD_left a b) (linearUD_right hab)
    (fun _ hx => linearUD_of_le_left hx) (fun _ hx => linearUD_of_ge_right hab hx) x
/-- The open support `{x | 0 < linearUD a b x ∧ linearUD a b x < 1}` equals `(a, b)`. -/
theorem linearUD_open_support {a b : ℝ} (hab : a < b) :
    {x | 0 < linearUD a b x ∧ linearUD a b x < 1} = Set.Ioo a b :=
  clamped_open_support hab (strictMonoOn_Icc_linearUD hab) (linearUD_left a b) (linearUD_right hab)
    (fun _ hx => linearUD_of_le_left hx) (fun _ hx => linearUD_of_ge_right hab hx)
/-- Strict monotonicity of `linearUD a b` on `{x | 0 < linearUD a b x ∧ linearUD a b x < 1}`. -/
theorem strictMonoOn_linearUD {a b : ℝ} (hab : a < b) :
    StrictMonoOn (linearUD a b) {x | 0 < linearUD a b x ∧ linearUD a b x < 1} := by
  rw [linearUD_open_support hab]; exact (strictMonoOn_Icc_linearUD hab).mono Set.Ioo_subset_Icc_self
/-- Left limit of `linearUD a b` at `-∞`. -/
theorem tendsto_linearUD_atBot (a b : ℝ) : Filter.Tendsto (linearUD a b) Filter.atBot (nhds 0) :=
  clamped_tendsto_atBot fun _ hx => linearUD_of_le_left hx
/-- Right limit of `linearUD a b` at `+∞` when `a < b`. -/
theorem tendsto_linearUD_atTop {a b : ℝ} (hab : a < b) :
    Filter.Tendsto (linearUD a b) Filter.atTop (nhds 1) :=
  clamped_tendsto_atTop fun _ hx => linearUD_of_ge_right hab hx
/-- Regularity of `linearUD a b` when `a < b`. -/
theorem isRegularUD_linearUD {a b : ℝ} (hab : a < b) : IsRegularUD (linearUD a b) :=
  ⟨continuous_linearUD hab, strictMonoOn_linearUD hab, tendsto_linearUD_atBot a b,
    tendsto_linearUD_atTop hab⟩
/-- Realizability of `linearUD a b` as a single-fold uncertainty distribution when `a < b`. -/
theorem isUncertaintyDist_linearUD {a b : ℝ} (hab : a < b) : IsUncertaintyDist (linearUD a b) :=
  (isRegularUD_linearUD hab).isUncertaintyDist (linearUD_mem_Icc hab)

/-- Closed-form quantile inverse `invUD (linearUD a b) α = (1 - α) * a + α * b` on `(0, 1)`. -/
theorem invUD_linearUD {a b α : ℝ} (hab : a < b) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (linearUD a b) α = (1 - α) * a + α * b := by
  refine ((isRegularUD_linearUD hab).invUD_eq_iff (linearUD_mem_Icc hab) hα).mpr ?_
  rw [linearUD_of_Icc ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩]
  have := sub_ne_zero.mpr hab.ne'; field_simp; ring

/-- Closed-form expected-value tail integral for `linearUD a b`. -/
theorem integral_one_sub_linearUD {a b : ℝ} (hab : a < b) :
    a + ∫ r in a..b, (1 - linearUD a b r) = (a + b) / 2 := by
  have hcongr : ∫ r in a..b, (1 - linearUD a b r) = ∫ r in a..b, (1 - (r - a) / (b - a)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab.le] at hr; rw [linearUD_of_Icc hr]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x => x) a]
  simp only [sub_self, smul_eq_mul, mul_one, show ∫ x in (0 : ℝ)..(b - a), x = (b - a) ^ 2 / 2 by
    simp]
  have := sub_ne_zero.mpr hab.ne'; field_simp; ring

/-- Single-fold triangular uncertainty distribution $\mathcal{TRI}(a, b, c)$ on $\mathbb{R}$. -/
noncomputable def triangularUD (a b c x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then (x - a) ^ 2 / ((b - a) * (c - a))
  else if x ≤ c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) else 1
theorem triangularUD_def (a b c x : ℝ) :
    triangularUD a b c x = if x ≤ a then 0 else if x ≤ b then (x - a) ^ 2 / ((b - a) * (c - a))
      else if x ≤ c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) else 1 := rfl
@[grind =] theorem triangularUD_apply (a b c x : ℝ) :
    triangularUD a b c x = if x ≤ a then 0 else if x ≤ b then (x - a) ^ 2 / ((b - a) * (c - a))
      else if x ≤ c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) else 1 := rfl
/-- Left tail evaluation of `triangularUD` for `x ≤ a`. -/
@[simp, grind =] theorem triangularUD_of_le_left {a b c x : ℝ} (hx : x ≤ a) :
    triangularUD a b c x = 0 := by simp [triangularUD, hx]
/-- Boundary evaluation `triangularUD a b c a = 0`. -/
@[grind =] theorem triangularUD_left (a b c : ℝ) : triangularUD a b c a = 0 := by
  simp [triangularUD]
/-- Midpoint evaluation `triangularUD a b c b = (b - a) / (c - a)` when `a < b`. -/
@[simp, grind =] theorem triangularUD_mid {a b c : ℝ} (hab : a < b) :
    triangularUD a b c b = (b - a) / (c - a) := by
  simp only [triangularUD, not_le.mpr hab, le_rfl, ↓reduceIte]
  rw [sq, mul_div_mul_left _ _ (sub_ne_zero.mpr hab.ne')]
/-- Right tail evaluation of `triangularUD` for `c ≤ x` when `a < b < c`. -/
@[simp, grind =] theorem triangularUD_of_ge_right {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : c ≤ x) : triangularUD a b c x = 1 := by
  simp only [triangularUD, not_le.mpr ((hab.trans hbc).trans_le hx),
    not_le.mpr (hbc.trans_le hx), ↓reduceIte]; split_ifs with hxc
  · rw [le_antisymm hxc hx]; simp
  · rfl
/-- Boundary evaluation `triangularUD a b c c = 1` when `a < b < c`. -/
@[grind =] theorem triangularUD_right {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    triangularUD a b c c = 1 := triangularUD_of_ge_right hab hbc le_rfl
/-- Evaluation of `triangularUD` on `[a, b]`. -/
theorem triangularUD_of_Icc_left {a b c x : ℝ} (hx : x ∈ Set.Icc a b) :
    triangularUD a b c x = (x - a) ^ 2 / ((b - a) * (c - a)) := by
  rcases hx with ⟨hax, _⟩; simp only [triangularUD]; split_ifs with h1
  · rw [le_antisymm h1 hax]; simp
  · rfl
/-- Evaluation of `triangularUD` on `[b, c]` when `a < b < c`. -/
theorem triangularUD_of_Icc_right {a b c x : ℝ} (hab : a < b) (hbc : b < c) (hx : x ∈ Set.Icc b c) :
    triangularUD a b c x = 1 - (c - x) ^ 2 / ((c - a) * (c - b)) := by
  rcases hx with ⟨hbx, _⟩
  simp only [triangularUD, not_le.mpr (hab.trans_le hbx), ↓reduceIte]; split_ifs with h1
  · rw [le_antisymm h1 hbx]
    have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr hbc.ne'
    have := sub_ne_zero.mpr (hab.trans hbc).ne'; field_simp; ring
  · rfl

/-- Strict monotonicity of `triangularUD a b c` on `[a, c]` when `a < b < c`. -/
theorem strictMonoOn_Icc_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMonoOn (triangularUD a b c) (Set.Icc a c) := by
  refine strictMonoOn_glue hab.le hbc.le ?_ ?_
  · have hk : 0 < 1 / ((b - a) * (c - a)) :=
      div_pos one_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc)))
    refine ((strictMonoOn_sq_shift (k := 1 / ((b - a) * (c - a))) (c0 := 0) hk).mono
      fun _ (hx : _ ∈ Set.Icc a b) => hx.1).congr fun x hx => ?_
    rw [triangularUD_of_Icc_left hx]; ring
  · have hk : 0 < 1 / ((c - a) * (c - b)) :=
      div_pos one_pos (mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc))
    refine ((strictMonoOn_neg_sq_shift (k := 1 / ((c - a) * (c - b))) (c0 := 1) hk).mono
      fun _ (hx : _ ∈ Set.Icc b c) => hx.2).congr fun x hx => ?_
    rw [triangularUD_of_Icc_right hab hbc hx]; ring

/-- Continuity of `triangularUD a b c` when `a < b < c`. -/
theorem continuous_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Continuous (triangularUD a b c) :=
  clamped_continuous (hab.trans hbc).le
    (continuousOn_glue hab.le hbc.le
      ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => triangularUD_of_Icc_left hx)
      ((Continuous.continuousOn (by fun_prop)).congr
        fun _ hx => triangularUD_of_Icc_right hab hbc hx))
    (fun _ hx => triangularUD_of_le_left hx) (fun _ hx => triangularUD_of_ge_right hab hbc hx)
/-- Monotonicity of `triangularUD a b c` when `a < b < c`. -/
theorem monotone_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Monotone (triangularUD a b c) :=
  clamped_monotone (hab.trans hbc).le (strictMonoOn_Icc_triangularUD hab hbc)
    (triangularUD_left a b c) (triangularUD_right hab hbc)
    (fun _ hx => triangularUD_of_le_left hx) (fun _ hx => triangularUD_of_ge_right hab hbc hx)
/-- Values of `triangularUD a b c` lie in `[0, 1]` when `a < b < c`. -/
theorem triangularUD_mem_Icc {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    triangularUD a b c x ∈ Set.Icc (0 : ℝ) 1 :=
  clamped_mem_Icc (monotone_triangularUD hab hbc) (triangularUD_left a b c)
    (triangularUD_right hab hbc) (fun _ hx => triangularUD_of_le_left hx)
    (fun _ hx => triangularUD_of_ge_right hab hbc hx) x
/-- The open support `{x | 0 < triangularUD a b c x ∧ triangularUD a b c x < 1}` equals `(a, c)`. -/
theorem triangularUD_open_support {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    {x | 0 < triangularUD a b c x ∧ triangularUD a b c x < 1} = Set.Ioo a c :=
  clamped_open_support (hab.trans hbc) (strictMonoOn_Icc_triangularUD hab hbc)
    (triangularUD_left a b c) (triangularUD_right hab hbc)
    (fun _ hx => triangularUD_of_le_left hx) (fun _ hx => triangularUD_of_ge_right hab hbc hx)
/-- Strict monotonicity of `triangularUD a b c` on its open support. -/
theorem strictMonoOn_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMonoOn (triangularUD a b c)
      {x | 0 < triangularUD a b c x ∧ triangularUD a b c x < 1} := by
  rw [triangularUD_open_support hab hbc]
  exact (strictMonoOn_Icc_triangularUD hab hbc).mono Set.Ioo_subset_Icc_self
/-- Left limit of `triangularUD a b c` at `-∞`. -/
theorem tendsto_triangularUD_atBot (a b c : ℝ) :
    Filter.Tendsto (triangularUD a b c) Filter.atBot (nhds 0) :=
  clamped_tendsto_atBot fun _ hx => triangularUD_of_le_left hx
/-- Right limit of `triangularUD a b c` at `+∞` when `a < b < c`. -/
theorem tendsto_triangularUD_atTop {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Filter.Tendsto (triangularUD a b c) Filter.atTop (nhds 1) :=
  clamped_tendsto_atTop fun _ hx => triangularUD_of_ge_right hab hbc hx
/-- Regularity of `triangularUD a b c` when `a < b < c`. -/
theorem isRegularUD_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    IsRegularUD (triangularUD a b c) :=
  ⟨continuous_triangularUD hab hbc, strictMonoOn_triangularUD hab hbc,
    tendsto_triangularUD_atBot a b c, tendsto_triangularUD_atTop hab hbc⟩
/-- Realizability of `triangularUD a b c` as an uncertainty distribution when `a < b < c`. -/
theorem isUncertaintyDist_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    IsUncertaintyDist (triangularUD a b c) :=
  (isRegularUD_triangularUD hab hbc).isUncertaintyDist (triangularUD_mem_Icc hab hbc)

/-- Closed-form quantile inverse `invUD (triangularUD a b c) α` on `(0, 1)`. -/
theorem invUD_triangularUD {a b c α : ℝ} (hab : a < b) (hbc : b < c) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (triangularUD a b c) α =
      if α ≤ (b - a) / (c - a) then a + Real.sqrt (α * (b - a) * (c - a))
      else c - Real.sqrt ((1 - α) * (c - a) * (c - b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  refine ((isRegularUD_triangularUD hab hbc).invUD_eq_iff (triangularUD_mem_Icc hab hbc) hα).mpr ?_
  split_ifs with h
  · set q := α * (b - a) * (c - a)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hα.1.le hba.le) hca.le
    have hq_le : q ≤ (b - a) ^ 2 := by nlinarith [(le_div_iff₀ hca).mp h]
    rw [triangularUD_of_Icc_left ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq hba.le hq_le]⟩,
      show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hca.ne'; field_simp
  · push Not at h
    set q := (1 - α) * (c - a) * (c - b)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by linarith [hα.2]) hca.le) hcb.le
    have hq_le : q ≤ (c - b) ^ 2 := by nlinarith [(div_lt_iff₀ hca).mp h]
    rw [triangularUD_of_Icc_right hab hbc ⟨by linarith [sqrt_le_of_sq hcb.le hq_le],
      by linarith [Real.sqrt_nonneg q]⟩,
      show c - (c - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hcb.ne'; have := hca.ne'; field_simp; ring

/-- Closed-form expected-value tail integral for `triangularUD a b c`. -/
theorem integral_one_sub_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    a + ∫ r in a..c, (1 - triangularUD a b c r) = (a + b + c) / 3 := by
  have hcont : Continuous fun r => 1 - triangularUD a b c r :=
    continuous_const.sub (continuous_triangularUD hab hbc)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b c)]
  have h1 : ∫ r in a..b, (1 - triangularUD a b c r) =
      ∫ r in a..b, (1 - (r - a) ^ 2 / ((b - a) * (c - a))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab.le] at hr; rw [triangularUD_of_Icc_left hr]
  have h2 : ∫ r in b..c, (1 - triangularUD a b c r) =
      ∫ r in b..c, ((c - r) ^ 2 / ((c - a) * (c - b))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hbc.le] at hr; rw [triangularUD_of_Icc_right hab hbc hr]; ring
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_sub_sq, integral_const_sub_sq]
  simp only [smul_eq_mul, mul_one]
  have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr hbc.ne'
  have := sub_ne_zero.mpr (hab.trans hbc).ne'; field_simp; ring

/-- Closed-form density integral `∫ r in a..c, r * deriv (triangularUD a b c) r = (a + b + c) / 3`
when `a < b < c`. -/
theorem integral_mul_deriv_triangularUD {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ r in a..c, r * deriv (triangularUD a b c) r = (a + b + c) / 3 := by
  have hd_left : ∀ r ∈ Set.Ioo a b,
      deriv (triangularUD a b c) r = 2 * (r - a) / ((b - a) * (c - a)) := fun r hr => by
    have hev : triangularUD a b c =ᶠ[nhds r] fun x => (x - a) ^ 2 / ((b - a) * (c - a)) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun _ hx =>
        triangularUD_of_Icc_left ⟨hx.1.le, hx.2.le⟩
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2 / ((b - a) * (c - a)))
        ((2 * (r - a) ^ (2 - 1) * 1) / ((b - a) * (c - a))) r :=
      (HasDerivAt.pow ((hasDerivAt_id r).sub_const a) 2).div_const ((b - a) * (c - a))
    rw [hd1.deriv]; ring
  have hd_right : ∀ r ∈ Set.Ioo b c,
      deriv (triangularUD a b c) r = 2 * (c - r) / ((c - a) * (c - b)) := fun r hr => by
    have hev : triangularUD a b c =ᶠ[nhds r] fun x => 1 - (c - x) ^ 2 / ((c - a) * (c - b)) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun _ hx =>
        triangularUD_of_Icc_right hab hbc ⟨hx.1.le, hx.2.le⟩
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun x : ℝ => 1 - (c - x) ^ 2 / ((c - a) * (c - b)))
        (0 - (2 * (c - r) ^ (2 - 1) * (0 - 1)) / ((c - a) * (c - b))) r :=
      (hasDerivAt_const r (1 : ℝ)).sub
        ((HasDerivAt.pow ((hasDerivAt_const r c).sub (hasDerivAt_id r)) 2).div_const
          ((c - a) * (c - b)))
    rw [hd1.deriv]; ring
  have hint1_eq : (Set.uIoo a b).EqOn (fun r => r * deriv (triangularUD a b c) r)
      (fun r => (2 * r ^ 2 - 2 * a * r) / ((b - a) * (c - a))) := by
    rw [Set.uIoo_of_lt hab]; intro r hr; dsimp only; rw [hd_left r hr]; ring
  have hint2_eq : (Set.uIoo b c).EqOn (fun r => r * deriv (triangularUD a b c) r)
      (fun r => (2 * c * r - 2 * r ^ 2) / ((c - a) * (c - b))) := by
    rw [Set.uIoo_of_lt hbc]; intro r hr; dsimp only; rw [hd_right r hr]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((Continuous.intervalIntegrable (by fun_prop) a b).congr_uIoo hint1_eq.symm)
      ((Continuous.intervalIntegrable (by fun_prop) b c).congr_uIoo hint2_eq.symm),
    intervalIntegral.integral_congr_uIoo hint1_eq, intervalIntegral.integral_congr_uIoo hint2_eq,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) b c)
      (Continuous.intervalIntegrable (by fun_prop) b c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hid_ab : ∫ r in a..b, r = (b ^ 2 - a ^ 2) / 2 := by simp
  have hid_bc : ∫ r in b..c, r = (c ^ 2 - b ^ 2) / 2 := by simp
  rw [integral_pow, integral_pow, hid_ab, hid_bc]; norm_num
  have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr hbc.ne'
  have := sub_ne_zero.mpr (hab.trans hbc).ne'; field_simp; ring

/-- Single-fold trapezoidal uncertainty distribution $\mathcal{TRA}(a, b, c, d)$ on $\mathbb{R}$. -/
noncomputable def trapezoidalUD (a b c d x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then (x - a) ^ 2 / ((d + c - a - b) * (b - a))
  else if x ≤ c then (2 * x - a - b) / (d + c - a - b)
  else if x ≤ d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) else 1
theorem trapezoidalUD_def (a b c d x : ℝ) :
    trapezoidalUD a b c d x = if x ≤ a then 0
      else if x ≤ b then (x - a) ^ 2 / ((d + c - a - b) * (b - a))
      else if x ≤ c then (2 * x - a - b) / (d + c - a - b)
      else if x ≤ d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) else 1 := rfl
@[grind =] theorem trapezoidalUD_apply (a b c d x : ℝ) :
    trapezoidalUD a b c d x = if x ≤ a then 0
      else if x ≤ b then (x - a) ^ 2 / ((d + c - a - b) * (b - a))
      else if x ≤ c then (2 * x - a - b) / (d + c - a - b)
      else if x ≤ d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) else 1 := rfl
/-- Left tail evaluation of `trapezoidalUD` for `x ≤ a`. -/
@[simp, grind =] theorem trapezoidalUD_of_le_left {a b c d x : ℝ} (hx : x ≤ a) :
    trapezoidalUD a b c d x = 0 := by simp [trapezoidalUD, hx]
/-- Boundary evaluation `trapezoidalUD a b c d a = 0`. -/
@[grind =] theorem trapezoidalUD_left (a b c d : ℝ) : trapezoidalUD a b c d a = 0 := by
  simp [trapezoidalUD]
/-- Breakpoint evaluation `trapezoidalUD a b c d b = (b - a) / (d + c - a - b)` when `a < b`. -/
@[simp, grind =] theorem trapezoidalUD_at_b {a b c d : ℝ} (hab : a < b) :
    trapezoidalUD a b c d b = (b - a) / (d + c - a - b) := by
  simp only [trapezoidalUD, not_le.mpr hab, le_rfl, ↓reduceIte]
  rw [sq, mul_comm (d + c - a - b) (b - a), mul_div_mul_left _ _ (sub_ne_zero.mpr hab.ne')]
/-- Breakpoint evaluation `trapezoidalUD a b c d c` when `a < b < c`. -/
@[simp, grind =] theorem trapezoidalUD_at_c {a b c d : ℝ} (hab : a < b) (hbc : b < c) :
    trapezoidalUD a b c d c = (2 * c - a - b) / (d + c - a - b) := by
  simp [trapezoidalUD, not_le.mpr (hab.trans hbc), not_le.mpr hbc]
/-- Right tail evaluation of `trapezoidalUD` for `d ≤ x` when `a < b < c < d`. -/
@[simp, grind =] theorem trapezoidalUD_of_ge_right {a b c d x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hx : d ≤ x) : trapezoidalUD a b c d x = 1 := by
  simp only [trapezoidalUD, not_le.mpr (((hab.trans hbc).trans hcd).trans_le hx),
    not_le.mpr ((hbc.trans hcd).trans_le hx), not_le.mpr (hcd.trans_le hx), ↓reduceIte]
  split_ifs with hxd
  · rw [le_antisymm hxd hx]; simp
  · rfl
/-- Boundary evaluation `trapezoidalUD a b c d d = 1` when `a < b < c < d`. -/
@[grind =] theorem trapezoidalUD_right {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : trapezoidalUD a b c d d = 1 := trapezoidalUD_of_ge_right hab hbc hcd le_rfl

/-- Evaluation of `trapezoidalUD` on `[a, b]`. -/
theorem trapezoidalUD_of_Icc_ab {a b c d x : ℝ} (hx : x ∈ Set.Icc a b) :
    trapezoidalUD a b c d x = (x - a) ^ 2 / ((d + c - a - b) * (b - a)) := by
  rcases hx with ⟨hax, _⟩; simp only [trapezoidalUD]; split_ifs with h1
  · rw [le_antisymm h1 hax]; simp
  · rfl

/-- Evaluation of `trapezoidalUD` on `[b, c]` when `a < b`. -/
theorem trapezoidalUD_of_Icc_bc {a b c d x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc b c) :
    trapezoidalUD a b c d x = (2 * x - a - b) / (d + c - a - b) := by
  rcases hx with ⟨hbx, _⟩
  simp only [trapezoidalUD, not_le.mpr (hab.trans_le hbx), ↓reduceIte]; split_ifs with h1
  · rw [le_antisymm h1 hbx, show 2 * b - a - b = b - a by ring, sq,
      mul_comm (d + c - a - b) (b - a), mul_div_mul_left _ _ (sub_ne_zero.mpr hab.ne')]
  · rfl

/-- Evaluation of `trapezoidalUD` on `[c, d]` when `a < b < c < d`. -/
theorem trapezoidalUD_of_Icc_cd {a b c d x : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx : x ∈ Set.Icc c d) :
    trapezoidalUD a b c d x = 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) := by
  rcases hx with ⟨hcx, _⟩
  simp only [trapezoidalUD, not_le.mpr ((hab.trans hbc).trans_le hcx),
    not_le.mpr (hbc.trans_le hcx), ↓reduceIte]; split_ifs with h1
  · rw [le_antisymm h1 hcx]
    have := sub_ne_zero.mpr hcd.ne'; have : d + c - a - b ≠ 0 := by linarith
    field_simp; ring
  · rfl

/-- Strict monotonicity of `trapezoidalUD a b c d` on `[a, d]` when `a < b < c < d`. -/
theorem strictMonoOn_Icc_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMonoOn (trapezoidalUD a b c d) (Set.Icc a d) := by
  have hden : 0 < d + c - a - b := by linarith
  refine strictMonoOn_glue (hab.trans hbc).le hcd.le (strictMonoOn_glue hab.le hbc.le ?_ ?_) ?_
  · have hk : 0 < 1 / ((d + c - a - b) * (b - a)) :=
      div_pos one_pos (mul_pos hden (sub_pos.mpr hab))
    refine ((strictMonoOn_sq_shift (k := 1 / ((d + c - a - b) * (b - a))) (c0 := 0) hk).mono
      fun _ (hx : _ ∈ Set.Icc a b) => hx.1).congr fun x hx => ?_
    rw [trapezoidalUD_of_Icc_ab hx]; ring
  · intro x hx y hy hxy
    rw [trapezoidalUD_of_Icc_bc hab hx, trapezoidalUD_of_Icc_bc hab hy]
    exact div_lt_div_of_pos_right (by linarith) hden
  · have hk : 0 < 1 / ((d + c - a - b) * (d - c)) :=
      div_pos one_pos (mul_pos hden (sub_pos.mpr hcd))
    refine ((strictMonoOn_neg_sq_shift (k := 1 / ((d + c - a - b) * (d - c))) (c0 := 1) hk).mono
      fun _ (hx : _ ∈ Set.Icc c d) => hx.2).congr fun x hx => ?_
    rw [trapezoidalUD_of_Icc_cd hab hbc hcd hx]; ring

/-- Continuity of `trapezoidalUD a b c d` when `a < b < c < d`. -/
theorem continuous_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Continuous (trapezoidalUD a b c d) :=
  clamped_continuous ((hab.trans hbc).trans hcd).le
    (continuousOn_glue (hab.trans hbc).le hcd.le
      (continuousOn_glue hab.le hbc.le
        ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => trapezoidalUD_of_Icc_ab hx)
        ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => trapezoidalUD_of_Icc_bc hab hx))
      ((Continuous.continuousOn (by fun_prop)).congr
        fun _ hx => trapezoidalUD_of_Icc_cd hab hbc hcd hx))
    (fun _ hx => trapezoidalUD_of_le_left hx) (fun _ hx => trapezoidalUD_of_ge_right hab hbc hcd hx)

/-- Monotonicity of `trapezoidalUD a b c d` when `a < b < c < d`. -/
theorem monotone_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Monotone (trapezoidalUD a b c d) :=
  clamped_monotone ((hab.trans hbc).trans hcd).le (strictMonoOn_Icc_trapezoidalUD hab hbc hcd)
    (trapezoidalUD_left a b c d) (trapezoidalUD_right hab hbc hcd)
    (fun _ hx => trapezoidalUD_of_le_left hx) (fun _ hx => trapezoidalUD_of_ge_right hab hbc hcd hx)

/-- Values of `trapezoidalUD a b c d` lie in `[0, 1]` when `a < b < c < d`. -/
theorem trapezoidalUD_mem_Icc {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (x : ℝ) :
    trapezoidalUD a b c d x ∈ Set.Icc (0 : ℝ) 1 :=
  clamped_mem_Icc (monotone_trapezoidalUD hab hbc hcd) (trapezoidalUD_left a b c d)
    (trapezoidalUD_right hab hbc hcd) (fun _ hx => trapezoidalUD_of_le_left hx)
    (fun _ hx => trapezoidalUD_of_ge_right hab hbc hcd hx) x

/-- Open support `{x | 0 < trapezoidalUD a b c d x ∧ trapezoidalUD a b c d x < 1} = (a, d)`. -/
theorem trapezoidalUD_open_support {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    {x | 0 < trapezoidalUD a b c d x ∧ trapezoidalUD a b c d x < 1} = Set.Ioo a d :=
  clamped_open_support ((hab.trans hbc).trans hcd) (strictMonoOn_Icc_trapezoidalUD hab hbc hcd)
    (trapezoidalUD_left a b c d) (trapezoidalUD_right hab hbc hcd)
    (fun _ hx => trapezoidalUD_of_le_left hx) (fun _ hx => trapezoidalUD_of_ge_right hab hbc hcd hx)

/-- Strict monotonicity of `trapezoidalUD a b c d` on its open support. -/
theorem strictMonoOn_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMonoOn (trapezoidalUD a b c d)
      {x | 0 < trapezoidalUD a b c d x ∧ trapezoidalUD a b c d x < 1} := by
  rw [trapezoidalUD_open_support hab hbc hcd]
  exact (strictMonoOn_Icc_trapezoidalUD hab hbc hcd).mono Set.Ioo_subset_Icc_self

/-- Left limit of `trapezoidalUD a b c d` at `-∞`. -/
theorem tendsto_trapezoidalUD_atBot (a b c d : ℝ) :
    Filter.Tendsto (trapezoidalUD a b c d) Filter.atBot (nhds 0) :=
  clamped_tendsto_atBot fun _ hx => trapezoidalUD_of_le_left hx

/-- Right limit of `trapezoidalUD a b c d` at `+∞` when `a < b < c < d`. -/
theorem tendsto_trapezoidalUD_atTop {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Filter.Tendsto (trapezoidalUD a b c d) Filter.atTop (nhds 1) :=
  clamped_tendsto_atTop fun _ hx => trapezoidalUD_of_ge_right hab hbc hcd hx

/-- Regularity of `trapezoidalUD a b c d` when `a < b < c < d`. -/
theorem isRegularUD_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsRegularUD (trapezoidalUD a b c d) :=
  ⟨continuous_trapezoidalUD hab hbc hcd, strictMonoOn_trapezoidalUD hab hbc hcd,
    tendsto_trapezoidalUD_atBot a b c d, tendsto_trapezoidalUD_atTop hab hbc hcd⟩

/-- Realizability of `trapezoidalUD a b c d` as an uncertainty distribution when `a < b < c < d`. -/
theorem isUncertaintyDist_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsUncertaintyDist (trapezoidalUD a b c d) :=
  (isRegularUD_trapezoidalUD hab hbc hcd).isUncertaintyDist (trapezoidalUD_mem_Icc hab hbc hcd)

/-- Closed-form quantile inverse `invUD (trapezoidalUD a b c d) α` on `(0, 1)`. -/
theorem invUD_trapezoidalUD {a b c d α : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (trapezoidalUD a b c d) α =
      let D := d + c - a - b
      if α ≤ (b - a) / D then a + Real.sqrt (α * D * (b - a))
      else if α ≤ (2 * c - a - b) / D then (a + b + α * D) / 2
      else d - Real.sqrt ((1 - α) * D * (d - c)) := by
  set D := d + c - a - b
  have hD : 0 < D := by dsimp only [D]; linarith
  have hba : 0 < b - a := sub_pos.mpr hab; have hdc : 0 < d - c := sub_pos.mpr hcd
  refine ((isRegularUD_trapezoidalUD hab hbc hcd).invUD_eq_iff
    (trapezoidalUD_mem_Icc hab hbc hcd) hα).mpr ?_
  dsimp only; split_ifs with h1 h2
  · set q := α * D * (b - a)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hα.1.le hD.le) hba.le
    have hq_le : q ≤ (b - a) ^ 2 := by nlinarith [(le_div_iff₀ hD).mp h1]
    rw [trapezoidalUD_of_Icc_ab ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq hba.le hq_le]⟩]
    change (a + Real.sqrt q - a) ^ 2 / (D * (b - a)) = α
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hD.ne'; field_simp
  · push Not at h1
    have := (div_lt_iff₀ hD).mp h1; have := (le_div_iff₀ hD).mp h2
    rw [trapezoidalUD_of_Icc_bc hab ⟨by linarith, by linarith⟩]
    change (2 * ((a + b + α * D) / 2) - a - b) / D = α
    have := hD.ne'; field_simp; ring
  · push Not at h2
    set q := (1 - α) * D * (d - c)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by linarith [hα.2]) hD.le) hdc.le
    have hDc : D - (2 * c - a - b) = d - c := by dsimp only [D]; ring
    have hq_le : q ≤ (d - c) ^ 2 := by nlinarith [(div_lt_iff₀ hD).mp h2]
    rw [trapezoidalUD_of_Icc_cd hab hbc hcd ⟨by linarith [sqrt_le_of_sq hdc.le hq_le],
      by linarith [Real.sqrt_nonneg q]⟩]
    change 1 - (d - (d - Real.sqrt q)) ^ 2 / (D * (d - c)) = α
    rw [show d - (d - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hdc.ne'; have := hD.ne'; field_simp; ring

/-- Closed-form expected-value tail integral for `trapezoidalUD a b c d`. -/
theorem integral_one_sub_trapezoidalUD {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a + ∫ r in a..d, (1 - trapezoidalUD a b c d r) =
      ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) / (3 * (d + c - a - b)) := by
  have hcont : Continuous fun r => 1 - trapezoidalUD a b c d r :=
    continuous_const.sub (continuous_trapezoidalUD hab hbc hcd)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b c)]
  have h1 : ∫ r in a..b, (1 - trapezoidalUD a b c d r) =
      ∫ r in a..b, (1 - (r - a) ^ 2 / ((d + c - a - b) * (b - a))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab.le] at hr; rw [trapezoidalUD_of_Icc_ab hr]
  have h2 : ∫ r in b..c, (1 - trapezoidalUD a b c d r) =
      ∫ r in b..c, (1 - (2 * r - (a + b)) / (d + c - a - b)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hbc.le] at hr; rw [trapezoidalUD_of_Icc_bc hab hr]; ring
  have h3 : ∫ r in c..d, (1 - trapezoidalUD a b c d r) =
      ∫ r in c..d, ((d - r) ^ 2 / ((d + c - a - b) * (d - c))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hcd.le] at hr; rw [trapezoidalUD_of_Icc_cd hab hbc hcd hr]; ring
  rw [h1, h2, h3,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) b c),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) b c)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_sub_sq, integral_const_sub_sq, show ∫ r in b..c, r = (c ^ 2 - b ^ 2) / 2 by simp]
  simp only [smul_eq_mul, mul_one]
  have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr hcd.ne'
  have : d + c - a - b ≠ 0 := by linarith
  field_simp; ring

/-! ### 2. Critical Values of Linear, Triangular, and Trapezoidal Uncertain Variables -/

/-- The `α`-optimistic value of a linear uncertain variable `ξ ~ L(a, b)` for `α ∈ (0, 1)`. -/
theorem optimisticVal_of_linearUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b α : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hdist : uncertaintyDist M ξ = linearUD a b) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M ξ α = α * a + (1 - α) * b := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_linearUD hab
  rw [optimisticVal_eq_invUD_one_sub hξ hreg hα, hdist,
    invUD_linearUD hab ⟨by linarith [hα.2], by linarith [hα.1]⟩]; ring

/-- The `α`-pessimistic value of a linear uncertain variable `ξ ~ L(a, b)` for `α ∈ (0, 1)`. -/
theorem pessimisticVal_of_linearUD {Γ : Type*} {M : Set Γ → ℝ} {ξ : Γ → ℝ} {a b α : ℝ}
    (hab : a < b) (hdist : uncertaintyDist M ξ = linearUD a b) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pessimisticVal M ξ α = (1 - α) * a + α * b := by
  rw [pessimisticVal_eq_invUD, hdist, invUD_linearUD hab hα]

/-- The expected value of a linear uncertain variable `ξ ~ L(a, b)` equals `(a + b) / 2`. -/
theorem expectedVal_of_linearUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hdist : uncertaintyDist M ξ = linearUD a b) : expectedVal M ξ = (a + b) / 2 := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_linearUD hab
  rw [(expectedVal_eq_add_intervalIntegral_of_support_Icc hξ hreg
    (fun x hx => by rw [hdist]; exact linearUD_of_le_left hx)
    (fun x hx => by rw [hdist]; exact linearUD_of_ge_right hab hx)).1]
  simp_rw [hdist]; exact integral_one_sub_linearUD hab

/-- The `α`-pessimistic value of a triangular uncertain variable `ξ ~ TRI(a, b, c)`. -/
theorem pessimisticVal_of_triangularUD {Γ : Type*} {M : Set Γ → ℝ} {ξ : Γ → ℝ} {a b c α : ℝ}
    (hab : a < b) (hbc : b < c) (hdist : uncertaintyDist M ξ = triangularUD a b c)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pessimisticVal M ξ α =
      if α ≤ (b - a) / (c - a) then a + Real.sqrt (α * (b - a) * (c - a))
      else c - Real.sqrt ((1 - α) * (c - a) * (c - b)) := by
  rw [pessimisticVal_eq_invUD, hdist, invUD_triangularUD hab hbc hα]

/-- The `α`-optimistic value of `ξ ~ TRI(a, b, c)` on `(0, 1)`, switching at `(c - b) / (c - a)`. -/
theorem optimisticVal_of_triangularUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c α : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hbc : b < c) (hdist : uncertaintyDist M ξ = triangularUD a b c) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M ξ α =
      if α ≤ (c - b) / (c - a) then c - Real.sqrt (α * (c - a) * (c - b))
      else a + Real.sqrt ((1 - α) * (b - a) * (c - a)) := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_triangularUD hab hbc
  rw [optimisticVal_eq_invUD_one_sub hξ hreg hα, hdist]
  refine ((isRegularUD_triangularUD hab hbc).invUD_eq_iff (triangularUD_mem_Icc hab hbc)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩).mpr ?_
  have hba : 0 < b - a := sub_pos.mpr hab; have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  split_ifs with h
  · set q := α * (c - a) * (c - b)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hα.1.le hca.le) hcb.le
    have hq_le : q ≤ (c - b) ^ 2 := by nlinarith [(le_div_iff₀ hca).mp h]
    rw [triangularUD_of_Icc_right hab hbc ⟨by linarith [sqrt_le_of_sq hcb.le hq_le],
      by linarith [Real.sqrt_nonneg q]⟩,
      show c - (c - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hcb.ne'; have := hca.ne'; field_simp
  · push Not at h
    set q := (1 - α) * (b - a) * (c - a)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by linarith [hα.2]) hba.le) hca.le
    have hq_le : q ≤ (b - a) ^ 2 := by nlinarith [(div_lt_iff₀ hca).mp h]
    rw [triangularUD_of_Icc_left ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq hba.le hq_le]⟩,
      show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hca.ne'; field_simp

/-- Counterexample showing that for a genuine measurable `ξ` with `uncertaintyDist M ξ =
triangularUD 0 1 5`, at `α = 1 / 5` we have `optimisticVal M ξ (1 / 5) = 3 ≠ 2`. -/
theorem exists_triangularUD_optimisticVal_ne_printed :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
      @IsUncertainMeasure Γ inst M ∧
      ∃ ξ : Γ → ℝ, @Measurable Γ ℝ inst _ ξ ∧
        uncertaintyDist M ξ = triangularUD 0 1 5 ∧
        (1 / 5 : ℝ) ∈ Set.Ioc 0 ((1 - 0) / (5 - 0)) ∧
        optimisticVal M ξ (1 / 5) = 3 ∧
        optimisticVal M ξ (1 / 5) ≠ 0 + Real.sqrt ((1 - 1 / 5) * (1 - 0) * (5 - 0)) := by
  rcases isUncertaintyDist_iff_exists.mp
      (isUncertaintyDist_triangularUD (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)) with
    ⟨Γ, inst, M, hM, ξ, hξ, hdist⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hopt : @optimisticVal Γ M ξ (1 / 5) = 3 := by
    rw [@optimisticVal_of_triangularUD Γ inst M hM ξ 0 1 5 (1 / 5) hξ (by norm_num) (by norm_num)
      hdist (by norm_num), ite_eq_left_iff.mpr (fun h => absurd (by norm_num) h),
      show (1 / 5 : ℝ) * (5 - 0) * (5 - 1) = 4 by norm_num, hsqrt4]; norm_num
  refine ⟨Γ, inst, M, hM, ξ, hξ, hdist, ⟨by norm_num, by norm_num⟩, hopt, ?_⟩
  rw [hopt, show (1 - 1 / 5 : ℝ) * (1 - 0) * (5 - 0) = 4 by norm_num, hsqrt4]; norm_num

/-- The expected value of `ξ ~ TRI(a, b, c)` equals `(a + b + c) / 3`. -/
theorem expectedVal_of_triangularUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hbc : b < c) (hdist : uncertaintyDist M ξ = triangularUD a b c) :
    expectedVal M ξ = (a + b + c) / 3 := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_triangularUD hab hbc
  rw [(expectedVal_eq_add_intervalIntegral_of_support_Icc hξ hreg
    (fun x hx => by rw [hdist]; exact triangularUD_of_le_left hx)
    (fun x hx => by rw [hdist]; exact triangularUD_of_ge_right hab hbc hx)).1]
  simp_rw [hdist]; exact integral_one_sub_triangularUD hab hbc

/-- The `α`-pessimistic value of `ξ ~ TRA(a, b, c, d)` for `α ∈ (0, 1)`. -/
theorem pessimisticVal_of_trapezoidalUD {Γ : Type*} {M : Set Γ → ℝ} {ξ : Γ → ℝ} {a b c d α : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdist : uncertaintyDist M ξ = trapezoidalUD a b c d) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pessimisticVal M ξ α =
      let D := d + c - a - b
      if α ≤ (b - a) / D then a + Real.sqrt (α * D * (b - a))
      else if α ≤ (2 * c - a - b) / D then (a + b + α * D) / 2
      else d - Real.sqrt ((1 - α) * D * (d - c)) := by
  rw [pessimisticVal_eq_invUD, hdist, invUD_trapezoidalUD hab hbc hcd hα]

/-- The `α`-optimistic value of `ξ ~ TRA(a, b, c, d)` on `(0, 1)`, switching at `(d - c) / D` and
`(d + c - 2 * b) / D`. -/
theorem optimisticVal_of_trapezoidalUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d α : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdist : uncertaintyDist M ξ = trapezoidalUD a b c d)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal M ξ α =
      let D := d + c - a - b
      if α ≤ (d - c) / D then d - Real.sqrt (α * D * (d - c))
      else if α ≤ (d + c - 2 * b) / D then ((a + b) + (1 - α) * D) / 2
      else a + Real.sqrt ((1 - α) * D * (b - a)) := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_trapezoidalUD hab hbc hcd
  rw [optimisticVal_eq_invUD_one_sub hξ hreg hα, hdist]
  refine ((isRegularUD_trapezoidalUD hab hbc hcd).invUD_eq_iff
    (trapezoidalUD_mem_Icc hab hbc hcd) ⟨by linarith [hα.2], by linarith [hα.1]⟩).mpr ?_
  set D := d + c - a - b
  have hD : 0 < D := by dsimp only [D]; linarith
  have hba : 0 < b - a := sub_pos.mpr hab; have hdc : 0 < d - c := sub_pos.mpr hcd
  dsimp only; split_ifs with h1 h2
  · set q := α * D * (d - c)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hα.1.le hD.le) hdc.le
    have hq_le : q ≤ (d - c) ^ 2 := by nlinarith [(le_div_iff₀ hD).mp h1]
    rw [trapezoidalUD_of_Icc_cd hab hbc hcd ⟨by linarith [sqrt_le_of_sq hdc.le hq_le],
      by linarith [Real.sqrt_nonneg q]⟩]
    change 1 - (d - (d - Real.sqrt q)) ^ 2 / (D * (d - c)) = 1 - α
    rw [show d - (d - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hdc.ne'; have := hD.ne'; field_simp
  · push Not at h1
    have := (div_lt_iff₀ hD).mp h1; have := (le_div_iff₀ hD).mp h2
    have hD_def : D = d + c - a - b := rfl
    rw [trapezoidalUD_of_Icc_bc hab ⟨by linarith, by linarith⟩]
    change (2 * ((a + b + (1 - α) * D) / 2) - a - b) / D = 1 - α
    have := hD.ne'; field_simp; ring
  · push Not at h2
    set q := (1 - α) * D * (b - a)
    have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by linarith [hα.2]) hD.le) hba.le
    have hDb : D - (d + c - 2 * b) = b - a := by dsimp only [D]; ring
    have hq_le : q ≤ (b - a) ^ 2 := by nlinarith [(div_lt_iff₀ hD).mp h2]
    rw [trapezoidalUD_of_Icc_ab ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq hba.le hq_le]⟩]
    change (a + Real.sqrt q - a) ^ 2 / (D * (b - a)) = 1 - α
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hD.ne'; field_simp

/-- Counterexample showing that for a genuine measurable `ξ` with `uncertaintyDist M ξ =
trapezoidalUD 0 1 2 3`, at `α = 1 / 4` we have `optimisticVal M ξ (1 / 4) = 2 ≠ √3`. -/
theorem exists_trapezoidalUD_optimisticVal_ne_printed :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
      @IsUncertainMeasure Γ inst M ∧
      ∃ ξ : Γ → ℝ, @Measurable Γ ℝ inst _ ξ ∧
        uncertaintyDist M ξ = trapezoidalUD 0 1 2 3 ∧
        (1 / 4 : ℝ) ∈ Set.Ioc 0 ((1 - 0) / (3 + 2 - 0 - 1)) ∧
        optimisticVal M ξ (1 / 4) = 2 ∧
        optimisticVal M ξ (1 / 4) ≠ 0 + Real.sqrt ((1 - 1 / 4) * (3 + 2 - 0 - 1) * (1 - 0)) := by
  rcases isUncertaintyDist_iff_exists.mp
      (isUncertaintyDist_trapezoidalUD (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)) with
    ⟨Γ, inst, M, hM, ξ, hξ, hdist⟩
  have hopt : @optimisticVal Γ M ξ (1 / 4) = 2 := by
    rw [@optimisticVal_of_trapezoidalUD Γ inst M hM ξ 0 1 2 3 (1 / 4) hξ (by norm_num)
      (by norm_num) (by norm_num) hdist (by norm_num)]
    dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num) h)]; norm_num
  refine ⟨Γ, inst, M, hM, ξ, hξ, hdist, ⟨by norm_num, by norm_num⟩, hopt, ?_⟩
  rw [hopt, show (1 - 1 / 4 : ℝ) * (3 + 2 - 0 - 1) * (1 - 0) = 3 by norm_num, zero_add]
  intro heq
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 3) ^ 2 := by rw [heq]
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Difference-of-cubes expected value formula for `ξ ~ TRA(a, b, c, d)`. -/
theorem expectedVal_of_trapezoidalUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdist : uncertaintyDist M ξ = trapezoidalUD a b c d) :
    expectedVal M ξ =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ isRegularUD_trapezoidalUD hab hbc hcd
  rw [(expectedVal_eq_add_intervalIntegral_of_support_Icc hξ hreg
    (fun x hx => by rw [hdist]; exact trapezoidalUD_of_le_left hx)
    (fun x hx => by rw [hdist]; exact trapezoidalUD_of_ge_right hab hbc hcd hx)).1]
  simp_rw [hdist]; rw [integral_one_sub_trapezoidalUD hab hbc hcd]; ring

/-- Expanded quadratic expected value formula for `ξ ~ TRA(a, b, c, d)`. -/
theorem expectedVal_of_trapezoidalUD_expanded {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d : ℝ} (hξ : Measurable ξ) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdist : uncertaintyDist M ξ = trapezoidalUD a b c d) :
    expectedVal M ξ =
      (d ^ 2 + c * d + c ^ 2 - (b ^ 2 + a * b + a ^ 2)) / (3 * (d + c - a - b)) := by
  rw [expectedVal_of_trapezoidalUD hξ hab hbc hcd hdist]
  have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr hcd.ne'
  have : d + c - a - b ≠ 0 := by linarith
  field_simp; ring

/-! ### 3. Two-Fold Triangular and Trapezoidal Distributions and Canonical Realizations -/

private lemma band_bounds {m s θl θr : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m) (hs1 : s ≤ 1 - m)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ m - θl * s ∧ m - θl * s ≤ m + θr * s ∧ m + θr * s ≤ 1 := by
  rcases hθl with ⟨hθl0, hθl1⟩; rcases hθr with ⟨hθr0, hθr1⟩
  have := mul_le_of_le_one_left hs0 hθl1; have := mul_le_of_le_one_left hs0 hθr1
  have := mul_nonneg hθl0 hs0; have := mul_nonneg hθr0 hs0
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma band_strict {m s θl θr : ℝ} (hs : 0 < s) (hθ : 0 < θl + θr) :
    m - θl * s < m + θr * s := by have := mul_pos hθ hs; linarith

private lemma sq_leg_lt {a b D x : ℝ} (hD : 0 < D) (hx : x ∈ Set.Ioo a b) :
    0 < (x - a) ^ 2 / ((b - a) * D) ∧ (x - a) ^ 2 / ((b - a) * D) < (b - a) / D := by
  have hba : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  have hsq : (x - a) ^ 2 < (b - a) ^ 2 := by
    have := sub_pos.mpr hx.1; have := sub_lt_sub_right hx.2 a; nlinarith
  refine ⟨div_pos (sq_pos_of_pos (sub_pos.mpr hx.1)) (mul_pos hba hD), ?_⟩
  rw [show (b - a) / D = (b - a) ^ 2 / ((b - a) * D) by rw [sq, mul_div_mul_left _ _ hba.ne']]
  exact div_lt_div_of_pos_right hsq (mul_pos hba hD)

private lemma sq_right_leg_lt {c d D x : ℝ} (hD : 0 < D) (hx : x ∈ Set.Ioo c d) :
    0 < (d - x) ^ 2 / (D * (d - c)) ∧ (d - x) ^ 2 / (D * (d - c)) < (d - c) / D := by
  have hdc : 0 < d - c := sub_pos.mpr (hx.1.trans hx.2)
  have hsq : (d - x) ^ 2 < (d - c) ^ 2 := by
    have := sub_pos.mpr hx.2; have := sub_lt_sub_left hx.1 d; nlinarith
  refine ⟨div_pos (sq_pos_of_pos (sub_pos.mpr hx.2)) (mul_pos hD hdc), ?_⟩
  rw [show (d - c) / D = (d - c) ^ 2 / (D * (d - c)) by
    rw [sq, mul_comm D (d - c), mul_div_mul_left _ _ hdc.ne']]
  exact div_lt_div_of_pos_right hsq (mul_pos hD hdc)

/-- Lower interval endpoint $A(x)$ / $C(x)$ of $\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$. -/
noncomputable def triangularTwoFoldLower (a b c θl x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then (x - a) ^ 2 / ((b - a) * (c - a)) -
    θl * min ((x - a) ^ 2 / ((b - a) * (c - a)))
      ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
  else if x = b then (b - a) / (c - a)
  else if x < c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
    θl * min ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
      ((c - x) ^ 2 / ((c - a) * (c - b))) else 1

/-- Upper interval endpoint $B(x)$ / $D(x)$ of $\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$. -/
noncomputable def triangularTwoFoldUpper (a b c θr x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then (x - a) ^ 2 / ((b - a) * (c - a)) +
    θr * min ((x - a) ^ 2 / ((b - a) * (c - a)))
      ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
  else if x = b then (b - a) / (c - a)
  else if x < c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) +
    θr * min ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
      ((c - x) ^ 2 / ((c - a) * (c - b))) else 1

theorem triangularTwoFoldLower_def (a b c θl x : ℝ) :
    triangularTwoFoldLower a b c θl x = if x ≤ a then 0
      else if x < b then (x - a) ^ 2 / ((b - a) * (c - a)) -
        θl * min ((x - a) ^ 2 / ((b - a) * (c - a)))
          ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
      else if x = b then (b - a) / (c - a)
      else if x < c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
        θl * min ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
          ((c - x) ^ 2 / ((c - a) * (c - b))) else 1 := rfl

theorem triangularTwoFoldUpper_def (a b c θr x : ℝ) :
    triangularTwoFoldUpper a b c θr x = if x ≤ a then 0
      else if x < b then (x - a) ^ 2 / ((b - a) * (c - a)) +
        θr * min ((x - a) ^ 2 / ((b - a) * (c - a)))
          ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
      else if x = b then (b - a) / (c - a)
      else if x < c then 1 - (c - x) ^ 2 / ((c - a) * (c - b)) +
        θr * min ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
          ((c - x) ^ 2 / ((c - a) * (c - b))) else 1 := rfl

/-- Triangular two-fold uncertainty distribution $\tilde{\Phi}_{\tilde{\xi}}(x, y)$ of
$\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$. -/
noncomputable def triangularTwoFoldUD (a b c θl θr x y : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then linearUD (triangularTwoFoldLower a b c θl x)
    (triangularTwoFoldUpper a b c θr x) y
  else if x = b then (b - a) / (c - a)
  else if x < c then linearUD (triangularTwoFoldLower a b c θl x)
    (triangularTwoFoldUpper a b c θr x) y else 1

theorem triangularTwoFoldUD_def (a b c θl θr x y : ℝ) :
    triangularTwoFoldUD a b c θl θr x y = if x ≤ a then 0
      else if x < b then linearUD (triangularTwoFoldLower a b c θl x)
        (triangularTwoFoldUpper a b c θr x) y
      else if x = b then (b - a) / (c - a)
      else if x < c then linearUD (triangularTwoFoldLower a b c θl x)
        (triangularTwoFoldUpper a b c θr x) y else 1 := rfl

@[simp, grind =] theorem triangularTwoFoldUD_apply (a b c θl θr x y : ℝ) :
    triangularTwoFoldUD a b c θl θr x y = if x ≤ a then 0
      else if x < b then linearUD (triangularTwoFoldLower a b c θl x)
        (triangularTwoFoldUpper a b c θr x) y
      else if x = b then (b - a) / (c - a)
      else if x < c then linearUD (triangularTwoFoldLower a b c θl x)
        (triangularTwoFoldUpper a b c θr x) y else 1 := rfl

/-- Interval-endpoint bounds `0 ≤ triangularTwoFoldLower ≤ triangularTwoFoldUpper ≤ 1`. -/
theorem triangularTwoFold_bounds {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ triangularTwoFoldLower a b c θl x ∧
      triangularTwoFoldLower a b c θl x ≤ triangularTwoFoldUpper a b c θr x ∧
      triangularTwoFoldUpper a b c θr x ≤ 1 := by
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  simp only [triangularTwoFoldLower, triangularTwoFoldUpper]; split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, le_rfl, zero_le_one⟩
  · rcases sq_leg_lt hca ⟨not_le.mp h1, h2⟩ with ⟨hu0, hub⟩
    have hba1 : (b - a) / (c - a) ≤ 1 := (div_le_one hca).mpr (by linarith)
    exact band_bounds (le_min hu0.le (sub_nonneg.mpr hub.le)) (min_le_left _ _)
      ((min_le_right _ _).trans (by linarith)) hθl hθr
  · exact ⟨div_nonneg (sub_nonneg.mpr hab.le) hca.le, le_rfl, (div_le_one hca).mpr (by linarith)⟩
  · rcases sq_right_leg_lt hca ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3), h4⟩ with ⟨hv0, hvc⟩
    have hcb1 : (c - b) / (c - a) ≤ 1 := (div_le_one hca).mpr (by linarith)
    exact band_bounds (le_min (sub_nonneg.mpr hvc.le) hv0.le)
      ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith)) hθl hθr
  · exact ⟨zero_le_one, le_rfl, le_rfl⟩

/-- Strict separation `triangularTwoFoldLower < triangularTwoFoldUpper` on `(a, b) ∪ (b, c)`. -/
theorem triangularTwoFold_strict_lt {a b c θl θr x : ℝ} (hab : a < b) (hbc : b < c)
    (hθ : 0 < θl + θr) (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c) :
    triangularTwoFoldLower a b c θl x < triangularTwoFoldUpper a b c θr x := by
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxc⟩
  · simp only [triangularTwoFoldLower, triangularTwoFoldUpper, not_le.mpr hax, hxb, ↓reduceIte]
    rcases sq_leg_lt hca ⟨hax, hxb⟩ with ⟨hu0, hub⟩
    exact band_strict (lt_min hu0 (sub_pos.mpr hub)) hθ
  · simp only [triangularTwoFoldLower, triangularTwoFoldUpper, not_le.mpr (hab.trans hbx),
      not_lt.mpr hbx.le, hbx.ne', hxc, ↓reduceIte]
    rcases sq_right_leg_lt hca ⟨hbx, hxc⟩ with ⟨hv0, hvc⟩
    exact band_strict (lt_min (sub_pos.mpr hvc) hv0) hθ

/-- Open-value support `twoFoldSupport (triangularTwoFoldUD ...) x` on `(a, b) ∪ (b, c)`. -/
theorem twoFoldSupport_triangularTwoFoldUD {a b c θl θr x : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 < θl + θr)
    (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c) :
    twoFoldSupport (triangularTwoFoldUD a b c θl θr) x =
      Set.Ioo (triangularTwoFoldLower a b c θl x) (triangularTwoFoldUpper a b c θr x) := by
  have hlt := triangularTwoFold_strict_lt hab hbc hθ hx
  rcases triangularTwoFold_bounds hab hbc hθl hθr x with ⟨h0L, _, hR1⟩
  have hfn : triangularTwoFoldUD a b c θl θr x =
      linearUD (triangularTwoFoldLower a b c θl x) (triangularTwoFoldUpper a b c θr x) := by
    ext y; rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxc⟩
    · simp [triangularTwoFoldUD, not_le.mpr hax, hxb]
    · simp [triangularTwoFoldUD, not_le.mpr (hab.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc]
  ext y; simp only [mem_twoFoldSupport_iff, hfn]
  have hsupp := Set.ext_iff.mp (linearUD_open_support hlt) y
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc] at hsupp ⊢
  exact ⟨fun ⟨_, hy⟩ => hsupp.mp hy,
    fun hy => ⟨⟨h0L.trans hy.1.le, hy.2.le.trans hR1⟩, hsupp.mpr hy⟩⟩

/-- Lower interval endpoint of $\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$ on $\mathbb{R}$. -/
noncomputable def trapezoidalTwoFoldLower (a b c d θl x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then (x - a) ^ 2 / ((d + c - a - b) * (b - a)) -
    θl * min ((x - a) ^ 2 / ((d + c - a - b) * (b - a)))
      ((b - a) / (d + c - a - b) - (x - a) ^ 2 / ((d + c - a - b) * (b - a)))
  else if x = b then (b - a) / (d + c - a - b)
  else if x < c then (2 * x - a - b) / (d + c - a - b) -
    θl * min ((2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b))
      ((2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b))
  else if x = c then (2 * c - a - b) / (d + c - a - b)
  else if x < d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) -
    θl * min ((d - c) / (d + c - a - b) - (d - x) ^ 2 / ((d + c - a - b) * (d - c)))
      ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) else 1
/-- Upper interval endpoint of $\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$ on $\mathbb{R}$. -/
noncomputable def trapezoidalTwoFoldUpper (a b c d θr x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then (x - a) ^ 2 / ((d + c - a - b) * (b - a)) +
    θr * min ((x - a) ^ 2 / ((d + c - a - b) * (b - a)))
      ((b - a) / (d + c - a - b) - (x - a) ^ 2 / ((d + c - a - b) * (b - a)))
  else if x = b then (b - a) / (d + c - a - b)
  else if x < c then (2 * x - a - b) / (d + c - a - b) +
    θr * min ((2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b))
      ((2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b))
  else if x = c then (2 * c - a - b) / (d + c - a - b)
  else if x < d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) +
    θr * min ((d - c) / (d + c - a - b) - (d - x) ^ 2 / ((d + c - a - b) * (d - c)))
      ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) else 1
theorem trapezoidalTwoFoldLower_def (a b c d θl x : ℝ) :
    trapezoidalTwoFoldLower a b c d θl x = if x ≤ a then 0
      else if x < b then (x - a) ^ 2 / ((d + c - a - b) * (b - a)) -
        θl * min ((x - a) ^ 2 / ((d + c - a - b) * (b - a)))
          ((b - a) / (d + c - a - b) - (x - a) ^ 2 / ((d + c - a - b) * (b - a)))
      else if x = b then (b - a) / (d + c - a - b)
      else if x < c then (2 * x - a - b) / (d + c - a - b) -
        θl * min ((2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b))
          ((2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b))
      else if x = c then (2 * c - a - b) / (d + c - a - b)
      else if x < d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) -
        θl * min ((d - c) / (d + c - a - b) - (d - x) ^ 2 / ((d + c - a - b) * (d - c)))
          ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) else 1 := rfl
theorem trapezoidalTwoFoldUpper_def (a b c d θr x : ℝ) :
    trapezoidalTwoFoldUpper a b c d θr x = if x ≤ a then 0
      else if x < b then (x - a) ^ 2 / ((d + c - a - b) * (b - a)) +
        θr * min ((x - a) ^ 2 / ((d + c - a - b) * (b - a)))
          ((b - a) / (d + c - a - b) - (x - a) ^ 2 / ((d + c - a - b) * (b - a)))
      else if x = b then (b - a) / (d + c - a - b)
      else if x < c then (2 * x - a - b) / (d + c - a - b) +
        θr * min ((2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b))
          ((2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b))
      else if x = c then (2 * c - a - b) / (d + c - a - b)
      else if x < d then 1 - (d - x) ^ 2 / ((d + c - a - b) * (d - c)) +
        θr * min ((d - c) / (d + c - a - b) - (d - x) ^ 2 / ((d + c - a - b) * (d - c)))
          ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) else 1 := rfl
/-- Trapezoidal two-fold uncertainty distribution $\tilde{\Phi}_{\tilde{\xi}}(x, y)$ of
$\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$. -/
noncomputable def trapezoidalTwoFoldUD (a b c d θl θr x y : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x < b then linearUD (trapezoidalTwoFoldLower a b c d θl x)
    (trapezoidalTwoFoldUpper a b c d θr x) y
  else if x = b then (b - a) / (d + c - a - b)
  else if x < c then linearUD (trapezoidalTwoFoldLower a b c d θl x)
    (trapezoidalTwoFoldUpper a b c d θr x) y
  else if x = c then (2 * c - a - b) / (d + c - a - b)
  else if x < d then linearUD (trapezoidalTwoFoldLower a b c d θl x)
    (trapezoidalTwoFoldUpper a b c d θr x) y else 1
theorem trapezoidalTwoFoldUD_def (a b c d θl θr x y : ℝ) :
    trapezoidalTwoFoldUD a b c d θl θr x y = if x ≤ a then 0
      else if x < b then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y
      else if x = b then (b - a) / (d + c - a - b)
      else if x < c then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y
      else if x = c then (2 * c - a - b) / (d + c - a - b)
      else if x < d then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y else 1 := rfl
@[simp, grind =] theorem trapezoidalTwoFoldUD_apply (a b c d θl θr x y : ℝ) :
    trapezoidalTwoFoldUD a b c d θl θr x y = if x ≤ a then 0
      else if x < b then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y
      else if x = b then (b - a) / (d + c - a - b)
      else if x < c then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y
      else if x = c then (2 * c - a - b) / (d + c - a - b)
      else if x < d then linearUD (trapezoidalTwoFoldLower a b c d θl x)
        (trapezoidalTwoFoldUpper a b c d θr x) y else 1 := rfl

/-- Interval-endpoint bounds `0 ≤ trapezoidalTwoFoldLower ≤ trapezoidalTwoFoldUpper ≤ 1`. -/
theorem trapezoidalTwoFold_bounds {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ trapezoidalTwoFoldLower a b c d θl x ∧
      trapezoidalTwoFoldLower a b c d θl x ≤ trapezoidalTwoFoldUpper a b c d θr x ∧
      trapezoidalTwoFoldUpper a b c d θr x ≤ 1 := by
  have hden : 0 < d + c - a - b := by linarith
  simp only [trapezoidalTwoFoldLower, trapezoidalTwoFoldUpper]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨le_rfl, le_rfl, zero_le_one⟩
  · rw [mul_comm (d + c - a - b) (b - a)]
    rcases sq_leg_lt hden ⟨not_le.mp h1, h2⟩ with ⟨hu0, hub⟩
    have hba1 : (b - a) / (d + c - a - b) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact band_bounds (le_min hu0.le (sub_nonneg.mpr hub.le)) (min_le_left _ _)
      ((min_le_right _ _).trans (by linarith)) hθl hθr
  · exact ⟨div_nonneg (sub_nonneg.mpr hab.le) hden.le, le_rfl, (div_le_one hden).mpr (by linarith)⟩
  · have hbx : b < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
    have hwb : (b - a) / (d + c - a - b) < (2 * x - a - b) / (d + c - a - b) :=
      div_lt_div_of_pos_right (by linarith) hden
    have hwc : (2 * x - a - b) / (d + c - a - b) < (2 * c - a - b) / (d + c - a - b) :=
      div_lt_div_of_pos_right (by linarith) hden
    have hb0 : 0 ≤ (b - a) / (d + c - a - b) := div_nonneg (sub_nonneg.mpr hab.le) hden.le
    have hc1 : (2 * c - a - b) / (d + c - a - b) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact band_bounds (le_min (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr hwc.le))
      ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith)) hθl hθr
  · exact ⟨div_nonneg (by linarith) hden.le, le_rfl, (div_le_one hden).mpr (by linarith)⟩
  · rcases sq_right_leg_lt hden ⟨lt_of_le_of_ne (not_lt.mp h4) (Ne.symm h5), h6⟩ with ⟨hv0, hvc⟩
    have hdc1 : (d - c) / (d + c - a - b) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact band_bounds (le_min (sub_nonneg.mpr hvc.le) hv0.le)
      ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith)) hθl hθr
  · exact ⟨zero_le_one, le_rfl, le_rfl⟩

/-- Strict separation `trapezoidalTwoFoldLower < trapezoidalTwoFoldUpper` on the open legs. -/
theorem trapezoidalTwoFold_strict_lt {a b c d θl θr x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθ : 0 < θl + θr) (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c ∪ Set.Ioo c d) :
    trapezoidalTwoFoldLower a b c d θl x < trapezoidalTwoFoldUpper a b c d θr x := by
  have hden : 0 < d + c - a - b := by linarith
  rcases hx with (⟨hax, hxb⟩ | ⟨hbx, hxc⟩) | ⟨hcx, hxd⟩
  · simp only [trapezoidalTwoFoldLower, trapezoidalTwoFoldUpper, not_le.mpr hax, hxb, ↓reduceIte]
    rw [mul_comm (d + c - a - b) (b - a)]
    rcases sq_leg_lt hden ⟨hax, hxb⟩ with ⟨hu0, hub⟩
    exact band_strict (lt_min hu0 (sub_pos.mpr hub)) hθ
  · simp only [trapezoidalTwoFoldLower, trapezoidalTwoFoldUpper, not_le.mpr (hab.trans hbx),
      not_lt.mpr hbx.le, hbx.ne', hxc, ↓reduceIte]
    exact band_strict (lt_min (sub_pos.mpr (div_lt_div_of_pos_right (by linarith) hden))
      (sub_pos.mpr (div_lt_div_of_pos_right (by linarith) hden))) hθ
  · simp only [trapezoidalTwoFoldLower, trapezoidalTwoFoldUpper,
      not_le.mpr ((hab.trans hbc).trans hcx), not_lt.mpr (hbc.trans hcx).le, (hbc.trans hcx).ne',
      not_lt.mpr hcx.le, hcx.ne', hxd, ↓reduceIte]
    rcases sq_right_leg_lt hden ⟨hcx, hxd⟩ with ⟨hv0, hvc⟩
    exact band_strict (lt_min (sub_pos.mpr hvc) hv0) hθ

/-- Open-value support `twoFoldSupport (trapezoidalTwoFoldUD ...) x` on `(a, b) ∪ (b, c) ∪ (c, d)`.
-/
theorem twoFoldSupport_trapezoidalTwoFoldUD {a b c d θl θr x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hθ : 0 < θl + θr) (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c ∪ Set.Ioo c d) :
    twoFoldSupport (trapezoidalTwoFoldUD a b c d θl θr) x =
      Set.Ioo (trapezoidalTwoFoldLower a b c d θl x) (trapezoidalTwoFoldUpper a b c d θr x) := by
  have hlt := trapezoidalTwoFold_strict_lt hab hbc hcd hθ hx
  rcases trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x with ⟨h0L, _, hR1⟩
  have hfn : trapezoidalTwoFoldUD a b c d θl θr x =
      linearUD (trapezoidalTwoFoldLower a b c d θl x) (trapezoidalTwoFoldUpper a b c d θr x) := by
    ext y; rcases hx with (⟨hax, hxb⟩ | ⟨hbx, hxc⟩) | ⟨hcx, hxd⟩
    · simp [trapezoidalTwoFoldUD, not_le.mpr hax, hxb]
    · simp [trapezoidalTwoFoldUD, not_le.mpr (hab.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc]
    · simp [trapezoidalTwoFoldUD, not_le.mpr ((hab.trans hbc).trans hcx),
        not_lt.mpr (hbc.trans hcx).le, (hbc.trans hcx).ne', not_lt.mpr hcx.le, hcx.ne', hxd]
  ext y; simp only [mem_twoFoldSupport_iff, hfn]
  have hsupp := Set.ext_iff.mp (linearUD_open_support hlt) y
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc] at hsupp ⊢
  exact ⟨fun ⟨_, hy⟩ => hsupp.mp hy,
    fun hy => ⟨⟨h0L.trans hy.1.le, hy.2.le.trans hR1⟩, hsupp.mpr hy⟩⟩

/-- Canonical affine secondary-space band realization `L(x) + (R(x) - L(x)) * U(ω)`. -/
def bandRealization {Ω : Type*} (L R : ℝ → ℝ) (U : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  L x + (R x - L x) * U ω

theorem bandRealization_def {Ω : Type*} (L R : ℝ → ℝ) (U : Ω → ℝ) :
    bandRealization L R U = fun x ω => L x + (R x - L x) * U ω := rfl

@[simp, grind =] theorem bandRealization_apply {Ω : Type*} (L R : ℝ → ℝ) (U : Ω → ℝ) (x : ℝ)
    (ω : Ω) : bandRealization L R U x ω = L x + (R x - L x) * U ω := rfl

/-- Measurability of `bandRealization L R U x` from measurability of `U`. -/
theorem measurable_bandRealization {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → ℝ) (x : ℝ)
    {U : Ω → ℝ} (hU : Measurable U) : Measurable (bandRealization L R U x) := by
  unfold bandRealization; fun_prop

/-- Secondary uncertainty distribution of `bandRealization L R U x` when `L x < R x`. -/
theorem uncertaintyDist_bandRealization {Ω : Type*} {Msec : Set Ω → ℝ} {U : Ω → ℝ}
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {L R : ℝ → ℝ} {x : ℝ} (hLR : L x < R x) :
    uncertaintyDist Msec (bandRealization L R U x) = linearUD (L x) (R x) := by
  have hpos : 0 < R x - L x := sub_pos.mpr hLR
  ext y
  have hset : {ω : Ω | L x + (R x - L x) * U ω ≤ y} = {ω : Ω | U ω ≤ (y - L x) / (R x - L x)} := by
    ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀' hpos]; constructor <;> intro h <;> linarith
  simp only [uncertaintyDist_apply, bandRealization_apply, hset]
  have hu := congr_fun hdist ((y - L x) / (R x - L x))
  simp only [uncertaintyDist_apply] at hu; rw [hu, linearUD_apply, linearUD_apply]
  have hc1 : (y - L x) / (R x - L x) ≤ 0 ↔ y ≤ L x := by rw [div_le_iff₀ hpos, zero_mul, sub_nonpos]
  have hc2 : (y - L x) / (R x - L x) ≤ 1 ↔ y ≤ R x := by
    rw [div_le_one hpos, sub_le_sub_iff_right]
  simp only [hc1, hc2, sub_zero, div_one]

/-- Optimistic critical value of `bandRealization L R U x` whenever `L x ≤ R x`. -/
theorem optimisticVal_bandRealization {Ω : Type*} [MeasurableSpace Ω] {Msec : Set Ω → ℝ}
    [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {L R : ℝ → ℝ} {x α : ℝ} (hLR : L x ≤ R x)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimisticVal Msec (bandRealization L R U x) α = α * L x + (1 - α) * R x := by
  rcases eq_or_lt_of_le hLR with heq | hlt
  · rw [show bandRealization L R U x = fun _ => L x by ext ω; simp [bandRealization_apply, heq],
      optimisticVal_const hα, heq]; ring
  · exact optimisticVal_of_linearUD (measurable_bandRealization L R x hU) hlt
      (uncertaintyDist_bandRealization hdist hlt) hα

/-- Pessimistic critical value of `bandRealization L R U x` whenever `L x ≤ R x`. -/
theorem pessimisticVal_bandRealization {Ω : Type*} [MeasurableSpace Ω] {Msec : Set Ω → ℝ}
    [IsUncertainMeasure Msec] {U : Ω → ℝ} (hdist : uncertaintyDist Msec U = linearUD 0 1)
    {L R : ℝ → ℝ} {x α : ℝ} (hLR : L x ≤ R x) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    pessimisticVal Msec (bandRealization L R U x) α = (1 - α) * L x + α * R x := by
  rcases eq_or_lt_of_le hLR with heq | hlt
  · rw [show bandRealization L R U x = fun _ => L x by ext ω; simp [bandRealization_apply, heq],
      pessimisticVal_const hα, heq]; ring
  · exact pessimisticVal_of_linearUD hlt (uncertaintyDist_bandRealization hdist hlt) hα

/-- Expected value of `bandRealization L R U x` whenever `L x ≤ R x`. -/
theorem expectedVal_bandRealization {Ω : Type*} [MeasurableSpace Ω] {Msec : Set Ω → ℝ}
    [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {L R : ℝ → ℝ} {x : ℝ} (hLR : L x ≤ R x) :
    expectedVal Msec (bandRealization L R U x) = (L x + R x) / 2 := by
  rcases eq_or_lt_of_le hLR with heq | hlt
  · rw [show bandRealization L R U x = fun _ => L x by ext ω; simp [bandRealization_apply, heq],
      expectedVal_const (L x), heq]; ring
  · exact expectedVal_of_linearUD (measurable_bandRealization L R x hU) hlt
      (uncertaintyDist_bandRealization hdist hlt)

/-- Canonical secondary-space realization of $\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$. -/
noncomputable def triTwoFoldRealization {Ω : Type*} (a b c θl θr : ℝ) (U : Ω → ℝ) : ℝ → Ω → ℝ :=
  bandRealization (triangularTwoFoldLower a b c θl) (triangularTwoFoldUpper a b c θr) U

theorem triTwoFoldRealization_def {Ω : Type*} (a b c θl θr : ℝ) (U : Ω → ℝ) :
    triTwoFoldRealization a b c θl θr U =
      bandRealization (triangularTwoFoldLower a b c θl) (triangularTwoFoldUpper a b c θr) U := rfl

@[simp, grind =] theorem triTwoFoldRealization_apply {Ω : Type*} (a b c θl θr : ℝ) (U : Ω → ℝ)
    (x : ℝ) (ω : Ω) : triTwoFoldRealization a b c θl θr U x ω =
      triangularTwoFoldLower a b c θl x +
        (triangularTwoFoldUpper a b c θr x - triangularTwoFoldLower a b c θl x) * U ω := rfl

/-- Canonical secondary-space realization of $\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$. -/
noncomputable def traTwoFoldRealization {Ω : Type*} (a b c d θl θr : ℝ) (U : Ω → ℝ) : ℝ → Ω → ℝ :=
  bandRealization (trapezoidalTwoFoldLower a b c d θl) (trapezoidalTwoFoldUpper a b c d θr) U

theorem traTwoFoldRealization_def {Ω : Type*} (a b c d θl θr : ℝ) (U : Ω → ℝ) :
    traTwoFoldRealization a b c d θl θr U =
      bandRealization (trapezoidalTwoFoldLower a b c d θl)
        (trapezoidalTwoFoldUpper a b c d θr) U := rfl

@[simp, grind =] theorem traTwoFoldRealization_apply {Ω : Type*} (a b c d θl θr : ℝ) (U : Ω → ℝ)
    (x : ℝ) (ω : Ω) : traTwoFoldRealization a b c d θl θr U x ω =
      trapezoidalTwoFoldLower a b c d θl x +
        (trapezoidalTwoFoldUpper a b c d θr x - trapezoidalTwoFoldLower a b c d θl x) * U ω := rfl

/-- On `x ∈ (a, b) ∪ (b, c)` with `0 < θl + θr`, `twoFoldUD` of `triTwoFoldRealization` coincides
with `triangularTwoFoldUD`. -/
theorem twoFoldUD_triTwoFoldRealization {Ω : Type*} {Msec : Set Ω → ℝ} {U : Ω → ℝ}
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c θl θr x : ℝ} (hab : a < b)
    (hbc : b < c) (hθ : 0 < θl + θr) (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c) (y : ℝ) :
    twoFoldUD Msec (triTwoFoldRealization a b c θl θr U) x y =
      triangularTwoFoldUD a b c θl θr x y := by
  rw [twoFoldUD_apply, triTwoFoldRealization_def,
    uncertaintyDist_bandRealization hdist (triangularTwoFold_strict_lt hab hbc hθ hx)]
  rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxc⟩
  · simp [triangularTwoFoldUD, not_le.mpr hax, hxb]
  · simp [triangularTwoFoldUD, not_le.mpr (hab.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc]

/-- On `x ∈ (a, b) ∪ (b, c) ∪ (c, d)` with `0 < θl + θr`, `twoFoldUD` of `traTwoFoldRealization`
coincides with `trapezoidalTwoFoldUD`. -/
theorem twoFoldUD_traTwoFoldRealization {Ω : Type*} {Msec : Set Ω → ℝ} {U : Ω → ℝ}
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c d θl θr x : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθ : 0 < θl + θr)
    (hx : x ∈ Set.Ioo a b ∪ Set.Ioo b c ∪ Set.Ioo c d) (y : ℝ) :
    twoFoldUD Msec (traTwoFoldRealization a b c d θl θr U) x y =
      trapezoidalTwoFoldUD a b c d θl θr x y := by
  rw [twoFoldUD_apply, traTwoFoldRealization_def,
    uncertaintyDist_bandRealization hdist (trapezoidalTwoFold_strict_lt hab hbc hcd hθ hx)]
  rcases hx with (⟨hax, hxb⟩ | ⟨hbx, hxc⟩) | ⟨hcx, hxd⟩
  · simp [trapezoidalTwoFoldUD, not_le.mpr hax, hxb]
  · simp [trapezoidalTwoFoldUD, not_le.mpr (hab.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc]
  · simp [trapezoidalTwoFoldUD, not_le.mpr ((hab.trans hbc).trans hcx),
      not_lt.mpr (hbc.trans hcx).le, (hbc.trans hcx).ne', not_lt.mpr hcx.le, hcx.ne', hxd]

/-- Existence of a genuine secondary uncertainty space `(Ω, Msec)` and measurable variable
`U : Ω → ℝ` with `uncertaintyDist Msec U = linearUD 0 1`. -/
theorem exists_linearUD_zero_one_var :
    ∃ (Ω : Type) (inst : MeasurableSpace Ω) (Msec : Set Ω → ℝ),
      @IsUncertainMeasure Ω inst Msec ∧
      ∃ U : Ω → ℝ, @Measurable Ω ℝ inst _ U ∧ uncertaintyDist Msec U = linearUD 0 1 :=
  isUncertaintyDist_iff_exists.mp (isUncertaintyDist_linearUD zero_lt_one)

end Papers.arxiv_2302_01710
