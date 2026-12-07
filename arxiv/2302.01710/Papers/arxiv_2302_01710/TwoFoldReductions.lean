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

public import Papers.arxiv_2302_01710.SingleAndTwoFoldDistributions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Monotone.Union

/-!
# Reduced Two-Fold Uncertainty Distributions, Regularity, Inverses, and Examples

This module formalizes under standard Lean axioms the reduced single-fold uncertainty
distributions (`reducedTriOptUD`, `reducedTriPesUD`, `reducedTriExpUD`, `reducedTraOptUD`,
`reducedTraPesUD`, `reducedTraExpUD`), their exact convex-combination and critical-value reduction
identities derived from `triTwoFoldRealization` and `traTwoFoldRealization`, their regularity,
antitonicity/monotonicity in the confidence parameter $\alpha$, explicit quantile inverses
(`reducedTriOptInv`, `reducedTriExpInv`, `reducedTraOptInv`, `reducedTraExpInv`), and the exact
piecewise formulas for the paper's Examples 1 and 2.

## Main declarations

* `Papers.arxiv_2302_01710.reducedTriOptUD`, `Papers.arxiv_2302_01710.reducedTriPesUD`,
  `Papers.arxiv_2302_01710.reducedTriExpUD`: Reduced single-fold uncertainty distributions for
  triangular two-fold uncertain variables under $\alpha$-optimistic, $\alpha$-pessimistic, and
  expected-value criteria.
* `Papers.arxiv_2302_01710.reducedTriOptUD_eq_optimisticVal_realization`,
  `Papers.arxiv_2302_01710.reducedTriPesUD_eq_pessimisticVal_realization`,
  `Papers.arxiv_2302_01710.reducedTriExpUD_eq_expectedVal_realization`,
  `Papers.arxiv_2302_01710.isRegularUD_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.reducedTriOptUD_reducedTriOptInv`,
  `Papers.arxiv_2302_01710.reducedTriExpUD_reducedTriExpInv`,
  `Papers.arxiv_2302_01710.invUD_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.invUD_reducedTriExpUD`: Reduction identities, regularity, and exact
  quantile inverses for triangular two-fold reductions.
* `Papers.arxiv_2302_01710.reducedTraOptUD`, `Papers.arxiv_2302_01710.reducedTraPesUD`,
  `Papers.arxiv_2302_01710.reducedTraExpUD`: Reduced single-fold uncertainty distributions for
  trapezoidal two-fold uncertain variables under $\alpha$-optimistic, $\alpha$-pessimistic, and
  expected-value criteria.
* `Papers.arxiv_2302_01710.reducedTraOptUD_eq_optimisticVal_realization`,
  `Papers.arxiv_2302_01710.reducedTraPesUD_eq_pessimisticVal_realization`,
  `Papers.arxiv_2302_01710.reducedTraExpUD_eq_expectedVal_realization`,
  `Papers.arxiv_2302_01710.isRegularUD_reducedTraOptUD`,
  `Papers.arxiv_2302_01710.reducedTraOptUD_reducedTraOptInv`,
  `Papers.arxiv_2302_01710.reducedTraExpUD_reducedTraExpInv`,
  `Papers.arxiv_2302_01710.invUD_reducedTraOptUD`,
  `Papers.arxiv_2302_01710.invUD_reducedTraExpUD`: Reduction identities, regularity, and exact
  quantile inverses for trapezoidal two-fold reductions.

## Source correspondence

* `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v2`):
  - Triangular two-fold reduction theorems: `\label{thm.6}`, `\label{thm.8}`
    (lines 472–609).
  - Trapezoidal two-fold reduction theorems: `\label{thm.9}`, `\label{thm.11}`
    (lines 687–866).
-/

@[expose] public section

namespace Papers.arxiv_2302_01710

/-! ### Helper Lemmas -/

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

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sq_div_sqrt_two (u : ℝ) : (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

private lemma mid_left_bounds {a b : ℝ} (hab : a < b) :
    a < a + (b - a) / Real.sqrt 2 ∧ a + (b - a) / Real.sqrt 2 < b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdiv : (b - a) / Real.sqrt 2 < b - a :=
    (div_lt_iff₀ sqrt_two_pos).mpr (by nlinarith [one_lt_sqrt_two])
  exact ⟨lt_add_of_pos_right a (div_pos hpos sqrt_two_pos), by linarith⟩

private lemma mid_right_bounds {b c : ℝ} (hbc : b < c) :
    b < c - (c - b) / Real.sqrt 2 ∧ c - (c - b) / Real.sqrt 2 < c := by
  have hpos : 0 < c - b := sub_pos.mpr hbc
  have hdiv : (c - b) / Real.sqrt 2 < c - b :=
    (div_lt_iff₀ sqrt_two_pos).mpr (by nlinarith [one_lt_sqrt_two])
  exact ⟨by linarith, sub_lt_self c (div_pos hpos sqrt_two_pos)⟩

private lemma abs_comb_lt_one {θl θr α : ℝ} (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    |α * θl - (1 - α) * θr| < 1 := by
  rcases hθl with ⟨hθl0, hθl1⟩; rcases hθr with ⟨hθr0, hθr1⟩; rcases hα with ⟨hα0, hα1⟩
  rw [abs_lt]
  exact ⟨by nlinarith [mul_nonneg hα0.le hθl0, mul_le_of_le_one_right (by linarith) hθr1],
    by nlinarith [mul_le_of_le_one_right hα0.le hθl1, mul_nonneg (by linarith) hθr0]⟩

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

private lemma comb_min_eq {m s1 s2 θl θr α : ℝ} :
    α * (m - θl * min s1 s2) + (1 - α) * (m + θr * min s1 s2) =
      m - (α * θl - (1 - α) * θr) * min s1 s2 := by ring

private lemma min_left_sq_iff {a b D x : ℝ} (hab : a < b) (hD : 0 < D) (hx : a ≤ x) :
    (x - a) ^ 2 / ((b - a) * D) ≤ (b - a) / D - (x - a) ^ 2 / ((b - a) * D) ↔
      x ≤ a + (b - a) / Real.sqrt 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hden : 0 < (b - a) * D := mul_pos hba hD
  rw [show (b - a) / D = (b - a) ^ 2 / ((b - a) * D) by rw [sq, mul_div_mul_left _ _ hba.ne']]
  have h2 : ((x - a) ^ 2 / ((b - a) * D) ≤
      (b - a) ^ 2 / ((b - a) * D) - (x - a) ^ 2 / ((b - a) * D)) ↔
      (x - a) ^ 2 ≤ ((b - a) / Real.sqrt 2) ^ 2 := by
    rw [sq_div_sqrt_two]; constructor <;> intro h
    · have hd : (2 * (x - a) ^ 2) / ((b - a) * D) ≤ (b - a) ^ 2 / ((b - a) * D) := by
        rw [show (2 * (x - a) ^ 2) / ((b - a) * D) = 2 * ((x - a) ^ 2 / ((b - a) * D)) by ring]
        linarith
      linarith [(div_le_div_iff_of_pos_right hden).mp hd]
    · have hd := (div_le_div_iff_of_pos_right hden).mpr
        (by linarith : 2 * (x - a) ^ 2 ≤ (b - a) ^ 2)
      rw [show (2 * (x - a) ^ 2) / ((b - a) * D) = 2 * ((x - a) ^ 2 / ((b - a) * D)) by ring] at hd
      linarith
  rw [h2]
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx
  have hrhs : 0 ≤ (b - a) / Real.sqrt 2 := div_nonneg hba.le sqrt_two_pos.le
  constructor <;> intro h
  · nlinarith [sq_nonneg (x - a - (b - a) / Real.sqrt 2)]
  · simpa only [sq] using mul_self_le_mul_self hxa (by linarith : x - a ≤ (b - a) / Real.sqrt 2)

private lemma min_right_sq_iff {c d D x : ℝ} (hcd : c < d) (hD : 0 < D) (hx : x ≤ d) :
    (d - c) / D - (d - x) ^ 2 / (D * (d - c)) ≤ (d - x) ^ 2 / (D * (d - c)) ↔
      x ≤ d - (d - c) / Real.sqrt 2 := by
  have hdc : 0 < d - c := sub_pos.mpr hcd; have hden : 0 < D * (d - c) := mul_pos hD hdc
  rw [show (d - c) / D = (d - c) ^ 2 / (D * (d - c)) by
    rw [sq, mul_comm D (d - c), mul_div_mul_left _ _ hdc.ne']]
  have h2 : ((d - c) ^ 2 / (D * (d - c)) - (d - x) ^ 2 / (D * (d - c)) ≤
      (d - x) ^ 2 / (D * (d - c))) ↔ ((d - c) / Real.sqrt 2) ^ 2 ≤ (d - x) ^ 2 := by
    rw [sq_div_sqrt_two]; constructor <;> intro h
    · have hd : (d - c) ^ 2 / (D * (d - c)) ≤ (2 * (d - x) ^ 2) / (D * (d - c)) := by
        rw [show (2 * (d - x) ^ 2) / (D * (d - c)) = 2 * ((d - x) ^ 2 / (D * (d - c))) by ring]
        linarith
      linarith [(div_le_div_iff_of_pos_right hden).mp hd]
    · have hd := (div_le_div_iff_of_pos_right hden).mpr
        (by linarith : (d - c) ^ 2 ≤ 2 * (d - x) ^ 2)
      rw [show (2 * (d - x) ^ 2) / (D * (d - c)) = 2 * ((d - x) ^ 2 / (D * (d - c))) by ring] at hd
      linarith
  rw [h2]
  have hdx : 0 ≤ d - x := sub_nonneg.mpr hx
  have hlhs : 0 ≤ (d - c) / Real.sqrt 2 := div_nonneg hdc.le sqrt_two_pos.le
  constructor <;> intro h
  · nlinarith [sq_nonneg (d - x - (d - c) / Real.sqrt 2)]
  · simpa only [sq] using mul_self_le_mul_self hlhs (by linarith : (d - c) / Real.sqrt 2 ≤ d - x)

private lemma min_mid_lin_iff {a b c d x : ℝ} (hD : 0 < d + c - a - b) :
    (2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b) ≤
      (2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b) ↔
      x ≤ (b + c) / 2 := by
  have h1 : (2 * x - a - b) / (d + c - a - b) - (b - a) / (d + c - a - b) =
      (2 * x - 2 * b) / (d + c - a - b) := by ring
  have h2 : (2 * c - a - b) / (d + c - a - b) - (2 * x - a - b) / (d + c - a - b) =
      (2 * c - 2 * x) / (d + c - a - b) := by ring
  rw [h1, h2, div_le_div_iff_of_pos_right hD]; constructor <;> intro h <;> linarith

/-! ### 1. Reduced Triangular Distributions, Critical-Value Reduction, and Inverses -/

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\sup}}(x; \alpha)$ of
$\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$ under the $\alpha$-optimistic criterion. -/
noncomputable def reducedTriOptUD (a b c θl θr α x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / ((b - a) * (c - a)) -
      (α * θl - (1 - α) * θr) * ((x - a) ^ 2 / ((b - a) * (c - a)))
  else if x < b then
    (x - a) ^ 2 / ((b - a) * (c - a)) -
      (α * θl - (1 - α) * θr) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
  else if x = b then (b - a) / (c - a)
  else if x ≤ c - (c - b) / Real.sqrt 2 then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
      (α * θl - (1 - α) * θr) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
  else if x < c then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
      (α * θl - (1 - α) * θr) * ((c - x) ^ 2 / ((c - a) * (c - b)))
  else 1

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\inf}}(x; \alpha)$ of
$\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$ under the $\alpha$-pessimistic criterion. -/
noncomputable def reducedTriPesUD (a b c θl θr α x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / ((b - a) * (c - a)) -
      ((1 - α) * θl - α * θr) * ((x - a) ^ 2 / ((b - a) * (c - a)))
  else if x < b then
    (x - a) ^ 2 / ((b - a) * (c - a)) -
      ((1 - α) * θl - α * θr) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
  else if x = b then (b - a) / (c - a)
  else if x ≤ c - (c - b) / Real.sqrt 2 then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
      ((1 - α) * θl - α * θr) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
  else if x < c then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
      ((1 - α) * θl - α * θr) * ((c - x) ^ 2 / ((c - a) * (c - b)))
  else 1

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\mathrm{exp}}}(x)$ of
$\mathcal{TRI}(a, b, c; \theta_l, \theta_r)$ under the expected-value criterion. -/
noncomputable def reducedTriExpUD (a b c θl θr x : ℝ) : ℝ :=
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / ((b - a) * (c - a)) - ((θl - θr) / 2) * ((x - a) ^ 2 / ((b - a) * (c - a)))
  else if x < b then
    (x - a) ^ 2 / ((b - a) * (c - a)) -
      ((θl - θr) / 2) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
  else if x = b then (b - a) / (c - a)
  else if x ≤ c - (c - b) / Real.sqrt 2 then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
      ((θl - θr) / 2) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
  else if x < c then
    1 - (c - x) ^ 2 / ((c - a) * (c - b)) - ((θl - θr) / 2) * ((c - x) ^ 2 / ((c - a) * (c - b)))
  else 1

/-- Definitional unfolding of `reducedTriOptUD`. -/
theorem reducedTriOptUD_def (a b c θl θr α x : ℝ) :
    reducedTriOptUD a b c θl θr α x =
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / ((b - a) * (c - a)) -
          (α * θl - (1 - α) * θr) * ((x - a) ^ 2 / ((b - a) * (c - a)))
      else if x < b then
        (x - a) ^ 2 / ((b - a) * (c - a)) -
          (α * θl - (1 - α) * θr) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
      else if x = b then (b - a) / (c - a)
      else if x ≤ c - (c - b) / Real.sqrt 2 then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          (α * θl - (1 - α) * θr) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
      else if x < c then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          (α * θl - (1 - α) * θr) * ((c - x) ^ 2 / ((c - a) * (c - b)))
      else 1 := rfl

/-- Definitional unfolding of `reducedTriPesUD`. -/
theorem reducedTriPesUD_def (a b c θl θr α x : ℝ) :
    reducedTriPesUD a b c θl θr α x =
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / ((b - a) * (c - a)) -
          ((1 - α) * θl - α * θr) * ((x - a) ^ 2 / ((b - a) * (c - a)))
      else if x < b then
        (x - a) ^ 2 / ((b - a) * (c - a)) -
          ((1 - α) * θl - α * θr) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
      else if x = b then (b - a) / (c - a)
      else if x ≤ c - (c - b) / Real.sqrt 2 then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          ((1 - α) * θl - α * θr) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
      else if x < c then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          ((1 - α) * θl - α * θr) * ((c - x) ^ 2 / ((c - a) * (c - b)))
      else 1 := rfl

/-- Definitional unfolding of `reducedTriExpUD`. -/
theorem reducedTriExpUD_def (a b c θl θr x : ℝ) :
    reducedTriExpUD a b c θl θr x =
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / ((b - a) * (c - a)) - ((θl - θr) / 2) * ((x - a) ^ 2 / ((b - a) * (c - a)))
      else if x < b then
        (x - a) ^ 2 / ((b - a) * (c - a)) -
          ((θl - θr) / 2) * ((b - a) / (c - a) - (x - a) ^ 2 / ((b - a) * (c - a)))
      else if x = b then (b - a) / (c - a)
      else if x ≤ c - (c - b) / Real.sqrt 2 then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          ((θl - θr) / 2) * ((c - b) / (c - a) - (c - x) ^ 2 / ((c - a) * (c - b)))
      else if x < c then
        1 - (c - x) ^ 2 / ((c - a) * (c - b)) -
          ((θl - θr) / 2) * ((c - x) ^ 2 / ((c - a) * (c - b)))
      else 1 := rfl

/-- Pessimistic-optimistic duality `reducedTriPesUD ... α x = reducedTriOptUD ... (1 - α) x`. -/
theorem reducedTriPesUD_eq_opt_one_sub (a b c θl θr α x : ℝ) :
    reducedTriPesUD a b c θl θr α x = reducedTriOptUD a b c θl θr (1 - α) x := by
  simp only [reducedTriPesUD, reducedTriOptUD, sub_sub_cancel]

/-- Expected-value reduction equals the optimistic reduction at `α = 1 / 2`. -/
theorem reducedTriExpUD_eq_opt_half (a b c θl θr x : ℝ) :
    reducedTriExpUD a b c θl θr x = reducedTriOptUD a b c θl θr (1 / 2) x := by
  have h : (1 / 2 : ℝ) * θl - (1 - 1 / 2) * θr = (θl - θr) / 2 := by ring
  simp only [reducedTriExpUD, reducedTriOptUD, h]

/-- Expected-value reduction equals the pessimistic reduction at `α = 1 / 2`. -/
theorem reducedTriExpUD_eq_pes_half (a b c θl θr x : ℝ) :
    reducedTriExpUD a b c θl θr x = reducedTriPesUD a b c θl θr (1 / 2) x := by
  rw [reducedTriPesUD_eq_opt_one_sub, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    reducedTriExpUD_eq_opt_half]

/-- Exact convex-combination reduction identity for `reducedTriOptUD` across all `x : ℝ`. -/
theorem reducedTriOptUD_eq_comb {a b c : ℝ} (hab : a < b) (hbc : b < c) (θl θr α x : ℝ) :
    reducedTriOptUD a b c θl θr α x =
      α * triangularTwoFoldLower a b c θl x + (1 - α) * triangularTwoFoldUpper a b c θr x := by
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  rcases mid_left_bounds hab with ⟨_, hm1b⟩; rcases mid_right_bounds hbc with ⟨_, hm2c⟩
  rcases le_or_gt x a with hxa | hax
  · simp [reducedTriOptUD, triangularTwoFoldLower_def, triangularTwoFoldUpper_def, hxa]
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · simp only [reducedTriOptUD, triangularTwoFoldLower_def, triangularTwoFoldUpper_def,
        not_le.mpr hax, hxb, ↓reduceIte, comb_min_eq]
      split_ifs with hm
      · rw [min_eq_left ((min_left_sq_iff hab hca hax.le).mpr hm)]
      · rw [min_eq_right (le_of_lt (not_le.mp (mt (min_left_sq_iff hab hca hax.le).mp hm)))]
    · simp [reducedTriOptUD, triangularTwoFoldLower_def, triangularTwoFoldUpper_def,
        not_le.mpr hab, not_le.mpr hm1b]; ring
    · rcases lt_or_ge x c with hxc | hcx
      · simp only [reducedTriOptUD, triangularTwoFoldLower_def, triangularTwoFoldUpper_def,
          not_le.mpr (hab.trans hbx), not_le.mpr (hm1b.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc,
          ↓reduceIte, comb_min_eq]
        split_ifs with hm
        · rw [min_eq_left ((min_right_sq_iff hbc hca hxc.le).mpr hm)]
        · rw [min_eq_right (le_of_lt (not_le.mp (mt (min_right_sq_iff hbc hca hxc.le).mp hm)))]
      · simp [reducedTriOptUD, triangularTwoFoldLower_def, triangularTwoFoldUpper_def,
          not_le.mpr ((hab.trans hbc).trans_le hcx), not_le.mpr ((hm1b.trans hbc).trans_le hcx),
          not_lt.mpr (hbc.le.trans hcx), (hbc.trans_le hcx).ne', not_le.mpr (hm2c.trans_le hcx),
          not_lt.mpr hcx]

/-- Exact convex-combination reduction identity for `reducedTriPesUD` across all `x : ℝ`. -/
theorem reducedTriPesUD_eq_comb {a b c : ℝ} (hab : a < b) (hbc : b < c) (θl θr α x : ℝ) :
    reducedTriPesUD a b c θl θr α x =
      (1 - α) * triangularTwoFoldLower a b c θl x + α * triangularTwoFoldUpper a b c θr x := by
  rw [reducedTriPesUD_eq_opt_one_sub, reducedTriOptUD_eq_comb hab hbc, sub_sub_cancel]

/-- Exact midpoint-average reduction identity for `reducedTriExpUD` across all `x : ℝ`. -/
theorem reducedTriExpUD_eq_avg {a b c : ℝ} (hab : a < b) (hbc : b < c) (θl θr x : ℝ) :
    reducedTriExpUD a b c θl θr x =
      (triangularTwoFoldLower a b c θl x + triangularTwoFoldUpper a b c θr x) / 2 := by
  rw [reducedTriExpUD_eq_opt_half, reducedTriOptUD_eq_comb hab hbc]; ring

/-- On the canonical secondary realization `triTwoFoldRealization`, `reducedTriOptUD` equals the
`α`-optimistic critical value at every `x : ℝ`. -/
theorem reducedTriOptUD_eq_optimisticVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c θl θr α : ℝ} (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTriOptUD a b c θl θr α x =
      optimisticVal Msec (triTwoFoldRealization a b c θl θr U x) α := by
  rw [reducedTriOptUD_eq_comb hab hbc, triTwoFoldRealization_def,
    optimisticVal_bandRealization hU hdist (triangularTwoFold_bounds hab hbc hθl hθr x).2.1 hα]

/-- On the canonical secondary realization `triTwoFoldRealization`, `reducedTriPesUD` equals the
`α`-pessimistic critical value at every `x : ℝ`. -/
theorem reducedTriPesUD_eq_pessimisticVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ}
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c θl θr α : ℝ} (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTriPesUD a b c θl θr α x =
      pessimisticVal Msec (triTwoFoldRealization a b c θl θr U x) α := by
  rw [reducedTriPesUD_eq_comb hab hbc, triTwoFoldRealization_def,
    pessimisticVal_bandRealization hdist (triangularTwoFold_bounds hab hbc hθl hθr x).2.1 hα]

/-- On the canonical secondary realization `triTwoFoldRealization`, `reducedTriExpUD` equals the
expected value at every `x : ℝ`. -/
theorem reducedTriExpUD_eq_expectedVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c θl θr : ℝ} (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    reducedTriExpUD a b c θl θr x =
      expectedVal Msec (triTwoFoldRealization a b c θl θr U x) := by
  rw [reducedTriExpUD_eq_avg hab hbc, triTwoFoldRealization_def,
    expectedVal_bandRealization hU hdist (triangularTwoFold_bounds hab hbc hθl hθr x).2.1]

private lemma reducedTriOptUD_Icc_1 {a b c θl θr α x : ℝ}
    (hx : x ∈ Set.Icc a (a + (b - a) / Real.sqrt 2)) :
    reducedTriOptUD a b c θl θr α x =
      (1 - (α * θl - (1 - α) * θr)) * ((x - a) ^ 2 / ((b - a) * (c - a))) := by
  rcases hx with ⟨hax, _⟩; simp only [reducedTriOptUD]; split_ifs with h1
  · rw [le_antisymm h1 hax]; simp
  · ring

private lemma reducedTriOptUD_Icc_2 {a b c θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Set.Icc (a + (b - a) / Real.sqrt 2) b) :
    reducedTriOptUD a b c θl θr α x =
      -(α * θl - (1 - α) * θr) * ((b - a) / (c - a)) +
        (1 + (α * θl - (1 - α) * θr)) * ((x - a) ^ 2 / ((b - a) * (c - a))) := by
  rcases hx with ⟨hmx, hxb⟩; rcases mid_left_bounds hab with ⟨hma, _⟩
  have := sub_ne_zero.mpr hab.ne'; have := sub_ne_zero.mpr (hab.trans hbc).ne'
  simp only [reducedTriOptUD, not_le.mpr (hma.trans_le hmx), ↓reduceIte]
  rcases eq_or_lt_of_le hmx with rfl | h2
  · simp only [le_rfl, ↓reduceIte]
    rw [show a + (b - a) / Real.sqrt 2 - a = (b - a) / Real.sqrt 2 by ring, sq_div_sqrt_two]
    field_simp; ring
  · simp only [not_le.mpr h2, ↓reduceIte]
    rcases lt_or_eq_of_le hxb with h3 | rfl
    · simp only [h3, ↓reduceIte]; ring
    · simp only [lt_irrefl, ↓reduceIte]; field_simp; ring

private lemma reducedTriOptUD_Icc_3 {a b c θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Set.Icc b (c - (c - b) / Real.sqrt 2)) :
    reducedTriOptUD a b c θl θr α x =
      (1 - (α * θl - (1 - α) * θr) * ((c - b) / (c - a))) -
        (1 - (α * θl - (1 - α) * θr)) * ((c - x) ^ 2 / ((c - a) * (c - b))) := by
  rcases hx with ⟨hbx, hxm⟩; rcases mid_left_bounds hab with ⟨_, hmb⟩
  have := sub_ne_zero.mpr hbc.ne'; have := sub_ne_zero.mpr (hab.trans hbc).ne'
  simp only [reducedTriOptUD, not_le.mpr (hab.trans_le hbx), not_le.mpr (hmb.trans_le hbx),
    not_lt.mpr hbx, hxm, ↓reduceIte]; split_ifs with h4
  · rw [h4]; field_simp; ring
  · ring

private lemma reducedTriOptUD_Icc_4 {a b c θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Set.Icc (c - (c - b) / Real.sqrt 2) c) :
    reducedTriOptUD a b c θl θr α x =
      1 - (1 + (α * θl - (1 - α) * θr)) * ((c - x) ^ 2 / ((c - a) * (c - b))) := by
  rcases hx with ⟨hmx, hxc⟩
  rcases mid_left_bounds hab with ⟨_, hmb⟩; rcases mid_right_bounds hbc with ⟨hm2b, _⟩
  have := sub_ne_zero.mpr hbc.ne'; have := sub_ne_zero.mpr (hab.trans hbc).ne'
  simp only [reducedTriOptUD, not_le.mpr ((hab.trans hm2b).trans_le hmx),
    not_le.mpr ((hmb.trans hm2b).trans_le hmx), not_lt.mpr (hm2b.le.trans hmx),
    (hm2b.trans_le hmx).ne', ↓reduceIte]
  rcases eq_or_lt_of_le hmx with rfl | h5
  · simp only [le_rfl, ↓reduceIte]
    rw [show c - (c - (c - b) / Real.sqrt 2) = (c - b) / Real.sqrt 2 by ring, sq_div_sqrt_two]
    field_simp; ring
  · simp only [not_le.mpr h5, ↓reduceIte]
    rcases lt_or_eq_of_le hxc with h6 | rfl
    · simp only [h6, ↓reduceIte]; ring
    · simp

/-- Left tail evaluation of `reducedTriOptUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTriOptUD_of_le_left {a b c θl θr α x : ℝ} (hx : x ≤ a) :
    reducedTriOptUD a b c θl θr α x = 0 := by simp [reducedTriOptUD, hx]

/-- Right tail evaluation of `reducedTriOptUD` for `c ≤ x` when `a < b < c`. -/
@[simp, grind =] theorem reducedTriOptUD_of_ge_right {a b c θl θr α x : ℝ} (hab : a < b)
    (hbc : b < c) (hx : c ≤ x) : reducedTriOptUD a b c θl θr α x = 1 := by
  rcases mid_left_bounds hab with ⟨_, hmb⟩; rcases mid_right_bounds hbc with ⟨_, hm2c⟩
  simp [reducedTriOptUD, not_le.mpr ((hab.trans hbc).trans_le hx),
    not_le.mpr ((hmb.trans hbc).trans_le hx), not_lt.mpr (hbc.le.trans hx),
    (hbc.trans_le hx).ne', not_le.mpr (hm2c.trans_le hx), not_lt.mpr hx]

/-- Strict monotonicity of `reducedTriOptUD` on `[a, c]` for `a < b < c`, `θl, θr ∈ [0, 1]`, and
`α ∈ (0, 1)`. -/
theorem strictMonoOn_Icc_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (reducedTriOptUD a b c θl θr α) (Set.Icc a c) := by
  have habs := abs_lt.mp (abs_comb_lt_one hθl hθr hα)
  have hm1 := mid_left_bounds hab; have hm2 := mid_right_bounds hbc
  have hd1 : 0 < (b - a) * (c - a) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
  have hd2 : 0 < (c - a) * (c - b) := mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)
  refine strictMonoOn_glue hab.le hbc.le (strictMonoOn_glue hm1.1.le hm1.2.le ?_ ?_)
    (strictMonoOn_glue hm2.1.le hm2.2.le ?_ ?_)
  · refine ((strictMonoOn_sq_shift (k := (1 - (α * θl - (1 - α) * θr)) / ((b - a) * (c - a)))
      (c0 := 0) (div_pos (by linarith) hd1)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.1).congr fun x hx => ?_
    rw [reducedTriOptUD_Icc_1 hx]; ring
  · refine ((strictMonoOn_sq_shift (k := (1 + (α * θl - (1 - α) * θr)) / ((b - a) * (c - a)))
      (c0 := -(α * θl - (1 - α) * θr) * ((b - a) / (c - a)))
      (div_pos (by linarith) hd1)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hm1.1.le.trans hx.1).congr fun x hx => ?_
    rw [reducedTriOptUD_Icc_2 hab hbc hx]; ring
  · refine ((strictMonoOn_neg_sq_shift (k := (1 - (α * θl - (1 - α) * θr)) / ((c - a) * (c - b)))
      (c0 := 1 - (α * θl - (1 - α) * θr) * ((c - b) / (c - a)))
      (div_pos (by linarith) hd2)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.2.trans hm2.2.le).congr fun x hx => ?_
    rw [reducedTriOptUD_Icc_3 hab hbc hx]; ring
  · refine ((strictMonoOn_neg_sq_shift (k := (1 + (α * θl - (1 - α) * θr)) / ((c - a) * (c - b)))
      (c0 := 1) (div_pos (by linarith) hd2)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.2).congr fun x hx => ?_
    rw [reducedTriOptUD_Icc_4 hab hbc hx]; ring

/-- Continuity of `reducedTriOptUD` when `a < b < c`. -/
theorem continuous_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c) :
    Continuous (reducedTriOptUD a b c θl θr α) := by
  have hm1 := mid_left_bounds hab; have hm2 := mid_right_bounds hbc
  exact clamped_continuous (hab.trans hbc).le
    (continuousOn_glue hab.le hbc.le
      (continuousOn_glue hm1.1.le hm1.2.le
        ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => reducedTriOptUD_Icc_1 hx)
        ((Continuous.continuousOn (by fun_prop)).congr
          fun _ hx => reducedTriOptUD_Icc_2 hab hbc hx))
      (continuousOn_glue hm2.1.le hm2.2.le
        ((Continuous.continuousOn (by fun_prop)).congr
          fun _ hx => reducedTriOptUD_Icc_3 hab hbc hx)
        ((Continuous.continuousOn (by fun_prop)).congr
          fun _ hx => reducedTriOptUD_Icc_4 hab hbc hx)))
    (fun _ hx => reducedTriOptUD_of_le_left hx) (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)

/-- Monotonicity of `reducedTriOptUD` for `a < b < c`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem monotone_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (reducedTriOptUD a b c θl θr α) :=
  clamped_monotone (hab.trans hbc).le (strictMonoOn_Icc_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_of_le_left le_rfl) (reducedTriOptUD_of_ge_right hab hbc le_rfl)
    (fun _ hx => reducedTriOptUD_of_le_left hx) (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)

/-- Range bound `reducedTriOptUD ... x ∈ [0, 1]`. -/
theorem reducedTriOptUD_mem_Icc {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTriOptUD a b c θl θr α x ∈ Set.Icc (0 : ℝ) 1 :=
  clamped_mem_Icc (monotone_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_of_le_left le_rfl) (reducedTriOptUD_of_ge_right hab hbc le_rfl)
    (fun _ hx => reducedTriOptUD_of_le_left hx)
    (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx) x

/-- Open support `{x | 0 < reducedTriOptUD ... x ∧ reducedTriOptUD ... x < 1} = (a, c)`. -/
theorem reducedTriOptUD_open_support {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x | 0 < reducedTriOptUD a b c θl θr α x ∧ reducedTriOptUD a b c θl θr α x < 1} =
      Set.Ioo a c :=
  clamped_open_support (hab.trans hbc) (strictMonoOn_Icc_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_of_le_left le_rfl) (reducedTriOptUD_of_ge_right hab hbc le_rfl)
    (fun _ hx => reducedTriOptUD_of_le_left hx) (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)

/-- Strict monotonicity of `reducedTriOptUD` on its open support. -/
theorem strictMonoOn_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (reducedTriOptUD a b c θl θr α)
      {x | 0 < reducedTriOptUD a b c θl θr α x ∧ reducedTriOptUD a b c θl θr α x < 1} := by
  rw [reducedTriOptUD_open_support hab hbc hθl hθr hα]
  exact (strictMonoOn_Icc_reducedTriOptUD hab hbc hθl hθr hα).mono Set.Ioo_subset_Icc_self

/-- Left limit of `reducedTriOptUD` at `-∞`. -/
theorem tendsto_reducedTriOptUD_atBot (a b c θl θr α : ℝ) :
    Filter.Tendsto (reducedTriOptUD a b c θl θr α) Filter.atBot (nhds 0) :=
  clamped_tendsto_atBot fun _ hx => reducedTriOptUD_of_le_left hx

/-- Right limit of `reducedTriOptUD` at `+∞` when `a < b < c`. -/
theorem tendsto_reducedTriOptUD_atTop {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c) :
    Filter.Tendsto (reducedTriOptUD a b c θl θr α) Filter.atTop (nhds 1) :=
  clamped_tendsto_atTop fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx

/-- Regularity of `reducedTriOptUD` when `a < b < c`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem isRegularUD_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsRegularUD (reducedTriOptUD a b c θl θr α) :=
  ⟨continuous_reducedTriOptUD hab hbc, strictMonoOn_reducedTriOptUD hab hbc hθl hθr hα,
    tendsto_reducedTriOptUD_atBot a b c θl θr α, tendsto_reducedTriOptUD_atTop hab hbc⟩

/-- Realizability of `reducedTriOptUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsUncertaintyDist (reducedTriOptUD a b c θl θr α) :=
  (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα).isUncertaintyDist
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα)

/-- Regularity of `reducedTriPesUD` when `a < b < c`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem isRegularUD_reducedTriPesUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsRegularUD (reducedTriPesUD a b c θl θr α) := by
  simpa only [funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α)] using
    isRegularUD_reducedTriOptUD hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Regularity of `reducedTriExpUD` when `a < b < c` and `θl, θr ∈ [0, 1]`. -/
theorem isRegularUD_reducedTriExpUD {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    IsRegularUD (reducedTriExpUD a b c θl θr) := by
  simpa only [funext (reducedTriExpUD_eq_opt_half a b c θl θr)] using
    isRegularUD_reducedTriOptUD hab hbc hθl hθr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- Realizability of `reducedTriExpUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTriExpUD {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    IsUncertaintyDist (reducedTriExpUD a b c θl θr) := by
  simpa only [funext (reducedTriExpUD_eq_opt_half a b c θl θr)] using
    isUncertaintyDist_reducedTriOptUD hab hbc hθl hθr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- Antitonicity of `reducedTriOptUD` with respect to the confidence parameter `α`. -/
theorem antitone_reducedTriOptUD_alpha {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Antitone (fun α => reducedTriOptUD a b c θl θr α x) := fun _ _ hle => by
  dsimp only; rw [reducedTriOptUD_eq_comb hab hbc, reducedTriOptUD_eq_comb hab hbc]
  nlinarith [(triangularTwoFold_bounds hab hbc hθl hθr x).2.1]

/-- Monotonicity of `reducedTriPesUD` with respect to the confidence parameter `α`. -/
theorem monotone_reducedTriPesUD_alpha {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Monotone (fun α => reducedTriPesUD a b c θl θr α x) := fun _ _ hle => by
  dsimp only; rw [reducedTriPesUD_eq_comb hab hbc, reducedTriPesUD_eq_comb hab hbc]
  nlinarith [(triangularTwoFold_bounds hab hbc hθl hθr x).2.1]

/-- Explicit 4-branch quantile inverse $\Phi_{\tilde{\xi}_{\sup}}^{-1}(\gamma; \alpha)$ for
`reducedTriOptUD`. -/
noncomputable def reducedTriOptInv (a b c θl θr α γ : ℝ) : ℝ :=
  let s := α * θl - (1 - α) * θr
  if γ ≤ (1 - s) * (b - a) / (2 * (c - a)) then
    a + Real.sqrt (γ * (b - a) * (c - a) / (1 - s))
  else if γ ≤ (b - a) / (c - a) then
    a + Real.sqrt (((γ + s * (b - a) / (c - a)) * (b - a) * (c - a)) / (1 + s))
  else if γ ≤ 1 - (1 + s) * (c - b) / (2 * (c - a)) then
    c - Real.sqrt (((1 - γ - s * (c - b) / (c - a)) * (c - a) * (c - b)) / (1 - s))
  else c - Real.sqrt ((1 - γ) * (c - a) * (c - b) / (1 + s))

/-- Explicit 4-branch quantile inverse $\Phi_{\tilde{\xi}_{\mathrm{exp}}}^{-1}(\gamma)$ for
`reducedTriExpUD`. -/
noncomputable def reducedTriExpInv (a b c θl θr γ : ℝ) : ℝ :=
  reducedTriOptInv a b c θl θr (1 / 2) γ

/-- Definitional unfolding of `reducedTriOptInv`. -/
theorem reducedTriOptInv_def (a b c θl θr α γ : ℝ) :
    reducedTriOptInv a b c θl θr α γ =
      let s := α * θl - (1 - α) * θr
      if γ ≤ (1 - s) * (b - a) / (2 * (c - a)) then
        a + Real.sqrt (γ * (b - a) * (c - a) / (1 - s))
      else if γ ≤ (b - a) / (c - a) then
        a + Real.sqrt (((γ + s * (b - a) / (c - a)) * (b - a) * (c - a)) / (1 + s))
      else if γ ≤ 1 - (1 + s) * (c - b) / (2 * (c - a)) then
        c - Real.sqrt (((1 - γ - s * (c - b) / (c - a)) * (c - a) * (c - b)) / (1 - s))
      else c - Real.sqrt ((1 - γ) * (c - a) * (c - b) / (1 + s)) := rfl

/-- Definitional unfolding of `reducedTriExpInv`. -/
theorem reducedTriExpInv_def (a b c θl θr γ : ℝ) :
    reducedTriExpInv a b c θl θr γ = reducedTriOptInv a b c θl θr (1 / 2) γ := rfl

/-- Right-inverse identity `reducedTriOptUD a b c θl θr α (reducedTriOptInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTriOptUD_reducedTriOptInv {a b c θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTriOptUD a b c θl θr α (reducedTriOptInv a b c θl θr α γ) = γ := by
  rcases abs_lt.mp (abs_comb_lt_one hθl hθr hα) with ⟨hs_gt, hs_lt⟩
  set s := α * θl - (1 - α) * θr
  have hs1 : 0 < 1 - s := by linarith
  have hs2 : 0 < 1 + s := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab; have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  rcases hγ with ⟨hγ0, hγ1⟩
  dsimp only [reducedTriOptInv]
  change reducedTriOptUD a b c θl θr α (
    if γ ≤ (1 - s) * (b - a) / (2 * (c - a)) then
      a + Real.sqrt (γ * (b - a) * (c - a) / (1 - s))
    else if γ ≤ (b - a) / (c - a) then
      a + Real.sqrt (((γ + s * (b - a) / (c - a)) * (b - a) * (c - a)) / (1 + s))
    else if γ ≤ 1 - (1 + s) * (c - b) / (2 * (c - a)) then
      c - Real.sqrt (((1 - γ - s * (c - b) / (c - a)) * (c - a) * (c - b)) / (1 - s))
    else c - Real.sqrt ((1 - γ) * (c - a) * (c - b) / (1 + s))) = γ
  split_ifs with h1 h2 h3
  · set q := γ * (b - a) * (c - a) / (1 - s)
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg hγ0.le hba.le) hca.le) hs1.le
    have hq_le : q ≤ ((b - a) / Real.sqrt 2) ^ 2 := by
      rw [sq_div_sqrt_two, div_le_div_iff₀ hs1 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * (c - a))).mp h1]
    rw [reducedTriOptUD_Icc_1 ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq (div_nonneg hba.le sqrt_two_pos.le) hq_le]⟩]
    change (1 - s) * ((a + Real.sqrt q - a) ^ 2 / ((b - a) * (c - a))) = γ
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hca.ne'; have := hs1.ne'; field_simp
  · push Not at h1
    set q := ((γ + s * (b - a) / (c - a)) * (b - a) * (c - a)) / (1 + s)
    have hid : (s * (b - a) / (c - a)) * (b - a) * (c - a) = s * (b - a) ^ 2 := by
      have := hca.ne'; field_simp
    have hq_gt : ((b - a) / Real.sqrt 2) ^ 2 < q := by
      rw [sq_div_sqrt_two, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs2]
      nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * (c - a))).mp h1]
    have hq0 : 0 ≤ q := (sq_nonneg _).trans hq_gt.le
    have hq_le : q ≤ (b - a) ^ 2 := by rw [div_le_iff₀ hs2]; nlinarith [(le_div_iff₀ hca).mp h2]
    have hlo : (b - a) / Real.sqrt 2 ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (div_nonneg hba.le sqrt_two_pos.le)]; exact Real.sqrt_le_sqrt hq_gt.le
    rw [reducedTriOptUD_Icc_2 hab hbc ⟨by linarith, by linarith [sqrt_le_of_sq hba.le hq_le]⟩]
    change -s * ((b - a) / (c - a)) + (1 + s) * ((a + Real.sqrt q - a) ^ 2 / ((b - a) * (c - a))) =
      γ
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hca.ne'; have := hs2.ne'; field_simp; ring
  · push Not at h2
    set q := ((1 - γ - s * (c - b) / (c - a)) * (c - a) * (c - b)) / (1 - s)
    have hid : (s * (c - b) / (c - a)) * (c - a) * (c - b) = s * (c - b) ^ 2 := by
      have := hca.ne'; field_simp
    have h3' : (1 + s) * (c - b) ≤ (1 - γ) * (2 * (c - a)) :=
      (div_le_iff₀ (by positivity)).mp (by linarith)
    have hq_ge : ((c - b) / Real.sqrt 2) ^ 2 ≤ q := by
      rw [sq_div_sqrt_two, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs1]; nlinarith
    have hq0 : 0 ≤ q := (sq_nonneg _).trans hq_ge
    have hq_le : q ≤ (c - b) ^ 2 := by rw [div_le_iff₀ hs1]; nlinarith [(div_lt_iff₀ hca).mp h2]
    have hlo : (c - b) / Real.sqrt 2 ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (div_nonneg hcb.le sqrt_two_pos.le)]; exact Real.sqrt_le_sqrt hq_ge
    rw [reducedTriOptUD_Icc_3 hab hbc ⟨by linarith [sqrt_le_of_sq hcb.le hq_le], by linarith⟩]
    change (1 - s * ((c - b) / (c - a))) -
      (1 - s) * ((c - (c - Real.sqrt q)) ^ 2 / ((c - a) * (c - b))) = γ
    rw [show c - (c - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hcb.ne'; have := hca.ne'; have := hs1.ne'; field_simp; ring
  · push Not at h3
    set q := (1 - γ) * (c - a) * (c - b) / (1 + s)
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg (by linarith) hca.le) hcb.le) hs2.le
    have hq_lt : q < ((c - b) / Real.sqrt 2) ^ 2 := by
      rw [sq_div_sqrt_two, div_lt_div_iff₀ hs2 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < 2 * (c - a))).mp (by linarith :
        1 - γ < (1 + s) * (c - b) / (2 * (c - a)))]
    rw [reducedTriOptUD_Icc_4 hab hbc
      ⟨by linarith [sqrt_le_of_sq (div_nonneg hcb.le sqrt_two_pos.le) hq_lt.le],
       by linarith [Real.sqrt_nonneg q]⟩]
    change 1 - (1 + s) * ((c - (c - Real.sqrt q)) ^ 2 / ((c - a) * (c - b))) = γ
    rw [show c - (c - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hcb.ne'; have := hca.ne'; have := hs2.ne'; field_simp; ring

/-- Right-inverse identity `reducedTriExpUD a b c θl θr (reducedTriExpInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTriExpUD_reducedTriExpInv {a b c θl θr γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTriExpUD a b c θl θr (reducedTriExpInv a b c θl θr γ) = γ := by
  rw [reducedTriExpUD_eq_opt_half, reducedTriExpInv]
  exact reducedTriOptUD_reducedTriOptInv hab hbc hθl hθr (by norm_num) hγ

/-- Identification of the canonical quantile inverse `invUD (reducedTriOptUD ...)` with
`reducedTriOptInv` on `(0, 1)`. -/
theorem invUD_reducedTriOptUD {a b c θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTriOptUD a b c θl θr α) γ = reducedTriOptInv a b c θl θr α γ :=
  ((isRegularUD_reducedTriOptUD hab hbc hθl hθr hα).invUD_eq_iff
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) hγ).mpr
    (reducedTriOptUD_reducedTriOptInv hab hbc hθl hθr hα hγ)

/-- Identification of the canonical quantile inverse `invUD (reducedTriExpUD ...)` with
`reducedTriExpInv` on `(0, 1)`. -/
theorem invUD_reducedTriExpUD {a b c θl θr γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTriExpUD a b c θl θr) γ = reducedTriExpInv a b c θl θr γ := by
  rw [show reducedTriExpUD a b c θl θr = reducedTriOptUD a b c θl θr (1 / 2) from
      funext (reducedTriExpUD_eq_opt_half a b c θl θr),
    reducedTriExpInv]
  exact invUD_reducedTriOptUD hab hbc hθl hθr (by norm_num) hγ

/-! ### 2. Reduced Trapezoidal Distributions, Critical-Value Reduction, and Inverses -/

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\sup}}(x; \alpha)$ of
$\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$ under the $\alpha$-optimistic criterion. -/
noncomputable def reducedTraOptUD (a b c d θl θr α x : ℝ) : ℝ :=
  let D := d + c - a - b
  let s := α * θl - (1 - α) * θr
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / (D * (b - a)) - s * ((x - a) ^ 2 / (D * (b - a)))
  else if x < b then
    (x - a) ^ 2 / (D * (b - a)) - s * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
  else if x = b then (b - a) / D
  else if x ≤ (b + c) / 2 then (2 * x - a - b) / D - s * ((2 * x - 2 * b) / D)
  else if x < c then (2 * x - a - b) / D - s * ((2 * c - 2 * x) / D)
  else if x = c then (2 * c - a - b) / D
  else if x ≤ d - (d - c) / Real.sqrt 2 then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
  else if x < d then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - x) ^ 2 / (D * (d - c)))
  else 1

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\inf}}(x; \alpha)$ of
$\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$ under the $\alpha$-pessimistic criterion. -/
noncomputable def reducedTraPesUD (a b c d θl θr α x : ℝ) : ℝ :=
  let D := d + c - a - b
  let s := (1 - α) * θl - α * θr
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / (D * (b - a)) - s * ((x - a) ^ 2 / (D * (b - a)))
  else if x < b then
    (x - a) ^ 2 / (D * (b - a)) - s * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
  else if x = b then (b - a) / D
  else if x ≤ (b + c) / 2 then (2 * x - a - b) / D - s * ((2 * x - 2 * b) / D)
  else if x < c then (2 * x - a - b) / D - s * ((2 * c - 2 * x) / D)
  else if x = c then (2 * c - a - b) / D
  else if x ≤ d - (d - c) / Real.sqrt 2 then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
  else if x < d then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - x) ^ 2 / (D * (d - c)))
  else 1

/-- Reduced single-fold uncertainty distribution $\Phi_{\tilde{\xi}_{\mathrm{exp}}}(x)$ of
$\mathcal{TRA}(a, b, c, d; \theta_l, \theta_r)$ under the expected-value criterion. -/
noncomputable def reducedTraExpUD (a b c d θl θr x : ℝ) : ℝ :=
  let D := d + c - a - b
  let s := (θl - θr) / 2
  if x ≤ a then 0
  else if x ≤ a + (b - a) / Real.sqrt 2 then
    (x - a) ^ 2 / (D * (b - a)) - s * ((x - a) ^ 2 / (D * (b - a)))
  else if x < b then
    (x - a) ^ 2 / (D * (b - a)) - s * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
  else if x = b then (b - a) / D
  else if x ≤ (b + c) / 2 then (2 * x - a - b) / D - s * ((2 * x - 2 * b) / D)
  else if x < c then (2 * x - a - b) / D - s * ((2 * c - 2 * x) / D)
  else if x = c then (2 * c - a - b) / D
  else if x ≤ d - (d - c) / Real.sqrt 2 then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
  else if x < d then
    1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - x) ^ 2 / (D * (d - c)))
  else 1

/-- Definitional unfolding of `reducedTraOptUD`. -/
theorem reducedTraOptUD_def (a b c d θl θr α x : ℝ) :
    reducedTraOptUD a b c d θl θr α x =
      let D := d + c - a - b
      let s := α * θl - (1 - α) * θr
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / (D * (b - a)) - s * ((x - a) ^ 2 / (D * (b - a)))
      else if x < b then
        (x - a) ^ 2 / (D * (b - a)) - s * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
      else if x = b then (b - a) / D
      else if x ≤ (b + c) / 2 then (2 * x - a - b) / D - s * ((2 * x - 2 * b) / D)
      else if x < c then (2 * x - a - b) / D - s * ((2 * c - 2 * x) / D)
      else if x = c then (2 * c - a - b) / D
      else if x ≤ d - (d - c) / Real.sqrt 2 then
        1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
      else if x < d then
        1 - (d - x) ^ 2 / (D * (d - c)) - s * ((d - x) ^ 2 / (D * (d - c)))
      else 1 := rfl

/-- Definitional unfolding of `reducedTraPesUD`. -/
theorem reducedTraPesUD_def (a b c d θl θr α x : ℝ) :
    reducedTraPesUD a b c d θl θr α x =
      let D := d + c - a - b
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / (D * (b - a)) - ((1 - α) * θl - α * θr) * ((x - a) ^ 2 / (D * (b - a)))
      else if x < b then
        (x - a) ^ 2 / (D * (b - a)) -
          ((1 - α) * θl - α * θr) * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
      else if x = b then (b - a) / D
      else if x ≤ (b + c) / 2 then
        (2 * x - a - b) / D - ((1 - α) * θl - α * θr) * ((2 * x - 2 * b) / D)
      else if x < c then (2 * x - a - b) / D - ((1 - α) * θl - α * θr) * ((2 * c - 2 * x) / D)
      else if x = c then (2 * c - a - b) / D
      else if x ≤ d - (d - c) / Real.sqrt 2 then
        1 - (d - x) ^ 2 / (D * (d - c)) -
          ((1 - α) * θl - α * θr) * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
      else if x < d then
        1 - (d - x) ^ 2 / (D * (d - c)) - ((1 - α) * θl - α * θr) * ((d - x) ^ 2 / (D * (d - c)))
      else 1 := rfl

/-- Definitional unfolding of `reducedTraExpUD`. -/
theorem reducedTraExpUD_def (a b c d θl θr x : ℝ) :
    reducedTraExpUD a b c d θl θr x =
      let D := d + c - a - b
      if x ≤ a then 0
      else if x ≤ a + (b - a) / Real.sqrt 2 then
        (x - a) ^ 2 / (D * (b - a)) - ((θl - θr) / 2) * ((x - a) ^ 2 / (D * (b - a)))
      else if x < b then
        (x - a) ^ 2 / (D * (b - a)) - ((θl - θr) / 2) * ((b - a) / D - (x - a) ^ 2 / (D * (b - a)))
      else if x = b then (b - a) / D
      else if x ≤ (b + c) / 2 then (2 * x - a - b) / D - ((θl - θr) / 2) * ((2 * x - 2 * b) / D)
      else if x < c then (2 * x - a - b) / D - ((θl - θr) / 2) * ((2 * c - 2 * x) / D)
      else if x = c then (2 * c - a - b) / D
      else if x ≤ d - (d - c) / Real.sqrt 2 then
        1 - (d - x) ^ 2 / (D * (d - c)) -
          ((θl - θr) / 2) * ((d - c) / D - (d - x) ^ 2 / (D * (d - c)))
      else if x < d then
        1 - (d - x) ^ 2 / (D * (d - c)) - ((θl - θr) / 2) * ((d - x) ^ 2 / (D * (d - c)))
      else 1 := rfl

/-- Pessimistic-optimistic duality `reducedTraPesUD ... α x = reducedTraOptUD ... (1 - α) x`. -/
theorem reducedTraPesUD_eq_opt_one_sub (a b c d θl θr α x : ℝ) :
    reducedTraPesUD a b c d θl θr α x = reducedTraOptUD a b c d θl θr (1 - α) x := by
  simp only [reducedTraPesUD, reducedTraOptUD, sub_sub_cancel]

/-- Expected-value trapezoidal reduction equals the optimistic reduction at `α = 1 / 2`. -/
theorem reducedTraExpUD_eq_opt_half (a b c d θl θr x : ℝ) :
    reducedTraExpUD a b c d θl θr x = reducedTraOptUD a b c d θl θr (1 / 2) x := by
  have h : (1 / 2 : ℝ) * θl - (1 - 1 / 2) * θr = (θl - θr) / 2 := by ring
  simp only [reducedTraExpUD, reducedTraOptUD, h]

/-- Expected-value trapezoidal reduction equals the pessimistic reduction at `α = 1 / 2`. -/
theorem reducedTraExpUD_eq_pes_half (a b c d θl θr x : ℝ) :
    reducedTraExpUD a b c d θl θr x = reducedTraPesUD a b c d θl θr (1 / 2) x := by
  rw [reducedTraPesUD_eq_opt_one_sub, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    reducedTraExpUD_eq_opt_half]

/-- Exact convex-combination reduction identity for `reducedTraOptUD` across all `x : ℝ`. -/
theorem reducedTraOptUD_eq_comb {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (θl θr α x : ℝ) :
    reducedTraOptUD a b c d θl θr α x =
      α * trapezoidalTwoFoldLower a b c d θl x +
        (1 - α) * trapezoidalTwoFoldUpper a b c d θr x := by
  have hD : 0 < d + c - a - b := by linarith
  rcases mid_left_bounds hab with ⟨_, hm1b⟩; rcases mid_right_bounds hcd with ⟨_, hm3d⟩
  have hm2c : (b + c) / 2 < c := by linarith
  rcases le_or_gt x a with hxa | hax
  · simp [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def, hxa]
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · simp only [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
        not_le.mpr hax, hxb, ↓reduceIte, comb_min_eq]
      have hcomm : (d + c - a - b) * (b - a) = (b - a) * (d + c - a - b) := mul_comm _ _
      split_ifs with hm
      · rw [hcomm, min_eq_left ((min_left_sq_iff hab hD hax.le).mpr hm)]
      · rw [hcomm, min_eq_right (le_of_lt (not_le.mp (mt (min_left_sq_iff hab hD hax.le).mp hm)))]
    · simp [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
        not_le.mpr hab, not_le.mpr hm1b]; ring
    · rcases lt_trichotomy x c with hxc | rfl | hcx
      · simp only [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
          not_le.mpr (hab.trans hbx), not_le.mpr (hm1b.trans hbx), not_lt.mpr hbx.le, hbx.ne', hxc,
          ↓reduceIte, comb_min_eq]
        split_ifs with hm
        · rw [min_eq_left ((min_mid_lin_iff hD).mpr hm)]; ring
        · rw [min_eq_right (le_of_lt (not_le.mp (mt (min_mid_lin_iff hD).mp hm)))]; ring
      · simp [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
          not_le.mpr (hab.trans hbc), not_le.mpr (hm1b.trans hbc), not_lt.mpr hbc.le, hbc.ne',
          not_le.mpr hm2c]; ring
      · rcases lt_or_ge x d with hxd | hdx
        · simp only [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
            not_le.mpr ((hab.trans hbc).trans hcx), not_le.mpr ((hm1b.trans hbc).trans hcx),
            not_lt.mpr (hbc.trans hcx).le, (hbc.trans hcx).ne', not_le.mpr (hm2c.trans hcx),
            not_lt.mpr hcx.le, hcx.ne', hxd, ↓reduceIte, comb_min_eq]
          split_ifs with hm
          · rw [min_eq_left ((min_right_sq_iff hcd hD hxd.le).mpr hm)]
          · rw [min_eq_right (le_of_lt (not_le.mp (mt (min_right_sq_iff hcd hD hxd.le).mp hm)))]
        · simp [reducedTraOptUD, trapezoidalTwoFoldLower_def, trapezoidalTwoFoldUpper_def,
            not_le.mpr (((hab.trans hbc).trans hcd).trans_le hdx),
            not_le.mpr (((hm1b.trans hbc).trans hcd).trans_le hdx),
            not_lt.mpr ((hbc.trans hcd).le.trans hdx), ((hbc.trans hcd).trans_le hdx).ne',
            not_le.mpr ((hm2c.trans hcd).trans_le hdx), not_lt.mpr (hcd.le.trans hdx),
            (hcd.trans_le hdx).ne', not_le.mpr (hm3d.trans_le hdx), not_lt.mpr hdx]

/-- Exact convex-combination reduction identity for `reducedTraPesUD` across all `x : ℝ`. -/
theorem reducedTraPesUD_eq_comb {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (θl θr α x : ℝ) :
    reducedTraPesUD a b c d θl θr α x =
      (1 - α) * trapezoidalTwoFoldLower a b c d θl x +
        α * trapezoidalTwoFoldUpper a b c d θr x := by
  rw [reducedTraPesUD_eq_opt_one_sub, reducedTraOptUD_eq_comb hab hbc hcd, sub_sub_cancel]

/-- Exact midpoint-average reduction identity for `reducedTraExpUD` across all `x : ℝ`. -/
theorem reducedTraExpUD_eq_avg {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (θl θr x : ℝ) :
    reducedTraExpUD a b c d θl θr x =
      (trapezoidalTwoFoldLower a b c d θl x + trapezoidalTwoFoldUpper a b c d θr x) / 2 := by
  rw [reducedTraExpUD_eq_opt_half, reducedTraOptUD_eq_comb hab hbc hcd]; ring

/-- On the canonical secondary realization `traTwoFoldRealization`, `reducedTraOptUD` equals the
`α`-optimistic critical value at every `x : ℝ`. -/
theorem reducedTraOptUD_eq_optimisticVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c d θl θr α : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTraOptUD a b c d θl θr α x =
      optimisticVal Msec (traTwoFoldRealization a b c d θl θr U x) α := by
  rw [reducedTraOptUD_eq_comb hab hbc hcd, traTwoFoldRealization_def,
    optimisticVal_bandRealization hU hdist (trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x).2.1 hα]

/-- On the canonical secondary realization `traTwoFoldRealization`, `reducedTraPesUD` equals the
`α`-pessimistic critical value at every `x : ℝ`. -/
theorem reducedTraPesUD_eq_pessimisticVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ}
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c d θl θr α : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTraPesUD a b c d θl θr α x =
      pessimisticVal Msec (traTwoFoldRealization a b c d θl θr U x) α := by
  rw [reducedTraPesUD_eq_comb hab hbc hcd, traTwoFoldRealization_def,
    pessimisticVal_bandRealization hdist (trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x).2.1 hα]

/-- On the canonical secondary realization `traTwoFoldRealization`, `reducedTraExpUD` equals the
expected value at every `x : ℝ`. -/
theorem reducedTraExpUD_eq_expectedVal_realization {Ω : Type*} [MeasurableSpace Ω]
    {Msec : Set Ω → ℝ} [IsUncertainMeasure Msec] {U : Ω → ℝ} (hU : Measurable U)
    (hdist : uncertaintyDist Msec U = linearUD 0 1) {a b c d θl θr : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) :
    reducedTraExpUD a b c d θl θr x =
      expectedVal Msec (traTwoFoldRealization a b c d θl θr U x) := by
  rw [reducedTraExpUD_eq_avg hab hbc hcd, traTwoFoldRealization_def,
    expectedVal_bandRealization hU hdist (trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x).2.1]

private lemma reducedTraOptUD_Icc_1 {a b c d θl θr α x : ℝ}
    (hx : x ∈ Set.Icc a (a + (b - a) / Real.sqrt 2)) :
    reducedTraOptUD a b c d θl θr α x =
      (1 - (α * θl - (1 - α) * θr)) * ((x - a) ^ 2 / ((d + c - a - b) * (b - a))) := by
  rcases hx with ⟨hax, _⟩; simp only [reducedTraOptUD]; split_ifs with h1
  · rw [le_antisymm h1 hax]; simp
  · ring

private lemma reducedTraOptUD_Icc_2 {a b c d θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hx : x ∈ Set.Icc (a + (b - a) / Real.sqrt 2) b) :
    reducedTraOptUD a b c d θl θr α x =
      -(α * θl - (1 - α) * θr) * ((b - a) / (d + c - a - b)) +
        (1 + (α * θl - (1 - α) * θr)) * ((x - a) ^ 2 / ((d + c - a - b) * (b - a))) := by
  rcases hx with ⟨hmx, hxb⟩; rcases mid_left_bounds hab with ⟨hma, _⟩
  have := sub_ne_zero.mpr hab.ne'; have : d + c - a - b ≠ 0 := by linarith
  simp only [reducedTraOptUD, not_le.mpr (hma.trans_le hmx), ↓reduceIte]
  rcases eq_or_lt_of_le hmx with rfl | h2
  · simp only [le_rfl, ↓reduceIte]
    rw [show a + (b - a) / Real.sqrt 2 - a = (b - a) / Real.sqrt 2 by ring, sq_div_sqrt_two]
    field_simp; ring
  · simp only [not_le.mpr h2, ↓reduceIte]
    rcases lt_or_eq_of_le hxb with h3 | rfl
    · simp only [h3, ↓reduceIte]; ring
    · simp only [lt_irrefl, ↓reduceIte]; field_simp; ring

private lemma reducedTraOptUD_Icc_3 {a b c d θl θr α x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc b ((b + c) / 2)) :
    reducedTraOptUD a b c d θl θr α x =
      ((2 - 2 * (α * θl - (1 - α) * θr)) * x - a -
        (1 - 2 * (α * θl - (1 - α) * θr)) * b) / (d + c - a - b) := by
  rcases hx with ⟨hbx, hxm⟩; rcases mid_left_bounds hab with ⟨_, hmb⟩
  simp only [reducedTraOptUD, not_le.mpr (hab.trans_le hbx), not_le.mpr (hmb.trans_le hbx),
    not_lt.mpr hbx, hxm, ↓reduceIte]; split_ifs with h4
  · rw [h4]; ring
  · ring

private lemma reducedTraOptUD_Icc_4 {a b c d θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x ∈ Set.Icc ((b + c) / 2) c) :
    reducedTraOptUD a b c d θl θr α x =
      ((2 + 2 * (α * θl - (1 - α) * θr)) * x - a - b -
        2 * (α * θl - (1 - α) * θr) * c) / (d + c - a - b) := by
  rcases hx with ⟨hmx, hxc⟩; rcases mid_left_bounds hab with ⟨_, hmb⟩
  have hbm : b < (b + c) / 2 := by linarith
  simp only [reducedTraOptUD, not_le.mpr ((hab.trans hbm).trans_le hmx),
    not_le.mpr ((hmb.trans hbm).trans_le hmx), not_lt.mpr (hbm.le.trans hmx),
    (hbm.trans_le hmx).ne', ↓reduceIte]
  rcases eq_or_lt_of_le hmx with rfl | h5
  · simp only [le_rfl, ↓reduceIte]; ring
  · simp only [not_le.mpr h5, ↓reduceIte]
    rcases lt_or_eq_of_le hxc with h6 | rfl
    · simp only [h6, ↓reduceIte]; ring
    · simp only [lt_irrefl, ↓reduceIte]; ring

private lemma reducedTraOptUD_Icc_5 {a b c d θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hx : x ∈ Set.Icc c (d - (d - c) / Real.sqrt 2)) :
    reducedTraOptUD a b c d θl θr α x =
      (1 - (α * θl - (1 - α) * θr) * ((d - c) / (d + c - a - b))) -
        (1 - (α * θl - (1 - α) * θr)) * ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) := by
  rcases hx with ⟨hcx, hxm⟩; rcases mid_left_bounds hab with ⟨_, hmb⟩
  have hm2c : (b + c) / 2 < c := by linarith
  have := sub_ne_zero.mpr hcd.ne'; have : d + c - a - b ≠ 0 := by linarith
  simp only [reducedTraOptUD, not_le.mpr ((hab.trans hbc).trans_le hcx),
    not_le.mpr ((hmb.trans hbc).trans_le hcx), not_lt.mpr (hbc.le.trans hcx),
    (hbc.trans_le hcx).ne', not_le.mpr (hm2c.trans_le hcx), not_lt.mpr hcx, hxm, ↓reduceIte]
  split_ifs with h7
  · rw [h7]; field_simp; ring
  · ring

private lemma reducedTraOptUD_Icc_6 {a b c d θl θr α x : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hx : x ∈ Set.Icc (d - (d - c) / Real.sqrt 2) d) :
    reducedTraOptUD a b c d θl θr α x =
      1 - (1 + (α * θl - (1 - α) * θr)) * ((d - x) ^ 2 / ((d + c - a - b) * (d - c))) := by
  rcases hx with ⟨hmx, hxd⟩
  rcases mid_left_bounds hab with ⟨_, hmb⟩; rcases mid_right_bounds hcd with ⟨hm3c, _⟩
  have hm2c : (b + c) / 2 < c := by linarith
  have := sub_ne_zero.mpr hcd.ne'; have : d + c - a - b ≠ 0 := by linarith
  simp only [reducedTraOptUD, not_le.mpr (((hab.trans hbc).trans hm3c).trans_le hmx),
    not_le.mpr (((hmb.trans hbc).trans hm3c).trans_le hmx),
    not_lt.mpr ((hbc.trans hm3c).le.trans hmx), ((hbc.trans hm3c).trans_le hmx).ne',
    not_le.mpr ((hm2c.trans hm3c).trans_le hmx), not_lt.mpr (hm3c.le.trans hmx),
    (hm3c.trans_le hmx).ne', ↓reduceIte]
  rcases eq_or_lt_of_le hmx with rfl | h8
  · simp only [le_rfl, ↓reduceIte]
    rw [show d - (d - (d - c) / Real.sqrt 2) = (d - c) / Real.sqrt 2 by ring, sq_div_sqrt_two]
    field_simp; ring
  · simp only [not_le.mpr h8, ↓reduceIte]
    rcases lt_or_eq_of_le hxd with h9 | rfl
    · simp only [h9, ↓reduceIte]; ring
    · simp

/-- Left tail evaluation of `reducedTraOptUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTraOptUD_of_le_left {a b c d θl θr α x : ℝ} (hx : x ≤ a) :
    reducedTraOptUD a b c d θl θr α x = 0 := by simp [reducedTraOptUD, hx]

/-- Right tail evaluation of `reducedTraOptUD` for `d ≤ x` when `a < b < c < d`. -/
@[simp, grind =] theorem reducedTraOptUD_of_ge_right {a b c d θl θr α x : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hx : d ≤ x) : reducedTraOptUD a b c d θl θr α x = 1 := by
  rcases mid_left_bounds hab with ⟨_, hmb⟩; rcases mid_right_bounds hcd with ⟨_, hm3d⟩
  have hm2c : (b + c) / 2 < c := by linarith
  simp [reducedTraOptUD, not_le.mpr (((hab.trans hbc).trans hcd).trans_le hx),
    not_le.mpr (((hmb.trans hbc).trans hcd).trans_le hx),
    not_lt.mpr ((hbc.trans hcd).le.trans hx), ((hbc.trans hcd).trans_le hx).ne',
    not_le.mpr ((hm2c.trans hcd).trans_le hx), not_lt.mpr (hcd.le.trans hx),
    (hcd.trans_le hx).ne', not_le.mpr (hm3d.trans_le hx), not_lt.mpr hx]

/-- Strict monotonicity of `reducedTraOptUD` on `[a, d]` for `a < b < c < d`, `θl, θr ∈ [0, 1]`,
and `α ∈ (0, 1)`. -/
theorem strictMonoOn_Icc_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (reducedTraOptUD a b c d θl θr α) (Set.Icc a d) := by
  have habs := abs_lt.mp (abs_comb_lt_one hθl hθr hα)
  have hm1 := mid_left_bounds hab; have hm3 := mid_right_bounds hcd
  have hD : 0 < d + c - a - b := by linarith
  have hd1 : 0 < (d + c - a - b) * (b - a) := mul_pos hD (sub_pos.mpr hab)
  have hd3 : 0 < (d + c - a - b) * (d - c) := mul_pos hD (sub_pos.mpr hcd)
  refine strictMonoOn_glue (hab.trans hbc).le hcd.le
    (strictMonoOn_glue hab.le hbc.le
      (strictMonoOn_glue hm1.1.le hm1.2.le ?_ ?_)
      (strictMonoOn_glue (by linarith : b ≤ (b + c) / 2) (by linarith : (b + c) / 2 ≤ c) ?_ ?_))
    (strictMonoOn_glue hm3.1.le hm3.2.le ?_ ?_)
  · refine ((strictMonoOn_sq_shift
      (k := (1 - (α * θl - (1 - α) * θr)) / ((d + c - a - b) * (b - a)))
      (c0 := 0) (div_pos (by linarith) hd1)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.1).congr fun x hx => ?_
    rw [reducedTraOptUD_Icc_1 hx]; ring
  · refine ((strictMonoOn_sq_shift
      (k := (1 + (α * θl - (1 - α) * θr)) / ((d + c - a - b) * (b - a)))
      (c0 := -(α * θl - (1 - α) * θr) * ((b - a) / (d + c - a - b)))
      (div_pos (by linarith) hd1)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hm1.1.le.trans hx.1).congr fun x hx => ?_
    rw [reducedTraOptUD_Icc_2 hab hbc hcd hx]; ring
  · intro x hx y hy hxy
    rw [reducedTraOptUD_Icc_3 hab hx, reducedTraOptUD_Icc_3 hab hy]
    exact div_lt_div_of_pos_right (by nlinarith) hD
  · intro x hx y hy hxy
    rw [reducedTraOptUD_Icc_4 hab hbc hx, reducedTraOptUD_Icc_4 hab hbc hy]
    exact div_lt_div_of_pos_right (by nlinarith) hD
  · refine ((strictMonoOn_neg_sq_shift
      (k := (1 - (α * θl - (1 - α) * θr)) / ((d + c - a - b) * (d - c)))
      (c0 := 1 - (α * θl - (1 - α) * θr) * ((d - c) / (d + c - a - b)))
      (div_pos (by linarith) hd3)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.2.trans hm3.2.le).congr fun x hx => ?_
    rw [reducedTraOptUD_Icc_5 hab hbc hcd hx]; ring
  · refine ((strictMonoOn_neg_sq_shift
      (k := (1 + (α * θl - (1 - α) * θr)) / ((d + c - a - b) * (d - c)))
      (c0 := 1) (div_pos (by linarith) hd3)).mono
      fun _ (hx : _ ∈ Set.Icc _ _) => hx.2).congr fun x hx => ?_
    rw [reducedTraOptUD_Icc_6 hab hbc hcd hx]; ring

/-- Continuity of `reducedTraOptUD` when `a < b < c < d`. -/
theorem continuous_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : Continuous (reducedTraOptUD a b c d θl θr α) := by
  have hm1 := mid_left_bounds hab; have hm3 := mid_right_bounds hcd
  exact clamped_continuous ((hab.trans hbc).trans hcd).le
    (continuousOn_glue (hab.trans hbc).le hcd.le
      (continuousOn_glue hab.le hbc.le
        (continuousOn_glue hm1.1.le hm1.2.le
          ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => reducedTraOptUD_Icc_1 hx)
          ((Continuous.continuousOn (by fun_prop)).congr
            fun _ hx => reducedTraOptUD_Icc_2 hab hbc hcd hx))
        (continuousOn_glue (by linarith : b ≤ (b + c) / 2) (by linarith : (b + c) / 2 ≤ c)
          ((Continuous.continuousOn (by fun_prop)).congr fun _ hx => reducedTraOptUD_Icc_3 hab hx)
          ((Continuous.continuousOn (by fun_prop)).congr
            fun _ hx => reducedTraOptUD_Icc_4 hab hbc hx)))
      (continuousOn_glue hm3.1.le hm3.2.le
        ((Continuous.continuousOn (by fun_prop)).congr
          fun _ hx => reducedTraOptUD_Icc_5 hab hbc hcd hx)
        ((Continuous.continuousOn (by fun_prop)).congr
          fun _ hx => reducedTraOptUD_Icc_6 hab hbc hcd hx)))
    (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)

/-- Monotonicity of `reducedTraOptUD` for `a < b < c < d`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem monotone_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : Monotone (reducedTraOptUD a b c d θl θr α) :=
  clamped_monotone ((hab.trans hbc).trans hcd).le
    (strictMonoOn_Icc_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_of_le_left le_rfl) (reducedTraOptUD_of_ge_right hab hbc hcd le_rfl)
    (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)

/-- Range bound `reducedTraOptUD ... x ∈ [0, 1]`. -/
theorem reducedTraOptUD_mem_Icc {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTraOptUD a b c d θl θr α x ∈ Set.Icc (0 : ℝ) 1 :=
  clamped_mem_Icc (monotone_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_of_le_left le_rfl) (reducedTraOptUD_of_ge_right hab hbc hcd le_rfl)
    (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx) x

/-- Open support `{x | 0 < reducedTraOptUD ... x ∧ reducedTraOptUD ... x < 1} = (a, d)`. -/
theorem reducedTraOptUD_open_support {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x | 0 < reducedTraOptUD a b c d θl θr α x ∧ reducedTraOptUD a b c d θl θr α x < 1} =
      Set.Ioo a d :=
  clamped_open_support ((hab.trans hbc).trans hcd)
    (strictMonoOn_Icc_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_of_le_left le_rfl) (reducedTraOptUD_of_ge_right hab hbc hcd le_rfl)
    (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)

/-- Strict monotonicity of `reducedTraOptUD` on its open support. -/
theorem strictMonoOn_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (reducedTraOptUD a b c d θl θr α)
      {x | 0 < reducedTraOptUD a b c d θl θr α x ∧ reducedTraOptUD a b c d θl θr α x < 1} := by
  rw [reducedTraOptUD_open_support hab hbc hcd hθl hθr hα]
  exact (strictMonoOn_Icc_reducedTraOptUD hab hbc hcd hθl hθr hα).mono Set.Ioo_subset_Icc_self

/-- Left limit of `reducedTraOptUD` at `-∞`. -/
theorem tendsto_reducedTraOptUD_atBot (a b c d θl θr α : ℝ) :
    Filter.Tendsto (reducedTraOptUD a b c d θl θr α) Filter.atBot (nhds 0) :=
  clamped_tendsto_atBot fun _ hx => reducedTraOptUD_of_le_left hx

/-- Right limit of `reducedTraOptUD` at `+∞` when `a < b < c < d`. -/
theorem tendsto_reducedTraOptUD_atTop {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : Filter.Tendsto (reducedTraOptUD a b c d θl θr α) Filter.atTop (nhds 1) :=
  clamped_tendsto_atTop fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx

/-- Regularity of `reducedTraOptUD` when `a < b < c < d`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem isRegularUD_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsRegularUD (reducedTraOptUD a b c d θl θr α) :=
  ⟨continuous_reducedTraOptUD hab hbc hcd, strictMonoOn_reducedTraOptUD hab hbc hcd hθl hθr hα,
    tendsto_reducedTraOptUD_atBot a b c d θl θr α, tendsto_reducedTraOptUD_atTop hab hbc hcd⟩

/-- Realizability of `reducedTraOptUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsUncertaintyDist (reducedTraOptUD a b c d θl θr α) :=
  (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα).isUncertaintyDist
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα)

/-- Regularity of `reducedTraPesUD` when `a < b < c < d`, `θl, θr ∈ [0, 1]`, and `α ∈ (0, 1)`. -/
theorem isRegularUD_reducedTraPesUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsRegularUD (reducedTraPesUD a b c d θl θr α) := by
  simpa only [funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α)] using
    isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Regularity of `reducedTraExpUD` when `a < b < c < d` and `θl, θr ∈ [0, 1]`. -/
theorem isRegularUD_reducedTraExpUD {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    IsRegularUD (reducedTraExpUD a b c d θl θr) := by
  simpa only [funext (reducedTraExpUD_eq_opt_half a b c d θl θr)] using
    isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- Realizability of `reducedTraExpUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTraExpUD {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    IsUncertaintyDist (reducedTraExpUD a b c d θl θr) := by
  simpa only [funext (reducedTraExpUD_eq_opt_half a b c d θl θr)] using
    isUncertaintyDist_reducedTraOptUD hab hbc hcd hθl hθr (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- Antitonicity of `reducedTraOptUD` with respect to the confidence parameter `α`. -/
theorem antitone_reducedTraOptUD_alpha {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Antitone (fun α => reducedTraOptUD a b c d θl θr α x) := fun _ _ hle => by
  dsimp only; rw [reducedTraOptUD_eq_comb hab hbc hcd, reducedTraOptUD_eq_comb hab hbc hcd]
  nlinarith [(trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x).2.1]

/-- Monotonicity of `reducedTraPesUD` with respect to the confidence parameter `α`. -/
theorem monotone_reducedTraPesUD_alpha {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Monotone (fun α => reducedTraPesUD a b c d θl θr α x) := fun _ _ hle => by
  dsimp only; rw [reducedTraPesUD_eq_comb hab hbc hcd, reducedTraPesUD_eq_comb hab hbc hcd]
  nlinarith [(trapezoidalTwoFold_bounds hab hbc hcd hθl hθr x).2.1]

/-- Explicit 6-branch quantile inverse $\Phi_{\tilde{\xi}_{\sup}}^{-1}(\gamma; \alpha)$ for
`reducedTraOptUD`. -/
noncomputable def reducedTraOptInv (a b c d θl θr α γ : ℝ) : ℝ :=
  let D := d + c - a - b
  let s := α * θl - (1 - α) * θr
  if γ ≤ (1 - s) * (b - a) / (2 * D) then a + Real.sqrt (γ * D * (b - a) / (1 - s))
  else if γ ≤ (b - a) / D then a + Real.sqrt (((γ + s * (b - a) / D) * D * (b - a)) / (1 + s))
  else if γ ≤ (c - a - s * (c - b)) / D then (a + b + γ * D - 2 * s * b) / (2 * (1 - s))
  else if γ ≤ (2 * c - a - b) / D then (a + b + γ * D + 2 * s * c) / (2 * (1 + s))
  else if γ ≤ 1 - (1 + s) * (d - c) / (2 * D) then
    d - Real.sqrt (((1 - γ - s * (d - c) / D) * D * (d - c)) / (1 - s))
  else d - Real.sqrt ((1 - γ) * D * (d - c) / (1 + s))

/-- Explicit 6-branch quantile inverse $\Phi_{\tilde{\xi}_{\mathrm{exp}}}^{-1}(\gamma)$ for
`reducedTraExpUD`. -/
noncomputable def reducedTraExpInv (a b c d θl θr γ : ℝ) : ℝ :=
  reducedTraOptInv a b c d θl θr (1 / 2) γ

/-- Definitional unfolding of `reducedTraOptInv`. -/
theorem reducedTraOptInv_def (a b c d θl θr α γ : ℝ) :
    reducedTraOptInv a b c d θl θr α γ =
      let D := d + c - a - b
      let s := α * θl - (1 - α) * θr
      if γ ≤ (1 - s) * (b - a) / (2 * D) then a + Real.sqrt (γ * D * (b - a) / (1 - s))
      else if γ ≤ (b - a) / D then a + Real.sqrt (((γ + s * (b - a) / D) * D * (b - a)) / (1 + s))
      else if γ ≤ (c - a - s * (c - b)) / D then (a + b + γ * D - 2 * s * b) / (2 * (1 - s))
      else if γ ≤ (2 * c - a - b) / D then (a + b + γ * D + 2 * s * c) / (2 * (1 + s))
      else if γ ≤ 1 - (1 + s) * (d - c) / (2 * D) then
        d - Real.sqrt (((1 - γ - s * (d - c) / D) * D * (d - c)) / (1 - s))
      else d - Real.sqrt ((1 - γ) * D * (d - c) / (1 + s)) := rfl

/-- Definitional unfolding of `reducedTraExpInv`. -/
theorem reducedTraExpInv_def (a b c d θl θr γ : ℝ) :
    reducedTraExpInv a b c d θl θr γ = reducedTraOptInv a b c d θl θr (1 / 2) γ := rfl

/-- Right-inverse identity `reducedTraOptUD a b c d θl θr α (reducedTraOptInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTraOptUD_reducedTraOptInv {a b c d θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTraOptUD a b c d θl θr α (reducedTraOptInv a b c d θl θr α γ) = γ := by
  rcases abs_lt.mp (abs_comb_lt_one hθl hθr hα) with ⟨hs_gt, hs_lt⟩
  set D := d + c - a - b; set s := α * θl - (1 - α) * θr
  have hs1 : 0 < 1 - s := by linarith
  have hs2 : 0 < 1 + s := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab; have hdc : 0 < d - c := sub_pos.mpr hcd
  have hD : 0 < D := by dsimp only [D]; linarith
  rcases hγ with ⟨hγ0, hγ1⟩
  dsimp only [reducedTraOptInv]
  change reducedTraOptUD a b c d θl θr α (
    if γ ≤ (1 - s) * (b - a) / (2 * D) then a + Real.sqrt (γ * D * (b - a) / (1 - s))
    else if γ ≤ (b - a) / D then a + Real.sqrt (((γ + s * (b - a) / D) * D * (b - a)) / (1 + s))
    else if γ ≤ (c - a - s * (c - b)) / D then (a + b + γ * D - 2 * s * b) / (2 * (1 - s))
    else if γ ≤ (2 * c - a - b) / D then (a + b + γ * D + 2 * s * c) / (2 * (1 + s))
    else if γ ≤ 1 - (1 + s) * (d - c) / (2 * D) then
      d - Real.sqrt (((1 - γ - s * (d - c) / D) * D * (d - c)) / (1 - s))
    else d - Real.sqrt ((1 - γ) * D * (d - c) / (1 + s))) = γ
  split_ifs with h1 h2 h3 h4 h5
  · set q := γ * D * (b - a) / (1 - s)
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg hγ0.le hD.le) hba.le) hs1.le
    have hq_le : q ≤ ((b - a) / Real.sqrt 2) ^ 2 := by
      rw [sq_div_sqrt_two, div_le_div_iff₀ hs1 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * D)).mp h1]
    rw [reducedTraOptUD_Icc_1 ⟨by linarith [Real.sqrt_nonneg q],
      by linarith [sqrt_le_of_sq (div_nonneg hba.le sqrt_two_pos.le) hq_le]⟩]
    change (1 - s) * ((a + Real.sqrt q - a) ^ 2 / (D * (b - a))) = γ
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hD.ne'; have := hs1.ne'; field_simp
  · push Not at h1
    set q := ((γ + s * (b - a) / D) * D * (b - a)) / (1 + s)
    have hid : (s * (b - a) / D) * D * (b - a) = s * (b - a) ^ 2 := by have := hD.ne'; field_simp
    have hq_gt : ((b - a) / Real.sqrt 2) ^ 2 < q := by
      rw [sq_div_sqrt_two, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs2]
      nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * D)).mp h1]
    have hq0 : 0 ≤ q := (sq_nonneg _).trans hq_gt.le
    have hq_le : q ≤ (b - a) ^ 2 := by rw [div_le_iff₀ hs2]; nlinarith [(le_div_iff₀ hD).mp h2]
    have hlo : (b - a) / Real.sqrt 2 ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (div_nonneg hba.le sqrt_two_pos.le)]; exact Real.sqrt_le_sqrt hq_gt.le
    rw [reducedTraOptUD_Icc_2 hab hbc hcd ⟨by linarith, by linarith [sqrt_le_of_sq hba.le hq_le]⟩]
    change -s * ((b - a) / D) + (1 + s) * ((a + Real.sqrt q - a) ^ 2 / (D * (b - a))) = γ
    rw [show a + Real.sqrt q - a = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hba.ne'; have := hD.ne'; have := hs2.ne'; field_simp; ring
  · push Not at h2
    have h2' : b - a < γ * D := (div_lt_iff₀ hD).mp h2
    have h3' : γ * D ≤ c - a - s * (c - b) := (le_div_iff₀ hD).mp h3
    rw [reducedTraOptUD_Icc_3 hab ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)⟩]
    change ((2 - 2 * s) * ((a + b + γ * D - 2 * s * b) / (2 * (1 - s))) - a - (1 - 2 * s) * b) /
      D = γ
    have := hD.ne'; have := hs1.ne'; field_simp; ring
  · push Not at h3
    have h3' : c - a - s * (c - b) < γ * D := (div_lt_iff₀ hD).mp h3
    have h4' : γ * D ≤ 2 * c - a - b := (le_div_iff₀ hD).mp h4
    rw [reducedTraOptUD_Icc_4 hab hbc
      ⟨(div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)).mpr (by linarith),
       (div_le_iff₀ (by positivity)).mpr (by linarith)⟩]
    change ((2 + 2 * s) * ((a + b + γ * D + 2 * s * c) / (2 * (1 + s))) - a - b - 2 * s * c) /
      D = γ
    have := hD.ne'; have := hs2.ne'; field_simp; ring
  · push Not at h4
    set q := ((1 - γ - s * (d - c) / D) * D * (d - c)) / (1 - s)
    have hid : (s * (d - c) / D) * D * (d - c) = s * (d - c) ^ 2 := by have := hD.ne'; field_simp
    have h5' : (1 + s) * (d - c) ≤ (1 - γ) * (2 * D) :=
      (div_le_iff₀ (by positivity)).mp (by linarith)
    have hq_ge : ((d - c) / Real.sqrt 2) ^ 2 ≤ q := by
      rw [sq_div_sqrt_two, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs1]; nlinarith
    have hq0 : 0 ≤ q := (sq_nonneg _).trans hq_ge
    have hq_le : q ≤ (d - c) ^ 2 := by
      rw [div_le_iff₀ hs1]
      have h4' : 2 * c - a - b < γ * D := (div_lt_iff₀ hD).mp h4
      have hDc : D - (2 * c - a - b) = d - c := by dsimp only [D]; ring
      nlinarith
    have hlo : (d - c) / Real.sqrt 2 ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (div_nonneg hdc.le sqrt_two_pos.le)]; exact Real.sqrt_le_sqrt hq_ge
    rw [reducedTraOptUD_Icc_5 hab hbc hcd ⟨by linarith [sqrt_le_of_sq hdc.le hq_le], by linarith⟩]
    change (1 - s * ((d - c) / D)) - (1 - s) * ((d - (d - Real.sqrt q)) ^ 2 / (D * (d - c))) = γ
    rw [show d - (d - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hdc.ne'; have := hD.ne'; have := hs1.ne'; field_simp; ring
  · push Not at h5
    set q := (1 - γ) * D * (d - c) / (1 + s)
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg (by linarith) hD.le) hdc.le) hs2.le
    have hq_lt : q < ((d - c) / Real.sqrt 2) ^ 2 := by
      rw [sq_div_sqrt_two, div_lt_div_iff₀ hs2 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < 2 * D)).mp (by linarith :
        1 - γ < (1 + s) * (d - c) / (2 * D))]
    rw [reducedTraOptUD_Icc_6 hab hbc hcd
      ⟨by linarith [sqrt_le_of_sq (div_nonneg hdc.le sqrt_two_pos.le) hq_lt.le],
       by linarith [Real.sqrt_nonneg q]⟩]
    change 1 - (1 + s) * ((d - (d - Real.sqrt q)) ^ 2 / (D * (d - c))) = γ
    rw [show d - (d - Real.sqrt q) = Real.sqrt q by ring, Real.sq_sqrt hq0]; dsimp only [q]
    have := hdc.ne'; have := hD.ne'; have := hs2.ne'; field_simp; ring

/-- Right-inverse identity `reducedTraExpUD a b c d θl θr (reducedTraExpInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTraExpUD_reducedTraExpInv {a b c d θl θr γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTraExpUD a b c d θl θr (reducedTraExpInv a b c d θl θr γ) = γ := by
  rw [reducedTraExpUD_eq_opt_half, reducedTraExpInv]
  exact reducedTraOptUD_reducedTraOptInv hab hbc hcd hθl hθr (by norm_num) hγ

/-- Identification of `invUD (reducedTraOptUD ...)` with `reducedTraOptInv` on `(0, 1)`. -/
theorem invUD_reducedTraOptUD {a b c d θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTraOptUD a b c d θl θr α) γ = reducedTraOptInv a b c d θl θr α γ :=
  ((isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα).invUD_eq_iff
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα) hγ).mpr
    (reducedTraOptUD_reducedTraOptInv hab hbc hcd hθl hθr hα hγ)

/-- Identification of `invUD (reducedTraExpUD ...)` with `reducedTraExpInv` on `(0, 1)`. -/
theorem invUD_reducedTraExpUD {a b c d θl θr γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTraExpUD a b c d θl θr) γ = reducedTraExpInv a b c d θl θr γ := by
  rw [show reducedTraExpUD a b c d θl θr = reducedTraOptUD a b c d θl θr (1 / 2) from
      funext (reducedTraExpUD_eq_opt_half a b c d θl θr), reducedTraExpInv]
  exact invUD_reducedTraOptUD hab hbc hcd hθl hθr (by norm_num) hγ

end Papers.arxiv_2302_01710
