module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Sewell, "Methods of self-assessment
   of confidence for secondary school maths students, and the benefits or otherwise of using
   such methods", arXiv:2309.15822 (v1), https://arxiv.org/abs/2309.15822. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_15822.BayesianModel
public import Papers.arxiv_2309_15822.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Formal Counterexamples and Repairs for Compiled Discrepancies in `arXiv:2309.15822v1`

Formalizes the three mathematical discrepancies identified in
`ms.tex` together with their sharp repaired statements and
witnesses:

1. **Erratum 1 (`ms.tex:278-282`, `ms.tex:310-314`)**: The summary characterizations of solutions
   to Questions 2 and 3 require strict positivity $m(x) > 0$ and $f'(p) > 0$ everywhere on
   $(0, 1)$, whereas nonnegativity with isolated zeros (dense positivity) suffices. We exhibit
   explicit $C^1$ counterexamples $m(x) = (x - 1/2)^2$ (with $f(x) = x^2/2 - x + \frac{1}{4}\log x$)
   for Question 2 and $f(x) = (x - 1/2)^3 / 3 + 1$ for Question 3 satisfying both
   `SatisfiesConditionC1` and `SatisfiesConditionC2` despite vanishing at $x = 1/2$.
2. **Erratum 2 (`ms.tex:301-303`)**: In Question 3, boundedness of $g$ from above does not
   imply that $f + C > g$ on $(0, 1)$ for a sufficiently large constant $C$. With
   $f(p) = \log p$ and $g(p) = \log(1 - p)$, we have $f, g \in C^1((0, 1))$,
   $g'(p) = -\frac{p}{1 - p} f'(p)$, $f'(p) > 0$, and $g(p) < 0$ on $(0, 1)$, yet
   $\lim_{p \to 0^+} (f(p) + C - g(p)) = -\infty$ for every $C \in \mathbb{R}$.
3. **Erratum 3 (`ms.tex:575-576`, `ms.tex:583`)**: The prior on the mixture component count
   $K \in \{1, 2, \dots\}$ is written with a negative exponent as
   $P(K \mid \lambda) = \lambda^{-(K - 1)} / (1 - \lambda)$ for $\lambda \in (0, 1)$, whose terms
   grow as $\lambda^{-(K - 1)} \to \infty$ and are not summable for any $\lambda \in (0, 1)$
   (in particular at $\lambda = 1/2$). The intended geometric distribution is
   $(1 - \lambda) \lambda^{K - 1}$ (`geometricComponentCountPMF`), which sums to $1$.

All results are proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2309_15822.erratum1SymWeight`,
  `Papers.arxiv_2309_15822.erratum1SymScore`,
  `Papers.arxiv_2309_15822.erratum1SymWeight_half_eq_zero`,
  `Papers.arxiv_2309_15822.not_isValidSymWeight_erratum1SymWeight`,
  `Papers.arxiv_2309_15822.erratum1SymWeight_isSharp`,
  `Papers.arxiv_2309_15822.erratum1SymScore_contDiffOn`,
  `Papers.arxiv_2309_15822.erratum1SymScore_satisfies_C1`,
  `Papers.arxiv_2309_15822.erratum1SymScore_satisfies_C2`,
  `Papers.arxiv_2309_15822.not_exists_isValidSymWeight_erratum1SymScore`: symmetric
  counterexample to `ms.tex:278-282`.
* `Papers.arxiv_2309_15822.erratum1AsymF`,
  `Papers.arxiv_2309_15822.erratum1AsymG`,
  `Papers.arxiv_2309_15822.erratum1AsymF_contDiffOn`,
  `Papers.arxiv_2309_15822.erratum1AsymG_contDiffOn`,
  `Papers.arxiv_2309_15822.erratum1AsymG_deriv`,
  `Papers.arxiv_2309_15822.deriv_erratum1AsymF_half`,
  `Papers.arxiv_2309_15822.not_all_pos_deriv_erratum1AsymF`,
  `Papers.arxiv_2309_15822.erratum1Asym_satisfies_C1`,
  `Papers.arxiv_2309_15822.erratum1Asym_satisfies_C2`: asymmetric counterexample to
  `ms.tex:310-314`.
* `Papers.arxiv_2309_15822.erratum2AsymF`,
  `Papers.arxiv_2309_15822.erratum2AsymG`,
  `Papers.arxiv_2309_15822.erratum2AsymF_contDiffOn`,
  `Papers.arxiv_2309_15822.erratum2AsymG_contDiffOn`,
  `Papers.arxiv_2309_15822.bddAbove_erratum2AsymG_image`,
  `Papers.arxiv_2309_15822.not_exists_const_shift_erratum2`: counterexample to `ms.tex:301-303`.
* `Papers.arxiv_2309_15822.literalPriorTerm`,
  `Papers.arxiv_2309_15822.not_summable_literalPriorTerm`,
  `Papers.arxiv_2309_15822.not_summable_literalPriorTerm_half`: non-summability of the literal
  formula in `ms.tex:575-576`, `ms.tex:583`.

## Source correspondence
* `ms.tex`: Section 2.3 (`ms.tex:278-282`), Section 2.4
  (`ms.tex:301-303`, `ms.tex:310-314`), Section 3.2 (`ms.tex:575-576`, `ms.tex:583`).
-/

@[expose] public section

namespace Papers.arxiv_2309_15822

open scoped Topology
open Filter MeasureTheory Set

/-! ### Shared Calculus Helpers for Single-Zero Derivative Sign Conditions -/

private lemma hasDerivAt_one_sub (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  have h : (fun t : ℝ ↦ 1 - t) = (fun _ : ℝ ↦ (1 : ℝ)) - id := rfl
  rw [h]
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
  ring

private lemma exists_mid_ne_half {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Ioo x y, c ≠ 1 / 2 := by
  by_cases h : (x + y) / 2 = 1 / 2
  · refine ⟨(2 * x + y) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, h⟩

private lemma strictMonoOn_of_deriv_nonneg_single_zero {φ : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hdiff : DifferentiableOn ℝ φ S)
    (hnonneg : ∀ x ∈ interior S, 0 ≤ deriv φ x)
    (hpos : ∀ x ∈ interior S, x ≠ 1 / 2 → 0 < deriv φ x) :
    StrictMonoOn φ S := by
  have hmono_weak : MonotoneOn φ S :=
    monotoneOn_of_deriv_nonneg hS hdiff.continuousOn (hdiff.mono interior_subset) hnonneg
  intro x hx y hy hxy
  obtain ⟨c, hc_mem, hc_ne⟩ := exists_mid_ne_half hxy
  have hIoo_sub : Ioo x y ⊆ interior S :=
    isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (hS.ordConnected.out hx hy))
  have hc_int : c ∈ interior S := hIoo_sub hc_mem
  have hderiv : HasDerivAt φ (deriv φ c) c :=
    (hdiff.differentiableAt (mem_interior_iff_mem_nhds.mp hc_int)).hasDerivAt
  have hsl : Tendsto (slope φ c) (𝓝[≠] c) (𝓝 (deriv φ c)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ t in 𝓝[≠] c, 0 < slope φ c t :=
    hsl.eventually (Ioi_mem_nhds (hpos c hc_int hc_ne))
  have hev_gt : ∀ᶠ t in 𝓝[>] c, 0 < slope φ c t :=
    hev.filter_mono (nhdsGT_le_nhdsNE c)
  obtain ⟨t, ht_pos, ht_mem⟩ := (hev_gt.and (Ioo_mem_nhdsGT hc_mem.2)).exists
  have hct : φ c < φ t := by
    rw [slope_def_field] at ht_pos
    have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr ht_mem.1)).mp ht_pos
    linarith
  have hc_S : c ∈ S := interior_subset hc_int
  have ht_S : t ∈ S := interior_subset (hIoo_sub ⟨hc_mem.1.trans ht_mem.1, ht_mem.2⟩)
  have hxc : φ x ≤ φ c := hmono_weak hx hc_S hc_mem.1.le
  have hty : φ t ≤ φ y := hmono_weak ht_S hy ht_mem.2.le
  linarith

private lemma strictAntiOn_of_deriv_nonpos_single_zero {φ : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hdiff : DifferentiableOn ℝ φ S)
    (hnonpos : ∀ x ∈ interior S, deriv φ x ≤ 0)
    (hneg : ∀ x ∈ interior S, x ≠ 1 / 2 → deriv φ x < 0) :
    StrictAntiOn φ S := by
  have hanti_weak : AntitoneOn φ S :=
    antitoneOn_of_deriv_nonpos hS hdiff.continuousOn (hdiff.mono interior_subset) hnonpos
  intro x hx y hy hxy
  obtain ⟨c, hc_mem, hc_ne⟩ := exists_mid_ne_half hxy
  have hIoo_sub : Ioo x y ⊆ interior S :=
    isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (hS.ordConnected.out hx hy))
  have hc_int : c ∈ interior S := hIoo_sub hc_mem
  have hderiv : HasDerivAt φ (deriv φ c) c :=
    (hdiff.differentiableAt (mem_interior_iff_mem_nhds.mp hc_int)).hasDerivAt
  have hsl : Tendsto (slope φ c) (𝓝[≠] c) (𝓝 (deriv φ c)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ t in 𝓝[≠] c, slope φ c t < 0 :=
    hsl.eventually (Iio_mem_nhds (hneg c hc_int hc_ne))
  have hev_gt : ∀ᶠ t in 𝓝[>] c, slope φ c t < 0 :=
    hev.filter_mono (nhdsGT_le_nhdsNE c)
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev_gt.and (Ioo_mem_nhdsGT hc_mem.2)).exists
  have hct : φ t < φ c := by
    have hmul := mul_neg_of_neg_of_pos ht_neg (sub_pos.mpr ht_mem.1)
    rw [slope_def_field, div_mul_cancel₀ _ (sub_pos.mpr ht_mem.1).ne'] at hmul
    linarith
  have hc_S : c ∈ S := interior_subset hc_int
  have ht_S : t ∈ S := interior_subset (hIoo_sub ⟨hc_mem.1.trans ht_mem.1, ht_mem.2⟩)
  have hxc : φ c ≤ φ x := hanti_weak hx hc_S hc_mem.1.le
  have hty : φ y ≤ φ t := hanti_weak ht_S hy ht_mem.2.le
  linarith

private lemma satisfiesConditionC1_of_deriv_sign {φ : ℝ → ℝ} {p : ℝ} (hp : p ∈ unitIoo)
    (hdiff : DifferentiableOn ℝ φ unitIoo)
    (hnonneg : ∀ q ∈ unitIoo, q < p → 0 ≤ deriv φ q)
    (hpos : ∀ q ∈ unitIoo, q < p → q ≠ 1 / 2 → 0 < deriv φ q)
    (hnonpos : ∀ q ∈ unitIoo, p < q → deriv φ q ≤ 0)
    (hneg : ∀ q ∈ unitIoo, p < q → q ≠ 1 / 2 → deriv φ q < 0) :
    (∀ᶠ q in 𝓝 p, q ≠ p → φ q < φ p) ∧
      ∀ q' ∈ unitIoo, IsLocalMaxOn φ unitIoo q' → q' = p := by
  have hIoc_sub : Ioc 0 p ⊆ unitIoo := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hp.2⟩
  have hIco_sub : Ico p 1 ⊆ unitIoo := fun x hx ↦ ⟨hp.1.trans_le hx.1, hx.2⟩
  have hmono : StrictMonoOn φ (Ioc 0 p) := by
    refine strictMonoOn_of_deriv_nonneg_single_zero (convex_Ioc 0 p) (hdiff.mono hIoc_sub) ?_ ?_
    · intro x hx
      have hx' : x ∈ Ioo 0 p := by simpa using hx
      exact hnonneg x ⟨hx'.1, hx'.2.trans hp.2⟩ hx'.2
    · intro x hx hne
      have hx' : x ∈ Ioo 0 p := by simpa using hx
      exact hpos x ⟨hx'.1, hx'.2.trans hp.2⟩ hx'.2 hne
  have hanti : StrictAntiOn φ (Ico p 1) := by
    refine strictAntiOn_of_deriv_nonpos_single_zero (convex_Ico p 1) (hdiff.mono hIco_sub) ?_ ?_
    · intro x hx
      have hx' : x ∈ Ioo p 1 := by simpa using hx
      exact hnonpos x ⟨hp.1.trans hx'.1, hx'.2⟩ hx'.1
    · intro x hx hne
      have hx' : x ∈ Ioo p 1 := by simpa using hx
      exact hneg x ⟨hp.1.trans hx'.1, hx'.2⟩ hx'.1 hne
  have hstrict_max : ∀ q ∈ unitIoo, q ≠ p → φ q < φ p := by
    intro q hq hqp
    rcases lt_or_gt_of_ne hqp with hlt | hgt
    · exact hmono ⟨hq.1, hlt.le⟩ ⟨hp.1, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hp.2⟩ ⟨hgt.le, hq.2⟩ hgt
  refine ⟨?_, ?_⟩
  · filter_upwards [isOpen_unitIoo.mem_nhds hp] with q hq hqp
    exact hstrict_max q hq hqp
  · intro q' hq' hmax
    by_contra hne
    have hev : ∀ᶠ q in 𝓝 q', φ q ≤ φ q' := by
      have hnhds : unitIoo ∈ 𝓝 q' := isOpen_unitIoo.mem_nhds hq'
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
      filter_upwards [hmax, hnhds] with q hq1 hq2
      exact hq1 hq2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq_le, hq_mem⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt)).exists
      have hq_lt : φ q' < φ q :=
        hmono ⟨hq'.1, hlt.le⟩ ⟨hq'.1.trans hq_mem.1, hq_mem.2.le⟩ hq_mem.1
      linarith
    · obtain ⟨q, hq_le, hq_mem⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hgt)).exists
      have hq_lt : φ q' < φ q :=
        hanti ⟨hq_mem.1.le, hq_mem.2.trans hq'.2⟩ ⟨hgt.le, hq'.2⟩ hq_mem.2
      linarith

/-! ### Erratum 1: Isolated Zeros in Symmetric and Asymmetric Weight Functions -/

/-- Symmetric weight function $m(x) = (x - 1/2)^2$ vanishing at $x = 1/2$ (`ms.tex:278-282`). -/
noncomputable def erratum1SymWeight (x : ℝ) : ℝ :=
  (x - 1 / 2) ^ 2

/-- Unfolding lemma for `erratum1SymWeight`. -/
lemma erratum1SymWeight_def (x : ℝ) :
    erratum1SymWeight x = (x - 1 / 2) ^ 2 :=
  rfl

/-- Evaluation lemma for `erratum1SymWeight`. -/
@[simp] lemma erratum1SymWeight_apply (x : ℝ) :
    erratum1SymWeight x = (x - 1 / 2) ^ 2 :=
  rfl

/-- `erratum1SymWeight` vanishes at $x = 1/2$. -/
lemma erratum1SymWeight_half_eq_zero :
    erratum1SymWeight (1 / 2) = 0 := by
  norm_num [erratum1SymWeight_apply]

/-- `erratum1SymWeight` violates the paper's everywhere-positive predicate `IsValidSymWeight`. -/
theorem not_isValidSymWeight_erratum1SymWeight :
    ¬ IsValidSymWeight erratum1SymWeight := by
  intro h
  have hpos := h.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  simp at hpos

/-- `erratum1SymWeight` satisfies the sharp symmetric weight predicate `IsSharpSymWeight`. -/
theorem erratum1SymWeight_isSharp :
    IsSharpSymWeight erratum1SymWeight := by
  have hcont : ContinuousOn erratum1SymWeight unitIoo := by
    have hfun : erratum1SymWeight = fun x : ℝ ↦ (x - 1 / 2) ^ 2 := rfl
    rw [hfun]
    fun_prop
  refine ⟨hcont, fun x _ ↦ by simp only [erratum1SymWeight_apply]; ring,
    fun x _ ↦ sq_nonneg _, fun a b _ hab _ ↦ ?_⟩
  obtain ⟨c, hc_mem, hc_ne⟩ := exists_mid_ne_half hab
  exact ⟨c, hc_mem, sq_pos_of_ne_zero (sub_ne_zero.mpr hc_ne)⟩

/-- Antiderivative $f(x) = x^2 / 2 - x + \frac{1}{4}\log x$ of $m(x) / x = (x - 1/2)^2 / x$. -/
noncomputable def erratum1SymScore (x : ℝ) : ℝ :=
  x ^ 2 / 2 - x + Real.log x / 4

/-- Unfolding lemma for `erratum1SymScore`. -/
lemma erratum1SymScore_def (x : ℝ) :
    erratum1SymScore x = x ^ 2 / 2 - x + Real.log x / 4 :=
  rfl

/-- Evaluation lemma for `erratum1SymScore`. -/
@[simp] lemma erratum1SymScore_apply (x : ℝ) :
    erratum1SymScore x = x ^ 2 / 2 - x + Real.log x / 4 :=
  rfl

private lemma hasDerivAt_erratum1SymScore {x : ℝ} (hx : 0 < x) :
    HasDerivAt erratum1SymScore ((x - 1 / 2) ^ 2 / x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (x - 1) x := by
    convert ((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_id x) using 1
    · ext t
      simp
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log t / 4) (x⁻¹ / 4) x :=
    (Real.hasDerivAt_log hx.ne').div_const 4
  have hfun : (fun t : ℝ ↦ t ^ 2 / 2 - t + Real.log t / 4) = erratum1SymScore := rfl
  rw [← hfun]
  convert h1.add h2 using 1
  field_simp [hx.ne']
  ring

private lemma hasDerivAt_symExpectedScore_erratum1 (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    HasDerivAt (symExpectedScore erratum1SymScore p)
      ((q - 1 / 2) ^ 2 * (p - q) / (q * (1 - q))) q := by
  have hq1 : 0 < q := hq.1
  have hq2 : 0 < 1 - q := sub_pos.mpr hq.2
  have hd1 : HasDerivAt erratum1SymScore ((q - 1 / 2) ^ 2 / q) q :=
    hasDerivAt_erratum1SymScore hq1
  have hd2 : HasDerivAt (fun t : ℝ ↦ erratum1SymScore (1 - t))
      (((1 - q) - 1 / 2) ^ 2 / (1 - q) * (-1)) q :=
    (hasDerivAt_erratum1SymScore hq2).comp q (hasDerivAt_one_sub q)
  have hcomb : HasDerivAt (fun t : ℝ ↦ p * erratum1SymScore t + (1 - p) * erratum1SymScore (1 - t))
      (p * ((q - 1 / 2) ^ 2 / q) + (1 - p) * (((1 - q) - 1 / 2) ^ 2 / (1 - q) * (-1))) q :=
    (hd1.const_mul p).add (hd2.const_mul (1 - p))
  convert hcomb using 1
  · ext t
    simp [symExpectedScore_apply]
  · field_simp [hq1.ne', hq2.ne']
    ring

/-- The symmetric scoring rule generated by `erratum1SymWeight` satisfies Condition `(a)`
(`SatisfiesConditionC1`), refuting the necessity of $m(x) > 0$ in `ms.tex:278-282`. -/
theorem erratum1SymScore_satisfies_C1 :
    SatisfiesConditionC1 (symExpectedScore erratum1SymScore) := by
  intro p hp
  have hdiff : DifferentiableOn ℝ (symExpectedScore erratum1SymScore p) unitIoo :=
    fun q hq ↦ (hasDerivAt_symExpectedScore_erratum1 p hq).differentiableAt.differentiableWithinAt
  have hderiv : ∀ q ∈ unitIoo, deriv (symExpectedScore erratum1SymScore p) q =
      (q - 1 / 2) ^ 2 * (p - q) / (q * (1 - q)) :=
    fun q hq ↦ (hasDerivAt_symExpectedScore_erratum1 p hq).deriv
  refine satisfiesConditionC1_of_deriv_sign hp hdiff ?_ ?_ ?_ ?_
  · intro q hq hqp
    rw [hderiv q hq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqp.le))
      (mul_pos hq.1 (sub_pos.mpr hq.2)).le
  · intro q hq hqp hne
    rw [hderiv q hq]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_pos.mpr hqp))
      (mul_pos hq.1 (sub_pos.mpr hq.2))
  · intro q hq hpq
    rw [hderiv q hq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hpq.le))
      (mul_pos hq.1 (sub_pos.mpr hq.2)).le
  · intro q hq hpq hne
    rw [hderiv q hq]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_neg.mpr hpq))
      (mul_pos hq.1 (sub_pos.mpr hq.2))

/-- The symmetric scoring rule generated by `erratum1SymWeight` satisfies Condition `(b)`
(`SatisfiesConditionC2`) on $J = (1/2, 1)$. -/
theorem erratum1SymScore_satisfies_C2 :
    SatisfiesConditionC2 (symExpectedScore erratum1SymScore) upperHalfIoo := by
  have h_diag_deriv : ∀ p ∈ upperHalfIoo,
      HasDerivAt (fun t ↦ symExpectedScore erratum1SymScore t t)
        (erratum1SymScore p - erratum1SymScore (1 - p)) p := by
    intro p hp
    have hp_unit : p ∈ unitIoo := ⟨by linarith [hp.1], hp.2⟩
    have hp1 : 0 < p := hp_unit.1
    have hp2 : 0 < 1 - p := sub_pos.mpr hp.2
    have hd1 : HasDerivAt erratum1SymScore ((p - 1 / 2) ^ 2 / p) p :=
      hasDerivAt_erratum1SymScore hp1
    have hd2 : HasDerivAt (fun t : ℝ ↦ erratum1SymScore (1 - t))
        (((1 - p) - 1 / 2) ^ 2 / (1 - p) * (-1)) p :=
      (hasDerivAt_erratum1SymScore hp2).comp p (hasDerivAt_one_sub p)
    have hterm1 : HasDerivAt (fun t : ℝ ↦ t * erratum1SymScore t)
        (1 * erratum1SymScore p + p * ((p - 1 / 2) ^ 2 / p)) p :=
      (hasDerivAt_id p).mul hd1
    have hterm2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * erratum1SymScore (1 - t))
        ((-1) * erratum1SymScore (1 - p) +
          (1 - p) * (((1 - p) - 1 / 2) ^ 2 / (1 - p) * (-1))) p :=
      (hasDerivAt_one_sub p).mul hd2
    convert hterm1.add hterm2 using 1
    · ext t
      simp [symExpectedScore_apply]
    · field_simp [hp1.ne', hp2.ne']
      ring
  have hf_mono : StrictMonoOn erratum1SymScore unitIoo := by
    refine strictMonoOn_of_deriv_nonneg_single_zero convex_unitIoo
      (fun x hx ↦ (hasDerivAt_erratum1SymScore hx.1).differentiableAt.differentiableWithinAt)
      ?_ ?_
    · intro x hx
      rw [isOpen_unitIoo.interior_eq] at hx
      rw [(hasDerivAt_erratum1SymScore hx.1).deriv]
      exact div_nonneg (sq_nonneg _) hx.1.le
    · intro x hx hne
      rw [isOpen_unitIoo.interior_eq] at hx
      rw [(hasDerivAt_erratum1SymScore hx.1).deriv]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hx.1
  refine strictMonoOn_of_deriv_pos convex_upperHalfIoo
    (fun p hp ↦ (h_diag_deriv p hp).continuousAt.continuousWithinAt) ?_
  intro p hp
  rw [isOpen_upperHalfIoo.interior_eq] at hp
  rw [(h_diag_deriv p hp).deriv]
  have hp_unit : p ∈ unitIoo := ⟨by linarith [hp.1], hp.2⟩
  have h1p_unit : 1 - p ∈ unitIoo := one_sub_mem_unitIoo hp_unit
  exact sub_pos.mpr (hf_mono h1p_unit hp_unit (by linarith [hp.1]))

/-- `erratum1SymScore` is continuously differentiable on `unitIoo = (0, 1)`. -/
theorem erratum1SymScore_contDiffOn :
    ContDiffOn ℝ 1 erratum1SymScore unitIoo := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
  refine ⟨fun x hx ↦ (hasDerivAt_erratum1SymScore hx.1).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by norm_num), ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr ?_
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - 1 / 2) ^ 2 / x) unitIoo :=
    ((continuousOn_id.sub continuousOn_const).pow 2).div continuousOn_id fun x hx ↦ hx.1.ne'
  exact hcont.congr fun x hx ↦ (hasDerivAt_erratum1SymScore hx.1).deriv

/-- No everywhere-positive symmetric weight `IsValidSymWeight m` represents
`erratum1SymScore` on `unitIoo = (0, 1)` (`ms.tex:278-282`). -/
theorem not_exists_isValidSymWeight_erratum1SymScore :
    ¬ ∃ (m : ℝ → ℝ) (c : ℝ),
      IsValidSymWeight m ∧ ∀ p ∈ unitIoo, erratum1SymScore p = c + ∫ t in (1 / 2)..p, m t / t := by
  rintro ⟨m, c, hm, hrepr⟩
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have hg_cont : ContinuousOn (fun t ↦ m t / t) unitIoo :=
    hm.1.div continuousOn_id fun t ht ↦ ht.1.ne'
  have hint := intervalIntegral.integral_hasDerivAt_right (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun t ↦ m t / t) IntervalIntegrable.refl
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_unitIoo
      (fun y hy ↦ hg_cont.continuousAt (isOpen_unitIoo.mem_nhds hy)) (1 / 2) hhalf)
    (hg_cont.continuousAt (isOpen_unitIoo.mem_nhds hhalf))
  have hd_rhs : HasDerivAt (fun p ↦ c + ∫ t in (1 / 2)..p, m t / t)
      (m (1 / 2) / (1 / 2)) (1 / 2) := by
    simpa using hint.const_add c
  have hd_lhs : HasDerivAt erratum1SymScore 0 (1 / 2) := by
    convert hasDerivAt_erratum1SymScore (by norm_num : (0 : ℝ) < 1 / 2) using 1
    norm_num
  have hev : erratum1SymScore =ᶠ[𝓝 (1 / 2)] fun p ↦ c + ∫ t in (1 / 2)..p, m t / t := by
    filter_upwards [isOpen_unitIoo.mem_nhds hhalf] with p hp
    exact hrepr p hp
  have hderiv_eq := hd_lhs.deriv.symm.trans (hev.deriv_eq.trans hd_rhs.deriv)
  have hm_zero : m (1 / 2) = 0 := by linarith
  have hm_pos := hm.2.2 (1 / 2) hhalf
  linarith

/-- Asymmetric reward function $f(x) = (x - 1/2)^3 / 3 + 1$ whose derivative vanishes at
$x = 1/2$ (`ms.tex:310-314`). -/
noncomputable def erratum1AsymF (x : ℝ) : ℝ :=
  (x - 1 / 2) ^ 3 / 3 + 1

/-- Unfolding lemma for `erratum1AsymF`. -/
lemma erratum1AsymF_def (x : ℝ) :
    erratum1AsymF x = (x - 1 / 2) ^ 3 / 3 + 1 :=
  rfl

/-- Evaluation lemma for `erratum1AsymF`. -/
@[simp] lemma erratum1AsymF_apply (x : ℝ) :
    erratum1AsymF x = (x - 1 / 2) ^ 3 / 3 + 1 :=
  rfl

/-- Matching asymmetric penalty function $g(x) = -\int_{1/2}^x \frac{t(t - 1/2)^2}{1 - t}\,dt$
(`ms.tex:291-292`, `ms.tex:310-314`). -/
noncomputable def erratum1AsymG (x : ℝ) : ℝ :=
  -∫ t in (1 / 2)..x, t * (t - 1 / 2) ^ 2 / (1 - t)

/-- Unfolding lemma for `erratum1AsymG`. -/
lemma erratum1AsymG_def (x : ℝ) :
    erratum1AsymG x = -∫ t in (1 / 2)..x, t * (t - 1 / 2) ^ 2 / (1 - t) :=
  rfl

/-- Evaluation lemma for `erratum1AsymG`. -/
@[simp] lemma erratum1AsymG_apply (x : ℝ) :
    erratum1AsymG x = -∫ t in (1 / 2)..x, t * (t - 1 / 2) ^ 2 / (1 - t) :=
  rfl

private lemma hasDerivAt_erratum1AsymF (x : ℝ) :
    HasDerivAt erratum1AsymF ((x - 1 / 2) ^ 2) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := by
    have h : (fun t : ℝ ↦ t - 1 / 2) = fun t : ℝ ↦ id t - 1 / 2 := rfl
    rw [h]
    exact (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3) (3 * (x - 1 / 2) ^ 2 * 1) x :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ 3) x (hasDerivAt_pow 3 (x - 1 / 2)) hsub
  have hfun : (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3 + 1) = erratum1AsymF := rfl
  rw [← hfun]
  convert (hpow.div_const 3).add_const (1 : ℝ) using 1
  ring

/-- The derivative of `erratum1AsymF` vanishes at $x = 1/2$. -/
lemma deriv_erratum1AsymF_half :
    deriv erratum1AsymF (1 / 2) = 0 := by
  rw [(hasDerivAt_erratum1AsymF (1 / 2)).deriv]
  norm_num

/-- `erratum1AsymF` does not have strictly positive derivative everywhere on `unitIoo`. -/
theorem not_all_pos_deriv_erratum1AsymF :
    ¬ ∀ q ∈ unitIoo, 0 < deriv erratum1AsymF q := by
  intro h
  have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [deriv_erratum1AsymF_half] at hhalf
  exact lt_irrefl 0 hhalf

/-- `erratum1AsymF` is continuously differentiable on `unitIoo = (0, 1)`. -/
theorem erratum1AsymF_contDiffOn :
    ContDiffOn ℝ 1 erratum1AsymF unitIoo := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
  refine ⟨fun x _ ↦ (hasDerivAt_erratum1AsymF x).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by norm_num), ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr ?_
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - 1 / 2) ^ 2) unitIoo :=
    (continuousOn_id.sub continuousOn_const).pow 2
  exact hcont.congr fun x _ ↦ (hasDerivAt_erratum1AsymF x).deriv

private lemma continuousOn_erratum1AsymGIntegrand :
    ContinuousOn (fun t : ℝ ↦ t * (t - 1 / 2) ^ 2 / (1 - t)) unitIoo := by
  refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (sub_pos.mpr ht.2).ne')
  · exact continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  · exact continuousOn_const.sub continuousOn_id

private lemma hasDerivAt_erratum1AsymG {x : ℝ} (hx : x ∈ unitIoo) :
    HasDerivAt erratum1AsymG (-(x * (x - 1 / 2) ^ 2 / (1 - x))) x := by
  set g : ℝ → ℝ := fun t ↦ t * (t - 1 / 2) ^ 2 / (1 - t)
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc (1 / 2) x ⊆ unitIoo := by
    rw [uIcc_eq_union, union_subset_iff]
    exact ⟨convex_unitIoo.ordConnected.out hhalf hx, convex_unitIoo.ordConnected.out hx hhalf⟩
  have hint : IntervalIntegrable g volume (1 / 2) x :=
    (continuousOn_erratum1AsymGIntegrand.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    continuousOn_erratum1AsymGIntegrand.stronglyMeasurableAtFilter isOpen_unitIoo x hx
  have hcont : ContinuousAt g x :=
    continuousOn_erratum1AsymGIntegrand.continuousAt (isOpen_unitIoo.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).neg

/-- `erratum1AsymG` is continuously differentiable on `unitIoo = (0, 1)`. -/
theorem erratum1AsymG_contDiffOn :
    ContDiffOn ℝ 1 erratum1AsymG unitIoo := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
  refine ⟨fun x hx ↦ (hasDerivAt_erratum1AsymG hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by norm_num), ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr ?_
  exact continuousOn_erratum1AsymGIntegrand.neg.congr fun x hx ↦ (hasDerivAt_erratum1AsymG hx).deriv

/-- Derivative coupling $g'(q) = -\frac{q}{1 - q} f'(q)$ on $(0, 1)$ for
`(erratum1AsymF, erratum1AsymG)`. -/
lemma erratum1AsymG_deriv {q : ℝ} (hq : q ∈ unitIoo) :
    deriv erratum1AsymG q = -(q / (1 - q)) * deriv erratum1AsymF q := by
  rw [(hasDerivAt_erratum1AsymG hq).deriv, (hasDerivAt_erratum1AsymF q).deriv]
  ring

private lemma hasDerivAt_asymExpectedScore_erratum1 (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    HasDerivAt (asymExpectedScore erratum1AsymF erratum1AsymG p)
      ((q - 1 / 2) ^ 2 * (p - q) / (1 - q)) q := by
  have hq2 : 0 < 1 - q := sub_pos.mpr hq.2
  have hd1 := hasDerivAt_erratum1AsymF q
  have hd2 := hasDerivAt_erratum1AsymG hq
  have hcomb := (hd1.const_mul p).add (hd2.const_mul (1 - p))
  convert hcomb using 1
  · ext t
    simp [asymExpectedScore_apply]
  · field_simp [hq2.ne']
    ring

/-- The asymmetric pair `(erratum1AsymF, erratum1AsymG)` satisfies Condition `(a)`
(`SatisfiesConditionC1`), refuting the necessity of $f'(p) > 0$ in `ms.tex:310-314`. -/
theorem erratum1Asym_satisfies_C1 :
    SatisfiesConditionC1 (asymExpectedScore erratum1AsymF erratum1AsymG) := by
  intro p hp
  have hdiff : DifferentiableOn ℝ (asymExpectedScore erratum1AsymF erratum1AsymG p) unitIoo :=
    fun q hq ↦ (hasDerivAt_asymExpectedScore_erratum1 p hq).differentiableAt.differentiableWithinAt
  have hderiv : ∀ q ∈ unitIoo, deriv (asymExpectedScore erratum1AsymF erratum1AsymG p) q =
      (q - 1 / 2) ^ 2 * (p - q) / (1 - q) :=
    fun q hq ↦ (hasDerivAt_asymExpectedScore_erratum1 p hq).deriv
  refine satisfiesConditionC1_of_deriv_sign hp hdiff ?_ ?_ ?_ ?_
  · intro q hq hqp
    rw [hderiv q hq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqp.le)) (sub_pos.mpr hq.2).le
  · intro q hq hqp hne
    rw [hderiv q hq]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_pos.mpr hqp))
      (sub_pos.mpr hq.2)
  · intro q hq hpq
    rw [hderiv q hq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hpq.le))
      (sub_pos.mpr hq.2).le
  · intro q hq hpq hne
    rw [hderiv q hq]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_neg.mpr hpq))
      (sub_pos.mpr hq.2)

private lemma erratum1AsymG_lt_erratum1AsymF {p : ℝ} (hp : p ∈ unitIoo) :
    erratum1AsymG p < erratum1AsymF p := by
  set g : ℝ → ℝ := fun t ↦ t * (t - 1 / 2) ^ 2 / (1 - t)
  rcases le_or_gt (1 / 2) p with hp_ge | hp_lt
  · have hint_nonneg : 0 ≤ ∫ t in (1 / 2)..p, g t := by
      refine intervalIntegral.integral_nonneg hp_ge fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 0 < 1 - t := by linarith [ht.2, hp.2]
      exact div_nonneg (mul_nonneg ht0.le (sq_nonneg _)) ht1.le
    have hg_le : erratum1AsymG p ≤ 0 := by
      rw [erratum1AsymG_apply]
      linarith
    have hf_ge : 1 ≤ erratum1AsymF p := by
      rw [erratum1AsymF_apply]
      have hcube : 0 ≤ (p - 1 / 2) ^ 3 := pow_nonneg (sub_nonneg.mpr hp_ge) 3
      linarith
    linarith
  · have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
    have hsub : Icc p (1 / 2) ⊆ unitIoo :=
      convex_unitIoo.ordConnected.out hp hhalf
    have hint1 : IntervalIntegrable g volume p (1 / 2) :=
      (continuousOn_erratum1AsymGIntegrand.mono (by rwa [uIcc_of_le hp_lt.le])).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) ^ 2) volume p (1 / 2) :=
      (by fun_prop : Continuous (fun t : ℝ ↦ (t - 1 / 2) ^ 2)).intervalIntegrable _ _
    have hmono_int : ∫ t in p..(1 / 2), g t ≤ ∫ t in p..(1 / 2), (t - 1 / 2) ^ 2 := by
      refine intervalIntegral.integral_mono_on hp_lt.le hint1 hint2 fun t ht ↦ ?_
      have ht_unit : t ∈ unitIoo := hsub ht
      have ht_le : t ≤ 1 - t := by linarith [ht.2]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_unit.2
      rw [div_le_iff₀ h1t_pos]
      nlinarith [sq_nonneg (t - 1 / 2), ht_le]
    have hquad_int : ∫ t in p..(1 / 2), (t - 1 / 2) ^ 2 = -((p - 1 / 2) ^ 3 / 3) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_erratum1AsymF t) hint2
      rw [hFTC, erratum1AsymF_apply, erratum1AsymF_apply]
      ring
    have hg_bound : erratum1AsymG p ≤ -((p - 1 / 2) ^ 3 / 3) := by
      rw [erratum1AsymG_apply, intervalIntegral.integral_symm]
      linarith
    have hcube_gt : -(1 / 8 : ℝ) < (p - 1 / 2) ^ 3 := by
      have hd1 : -1 / 2 < p - 1 / 2 := by linarith [hp.1]
      have hd2 : p - 1 / 2 < 0 := by linarith
      nlinarith [sq_nonneg (p - 1 / 2)]
    rw [erratum1AsymF_apply]
    linarith

/-- The asymmetric pair `(erratum1AsymF, erratum1AsymG)` satisfies Condition `(b)`
(`SatisfiesConditionC2`) on $J = (0, 1)$, refuting the necessity of $f'(p) > 0$ in
`ms.tex:310-314`. -/
theorem erratum1Asym_satisfies_C2 :
    SatisfiesConditionC2 (asymExpectedScore erratum1AsymF erratum1AsymG) unitIoo := by
  have h_diag_deriv : ∀ p ∈ unitIoo,
      HasDerivAt (fun t ↦ asymExpectedScore erratum1AsymF erratum1AsymG t t)
        (erratum1AsymF p - erratum1AsymG p) p := by
    intro p hp
    have hp2 : 0 < 1 - p := sub_pos.mpr hp.2
    have hd1 := hasDerivAt_erratum1AsymF p
    have hd2 := hasDerivAt_erratum1AsymG hp
    have hterm1 : HasDerivAt (fun t : ℝ ↦ t * erratum1AsymF t)
        (1 * erratum1AsymF p + p * (p - 1 / 2) ^ 2) p :=
      (hasDerivAt_id p).mul hd1
    have hterm2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * erratum1AsymG t)
        ((-1) * erratum1AsymG p + (1 - p) * (-(p * (p - 1 / 2) ^ 2 / (1 - p)))) p :=
      (hasDerivAt_one_sub p).mul hd2
    convert hterm1.add hterm2 using 1
    · ext t
      simp [asymExpectedScore_apply]
    · field_simp [hp2.ne']
      ring
  refine strictMonoOn_of_deriv_pos convex_unitIoo
    (fun p hp ↦ (h_diag_deriv p hp).continuousAt.continuousWithinAt) ?_
  intro p hp
  rw [isOpen_unitIoo.interior_eq] at hp
  rw [(h_diag_deriv p hp).deriv]
  exact sub_pos.mpr (erratum1AsymG_lt_erratum1AsymF hp)

/-! ### Erratum 2: Boundedness of $g$ Above Does Not Suffice in Question 3 -/

/-- Counterexample function $f(p) = \log p$ for `ms.tex:301-303`. -/
noncomputable def erratum2AsymF (p : ℝ) : ℝ :=
  Real.log p

/-- Unfolding lemma for `erratum2AsymF`. -/
lemma erratum2AsymF_def (p : ℝ) :
    erratum2AsymF p = Real.log p :=
  rfl

/-- Evaluation lemma for `erratum2AsymF`. -/
@[simp] lemma erratum2AsymF_apply (p : ℝ) :
    erratum2AsymF p = Real.log p :=
  rfl

/-- Counterexample function $g(p) = \log(1 - p)$ for `ms.tex:301-303`. -/
noncomputable def erratum2AsymG (p : ℝ) : ℝ :=
  Real.log (1 - p)

/-- Unfolding lemma for `erratum2AsymG`. -/
lemma erratum2AsymG_def (p : ℝ) :
    erratum2AsymG p = Real.log (1 - p) :=
  rfl

/-- Evaluation lemma for `erratum2AsymG`. -/
@[simp] lemma erratum2AsymG_apply (p : ℝ) :
    erratum2AsymG p = Real.log (1 - p) :=
  rfl

/-- `erratum2AsymF` is continuously differentiable on `unitIoo = (0, 1)`. -/
theorem erratum2AsymF_contDiffOn :
    ContDiffOn ℝ 1 erratum2AsymF unitIoo := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
  refine ⟨fun q hq ↦ (Real.hasDerivAt_log hq.1.ne').differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by norm_num), ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr ?_
  have hcont : ContinuousOn (fun q : ℝ ↦ q⁻¹) unitIoo :=
    continuousOn_id.inv₀ fun q hq ↦ hq.1.ne'
  exact hcont.congr fun q hq ↦ (Real.hasDerivAt_log hq.1.ne').deriv

/-- `erratum2AsymG` is continuously differentiable on `unitIoo = (0, 1)`. -/
theorem erratum2AsymG_contDiffOn :
    ContDiffOn ℝ 1 erratum2AsymG unitIoo := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
  have hd : ∀ q ∈ unitIoo, HasDerivAt erratum2AsymG ((1 - q)⁻¹ * (-1)) q := fun q hq ↦
    (Real.hasDerivAt_log (sub_pos.mpr hq.2).ne').comp q (hasDerivAt_one_sub q)
  refine ⟨fun q hq ↦ (hd q hq).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by norm_num), ?_⟩
  refine (contDiffOn_zero (𝕜 := ℝ)).mpr ?_
  have hcont : ContinuousOn (fun q : ℝ ↦ (1 - q)⁻¹ * (-1)) unitIoo :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun q (hq : q ∈ unitIoo) ↦
      (sub_pos.mpr hq.2).ne').mul continuousOn_const
  exact hcont.congr fun q hq ↦ (hd q hq).deriv

/-- $f'(q) = 1 / q > 0$ on $(0, 1)$. -/
lemma erratum2AsymF_deriv {q : ℝ} (hq : q ∈ unitIoo) :
    0 < deriv erratum2AsymF q := by
  have hd : HasDerivAt erratum2AsymF q⁻¹ q := Real.hasDerivAt_log hq.1.ne'
  rw [hd.deriv]
  exact inv_pos.mpr hq.1

/-- $g'(q) = -\frac{q}{1 - q} f'(q)$ on $(0, 1)$. -/
lemma erratum2AsymG_deriv {q : ℝ} (hq : q ∈ unitIoo) :
    deriv erratum2AsymG q = -(q / (1 - q)) * deriv erratum2AsymF q := by
  have h1 : HasDerivAt erratum2AsymF q⁻¹ q := Real.hasDerivAt_log hq.1.ne'
  have h2 : HasDerivAt erratum2AsymG ((1 - q)⁻¹ * (-1)) q :=
    (Real.hasDerivAt_log (sub_pos.mpr hq.2).ne').comp q (hasDerivAt_one_sub q)
  rw [h1.deriv, h2.deriv]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']

/-- $g(p) = \log(1 - p)$ is bounded above by $0$ on $(0, 1)$. -/
theorem bddAbove_erratum2AsymG_image :
    BddAbove (erratum2AsymG '' unitIoo) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [erratum2AsymG_apply]
  exact Real.log_nonpos (by linarith [hp.2]) (by linarith [hp.1])

/-- For every constant $C \in \mathbb{R}$, there exists $p \in (0, 1)$ with $f(p) + C \le g(p)$,
refuting the claim in `ms.tex:301-303`. -/
theorem not_exists_const_shift_erratum2 :
    ∀ C : ℝ, ∃ p ∈ unitIoo, erratum2AsymF p + C ≤ erratum2AsymG p := by
  intro C
  set p : ℝ := 1 / (Real.exp C + 2)
  have hexp : 0 < Real.exp C := Real.exp_pos C
  have hden : 0 < Real.exp C + 2 := by linarith
  have hp_pos : 0 < p := one_div_pos.mpr hden
  have hp_lt : p < 1 := by
    rw [div_lt_one hden]
    linarith
  refine ⟨p, ⟨hp_pos, hp_lt⟩, ?_⟩
  rw [erratum2AsymF_apply, erratum2AsymG_apply, ← Real.log_exp C,
    ← Real.log_mul hp_pos.ne' hexp.ne']
  refine Real.log_le_log (mul_pos hp_pos hexp) ?_
  have h1p : 1 - p = (Real.exp C + 1) / (Real.exp C + 2) := by
    dsimp [p]
    field_simp [hden.ne']
    ring
  rw [h1p]
  dsimp [p]
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-! ### Erratum 3: Sign Typo in the Component-Count Prior (`ms.tex:575-576`, `583`) -/

/-- Literal formula $P(K \mid \lambda) = \lambda^{-(K - 1)} / (1 - \lambda)$ for $K \ge 1$
(and $0$ for $K = 0$) written in `ms.tex:575-576` and `ms.tex:583`. -/
noncomputable def literalPriorTerm (lam : ℝ) (K : ℕ) : ℝ :=
  if K = 0 then 0 else lam ^ (-(K - 1 : ℤ)) / (1 - lam)

/-- Unfolding lemma for `literalPriorTerm`. -/
lemma literalPriorTerm_def (lam : ℝ) (K : ℕ) :
    literalPriorTerm lam K = if K = 0 then 0 else lam ^ (-(K - 1 : ℤ)) / (1 - lam) :=
  rfl

/-- Evaluation lemma for `literalPriorTerm`. -/
@[simp] lemma literalPriorTerm_apply (lam : ℝ) (K : ℕ) :
    literalPriorTerm lam K = if K = 0 then 0 else lam ^ (-(K - 1 : ℤ)) / (1 - lam) :=
  rfl

/-- For every $\lambda \in (0, 1)$, the literal formula `literalPriorTerm lam` is not summable
because its $K$-th term is bounded below by $1$ for all $K \ge 1$ (`ms.tex:575-576`,
`ms.tex:583`). -/
theorem not_summable_literalPriorTerm {lam : ℝ} (hlam : lam ∈ unitIoo) :
    ¬ Summable (literalPriorTerm lam) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ K in atTop, literalPriorTerm lam K < 1 :=
    htend.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨K, hKlt, hK1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hlam_pow_pos : 0 < lam ^ k := pow_pos hlam.1 k
  have hlam_pow_le : lam ^ k ≤ 1 := pow_le_one₀ hlam.1.le hlam.2.le
  have hinv_ge : 1 ≤ lam ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact (one_le_inv₀ hlam_pow_pos).mpr hlam_pow_le
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have h1lam_le : 1 - lam ≤ 1 := by linarith [hlam.1]
  have hge : (1 : ℝ) ≤ literalPriorTerm lam (k + 1) := by
    simp only [literalPriorTerm_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (one_le_div h1lam_pos).mpr (h1lam_le.trans hinv_ge)
  linarith

/-- At $\lambda = 1/2$, the literal formula `literalPriorTerm (1 / 2)` is not summable because
its $K$-th term equals $2^K \ge 1$ for every $K \ge 1$. -/
theorem not_summable_literalPriorTerm_half :
    ¬ Summable (literalPriorTerm (1 / 2)) :=
  not_summable_literalPriorTerm ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2309_15822

end
