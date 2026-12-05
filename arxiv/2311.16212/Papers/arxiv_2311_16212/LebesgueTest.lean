module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, "Lebesgue's test for general
Dirichlet's integrals", arXiv:2311.16212 (v1), https://arxiv.org/abs/2311.16212v1. Original paper
copyright (c) 2023 N. Areshidze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2311_16212/README.md. -/

public import Papers.arxiv_2311_16212.KernelEstimates
public import Papers.arxiv_2311_16212.TaberskiAsymptotic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lebesgue's Convergence Test for General Dirichlet's Integrals

Pointwise and uniform convergence criteria of Lebesgue type for scaled Fourier partial sums
$S_n^l(x; f)$ of functions in Taberski's class $E$, formalizing the main convergence theorem and
its local-continuity specialization in N. Areshidze, *Lebesgue's test for general Dirichlet's
integrals* (`arXiv:2311.16212v1`).

## Main declarations

- **Uniform Lebesgue convergence test**:
  - `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter`:
    along any filter $F$ with $n \to +\infty$, $l \to +\infty$, and $\eta = l / n \to 0$, if
    $f \in E$ satisfies $\Phi_x(h) / h \to 0$ uniformly on $[a, b]$ as $h \to 0$ ($h \ne 0$) and as
    $h \to +\infty$, together with uniform decay of
    $\int_\eta^l |\phi_x(t) - \phi_x(t + \eta)| t^{-1}\,dt \to 0$ on $[a, b]$, then
    $S_n^l(x; f) \to f(x)$ uniformly on $[a, b]$.
  - `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest`:
    specialization to the canonical joint limit filter
    `Papers.arxiv_2311_16212.dirichletJointFilter`.
- **Pointwise Lebesgue convergence test**:
  - `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_of_lebesgueTest_filter`: along any
    filter $F$ with $n \to +\infty$, $l \to +\infty$, and $l / n \to 0$, if $f \in E$ satisfies
    $\Phi_{x_0}(h) = o(h)$ as $h \to 0$ and as $h \to +\infty$ together with
    $\int_\eta^l |\phi_{x_0}(t) - \phi_{x_0}(t + \eta)| t^{-1}\,dt \to 0$, then
    $S_n^l(x_0; f) \to f(x_0)$.
  - `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_of_lebesgueTest`: canonical pointwise
    version along `Papers.arxiv_2311_16212.dirichletJointFilter`.
- **Uniform Lebesgue test on compact subintervals of continuity**:
  - `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_continuousOn`: for
    $f \in E$ continuous on $(a', b')$ with $a' < a \le b < b'$, the small-scale hypothesis
    $\Phi_x(h) / h \to 0$ as $h \to 0$ is discharged automatically on $[a, b]$.

## Source correspondence

- Theorem 1, pointwise part (`main.tex:125-138, 142-165`):
  `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_of_lebesgueTest_filter`,
  `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_of_lebesgueTest`.
- Theorem 1, uniform part (`main.tex:125-165`):
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter`,
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest` (holds
  without a separate boundedness hypothesis on $[a, b]$, which is moreover already implied by
  uniform large-$h$ decay via
  `Papers.arxiv_2311_16212.isBounded_image_Icc_of_tendstoUniformlyOn_div`).
- Theorem 1 combined with Remark 2 (`main.tex:137-138, 167-169`):
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_of_continuousOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16212

open MeasureTheory Filter
open scoped Topology

noncomputable section

private lemma tendstoUniformlyOn_zero_add {α β : Type*} {F : Filter α} {s : Set β}
    {u v : α → β → ℝ} (hu : TendstoUniformlyOn u 0 F s) (hv : TendstoUniformlyOn v 0 F s) :
    TendstoUniformlyOn (fun i x ↦ u i x + v i x) 0 F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu hv ⊢
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε), hv (ε / 2) (half_pos hε)] with i hiu hiv x hx
  have hu' : |u i x| < ε / 2 := by
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] using hiu x hx
  have hv' : |v i x| < ε / 2 := by
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] using hiv x hx
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  linarith [abs_add_le (u i x) (v i x)]

private lemma tendstoUniformlyOn_zero_const_mul {α β : Type*} {F : Filter α} {s : Set β}
    (c : ℝ) {u : α → β → ℝ} (hu : TendstoUniformlyOn u 0 F s) :
    TendstoUniformlyOn (fun i x ↦ c * u i x) 0 F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have hc_pos : 0 < |c| + 1 := by positivity
  filter_upwards [hu (ε / (|c| + 1)) (div_pos hε hc_pos)] with i hi x hx
  have hu' : |u i x| < ε / (|c| + 1) := by
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] using hi x hx
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_mul]
  calc
    |c| * |u i x| ≤ (|c| + 1) * |u i x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hu' hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma tendstoUniformlyOn_zero_of_abs_le {α β : Type*} {F : Filter α} {s : Set β}
    {u v : α → β → ℝ} (hle : ∀ᶠ i in F, ∀ x ∈ s, |u i x| ≤ v i x)
    (hv : TendstoUniformlyOn v 0 F s) :
    TendstoUniformlyOn u 0 F s := by
  rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
  intro ε hε
  filter_upwards [hle, hv ε hε] with i hi_le hi_v x hx
  have hv' : |v i x| < ε := by
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] using hi_v x hx
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (hi_le x hx).trans_lt ((le_abs_self (v i x)).trans_lt hv')

private lemma intervalIntegrable_inv_sq {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume p q := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hpq]
  exact (continuousOn_pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hp ht.1).ne'

private lemma integral_inv_sq_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫ t in p..q, (t ^ 2)⁻¹) ≤ p⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(t ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hpq] at ht
    exact hasDerivAt_inv (lt_of_lt_of_le hp ht.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_inv_sq hp hpq).neg
  rw [intervalIntegral.integral_neg] at hftc
  have hq_inv : 0 ≤ q⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hp hpq).le
  linarith

private lemma intervalIntegrable_symmetricSecondDiffIntegral_div_cube {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x : ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun t : ℝ ↦ symmetricSecondDiffIntegral f x t / t ^ 3) volume p q := by
  have hu_0q : AbsolutelyContinuousOnInterval (symmetricSecondDiffIntegral f x) 0 q := by
    simpa only [symmetricSecondDiffIntegral_def] using
      (intervalIntegrable_abs_symmetricSecondDiff hf x 0
        q).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hsub : Set.uIcc p q ⊆ Set.uIcc 0 q := by
    rw [Set.uIcc_of_le hpq, Set.uIcc_of_le (hp.le.trans hpq)]
    exact Set.Icc_subset_Icc_left hp.le
  have hcont_u : ContinuousOn (fun t ↦ symmetricSecondDiffIntegral f x t) (Set.uIcc p q) :=
    (hu_0q.mono hsub).continuousOn
  have hcont_div :
      ContinuousOn (fun t ↦ symmetricSecondDiffIntegral f x t / t ^ 3) (Set.uIcc p q) := by
    refine hcont_u.div (continuousOn_pow 3) fun t ht ↦ ?_
    rw [Set.uIcc_of_le hpq] at ht
    exact pow_ne_zero 3 (lt_of_lt_of_le hp ht.1).ne'
  exact hcont_div.intervalIntegrable

private lemma integral_symmetricSecondDiffIntegral_div_cube_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x : ℝ) {p q c : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hc : 0 ≤ c) (hbound : ∀ t ∈ Set.Icc p q, symmetricSecondDiffIntegral f x t ≤ c * t) :
    (∫ t in p..q, symmetricSecondDiffIntegral f x t / t ^ 3) ≤ c * p⁻¹ := by
  have hint := intervalIntegrable_symmetricSecondDiffIntegral_div_cube hf x hp hpq
  have hint_rhs := (intervalIntegrable_inv_sq hp hpq).const_mul c
  have hmono : (∫ t in p..q, symmetricSecondDiffIntegral f x t / t ^ 3) ≤
      ∫ t in p..q, c * (t ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hpq hint hint_rhs fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hp ht.1
    calc
      symmetricSecondDiffIntegral f x t / t ^ 3
          ≤ (c * t) / t ^ 3 := div_le_div_of_nonneg_right (hbound t ht) (pow_nonneg ht_pos.le 3)
      _ = c * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (integral_inv_sq_le hp hpq) hc)

private lemma tendstoUniformlyOn_two_mul_integral_div_cube
    {α : Type*} {F : Filter α} {η l : α → ℝ}
    (hl : Tendsto l F atTop) (hη : Tendsto η F (𝓝 0)) (hη_pos : ∀ᶠ i in F, 0 < η i)
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {a b : ℝ}
    (h7_zero : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0) (Set.Icc a b))
    (h7_top : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc a b)) :
    TendstoUniformlyOn
      (fun i x ↦ 2 * η i * ∫ t in η i..l i, symmetricSecondDiffIntegral f x t / t ^ 3)
      0 F (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let ε' : ℝ := ε / 6
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Metric.tendstoUniformlyOn_iff.mp h7_zero ε' hε')
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_bound : ∀ t : ℝ, 0 < t → t ≤ δ → ∀ x ∈ Set.Icc a b,
      symmetricSecondDiffIntegral f x t ≤ ε' * t := by
    intro t ht_pos ht_le x hx
    have ht_lt_r : t < r := lt_of_le_of_lt (ht_le.trans (min_le_left _ _)) (half_lt_self hr_pos)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_r
    have hdist := hr_sub ⟨ht_ball, Set.mem_compl_singleton_iff.mpr ht_pos.ne'⟩ x hx
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (symmetricSecondDiffIntegral_nonneg x ht_pos.le) ht_pos.le)]
      at hdist
    exact ((div_lt_iff₀ ht_pos).mp hdist).le
  obtain ⟨s₀, hs₀⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h7_top ε' hε')
  let s : ℝ := max s₀ 2
  have hs_gt_one : 1 < s := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt_one
  have hs_bound : ∀ t : ℝ, s ≤ t → ∀ x ∈ Set.Icc a b,
      symmetricSecondDiffIntegral f x t ≤ ε' * t := by
    intro t ht_le x hx
    have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht_le
    have hdist := hs₀ t ((le_max_left s₀ 2).trans ht_le) x hx
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (symmetricSecondDiffIntegral_nonneg x ht_pos.le) ht_pos.le)]
      at hdist
    exact ((div_lt_iff₀ ht_pos).mp hdist).le
  have hδ_lt_s : δ < s := hδ_lt_one.trans hs_gt_one
  let C_mid : ℝ := (ε' * s) / δ ^ 3
  let M : ℝ := (s - δ) * C_mid
  have hC_mid_pos : 0 < C_mid := by dsimp only [C_mid]; positivity
  have hM_pos : 0 < M := mul_pos (sub_pos.mpr hδ_lt_s) hC_mid_pos
  let η_max : ℝ := min δ (ε' / (2 * M))
  have hη_max_pos : 0 < η_max := lt_min hδ_pos (div_pos hε' (mul_pos two_pos hM_pos))
  filter_upwards [hη_pos, hη.eventually (Iio_mem_nhds hη_max_pos),
    hl.eventually (eventually_gt_atTop s)] with i hηi_pos hηi_lt hli_gt x hx
  have hηi_δ : η i ≤ δ := (lt_of_lt_of_le hηi_lt (min_le_left _ _)).le
  have hηi_one : η i ≤ 1 := hηi_δ.trans hδ_lt_one.le
  have hηi_M : 2 * η i * M < ε' := by
    have hlt : η i < ε' / (2 * M) := lt_of_lt_of_le hηi_lt (min_le_right _ _)
    have hmul := (lt_div_iff₀ (mul_pos two_pos hM_pos)).mp hlt
    linarith
  have hδ_s : δ ≤ s := hδ_lt_s.le
  have hs_li : s ≤ l i := hli_gt.le
  have hηi_s : η i ≤ s := hηi_δ.trans hδ_s
  have hηi_li : η i ≤ l i := hηi_s.trans hs_li
  have hint1 := intervalIntegrable_symmetricSecondDiffIntegral_div_cube hf x hηi_pos hηi_δ
  have hint2 := intervalIntegrable_symmetricSecondDiffIntegral_div_cube hf x hδ_pos hδ_s
  have hint3 := intervalIntegrable_symmetricSecondDiffIntegral_div_cube hf x hs_pos hs_li
  have hint12 := intervalIntegrable_symmetricSecondDiffIntegral_div_cube hf x hηi_pos hηi_s
  have hsplit : (∫ t in η i..l i, symmetricSecondDiffIntegral f x t / t ^ 3) =
      (∫ t in η i..δ, symmetricSecondDiffIntegral f x t / t ^ 3) +
        (∫ t in δ..s, symmetricSecondDiffIntegral f x t / t ^ 3) +
        (∫ t in s..l i, symmetricSecondDiffIntegral f x t / t ^ 3) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hb1 : 2 * η i * (∫ t in η i..δ, symmetricSecondDiffIntegral f x t / t ^ 3) ≤ 2 * ε' := by
    have hle := integral_symmetricSecondDiffIntegral_div_cube_le hf x hηi_pos hηi_δ hε'.le
      fun t ht ↦ hδ_bound t (lt_of_lt_of_le hηi_pos ht.1) ht.2 x hx
    calc
      2 * η i * (∫ t in η i..δ, symmetricSecondDiffIntegral f x t / t ^ 3)
          ≤ 2 * η i * (ε' * (η i)⁻¹) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * ε' := by field_simp [hηi_pos.ne']
  have hb2 : 2 * η i * (∫ t in δ..s, symmetricSecondDiffIntegral f x t / t ^ 3) < ε' := by
    have hmono : (∫ t in δ..s, symmetricSecondDiffIntegral f x t / t ^ 3) ≤
        ∫ _ in δ..s, C_mid := by
      refine intervalIntegral.integral_mono_on hδ_s hint2 intervalIntegrable_const fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      have hΦ_le : symmetricSecondDiffIntegral f x t ≤ ε' * s :=
        (symmetricSecondDiffIntegral_mono hf x ht_pos.le ht.2).trans (hs_bound s le_rfl x hx)
      exact div_le_div₀ (by positivity) hΦ_le (pow_pos hδ_pos 3) (pow_le_pow_left₀ hδ_pos.le ht.1 3)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_lt hηi_M
  have hb3 : 2 * η i * (∫ t in s..l i, symmetricSecondDiffIntegral f x t / t ^ 3) ≤ 2 * ε' := by
    have hle := integral_symmetricSecondDiffIntegral_div_cube_le hf x hs_pos hs_li hε'.le
      fun t ht ↦ hs_bound t ht.1 x hx
    have hs_inv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_gt_one.le
    have hε'_s : ε' * s⁻¹ ≤ ε' := mul_le_of_le_one_right hε'.le hs_inv_le
    calc
      2 * η i * (∫ t in s..l i, symmetricSecondDiffIntegral f x t / t ^ 3)
          ≤ 2 * η i * (ε' * s⁻¹) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 2 * 1 * ε' := mul_le_mul (by linarith) hε'_s (by positivity) (by norm_num)
      _ = 2 * ε' := by ring
  have hnonneg : 0 ≤ 2 * η i * ∫ t in η i..l i, symmetricSecondDiffIntegral f x t / t ^ 3 := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hηi_li fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := hηi_pos.le.trans ht.1
    exact div_nonneg (symmetricSecondDiffIntegral_nonneg x ht0) (pow_nonneg ht0 3)
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg, hsplit]
  dsimp only [ε'] at hb1 hb2 hb3
  linarith

private lemma tendstoUniformlyOn_symmetricSecondDiffIntegral_div_comp_zero
    {α : Type*} {F : Filter α} {u : α → ℝ}
    (hu_zero : Tendsto u F (𝓝 0)) (hu_pos : ∀ᶠ i in F, 0 < u i)
    {f : ℝ → ℝ} {a b : ℝ}
    (h7_zero : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0) (Set.Icc a b)) :
    TendstoUniformlyOn
      (fun i x ↦ symmetricSecondDiffIntegral f x (u i) / u i) 0 F (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at h7_zero ⊢
  intro ε hε
  have hu_nhds : Tendsto u F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hu_zero, hu_pos.mono fun _ hi ↦ Set.mem_compl_singleton_iff.mpr hi.ne'⟩
  exact hu_nhds.eventually (h7_zero ε hε)

private lemma tendstoUniformlyOn_Icc_self_of_tendsto
    {α : Type*} {F : Filter α} {g : α → ℝ → ℝ} {x₀ : ℝ}
    (ht : Tendsto (fun i ↦ g i x₀) F (𝓝 0)) :
    TendstoUniformlyOn g 0 F (Set.Icc x₀ x₀) := by
  rw [Set.Icc_self, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi x hx
  rw [Set.mem_singleton_iff.mp hx, Pi.zero_apply, dist_comm]
  exact hi

/-- General-filter uniform Lebesgue convergence test for general Dirichlet integrals: along any
filter $F$ with $n \to +\infty$, $l \to +\infty$, and $\eta = l / n \to 0$, if $f$ belongs to
Taberski's class $E$, $\Phi_x(h) / h \to 0$ uniformly on $[a, b]$ both as $h \to 0$ ($h \ne 0$) and
as $h \to +\infty$, and $\int_\eta^l |\phi_x(t) - \phi_x(t + \eta)| t^{-1}\,dt \to 0$ uniformly on
$[a, b]$, then the scaled Fourier partial sums $S_n^l(x; f)$ converge to $f(x)$ uniformly on
$[a, b]$. -/
theorem tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter
    {α : Type*} {F : Filter α} {n : α → ℕ} {l : α → ℝ}
    (hn : Tendsto n F atTop) (hl : Tendsto l F atTop)
    (hη : Tendsto (fun i ↦ l i / (n i : ℝ)) F (𝓝 0))
    {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {a b : ℝ}
    (h7_zero : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0) (Set.Icc a b))
    (h7_top : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc a b))
    (h8 : TendstoUniformlyOn
      (fun i x ↦ ∫ t in (l i / (n i : ℝ))..(l i),
        |symmetricSecondDiff f x t -
          symmetricSecondDiff f x (t + l i / (n i : ℝ))| / t)
      0 F (Set.Icc a b)) :
    TendstoUniformlyOn (fun i x ↦ scaledFourierPartialSum f (l i) (n i) x) f F (Set.Icc a b) := by
  let η : α → ℝ := fun i ↦ l i / (n i : ℝ)
  have htab : TendstoUniformlyOn
      (fun i x ↦ scaledFourierPartialSum f (l i) (n i) x - f x -
        (l i)⁻¹ * ∫ t in (0 : ℝ)..(l i),
          symmetricSecondDiff f x t * scaledDirichletKernel (l i) (n i) t)
      0 F (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_scaledFourierPartialSum_sub_integral hf a b) ε hε
    filter_upwards [hl.eventually hev] with i hi x hx
    exact hi (x, n i) ⟨hx, Set.mem_univ (n i)⟩
  have hn_ev : ∀ᶠ i in F, 1 ≤ n i := hn.eventually (eventually_ge_atTop 1)
  have hl_ev : ∀ᶠ i in F, 0 < l i := hl.eventually (eventually_gt_atTop 0)
  have hη_pos : ∀ᶠ i in F, 0 < η i := by
    filter_upwards [hn_ev, hl_ev] with i hni hli
    exact div_pos hli (by positivity)
  have h2η_zero : Tendsto (fun i ↦ 2 * η i) F (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hη
  have h2η_pos : ∀ᶠ i in F, 0 < 2 * η i := hη_pos.mono fun _ hi ↦ mul_pos two_pos hi
  have hterm1 : TendstoUniformlyOn
      (fun i x ↦ (Real.pi / 2) * ∫ t in (η i)..(l i),
        |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η i)| / t)
      0 F (Set.Icc a b) :=
    tendstoUniformlyOn_zero_const_mul (Real.pi / 2) h8
  have hterm_cube : TendstoUniformlyOn
      (fun i x ↦ 2 * η i * ∫ t in η i..l i, symmetricSecondDiffIntegral f x t / t ^ 3)
      0 F (Set.Icc a b) :=
    tendstoUniformlyOn_two_mul_integral_div_cube hl hη hη_pos hf.locallyIntegrable h7_zero h7_top
  have hterm_2η : TendstoUniformlyOn
      (fun i x ↦ (2 * Real.pi) * (symmetricSecondDiffIntegral f x (2 * η i) / (2 * η i)))
      0 F (Set.Icc a b) :=
    tendstoUniformlyOn_zero_const_mul (2 * Real.pi)
      (tendstoUniformlyOn_symmetricSecondDiffIntegral_div_comp_zero h2η_zero h2η_pos h7_zero)
  have hterm_l : TendstoUniformlyOn
      (fun i x ↦ 2 * (symmetricSecondDiffIntegral f x (l i) / l i))
      0 F (Set.Icc a b) := by
    refine tendstoUniformlyOn_zero_const_mul 2 ?_
    rw [Metric.tendstoUniformlyOn_iff] at h7_top ⊢
    intro ε hε
    exact hl.eventually (h7_top ε hε)
  have hrhs_tendsto :=
    tendstoUniformlyOn_zero_add
      (tendstoUniformlyOn_zero_add (tendstoUniformlyOn_zero_add hterm1 hterm_cube) hterm_2η)
      hterm_l
  have hint_zero : TendstoUniformlyOn
      (fun i x ↦ (l i)⁻¹ * ∫ t in (0 : ℝ)..(l i),
        symmetricSecondDiff f x t * scaledDirichletKernel (l i) (n i) t)
      0 F (Set.Icc a b) := by
    refine tendstoUniformlyOn_zero_of_abs_le ?_ hrhs_tendsto
    filter_upwards [hn_ev, hl_ev] with i hni hli x _
    have hn_pos : (0 : ℝ) < (n i : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hni
    have hηi_pos : 0 < η i := div_pos hli hn_pos
    have hker := abs_mul_inv_integral_scaledDirichletKernel_le hf.locallyIntegrable hli hni x
    have hibp := eta_mul_integral_abs_symmetricSecondDiff_div_sq hf.locallyIntegrable hli hni x
    have hΦ_2η : Real.pi * (η i)⁻¹ *
        (∫ t in (0 : ℝ)..(2 * η i), |symmetricSecondDiff f x t|) =
        (2 * Real.pi) * (symmetricSecondDiffIntegral f x (2 * η i) / (2 * η i)) := by
      rw [← symmetricSecondDiffIntegral_apply]
      field_simp [hηi_pos.ne']
    have hK1 : symmetricSecondDiffIntegral f x (l i) / ((n i : ℝ) * l i) ≤
        symmetricSecondDiffIntegral f x (l i) / l i :=
      div_le_div_of_nonneg_left (symmetricSecondDiffIntegral_nonneg x hli.le) hli
        (le_mul_of_one_le_left hli.le hn1)
    have hK2 : 0 ≤ symmetricSecondDiffIntegral f x (η i) / η i :=
      div_nonneg (symmetricSecondDiffIntegral_nonneg x hηi_pos.le) hηi_pos.le
    dsimp only [η] at hΦ_2η hK2 ⊢
    linarith [hker, hibp, hΦ_2η, hK1, hK2]
  have hsum := tendstoUniformlyOn_zero_add htab hint_zero
  rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
  intro ε hε
  filter_upwards [hsum ε hε] with i hi x hx
  have hsub : scaledFourierPartialSum f (l i) (n i) x - f x =
      (scaledFourierPartialSum f (l i) (n i) x - f x -
        (l i)⁻¹ * ∫ t in (0 : ℝ)..(l i),
          symmetricSecondDiff f x t * scaledDirichletKernel (l i) (n i) t) +
        (l i)⁻¹ * ∫ t in (0 : ℝ)..(l i),
          symmetricSecondDiff f x t * scaledDirichletKernel (l i) (n i) t := by
    ring
  have habs : |scaledFourierPartialSum f (l i) (n i) x - f x| < ε := by
    rw [hsub]
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] using hi x hx
  rwa [Real.dist_eq, abs_sub_comm]

/-- Uniform Lebesgue convergence test for general Dirichlet integrals along
`dirichletJointFilter`: if $f$ belongs to Taberski's class $E$, $\Phi_x(h) / h \to 0$ uniformly on
$[a, b]$ as $h \to 0$ ($h \ne 0$) and as $h \to +\infty$, and
$\int_{l/n}^l |\phi_x(t) - \phi_x(t + l/n)| t^{-1}\,dt \to 0$ uniformly on $[a, b]$ as
$n \to +\infty$, $l \to +\infty$, and $l / n \to 0$, then $S_n^l(x; f) \to f(x)$ uniformly on
$[a, b]$. -/
theorem tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest
    {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {a b : ℝ}
    (h7_zero : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0) (Set.Icc a b))
    (h7_top : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc a b))
    (h8 : TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦ ∫ t in (p.2 / (p.1 : ℝ))..p.2,
        |symmetricSecondDiff f x t -
          symmetricSecondDiff f x (t + p.2 / (p.1 : ℝ))| / t)
      0 dirichletJointFilter (Set.Icc a b)) :
    TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦ scaledFourierPartialSum f p.2 p.1 x)
      f dirichletJointFilter (Set.Icc a b) :=
  tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter
    tendsto_fst_dirichletJointFilter tendsto_snd_dirichletJointFilter
    tendsto_div_dirichletJointFilter hf h7_zero h7_top h8

/-- General-filter pointwise Lebesgue convergence test for general Dirichlet integrals: along any
filter $F$ with $n \to +\infty$, $l \to +\infty$, and $\eta = l / n \to 0$, if $f$ belongs to
Taberski's class $E$, $\Phi_{x_0}(h) = o(h)$ both as $h \to 0$ and as $h \to +\infty$, and
$\int_\eta^l |\phi_{x_0}(t) - \phi_{x_0}(t + \eta)| t^{-1}\,dt \to 0$, then
$S_n^l(x_0; f) \to f(x_0)$. -/
theorem tendsto_scaledFourierPartialSum_of_lebesgueTest_filter
    {α : Type*} {F : Filter α} {n : α → ℕ} {l : α → ℝ}
    (hn : Tendsto n F atTop) (hl : Tendsto l F atTop)
    (hη : Tendsto (fun i ↦ l i / (n i : ℝ)) F (𝓝 0))
    {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {x₀ : ℝ}
    (h7_zero : symmetricSecondDiffIntegral f x₀ =o[𝓝 0] id)
    (h7_top : symmetricSecondDiffIntegral f x₀ =o[atTop] id)
    (h8 : Tendsto
      (fun i ↦ ∫ t in (l i / (n i : ℝ))..(l i),
        |symmetricSecondDiff f x₀ t -
          symmetricSecondDiff f x₀ (t + l i / (n i : ℝ))| / t)
      F (𝓝 0)) :
    Tendsto (fun i ↦ scaledFourierPartialSum f (l i) (n i) x₀) F (𝓝 (f x₀)) := by
  have h7_zero_unif : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0) (Set.Icc x₀ x₀) :=
    tendstoUniformlyOn_Icc_self_of_tendsto
      (h7_zero.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds)
  have h7_top_unif : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc x₀ x₀) :=
    tendstoUniformlyOn_Icc_self_of_tendsto h7_top.tendsto_div_nhds_zero
  have h8_unif : TendstoUniformlyOn
      (fun i x ↦ ∫ t in (l i / (n i : ℝ))..(l i),
        |symmetricSecondDiff f x t -
          symmetricSecondDiff f x (t + l i / (n i : ℝ))| / t)
      0 F (Set.Icc x₀ x₀) :=
    tendstoUniformlyOn_Icc_self_of_tendsto h8
  exact (tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest_filter
    hn hl hη hf h7_zero_unif h7_top_unif h8_unif).tendsto_at (Set.left_mem_Icc.mpr le_rfl)

/-- Pointwise Lebesgue convergence test for general Dirichlet integrals along
`dirichletJointFilter`: if $f$ belongs to Taberski's class $E$, $\Phi_{x_0}(h) = o(h)$ both as
$h \to 0$ and as $h \to +\infty$, and
$\int_{l/n}^l |\phi_{x_0}(t) - \phi_{x_0}(t + l/n)| t^{-1}\,dt \to 0$ as $n \to +\infty$,
$l \to +\infty$, and $l / n \to 0$, then $S_n^l(x_0; f) \to f(x_0)$. -/
theorem tendsto_scaledFourierPartialSum_of_lebesgueTest
    {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {x₀ : ℝ}
    (h7_zero : symmetricSecondDiffIntegral f x₀ =o[𝓝 0] id)
    (h7_top : symmetricSecondDiffIntegral f x₀ =o[atTop] id)
    (h8 : Tendsto
      (fun p : ℕ × ℝ ↦ ∫ t in (p.2 / (p.1 : ℝ))..p.2,
        |symmetricSecondDiff f x₀ t -
          symmetricSecondDiff f x₀ (t + p.2 / (p.1 : ℝ))| / t)
      dirichletJointFilter (𝓝 0)) :
    Tendsto (fun p : ℕ × ℝ ↦ scaledFourierPartialSum f p.2 p.1 x₀)
      dirichletJointFilter (𝓝 (f x₀)) :=
  tendsto_scaledFourierPartialSum_of_lebesgueTest_filter
    tendsto_fst_dirichletJointFilter tendsto_snd_dirichletJointFilter
    tendsto_div_dirichletJointFilter hf h7_zero h7_top h8

/-- Uniform Lebesgue convergence test for functions locally continuous on an open neighborhood:
if $f$ belongs to Taberski's class $E$ and is continuous on $(a', b')$ with $a' < a \le b < b'$,
and if $\Phi_x(h) / h \to 0$ as $h \to +\infty$ and
$\int_{l/n}^l |\phi_x(t) - \phi_x(t + l/n)| t^{-1}\,dt \to 0$ along `dirichletJointFilter` both
hold uniformly for $x \in [a, b]$, then $S_n^l(x; f) \to f(x)$ uniformly on $[a, b]$. -/
theorem tendstoUniformlyOn_scaledFourierPartialSum_of_continuousOn
    {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {a' a b b' : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a' b')) (ha : a' < a) (hab : a ≤ b) (hb : b < b')
    (h7_top : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc a b))
    (h8 : TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦ ∫ t in (p.2 / (p.1 : ℝ))..p.2,
        |symmetricSecondDiff f x t -
          symmetricSecondDiff f x (t + p.2 / (p.1 : ℝ))| / t)
      0 dirichletJointFilter (Set.Icc a b)) :
    TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦ scaledFourierPartialSum f p.2 p.1 x)
      f dirichletJointFilter (Set.Icc a b) :=
  tendstoUniformlyOn_scaledFourierPartialSum_of_lebesgueTest hf
    (tendstoUniformlyOn_symmetricSecondDiffIntegral_div_of_continuousOn hcont ha hab hb)
    h7_top h8

end

end Papers.arxiv_2311_16212

end
