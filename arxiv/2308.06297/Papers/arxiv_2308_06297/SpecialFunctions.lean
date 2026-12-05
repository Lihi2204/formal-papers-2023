module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ThomaeFunction
public import PaperLib.Analysis.SpecialFunctions.WeierstrassFunction
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2308_06297.Defs
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2308_06297.Preliminaries

/-!
# Special Functions: The Big Four and Interval Kernels

This module formalizes Definition 2.10, Remark 2.11, and the interval
kernels $T^{(1)}_{a,b}$ and $T^{(2)}_{a,b}$ of Definition 2.12 and
Remark 2.13 of `arXiv:2308.06297v1`:

1. **The Big Four**: `dirichletFun`, `thomaeFun`, `cantorFun`, and `weierstrassFun` ($a = 1/3$,
   $b = 21$), together with their exact continuity and differentiability sets $C_f$ and $D_f$.
2. **Triangular and transformed cosine building blocks**: `triangularFun` $T^{(1)}_{a,b}$,
   `transformedCosFun` $T^{(2)}_{a,b}$, and `repairedTransformedCosFun` $\widetilde{T}^{(2)}_{a,b}$
   on closed intervals $[a, b]$, including one-sided slope analysis at endpoints and midpoints.

## Main declarations

* `Papers.arxiv_2308_06297.dirichletFun`, `Papers.arxiv_2308_06297.thomaeFun`,
  `Papers.arxiv_2308_06297.cantorFun`, `Papers.arxiv_2308_06297.weierstrassFun`: the Big Four
  and their `continuitySet_*` and `differentiabilitySet_*` theorems.
* `Papers.arxiv_2308_06297.triangularFun`, `Papers.arxiv_2308_06297.transformedCosFun`,
  `Papers.arxiv_2308_06297.repairedTransformedCosFun`: compactly supported kernels on $[a, b]$.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{mainfunctions}`, Remark 2.11: `dirichletFun`, `thomaeFun`, `cantorFun`,
    `weierstrassFun`, and their `continuitySet_*` / `differentiabilitySet_*` theorems.
  - `\label{minorfunctions}`, Remark 2.13: `triangularFun`, `transformedCosFun`,
    `repairedTransformedCosFun`.

## Formalization Notes

In Definition 2.12 (line 153) and Remark 2.13 (line 161), $T^{(2)}_{a,b}(x)$ is defined with
linear prefactor $(b - a)$ rather than $(b - a)^2$; `repairedTransformedCosFun` provides the
quadratically scaled kernel needed for differentiability at endpoints. See
`Papers/arxiv_2308_06297/CantorDirichlet.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_06297

/-! ### The Big Four (Definition 2.10 & Remark 2.11) -/

/-- The Dirichlet function $D(x) = \mathbf{1}_{\mathbb{Q}}(x)$ on $\mathbb{R}$. -/
noncomputable def dirichletFun (x : ℝ) : ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 x

/-- Definitional equation for `dirichletFun`. -/
theorem dirichletFun_def :
    dirichletFun = Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 := by
  ext x; simp only [dirichletFun]

/-- Pointwise evaluation of `dirichletFun`. -/
@[simp]
theorem dirichletFun_apply (x : ℝ) :
    dirichletFun x = Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 x := by
  simp only [dirichletFun]

/-- `dirichletFun` evaluates to `1` at every rational number. -/
theorem dirichletFun_rat (q : ℚ) : dirichletFun (q : ℝ) = 1 := by
  rw [dirichletFun_apply]; exact Set.indicator_of_mem (Set.mem_range.mpr ⟨q, rfl⟩) _

/-- `dirichletFun` evaluates to `0` at every irrational number. -/
theorem dirichletFun_irrational {x : ℝ} (hx : Irrational x) : dirichletFun x = 0 := by
  rw [dirichletFun_apply]; exact Set.indicator_of_notMem (fun h ↦ hx h) _

/-- The Dirichlet function is nowhere continuous on $\mathbb{R}$ ($C_D = \emptyset$). -/
theorem continuitySet_dirichletFun : continuitySet dirichletFun = ∅ := by
  ext x; simp only [mem_continuitySet_iff, Set.mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · rcases hrat with ⟨q, rfl⟩
    obtain ⟨y, hy_irr, _, hyx⟩ := exists_irrational_btwn (sub_lt_self (q : ℝ) hδ)
    have hlt := hball (show dist y (q : ℝ) < δ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx), neg_sub]; linarith)
    rw [Real.dist_eq, dirichletFun_irrational hy_irr, dirichletFun_rat, zero_sub, abs_neg,
      abs_of_pos zero_lt_one] at hlt; linarith
  · have hx_irr : Irrational x := fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩
    obtain ⟨q, _, hqx⟩ := exists_rat_btwn (sub_lt_self x hδ)
    have hlt := hball (show dist (q : ℝ) x < δ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqx), neg_sub]; linarith)
    rw [Real.dist_eq, dirichletFun_rat, dirichletFun_irrational hx_irr, sub_zero,
      abs_of_pos zero_lt_one] at hlt; linarith

/-- The Dirichlet function is nowhere differentiable on $\mathbb{R}$ ($D_D = \emptyset$). -/
theorem differentiabilitySet_dirichletFun : differentiabilitySet dirichletFun = ∅ :=
  Set.eq_empty_of_subset_empty
    (continuitySet_dirichletFun ▸ differentiabilitySet_subset_continuitySet dirichletFun)

/-- Thomae's function $T : \mathbb{R} \to \mathbb{R}$ (Definition 2.10(iii)). -/
noncomputable def thomaeFun : ℝ → ℝ := Real.thomaeFunction

/-- Definitional equation for `thomaeFun`. -/
theorem thomaeFun_def : thomaeFun = Real.thomaeFunction := by ext x; simp only [thomaeFun]

/-- Pointwise evaluation of `thomaeFun`. -/
@[simp]
theorem thomaeFun_apply (x : ℝ) : thomaeFun x = Real.thomaeFunction x := by simp only [thomaeFun]

/-- Thomae's function is continuous precisely at the irrational numbers ($C_T = \mathbb{Q}^c$). -/
theorem continuitySet_thomaeFun : continuitySet thomaeFun = {x | Irrational x} := by
  ext x; simp only [mem_continuitySet_iff, thomaeFun_def, Real.continuousAt_thomaeFunction_iff,
    Set.mem_ofPred_eq]

/-- Thomae's function is nowhere differentiable on $\mathbb{R}$ ($D_T = \emptyset$). -/
theorem differentiabilitySet_thomaeFun : differentiabilitySet thomaeFun = ∅ := by
  ext x; simp only [mem_differentiabilitySet_iff, thomaeFun_def,
    Real.not_differentiableAt_thomaeFunction, Set.mem_empty_iff_false]

/-- The Cantor function $C : \mathbb{R} \to \mathbb{R}$ extended to $\mathbb{R}$
(Definition 2.10(i) and Remark 2.11). -/
noncomputable def cantorFun : ℝ → ℝ := TauCeti.cantorFunction

/-- Definitional equation for `cantorFun`. -/
theorem cantorFun_def : cantorFun = TauCeti.cantorFunction := by ext x; simp only [cantorFun]

/-- Pointwise evaluation of `cantorFun`. -/
@[simp]
theorem cantorFun_apply (x : ℝ) : cantorFun x = TauCeti.cantorFunction x := by simp only [cantorFun]

/-- The Cantor function is continuous everywhere on $\mathbb{R}$ ($C_C = \mathbb{R}$). -/
theorem continuitySet_cantorFun : continuitySet cantorFun = Set.univ := by
  ext x; simp only [mem_continuitySet_iff, cantorFun_def,
    TauCeti.continuous_cantorFunction.continuousAt, Set.mem_univ]

/-- The Cantor function is differentiable precisely off the ternary Cantor set
($D_C = C^c$). -/
theorem differentiabilitySet_cantorFun : differentiabilitySet cantorFun = cantorSetᶜ := by
  ext x; simpa only [mem_differentiabilitySet_iff, cantorFun_def] using
    (Set.ext_iff.mp differentiabilitySet_cantorFunction x)

/-- Weierstrass's nowhere-differentiable cosine series $W(x) = \sum_{n=0}^{\infty} 3^{-n}
\cos(21^n \pi x)$ (Definition 2.10(iv) and Remark 2.11). -/
noncomputable def weierstrassFun : ℝ → ℝ := Real.weierstrassCosineSeries (1 / 3) 21

/-- Definitional equation for `weierstrassFun`. -/
theorem weierstrassFun_def : weierstrassFun = Real.weierstrassCosineSeries (1 / 3) 21 := by
  ext x; simp only [weierstrassFun]

/-- Pointwise evaluation of `weierstrassFun`. -/
@[simp]
theorem weierstrassFun_apply (x : ℝ) :
    weierstrassFun x = Real.weierstrassCosineSeries (1 / 3) 21 x := by
  simp only [weierstrassFun]

/-- Weierstrass's function is continuous everywhere on $\mathbb{R}$ ($C_W = \mathbb{R}$). -/
theorem continuitySet_weierstrassFun : continuitySet weierstrassFun = Set.univ := by
  ext x; simp only [mem_continuitySet_iff, weierstrassFun_def,
    (Real.continuous_weierstrassCosineSeries (a := 1 / 3) 21 (by norm_num)).continuousAt,
    Set.mem_univ]

/-- Weierstrass's function is nowhere differentiable on $\mathbb{R}$ ($D_W = \emptyset$). -/
theorem differentiabilitySet_weierstrassFun : differentiabilitySet weierstrassFun = ∅ := by
  ext x
  have hpi : 1 + 3 * Real.pi / 2 < (1 / 3 : ℝ) * (21 : ℕ) := by
    have := Real.pi_lt_four; norm_num at *; linarith
  simpa only [mem_differentiabilitySet_iff, weierstrassFun_def, Nat.cast_ofNat,
    Set.mem_empty_iff_false, iff_false] using
    (Real.not_differentiableAt_weierstrassCosineSeries (a := 1 / 3) (b := 21)
      (by norm_num) (by norm_num) (by decide) hpi x)

/-! ### Triangular and Transformed Cosine Functions (Definition 2.12 & Remark 2.13) -/

/-- The triangular tent function $T^{(1)}_{a,b}(x) = \sqrt{3}\bigl(\frac{b-a}{2} -
|x - \frac{b+a}{2}|\bigr) \mathbf{1}_{[a,b]}(x)$ (Definition 2.12). -/
noncomputable def triangularFun (a b x : ℝ) : ℝ :=
  Set.indicator (Set.Icc a b) (fun t ↦ Real.sqrt 3 * ((b - a) / 2 - |t - (b + a) / 2|)) x

/-- Definitional equation for `triangularFun`. -/
theorem triangularFun_def (a b : ℝ) :
    triangularFun a b =
      Set.indicator (Set.Icc a b)
        (fun t ↦ Real.sqrt 3 * ((b - a) / 2 - |t - (b + a) / 2|)) := by
  ext x; simp only [triangularFun]

/-- Pointwise evaluation of `triangularFun`. -/
@[simp]
theorem triangularFun_apply (a b x : ℝ) :
    triangularFun a b x =
      Set.indicator (Set.Icc a b)
        (fun t ↦ Real.sqrt 3 * ((b - a) / 2 - |t - (b + a) / 2|)) x := by
  simp only [triangularFun]

/-- For `a ≤ b`, `triangularFun a b x` equals `max 0 (...)`. -/
theorem triangularFun_eq_max {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    triangularFun a b x = max 0 (Real.sqrt 3 * ((b - a) / 2 - |x - (b + a) / 2|)) := by
  rw [triangularFun_apply]
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx, max_eq_right]
    refine mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr ?_)
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · rw [Set.indicator_of_notMem hx, max_eq_left]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hlt : (b - a) / 2 < |x - (b + a) / 2| := by
      rcases hx with hxa | hbx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (sub_nonpos.mpr hlt.le)

/-- `triangularFun a b` vanishes outside `Set.Icc a b`. -/
theorem triangularFun_eq_zero_of_notMem {a b x : ℝ} (hx : x ∉ Set.Icc a b) :
    triangularFun a b x = 0 := by
  rw [triangularFun_apply]; exact Set.indicator_of_notMem hx _

/-- `triangularFun a b` is nonnegative everywhere. -/
theorem triangularFun_nonneg (a b x : ℝ) : 0 ≤ triangularFun a b x := by
  by_cases hab : a ≤ b
  · rw [triangularFun_eq_max hab]; exact le_max_left _ _
  · rw [triangularFun_apply, Set.Icc_eq_empty hab]; simp

/-- `triangularFun a b x` is bounded above by `Real.sqrt 3 * (b - a) / 2` for `a ≤ b`. -/
theorem triangularFun_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    triangularFun a b x ≤ Real.sqrt 3 * (b - a) / 2 := by
  rw [triangularFun_eq_max hab]
  refine max_le (by positivity) ?_
  have h1 : (b - a) / 2 - |x - (b + a) / 2| ≤ (b - a) / 2 := sub_le_self _ (abs_nonneg _)
  calc Real.sqrt 3 * ((b - a) / 2 - |x - (b + a) / 2|)
      ≤ Real.sqrt 3 * ((b - a) / 2) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3)
    _ = Real.sqrt 3 * (b - a) / 2 := by ring

/-- Left-half linear bound: for `a ≤ x`, `triangularFun a b x ≤ Real.sqrt 3 * (x - a)`. -/
theorem triangularFun_le_left {a b x : ℝ} (hab : a ≤ b) (hax : a ≤ x) :
    triangularFun a b x ≤ Real.sqrt 3 * (x - a) := by
  rw [triangularFun_eq_max hab]
  refine max_le (mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hax))
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3))
  linarith [neg_le_abs (x - (b + a) / 2)]

/-- Right-half linear bound: for `x ≤ b`, `triangularFun a b x ≤ Real.sqrt 3 * (b - x)`. -/
theorem triangularFun_le_right {a b x : ℝ} (hab : a ≤ b) (hxb : x ≤ b) :
    triangularFun a b x ≤ Real.sqrt 3 * (b - x) := by
  rw [triangularFun_eq_max hab]
  refine max_le (mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hxb))
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3))
  linarith [le_abs_self (x - (b + a) / 2)]

/-- For `a < b`, `triangularFun a b` is continuous everywhere on $\mathbb{R}$ (Remark 2.13). -/
theorem continuous_triangularFun {a b : ℝ} (hab : a < b) : Continuous (triangularFun a b) := by
  rw [funext (triangularFun_eq_max hab.le)]; fun_prop

private lemma triangularFun_eq_left_slope {a b x : ℝ} (hax : a ≤ x) (hxm : x ≤ (a + b) / 2) :
    triangularFun a b x = Real.sqrt 3 * (x - a) := by
  rw [triangularFun_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hax, by linarith⟩),
    abs_of_nonpos (by linarith : x - (b + a) / 2 ≤ 0)]; ring

private lemma triangularFun_eq_right_slope {a b x : ℝ} (hmx : (a + b) / 2 ≤ x) (hxb : x ≤ b) :
    triangularFun a b x = Real.sqrt 3 * (b - x) := by
  rw [triangularFun_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith, hxb⟩),
    abs_of_nonneg (by linarith : 0 ≤ x - (b + a) / 2)]; ring

/-- Left approach filter is finer than punctured neighborhood filter. -/
theorem nhdsWithin_lt_le_ne (x : ℝ) : (𝓝[<] x : Filter ℝ) ≤ 𝓝[≠] x :=
  nhdsWithin_mono x fun _ h ↦ ne_of_lt h

/-- Right approach filter is finer than punctured neighborhood filter. -/
theorem nhdsWithin_gt_le_ne (x : ℝ) : (𝓝[>] x : Filter ℝ) ≤ 𝓝[≠] x :=
  nhdsWithin_mono x fun _ h ↦ ne_of_gt h

/-- Distinct left and right slope limits preclude differentiability at `x`. -/
theorem not_differentiableAt_of_slope_ne {f : ℝ → ℝ} {x L₁ L₂ : ℝ}
    (hL : Tendsto (slope f x) (𝓝[<] x) (𝓝 L₁))
    (hR : Tendsto (slope f x) (𝓝[>] x) (𝓝 L₂)) (hne : L₁ ≠ L₂) :
    ¬ DifferentiableAt ℝ f x := by
  intro hd; have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  exact hne ((tendsto_nhds_unique (hsl.mono_left (nhdsWithin_lt_le_ne x)) hL).symm.trans
    (tendsto_nhds_unique (hsl.mono_left (nhdsWithin_gt_le_ne x)) hR))

/-- For `a < b`, `triangularFun a b` is not differentiable at the left endpoint `a`
(Remark 2.13). -/
theorem not_differentiableAt_triangularFun_left {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (triangularFun a b) a := by
  have ha0 : triangularFun a b a = 0 := by
    rw [triangularFun_eq_left_slope le_rfl (by linarith), sub_self, mul_zero]
  refine not_differentiableAt_of_slope_ne (L₁ := 0) (L₂ := Real.sqrt 3) ?_ ?_
    (ne_of_lt (Real.sqrt_pos.mpr (by norm_num)))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
    rw [slope_def_field, triangularFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hx h.1, ha0,
      sub_self, zero_div]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : a < (a + b) / 2)] with x hx
    rw [slope_def_field, triangularFun_eq_left_slope hx.1.le hx.2.le, ha0, sub_zero,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx.1.ne')]

/-- For `a < b`, `triangularFun a b` is not differentiable at the right endpoint `b`
(Remark 2.13). -/
theorem not_differentiableAt_triangularFun_right {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (triangularFun a b) b := by
  have hb0 : triangularFun a b b = 0 := by
    rw [triangularFun_eq_right_slope (by linarith) le_rfl, sub_self, mul_zero]
  refine not_differentiableAt_of_slope_ne (L₁ := -Real.sqrt 3) (L₂ := 0) ?_ ?_
    (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : (a + b) / 2 < b)] with x hx
    have hne : x - b ≠ 0 := sub_ne_zero.mpr hx.2.ne
    rw [slope_def_field, triangularFun_eq_right_slope hx.1.le hx.2.le, hb0, sub_zero]
    field_simp [hne]; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
    rw [slope_def_field, triangularFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hx h.2, hb0,
      sub_self, zero_div]

/-- For `a < b`, `triangularFun a b` is not differentiable at the midpoint `(a + b) / 2`. -/
theorem not_differentiableAt_triangularFun_mid {a b : ℝ} (hab : a < b) :
    ¬ DifferentiableAt ℝ (triangularFun a b) ((a + b) / 2) := by
  set m : ℝ := (a + b) / 2
  have hm_gt_a : a < m := by simp only [m]; linarith
  have hm_lt_b : m < b := by simp only [m]; linarith
  have hm : triangularFun a b m = Real.sqrt 3 * (m - a) :=
    triangularFun_eq_left_slope hm_gt_a.le le_rfl
  refine not_differentiableAt_of_slope_ne (L₁ := Real.sqrt 3) (L₂ := -Real.sqrt 3) ?_ ?_
    (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hm_gt_a] with x hx
    have hne : x - m ≠ 0 := sub_ne_zero.mpr hx.2.ne
    rw [slope_def_field, triangularFun_eq_left_slope hx.1.le hx.2.le, hm]; field_simp [hne]; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm_lt_b] with x hx
    have hne : x - m ≠ 0 := sub_ne_zero.mpr hx.1.ne'
    rw [slope_def_field, triangularFun_eq_right_slope hx.1.le hx.2.le, hm]
    have hm_def : m = (a + b) / 2 := rfl
    field_simp [hne]; rw [hm_def]; ring

/-- For `a < b`, `triangularFun a b` is differentiable at every point outside
`{a, (a + b) / 2, b}`. -/
theorem differentiabilitySet_triangularFun {a b : ℝ} (hab : a < b) :
    differentiabilitySet (triangularFun a b) = ({a, (a + b) / 2, b} : Set ℝ)ᶜ := by
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hd h ↦ ?_, fun hx ↦ ?_⟩
  · rcases h with rfl | rfl | rfl
    · exact not_differentiableAt_triangularFun_left hab hd
    · exact not_differentiableAt_triangularFun_mid hab hd
    · exact not_differentiableAt_triangularFun_right hab hd
  · push Not at hx; rcases hx with ⟨hxa, hxm, hxb⟩
    rcases lt_or_gt_of_ne hxa with hlt_a | hgt_a
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt_a] with y hy
      exact triangularFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hy h.1
    · rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
      · rcases lt_or_gt_of_ne hxm with hlt_m | hgt_m
        · refine (show DifferentiableAt ℝ (fun t ↦ Real.sqrt 3 * (t - a)) x by fun_prop)
            |>.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt_a hlt_m] with y hy
          exact triangularFun_eq_left_slope hy.1.le hy.2.le
        · refine (show DifferentiableAt ℝ (fun t ↦ Real.sqrt 3 * (b - t)) x by fun_prop)
            |>.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt_m hlt_b] with y hy
          exact triangularFun_eq_right_slope hy.1.le hy.2.le
      · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt_b] with y hy
        exact triangularFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hy h.2

/-- The transformed cosine function $T^{(2)}_{a,b}(x) = (b - a)(1 - \cos(2\pi \frac{x - a}{b - a}))
\mathbf{1}_{[a,b]}(x)$ (Definition 2.12). -/
noncomputable def transformedCosFun (a b x : ℝ) : ℝ :=
  Set.indicator (Set.Icc a b)
    (fun t ↦ (b - a) * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) x

/-- Definitional equation for `transformedCosFun`. -/
theorem transformedCosFun_def (a b : ℝ) :
    transformedCosFun a b =
      Set.indicator (Set.Icc a b)
        (fun t ↦ (b - a) * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) := by
  ext x; simp only [transformedCosFun]

/-- Pointwise evaluation of `transformedCosFun`. -/
@[simp]
theorem transformedCosFun_apply (a b x : ℝ) :
    transformedCosFun a b x =
      Set.indicator (Set.Icc a b)
        (fun t ↦ (b - a) * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) x := by
  simp only [transformedCosFun]

/-- `transformedCosFun a b` vanishes outside `Set.Icc a b`. -/
theorem transformedCosFun_eq_zero_of_notMem {a b x : ℝ} (hx : x ∉ Set.Icc a b) :
    transformedCosFun a b x = 0 := by
  rw [transformedCosFun_apply]; exact Set.indicator_of_notMem hx _

/-- `transformedCosFun a b` is nonnegative everywhere. -/
theorem transformedCosFun_nonneg (a b x : ℝ) : 0 ≤ transformedCosFun a b x := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [transformedCosFun_apply, Set.indicator_of_mem hx]
    exact mul_nonneg (sub_nonneg.mpr (hx.1.trans hx.2)) (sub_nonneg.mpr (Real.cos_le_one _))
  · rw [transformedCosFun_eq_zero_of_notMem hx]

/-- `transformedCosFun a b x` is bounded above by `2 * (b - a)` for `a ≤ b`. -/
theorem transformedCosFun_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    transformedCosFun a b x ≤ 2 * (b - a) := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [transformedCosFun_apply, Set.indicator_of_mem hx]
    have hcos : 1 - Real.cos (2 * Real.pi * ((x - a) / (b - a))) ≤ 2 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * ((x - a) / (b - a)))]
    nlinarith [sub_nonneg.mpr hab]
  · rw [transformedCosFun_eq_zero_of_notMem hx]; linarith

/-- Elementary trigonometric bound $1 - \cos \theta \le \theta^2 / 2$. -/
theorem one_sub_cos_le_sq_half (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2), sq_abs (Real.sin (θ / 2)),
      sq_abs (θ / 2)]
  rw [show θ = 2 * (θ / 2) by ring, h1]; linarith [show (θ / 2) ^ 2 = θ ^ 2 / 4 by ring]

/-- Strict inequality $\cos \theta < 1$ on $(0, 2\pi)$. -/
theorem cos_lt_one_of_pos_of_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show θ = 2 * (θ / 2) by ring, h1]; nlinarith

/-- The repaired transformed cosine function $\widetilde{T}^{(2)}_{a,b}(x) = (b - a)^2
(1 - \cos(2\pi \frac{x - a}{b - a})) \mathbf{1}_{[a,b]}(x)$ with quadratic length scaling
so that $D_{g_C} = C_{\mathrm{per}}$. -/
noncomputable def repairedTransformedCosFun (a b x : ℝ) : ℝ :=
  Set.indicator (Set.Icc a b)
    (fun t ↦ (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) x

/-- Definitional equation for `repairedTransformedCosFun`. -/
theorem repairedTransformedCosFun_def (a b : ℝ) :
    repairedTransformedCosFun a b =
      Set.indicator (Set.Icc a b)
        (fun t ↦ (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) := by
  ext x; simp only [repairedTransformedCosFun]

/-- Pointwise evaluation of `repairedTransformedCosFun`. -/
@[simp]
theorem repairedTransformedCosFun_apply (a b x : ℝ) :
    repairedTransformedCosFun a b x =
      Set.indicator (Set.Icc a b)
        (fun t ↦ (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) x := by
  simp only [repairedTransformedCosFun]

/-- `repairedTransformedCosFun a b` vanishes outside `Set.Icc a b`. -/
theorem repairedTransformedCosFun_eq_zero_of_notMem {a b x : ℝ} (hx : x ∉ Set.Icc a b) :
    repairedTransformedCosFun a b x = 0 := by
  rw [repairedTransformedCosFun_apply]; exact Set.indicator_of_notMem hx _

/-- `repairedTransformedCosFun a b` is nonnegative everywhere. -/
theorem repairedTransformedCosFun_nonneg (a b x : ℝ) : 0 ≤ repairedTransformedCosFun a b x := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [repairedTransformedCosFun_apply, Set.indicator_of_mem hx]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _))
  · rw [repairedTransformedCosFun_eq_zero_of_notMem hx]

private lemma repairedTransformedCosFun_symm (a b x : ℝ) :
    repairedTransformedCosFun a b (a + b - x) = repairedTransformedCosFun a b x := by
  rw [repairedTransformedCosFun_apply, repairedTransformedCosFun_apply]
  by_cases hx : x ∈ Set.Icc a b
  · have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have harg : 2 * Real.pi * ((a + b - x - a) / (b - a)) =
          2 * Real.pi - 2 * Real.pi * ((x - a) / (b - a)) := by field_simp [hba]; ring
      rw [harg, Real.cos_two_pi_sub]
  · have hx' : a + b - x ∉ Set.Icc a b := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

/-- Quadratic upper bound near the left endpoint:
`repairedTransformedCosFun a b x ≤ 2 * Real.pi ^ 2 * (x - a) ^ 2`. -/
theorem repairedTransformedCosFun_le_sq_left {a b : ℝ} (hab : a < b) (x : ℝ) :
    repairedTransformedCosFun a b x ≤ 2 * Real.pi ^ 2 * (x - a) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hx : x ∈ Set.Icc a b
  · rw [repairedTransformedCosFun_apply, Set.indicator_of_mem hx]
    calc (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((x - a) / (b - a))))
        ≤ (b - a) ^ 2 * ((2 * Real.pi * ((x - a) / (b - a))) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (one_sub_cos_le_sq_half _) (sq_nonneg _)
      _ = 2 * Real.pi ^ 2 * (x - a) ^ 2 := by field_simp [hba.ne']
  · rw [repairedTransformedCosFun_eq_zero_of_notMem hx]; positivity

/-- Quadratic upper bound near the right endpoint:
`repairedTransformedCosFun a b x ≤ 2 * Real.pi ^ 2 * (x - b) ^ 2`. -/
theorem repairedTransformedCosFun_le_sq_right {a b : ℝ} (hab : a < b) (x : ℝ) :
    repairedTransformedCosFun a b x ≤ 2 * Real.pi ^ 2 * (x - b) ^ 2 := by
  rw [← repairedTransformedCosFun_symm]
  have h1 := repairedTransformedCosFun_le_sq_left hab (a + b - x)
  rwa [show a + b - x - a = -(x - b) by ring, neg_sq] at h1

/-- For `a < b`, `repairedTransformedCosFun a b` has derivative `0` at the left endpoint `a`. -/
theorem hasDerivAt_repairedTransformedCosFun_left {a b : ℝ} (hab : a < b) :
    HasDerivAt (repairedTransformedCosFun a b) 0 a := by
  have ha0 : repairedTransformedCosFun a b a = 0 := by
    rw [repairedTransformedCosFun_apply, Set.indicator_of_mem (Set.left_mem_Icc.mpr hab.le)]; simp
  rw [hasDerivAt_iff_tendsto_slope]
  have hleft : Tendsto (slope (repairedTransformedCosFun a b) a) (𝓝[<] a) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
    rw [slope_def_field, repairedTransformedCosFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hx h.1,
      ha0, sub_self, zero_div]
  have hright : Tendsto (slope (repairedTransformedCosFun a b) a) (𝓝[>] a) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
    refine ⟨ε / (2 * Real.pi ^ 2), by positivity, fun x (hx : a < x) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
    have hpos_xa : 0 < x - a := sub_pos.mpr hx
    rw [Real.dist_eq, sub_zero, slope_def_field, ha0, sub_zero,
      abs_of_nonneg (div_nonneg (repairedTransformedCosFun_nonneg a b x) hpos_xa.le)]
    calc repairedTransformedCosFun a b x / (x - a)
        ≤ (2 * Real.pi ^ 2 * (x - a) ^ 2) / (x - a) :=
          div_le_div_of_nonneg_right (repairedTransformedCosFun_le_sq_left hab x) hpos_xa.le
      _ = 2 * Real.pi ^ 2 * (x - a) := by field_simp [hpos_xa.ne']
      _ < 2 * Real.pi ^ 2 * (ε / (2 * Real.pi ^ 2)) := mul_lt_mul_of_pos_left hdist hpi
      _ = ε := by field_simp [hpi.ne']
  rw [← Iio_union_Ioi, nhdsWithin_union]; exact Tendsto.sup hleft hright

/-- For `a < b`, `repairedTransformedCosFun a b` has derivative `0` at the right endpoint `b`. -/
theorem hasDerivAt_repairedTransformedCosFun_right {a b : ℝ} (hab : a < b) :
    HasDerivAt (repairedTransformedCosFun a b) 0 b := by
  have ha_eq : a + b - b = a := by ring
  have h1 : HasDerivAt (repairedTransformedCosFun a b) 0 (a + b - b) :=
    ha_eq.symm ▸ hasDerivAt_repairedTransformedCosFun_left hab
  simpa only [repairedTransformedCosFun_symm, zero_mul] using
    (show HasDerivAt (fun x : ℝ ↦ repairedTransformedCosFun a b (a + b - x)) (0 * -1) b from
      h1.comp b ((hasDerivAt_id b).const_sub (a + b)))

/-- For `a < b`, `repairedTransformedCosFun a b` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_repairedTransformedCosFun {a b : ℝ} (hab : a < b) :
    Differentiable ℝ (repairedTransformedCosFun a b) := by
  intro x; rcases lt_trichotomy x a with hxa | rfl | hax
  · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxa] with y hy
    exact repairedTransformedCosFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hy h.1
  · exact (hasDerivAt_repairedTransformedCosFun_left hab).differentiableAt
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have hev : repairedTransformedCosFun a b =ᶠ[𝓝 x]
          fun t ↦ (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a)))) := by
        filter_upwards [Ioo_mem_nhds hax hxb] with y hy
        rw [repairedTransformedCosFun_apply,
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1.le, hy.2.le⟩)]
      exact (show DifferentiableAt ℝ
        (fun t ↦ (b - a) ^ 2 * (1 - Real.cos (2 * Real.pi * ((t - a) / (b - a))))) x by
        fun_prop).congr_of_eventuallyEq hev
    · exact (hasDerivAt_repairedTransformedCosFun_right hab).differentiableAt
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hbx] with y hy
      exact repairedTransformedCosFun_eq_zero_of_notMem fun h ↦ not_le_of_gt hy h.2

end Papers.arxiv_2308_06297
