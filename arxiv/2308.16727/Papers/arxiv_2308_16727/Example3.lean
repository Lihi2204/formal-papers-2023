module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import Papers.arxiv_2308_16727.Example3PositiveHalf
public import Papers.arxiv_2308_16727.Example3Profiles
public import Papers.arxiv_2308_16727.TwoSidedClosure

import PaperLib.Probability.ExtremeValue.Subexponential.DensityChar
import Papers.arxiv_2308_16727.PiecewiseLinearHelpers

/-!
# Example 3 ($f \in \mathcal{L} \cap \mathcal{S}^c$, $g \in \mathcal{S}$,
  $f \ast g \in \mathcal{L} \cap \mathcal{S}$) for `arXiv:2308.16727`

Completes Section 3 (Example 3) of Muneya Matsui and Toshiro Watanabe, *On convolution closure
properties of subexponentiality approaching from densities* (`arXiv:2308.16727`), combining the
positive-half constructions in `Example3Profiles` and `Example3PositiveHalf` with two-sided
closure results in `TwoSidedClosure`:

1. **Two-sided non-subexponentiality via Lemma 3**: choosing $f_- = \mathrm{ex3FMinus}$ via
   `lem_ani_R` yields a two-sided density $f = p\,\mathrm{ex3FPlus}\,\varepsilon + (1 - p) f_-$
   with $f \in \mathcal{L} \cap \mathcal{S}^c$.
2. **Subexponential right-half mixture and convolution closure via Lemma 4**:
   $g = \mathrm{ex3G}\,\varepsilon \in \mathcal{S}$ has tails incomparable with $f$, the convex
   mixture $h = q f + (1 - q) g$ satisfies $h(x) = c_h\,\mathrm{ex3H}(x)$ on $[0, \infty)$ with
   $\mathrm{ex3H} \in \mathcal{S} \cap \mathcal{A}$, hence $h \in \mathcal{S} \cap \mathcal{D}$ by
   Foss–Korshunov–Zachary Lemma 4.13 (`isSubexpDensity_of_pos_part_of_isAlmostDecreasing`), and
   `lem_conv_sum_R_subexp_of_mixture` / `lem_conv_sum_R_asymp_of_mixture` conclude
   $f \ast g \in \mathcal{L} \cap \mathcal{S}$ with $(f \ast g)(x) / (f(x) + g(x)) \to 1$.

## Main declarations

* `ex3F`, `ex3F_def`, `ex3FMinus`, `ex3FMinus_def`, `isNegProbDensity_ex3FMinus`,
  `not_isSubexpDensity_ex3F_ex3FMinus`, `ex3MixQ`, `ex3MixQ_def`, `ex3HMix`, `ex3HMix_def`,
  `ex3MixQ_mem_Ioo`, `isProbDensity_ex3F`, `isLongTailedFn_ex3F`, `ex3HMix_eq_mul_ex3H`,
  `isProbDensity_ex3HMix`, `isAlmostDecreasing_ex3HMix`, `isSubexpDensity_ex3HMix`,
  `isProbDensity_conv_ex3F_ex3G`, `isSubexpDensity_conv_ex3F_ex3G`,
  `isLongTailedFn_conv_ex3F_ex3G`, `tendsto_conv_ex3F_ex3G_div`, `ex3F_not_little_o_ex3G`,
  `ex3G_not_little_o_ex3F`, and the combined headline theorem `example3`.

## Source correspondence

Corresponds to Section 3, Example 3 (`main.tex`, lines 1134–1140, 1241–1244, 1329–1343) and
Section 3 introductory remarks (`main.tex`, lines 653–670) of
`main.tex` (`arXiv:2308.16727`).

## Formalization Notes

See `Example3Profiles.lean` and `Example3PositiveHalf.lean` for typographical notes in the
construction and positive-half proofs; all two-sided Example 3 theorems hold as stated.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### Two-Sided Construction, Mixture, Convolution Closure, and Headline Theorem -/

section TwoSidedAndConvolution

/-- Two-sided convex mixture density `f(x) = p * ex3FPlus ε x + (1 - p) * fMinus x`. -/
noncomputable def ex3F (ε p : ℝ) (fMinus : ℝ → ℝ) (x : ℝ) : ℝ :=
  p * ex3FPlus ε x + (1 - p) * fMinus x

theorem ex3F_def (ε p : ℝ) (fMinus : ℝ → ℝ) (x : ℝ) :
    ex3F ε p fMinus x = p * ex3FPlus ε x + (1 - p) * fMinus x := by rfl

/-- Negative-half density `f_-` produced by Lemma 3 (`lem_ani_R`) applied to
`ex3FPlus ε ∈ 𝒮 ∩ 𝒟^c` so that `p * ex3FPlus ε + (1 - p) * f_- ∉ 𝒮`. -/
noncomputable def ex3FMinus {ε p : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) : ℝ → ℝ :=
  Classical.choose (lem_ani_R (isPosProbDensity_ex3FPlus hε0.le)
    (isSubexpDensity_ex3FPlus hε0.le hε23) (not_isAlmostDecreasing_ex3FPlus hε0) hp)

theorem ex3FMinus_def {ε p : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ex3FMinus hε0 hε23 hp = Classical.choose (lem_ani_R (isPosProbDensity_ex3FPlus hε0.le)
      (isSubexpDensity_ex3FPlus hε0.le hε23) (not_isAlmostDecreasing_ex3FPlus hε0) hp) := by rfl

/-- `ex3FMinus` is a negative-half probability density. -/
theorem isNegProbDensity_ex3FMinus {ε p : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) : IsNegProbDensity (ex3FMinus hε0 hε23 hp) :=
  (ex3FMinus_def hε0 hε23 hp).symm ▸ (Classical.choose_spec (lem_ani_R
    (isPosProbDensity_ex3FPlus hε0.le) (isSubexpDensity_ex3FPlus hε0.le hε23)
    (not_isAlmostDecreasing_ex3FPlus hε0) hp)).1

/-- With `ex3FMinus`, the two-sided mixture `ex3F ε p (ex3FMinus ...)` is not subexponential. -/
theorem not_isSubexpDensity_ex3F_ex3FMinus {ε p : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) : ¬ IsSubexpDensity (ex3F ε p (ex3FMinus hε0 hε23 hp)) :=
  (Classical.choose_spec (lem_ani_R (isPosProbDensity_ex3FPlus hε0.le)
    (isSubexpDensity_ex3FPlus hε0.le hε23) (not_isAlmostDecreasing_ex3FPlus hε0) hp)).2

/-- Convex mixture weight `q = (∫ ex3RawFPlus ε) / (∫ ex3RawFPlus ε + p * ∫ ex3RawG ε)`. -/
noncomputable def ex3MixQ (ε p : ℝ) : ℝ :=
  (∫ t, ex3RawFPlus ε t) / ((∫ t, ex3RawFPlus ε t) + p * (∫ t, ex3RawG ε t))

theorem ex3MixQ_def (ε p : ℝ) :
    ex3MixQ ε p = (∫ t, ex3RawFPlus ε t) / ((∫ t, ex3RawFPlus ε t) + p * (∫ t, ex3RawG ε t)) :=
  by rfl

/-- Mixture density `h(x) = q * f(x) + (1 - q) * ex3G ε x`. -/
noncomputable def ex3HMix (ε p : ℝ) (fMinus : ℝ → ℝ) (x : ℝ) : ℝ :=
  ex3MixQ ε p * ex3F ε p fMinus x + (1 - ex3MixQ ε p) * ex3G ε x

theorem ex3HMix_def (ε p : ℝ) (fMinus : ℝ → ℝ) (x : ℝ) :
    ex3HMix ε p fMinus x = ex3MixQ ε p * ex3F ε p fMinus x + (1 - ex3MixQ ε p) * ex3G ε x := by
  rfl

/-- The convex mixture weight `ex3MixQ ε p` lies strictly in `(0, 1)` for `0 ≤ ε` and `0 < p`. -/
theorem ex3MixQ_mem_Ioo {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) : ex3MixQ ε p ∈ Ioo (0 : ℝ) 1 := by
  have hf := integral_ex3RawFPlus_pos hε
  have hg := integral_ex3RawG_pos hε
  rw [ex3MixQ_def]
  exact ⟨div_pos hf (by positivity), (div_lt_one (by positivity)).mpr (by nlinarith)⟩

private lemma ex3HMix_const_pos {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) :
    0 < 2 * p * (∫ t, ex3RawH t) / ((∫ t, ex3RawFPlus ε t) + p * (∫ t, ex3RawG ε t)) :=
  div_pos (mul_pos (mul_pos zero_lt_two hp) integral_ex3RawH_pos)
    (add_pos (integral_ex3RawFPlus_pos hε) (mul_pos hp (integral_ex3RawG_pos hε)))

/-- For any negative-half probability density `fMinus`, `ex3F ε p fMinus` is a probability density
on `ℝ` (`0 ≤ ε`, `p ∈ [0, 1]`). -/
theorem isProbDensity_ex3F {ε p : ℝ} (hε : 0 ≤ ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) : IsProbDensity (ex3F ε p fMinus) :=
  isProbDensity_convex_comb (isPosProbDensity_ex3FPlus hε).isProbDensity
    hfMinus.isProbDensity hp0 hp1

/-- For any negative-half probability density `fMinus`, `ex3F ε p fMinus` belongs to `ℒ` when
`0 ≤ ε < 2 / 3` and `p ∈ (0, 1)`. -/
theorem isLongTailedFn_ex3F {ε p : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3) (hp : p ∈ Ioo (0 : ℝ) 1)
    {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) : IsLongTailedFn (ex3F ε p fMinus) := by
  have hprob := isProbDensity_ex3F hε0 hp.1.le hp.2.le hfMinus
  refine IsLongTailedFn.of_isEquivalent hprob.measurable hprob.nonneg
    (isLongTailedFn_ex3FPlus hε0 hε23) hp.1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
  rw [ex3F_def, hfMinus.eq_zero_of_nonneg hx0, mul_zero, add_zero,
    mul_div_cancel_right₀ _ (ex3FPlus_pos hε0 hx0).ne']

/-- On `[0, ∞)`, `ex3HMix ε p fMinus` is a constant positive multiple of `ex3H`. -/
theorem ex3HMix_eq_mul_ex3H {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) {fMinus : ℝ → ℝ}
    (hfMinus : IsNegProbDensity fMinus) {x : ℝ} (hx : 0 ≤ x) :
    ex3HMix ε p fMinus x =
      (2 * p * (∫ t, ex3RawH t) /
        ((∫ t, ex3RawFPlus ε t) + p * (∫ t, ex3RawG ε t))) * ex3H x := by
  have hf := integral_ex3RawFPlus_pos hε
  have hg := integral_ex3RawG_pos hε
  have hh := integral_ex3RawH_pos
  have hden : (∫ t, ex3RawFPlus ε t) + p * (∫ t, ex3RawG ε t) ≠ 0 := by positivity
  rw [ex3HMix_def, ex3MixQ_def, ex3F_def, hfMinus.eq_zero_of_nonneg hx, mul_zero, add_zero,
    ex3FPlus_def, ex3G_def, ex3H_def, normalizeDensity_def, normalizeDensity_def,
    normalizeDensity_def, ← ex3RawFPlus_add_ex3RawG_div_two ε x]
  field_simp [hf.ne', hg.ne', hh.ne', hden]; ring

/-- `ex3HMix ε p fMinus` is a probability density on `ℝ`. -/
theorem isProbDensity_ex3HMix {ε p : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Ioo (0 : ℝ) 1) {fMinus : ℝ → ℝ}
    (hfMinus : IsNegProbDensity fMinus) : IsProbDensity (ex3HMix ε p fMinus) :=
  isProbDensity_convex_comb (isProbDensity_ex3F hε hp.1.le hp.2.le hfMinus)
    (isPosProbDensity_ex3G hε).isProbDensity
    (ex3MixQ_mem_Ioo hε hp.1).1.le (ex3MixQ_mem_Ioo hε hp.1).2.le

/-- `ex3HMix ε p fMinus` is almost decreasing (`ex3HMix ε p fMinus ∈ 𝒟`). -/
theorem isAlmostDecreasing_ex3HMix {ε p : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Ioo (0 : ℝ) 1)
    {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) :
    IsAlmostDecreasing (ex3HMix ε p fMinus) := by
  refine IsAlmostDecreasing.of_antitoneOn (isProbDensity_ex3HMix hε hp hfMinus).nonneg
    zero_lt_one fun x hx y hy hxy ↦ ?_
  rw [ex3HMix_eq_mul_ex3H hε hp.1 hfMinus (zero_le_one.trans hx),
    ex3HMix_eq_mul_ex3H hε hp.1 hfMinus (zero_le_one.trans hy)]
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_ex3H (zero_le_one.trans hx) (zero_le_one.trans hy) hxy)
    (ex3HMix_const_pos hε hp.1).le

/-- `ex3HMix ε p fMinus` is subexponential (`ex3HMix ε p fMinus ∈ 𝒮`) by Foss–Korshunov–Zachary
Lemma 4.13 (`isSubexpDensity_of_pos_part_of_isAlmostDecreasing`). -/
theorem isSubexpDensity_ex3HMix {ε p : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Ioo (0 : ℝ) 1) {fMinus : ℝ → ℝ}
    (hfMinus : IsNegProbDensity fMinus) : IsSubexpDensity (ex3HMix ε p fMinus) :=
  isSubexpDensity_of_pos_part_of_isAlmostDecreasing
    (isProbDensity_ex3HMix hε hp hfMinus) (isAlmostDecreasing_ex3HMix hε hp hfMinus)
    isPosProbDensity_ex3H isSubexpDensity_ex3H (ex3HMix_const_pos hε hp.1)
    (fun _ hx ↦ ex3HMix_eq_mul_ex3H hε hp.1 hfMinus hx)

/-- Convolution density `ex3F ε p fMinus ⋆ ex3G ε` is a probability density on `ℝ`. -/
theorem isProbDensity_conv_ex3F_ex3G {ε p : ℝ} (hε : 0 ≤ ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) :
    IsProbDensity (ex3F ε p fMinus ⋆ ex3G ε) :=
  isProbDensity_convolution (isProbDensity_ex3F hε hp0 hp1 hfMinus)
    (isPosProbDensity_ex3G hε).isProbDensity

/-- Convolution density `ex3F ε p fMinus ⋆ ex3G ε` is subexponential (`∈ 𝒮`) for `0 ≤ ε < 2 / 3`,
`p ∈ (0, 1)`, and any negative-half density `fMinus`. -/
theorem isSubexpDensity_conv_ex3F_ex3G {ε p : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) :
    IsSubexpDensity (ex3F ε p fMinus ⋆ ex3G ε) :=
  lem_conv_sum_R_subexp_of_mixture (isProbDensity_ex3F hε0 hp.1.le hp.2.le hfMinus)
    (isPosProbDensity_ex3G hε0).isProbDensity (isLongTailedFn_ex3F hε0 hε23 hp hfMinus)
    (isLongTailedFn_ex3G hε0) (ex3MixQ_mem_Ioo hε0 hp.1)
    (isSubexpDensity_ex3HMix hε0 hp hfMinus) (Or.inl (isAlmostDecreasing_ex3HMix hε0 hp hfMinus))

/-- Convolution density `ex3F ε p fMinus ⋆ ex3G ε` belongs to `ℒ` when `0 ≤ ε < 2 / 3` and
`p ∈ (0, 1)`. -/
theorem isLongTailedFn_conv_ex3F_ex3G {ε p : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) :
    IsLongTailedFn (ex3F ε p fMinus ⋆ ex3G ε) :=
  (isSubexpDensity_iff.mp (isSubexpDensity_conv_ex3F_ex3G hε0 hε23 hp hfMinus)).2.1

/-- Tail equivalence `(ex3F ε p fMinus ⋆ ex3G ε) x / (ex3F ε p fMinus x + ex3G ε x) → 1` as
`x → ∞`. -/
theorem tendsto_conv_ex3F_ex3G_div {ε p : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3)
    (hp : p ∈ Ioo (0 : ℝ) 1) {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus) :
    Tendsto (fun x ↦ (ex3F ε p fMinus ⋆ ex3G ε) x / (ex3F ε p fMinus x + ex3G ε x))
      atTop (𝓝 1) :=
  lem_conv_sum_R_asymp_of_mixture (isProbDensity_ex3F hε0 hp.1.le hp.2.le hfMinus)
    (isPosProbDensity_ex3G hε0).isProbDensity (isLongTailedFn_ex3F hε0 hε23 hp hfMinus)
    (isLongTailedFn_ex3G hε0) (ex3MixQ_mem_Ioo hε0 hp.1)
    (isSubexpDensity_ex3HMix hε0 hp hfMinus)

private lemma ex3F_div_ex3G_at_ex3A (ε p : ℝ) {fMinus : ℝ → ℝ} (hfMinus : IsNegProbDensity fMinus)
    {n : ℕ} (hn : 4 ≤ n) :
    ex3F ε p fMinus (ex3A n) / ex3G ε (ex3A n) =
      p * (∫ t, ex3RawFPlus ε t)⁻¹ / (∫ t, ex3RawG ε t)⁻¹ := by
  have hpos : 0 < ex3V n := ex3V_pos (by omega)
  rw [ex3F_def, hfMinus.eq_zero_of_nonneg (ex3A_pos n).le, mul_zero, add_zero,
    ex3FPlus_def, ex3G_def, normalizeDensity_def, normalizeDensity_def,
    ex3RawFPlus_ex3A ε hn, ex3RawG_ex3A ε hn, ← mul_assoc, mul_div_mul_right _ _ hpos.ne']

/-- Tail non-domination: `ex3F ε p fMinus` is not `o(ex3G ε)` as `x → ∞`. -/
theorem ex3F_not_little_o_ex3G {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) {fMinus : ℝ → ℝ}
    (hfMinus : IsNegProbDensity fMinus) :
    ¬ Tendsto (fun x ↦ ex3F ε p fMinus x / ex3G ε x) atTop (𝓝 0) := by
  intro h0
  have hf := integral_ex3RawFPlus_pos hε
  have hg := integral_ex3RawG_pos hε
  exact (by positivity : p * (∫ t, ex3RawFPlus ε t)⁻¹ / (∫ t, ex3RawG ε t)⁻¹ ≠ 0)
    (tendsto_nhds_unique tendsto_const_nhds
      ((h0.comp (tendsto_ex3A_atTop.comp (tendsto_add_atTop_nat 4))).congr
        fun n ↦ ex3F_div_ex3G_at_ex3A ε p hfMinus (by omega)))

/-- Tail non-domination: `ex3G ε` is not `o(ex3F ε p fMinus)` as `x → ∞`. -/
theorem ex3G_not_little_o_ex3F {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) {fMinus : ℝ → ℝ}
    (hfMinus : IsNegProbDensity fMinus) :
    ¬ Tendsto (fun x ↦ ex3G ε x / ex3F ε p fMinus x) atTop (𝓝 0) := by
  intro h0
  have hf := integral_ex3RawFPlus_pos hε
  have hg := integral_ex3RawG_pos hε
  refine (by positivity : (∫ t, ex3RawG ε t)⁻¹ / (p * (∫ t, ex3RawFPlus ε t)⁻¹) ≠ 0)
    (tendsto_nhds_unique tendsto_const_nhds
      ((h0.comp (tendsto_ex3A_atTop.comp (tendsto_add_atTop_nat 4))).congr fun n ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [← inv_div, ex3F_div_ex3G_at_ex3A ε p hfMinus (by omega), inv_div]

/-- **Combined Example 3 theorem** (`ε ∈ (0, 2 / 3)`, `p ∈ (0, 1)`): there exists a negative-half
probability density `fMinus` such that `f := ex3F ε p fMinus ∈ ℒ ∩ 𝒮^c` and
`g := ex3G ε ∈ 𝒮` are probability densities on `ℝ` whose right tails do not dominate each
other, while their convolution `f ⋆ g` belongs to `ℒ ∩ 𝒮` and satisfies
`(f ⋆ g)(x) / (f(x) + g(x)) → 1` as `x → ∞`. -/
theorem example3 {ε p : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ fMinus : ℝ → ℝ, IsNegProbDensity fMinus ∧
      IsProbDensity (ex3F ε p fMinus) ∧ IsLongTailedFn (ex3F ε p fMinus) ∧
      ¬ IsSubexpDensity (ex3F ε p fMinus) ∧
      IsPosProbDensity (ex3G ε) ∧ IsLongTailedFn (ex3G ε) ∧ IsSubexpDensity (ex3G ε) ∧
      ¬ Tendsto (fun x ↦ ex3F ε p fMinus x / ex3G ε x) atTop (𝓝 0) ∧
      ¬ Tendsto (fun x ↦ ex3G ε x / ex3F ε p fMinus x) atTop (𝓝 0) ∧
      IsProbDensity (ex3F ε p fMinus ⋆ ex3G ε) ∧
      IsLongTailedFn (ex3F ε p fMinus ⋆ ex3G ε) ∧
      IsSubexpDensity (ex3F ε p fMinus ⋆ ex3G ε) ∧
      Tendsto (fun x ↦ (ex3F ε p fMinus ⋆ ex3G ε) x /
        (ex3F ε p fMinus x + ex3G ε x)) atTop (𝓝 1) :=
  have hfMinus := isNegProbDensity_ex3FMinus hε0 hε23 hp
  ⟨ex3FMinus hε0 hε23 hp, hfMinus, isProbDensity_ex3F hε0.le hp.1.le hp.2.le hfMinus,
    isLongTailedFn_ex3F hε0.le hε23 hp hfMinus, not_isSubexpDensity_ex3F_ex3FMinus hε0 hε23 hp,
    isPosProbDensity_ex3G hε0.le, isLongTailedFn_ex3G hε0.le, isSubexpDensity_ex3G hε0.le,
    ex3F_not_little_o_ex3G hε0.le hp.1 hfMinus, ex3G_not_little_o_ex3F hε0.le hp.1 hfMinus,
    isProbDensity_conv_ex3F_ex3G hε0.le hp.1.le hp.2.le hfMinus,
    isLongTailedFn_conv_ex3F_ex3G hε0.le hε23 hp hfMinus,
    isSubexpDensity_conv_ex3F_ex3G hε0.le hε23 hp hfMinus,
    tendsto_conv_ex3F_ex3G_div hε0.le hε23 hp hfMinus⟩

end TwoSidedAndConvolution

end Papers.arxiv_2308_16727
