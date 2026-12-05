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

import PaperLib.Probability.ExtremeValue.Subexponential.LongTailed
import PaperLib.Probability.ExtremeValue.Subexponential.DensityChar

/-!
# Positive-Half Subexponential Closure Properties for `arXiv:2308.16727`

Formalizes the positive-half ($\mathbb{R}_+$) closure results for the subexponential density class
$\mathcal{S}$ from Section 2.1 of Muneya Matsui and Toshiro Watanabe, *On convolution closure
properties of subexponentiality approaching from densities* (`arXiv:2308.16727`):

1. **Mixture–convolution equivalence** for positive-half long-tailed densities $f, g \in
   \mathcal{L}$: $f \ast g \in \mathcal{S}$ holds if and only if some (equivalently, every)
   strict convex mixture $p f + (1 - p) g$ ($p \in (0, 1)$) belongs to $\mathcal{S}$, in which case
   $(f \ast g)(x) \sim f(x) + g(x)$; and when $f, g \in \mathcal{S}$, $f \ast g \in \mathcal{S}$ is
   equivalent to $(f \ast g)(x) \sim f(x) + g(x)$.
2. **Tail-dominance preservation** for positive-half densities $f, g$ with $f \in \mathcal{L}$ and
   $g(x) = o(f(x))$ (without assuming $g \in \mathcal{L}$): $f \ast g \in \mathcal{S}$ holds if and
   only if $f \in \mathcal{S}$ (with $(f \ast g)(x) \sim f(x)$ in that case), and under the
   middle-integral negligibility condition for an insensitivity function $\alpha$ of $f$,
   $f \in \mathcal{L} \setminus \mathcal{S}$ is equivalent to
   $f \ast g \in \mathcal{L} \setminus \mathcal{S}$ with $(f \ast g)(x) \sim f(x)$.

## Main declarations

* **Mixture–convolution equivalence on $\mathbb{R}_+$**:
  `lem_conv_sum_asymp_of_subexp`, `lem_conv_sum_mixture_of_subexp`,
  `lem_conv_sum_subexp_of_mixture`, `lem_conv_sum_i`, `lem_conv_sum_ii`.
* **Tail-dominance preservation on $\mathbb{R}_+$**:
  `lem_conv_rplus_i`, `lem_conv_rplus_ii`.

## Source correspondence

Corresponds to Section 2.1 (,
, , lines 501–539) and Section 4 proofs
(lines 1547–1780) of `main.tex` (`arXiv:2308.16727`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Ratio-Combination and Middle-Integral Helpers for Long-Tailed Densities -/

section PositiveHalfHelpers

variable {f g u v α : ℝ → ℝ}

private lemma tendsto_add_div_add_one
    (hu : Tendsto (fun x ↦ u x / f x) atTop (𝓝 1))
    (hv : Tendsto (fun x ↦ v x / g x) atTop (𝓝 1))
    (hf : ∀ᶠ x in atTop, 0 < f x) (hg : ∀ᶠ x in atTop, 0 < g x) :
    Tendsto (fun x ↦ (u x + v x) / (f x + g x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((hf.and hg).and
    ((hu.eventually (Metric.ball_mem_nhds 1 (half_pos hε))).and
      (hv.eventually (Metric.ball_mem_nhds 1 (half_pos hε))))))
  refine ⟨M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨⟨hfx, hgx⟩, ⟨hux, hvx⟩⟩
  rw [Real.dist_eq, abs_lt] at hux hvx ⊢
  have hu1 : (1 - ε / 2) * f x < u x := (lt_div_iff₀ hfx).mp (by linarith)
  have hu2 : u x < (1 + ε / 2) * f x := (div_lt_iff₀ hfx).mp (by linarith)
  have hv1 : (1 - ε / 2) * g x < v x := (lt_div_iff₀ hgx).mp (by linarith)
  have hv2 : v x < (1 + ε / 2) * g x := (div_lt_iff₀ hgx).mp (by linarith)
  have hlo : 1 - ε / 2 < (u x + v x) / (f x + g x) :=
    (lt_div_iff₀ (add_pos hfx hgx)).mpr (by linarith)
  have hhi : (u x + v x) / (f x + g x) < 1 + ε / 2 :=
    (div_lt_iff₀ (add_pos hfx hgx)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_edge_sum_div_add
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hαf : IsInsensitive f α) (hαg : IsInsensitive g α) :
    Tendsto (fun x ↦ ((∫ y in Icc 0 (α x), f (x - y) * g y) +
        (∫ y in Icc 0 (α x), g (x - y) * f y)) / (f x + g x)) atTop (𝓝 1) :=
  tendsto_add_div_add_one
    (tendsto_setIntegral_Icc_nonneg_insensitive hg hαf hf.isProbDensity.measurable
      hf.isProbDensity.nonneg)
    (tendsto_setIntegral_Icc_nonneg_insensitive hf hαg hg.isProbDensity.measurable
      hg.isProbDensity.nonneg)
    hfl.eventually_pos hgl.eventually_pos

private lemma tendsto_middle_div_zero_of_dom
    {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {C c : ℝ}
    (hφ₁_nn : ∀ x, 0 ≤ φ₁ x) (hφ₂_nn : ∀ x, 0 ≤ φ₂ x)
    (hψ₁_nn : ∀ x, 0 ≤ ψ₁ x) (hψ₂_nn : ∀ x, 0 ≤ ψ₂ x)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_pos : ∀ᶠ x in atTop, 0 < v x)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y) / v x) atTop (𝓝 0))
    (hpt : ∀ᶠ x in atTop, ∀ y ∈ Icc (α x) (x - α x), φ₁ (x - y) * φ₂ y ≤ C * (ψ₁ (x - y) * ψ₂ y))
    (hden : ∀ᶠ x in atTop, c * v x ≤ u x)
    (hint_φ : ∀ᶠ x in atTop, Integrable (fun y ↦ φ₁ (x - y) * φ₂ y) volume)
    (hint_ψ : ∀ᶠ x in atTop, Integrable (fun y ↦ ψ₁ (x - y) * ψ₂ y) volume) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), φ₁ (x - y) * φ₂ y) / u x) atTop (𝓝 0) := by
  have hub : Tendsto (fun x ↦ (C / c) *
      ((∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y) / v x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmid.const_mul (C / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (hφ₁_nn _) (hφ₂_nn _)) (hu_nn x))
    ?_
  filter_upwards [hv_pos, hpt, hden, hint_φ, hint_ψ] with x hvx hptx hdenx hint_φx hint_ψx
  have hint_le : ∫ y in Icc (α x) (x - α x), φ₁ (x - y) * φ₂ y ≤
      C * ∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_φx.integrableOn (hint_ψx.const_mul C).integrableOn
      measurableSet_Icc hptx
  have hψ_nn : 0 ≤ ∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (hψ₁_nn _) (hψ₂_nn _)
  calc (∫ y in Icc (α x) (x - α x), φ₁ (x - y) * φ₂ y) / u x
      ≤ (C * ∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y) / (c * v x) :=
        div_le_div₀ (mul_nonneg hC hψ_nn) hint_le (mul_pos hc hvx) hdenx
    _ = (C / c) * ((∫ y in Icc (α x) (x - α x), ψ₁ (x - y) * ψ₂ y) / v x) := by
        field_simp [hc.ne', hvx.ne']

private lemma tendsto_middle_div_conv_zero_of_le_add
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hfg : IsSubexpDensity (f ⋆ g)) (hαfg : IsInsensitive (f ⋆ g) α)
    {φ ψ : ℝ → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hφ_le : ∀ x, φ x ≤ f x + g x) (hψ_le : ∀ x, ψ x ≤ f x + g x)
    (hint : ∀ᶠ x in atTop, Integrable (fun y ↦ φ (x - y) * ψ y) volume) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), φ (x - y) * ψ y) / (f ⋆ g) x) atTop (𝓝 0) := by
  have hfg_pos : IsPosProbDensity (f ⋆ g) := isPosProbDensity_convolution hf hg
  have hfg_lt : IsLongTailedFn (f ⋆ g) := hfl.convolution hgl hf.isProbDensity hg.isProbDensity
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hfl.eventually_pos.and hgl.eventually_pos).and
    (eventually_le_convolution_div_add hf.isProbDensity hg.isProbDensity hfl hgl
      (by norm_num : (0 : ℝ) < 1 / 2)))
  have hsum_le : ∀ t ≥ M, f t + g t ≤ 2 * (f ⋆ g) t := fun t ht ↦ by
    rcases hM t ht with ⟨⟨hft, hgt⟩, hrat⟩
    linarith [(le_div_iff₀ (add_pos hft hgt)).mp hrat]
  refine tendsto_middle_div_zero_of_dom hφ_nn hψ_nn
    hfg_pos.isProbDensity.nonneg hfg_pos.isProbDensity.nonneg
    hfg_pos.isProbDensity.nonneg hfg_lt.eventually_pos (by norm_num : (0 : ℝ) ≤ 4) one_pos
    ((isSubexpDensity_iff_middle_integral_pos hfg_pos hfg_lt hαfg).mp hfg) ?_
    (Eventually.of_forall fun x ↦ by simp) hint
    (eventually_integrable_convolution_integrand hfg_pos.isProbDensity
      hfg_pos.isProbDensity hfg_lt hfg_lt)
  filter_upwards [hαfg.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM y hy
  have hxy_le := (hφ_le (x - y)).trans (hsum_le (x - y) (by linarith [hαM, hy.2]))
  have hy_le := (hψ_le y).trans (hsum_le y (hαM.trans hy.1))
  calc φ (x - y) * ψ y
      ≤ (2 * (f ⋆ g) (x - y)) * (2 * (f ⋆ g) y) :=
        mul_le_mul hxy_le hy_le (hψ_nn y)
          (mul_nonneg zero_le_two (hfg_pos.isProbDensity.nonneg (x - y)))
    _ = 4 * ((f ⋆ g) (x - y) * (f ⋆ g) y) := by ring

private lemma tendsto_middle_fg_div_add_zero_of_asymp
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hαf : IsInsensitive f α) (hαg : IsInsensitive g α)
    (hasymp : Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1)) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f x + g x)) atTop (𝓝 0) := by
  have hedge := tendsto_edge_sum_div_add hf hg hfl hgl hαf hαg
  have hsub : Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x) -
      ((∫ y in Icc 0 (α x), f (x - y) * g y) +
        (∫ y in Icc 0 (α x), g (x - y) * f y)) / (f x + g x)) atTop (𝓝 0) := by
    simpa only [sub_self] using hasymp.sub hedge
  refine hsub.congr' ?_
  filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hfl.eventually_pos,
    hgl.eventually_pos, eventually_integrable_convolution_integrand hf.isProbDensity
      hg.isProbDensity hfl hgl] with x hα_pos hα_half hfx hgx hint
  rw [convolution_pos_three_regions (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hg.eq_zero_of_neg)
    hint hα_pos.le hα_half.le]
  have hfg_pos : f x + g x ≠ 0 := (add_pos hfx hgx).ne'
  field_simp [hfg_pos]; ring

end PositiveHalfHelpers

/-! ### 2. Positive-Half Mixture–Convolution Equivalence -/

section PositiveHalfMixtureConvolution

variable {f g : ℝ → ℝ}

/-- If `f` and `g` are positive-half long-tailed probability densities whose convolution `f ⋆ g` is
subexponential, then `(f ⋆ g) x / (f x + g x) → 1` as `x → ∞`. -/
theorem lem_conv_sum_asymp_of_subexp
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hfg : IsSubexpDensity (f ⋆ g)) :
    Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) := by
  have hfg_lt : IsLongTailedFn (f ⋆ g) := hfl.convolution hgl hf.isProbDensity hg.isProbDensity
  obtain ⟨α, hαf, hαg, hαfg⟩ := hfl.exists_common_isInsensitive_three hgl hfg_lt
  have hedge := tendsto_edge_sum_div_add hf hg hfl hgl hαf hαg
  have hmid := tendsto_middle_div_conv_zero_of_le_add hf hg hfl hgl hfg hαfg
    hf.isProbDensity.nonneg hg.isProbDensity.nonneg
    (fun x ↦ le_add_of_nonneg_right (hg.isProbDensity.nonneg x))
    (fun x ↦ le_add_of_nonneg_left (hf.isProbDensity.nonneg x))
    (eventually_integrable_convolution_integrand hf.isProbDensity hg.isProbDensity hfl hgl)
  have hden : Tendsto (fun x ↦
      1 - (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f ⋆ g) x) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmid
  rw [show (1 : ℝ) = 1 / 1 by norm_num]
  refine (hedge.div hden one_ne_zero).congr' ?_
  filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hfl.eventually_pos,
    hgl.eventually_pos, hfg_lt.eventually_pos,
    eventually_integrable_convolution_integrand hf.isProbDensity hg.isProbDensity hfl hgl,
    hden.eventually (Ioi_mem_nhds zero_lt_one)] with x hα_pos hα_half hfx hgx hfgx hint hden_pos
  have hdecomp := convolution_pos_three_regions
    (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hg.eq_zero_of_neg) hint hα_pos.le hα_half.le
  have hsum_pos : f x + g x ≠ 0 := (add_pos hfx hgx).ne'
  have hfgx_ne : (f ⋆ g) x ≠ 0 := hfgx.ne'
  have hden_ne := hden_pos.ne'
  have hsub_ne : (f ⋆ g) x - ∫ y in Icc (α x) (x - α x), f (x - y) * g y ≠ 0 := fun h0 ↦
    hden_ne (by rw [show ∫ y in Icc (α x) (x - α x), f (x - y) * g y = (f ⋆ g) x by linarith,
      div_self hfgx_ne, sub_self])
  dsimp only [Pi.div_apply]
  rw [show (∫ y in Icc 0 (α x), f (x - y) * g y) + (∫ y in Icc 0 (α x), g (x - y) * f y) =
    (f ⋆ g) x - ∫ y in Icc (α x) (x - α x), f (x - y) * g y by linarith]
  field_simp [hsum_pos, hfgx_ne, hden_ne, hsub_ne]

/-- If `f` and `g` are positive-half long-tailed probability densities whose convolution `f ⋆ g` is
subexponential, then every strict convex mixture `p * f + (1 - p) * g` for `p ∈ (0, 1)` is
subexponential. -/
theorem lem_conv_sum_mixture_of_subexp
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    (hfg : IsSubexpDensity (f ⋆ g)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x) := by
  let m : ℝ → ℝ := fun x ↦ p * f x + (1 - p) * g x
  have hm_pos : IsPosProbDensity m := isPosProbDensity_convex_comb hf hg hp.1.le hp.2.le
  have hm_lt : IsLongTailedFn m := hfl.convex_comb hgl hp
  have hfg_lt : IsLongTailedFn (f ⋆ g) := hfl.convolution hgl hf.isProbDensity hg.isProbDensity
  obtain ⟨α, hαf, hαg, hαfg⟩ := hfl.exists_common_isInsensitive_three hgl hfg_lt
  have hm_ins : IsInsensitive m α :=
    hαf.convex_comb hαg hf.isProbDensity.nonneg hg.isProbDensity.nonneg hp
  have hm_le : ∀ x, m x ≤ f x + g x := fun x ↦ by
    dsimp only [m]; nlinarith [hp.1, hp.2, hf.isProbDensity.nonneg x, hg.isProbDensity.nonneg x]
  have hmid_conv := tendsto_middle_div_conv_zero_of_le_add hf hg hfl hgl hfg hαfg
    hm_pos.isProbDensity.nonneg hm_pos.isProbDensity.nonneg hm_le hm_le
    (eventually_integrable_convolution_integrand hm_pos.isProbDensity
      hm_pos.isProbDensity hm_lt hm_lt)
  have hasymp := lem_conv_sum_asymp_of_subexp hf hg hfl hgl hfg
  let c : ℝ := min p (1 - p)
  have hc : 0 < c := lt_min hp.1 (sub_pos.mpr hp.2)
  have hcm : ∀ x, c * (f x + g x) ≤ m x := fun x ↦ by
    dsimp only [m]
    linarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (hf.isProbDensity.nonneg x),
      mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (hg.isProbDensity.nonneg x)]
  have hub : Tendsto (fun x ↦ c⁻¹ *
      (((∫ y in Icc (α x) (x - α x), m (x - y) * m y) / (f ⋆ g) x) *
        ((f ⋆ g) x / (f x + g x)))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hmid_conv.mul hasymp).const_mul c⁻¹
  rw [isSubexpDensity_iff_middle_integral_pos hm_pos hm_lt hm_ins]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg measurableSet_Icc fun y _ ↦
        mul_nonneg (hm_pos.isProbDensity.nonneg _) (hm_pos.isProbDensity.nonneg _))
      (hm_pos.isProbDensity.nonneg x)) ?_
  filter_upwards [hfl.eventually_pos, hgl.eventually_pos, hfg_lt.eventually_pos] with
    x hfx hgx hfgx
  have hInt_nn : 0 ≤ ∫ y in Icc (α x) (x - α x), m (x - y) * m y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦
      mul_nonneg (hm_pos.isProbDensity.nonneg _) (hm_pos.isProbDensity.nonneg _)
  have hsum_pos : 0 < f x + g x := add_pos hfx hgx
  calc (∫ y in Icc (α x) (x - α x), m (x - y) * m y) / m x
      ≤ (∫ y in Icc (α x) (x - α x), m (x - y) * m y) / (c * (f x + g x)) :=
        div_le_div_of_nonneg_left hInt_nn (mul_pos hc hsum_pos) (hcm x)
    _ = c⁻¹ * (((∫ y in Icc (α x) (x - α x), m (x - y) * m y) / (f ⋆ g) x) *
          ((f ⋆ g) x / (f x + g x))) := by
        field_simp [hc.ne', hsum_pos.ne', hfgx.ne']

/-- If `f` and `g` are positive-half long-tailed probability densities and a strict convex mixture
`p * f + (1 - p) * g` for some `p ∈ (0, 1)` is subexponential, then the convolution `f ⋆ g` is
subexponential. -/
theorem lem_conv_sum_subexp_of_mixture
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hmix : IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x)) :
    IsSubexpDensity (f ⋆ g) := by
  let m : ℝ → ℝ := fun x ↦ p * f x + (1 - p) * g x
  let hHalf : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * f x + (1 - 1 / 2 : ℝ) * g x
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 hq
  have hm_pos : IsPosProbDensity m := isPosProbDensity_convex_comb hf hg hp.1.le hp.2.le
  have hm_lt : IsLongTailedFn m := hfl.convex_comb hgl hp
  have hHalf_pos : IsPosProbDensity hHalf :=
    isPosProbDensity_convex_comb hf hg (by norm_num) (by norm_num)
  have hHalf_lt : IsLongTailedFn hHalf := hfl.convex_comb hgl (by norm_num)
  obtain ⟨α, hαf, hαg⟩ := hfl.exists_common_isInsensitive hgl
  have hm_ins : IsInsensitive m α :=
    hαf.convex_comb hαg hf.isProbDensity.nonneg hg.isProbDensity.nonneg hp
  have hHalf_ins : IsInsensitive hHalf α :=
    hαf.convex_comb hαg hf.isProbDensity.nonneg hg.isProbDensity.nonneg (by norm_num)
  have hmid_m := (isSubexpDensity_iff_middle_integral_pos hm_pos hm_lt hm_ins).mp hmix
  have hm_le : ∀ x, m x ≤ f x + g x := fun x ↦ by
    dsimp only [m]; nlinarith [hp.1, hp.2, hf.isProbDensity.nonneg x, hg.isProbDensity.nonneg x]
  have hmid_fg : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f x + g x)) atTop (𝓝 0) := by
    refine tendsto_middle_div_zero_of_dom hf.isProbDensity.nonneg hg.isProbDensity.nonneg
      hm_pos.isProbDensity.nonneg hm_pos.isProbDensity.nonneg
      (fun x ↦ add_nonneg (hf.isProbDensity.nonneg x) (hg.isProbDensity.nonneg x))
      hm_lt.eventually_pos (inv_nonneg.mpr hpq.le) one_pos hmid_m ?_
      (Eventually.of_forall fun x ↦ by simpa only [one_mul] using hm_le x)
      (eventually_integrable_convolution_integrand hf.isProbDensity hg.isProbDensity hfl hgl)
      (eventually_integrable_convolution_integrand hm_pos.isProbDensity
        hm_pos.isProbDensity hm_lt hm_lt)
    refine Eventually.of_forall fun x y _ ↦ ?_
    have h1 : p * (1 - p) * (f (x - y) * g y) ≤ m (x - y) * m y := by
      dsimp only [m]
      have hf1 := hf.isProbDensity.nonneg (x - y); have hf2 := hf.isProbDensity.nonneg y
      have hg1 := hg.isProbDensity.nonneg (x - y); have hg2 := hg.isProbDensity.nonneg y
      nlinarith [mul_nonneg (mul_nonneg hp.1.le hf1) (mul_nonneg hp.1.le hf2),
        mul_nonneg (mul_nonneg hq.le hg1) (mul_nonneg hq.le hg2),
        mul_nonneg (mul_nonneg hq.le hg1) (mul_nonneg hp.1.le hf2)]
    calc f (x - y) * g y
        = (p * (1 - p))⁻¹ * (p * (1 - p) * (f (x - y) * g y)) := by field_simp [hp.1.ne', hq.ne']
      _ ≤ (p * (1 - p))⁻¹ * (m (x - y) * m y) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpq.le)
  have hasymp : Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun x ↦
        ((∫ y in Icc 0 (α x), f (x - y) * g y) +
          (∫ y in Icc 0 (α x), g (x - y) * f y)) / (f x + g x) +
        (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f x + g x)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_edge_sum_div_add hf hg hfl hgl hαf hαg).add hmid_fg
    refine hsum.congr' ?_
    filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hfl.eventually_pos,
      hgl.eventually_pos, eventually_integrable_convolution_integrand hf.isProbDensity
        hg.isProbDensity hfl hgl] with x hα_pos hα_half hfx hgx hint
    rw [convolution_pos_three_regions (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hg.eq_zero_of_neg)
      hint hα_pos.le hα_half.le]
    have hfg_ne : f x + g x ≠ 0 := (add_pos hfx hgx).ne'
    field_simp [hfg_ne]; ring
  have hHalf_subexp : IsSubexpDensity hHalf := by
    rw [isSubexpDensity_iff_middle_integral_pos hHalf_pos hHalf_lt hHalf_ins]
    let c : ℝ := min p (1 - p)
    have hc : 0 < c := lt_min hp.1 hq
    have hHalf_le : ∀ t, hHalf t ≤ (2 * c)⁻¹ * m t := fun t ↦ by
      have hcm : c * (f t + g t) ≤ m t := by
        dsimp only [m]
        linarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (hf.isProbDensity.nonneg t),
          mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (hg.isProbDensity.nonneg t)]
      calc hHalf t = (2 * c)⁻¹ * (c * (f t + g t)) := by
            dsimp only [hHalf]; field_simp [hc.ne']; ring
        _ ≤ (2 * c)⁻¹ * m t := mul_le_mul_of_nonneg_left hcm (by positivity)
    refine tendsto_middle_div_zero_of_dom (C := (2 * c)⁻¹ ^ 2) (c := 1 / 2)
      hHalf_pos.isProbDensity.nonneg hHalf_pos.isProbDensity.nonneg
      hm_pos.isProbDensity.nonneg hm_pos.isProbDensity.nonneg
      hHalf_pos.isProbDensity.nonneg hm_lt.eventually_pos (by positivity) (by norm_num) hmid_m ?_
      (Eventually.of_forall fun x ↦ by dsimp only [hHalf]; linarith [hm_le x])
      (eventually_integrable_convolution_integrand hHalf_pos.isProbDensity
        hHalf_pos.isProbDensity hHalf_lt hHalf_lt)
      (eventually_integrable_convolution_integrand hm_pos.isProbDensity
        hm_pos.isProbDensity hm_lt hm_lt)
    refine Eventually.of_forall fun x y _ ↦ ?_
    calc hHalf (x - y) * hHalf y
        ≤ ((2 * c)⁻¹ * m (x - y)) * ((2 * c)⁻¹ * m y) :=
          mul_le_mul (hHalf_le (x - y)) (hHalf_le y) (hHalf_pos.isProbDensity.nonneg y)
            (mul_nonneg (by positivity) (hm_pos.isProbDensity.nonneg (x - y)))
      _ = (2 * c)⁻¹ ^ 2 * (m (x - y) * m y) := by ring
  have hasymp_half : Tendsto (fun x ↦ (f ⋆ g) x / hHalf x) atTop (𝓝 2) := by
    have h2 : Tendsto (fun x ↦ 2 * ((f ⋆ g) x / (f x + g x))) atTop (𝓝 2) := by
      simpa only [mul_one] using hasymp.const_mul 2
    refine h2.congr fun x ↦ ?_
    have hH : hHalf x = (f x + g x) / 2 := by dsimp only [hHalf]; ring
    rw [hH, div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc]
  exact IsSubexpDensity.of_isEquivalent_pos hHalf_pos (isPosProbDensity_convolution hf hg)
    hHalf_subexp two_pos hasymp_half

/-- **Positive-half mixture–convolution equivalence**: for positive-half long-tailed probability
densities `f, g ∈ ℒ`, `f ⋆ g ∈ 𝒮` holds if and only if `p * f + (1 - p) * g ∈ 𝒮` for some
`p ∈ (0, 1)`; moreover, if `f ⋆ g ∈ 𝒮`, then `(f ⋆ g) x / (f x + g x) → 1` as `x → ∞`. -/
theorem lem_conv_sum_i
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g) :
    (IsSubexpDensity (f ⋆ g) ↔
      ∃ p ∈ Ioo (0 : ℝ) 1, IsSubexpDensity (fun x ↦ p * f x + (1 - p) * g x)) ∧
    (IsSubexpDensity (f ⋆ g) → Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1)) :=
  ⟨⟨fun hfg ↦ ⟨1 / 2, by norm_num, lem_conv_sum_mixture_of_subexp hf hg hfl hgl hfg (by norm_num)⟩,
    fun ⟨_, hp, hmix⟩ ↦ lem_conv_sum_subexp_of_mixture hf hg hfl hgl hp hmix⟩,
   lem_conv_sum_asymp_of_subexp hf hg hfl hgl⟩

/-- **Subexponential convolution tail-sum criterion on $\mathbb{R}_+$**: for positive-half
subexponential probability densities `f, g ∈ 𝒮`, `f ⋆ g ∈ 𝒮` holds if and only if
`(f ⋆ g) x / (f x + g x) → 1` as `x → ∞`. -/
theorem lem_conv_sum_ii
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfs : IsSubexpDensity f) (hgs : IsSubexpDensity g) :
    IsSubexpDensity (f ⋆ g) ↔ Tendsto (fun x ↦ (f ⋆ g) x / (f x + g x)) atTop (𝓝 1) := by
  have hfl : IsLongTailedFn f := (isSubexpDensity_iff.mp hfs).2.1
  have hgl : IsLongTailedFn g := (isSubexpDensity_iff.mp hgs).2.1
  refine ⟨lem_conv_sum_asymp_of_subexp hf hg hfl hgl, fun hasymp ↦ ?_⟩
  have hfg_pos : IsPosProbDensity (f ⋆ g) := isPosProbDensity_convolution hf hg
  have hfg_lt : IsLongTailedFn (f ⋆ g) := hfl.convolution hgl hf.isProbDensity hg.isProbDensity
  obtain ⟨α, hαf, hαg, hαfg⟩ := hfl.exists_common_isInsensitive_three hgl hfg_lt
  have hmid_f := (isSubexpDensity_iff_middle_integral_pos hf hfl hαf).mp hfs
  have hmid_g := (isSubexpDensity_iff_middle_integral_pos hg hgl hαg).mp hgs
  have hmid_fg := tendsto_middle_fg_div_add_zero_of_asymp hf hg hfl hgl hαf hαg hasymp
  have hasymp_gf : Tendsto (fun x ↦ (g ⋆ f) x / (g x + f x)) atTop (𝓝 1) :=
    hasymp.congr fun x ↦ by rw [convolution_comm_real, add_comm]
  have hmid_gf : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), g (x - y) * f y) / (f x + g x)) atTop (𝓝 0) :=
    (tendsto_middle_fg_div_add_zero_of_asymp hg hf hgl hfl hαg hαf hasymp_gf).congr fun x ↦ by
      rw [add_comm]
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hfl.eventually_pos.and hgl.eventually_pos).and
    (hasymp.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))))
  have hbounds : ∀ t ≥ M,
      (1 / 2 : ℝ) * (f t + g t) ≤ (f ⋆ g) t ∧ (f ⋆ g) t ≤ 2 * (f t + g t) := fun t ht ↦ by
    rcases hM t ht with ⟨⟨hft, hgt⟩, hdist⟩
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨(le_div_iff₀ (add_pos hft hgt)).mp (by linarith),
      (div_le_iff₀ (add_pos hft hgt)).mp (by linarith)⟩
  have hmid_ff_add : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / (f x + g x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmid_f
      (Eventually.of_forall fun x ↦ div_nonneg
        (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))
        (add_nonneg (hf.isProbDensity.nonneg x) (hg.isProbDensity.nonneg x)))
      (hfl.eventually_pos.mono fun x hfx ↦ div_le_div_of_nonneg_left
        (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))
        hfx (le_add_of_nonneg_right (hg.isProbDensity.nonneg x)))
  have hmid_gg_add : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), g (x - y) * g y) / (f x + g x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmid_g
      (Eventually.of_forall fun x ↦ div_nonneg
        (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (hg.isProbDensity.nonneg _) (hg.isProbDensity.nonneg _))
        (add_nonneg (hf.isProbDensity.nonneg x) (hg.isProbDensity.nonneg x)))
      (hgl.eventually_pos.mono fun x hgx ↦ div_le_div_of_nonneg_left
        (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (hg.isProbDensity.nonneg _) (hg.isProbDensity.nonneg _))
        hgx (le_add_of_nonneg_left (hf.isProbDensity.nonneg x)))
  have hint_ff_ev := eventually_integrable_convolution_integrand hf.isProbDensity
    hf.isProbDensity hfl hfl
  have hint_gg_ev := eventually_integrable_convolution_integrand hg.isProbDensity
    hg.isProbDensity hgl hgl
  have hint_fg_ev := eventually_integrable_convolution_integrand hf.isProbDensity
    hg.isProbDensity hfl hgl
  have hint_gf_ev := eventually_integrable_convolution_integrand hg.isProbDensity
    hf.isProbDensity hgl hfl
  have hint_sum_ev : ∀ᶠ x in atTop, Integrable (fun y ↦
      (f (x - y) + g (x - y)) * (f y + g y)) volume := by
    filter_upwards [hint_ff_ev, hint_gg_ev, hint_fg_ev, hint_gf_ev] with x hff hgg hfg' hgf'
    exact (((hff.add hgg).add hfg').add hgf').congr
      (Eventually.of_forall fun y ↦ by dsimp; ring)
  have hmid_sum : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), (f (x - y) + g (x - y)) * (f y + g y)) /
        (f x + g x)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun x ↦
        (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / (f x + g x) +
        (∫ y in Icc (α x) (x - α x), g (x - y) * g y) / (f x + g x) +
        (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f x + g x) +
        (∫ y in Icc (α x) (x - α x), g (x - y) * f y) / (f x + g x)) atTop (𝓝 0) := by
      simpa only [add_zero] using ((hmid_ff_add.add hmid_gg_add).add hmid_fg).add hmid_gf
    refine h4.congr' ?_
    filter_upwards [hint_ff_ev, hint_gg_ev, hint_fg_ev, hint_gf_ev] with x hff hgg hfg' hgf'
    have h12 : Integrable (fun y ↦ f (x - y) * f y + g (x - y) * g y) volume := hff.add hgg
    have h123 : Integrable (fun y ↦
        f (x - y) * f y + g (x - y) * g y + f (x - y) * g y) volume := h12.add hfg'
    have hexp : (fun y ↦ (f (x - y) + g (x - y)) * (f y + g y)) =
        fun y ↦ f (x - y) * f y + g (x - y) * g y + f (x - y) * g y + g (x - y) * f y :=
      funext fun y ↦ by ring
    rw [hexp, integral_add h123.integrableOn hgf'.integrableOn,
      integral_add h12.integrableOn hfg'.integrableOn,
      integral_add hff.integrableOn hgg.integrableOn, add_div, add_div, add_div]
  rw [isSubexpDensity_iff_middle_integral_pos hfg_pos hfg_lt hαfg]
  refine tendsto_middle_div_zero_of_dom (ψ₁ := fun t ↦ f t + g t) (ψ₂ := fun t ↦ f t + g t)
    (C := 4) (c := 1 / 2)
    hfg_pos.isProbDensity.nonneg hfg_pos.isProbDensity.nonneg
    (fun t ↦ add_nonneg (hf.isProbDensity.nonneg t) (hg.isProbDensity.nonneg t))
    (fun t ↦ add_nonneg (hf.isProbDensity.nonneg t) (hg.isProbDensity.nonneg t))
    hfg_pos.isProbDensity.nonneg
    ((hfl.eventually_pos.and hgl.eventually_pos).mono fun _ h ↦ add_pos h.1 h.2)
    (by norm_num) (by norm_num) hmid_sum ?_
    ((eventually_ge_atTop M).mono fun x hxM ↦ (hbounds x hxM).1)
    (eventually_integrable_convolution_integrand hfg_pos.isProbDensity
      hfg_pos.isProbDensity hfg_lt hfg_lt) hint_sum_ev
  filter_upwards [hαfg.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM y hy
  calc (f ⋆ g) (x - y) * (f ⋆ g) y
      ≤ (2 * (f (x - y) + g (x - y))) * (2 * (f y + g y)) :=
        mul_le_mul (hbounds (x - y) (by linarith [hαM, hy.2])).2
          (hbounds y (hαM.trans hy.1)).2 (hfg_pos.isProbDensity.nonneg y)
          (mul_nonneg zero_le_two
            (add_nonneg (hf.isProbDensity.nonneg _) (hg.isProbDensity.nonneg _)))
    _ = 4 * ((f (x - y) + g (x - y)) * (f y + g y)) := by ring

end PositiveHalfMixtureConvolution

/-! ### 3. Positive-Half Tail-Dominance Preservation -/

section PositiveHalfTailDominance

variable {f g α : ℝ → ℝ}

private lemma eventually_integrable_of_dom
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, Integrable (fun y ↦ f (x - y) * g y) volume := by
  obtain ⟨Mf, _, hMf⟩ := hfl.bounded_eventually hf.isProbDensity
  have hf_zero : Tendsto f atTop (𝓝 0) := hfl.tendsto_zero_of_isProbDensity hf.isProbDensity
  have hmul : Tendsto (fun x ↦ (g x / f x) * f x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdom.mul hf_zero
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    hmul.congr' (hfl.eventually_pos.mono fun x hfx ↦ div_mul_cancel₀ (g x) hfx.ne')
  have hMg : ∀ᶠ x in atTop, g x ≤ 1 :=
    (hg_zero.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  exact eventually_integrable_convolution_integrand_of_bdd hf.isProbDensity hg.isProbDensity
    ⟨Mf, hMf⟩ ⟨1, hMg⟩

private lemma tendsto_third_region_div_left_zero
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    (hins : IsInsensitive f α) :
    Tendsto (fun x ↦ (∫ y in Icc 0 (α x), g (x - y) * f y) / f x) atTop (𝓝 0) := by
  have hIff := tendsto_setIntegral_Icc_nonneg_insensitive hf hins hf.isProbDensity.measurable
    hf.isProbDensity.nonneg
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hfl.eventually_pos.and
    (hdom.eventually (Iio_mem_nhds hδ)))
  have hdom_le : ∀ t ≥ M, g t ≤ δ * f t := fun t ht ↦ (div_le_iff₀ (hM t ht).1).mp (hM t ht).2.le
  obtain ⟨X, hX⟩ := eventually_atTop.mp (((((eventually_ge_atTop (2 * M)).and
    hins.eventually_lt_half).and hfl.eventually_pos).and
    (eventually_integrable_convolution_integrand hf.isProbDensity hf.isProbDensity hfl hfl)).and
    (hIff.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))))
  refine ⟨X, fun x hx ↦ ?_⟩
  rcases hX x hx with ⟨⟨⟨⟨hxM, hα_half⟩, hfx⟩, hint_ff⟩, hIff_lt⟩
  have hpt : ∀ y ∈ Icc 0 (α x), g (x - y) * f y ≤ δ * (f (x - y) * f y) := fun y hy ↦ by
    calc g (x - y) * f y
        ≤ (δ * f (x - y)) * f y := mul_le_mul_of_nonneg_right
          (hdom_le (x - y) (by linarith [hy.2, hα_half, hxM])) (hf.isProbDensity.nonneg y)
      _ = δ * (f (x - y) * f y) := by ring
  have hint_gf : IntegrableOn (fun y ↦ g (x - y) * f y) (Icc 0 (α x)) volume := by
    refine (hint_ff.const_mul δ).integrableOn.mono'
      (((hg.isProbDensity.measurable.comp (measurable_const.sub measurable_id)).mul
        hf.isProbDensity.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hg.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))]
    exact hpt y hy
  have hint_le : ∫ y in Icc 0 (α x), g (x - y) * f y ≤ δ * ∫ y in Icc 0 (α x), f (x - y) * f y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_gf (hint_ff.const_mul δ).integrableOn measurableSet_Icc hpt
  have hnn : 0 ≤ (∫ y in Icc 0 (α x), g (x - y) * f y) / f x :=
    div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦
      mul_nonneg (hg.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _)) hfx.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc (∫ y in Icc 0 (α x), g (x - y) * f y) / f x
      ≤ (δ * ∫ y in Icc 0 (α x), f (x - y) * f y) / f x := div_le_div_of_nonneg_right hint_le hfx.le
    _ = δ * ((∫ y in Icc 0 (α x), f (x - y) * f y) / f x) := by rw [mul_div_assoc]
    _ < δ * 2 := mul_lt_mul_of_pos_left hIff_lt hδ
    _ < ε := by dsimp only [δ]; linarith

private lemma tendsto_conv_div_left_of_middle_zero
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    (hins : IsInsensitive f α)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  have h1 := tendsto_setIntegral_Icc_nonneg_insensitive hg hins hf.isProbDensity.measurable
    hf.isProbDensity.nonneg
  have h3 := tendsto_third_region_div_left_zero hf hg hfl hdom hins
  have hsum : Tendsto (fun x ↦
      (∫ y in Icc 0 (α x), f (x - y) * g y) / f x +
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x +
      (∫ y in Icc 0 (α x), g (x - y) * f y) / f x) atTop (𝓝 1) := by
    simpa only [add_zero] using (h1.add hmid).add h3
  refine hsum.congr' ?_
  filter_upwards [hins.eventually_pos_alpha, hins.eventually_lt_half,
    eventually_integrable_of_dom hf hg hfl hdom] with x hα_pos hα_half hint
  rw [convolution_pos_three_regions (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hg.eq_zero_of_neg)
    hint hα_pos.le hα_half.le, add_div, add_div]

private lemma lem_conv_rplus_asymp_of_subexp
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    (hfs : IsSubexpDensity f) :
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  obtain ⟨α, hins⟩ := hfl.exists_isInsensitive
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hfl.eventually_pos.and
    (hdom.eventually (Iio_mem_nhds zero_lt_one)))
  have hmid_fg : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x) atTop (𝓝 0) := by
    refine tendsto_middle_div_zero_of_dom hf.isProbDensity.nonneg hg.isProbDensity.nonneg
      hf.isProbDensity.nonneg hf.isProbDensity.nonneg
      hf.isProbDensity.nonneg hfl.eventually_pos zero_le_one one_pos
      ((isSubexpDensity_iff_middle_integral_pos hf hfl hins).mp hfs) ?_
      (Eventually.of_forall fun x ↦ by simp)
      (eventually_integrable_of_dom hf hg hfl hdom)
      (eventually_integrable_convolution_integrand hf.isProbDensity hf.isProbDensity hfl hfl)
    filter_upwards [hins.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM y hy
    rcases hM y (hαM.trans hy.1) with ⟨hfy, hrat⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_left ((div_le_one hfy).mp hrat.le)
      (hf.isProbDensity.nonneg (x - y))
  exact tendsto_conv_div_left_of_middle_zero hf hg hfl hdom hins hmid_fg

private lemma lem_conv_rplus_left_of_subexp
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f) (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    (hfg : IsSubexpDensity (f ⋆ g)) :
    IsSubexpDensity f := by
  have hfg_pos : IsPosProbDensity (f ⋆ g) := isPosProbDensity_convolution hf hg
  have hfg_lt : IsLongTailedFn (f ⋆ g) := (isSubexpDensity_iff.mp hfg).2.1
  have hint := eventually_integrable_of_dom hf hg hfl hdom
  have hdiv_le : ∀ᶠ x in atTop, f x / (f ⋆ g) x ≤ 2 := by
    simpa only [one_add_one_eq_two] using
      eventually_div_convolution_le_left hfl hg.isProbDensity hint zero_lt_one
  obtain ⟨α, hαf, hαh⟩ := hfl.exists_common_isInsensitive hfg_lt
  have hI1 := tendsto_setIntegral_Icc_nonneg_insensitive hg hαf hf.isProbDensity.measurable
    hf.isProbDensity.nonneg
  have hI3 := tendsto_third_region_div_left_zero hf hg hfl hdom hαf
  have hJ1 : Tendsto (fun x ↦ (f x / (f ⋆ g) x) *
      ((∫ y in Icc 0 (α x), g (x - y) * f y) / f x)) atTop (𝓝 0) := by
    have hub : Tendsto (fun x ↦ 2 *
        ((∫ y in Icc 0 (α x), g (x - y) * f y) / f x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hI3.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun x ↦ mul_nonneg
        (div_nonneg (hf.isProbDensity.nonneg x) (hfg_pos.isProbDensity.nonneg x))
        (div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦
          mul_nonneg (hg.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))
          (hf.isProbDensity.nonneg x))) ?_
    filter_upwards [hdiv_le] with x hx
    exact mul_le_mul_of_nonneg_right hx
      (div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦
        mul_nonneg (hg.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))
        (hf.isProbDensity.nonneg x))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((hfl.eventually_pos.and hfg_lt.eventually_pos).and
    (hdom.eventually (Iio_mem_nhds zero_lt_one))).and hdiv_le)
  have hJ2 : Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f ⋆ g) x) atTop (𝓝 0) := by
    refine tendsto_middle_div_zero_of_dom hf.isProbDensity.nonneg hg.isProbDensity.nonneg
      hfg_pos.isProbDensity.nonneg hfg_pos.isProbDensity.nonneg
      hfg_pos.isProbDensity.nonneg hfg_lt.eventually_pos (by norm_num : (0 : ℝ) ≤ 4) one_pos
      ((isSubexpDensity_iff_middle_integral_pos hfg_pos hfg_lt hαh).mp hfg) ?_
      (Eventually.of_forall fun x ↦ by simp) hint
      (eventually_integrable_convolution_integrand hfg_pos.isProbDensity
        hfg_pos.isProbDensity hfg_lt hfg_lt)
    filter_upwards [hαf.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM y hy
    rcases hM (x - y) (by linarith [hαM, hy.2]) with ⟨⟨⟨_, hfg_xy⟩, _⟩, hle_xy⟩
    rcases hM y (hαM.trans hy.1) with ⟨⟨⟨hfy, hfg_y⟩, hdom_y⟩, hle_y⟩
    have hf_xy : f (x - y) ≤ 2 * (f ⋆ g) (x - y) := (div_le_iff₀ hfg_xy).mp hle_xy
    have hg_y : g y ≤ 2 * (f ⋆ g) y :=
      ((div_le_one hfy).mp hdom_y.le).trans ((div_le_iff₀ hfg_y).mp hle_y)
    calc f (x - y) * g y
        ≤ (2 * (f ⋆ g) (x - y)) * (2 * (f ⋆ g) y) :=
          mul_le_mul hf_xy hg_y (hg.isProbDensity.nonneg y)
            (mul_nonneg zero_le_two (hfg_pos.isProbDensity.nonneg (x - y)))
      _ = 4 * ((f ⋆ g) (x - y) * (f ⋆ g) y) := by ring
  have hnum : Tendsto (fun x ↦ 1 -
      (f x / (f ⋆ g) x) * ((∫ y in Icc 0 (α x), g (x - y) * f y) / f x) -
      (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / (f ⋆ g) x) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hJ1).sub hJ2
  have hfh : Tendsto (fun x ↦ f x / (f ⋆ g) x) atTop (𝓝 1) := by
    rw [show (1 : ℝ) = 1 / 1 by norm_num]
    refine (hnum.div hI1 one_ne_zero).congr' ?_
    filter_upwards [hαf.eventually_pos_alpha, hαf.eventually_lt_half, hfl.eventually_pos,
      hfg_lt.eventually_pos, hint, hI1.eventually (Ioi_mem_nhds zero_lt_one)] with
      x hα_pos hα_half hfx hfgx hint_x hI1_pos
    have hdecomp := convolution_pos_three_regions
      (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hg.eq_zero_of_neg) hint_x hα_pos.le hα_half.le
    have hI1_ne : (∫ y in Icc 0 (α x), f (x - y) * g y) / f x ≠ 0 := hI1_pos.ne'
    have hInt1_ne : ∫ y in Icc 0 (α x), f (x - y) * g y ≠ 0 := fun h0 ↦
      hI1_ne (by rw [h0, zero_div])
    dsimp only [Pi.div_apply]
    rw [div_eq_iff hI1_ne]
    field_simp [hfx.ne', hfgx.ne', hInt1_ne]; linarith
  exact IsSubexpDensity.of_isEquivalent_pos hfg_pos hf hfg one_pos hfh

/-- **Positive-half tail-dominance preservation of $\mathcal{S}$**: if `f` and `g` are
positive-half probability densities with `f ∈ ℒ` and `g x / f x → 0` as `x → ∞`, then
`f ⋆ g ∈ 𝒮` holds if and only if `f ∈ 𝒮`; moreover, when `f ∈ 𝒮`, `(f ⋆ g) x / f x → 1` as
`x → ∞`. -/
theorem lem_conv_rplus_i
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0)) :
    (IsSubexpDensity (f ⋆ g) ↔ IsSubexpDensity f) ∧
    (IsSubexpDensity f → Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1)) := by
  refine ⟨⟨lem_conv_rplus_left_of_subexp hf hg hfl hdom, fun hfs ↦ ?_⟩,
    lem_conv_rplus_asymp_of_subexp hf hg hfl hdom⟩
  exact IsSubexpDensity.of_isEquivalent_pos hf (isPosProbDensity_convolution hf hg) hfs one_pos
    (lem_conv_rplus_asymp_of_subexp hf hg hfl hdom hfs)

/-- **Positive-half tail-dominance preservation of $\mathcal{L} \setminus \mathcal{S}$**: if `f`
and `g` are positive-half probability densities with `f ∈ ℒ`, `g x / f x → 0` as `x → ∞`, and the
middle integral `(∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x` vanishes for an
insensitivity function `α` of `f`, then `f ∈ ℒ \ 𝒮` holds if and only if `f ⋆ g ∈ ℒ \ 𝒮`, and
`(f ⋆ g) x / f x → 1` as `x → ∞`. -/
theorem lem_conv_rplus_ii
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    (hfl : IsLongTailedFn f)
    (hdom : Tendsto (fun x ↦ g x / f x) atTop (𝓝 0))
    {α : ℝ → ℝ} (hins : IsInsensitive f α)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * g y) / f x)
      atTop (𝓝 0)) :
    ((IsLongTailedFn f ∧ ¬ IsSubexpDensity f) ↔
      (IsLongTailedFn (f ⋆ g) ∧ ¬ IsSubexpDensity (f ⋆ g))) ∧
    Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) := by
  have hasymp : Tendsto (fun x ↦ (f ⋆ g) x / f x) atTop (𝓝 1) :=
    tendsto_conv_div_left_of_middle_zero hf hg hfl hdom hins hmid
  have hfg_pos : IsPosProbDensity (f ⋆ g) := isPosProbDensity_convolution hf hg
  have hfg_lt : IsLongTailedFn (f ⋆ g) :=
    IsLongTailedFn.of_isEquivalent hfg_pos.isProbDensity.measurable
      hfg_pos.isProbDensity.nonneg hfl one_pos hasymp
  have hiff := (lem_conv_rplus_i hf hg hfl hdom).1
  exact ⟨⟨fun ⟨_, hnf⟩ ↦ ⟨hfg_lt, fun hfg ↦ hnf (hiff.mp hfg)⟩,
    fun ⟨_, hnh⟩ ↦ ⟨hfl, fun hf' ↦ hnh (hiff.mpr hf')⟩⟩, hasymp⟩

end PositiveHalfTailDominance

end Papers.arxiv_2308_16727
