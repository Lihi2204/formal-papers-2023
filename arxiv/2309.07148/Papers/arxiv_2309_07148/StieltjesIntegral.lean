module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.Operators
public import Papers.arxiv_2309_07148.Pullback
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Young

/-!
# Stieltjes Riemann–Liouville Fractional Integral Operator on $L^p[a, b]$

Pointwise and bundled $L^p[a, b]$ ($1 \le p \le \infty$) development of the Riemann–Liouville
fractional integral with respect to a smooth strictly-increasing integrator $h \in C^1([a, b])$
with $h' > 0$:

1. Pointwise Stieltjes fractional integral `stieltjesRiemannLiouvilleIntegral`
   ($I_{h, a^+}^\alpha$), order-$1$ Stieltjes reduction, and change-of-variables bridge
   $(I_{h, a^+}^\alpha f)(t) = (I_{h(a)^+}^\alpha (f \circ h^{-1}))(h(t))$.
2. Bundled operator `stieltjesRiemannLiouvilleLpCLM` in $\mathcal{B}(L^p[a, b])$, full operator
   conjugation $I_{h, a^+}^\alpha = R_h \circ I_{h(a)^+}^\alpha \circ R_h^{-1}$ for all
   $\alpha > 0$, Stieltjes Index Law, and operator-norm continuity on $(0, \infty)$.
3. Concrete nonlinear smooth-integrator witness (`h = Real.exp` on `[0, 1]`).

## Main declarations

* `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleIntegral`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleIntegral_eq_intervalIntegral`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleIntegral_one`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp`,
  `Papers.«arxiv-2309.07148».memLp_stieltjesRiemannLiouvilleIntegral`
* `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».coeFn_stieltjesRiemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».coeFn_stieltjesRiemannLiouvilleLpCLM_one`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM_eq_conj`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM_one_eq_conj`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleLpCLM_add`,
  `Papers.«arxiv-2309.07148».continuous_stieltjesRiemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».continuousOn_stieltjesRiemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleIntegral_exp_one_const`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`):
  * Section 1 (Def. 1.3 and l. 111): `stieltjesRiemannLiouvilleIntegral`,
    `stieltjesRiemannLiouvilleIntegral_one`, `stieltjesRiemannLiouvilleLpCLM`,
    `coeFn_stieltjesRiemannLiouvilleLpCLM_one`.
  * Section 3 (Eq. `\label{Eq4}` and conjugation $I_{h, a^+}^\alpha =
    R_h \circ I_{h(a)^+}^\alpha \circ R_h^{-1}$):
    `stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp`,
    `stieltjesRiemannLiouvilleLpCLM_eq_conj`, `stieltjesRiemannLiouvilleLpCLM_one_eq_conj`,
    `stieltjesRiemannLiouvilleLpCLM_add`, `continuous_stieltjesRiemannLiouvilleLpCLM`.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter Function MeasureTheory Set
open scoped Convolution ENNReal Topology

/-- Left-sided Stieltjes Riemann–Liouville fractional integral of order $\alpha \in \mathbb{R}$ and
base point $a$ with respect to an integrator $h$ on $[a, b]$:
$(I_{h, a^+}^\alpha f)(t) =
\int_{(a, t)} \frac{(h(t) - h(s))^{\alpha - 1}}{\Gamma(\alpha)} f(s) h'(s)\,\mathrm{d}s$. -/
noncomputable def stieltjesRiemannLiouvilleIntegral (h : ℝ → ℝ) (α a b : ℝ)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo a t, ((h t - h s) ^ (α - 1) / Real.Gamma α) * f s * derivWithin h (Icc a b) s

/-- Definitional unfolding of `stieltjesRiemannLiouvilleIntegral`. -/
lemma stieltjesRiemannLiouvilleIntegral_def (h : ℝ → ℝ) (α a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    stieltjesRiemannLiouvilleIntegral h α a b f t =
      ∫ s in Ioo a t,
        ((h t - h s) ^ (α - 1) / Real.Gamma α) * f s * derivWithin h (Icc a b) s := by
  rw [stieltjesRiemannLiouvilleIntegral]

section StieltjesIntegralBasic

variable (h : ℝ → ℝ) (α a b : ℝ) (f : ℝ → ℝ)

/-- Whenever $t \le a$, `stieltjesRiemannLiouvilleIntegral h α a b f t = 0`. -/
@[grind =]
theorem stieltjesRiemannLiouvilleIntegral_of_le {t : ℝ} (ht : t ≤ a) :
    stieltjesRiemannLiouvilleIntegral h α a b f t = 0 := by
  rw [stieltjesRiemannLiouvilleIntegral_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- At the basepoint $a$, `stieltjesRiemannLiouvilleIntegral h α a b f a = 0`. -/
@[simp, grind =]
theorem stieltjesRiemannLiouvilleIntegral_same :
    stieltjesRiemannLiouvilleIntegral h α a b f a = 0 :=
  stieltjesRiemannLiouvilleIntegral_of_le h α a b f le_rfl

/-- `stieltjesRiemannLiouvilleIntegral` vanishes on the zero function. -/
@[simp, grind =]
theorem stieltjesRiemannLiouvilleIntegral_zero (t : ℝ) :
    stieltjesRiemannLiouvilleIntegral h α a b 0 t = 0 := by
  simp [stieltjesRiemannLiouvilleIntegral_def]

/-- `stieltjesRiemannLiouvilleIntegral` commutes with negation. -/
@[simp, grind =]
theorem stieltjesRiemannLiouvilleIntegral_neg (t : ℝ) :
    stieltjesRiemannLiouvilleIntegral h α a b (-f) t =
      -stieltjesRiemannLiouvilleIntegral h α a b f t := by
  simp only [stieltjesRiemannLiouvilleIntegral_def, Pi.neg_apply, mul_neg, neg_mul, integral_neg]

/-- `stieltjesRiemannLiouvilleIntegral` commutes with scalar multiplication. -/
@[simp, grind =]
theorem stieltjesRiemannLiouvilleIntegral_const_smul (c : ℝ) (t : ℝ) :
    stieltjesRiemannLiouvilleIntegral h α a b (c • f) t =
      c • stieltjesRiemannLiouvilleIntegral h α a b f t := by
  rw [stieltjesRiemannLiouvilleIntegral_def, stieltjesRiemannLiouvilleIntegral_def, smul_eq_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Interval-integral representation for $a \le t$. -/
theorem stieltjesRiemannLiouvilleIntegral_eq_intervalIntegral {t : ℝ} (hat : a ≤ t) :
    stieltjesRiemannLiouvilleIntegral h α a b f t = ∫ s in a..t,
      ((h t - h s) ^ (α - 1) / Real.Gamma α) * f s * derivWithin h (Icc a b) s := by
  rw [stieltjesRiemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo]

/-- At $\alpha = 1$ and $a \le t$, reduces to $\int_a^t f(s) h'(s)\,\mathrm{d}s$. -/
theorem stieltjesRiemannLiouvilleIntegral_one {t : ℝ} (hat : a ≤ t) :
    stieltjesRiemannLiouvilleIntegral h 1 a b f t =
      ∫ s in a..t, f s * derivWithin h (Icc a b) s := by
  rw [stieltjesRiemannLiouvilleIntegral_eq_intervalIntegral h 1 a b f hat]; simp

end StieltjesIntegralBasic

section ChangeOfVariablesAndBoundedOperator

variable {a b : ℝ} {h : ℝ → ℝ}

/-- Pointwise congruence on $[a, b]$ under a.e. equality on $[a, b]$. -/
theorem stieltjesRiemannLiouvilleIntegral_congr_ae {α : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hfg : f₁ =ᵐ[volume.restrict (Icc a b)] f₂) {t : ℝ} (ht : t ∈ Icc a b) :
    stieltjesRiemannLiouvilleIntegral h α a b f₁ t =
      stieltjesRiemannLiouvilleIntegral h α a b f₂ t := by
  rw [stieltjesRiemannLiouvilleIntegral_def, stieltjesRiemannLiouvilleIntegral_def]
  have hsub : Ioo a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfg] with s hs using by rw [hs]

/-- **Pointwise Change-of-Variables Theorem**: for $t \in [a, b]$,
$(I_{h, a^+}^\alpha f)(t) = (I_{h(a)^+}^\alpha (f \circ h^{-1}))(h(t))$. -/
theorem stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s)
    (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    stieltjesRiemannLiouvilleIntegral h α a b f t =
      riemannLiouvilleIntegral α (h a) (f ∘ smoothStieltjesInv h a b) (h t) := by
  have hsub : Ioo a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [riemannLiouvilleIntegral_def, ← image_Ioo_of_contDiffOn_derivWithin_pos hab hh hh' ht,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (hasDerivWithinAt_Icc_of_contDiffOn hab hh (hsub hs)).mono hsub)
      ((strictMonoOn_of_contDiffOn_derivWithin_pos hab hh hh').injOn.mono hsub),
    stieltjesRiemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc a b := hsub hs
  rw [abs_of_pos (hh' s hs_Icc), Function.comp_apply,
    smoothStieltjesInv_apply_self hab hh hh' hs_Icc, smul_eq_mul, smul_eq_mul]; ring

private noncomputable def rlTruncKernel (α L : ℝ) : ℝ → ℝ :=
  (Ioo 0 L).indicator fun u ↦ u ^ (α - 1) / Real.Gamma α

private lemma integrable_rlTruncKernel {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    Integrable (rlTruncKernel α L) volume := by
  rw [rlTruncKernel, integrable_indicator_iff measurableSet_Ioo]
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp h0).div_const _

private lemma integral_sub_left_volume (F : ℝ → ℝ) (x : ℝ) : (∫ s, F (x - s)) = ∫ u, F u := by
  simp_rw [sub_eq_add_neg]
  exact (integral_neg_eq_self (fun s ↦ F (x + s)) volume).trans (integral_add_left_eq_self F x)

private lemma convolution_rlTruncKernel_eq_riemannLiouvilleIntegral {α c d : ℝ} (g : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc c d) : (rlTruncKernel α (d - c) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((Ioo c d).indicator g)) x = riemannLiouvilleIntegral α c g x := by
  rw [convolution_lsmul]
  have hpoint : ∀ u : ℝ, rlTruncKernel α (d - c) u • (Ioo c d).indicator g (x - u) =
      (Ioo 0 (x - c)).indicator (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (x - u)) u := fun u ↦ by
    by_cases hu : u ∈ Ioo 0 (x - c)
    · have hu_dc : u ∈ Ioo 0 (d - c) := ⟨hu.1, hu.2.trans_le (sub_le_sub_right hx.2 c)⟩
      have hxu : x - u ∈ Ioo c d := ⟨by linarith [hu.2], by linarith [hu.1, hx.2]⟩
      simp [rlTruncKernel, indicator_of_mem hu, indicator_of_mem hu_dc, indicator_of_mem hxu]
    · rw [indicator_of_notMem hu]; by_cases hu0 : 0 < u
      · have hxc : x - c ≤ u := not_lt.mp fun hlt ↦ hu ⟨hu0, hlt⟩
        simp [indicator_of_notMem (fun h : x - u ∈ Ioo c d ↦ by linarith [h.1])]
      · simp [rlTruncKernel, indicator_of_notMem (fun h : u ∈ Ioo 0 (d - c) ↦ hu0 h.1)]
  simp_rw [hpoint]; rw [← integral_sub_left_volume _ x]
  have hchg : (fun s ↦ (Ioo 0 (x - c)).indicator
      (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (x - u)) (x - s)) =
      (Ioo c x).indicator (fun s ↦ ((x - s) ^ (α - 1) / Real.Gamma α) • g s) := by
    ext s; by_cases hs : s ∈ Ioo c x
    · have hxs : x - s ∈ Ioo 0 (x - c) := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
      simp [indicator_of_mem hs, indicator_of_mem hxs]
    · have hxs : x - s ∉ Ioo 0 (x - c) := fun h ↦ hs ⟨by linarith [h.2], sub_pos.mp h.1⟩
      simp [indicator_of_notMem hs, indicator_of_notMem hxs]
  rw [hchg, integral_indicator measurableSet_Ioo, riemannLiouvilleIntegral_def]

private lemma memLp_and_eLpNorm_riemannLiouvilleIntegral_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] {α c d : ℝ}
    (hcd : c < d) (hα : 0 < α) {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Icc c d))) :
    MemLp (riemannLiouvilleIntegral α c g) p (volume.restrict (Icc c d)) ∧
      eLpNorm (riemannLiouvilleIntegral α c g) p (volume.restrict (Icc c d)) ≤
        eLpNorm (rlTruncKernel α (d - c)) 1 volume * eLpNorm g p (volume.restrict (Icc c d)) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let k := rlTruncKernel α (d - c); let g₀ := (Ioo c d).indicator g
  have hk_int : Integrable k volume := integrable_rlTruncKernel hα (sub_pos.mpr hcd)
  have hg₀_mem : MemLp g₀ p volume := (memLp_indicator_iff_restrict
    measurableSet_Ioo.nullMeasurableSet).mpr (hg.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hg₀_eLp : eLpNorm g₀ p volume = eLpNorm g p (volume.restrict (Icc c d)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hlsmul : ‖L‖ₑ ≤ 1 := by
    rw [← ENNReal.coe_one, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact ContinuousLinearMap.opNNNorm_lsmul_le
  have hconv_bound : eLpNorm (k ⋆[L, volume] g₀) p (volume.restrict (Icc c d)) ≤
      eLpNorm k 1 volume * eLpNorm g p (volume.restrict (Icc c d)) := by
    calc eLpNorm (k ⋆[L, volume] g₀) p (volume.restrict (Icc c d))
        ≤ eLpNorm (k ⋆[L, volume] g₀) p volume := eLpNorm_restrict_le _ _ _ _
      _ ≤ ‖L‖ₑ * eLpNorm k 1 volume * eLpNorm g₀ p volume :=
          eLpNorm_convolution_le L hk_int.aestronglyMeasurable hg₀_mem.aestronglyMeasurable Fact.out
      _ ≤ 1 * eLpNorm k 1 volume * eLpNorm g₀ p volume := by gcongr
      _ = eLpNorm k 1 volume * eLpNorm g p (volume.restrict (Icc c d)) := by rw [one_mul, hg₀_eLp]
  have hae : (k ⋆[L, volume] g₀) =ᵐ[volume.restrict (Icc c d)] riemannLiouvilleIntegral α c g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact convolution_rlTruncKernel_eq_riemannLiouvilleIntegral g hx
  have hk_lt : eLpNorm k 1 volume < ∞ := (memLp_one_iff_integrable.mpr hk_int).eLpNorm_lt_top
  have hlt_top : eLpNorm (riemannLiouvilleIntegral α c g) p (volume.restrict (Icc c d)) < ∞ := by
    rw [← eLpNorm_congr_ae hae]
    exact hconv_bound.trans_lt (ENNReal.mul_lt_top hk_lt hg.eLpNorm_lt_top)
  exact ⟨memLp_iff.mpr hlt_top, by rwa [← eLpNorm_congr_ae hae]⟩

private lemma ae_add_riemannLiouvilleIntegral_aux {α c d : ℝ} (hcd : c < d) (hα : 0 < α)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntegrableOn g₁ (Icc c d)) (hg₂ : IntegrableOn g₂ (Icc c d)) :
    riemannLiouvilleIntegral α c (g₁ + g₂) =ᵐ[volume.restrict (Icc c d)]
      riemannLiouvilleIntegral α c g₁ + riemannLiouvilleIntegral α c g₂ := by
  let k := rlTruncKernel α (d - c)
  have hk_int : Integrable k volume := integrable_rlTruncKernel hα (sub_pos.mpr hcd)
  have hg₁₀ := (integrable_indicator_iff measurableSet_Ioo).mpr (hg₁.mono_set Ioo_subset_Icc_self)
  have hg₂₀ := (integrable_indicator_iff measurableSet_Ioo).mpr (hg₂.mono_set Ioo_subset_Icc_self)
  have hae₁ := ae_restrict_of_ae (s := Icc c d)
    (hk_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hg₁₀)
  have hae₂ := ae_restrict_of_ae (s := Icc c d)
    (hk_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hg₂₀)
  have hind : (Ioo c d).indicator (g₁ + g₂) = (Ioo c d).indicator g₁ + (Ioo c d).indicator g₂ :=
    Set.indicator_add (Ioo c d) g₁ g₂
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae₁, hae₂] with x hx hc₁ hc₂
  rw [Pi.add_apply, ← convolution_rlTruncKernel_eq_riemannLiouvilleIntegral (g₁ + g₂) hx,
    ← convolution_rlTruncKernel_eq_riemannLiouvilleIntegral g₁ hx,
    ← convolution_rlTruncKernel_eq_riemannLiouvilleIntegral g₂ hx, hind]
  exact hc₁.distrib_add hc₂

/-- $L^p$ boundedness of `stieltjesRiemannLiouvilleIntegral` on $[a, b]$ for $p \in [1, \infty]$
and $\alpha > 0$. -/
theorem memLp_stieltjesRiemannLiouvilleIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Icc a b))) :
    MemLp (stieltjesRiemannLiouvilleIntegral h α a b f) p (volume.restrict (Icc a b)) := by
  have hab' := lt_of_contDiffOn_derivWithin_pos hab hh hh'
  have hg := memLp_comp_smoothStieltjesInv hab hh hh' hf
  have hrl := (memLp_and_eLpNorm_riemannLiouvilleIntegral_aux hab' hα hg).1
  refine (memLp_comp_of_contDiffOn_derivWithin_pos hab hh hh' hrl).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α f ht).symm

private noncomputable def stieltjesRiemannLiouvilleLpCLMPos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α : ℝ} (hα : 0 < α) :
    Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) := by
  have hab' := lt_of_contDiffOn_derivWithin_pos hab hh hh'
  let R := stieltjesPullbackLpCLE p hab hh hh'
  let K := (eLpNorm (rlTruncKernel α (h b - h a)) 1 volume).toReal
  let hmem (f : Lp ℝ p (volume.restrict (Icc a b))) :=
    memLp_stieltjesRiemannLiouvilleIntegral hab hh hh' hα (Lp.memLp f)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (stieltjesRiemannLiouvilleIntegral h α a b f)
      map_add' := fun f₁ f₂ ↦ by
        ext1
        have hg₁ := memLp_one_iff_integrable.mp (memLp_comp_smoothStieltjesInv hab hh hh'
          ((Lp.memLp f₁).mono_exponent Fact.out))
        have hg₂ := memLp_one_iff_integrable.mp (memLp_comp_smoothStieltjesInv hab hh hh'
          ((Lp.memLp f₂).mono_exponent Fact.out))
        have hae_rl := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
          (ae_add_riemannLiouvilleIntegral_aux hab' hα hg₁ hg₂)
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem f₁).toLp _) ((hmem f₂).toLp _), (hmem f₁).coeFn_toLp,
          (hmem f₂).coeFn_toLp, ae_restrict_mem measurableSet_Icc, hae_rl] with
          t ht hadd hf₁ hf₂ ht_mem hrl
        rw [ht, stieltjesRiemannLiouvilleIntegral_congr_ae (Lp.coeFn_add f₁ f₂) ht_mem,
          stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α _ ht_mem,
          show (⇑f₁ + ⇑f₂) ∘ smoothStieltjesInv h a b =
            (⇑f₁ ∘ smoothStieltjesInv h a b) + (⇑f₂ ∘ smoothStieltjesInv h a b) from rfl,
          hrl, Pi.add_apply,
          ← stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α f₁
            ht_mem,
          ← stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α f₂
            ht_mem,
          hadd, Pi.add_apply, hf₁, hf₂]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht hsmul hf ht_mem
        rw [RingHom.id_apply, ht,
          stieltjesRiemannLiouvilleIntegral_congr_ae (Lp.coeFn_smul c f) ht_mem,
          stieltjesRiemannLiouvilleIntegral_const_smul, hsmul, Pi.smul_apply, hf] }
    (‖R.toContinuousLinearMap‖ * K * ‖R.symm.toContinuousLinearMap‖) fun f ↦ ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  let g := R.symm f
  obtain ⟨hrl_mem, hrl_bound⟩ :=
    memLp_and_eLpNorm_riemannLiouvilleIntegral_aux hab' hα (Lp.memLp g)
  let w := hrl_mem.toLp (riemannLiouvilleIntegral α (h a) g)
  have hrl_congr : ∀ u ∈ Icc (h a) (h b), riemannLiouvilleIntegral α (h a) g u =
      riemannLiouvilleIntegral α (h a) (f ∘ smoothStieltjesInv h a b) u := fun u hu ↦ by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hsub : Ioo (h a) u ⊆ Icc (h a) (h b) := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hu.2⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (coeFn_stieltjesPullbackLpCLE_symm p hab hh hh' f)] with s hs using by rw [hs]
  have heq_Rw : (hmem f).toLp (stieltjesRiemannLiouvilleIntegral h α a b f) = R w := by
    ext1
    have hwc := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
      hrl_mem.coeFn_toLp
    filter_upwards [(hmem f).coeFn_toLp, coeFn_stieltjesPullbackLpCLE p hab hh hh' w, hwc,
      ae_restrict_mem measurableSet_Icc] with t ht hRw hwt ht_mem
    have hht : h t ∈ Icc (h a) (h b) :=
      image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t, ht_mem, rfl⟩
    rw [ht, hRw, Function.comp_apply, hwt, hrl_congr (h t) hht,
      stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α f ht_mem]
  have hk_ne_top : eLpNorm (rlTruncKernel α (h b - h a)) 1 volume ≠ ∞ :=
    (memLp_one_iff_integrable.mpr (integrable_rlTruncKernel hα (sub_pos.mpr hab'))).eLpNorm_ne_top
  have hw_le : ‖w‖ ≤ K * ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]; dsimp only [K]; rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk_ne_top (Lp.eLpNorm_ne_top g)) hrl_bound
  rw [heq_Rw]
  calc ‖R w‖ ≤ ‖R.toContinuousLinearMap‖ * ‖w‖ := R.toContinuousLinearMap.le_opNorm w
    _ ≤ ‖R.toContinuousLinearMap‖ * (K * ‖g‖) := by gcongr
    _ ≤ ‖R.toContinuousLinearMap‖ * (K * (‖R.symm.toContinuousLinearMap‖ * ‖f‖)) := by
        gcongr; exact R.symm.toContinuousLinearMap.le_opNorm f
    _ = (‖R.toContinuousLinearMap‖ * K * ‖R.symm.toContinuousLinearMap‖) * ‖f‖ := by ring

/-- Bundled continuous linear operator $I_{h, a^+}^\alpha \in \mathcal{B}(L^p[a, b])$ for
$p \in [1, \infty]$, constructed directly from `stieltjesRiemannLiouvilleIntegral` via
`LinearMap.mkContinuous` for $\alpha > 0$ (and `0` when $\neg\, 0 < \alpha$). -/
noncomputable def stieltjesRiemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (α : ℝ) :
    Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) := by
  classical exact if hα : 0 < α then stieltjesRiemannLiouvilleLpCLMPos p hab hh hh' hα else 0

/-- For $\alpha \le 0$, `stieltjesRiemannLiouvilleLpCLM p hab hh hh' α = 0`. -/
theorem stieltjesRiemannLiouvilleLpCLM_of_nonpos (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {α : ℝ} (hα : α ≤ 0) :
    stieltjesRiemannLiouvilleLpCLM p hab hh hh' α = 0 := by
  classical simp only [stieltjesRiemannLiouvilleLpCLM, hα.not_gt, ↓reduceDIte]

/-- Almost-everywhere evaluation formula for `stieltjesRiemannLiouvilleLpCLM` when $\alpha > 0$:
agrees a.e. on $[a, b]$ with `stieltjesRiemannLiouvilleIntegral h α a b f`. -/
theorem coeFn_stieltjesRiemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (stieltjesRiemannLiouvilleLpCLM p hab hh hh' α f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      stieltjesRiemannLiouvilleIntegral h α a b f := by
  classical
  have heq : stieltjesRiemannLiouvilleLpCLM p hab hh hh' α =
      stieltjesRiemannLiouvilleLpCLMPos p hab hh hh' hα := by
    simp only [stieltjesRiemannLiouvilleLpCLM, hα, ↓reduceDIte]
  rw [heq]; exact (memLp_stieltjesRiemannLiouvilleIntegral hab hh hh' hα (Lp.memLp f)).coeFn_toLp

/-- At $\alpha = 1$, `stieltjesRiemannLiouvilleLpCLM` agrees a.e. on $[a, b]$ with
$t \mapsto \int_a^t f(s) h'(s)\,\mathrm{d}s$. -/
theorem coeFn_stieltjesRiemannLiouvilleLpCLM_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ∫ s in a..t, f s * derivWithin h (Icc a b) s := by
  filter_upwards [coeFn_stieltjesRiemannLiouvilleLpCLM p hab hh hh' zero_lt_one f,
    ae_restrict_mem measurableSet_Icc] with t ht ht_mem
  rw [ht, stieltjesRiemannLiouvilleIntegral_one h a b f ht_mem.1]

/-- **Operator conjugation identity**: for every $\alpha > 0$ and $1 \le p \le \infty$,
$I_{h, a^+}^\alpha = R_h \circ I_{h(a)^+}^\alpha \circ R_h^{-1}$ in $\mathcal{B}(L^p[a, b])$. -/
theorem stieltjesRiemannLiouvilleLpCLM_eq_conj (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {α : ℝ} (hα : 0 < α) :
    stieltjesRiemannLiouvilleLpCLM p hab hh hh' α =
      (stieltjesPullbackLpCLE p hab hh hh').toContinuousLinearMap.comp
        ((riemannLiouvilleLpCLM p (h a) (h b) α).comp
          (stieltjesPullbackLpCLE p hab hh hh').symm.toContinuousLinearMap) := by
  let R := stieltjesPullbackLpCLE p hab hh hh'
  ext1 f; refine Lp.ext ?_
  let g := R.symm f
  have hrl_congr : ∀ u ∈ Icc (h a) (h b), riemannLiouvilleIntegral α (h a) g u =
      riemannLiouvilleIntegral α (h a) (f ∘ smoothStieltjesInv h a b) u := fun u hu ↦ by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hsub : Ioo (h a) u ⊆ Icc (h a) (h b) := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hu.2⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (coeFn_stieltjesPullbackLpCLE_symm p hab hh hh' f)] with s hs using by rw [hs]
  have hcoe_rl := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
    (coeFn_riemannLiouvilleLpCLM hα g)
  filter_upwards [coeFn_stieltjesRiemannLiouvilleLpCLM p hab hh hh' hα f,
    coeFn_stieltjesPullbackLpCLE p hab hh hh' (riemannLiouvilleLpCLM p (h a) (h b) α g),
    hcoe_rl, ae_restrict_mem measurableSet_Icc] with t ht_lhs ht_rhs ht_rl ht_mem
  have hht : h t ∈ Icc (h a) (h b) :=
    image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t, ht_mem, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (stieltjesRiemannLiouvilleLpCLM p hab hh hh' α f : ℝ → ℝ) t =
    (R (riemannLiouvilleLpCLM p (h a) (h b) α g) : ℝ → ℝ) t
  rw [ht_lhs, ht_rhs, Function.comp_apply, ht_rl, hrl_congr (h t) hht,
    stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α f ht_mem]

/-- Conjugation identity at $\alpha = 1$:
$I_{h, a^+}^1 = R_h \circ I_{h(a)^+}^1 \circ R_h^{-1}$ in $\mathcal{B}(L^p[a, b])$. -/
theorem stieltjesRiemannLiouvilleLpCLM_one_eq_conj (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    {h : ℝ → ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 =
      (stieltjesPullbackLpCLE p hab hh hh').toContinuousLinearMap.comp
        ((riemannLiouvilleLpCLM p (h a) (h b) 1).comp
          (stieltjesPullbackLpCLE p hab hh hh').symm.toContinuousLinearMap) :=
  stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' zero_lt_one

/-- Stieltjes semigroup Index Law
$I_{h, a^+}^{\alpha + \beta} = I_{h, a^+}^\alpha \circ I_{h, a^+}^\beta$ on
$\mathcal{B}(L^p[a, b])$ for $\alpha, \beta > 0$ and $1 \le p \le \infty$. -/
theorem stieltjesRiemannLiouvilleLpCLM_add (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    stieltjesRiemannLiouvilleLpCLM p hab hh hh' (α + β) =
      (stieltjesRiemannLiouvilleLpCLM p hab hh hh' α).comp
        (stieltjesRiemannLiouvilleLpCLM p hab hh hh' β) := by
  let R := stieltjesPullbackLpCLE p hab hh hh'
  rw [stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' (add_pos hα hβ),
    stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' hα,
    stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' hβ,
    riemannLiouvilleLpCLM_add p (h a) (h b) hα hβ]
  ext1 f
  simp

/-- Operator-norm continuity of $\alpha \mapsto I_{h, a^+}^\alpha$ on $(0, \infty)$ into
$\mathcal{B}(L^p[a, b])$. -/
theorem continuous_stieltjesRiemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Continuous (fun α : Ioi (0 : ℝ) ↦ stieltjesRiemannLiouvilleLpCLM p hab hh hh' α.1) := by
  let R := stieltjesPullbackLpCLE p hab hh hh'
  have heq : (fun α : Ioi (0 : ℝ) ↦ stieltjesRiemannLiouvilleLpCLM p hab hh hh' α.1) =
      fun α : Ioi (0 : ℝ) ↦ compProdLeft R.toContinuousLinearMap
        (compProdRight R.symm.toContinuousLinearMap (riemannLiouvilleLpCLM p (h a) (h b) α.1)) :=
    funext fun α ↦ by
      rw [compProdLeft_apply, compProdRight_apply]
      exact stieltjesRiemannLiouvilleLpCLM_eq_conj p hab hh hh' α.2
  rw [heq]
  exact ((continuous_compProdLeft R.toContinuousLinearMap).comp
    (continuous_compProdRight R.symm.toContinuousLinearMap)).comp
      (continuous_riemannLiouvilleLpCLM p (h a) (h b))

/-- Continuity of `stieltjesRiemannLiouvilleLpCLM p hab hh hh'` on $(0, \infty)$ in the
operator-norm topology. -/
theorem continuousOn_stieltjesRiemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    {h : ℝ → ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ContinuousOn (stieltjesRiemannLiouvilleLpCLM p hab hh hh') (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_stieltjesRiemannLiouvilleLpCLM p hab hh hh')

/-- Canonical `StieltjesFunction ℝ` extending a smooth strictly-increasing integrator
$h \in C^1([a, b])$ ($h' > 0$) to $\mathbb{R}$ via `smoothStieltjesExt`. -/
noncomputable def stieltjesIntegrator {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) : StieltjesFunction ℝ where
  toFun := smoothStieltjesExt h a b
  mono' := (strictMono_smoothStieltjesExt hab hh hh').monotone
  right_continuous' _ := (continuous_smoothStieltjesExt hab hh).continuousAt.continuousWithinAt

/-- `stieltjesIntegrator` agrees with $h$ on $[a, b]$. -/
@[simp, grind =]
theorem stieltjesIntegrator_of_mem_Icc {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    stieltjesIntegrator hab hh hh' t = h t :=
  smoothStieltjesExt_of_mem_Icc h ht

/-- On $(a, b]$, the Lebesgue–Stieltjes measure `H.measure` of any `H : StieltjesFunction ℝ`
agreeing with $h \in C^1([a, b])$ ($h' > 0$) on $[a, b]$ has density $h'$ with respect to Lebesgue
measure. -/
theorem stieltjesMeasure_restrict_Ioc_eq_withDensity {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s)
    (H : StieltjesFunction ℝ) (hH : EqOn H h (Icc a b)) :
    H.measure.restrict (Ioc a b) =
      (volume.restrict (Ioc a b)).withDensity
        (fun s ↦ ENNReal.ofReal (derivWithin h (Icc a b) s)) := by
  refine Measure.ext_of_Ioc _ _ fun u v huv ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc]
  let c := max u a
  let d := min v b
  change H.measure (Ioc c d) =
    ∫⁻ s in Ioc c d, ENNReal.ofReal (derivWithin h (Icc a b) s)
  rcases le_or_gt d c with hdc | hcd
  · rw [Ioc_eq_empty_of_le hdc, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  · have hc_mem : c ∈ Icc a b := ⟨le_max_right u a, hcd.le.trans (min_le_right v b)⟩
    have hd_mem : d ∈ Icc a b := ⟨(le_max_right u a).trans hcd.le, min_le_right v b⟩
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc_mem.1 hd_mem.2
    have hd_cont : ContinuousOn (derivWithin h (Icc a b)) (Icc c d) :=
      (continuousOn_derivWithin_Icc hab hh).mono hsub
    have hd_int : IntegrableOn (derivWithin h (Icc a b)) (Ioc c d) volume :=
      hd_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hd_nn : 0 ≤ᵐ[volume.restrict (Ioc c d)] derivWithin h (Icc a b) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hh' s (hsub (Ioc_subset_Icc_self hs))).le
    have hftc : ∫ s in c..d, derivWithin h (Icc a b) s = h d - h c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le (hh.continuousOn.mono hsub)
        (fun s hs ↦ (hasDerivWithinAt_Icc_of_contDiffOn hab hh
          (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hc_mem.1 hs.1) (lt_of_lt_of_le hs.2 hd_mem.2)))
        (hd_cont.intervalIntegrable_of_Icc hcd.le)
    rw [H.measure_Ioc c d, hH hd_mem, hH hc_mem, ← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn,
      ← intervalIntegral.integral_of_le hcd.le, hftc]

/-- At order $\alpha = 1$, `stieltjesRiemannLiouvilleIntegral h 1 a b f t` coincides for every
$t \in [a, b]$ with the canonical Lebesgue–Stieltjes integral $\int_{(a, t]} f(s)\,\mathrm{d}H(s)$
for any `H : StieltjesFunction ℝ` agreeing with $h$ on $[a, b]$. -/
theorem stieltjesRiemannLiouvilleIntegral_one_eq_stieltjesMeasure {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s)
    (H : StieltjesFunction ℝ) (hH : EqOn H h (Icc a b)) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    stieltjesRiemannLiouvilleIntegral h 1 a b f t = ∫ s in Ioc a t, f s ∂H.measure := by
  have hsub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc_right ht.2
  have hmeas : H.measure.restrict (Ioc a t) =
      (volume.restrict (Ioc a t)).withDensity
        (fun s ↦ ENNReal.ofReal (derivWithin h (Icc a b) s)) := by
    rw [← Measure.restrict_restrict_of_subset hsub,
      stieltjesMeasure_restrict_Ioc_eq_withDensity hab hh hh' H hH,
      restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
  have hae_meas : AEMeasurable (fun s ↦ ENNReal.ofReal (derivWithin h (Icc a b) s))
      (volume.restrict (Ioc a t)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuousOn_derivWithin_Icc hab hh).mono
        (hsub.trans Ioc_subset_Icc_self)).aemeasurable measurableSet_Ioc)
  rw [hmeas, integral_withDensity_eq_integral_toReal_smul₀ hae_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    stieltjesRiemannLiouvilleIntegral_one h a b f ht.1, intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [ENNReal.toReal_ofReal (hh' s hs_mem).le, smul_eq_mul, mul_comm]

/-- On $L^p[a, b]$ ($1 \le p \le \infty$), `stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 f`
agrees almost everywhere on $[a, b]$ with the canonical Lebesgue–Stieltjes integral operator
$t \mapsto \int_{(a, t]} f(s)\,\mathrm{d}H(s)$ for any `H : StieltjesFunction ℝ` agreeing with $h$
on $[a, b]$. -/
theorem coeFn_stieltjesRiemannLiouvilleLpCLM_one_eq_stieltjesMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {a b : ℝ} {h : ℝ → ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s)
    (H : StieltjesFunction ℝ) (hH : EqOn H h (Icc a b))
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (stieltjesRiemannLiouvilleLpCLM p hab hh hh' 1 f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ∫ s in Ioc a t, f s ∂H.measure := by
  filter_upwards [coeFn_stieltjesRiemannLiouvilleLpCLM p hab hh hh' zero_lt_one f,
    ae_restrict_mem measurableSet_Icc] with t ht ht_mem
  rw [ht, stieltjesRiemannLiouvilleIntegral_one_eq_stieltjesMeasure hab hh hh' H hH f ht_mem]

/-- Concrete nonlinear smooth-integrator witness on $[0, 1]$: $h = \exp$ satisfies the standing
$C^1$ positive-derivative hypotheses on $[0, 1]$ and
$(I_{\exp, 0^+}^1 c)(t) = c (\mathrm{e}^t - 1)$ for every $t \in [0, 1]$. -/
theorem stieltjesRiemannLiouvilleIntegral_exp_one_const (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ 1 Real.exp (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin Real.exp (Icc 0 1) s) ∧
      stieltjesRiemannLiouvilleIntegral Real.exp 1 0 1 (fun _ ↦ c) t = c * (Real.exp t - 1) := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin Real.exp (Icc 0 1) s = Real.exp s := fun s hs ↦
    (Real.hasDerivAt_exp s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs)
  refine ⟨Real.contDiff_exp.contDiffOn, fun s hs ↦ by rw [hd s hs]; exact Real.exp_pos s, ?_⟩
  rw [stieltjesRiemannLiouvilleIntegral_one Real.exp 0 1 _ ht.1]
  have hcongr : ∫ s in (0 : ℝ)..t, c * derivWithin Real.exp (Icc 0 1) s =
      ∫ s in (0 : ℝ)..t, c * Real.exp s := intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; rw [hd s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]

end ChangeOfVariablesAndBoundedOperator

end Papers.arxiv_2309_07148
