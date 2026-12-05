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

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Convolution.Young

/-!
# Fractional Kernels and Shifted Causal Convolution on $L^p[a, b]$

Develops the interval-integral formulas for `MeasureTheory.riemannLiouvilleIntegral`, the
fractional kernel $g_{a, \alpha}(t) = \frac{(t - a)^{\alpha - 1}}{\Gamma(\alpha)}$ in $L^1[a, b]$
with its exact norm and continuity on $(0, \infty)$, and the shifted causal convolution operator
$C_a : L^1[a, b] \to \mathcal{B}(L^p[a, b])$ ($1 \le p \le \infty$) via Young's inequality.

## Main declarations

* `Papers.«arxiv-2309.07148».riemannLiouvilleIntegral_eq_intervalIntegral`,
  `Papers.«arxiv-2309.07148».riemannLiouvilleIntegral_eq_intervalIntegral_shift`
* `Papers.«arxiv-2309.07148».riemannLiouvilleKernel`,
  `Papers.«arxiv-2309.07148».memLp_one_riemannLiouvilleKernel`,
  `Papers.«arxiv-2309.07148».riemannLiouvilleKernelL1`,
  `Papers.«arxiv-2309.07148».norm_riemannLiouvilleKernelL1`,
  `Papers.«arxiv-2309.07148».continuous_riemannLiouvilleKernelL1`
* `Papers.«arxiv-2309.07148».intervalConv`, `Papers.«arxiv-2309.07148».intervalConvCLM`,
  `Papers.«arxiv-2309.07148».coeFn_intervalConvCLM`,
  `Papers.«arxiv-2309.07148».norm_intervalConvCLM_apply_le`,
  `Papers.«arxiv-2309.07148».norm_intervalConvCLM_le`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_one_comm`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_comp`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_one_assoc`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_comm_comp`,
  `Papers.«arxiv-2309.07148».coeFn_intervalConvCLM_const_one`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 1):
  * Def. 1.1 (`\label{Lio}`, l. 92): `riemannLiouvilleIntegral_eq_intervalIntegral`,
    `riemannLiouvilleIntegral_eq_intervalIntegral_shift`.
  * Operators $C_a$ (ll. 113–115): `intervalConv`, `intervalConvCLM`, `coeFn_intervalConvCLM`,
    `norm_intervalConvCLM_apply_le`, `norm_intervalConvCLM_le`, `intervalConvCLM_one_comm`,
    `intervalConvCLM_comp`, `intervalConvCLM_one_assoc`, `intervalConvCLM_comm_comp`,
    `coeFn_intervalConvCLM_const_one`.
  * Eq. (1.1) (`\label{Eq}`, ll. 128–131): `riemannLiouvilleKernel`,
    `memLp_one_riemannLiouvilleKernel`, `riemannLiouvilleKernelL1`, `norm_riemannLiouvilleKernelL1`,
    `continuous_riemannLiouvilleKernelL1`.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

/-! ### Interval-Integral Representations and the Fractional Kernel $g_{a, \alpha}$ -/

/-- For $a \le t$, `riemannLiouvilleIntegral α a f t` equals
$\int_a^t \frac{(t - s)^{\alpha - 1}}{\Gamma(\alpha)} f(s)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_eq_intervalIntegral {α a t : ℝ} (hat : a ≤ t) (f : ℝ → ℝ) :
    riemannLiouvilleIntegral α a f t =
      ∫ s in a..t, ((t - s) ^ (α - 1) / Real.Gamma α) * f s := by
  rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo]; rfl

/-- Reflected interval-integral formula: for $a \le t$,
$(I_{a^+}^\alpha f)(t) =
\int_a^t \frac{(s - a)^{\alpha - 1}}{\Gamma(\alpha)} f(t - s + a)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_eq_intervalIntegral_shift {α a t : ℝ} (hat : a ≤ t)
    (f : ℝ → ℝ) : riemannLiouvilleIntegral α a f t =
      ∫ s in a..t, ((s - a) ^ (α - 1) / Real.Gamma α) * f (t - s + a) := by
  rw [riemannLiouvilleIntegral_eq_intervalIntegral hat f]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ ((s - a) ^ (α - 1) / Real.Gamma α) * f (t - s + a)) (t + a) (a := a) (b := t)
  rw [show t + a - t = a by ring, show t + a - a = t by ring] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [show t + a - s - a = t - s by ring, show t - (t + a - s) + a = s by ring]

/-- Fractional kernel $g_{a, \alpha}(t) = \frac{(t - a)^{\alpha - 1}}{\Gamma(\alpha)}$. -/
noncomputable def riemannLiouvilleKernel (a α t : ℝ) : ℝ := (t - a) ^ (α - 1) / Real.Gamma α

/-- Definitional formula for `riemannLiouvilleKernel`. -/
lemma riemannLiouvilleKernel_def (a α : ℝ) :
    riemannLiouvilleKernel a α = fun t ↦ (t - a) ^ (α - 1) / Real.Gamma α := by
  ext t; rw [riemannLiouvilleKernel]

/-- Pointwise formula for `riemannLiouvilleKernel`. -/
@[simp, grind =] theorem riemannLiouvilleKernel_apply (a α t : ℝ) :
    riemannLiouvilleKernel a α t = (t - a) ^ (α - 1) / Real.Gamma α := by
  rw [riemannLiouvilleKernel]

private lemma integrableOn_sub_rpow_Ioo_right {a b α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ (t - a) ^ (α - 1)) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba]; exact integrableOn_empty
  · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (by simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right a)

private lemma integral_sub_rpow_Ioo_right {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    (∫ t in Ioo a b, (t - a) ^ (α - 1)) = (b - a) ^ α / α := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (α - 1)) a, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

/-- For $\alpha > 0$ and all $a, b \in \mathbb{R}$, `riemannLiouvilleKernel a α` belongs to
$L^1[a, b]$. -/
theorem memLp_one_riemannLiouvilleKernel (a b : ℝ) {α : ℝ} (hα : 0 < α) :
    MemLp (riemannLiouvilleKernel a α) 1 (volume.restrict (Icc a b)) := by
  rw [memLp_one_iff_integrable]
  change IntegrableOn (riemannLiouvilleKernel a α) (Icc a b) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioo, riemannLiouvilleKernel_def]
  exact (integrableOn_sub_rpow_Ioo_right hα).div_const (Real.Gamma α)

/-- Fractional kernel $g_{a, \alpha}$ bundled in $L^1[a, b]$ for $\alpha > 0$. -/
noncomputable def riemannLiouvilleKernelL1 (a b : ℝ) {α : ℝ} (hα : 0 < α) :
    Lp ℝ 1 (volume.restrict (Icc a b)) :=
  (memLp_one_riemannLiouvilleKernel a b hα).toLp (riemannLiouvilleKernel a α)

/-- Definitional formula for `riemannLiouvilleKernelL1`. -/
lemma riemannLiouvilleKernelL1_def (a b : ℝ) {α : ℝ} (hα : 0 < α) :
    riemannLiouvilleKernelL1 a b hα =
      (memLp_one_riemannLiouvilleKernel a b hα).toLp (riemannLiouvilleKernel a α) := by
  rw [riemannLiouvilleKernelL1]

/-- Almost-everywhere representative of `riemannLiouvilleKernelL1` on $[a, b]$. -/
theorem coeFn_riemannLiouvilleKernelL1 (a b : ℝ) {α : ℝ} (hα : 0 < α) :
    (riemannLiouvilleKernelL1 a b hα : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      riemannLiouvilleKernel a α := by
  rw [riemannLiouvilleKernelL1_def]; exact (memLp_one_riemannLiouvilleKernel a b hα).coeFn_toLp

/-- Exact $L^1[a, b]$ norm $\|g_{a, \alpha}\|_{L^1[a, b]} =
\frac{(b - a)^\alpha}{\Gamma(\alpha + 1)}$ for $a \le b$ and $\alpha > 0$. -/
@[simp, grind =] theorem norm_riemannLiouvilleKernelL1 {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    ‖riemannLiouvilleKernelL1 a b hα‖ = (b - a) ^ α / Real.Gamma (α + 1) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hcongr : ∫ t, ‖(riemannLiouvilleKernelL1 a b hα : ℝ → ℝ) t‖ ∂volume.restrict (Icc a b) =
      ∫ t in Icc a b, ‖riemannLiouvilleKernel a α t‖ :=
    integral_congr_ae <| (coeFn_riemannLiouvilleKernelL1 a b hα).mono fun t ht ↦ by dsimp; rw [ht]
  rw [L1.norm_eq_integral_norm, hcongr, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hpos : ∫ t in Ioo a b, ‖riemannLiouvilleKernel a α t‖ =
      (∫ t in Ioo a b, (t - a) ^ (α - 1)) / Real.Gamma α := by
    rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [riemannLiouvilleKernel_apply, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _), abs_of_pos hG]
  rw [hpos, integral_sub_rpow_Ioo_right hab hα, Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', hG.ne']

/-- Continuity of $\alpha \mapsto g_{a, \alpha} \in L^1[a, b]$ on $(0, \infty)$ for all
$a, b \in \mathbb{R}$. -/
theorem continuous_riemannLiouvilleKernelL1 (a b : ℝ) :
    Continuous (fun α : Ioi (0 : ℝ) ↦ riemannLiouvilleKernelL1 a b α.2) := by
  rw [continuous_iff_continuousAt]; intro α₀; have hα₀ : 0 < (α₀ : ℝ) := α₀.2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq (α : Ioi (0 : ℝ)) :
      ‖riemannLiouvilleKernelL1 a b α.2 - riemannLiouvilleKernelL1 a b hα₀‖ =
        ∫ t in Ioo a b, ‖riemannLiouvilleKernel a α.1 t - riemannLiouvilleKernel a α₀.1 t‖ := by
    have hae : ∫ t, ‖(riemannLiouvilleKernelL1 a b α.2 -
          riemannLiouvilleKernelL1 a b hα₀ : Lp ℝ 1 _) t‖ ∂volume.restrict (Icc a b) =
        ∫ t in Icc a b, ‖riemannLiouvilleKernel a α.1 t - riemannLiouvilleKernel a α₀.1 t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (riemannLiouvilleKernelL1 a b α.2)
          (riemannLiouvilleKernelL1 a b hα₀), coeFn_riemannLiouvilleKernelL1 a b α.2,
        coeFn_riemannLiouvilleKernelL1 a b hα₀] with t ht h1 h2
      rw [ht, Pi.sub_apply, h1, h2]
    rw [L1.norm_eq_integral_norm, hae, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  simp_rw [hnorm_eq]
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ (Real.Gamma x)⁻¹)
      (Icc ((α₀ : ℝ) / 2) (2 * (α₀ : ℝ))) := fun x hx ↦
    (((Real.differentiableAt_Gamma fun m ↦
      by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt).inv₀
      (Real.Gamma_pos_of_pos (by linarith [hx.1])).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_inv
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC (α₀ : ℝ) ⟨by linarith, by linarith⟩)
  let bound : ℝ → ℝ := fun t ↦
    2 * C * ((t - a) ^ ((α₀ : ℝ) / 2 - 1) + (t - a) ^ (2 * (α₀ : ℝ) - 1))
  have hbound_int : IntegrableOn bound (Ioo a b) volume :=
    ((integrableOn_sub_rpow_Ioo_right (a := a) (b := b) (by positivity : 0 < (α₀ : ℝ) / 2)).add
      (integrableOn_sub_rpow_Ioo_right (a := a) (b := b)
        (by positivity : 0 < 2 * (α₀ : ℝ)))).const_mul (2 * C)
  have hdom : Tendsto (fun α : Ioi (0 : ℝ) ↦
      ∫ t in Ioo a b, ‖riemannLiouvilleKernel a α.1 t - riemannLiouvilleKernel a α₀.1 t‖)
      (𝓝 α₀) (𝓝 (∫ _ in Ioo a b, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun α ↦ ?_; simp_rw [riemannLiouvilleKernel_apply]
      exact ((((measurable_id.sub measurable_const).pow_const _).div_const _).sub
        (((measurable_id.sub measurable_const).pow_const _).div_const _)).norm.aestronglyMeasurable
    · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith : (α₀ : ℝ) / 2 < α₀) (by linarith : (α₀ : ℝ) < 2 * α₀))]
        with α hα_in
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have h_single (x : ℝ) (hx : x ∈ Icc ((α₀ : ℝ) / 2) (2 * (α₀ : ℝ))) :
          ‖riemannLiouvilleKernel a x t‖ ≤
            C * ((t - a) ^ ((α₀ : ℝ) / 2 - 1) + (t - a) ^ (2 * (α₀ : ℝ) - 1)) := by
        have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith [hx.1])
        have hCx : (Real.Gamma x)⁻¹ ≤ C := by
          simpa only [norm_inv, Real.norm_eq_abs, abs_of_pos hGx] using hC x hx
        have hrpow_le : (t - a) ^ (x - 1) ≤
            (t - a) ^ ((α₀ : ℝ) / 2 - 1) + (t - a) ^ (2 * (α₀ : ℝ) - 1) := by
          rcases le_or_gt (t - a) 1 with hle1 | hgt1
          · linarith [Real.rpow_le_rpow_of_exponent_ge hta hle1 (by linarith [hx.1] :
              (α₀ : ℝ) / 2 - 1 ≤ x - 1), Real.rpow_nonneg hta.le (2 * (α₀ : ℝ) - 1)]
          · linarith [Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith [hx.2] :
              x - 1 ≤ 2 * (α₀ : ℝ) - 1), Real.rpow_nonneg hta.le ((α₀ : ℝ) / 2 - 1)]
        rw [riemannLiouvilleKernel_apply, div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hta _), abs_of_pos (inv_pos.mpr hGx), mul_comm]
        exact mul_le_mul hCx hrpow_le (Real.rpow_pos_of_pos hta _).le hC_nn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ((add_le_add (h_single α.1 ⟨hα_in.1.le, hα_in.2.le⟩)
        (h_single α₀.1 ⟨by linarith, by linarith⟩)).trans_eq ?_)
      dsimp only [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcont_pt : ContinuousAt (fun x : ℝ ↦ riemannLiouvilleKernel a x t) α₀.1 := by
        simp_rw [riemannLiouvilleKernel_apply]
        exact ((Real.continuousAt_const_rpow (sub_pos.mpr ht.1).ne').comp
          (continuousAt_id.sub continuousAt_const)).div
          (Real.differentiableAt_Gamma fun m ↦
            by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
          (Real.Gamma_pos_of_pos hα₀).ne'
      have hsub_cont : ContinuousAt (fun α : Ioi (0 : ℝ) ↦
          ‖riemannLiouvilleKernel a α.1 t - riemannLiouvilleKernel a α₀.1 t‖) α₀ :=
        ((hcont_pt.comp continuous_subtype_val.continuousAt).sub continuousAt_const).norm
      simpa using hsub_cont.tendsto
  simpa using hdom

/-! ### Shifted Causal Convolution on $[a, b]$ and the Operator $C_a$ -/

/-- Shifted causal convolution $(g *_a f)(t) = \int_{(a, t)} g(t - s + a) f(s)\,\mathrm{d}s$. -/
noncomputable def intervalConv (a : ℝ) (g f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo a t, g (t - s + a) * f s

/-- Definitional formula for `intervalConv`. -/
lemma intervalConv_def (a : ℝ) (g f : ℝ → ℝ) (t : ℝ) :
    intervalConv a g f t = ∫ s in Ioo a t, g (t - s + a) * f s := by rw [intervalConv]

/-- For $a \le t$, `intervalConv a g f t = ∫ s in a..t, g (t - s + a) * f s`. -/
theorem intervalConv_eq_intervalIntegral {a t : ℝ} (hat : a ≤ t) (g f : ℝ → ℝ) :
    intervalConv a g f t = ∫ s in a..t, g (t - s + a) * f s := by
  rw [intervalConv_def, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]

/-- Bridge from `intervalConv` to `MeasureTheory.posConvolution` for $a \le t$. -/
theorem intervalConv_eq_posConvolution {a t : ℝ} (hat : a ≤ t) (g f : ℝ → ℝ) :
    intervalConv a g f t = posConvolution (fun u ↦ g (u + a)) (fun u ↦ f (u + a))
      (ContinuousLinearMap.mul ℝ ℝ) volume (t - a) := by
  rw [intervalConv_eq_intervalIntegral hat g f,
    posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ (sub_nonneg.mpr hat)]
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun u ↦ g (t - a - u + a) * f (u + a)) a (a := a) (b := t)
  rw [sub_self] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [show t - a - (s - a) + a = t - s + a by ring, sub_add_cancel]

/-- Whole-line convolution bridge for `intervalConv` at $t \in [a, b]$. -/
theorem intervalConv_eq_convolution_indicator_Ioo {a b t : ℝ} (g f : ℝ → ℝ) (ht : t ∈ Icc a b) :
    intervalConv a g f t =
      (((Ioo 0 (b - a)).indicator fun u ↦ g (u + a)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (Ioo a b).indicator f) t := by
  rw [intervalConv_eq_posConvolution ht.1 g f,
    posConvolution_mul_eq_convolution_indicator_Ioo _ _
      (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a), convolution_def, convolution_def]
  congr 1 with u; simp only [ContinuousLinearMap.mul_apply']; congr 1
  by_cases hmem : t - u ∈ Ioo a b
  · have hmem' : t - a - u ∈ Ioo 0 (b - a) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [indicator_of_mem hmem', indicator_of_mem hmem, show t - a - u + a = t - u by ring]
  · have hmem' : t - a - u ∉ Ioo 0 (b - a) := fun h ↦ hmem ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hmem', indicator_of_notMem hmem]

private lemma restrict_Icc_eq_zero_of_lt {a b : ℝ} (hba : b < a) :
    (volume.restrict (Icc a b) : Measure ℝ) = 0 := by
  rw [Icc_eq_empty_of_lt hba, Measure.restrict_empty]

/-- Any two functions agree almost everywhere with respect to the zero measure. -/
lemma eventuallyEq_of_measure_eq_zero {α : Type*} {μ : Measure ℝ}
    (hμ : μ = 0) (u v : ℝ → α) : u =ᵐ[μ] v := by subst hμ; simp [EventuallyEq]

/-- When $b < a$, any two functions agree almost everywhere on $[a, b]$. -/
lemma eventuallyEq_restrict_Icc_of_lt {α : Type*} {a b : ℝ} (hba : b < a)
    (u v : ℝ → α) : u =ᵐ[volume.restrict (Icc a b)] v :=
  eventuallyEq_of_measure_eq_zero (restrict_Icc_eq_zero_of_lt hba) u v

private lemma memLp_and_eLpNorm_eq_zero_of_measure_eq_zero {p : ℝ≥0∞} {μ : Measure ℝ}
    (hμ : μ = 0) (u : ℝ → ℝ) : MemLp u p μ ∧ eLpNorm u p μ = 0 := by
  subst hμ; exact ⟨MemLp.zero'.ae_eq (by simp [EventuallyEq]), by simp⟩

private lemma shiftedIndicator_eq_comp_add (a b : ℝ) (g : ℝ → ℝ) :
    ((Ioo 0 (b - a)).indicator fun u ↦ g (u + a)) = fun u ↦ (Ioo a b).indicator g (u + a) := by
  ext u; by_cases hu : u ∈ Ioo 0 (b - a)
  · rw [indicator_of_mem hu, indicator_of_mem (s := Ioo a b)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h : u + a ∈ Ioo a b ↦
      hu ⟨by linarith [h.1], by linarith [h.2]⟩)]

private lemma memLp_indicator_Ioo_of_lp {p : ℝ≥0∞} {a b : ℝ}
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    MemLp ((Ioo a b).indicator (f : ℝ → ℝ)) p volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    ((Lp.memLp f).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

private lemma integrable_indicator_Ioo_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    Integrable ((Ioo a b).indicator (f : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    ((show IntegrableOn (f : ℝ → ℝ) (Icc a b) volume from
      (Lp.memLp f).integrable Fact.out).mono_set Ioo_subset_Icc_self)

private lemma integrable_shiftedIndicator_of_lp {a b : ℝ}
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) :
    Integrable ((Ioo 0 (b - a)).indicator fun u ↦ (g : ℝ → ℝ) (u + a)) volume := by
  rw [shiftedIndicator_eq_comp_add]; exact (integrable_indicator_Ioo_of_lp g).comp_add_right a

/-- Young's inequality for shifted causal convolution on $[a, b]$. -/
theorem memLp_intervalConv (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    MemLp (intervalConv a g f) p (volume.restrict (Icc a b)) ∧
      eLpNorm (intervalConv a g f) p (volume.restrict (Icc a b)) ≤
        eLpNorm g 1 (volume.restrict (Icc a b)) * eLpNorm f p (volume.restrict (Icc a b)) := by
  rcases lt_or_ge b a with hba | hab
  · obtain ⟨h1, h2⟩ := memLp_and_eLpNorm_eq_zero_of_measure_eq_zero
      (restrict_Icc_eq_zero_of_lt hba) (intervalConv a g f)
    exact ⟨h1, by rw [h2]; exact zero_le⟩
  · let G := (Ioo 0 (b - a)).indicator fun u ↦ (g : ℝ → ℝ) (u + a)
    let F := (Ioo a b).indicator (f : ℝ → ℝ)
    have hG_norm : eLpNorm G 1 volume ≤ eLpNorm g 1 (volume.restrict (Icc a b)) := by
      calc eLpNorm G 1 volume
          = eLpNorm (fun u ↦ (Ioo a b).indicator (g : ℝ → ℝ) (u + a)) 1 volume :=
            congrArg (fun u ↦ eLpNorm u 1 volume) (shiftedIndicator_eq_comp_add a b g)
        _ = eLpNorm ((Ioo a b).indicator (g : ℝ → ℝ)) 1 volume :=
            eLpNorm_comp_measurePreserving (memLp_indicator_Ioo_of_lp g).aestronglyMeasurable
              (measurePreserving_add_right volume a)
        _ ≤ eLpNorm g 1 (volume.restrict (Icc a b)) := by
            rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
            exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hF_norm : eLpNorm F p volume ≤ eLpNorm f p (volume.restrict (Icc a b)) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hL_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    have hyoung := (eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_shiftedIndicator_of_lp g).aestronglyMeasurable
      (memLp_indicator_Ioo_of_lp f).aestronglyMeasurable Fact.out).trans
      (by grw [hL_le, hG_norm, hF_norm, one_mul])
    have hae_eq : intervalConv a g f =ᵐ[volume.restrict (Icc a b)]
        (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) :=
      (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ ht ↦
        intervalConv_eq_convolution_indicator_Ioo g f ht
    have heLp : eLpNorm (intervalConv a g f) p (volume.restrict (Icc a b)) ≤
        eLpNorm g 1 (volume.restrict (Icc a b)) * eLpNorm f p (volume.restrict (Icc a b)) := by
      rw [eLpNorm_congr_ae hae_eq]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hyoung
    exact ⟨memLp_iff.mpr (heLp.trans_lt (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g)
      (Lp.eLpNorm_lt_top f))), heLp⟩

/-- Left a.e. congruence for `intervalConv` on $[a, b]$. -/
theorem intervalConv_congr_left_Icc {a b : ℝ} {g₁ g₂ : ℝ → ℝ} (f : ℝ → ℝ)
    (hg : g₁ =ᵐ[volume.restrict (Icc a b)] g₂) :
    EqOn (intervalConv a g₁ f) (intervalConv a g₂ f) (Icc a b) := by
  intro t ht; rw [intervalConv_def, intervalConv_def]
  have hmp : MeasurePreserving (fun s : ℝ ↦ t - s + a) volume volume :=
    (measurePreserving_add_right volume a).comp (Measure.measurePreserving_sub_left volume t)
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp hg)]
    with s hs hmem
  rw [hs ⟨by linarith [hmem.2], by linarith [hmem.1, ht.2]⟩]

/-- Right a.e. congruence for `intervalConv` on $[a, b]$. -/
theorem intervalConv_congr_right_Icc {a b : ℝ} (g : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Icc a b)] f₂) :
    EqOn (intervalConv a g f₁) (intervalConv a g f₂) (Icc a b) := by
  intro t ht; rw [intervalConv_def, intervalConv_def]
  refine setIntegral_congr_ae measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Icc).mp hf).mono fun s hs hm ↦ by
      rw [hs ⟨hm.1.le, hm.2.le.trans ht.2⟩])

private lemma intervalConv_smul_right (a c : ℝ) (g f : ℝ → ℝ) (t : ℝ) :
    intervalConv a g (c • f) t = c * intervalConv a g f t := by
  rw [intervalConv_def, intervalConv_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma intervalConv_smul_left (a c : ℝ) (g f : ℝ → ℝ) (t : ℝ) :
    intervalConv a (c • g) f t = c * intervalConv a g f t := by
  rw [intervalConv_def, intervalConv_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma intervalConv_lp_add_right {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) (f₁ f₂ : Lp ℝ p (volume.restrict (Icc a b))) :
    intervalConv a g ((f₁ + f₂ : Lp ℝ p (volume.restrict (Icc a b))) : ℝ → ℝ)
      =ᵐ[volume.restrict (Icc a b)] intervalConv a g f₁ + intervalConv a g f₂ := by
  rcases lt_or_ge b a with hba | hab
  · exact eventuallyEq_restrict_Icc_of_lt hba _ _
  · have hex₁ := (integrable_shiftedIndicator_of_lp g).ae_convolution_exists
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_indicator_Ioo_of_lp f₁)
    have hex₂ := (integrable_shiftedIndicator_of_lp g).ae_convolution_exists
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_indicator_Ioo_of_lp f₂)
    have hcongr := intervalConv_congr_right_Icc g (Lp.coeFn_add f₁ f₂)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, ae_restrict_of_ae hex₁,
      ae_restrict_of_ae hex₂] with t ht hx₁ hx₂
    have hind : (Ioo a b).indicator (⇑f₁ + ⇑f₂) =
        (Ioo a b).indicator ⇑f₁ + (Ioo a b).indicator ⇑f₂ := indicator_add (Ioo a b) ⇑f₁ ⇑f₂
    rw [hcongr ht, intervalConv_eq_convolution_indicator_Ioo g (⇑f₁ + ⇑f₂) ht, Pi.add_apply,
      intervalConv_eq_convolution_indicator_Ioo g f₁ ht,
      intervalConv_eq_convolution_indicator_Ioo g f₂ ht, hind]
    exact hx₁.distrib_add hx₂

private lemma intervalConv_lp_add_left {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (g₁ g₂ : Lp ℝ 1 (volume.restrict (Icc a b))) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    intervalConv a ((g₁ + g₂ : Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) f
      =ᵐ[volume.restrict (Icc a b)] intervalConv a g₁ f + intervalConv a g₂ f := by
  rcases lt_or_ge b a with hba | hab
  · exact eventuallyEq_restrict_Icc_of_lt hba _ _
  · have hex₁ := (integrable_shiftedIndicator_of_lp g₁).ae_convolution_exists
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_indicator_Ioo_of_lp f)
    have hex₂ := (integrable_shiftedIndicator_of_lp g₂).ae_convolution_exists
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_indicator_Ioo_of_lp f)
    have hcongr := intervalConv_congr_left_Icc f (Lp.coeFn_add g₁ g₂)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, ae_restrict_of_ae hex₁,
      ae_restrict_of_ae hex₂] with t ht hx₁ hx₂
    have hind : ((Ioo 0 (b - a)).indicator fun u ↦ (⇑g₁ + ⇑g₂) (u + a)) =
        ((Ioo 0 (b - a)).indicator fun u ↦ (g₁ : ℝ → ℝ) (u + a)) +
          ((Ioo 0 (b - a)).indicator fun u ↦ (g₂ : ℝ → ℝ) (u + a)) := by
      ext u; by_cases hu : u ∈ Ioo 0 (b - a) <;> simp [hu]
    rw [hcongr ht, intervalConv_eq_convolution_indicator_Ioo (⇑g₁ + ⇑g₂) f ht, Pi.add_apply,
      intervalConv_eq_convolution_indicator_Ioo g₁ f ht,
      intervalConv_eq_convolution_indicator_Ioo g₂ f ht, hind]
    exact hx₁.add_distrib hx₂

private noncomputable def intervalConvApplyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) :
    Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_intervalConv p a b g f).1.toLp (intervalConv a g f)
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (intervalConv_lp_add_right g f₁ f₂)
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        have hcongr := intervalConv_congr_right_Icc g (Lp.coeFn_smul c f)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
        rw [hcongr ht, intervalConv_smul_right, Pi.smul_apply, smul_eq_mul] }
    ‖g‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def g, Lp.norm_def f, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) (Lp.eLpNorm_ne_top f))
        (memLp_intervalConv p a b g f).2

private lemma intervalConvApplyCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    intervalConvApplyCLM p a b g f =
      (memLp_intervalConv p a b g f).1.toLp (intervalConv a g f) := rfl

private lemma norm_intervalConvApplyCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) : ‖intervalConvApplyCLM p a b g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Continuous bilinear causal convolution operator $C_a : L^1[a, b] \to \mathcal{B}(L^p[a, b])$
for $1 \le p \le \infty$. -/
noncomputable def intervalConvCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    Lp ℝ 1 (volume.restrict (Icc a b)) →L[ℝ]
      (Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b))) :=
  LinearMap.mkContinuous
    { toFun g := intervalConvApplyCLM p a b g
      map_add' g₁ g₂ := by
        ext1 f
        rw [add_apply, intervalConvApplyCLM_apply, intervalConvApplyCLM_apply,
          intervalConvApplyCLM_apply, ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (intervalConv_lp_add_left g₁ g₂ f)
      map_smul' c g := by
        ext1 f
        rw [RingHom.id_apply, smul_apply, intervalConvApplyCLM_apply,
          intervalConvApplyCLM_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have hcongr := intervalConv_congr_left_Icc f (Lp.coeFn_smul c g)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
        rw [hcongr ht, intervalConv_smul_left, Pi.smul_apply, smul_eq_mul] }
    1 fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]; exact norm_intervalConvApplyCLM_le p a b g

/-- Almost-everywhere evaluation of `intervalConvCLM` on $[a, b]$. -/
theorem coeFn_intervalConvCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (intervalConvCLM p a b g f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] intervalConv a g f := by
  change (intervalConvApplyCLM p a b g f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] intervalConv a g f
  rw [intervalConvApplyCLM_apply]; exact (memLp_intervalConv p a b g f).1.coeFn_toLp

/-- Young's inequality $\|C_a(g)\|_{\mathcal{B}(L^p[a, b])} \le \|g\|_{L^1[a, b]}$ for all
$1 \le p \le \infty$ and $a, b \in \mathbb{R}$. -/
theorem norm_intervalConvCLM_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) : ‖intervalConvCLM p a b g‖ ≤ ‖g‖ :=
  norm_intervalConvApplyCLM_le p a b g

/-- Operator norm bound $\|C_a\| \le 1$ for $C_a : L^1[a, b] \to \mathcal{B}(L^p[a, b])$. -/
theorem norm_intervalConvCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    ‖intervalConvCLM p a b‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Commutativity of shifted causal convolution on $L^1[a, b]$. -/
theorem intervalConvCLM_one_comm {a b : ℝ} (g f : Lp ℝ 1 (volume.restrict (Icc a b))) :
    intervalConvCLM 1 a b g f = intervalConvCLM 1 a b f g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_intervalConvCLM g f, coeFn_intervalConvCLM f g,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hgf hfg ht
  rw [hgf, hfg, intervalConv_eq_posConvolution ht.1 g f,
    intervalConv_eq_posConvolution ht.1 f g, posConvolution_mul_comm]

/-- Kernel homomorphism $C_a(g_1) \circ C_a(g_2) = C_a(g_1 *_a g_2)$ on $L^p[a, b]$. -/
theorem intervalConvCLM_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    (g₁ g₂ : Lp ℝ 1 (volume.restrict (Icc a b))) :
    (intervalConvCLM p a b g₁).comp (intervalConvCLM p a b g₂) =
      intervalConvCLM p a b (intervalConvCLM 1 a b g₁ g₂) := by
  ext1 f; refine Lp.ext ?_
  rcases lt_or_ge b a with hba | hab
  · exact eventuallyEq_restrict_Icc_of_lt hba _ _
  · let G₁ := (Ioo 0 (b - a)).indicator fun u ↦ (g₁ : ℝ → ℝ) (u + a)
    let G₂ := (Ioo 0 (b - a)).indicator fun u ↦ (g₂ : ℝ → ℝ) (u + a)
    let F := (Ioo a b).indicator (f : ℝ → ℝ)
    have hG₁ : Integrable G₁ volume := integrable_shiftedIndicator_of_lp g₁
    have hG₂ : Integrable G₂ volume := integrable_shiftedIndicator_of_lp g₂
    have hF : Integrable F volume := integrable_indicator_Ioo_of_lp f
    have h_ae_12F := hG₁.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
      (hG₂.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hF.norm)
    let h := intervalConvCLM p a b g₂ f; let k := intervalConvCLM 1 a b g₁ g₂
    have hcongr_h := intervalConv_congr_right_Icc g₁ (by
      filter_upwards [coeFn_intervalConvCLM g₂ f,
        ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht1 ht2
      exact ht1.trans (intervalConv_eq_convolution_indicator_Ioo g₂ f ht2))
    have hk_eq : ∀ᵐ u ∂volume, u ∈ Ioo 0 (b - a) →
        (k : ℝ → ℝ) (u + a) = (G₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G₂) u := by
      filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Icc).mp (coeFn_intervalConvCLM g₁ g₂))]
        with u hu hu_mem
      rw [hu ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩,
        intervalConv_eq_posConvolution (by linarith [hu_mem.1] : a ≤ u + a) g₁ g₂,
        add_sub_cancel_right]
      exact posConvolution_mul_eq_convolution_indicator_Ioo _ _ hu_mem.1.le hu_mem.2.le
    have hG₂F_le_a (w : ℝ) (hw : w ≤ a) :
        (G₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) w = 0 := by
      rw [convolution_def]; refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
      by_cases hu : u ∈ Ioo 0 (b - a)
      · simp [F, indicator_of_notMem (fun hm : w - u ∈ Ioo a b ↦ by linarith [hu.1, hm.1])]
      · simp [G₂, indicator_of_notMem hu]
    filter_upwards [coeFn_intervalConvCLM g₁ h, coeFn_intervalConvCLM k f,
      ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae h_ae_12F] with t ht_lhs ht_rhs ht hex3
    rw [ContinuousLinearMap.comp_apply, ht_lhs, ht_rhs, hcongr_h ht,
      intervalConv_eq_convolution_indicator_Ioo g₁ _ ht,
      intervalConv_eq_convolution_indicator_Ioo k f ht]
    have hlhs_eq : (G₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (Ioo a b).indicator (G₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F)) t =
        (G₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (G₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F)) t := by
      rw [convolution_def, convolution_def]; congr 1 with u
      simp only [ContinuousLinearMap.mul_apply']
      by_cases hu : u ∈ Ioo 0 (b - a)
      · rcases le_or_gt (t - u) a with hle | hgt
        · rw [indicator_of_notMem (fun hm : t - u ∈ Ioo a b ↦ hle.not_gt hm.1), hG₂F_le_a _ hle]
        · rw [indicator_of_mem (s := Ioo a b) ⟨hgt, by linarith [ht.2, hu.1]⟩]
      · simp [G₁, indicator_of_notMem hu]
    have hrhs_eq : (((Ioo 0 (b - a)).indicator fun u ↦ (k : ℝ → ℝ) (u + a))
          ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) t =
        ((G₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G₂)
          ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) t := by
      rw [convolution_def, convolution_def]; refine integral_congr_ae (hk_eq.mono fun u hu ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply']
      by_cases hu_mem : u ∈ Ioo 0 (b - a)
      · rw [indicator_of_mem hu_mem, hu hu_mem]
      · rw [indicator_of_notMem hu_mem, zero_mul]
        rcases le_or_gt u 0 with hu0 | hu0
        · rw [convolution_mul_eq_zero_of_nonpos
            (fun _ hx ↦ indicator_of_notMem (fun hm : _ ∈ Ioo 0 (b - a) ↦ hx.not_gt hm.1) _)
            (fun _ hx ↦ indicator_of_notMem (fun hm : _ ∈ Ioo 0 (b - a) ↦ hx.not_gt hm.1) _) hu0,
            zero_mul]
        · simp [F, indicator_of_notMem (fun hm : t - u ∈ Ioo a b ↦
            hu_mem ⟨hu0, by linarith [ht.2, hm.1]⟩)]
    rw [hlhs_eq, hrhs_eq]
    exact (convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun x y z ↦ mul_assoc x y z)
      hG₁.aestronglyMeasurable hG₂.aestronglyMeasurable hF.aestronglyMeasurable
      (hG₁.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hG₂)
      (hG₂.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hF.norm) hex3).symm

/-- Associativity of shifted causal convolution on $L^1[a, b]$. -/
theorem intervalConvCLM_one_assoc {a b : ℝ}
    (g₁ g₂ g₃ : Lp ℝ 1 (volume.restrict (Icc a b))) :
    intervalConvCLM 1 a b (intervalConvCLM 1 a b g₁ g₂) g₃ =
      intervalConvCLM 1 a b g₁ (intervalConvCLM 1 a b g₂ g₃) := by
  rw [← intervalConvCLM_comp 1 g₁ g₂, ContinuousLinearMap.comp_apply]

/-- Commutativity of shifted causal convolution operators under composition on $L^p[a, b]$. -/
theorem intervalConvCLM_comm_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    (g₁ g₂ : Lp ℝ 1 (volume.restrict (Icc a b))) :
    (intervalConvCLM p a b g₁).comp (intervalConvCLM p a b g₂) =
      (intervalConvCLM p a b g₂).comp (intervalConvCLM p a b g₁) := by
  rw [intervalConvCLM_comp p g₁ g₂, intervalConvCLM_one_comm g₁ g₂,
    ← intervalConvCLM_comp p g₂ g₁]

/-- Action of $C_a(g)$ on the constant function $1 \in L^p[a, b]$. -/
theorem coeFn_intervalConvCLM_const_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ}
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) :
    (intervalConvCLM p a b g (Lp.const p (volume.restrict (Icc a b)) 1) : ℝ → ℝ)
      =ᵐ[volume.restrict (Icc a b)] fun t ↦ ∫ s in a..t, g s := by
  have hcongr := intervalConv_congr_right_Icc g
    (Lp.coeFn_const p (volume.restrict (Icc a b)) (1 : ℝ))
  filter_upwards [coeFn_intervalConvCLM g (Lp.const p (volume.restrict (Icc a b)) 1),
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht_coe ht
  rw [ht_coe, hcongr ht, intervalConv_eq_intervalIntegral ht.1]
  have hsub := intervalIntegral.integral_comp_sub_left (g : ℝ → ℝ) (t + a) (a := a) (b := t)
  rw [show t + a - t = a by ring, show t + a - a = t by ring] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp only [Function.const_apply, mul_one, show t + a - s = t - s + a by ring]

end Papers.arxiv_2309_07148
