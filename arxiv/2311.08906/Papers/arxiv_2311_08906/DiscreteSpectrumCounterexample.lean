module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08906.Defs

import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Sharpness Counterexample for the `limsup` Remark in Section 4

Constructs an explicit `d = 1` counterexample `remark_limsup_counterexample` showing that the
un-repaired Remark in `main.tex:729-739`—which replaces
`\eqref{T-1-2bis}` with `0 < limsup_{R→∞} ⟨V⟩(R) / R^{-γ}` without a lower-sign condition on `V`—is
false as stated. The counterexample satisfies every hypothesis of `Theorem \ref{th_enforces}`
together with `0 < limsup_{R→∞} ⟨V⟩(R) / R^{-7/4}` (`α = 2 > 7/4`), yet
`σ_disc(nonlocalOp a V) ∩ (μ₁, a_max + V_max] = ∅`.

## Main declarations

* `Papers.«arxiv-2311.08906».remark_limsup_counterexample`: genuine `d = 1` counterexample to the
  un-repaired `limsup` Remark (`main.tex:729-739`).

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`main.tex:729-739`, Remark replacing `\eqref{T-1-2bis}`).

## Formalization notes

* `main.tex:729-739`: the Remark replacing `\eqref{T-1-2bis}` with `limsup ⟨V⟩(R)/R^{-γ} > 0`
  omits an eventual nonnegativity/lower-sign condition on `V` (repaired sharply in
  `theorem_th_enforces_limsup`). `remark_limsup_counterexample` refutes the literal Remark.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_08906

section LimsupCounterexample

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private def e1 : E1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem e1_apply (x : E1) : e1 x = x 0 := rfl

private theorem e1_symm_apply (t : ℝ) : (e1.symm t) 0 = t := rfl

private theorem e1_mp : MeasurePreserving e1 (volume : Measure E1) (volume : Measure ℝ) :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1))

private theorem continuous_e1_symm : Continuous (fun y₀ : ℝ ↦ e1.symm y₀) := by
  have : (fun y₀ : ℝ ↦ e1.symm y₀) = fun y₀ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y₀) := rfl
  rw [this]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private theorem norm_e1 (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private theorem volume_interval_E1 {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure E1).real {x : E1 | a ≤ x 0 ∧ x 0 ≤ b} = b - a := by
  have hpre : {x : E1 | a ≤ x 0 ∧ x 0 ≤ b} = e1 ⁻¹' Set.Icc a b := by
    ext x; simp [e1_apply, Set.mem_Icc]
  rw [hpre, Measure.real, e1_mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private def ceKernelReal (x : E1) : ℝ :=
  (Metric.closedBall (0 : E1) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x

private def ceKernel (x : E1) : ℂ :=
  (ceKernelReal x : ℂ)

private theorem ceKernelReal_nonneg (x : E1) : 0 ≤ ceKernelReal x :=
  Set.indicator_nonneg (fun _ _ ↦ by norm_num) x

private theorem ceKernelReal_even (x : E1) : ceKernelReal (-x) = ceKernelReal x := by
  dsimp [ceKernelReal]
  have heq : (-x ∈ Metric.closedBall (0 : E1) 1) ↔ (x ∈ Metric.closedBall (0 : E1) 1) := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_neg]
  by_cases hx : x ∈ Metric.closedBall (0 : E1) 1
  · rw [Set.indicator_of_mem (heq.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt heq.mp hx), Set.indicator_of_notMem hx]

private theorem ceKernelReal_eq_on_Icc {y₀ : ℝ} (hy : y₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ceKernelReal (e1.symm y₀) = 1 / 2 := by
  dsimp [ceKernelReal]
  have hm : e1.symm y₀ ∈ Metric.closedBall (0 : E1) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_e1, e1_symm_apply, abs_le]
    exact hy
  exact Set.indicator_of_mem hm _

private theorem integrable_ceKernelReal : Integrable ceKernelReal (volume : Measure E1) := by
  refine (integrableOn_const (C := (1 / 2 : ℝ))
    (measure_closedBall_lt_top (x := (0 : E1)) (r := 1)).ne).integrable_indicator
    measurableSet_closedBall

private theorem integral_ceKernelReal : ∫ x : E1, ceKernelReal x = 1 := by
  have hcb : Metric.closedBall (0 : E1) 1 = {x : E1 | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, norm_e1, abs_le]
  have hfun : ceKernelReal = (Metric.closedBall (0 : E1) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) :=
    funext fun _ ↦ rfl
  rw [hfun, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, hcb,
    volume_interval_E1 (by norm_num)]
  norm_num

private theorem integrable_ceKernel : Integrable ceKernel (volume : Measure E1) :=
  integrable_ceKernelReal.ofReal

private theorem ceKernel_sym (x : E1) : ceKernel (-x) = starRingEnd ℂ (ceKernel x) := by
  dsimp [ceKernel]
  rw [ceKernelReal_even x]
  simp

private theorem kernelFourierRe_ceKernel_zero : kernelFourierRe ceKernel 0 = 1 := by
  rw [kernelFourierRe_def, kernelFourier_def]
  have heq : ∫ z : E1, Complex.exp (-(⟪z, (0 : E1)⟫_ℝ : ℂ) * Complex.I) * ceKernel z =
      ((∫ z : E1, ceKernelReal z : ℝ) : ℂ) := by
    simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      one_mul]
    exact integral_ofReal
  rw [heq, Complex.ofReal_re, integral_ceKernelReal]

private theorem aMax_ceKernel : aMax ceKernel = 1 := by
  have hle : aMax ceKernel ≤ 1 := by
    rw [aMax_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    rw [kernelFourierRe_def]
    have h1 := (Complex.abs_re_le_norm (kernelFourier ceKernel ξ)).trans
      (norm_kernelFourier_le ceKernel ξ)
    have hint : ∫ z : E1, ‖ceKernel z‖ = 1 := by
      calc ∫ z : E1, ‖ceKernel z‖ = ∫ z : E1, ceKernelReal z := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp [ceKernel]
            rw [Complex.norm_real, Real.norm_of_nonneg (ceKernelReal_nonneg z)]
        _ = 1 := integral_ceKernelReal
    linarith [(abs_le.mp h1).2]
  exact le_antisymm hle (kernelFourierRe_ceKernel_zero ▸ kernelFourierRe_le_aMax ceKernel 0)

private theorem ceKernel_annulusAvg_ge {r : ℝ} (hr : 0 < r) :
    aMax ceKernel - 2 * r ^ (2 : ℝ) ≤ annulusAvg (kernelFourierRe ceKernel) r := by
  have hvpos : 0 < volume.real (annulus 1 r) := volume_real_annulus_pos one_pos hr
  rw [aMax_ceKernel, annulusAvg_def, ← div_eq_inv_mul, le_div_iff₀ hvpos, mul_comm]
  have hpt : ∀ ξ ∈ annulus 1 r, 1 - 2 * r ^ (2 : ℝ) ≤ kernelFourierRe ceKernel ξ := by
    intro ξ hξ
    rw [mem_annulus_iff] at hξ
    have hre : kernelFourierRe ceKernel ξ = ∫ z : E1, ceKernelReal z * Real.cos ⟪z, ξ⟫_ℝ := by
      have hint_c : Integrable (fun z : E1 ↦
          Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * ceKernel z) volume := by
        refine integrable_ceKernelReal.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · have hc : Continuous (fun z : E1 ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) :=
            Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.comp
                (continuous_id.inner continuous_const)).neg).mul continuous_const)
          exact hc.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              integrable_ceKernelReal.aestronglyMeasurable)
        · rw [norm_mul, Complex.norm_exp, mul_comm (-(⟪z, ξ⟫_ℝ : ℂ)) Complex.I,
            show (Complex.I * (-(⟪z, ξ⟫_ℝ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul]
          simp [ceKernel]
      rw [kernelFourierRe_def, kernelFourier_def]
      change Complex.reCLM (∫ z : E1, _) = _
      rw [← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, show -(⟪z, ξ⟫_ℝ : ℂ) * Complex.I =
        ((-⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ceKernel, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg, mul_comm]
    have hdiff : 1 - kernelFourierRe ceKernel ξ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
      have hint_cos : Integrable (fun z : E1 ↦ ceKernelReal z * Real.cos ⟪z, ξ⟫_ℝ) volume := by
        refine integrable_ceKernelReal.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · exact integrable_ceKernelReal.aestronglyMeasurable.mul
            (Real.continuous_cos.comp
              (continuous_id.inner continuous_const)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
      rw [hre]
      conv_lhs => rw [← integral_ceKernelReal, ← integral_sub integrable_ceKernelReal hint_cos]
      calc ∫ z : E1, (ceKernelReal z - ceKernelReal z * Real.cos ⟪z, ξ⟫_ℝ)
          ≤ ∫ z : E1, ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * ceKernelReal z := by
            refine integral_mono (integrable_ceKernelReal.sub hint_cos)
              (integrable_ceKernelReal.const_mul _) fun z ↦ ?_
            by_cases hz : z ∈ Metric.closedBall (0 : E1) 1
            · have hz1 : ‖z‖ ≤ 1 := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hz
              have hcos : 1 - Real.cos ⟪z, ξ⟫_ℝ = 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 := by
                have h2' : ⟪z, ξ⟫_ℝ = 2 * (⟪z, ξ⟫_ℝ / 2) := by ring
                conv_lhs => rw [h2', Real.cos_two_mul]
                linarith [Real.sin_sq_add_cos_sq (⟪z, ξ⟫_ℝ / 2)]
              have hsin : Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2 ≤ (⟪z, ξ⟫_ℝ / 2) ^ 2 := Real.sin_sq_le_sq
              have hcs : ⟪z, ξ⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
                rw [← sq_abs ⟪z, ξ⟫_ℝ, ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
              have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
              have hle : 1 - Real.cos ⟪z, ξ⟫_ℝ ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
                rw [hcos]
                calc 2 * Real.sin (⟪z, ξ⟫_ℝ / 2) ^ 2
                    ≤ 2 * (⟪z, ξ⟫_ℝ / 2) ^ 2 := by linarith
                  _ = (1 / 2 : ℝ) * ⟪z, ξ⟫_ℝ ^ 2 := by ring
                  _ ≤ (1 / 2 : ℝ) * (‖z‖ ^ 2 * ‖ξ‖ ^ 2) := by linarith
                  _ ≤ (1 / 2 : ℝ) * (1 * ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ‖]
                  _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by ring
              calc ceKernelReal z - ceKernelReal z * Real.cos ⟪z, ξ⟫_ℝ
                  = ceKernelReal z * (1 - Real.cos ⟪z, ξ⟫_ℝ) := by ring
                _ ≤ ceKernelReal z * ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hle (ceKernelReal_nonneg z)
                _ = ((1 / 2 : ℝ) * ‖ξ‖ ^ 2) * ceKernelReal z := by ring
            · have hz0 : ceKernelReal z = 0 := Set.indicator_of_notMem hz _
              simp [hz0]
        _ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by rw [integral_const_mul, integral_ceKernelReal, mul_one]
    have hsq : ‖ξ‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ.2 2
    rw [Real.rpow_two]
    linarith
  calc volume.real (annulus 1 r) * (1 - 2 * r ^ (2 : ℝ))
      = ∫ _ in annulus 1 r, (1 - 2 * r ^ (2 : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ξ in annulus 1 r, kernelFourierRe ceKernel ξ :=
        setIntegral_mono_on (integrableOn_const (volume_annulus_lt_top 1 r).ne)
          ((continuous_kernelFourierRe integrable_ceKernel).continuousOn.integrableOn_compact
            (isCompact_annulus 1 r)) (measurableSet_annulus 1 r) hpt

private def ceL (k : ℕ) : ℕ := 2 ^ k

private def ceR (k : ℕ) : ℝ := (2 : ℝ) ^ (4 * k)

private def cePosSet (k : ℕ) : Set E1 := {x : E1 | ceR k ≤ x 0 ∧ x 0 ≤ ceR k + 1}

private def ceNegSet (k : ℕ) : Set E1 := {x : E1 | ceR k - (ceL k : ℝ) ≤ x 0 ∧ x 0 < ceR k}

private def ceFullSet (k : ℕ) : Set E1 := {x : E1 | ceR k - (ceL k : ℝ) ≤ x 0 ∧ x 0 ≤ ceR k + 1}

private theorem ceL_le_ceR (k : ℕ) : (ceL k : ℝ) ≤ ceR k := by
  dsimp [ceL, ceR]
  norm_cast
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem ceR_ge_one (k : ℕ) : 1 ≤ ceR k := by
  dsimp [ceR]; exact one_le_pow₀ (by norm_num)

private theorem ceL_ge_1024 {k : ℕ} (hk : 10 ≤ k) : 1024 ≤ ceL k := by
  dsimp [ceL]
  calc 1024 = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private theorem ceFullSet_step_lt (k : ℕ) :
    ceR k + 1 < ceR (k + 1) - (ceL (k + 1) : ℝ) := by
  have h1 : ceR (k + 1) = 16 * ceR k := by
    dsimp [ceR]; rw [mul_add, mul_one, pow_add]; ring
  have h2 : (ceL (k + 1) : ℝ) = 2 * (ceL k : ℝ) := by
    dsimp [ceL]; push_cast; rw [pow_succ']
  linarith [ceL_le_ceR k, ceR_ge_one k]

private theorem two_mul_ceR_lt_next (k : ℕ) :
    2 * ceR k < ceR (k + 1) - (ceL (k + 1) : ℝ) := by
  have h1 : ceR (k + 1) = 16 * ceR k := by
    dsimp [ceR]; rw [mul_add, mul_one, pow_add]; ring
  have h2 : (ceL (k + 1) : ℝ) = 2 * (ceL k : ℝ) := by
    dsimp [ceL]; push_cast; rw [pow_succ']
  linarith [ceL_le_ceR k, ceR_ge_one k]

private theorem ceFullSet_sep {m n : ℕ} (hmn : m < n) :
    ceR m + 1 < ceR n - (ceL n : ℝ) := by
  have hmono : StrictMono (fun k : ℕ ↦ ceR k - (ceL k : ℝ)) :=
    strictMono_nat_of_lt_succ fun k ↦ by linarith [ceFullSet_step_lt k]
  calc ceR m + 1 < ceR (m + 1) - (ceL (m + 1) : ℝ) := ceFullSet_step_lt m
    _ ≤ ceR n - (ceL n : ℝ) := hmono.monotone hmn

private theorem two_mul_ceR_sep {m n : ℕ} (hmn : m < n) :
    2 * ceR m < ceR n - (ceL n : ℝ) := by
  have hmono : StrictMono (fun k : ℕ ↦ ceR k - (ceL k : ℝ)) :=
    strictMono_nat_of_lt_succ fun k ↦ by linarith [ceFullSet_step_lt k]
  calc 2 * ceR m < ceR (m + 1) - (ceL (m + 1) : ℝ) := two_mul_ceR_lt_next m
    _ ≤ ceR n - (ceL n : ℝ) := hmono.monotone hmn

private theorem pairwise_disjoint_ceFullSet :
    Pairwise fun m n ↦ Disjoint (ceFullSet m) (ceFullSet n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [hm.2, hn.1, ceFullSet_sep hlt]
  · linarith [hn.2, hm.1, ceFullSet_sep hgt]

private theorem measurableSet_cePosSet (k : ℕ) : MeasurableSet (cePosSet k) := by
  have hpre : cePosSet k = e1 ⁻¹' Set.Icc (ceR k) (ceR k + 1) := by
    ext x; simp [cePosSet, e1_apply, Set.mem_Icc]
  rw [hpre]
  exact measurableSet_Icc.preimage e1.measurable

private theorem measurableSet_ceNegSet (k : ℕ) : MeasurableSet (ceNegSet k) := by
  have hpre : ceNegSet k = e1 ⁻¹' Set.Ico (ceR k - (ceL k : ℝ)) (ceR k) := by
    ext x; simp [ceNegSet, e1_apply, Set.mem_Ico]
  rw [hpre]
  exact measurableSet_Ico.preimage e1.measurable

private theorem measurableSet_ceFullSet (k : ℕ) : MeasurableSet (ceFullSet k) := by
  have hpre : ceFullSet k = e1 ⁻¹' Set.Icc (ceR k - (ceL k : ℝ)) (ceR k + 1) := by
    ext x; simp [ceFullSet, e1_apply, Set.mem_Icc]
  rw [hpre]
  exact measurableSet_Icc.preimage e1.measurable

private theorem ceFullSet_eq_union (k : ℕ) : ceFullSet k = ceNegSet k ∪ cePosSet k := by
  ext x
  simp only [ceFullSet, ceNegSet, cePosSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hlo, hhi⟩
    by_cases h : x 0 < ceR k
    · exact Or.inl ⟨hlo, h⟩
    · exact Or.inr ⟨not_lt.mp h, hhi⟩
  · rintro (⟨hlo, hlt⟩ | ⟨hle, hhi⟩)
    · exact ⟨hlo, by linarith⟩
    · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (ceL k)], hhi⟩

private theorem disjoint_ceNegSet_cePosSet (k : ℕ) : Disjoint (ceNegSet k) (cePosSet k) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  linarith [h1.2, h2.1]

private def cePotFun (k : ℕ) (x : E1) : ℝ :=
  (cePosSet k).indicator (fun _ ↦ (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ)))) x -
    (ceNegSet k).indicator (fun _ ↦ (2 : ℝ) ^ (-(4 * (k : ℝ)))) x

private theorem cePotFun_eq_zero_of_notMem {k : ℕ} {x : E1} (hx : x ∉ ceFullSet k) :
    cePotFun k x = 0 := by
  rw [ceFullSet_eq_union k, Set.mem_union, not_or] at hx
  dsimp [cePotFun]
  rw [Set.indicator_of_notMem hx.2, Set.indicator_of_notMem hx.1, sub_zero]

private def cePot (x : E1) : ℝ :=
  ∑' k : ℕ, if 10 ≤ k then cePotFun k x else 0

private theorem cePot_eq_cePotFun {k : ℕ} (hk : 10 ≤ k) {x : E1} (hx : x ∈ ceFullSet k) :
    cePot x = cePotFun k x := by
  have hsingle : ∀ m ≠ k, (if 10 ≤ m then cePotFun m x else 0) = 0 := fun m hm ↦ by
    split_ifs with hm10
    · refine cePotFun_eq_zero_of_notMem fun hxm ↦ ?_
      exact (pairwise_disjoint_ceFullSet hm).notMem_of_mem_left hxm hx
    · rfl
  rw [cePot, tsum_eq_single k hsingle]
  simp [hk]

private theorem cePot_eq_zero_of_forall {x : E1} (hx : ∀ k : ℕ, 10 ≤ k → x ∉ ceFullSet k) :
    cePot x = 0 := by
  have hfun : (fun k : ℕ ↦ if 10 ≤ k then cePotFun k x else 0) = fun _ ↦ 0 := by
    funext k
    split_ifs with hk10
    · exact cePotFun_eq_zero_of_notMem (hx k hk10)
    · rfl
  rw [cePot, hfun, tsum_zero]

private theorem cePot_eq_pos {k : ℕ} (hk : 10 ≤ k) {x : E1} (hx : x ∈ cePosSet k) :
    cePot x = (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) := by
  have hxF : x ∈ ceFullSet k := by
    rw [ceFullSet_eq_union k]; exact Or.inr hx
  rw [cePot_eq_cePotFun hk hxF, cePotFun, Set.indicator_of_mem hx,
    Set.indicator_of_notMem ((disjoint_ceNegSet_cePosSet k).notMem_of_mem_right hx), sub_zero]

private theorem cePot_eq_neg {k : ℕ} (hk : 10 ≤ k) {x : E1} (hx : x ∈ ceNegSet k) :
    cePot x = -((2 : ℝ) ^ (-(4 * (k : ℝ)))) := by
  have hxF : x ∈ ceFullSet k := by
    rw [ceFullSet_eq_union k]; exact Or.inl hx
  rw [cePot_eq_cePotFun hk hxF, cePotFun,
    Set.indicator_of_notMem ((disjoint_ceNegSet_cePosSet k).notMem_of_mem_left hx),
    Set.indicator_of_mem hx, zero_sub]

private theorem cePot_measurable : Measurable cePot := by
  let S : ℕ → E1 → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, if 10 ≤ k then cePotFun k x else 0
  have hS_meas (N : ℕ) : Measurable (S N) := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    split_ifs
    · exact (measurable_const.indicator (measurableSet_cePosSet k)).sub
        (measurable_const.indicator (measurableSet_ceNegSet k))
    · exact measurable_zero
  have htend (x : E1) : Tendsto (fun N ↦ S N x) atTop (𝓝 (cePot x)) := by
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 10 ≤ N₀ ∧ x 0 + 1 < ceR N₀ - (ceL N₀ : ℝ) := by
      have htend_R : Tendsto (fun n : ℕ ↦ ceR n - (ceL n : ℝ)) atTop atTop := by
        have hge (n : ℕ) : (n : ℝ) ≤ ceR n - (ceL n : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · dsimp [ceR, ceL]; norm_num
          · have h1 : (2 : ℝ) ^ n ≤ ceR n - (ceL n : ℝ) := by
              have h4 : (2 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (4 * n) := by
                have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (4 * n) := by
                  norm_cast; exact Nat.pow_le_pow_right (by norm_num) (by omega)
                linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by rw [pow_succ']]
              dsimp [ceR, ceL]; push_cast; linarith
            have hn' : (n : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
            linarith
        exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
      obtain ⟨N₁, hN₁⟩ := (htend_R.eventually (eventually_gt_atTop (x 0 + 1))).exists
      have hmono : StrictMono (fun k : ℕ ↦ ceR k - (ceL k : ℝ)) :=
        strictMono_nat_of_lt_succ fun k ↦ by linarith [ceFullSet_step_lt k]
      exact ⟨max N₁ 10, le_max_right _ _, lt_of_lt_of_le hN₁ (hmono.monotone (le_max_left _ _))⟩
    have hzero (k : ℕ) (hk : N₀ ≤ k) : (if 10 ≤ k then cePotFun k x else 0) = 0 := by
      split_ifs with hk10
      · refine cePotFun_eq_zero_of_notMem fun hxF ↦ ?_
        have hmono : StrictMono (fun m : ℕ ↦ ceR m - (ceL m : ℝ)) :=
          strictMono_nat_of_lt_succ fun m ↦ by linarith [ceFullSet_step_lt m]
        linarith [hxF.1, hN₀.2, hmono.monotone hk]
      · rfl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hsum_eq : cePot x = ∑ k ∈ Finset.range N, if 10 ≤ k then cePotFun k x else 0 := by
      rw [cePot, tsum_eq_sum]
      intro k hk_not
      rw [Finset.mem_range, not_lt] at hk_not
      exact hzero k (hN.trans hk_not)
    exact hsum_eq
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

private theorem cePot_abs_le_one (x : E1) : |cePot x| ≤ 1 := by
  by_cases hx : ∃ k : ℕ, 10 ≤ k ∧ x ∈ ceFullSet k
  · obtain ⟨k, hk, hxF⟩ := hx
    rw [ceFullSet_eq_union k] at hxF
    rcases hxF with hxN | hxP
    · rw [cePot_eq_neg hk hxN, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    · rw [cePot_eq_pos hk hxP, abs_of_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) _))]
      have hrp : (2 : ℝ) ^ (-(3 * (k : ℝ))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
      linarith
  · push Not at hx
    rw [cePot_eq_zero_of_forall hx, abs_zero]
    exact zero_le_one

private theorem cePot_memLp : MemLp cePot ∞ (volume : Measure E1) :=
  memLp_top_of_bound cePot_measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using cePot_abs_le_one x)

private theorem cePot_vanishesAtInfty : VanishesAtInfty cePot := by
  rw [vanishesAtInfty_def]
  intro δ hδ
  have htend : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ (-(3 * (K : ℝ)))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun K : ℕ ↦ (-(3 : ℝ)) * (K : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-(3 : ℝ)) < 0) tendsto_natCast_atTop_atTop
    have hlog := Real.tendsto_exp_atBot.comp
      (Tendsto.atBot_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hmul)
    refine hlog.congr fun K ↦ ?_
    simp only [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  obtain ⟨K₀, hK₀⟩ := (htend.eventually (Iic_mem_nhds hδ)).exists
  let K : ℕ := max K₀ 10
  refine ⟨ceR K + 2, ae_of_all _ fun x hxN ↦ ?_⟩
  by_cases hex : ∃ k : ℕ, 10 ≤ k ∧ x ∈ ceFullSet k
  · obtain ⟨k, hk, hxF⟩ := hex
    have hKk : K ≤ k := by
      by_contra hlt
      push Not at hlt
      have hLltR : (ceL k : ℝ) < ceR k := by
        dsimp [ceL, ceR]; exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hx0_pos : 0 < x 0 := by linarith [hxF.1, hLltR]
      have hx_norm : ‖x‖ = x 0 := by rw [norm_e1, abs_of_pos hx0_pos]
      have hK_ge : ceR k + 1 < ceR K := by
        have hlt_step : ceR k + 1 < ceR K - (ceL K : ℝ) := ceFullSet_sep hlt
        linarith [show (0 : ℝ) ≤ (ceL K : ℝ) by positivity]
      linarith [hxF.2]
    have hpow3 : (2 : ℝ) ^ (-(3 * (k : ℝ))) ≤ δ := by
      have h1 : (2 : ℝ) ^ (-(3 * (k : ℝ))) ≤ (2 : ℝ) ^ (-(3 * (K₀ : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left K₀ 10).trans hKk)
          linarith)
      exact h1.trans hK₀
    rw [ceFullSet_eq_union k] at hxF
    rcases hxF with hxN' | hxP
    · rw [cePot_eq_neg hk hxN', abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      have h43 : (2 : ℝ) ^ (-(4 * (k : ℝ))) ≤ (2 : ℝ) ^ (-(3 * (k : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h43.trans hpow3
    · rw [cePot_eq_pos hk hxP, abs_of_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) _))]
      linarith
  · push Not at hex
    rw [cePot_eq_zero_of_forall hex, abs_zero]
    exact hδ.le

private theorem cePot_vMax_pos_le_one : 0 < vMax cePot ∧ vMax cePot ≤ 1 := by
  have hle1 : vMax cePot ≤ 1 := by
    rw [vMax_def]
    refine essSup_le_of_ae_le _
      (ae_of_all _ fun x ↦ (le_abs_self _).trans (cePot_abs_le_one x))
      (Filter.isCoboundedUnder_le_of_le _ fun x ↦ (abs_le.mp (cePot_abs_le_one x)).1)
  let c₁₀ : ℝ := (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (10 : ℝ)))
  have hc₁₀ : 0 < c₁₀ := by dsimp [c₁₀]; positivity
  have hpos : c₁₀ ≤ vMax cePot := by
    by_contra hlt
    push Not at hlt
    obtain ⟨_, hhi⟩ := ae_vMin_le_and_le_vMax cePot_memLp
    have hzero : volume (cePosSet 10) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hhi)
      change ¬ (cePot x ≤ vMax cePot)
      rw [cePot_eq_pos le_rfl hx]
      exact not_le.mpr hlt
    have hvol : volume.real (cePosSet 10) = 1 := by
      simpa [cePosSet] using volume_interval_E1 (by linarith : ceR 10 ≤ ceR 10 + 1)
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hvol
    norm_num at hvol
  exact ⟨lt_of_lt_of_le hc₁₀ hpos, hle1⟩

private theorem cePot_annulusAvg_eq {k : ℕ} (hk : 10 ≤ k) :
    annulusAvg cePot (ceR k) = (1 / 64 : ℝ) * (ceR k) ^ (-(7 / 4 : ℝ)) := by
  have hRk_pos : 0 < ceR k := by linarith [ceR_ge_one k]
  have hv1 : volume.real (annulus 1 1) = 2 := by
    have heq : annulus 1 1 =
        {x : E1 | (-2 : ℝ) ≤ x 0 ∧ x 0 ≤ -1} ∪ {x : E1 | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2} := by
      ext x
      simp only [mem_annulus_iff, norm_e1, mul_one, Set.mem_union, Set.mem_ofPred_eq]
      rcases le_or_gt 0 (x 0) with hx | hx
      · rw [abs_of_nonneg hx]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨_, h2⟩ | h)
          · linarith
          · exact h
      · rw [abs_of_neg hx]
        constructor
        · intro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact ⟨by linarith, by linarith⟩
          · linarith
    have hdisj : Disjoint {x : E1 | (-2 : ℝ) ≤ x 0 ∧ x 0 ≤ -1}
        {x : E1 | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2} := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    have hpre1 : {x : E1 | (-2 : ℝ) ≤ x 0 ∧ x 0 ≤ -1} = e1 ⁻¹' Set.Icc (-2) (-1) := by
      ext x; simp [e1_apply, Set.mem_Icc]
    have hpre2 : {x : E1 | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2} = e1 ⁻¹' Set.Icc 1 2 := by
      ext x; simp [e1_apply, Set.mem_Icc]
    have hm2 : MeasurableSet {x : E1 | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2} := by
      rw [hpre2]; exact measurableSet_Icc.preimage e1.measurable
    have hlt1 : volume {x : E1 | (-2 : ℝ) ≤ x 0 ∧ x 0 ≤ -1} ≠ ⊤ := by
      rw [hpre1, e1_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hlt2 : volume {x : E1 | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2} ≠ ⊤ := by
      rw [hpre2, e1_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    rw [heq, measureReal_union hdisj hm2 hlt1 hlt2, volume_interval_E1 (by norm_num),
      volume_interval_E1 (by norm_num)]
    norm_num
  have hvk : volume.real (annulus 1 (ceR k)) = 2 * ceR k := by
    rw [volume_real_annulus_eq one_pos hRk_pos.le, pow_one, hv1]; ring
  have hind : (annulus 1 (ceR k)).indicator cePot =
      (cePosSet k).indicator (fun _ ↦ (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ)))) := by
    funext x
    by_cases hxP : x ∈ cePosSet k
    · have hxA : x ∈ annulus 1 (ceR k) := by
        rw [mem_annulus_iff, norm_e1, abs_of_nonneg (by linarith [hxP.1, hRk_pos])]
        exact ⟨hxP.1, by linarith [hxP.2, ceR_ge_one k]⟩
      rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxP, cePot_eq_pos hk hxP]
    · rw [Set.indicator_of_notMem hxP]
      by_cases hxA : x ∈ annulus 1 (ceR k)
      · rw [Set.indicator_of_mem hxA]
        rw [mem_annulus_iff, norm_e1] at hxA
        refine cePot_eq_zero_of_forall fun m hm hxm ↦ ?_
        have hLltR : (ceL m : ℝ) < ceR m := by
          dsimp [ceL, ceR]
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hx0_pos : 0 < x 0 := by linarith [hxm.1, hLltR]
        rw [abs_of_pos hx0_pos] at hxA
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · linarith [hxm.2, hxA.1, ceFullSet_sep hlt]
        · rw [ceFullSet_eq_union m] at hxm
          rcases hxm with hxN | hxP'
          · linarith [hxN.2, hxA.1]
          · exact hxP hxP'
        · linarith [hxm.1, hxA.2, two_mul_ceR_sep hgt]
      · rw [Set.indicator_of_notMem hxA]
  have hint : ∫ x in annulus 1 (ceR k), cePot x = (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) := by
    rw [← integral_indicator (measurableSet_annulus 1 (ceR k)), hind,
      integral_indicator (measurableSet_cePosSet k), setIntegral_const, smul_eq_mul]
    dsimp only [cePosSet]
    rw [volume_interval_E1 (by linarith : ceR k ≤ ceR k + 1)]; ring
  rw [annulusAvg_def, hvk, hint]
  have hrp : (ceR k) ^ (-(7 / 4 : ℝ)) = (2 : ℝ) ^ (-(7 * (k : ℝ))) := by
    dsimp [ceR]
    rw [← Real.rpow_natCast (2 : ℝ) (4 * k), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hRk_rpow : ceR k = (2 : ℝ) ^ (4 * (k : ℝ)) := by
    dsimp [ceR]; rw [← Real.rpow_natCast (2 : ℝ) (4 * k)]; push_cast; rfl
  rw [hrp, mul_inv_rev, hRk_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
  calc (2 : ℝ) ^ (-(4 * (k : ℝ))) * 2⁻¹ * ((1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))))
      = (1 / 64 : ℝ) * ((2 : ℝ) ^ (-(4 * (k : ℝ))) * (2 : ℝ) ^ (-(3 * (k : ℝ)))) := by ring
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(7 * (k : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]; congr 2; ring

private theorem cePot_limsup_pos :
    (0 : EReal) < Filter.limsup
      (fun R : ℝ ↦ ((annulusAvg cePot R / R ^ (-(7 / 4 : ℝ)) : ℝ) : EReal)) atTop := by
  have hfreq : ∃ᶠ R : ℝ in atTop,
      ((1 / 64 : ℝ) : EReal) ≤ ((annulusAvg cePot R / R ^ (-(7 / 4 : ℝ)) : ℝ) : EReal) := by
    rw [Filter.frequently_atTop]
    intro B
    have htend : Tendsto ceR atTop atTop := by
      have hge (k : ℕ) : (k : ℝ) ≤ ceR k := by
        dsimp [ceR]; exact_mod_cast (Nat.lt_two_pow_self (n := 4 * k)).le.trans' (by omega)
      exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
    obtain ⟨k₀, hk₀⟩ := (htend.eventually (eventually_ge_atTop B)).exists
    let k : ℕ := max k₀ 10
    have hmono : Monotone ceR := fun a b hab ↦ by
      dsimp [ceR]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨ceR k, hk₀.trans (hmono (le_max_left _ _)), ?_⟩
    have hpos : 0 < (ceR k) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (ceR_ge_one k)) _
    rw [cePot_annulusAvg_eq (le_max_right _ _), mul_div_cancel_right₀ _ hpos.ne']
  have hle := Filter.le_limsup_of_frequently_le hfreq
    (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hle

private lemma card_nat_interval_le_three {s : Finset ℕ} {A B : ℝ} (hBA : B - A ≤ 2)
    (hs : ∀ m ∈ s, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) : s.card ≤ 3 := by
  by_cases hne : s.Nonempty
  · let m₀ : ℕ := s.min' hne
    have hsub : s ⊆ Finset.Icc m₀ (m₀ + 2) := fun m hm ↦ by
      have hm0 : m₀ ≤ m := s.min'_le m hm
      have h1 : A ≤ (m₀ : ℝ) := (hs m₀ (s.min'_mem hne)).1
      have h2 : (m : ℝ) ≤ B := (hs m hm).2
      have hdiff : (m : ℝ) ≤ (m₀ : ℝ) + 2 := by linarith
      have hnat : m ≤ m₀ + 2 := by exact_mod_cast hdiff
      exact Finset.mem_Icc.mpr ⟨hm0, hnat⟩
    calc s.card ≤ (Finset.Icc m₀ (m₀ + 2)).card := Finset.card_le_card hsub
      _ = 3 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem one_sub_conv_ceKernel_eq (u : Lp ℂ 2 (volume : Measure E1)) :
    ‖u‖ ^ 2 - (⟪convolutionOp ceKernel u, u⟫_ℂ).re =
      (1 / 2 : ℝ) * ∫ y : E1, ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2 := by
  let T_conv : Lp ℂ 2 (volume : Measure E1) →L[ℂ] Lp ℂ 2 (volume : Measure E1) :=
    convolutionOp ceKernel
  have hconv_eq : T_conv u =
      TauCeti.convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top ceKernelReal volume u := by
    let u₀ : E1 → ℂ := u
    have hu₀ : MemLp u₀ 2 (volume : Measure E1) := Lp.memLp u
    have hu_eq : hu₀.toLp u₀ = u := Lp.ext (MemLp.coeFn_toLp hu₀)
    have h1 := convolutionOp_ae_eq_convolution integrable_ceKernel hu₀
    have h2 := TauCeti.convolutionLp_ae_eq_convolution
      ENNReal.ofNat_ne_top integrable_ceKernelReal hu₀
    rw [hu_eq] at h1 h2
    apply Lp.ext
    filter_upwards [h1, h2] with x hx1 hx2
    rw [show T_conv u = convolutionOp ceKernel u from rfl, hx1, hx2]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.lsmul_apply, ceKernel, Complex.real_smul]
  have hint_tr : Integrable (fun y : E1 ↦ ceKernelReal y • volume.translateLp 2 (-y) u) volume :=
    TauCeti.integrable_smul_translateLp ENNReal.ofNat_ne_top integrable_ceKernelReal u
  let φ : Lp ℂ 2 (volume : Measure E1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ (⟪v, u⟫_ℂ).re
      map_add' := fun v₁ v₂ ↦ by rw [inner_add_left, Complex.add_re]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← smul_one_smul ℂ c v, Complex.real_smul, mul_one,
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, smul_eq_mul]
      cont := Complex.continuous_re.comp (continuous_id.inner continuous_const) }
  have hφ_apply (v : Lp ℂ 2 (volume : Measure E1)) : φ v = (⟪v, u⟫_ℂ).re := rfl
  have hre_int : (⟪T_conv u, u⟫_ℂ).re =
      ∫ y : E1, ceKernelReal y * (⟪volume.translateLp 2 (-y) u, u⟫_ℂ).re := by
    rw [← hφ_apply, hconv_eq, TauCeti.convolutionLp_apply ENNReal.ofNat_ne_top
      integrable_ceKernelReal u, ← φ.integral_comp_comm hint_tr]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change φ (ceKernelReal y • volume.translateLp 2 (-y) u) = _
    rw [φ.map_smul, smul_eq_mul, hφ_apply]
  have hker_int : Integrable (fun y : E1 ↦
      ceKernelReal y * (⟪volume.translateLp 2 (-y) u, u⟫_ℂ).re) volume := by
    have := φ.integrable_comp hint_tr
    refine this.congr (.of_forall fun y ↦ ?_)
    change φ (ceKernelReal y • volume.translateLp 2 (-y) u) = _
    rw [φ.map_smul, smul_eq_mul, hφ_apply]
  have hnorm_eq : ‖u‖ ^ 2 = ∫ y : E1, ceKernelReal y * ‖u‖ ^ 2 := by
    rw [integral_mul_const, integral_ceKernelReal, one_mul]
  rw [hre_int, hnorm_eq, ← integral_sub (integrable_ceKernelReal.mul_const _) hker_int,
    ← integral_const_mul (1 / 2 : ℝ)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  let v : Lp ℂ 2 (volume : Measure E1) := volume.translateLp 2 (-y) u
  have hv_norm : ‖v‖ = ‖u‖ := (volume.translateLp 2 (-y)).norm_map u
  have hsq : ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 - 2 * (⟪v, u⟫_ℂ).re := by
    have hre_sq (w : Lp ℂ 2 (volume : Measure E1)) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre_sq (u - v), inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, hre_sq u, hre_sq v, ← inner_conj_symm u v,
      Complex.conj_re, hv_norm]
    ring
  dsimp only
  change ceKernelReal y * ‖u‖ ^ 2 - ceKernelReal y * (⟪v, u⟫_ℂ).re =
    (1 / 2 : ℝ) * (ceKernelReal y * ‖u - v‖ ^ 2)
  rw [hsq]; ring

private theorem cePosSet_pointwise_telescope {u₀ : E1 → ℂ} {y : E1} (x : E1) (m : ℕ) :
    ‖u₀ x‖ ^ 2 ≤
      2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 +
        2 * (m : ℝ) * ∑ j ∈ Finset.range m,
          ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 := by
  let d_j : ℕ → ℂ := fun j ↦ u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)
  have htel : u₀ x - u₀ (x - (m : ℝ) • y) = ∑ j ∈ Finset.range m, d_j j := by
    have hs := Finset.sum_range_sub' (fun j ↦ u₀ (x - (j : ℝ) • y)) m
    simpa [d_j, zero_smul, sub_zero] using hs.symm
  have hadd : u₀ x = u₀ (x - (m : ℝ) • y) + ∑ j ∈ Finset.range m, d_j j := by
    rw [← htel]; abel_nf
  have hsum_sq : ‖∑ j ∈ Finset.range m, d_j j‖ ^ 2 ≤
      (m : ℝ) * ∑ j ∈ Finset.range m, ‖d_j j‖ ^ 2 := by
    have htri : ‖∑ j ∈ Finset.range m, d_j j‖ ≤ ∑ j ∈ Finset.range m, ‖d_j j‖ :=
      norm_sum_le _ _
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun j ↦ ‖d_j j‖)
    rw [Finset.card_range] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have h2ab : ‖u₀ (x - (m : ℝ) • y) + ∑ j ∈ Finset.range m, d_j j‖ ^ 2 ≤
      2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 + 2 * ‖∑ j ∈ Finset.range m, d_j j‖ ^ 2 := by
    have htr : ‖u₀ (x - (m : ℝ) • y) + ∑ j ∈ Finset.range m, d_j j‖ ≤
        ‖u₀ (x - (m : ℝ) • y)‖ + ‖∑ j ∈ Finset.range m, d_j j‖ := norm_add_le _ _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖u₀ (x - (m : ℝ) • y)‖ - ‖∑ j ∈ Finset.range m, d_j j‖)]
  rw [hadd]
  calc ‖u₀ (x - (m : ℝ) • y) + ∑ j ∈ Finset.range m, d_j j‖ ^ 2
      ≤ 2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 + 2 * ‖∑ j ∈ Finset.range m, d_j j‖ ^ 2 := h2ab
    _ ≤ 2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 +
          2 * ((m : ℝ) * ∑ j ∈ Finset.range m, ‖d_j j‖ ^ 2) := by linarith
    _ = 2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 +
          2 * (m : ℝ) * ∑ j ∈ Finset.range m, ‖d_j j‖ ^ 2 := by ring

private theorem cePosSet_m_sum_le {u₀ : E1 → ℂ}
    (hsq_int : Integrable (fun x : E1 ↦ ‖u₀ x‖ ^ 2) volume)
    {k : ℕ} {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∑ m ∈ Finset.Icc 3 (ceL k),
        ∫ x in cePosSet k, ‖u₀ (x - (m : ℝ) • e1.symm y₀)‖ ^ 2 ≤
      3 * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2 := by
  let y : E1 := e1.symm y₀
  have hy_pos : 0 < y₀ := by linarith [hy₀.1]
  have hy_smul (j : ℕ) (z : E1) : (z + (j : ℝ) • y) 0 = z 0 + (j : ℝ) * y₀ := by
    simp [y, e1_symm_apply]
  have htrans (m : ℕ) : ∫ x in cePosSet k, ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 =
      ∫ z : E1, ((fun z ↦ z + (m : ℝ) • y) ⁻¹' cePosSet k).indicator
        (fun z ↦ ‖u₀ z‖ ^ 2) z := by
    let F : E1 → ℝ := fun x ↦ (cePosSet k).indicator (fun w ↦ ‖u₀ (w - (m : ℝ) • y)‖ ^ 2) x
    rw [← integral_indicator (measurableSet_cePosSet k),
      show (∫ x : E1, (cePosSet k).indicator (fun w ↦ ‖u₀ (w - (m : ℝ) • y)‖ ^ 2) x) =
        ∫ x : E1, F x from rfl,
      ← integral_add_right_eq_self (μ := volume) F ((m : ℝ) • y)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [F]
    by_cases hz : z + (m : ℝ) • y ∈ cePosSet k
    · have hzm : z ∈ (fun w : E1 ↦ w + (m : ℝ) • y) ⁻¹' cePosSet k := hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzm, add_sub_cancel_right]
    · have hzm : z ∉ (fun w : E1 ↦ w + (m : ℝ) • y) ⁻¹' cePosSet k := hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzm]
  conv_lhs => rw [Finset.sum_congr rfl fun m _ ↦ htrans m]
  have hint_term (m : ℕ) : Integrable (fun z : E1 ↦
      ((fun z ↦ z + (m : ℝ) • y) ⁻¹' cePosSet k).indicator (fun z ↦ ‖u₀ z‖ ^ 2) z) volume :=
    hsq_int.indicator ((measurableSet_cePosSet k).preimage (measurable_id.add_const _))
  rw [← integral_finsetSum _ fun m _ ↦ hint_term m,
    ← integral_indicator (measurableSet_ceNegSet k), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun m _ ↦ hint_term m)
    ((hsq_int.indicator (measurableSet_ceNegSet k)).const_mul 3) fun z ↦ ?_
  classical
  let s_z : Finset ℕ := (Finset.Icc 3 (ceL k)).filter (fun m ↦ z + (m : ℝ) • y ∈ cePosSet k)
  have hsum_ind : ∑ m ∈ Finset.Icc 3 (ceL k),
        ((fun z ↦ z + (m : ℝ) • y) ⁻¹' cePosSet k).indicator (fun w ↦ ‖u₀ w‖ ^ 2) z =
      (s_z.card : ℝ) * ‖u₀ z‖ ^ 2 := by
    have h1 : ∑ m ∈ Finset.Icc 3 (ceL k),
          ((fun z ↦ z + (m : ℝ) • y) ⁻¹' cePosSet k).indicator (fun w ↦ ‖u₀ w‖ ^ 2) z =
        ∑ m ∈ s_z, ‖u₀ z‖ ^ 2 := by
      dsimp [s_z]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : z + (m : ℝ) • y ∈ cePosSet k
      · have hzm : z ∈ (fun w : E1 ↦ w + (m : ℝ) • y) ⁻¹' cePosSet k := hm
        rw [Set.indicator_of_mem hzm]; simp only [hm, ↓reduceIte]
      · have hzm : z ∉ (fun w : E1 ↦ w + (m : ℝ) • y) ⁻¹' cePosSet k := hm
        rw [Set.indicator_of_notMem hzm]; simp only [hm, ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ind]
  by_cases hne : s_z.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hne
    have hm₀_mem := Finset.mem_filter.mp hm₀
    have hm₀_icc := Finset.mem_Icc.mp hm₀_mem.1
    have hz_neg : z ∈ ceNegSet k := by
      have hpos := hm₀_mem.2
      rw [cePosSet] at hpos
      have hm₀_ge3 : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_icc.1
      have hm₀_leL : (m₀ : ℝ) ≤ (ceL k : ℝ) := by exact_mod_cast hm₀_icc.2
      have h1 : ceR k - (ceL k : ℝ) ≤ z 0 := by
        have : (m₀ : ℝ) * y₀ ≤ (ceL k : ℝ) := by nlinarith [hy₀.1, hy₀.2]
        linarith [hpos.1, hy_smul m₀ z]
      have h2 : z 0 < ceR k := by
        have : (3 / 2 : ℝ) ≤ (m₀ : ℝ) * y₀ := by nlinarith [hy₀.1]
        linarith [hpos.2, hy_smul m₀ z]
      exact ⟨h1, h2⟩
    have hcard : s_z.card ≤ 3 := card_nat_interval_le_three
      (A := (ceR k - z 0) / y₀) (B := (ceR k + 1 - z 0) / y₀)
      (by
        rw [← sub_div, show ceR k + 1 - z 0 - (ceR k - z 0) = 1 by ring, div_le_iff₀ hy_pos]
        linarith [hy₀.1])
      fun m hm ↦ by
        have hp := (Finset.mem_filter.mp hm).2
        rw [cePosSet] at hp
        rw [le_div_iff₀ hy_pos, div_le_iff₀ hy_pos]
        constructor <;> linarith [hp.1, hp.2, hy_smul m z]
    rw [Set.indicator_of_mem hz_neg]
    have hc3 : (s_z.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun w _ ↦ sq_nonneg _) z)

private theorem cePosSet_j_sum_le {u₀ : E1 → ℂ} {y₀ : ℝ}
    (hdiff_int : Integrable (fun z : E1 ↦ ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2) volume)
    (k : ℕ) (hy₀ : y₀ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∑ j ∈ Finset.range (ceL k),
        ∫ x in cePosSet k,
          ‖u₀ (x - (j : ℝ) • e1.symm y₀) - u₀ (x - ((j + 1 : ℕ) : ℝ) • e1.symm y₀)‖ ^ 2 ≤
      3 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
  let y : E1 := e1.symm y₀
  have hy_pos : 0 < y₀ := by linarith [hy₀.1]
  have hy_smul (j : ℕ) (z : E1) : (z + (j : ℝ) • y) 0 = z 0 + (j : ℝ) * y₀ := by
    simp [y, e1_symm_apply]
  have htrans (j : ℕ) :
      ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 =
        ∫ z : E1, ((fun z ↦ z + (j : ℝ) • y) ⁻¹' cePosSet k).indicator
          (fun z ↦ ‖u₀ z - u₀ (z - y)‖ ^ 2) z := by
    have heq : (fun x : E1 ↦ ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2) =
        fun x ↦ ‖u₀ (x - (j : ℝ) • y) - u₀ ((x - (j : ℝ) • y) - y)‖ ^ 2 := by
      funext x; congr 3; push_cast; rw [add_smul, one_smul]; abel_nf
    let F : E1 → ℝ := fun x ↦
      (cePosSet k).indicator (fun w ↦ ‖u₀ (w - (j : ℝ) • y) - u₀ ((w - (j : ℝ) • y) - y)‖ ^ 2) x
    rw [heq, ← integral_indicator (measurableSet_cePosSet k),
      show (∫ x : E1, (cePosSet k).indicator
        (fun w ↦ ‖u₀ (w - (j : ℝ) • y) - u₀ ((w - (j : ℝ) • y) - y)‖ ^ 2) x) =
        ∫ x : E1, F x from rfl,
      ← integral_add_right_eq_self (μ := volume) F ((j : ℝ) • y)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [F]
    by_cases hz : z + (j : ℝ) • y ∈ cePosSet k
    · have hzj : z ∈ (fun w : E1 ↦ w + (j : ℝ) • y) ⁻¹' cePosSet k := hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzj, add_sub_cancel_right]
    · have hzj : z ∉ (fun w : E1 ↦ w + (j : ℝ) • y) ⁻¹' cePosSet k := hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzj]
  conv_lhs => rw [Finset.sum_congr rfl fun j _ ↦ htrans j]
  have hint_term (j : ℕ) : Integrable (fun z : E1 ↦
      ((fun z ↦ z + (j : ℝ) • y) ⁻¹' cePosSet k).indicator
        (fun z ↦ ‖u₀ z - u₀ (z - y)‖ ^ 2) z) volume :=
    hdiff_int.indicator ((measurableSet_cePosSet k).preimage (measurable_id.add_const _))
  rw [← integral_finsetSum _ fun j _ ↦ hint_term j,
    ← integral_indicator (measurableSet_ceFullSet k), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint_term j)
    ((hdiff_int.indicator (measurableSet_ceFullSet k)).const_mul 3) fun z ↦ ?_
  classical
  let s_z : Finset ℕ := (Finset.range (ceL k)).filter (fun j ↦ z + (j : ℝ) • y ∈ cePosSet k)
  have hsum_ind : ∑ j ∈ Finset.range (ceL k),
        ((fun z ↦ z + (j : ℝ) • y) ⁻¹' cePosSet k).indicator
          (fun w ↦ ‖u₀ w - u₀ (w - y)‖ ^ 2) z =
      (s_z.card : ℝ) * ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
    have h1 : ∑ j ∈ Finset.range (ceL k),
          ((fun z ↦ z + (j : ℝ) • y) ⁻¹' cePosSet k).indicator
            (fun w ↦ ‖u₀ w - u₀ (w - y)‖ ^ 2) z =
        ∑ j ∈ s_z, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
      dsimp [s_z]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : z + (j : ℝ) • y ∈ cePosSet k
      · have hzj : z ∈ (fun w : E1 ↦ w + (j : ℝ) • y) ⁻¹' cePosSet k := hj
        rw [Set.indicator_of_mem hzj]; simp only [hj, ↓reduceIte]
      · have hzj : z ∉ (fun w : E1 ↦ w + (j : ℝ) • y) ⁻¹' cePosSet k := hj
        rw [Set.indicator_of_notMem hzj]; simp only [hj, ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ind]
  by_cases hne : s_z.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_mem := Finset.mem_filter.mp hj₀
    have hj₀_ran := Finset.mem_range.mp hj₀_mem.1
    have hz_full : z ∈ ceFullSet k := by
      have hpos := hj₀_mem.2
      rw [cePosSet] at hpos
      have hj₀_leL : (j₀ : ℝ) ≤ (ceL k : ℝ) := by exact_mod_cast hj₀_ran.le
      have h1 : ceR k - (ceL k : ℝ) ≤ z 0 := by
        have : (j₀ : ℝ) * y₀ ≤ (ceL k : ℝ) := by nlinarith [hy₀.1, hy₀.2]
        linarith [hpos.1, hy_smul j₀ z]
      have h2 : z 0 ≤ ceR k + 1 := by
        have : (0 : ℝ) ≤ (j₀ : ℝ) * y₀ := mul_nonneg (Nat.cast_nonneg _) hy_pos.le
        linarith [hpos.2, hy_smul j₀ z]
      exact ⟨h1, h2⟩
    have hcard : s_z.card ≤ 3 := card_nat_interval_le_three
      (A := (ceR k - z 0) / y₀) (B := (ceR k + 1 - z 0) / y₀)
      (by
        rw [← sub_div, show ceR k + 1 - z 0 - (ceR k - z 0) = 1 by ring, div_le_iff₀ hy_pos]
        linarith [hy₀.1])
      fun j hj ↦ by
        have hp := (Finset.mem_filter.mp hj).2
        rw [cePosSet] at hp
        rw [le_div_iff₀ hy_pos, div_le_iff₀ hy_pos]
        constructor <;> linarith [hp.1, hp.2, hy_smul j z]
    rw [Set.indicator_of_mem hz_full]
    have hc3 : (s_z.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun w _ ↦ sq_nonneg _) z)

private theorem setIntegral_cePosSet_le_of_y {u : Lp ℂ 2 (volume : Measure E1)} {k : ℕ}
    (hk : 10 ≤ k) {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) *
        (∫ x in cePosSet k, ‖(u : E1 → ℂ) x‖ ^ 2) ≤
      (2 : ℝ) ^ (-(4 * (k : ℝ))) * (∫ x in ceNegSet k, ‖(u : E1 → ℂ) x‖ ^ 2) +
        (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
          ∫ z in ceFullSet k, ‖(u : E1 → ℂ) z - (u : E1 → ℂ) (z - e1.symm y₀)‖ ^ 2 := by
  let u₀ : E1 → ℂ := u
  let y : E1 := e1.symm y₀
  have hsq_int : Integrable (fun x : E1 ↦ ‖u₀ x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have hdiff_int : Integrable (fun z : E1 ↦ ‖u₀ z - u₀ (z - y)‖ ^ 2) volume := by
    have hsq_w : Integrable (fun z : E1 ↦
        ‖((u - volume.translateLp 2 (-y) u : Lp ℂ 2 volume) : E1 → ℂ) z‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp (u - volume.translateLp 2 (-y) u)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    refine hsq_w.congr ?_
    filter_upwards [Lp.coeFn_sub u (volume.translateLp 2 (-y) u),
      Measure.coeFn_translateLp (mu := volume) (-y) u] with z hsub htr
    rw [hsub, Pi.sub_apply, htr, Function.comp_apply, ← sub_eq_add_neg]
  have h_one_m {m : ℕ} :
      ∫ x in cePosSet k, ‖u₀ x‖ ^ 2 ≤
        2 * (∫ x in cePosSet k, ‖u₀ (x - (m : ℝ) • y)‖ ^ 2) +
          2 * (m : ℝ) * ∑ j ∈ Finset.range m,
            ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 := by
    have hint_m : IntegrableOn (fun x : E1 ↦ ‖u₀ (x - (m : ℝ) • y)‖ ^ 2) (cePosSet k) volume :=
      (hsq_int.comp_sub_right ((m : ℝ) • y)).integrableOn
    have hint_j (j : ℕ) : IntegrableOn
        (fun x : E1 ↦ ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2)
        (cePosSet k) volume := by
      have heq : (fun x : E1 ↦ ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2) =
          fun x ↦ ‖u₀ (x - (j : ℝ) • y) - u₀ ((x - (j : ℝ) • y) - y)‖ ^ 2 := by
        funext x; congr 3; push_cast; rw [add_smul, one_smul]; abel_nf
      rw [heq]
      exact (hdiff_int.comp_sub_right ((j : ℝ) • y)).integrableOn
    have hint_sum : IntegrableOn (fun x : E1 ↦ 2 * ‖u₀ (x - (m : ℝ) • y)‖ ^ 2 +
        2 * (m : ℝ) * ∑ j ∈ Finset.range m,
          ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2) (cePosSet k) volume :=
      (hint_m.const_mul 2).add ((integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul _)
    have hmono := setIntegral_mono_on hsq_int.integrableOn hint_sum (measurableSet_cePosSet k)
      fun x _ ↦ cePosSet_pointwise_telescope x m
    rw [integral_add (hint_m.const_mul 2) ((integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_j j] at hmono
    exact hmono
  have hm_sum_le := cePosSet_m_sum_le hsq_int (k := k) hy₀
  have hj_sum_le := cePosSet_j_sum_le hdiff_int k hy₀
  have hsum_all : ((Finset.Icc 3 (ceL k)).card : ℝ) * (∫ x in cePosSet k, ‖u₀ x‖ ^ 2) ≤
      6 * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
        6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
    have h_m_le (m : ℕ) (hm : m ∈ Finset.Icc 3 (ceL k)) :
        2 * (m : ℝ) * ∑ j ∈ Finset.range m,
          ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 ≤
        6 * (ceL k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
      have hm_le : (m : ℝ) ≤ (ceL k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have hsub : Finset.range m ⊆ Finset.range (ceL k) :=
        Finset.range_mono (Finset.mem_Icc.mp hm).2
      have hsum_sub : ∑ j ∈ Finset.range m,
            ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 ≤
          ∑ j ∈ Finset.range (ceL k),
            ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h3 := hsum_sub.trans hj_sum_le
      calc 2 * (m : ℝ) * ∑ j ∈ Finset.range m,
              ∫ x in cePosSet k, ‖u₀ (x - (j : ℝ) • y) - u₀ (x - ((j + 1 : ℕ) : ℝ) • y)‖ ^ 2
          ≤ 2 * (ceL k : ℝ) * (3 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) :=
            mul_le_mul (by linarith) h3
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = 6 * (ceL k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by ring
    have h1 := Finset.sum_le_sum fun m hm ↦
      (h_one_m (m := m)).trans (add_le_add le_rfl (h_m_le m hm))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((Finset.Icc 3 (ceL k)).card : ℝ) ≤ (ceL k : ℝ) := by
      have hnat : (Finset.Icc 3 (ceL k)).card ≤ ceL k := by rw [Nat.card_Icc]; omega
      exact_mod_cast hnat
    have hfull_nn : 0 ≤ ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_ceFullSet k) fun _ _ ↦ sq_nonneg _
    have h2 : ((Finset.Icc 3 (ceL k)).card : ℝ) *
          (6 * (ceL k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) ≤
        6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
      calc ((Finset.Icc 3 (ceL k)).card : ℝ) *
              (6 * (ceL k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2)
          ≤ (ceL k : ℝ) * (6 * (ceL k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by ring
    linarith
  have hcard_lb : (1 / 2 : ℝ) * (ceL k : ℝ) ≤ ((Finset.Icc 3 (ceL k)).card : ℝ) := by
    have hk_ge : 1024 ≤ ceL k := ceL_ge_1024 hk
    have hcard_eq : (Finset.Icc 3 (ceL k)).card = ceL k - 2 := by rw [Nat.card_Icc]; omega
    rw [hcard_eq]
    have hnat : ceL k ≤ 2 * (ceL k - 2) := by omega
    have hr : (ceL k : ℝ) ≤ 2 * ((ceL k - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hcard_pos : (0 : ℝ) < ((Finset.Icc 3 (ceL k)).card : ℝ) := by
    have hk_ge : 1024 ≤ ceL k := ceL_ge_1024 hk
    have : (0 : ℝ) < (ceL k : ℝ) := by dsimp [ceL]; positivity
    linarith
  have hpos_nn : 0 ≤ ∫ x in cePosSet k, ‖u₀ x‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_cePosSet k) fun _ _ ↦ sq_nonneg _
  have hL_pos : (0 : ℝ) < (ceL k : ℝ) := by dsimp [ceL]; positivity
  have hL_rpow : (ceL k : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
    dsimp [ceL]; push_cast; rw [Real.rpow_natCast]
  have hinv_le : (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), ← hL_rpow]
    calc (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ ≤ ((1 / 2 : ℝ) * (ceL k : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) hcard_lb
      _ = 2 * (ceL k : ℝ)⁻¹ := by ring
  have hdiv := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hcard_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hdiv
  have hdiv2 : ∫ x in cePosSet k, ‖u₀ x‖ ^ 2 ≤
      12 * (2 : ℝ) ^ (-(k : ℝ)) * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
        12 * (2 : ℝ) ^ (k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
    have hr1 : (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ *
          (6 * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) ≤
        12 * (2 : ℝ) ^ (-(k : ℝ)) * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2 := by
      have hneg_nn : 0 ≤ ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_ceNegSet k) fun _ _ ↦ sq_nonneg _
      calc (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ * (6 * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2)
          ≤ (2 * (2 : ℝ) ^ (-(k : ℝ))) * (6 * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 12 * (2 : ℝ) ^ (-(k : ℝ)) * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2 := by ring
    have hr2 : (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ *
          (6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) ≤
        12 * (2 : ℝ) ^ (k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
      have hfull_nn : 0 ≤ ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_ceFullSet k) fun _ _ ↦ sq_nonneg _
      have halg : (2 * (2 : ℝ) ^ (-(k : ℝ))) * (6 * (ceL k : ℝ) ^ 2) = 12 * (2 : ℝ) ^ (k : ℝ) := by
        rw [hL_rpow, sq]
        calc (2 * (2 : ℝ) ^ (-(k : ℝ))) * (6 * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (k : ℝ)))
            = 12 * ((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (k : ℝ)) * (2 : ℝ) ^ (k : ℝ) := by ring
          _ = 12 * (2 : ℝ) ^ (0 : ℝ) * (2 : ℝ) ^ (k : ℝ) := by
              rw [← Real.rpow_add (by norm_num), neg_add_cancel]
          _ = 12 * (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_zero, mul_one]
      calc (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ *
              (6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2)
          ≤ (2 * (2 : ℝ) ^ (-(k : ℝ))) *
              (6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = (2 * (2 : ℝ) ^ (-(k : ℝ))) * (6 * (ceL k : ℝ) ^ 2) *
              ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by ring
        _ = 12 * (2 : ℝ) ^ (k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by rw [halg]
    calc ∫ x in cePosSet k, ‖u₀ x‖ ^ 2
        ≤ (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ *
            (6 * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
              6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) := hdiv
      _ = (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ * (6 * ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
            (((Finset.Icc 3 (ceL k)).card : ℝ))⁻¹ *
              (6 * (ceL k : ℝ) ^ 2 * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) := by ring
      _ ≤ 12 * (2 : ℝ) ^ (-(k : ℝ)) * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
            12 * (2 : ℝ) ^ (k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 :=
          add_le_add hr1 hr2
  have hmul := mul_le_mul_of_nonneg_left hdiv2
    (show (0 : ℝ) ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) by positivity)
  have ha1 : (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (-(k : ℝ))) ≤
      (2 : ℝ) ^ (-(4 * (k : ℝ))) := by
    have hr : (2 : ℝ) ^ (-(3 * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(4 * (k : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (-(k : ℝ)))
        = (3 / 8 : ℝ) * ((2 : ℝ) ^ (-(3 * (k : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))) := by ring
      _ = (3 / 8 : ℝ) * (2 : ℝ) ^ (-(4 * (k : ℝ))) := by rw [hr]
      _ ≤ 1 * (2 : ℝ) ^ (-(4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(4 * (k : ℝ))) := one_mul _
  have ha2 : (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (k : ℝ)) =
      (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
    have hr : (2 : ℝ) ^ (-(3 * (k : ℝ))) * (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (k : ℝ))
        = (3 / 8 : ℝ) * ((2 : ℝ) ^ (-(3 * (k : ℝ))) * (2 : ℝ) ^ (k : ℝ)) := by ring
      _ = (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) := by rw [hr]
  have hneg_nn : 0 ≤ ∫ z in ceNegSet k, ‖u₀ z‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_ceNegSet k) fun _ _ ↦ sq_nonneg _
  calc (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (∫ x in cePosSet k, ‖u₀ x‖ ^ 2)
      ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) *
          (12 * (2 : ℝ) ^ (-(k : ℝ)) * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
            12 * (2 : ℝ) ^ (k : ℝ) * ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2) := hmul
    _ = ((1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (-(k : ℝ)))) *
            (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
          ((1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (12 * (2 : ℝ) ^ (k : ℝ))) *
            ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (-(4 * (k : ℝ))) * (∫ z in ceNegSet k, ‖u₀ z‖ ^ 2) +
          (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - y)‖ ^ 2 := by
        rw [ha2]
        exact add_le_add (mul_le_mul_of_nonneg_right ha1 hneg_nn) le_rfl

private theorem continuous_setIntegral_translate_diff (u : Lp ℂ 2 (volume : Measure E1))
    {S : Set E1} (hS : MeasurableSet S) :
    Continuous (fun y₀ : ℝ ↦
      ∫ z in S, ‖(u : E1 → ℂ) z - (u : E1 → ℂ) (z - e1.symm y₀)‖ ^ 2) := by
  let res : Lp ℂ 2 (volume : Measure E1) → Lp ℂ 2 (volume : Measure E1) :=
    fun w ↦ ((Lp.memLp w).indicator hS.nullMeasurableSet).toLp (S.indicator (w : E1 → ℂ))
  have hres_norm_sq (w : Lp ℂ 2 (volume : Measure E1)) :
      ‖res w‖ ^ 2 = ∫ z in S, ‖(w : E1 → ℂ) z‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (res w), ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp w).indicator hS.nullMeasurableSet)] with z hz
    rw [hz]
    by_cases hzs : z ∈ S <;> simp [hzs]
  have hres_lip (w₁ w₂ : Lp ℂ 2 (volume : Measure E1)) : ‖res w₁ - res w₂‖ ≤ ‖w₁ - w₂‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (res w₁) (res w₂),
      MemLp.coeFn_toLp ((Lp.memLp w₁).indicator hS.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp w₂).indicator hS.nullMeasurableSet),
      Lp.coeFn_sub w₁ w₂] with z hsub h1 h2 hw
    rw [hsub, Pi.sub_apply, h1, h2, hw, Pi.sub_apply]
    by_cases hzs : z ∈ S
    · simp [hzs]
    · simp [hzs]
  have hres_cont : Continuous res :=
    Metric.continuous_iff.mpr fun w ε hε ↦
      ⟨ε, hε, fun w' hw' ↦ by rw [dist_eq_norm] at hw' ⊢; exact (hres_lip w' w).trans_lt hw'⟩
  have htr_cont : Continuous (fun y₀ : ℝ ↦ u - volume.translateLp 2 (-e1.symm y₀) u) := by
    have h1 : Continuous (fun h : E1 ↦ volume.translateLp 2 h u) :=
      Measure.continuous_translateLp (by norm_num) u
    exact continuous_const.sub (h1.comp continuous_e1_symm.neg)
  have hnorm_cont : Continuous (fun y₀ : ℝ ↦
      ‖res (u - volume.translateLp 2 (-e1.symm y₀) u)‖ ^ 2) :=
    ((continuous_norm.comp hres_cont).comp htr_cont).pow 2
  refine hnorm_cont.congr fun y₀ ↦ ?_
  rw [hres_norm_sq]
  refine setIntegral_congr_ae hS ?_
  filter_upwards [Lp.coeFn_sub u (volume.translateLp 2 (-e1.symm y₀) u),
    Measure.coeFn_translateLp (mu := volume) (-e1.symm y₀) u] with z hsub htr _
  rw [hsub, Pi.sub_apply, htr, Function.comp_apply, ← sub_eq_add_neg]

private theorem cePot_quadForm_le (u : Lp ℂ 2 (volume : Measure E1)) :
    (⟪potentialOp cePot u, u⟫_ℂ).re ≤
      (⟪(1 - convolutionOp ceKernel) u, u⟫_ℂ).re := by
  let u₀ : E1 → ℂ := u
  have hsq_int : Integrable (fun x : E1 ↦ ‖u₀ x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have hVu_int : Integrable (fun x : E1 ↦ cePot x * ‖u₀ x‖ ^ 2) volume :=
    hsq_int.bdd_mul cePot_measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using cePot_abs_le_one x)
  let I_y : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hI_meas : MeasurableSet I_y := measurableSet_Icc
  have h_one_k (k : ℕ) (hk : 10 ≤ k) :
      ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 ≤
        (1 / 4 : ℝ) * ∫ y₀ in I_y,
          ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
    have hsplit_k : ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 =
        (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * (∫ x in cePosSet k, ‖u₀ x‖ ^ 2) -
          (2 : ℝ) ^ (-(4 * (k : ℝ))) * ∫ x in ceNegSet k, ‖u₀ x‖ ^ 2 := by
      rw [ceFullSet_eq_union k,
        setIntegral_union (disjoint_ceNegSet_cePosSet k) (measurableSet_cePosSet k)
          hVu_int.integrableOn hVu_int.integrableOn]
      have hneg_eq : ∫ x in ceNegSet k, cePot x * ‖u₀ x‖ ^ 2 =
          -((2 : ℝ) ^ (-(4 * (k : ℝ))) * ∫ x in ceNegSet k, ‖u₀ x‖ ^ 2) := by
        rw [← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun (measurableSet_ceNegSet k) fun x hx ↦ ?_
        rw [cePot_eq_neg hk hx]; ring
      have hpos_eq : ∫ x in cePosSet k, cePot x * ‖u₀ x‖ ^ 2 =
          (1 / 32 : ℝ) * (2 : ℝ) ^ (-(3 * (k : ℝ))) * ∫ x in cePosSet k, ‖u₀ x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_cePosSet k) fun x hx ↦ ?_
        rw [cePot_eq_pos hk hx]
      rw [hneg_eq, hpos_eq]; ring
    have hy_bd (y₀ : ℝ) (hy₀ : y₀ ∈ I_y) :
        ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 ≤
          (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
      rw [hsplit_k]
      linarith [setIntegral_cePosSet_le_of_y (u := u) hk hy₀]
    have hcont_rhs := continuous_setIntegral_translate_diff u (measurableSet_ceFullSet k)
    have hint_rhs : IntegrableOn (fun y₀ : ℝ ↦
        (3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
          ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2) I_y volume :=
      (continuous_const.mul hcont_rhs).continuousOn.integrableOn_Icc
    have hI_lt : volume I_y ≠ ⊤ := by simp [I_y]
    have hint_lhs : IntegrableOn (fun _ : ℝ ↦ ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2)
        I_y volume := integrableOn_const hI_lt
    have hmono := setIntegral_mono_on hint_lhs hint_rhs hI_meas hy_bd
    have hvol_Iy : volume.real I_y = 1 / 2 := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [setIntegral_const, smul_eq_mul, hvol_Iy, integral_const_mul] at hmono
    have h2_k : (2 : ℝ) ^ (-(2 * (k : ℝ))) ≤ 1 / 3 := by
      have hle : (2 : ℝ) ^ (-(2 * (k : ℝ))) ≤ (2 : ℝ) ^ (-(2 * (10 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (10 : ℝ) ≤ k := Nat.cast_le.mpr hk
          linarith)
      have hnum : (2 : ℝ) ^ (-(2 * (10 : ℝ))) ≤ 1 / 3 := by norm_num
      exact hle.trans hnum
    have h_int_nn : 0 ≤ ∫ y₀ in I_y,
        ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 :=
      setIntegral_nonneg hI_meas fun y₀ _ ↦
        setIntegral_nonneg (measurableSet_ceFullSet k) fun _ _ ↦ sq_nonneg _
    calc ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2
        ≤ 2 * ((3 / 8 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∫ y₀ in I_y, ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2) := by
          linarith
      _ = (3 / 4 : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) *
            ∫ y₀ in I_y, ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) *
            ∫ y₀ in I_y, ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (by linarith) h_int_nn
  have hconv_lb : (1 / 4 : ℝ) * ∫ y₀ in I_y, ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 ≤
      (⟪(1 - convolutionOp ceKernel) u, u⟫_ℂ).re := by
    have hlhs : (⟪(1 - convolutionOp ceKernel) u, u⟫_ℂ).re =
        ‖u‖ ^ 2 - (⟪convolutionOp ceKernel u, u⟫_ℂ).re := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
        inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hlhs, one_sub_conv_ceKernel_eq u]
    have hint_g : Integrable (fun y : E1 ↦
        ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun y : E1 ↦
          ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2) volume := by
        have hc : Continuous (fun y : E1 ↦ ‖u - volume.translateLp 2 (-y) u‖ ^ 2) :=
          (continuous_norm.comp (continuous_const.sub
            ((Measure.continuous_translateLp (by norm_num) u).comp continuous_neg))).pow 2
        exact (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable.mul
          hc.aestronglyMeasurable
      refine (integrable_ceKernelReal.const_mul (4 * ‖u‖ ^ 2)).mono' hm (ae_of_all _ fun y ↦ ?_)
      have hbd : ‖u - volume.translateLp 2 (-y) u‖ ≤ 2 * ‖u‖ := by
        calc ‖u - volume.translateLp 2 (-y) u‖
            ≤ ‖u‖ + ‖volume.translateLp 2 (-y) u‖ := norm_sub_le _ _
          _ = 2 * ‖u‖ := by rw [(volume.translateLp 2 (-y)).norm_map u]; ring
      have hsq : ‖u - volume.translateLp 2 (-y) u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [Real.norm_of_nonneg (mul_nonneg (ceKernelReal_nonneg y) (sq_nonneg _))]
      calc ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2
          ≤ ceKernelReal y * (2 * ‖u‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (ceKernelReal_nonneg y)
        _ = 4 * ‖u‖ ^ 2 * ceKernelReal y := by ring
    have hcomp : ∫ y : E1, ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2 =
        ∫ y₀ : ℝ, ceKernelReal (e1.symm y₀) *
          ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 :=
      (e1_mp.symm.integral_comp'
        (fun y ↦ ceKernelReal y * ‖u - volume.translateLp 2 (-y) u‖ ^ 2)).symm
    have hint_comp : Integrable (fun y₀ : ℝ ↦
        ceKernelReal (e1.symm y₀) * ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2) volume :=
      (e1_mp.symm.integrable_comp_emb e1.symm.measurableEmbedding).mpr hint_g
    have hsub_int : ∫ y₀ in I_y, ceKernelReal (e1.symm y₀) *
          ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 ≤
        ∫ y₀ : ℝ, ceKernelReal (e1.symm y₀) *
          ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 :=
      setIntegral_le_integral hint_comp (ae_of_all _ fun y₀ ↦
        mul_nonneg (ceKernelReal_nonneg _) (sq_nonneg _))
    have heq_Iy : ∫ y₀ in I_y, ceKernelReal (e1.symm y₀) *
          ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ y₀ in I_y, ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hI_meas fun y₀ hy₀ ↦ ?_
      rw [ceKernelReal_eq_on_Icc ⟨by linarith [hy₀.1], hy₀.2⟩]
    rw [hcomp]; linarith
  have hpartial (N : ℕ) :
      ∫ x in (⋃ k ∈ Finset.Ico 10 N, ceFullSet k), cePot x * ‖u₀ x‖ ^ 2 ≤
        (⟪(1 - convolutionOp ceKernel) u, u⟫_ℂ).re := by
    have hdisj : (Finset.Ico 10 N : Set ℕ).PairwiseDisjoint ceFullSet :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_ceFullSet hne
    have hsum_V : ∫ x in (⋃ k ∈ Finset.Ico 10 N, ceFullSet k), cePot x * ‖u₀ x‖ ^ 2 =
        ∑ k ∈ Finset.Ico 10 N, ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 :=
      integral_biUnion_finset (Finset.Ico 10 N)
        (fun k _ ↦ measurableSet_ceFullSet k) hdisj (fun _ _ ↦ hVu_int.integrableOn)
    have hint_y (k : ℕ) : IntegrableOn (fun y₀ : ℝ ↦
        ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2) I_y volume :=
      (continuous_setIntegral_translate_diff u
        (measurableSet_ceFullSet k)).continuousOn.integrableOn_Icc
    have hsum_k : ∑ k ∈ Finset.Ico 10 N, ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 ≤
        (1 / 4 : ℝ) * ∫ y₀ in I_y, ∑ k ∈ Finset.Ico 10 N,
          ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
      have h1 : ∑ k ∈ Finset.Ico 10 N, ∫ x in ceFullSet k, cePot x * ‖u₀ x‖ ^ 2 ≤
          ∑ k ∈ Finset.Ico 10 N, (1 / 4 : ℝ) * ∫ y₀ in I_y,
            ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ h_one_k k (Finset.mem_Ico.mp hk).1
      rw [← Finset.mul_sum, ← integral_finsetSum (Finset.Ico 10 N) fun k _ ↦ hint_y k] at h1
      exact h1
    have hpt_y (y₀ : ℝ) : ∑ k ∈ Finset.Ico 10 N,
          ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 ≤
        ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 := by
      have hdiff_int' : Integrable (fun z : E1 ↦ ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2) volume := by
        have hsq_w : Integrable (fun z : E1 ↦
            ‖((u - volume.translateLp 2 (-e1.symm y₀) u :
              Lp ℂ 2 volume) : E1 → ℂ) z‖ ^ 2) volume := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (Lp.memLp (u - volume.translateLp 2 (-e1.symm y₀) u)).integrable_norm_rpow
              (by norm_num) (by norm_num)
        refine hsq_w.congr ?_
        filter_upwards [Lp.coeFn_sub u (volume.translateLp 2 (-e1.symm y₀) u),
          Measure.coeFn_translateLp (mu := volume) (-e1.symm y₀) u] with z hsub htr
        rw [hsub, Pi.sub_apply, htr, Function.comp_apply, ← sub_eq_add_neg]
      rw [← integral_biUnion_finset (Finset.Ico 10 N)
        (fun k _ ↦ measurableSet_ceFullSet k) hdisj (fun _ _ ↦ hdiff_int'.integrableOn)]
      have heq_norm : ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 =
          ∫ z : E1, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (u - volume.translateLp 2 (-e1.symm y₀) u)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u (volume.translateLp 2 (-e1.symm y₀) u),
          Measure.coeFn_translateLp (mu := volume) (-e1.symm y₀) u] with z hsub htr
        rw [hsub, Pi.sub_apply, htr, Function.comp_apply, ← sub_eq_add_neg]
      rw [heq_norm]
      exact setIntegral_le_integral hdiff_int' (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hcont_norm : Continuous (fun y₀ : ℝ ↦ ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2) := by
      have h1 : Continuous (fun h : E1 ↦ volume.translateLp 2 h u) :=
        Measure.continuous_translateLp (by norm_num) u
      exact (continuous_norm.comp (continuous_const.sub (h1.comp continuous_e1_symm.neg))).pow 2
    have hmono_y : ∫ y₀ in I_y, ∑ k ∈ Finset.Ico 10 N,
          ∫ z in ceFullSet k, ‖u₀ z - u₀ (z - e1.symm y₀)‖ ^ 2 ≤
        ∫ y₀ in I_y, ‖u - volume.translateLp 2 (-e1.symm y₀) u‖ ^ 2 :=
      setIntegral_mono_on (integrable_finsetSum _ fun k _ ↦ hint_y k)
        hcont_norm.continuousOn.integrableOn_Icc hI_meas fun y₀ _ ↦ hpt_y y₀
    rw [hsum_V]
    exact hsum_k.trans ((mul_le_mul_of_nonneg_left hmono_y (by norm_num)).trans hconv_lb)
  have htend_V : Tendsto (fun N : ℕ ↦
      ∫ x in (⋃ k ∈ Finset.Ico 10 N, ceFullSet k), cePot x * ‖u₀ x‖ ^ 2)
      atTop (𝓝 (∫ x : E1, cePot x * ‖u₀ x‖ ^ 2)) := by
    let S : ℕ → Set E1 := fun N ↦ ⋃ k ∈ Finset.Ico 10 N, ceFullSet k
    have hS_meas (N : ℕ) : MeasurableSet (S N) :=
      Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_ceFullSet k
    change Tendsto (fun N : ℕ ↦ ∫ x in S N, cePot x * ‖u₀ x‖ ^ 2)
      atTop (𝓝 (∫ x : E1, cePot x * ‖u₀ x‖ ^ 2))
    simp_rw [← integral_indicator (hS_meas _)]
    refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ ‖u₀ x‖ ^ 2)
      (fun N ↦ (hVu_int.indicator (hS_meas N)).aestronglyMeasurable) hsq_int
      (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ S N
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg ‖u₀ x‖)]
        exact mul_le_of_le_one_left (sq_nonneg _) (cePot_abs_le_one x)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact sq_nonneg _
    · by_cases hex : ∃ k : ℕ, 10 ≤ k ∧ x ∈ ceFullSet k
      · obtain ⟨k, hk, hxk⟩ := hex
        have hev : ∀ᶠ N in atTop, x ∈ S N := by
          filter_upwards [eventually_gt_atTop k] with N hN
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk, hN⟩, hxk⟩
        exact tendsto_const_nhds.congr' (hev.mono fun N hN ↦ (Set.indicator_of_mem hN _).symm)
      · push Not at hex
        have hpot0 : cePot x * ‖u₀ x‖ ^ 2 = 0 := by rw [cePot_eq_zero_of_forall hex, zero_mul]
        have hind0 (N : ℕ) : (S N).indicator (fun w ↦ cePot w * ‖u₀ w‖ ^ 2) x = 0 := by
          by_cases hx : x ∈ S N
          · rw [Set.indicator_of_mem hx, hpot0]
          · rw [Set.indicator_of_notMem hx]
        rw [hpot0]
        exact tendsto_const_nhds.congr fun N ↦ (hind0 N).symm
  rw [re_inner_potentialOp_self cePot_memLp u]
  exact le_of_tendsto htend_V (Eventually.of_forall hpartial)

/-- **Sharpness counterexample for the `limsup` Remark (`main.tex:729-739`, `d = 1`)**:
there exist an even integrable kernel `a` and bounded potential `V` vanishing at infinity in `d = 1`
that satisfy every hypothesis of `Theorem \ref{th_enforces}` with `\eqref{T-1-2bis}` weakened to
`0 < limsup_{R→∞} ⟨V⟩(R) / R^{-γ}` (`α = 2`, `γ = 7/4`), yet `nonlocalOp a V` has NO discrete
eigenvalues in `(μ₁, a_max + V_max]`. -/
theorem remark_limsup_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 1) → ℂ) (V : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable a (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x, a (-x) = starRingEnd ℂ (a x)) ∧
      MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
      VanishesAtInfty V ∧
      muOne a V = aMax a ∧
      0 < aMax a ∧
      0 < vMax V ∧
      vMax V ≤ aMax a ∧
      aMax a = kernelFourierRe a 0 ∧
      (∃ α ϑ c γ : ℝ, 0 < α ∧ 0 < ϑ ∧ 0 < c ∧ 0 < γ ∧ γ < α ∧
        (∀ r : ℝ, 0 < r → r ≤ ϑ →
          aMax a - c * r ^ α ≤ annulusAvg (kernelFourierRe a) r) ∧
        (0 : EReal) < Filter.limsup
          (fun R : ℝ ↦ ((annulusAvg V R / R ^ (-γ) : ℝ) : EReal)) atTop) ∧
      realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V) = ∅ := by
  have hvpos := cePot_vMax_pos_le_one
  have hmu1 : muOne ceKernel cePot = aMax ceKernel := by
    rw [muOne_def, aMax_ceKernel, max_eq_left hvpos.2]
  have hspec_empty : realDiscreteSpectrum (nonlocalOp ceKernel cePot) ∩
      Set.Ioc (muOne ceKernel cePot) (aMax ceKernel + vMax cePot) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro μ ⟨hdisc, hμ⟩
    have hsa : IsSelfAdjoint (nonlocalOp ceKernel cePot) :=
      isSelfAdjoint_nonlocalOp ceKernel_sym cePot
    obtain ⟨u, hu_ker, hu_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.mp (nontrivial_ker_of_mem_realDiscreteSpectrum hsa hdisc))
    have hu_eig : nonlocalOp ceKernel cePot u = (μ : ℂ) • u := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self] at hu_ker
      exact sub_eq_zero.mp hu_ker
    have hqf_eig : (⟪nonlocalOp ceKernel cePot u, u⟫_ℂ).re = μ * ‖u‖ ^ 2 := by
      rw [hu_eig, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        inner_self_eq_norm_sq_to_K]; norm_cast
    have hqf_le : (⟪nonlocalOp ceKernel cePot u, u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
      have h1 := cePot_quadForm_le u
      have h2 : (⟪(1 - convolutionOp ceKernel) u, u⟫_ℂ).re =
          ‖u‖ ^ 2 - (⟪convolutionOp ceKernel u, u⟫_ℂ).re := by
        rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
          inner_self_eq_norm_sq_to_K]; norm_cast
      rw [nonlocalOp_apply, inner_add_left, Complex.add_re]
      linarith
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne0)
    have hμ_le1 : μ ≤ 1 := le_of_mul_le_mul_right (by linarith) hu_pos
    rw [hmu1, aMax_ceKernel] at hμ
    linarith [hμ.1]
  refine ⟨ceKernel, cePot, integrable_ceKernel, ceKernel_sym, cePot_memLp, cePot_vanishesAtInfty,
    hmu1, by rw [aMax_ceKernel]; norm_num, hvpos.1, by rw [aMax_ceKernel]; exact hvpos.2,
    by rw [aMax_ceKernel, kernelFourierRe_ceKernel_zero], ?_, hspec_empty⟩
  refine ⟨2, 1, 2, 7 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun r hr _hr1 ↦ ceKernel_annulusAvg_ge hr, cePot_limsup_pos⟩

end LimsupCounterexample

end Papers.arxiv_2311_08906
