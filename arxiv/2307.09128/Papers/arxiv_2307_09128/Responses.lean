module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2307_09128.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity, Functional Response Properties, and Holling II / Ivlev Instantiations

This module develops the analytical consequences of `FunctionalResponseHyp` and `PerCapitaHyp`,
proves Fréchet differentiability and `ContDiffAt` regularity of `hpField` and `hpFieldParam`,
and verifies that both `hollingII` and `ivlev` satisfy all standing hypotheses (I)-(IV) and
(a)-(d) of `arXiv:2307.09128` Sections 2-3.

## Main declarations

- `Papers.«arxiv-2307.09128».hasFDerivAt_hpField`, `contDiffAt_hpField`, `contDiffAt_hpFieldParam`
- `Papers.«arxiv-2307.09128».FunctionalResponseHyp.strictMonoOn`, `existsUnique_root`,
  `deriv_perCapita_neg_of_pos`, `tendsto_perCapita_atTop`
- `Papers.«arxiv-2307.09128».PerCapitaHyp.deriv_eq`, `PerCapitaHyp.second_deriv_eq`
- `Papers.«arxiv-2307.09128».functionalResponseHyp_hollingII`, `perCapitaHyp_hollingII`
- `Papers.«arxiv-2307.09128».functionalResponseHyp_ivlev`, `perCapitaHyp_ivlev`

## Source correspondence

- `Arxiv_submission.tex` (`\label{MathM}`, lines 92-102,
  128-133, 204-208).

## Formalization notes

None (additionally proves that (a), (b) on `(0, \infty)`, and (d) follow from (I)-(IV)).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2307_09128

/-! ### 1. Fréchet Differentiability and Smoothness of `hpField` -/

/-- Fréchet derivative of `hpField` at `p` given derivatives `HasDerivAt f₁ f₁' (p 0)` and
`HasDerivAt f₂ f₂' (p 1)`. -/
theorem hasFDerivAt_hpField {f₁ f₂ : ℝ → ℝ} {f₁' f₂' d₁ d₂ : ℝ} {p : Fin 3 → ℝ}
    (hf₁ : HasDerivAt f₁ f₁' (p 0)) (hf₂ : HasDerivAt f₂ f₂' (p 1)) :
    HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobianWith f₁ f₂ f₁' f₂' d₁ d₂ p).mulVecLin) p := by
  have hp0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hf1c := hf₁.comp_hasFDerivAt p hp0
  have hf2c := hf₂.comp_hasFDerivAt p hp1
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 - q 0 ^ 2 - f₁ (q 0) * q 1)
      (((1 - 2 * p 0 - p 1 * f₁') • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) +
        ((-f₁ (p 0)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3))) p := by
    have hsq : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 ^ 2)
        ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) p :=
      ((hp0.fun_mul hp0).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [sq]))
        |>.congr_fderiv (by ext v; simp; ring)
    refine ((hp0.fun_sub hsq).fun_sub (hf1c.fun_mul hp1)).congr_fderiv ?_
    ext v
    simp
    ring
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f₁ (q 0) * q 1 - d₁ * q 1 - f₂ (q 1) * q 2)
      (((p 1 * f₁') • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) +
        ((f₁ (p 0) - d₁ - p 2 * f₂') • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) +
        ((-f₂ (p 1)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3))) p := by
    have hd1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ d₁ * q 1)
        (d₁ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) p :=
      hp1.const_mul d₁
    refine (((hf1c.fun_mul hp1).fun_sub hd1).fun_sub (hf2c.fun_mul hp2)).congr_fderiv ?_
    ext v
    simp
    ring
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f₂ (q 1) * q 2 - d₂ * q 2)
      (((p 2 * f₂') • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) +
        ((f₂ (p 1) - d₂) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3))) p := by
    have hd2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ d₂ * q 2)
        (d₂ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) p :=
      hp2.const_mul d₂
    refine ((hf2c.fun_mul hp2).fun_sub hd2).congr_fderiv ?_
    ext v
    simp
    ring
  have hfun : hpField f₁ f₂ d₁ d₂ = fun q ↦
      ![q 0 - q 0 ^ 2 - f₁ (q 0) * q 1,
        f₁ (q 0) * q 1 - d₁ * q 1 - f₂ (q 1) * q 2,
        f₂ (q 1) * q 2 - d₂ * q 2] :=
    funext (hpField_def f₁ f₂ d₁ d₂)
  rw [hfun]
  have hpi : HasFDerivAt (fun q : Fin 3 → ℝ ↦
      ![q 0 - q 0 ^ 2 - f₁ (q 0) * q 1,
        f₁ (q 0) * q 1 - d₁ * q 1 - f₂ (q 1) * q 2,
        f₂ (q 1) * q 2 - d₂ * q 2])
      (ContinuousLinearMap.pi (fun i : Fin 3 ↦ match i with
        | 0 => ((1 - 2 * p 0 - p 1 * f₁') • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) +
            ((-f₁ (p 0)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3))
        | 1 => ((p 1 * f₁') • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) +
            ((f₁ (p 0) - d₁ - p 2 * f₂') • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) +
            ((-f₂ (p 1)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3))
        | 2 => ((p 2 * f₂') • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) +
            ((f₂ (p 1) - d₂) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)))) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hpJacobianWith_apply, mul_comm]

/-- Fréchet derivative of `hpField` using canonical `hpJacobian` when `f₁` and `f₂` are
differentiable at `p 0` and `p 1`. -/
theorem hasFDerivAt_hpField_of_differentiableAt {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {p : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (p 0)) (hf₂ : DifferentiableAt ℝ f₂ (p 1)) :
    HasFDerivAt (hpField f₁ f₂ d₁ d₂)
      (LinearMap.toContinuousLinearMap (hpJacobian f₁ f₂ d₁ d₂ p).mulVecLin) p := by
  rw [hpJacobian_def]
  exact hasFDerivAt_hpField (d₁ := d₁) (d₂ := d₂) hf₁.hasDerivAt hf₂.hasDerivAt

/-- `ContDiffAt` regularity of `hpField` from `ContDiffAt` regularity of `f₁` and `f₂`. -/
theorem contDiffAt_hpField {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {n : WithTop ℕ∞} {p : Fin 3 → ℝ}
    (hf₁ : ContDiffAt ℝ n f₁ (p 0)) (hf₂ : ContDiffAt ℝ n f₂ (p 1)) :
    ContDiffAt ℝ n (hpField f₁ f₂ d₁ d₂) p := by
  have hfun : hpField f₁ f₂ d₁ d₂ = fun q ↦
      ![q 0 - q 0 ^ 2 - f₁ (q 0) * q 1,
        f₁ (q 0) * q 1 - d₁ * q 1 - f₂ (q 1) * q 2,
        f₂ (q 1) * q 2 - d₂ * q 2] :=
    funext (hpField_def f₁ f₂ d₁ d₂)
  rw [hfun, contDiffAt_pi]
  intro i
  have hp0 : ContDiffAt ℝ n (fun q : Fin 3 → ℝ ↦ q 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ n (fun q : Fin 3 → ℝ ↦ q 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ n (fun q : Fin 3 → ℝ ↦ q 2) p :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hc1 := hf₁.comp p hp0
  have hc2 := hf₂.comp p hp1
  fin_cases i
  · exact (hp0.sub (hp0.pow 2)).sub (hc1.mul hp1)
  · exact ((hc1.mul hp1).sub ((contDiffAt_const (c := d₁)).mul hp1)).sub (hc2.mul hp2)
  · exact (hc2.mul hp2).sub ((contDiffAt_const (c := d₂)).mul hp2)

/-- `ContDiffAt` regularity of `hpFieldParam` at `(d₂, p)` from `ContDiffAt` of `f₁`, `f₂`. -/
theorem contDiffAt_hpFieldParam {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} {n : WithTop ℕ∞} {p : Fin 3 → ℝ}
    (hf₁ : ContDiffAt ℝ n f₁ (p 0)) (hf₂ : ContDiffAt ℝ n f₂ (p 1)) :
    ContDiffAt ℝ n (hpFieldParam f₁ f₂ d₁) (d₂, p) := by
  have hfunp : hpFieldParam f₁ f₂ d₁ = fun q ↦ hpField f₁ f₂ d₁ q.1 q.2 :=
    funext (hpFieldParam_def f₁ f₂ d₁)
  have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ hpField f₁ f₂ d₁ q.1 q.2) = fun q ↦
      ![q.2 0 - q.2 0 ^ 2 - f₁ (q.2 0) * q.2 1,
        f₁ (q.2 0) * q.2 1 - d₁ * q.2 1 - f₂ (q.2 1) * q.2 2,
        f₂ (q.2 1) * q.2 2 - q.1 * q.2 2] :=
    funext fun q ↦ hpField_def f₁ f₂ d₁ q.1 q.2
  rw [hfunp, hfun, contDiffAt_pi]
  intro i
  have hd : ContDiffAt ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.1) (d₂, p) := contDiffAt_fst
  have hp0 : ContDiffAt ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) (d₂, p) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) :
      (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp (d₂, p) contDiffAt_snd
  have hp1 : ContDiffAt ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) (d₂, p) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) :
      (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp (d₂, p) contDiffAt_snd
  have hp2 : ContDiffAt ℝ n (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) (d₂, p) :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) :
      (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp (d₂, p) contDiffAt_snd
  have hc1 := hf₁.comp (d₂, p) hp0
  have hc2 := hf₂.comp (d₂, p) hp1
  fin_cases i
  · exact (hp0.sub (hp0.pow 2)).sub (hc1.mul hp1)
  · exact ((hc1.mul hp1).sub ((contDiffAt_const (c := d₁)).mul hp1)).sub (hc2.mul hp2)
  · exact (hc2.mul hp2).sub (hd.mul hp2)

/-! ### 2. Consequences of `FunctionalResponseHyp` and `PerCapitaHyp` -/

namespace FunctionalResponseHyp

lemma differentiableAt {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {u : ℝ}
    (hu : 0 ≤ u) : DifferentiableAt ℝ f u :=
  (hf.contDiffAt_two u hu).differentiableAt (by norm_num)

lemma continuousOn {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    ContinuousOn f (Ici 0) :=
  fun _ hu ↦ (hf.differentiableAt hu).continuousAt.continuousWithinAt

lemma deriv_continuousOn {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    ContinuousOn (deriv f) (Ici 0) :=
  fun _ hu ↦ ((hf.contDiffAt_two _ hu).derivWithin (m := 1) (by norm_num)).continuousAt
    |>.continuousWithinAt

lemma deriv_differentiableAt {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {u : ℝ}
    (hu : 0 ≤ u) : DifferentiableAt ℝ (deriv f) u :=
  ((hf.contDiffAt_two u hu).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- Condition (II) implies `f` is strictly increasing on `[0, \infty)`. -/
theorem strictMonoOn {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  exact hf.deriv_pos u hu.le

/-- `f(u) > 0` for all `u > 0`. -/
theorem pos_of_pos {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {u : ℝ}
    (hu : 0 < u) : 0 < f u := by
  rw [← hf.zero_at_zero]
  exact hf.strictMonoOn le_rfl hu.le hu

/-- `f(u) < fInf` for all `u ≥ 0`. -/
theorem lt_asymptote {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {u : ℝ}
    (hu : 0 ≤ u) : f u < fInf := by
  have h1 : f u < f (u + 1) := hf.strictMonoOn hu (mem_Ici.mpr (by linarith)) (by linarith)
  have hle : f (u + 1) ≤ fInf := by
    refine ge_of_tendsto hf.tendsto_atTop ?_
    filter_upwards [eventually_ge_atTop (u + 1)] with v hv
    exact hf.strictMonoOn.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hv
  exact h1.trans_le hle

/-- In particular, `0 < fInf` (and `f 1 < fInf`). -/
theorem asymptote_pos {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    0 < fInf := by
  simpa only [hf.zero_at_zero] using hf.lt_asymptote (u := 0) le_rfl

/-- Condition (IV) implies `f'` is strictly decreasing on `[0, \infty)`. -/
theorem deriv_strictAntiOn {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    StrictAntiOn (deriv f) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hf.deriv_continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  exact hf.second_deriv_neg u hu.le

/-- By concavity, `u * f'(u) < f(u)` for every `u > 0`. -/
theorem mul_deriv_lt {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {u : ℝ}
    (hu : 0 < u) : u * deriv f u < f u := by
  have hcont : ContinuousOn f (Icc 0 u) := hf.continuousOn.mono Icc_subset_Ici_self
  have hdiff : DifferentiableOn ℝ f (Ioo 0 u) :=
    fun t ht ↦ (hf.differentiableAt ht.1.le).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hu hcont hdiff
  have hc_lt : deriv f u < deriv f c := hf.deriv_strictAntiOn hc.1.le hu.le hc.2
  rw [hf.zero_at_zero, sub_zero, sub_zero, eq_div_iff hu.ne'] at hmv
  nlinarith

/-- Condition (a) (`perCapita f 0 > 0`) follows from (II). -/
theorem perCapita_zero_pos {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    0 < perCapita f 0 := by
  simpa only [perCapita_zero] using hf.deriv_pos 0 le_rfl

/-- Condition (b) on `(0, \infty)` (`deriv (perCapita f) u < 0` for `u > 0`) follows from
(I)-(IV). -/
theorem deriv_perCapita_neg_of_pos {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf)
    {u : ℝ} (hu : 0 < u) : deriv (perCapita f) u < 0 := by
  have hev : perCapita f =ᶠ[𝓝 u] fun t ↦ f t / t :=
    eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ perCapita_of_ne_zero f ht.ne'
  have hdiv : HasDerivAt (fun t ↦ f t / t) ((deriv f u * u - f u * 1) / u ^ 2) u :=
    (hf.differentiableAt hu.le).hasDerivAt.fun_div (hasDerivAt_id u) hu.ne'
  rw [hev.deriv_eq, hdiv.deriv]
  have hnum : deriv f u * u - f u * 1 < 0 := by linarith [hf.mul_deriv_lt hu]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hu)

/-- Condition (d) (`perCapita f u → 0` as `u → \infty`) follows from (III). -/
theorem tendsto_perCapita_atTop {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) :
    Tendsto (perCapita f) atTop (𝓝 0) := by
  have hev : (fun u ↦ f u / u) =ᶠ[atTop] perCapita f := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (perCapita_of_ne_zero f hu.ne').symm
  refine Tendsto.congr' hev ?_
  simpa only [div_zero, id_eq] using hf.tendsto_atTop.div_atTop tendsto_id

/-- Existence and uniqueness of `f⁻¹(d)` on `(0, \infty)` when `0 < d < fInf`. -/
theorem existsUnique_root {f : ℝ → ℝ} {fInf : ℝ} (hf : FunctionalResponseHyp f fInf) {d : ℝ}
    (hd0 : 0 < d) (hdInf : d < fInf) : ∃! u : ℝ, 0 < u ∧ f u = d := by
  have hlim : ∃ B > (0 : ℝ), d < f B := by
    have hev := (hf.tendsto_atTop.eventually (Ioi_mem_nhds hdInf)).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨B, hBd, hB0⟩ := hev.exists
    exact ⟨B, hB0, hBd⟩
  obtain ⟨B, hB0, hBd⟩ := hlim
  have hcont : ContinuousOn f (Icc 0 B) := hf.continuousOn.mono Icc_subset_Ici_self
  have hmem : d ∈ Icc (f 0) (f B) := ⟨by rw [hf.zero_at_zero]; exact hd0.le, hBd.le⟩
  obtain ⟨u, huIcc, hfu⟩ := intermediate_value_Icc hB0.le hcont hmem
  have hu_pos : 0 < u := lt_of_le_of_ne huIcc.1 fun h0 ↦ by
    rw [← h0, hf.zero_at_zero] at hfu; linarith
  refine ⟨u, ⟨hu_pos, hfu⟩, fun v ⟨hv_pos, hfv⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hf.strictMonoOn hv_pos.le hu_pos.le hlt; linarith
  · have := hf.strictMonoOn hu_pos.le hv_pos.le hgt; linarith

end FunctionalResponseHyp

namespace PerCapitaHyp

lemma differentiableAt {f : ℝ → ℝ} (hf : PerCapitaHyp f) {u : ℝ} (hu : 0 ≤ u) :
    DifferentiableAt ℝ (perCapita f) u :=
  (hf.contDiffAt_two u hu).differentiableAt (by norm_num)

lemma continuousOn {f : ℝ → ℝ} (hf : PerCapitaHyp f) : ContinuousOn (perCapita f) (Ici 0) :=
  fun _ hu ↦ (hf.differentiableAt hu).continuousAt.continuousWithinAt

lemma deriv_continuousOn {f : ℝ → ℝ} (hf : PerCapitaHyp f) :
    ContinuousOn (deriv (perCapita f)) (Ici 0) :=
  fun _ hu ↦ ((hf.contDiffAt_two _ hu).derivWithin (m := 1) (by norm_num)).continuousAt
    |>.continuousWithinAt

lemma strictAntiOn {f : ℝ → ℝ} (hf : PerCapitaHyp f) : StrictAntiOn (perCapita f) (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hf.continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht; exact hf.deriv_neg t ht.le

lemma pos_of_nonneg {f : ℝ → ℝ} (hf : PerCapitaHyp f) {u : ℝ} (hu : 0 ≤ u) :
    0 < perCapita f u := by
  have hanti := hf.strictAntiOn
  have hlt : perCapita f (u + 1) < perCapita f u :=
    hanti hu (mem_Ici.mpr (by linarith)) (by linarith)
  have hge : 0 ≤ perCapita f (u + 1) := by
    refine le_of_tendsto_of_tendsto hf.tendsto_atTop tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (u + 1)] with v hv
    exact hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hv
  linarith

lemma deriv_strictMonoOn {f : ℝ → ℝ} (hf : PerCapitaHyp f) :
    StrictMonoOn (deriv (perCapita f)) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.deriv_continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht; exact hf.second_deriv_pos t ht.le

/-- Derivative relation `f'(u) = f̃(u) + u * f̃'(u)` for `u ≥ 0`. -/
theorem deriv_eq {f : ℝ → ℝ} (hf0 : f 0 = 0) (hp : PerCapitaHyp f) {u : ℝ} (hu : 0 ≤ u) :
    deriv f u = perCapita f u + u * deriv (perCapita f) u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hev : f =ᶠ[𝓝 u] fun t ↦ t * perCapita f t :=
      eventually_of_mem (Ioi_mem_nhds hu_pos) fun t _ ↦ (mul_perCapita_eq f hf0 t).symm
    have hmul : HasDerivAt (fun t ↦ t * perCapita f t)
        (1 * perCapita f u + u * deriv (perCapita f) u) u :=
      (hasDerivAt_id u).fun_mul (hp.differentiableAt hu).hasDerivAt
    rw [hev.deriv_eq, hmul.deriv, one_mul]

/-- Second derivative relation `f''(u) = 2 * f̃'(u) + u * f̃''(u)` for `u > 0`. -/
theorem second_deriv_eq {f : ℝ → ℝ} (hf0 : f 0 = 0) (hp : PerCapitaHyp f) {u : ℝ}
    (hu : 0 < u) :
    deriv (deriv f) u =
      2 * deriv (perCapita f) u + u * deriv (deriv (perCapita f)) u := by
  have hev : deriv f =ᶠ[𝓝 u] fun t ↦ perCapita f t + t * deriv (perCapita f) t :=
    eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦ deriv_eq hf0 hp ht.le
  have h1 := (hp.differentiableAt hu.le).hasDerivAt
  have h2 := ((hp.contDiffAt_two u hu.le).derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num) |>.hasDerivAt
  have hsum : HasDerivAt (fun t ↦ perCapita f t + t * deriv (perCapita f) t)
      (deriv (perCapita f) u + (1 * deriv (perCapita f) u + u * deriv (deriv (perCapita f)) u))
      u :=
    h1.fun_add ((hasDerivAt_id u).fun_mul h2)
  rw [hev.deriv_eq, hsum.deriv]
  ring

end PerCapitaHyp

/-! ### 3. Holling Type II Verification -/

private lemma hollingII_contDiffAt {a b : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    ContDiffAt ℝ ⊤ (hollingII a b) u := by
  have hden : 1 + b * u ≠ 0 := by nlinarith
  have hfun : hollingII a b = fun t ↦ a * t / (1 + b * t) := funext (hollingII_def a b)
  rw [hfun]
  exact ((contDiffAt_const (c := a)).mul contDiffAt_id).div
    ((contDiffAt_const (c := (1 : ℝ))).add ((contDiffAt_const (c := b)).mul contDiffAt_id))
    hden

lemma deriv_hollingII {a b : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    deriv (hollingII a b) u = a / (1 + b * u) ^ 2 := by
  have hden : 1 + b * u ≠ 0 := by nlinarith
  have hfun : hollingII a b = fun t ↦ a * t / (1 + b * t) := funext (hollingII_def a b)
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ a * t / (1 + b * t))
      ((a * (1 + b * u) - a * u * b) / (1 + b * u) ^ 2) u := by
    have hnum := (hasDerivAt_id u).const_mul a
    have hbot := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul b)
    simpa [mul_one] using hnum.fun_div hbot hden
  rw [hd.deriv]
  ring

lemma second_deriv_hollingII_nonneg {a b : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    deriv (deriv (hollingII a b)) u = -2 * a * b / (1 + b * u) ^ 3 := by
  have hmem : Ioi (-1 / b) ∈ 𝓝 u := Ioi_mem_nhds (by rw [neg_div]; linarith [div_pos one_pos hb])
  have hev : deriv (hollingII a b) =ᶠ[𝓝 u] fun t ↦ a / (1 + b * t) ^ 2 := by
    refine eventually_of_mem hmem fun t ht ↦ ?_
    have hden : 1 + b * t ≠ 0 := by
      have hgt := (div_lt_iff₀' hb).mp (show -1 / b < t from ht)
      linarith
    have hfun : hollingII a b = fun s ↦ a * s / (1 + b * s) := funext (hollingII_def a b)
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ a * s / (1 + b * s))
        ((a * (1 + b * t) - a * t * b) / (1 + b * t) ^ 2) t :=
      (((hasDerivAt_id t).const_mul a).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul b)) hden).congr_deriv
        (by simp [id_eq])
    rw [hd.deriv]; ring
  have hden : 1 + b * u ≠ 0 := by nlinarith
  have hd : HasDerivAt (fun t ↦ a / (1 + b * t) ^ 2)
      (-(a * (2 * (1 + b * u) * b)) / ((1 + b * u) ^ 2) ^ 2) u := by
    have hbot : HasDerivAt (fun t ↦ (1 + b * t) ^ 2) (2 * (1 + b * u) * b) u := by
      have hlin := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul b)
      exact (hlin.fun_pow 2).congr_deriv (by simp)
    exact ((hasDerivAt_const u a).fun_div hbot (pow_ne_zero 2 hden)).congr_deriv (by simp)
  rw [hev.deriv_eq, hd.deriv]
  field_simp [hden]

/-- Holling type II satisfies all functional response hypotheses (I)-(IV) with asymptote `a / b`. -/
theorem functionalResponseHyp_hollingII {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    FunctionalResponseHyp (hollingII a b) (a / b) where
  contDiffAt_two u hu := (hollingII_contDiffAt hb hu).of_le le_top
  zero_at_zero := hollingII_zero a b
  deriv_pos u hu := by
    rw [deriv_hollingII hb hu]
    exact div_pos ha (pow_pos (by nlinarith) 2)
  tendsto_atTop := by
    have hev : (fun u : ℝ ↦ a / (1 / u + b)) =ᶠ[atTop] hollingII a b := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hden : 1 + b * u ≠ 0 := by nlinarith
      simp only [hollingII_def]
      field_simp [hu.ne', hden]
    refine Tendsto.congr' hev ?_
    have hlim : Tendsto (fun u : ℝ ↦ 1 / u + b) atTop (𝓝 (0 + b)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at hlim
    exact tendsto_const_nhds.div hlim hb.ne'
  second_deriv_neg u hu := by
    rw [second_deriv_hollingII_nonneg hb hu]
    exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (by nlinarith) 3)

lemma perCapita_hollingII {a b : ℝ} (hb : 0 < b) {u : ℝ} (hu : -1 / b < u) :
    perCapita (hollingII a b) u = a / (1 + b * u) := by
  by_cases hu0 : u = 0
  · subst hu0; rw [perCapita_zero, deriv_hollingII hb le_rfl]; simp
  · rw [perCapita_of_ne_zero _ hu0, hollingII_def]
    have hden : 1 + b * u ≠ 0 := by
      have hgt := (div_lt_iff₀' hb).mp hu
      linarith
    field_simp [hu0, hden]

/-- Holling type II satisfies all per-capita hypotheses (a)-(d). -/
theorem perCapitaHyp_hollingII {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PerCapitaHyp (hollingII a b) where
  contDiffAt_two u _ := by
    have hmem : Ioi (-1 / b) ∈ 𝓝 u := Ioi_mem_nhds (by rw [neg_div]; linarith [div_pos one_pos hb])
    have hev : perCapita (hollingII a b) =ᶠ[𝓝 u] fun t ↦ a / (1 + b * t) :=
      eventually_of_mem hmem fun t ht ↦ perCapita_hollingII hb ht
    have hden : 1 + b * u ≠ 0 := by nlinarith
    have hc : ContDiffAt ℝ 2 (fun t ↦ a / (1 + b * t)) u :=
      (contDiffAt_const (c := a)).div
        ((contDiffAt_const (c := (1 : ℝ))).add
          ((contDiffAt_const (c := b)).mul contDiffAt_id)) hden
    exact hc.congr_of_eventuallyEq hev
  zero_pos := by rw [perCapita_zero, deriv_hollingII hb le_rfl]; simpa using ha
  deriv_neg u hu := by
    have hmem : Ioi (-1 / b) ∈ 𝓝 u := Ioi_mem_nhds (by rw [neg_div]; linarith [div_pos one_pos hb])
    have hev : perCapita (hollingII a b) =ᶠ[𝓝 u] fun t ↦ a / (1 + b * t) :=
      eventually_of_mem hmem fun t ht ↦ perCapita_hollingII hb ht
    have hden : 1 + b * u ≠ 0 := by nlinarith
    have hd : HasDerivAt (fun t ↦ a / (1 + b * t)) (-a * b / (1 + b * u) ^ 2) u :=
      ((hasDerivAt_const u a).fun_div
        ((hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul b)) hden).congr_deriv
        (by simp [id_eq])
    rw [hev.deriv_eq, hd.deriv]
    exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (by nlinarith) 2)
  second_deriv_pos u hu := by
    have hmem : Ioi (-1 / b) ∈ 𝓝 u := Ioi_mem_nhds (by rw [neg_div]; linarith [div_pos one_pos hb])
    have hev : deriv (perCapita (hollingII a b)) =ᶠ[𝓝 u] fun t ↦ -a * b / (1 + b * t) ^ 2 := by
      refine eventually_of_mem hmem fun t ht ↦ ?_
      have hev' : perCapita (hollingII a b) =ᶠ[𝓝 t] fun s ↦ a / (1 + b * s) :=
        eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ perCapita_hollingII hb hs
      have hden : 1 + b * t ≠ 0 := by
        have := (div_lt_iff₀' hb).mp (show -1 / b < t from ht)
        linarith
      have hd : HasDerivAt (fun s ↦ a / (1 + b * s)) (-a * b / (1 + b * t) ^ 2) t :=
        ((hasDerivAt_const t a).fun_div
          ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul b)) hden).congr_deriv
          (by simp [id_eq])
      rw [hev'.deriv_eq, hd.deriv]
    have hden : 1 + b * u ≠ 0 := by nlinarith
    have hd2 : HasDerivAt (fun t ↦ -a * b / (1 + b * t) ^ 2)
        (2 * a * b ^ 2 / (1 + b * u) ^ 3) u := by
      have hbot : HasDerivAt (fun t ↦ (1 + b * t) ^ 2) (2 * (1 + b * u) * b) u := by
        have hlin := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul b)
        exact (hlin.fun_pow 2).congr_deriv (by simp)
      exact ((hasDerivAt_const u (-a * b)).fun_div hbot (pow_ne_zero 2 hden)).congr_deriv
        (by simp; field_simp [hden])
    rw [hev.deriv_eq, hd2.deriv]
    exact div_pos (by positivity) (pow_pos (by nlinarith) 3)
  tendsto_atTop := (functionalResponseHyp_hollingII ha hb).tendsto_perCapita_atTop

/-! ### 4. Ivlev Verification -/

lemma deriv_ivlev (a b u : ℝ) : deriv (ivlev a b) u = a * b * Real.exp (-b * u) := by
  have hfun : ivlev a b = fun t ↦ a * (1 - Real.exp (-b * t)) := funext (ivlev_def a b)
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ a * (1 - Real.exp (-b * t)))
      (a * (-(Real.exp (-b * u) * -b))) u := by
    have hexp := (Real.hasDerivAt_exp (-b * u)).comp u ((hasDerivAt_id u).const_mul (-b))
    simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub hexp).const_mul a
  rw [hd.deriv]
  ring

lemma second_deriv_ivlev (a b u : ℝ) :
    deriv (deriv (ivlev a b)) u = -a * b ^ 2 * Real.exp (-b * u) := by
  have hev : deriv (ivlev a b) = fun t ↦ a * b * Real.exp (-b * t) := funext (deriv_ivlev a b)
  rw [hev]
  have hd : HasDerivAt (fun t ↦ a * b * Real.exp (-b * t))
      (a * b * (Real.exp (-b * u) * (-b * 1))) u :=
    ((Real.hasDerivAt_exp (-b * u)).comp u ((hasDerivAt_id u).const_mul (-b))).const_mul (a * b)
  rw [hd.deriv]
  ring

/-- Ivlev functional response satisfies all hypotheses (I)-(IV) with asymptote `a`. -/
theorem functionalResponseHyp_ivlev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    FunctionalResponseHyp (ivlev a b) a where
  contDiffAt_two u _ := by
    have hfun : ivlev a b = fun t ↦ a * (1 - Real.exp (-b * t)) := funext (ivlev_def a b)
    rw [hfun]
    have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ -b * t) := (contDiff_const (c := -b)).mul contDiff_id
    exact ((contDiff_const (c := a)).mul
      ((contDiff_const (c := (1 : ℝ))).sub (Real.contDiff_exp.comp hlin))).contDiffAt.of_le
      le_top
  zero_at_zero := ivlev_zero a b
  deriv_pos u _ := by
    rw [deriv_ivlev]
    exact mul_pos (mul_pos ha hb) (Real.exp_pos _)
  tendsto_atTop := by
    have hfun : ivlev a b = fun u ↦ a * (1 - Real.exp (-b * u)) := funext (ivlev_def a b)
    rw [hfun]
    have hneg : Tendsto (fun u : ℝ ↦ -b * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-b * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using (tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
  second_deriv_neg u _ := by
    rw [second_deriv_ivlev]
    have hpos : 0 < a * b ^ 2 * Real.exp (-b * u) := by positivity
    linarith

private lemma ivlev_integral_eq {a b u : ℝ} (hb : 0 < b) :
    a * b * (∫ s in (0 : ℝ)..1, Real.exp (-b * u * s)) = perCapita (ivlev a b) u := by
  by_cases hu0 : u = 0
  · subst hu0; simp [perCapita_zero, deriv_ivlev]
  · have hbu : -b * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb.ne') hu0
    have hint : (∫ s in (0 : ℝ)..1, Real.exp (-b * u * s)) =
        (Real.exp (-b * u * 1) - Real.exp (-b * u * 0)) / (-b * u) := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ Real.exp (-b * u * t) / (-b * u)) (Real.exp (-b * u * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun t ↦ Real.exp (-b * u * t))
            (Real.exp (-b * u * s) * (-b * u)) s :=
          (Real.hasDerivAt_exp (-b * u * s)).comp s
            (((hasDerivAt_id s).const_mul (-b * u)).congr_deriv (mul_one _))
        exact (h1.div_const (-b * u)).congr_deriv (by field_simp [hbu])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      ring
    rw [hint, perCapita_of_ne_zero _ hu0, ivlev_def]
    simp only [mul_one, mul_zero, Real.exp_zero]
    field_simp [hu0, hb.ne']
    ring

private lemma deriv_ivlev_integral_eq (a b u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * b * ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s))
      (-a * b ^ 2 * ∫ s in (0 : ℝ)..1, s * Real.exp (-b * u * s)) u := by
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun r s ↦ Real.exp (-b * r * s))
    (F' := fun r s ↦ (-b * s) * Real.exp (-b * r * s))
    (bound := fun _ ↦ |b| * Real.exp (|b| * (|u| + 1)))
    (a := 0) (b := 1) (x₀ := u) (s := Metric.ball u 1) (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun r ↦ Continuous.aestronglyMeasurable (by fun_prop))
    ((Continuous.intervalIntegrable (by fun_prop)) 0 1)
    (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun s ↦ (-b * s) * Real.exp (-b * u * s)))
    (ae_of_all _ fun s hs r hr ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hbd : -b * r * s ≤ |b| * (|u| + 1) := by
        have hr' : |r| ≤ |u| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hr
          calc |r| = |(r - u) + u| := by ring_nf
            _ ≤ |r - u| + |u| := abs_add_le _ _
            _ ≤ 1 + |u| := by linarith
            _ = |u| + 1 := add_comm 1 _
        calc -b * r * s ≤ |-b * r * s| := le_abs_self _
          _ = |b| * |r| * |s| := by simp [abs_mul]
          _ ≤ |b| * (|u| + 1) * 1 := by gcongr; rwa [abs_of_nonneg hs0]
          _ = |b| * (|u| + 1) := mul_one _
      calc ‖(-b * s) * Real.exp (-b * r * s)‖
          = |-b * s| * Real.exp (-b * r * s) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |b| * Real.exp (|b| * (|u| + 1)) := by
            have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
            have h1 : |-b * s| ≤ |b| := by
              rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg b) hsabs
            gcongr)
    intervalIntegrable_const
    (ae_of_all _ fun s _ r _ ↦ by
      have hlin : HasDerivAt (fun q : ℝ ↦ -b * q * s) (-b * s) r :=
        (((hasDerivAt_id r).const_mul (-b)).mul_const s).congr_deriv (by ring)
      refine ((Real.hasDerivAt_exp (-b * r * s)).comp r hlin).congr_deriv ?_
      ring)
  refine (hint.2.const_mul (a * b)).congr_deriv ?_
  have hmul : (∫ s in (0 : ℝ)..1, (-b * s) * Real.exp (-b * u * s)) =
      (-b) * ∫ s in (0 : ℝ)..1, s * Real.exp (-b * u * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  rw [hmul]
  ring

private lemma second_deriv_ivlev_integral_eq (a b u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -a * b ^ 2 * ∫ s in (0 : ℝ)..1, s * Real.exp (-b * t * s))
      (a * b ^ 3 * ∫ s in (0 : ℝ)..1, s ^ 2 * Real.exp (-b * u * s)) u := by
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun r s ↦ s * Real.exp (-b * r * s))
    (F' := fun r s ↦ (-b * s ^ 2) * Real.exp (-b * r * s))
    (bound := fun _ ↦ |b| * Real.exp (|b| * (|u| + 1)))
    (a := 0) (b := 1) (x₀ := u) (s := Metric.ball u 1) (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun r ↦ Continuous.aestronglyMeasurable (by fun_prop))
    ((Continuous.intervalIntegrable (by fun_prop)) 0 1)
    (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun s ↦ (-b * s ^ 2) * Real.exp (-b * u * s)))
    (ae_of_all _ fun s hs r hr ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have hbd : -b * r * s ≤ |b| * (|u| + 1) := by
        have hr' : |r| ≤ |u| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hr
          calc |r| = |(r - u) + u| := by ring_nf
            _ ≤ |r - u| + |u| := abs_add_le _ _
            _ ≤ 1 + |u| := by linarith
            _ = |u| + 1 := add_comm 1 _
        calc -b * r * s ≤ |-b * r * s| := le_abs_self _
          _ = |b| * |r| * |s| := by simp [abs_mul]
          _ ≤ |b| * (|u| + 1) * 1 := by gcongr; rwa [abs_of_nonneg hs0]
          _ = |b| * (|u| + 1) := mul_one _
      have hs2 : |s ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [hs0, hs1]
      calc ‖(-b * s ^ 2) * Real.exp (-b * r * s)‖
          = |-b * s ^ 2| * Real.exp (-b * r * s) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |b| * Real.exp (|b| * (|u| + 1)) := by
            have h1 : |-b * s ^ 2| ≤ |b| := by
              rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg b) hs2
            gcongr)
    intervalIntegrable_const
    (ae_of_all _ fun s _ r _ ↦ by
      have hlin : HasDerivAt (fun q : ℝ ↦ -b * q * s) (-b * s) r :=
        (((hasDerivAt_id r).const_mul (-b)).mul_const s).congr_deriv (by ring)
      refine (((Real.hasDerivAt_exp (-b * r * s)).comp r hlin).const_mul s).congr_deriv ?_
      ring)
  refine (hint.2.const_mul (-a * b ^ 2)).congr_deriv ?_
  have hmul : (∫ s in (0 : ℝ)..1, (-b * s ^ 2) * Real.exp (-b * u * s)) =
      (-b) * ∫ s in (0 : ℝ)..1, s ^ 2 * Real.exp (-b * u * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  rw [hmul]
  ring

/-- Ivlev functional response satisfies all per-capita hypotheses (a)-(d). -/
theorem perCapitaHyp_ivlev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PerCapitaHyp (ivlev a b) where
  contDiffAt_two u _ := by
    have heq : perCapita (ivlev a b) =
        fun t ↦ a * b * ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s) :=
      funext fun t ↦ (ivlev_integral_eq hb).symm
    rw [heq]
    have hF : ContDiff ℝ (2 : ℕ∞) (fun q : ℝ × ℝ ↦ Real.exp (-b * q.1 * q.2)) :=
      Real.contDiff_exp.comp (((contDiff_const (c := -b)).mul contDiff_fst).mul contDiff_snd)
    have hint : ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s)) :=
      hF.parametric_intervalIntegral
    exact (((contDiff_const (c := a * b)).mul hint).contDiffAt (x := u)).of_le
      (by norm_num)
  zero_pos := (functionalResponseHyp_ivlev ha hb).perCapita_zero_pos
  deriv_neg u _ := by
    have heq : perCapita (ivlev a b) =
        fun t ↦ a * b * ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s) :=
      funext fun t ↦ (ivlev_integral_eq hb).symm
    rw [heq, (deriv_ivlev_integral_eq a b u).deriv]
    have hpos : 0 < ∫ s in (0 : ℝ)..1, s * Real.exp (-b * u * s) := by
      refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, by norm_num, by positivity⟩
      · exact (continuous_id.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      · intro s hs; exact mul_nonneg hs.1.le (Real.exp_nonneg _)
    have hpos' : 0 < a * b ^ 2 * ∫ s in (0 : ℝ)..1, s * Real.exp (-b * u * s) :=
      mul_pos (mul_pos ha (sq_pos_of_pos hb)) hpos
    linarith
  second_deriv_pos u _ := by
    have heq1 : perCapita (ivlev a b) =
        fun t ↦ a * b * ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s) :=
      funext fun t ↦ (ivlev_integral_eq hb).symm
    have heq2 : deriv (fun t ↦ a * b * ∫ s in (0 : ℝ)..1, Real.exp (-b * t * s)) =
        fun t ↦ -a * b ^ 2 * ∫ s in (0 : ℝ)..1, s * Real.exp (-b * t * s) :=
      funext fun t ↦ (deriv_ivlev_integral_eq a b t).deriv
    rw [heq1, heq2, (second_deriv_ivlev_integral_eq a b u).deriv]
    have hpos : 0 < ∫ s in (0 : ℝ)..1, s ^ 2 * Real.exp (-b * u * s) := by
      refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, by norm_num, by positivity⟩
      · exact ((continuous_id.pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      · intro s hs; exact mul_nonneg (sq_nonneg s) (Real.exp_nonneg _)
    exact mul_pos (mul_pos ha (pow_pos hb 3)) hpos
  tendsto_atTop := (functionalResponseHyp_ivlev ha hb).tendsto_perCapita_atTop

end Papers.arxiv_2307_09128
