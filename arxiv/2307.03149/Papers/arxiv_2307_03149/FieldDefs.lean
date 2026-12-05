module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Papers.arxiv_2307_03149.ForceLaw

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Field Decomposition Carriers and Radiation Estimates in 1+1 Dimensions

Formalizes the scalar field decomposition carriers and elementary `L^p`, calculus, and global
Lipschitz API for Sections 3 and 4 of Frolov, Leigh, and Tahvildar-Zadeh, *Joint evolution of a
Lorentz-covariant massless scalar field and its point-charge source in one space dimension*
(arXiv:2307.03149):

1. **Lebesgue `L^p` and compact-support helpers on `ℝ`**:
   `memLp_of_continuous_hasCompactSupport`, `integrable_of_continuous_hasCompactSupport`,
   `abs_le_lpNorm_top`, `lpNorm_top_le_of_forall_le`, `lpNorm_top_eq_of_attained`,
   `abs_intervalIntegral_le_lpNorm_one`, `hasCompactSupport_deriv`.
2. **Scalar field decomposition carriers**: `freeWave`, `statWave`, `sourceWave`,
   `jointField`, `scaledMassLowerBound`.
3. **Properties of the d'Alembert radiation field `freeWave`**: `freeWave_zero_fst`,
   `partialTime_freeWave`, `partialSpace_freeWave`, `partialTime_freeWave_zero_fst`,
   `contDiff_freeWave`, `contDiff_freeWave_two`, `waveOp11_freeWave`,
   `abs_freeWave_le_lpNorm`, `abs_partialSpace_freeWave_le_lpNorm`,
   `abs_partialTime_freeWave_le_lpNorm`, `exists_lipschitzWith_freeWave`,
   `exists_lipschitzWith_partialSpace_freeWave`.
4. **Properties of `statWave` and `sourceWave`**: `statWave_zero_fst`,
   `statWave_eq_max_of_nonneg`, `statWave_eq_of_abs_le`, `statWave_eq_of_le_abs`,
   `partialTime_statWave_zero_of_ne`, `exists_lipschitzWith_statWave`,
   `sourceWave_zero_fst`, `jointField_zero_fst`, `sourceWave_worldline`.

## Main declarations

* `memLp_of_continuous_hasCompactSupport`, `integrable_of_continuous_hasCompactSupport`,
  `abs_le_lpNorm_top`, `lpNorm_top_le_of_forall_le`, `lpNorm_top_eq_of_attained`,
  `abs_intervalIntegral_le_lpNorm_one`, `hasCompactSupport_deriv`.
* `freeWave`, `statWave`, `sourceWave`, `jointField`, `scaledMassLowerBound`.
* `freeWave_zero_fst`, `partialTime_freeWave`, `partialSpace_freeWave`,
  `partialTime_freeWave_zero_fst`, `contDiff_freeWave`, `contDiff_freeWave_two`,
  `waveOp11_freeWave`, `abs_freeWave_le_lpNorm`,
  `abs_partialSpace_freeWave_le_lpNorm`, `abs_partialTime_freeWave_le_lpNorm`,
  `exists_lipschitzWith_freeWave`, `exists_lipschitzWith_partialSpace_freeWave`.
* `statWave_zero_fst`, `statWave_eq_max_of_nonneg`, `statWave_eq_of_abs_le`,
  `statWave_eq_of_le_abs`, `partialTime_statWave_zero_of_ne`,
  `exists_lipschitzWith_statWave`, `sourceWave_zero_fst`, `jointField_zero_fst`,
  `sourceWave_worldline`.

## Source correspondence

* `FLTZ_joint_evol_final.tex`:
  * Section 3.1.
  * Section 3.2 (`\label{Duhamel}`, Porism following `\label{Global Int}`).
  * Section 4.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal

/-! ### 1. Lebesgue `L^p` and Compact-Support Helpers for Radiation Data -/

section LpHelpers

/-- A continuous compactly supported real function belongs to `L^p(ℝ)` with respect to Lebesgue
measure for every `p : ℝ≥0∞`. -/
theorem memLp_of_continuous_hasCompactSupport {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) (p : ℝ≥0∞) :
    MeasureTheory.MemLp f p MeasureTheory.volume :=
  hf.memLp_of_hasCompactSupport hsupp

/-- A continuous compactly supported real function is Lebesgue integrable on `ℝ`. -/
theorem integrable_of_continuous_hasCompactSupport {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) :
    MeasureTheory.Integrable f MeasureTheory.volume :=
  hf.integrable_of_hasCompactSupport hsupp

/-- Pointwise `L^∞` bound `|f x| ≤ ‖f‖_{L^∞(ℝ)}` for a continuous compactly supported function
`f : ℝ → ℝ`. -/
theorem abs_le_lpNorm_top {f : ℝ → ℝ} (hf : Continuous f) (hsupp : HasCompactSupport f)
    (x : ℝ) : |f x| ≤ MeasureTheory.lpNorm f ∞ MeasureTheory.volume := by
  by_contra! hlt
  have hmem : MemLp f ∞ volume := memLp_of_continuous_hasCompactSupport hf hsupp ∞
  have hae : ∀ᵐ y ∂volume, |f y| ≤ lpNorm f ∞ volume := by
    filter_upwards [ae_le_lpNorm_exponent_top hmem] with y hy
    simpa only [Real.norm_eq_abs] using hy
  have hpos : 0 < volume {y : ℝ | lpNorm f ∞ volume < |f y|} :=
    (isOpen_lt continuous_const hf.abs).measure_pos volume ⟨x, hlt⟩
  have hzero : volume {y : ℝ | lpNorm f ∞ volume < |f y|} = 0 := by
    simpa only [ae_iff, not_le] using hae
  exact hpos.ne' hzero

/-- Upper bound `‖f‖_{L^∞(ℝ)} ≤ C` for a continuous compactly supported function `f : ℝ → ℝ`
bounded pointwise in absolute value by `C ≥ 0`. -/
theorem lpNorm_top_le_of_forall_le {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : ℝ, |f x| ≤ C) :
    MeasureTheory.lpNorm f ∞ MeasureTheory.volume ≤ C := by
  have hmem : MemLp f ∞ volume := memLp_of_continuous_hasCompactSupport hf hsupp ∞
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_lpNorm hmem,
    eLpNorm_exponent_top hmem.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using h x)

/-- Exact evaluation `‖f‖_{L^∞(ℝ)} = C` when a continuous compactly supported function `f : ℝ → ℝ`
is bounded pointwise by `C` and attains `|f x₀| = C` at some point `x₀ : ℝ`. -/
theorem lpNorm_top_eq_of_attained {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) {x₀ C : ℝ} (h : ∀ x : ℝ, |f x| ≤ C) (hx₀ : |f x₀| = C) :
    MeasureTheory.lpNorm f ∞ MeasureTheory.volume = C :=
  le_antisymm (lpNorm_top_le_of_forall_le hf hsupp (hx₀ ▸ abs_nonneg (f x₀)) h)
    (hx₀ ▸ abs_le_lpNorm_top hf hsupp x₀)

/-- Every oriented interval integral of a continuous compactly supported function `f : ℝ → ℝ` is
bounded in absolute value by `‖f‖_{L^1(ℝ)}`. -/
theorem abs_intervalIntegral_le_lpNorm_one {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : HasCompactSupport f) (a b : ℝ) :
    |∫ s in a..b, f s| ≤ MeasureTheory.lpNorm f 1 MeasureTheory.volume := by
  have hint : Integrable f volume := integrable_of_continuous_hasCompactSupport hf hsupp
  rw [lpNorm_one_eq_integral_norm hint.aestronglyMeasurable, ← Real.norm_eq_abs,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  exact (norm_integral_le_integral_norm f).trans
    (setIntegral_le_integral hint.norm (.of_forall fun _ ↦ norm_nonneg _))

/-- If `f : ℝ → ℝ` has compact support, then its derivative `deriv f` also has compact support. -/
theorem hasCompactSupport_deriv {f : ℝ → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (deriv f) :=
  hsupp.deriv

end LpHelpers

/-! ### 2. Scalar Field Decomposition Carriers -/

section Carriers

/-- The freely evolving d'Alembert radiation scalar field
`V(x⁰, x¹) = (1 / 2) (V₀(x¹ + x⁰) + V₀(x¹ - x⁰)) + (1 / 2) ∫_{x¹ - x⁰}^{x¹ + x⁰} V₁(s) ds`. -/
noncomputable def freeWave (V₀ V₁ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
    (1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s

/-- Definitional unfolding of `freeWave`. -/
theorem freeWave_def (V₀ V₁ : ℝ → ℝ) (x : ℝ × ℝ) :
    freeWave V₀ V₁ x =
      (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
        (1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s := by rfl

/-- The freely evolving stationary-source scalar field
`U_stat(x⁰, x¹) = -(a / 4) (|x¹ + x⁰| + |x¹ - x⁰|)`. -/
def statWave (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  -(a / 4) * (|x.2 + x.1| + |x.2 - x.1|)

/-- Definitional unfolding of `statWave`. -/
theorem statWave_def (a : ℝ) (x : ℝ × ℝ) :
    statWave a x = -(a / 4) * (|x.2 + x.1| + |x.2 - x.1|) := by rfl

/-- The retarded Duhamel point-source scalar field `W_source(x⁰, x¹)` generated by a coordinate
trajectory `Q : ℝ → ℝ`. -/
noncomputable def sourceWave (a : ℝ) (Q : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x.1,
    (a / 2) * Real.sqrt (1 - deriv Q t ^ 2) *
      (Set.Icc (x.2 - (x.1 - t)) (x.2 + (x.1 - t))).indicator (fun _ ↦ (1 : ℝ)) (Q t)

/-- Definitional unfolding of `sourceWave`. -/
theorem sourceWave_def (a : ℝ) (Q : ℝ → ℝ) (x : ℝ × ℝ) :
    sourceWave a Q x =
      ∫ t in (0 : ℝ)..x.1,
        (a / 2) * Real.sqrt (1 - deriv Q t ^ 2) *
          (Set.Icc (x.2 - (x.1 - t)) (x.2 + (x.1 - t))).indicator (fun _ ↦ (1 : ℝ)) (Q t) := by
  rfl

/-- The decomposed joint scalar field `U = V + U_stat + W_source` on `ℝ × ℝ`. -/
noncomputable def jointField (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  freeWave V₀ V₁ x + statWave a x + sourceWave a Q x

/-- Definitional unfolding of `jointField`. -/
theorem jointField_def (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (x : ℝ × ℝ) :
    jointField a V₀ V₁ Q x = freeWave V₀ V₁ x + statWave a x + sourceWave a Q x := by rfl

/-- The lower-bound constant
`m_V = m_bare - |a| (‖V₀‖_{L^∞(ℝ)} + (1 / 2) ‖V₁‖_{L^1(ℝ)})` for the dynamical mass along a
causal trajectory. -/
noncomputable def scaledMassLowerBound (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) : ℝ :=
  m_bare - |a| * (MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
    (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume)

/-- Definitional unfolding of `scaledMassLowerBound`. -/
theorem scaledMassLowerBound_def (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) :
    scaledMassLowerBound m_bare a V₀ V₁ =
      m_bare - |a| * (MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume) := by rfl

end Carriers

/-! ### 3. Calculus, Wave Equation, and Global Lipschitz Estimates for `freeWave` -/

section FreeWave

@[simp, grind =]
theorem freeWave_zero_fst (V₀ V₁ : ℝ → ℝ) (y : ℝ) : freeWave V₀ V₁ (0, y) = V₀ y := by
  rw [freeWave_def]
  simp only [add_zero, sub_zero, intervalIntegral.integral_same, mul_zero]
  ring

private lemma freeWave_eq_primitive {V₀ V₁ : ℝ → ℝ} (hV₁ : Continuous V₁) (x : ℝ × ℝ) :
    freeWave V₀ V₁ x =
      (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
        (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
    (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
  rw [freeWave_def]
  linarith

private lemma hasDerivAt_time_add {g : ℝ → ℝ} {g' : ℝ} (x : ℝ × ℝ)
    (hg : HasDerivAt g g' (x.2 + x.1)) : HasDerivAt (fun t ↦ g (x.2 + t)) (g' * 1) x.1 := by
  change HasDerivAt (g ∘ fun t ↦ x.2 + t) _ _
  exact HasDerivAt.comp x.1 hg ((hasDerivAt_id x.1).const_add x.2)

private lemma hasDerivAt_time_sub {g : ℝ → ℝ} {g' : ℝ} (x : ℝ × ℝ)
    (hg : HasDerivAt g g' (x.2 - x.1)) : HasDerivAt (fun t ↦ g (x.2 - t)) (g' * (-1)) x.1 := by
  change HasDerivAt (g ∘ fun t ↦ x.2 - t) _ _
  exact HasDerivAt.comp x.1 hg ((hasDerivAt_id x.1).const_sub x.2)

private lemma hasDerivAt_space_add {g : ℝ → ℝ} {g' : ℝ} (x : ℝ × ℝ)
    (hg : HasDerivAt g g' (x.2 + x.1)) : HasDerivAt (fun y ↦ g (y + x.1)) (g' * 1) x.2 := by
  change HasDerivAt (g ∘ fun y ↦ y + x.1) _ _
  exact HasDerivAt.comp x.2 hg ((hasDerivAt_id x.2).add_const x.1)

private lemma hasDerivAt_space_sub {g : ℝ → ℝ} {g' : ℝ} (x : ℝ × ℝ)
    (hg : HasDerivAt g g' (x.2 - x.1)) : HasDerivAt (fun y ↦ g (y - x.1)) (g' * 1) x.2 := by
  change HasDerivAt (g ∘ fun y ↦ y - x.1) _ _
  exact HasDerivAt.comp x.2 hg ((hasDerivAt_id x.2).sub_const x.1)

/-- Exact coordinate-time partial derivative `∂₀ V(x)` of `freeWave` for differentiable `V₀`
and continuous `V₁`. -/
theorem partialTime_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : Differentiable ℝ V₀) (hV₁ : Continuous V₁)
    (x : ℝ × ℝ) :
    partialTime (freeWave V₀ V₁) x =
      (1 / 2) * (deriv V₀ (x.2 + x.1) - deriv V₀ (x.2 - x.1) +
        V₁ (x.2 + x.1) + V₁ (x.2 - x.1)) := by
  rw [partialTime_def, funext fun t ↦ freeWave_eq_primitive hV₁ (t, x.2)]
  have hd := (((hasDerivAt_time_add x (hV₀ (x.2 + x.1)).hasDerivAt).fun_add
      (hasDerivAt_time_sub x (hV₀ (x.2 - x.1)).hasDerivAt)).const_mul (1 / 2)).fun_add
    (((hasDerivAt_time_add x (hV₁.integral_hasStrictDerivAt 0 (x.2 + x.1)).hasDerivAt).fun_sub
      (hasDerivAt_time_sub x (hV₁.integral_hasStrictDerivAt 0 (x.2 - x.1)).hasDerivAt)).const_mul
      (1 / 2))
  rw [hd.deriv]
  ring

/-- Exact spatial partial derivative `∂₁ V(x)` of `freeWave` for differentiable `V₀` and
continuous `V₁`. -/
theorem partialSpace_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : Differentiable ℝ V₀) (hV₁ : Continuous V₁)
    (x : ℝ × ℝ) :
    partialSpace (freeWave V₀ V₁) x =
      (1 / 2) * (deriv V₀ (x.2 + x.1) + deriv V₀ (x.2 - x.1) +
        V₁ (x.2 + x.1) - V₁ (x.2 - x.1)) := by
  rw [partialSpace_def, funext fun y ↦ freeWave_eq_primitive hV₁ (x.1, y)]
  have hd := (((hasDerivAt_space_add x (hV₀ (x.2 + x.1)).hasDerivAt).fun_add
      (hasDerivAt_space_sub x (hV₀ (x.2 - x.1)).hasDerivAt)).const_mul (1 / 2)).fun_add
    (((hasDerivAt_space_add x (hV₁.integral_hasStrictDerivAt 0 (x.2 + x.1)).hasDerivAt).fun_sub
      (hasDerivAt_space_sub x (hV₁.integral_hasStrictDerivAt 0 (x.2 - x.1)).hasDerivAt)).const_mul
      (1 / 2))
  rw [hd.deriv]
  ring

/-- Initial coordinate-time velocity `∂₀ V(0, y) = V₁(y)` of `freeWave`. -/
theorem partialTime_freeWave_zero_fst {V₀ V₁ : ℝ → ℝ} (hV₀ : Differentiable ℝ V₀)
    (hV₁ : Continuous V₁) (y : ℝ) :
    partialTime (freeWave V₀ V₁) (0, y) = V₁ y := by
  rw [partialTime_freeWave hV₀ hV₁ (0, y)]
  simp only [add_zero, sub_zero]
  ring

private lemma contDiff_succ_primitive {n : ℕ∞} {V₁ : ℝ → ℝ} (hV₁ : ContDiff ℝ n V₁) :
    ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun w : ℝ ↦ ∫ s in (0 : ℝ)..w, V₁ s) (V₁ u) u :=
    fun u ↦ (hV₁.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hderiv u).differentiableAt, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
  rwa [funext fun u ↦ (hderiv u).deriv]

/-- If `V₀` and `V₁` are `C^n` on `ℝ` (`n : ℕ∞`), then `freeWave V₀ V₁` is `C^n` on
`ℝ × ℝ`. -/
theorem contDiff_freeWave {n : ℕ∞} {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ n V₀)
    (hV₁ : ContDiff ℝ n V₁) : ContDiff ℝ n (freeWave V₀ V₁) := by
  have hF : ContDiff ℝ n (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
    (contDiff_succ_primitive hV₁).of_le le_self_add
  rw [funext (freeWave_eq_primitive hV₁.continuous)]
  have hp : ContDiff ℝ n (fun x : ℝ × ℝ ↦ x.2 + x.1) := contDiff_snd.add contDiff_fst
  have hm : ContDiff ℝ n (fun x : ℝ × ℝ ↦ x.2 - x.1) := contDiff_snd.sub contDiff_fst
  exact (contDiff_const.mul ((hV₀.comp hp).add (hV₀.comp hm))).add
    (contDiff_const.mul ((hF.comp hp).sub (hF.comp hm)))

/-- If `V₀` is `C^2` and `V₁` is `C^1` on `ℝ`, then `freeWave V₀ V₁` is `C^2` on `ℝ × ℝ`. -/
theorem contDiff_freeWave_two {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hV₁ : ContDiff ℝ 1 V₁) : ContDiff ℝ 2 (freeWave V₀ V₁) := by
  have hF : ContDiff ℝ 2 (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
    contDiff_succ_primitive (n := 1) hV₁
  rw [funext (freeWave_eq_primitive hV₁.continuous)]
  have hp : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ x.2 + x.1) := contDiff_snd.add contDiff_fst
  have hm : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ x.2 - x.1) := contDiff_snd.sub contDiff_fst
  exact (contDiff_const.mul ((hV₀.comp hp).add (hV₀.comp hm))).add
    (contDiff_const.mul ((hF.comp hp).sub (hF.comp hm)))

/-- Classical homogeneous wave equation `□ V(x) = 0` for `freeWave V₀ V₁` when `V₀` is `C^2`
and `V₁` is `C^1`. -/
theorem waveOp11_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hV₁ : ContDiff ℝ 1 V₁)
    (x : ℝ × ℝ) : waveOp11 (freeWave V₀ V₁) x = 0 := by
  have hV₀_diff : Differentiable ℝ V₀ := hV₀.differentiable two_ne_zero
  have hV₀'_diff : Differentiable ℝ (deriv V₀) := hV₀.differentiable_deriv_two
  have hV₁_diff : Differentiable ℝ V₁ := hV₁.differentiable one_ne_zero
  rw [waveOp11_def, funext fun t ↦ partialTime_freeWave hV₀_diff hV₁.continuous (t, x.2),
    funext fun y ↦ partialSpace_freeWave hV₀_diff hV₁.continuous (x.1, y)]
  have hdt := ((((hasDerivAt_time_add x (hV₀'_diff (x.2 + x.1)).hasDerivAt).fun_sub
      (hasDerivAt_time_sub x (hV₀'_diff (x.2 - x.1)).hasDerivAt)).fun_add
      (hasDerivAt_time_add x (hV₁_diff (x.2 + x.1)).hasDerivAt)).fun_add
      (hasDerivAt_time_sub x (hV₁_diff (x.2 - x.1)).hasDerivAt)).const_mul (1 / 2)
  have hdy := ((((hasDerivAt_space_add x (hV₀'_diff (x.2 + x.1)).hasDerivAt).fun_add
      (hasDerivAt_space_sub x (hV₀'_diff (x.2 - x.1)).hasDerivAt)).fun_add
      (hasDerivAt_space_add x (hV₁_diff (x.2 + x.1)).hasDerivAt)).fun_sub
      (hasDerivAt_space_sub x (hV₁_diff (x.2 - x.1)).hasDerivAt)).const_mul (1 / 2)
  rw [hdt.deriv, hdy.deriv]
  ring

/-- Uniform amplitude bound `|V(x)| ≤ ‖V₀‖_{L^∞(ℝ)} + (1 / 2) ‖V₁‖_{L^1(ℝ)}` for continuous
compactly supported radiation data `V₀, V₁`. -/
theorem abs_freeWave_le_lpNorm {V₀ V₁ : ℝ → ℝ} (hV₀ : Continuous V₀)
    (hsupp₀ : HasCompactSupport V₀) (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (x : ℝ × ℝ) :
    |freeWave V₀ V₁ x| ≤
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume := by
  rw [freeWave_def]
  have h₀_plus := abs_le_lpNorm_top hV₀ hsupp₀ (x.2 + x.1)
  have h₀_minus := abs_le_lpNorm_top hV₀ hsupp₀ (x.2 - x.1)
  have h₁ := abs_intervalIntegral_le_lpNorm_one hV₁ hsupp₁ (x.2 - x.1) (x.2 + x.1)
  calc
    |(1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
        (1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s|
      ≤ |(1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1))| +
          |(1 / 2) * ∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s| := abs_add_le _ _
    _ ≤ (1 / 2) * (|V₀ (x.2 + x.1)| + |V₀ (x.2 - x.1)|) +
          (1 / 2) * |∫ s in (x.2 - x.1)..(x.2 + x.1), V₁ s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        gcongr; exact abs_add_le _ _
    _ ≤ lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume := by linarith

private lemma abs_half_four_le {a b c d A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ B)
    (hd : |d| ≤ B) : |(1 / 2) * (a + b + c - d)| ≤ A + B := by
  have htri : |a + b + c - d| ≤ |a| + |b| + |c| + |d| :=
    (abs_sub _ _).trans (by gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _))
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- Uniform spatial-gradient bound `|∂₁ V(x)| ≤ ‖V₀'‖_{L^∞(ℝ)} + ‖V₁‖_{L^∞(ℝ)}` for compactly
supported `C^1` data `V₀` and continuous data `V₁`. -/
theorem abs_partialSpace_freeWave_le_lpNorm {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hsupp₀ : HasCompactSupport V₀) (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (x : ℝ × ℝ) :
    |partialSpace (freeWave V₀ V₁) x| ≤
      MeasureTheory.lpNorm (deriv V₀) ∞ MeasureTheory.volume +
        MeasureTheory.lpNorm V₁ ∞ MeasureTheory.volume := by
  rw [partialSpace_freeWave (hV₀.differentiable one_ne_zero) hV₁ x]
  exact abs_half_four_le
    (abs_le_lpNorm_top hV₀.continuous_deriv_one (hasCompactSupport_deriv hsupp₀) (x.2 + x.1))
    (abs_le_lpNorm_top hV₀.continuous_deriv_one (hasCompactSupport_deriv hsupp₀) (x.2 - x.1))
    (abs_le_lpNorm_top hV₁ hsupp₁ (x.2 + x.1))
    (abs_le_lpNorm_top hV₁ hsupp₁ (x.2 - x.1))

/-- Uniform time-derivative bound `|∂₀ V(x)| ≤ ‖V₀'‖_{L^∞(ℝ)} + ‖V₁‖_{L^∞(ℝ)}` for compactly
supported `C^1` data `V₀` and continuous data `V₁`. -/
theorem abs_partialTime_freeWave_le_lpNorm {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hsupp₀ : HasCompactSupport V₀) (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (x : ℝ × ℝ) :
    |partialTime (freeWave V₀ V₁) x| ≤
      MeasureTheory.lpNorm (deriv V₀) ∞ MeasureTheory.volume +
        MeasureTheory.lpNorm V₁ ∞ MeasureTheory.volume := by
  rw [partialTime_freeWave (hV₀.differentiable one_ne_zero) hV₁ x,
    show (1 / 2) * (deriv V₀ (x.2 + x.1) - deriv V₀ (x.2 - x.1) + V₁ (x.2 + x.1) + V₁ (x.2 - x.1)) =
      (1 / 2) * (V₁ (x.2 + x.1) + V₁ (x.2 - x.1) + deriv V₀ (x.2 + x.1) - deriv V₀ (x.2 - x.1))
      by ring, add_comm (lpNorm (deriv V₀) ∞ volume)]
  exact abs_half_four_le
    (abs_le_lpNorm_top hV₁ hsupp₁ (x.2 + x.1))
    (abs_le_lpNorm_top hV₁ hsupp₁ (x.2 - x.1))
    (abs_le_lpNorm_top hV₀.continuous_deriv_one (hasCompactSupport_deriv hsupp₀) (x.2 + x.1))
    (abs_le_lpNorm_top hV₀.continuous_deriv_one (hasCompactSupport_deriv hsupp₀) (x.2 - x.1))

private lemma lipschitzWith_snd_add_fst : LipschitzWith (1 + 1) (fun x : ℝ × ℝ ↦ x.2 + x.1) :=
  LipschitzWith.prod_snd.add LipschitzWith.prod_fst

private lemma lipschitzWith_snd_sub_fst : LipschitzWith (1 + 1) (fun x : ℝ × ℝ ↦ x.2 - x.1) :=
  LipschitzWith.prod_snd.sub LipschitzWith.prod_fst

/-- Global Lipschitz continuity of `freeWave V₀ V₁` on `ℝ × ℝ` for compactly supported
radiation data (`V₀` of class `C^2` and `V₁` of class `C^1`). -/
theorem exists_lipschitzWith_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hsupp₀ : HasCompactSupport V₀) (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁) :
    ∃ K_V : ℝ≥0, LipschitzWith K_V (freeWave V₀ V₁) := by
  obtain ⟨K₀, hK₀⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp₀ hV₀ two_ne_zero
  let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, V₁ s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (V₁ u) u :=
    fun u ↦ (hV₁.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hF_lip : LipschitzWith (Real.toNNReal (lpNorm V₁ ∞ volume)) F := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hF_deriv u).differentiableAt) fun u ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hF_deriv u).deriv, Real.norm_eq_abs,
      Real.coe_toNNReal (lpNorm V₁ ∞ volume) lpNorm_nonneg]
    exact abs_le_lpNorm_top hV₁.continuous hsupp₁ u
  have h_eq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦
      (1 / 2 : ℝ) • (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
        (1 / 2 : ℝ) • (F (x.2 + x.1) - F (x.2 - x.1)) :=
    funext fun x ↦ by simpa only [smul_eq_mul, F] using freeWave_eq_primitive hV₁.continuous x
  rw [h_eq]
  exact ⟨_, ((lipschitzWith_smul (1 / 2 : ℝ)).comp
    ((hK₀.comp lipschitzWith_snd_add_fst).add (hK₀.comp lipschitzWith_snd_sub_fst))).add
    ((lipschitzWith_smul (1 / 2 : ℝ)).comp
      ((hF_lip.comp lipschitzWith_snd_add_fst).sub (hF_lip.comp lipschitzWith_snd_sub_fst)))⟩

/-- Global Lipschitz continuity of `∂₁ V` on `ℝ × ℝ` for compactly supported radiation data
(`V₀` of class `C^2` and `V₁` of class `C^1`). -/
theorem exists_lipschitzWith_partialSpace_freeWave {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hsupp₀ : HasCompactSupport V₀) (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁) :
    ∃ K' : ℝ≥0, LipschitzWith K' (partialSpace (freeWave V₀ V₁)) := by
  obtain ⟨K₀', hK₀'⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_deriv hsupp₀) hV₀.deriv' one_ne_zero
  obtain ⟨K₁, hK₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp₁ hV₁ one_ne_zero
  have h_eq : partialSpace (freeWave V₀ V₁) = fun x : ℝ × ℝ ↦
      (1 / 2 : ℝ) •
        (deriv V₀ (x.2 + x.1) + deriv V₀ (x.2 - x.1) + V₁ (x.2 + x.1) - V₁ (x.2 - x.1)) :=
    funext fun x ↦ by
      simpa only [smul_eq_mul] using
        partialSpace_freeWave (hV₀.differentiable two_ne_zero) hV₁.continuous x
  rw [h_eq]
  exact ⟨_, (lipschitzWith_smul (1 / 2 : ℝ)).comp
    ((((hK₀'.comp lipschitzWith_snd_add_fst).add (hK₀'.comp lipschitzWith_snd_sub_fst)).add
      (hK₁.comp lipschitzWith_snd_add_fst)).sub (hK₁.comp lipschitzWith_snd_sub_fst))⟩

end FreeWave

/-! ### 4. Stationary Wave `statWave`, Initial Joint Trace, and `sourceWave` Worldline Trace -/

section StatAndSourceWave

@[simp, grind =]
theorem statWave_zero_fst (a y : ℝ) : statWave a (0, y) = -(a / 2) * |y| := by
  rw [statWave_def]
  simp only [add_zero, sub_zero]
  ring

/-- For forward times `x⁰ ≥ 0`, `statWave a x = -(a / 2) max(x⁰, |x¹|)`. -/
theorem statWave_eq_max_of_nonneg {a : ℝ} {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) :
    statWave a x = -(a / 2) * max x.1 |x.2| := by
  rw [statWave_def]
  rcases le_total |x.2| x.1 with h | h
  · obtain ⟨h_lo, h_hi⟩ := abs_le.mp h
    rw [max_eq_left h, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_right h]
    rcases le_or_gt 0 x.2 with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h ⊢
      rw [abs_of_nonneg (by linarith [hx₀]), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_neg hy0] at h ⊢
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hx₀])]
      ring

/-- Inside the forward light cone (`x⁰ ≥ 0` and `|x¹| ≤ x⁰`), `U_stat(x⁰, x¹) = -(a / 2) x⁰`. -/
theorem statWave_eq_of_abs_le {a : ℝ} {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : |x.2| ≤ x.1) :
    statWave a x = -(a / 2) * x.1 := by
  rw [statWave_eq_max_of_nonneg hx₀, max_eq_left hy]

/-- Outside the forward light cone (`0 ≤ x⁰ ≤ |x¹|`), `U_stat(x⁰, x¹) = -(a / 2) |x¹|`. -/
theorem statWave_eq_of_le_abs {a : ℝ} {x : ℝ × ℝ} (hx₀ : 0 ≤ x.1) (hy : x.1 ≤ |x.2|) :
    statWave a x = -(a / 2) * |x.2| := by
  rw [statWave_eq_max_of_nonneg hx₀, max_eq_right hy]

/-- Initial coordinate-time partial derivative `∂₀ U_stat(0, y) = 0` away from the spatial origin
`y ≠ 0`. -/
theorem partialTime_statWave_zero_of_ne {a y : ℝ} (hy : y ≠ 0) :
    partialTime (statWave a) (0, y) = 0 := by
  rw [partialTime_def]
  have h_ev : (fun t : ℝ ↦ statWave a (t, y)) =ᶠ[𝓝 0] fun _ ↦ -(a / 2) * |y| := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (abs_pos.mpr hy)] with t ht
    obtain ⟨ht_lo, ht_hi⟩ :=
      abs_lt.mp (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
    rw [statWave_def]
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · rw [abs_of_neg hy_neg] at ht_lo ht_hi ⊢
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos hy_pos] at ht_lo ht_hi ⊢
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring
  rw [h_ev.deriv_eq, deriv_const]

/-- Global Lipschitz continuity of `statWave a` on `ℝ × ℝ`. -/
theorem exists_lipschitzWith_statWave (a : ℝ) :
    ∃ K_s : ℝ≥0, LipschitzWith K_s (statWave a) := by
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.mk_one fun u v ↦ by
      simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub u v
  have h_eq : statWave a = fun x : ℝ × ℝ ↦ (-(a / 4) : ℝ) • (|x.2 + x.1| + |x.2 - x.1|) :=
    funext fun x ↦ by simp only [statWave_def, smul_eq_mul]
  rw [h_eq]
  exact ⟨_, (lipschitzWith_smul (-(a / 4) : ℝ)).comp
    ((habs.comp lipschitzWith_snd_add_fst).add (habs.comp lipschitzWith_snd_sub_fst))⟩

@[simp, grind =]
theorem sourceWave_zero_fst (a : ℝ) (Q : ℝ → ℝ) (y : ℝ) :
    sourceWave a Q (0, y) = 0 := by
  rw [sourceWave_def]
  simp only [intervalIntegral.integral_same]

@[simp, grind =]
theorem jointField_zero_fst (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (y : ℝ) :
    jointField a V₀ V₁ Q (0, y) = V₀ y - (a / 2) * |y| := by
  rw [jointField_def, freeWave_zero_fst, statWave_zero_fst, sourceWave_zero_fst]
  ring

/-- Along any subluminal trajectory `Q` satisfying `|Q(x⁰) - Q(t)| ≤ x⁰ - t` for all
`t ∈ [0, x⁰]` (`x⁰ ≥ 0`), the retarded source field evaluates on the worldline to
`W_source(x⁰, Q(x⁰)) = ∫_0^{x⁰} (a / 2) √(1 - (Q'(t))²) dt`. -/
theorem sourceWave_worldline {a : ℝ} {Q : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hQ : ∀ t ∈ Set.Icc 0 x₀, |Q x₀ - Q t| ≤ x₀ - t) :
    sourceWave a Q (x₀, Q x₀) =
      ∫ t in (0 : ℝ)..x₀, (a / 2) * Real.sqrt (1 - deriv Q t ^ 2) := by
  rw [sourceWave_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx₀] at ht
  obtain ⟨h_lo, h_hi⟩ := abs_le.mp (hQ t ht)
  have hmem : Q t ∈ Set.Icc (Q x₀ - (x₀ - t)) (Q x₀ + (x₀ - t)) := ⟨by linarith, by linarith⟩
  simp only [Set.indicator_of_mem hmem, mul_one]

end StatAndSourceWave

end Papers.arxiv_2307_03149

end

end
