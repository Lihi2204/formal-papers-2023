module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v1), https://arxiv.org/abs/2304.13754v1, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2304_13754.DoobEffectiveMap
public import Papers.arxiv_2304_13754.DoobOperator
public import Papers.arxiv_2304_13754.FrobeniusPerron
public import Papers.arxiv_2304_13754.LargeDeviationRate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked Chaotic-Map Examples: Full Tent Map and Doubling Map

Formalizes the tent-map and doubling-map worked models of Ricardo Gutiérrez, Adrián
Canella-Ortiz, and Carlos Pérez-Espigares, *Finding the effective dynamics to make rare events
typical in chaotic maps* (`arXiv:2304.13754v1`), under standard Lean axioms:

1. **Full tent map (`Dynamics.tentMap`, Fig. 1)**: Unstable fixed point $x^* = 2/3$ with
   $f'(2/3) = -2$, stability preservation under smooth Doob effective maps (with concrete smooth
   instantiation on `doublingRightEigen (-1)`), uniform invariant density $\rho(x) = 1$ on $[0, 1]$
   via `Dynamics.measurePreserving_tentMap_restrict_Icc`, window-indicator mean
   $\langle A \rangle = 1/10$, and non-existence of a positive pointwise deterministic left
   eigenfunction both on $[0, 1]$ and on the open interior $(0, 1)$ at $s_0 = -1$
   (`not_exists_pos_leftEigenfunction_tentMap_indicator`,
   `not_exists_pos_leftEigenfunction_tentMap_indicator_Ioo`).
2. **Doubling map (`Dynamics.betaMap 2`, Figs. S1–S2)**: Exact SCGF
   $\theta(s) = \log((1 + e^{-s})/2)$ for $g(x) = x$, normalized positive right eigenfunction
   $r_s(x) = -s e^{-s x} / (e^{-s} - 1)$ ($r_0(x) = 1$), exact transfer-operator eigenvalue
   identity on $[0, 1)$, full asymptotic SCGF convergence (`scgf_doublingMap_eq`), biased averages
   $-\theta'(s) = (1 + e^s)^{-1}$ (confirming $-\theta'(-1) \in (0.73, 0.74)$), binary
   Kullback–Leibler rate function $I(a)$ on $(0, 1)$, and unique-zero characterization
   $I(a) = 0 \iff a = 1/2$ (`rateFunction_doublingScgf_eq_zero_iff`).

## Main declarations

* `Papers.arxiv_2304_13754.tentMap_eq_one_sub_abs`,
  `Papers.arxiv_2304_13754.tentUnstableFixedPt`,
  `Papers.arxiv_2304_13754.isFixedPt_tentMap_two_thirds`,
  `Papers.arxiv_2304_13754.hasDerivAt_tentMap_two_thirds`,
  `Papers.arxiv_2304_13754.isIntervalProbDensity_tentUniform`,
  `Papers.arxiv_2304_13754.measurePreserving_tentMap_unitInterval`,
  `Papers.arxiv_2304_13754.hasDerivAt_doobEffectiveMap_tent_two_thirds`,
  `Papers.arxiv_2304_13754.hasDerivAt_doobEffectiveMap_tent_two_thirds_doublingRightEigen`,
  `Papers.arxiv_2304_13754.integral_tentIndicator_two_thirds`,
  `Papers.arxiv_2304_13754.not_exists_pos_leftEigenfunction_tentMap_indicator`,
  `Papers.arxiv_2304_13754.not_exists_pos_leftEigenfunction_tentMap_indicator_Ioo`
* `Papers.arxiv_2304_13754.doublingScgf`, `Papers.arxiv_2304_13754.convexOn_doublingScgf`,
  `Papers.arxiv_2304_13754.hasDerivAt_doublingScgf`,
  `Papers.arxiv_2304_13754.doublingRightEigen`,
  `Papers.arxiv_2304_13754.doublingRightEigen_pos`,
  `Papers.arxiv_2304_13754.intervalIntegral_doublingRightEigen_eq_one`,
  `Papers.arxiv_2304_13754.intervalTransferOp_doublingRightEigen`,
  `Papers.arxiv_2304_13754.scgf_doublingMap_eq`,
  `Papers.arxiv_2304_13754.rateFunction_doublingScgf`,
  `Papers.arxiv_2304_13754.rateFunction_doublingScgf_eq_zero_iff`,
  `Papers.arxiv_2304_13754.not_exists_pos_leftEigenfunction_doublingMap_Ioo`

## Source correspondence

* Main text lines 44, 51, 60–62, 105, 107 and Fig. 1: `tentMap_eq_one_sub_abs`,
  `tentUnstableFixedPt`, `isFixedPt_tentMap_two_thirds`, `hasDerivAt_tentMap_two_thirds`,
  `hasDerivAt_doobEffectiveMap_tent_two_thirds`,
  `hasDerivAt_doobEffectiveMap_tent_two_thirds_doublingRightEigen`,
  `isIntervalProbDensity_tentUniform`, `measurePreserving_tentMap_unitInterval`,
  `integral_tentIndicator_two_thirds`, `integral_tentIndicator_densityMeasure`,
  `not_exists_pos_leftEigenfunction_tentMap_indicator`,
  `not_exists_pos_leftEigenfunction_tentMap_indicator_Ioo`.
* SM §S2 lines 1034, 1041–1045, 1058 and Figs. S1–S2: `doublingScgf`, `convexOn_doublingScgf`,
  `hasDerivAt_doublingScgf`, `neg_deriv_doublingScgf_zero`, `neg_deriv_doublingScgf_neg_one`,
  `neg_deriv_doublingScgf_neg_one_mem_Ioo`, `doublingRightEigen`, `doublingRightEigen_pos`,
  `intervalIntegral_doublingRightEigen_eq_one`, `intervalTransferOp_doublingRightEigen`,
  `scgf_doublingMap_eq`, `rateFunction_doublingScgf`, `rateFunction_doublingScgf_half`,
  `rateFunction_doublingScgf_eq_zero_iff`, `not_exists_pos_leftEigenfunction_doublingMap_Ioo`.

## Formalization Notes

* For `Dynamics.tentMap` on $[0, 1]$ with the Fig. 1 window indicator observable around
  $x^* = 2/3$ and biasing field $s_0 = -1$, the two fixed points $x_1 = 0$ and $x_2 = 2/3$ carry
  distinct observable values $g(0) = 0 \ne 1 = g(2/3)$, so no strictly positive pointwise left
  eigenfunction $l_0 > 0$ of `tiltedKoopmanOp` exists on $[0, 1]$
  (`not_exists_pos_leftEigenfunction_tentMap_indicator`).
* SM §S2 line 1041 writes $r_s(x) = -s e^{-s x} / (e^{-s} - 1)$, which has a $0/0$ removable
  singularity at $s = 0$; `doublingRightEigen` sets $r_0(x) = 1 = \lim_{s \to 0} r_s(x)$,
  matching the uniform invariant density $\rho(x) = 1$.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Full tent map (`Dynamics.tentMap`) -/

section TentMapExample

/-- Formula identity linking `Dynamics.tentMap` to the paper's expression
$f(x) = 1 - |1 - 2x|$ (main text line 51). -/
theorem tentMap_eq_one_sub_abs (x : ℝ) : Dynamics.tentMap x = 1 - |1 - 2 * x| := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [Dynamics.tentMap_of_le_half hx, abs_of_nonneg (by linarith)]; ring
  · rw [Dynamics.tentMap_of_half_le hx, abs_of_nonpos (by linarith)]; ring

/-- The unstable interior fixed point $x^* = 2/3$ of `Dynamics.tentMap`. -/
noncomputable def tentUnstableFixedPt : ℝ := 2 / 3

/-- Definitional value of `tentUnstableFixedPt`. -/
theorem tentUnstableFixedPt_def : tentUnstableFixedPt = 2 / 3 := by rfl

/-- `tentUnstableFixedPt` lies in $(0, 1)$. -/
theorem tentUnstableFixedPt_mem_Ioo : tentUnstableFixedPt ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [tentUnstableFixedPt_def]; exact ⟨by norm_num, by norm_num⟩

/-- $x^* = 2/3$ is a fixed point of `Dynamics.tentMap`. -/
theorem isFixedPt_tentMap_two_thirds :
    Function.IsFixedPt Dynamics.tentMap tentUnstableFixedPt := by
  rw [Function.IsFixedPt, tentUnstableFixedPt_def, Dynamics.tentMap_of_half_le (by norm_num)]
  norm_num

/-- $x^* = 2/3$ has minimal period $1$ under `Dynamics.tentMap`. -/
theorem minimalPeriod_tentMap_two_thirds :
    Function.minimalPeriod Dynamics.tentMap tentUnstableFixedPt = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr isFixedPt_tentMap_two_thirds

/-- At $x^* = 2/3$, `Dynamics.tentMap` has derivative $-2$. -/
theorem hasDerivAt_tentMap_two_thirds :
    HasDerivAt Dynamics.tentMap (-2) tentUnstableFixedPt := by
  have hmem : tentUnstableFixedPt ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    rw [tentUnstableFixedPt_def]; exact ⟨by norm_num, by norm_num⟩
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) tentUnstableFixedPt := by
    simpa using ((hasDerivAt_id tentUnstableFixedPt).const_sub (1 : ℝ)).const_mul (2 : ℝ)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx using Dynamics.tentMap_of_half_le hx.1.le

/-- Uniform Lebesgue density $\rho(x) = 1$ on $[0, 1]$ satisfies `IsIntervalProbDensity`. -/
theorem isIntervalProbDensity_tentUniform : IsIntervalProbDensity 0 1 (fun _ ↦ 1) := by
  rw [isIntervalProbDensity_iff]; simp

/-- `densityMeasure 0 1 (fun _ ↦ 1)` equals restricted Lebesgue measure on $[0, 1]$. -/
theorem densityMeasure_tentUniform_eq :
    densityMeasure 0 1 (fun _ ↦ 1) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [densityMeasure_def]
  have hone : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 := funext fun _ ↦ ENNReal.ofReal_one
  rw [hone, withDensity_one]

/-- On $[0, 1]$, the cumulative distribution function of the uniform density is $F(x) = x$. -/
theorem cdf_tentUniform_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf (densityMeasure 0 1 (fun _ ↦ 1)) x = x := by
  rw [isIntervalProbDensity_tentUniform.cdf_eq_intervalIntegral hx]; simp

/-- Uniform Lebesgue measure `densityMeasure 0 1 (fun _ ↦ 1)` on $[0, 1]$ is invariant under
`Dynamics.tentMap`, obtained directly from `Dynamics.measurePreserving_tentMap_restrict_Icc`. -/
theorem measurePreserving_tentMap_unitInterval :
    MeasureTheory.MeasurePreserving Dynamics.tentMap
      (densityMeasure 0 1 (fun _ ↦ 1)) (densityMeasure 0 1 (fun _ ↦ 1)) := by
  rw [densityMeasure_tentUniform_eq]
  exact Dynamics.measurePreserving_tentMap_restrict_Icc

/-- Under any smooth Doob density `ρD` on `[aD, bD]`, $\gamma(2/3)$ remains a fixed point of the
tent Doob effective map with derivative $-2$. -/
theorem hasDerivAt_doobEffectiveMap_tent_two_thirds {aD bD : ℝ} {ρD : ℝ → ℝ}
    (hρD : IsIntervalProbDensity aD bD ρD)
    (hcontD : ContinuousAt ρD (cdfConjugacy 0 1 aD bD (fun _ ↦ 1) ρD tentUnstableFixedPt)) :
    Function.IsFixedPt (doobEffectiveMap Dynamics.tentMap 0 1 aD bD (fun _ ↦ 1) ρD)
        (cdfConjugacy 0 1 aD bD (fun _ ↦ 1) ρD tentUnstableFixedPt) ∧
      HasDerivAt (doobEffectiveMap Dynamics.tentMap 0 1 aD bD (fun _ ↦ 1) ρD) (-2)
        (cdfConjugacy 0 1 aD bD (fun _ ↦ 1) ρD tentUnstableFixedPt) := by
  have hx₀ := tentUnstableFixedPt_mem_Ioo
  have hx_Icc : tentUnstableFixedPt ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le⟩
  have hfix := (isFixedPt_doobEffectiveMap_iff isIntervalProbDensity_tentUniform hρD hx_Icc
    (Dynamics.mapsTo_tentMap_Icc hx_Icc)).mpr isFixedPt_tentMap_two_thirds
  have hγ_mem := cdfConjugacy_mem_Ioo isIntervalProbDensity_tentUniform hρD hx₀
  have hγ_deriv := hasDerivAt_cdfConjugacy isIntervalProbDensity_tentUniform hρD hx₀
    continuousAt_const hcontD
  refine ⟨hfix, ?_⟩
  exact hasDerivAt_doobEffectiveMap_of_isFixedPt isIntervalProbDensity_tentUniform hρD hx₀
    isFixedPt_tentMap_two_thirds hasDerivAt_tentMap_two_thirds hγ_deriv
    (one_div_ne_zero (hρD.pos hγ_mem).ne')

/-- Unbiased expectation $\langle A \rangle = 1/10$ of the window indicator
$\mathbf{1}_{[x^* - 0.05, x^* + 0.05]}$ around $x^* = 2/3$ on $[0, 1]$. -/
theorem integral_tentIndicator_two_thirds :
    ∫ x in (0 : ℝ)..1,
      (Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)).indicator
        (fun _ ↦ (1 : ℝ)) x = 1 / 10 := by
  let S := Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)
  have hsub : S ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ by
    simp only [S, mem_Icc, tentUnstableFixedPt_def] at hx; exact ⟨by linarith, by linarith⟩
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hsub]
  simp only [S, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one,
    tentUnstableFixedPt_def]
  norm_num

/-- Unbiased expectation of the window indicator around $x^* = 2/3$ under
`densityMeasure 0 1 (fun _ ↦ 1)`. -/
theorem integral_tentIndicator_densityMeasure :
    ∫ x, (Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)).indicator
        (fun _ ↦ (1 : ℝ)) x ∂densityMeasure 0 1 (fun _ ↦ 1) = 1 / 10 := by
  rw [densityMeasure_tentUniform_eq, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_tentIndicator_two_thirds]

/-- Concrete deterministic left-eigenfunction obstruction on $[0, 1]$ for `Dynamics.tentMap`: at
biasing field $s_0 = -1$, the window indicator observable around $x^* = 2/3$ admits no strictly
positive pointwise eigenfunction of `tiltedKoopmanOp` on $[0, 1]$, since the fixed points $0$ and
$2/3$ carry distinct indicator values $0$ and $1$. -/
theorem not_exists_pos_leftEigenfunction_tentMap_indicator :
    ¬ ∃ (θ₀ : ℝ) (l₀ : ℝ → ℝ),
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < l₀ x) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          tiltedKoopmanOp Dynamics.tentMap
            ((Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)).indicator
              (fun _ ↦ (1 : ℝ))) (-1) l₀ x = Real.exp θ₀ * l₀ x := by
  rintro ⟨θ₀, l₀, hl₀_pos, heig⟩
  let S := Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)
  let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  let fI : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨Dynamics.tentMap x.1, Dynamics.mapsTo_tentMap_Icc x.2⟩
  let gI : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ g x.1
  let lI : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ l₀ x.1
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₂ : Set.Icc (0 : ℝ) 1 :=
    ⟨tentUnstableFixedPt, ⟨tentUnstableFixedPt_mem_Ioo.1.le, tentUnstableFixedPt_mem_Ioo.2.le⟩⟩
  have hx₁ : fI x₁ = x₁ := Subtype.ext (by
    change Dynamics.tentMap 0 = 0
    rw [Dynamics.tentMap_of_le_half (by norm_num)]; norm_num)
  have hx₂ : fI x₂ = x₂ := Subtype.ext isFixedPt_tentMap_two_thirds
  have hg₁ : gI x₁ = 0 := Set.indicator_of_notMem (fun h ↦ by
    simp only [S, mem_Icc, tentUnstableFixedPt_def] at h; linarith) _
  have hg₂ : gI x₂ = 1 := Set.indicator_of_mem (by
    simp only [S, mem_Icc]; exact ⟨by linarith, by linarith⟩) _
  have hne : gI x₁ ≠ gI x₂ := by rw [hg₁, hg₂]; exact zero_ne_one
  refine not_exists_pos_leftEigenfunction_of_fixedPts_ne (by norm_num : (-1 : ℝ) ≠ 0) hx₁ hx₂ hne
    ⟨θ₀, lI, fun x ↦ hl₀_pos x.1 x.2, fun x ↦ ?_⟩
  simpa only [tiltedKoopmanOp_apply, fI, gI, lI] using heig x.1 x.2

/-- Open-interior left-eigenfunction obstruction on $(0, 1)$ for `Dynamics.tentMap`: even when the
boundary fixed point $0$ is excluded, at biasing field $s_0 = -1$ the window indicator observable
around $x^* = 2/3$ admits no strictly positive pointwise eigenfunction of `tiltedKoopmanOp` on
$(0, 1)$, since the interior fixed point $2/3 \in (0, 1)$ and the interior period-$2$ orbit
$\{2/5, 4/5\} \subset (0, 1)$ yield incompatible eigenvalue equations
$e^{\theta_0} = e^1$ and $e^{2\theta_0} = 1$. -/
theorem not_exists_pos_leftEigenfunction_tentMap_indicator_Ioo :
    ¬ ∃ (θ₀ : ℝ) (l₀ : ℝ → ℝ),
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < l₀ x) ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          tiltedKoopmanOp Dynamics.tentMap
            ((Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)).indicator
              (fun _ ↦ (1 : ℝ))) (-1) l₀ x = Real.exp θ₀ * l₀ x := by
  rintro ⟨θ₀, l₀, hl₀_pos, heig⟩
  let S := Set.Icc (tentUnstableFixedPt - 1 / 20) (tentUnstableFixedPt + 1 / 20)
  let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hx0_mem := tentUnstableFixedPt_mem_Ioo
  have hg_fix : g tentUnstableFixedPt = 1 :=
    Set.indicator_of_mem (by simp only [S, mem_Icc]; exact ⟨by linarith, by linarith⟩) _
  have he_fix := heig tentUnstableFixedPt hx0_mem
  change tiltedKoopmanOp Dynamics.tentMap g (-1) l₀ tentUnstableFixedPt =
    Real.exp θ₀ * l₀ tentUnstableFixedPt at he_fix
  rw [tiltedKoopmanOp_apply, isFixedPt_tentMap_two_thirds, hg_fix] at he_fix
  have hθ_eq : Real.exp θ₀ = Real.exp 1 := by
    apply mul_right_cancel₀ (hl₀_pos tentUnstableFixedPt hx0_mem).ne'
    simpa [mul_comm] using he_fix.symm
  have hp1_mem : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp2_mem : (4 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht1 : Dynamics.tentMap (2 / 5) = 4 / 5 := by
    rw [Dynamics.tentMap_of_le_half (by norm_num)]; norm_num
  have ht2 : Dynamics.tentMap (4 / 5) = 2 / 5 := by
    rw [Dynamics.tentMap_of_half_le (by norm_num)]; norm_num
  have hg1 : g (2 / 5) = 0 := Set.indicator_of_notMem
    (fun h ↦ by simp only [S, mem_Icc, tentUnstableFixedPt_def] at h; linarith) _
  have hg2 : g (4 / 5) = 0 := Set.indicator_of_notMem
    (fun h ↦ by simp only [S, mem_Icc, tentUnstableFixedPt_def] at h; linarith) _
  have he1 := heig (2 / 5) hp1_mem
  have he2 := heig (4 / 5) hp2_mem
  change tiltedKoopmanOp Dynamics.tentMap g (-1) l₀ (2 / 5) = Real.exp θ₀ * l₀ (2 / 5) at he1
  change tiltedKoopmanOp Dynamics.tentMap g (-1) l₀ (4 / 5) = Real.exp θ₀ * l₀ (4 / 5) at he2
  rw [tiltedKoopmanOp_apply, ht1, hg1] at he1
  rw [tiltedKoopmanOp_apply, ht2, hg2] at he2
  simp only [neg_neg, mul_zero, Real.exp_zero, one_mul] at he1 he2
  have hcycle : l₀ (2 / 5) = (Real.exp θ₀ * Real.exp θ₀) * l₀ (2 / 5) :=
    calc l₀ (2 / 5) = Real.exp θ₀ * l₀ (4 / 5) := he2
      _ = (Real.exp θ₀ * Real.exp θ₀) * l₀ (2 / 5) := by rw [he1]; ring
  have hexp_sq : Real.exp θ₀ * Real.exp θ₀ = 1 := by
    apply mul_right_cancel₀ (hl₀_pos (2 / 5) hp1_mem).ne'
    simpa using hcycle.symm
  rw [hθ_eq, ← Real.exp_add, one_add_one_eq_two] at hexp_sq
  have h02 : (2 : ℝ) = 0 := Real.exp_injective (hexp_sq.trans Real.exp_zero.symm)
  norm_num at h02

end TentMapExample

/-! ### Section 2: Doubling map (`Dynamics.betaMap 2`) -/

section DoublingMapExample

/-- Exact analytical SCGF $\theta(s) = \log((1 + e^{-s})/2)$ for $g(x) = x$ under
`Dynamics.betaMap 2`. -/
noncomputable def doublingScgf (s : ℝ) : ℝ := Real.log ((1 + Real.exp (-s)) / 2)

/-- Unapplied definitional equation for `doublingScgf`. -/
theorem doublingScgf_def : doublingScgf = fun s ↦ Real.log ((1 + Real.exp (-s)) / 2) := by rfl

/-- Pointwise evaluation of `doublingScgf`. -/
theorem doublingScgf_apply (s : ℝ) : doublingScgf s = Real.log ((1 + Real.exp (-s)) / 2) := by rfl

/-- At $s = 0$, `doublingScgf 0 = 0`. -/
@[simp] theorem doublingScgf_zero : doublingScgf 0 = 0 := by rw [doublingScgf_apply]; norm_num

/-- Exponential eigenvalue $e^{\theta(s)} = (1 + e^{-s})/2$ of the tilted doubling operator. -/
theorem exp_doublingScgf (s : ℝ) : Real.exp (doublingScgf s) = (1 + Real.exp (-s)) / 2 := by
  rw [doublingScgf_apply]; exact Real.exp_log (by positivity)

/-- Derivative $\theta'(s) = -(1 + e^s)^{-1}$ of `doublingScgf`. -/
theorem hasDerivAt_doublingScgf (s : ℝ) :
    HasDerivAt doublingScgf (-((1 + Real.exp s)⁻¹)) s := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t)) / 2) (-Real.exp (-s) / 2) s := by
    have h1 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
    simpa [neg_div] using (h1.const_add (1 : ℝ)).div_const (2 : ℝ)
  have hlog : HasDerivAt doublingScgf ((-Real.exp (-s) / 2) / ((1 + Real.exp (-s)) / 2)) s := by
    rw [doublingScgf_def]; exact hinner.log (by positivity)
  have hval : (-Real.exp (-s) / 2) / ((1 + Real.exp (-s)) / 2) = -((1 + Real.exp s)⁻¹) := by
    have hden1 : 1 + Real.exp (-s) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp s ≠ 0 := by positivity
    have hexp : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    rw [inv_eq_one_div]; field_simp [hden1, hden2]; linear_combination -hexp
  rwa [hval] at hlog

/-- Unbiased position average $-\theta'(0) = 1/2$ for the doubling map. -/
theorem neg_deriv_doublingScgf_zero : -deriv doublingScgf 0 = 1 / 2 := by
  rw [(hasDerivAt_doublingScgf 0).deriv]; norm_num

/-- Biased position average $-\theta'(-1) = (1 + e^{-1})^{-1}$ at $s_0 = -1$. -/
theorem neg_deriv_doublingScgf_neg_one :
    -deriv doublingScgf (-1) = (1 + Real.exp (-1))⁻¹ := by
  rw [(hasDerivAt_doublingScgf (-1)).deriv, neg_neg]

/-- Numerical enclosure $0.73 < -\theta'(-1) < 0.74$ confirming the biased doubling-map average. -/
theorem neg_deriv_doublingScgf_neg_one_mem_Ioo :
    -deriv doublingScgf (-1) ∈ Set.Ioo (73 / 100 : ℝ) (74 / 100) := by
  rw [neg_deriv_doublingScgf_neg_one, Real.exp_neg]
  have hlow : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have hup : Real.exp 1 ≤ 331 / 120 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [(abs_le.mp hb).2]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_up : (Real.exp 1)⁻¹ ≤ 60 / 163 :=
    (inv_anti₀ (by norm_num) hlow).trans_eq (by norm_num)
  have hinv_low : (120 / 331 : ℝ) ≤ (Real.exp 1)⁻¹ :=
    (by norm_num : (120 / 331 : ℝ) = (331 / 120)⁻¹) ▸ inv_anti₀ hexp_pos hup
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num)
      (inv_anti₀ (by positivity) (by linarith : 1 + (Real.exp 1)⁻¹ ≤ 223 / 163))
  · exact lt_of_le_of_lt
      (inv_anti₀ (by norm_num) (by linarith : 451 / 331 ≤ 1 + (Real.exp 1)⁻¹)) (by norm_num)

/-- `doublingScgf` is convex on $\mathbb{R}$. -/
theorem convexOn_doublingScgf : ConvexOn ℝ Set.univ doublingScgf := by
  refine Monotone.convexOn_univ_of_deriv (fun s ↦ (hasDerivAt_doublingScgf s).differentiableAt)
    fun s₁ s₂ hs ↦ ?_
  rw [(hasDerivAt_doublingScgf s₁).deriv, (hasDerivAt_doublingScgf s₂).deriv, neg_le_neg_iff]
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hs])

/-- Normalized analytical right eigenfunction $r_s(x) = -s e^{-s x} / (e^{-s} - 1)$ of the
tilted doubling transfer operator, guarded by $r_0(x) = 1$ at $s = 0$. -/
noncomputable def doublingRightEigen (s x : ℝ) : ℝ :=
  if s = 0 then 1 else -s * Real.exp (-s * x) / (Real.exp (-s) - 1)

/-- Definitional equation for `doublingRightEigen`. -/
theorem doublingRightEigen_def (s x : ℝ) :
    doublingRightEigen s x =
      if s = 0 then 1 else -s * Real.exp (-s * x) / (Real.exp (-s) - 1) := by rfl

/-- At $s = 0$, `doublingRightEigen 0 x = 1`. -/
@[simp] theorem doublingRightEigen_zero (x : ℝ) : doublingRightEigen 0 x = 1 := by
  simp [doublingRightEigen_def]

/-- Formula for `doublingRightEigen s x` when $s \ne 0$. -/
theorem doublingRightEigen_of_ne_zero {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    doublingRightEigen s x = -s * Real.exp (-s * x) / (Real.exp (-s) - 1) := by
  rw [doublingRightEigen_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- Strict positivity $r_s(x) > 0$ for all $s, x \in \mathbb{R}$. -/
theorem doublingRightEigen_pos (s x : ℝ) : 0 < doublingRightEigen s x := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [doublingRightEigen_of_ne_zero hs]
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hu : 0 < -s := neg_pos.mpr hlt
      exact div_pos (mul_pos hu (Real.exp_pos _)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
    · have hu : -s < 0 := neg_lt_zero.mpr hgt
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hu (Real.exp_pos _))
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu))

/-- Continuity of $x \mapsto r_s(x)$ for every $s \in \mathbb{R}$. -/
theorem continuous_doublingRightEigen (s : ℝ) : Continuous (doublingRightEigen s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [funext doublingRightEigen_zero]; exact continuous_const
  · rw [funext (doublingRightEigen_of_ne_zero hs)]; fun_prop

/-- Unit normalization $\int_0^1 r_s(x)\, dx = 1$ for every $s \in \mathbb{R}$. -/
theorem intervalIntegral_doublingRightEigen_eq_one (s : ℝ) :
    ∫ x in (0 : ℝ)..1, doublingRightEigen s x = 1 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hden : Real.exp (-s) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hs (neg_eq_zero.mp (Real.exp_injective (h.trans Real.exp_zero.symm)))
    let F : ℝ → ℝ := fun x ↦ Real.exp (-s * x) / (Real.exp (-s) - 1)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (doublingRightEigen s x) x := by
      intro x _
      rw [doublingRightEigen_of_ne_zero hs]
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-s * y)) (-s * Real.exp (-s * x)) x :=
        ((Real.hasDerivAt_exp (-s * x)).comp x
          ((hasDerivAt_id x).const_mul (-s))).congr_deriv (by ring)
      exact hexp.div_const (Real.exp (-s) - 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_doublingRightEigen s).intervalIntegrable 0 1)]
    simp only [F, mul_one, mul_zero, Real.exp_zero, ← sub_div, div_self hden]

/-- `doublingRightEigen s` is an interval probability density on $[0, 1]$ for all $s$. -/
theorem isIntervalProbDensity_doublingRightEigen (s : ℝ) :
    IsIntervalProbDensity 0 1 (doublingRightEigen s) :=
  isIntervalProbDensity_iff.mpr ⟨zero_lt_one, fun x _ ↦ doublingRightEigen_pos s x,
    (continuous_doublingRightEigen s).continuousOn.integrableOn_Icc,
    intervalIntegral_doublingRightEigen_eq_one s⟩

/-- Non-vacuous smooth-density instantiation of `hasDerivAt_doobEffectiveMap_tent_two_thirds` on
the tilted doubling right eigenfunction `doublingRightEigen (-1)`: $\gamma(2/3) \in (0, 1)$ is an
unstable fixed point of the Doob effective tent map with derivative $-2$. -/
theorem hasDerivAt_doobEffectiveMap_tent_two_thirds_doublingRightEigen :
    let γ := cdfConjugacy 0 1 0 1 (fun _ ↦ 1) (doublingRightEigen (-1))
    let fD := doobEffectiveMap Dynamics.tentMap 0 1 0 1 (fun _ ↦ 1) (doublingRightEigen (-1))
    γ tentUnstableFixedPt ∈ Set.Ioo (0 : ℝ) 1 ∧
      Function.IsFixedPt fD (γ tentUnstableFixedPt) ∧
      HasDerivAt fD (-2) (γ tentUnstableFixedPt) :=
  ⟨cdfConjugacy_mem_Ioo isIntervalProbDensity_tentUniform
      (isIntervalProbDensity_doublingRightEigen (-1)) tentUnstableFixedPt_mem_Ioo,
    hasDerivAt_doobEffectiveMap_tent_two_thirds (isIntervalProbDensity_doublingRightEigen (-1))
      (continuous_doublingRightEigen (-1)).continuousAt⟩

private lemma preimage_doublingMap_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    {y ∈ Set.Ico (0 : ℝ) 1 | Dynamics.betaMap 2 y = x} = {x / 2, (x + 1) / 2} := by
  ext y
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Dynamics.betaMap_apply]
  refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hhalf : y < 1 / 2
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx; exact Or.inl (by linarith)
    · push Not at hhalf
      rw [show (2 : ℝ) * y = (2 * y - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx
      exact Or.inr (by linarith)
  · rcases h with rfl | rfl
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by rw [show (2 : ℝ) * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]⟩
    · refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      rw [show (2 : ℝ) * ((x + 1) / 2) = x + (1 : ℤ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

/-- Exact eigenvalue identity $L_s[r_s](x) = e^{\theta(s)} r_s(x)$ for `doublingRightEigen s` on
$[0, 1)$ under `Dynamics.intervalTransferOp (Dynamics.betaMap 2)` with potential
$\varphi_s(y) = -s y - \log 2$. -/
theorem intervalTransferOp_doublingRightEigen (s : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.intervalTransferOp (Dynamics.betaMap 2) (fun y ↦ -s * y - Real.log 2)
        (doublingRightEigen s) x =
      Real.exp (doublingScgf s) * doublingRightEigen s x := by
  have hexp_log2 : ∀ a : ℝ, Real.exp (a - Real.log 2) = Real.exp a / 2 := fun a ↦ by
    rw [Real.exp_sub, Real.exp_log zero_lt_two]
  rw [Dynamics.intervalTransferOp_def, preimage_doublingMap_Ico hx,
    finsum_mem_pair (by linarith : x / 2 ≠ (x + 1) / 2), exp_doublingScgf, hexp_log2, hexp_log2]
  rcases eq_or_ne s 0 with rfl | hs
  · simp; norm_num
  · have hmul1 : Real.exp (-s * (x / 2)) * Real.exp (-s * (x / 2)) = Real.exp (-s * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : Real.exp (-s * ((x + 1) / 2)) * Real.exp (-s * ((x + 1) / 2)) =
        Real.exp (-s) * Real.exp (-s * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [doublingRightEigen_of_ne_zero hs]
    calc Real.exp (-s * (x / 2)) / 2 *
            (-s * Real.exp (-s * (x / 2)) / (Real.exp (-s) - 1)) +
          Real.exp (-s * ((x + 1) / 2)) / 2 *
            (-s * Real.exp (-s * ((x + 1) / 2)) / (Real.exp (-s) - 1))
        = (-s / (Real.exp (-s) - 1)) / 2 *
            (Real.exp (-s * (x / 2)) * Real.exp (-s * (x / 2))) +
          (-s / (Real.exp (-s) - 1)) / 2 *
            (Real.exp (-s * ((x + 1) / 2)) * Real.exp (-s * ((x + 1) / 2))) := by ring
      _ = (-s / (Real.exp (-s) - 1)) / 2 * Real.exp (-s * x) +
          (-s / (Real.exp (-s) - 1)) / 2 * (Real.exp (-s) * Real.exp (-s * x)) := by
            rw [hmul1, hmul2]
      _ = (1 + Real.exp (-s)) / 2 * (-s * Real.exp (-s * x) / (Real.exp (-s) - 1)) := by ring

private lemma measurePreserving_doublingMap_Ico :
    MeasurePreserving (Dynamics.betaMap 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hmp := Dynamics.measurePreserving_betaMap_parryMeasure (β := ((2 : ℕ) : ℝ))
    (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ))
  rwa [Dynamics.parryMeasure_natCast (m := 2) le_rfl, Nat.cast_ofNat] at hmp

private lemma memLp_id_Ico : MemLp (id : ℝ → ℝ) ∞ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  memLp_top_of_bound measurable_id.aestronglyMeasurable 1
    ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by
      rw [id_eq, Real.norm_of_nonneg hx.1]; exact hx.2.le)

/-- Almost-everywhere right-eigenfunction identity for `tiltedFPOp` of `Dynamics.betaMap 2` with
position observable $g(y) = y$ on $[0, 1)$. -/
theorem tiltedFPOp_doublingRightEigen_ae (s : ℝ) :
    tiltedFPOp (Dynamics.betaMap 2) (volume.restrict (Set.Ico (0 : ℝ) 1)) id s
        (doublingRightEigen s) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      Real.exp (doublingScgf s) • doublingRightEigen s := by
  let μ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  have hqmp := measurePreserving_doublingMap_Ico.quasiMeasurePreserving
  have hr_int : Integrable (doublingRightEigen s) μ :=
    (isIntervalProbDensity_doublingRightEigen s).integrableOn.mono_set Ico_subset_Icc_self
  let u₁ := tiltedFPOp (Dynamics.betaMap 2) μ id s (doublingRightEigen s)
  let u₂ := Real.exp (doublingScgf s) • doublingRightEigen s
  have hu₁_int : Integrable u₁ μ := integrable_tiltedFPOp hqmp memLp_id_Ico hr_int s
  have hu₂_int : Integrable u₂ μ := hr_int.smul (Real.exp (doublingScgf s))
  have hd_int : Integrable (u₁ - u₂) μ := hu₁_int.sub hu₂_int
  let v := hd_int.aestronglyMeasurable.mk (u₁ - u₂)
  let β : ℝ → ℝ := fun x ↦ if 0 ≤ v x then 1 else -1
  have hβ_meas : Measurable β := Measurable.ite
    (measurableSet_le measurable_const hd_int.aestronglyMeasurable.measurable_mk)
    measurable_const measurable_const
  have hβ_norm : ∀ x, ‖β x‖ ≤ 1 := fun x ↦ by simp only [β]; split_ifs <;> norm_num
  have hβ_bdd : MemLp β ∞ μ :=
    memLp_top_of_bound hβ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hβ_norm)
  have hpair₁ : ∫ x, β x * u₁ x ∂μ =
      ∫ y in Set.Ico (0 : ℝ) 1, β (Dynamics.betaMap 2 y) *
        (Real.exp (-s * y) * doublingRightEigen s y) := by
    rw [integral_mul_tiltedFPOp hqmp memLp_id_Ico hr_int hβ_bdd s]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp only [tiltedKoopmanOp_apply, id_eq]; ring)
  have hpair₂ : ∫ y in Set.Ico (0 : ℝ) 1, β (Dynamics.betaMap 2 y) *
        (Real.exp (-s * y) * doublingRightEigen s y) = ∫ x, β x * u₂ x ∂μ := by
    let G : ℝ → ℝ := fun y ↦ Real.exp (-s * y) * doublingRightEigen s y
    have hG_cont : Continuous G := by have := continuous_doublingRightEigen s; fun_prop
    have hbf_int : IntegrableOn (fun y ↦ β (Dynamics.betaMap 2 y) * G y) (Set.Icc 0 1) :=
      hG_cont.continuousOn.integrableOn_Icc.bdd_mul
        (hβ_meas.comp (Dynamics.measurable_betaMap 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ hβ_norm (Dynamics.betaMap 2 y))
    have hint_L : IntervalIntegrable (fun y ↦ β (Dynamics.betaMap 2 y) * G y)
        volume 0 (1 / 2) := (hbf_int.mono_set (by
      rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))).intervalIntegrable
    have hint_R : IntervalIntegrable (fun y ↦ β (Dynamics.betaMap 2 y) * G y)
        volume (1 / 2) 1 := (hbf_int.mono_set (by
      rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))).intervalIntegrable
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
    have hL : (∫ y in (0 : ℝ)..(1 / 2), β (Dynamics.betaMap 2 y) * G y) =
        2⁻¹ * ∫ x in (0 : ℝ)..1, β x * G (x / 2) := by
      have hcongr : ∫ y in (0 : ℝ)..(1 / 2), β (Dynamics.betaMap 2 y) * G y =
          ∫ y in (0 : ℝ)..(1 / 2), (fun x ↦ β x * G (x / 2)) (2 * y) := by
        refine intervalIntegral.integral_congr_ae ?_
        have h12 : ∀ᵐ y : ℝ, y ≠ 1 / 2 := ae_iff.mpr (by simp)
        filter_upwards [h12] with y hy hy_mem
        rw [uIoc_of_le (by norm_num), mem_Ioc] at hy_mem
        have hlt : y < 1 / 2 := lt_of_le_of_ne hy_mem.2 hy
        have hfr : Int.fract (2 * y) = 2 * y :=
          Int.fract_eq_self.mpr ⟨by linarith [hy_mem.1], by linarith⟩
        rw [Dynamics.betaMap_apply, hfr, mul_div_cancel_left₀ y (two_ne_zero' ℝ)]
      rw [hcongr, intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2)
        (f := fun x ↦ β x * G (x / 2)) two_ne_zero]; norm_num
    have hR : (∫ y in (1 / 2 : ℝ)..1, β (Dynamics.betaMap 2 y) * G y) =
        2⁻¹ * ∫ x in (0 : ℝ)..1, β x * G ((x + 1) / 2) := by
      have hcongr : ∫ y in (1 / 2 : ℝ)..1, β (Dynamics.betaMap 2 y) * G y =
          ∫ y in (1 / 2 : ℝ)..1, (fun x ↦ β x * G ((x + 1) / 2)) (2 * y - 1) := by
        refine intervalIntegral.integral_congr_ae ?_
        have h1 : ∀ᵐ y : ℝ, y ≠ 1 := ae_iff.mpr (by simp)
        filter_upwards [h1] with y hy hy_mem
        rw [uIoc_of_le (by norm_num), mem_Ioc] at hy_mem
        have hlt : y < 1 := lt_of_le_of_ne hy_mem.2 hy
        have hfr : Int.fract (2 * y) = 2 * y - 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hy_mem.1], by linarith, 1, by push_cast; ring⟩
        rw [Dynamics.betaMap_apply, hfr, show (2 * y - 1 + 1) / 2 = y by ring]
      rw [hcongr, intervalIntegral.integral_comp_mul_sub (a := 1 / 2) (b := 1)
        (f := fun x ↦ β x * G ((x + 1) / 2)) two_ne_zero]; norm_num
    have hGL_int : IntervalIntegrable (fun x ↦ β x * G (x / 2)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((hG_cont.comp (continuous_id.div_const 2)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).bdd_mul hβ_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hβ_norm)
    have hGR_int : IntervalIntegrable (fun x ↦ β x * G ((x + 1) / 2)) volume 0 1 := by
      have hG_sh : Continuous (fun x ↦ G ((x + 1) / 2)) :=
        hG_cont.comp ((continuous_id.add continuous_const).div_const 2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (hG_sh.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).bdd_mul hβ_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hβ_norm)
    rw [hL, hR, ← mul_add, ← intervalIntegral.integral_add hGL_int hGR_int,
      intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ico_ae_eq_Ioc,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    have htr := intervalTransferOp_doublingRightEigen s hx
    rw [Dynamics.intervalTransferOp_def, preimage_doublingMap_Ico hx,
      finsum_mem_pair (by linarith : x / 2 ≠ (x + 1) / 2)] at htr
    have hexp2 : ∀ a : ℝ, Real.exp (a - Real.log 2) = 2⁻¹ * Real.exp a := fun a ↦ by
      rw [Real.exp_sub, Real.exp_log zero_lt_two, div_eq_inv_mul]
    simp only [hexp2] at htr
    simp only [G, u₂, Pi.smul_apply, smul_eq_mul]; linear_combination β x * htr
  have hint_zero : ∫ x, |u₁ x - u₂ x| ∂μ = 0 := by
    have hmul₁ : Integrable (fun x ↦ β x * u₁ x) μ :=
      memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₁_int))
    have hmul₂ : Integrable (fun x ↦ β x * u₂ x) μ :=
      memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₂_int))
    have hsub : ∫ x, β x * (u₁ x - u₂ x) ∂μ = 0 := by
      have heq : (fun x ↦ β x * (u₁ x - u₂ x)) = fun x ↦ β x * u₁ x - β x * u₂ x :=
        funext fun _ ↦ mul_sub _ _ _
      rw [heq, integral_sub hmul₁ hmul₂, hpair₁, hpair₂, sub_self]
    rw [← hsub]
    refine integral_congr_ae (hd_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
    dsimp only; have hx' : u₁ x - u₂ x = v x := hx
    rw [hx']; simp only [β]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have hae_zero : (fun x ↦ |u₁ x - u₂ x|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hd_int.abs).mp hint_zero
  exact hae_zero.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Full asymptotic SCGF convergence and identification of `scgf` for `Dynamics.betaMap 2` (with
observable $g(x) = x$ and uniform initial density on $[0, 1)$) with `doublingScgf`. -/
theorem scgf_doublingMap_eq (s : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn (Dynamics.betaMap 2)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) id (fun _ ↦ 1) s N))
      atTop (𝓝 (doublingScgf s)) ∧
      scgf (Dynamics.betaMap 2) (volume.restrict (Set.Ico (0 : ℝ) 1)) id (fun _ ↦ 1) s =
        doublingScgf s := by
  let μ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  have hqmp := measurePreserving_doublingMap_Ico.quasiMeasurePreserving
  have hr_norm : ∫ x, doublingRightEigen s x ∂μ = 1 := by
    change ∫ x in Set.Ico (0 : ℝ) 1, doublingRightEigen s x = 1
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral_doublingRightEigen_eq_one]
  let c₁ := min (doublingRightEigen s 0) (doublingRightEigen s 1)
  let c₂ := max (doublingRightEigen s 0) (doublingRightEigen s 1)
  have hc₁_pos : 0 < c₁ := lt_min (doublingRightEigen_pos s 0) (doublingRightEigen_pos s 1)
  have hc₂_pos : 0 < c₂ := lt_max_of_lt_left (doublingRightEigen_pos s 0)
  have hr_bounds : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₁ ≤ doublingRightEigen s x ∧ doublingRightEigen s x ≤ c₂ := fun x hx ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [c₁, c₂]
    · rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hpos_s : 0 < -s := neg_pos.mpr hlt
        have hden : 0 < Real.exp (-s) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos_s)
        have hmono : ∀ a b : ℝ, a ≤ b → doublingRightEigen s a ≤ doublingRightEigen s b :=
          fun a b hab ↦ by
            rw [doublingRightEigen_of_ne_zero hs, doublingRightEigen_of_ne_zero hs]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpos_s.le) hden.le
        exact ⟨(min_le_left _ _).trans (hmono 0 x hx.1),
          (hmono x 1 hx.2).trans (le_max_right _ _)⟩
      · have hneg_s : -s < 0 := neg_lt_zero.mpr hgt
        have hpos_c : 0 < (-s) / (Real.exp (-s) - 1) :=
          div_pos_of_neg_of_neg hneg_s (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg_s))
        have hanti : ∀ a b : ℝ, a ≤ b → doublingRightEigen s b ≤ doublingRightEigen s a :=
          fun a b hab ↦ by
            rw [doublingRightEigen_of_ne_zero hs, doublingRightEigen_of_ne_zero hs,
              mul_div_right_comm (-s), mul_div_right_comm (-s)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpos_c.le
        exact ⟨(min_le_right _ _).trans (hanti x 1 hx.2),
          (hanti 0 x hx.1).trans (le_max_left _ _)⟩
  have hlow : c₂⁻¹ • doublingRightEigen s ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (inv_mul_le_iff₀ hc₂_pos).mpr (by simpa using (hr_bounds x ⟨hx.1, hx.2.le⟩).2)
  have hhigh : (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] c₁⁻¹ • doublingRightEigen s :=
    (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (le_inv_mul_iff₀ hc₁_pos).mpr (by simpa using (hr_bounds x ⟨hx.1, hx.2.le⟩).1)
  exact tendsto_scgf_of_rightEigenfunction hqmp memLp_id_Ico (integrable_const (1 : ℝ)) hr_norm
    (tiltedFPOp_doublingRightEigen_ae s) (inv_pos.mpr hc₂_pos) hlow hhigh

/-- Exact binary Kullback–Leibler rate function
$I(a) = a \log(2 a) + (1 - a) \log(2(1 - a))$ of `doublingScgf` on $(0, 1)$. -/
theorem rateFunction_doublingScgf {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    rateFunction doublingScgf a =
      ((a * Real.log (2 * a) + (1 - a) * Real.log (2 * (1 - a)) : ℝ) : EReal) := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  let s₀ : ℝ := Real.log ((1 - a) / a)
  have hexp_s₀ : Real.exp s₀ = (1 - a) / a := Real.exp_log (div_pos ha1 ha0)
  have hexp_neg_s₀ : Real.exp (-s₀) = a / (1 - a) := by rw [Real.exp_neg, hexp_s₀, inv_div]
  have hderiv : HasDerivAt doublingScgf (-a) s₀ := by
    have hd := hasDerivAt_doublingScgf s₀
    have hval : -((1 + Real.exp s₀)⁻¹) = -a := by
      rw [hexp_s₀, show 1 + (1 - a) / a = a⁻¹ by field_simp [ha0.ne']; ring, inv_inv]
    rwa [hval] at hd
  rw [rateFunction_eq_of_hasDerivAt convexOn_doublingScgf hderiv]; congr 1
  have hθ : doublingScgf s₀ = -Real.log (2 * (1 - a)) := by
    rw [doublingScgf_apply, hexp_neg_s₀,
      show (1 + a / (1 - a)) / 2 = (2 * (1 - a))⁻¹ by field_simp [ha1.ne']; ring, Real.log_inv]
  have hs₀ : s₀ = Real.log (2 * (1 - a)) - Real.log (2 * a) := by
    dsimp only [s₀]
    rw [show (1 - a) / a = (2 * (1 - a)) / (2 * a) by field_simp [ha0.ne'],
      Real.log_div (by positivity) (by positivity)]
  rw [hθ, hs₀]; ring

/-- At the unbiased mean $a = 1/2$, `rateFunction doublingScgf (1 / 2) = 0`. -/
theorem rateFunction_doublingScgf_half : rateFunction doublingScgf (1 / 2) = 0 := by
  rw [rateFunction_doublingScgf ⟨by norm_num, by norm_num⟩]; norm_num

/-- Unique-zero characterization of `rateFunction doublingScgf`: the rate function vanishes if and
only if $a$ equals the unbiased mean $1/2$. -/
theorem rateFunction_doublingScgf_eq_zero_iff {a : ℝ} :
    rateFunction doublingScgf a = 0 ↔ a = 1 / 2 :=
  rateFunction_eq_zero_iff convexOn_doublingScgf doublingScgf_zero
    ((hasDerivAt_doublingScgf 0).congr_deriv (by norm_num))

/-- Open-interior left-eigenfunction obstruction on $(0, 1)$ for the doubling map
`Dynamics.betaMap 2` with position observable $g(x) = x$: for every nonzero biasing field
$s_0 \ne 0$, no strictly positive pointwise eigenfunction $l_0 > 0$ of `tiltedKoopmanOp` exists on
$(0, 1)$, since the interior period-$2$ orbit $\{1/3, 2/3\}$ has average $1/2$ whereas the interior
period-$3$ orbit $\{1/7, 2/7, 4/7\}$ has average $1/3 \ne 1/2$. -/
theorem not_exists_pos_leftEigenfunction_doublingMap_Ioo {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ¬ ∃ (θ₀ : ℝ) (l₀ : ℝ → ℝ),
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < l₀ x) ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          tiltedKoopmanOp (Dynamics.betaMap 2) id s₀ l₀ x = Real.exp θ₀ * l₀ x := by
  rintro ⟨θ₀, l₀, hl₀_pos, heig⟩
  have hcob : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -s₀ * x = θ₀ + Real.log (l₀ x) - Real.log (l₀ (Dynamics.betaMap 2 x)) := by
    intro x hx
    have hx_eq := heig x hx
    rw [tiltedKoopmanOp_apply, id_eq] at hx_eq
    have hpos_fx : 0 < l₀ (Dynamics.betaMap 2 x) := by
      have hprod : 0 < Real.exp (-s₀ * x) * l₀ (Dynamics.betaMap 2 x) :=
        hx_eq.symm ▸ mul_pos (Real.exp_pos _) (hl₀_pos x hx)
      exact (pos_iff_pos_of_mul_pos hprod).mp (Real.exp_pos _)
    have hlog := congrArg Real.log hx_eq
    rw [Real.log_mul (Real.exp_ne_zero _) hpos_fx.ne',
      Real.log_mul (Real.exp_ne_zero _) (hl₀_pos x hx).ne', Real.log_exp, Real.log_exp] at hlog
    linarith
  have hb : ∀ {q : ℝ}, 0 ≤ q → q < 1 / 2 → Dynamics.betaMap 2 q = 2 * q := fun h0 h1 ↦ by
    rw [Dynamics.betaMap_apply]; exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hb' : ∀ {q : ℝ}, 1 / 2 ≤ q → q < 1 → Dynamics.betaMap 2 q = 2 * q - 1 := fun h0 h1 ↦ by
    rw [Dynamics.betaMap_apply]
    exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  have h13 : Dynamics.betaMap 2 (1 / 3) = 2 / 3 := by rw [hb (by norm_num) (by norm_num)]; norm_num
  have h23 : Dynamics.betaMap 2 (2 / 3) = 1 / 3 := by rw [hb' (by norm_num) (by norm_num)]; norm_num
  have h17 : Dynamics.betaMap 2 (1 / 7) = 2 / 7 := by rw [hb (by norm_num) (by norm_num)]; norm_num
  have h27 : Dynamics.betaMap 2 (2 / 7) = 4 / 7 := by rw [hb (by norm_num) (by norm_num)]; norm_num
  have h47 : Dynamics.betaMap 2 (4 / 7) = 1 / 7 := by rw [hb' (by norm_num) (by norm_num)]; norm_num
  have hc13 := hcob (1 / 3) ⟨by norm_num, by norm_num⟩; rw [h13] at hc13
  have hc23 := hcob (2 / 3) ⟨by norm_num, by norm_num⟩; rw [h23] at hc23
  have hc17 := hcob (1 / 7) ⟨by norm_num, by norm_num⟩; rw [h17] at hc17
  have hc27 := hcob (2 / 7) ⟨by norm_num, by norm_num⟩; rw [h27] at hc27
  have hc47 := hcob (4 / 7) ⟨by norm_num, by norm_num⟩; rw [h47] at hc47
  have hper2 : -s₀ = 2 * θ₀ := by linarith
  have hper3 : -s₀ = 3 * θ₀ := by linarith
  exact hs₀ (by linarith)

end DoublingMapExample

end Papers.arxiv_2304_13754
