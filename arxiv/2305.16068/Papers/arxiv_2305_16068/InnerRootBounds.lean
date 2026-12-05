/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Analysis.CoronaCauchyBeltrami.GleasonHardy
public import Papers.arxiv_2305_16068.AsymptoticBounds
public import Papers.arxiv_2305_16068.DegreeOneFormulas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Uniform Lower Bounds on OPA Roots for Inner Functions

This module formalizes Theorem `\label{rootsbddinnerf}` (`OPAs_ACT_I_FINAL.tex:953-998`) of
Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

1. **Boundary-value bridges for inner functions**:
   - `boundaryLp_ae_eq_innerRadialMap`: for `f : DiskHardySpace p` satisfying
     `Complex.IsInnerFunction f`, `(boundaryLp p f) θ = innerRadialMap f (circleChar θ)` a.e.,
     whence `‖(boundaryLp p f) θ‖ = 1` a.e. (`ae_norm_boundaryLp_eq_one_of_isInnerFunction`) and
     `‖f‖ = 1` (`norm_eq_one_of_isInnerFunction`).
   - `ae_norm_boundaryLp_eq_one_of_isInnerElement`: the corresponding boundary unimodularity for
     elements represented by `Complex.IsInnerElement` in `HInftyBanachAlg (ball 0 1)`.
2. **Vanishing negative Fourier moments**:
   - `integral_boundaryLp_mul_circleChar_pow_eq_zero` and
     `integral_boundaryLp_sq_mul_circleChar_pow_eq_zero`: $\int_{\mathbb{T}} f^2 z^k \, dm = 0$
     for all $k \ge 1$ whenever $|f^*| = 1$ a.e. on $\mathbb{T}$.
3. **Uniform root lower bound (`\label{rootsbddinnerf}`)**:
   - `exists_rho_ae_unit_boundary_opa_one_root_ge`: for any $1 < p < \infty$, there exists
     $\rho > 0$ depending only on $p$ such that every `f : DiskHardySpace p` with
     $\|f^*\| = 1$ a.e. and $f(0) \neq 0$ whose linear OPA $q_{1,p}[f](z) = a(z - w)$ satisfies
     $|w| \ge \rho$.
   - `exists_rho_inner_opa_one_root_ge` and `exists_rho_isInnerElement_opa_one_root_ge`:
     specializations to `Complex.IsInnerFunction` and `Complex.IsInnerElement`.
4. **Non-vacuity domain witness**:
   - `blaschkeFactor_half_inner_witness`: the Blaschke factor $b(z) = (z - 1/2)/(1 - z/2)$ in
     $H^4(\mathbb{D})$ satisfies `Complex.IsInnerFunction`, $b(0) \neq 0$, and has a genuine
     degree-one OPA $q_{1,4}[b](z) = a(z - w)$ with $a \neq 0$.

## Source correspondence

In `OPAs_ACT_I_FINAL.tex`, Section 5 (`\label{roots}`):
- Theorem `\label{rootsbddinnerf}` (L953–998): `exists_rho_inner_opa_one_root_ge`,
  `exists_rho_ae_unit_boundary_opa_one_root_ge`, `exists_rho_isInnerElement_opa_one_root_ge`.

## Formalization notes

In the proof of Theorem 5.13 at `OPAs_ACT_I_FINAL.tex:993-994`, the leading
coefficient of $(a C - B) / a$ is $1 + r = p / 2 > 0$ rather than $2 r$, and bounding
$|D| \le K_D$ directly handles all $1 < p < \infty$ including $p = 2$.
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

/-! ### Boundary Values of Inner Functions and Quadratic Moment Vanishing -/

section InnerBoundaryAndMoments

private lemma circleChar_eq_toCircle (θ : AddCircle (1 : ℝ)) :
    circleChar θ = (AddCircle.toCircle θ : ℂ) := by
  rw [circleChar_def, fourier_apply, one_zsmul]

private lemma unitCircleMeasure_eq_haar :
    PolydiscHardyCore.unitCircleMeasure = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ :=
  PolydiscHardyCore.unitCircleMeasure_def

private lemma lp_norm_eq_integral_rpow {p : ℝ} [Fact (1 ≤ p)]
    (g : Lp ℂ (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure) :
    ‖g‖ =
      (∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) ^
        (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hint_g : Integrable (fun θ ↦ ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p)
      PolydiscHardyCore.unitCircleMeasure := by
    have h0 := (Lp.memLp g).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h0
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable g), ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal
        (∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun θ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma boundaryLp_ae_eq_of_ae_radial_tendsto {p : ℝ} [Fact (1 ≤ p)]
    {f : DiskHardySpace p} {rad : AddCircle (1 : ℝ) → ℂ} {M : ℝ}
    (hf_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hae : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (rad θ))) :
    (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure] rad := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  let rn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrn_mem : ∀ n : ℕ, rn n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [rn]
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
    · dsimp [rn]; have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hpos; linarith
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hrn_mem n).2⟩
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rn] using tendsto_const_nhds.sub hinv
  have hrad_meas : AEStronglyMeasurable rad μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n θ ↦ f ((rn n : ℂ) * circleChar θ)) (fun n ↦ ?_)
      (hae.mono fun θ hθ ↦ hθ.comp hrn_tend)
    refine (f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      fun θ ↦ ?_).aestronglyMeasurable
    change (rn n : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_mem n).1,
      norm_circleChar, mul_one]
    exact (hrn_mem n).2
  have hrad_bd : ∀ᵐ θ ∂μ, ‖rad θ‖ ≤ M := hae.mono fun θ hθ ↦ by
    refine le_of_tendsto hθ.norm ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
    refine hf_bd _ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]
    exact hr.2
  have hrad_mem : MemLp rad (ENNReal.ofReal p) μ := MemLp.of_bound hrad_meas M hrad_bd
  let radLp : Lp ℂ (ENNReal.ofReal p) μ := hrad_mem.toLp rad
  have hlim_rad : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 radLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hint_zero : Tendsto (fun r : ℝ ↦
        ∫ θ, ‖((if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0 :
          Lp ℂ (ENNReal.ofReal p) μ) - radLp : Lp ℂ (ENNReal.ofReal p) μ) θ‖ ^ p ∂μ)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hcongr : (fun r : ℝ ↦
          ∫ θ, ‖((if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0 :
            Lp ℂ (ENNReal.ofReal p) μ) - radLp : Lp ℂ (ENNReal.ofReal p) μ) θ‖ ^ p ∂μ) =ᶠ[
            𝓝[<] (1 : ℝ)]
          fun r : ℝ ↦ ∫ θ, ‖f ((r : ℂ) * circleChar θ) - rad θ‖ ^ p ∂μ := by
        filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
        rw [dite_eq_left hr]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr.1 hr.2 f) radLp,
          radialSliceLp_ae_eq r hr.1 hr.2 f, hrad_mem.coeFn_toLp] with θ hsub hrad_r hrad_l
        rw [hsub, Pi.sub_apply, hrad_r, hrad_l]
      rw [tendsto_congr' hcongr, show (0 : ℝ) = ∫ _θ, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * M) ^ p) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
        have hc : Continuous fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleChar θ) :=
          f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
            change (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
        exact ((hc.aestronglyMeasurable.sub hrad_meas).norm.aemeasurable.pow_const
          p).aestronglyMeasurable
      · filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
        refine hrad_bd.mono fun θ hθ ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have hz : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
        have hsub : ‖f ((r : ℂ) * circleChar θ) - rad θ‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hf_bd _ hz])
        exact Real.rpow_le_rpow (norm_nonneg _) hsub hp0.le
      · filter_upwards [hae] with θ hθ
        have hsub0 : Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * circleChar θ) - rad θ‖)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa [sub_self] using (hθ.sub (tendsto_const_nhds (x := rad θ))).norm
        simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using
          ((Real.continuous_rpow_const hp0.le).tendsto 0).comp hsub0
    have hrpow := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp
      hint_zero
    rw [Function.comp_def, Real.zero_rpow (one_div_ne_zero hp0.ne')] at hrpow
    refine hrpow.congr' (Eventually.of_forall fun r ↦ ?_)
    exact (lp_norm_eq_integral_rpow _).symm
  have hlim_eq : boundaryLp p f = radLp :=
    tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p f) hlim_rad
  rw [hlim_eq]; exact hrad_mem.coeFn_toLp

private lemma ae_tendsto_of_isInnerFunction {p : ℝ} {f : DiskHardySpace p}
    (hf : IsInnerFunction (f : ℂ → ℂ)) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap (f : ℂ → ℂ) (circleChar θ))) ∧
      ‖innerRadialMap (f : ℂ → ℂ) (circleChar θ)‖ = 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 := ae_unitCircleMeasure_iff_ae_unitAddCircle.mp
    (hf.ae_tendsto_innerRadialMap.and hf.ae_norm_innerRadialMap_eq_one)
  have hvol : (volume : Measure UnitAddCircle) = PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hvol] at h1
  exact h1.mono fun θ hθ ↦ by simpa only [circleChar_eq_toCircle] using hθ

/-- For `f : DiskHardySpace p` satisfying `Complex.IsInnerFunction f`, the `L^p` boundary function
`boundaryLp p f` agrees a.e. with `θ ↦ innerRadialMap f (circleChar θ)`. -/
theorem boundaryLp_ae_eq_innerRadialMap {p : ℝ} [Fact (1 ≤ p)] {f : DiskHardySpace p}
    (hf : IsInnerFunction (f : ℂ → ℂ)) :
    (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ innerRadialMap (f : ℂ → ℂ) (circleChar θ) :=
  boundaryLp_ae_eq_of_ae_radial_tendsto (fun _ hz ↦ (hf.norm_lt_one hz).le)
    ((ae_tendsto_of_isInnerFunction hf).mono fun _ h ↦ h.1)

/-- If `f : DiskHardySpace p` satisfies `Complex.IsInnerFunction f`, then its boundary function
has norm `1` almost everywhere on the unit circle. -/
theorem ae_norm_boundaryLp_eq_one_of_isInnerFunction {p : ℝ} [Fact (1 ≤ p)]
    {f : DiskHardySpace p} (hf : IsInnerFunction (f : ℂ → ℂ)) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1 := by
  filter_upwards [boundaryLp_ae_eq_innerRadialMap hf, ae_tendsto_of_isInnerFunction hf]
    with θ h1 h2
  rw [h1, h2.2]

/-- If `f : DiskHardySpace p` is represented on `ball 0 1` by an inner element
`B : HInftyBanachAlg (ball 0 1)` (`Complex.IsInnerElement B`), then `‖boundaryLp p f θ‖ = 1`
almost everywhere on the unit circle. -/
theorem ae_norm_boundaryLp_eq_one_of_isInnerElement {p : ℝ} [Fact (1 ≤ p)]
    {f : DiskHardySpace p} {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B)
    (hfB : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), f z = B.1 ⟨z, hz⟩) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hvol : (volume : Measure UnitAddCircle) = PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  let rad : AddCircle (1 : ℝ) → ℂ := fun θ ↦ radialBoundaryValue B θ
  have hae_lim : ∀ᵐ θ ∂μ, Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (rad θ)) ∧ ‖rad θ‖ = 1 := by
    rw [show μ = (volume : Measure UnitAddCircle) from hvol.symm]
    refine hB.2.mono fun θ ⟨L, hL, hLn⟩ ↦ ?_
    have hrad_eq : rad θ = L := hL.radialBoundaryValue_eq
    have htend : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      refine (hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      have hm : (r : ℂ) * (AddCircle.toCircle θ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
        exact hr.2
      have hm' : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
        simpa only [circleChar_eq_toCircle] using hm
      rw [bcfZeroExtend_of_mem B.1 hm, hfB _ hm']
      congr 1; apply Subtype.ext; simp [circleChar_eq_toCircle]
    exact ⟨hrad_eq.symm ▸ htend, hrad_eq.symm ▸ hLn⟩
  have hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦ by
    rw [hfB z hz]
    exact (BoundedContinuousFunction.norm_coe_le_norm B.1 _).trans hB.norm_le_one
  have hcoe := boundaryLp_ae_eq_of_ae_radial_tendsto hbd
    (hae_lim.mono fun _ h ↦ h.1)
  filter_upwards [hcoe, hae_lim] with θ h1 h2
  rw [h1, h2.2]

/-- If `‖(boundaryLp p f : AddCircle 1 → ℂ) θ‖ = 1` a.e., then `‖f‖ = 1` in
`DiskHardySpace p`. -/
theorem norm_eq_one_of_ae_norm_boundaryLp_eq_one {p : ℝ} [Fact (1 ≤ p)] {f : DiskHardySpace p}
    (hf : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1) : ‖f‖ = 1 := by
  rw [← (boundaryLp p).norm_map f, lp_norm_eq_integral_rpow (boundaryLp p f)]
  have hint : ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
      ∂PolydiscHardyCore.unitCircleMeasure = 1 := by
    calc ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure
        = ∫ _θ, (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_congr_ae (hf.mono fun θ hθ ↦ by dsimp only; rw [hθ, Real.one_rpow])
      _ = 1 := by simp [MeasureTheory.probReal_univ]
  rw [hint, Real.one_rpow]

/-- If `f : DiskHardySpace p` satisfies `Complex.IsInnerFunction f`, then `‖f‖ = 1`. -/
theorem norm_eq_one_of_isInnerFunction {p : ℝ} [Fact (1 ≤ p)] {f : DiskHardySpace p}
    (hf : IsInnerFunction (f : ℂ → ℂ)) : ‖f‖ = 1 :=
  norm_eq_one_of_ae_norm_boundaryLp_eq_one (ae_norm_boundaryLp_eq_one_of_isInnerFunction hf)

private lemma integral_circleChar_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ : AddCircle (1 : ℝ), circleChar θ ^ k ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-(k : ℤ))
  rw [Pi.single_eq_of_ne (by omega)] at hfc
  rw [unitCircleMeasure_eq_haar]
  simpa [fourierCoeff, circleChar_pow, fourier_neg, neg_neg, smul_eq_mul] using hfc

/-- Positive Fourier moments vanish for every `g : DiskHardySpace p`:
`∫ θ, (boundaryLp p g θ) * circleChar θ ^ k = 0` for all `k ≥ 1`. -/
theorem integral_boundaryLp_mul_circleChar_pow_eq_zero {p : ℝ} [Fact (1 ≤ p)]
    (g : DiskHardySpace p) {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ, (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ * circleChar θ ^ k
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  let χ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ circleChar θ ^ k
  have hχ_norm : ∀ θ, ‖χ θ‖ = 1 := fun θ ↦ by simp [χ, norm_circleChar]
  have hχ_cont : Continuous χ := continuous_circleChar.pow k
  let φ : DiskHardySpace p → ℂ := fun h ↦ ∫ θ, (boundaryLp p h : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro h ε hε
    refine ⟨ε, hε, fun {h'} hh' ↦ ?_⟩
    rw [dist_eq_norm] at hh' ⊢
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out
    have hint : ∀ u : DiskHardySpace p,
        Integrable (fun θ ↦ (boundaryLp p u : AddCircle (1 : ℝ) → ℂ) θ * χ θ) μ := fun u ↦
      ((Lp.memLp (boundaryLp p u)).integrable hq1).norm.mono'
        (((Lp.memLp (boundaryLp p u)).aestronglyMeasurable).mul hχ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, mul_one])
    rw [show φ h' - φ h = ∫ θ, ((boundaryLp p h' : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
        (boundaryLp p h : AddCircle (1 : ℝ) → ℂ) θ * χ θ) ∂μ from
      (integral_sub (hint h') (hint h)).symm]
    calc ‖∫ θ, ((boundaryLp p h' : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
            (boundaryLp p h : AddCircle (1 : ℝ) → ℂ) θ * χ θ) ∂μ‖
        ≤ ∫ θ, ‖(boundaryLp p h' : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
            (boundaryLp p h : AddCircle (1 : ℝ) → ℂ) θ * χ θ‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ θ, ‖((boundaryLp p (h' - h) : Lp ℂ (ENNReal.ofReal p) μ) :
            AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (boundaryLp p h') (boundaryLp p h)] with θ hsub
          rw [map_sub, hsub, Pi.sub_apply, ← sub_mul, norm_mul, hχ_norm, mul_one]
      _ = (eLpNorm (boundaryLp p (h' - h)) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ ‖boundaryLp p (h' - h)‖ := by
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
      _ = ‖h' - h‖ := (boundaryLp p).norm_map _
      _ < ε := hh'
  have hφ_mon : ∀ n : ℕ, φ (monomial p n) = 0 := fun n ↦ by
    have hae : (boundaryLp p (monomial p n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ]
        fun θ ↦ circleChar θ ^ n := by
      have hpoly : polyToHardy p (X ^ n) = monomial p n := by
        ext z hz; simp [polyToHardy_apply_of_mem, monomial_apply_of_mem, hz]
      simpa [hpoly] using boundaryLp_polyToHardy_ae_eq (p := p) (X ^ n)
    have hint_eq : φ (monomial p n) = ∫ θ, circleChar θ ^ (n + k) ∂μ := by
      refine integral_congr_ae (hae.mono fun θ hθ ↦ ?_)
      simp only [χ]; rw [hθ, pow_add]
    rw [hint_eq]
    exact integral_circleChar_pow_eq_zero (by omega)
  have hφ_span : ∀ h ∈ (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardySpace p)),
      φ h = 0 := by
    intro h hh
    change h ∈ Submodule.span ℂ (Set.range (monomial p)) at hh
    induction hh using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨n, rfl⟩; exact hφ_mon n
    | zero =>
      dsimp [φ]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) μ] with θ hθ
      rw [map_zero, hθ, Pi.zero_apply, zero_mul]
    | add x y _ _ hx hy =>
      have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out
      have hint : ∀ u : DiskHardySpace p,
          Integrable (fun θ ↦ (boundaryLp p u : AddCircle (1 : ℝ) → ℂ) θ * χ θ) μ := fun u ↦
        ((Lp.memLp (boundaryLp p u)).integrable hq1).norm.mono'
          (((Lp.memLp (boundaryLp p u)).aestronglyMeasurable).mul hχ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, mul_one])
      have hadd : φ (x + y) = φ x + φ y := by
        dsimp [φ]; rw [← integral_add (hint x) (hint y)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (boundaryLp p x) (boundaryLp p y)] with θ hθ
        rw [map_add, hθ, Pi.add_apply, add_mul]
      rw [hadd, hx, hy, add_zero]
    | smul c x _ hx =>
      have hsmul : φ (c • x) = c * φ x := by
        dsimp [φ]; rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (boundaryLp p x)] with θ hθ
        rw [map_smul, hθ, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsmul, hx, mul_zero]
  exact closure_minimal (fun h hh ↦ hφ_span h hh) (isClosed_eq hφ_cont continuous_const)
    (dense_span_monomial p g)

/-- If `‖(boundaryLp p f : AddCircle 1 → ℂ) θ‖ = 1` a.e., then all positive Fourier moments of
`(boundaryLp p f) ^ 2` vanish: `∫ θ, circleChar θ ^ k * (boundaryLp p f θ) ^ 2 = 0` for
`1 ≤ k`. -/
theorem integral_boundaryLp_sq_mul_circleChar_pow_eq_zero {p : ℝ} [Fact (1 ≤ p)]
    {f : DiskHardySpace p}
    (hf : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ, circleChar θ ^ k * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ ^ 2
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
  have hv_mem2 : MemLp v 2 AddCircle.haarAddCircle := by
    rw [← unitCircleMeasure_eq_haar]
    exact MemLp.of_bound (Lp.aestronglyMeasurable (boundaryLp p f)) 1 (hf.mono fun _ h ↦ h.le)
  have hneg : ∀ m : ℤ, m < 0 → fourierCoeff v m = 0 := fun m hm ↦ by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hn_pos : 1 ≤ n := by omega
    have hm_eq : -m = (n : ℤ) := hn
    rw [fourierCoeff, ← unitCircleMeasure_eq_haar]
    have hcongr : (fun θ : AddCircle (1 : ℝ) ↦ (fourier (T := 1) (-m) θ : ℂ) • v θ) =
        fun θ ↦ v θ * circleChar θ ^ n := funext fun θ ↦ by
      rw [hm_eq, smul_eq_mul, ← circleChar_pow, mul_comm]
    rw [hcongr]
    exact integral_boundaryLp_mul_circleChar_pow_eq_zero f hn_pos
  have hsq_zero := MemLp.fourierCoeff_mul_eq_zero_of_lt_add hv_mem2 hv_mem2
    (a := 0) (b := 0) (n := -(k : ℤ)) hneg hneg (by omega)
  rw [fourierCoeff, ← unitCircleMeasure_eq_haar, neg_neg] at hsq_zero
  have hcongr : (fun θ : AddCircle (1 : ℝ) ↦ (fourier (T := 1) (k : ℤ) θ : ℂ) • (v * v) θ) =
      fun θ ↦ circleChar θ ^ k * v θ ^ 2 := funext fun θ ↦ by
    rw [smul_eq_mul, ← circleChar_pow, Pi.mul_apply, sq]
  rwa [hcongr] at hsq_zero

end InnerBoundaryAndMoments

/-! ### Second-Order Expansion of $|1 - u|^{p-2}$ and Inner Function Root Bound -/

section SecondOrderExpansion

private lemma rpow_one_add_second_order_bound (q : ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ),
      |(1 + t) ^ (q / 2) - 1 - (q / 2) * t| ≤ C₂ * t ^ 2 := by
  let e : ℝ := q / 2 - 2
  let M : ℝ := max ((1 / 4 : ℝ) ^ e) ((9 / 4 : ℝ) ^ e)
  let C₂ : ℝ := |q / 2 * (q / 2 - 1)| * M
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C₂, mul_nonneg (abs_nonneg _) hM_nn, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ (q / 2) - 1 - (q / 2) * s
  let g' : ℝ → ℝ := fun s ↦ (q / 2) * ((1 + s) ^ (q / 2 - 1) - 1)
  let g'' : ℝ → ℝ := fun s ↦ (q / 2 * (q / 2 - 1)) * (1 + s) ^ e
  have hbound : ∀ u ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ), |g'' u| ≤ C₂ := fun u hu ↦ by
    have hu1 : (1 / 4 : ℝ) ≤ 1 + u := by linarith [hu.1]
    have hu2 : 1 + u ≤ 9 / 4 := by linarith [hu.2]
    have hpos : 0 < 1 + u := by linarith
    have hrpow_nn : 0 ≤ (1 + u) ^ e := Real.rpow_nonneg hpos.le e
    have hrpow_le : (1 + u) ^ e ≤ M := by
      rcases le_or_gt 0 e with he | he
      · exact (Real.rpow_le_rpow hpos.le hu2 he).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu1 he.le).trans (le_max_left _ _)
    calc |g'' u| = |q / 2 * (q / 2 - 1)| * |(1 + u) ^ e| := abs_mul _ _
      _ = |q / 2 * (q / 2 - 1)| * (1 + u) ^ e := by rw [abs_of_nonneg hrpow_nn]
      _ ≤ |q / 2 * (q / 2 - 1)| * M := mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
  have hg_cont : ContinuousOn g (Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const)
      (continuousOn_const.mul continuousOn_id)
    refine (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx ↦ ?_)
    left; linarith [hx.1]
  have hg'_cont : ContinuousOn g' (Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
    refine (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx ↦ ?_)
    left; linarith [hx.1]
  have hg_deriv : ∀ u ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ), HasDerivAt g (g' u) u := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have h1 : HasDerivAt (fun s ↦ (1 + s) ^ (q / 2)) (q / 2 * (1 + u) ^ (q / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).rpow_const (Or.inl hpos.ne')
    simpa [g, g', mul_sub] using
      (h1.sub_const 1).fun_sub ((hasDerivAt_id u).const_mul (q / 2))
  have hg'_deriv : ∀ u ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ), HasDerivAt g' (g'' u) u := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have h1 : HasDerivAt (fun s ↦ (1 + s) ^ (q / 2 - 1))
        ((q / 2 - 1) * (1 + u) ^ (q / 2 - 1 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).rpow_const (Or.inl hpos.ne')
    simpa [g', g'', e, mul_assoc, show q / 2 - 1 - 1 = q / 2 - 2 by ring] using
      (h1.sub_const 1).const_mul (q / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hsub1 : Set.Icc t 0 ⊆ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ) :=
      fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.trans (by norm_num)⟩
    obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope g g' hlt (hg_cont.mono hsub1)
      (fun x hx ↦ hg_deriv x (hsub1 (Set.Ioo_subset_Icc_self hx)))
    have hsub2 : Set.Icc c₁ 0 ⊆ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ) :=
      fun x hx ↦ hsub1 ⟨hc₁.1.le.trans hx.1, hx.2⟩
    obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁.2 (hg'_cont.mono hsub2)
      (fun x hx ↦ hg'_deriv x (hsub2 (Set.Ioo_subset_Icc_self hx)))
    rw [hg0, zero_sub, eq_div_iff (sub_pos.mpr hlt).ne'] at hs1
    rw [hg'0, zero_sub, eq_div_iff (sub_pos.mpr hc₁.2).ne'] at hs2
    have hgt_eq : g t = g'' c₂ * c₁ * t := by linear_combination hs1 + t * hs2
    have hc₁_abs : |c₁| ≤ |t| := by
      rw [abs_of_neg hc₁.2, abs_of_neg hlt]; linarith [hc₁.1]
    calc |g t| = |g'' c₂| * |c₁| * |t| := by rw [hgt_eq, abs_mul, abs_mul]
      _ ≤ C₂ * |t| * |t| := by
          gcongr; exact hbound c₂ (hsub2 (Set.Ioo_subset_Icc_self hc₂))
      _ = C₂ * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp
  · have hsub1 : Set.Icc 0 t ⊆ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ) :=
      fun x hx ↦ ⟨(by norm_num : (-3 / 4 : ℝ) ≤ 0).trans hx.1, hx.2.trans ht.2⟩
    obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope g g' hgt (hg_cont.mono hsub1)
      (fun x hx ↦ hg_deriv x (hsub1 (Set.Ioo_subset_Icc_self hx)))
    have hsub2 : Set.Icc 0 c₁ ⊆ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ) :=
      fun x hx ↦ hsub1 ⟨hx.1, hx.2.trans hc₁.2.le⟩
    obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁.1 (hg'_cont.mono hsub2)
      (fun x hx ↦ hg'_deriv x (hsub2 (Set.Ioo_subset_Icc_self hx)))
    rw [hg0, sub_zero, eq_div_iff (sub_pos.mpr hgt).ne'] at hs1
    rw [hg'0, sub_zero, eq_div_iff (sub_pos.mpr hc₁.1).ne'] at hs2
    have hgt_eq : g t = g'' c₂ * c₁ * t := by linear_combination -hs1 - t * hs2
    have hc₁_abs : |c₁| ≤ |t| := by
      rw [abs_of_pos hc₁.1, abs_of_pos hgt]; linarith [hc₁.2]
    calc |g t| = |g'' c₂| * |c₁| * |t| := by rw [hgt_eq, abs_mul, abs_mul]
      _ ≤ C₂ * |t| * |t| := by
          gcongr; exact hbound c₂ (hsub2 (Set.Ioo_subset_Icc_self hc₂))
      _ = C₂ * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma norm_sub_one_rpow_expansion (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
      ‖((‖u - 1‖ ^ q : ℝ) : ℂ) - (1 - ((q / 2 : ℝ) : ℂ) * u - ((q / 2 : ℝ) : ℂ) * star u)‖ ≤
        K * ‖u‖ ^ 2 := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := rpow_one_add_second_order_bound q
  refine ⟨|q| / 2 + 9 * C₂, by positivity, fun u hu ↦ ?_⟩
  set t : ℝ := -2 * u.re + ‖u‖ ^ 2
  have hre_le : u.re ≤ 1 / 2 := (le_abs_self u.re).trans ((Complex.abs_re_le_norm u).trans hu)
  have hre_ge : -1 / 2 ≤ u.re := by
    have := neg_le_of_abs_le ((Complex.abs_re_le_norm u).trans hu); linarith
  have hnorm_sq_eq : ‖u - 1‖ ^ 2 = 1 + t := by
    dsimp [t]
    rw [← norm_neg (u - 1), neg_sub, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have ht_mem : t ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4 : ℝ) := by
    have h1 : 1 / 4 ≤ 1 + t := by
      rw [← hnorm_sq_eq]
      have htri : 1 / 2 ≤ ‖u - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) u; rw [norm_one, norm_sub_rev] at this; linarith
      nlinarith
    have h2 : t ≤ 5 / 4 := by
      have : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
      dsimp [t]; linarith
    exact ⟨by linarith, h2⟩
  have hrpow_eq : ‖u - 1‖ ^ q = (1 + t) ^ (q / 2) := by
    rw [← hnorm_sq_eq, ← Real.rpow_natCast ‖u - 1‖ 2, ← Real.rpow_mul (norm_nonneg _),
      Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero]
  have hre_sum : u + star u = ((2 * u.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hdiff_eq : ((‖u - 1‖ ^ q : ℝ) : ℂ) -
      (1 - ((q / 2 : ℝ) : ℂ) * u - ((q / 2 : ℝ) : ℂ) * star u) =
      (((1 + t) ^ (q / 2) - 1 - (q / 2) * t + (q / 2) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) - ((q / 2 : ℝ) : ℂ) * u - ((q / 2 : ℝ) : ℂ) * star u =
        ((1 - (q / 2) * (2 * u.re) : ℝ) : ℂ) := by
      rw [sub_sub, ← mul_add, hre_sum, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub]
    rw [h1, hrpow_eq, ← Complex.ofReal_sub]
    congr 1; dsimp [t]; ring
  have ht_abs : |t| ≤ 3 * ‖u‖ := by
    have h1 : |t| ≤ 2 * |u.re| + ‖u‖ ^ 2 := by
      calc |t| = |-2 * u.re + ‖u‖ ^ 2| := rfl
        _ ≤ |-2 * u.re| + |‖u‖ ^ 2| := abs_add_le _ _
        _ = 2 * |u.re| + ‖u‖ ^ 2 := by
            rw [abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg ‖u‖)]
    have h2 : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    have h3 : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
    linarith
  have ht_sq : t ^ 2 ≤ 9 * ‖u‖ ^ 2 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t, norm_nonneg u]
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  calc |(1 + t) ^ (q / 2) - 1 - q / 2 * t + q / 2 * ‖u‖ ^ 2|
      ≤ |(1 + t) ^ (q / 2) - 1 - q / 2 * t| + |q / 2 * ‖u‖ ^ 2| := abs_add_le _ _
    _ ≤ C₂ * t ^ 2 + (|q| / 2) * ‖u‖ ^ 2 := by
        refine add_le_add (hC₂ t ht_mem) ?_
        rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg ‖u‖)]
    _ ≤ C₂ * (9 * ‖u‖ ^ 2) + (|q| / 2) * ‖u‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ht_sq hC₂_nn) le_rfl
    _ = (|q| / 2 + 9 * C₂) * ‖u‖ ^ 2 := by ring

/-- **Theorem (`\label{rootsbddinnerf}`, boundary-unimodular form)**: for any $1 < p < \infty$,
there exists $\rho > 0$ depending only on $p$ such that every `f : DiskHardySpace p` with
`‖boundaryLp p f θ‖ = 1` a.e. and `f 0 ≠ 0` whose linear OPA is `opa p 1 f = C a * (X - C w)`
satisfies `ρ ≤ ‖w‖`. -/
theorem exists_rho_ae_unit_boundary_opa_one_root_ge {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace p) (a w : ℂ),
      (∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ = 1) →
      f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ρ ≤ ‖w‖ := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  obtain ⟨K_E, hKE_nn, hKE⟩ := norm_sub_one_rpow_expansion (p - 2)
  let r : ℝ := (p - 2) / 2
  let K_D : ℝ := max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))
  have hKD_pos : 0 < K_D := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  let M₁ : ℝ := 2 * |p - 2| + 8 * K_E + 1
  have hM₁_pos : 0 < M₁ := by positivity
  let ε₀ : ℝ := min (1 / 4 : ℝ) (p / (4 * M₁))
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_half, hδ_small⟩ :=
    exists_delta_norm_opa_one_and_leading_le hp (ε := ε₀ / 2) (half_pos hε₀_pos)
  refine ⟨min δ (p / (4 * K_D)), lt_min hδ_pos (by positivity), fun f a w hunit hf0 hQ ↦ ?_⟩
  by_contra hw_lt
  push Not at hw_lt
  have hw_δ : ‖w‖ < δ := hw_lt.trans_le (min_le_left _ _)
  have hw_kd : ‖w‖ < p / (4 * K_D) := hw_lt.trans_le (min_le_right _ _)
  have hw_half : ‖w‖ < 1 / 2 := hw_δ.trans_le hδ_half
  have hf1 : ‖f‖ = 1 := norm_eq_one_of_ae_norm_boundaryLp_eq_one hunit
  have ha_ne : a ≠ 0 := leading_ne_zero_of_opa_one_eq hp hf0 hQ
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  obtain ⟨_, ha_le'⟩ := hδ_small f a w hf1 hQ hw_δ
  have ha_le : ‖a‖ ≤ ε₀ := by linarith
  have ha_quarter : ‖a‖ ≤ 1 / 4 := ha_le.trans (min_le_left _ _)
  have ha_m1 : ‖a‖ ≤ p / (4 * M₁) := ha_le.trans (min_le_right _ _)
  set Q : ℂ[X] := opa p 1 f
  set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
  set q : AddCircle (1 : ℝ) → ℂ := fun θ ↦ Q.eval (circleChar θ) * v θ
  have hQ_bd : ∀ θ : AddCircle (1 : ℝ), ‖Q.eval (circleChar θ)‖ ≤ 2 * ‖a‖ := fun θ ↦ by
    rw [hQ]; simp only [eval_mul, eval_sub, eval_C, eval_X, norm_mul]
    have hsub : ‖circleChar θ - w‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_circleChar]; linarith)
    exact (mul_le_mul_of_nonneg_left hsub ha_pos.le).trans_eq (mul_comm _ _)
  have hq_ae : ∀ᵐ θ ∂μ, ‖q θ‖ ≤ 2 * ‖a‖ ∧ ‖q θ‖ ≤ 1 / 2 :=
    hunit.mono fun θ hθ ↦ by
      have hq1 : ‖q θ‖ ≤ 2 * ‖a‖ := by
        dsimp [q]; rw [norm_mul, hθ, mul_one]; exact hQ_bd θ
      exact ⟨hq1, hq1.trans (by linarith)⟩
  have hpow_le_KD : ∀ᵐ θ ∂μ, ‖q θ - 1‖ ^ (p - 2) ≤ K_D :=
    hq_ae.mono fun θ hqθ ↦ by
      have hlow : 1 / 2 ≤ ‖q θ - 1‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (q θ)
        rw [norm_one, norm_sub_rev] at htri; linarith [hqθ.2]
      have hup : ‖q θ - 1‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hqθ.2])
      rcases le_or_gt 0 (p - 2) with hp2 | hp2
      · exact (Real.rpow_le_rpow (norm_nonneg _) hup hp2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlow hp2.le).trans (le_max_left _ _)
  have hq_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦ Q.eval (circleChar θ) :=
    Q.continuous.comp continuous_circleChar
  have hv_meas := Lp.aestronglyMeasurable (boundaryLp p f)
  have hu_ae : (fun θ : AddCircle (1 : ℝ) ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
      DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ)) =ᵐ[μ]
      fun θ ↦ ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub (boundaryLp p (polyMulHardy p f Q))
        (boundaryLp p (DiskHardySpace.monomial p 0)),
      boundaryLp_polyMulHardy_ae_eq f Q, boundaryLp_monomial_zero_ae_eq (p := p)]
      with θ hsub hQθ h1θ
    rw [map_sub, hsub, Pi.sub_apply, hQθ, h1θ]
  have hint_opa : IntegrableOpaOneInt p f Q := by
    rw [integrableOpaOneInt_def]
    have hpow_meas : AEStronglyMeasurable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
    have h1 : Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        star (v θ)) μ := by
      refine (integrable_const K_D).mono' (hpow_meas.mul hv_meas.star) ?_
      filter_upwards [hu_ae, hpow_le_KD, hunit] with θ hθ hkd hvθ
      rw [hθ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star, hvθ, mul_one]
      exact hkd
    have h3 : Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) μ := by
      refine (integrable_const K_D).mono'
        (hpow_meas.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hv_meas.norm.pow 2)))
        ?_
      filter_upwards [hu_ae, hpow_le_KD, hunit] with θ hθ hkd hvθ
      rw [hθ, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (sq_nonneg _), hvθ, one_pow, mul_one]
      exact hkd
    refine ⟨h1, ?_, h3, ?_⟩
    · rw [show (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
          DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
          star (circleChar θ * v θ)) =
          fun θ ↦ star (circleChar θ) * (((‖(boundaryLp p (polyMulHardy p f Q -
            DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
            star (v θ)) from funext fun θ ↦ by rw [star_mul]; ring]
      exact h1.bdd_mul continuous_circleChar.star.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by rw [norm_star, norm_circleChar])
    · rw [show (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
          DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
          star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) =
          fun θ ↦ star (circleChar θ) * (((‖(boundaryLp p (polyMulHardy p f Q -
            DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
            (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) from funext fun θ ↦ by ring]
      exact h3.bdd_mul continuous_circleChar.star.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by rw [norm_star, norm_circleChar])
  have hint_opa' := (integrableOpaOneInt_def f Q).mp hint_opa
  have hsys := opaOneInt_system hp f hQ hint_opa
  set C_val := opaOneIntC p f Q
  set B_val := opaOneIntB p f Q
  set D_val := opaOneIntD p f Q
  let E : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - (1 - (r : ℂ) * q θ - (r : ℂ) * star (q θ))
  have hE_ae : ∀ᵐ θ ∂μ, ‖E θ‖ ≤ 4 * K_E * ‖a‖ ^ 2 := hq_ae.mono fun θ hqθ ↦ by
    have hke := hKE (q θ) hqθ.2
    have hrc : ((r : ℝ) : ℂ) = (((p - 2) / 2 : ℝ) : ℂ) := rfl
    rw [← hrc] at hke
    have hsq : ‖q θ‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by nlinarith [hqθ.1, norm_nonneg (q θ), norm_nonneg a]
    exact hke.trans (by nlinarith [hsq, hKE_nn])
  have hC_sub_one : ‖C_val - 1‖ ≤ (2 * |p - 2| + 4 * K_E) * ‖a‖ := by
    have hint1 : Integrable (fun θ ↦ ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ)) μ := by
      refine hint_opa'.2.2.1.congr ?_
      filter_upwards [hu_ae, hunit] with θ hθ hvθ
      rw [hθ, hvθ, one_pow, Complex.ofReal_one, mul_one]
    have hC_eq : C_val = ∫ θ, ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) ∂μ := by
      dsimp only [C_val]; rw [opaOneIntC_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hunit] with θ hθ hvθ
      rw [hθ, hvθ, one_pow, Complex.ofReal_one, mul_one]
    have hC_one_eq : C_val - 1 = ∫ θ, (((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - 1) ∂μ := by
      rw [hC_eq, integral_sub hint1 (integrable_const (1 : ℂ)), integral_const,
        MeasureTheory.probReal_univ, one_smul]
    rw [hC_one_eq]
    have hint_diff : Integrable (fun θ ↦ ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - 1) μ :=
      hint1.sub (integrable_const 1)
    calc ‖∫ θ, (((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - 1) ∂μ‖
        ≤ ∫ θ, ‖((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - 1‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ, (2 * |p - 2| + 4 * K_E) * ‖a‖ ∂μ := by
          refine integral_mono_ae hint_diff.norm (integrable_const _) ?_
          filter_upwards [hq_ae, hE_ae] with θ hqθ hEθ
          have hid : ((‖q θ - 1‖ ^ (p - 2) : ℝ) : ℂ) - 1 =
              E θ - (r : ℂ) * q θ - (r : ℂ) * star (q θ) := by
            dsimp [E]; ring
          have hr_norm : ‖(r : ℂ)‖ = |p - 2| / 2 := by
            dsimp [r]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
          have hE1 : ‖E θ‖ ≤ 4 * K_E * ‖a‖ := by
            have ha_sq : ‖a‖ ^ 2 ≤ ‖a‖ := by nlinarith [ha_quarter, norm_nonneg a]
            nlinarith [hEθ, ha_sq, hKE_nn]
          rw [hid]
          calc ‖E θ - (r : ℂ) * q θ - (r : ℂ) * star (q θ)‖
              ≤ ‖E θ - (r : ℂ) * q θ‖ + ‖(r : ℂ) * star (q θ)‖ := norm_sub_le _ _
            _ ≤ ‖E θ‖ + ‖(r : ℂ) * q θ‖ + ‖(r : ℂ) * star (q θ)‖ :=
                add_le_add (norm_sub_le _ _) le_rfl
            _ = ‖E θ‖ + 2 * (‖(r : ℂ)‖ * ‖q θ‖) := by
                simp only [norm_mul, norm_star]; ring
            _ ≤ 4 * K_E * ‖a‖ + 2 * ((|p - 2| / 2) * (2 * ‖a‖)) := by
                rw [hr_norm]; exact add_le_add hE1 (by gcongr; exact hqθ.1)
            _ = (2 * |p - 2| + 4 * K_E) * ‖a‖ := by ring
      _ = (2 * |p - 2| + 4 * K_E) * ‖a‖ := by simp [MeasureTheory.probReal_univ]
  have hB_add_ra : ‖B_val + (r : ℂ) * a‖ ≤ 4 * K_E * ‖a‖ ^ 2 := by
    have hv_mem2 : MemLp v 2 μ := MemLp.of_bound hv_meas 1 (hunit.mono fun _ h ↦ h.le)
    have hq_meas : AEStronglyMeasurable q μ := hq_cont.aestronglyMeasurable.mul hv_meas
    have hzv_meas : AEStronglyMeasurable (fun θ ↦ star (circleChar θ * v θ)) μ :=
      (continuous_circleChar.aestronglyMeasurable.mul hv_meas).star
    have hi_sz : Integrable (fun θ ↦ star (circleChar θ * v θ)) μ :=
      (integrable_const (1 : ℝ)).mono' hzv_meas (hunit.mono fun θ hθ ↦ by
        rw [norm_star, norm_mul, norm_circleChar, hθ, mul_one])
    have hi_qz : Integrable (fun θ ↦ q θ * star (circleChar θ * v θ)) μ :=
      (integrable_const (2 * ‖a‖)).mono' (hq_meas.mul hzv_meas)
        (hq_ae.and hunit |>.mono fun θ ⟨hqθ, hvθ⟩ ↦ by
          have hzv : ‖circleChar θ * v θ‖ = 1 := by rw [norm_mul, norm_circleChar, hvθ, mul_one]
          rw [norm_mul, norm_star, hzv, mul_one]; exact hqθ.1)
    have hi_sqz : Integrable (fun θ ↦ star (q θ) * star (circleChar θ * v θ)) μ :=
      (integrable_const (2 * ‖a‖)).mono' (hq_meas.star.mul hzv_meas)
        (hq_ae.and hunit |>.mono fun θ ⟨hqθ, hvθ⟩ ↦ by
          have hzv : ‖circleChar θ * v θ‖ = 1 := by rw [norm_mul, norm_circleChar, hvθ, mul_one]
          rw [norm_mul, norm_star, norm_star, hzv, mul_one]; exact hqθ.1)
    have ht1' : ∫ θ, star (circleChar θ * v θ) ∂μ = 0 := by
      have h0 : ∫ θ, circleChar θ * v θ ∂μ = 0 := by
        simpa [mul_comm] using integral_boundaryLp_mul_circleChar_pow_eq_zero f (k := 1) le_rfl
      simpa [Complex.star_def, h0] using
        (integral_conj (f := fun θ ↦ circleChar θ * v θ) (μ := μ))
    have ht2 : ∫ θ, q θ * star (circleChar θ * v θ) ∂μ = a := by
      have hcongr : (fun θ ↦ q θ * star (circleChar θ * v θ)) =ᵐ[μ]
          fun θ ↦ a - (a * w) * star (circleChar θ) := hunit.mono fun θ hθ ↦ by
        dsimp [q]; rw [hQ]
        simp only [eval_mul, eval_sub, eval_C, eval_X, map_mul]
        have hv1 : v θ * starRingEnd ℂ (v θ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; norm_num
        have hz1 : circleChar θ * starRingEnd ℂ (circleChar θ) = 1 := by
          rw [← Complex.star_def, ← circleChar_inv, mul_inv_cancel₀ (circleChar_ne_zero θ)]
        calc a * (circleChar θ - w) * v θ *
              (starRingEnd ℂ (circleChar θ) * starRingEnd ℂ (v θ))
            = a * (circleChar θ * starRingEnd ℂ (circleChar θ)) * (v θ * starRingEnd ℂ (v θ)) -
              (a * w) * starRingEnd ℂ (circleChar θ) * (v θ * starRingEnd ℂ (v θ)) := by ring
          _ = a - (a * w) * starRingEnd ℂ (circleChar θ) := by rw [hz1, hv1]; ring
      have hi_awz : Integrable (fun θ ↦ (a * w) * star (circleChar θ)) μ :=
        ((continuous_star.comp continuous_circleChar).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (a * w)
      rw [integral_congr_ae hcongr, integral_sub (integrable_const a) hi_awz,
        integral_const, MeasureTheory.probReal_univ, one_smul, integral_const_mul]
      have hstar_z : ∫ θ : AddCircle (1 : ℝ), star (circleChar θ) ∂μ = 0 := by
        have h0 : ∫ θ : AddCircle (1 : ℝ), circleChar θ ∂μ = 0 := by
          simpa using integral_circleChar_pow_eq_zero (k := 1) le_rfl
        simpa [Complex.star_def, h0] using (integral_conj (f := circleChar) (μ := μ))
      rw [hstar_z, mul_zero, sub_zero]
    have ht3 : ∫ θ, star (q θ) * star (circleChar θ * v θ) ∂μ = 0 := by
      have hrew : (fun θ ↦ star (q θ) * star (circleChar θ * v θ)) =
          fun θ ↦ star (a * (circleChar θ ^ 2 * v θ ^ 2) -
            (a * w) * (circleChar θ * v θ ^ 2)) := by
        funext θ; dsimp [q]; rw [hQ]
        simp only [eval_mul, eval_sub, eval_C, eval_X, map_sub, map_mul, map_pow]
        ring
      rw [hrew]
      have hsq_int : Integrable (fun θ ↦ v θ ^ 2) μ :=
        (hv_mem2.integrable_mul hv_mem2).congr (Eventually.of_forall fun θ ↦ (sq (v θ)).symm)
      have hi1 : Integrable (fun θ ↦ a * (circleChar θ ^ 2 * v θ ^ 2)) μ :=
        (hsq_int.bdd_mul (continuous_circleChar.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by
            rw [Pi.pow_apply, norm_pow, norm_circleChar, one_pow])).const_mul a
      have hi2 : Integrable (fun θ ↦ (a * w) * (circleChar θ * v θ ^ 2)) μ :=
        (hsq_int.bdd_mul continuous_circleChar.aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by rw [norm_circleChar])).const_mul (a * w)
      have h1z : ∫ θ, circleChar θ * v θ ^ 2 ∂μ = 0 := by
        simpa using integral_boundaryLp_sq_mul_circleChar_pow_eq_zero hunit (k := 1) le_rfl
      have h0 : ∫ θ, (a * (circleChar θ ^ 2 * v θ ^ 2) -
          (a * w) * (circleChar θ * v θ ^ 2)) ∂μ = 0 := by
        rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
          integral_boundaryLp_sq_mul_circleChar_pow_eq_zero hunit (k := 2) (by omega),
          h1z, mul_zero, mul_zero, sub_zero]
      have hc := integral_conj
        (f := fun θ ↦ a * (circleChar θ ^ 2 * v θ ^ 2) - (a * w) * (circleChar θ * v θ ^ 2))
        (μ := μ)
      rw [h0, map_zero] at hc
      exact hc
    have hE_eq : (fun θ ↦ E θ * star (circleChar θ * v θ)) =ᵐ[μ]
        fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
            DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
          star (circleChar θ * v θ) -
          (star (circleChar θ * v θ) - (r : ℂ) * (q θ * star (circleChar θ * v θ)) -
            (r : ℂ) * (star (q θ) * star (circleChar θ * v θ))) :=
      hu_ae.mono fun θ hθ ↦ by
        dsimp only [E] at hθ ⊢
        rw [hθ]; ring
    have hi_lin12 : Integrable (fun θ ↦ star (circleChar θ * v θ) -
        (r : ℂ) * (q θ * star (circleChar θ * v θ))) μ :=
      hi_sz.sub (hi_qz.const_mul (r : ℂ))
    have hi_lin : Integrable (fun θ ↦ star (circleChar θ * v θ) -
        (r : ℂ) * (q θ * star (circleChar θ * v θ)) -
        (r : ℂ) * (star (q θ) * star (circleChar θ * v θ))) μ :=
      hi_lin12.sub (hi_sqz.const_mul (r : ℂ))
    have hE_int : Integrable (fun θ ↦ E θ * star (circleChar θ * v θ)) μ :=
      (hint_opa'.2.1.sub hi_lin).congr hE_eq.symm
    have hB_eq : B_val + (r : ℂ) * a = ∫ θ, E θ * star (circleChar θ * v θ) ∂μ := by
      rw [integral_congr_ae hE_eq, integral_sub hint_opa'.2.1 hi_lin,
        integral_sub hi_lin12 (hi_sqz.const_mul (r : ℂ)),
        integral_sub hi_sz (hi_qz.const_mul (r : ℂ)),
        integral_const_mul, integral_const_mul, ht1', ht2, ht3]
      dsimp only [B_val]; rw [opaOneIntB_def]; ring
    rw [hB_eq]
    calc ‖∫ θ, E θ * star (circleChar θ * v θ) ∂μ‖
        ≤ ∫ θ, ‖E θ * star (circleChar θ * v θ)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ, 4 * K_E * ‖a‖ ^ 2 ∂μ := by
          refine integral_mono_ae hE_int.norm (integrable_const _) ?_
          filter_upwards [hE_ae, hunit] with θ hEθ hvθ
          rw [norm_mul, norm_star, norm_mul, norm_circleChar, hvθ, mul_one, mul_one]
          exact hEθ
      _ = 4 * K_E * ‖a‖ ^ 2 := by simp [MeasureTheory.probReal_univ]
  have hD_le : ‖D_val‖ ≤ K_D := by
    dsimp only [D_val]; rw [opaOneIntD_def]
    calc ‖∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q -
            DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
            star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) ∂μ‖
        ≤ ∫ θ, ‖((‖(boundaryLp p (polyMulHardy p f Q -
            DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
            star (circleChar θ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _θ, K_D ∂μ := by
          refine integral_mono_ae hint_opa'.2.2.2.norm (integrable_const K_D) ?_
          filter_upwards [hu_ae, hpow_le_KD, hunit] with θ hθ hkd hvθ
          rw [hθ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_star,
            norm_circleChar, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Real.norm_of_nonneg (sq_nonneg _), hvθ, one_pow, mul_one, mul_one]
          exact hkd
      _ = K_D := by simp [MeasureTheory.probReal_univ]
  have hpa_id : ((p / 2 : ℝ) : ℂ) * a =
      a * w * D_val - a * (C_val - 1) + (B_val + (r : ℂ) * a) := by
    have hrc : ((p / 2 : ℝ) : ℂ) = 1 + (r : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [hrc]
    linear_combination hsys.2
  have hpa_le : (p / 2) * ‖a‖ ≤
      ‖a‖ * ‖w‖ * ‖D_val‖ + ‖a‖ * ‖C_val - 1‖ + ‖B_val + (r : ℂ) * a‖ := by
    calc (p / 2) * ‖a‖ = ‖((p / 2 : ℝ) : ℂ) * a‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖a * w * D_val - a * (C_val - 1) + (B_val + (r : ℂ) * a)‖ := by rw [hpa_id]
      _ ≤ ‖a * w * D_val - a * (C_val - 1)‖ + ‖B_val + (r : ℂ) * a‖ := norm_add_le _ _
      _ ≤ ‖a * w * D_val‖ + ‖a * (C_val - 1)‖ + ‖B_val + (r : ℂ) * a‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖a‖ * ‖w‖ * ‖D_val‖ + ‖a‖ * ‖C_val - 1‖ + ‖B_val + (r : ℂ) * a‖ := by
          rw [norm_mul, norm_mul, norm_mul]
  have hterm1 : ‖a‖ * ‖w‖ * ‖D_val‖ < (p / 4) * ‖a‖ := by
    have h1 : ‖w‖ * ‖D_val‖ < p / 4 := calc
      ‖w‖ * ‖D_val‖ ≤ ‖w‖ * K_D := mul_le_mul_of_nonneg_left hD_le (norm_nonneg w)
      _ < (p / (4 * K_D)) * K_D := mul_lt_mul_of_pos_right hw_kd hKD_pos
      _ = p / 4 := by field_simp [hKD_pos.ne']
    have h2 : ‖a‖ * (‖w‖ * ‖D_val‖) < ‖a‖ * (p / 4) := mul_lt_mul_of_pos_left h1 ha_pos
    linarith
  have hterm2 : ‖a‖ * ‖C_val - 1‖ + ‖B_val + (r : ℂ) * a‖ ≤ (p / 4) * ‖a‖ := by
    have h1 : ‖a‖ * ‖C_val - 1‖ + ‖B_val + (r : ℂ) * a‖ ≤ M₁ * ‖a‖ ^ 2 := by
      have hC' : ‖a‖ * ‖C_val - 1‖ ≤ (2 * |p - 2| + 4 * K_E) * ‖a‖ ^ 2 := by
        calc ‖a‖ * ‖C_val - 1‖ ≤ ‖a‖ * ((2 * |p - 2| + 4 * K_E) * ‖a‖) :=
              mul_le_mul_of_nonneg_left hC_sub_one ha_pos.le
          _ = (2 * |p - 2| + 4 * K_E) * ‖a‖ ^ 2 := by ring
      dsimp [M₁]
      nlinarith [hC', hB_add_ra, sq_nonneg ‖a‖]
    have h2 : M₁ * ‖a‖ ≤ p / 4 := by
      calc M₁ * ‖a‖ ≤ M₁ * (p / (4 * M₁)) := mul_le_mul_of_nonneg_left ha_m1 hM₁_pos.le
        _ = p / 4 := by field_simp [hM₁_pos.ne']
    nlinarith [h1, h2, ha_pos]
  linarith

/-- **Theorem (`\label{rootsbddinnerf}`)**: for any $1 < p < \infty$, there exists $\rho > 0$
depending only on $p$ such that every inner function `f : DiskHardySpace p`
(`Complex.IsInnerFunction f`) with `f 0 ≠ 0` whose linear OPA is `opa p 1 f = C a * (X - C w)`
satisfies `ρ ≤ ‖w‖`. -/
theorem exists_rho_inner_opa_one_root_ge {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace p) (a w : ℂ),
      IsInnerFunction (f : ℂ → ℂ) → f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ρ ≤ ‖w‖ := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_rho_ae_unit_boundary_opa_one_root_ge (p := p) hp
  exact ⟨ρ, hρ, fun f a w hf hf0 hQ ↦
    hbound f a w (ae_norm_boundaryLp_eq_one_of_isInnerFunction hf) hf0 hQ⟩

/-- **Theorem (`\label{rootsbddinnerf}`, $H^\infty$ inner-element form)**: for any
$1 < p < \infty$, there exists $\rho > 0$ depending only on $p$ such that every
`f : DiskHardySpace p` represented on `ball 0 1` by an inner element
`B : HInftyBanachAlg (ball 0 1)` (`Complex.IsInnerElement B`) with `f 0 ≠ 0` whose linear OPA is
`opa p 1 f = C a * (X - C w)` satisfies `ρ ≤ ‖w‖`. -/
theorem exists_rho_isInnerElement_opa_one_root_ge {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : DiskHardySpace p) (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (a w : ℂ),
      IsInnerElement B → (∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), f z = B.1 ⟨z, hz⟩) →
      f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ρ ≤ ‖w‖ := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_rho_ae_unit_boundary_opa_one_root_ge (p := p) hp
  exact ⟨ρ, hρ, fun f B a w hB hfB hf0 hQ ↦
    hbound f a w (ae_norm_boundaryLp_eq_one_of_isInnerElement hB hfB) hf0 hQ⟩

end SecondOrderExpansion

/-! ### Non-Vacuity Domain Witness: Blaschke Factor at $1/2$ in $H^4(\mathbb{D})$ -/

section NonVacuityWitness

local instance instFactOneLeFourInner : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩

private lemma blaschkeFactor_half_diffOn :
    DifferentiableOn ℂ (blaschkeFactor (1 / 2 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
  (isInnerFunction_blaschkeFactor (a := (1 / 2 : ℂ)) (by norm_num)).differentiableOn

private lemma blaschkeFactor_half_hardyBound :
    SatisfiesHardyBound (4 : ℝ) (blaschkeFactor (1 / 2 : ℂ)) := by
  refine ⟨1, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  calc ∫ θ, ‖blaschkeFactor (1 / 2 : ℂ) ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _θ, (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (integrable_const 1)
          (Eventually.of_forall fun θ ↦ ?_)
        have hz : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
        have hlt := norm_blaschkeFactor_lt_one (a := (1 / 2 : ℂ)) (by norm_num) hz
        exact (Real.rpow_le_rpow (norm_nonneg _) hlt.le (by norm_num)).trans_eq (Real.one_rpow _)
    _ = 1 := by simp [MeasureTheory.probReal_univ]

private lemma inv_one_sub_half_mul_diffOn :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hne : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
    intro h0
    have hnorm : ‖(1 / 2 : ℂ) * z‖ = 1 := by
      have : (1 / 2 : ℂ) * z = 1 := by linear_combination -h0
      rw [this, norm_one]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hnorm
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    linarith
  exact ((differentiableAt_id.const_mul (1 / 2 : ℂ)).const_sub (1 : ℂ)).inv hne
    |>.differentiableWithinAt

private lemma inv_one_sub_half_mul_hardyBound :
    SatisfiesHardyBound (4 : ℝ) (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) := by
  refine ⟨16, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  calc ∫ θ, ‖(1 - (1 / 2 : ℂ) * ((r : ℂ) * circleChar θ))⁻¹‖ ^ (4 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _θ, (16 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (integrable_const 16)
          (Eventually.of_forall fun θ ↦ ?_)
        have hz : ‖(r : ℂ) * circleChar θ‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
          exact hr.2
        have hlow : (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * ((r : ℂ) * circleChar θ)‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * ((r : ℂ) * circleChar θ))
          rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri
          linarith
        have hle2 : ‖(1 - (1 / 2 : ℂ) * ((r : ℂ) * circleChar θ))⁻¹‖ ≤ 2 := by
          rw [norm_inv]
          exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
        calc ‖(1 - (1 / 2 : ℂ) * ((r : ℂ) * circleChar θ))⁻¹‖ ^ (4 : ℝ)
            ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hle2 (by norm_num)
          _ = 16 := by norm_num
    _ = 16 := by simp [MeasureTheory.probReal_univ]

/-- Non-vacuity domain witness for Theorem `\label{rootsbddinnerf}`: the Blaschke factor
$b(z) = (z - 1/2) / (1 - z/2)$ defines an inner element of `DiskHardySpace 4` with `b 0 ≠ 0`
whose linear OPA $q_{1,4}[b](z) = a(z - w)$ has genuinely nonvanishing leading coefficient
`a ≠ 0`. -/
theorem blaschkeFactor_half_inner_witness :
    ∃ (b : DiskHardySpace 4),
      (∀ z ∈ Metric.ball (0 : ℂ) 1, b z = blaschkeFactor (1 / 2 : ℂ) z) ∧
      IsInnerFunction (b : ℂ → ℂ) ∧
      b 0 ≠ 0 ∧
      ∃ a w : ℂ, a ≠ 0 ∧ opa 4 1 b = C a * (X - C w) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  let b : DiskHardySpace 4 :=
    mkOfDifferentiableOn (blaschkeFactor (1 / 2 : ℂ))
      blaschkeFactor_half_diffOn blaschkeFactor_half_hardyBound
  have hb_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, b z = blaschkeFactor (1 / 2 : ℂ) z :=
    fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
  have hb_inner : IsInnerFunction (b : ℂ → ℂ) := by
    have hbf := isInnerFunction_blaschkeFactor (a := (1 / 2 : ℂ)) (by norm_num)
    rw [isInnerFunction_iff] at hbf ⊢
    refine ⟨b.differentiableOn, fun z hz ↦ ?_, ?_⟩
    · rw [hb_eq z hz]; exact hbf.2.1 hz
    · filter_upwards [hbf.2.2, ae_mem_unitCircleSet] with ξ ⟨w, hw, hlim⟩ hξ
      refine ⟨w, hw, hlim.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      have hm : (r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          mem_unitCircleSet_iff.mp hξ, mul_one]
        exact hr.2
      exact (hb_eq _ hm).symm
  have hb0 : b 0 ≠ 0 := by
    rw [hb_eq 0 (mem_ball_self zero_lt_one), blaschkeFactor_apply_zero]
    norm_num
  refine ⟨b, hb_eq, hb_inner, hb0, ?_⟩
  set Q : ℂ[X] := opa 4 1 b
  have hQ_deg : Q.natDegree ≤ 1 := opa_natDegree_le (by norm_num) 1 b
  have hQ_eq : Q = C (Q.coeff 1) * X + C (Q.coeff 0) := by
    ext n
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n + 2)]
  have hcoeff1_ne : Q.coeff 1 ≠ 0 := by
    intro h1
    set c : ℂ := Q.coeff 0
    have hQ_const : Q = C c := by rw [hQ_eq, h1, map_zero, zero_mul, zero_add]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hQ0 : opa 4 1 b = 0 := by rw [← show Q = opa 4 1 b from rfl, hQ_const, hc0, map_zero]
      exact hb0 ((opa_eq_zero_iff_eval_zero (by norm_num) 1 b).mp hQ0)
    have hunit : ∀ᵐ θ ∂μ, ‖(boundaryLp 4 b : AddCircle (1 : ℝ) → ℂ) θ‖ = 1 :=
      ae_norm_boundaryLp_eq_one_of_isInnerFunction hb_inner
    set v : AddCircle (1 : ℝ) → ℂ := (boundaryLp 4 b : AddCircle (1 : ℝ) → ℂ)
    have hconj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have hv_ae : v =ᵐ[μ] fun θ ↦ blaschkeFactor (1 / 2 : ℂ) (circleChar θ) := by
      refine boundaryLp_ae_eq_of_ae_radial_tendsto
        (fun z hz ↦ (hb_inner.norm_lt_one hz).le) (Eventually.of_forall fun θ ↦ ?_)
      have hcont : ContinuousAt (blaschkeFactor (1 / 2 : ℂ)) (circleChar θ) :=
        ((analyticOnNhd_blaschkeFactor (1 / 2 : ℂ)) (circleChar θ) (by
          change starRingEnd ℂ (1 / 2 : ℂ) * circleChar θ ≠ 1
          rw [hconj_half]
          intro h0
          have hn := congrArg norm h0
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_circleChar,
            norm_one] at hn
          norm_num at hn)).continuousAt
      have hrad : Tendsto (fun r : ℝ ↦ blaschkeFactor (1 / 2 : ℂ) ((r : ℂ) * circleChar θ))
          (𝓝[<] (1 : ℝ)) (𝓝 (blaschkeFactor (1 / 2 : ℂ) (circleChar θ))) := by
        have hmul : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
            (𝓝 (circleChar θ)) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
            tendsto_const_nhds
        exact hcont.tendsto.comp hmul
      refine hrad.congr' ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      have hm : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_circleChar, mul_one]; exact hr.2
      exact (hb_eq _ hm).symm
    have hortho : ∫ θ, signedRpow ((boundaryLp 4 (polyMulHardy 4 b Q -
        DiskHardySpace.monomial 4 0) : AddCircle (1 : ℝ) → ℂ) θ) (4 - 1) *
        (circleChar θ * v θ) ∂μ = 0 := by
      refine (integral_congr_ae ?_).trans
        ((isBirkhoffOrthogonal_iff_integral_boundaryLp (by norm_num) _ _).mp
          (opa_sub_one_isBirkhoffOrthogonal (by norm_num) 1 b (R := X) (by simp)))
      filter_upwards [boundaryLp_polyMulHardy_ae_eq b X] with θ hθ
      rw [hθ, eval_X]
    have hpoly_ae : (fun θ ↦ signedRpow ((boundaryLp 4 (polyMulHardy 4 b Q -
          DiskHardySpace.monomial 4 0) : AddCircle (1 : ℝ) → ℂ) θ) (4 - 1) *
          (circleChar θ * v θ)) =ᵐ[μ]
        fun θ ↦ (c * star c ^ 2 + 2 * star c) * circleChar θ -
          (2 * c * star c + 1) * (v θ * circleChar θ) +
          c * (circleChar θ * v θ ^ 2) -
          star c ^ 2 * (circleChar θ * star (v θ)) := by
      filter_upwards [Lp.coeFn_sub (boundaryLp 4 (polyMulHardy 4 b Q))
          (boundaryLp 4 (DiskHardySpace.monomial 4 0)),
        boundaryLp_polyMulHardy_ae_eq b Q, boundaryLp_monomial_zero_ae_eq (p := 4), hunit]
        with θ hsub hQθ h1θ hv1
      rw [map_sub, hsub, Pi.sub_apply, hQθ, h1θ, hQ_const, eval_C]
      have hsr : signedRpow (c * v θ - 1) (4 - 1) =
          (c * v θ - 1) * star (c * v θ - 1) ^ 2 := by
        rw [signedRpow_def, show (4 : ℝ) - 1 - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
          ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
        ring
      have hv_sq : v θ * star (v θ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv1]; norm_num
      rw [hsr, star_sub, star_mul, star_one, mul_comm (star (v θ)) (star c)]
      have hstep1 : (star c * star (v θ) - 1) ^ 2 * (circleChar θ * v θ) =
          star c ^ 2 * (circleChar θ * star (v θ)) - 2 * star c * circleChar θ +
            v θ * circleChar θ := by
        linear_combination star c ^ 2 * circleChar θ * star (v θ) * hv_sq -
          2 * star c * circleChar θ * hv_sq
      calc (c * v θ - 1) * (star c * star (v θ) - 1) ^ 2 * (circleChar θ * v θ)
          = (c * v θ - 1) * ((star c * star (v θ) - 1) ^ 2 * (circleChar θ * v θ)) := by ring
        _ = (c * v θ - 1) * (star c ^ 2 * (circleChar θ * star (v θ)) -
              2 * star c * circleChar θ + v θ * circleChar θ) := by rw [hstep1]
        _ = (c * star c ^ 2 + 2 * star c) * circleChar θ -
            (2 * c * star c + 1) * (v θ * circleChar θ) +
            c * (circleChar θ * v θ ^ 2) -
            star c ^ 2 * (circleChar θ * star (v θ)) := by
          linear_combination c * star c ^ 2 * circleChar θ * hv_sq
    have hmeas_v := Lp.aestronglyMeasurable (boundaryLp 4 b)
    have hint_z : Integrable (fun θ ↦ circleChar θ) μ :=
      continuous_circleChar.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_vz : Integrable (fun θ ↦ v θ * circleChar θ) μ :=
      (integrable_const (1 : ℝ)).mono' (hmeas_v.mul continuous_circleChar.aestronglyMeasurable)
        (hunit.mono fun θ hθ ↦ by rw [norm_mul, hθ, norm_circleChar, mul_one])
    have hint_zv2 : Integrable (fun θ ↦ circleChar θ * v θ ^ 2) μ :=
      (integrable_const (1 : ℝ)).mono'
        (continuous_circleChar.aestronglyMeasurable.mul (hmeas_v.pow 2))
        (hunit.mono fun θ hθ ↦ by rw [norm_mul, norm_pow, norm_circleChar, hθ, one_pow, mul_one])
    have hint_zsv : Integrable (fun θ ↦ circleChar θ * star (v θ)) μ :=
      (integrable_const (1 : ℝ)).mono'
        (continuous_circleChar.aestronglyMeasurable.mul hmeas_v.star)
        (hunit.mono fun θ hθ ↦ by rw [norm_mul, norm_star, norm_circleChar, hθ, mul_one])
    have hi_t12 : Integrable (fun θ ↦ (c * star c ^ 2 + 2 * star c) * circleChar θ -
        (2 * c * star c + 1) * (v θ * circleChar θ)) μ :=
      (hint_z.const_mul _).sub (hint_vz.const_mul _)
    have hi_t123 : Integrable (fun θ ↦ (c * star c ^ 2 + 2 * star c) * circleChar θ -
        (2 * c * star c + 1) * (v θ * circleChar θ) + c * (circleChar θ * v θ ^ 2)) μ :=
      hi_t12.add (hint_zv2.const_mul _)
    have hsum0 := (integral_congr_ae hpoly_ae).symm.trans hortho
    rw [integral_sub hi_t123 (hint_zsv.const_mul _),
      integral_add hi_t12 (hint_zv2.const_mul _),
      integral_sub (hint_z.const_mul _) (hint_vz.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hsum0
    have hz0 : ∫ θ, circleChar θ ∂μ = 0 := by
      simpa using integral_circleChar_pow_eq_zero (k := 1) le_rfl
    have hvz0 : ∫ θ, v θ * circleChar θ ∂μ = 0 := by
      simpa using integral_boundaryLp_mul_circleChar_pow_eq_zero b (k := 1) le_rfl
    have hzv20 : ∫ θ, circleChar θ * v θ ^ 2 ∂μ = 0 := by
      simpa using integral_boundaryLp_sq_mul_circleChar_pow_eq_zero hunit (k := 1) le_rfl
    rw [hz0, hvz0, hzv20, mul_zero, mul_zero, mul_zero, sub_zero, add_zero, zero_sub,
      neg_eq_zero] at hsum0
    have hmom : ∫ θ, circleChar θ * star (v θ) ∂μ = (3 / 4 : ℂ) := by
      have hconj_eq : ∫ θ, circleChar θ * star (v θ) ∂μ =
          star (∫ θ, star (circleChar θ) * v θ ∂μ) := by
        have hrew : (fun θ ↦ circleChar θ * star (v θ)) =
            fun θ ↦ star (star (circleChar θ) * v θ) := funext fun θ ↦ by
          rw [star_mul, star_star, mul_comm]
        rw [hrew]
        simpa [Complex.star_def] using
          (integral_conj (f := fun θ ↦ star (circleChar θ) * v θ) (μ := μ))
      rw [hconj_eq]
      let g : DiskHardySpace 4 :=
        mkOfDifferentiableOn (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹)
          inv_one_sub_half_mul_diffOn inv_one_sub_half_mul_hardyBound
      have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = (1 - (1 / 2 : ℂ) * z)⁻¹ :=
        fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
      have hg_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 2 := fun z hz ↦ by
        rw [hg_eq z hz, norm_inv]
        have hlow : (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * z‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * z)
          rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri
          have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          linarith
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      have hg_ae : (boundaryLp 4 g : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ]
          fun θ ↦ (1 - (1 / 2 : ℂ) * circleChar θ)⁻¹ := by
        refine boundaryLp_ae_eq_of_ae_radial_tendsto hg_bd
          (Eventually.of_forall fun θ ↦ ?_)
        have hne : 1 - (1 / 2 : ℂ) * circleChar θ ≠ 0 := by
          intro h0
          have h1 : (1 / 2 : ℂ) * circleChar θ = 1 := by linear_combination -h0
          have hn := congrArg norm h1
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_circleChar, norm_one] at hn
          norm_num at hn
        have hcont : ContinuousAt (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) (circleChar θ) :=
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ hne)
        have hmul : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
            (𝓝 (circleChar θ)) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
            tendsto_const_nhds
        refine (hcont.tendsto.comp hmul).congr' ?_
        filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
        have hm : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
        exact (hg_eq _ hm).symm
      have hdecomp : (fun θ ↦ star (circleChar θ) * v θ) =ᵐ[μ]
          fun θ ↦ -(1 / 2 : ℂ) * star (circleChar θ) + (3 / 4 : ℂ) +
            (3 / 8 : ℂ) * ((boundaryLp 4 g : AddCircle (1 : ℝ) → ℂ) θ * circleChar θ) := by
        filter_upwards [hv_ae, hg_ae] with θ hbv hgv
        rw [hbv, hgv, blaschkeFactor_def, hconj_half]
        set z : ℂ := circleChar θ
        have hne : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
          intro h0
          have h1 : (1 / 2 : ℂ) * z = 1 := by linear_combination -h0
          have hn := congrArg norm h1
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_circleChar, norm_one] at hn
          norm_num at hn
        have hz1 : star z * z = 1 := by
          rw [← circleChar_inv, inv_mul_cancel₀ (circleChar_ne_zero θ)]
        refine mul_right_cancel₀ hne ?_
        have hl : star z * ((z - 1 / 2) / (1 - 1 / 2 * z)) * (1 - 1 / 2 * z) =
            star z * (z - 1 / 2) := by
          rw [mul_assoc, div_mul_cancel₀ _ hne]
        have hr : (-(1 / 2 : ℂ) * star z + (3 / 4 : ℂ) +
              (3 / 8 : ℂ) * ((1 - (1 / 2 : ℂ) * z)⁻¹ * z)) * (1 - 1 / 2 * z) =
            (-(1 / 2 : ℂ) * star z + (3 / 4 : ℂ)) * (1 - 1 / 2 * z) + (3 / 8 : ℂ) * z := by
          have hinv : (1 - (1 / 2 : ℂ) * z)⁻¹ * (1 - (1 / 2 : ℂ) * z) = 1 := inv_mul_cancel₀ hne
          linear_combination (3 / 8 : ℂ) * z * hinv
        rw [hl, hr]
        linear_combination (3 / 4 : ℂ) * hz1
      have hi_sz : Integrable (fun θ ↦ star (circleChar θ)) μ :=
        (continuous_star.comp continuous_circleChar).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_gz : Integrable (fun θ ↦
          (boundaryLp 4 g : AddCircle (1 : ℝ) → ℂ) θ * circleChar θ) μ :=
        (integrable_const (2 : ℝ)).mono'
          ((Lp.aestronglyMeasurable _).mul continuous_circleChar.aestronglyMeasurable)
          (hg_ae.mono fun θ hθ ↦ by
            rw [hθ, norm_mul, norm_circleChar, mul_one, norm_inv]
            have hlow : (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * circleChar θ‖ := by
              have htri := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * circleChar θ)
              rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
                norm_circleChar, mul_one] at htri
              linarith
            exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
      have hi_d12 : Integrable (fun θ ↦ -(1 / 2 : ℂ) * star (circleChar θ) + (3 / 4 : ℂ)) μ :=
        (hi_sz.const_mul _).add (integrable_const _)
      have hstar_z : ∫ θ : AddCircle (1 : ℝ), star (circleChar θ) ∂μ = 0 := by
        simpa [Complex.star_def, hz0] using (integral_conj (f := circleChar) (μ := μ))
      have hgz0 : ∫ θ, (boundaryLp 4 g : AddCircle (1 : ℝ) → ℂ) θ * circleChar θ ∂μ = 0 := by
        simpa using integral_boundaryLp_mul_circleChar_pow_eq_zero g (k := 1) le_rfl
      rw [integral_congr_ae hdecomp, integral_add hi_d12 (hi_gz.const_mul _),
        integral_add (hi_sz.const_mul _) (integrable_const _),
        integral_const_mul, integral_const_mul, integral_const,
        MeasureTheory.probReal_univ, one_smul, hstar_z, hgz0]
      norm_num
    rw [hmom] at hsum0
    have hsc0 : star c = 0 := by
      have hsq0 : star c ^ 2 = 0 := by
        rcases mul_eq_zero.mp hsum0 with h | h
        · exact h
        · norm_num at h
      exact sq_eq_zero_iff.mp hsq0
    exact hc_ne (by simpa using congrArg star hsc0)
  refine ⟨Q.coeff 1, -Q.coeff 0 / Q.coeff 1, hcoeff1_ne, ?_⟩
  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hcoeff1_ne, map_neg, sub_neg_eq_add]
  exact hQ_eq

end NonVacuityWitness

end Papers.arxiv_2305_16068
