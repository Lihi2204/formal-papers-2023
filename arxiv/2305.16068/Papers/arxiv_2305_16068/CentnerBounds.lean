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

public import Papers.arxiv_2305_16068.Basic

import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Boundary Multiplication and Centner's Hardy-Space Estimates

This module establishes the boundary $L^p$ representation of polynomial multiplication and the two
cited background estimates from Centner (2021) (`\cite{Cent}` in `OPAs_ACT_I_FINAL.tex`):

1. `boundaryLp_polyMulHardy_ae_eq` and `norm_polyMulHardy_X_pow`: boundary values of $P f$ and
   isometry of multiplication by $z^k$.
2. `one_isBirkhoffOrthogonal_iff` and `opa_zero_iff_eval_zero` (Centner Proposition 5.2, cited at
   `OPAs_ACT_I_FINAL.tex:326`): $q_{0,p}[f] = 0 \iff f(0) = 0$.
3. `norm_eval_rpow_le_div_one_sub_sq` and `norm_root_sq_ge_one_sub_norm_rpow` (Centner
   Proposition 5.1, cited at `OPAs_ACT_I_FINAL.tex:679, 763`): pointwise evaluation bound
   $|g(w)|^p \le (1 - |w|^2)^{-1}\|g\|_p^p$ via Blaschke factorization and root lower bound
   $1 - \|1 - Q f\|_p^p \le |w|^2$ when $Q(w) = 0$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section BoundaryAndCentner

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma mul_circleChar_mem_ball' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

/-- Boundary `L^p` representation of `polyMulHardy p f P`: a.e. equal to
`P(e^{iθ}) * (boundaryLp p f θ)`. -/
theorem boundaryLp_polyMulHardy_ae_eq (f : DiskHardySpace p) (P : ℂ[X]) :
    (boundaryLp p (polyMulHardy p f P) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ P.eval (circleChar θ) * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ := by
  have hP_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ P.eval (circleChar θ)) :=
    P.continuous.comp continuous_circleChar
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hMP_nn : 0 ≤ MP := (norm_nonneg _).trans (hMP 0 (mem_closedBall_self zero_le_one))
  let bv : AddCircle (1 : ℝ) → ℂ := (boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
  let prodFn : AddCircle (1 : ℝ) → ℂ := fun θ ↦ P.eval (circleChar θ) * bv θ
  have hprod_meas : AEStronglyMeasurable prodFn PolydiscHardyCore.unitCircleMeasure :=
    hP_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (boundaryLp p f))
  have hprod_mem : MemLp prodFn (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
    have hbound : MemLp (fun θ ↦ MP * ‖bv θ‖) (ENNReal.ofReal p)
        PolydiscHardyCore.unitCircleMeasure :=
      (Lp.memLp (boundaryLp p f)).norm.const_mul MP
    refine hbound.mono hprod_meas (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hMP_nn (norm_nonneg _))]
    have hcl : circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_circleChar]
    exact mul_le_mul_of_nonneg_right (hMP _ hcl) (norm_nonneg _)
  let prodLp : Lp ℂ (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure :=
    hprod_mem.toLp prodFn
  have hlim_rad := tendsto_radialSliceLp_boundaryLp p (polyMulHardy p f P)
  have hlim_prod : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p r hr.1 hr.2 (polyMulHardy p f P) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 prodLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have huc : UniformContinuousOn (fun z : ℂ ↦ P.eval z) (Metric.closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous P.continuous.continuousOn
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / (2 * (‖f‖ + 1))) (by positivity)
    have hr_ev1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        MP * ‖(if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0) -
          boundaryLp p f‖ < ε / 2 := by
      have hlim_f := (tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_radialSliceLp_boundaryLp p f)).const_mul MP
      rw [mul_zero] at hlim_f
      exact (tendsto_order.mp hlim_f).2 (ε / 2) hε2
    have hr_ev2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (max 0 (1 - δ)) 1 :=
      Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ_pos))
    filter_upwards [hr_ev1, hr_ev2] with r hr1 hr2
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨(le_max_left 0 (1 - δ)).trans hr2.1.le, hr2.2⟩
    have hr_diff_lt : 1 - r < δ := sub_lt_comm.mp ((le_max_right 0 (1 - δ)).trans_lt hr2.1)
    rw [dite_eq_left hr_mem, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), Lp.norm_def]
    let df : AddCircle (1 : ℝ) → ℂ :=
      (radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f :
        Lp ℂ (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure)
    let fn1 : AddCircle (1 : ℝ) → ℂ := fun θ ↦ P.eval ((r : ℂ) * circleChar θ) * df θ
    let fn2 : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      (P.eval ((r : ℂ) * circleChar θ) - P.eval (circleChar θ)) * bv θ
    have h1_meas : AEStronglyMeasurable fn1 PolydiscHardyCore.unitCircleMeasure :=
      ((P.continuous.comp (continuous_const.mul continuous_circleChar)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)
    have h2_meas : AEStronglyMeasurable fn2 PolydiscHardyCore.unitCircleMeasure :=
      (((P.continuous.comp (continuous_const.mul continuous_circleChar)).sub
        hP_cont).aestronglyMeasurable).mul (Lp.aestronglyMeasurable (boundaryLp p f))
    have hsub_ae : ((radialSliceLp p r hr_mem.1 hr_mem.2 (polyMulHardy p f P) - prodLp :
          Lp ℂ (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure) :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure] fn1 + fn2 := by
      filter_upwards [
        Lp.coeFn_sub (radialSliceLp p r hr_mem.1 hr_mem.2 (polyMulHardy p f P)) prodLp,
        radialSliceLp_ae_eq r hr_mem.1 hr_mem.2 (polyMulHardy p f P),
        hprod_mem.coeFn_toLp,
        Lp.coeFn_sub (radialSliceLp p r hr_mem.1 hr_mem.2 f) (boundaryLp p f),
        radialSliceLp_ae_eq r hr_mem.1 hr_mem.2 f] with θ hsub hrad hpr hsubf hradf
      rw [hsub, Pi.sub_apply, hrad,
        polyMulHardy_apply_of_mem f P (mul_circleChar_mem_ball' hr_mem.1 hr_mem.2 θ),
        hpr, Pi.add_apply]
      dsimp only [fn1, fn2, df, prodFn, bv]
      rw [hsubf, Pi.sub_apply, hradf]
      ring
    have h_enorm_add :
        eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 (polyMulHardy p f P) - prodLp)
          (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
        eLpNorm fn1 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure +
          eLpNorm fn2 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
      rw [eLpNorm_congr_ae hsub_ae]
      have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal Fact.out
      exact eLpNorm_add_le hp1
    have h1_enorm : eLpNorm fn1 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
        ENNReal.ofReal MP *
          eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f)
            (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
      have hle : eLpNorm fn1 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
          eLpNorm (MP • df) (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
        refine eLpNorm_mono_ae h1_meas (Eventually.of_forall fun θ ↦ ?_)
        dsimp only [fn1, Pi.smul_apply]
        rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hMP_nn]
        exact mul_le_mul_of_nonneg_right
          (hMP _ (ball_subset_closedBall (mul_circleChar_mem_ball' hr_mem.1 hr_mem.2 θ)))
          (norm_nonneg _)
      rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMP_nn] at hle
    have h2_enorm : eLpNorm fn2 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
        ENNReal.ofReal (ε / (2 * (‖f‖ + 1))) *
          eLpNorm (boundaryLp p f) (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
      have hle : eLpNorm fn2 (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
          eLpNorm ((ε / (2 * (‖f‖ + 1))) • bv)
            (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
        refine eLpNorm_mono_ae h2_meas (Eventually.of_forall fun θ ↦ ?_)
        dsimp only [fn2, Pi.smul_apply]
        rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hz1 : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 :=
          ball_subset_closedBall (mul_circleChar_mem_ball' hr_mem.1 hr_mem.2 θ)
        have hz2 : circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_circleChar]
        have hdist : dist ((r : ℂ) * circleChar θ) (circleChar θ) < δ := by
          rw [dist_eq_norm, show (r : ℂ) * circleChar θ - circleChar θ =
              (((r - 1 : ℝ) : ℂ) * circleChar θ) by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleChar, mul_one,
            abs_of_neg (sub_neg.mpr hr_mem.2), neg_sub]
          exact hr_diff_lt
        rw [← dist_eq_norm]
        exact (hδ_uc _ hz1 _ hz2 hdist).le
      rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)] at hle
    have h1_top : ENNReal.ofReal MP *
        eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f)
          (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top
    have h2_top : ENNReal.ofReal (ε / (2 * (‖f‖ + 1))) *
        eLpNorm (boundaryLp p f) (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top
    have htri : (eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 (polyMulHardy p f P) - prodLp)
          (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure).toReal ≤
        MP * ‖radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f‖ +
          (ε / (2 * (‖f‖ + 1))) * ‖f‖ := by
      have hsum_le : eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 (polyMulHardy p f P) - prodLp)
            (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
          ENNReal.ofReal MP *
            eLpNorm (radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f)
              (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure +
          ENNReal.ofReal (ε / (2 * (‖f‖ + 1))) *
            eLpNorm (boundaryLp p f) (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure :=
        h_enorm_add.trans (add_le_add h1_enorm h2_enorm)
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩) hsum_le
      rw [ENNReal.toReal_add h1_top h2_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMP_nn,
        ← Lp.norm_def (radialSliceLp p r hr_mem.1 hr_mem.2 f - boundaryLp p f),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← Lp.norm_def (boundaryLp p f), (boundaryLp p).norm_map] at hreal
      exact hreal
    have hm2 : (ε / (2 * (‖f‖ + 1))) * ‖f‖ < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg f]
    rw [dite_eq_left hr_mem] at hr1
    linarith
  have heq : boundaryLp p (polyMulHardy p f P) = prodLp :=
    tendsto_nhds_unique hlim_rad hlim_prod
  rw [heq]
  exact hprod_mem.coeFn_toLp

/-- Shift isometry: `‖polyMulHardy p f (X ^ k)‖ = ‖f‖`. -/
@[simp]
theorem norm_polyMulHardy_X_pow (f : DiskHardySpace p) (k : ℕ) :
    ‖polyMulHardy p f (X ^ k)‖ = ‖f‖ := by
  rw [← (boundaryLp p).norm_map, ← (boundaryLp p).norm_map f, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [boundaryLp_polyMulHardy_ae_eq f (X ^ k)] with θ hθ
  rw [hθ, eval_pow, eval_X, norm_mul, norm_pow, norm_circleChar, one_pow, one_mul]

/-- Characterization of `1 ⊥_p g` in `DiskHardySpace p`: `(monomial p 0) ⊥_p g ↔ g 0 = 0`. -/
theorem one_isBirkhoffOrthogonal_iff (hp : 1 < p) (g : DiskHardySpace p) :
    IsBirkhoffOrthogonal ℂ (monomial p 0) g ↔ g 0 = 0 := by
  rw [isBirkhoffOrthogonal_iff_integral_boundaryLp hp]
  let c1 : Lp ℂ (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure :=
    (memLp_const (1 : ℂ)).toLp (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ))
  have hconst : c1 = boundaryLp p (monomial p 0) := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (tendsto_radialSliceLp_boundaryLp p (monomial p 0))
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]
    refine Lp.ext ?_
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp,
      radialSliceLp_ae_eq r hr.1 hr.2 (monomial p 0)] with θ h1 h2
    rw [h1, h2, monomial_apply_of_mem 0 (mul_circleChar_mem_ball' hr.1 hr.2 θ), pow_zero]
  have h1_ae : (boundaryLp p (monomial p 0) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure] fun _ ↦ 1 := by
    rw [← hconst]
    exact (memLp_const (1 : ℂ)).coeFn_toLp
  have hint_eq : ∫ θ, signedRpow ((boundaryLp p (monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ)
      (p - 1) * (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ
      ∂PolydiscHardyCore.unitCircleMeasure = g 0 := by
    have hcongr : ∫ θ, signedRpow ((boundaryLp p (monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ)
        (p - 1) * (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ
        ∂PolydiscHardyCore.unitCircleMeasure =
        ∫ θ, (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [h1_ae] with θ hθ
      rw [hθ, signedRpow_def, norm_one, Real.one_rpow, Complex.ofReal_one, star_one,
        one_mul, one_mul]
    rw [hcongr]
    have hfc := integral_boundaryLp_mul_star_fourier p 0 g
    simp only [Nat.cast_zero, fourier_zero, star_one, mul_one] at hfc
    rw [hfc, taylorCoeffCLM_eq_iteratedDeriv, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, iteratedDeriv_zero]
  rw [hint_eq]

/-- **Centner Prop 5.2**: $q_{0,p}[f] = 0$ if and only if $f(0) = 0$. -/
theorem opa_zero_iff_eval_zero (hp : 1 < p) (f : DiskHardySpace p) :
    opa p 0 f = 0 ↔ f 0 = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · constructor
    · intro h0
      have hortho := one_sub_opa_isBirkhoffOrthogonal hp 0 f (R := 1) (by simp)
      rw [h0, polyMulHardy_zero_right, sub_zero, polyMulHardy_one_right] at hortho
      exact (one_isBirkhoffOrthogonal_iff hp f).mp hortho
    · intro hf0
      symm
      rw [eq_opa_iff hp 0 hf]
      refine ⟨by simp, fun R hR ↦ ?_⟩
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
      rw [polyMulHardy_zero_right, sub_zero, ← mul_one (C c), ← Polynomial.smul_eq_C_mul,
        polyMulHardy_smul_right, polyMulHardy_one_right]
      have hortho := (one_isBirkhoffOrthogonal_iff hp f).mpr hf0
      have h := (isBirkhoffOrthogonal_def (𝕜 := ℂ) (x := _) (y := _)).mp hortho (-c)
      rwa [neg_smul, ← sub_eq_add_neg] at h

/-- **Centner Prop 5.1 (pointwise bound)**: for `g : DiskHardySpace p` (`1 ≤ p`) and
`w ∈ Metric.ball (0 : ℂ) 1`, `‖g w‖ ^ p ≤ (1 - ‖w‖ ^ 2)⁻¹ * ‖g‖ ^ p`. -/
theorem norm_eval_rpow_le_div_one_sub_sq (g : DiskHardySpace p) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖g w‖ ^ p ≤ (1 - ‖w‖ ^ 2)⁻¹ * ‖g‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rcases eq_or_ne (g w) 0 with hgw | hgw
  · rw [hgw, norm_zero, Real.zero_rpow hp0.ne']
    exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (Real.rpow_nonneg (norm_nonneg g) p)
  · have hlim_r : Tendsto (fun r : ℝ ↦ (1 - (‖w‖ / r) ^ 2)⁻¹ * ‖g‖ ^ p)
        (𝓝[<] (1 : ℝ)) (𝓝 ((1 - ‖w‖ ^ 2)⁻¹ * ‖g‖ ^ p)) := by
      have hsub : ContinuousAt (fun r : ℝ ↦ 1 - (‖w‖ / r) ^ 2) 1 :=
        continuousAt_const.sub ((continuousAt_const.div continuousAt_id one_ne_zero).pow 2)
      have hinv : ContinuousAt (fun r : ℝ ↦ (1 - (‖w‖ / r) ^ 2)⁻¹ * ‖g‖ ^ p) 1 :=
        (hsub.inv₀ (by simpa using hden_pos.ne')).mul continuousAt_const
      simpa using hinv.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_r ?_
    filter_upwards [Ioo_mem_nhdsLT hw1] with r ⟨hwr, hr1⟩
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
    have hFr_bh : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)
        (fun z : ℂ ↦ g ((r : ℂ) * z)) :=
      isBoundedHolomorphicOn_iff.mpr ⟨g.differentiableOn.comp
        ((differentiable_const _).mul differentiable_id).differentiableOn
        (fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact (mul_le_of_le_one_right hr_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hr1),
        (2 / (1 - r)) ^ (1 / p) * ‖g‖,
        mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hr1).le) _)
          (norm_nonneg g), fun z hz ↦ by
        have hmem : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact (mul_le_of_le_one_right hr_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hr1
        have hrz : ‖(r : ℂ) * z‖ ≤ r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact mul_le_of_le_one_right hr_pos.le (mem_ball_zero_iff.mp hz).le
        exact (norm_apply_le_two_div g hmem).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp hmem)).le)
            (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hr1) (by linarith))
            (by positivity)) (norm_nonneg g))⟩
    let Fr : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) := toHInftyBanachAlg hFr_bh
    have hwr_mem : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (div_lt_one hr_pos).mpr hwr
    have hFr_ne : Fr ≠ 0 := fun h0 ↦ by
      have hev : Fr.1 ⟨w / (r : ℂ), hwr_mem⟩ = 0 := by rw [h0]; rfl
      rw [coe_toHInftyBanachAlg_apply,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')] at hev
      exact hgw hev
    obtain ⟨B, G, hB_bl, hFr_eq, hG_nz, -, -⟩ := exists_blaschke_mul_nonvanishing hFr_ne
    have hB_diff := (isBoundedHolomorphicOn_bcfZeroExtend B).1
    have hG_diff := (isBoundedHolomorphicOn_bcfZeroExtend G).1
    have hG_mean : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        radialMean p (bcfZeroExtend G.1) s ≤ ‖g‖ ^ p := fun s hs ↦ by
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hvol_eq : (volume : Measure UnitAddCircle) = PolydiscHardyCore.unitCircleMeasure := by
        rw [PolydiscHardyCore.unitCircleMeasure_def]
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      have hae_B := hB_bl.isInnerElement.ae_tendsto_norm_radial_one
      have hae_G := fatouRadialLimitProperty G
      rw [hvol_eq] at hae_B hae_G
      set sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - s) / ((k : ℝ) + 2)
      have hs_mem : ∀ k : ℕ, sSeq k ∈ Set.Ioo s 1 := fun k ↦ by
        have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨by dsimp [sSeq]; linarith [div_lt_self (sub_pos.mpr hs.2) hgt1],
          by dsimp [sSeq]; linarith [div_pos (sub_pos.mpr hs.2) (zero_lt_one.trans hgt1)]⟩
      have hs_tend : Tendsto sSeq atTop (𝓝[<] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hs_mem k).2⟩
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
        simpa [sSeq, div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - s))
      have hcc_eq : ∀ t : AddCircle (1 : ℝ), circleChar t = (AddCircle.toCircle t : ℂ) := fun t ↦ by
        rw [circleChar_def, fourier_apply, one_zsmul]
      have hae_lim : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure, Tendsto (fun k ↦
          ‖bcfZeroExtend G.1 ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
          (𝓝 (‖g ((r : ℂ) * circleChar t)‖ ^ p)) := by
        filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
        have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
        have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
        have hFr_cont : ContinuousAt (fun z : ℂ ↦ g ((r : ℂ) * z))
            (AddCircle.toCircle t : ℂ) :=
          (g.differentiableOn.analyticAt (isOpen_ball.mem_nhds (hcc_eq t ▸
            mul_circleChar_mem_ball' hr_pos.le hr1 t))).continuousAt.comp
            (continuous_const.mul continuous_id).continuousAt
        have htF := (continuous_norm.tendsto _).comp
          ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFr_bh hFr_cont).comp
            hs_tend)
        have hprod' : Tendsto (fun k ↦
            ‖bcfZeroExtend Fr.1 ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
            atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
          have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
            hcc_eq t ▸ mul_circleChar_mem_ball' (hs.1.trans (hs_mem k).1.le) (hs_mem k).2 t
          dsimp only [Function.comp_def]
          rw [← norm_mul, bcfZeroExtend_of_mem B.1 hm, bcfZeroExtend_of_mem G.1 hm,
            bcfZeroExtend_of_mem Fr.1 hm, hFr_eq]; rfl
        have hLG_eq : ‖LG‖ = ‖g ((r : ℂ) * circleChar t)‖ := by
          rw [hcc_eq]; exact tendsto_nhds_unique hprod' htF
        simpa [Function.comp_def, ← hcc_eq, hLG_eq] using
          ((Real.continuous_rpow_const hp0.le).tendsto ‖LG‖).comp htG'
      have hdct : Tendsto (fun k ↦ radialMean p (bcfZeroExtend G.1) (sSeq k)) atTop
          (𝓝 (radialMean p g r)) := by
        simp only [radialMean_def]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖G‖ ^ p)
          (fun k ↦ (((hG_diff.continuousOn.comp_continuous
            (continuous_const.mul continuous_circleChar)
            (mul_circleChar_mem_ball' (hs.1.trans (hs_mem k).1.le) (hs_mem k).2)).norm.rpow_const
            fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable)
          (integrable_const _)
          (fun k ↦ Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _)
              (norm_bcfZeroExtend_le_norm G _) hp0.le) hae_lim
      exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
        radialMean_mono hp0 hG_diff hs.1 (hs_mem k).1.le (hs_mem k).2)).trans
        (radialMean_le_norm_rpow g ⟨hr_pos.le, hr1⟩)
    have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isSimplyConnected (nonempty_ball.mpr zero_lt_one)
    obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc
      isOpen_ball hG_diff (by
        rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem G.1 hz] at hz0
        exact hG_nz ⟨z, hz⟩ hz0)
    let H : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
      ((differentiableOn_const _).mul hL_diff).cexp
    have hH_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖H z‖ ^ 2 = ‖bcfZeroExtend G.1 z‖ ^ p := fun z hz ↦ by
      have hre : (((p / 2 : ℝ) : ℂ) * L z).re = (p / 2) * (L z).re := by
        rw [Complex.re_ofReal_mul]
      have hnorm : ‖H z‖ = ‖bcfZeroExtend G.1 z‖ ^ (p / 2) := by
        dsimp [H]
        rw [Complex.norm_exp, hre, mul_comm, Real.exp_mul, ← Complex.norm_exp,
          show Complex.exp (L z) = bcfZeroExtend G.1 z from hL_eq hz]
      rw [hnorm, ← Real.rpow_natCast (‖bcfZeroExtend G.1 z‖ ^ (p / 2)) 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero]
    have hH_mean : ∀ s ∈ Set.Ico (0 : ℝ) 1, radialMean 2 H s ≤ ‖g‖ ^ p := fun s hs ↦ by
      have heq : radialMean 2 H s = radialMean p (bcfZeroExtend G.1) s := by
        simp only [radialMean_def]; congr 1; funext θ
        rw [Real.rpow_two, hH_sq _ (mul_circleChar_mem_ball' hs.1 hs.2 θ)]
      rw [heq]; exact hG_mean s hs
    have hH_bd : SatisfiesHardyBound 2 H :=
      (satisfiesHardyBound_iff 2 H).mpr ⟨‖g‖ ^ p, hH_mean⟩
    let H_hardy : DiskHardySpace 2 := mkOfDifferentiableOn H hH_diff hH_bd
    have hH_norm : ‖H_hardy‖ ≤ ‖g‖ ^ (p / 2) := by
      refine norm_le_of_forall_radialMean_le H_hardy
        (Real.rpow_nonneg (norm_nonneg g) _) fun s hs ↦ ?_
      have heq : radialMean 2 H_hardy s = radialMean 2 H s := by
        simp only [radialMean_def]; congr 1; funext θ
        dsimp only [H_hardy]
        rw [mkOfDifferentiableOn_apply_of_mem _ _ (mul_circleChar_mem_ball' hs.1 hs.2 θ)]
      have hpow_g : (‖g‖ ^ (p / 2)) ^ 2 = ‖g‖ ^ p := by
        rw [← Real.rpow_natCast (‖g‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg g),
          Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero]
      rw [heq, Real.rpow_two]
      exact (hH_mean s hs).trans_eq hpow_g.symm
    have h2 := norm_apply_le_two H_hardy hwr_mem
    have h2_sq : ‖H_hardy (w / (r : ℂ))‖ ^ 2 ≤ (1 - ‖w / (r : ℂ)‖ ^ 2)⁻¹ * ‖H_hardy‖ ^ 2 := by
      have hden_r : 0 < 1 - ‖w / (r : ℂ)‖ ^ 2 := by
        have hlt1 : ‖w / (r : ℂ)‖ < 1 := mem_ball_zero_iff.mp hwr_mem
        nlinarith [norm_nonneg (w / (r : ℂ))]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hden_r.le, Nat.cast_ofNat,
        show (-(1 / 2 : ℝ)) * 2 = -1 by ring, Real.rpow_neg_one] at hsq
      exact hsq
    have hG_bound : ‖g w‖ ^ p ≤ ‖H_hardy (w / (r : ℂ))‖ ^ 2 := by
      have hH_at : H_hardy (w / (r : ℂ)) = H (w / (r : ℂ)) :=
        mkOfDifferentiableOn_apply_of_mem _ _ hwr_mem
      rw [hH_at, hH_sq _ hwr_mem, bcfZeroExtend_of_mem G.1 hwr_mem]
      have hB1 : ‖B.1 ⟨w / (r : ℂ), hwr_mem⟩‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm B.1 _).trans hB_bl.isInnerElement.1
      have hmul : ‖g w‖ ≤ ‖G.1 ⟨w / (r : ℂ), hwr_mem⟩‖ := by
        have hev : g w = B.1 ⟨w / (r : ℂ), hwr_mem⟩ * G.1 ⟨w / (r : ℂ), hwr_mem⟩ := by
          have h1 := congrArg (fun x : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦
            x.1 ⟨w / (r : ℂ), hwr_mem⟩) hFr_eq
          simpa [Fr, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')] using h1
        rw [hev, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hB1
      exact Real.rpow_le_rpow (norm_nonneg _) hmul hp0.le
    have hH_norm_sq : ‖H_hardy‖ ^ 2 ≤ ‖g‖ ^ p := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hH_norm 2
      rwa [← Real.rpow_natCast (‖g‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg g),
        Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero] at hsq
    have hden_r' : 0 < 1 - (‖w‖ / r) ^ 2 := by
      have hlt1 : ‖w‖ / r < 1 := (div_lt_one hr_pos).mpr hwr
      nlinarith [div_nonneg (norm_nonneg w) hr_pos.le]
    have hnorm_wr : ‖w / (r : ℂ)‖ = ‖w‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    refine hG_bound.trans (h2_sq.trans ?_)
    rw [hnorm_wr]
    exact mul_le_mul_of_nonneg_left hH_norm_sq (inv_nonneg.mpr hden_r'.le)

/-- **Centner Prop 5.1 (root lower bound)**: if `Q : ℂ[X]` satisfies `Q.eval w = 0` for
`w ∈ Metric.ball (0 : ℂ) 1`, then `1 - ‖monomial p 0 - polyMulHardy p f Q‖ ^ p ≤ ‖w‖ ^ 2`. -/
theorem norm_root_sq_ge_one_sub_norm_rpow (f : DiskHardySpace p) (Q : ℂ[X])
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hQw : Q.eval w = 0) :
    1 - ‖monomial p 0 - polyMulHardy p f Q‖ ^ p ≤ ‖w‖ ^ 2 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hev := norm_eval_rpow_le_div_one_sub_sq (monomial p 0 - polyMulHardy p f Q) hw
  have hval : (monomial p 0 - polyMulHardy p f Q) w = 1 := by
    rw [DiskHardySpace.sub_apply, monomial_apply_of_mem 0 hw, pow_zero,
      polyMulHardy_apply_of_mem f Q hw, hQw, zero_mul, sub_zero]
  rw [hval, norm_one, Real.one_rpow, le_inv_mul_iff₀ hden_pos, mul_one] at hev
  linarith

end BoundaryAndCentner

end Papers.arxiv_2305_16068
