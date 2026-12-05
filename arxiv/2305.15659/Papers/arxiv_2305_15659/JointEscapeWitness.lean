module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.EllipticValley
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2305_15659.RandomlySmoothedEscape
import Papers.arxiv_2305_15659.SharpnessAwareEscape
import Papers.arxiv_2305_15659.SharpnessAwareTheorem

/-!
# End-to-End Joint Escape Witness on the Elliptic Valley Objective

This module combines `rs_escape_sharp_minima` (`Theorem 1`), `sam_escape_sharp_minima`
(`Theorem 2`), and the compact `d = 2, n = 2` elliptic valley witness `ellipticValley_joint_witness`
to certify that all hypotheses of both main escape theorems hold simultaneously on a concrete
non-degenerate domain object without vacuity.

## Main declarations

- `Papers.arxiv_2305_15659.ellipticValley_joint_escape_witness`: end-to-end joint instantiation of
  `rs_escape_sharp_minima` and `sam_escape_sharp_minima` on `ellipseLoss`, `ellipseSampleLoss`,
  `ellipsePhi`, and `ellipseXStar`, producing concrete positive parameters, probability `≥ 1 / 2`
  escape guarantees for both `Algorithm 1` and `Algorithm 2`, and a Stage 2 GD refinement target.

## Source correspondence

- End-to-end joint non-vacuity verification of `\label{thm:RS}` and `\label{thm:SAM}` on an
  interpolating valley satisfying `\label{as:local}`, and
  `\label{rmk:well_define}`: `main_ICML.tex` (Sections 2--4).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section JointEscapeWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Joint end-to-end witness demonstrating that all hypotheses of both `Theorem 1`
(`rs_escape_sharp_minima`) and `Theorem 2` (`sam_escape_sharp_minima`), including Remark 2
trajectory-wise nonvanishing sample gradients, are simultaneously satisfied on the `d = 2, n = 2`
compact elliptic valley `ellipseLoss` / `ellipseSampleLoss` / `ellipseXStar` for an explicit shared
initial point `x₀ = (√2 + z₀, 0)` and failure probability `δ = 1 / 4`, yielding probability
at least `1 / 2` guarantees for both Randomly Smoothed Perturbation and Sharpness-Aware
Perturbation together with Stage 2 gradient-descent refinement. -/
theorem ellipticValley_joint_escape_witness :
    ∃ (ε : ℝ) (η_rs ρ_rs eps0_rs : ℝ) (T_rs : ℕ)
      (C_init η_sam ρ_sam eps0_sam c_gd C_gd : ℝ) (T_sam : ℕ)
      (x0 : EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ 0 < η_rs ∧ 0 < ρ_rs ∧ 0 < eps0_rs ∧ 0 < T_rs ∧
      0 < C_init ∧ 0 < η_sam ∧ 0 < ρ_sam ∧ 0 < eps0_sam ∧ 0 < c_gd ∧ 0 < C_gd ∧ 0 < T_sam ∧
      x0 ∈ Metric.thickening (1 / 4) ellipseXStar ∧
      (1 / 2 : ℝ) ≤
        (rsMeasure (EuclideanSpace ℝ (Fin 2)) T_rs).real
          {ω : RSSampleSpace (EuclideanSpace ℝ (Fin 2)) T_rs |
            IsApproxFlatLocalMin ellipseLoss ellipsePhi ε (Real.sqrt ε)
              (rsOutput ellipseLoss η_rs (1 / smoothnessBounds_ellipse.beta)
                ρ_rs eps0_rs x0 T_rs ω)} ∧
      (1 / 5 : ℝ) * eps0_sam ≤ C_init * Real.sqrt ε ∧
      (1 / 2 : ℝ) ≤
        (samMeasure 2 T_sam).real
          {ω : SAMSampleSpace 2 T_sam |
            samOutput ellipseLoss ellipseSampleLoss η_sam (1 / smoothnessBounds_ellipse.beta)
              ρ_sam eps0_sam x0 T_sam ω ∈ Metric.thickening (1 / 4) ellipseXStar ∧
            IsApproxFlatLocalMin ellipseLoss ellipsePhi ((1 / 5 : ℝ) * eps0_sam) (Real.sqrt ε / 2)
              (samOutput ellipseLoss ellipseSampleLoss η_sam (1 / smoothnessBounds_ellipse.beta)
                ρ_sam eps0_sam x0 T_sam ω)} ∧
      (∀ xHat : EuclideanSpace ℝ (Fin 2), xHat ∈ Metric.thickening (1 / 4) ellipseXStar →
        IsApproxFlatLocalMin ellipseLoss ellipsePhi (C_init * Real.sqrt ε)
          (Real.sqrt ε / 2) xHat →
        let η_gd := c_gd * ε
        let gdIter : ℕ → EuclideanSpace ℝ (Fin 2) :=
          fun k ↦ (fun z ↦ z - η_gd • gradient ellipseLoss z)^[k] xHat
        ∃ T_gd : ℕ,
          (T_gd : ℝ) ≤ C_gd * ε⁻¹ * Real.log (1 / ε) ∧
          gdIter T_gd ∈ Metric.thickening (1 / 4) ellipseXStar ∧
          IsApproxFlatLocalMin ellipseLoss ellipsePhi ε (Real.sqrt ε) (gdIter T_gd)) := by
  let hnb := localMinimaNeighborhood_ellipse
  let sb := smoothnessBounds_ellipse
  let her := empiricalRiskLoss_ellipse
  let ssb := sampleSmoothnessBounds_ellipse
  obtain ⟨ζ_rs, hζ_rs_mem, ε_max_rs, hε_rs_pos, C_η_rs, hCη_rs_pos, C_ρ_rs, hCρ_rs_pos,
      C_eps0_rs, hCeps0_rs_pos, C_T_rs, hCT_rs_pos, hrs⟩ :=
    rs_escape_sharp_minima hnb sb
  obtain ⟨ζ_sam, hζ_sam_mem, ε_max_sam, hε_sam_pos, C_η_sam, hCη_sam_pos, C_ρ_sam, hCρ_sam_pos,
      C_eps0_sam, hCeps0_sam_pos, C_T_sam, hCT_sam_pos, C_init, hCinit_pos, c_gd, hc_gd_pos,
      C_gd, hC_gd_pos, hsam⟩ :=
    sam_escape_sharp_minima hnb sb her ssb
  let z0 : ℝ := min (ζ_rs / 2) (min (ζ_sam / 2) (1 / 8))
  have hz0_pos : 0 < z0 := lt_min (half_pos hζ_rs_mem.1)
    (lt_min (half_pos hζ_sam_mem.1) (by norm_num))
  have hz0_lt_rs : z0 < ζ_rs := (min_le_left _ _).trans_lt (half_lt_self hζ_rs_mem.1)
  have hz0_lt_sam : z0 < ζ_sam :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hζ_sam_mem.1)
  have hz0_le_eighth : z0 ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let x0 : E2 := !₂[Real.sqrt 2 + z0, 0]
  have hx0_mem : ∀ {r : ℝ}, z0 < r → x0 ∈ Metric.thickening r ellipseXStar := fun {r} hr ↦ by
    rw [Metric.mem_thickening_iff]
    refine ⟨ellipseFlatPos, ellipseFlatPos_mem_ellipseXStar, ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖x0 - ellipseFlatPos‖ = z0 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hz0_pos.le]
      congr 1
      have hsq : ‖x0 - ellipseFlatPos‖ ^ 2 =
          (x0.ofLp 0 - ellipseFlatPos.ofLp 0) ^ 2 + (x0.ofLp 1 - ellipseFlatPos.ofLp 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      simp [x0]
    linarith
  have hx0_quarter : x0 ∈ Metric.thickening (1 / 4) ellipseXStar :=
    hx0_mem (hz0_le_eighth.trans_lt (by norm_num))
  have hx0_rs : x0 ∈ Metric.thickening ζ_rs ellipseXStar := hx0_mem hz0_lt_rs
  have hx0_sam : x0 ∈ Metric.thickening ζ_sam ellipseXStar := hx0_mem hz0_lt_sam
  let δ : ℝ := 1 / 4
  have hδ_pos : 0 < δ := by norm_num
  have hδ_lt : δ < 1 := by norm_num
  let ε : ℝ := min ε_max_rs (min ε_max_sam (1 / (80 * C_η_sam + 1)))
  have hε_pos : 0 < ε := lt_min hε_rs_pos (lt_min hε_sam_pos (by positivity))
  have hε_le_rs : ε ≤ ε_max_rs := min_le_left _ _
  have hε_le_sam : ε ≤ ε_max_sam := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_small : ε ≤ 1 / (80 * C_η_sam + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let η_rs : ℝ := C_η_rs * δ * ε
  let ρ_rs : ℝ := C_ρ_rs * δ * Real.sqrt ε
  let eps0_rs : ℝ := C_eps0_rs * δ ^ (3 / 2 : ℝ) * ε
  let T_rs : ℕ := ⌈C_T_rs * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)⌉₊
  let d : ℕ := Module.finrank ℝ E2
  let ν : ℝ := samNu d ε
  let η_sam : ℝ := C_η_sam * ν * δ * ε
  let ρ_sam : ℝ := C_ρ_sam * ν * δ * Real.sqrt ε
  let eps0_sam : ℝ := C_eps0_sam * ν ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε
  let T_sam : ℕ := ⌈C_T_sam * (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) *
    δ ^ (-4 : ℝ)⌉₊
  have hd_eq : d = 2 := by dsimp [d]; rw [finrank_euclideanSpace_fin]
  have hd_pos : 0 < d := by rw [hd_eq]; norm_num
  have hν_pos : 0 < ν := samNu_pos hd_pos hε_pos
  have hν_le_2 : ν ≤ 2 := by
    have h1 : ν ≤ (d : ℝ) := min_le_left _ _
    simpa [hd_eq] using h1
  have hη_sam_pos : 0 < η_sam := mul_pos (mul_pos (mul_pos hCη_sam_pos hν_pos) hδ_pos) hε_pos
  have hη_sam_le : η_sam ≤ 1 / 40 := by
    have hprod_le : C_η_sam * ν * δ * ε ≤ C_η_sam * 2 * (1 / 4) * (1 / (80 * C_η_sam + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hν_le_2 hCη_sam_pos.le) hδ_pos.le)
        hε_le_small hε_pos.le (by positivity)
    have hfrac : C_η_sam * 2 * (1 / 4) * (1 / (80 * C_η_sam + 1)) ≤ 1 / 40 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hCη_sam_pos]
    exact hprod_le.trans hfrac
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hη'_pos : 0 < 1 / sb.beta := one_div_pos.mpr hβ_pos
  have hη'_le : 1 / sb.beta ≤ 1 / 40 := by
    have h64 : (64 : ℝ) ≤ sb.beta := sixtyFour_le_smoothnessBounds_ellipse_beta
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hwd :
      ∀ (T' : ℕ) (samples : Fin T' → Fin 2 × ℝ), (∀ s : Fin T', |(samples s).2| ≤ 1) →
        ∀ t (ht : t ≤ T') (i : Fin 2),
          gradient (ellipseSampleLoss i)
            (samIterate ellipseLoss ellipseSampleLoss η_sam (1 / sb.beta) ρ_sam eps0_sam
              x0 samples t ht) ≠ 0 := by
    intro T' samples _ t ht i
    exact (samIterate_sampleGrad_ne_zero_ellipse hη_sam_pos hη_sam_le hη'_pos hη'_le
      (by linarith) (by linarith) samples t ht).2 i
  have hrs_prob := hrs hε_pos hε_le_rs hδ_pos hδ_lt hx0_rs
  obtain ⟨hsam_le, hsam_prob, hsam_gd⟩ := hsam hε_pos hε_le_sam hδ_pos hδ_lt hx0_sam hwd
  have hhalf : (1 / 2 : ℝ) = 1 - 2 * δ := by dsimp only [δ]; norm_num
  have hT_rs_pos : 0 < T_rs := Nat.ceil_pos.mpr (by
    exact mul_pos (mul_pos hCT_rs_pos (Real.rpow_pos_of_pos hε_pos _))
      (Real.rpow_pos_of_pos hδ_pos _))
  have hT_sam_pos : 0 < T_sam := Nat.ceil_pos.mpr (by
    have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hmax_pos : 0 < max (1 : ℝ) (1 / ((d : ℝ) ^ 3 * ε)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    exact mul_pos (mul_pos (mul_pos (mul_pos hCT_sam_pos (inv_pos.mpr hd_cast_pos))
      (Real.rpow_pos_of_pos hε_pos _)) hmax_pos) (Real.rpow_pos_of_pos hδ_pos _))
  refine ⟨ε, η_rs, ρ_rs, eps0_rs, T_rs, C_init, η_sam, ρ_sam, eps0_sam, c_gd, C_gd, T_sam, x0,
    hε_pos, mul_pos (mul_pos hCη_rs_pos hδ_pos) hε_pos,
    mul_pos (mul_pos hCρ_rs_pos hδ_pos) (Real.sqrt_pos.mpr hε_pos),
    mul_pos (mul_pos hCeps0_rs_pos (Real.rpow_pos_of_pos hδ_pos _)) hε_pos,
    hT_rs_pos, hCinit_pos, hη_sam_pos,
    mul_pos (mul_pos (mul_pos hCρ_sam_pos hν_pos) hδ_pos) (Real.sqrt_pos.mpr hε_pos),
    mul_pos (mul_pos (mul_pos hCeps0_sam_pos (Real.rpow_pos_of_pos hν_pos _))
      (Real.rpow_pos_of_pos hδ_pos _)) hε_pos,
    hc_gd_pos, hC_gd_pos, hT_sam_pos, hx0_quarter,
    hhalf ▸ hrs_prob, hsam_le, hhalf ▸ hsam_prob, hsam_gd⟩

end JointEscapeWitness

end Papers.arxiv_2305_15659
