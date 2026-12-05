module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.LMOSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Localized $L^2$ Oscillation for $\mathrm{LMO}(\mathbb{R}^d)$ and Logarithmic Test Functions

This module formalizes the localized $L^2$ oscillation bound on dilated cubes $2Q$ for
functions in $\mathrm{LMO}(\mathbb{R}^d)$ and the radial and shifted-difference logarithmic test
functions $\log \|x\|$ and $\log \|x - s\| - \log \|x + s\|$, proving cube average estimates
and uniform $\mathrm{BMO}(\mathbb{R}^d)$ norm bounds in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.exists_l2_osc_dilate_two_le_div_cubeLogDist`: localized $L^2$
  oscillation control on $2Q$ by $\|f\|_{\mathrm{LMO}} / L(Q)$.
* `Papers.arxiv_2308_10887.logNormFun`, `Papers.arxiv_2308_10887.logDiffFun`: the radial
  logarithm $\log \|x\|$ and shifted difference $\log_{s,-s}(x) = \log \|x - s\| - \log \|x + s\|$.
* `Papers.arxiv_2308_10887.exists_abs_cubeAvg_logNormFun_sub_le`,
  `Papers.arxiv_2308_10887.exists_abs_cubeAvg_logNormFun_shift_sub_le`,
  `Papers.arxiv_2308_10887.exists_abs_cubeAvg_logDiffFun_sub_le`: cube average estimates for
  $\log \|x\|$, $\log \|x - s\|$, and $\log_{s,-s}$.
* `Papers.arxiv_2308_10887.memCubeBMO_logNormFun`,
  `Papers.arxiv_2308_10887.memCubeBMO_logDiffFun`,
  `Papers.arxiv_2308_10887.exists_cubeBMONorm_logDiffFun_le`: $\mathrm{BMO}(\mathbb{R}^d)$
  membership and uniform normed $\mathrm{BMO}$ bound for $\log_{s,-s}$.

## Source correspondence

* `main.tex`: §1.4 (logarithmic test functions), §3.2 (Lemmas
  3.1–3.2), and §4.1 (localized $L^2$
  oscillation estimate for $\mathrm{LMO}$ functions).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

/-! ### Localized $L^2$ oscillation bound for $\mathrm{LMO}$ functions (`main.tex` §4.1) -/

section LMOLogFunctions

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem cubeLogDist_le_mul_dilate_two (Q : Cube d) :
    cubeLogDist Q ≤ (Real.log 2 + 1) * cubeLogDist (Q.dilate 2 two_pos) := by
  set Q2 := Q.dilate 2 two_pos
  have hle : enclosingUnitSideLength Q ≤ enclosingUnitSideLength Q2 := by
    rw [enclosingUnitSideLength_def]
    refine csSup_le (nonempty_enclosingSpan Q) ?_
    rintro x (rfl | ⟨i, rfl⟩)
    · exact max_le ((ℓ_le_enclosingUnitSideLength Q2).trans' (by
        simp only [Q2, Cube.dilate_ℓ]; linarith [Q.ℓ_pos])) (one_le_enclosingUnitSideLength Q2)
    · refine le_trans ?_ (coordSpan_le_enclosingUnitSideLength Q2 i)
      simp only [Q2, Cube.dilate_c, Cube.dilate_ℓ]; rw [show 2 * Q.ℓ / 2 = Q.ℓ by ring]
      linarith [max_le_max_right (1 / 2) (by linarith [Q.ℓ_pos] : Q.c i + Q.ℓ / 2 ≤ Q.c i + Q.ℓ),
        min_le_min_right (-(1 / 2)) (by linarith [Q.ℓ_pos] : Q.c i - Q.ℓ ≤ Q.c i - Q.ℓ / 2)]
  set M2 := max (enclosingUnitSideLength Q2 / Q2.ℓ) (enclosingUnitSideLength Q2)
  have hmax2_pos : 0 < M2 := lt_of_lt_of_le (enclosingUnitSideLength_pos Q2) (le_max_right _ _)
  have h1 : enclosingUnitSideLength Q / Q.ℓ ≤ 2 * M2 := by
    rw [show enclosingUnitSideLength Q / Q.ℓ = 2 * (enclosingUnitSideLength Q / Q2.ℓ) by
      simp only [Q2, Cube.dilate_ℓ]; field_simp [Q.ℓ_ne_zero]]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hle Q2.ℓ_nonneg).trans (le_max_left _ _)) zero_le_two
  have h2 : enclosingUnitSideLength Q ≤ 2 * M2 :=
    hle.trans ((le_max_right _ _).trans (le_mul_of_one_le_left hmax2_pos.le one_le_two))
  have hlog := (Real.log_le_log
    (lt_of_lt_of_le (enclosingUnitSideLength_pos Q) (le_max_right _ _)) (max_le h1 h2)).trans_eq
    (Real.log_mul two_ne_zero hmax2_pos.ne')
  have hL2 := one_le_cubeLogDist Q2
  simp only [cubeLogDist_def] at hL2 ⊢; nlinarith [Real.log_nonneg one_le_two]

private theorem cubeLogDist_le_of_subset_small_or_far [NeZero d] {P R : Cube d}
    (hsub : R.toSet ⊆ P.toSet) (hcase : P.ℓ ≤ 2 ∨ 2 * Real.sqrt d * P.ℓ < ‖P.c‖) :
    cubeLogDist P ≤ 2 * (Real.log (2 * Real.sqrt d + 7) + 1) ^ 2 * cubeLogDist R := by
  have hRℓ : R.ℓ ≤ P.ℓ := Cube.ℓ_le_of_toSet_subset hsub
  have hRc_dist : dist R.c P.c ≤ Real.sqrt d * (P.ℓ / 2) :=
    P.dist_center_le_of_mem (hsub R.center_mem_toSet)
  set sd := Real.sqrt d; have hsd_nn : 0 ≤ sd := Real.sqrt_nonneg d
  have htri : ‖P.c‖ ≤ ‖R.c‖ + dist R.c P.c := by
    rw [dist_eq_norm, norm_sub_rev]; exact norm_le_insert' P.c R.c
  have hscale : scaleAnchor P ≤ (2 * sd + 3) * scaleAnchor R := by
    rcases hcase with hP2 | hPfar
    · rcases le_or_gt ‖P.c‖ (2 * sd + 2) with hc | hc
      · exact (max_le (by linarith) (max_le (by linarith) (by linarith)) :
            scaleAnchor P ≤ 2 * sd + 3).trans
          (le_mul_of_one_le_right (by positivity) (one_le_scaleAnchor R))
      · have hRc_ge : ‖P.c‖ / 2 ≤ ‖R.c‖ := by
          have : sd * (P.ℓ / 2) ≤ sd := by nlinarith
          linarith only [hRc_dist, htri, this, hc, hsd_nn]
        rw [show scaleAnchor P = ‖P.c‖ from by
          rw [scaleAnchor_def]; exact max_eq_left (by linarith [max_le hP2 one_le_two])]
        have h2 : ‖P.c‖ ≤ 2 * scaleAnchor R := by
          rw [scaleAnchor_def]; linarith only [hRc_ge, le_max_left ‖R.c‖ (max R.ℓ 1)]
        exact h2.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hsd_nn]) (scaleAnchor_pos R).le)
    · have hRc_ge : ‖P.c‖ / 2 ≤ ‖R.c‖ := by
        have : sd * (P.ℓ / 2) < ‖P.c‖ / 4 := by linarith only [hPfar]
        linarith only [hRc_dist, htri, this, norm_nonneg P.c]
      have hsd1 : 1 ≤ sd := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos d)
      have hPℓ_lt : P.ℓ < ‖P.c‖ := by nlinarith [P.ℓ_pos]
      rcases le_or_gt 1 ‖P.c‖ with hPc1 | hPc1
      · rw [show scaleAnchor P = ‖P.c‖ from by
          rw [scaleAnchor_def]; exact max_eq_left (max_le hPℓ_lt.le hPc1)]
        have h2 : ‖P.c‖ ≤ 2 * scaleAnchor R := by
          rw [scaleAnchor_def]; linarith [le_max_left ‖R.c‖ (max R.ℓ 1)]
        exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (scaleAnchor_pos R).le)
      · rw [show scaleAnchor P = 1 by
          rw [scaleAnchor_def, max_eq_right (by linarith : P.ℓ ≤ 1), max_eq_right hPc1.le]]
        exact (one_le_scaleAnchor R).trans
          (le_mul_of_one_le_left (scaleAnchor_pos R).le (by linarith))
  set MP := max (scaleAnchor P / P.ℓ) (scaleAnchor P)
  set MR := max (scaleAnchor R / R.ℓ) (scaleAnchor R)
  have hMP_le : MP ≤ (2 * sd + 3) * MR := max_le
    (((div_le_div₀ (mul_nonneg (by positivity) (scaleAnchor_pos R).le) hscale R.ℓ_pos hRℓ).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    (hscale.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  have hMP1 : 1 ≤ MP := (one_le_scaleAnchor P).trans (le_max_right _ _)
  have hMR1 : 1 ≤ MR := (one_le_scaleAnchor R).trans (le_max_right _ _)
  have hlog := (Real.log_le_log (zero_lt_one.trans_le hMP1) hMP_le).trans_eq
    (Real.log_mul (by positivity) (zero_lt_one.trans_le hMR1).ne')
  have hlog_c : Real.log (2 * sd + 3) ≤ Real.log (2 * sd + 7) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_c_nn : 0 ≤ Real.log (2 * sd + 7) := Real.log_nonneg (by linarith)
  have hap : approxLogDist P ≤ (Real.log (2 * sd + 7) + 1) * approxLogDist R := by
    simp only [approxLogDist_def]; nlinarith [Real.log_nonneg hMR1]
  have hapR : approxLogDist R ≤ (Real.log (2 * sd + 7) + 1) * cubeLogDist R := by
    nlinarith [approxLogDist_le_mul_cubeLogDist R,
      (Real.log_le_log (by positivity) (by linarith) : Real.log (sd + 1) ≤ Real.log (2 * sd + 7)),
      one_le_cubeLogDist R]
  calc cubeLogDist P ≤ 2 * approxLogDist P := cubeLogDist_le_two_mul_approxLogDist P
    _ ≤ 2 * ((Real.log (2 * sd + 7) + 1) * approxLogDist R) := by linarith
    _ ≤ 2 * ((Real.log (2 * sd + 7) + 1) * ((Real.log (2 * sd + 7) + 1) * cubeLogDist R)) := by
        nlinarith [show 0 < Real.log (2 * sd + 7) + 1 by linarith]
    _ = 2 * (Real.log (2 * sd + 7) + 1) ^ 2 * cubeLogDist R := by ring

private theorem cubeOsc_dyadicStepFun_le_of_subset {P R : Cube d} (m : ℕ)
    (hf : IntegrableOn f P.toSet volume) (hsub : R.toSet ⊆ P.toSet)
    {M : ℝ≥0} (hM : ∀ S : Cube d, S.toSet ⊆ P.toSet → P.ℓ / (2 : ℝ) ^ m ≤ S.ℓ → cubeOsc f S ≤ M) :
    cubeOsc (dyadicStepFun P m f) R ≤ (2 * 4 ^ d : ℝ≥0) * (M : ℝ≥0∞) := by
  classical
  set h := P.ℓ / (2 : ℝ) ^ m
  have hh_pos : 0 < h := div_pos P.ℓ_pos (pow_pos two_pos m)
  have hh_le_P : h ≤ P.ℓ := div_le_self P.ℓ_pos.le (by exact_mod_cast Nat.one_le_two_pow)
  set L := min P.ℓ (4 * max h R.ℓ); have hL_pos : 0 < L := lt_min P.ℓ_pos (by positivity)
  set T := subcubeCoverIn P R L hL_pos
  have hTP : T.toSet ⊆ P.toSet := subcubeCoverIn_toSet_subset hL_pos (min_le_left _ _)
  have hMT : cubeOsc f T ≤ M := hM T hTP (by
    simp only [T, subcubeCoverIn_ℓ, L]; exact le_min hh_le_P (by linarith [le_max_left h R.ℓ]))
  have hcell_sub : ∀ x ∈ R.toSet,
      (dyadicSubcube P m (dyadicCellIdx P m x)).toSet ⊆ T.toSet := by
    intro x hx; rcases le_total P.ℓ (4 * max h R.ℓ) with hP4 | h4P
    · rw [subcubeCoverIn_toSet_eq_of_eq hL_pos (min_eq_left hP4)]
      exact dyadicSubcube_toSet_subset P m _
    · refine subset_subcubeCoverIn hL_pos (dyadicSubcube_toSet_subset P m _) (min_le_left _ _)
        fun i ↦ ?_
      have hxcell := abs_le.1 (mem_dyadicSubcube_dyadicCellIdx (hsub hx) m i)
      have hxR := abs_le.1 (hx i)
      have hcell_ℓ : (dyadicSubcube P m (dyadicCellIdx P m x)).ℓ = h := by
        simp only [dyadicSubcube_ℓ, h]
      rw [hcell_ℓ, show L = 4 * max h R.ℓ from min_eq_right h4P, ← le_sub_iff_add_le, abs_le]
      constructor <;>
        linarith [hxcell.1, hxcell.2, hxR.1, hxR.2, le_max_left h R.ℓ, le_max_right h R.ℓ]
  rcases le_or_gt R.ℓ h with hR_small | hR_large
  · refine (cubeOsc_le _ R (cubeAvg f T)).trans
      ((laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_))
    filter_upwards [ae_restrict_mem R.measurableSet_toSet] with x hx
    rw [dyadicStepFun_apply_of_mem (hsub hx)]
    have hL_le_4h : L ≤ 4 * h := (min_le_right _ _).trans_eq (by rw [max_eq_left hR_small])
    have hratio : (T.ℓ / (dyadicSubcube P m (dyadicCellIdx P m x)).ℓ) ^ d ≤ 4 ^ d := by
      simp only [T, subcubeCoverIn_ℓ, dyadicSubcube_ℓ]
      exact pow_le_pow_left₀ (div_nonneg hL_pos.le hh_pos.le)
        ((div_le_iff₀ hh_pos).2 (hL_le_4h.trans_eq (by ring))) d
    have hratio_enn :
        ENNReal.ofReal ((T.ℓ / (dyadicSubcube P m (dyadicCellIdx P m x)).ℓ) ^ d) ≤
          (4 ^ d : ℝ≥0) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by push_cast; exact hratio)
    calc ‖cubeAvg f (dyadicSubcube P m (dyadicCellIdx P m x)) - cubeAvg f T‖ₑ
        ≤ 2 * ENNReal.ofReal ((T.ℓ / (dyadicSubcube P m (dyadicCellIdx P m x)).ℓ) ^ d) *
            cubeOsc f T := enorm_cubeAvg_sub_le_of_subset (hcell_sub x hx) (hf.mono_set hTP)
      _ ≤ 2 * (4 ^ d : ℝ≥0) * (M : ℝ≥0∞) := by gcongr
      _ = ((2 * 4 ^ d : ℝ≥0) : ℝ≥0∞) * (M : ℝ≥0∞) := by push_cast; ring
  · let J := Finset.univ.filter fun j : Fin d → Fin (2 ^ m) ↦ (dyadicSubcube P m j).toSet ⊆ T.toSet
    have hR_cover : R.toSet ⊆ ⋃ j ∈ J, (dyadicSubcube P m j).toSet := fun x hx ↦
      mem_iUnion.2 ⟨dyadicCellIdx P m x, mem_iUnion.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hcell_sub x hx⟩,
          mem_dyadicSubcube_dyadicCellIdx (hsub hx) m⟩⟩
    have hint_le :
        ∫⁻ x in R.toSet, ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ ∂volume ≤
          ∫⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume := by
      calc ∫⁻ x in R.toSet, ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ ∂volume
          ≤ ∫⁻ x in ⋃ j ∈ J, (dyadicSubcube P m j).toSet,
              ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ ∂volume := lintegral_mono_set hR_cover
        _ = ∑ j ∈ J, ∫⁻ x in (dyadicSubcube P m j).toSet,
              ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ ∂volume := lintegral_biUnion_finset₀
              (fun _ _ _ _ hne ↦ aedisjoint_dyadicSubcube P m hne)
              (fun j _ ↦ (dyadicSubcube P m j).measurableSet_toSet.nullMeasurableSet) _
        _ ≤ ∑ j ∈ J, ∫⁻ x in (dyadicSubcube P m j).toSet, ‖f x - cubeAvg f T‖ₑ ∂volume := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hae_j :
                (fun x ↦ ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ) =ᵐ[
                  volume.restrict (dyadicSubcube P m j).toSet]
                fun _ ↦ ‖cubeAvg f (dyadicSubcube P m j) - cubeAvg f T‖ₑ := by
              filter_upwards [dyadicStepFun_ae_eq_on_subcube P m f j] with x hx; rw [hx]
            rw [lintegral_congr_ae hae_j, setLIntegral_const]
            have havg_sub : cubeAvg f (dyadicSubcube P m j) - cubeAvg f T =
                cubeAvg (fun x ↦ f x - cubeAvg f T) (dyadicSubcube P m j) := by
              simpa [sub_eq_add_neg] using
                (cubeAvg_add_const ((hf.mono_set hTP).mono_set (Finset.mem_filter.1 hj).2)
                  (-cubeAvg f T)).symm
            have hen : ‖cubeAvg f (dyadicSubcube P m j) - cubeAvg f T‖ₑ ≤
                ⨍⁻ x in (dyadicSubcube P m j).toSet, ‖f x - cubeAvg f T‖ₑ ∂volume := by
              rw [havg_sub]; exact enorm_cubeAvg_le _ _
            exact (mul_le_mul_of_nonneg_right hen zero_le).trans_eq (by
              rw [setLAverage_eq]
              exact ENNReal.div_mul_cancel (dyadicSubcube P m j).volume_toSet_ne_zero
                (dyadicSubcube P m j).volume_toSet_ne_top)
        _ = ∫⁻ x in ⋃ j ∈ J, (dyadicSubcube P m j).toSet, ‖f x - cubeAvg f T‖ₑ ∂volume :=
            (lintegral_biUnion_finset₀ (fun _ _ _ _ hne ↦ aedisjoint_dyadicSubcube P m hne)
              (fun j _ ↦ (dyadicSubcube P m j).measurableSet_toSet.nullMeasurableSet) _).symm
        _ ≤ ∫⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume :=
            lintegral_mono_set (iUnion₂_subset fun _ hj ↦ (Finset.mem_filter.1 hj).2)
    have hL_le_4R : L ≤ 4 * R.ℓ := (min_le_right _ _).trans_eq (by rw [max_eq_right hR_large.le])
    have hvol_ratio : volume T.toSet / volume R.toSet ≤ (4 ^ d : ℝ≥0) := by
      rw [T.volume_toSet, R.volume_toSet]; simp only [T, subcubeCoverIn_ℓ]
      rw [← ENNReal.ofReal_div_of_pos (pow_pos R.ℓ_pos d), ← div_pow, ← ENNReal.ofReal_coe_nnreal]
      have hp : (L / R.ℓ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀
        (div_nonneg hL_pos.le R.ℓ_nonneg) ((div_le_iff₀ R.ℓ_pos).2 (hL_le_4R.trans_eq (by ring))) d
      exact ENNReal.ofReal_le_ofReal (by simpa using hp)
    refine (cubeOsc_le _ R (cubeAvg f T)).trans ?_
    calc ⨍⁻ x in R.toSet, ‖dyadicStepFun P m f x - cubeAvg f T‖ₑ ∂volume
        ≤ (∫⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume) / volume R.toSet := by
          rw [setLAverage_eq]; exact ENNReal.div_le_div_right hint_le _
      _ = (volume T.toSet / volume R.toSet) * ⨍⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume := by
          simp only [setLAverage_eq, div_eq_mul_inv]
          calc (∫⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume) * (volume R.toSet)⁻¹
              = (volume T.toSet * (volume T.toSet)⁻¹) *
                  ((∫⁻ x in T.toSet, ‖f x - cubeAvg f T‖ₑ ∂volume) * (volume R.toSet)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel T.volume_toSet_ne_zero T.volume_toSet_ne_top, one_mul]
            _ = _ := by ac_rfl
      _ ≤ (4 ^ d : ℝ≥0) * (2 * cubeOsc f T) :=
          mul_le_mul' hvol_ratio (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc (hf.mono_set hTP))
      _ ≤ (4 ^ d : ℝ≥0) * (2 * (M : ℝ≥0∞)) := by gcongr
      _ = ((2 * 4 ^ d : ℝ≥0) : ℝ≥0∞) * (M : ℝ≥0∞) := by push_cast; ring

private theorem card_dyadicSubcube_inter_closedBall_le {d : ℕ} (P : Cube d) (m : ℕ)
    {R0 : ℝ} (_hR0_pos : 0 < R0) (h2R0 : 2 * R0 < P.ℓ / (2 : ℝ) ^ m)
    [DecidablePred fun j : Fin d → Fin (2 ^ m) ↦
      ((dyadicSubcube P m j).toSet ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty] :
    (Finset.univ.filter fun j : Fin d → Fin (2 ^ m) ↦
      ((dyadicSubcube P m j).toSet ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty).card ≤
      2 ^ d := by
  set J_near := Finset.univ.filter fun j : Fin d → Fin (2 ^ m) ↦
    ((dyadicSubcube P m j).toSet ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty
  have hcoord : ∀ i : Fin d, ∃ a : ℕ, ∀ j ∈ J_near, a ≤ (j i : ℕ) ∧ (j i : ℕ) ≤ a + 1 := by
    intro i; by_cases hne : (J_near.image (fun j ↦ (j i : ℕ))).Nonempty
    · refine ⟨(J_near.image (fun j ↦ (j i : ℕ))).min' hne, fun j hj ↦ ?_⟩
      rcases Finset.mem_image.1 (Finset.min'_mem (J_near.image (fun j ↦ (j i : ℕ))) hne) with
        ⟨j₀, hj₀, _⟩
      refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj), ?_⟩
      rcases Finset.mem_filter.1 hj with ⟨_, x, hxS, hxB⟩
      rcases Finset.mem_filter.1 hj₀ with ⟨_, x₀, hx₀S, hx₀B⟩
      have hx_abs := abs_le.1 ((abs_apply_le_norm x i).trans (mem_closedBall_zero_iff.1 hxB))
      have hx₀_abs := abs_le.1 ((abs_apply_le_norm x₀ i).trans (mem_closedBall_zero_iff.1 hx₀B))
      have hx_cell := abs_le.1 (hxS i); have hx₀_cell := abs_le.1 (hx₀S i)
      simp only [dyadicSubcube_c, dyadicSubcube_ℓ] at hx_cell hx₀_cell
      set h := P.ℓ / (2 : ℝ) ^ m; have hh_pos : 0 < h := div_pos P.ℓ_pos (pow_pos two_pos m)
      have hmul : ((j i : ℕ) : ℝ) * h < (((j₀ i : ℕ) : ℝ) + 2) * h := by
        linarith only [hx_cell.1, hx₀_cell.2, hx_abs.2, hx₀_abs.1, h2R0]
      have hnat_lt : (j i : ℕ) < (j₀ i : ℕ) + 2 := by
        exact_mod_cast lt_of_mul_lt_mul_right hmul hh_pos.le
      omega
    · exact ⟨0, fun j hj ↦ False.elim (hne ⟨(j i : ℕ), Finset.mem_image_of_mem _ hj⟩)⟩
  choose a ha using hcoord
  have hsub : J_near ⊆ Fintype.piFinset fun i : Fin d ↦
      Finset.univ.filter fun c : Fin (2 ^ m) ↦ a i ≤ (c : ℕ) ∧ (c : ℕ) ≤ a i + 1 := fun j hj ↦
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ha i j hj⟩
  calc J_near.card ≤ (Fintype.piFinset fun i : Fin d ↦
        Finset.univ.filter fun c : Fin (2 ^ m) ↦ a i ≤ (c : ℕ) ∧ (c : ℕ) ≤ a i + 1).card :=
      Finset.card_le_card hsub
    _ = ∏ i : Fin d,
        (Finset.univ.filter fun c : Fin (2 ^ m) ↦ a i ≤ (c : ℕ) ∧ (c : ℕ) ≤ a i + 1).card :=
      Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin d, 2 := Finset.prod_le_prod fun i _ ↦ by
      have himg : ((Finset.univ.filter fun c : Fin (2 ^ m) ↦
            a i ≤ (c : ℕ) ∧ (c : ℕ) ≤ a i + 1).image (fun c : Fin (2 ^ m) ↦ (c : ℕ))) ⊆
          {a i, a i + 1} := by
        intro n hn; rcases Finset.mem_image.1 hn with ⟨c, hc, rfl⟩
        have := (Finset.mem_filter.1 hc).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
        (Finset.card_le_card himg)).trans (Finset.card_insert_le _ _)
    _ = 2 ^ d := by simp

private theorem lmoSeminorm_div_cubeLogDist_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {Q S : Cube d} {K : ℝ≥0} (hlog_comp : cubeLogDist Q ≤ (K : ℝ) * cubeLogDist S) :
    lmoSeminorm f / ENNReal.ofReal (cubeLogDist S) ≤
      (K : ℝ≥0∞) * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) := by
  have hOfQ_pos : ENNReal.ofReal (cubeLogDist Q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (cubeLogDist_pos Q)).ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (cubeLogDist_pos S)).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  calc lmoSeminorm f = lmoSeminorm f * 1 := (mul_one _).symm
    _ ≤ lmoSeminorm f *
          ((K : ℝ≥0∞) * ENNReal.ofReal (cubeLogDist S) / ENNReal.ofReal (cubeLogDist Q)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [ENNReal.le_div_iff_mul_le (Or.inl hOfQ_pos) (Or.inl ENNReal.ofReal_ne_top), one_mul,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
        exact ENNReal.ofReal_le_ofReal hlog_comp
    _ = (K : ℝ≥0∞) * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) *
          ENNReal.ofReal (cubeLogDist S) := by simp only [div_eq_mul_inv]; ac_rfl

private theorem setLAverage_enorm_sub_dyadicStepFun_sq_rpow_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume) (P : Cube d) (m : ℕ)
    {R0 : ℝ} (hR0_pos : 0 < R0) (h2R0 : 2 * R0 < P.ℓ / (2 : ℝ) ^ m) {B : ℝ≥0∞}
    (hnear : (1 / (2 : ℝ≥0∞) ^ (m * d)) * (cubeJohnNirenbergL2Const d * lmoSeminorm f) ^ (2 : ℝ) ≤
      B ^ (2 : ℝ))
    (hfar : ∀ j : Fin d → Fin (2 ^ m),
      ¬((dyadicSubcube P m j).toSet ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty →
      ⨍⁻ x in (dyadicSubcube P m j).toSet,
        ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume ≤ B ^ (2 : ℝ)) :
    (⨍⁻ x in P.toSet, ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
      ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B := by
  classical
  let J_near := Finset.univ.filter fun j : Fin d → Fin (2 ^ m) ↦
    ((dyadicSubcube P m j).toSet ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty
  have hvol_cell : ∀ j : Fin d → Fin (2 ^ m),
      volume (dyadicSubcube P m j).toSet / volume P.toSet = 1 / (2 : ℝ≥0∞) ^ (m * d) := fun j ↦ by
    have hreal : (dyadicSubcube P m j).ℓ ^ d / P.ℓ ^ d = ((2 : ℝ) ^ (m * d))⁻¹ := by
      simp only [dyadicSubcube_ℓ]
      rw [div_pow, div_div, div_mul_cancel_right₀ (pow_ne_zero d P.ℓ_pos.ne'), ← pow_mul]
    rw [(dyadicSubcube P m j).volume_toSet, P.volume_toSet,
      ← ENNReal.ofReal_div_of_pos (pow_pos P.ℓ_pos d), hreal,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, one_div]
  have havg_sum :
      ⨍⁻ x in P.toSet, ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ) ∂volume =
        ∑ j : Fin d → Fin (2 ^ m), (1 / (2 : ℝ≥0∞) ^ (m * d)) *
          ⨍⁻ x in (dyadicSubcube P m j).toSet,
            ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [setLAverage_eq, lintegral_cube_eq_sum_dyadicSubcube, ENNReal.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hae_j : (fun x ↦ ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ)) =ᵐ[
        volume.restrict (dyadicSubcube P m j).toSet]
        fun x ↦ ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [dyadicStepFun_ae_eq_on_subcube P m f j] with x hx; rw [hx]
    rw [lintegral_congr_ae hae_j, ← hvol_cell j]
    simp only [setLAverage_eq, div_eq_mul_inv]
    calc (∫⁻ x in (dyadicSubcube P m j).toSet,
            ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume) * (volume P.toSet)⁻¹
        = (volume (dyadicSubcube P m j).toSet * (volume (dyadicSubcube P m j).toSet)⁻¹) *
            ((∫⁻ x in (dyadicSubcube P m j).toSet,
              ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume) *
              (volume P.toSet)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (dyadicSubcube P m j).volume_toSet_ne_zero
              (dyadicSubcube P m j).volume_toSet_ne_top, one_mul]
      _ = _ := by ac_rfl
  have hnear_sum :
      ∑ j ∈ J_near, (1 / (2 : ℝ≥0∞) ^ (m * d)) *
        ⨍⁻ x in (dyadicSubcube P m j).toSet,
          ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume ≤
        ((2 ^ d : ℝ≥0) : ℝ≥0∞) * B ^ (2 : ℝ) := by
    calc ∑ j ∈ J_near, (1 / (2 : ℝ≥0∞) ^ (m * d)) *
            ⨍⁻ x in (dyadicSubcube P m j).toSet,
              ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∑ _j ∈ J_near, B ^ (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have h1 := (setLAverage_enorm_sub_cubeAvg_sq_rpow_le hf (dyadicSubcube P m j)).trans
              (mul_le_mul_of_nonneg_left (cubeBMOSeminorm_le_lmoSeminorm f) zero_le)
            have hpow := ENNReal.rpow_le_rpow h1 (zero_le_two : (0 : ℝ) ≤ 2)
            rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hpow
            exact (mul_le_mul_of_nonneg_left hpow zero_le).trans hnear
      _ = (J_near.card : ℝ≥0∞) * B ^ (2 : ℝ) := by simp
      _ ≤ ((2 ^ d : ℝ≥0) : ℝ≥0∞) * B ^ (2 : ℝ) := by
            gcongr; exact_mod_cast card_dyadicSubcube_inter_closedBall_le P m hR0_pos h2R0
  have hfar_sum :
      ∑ j ∈ Finset.univ \ J_near, (1 / (2 : ℝ≥0∞) ^ (m * d)) *
        ⨍⁻ x in (dyadicSubcube P m j).toSet,
          ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume ≤ B ^ (2 : ℝ) := by
    calc ∑ j ∈ Finset.univ \ J_near, (1 / (2 : ℝ≥0∞) ^ (m * d)) *
            ⨍⁻ x in (dyadicSubcube P m j).toSet,
              ‖f x - cubeAvg f (dyadicSubcube P m j)‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∑ _j ∈ Finset.univ \ J_near, (1 / (2 : ℝ≥0∞) ^ (m * d)) * B ^ (2 : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (hfar j fun hne ↦ (Finset.mem_sdiff.1 hj).2
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)) zero_le
      _ = ((Finset.univ \ J_near).card : ℝ≥0∞) *
            ((1 / (2 : ℝ≥0∞) ^ (m * d)) * B ^ (2 : ℝ)) := by simp
      _ ≤ ((2 : ℝ≥0∞) ^ (m * d)) * ((1 / (2 : ℝ≥0∞) ^ (m * d)) * B ^ (2 : ℝ)) := by
            gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [pow_mul])
      _ = B ^ (2 : ℝ) := by
            rw [← mul_assoc, one_div,
              ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
              one_mul]
  have hsum_bound :
      ⨍⁻ x in P.toSet, ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ) ∂volume ≤
        ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B ^ (2 : ℝ) := by
    rw [havg_sum, ← Finset.sum_sdiff (Finset.subset_univ J_near), add_comm]
    exact (add_le_add hnear_sum hfar_sum).trans_eq (by push_cast; ring)
  calc (⨍⁻ x in P.toSet, ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
      ≤ (((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsum_bound (by positivity)
    _ = ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) ^ ((1 : ℝ) / 2) * B := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    _ ≤ ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B := by
        gcongr
        exact (ENNReal.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.le_add_left 1 (2 ^ d)) (by norm_num)).trans_eq (ENNReal.rpow_one _)

private theorem l2_triangle_cubeAvg {P : Cube d} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f P.toSet volume) (hg : IntegrableOn g P.toSet volume) (c : ℝ) :
    (⨍⁻ x in P.toSet, ‖f x - c‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
      (⨍⁻ x in P.toSet, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) +
        (⨍⁻ x in P.toSet, ‖g x - c‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
  have hl1 := TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := volume.restrict P.toSet)
    (f := fun x ↦ f x - g x) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
  have hl2 := TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := volume.restrict P.toSet)
    (f := fun x ↦ g x - c) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (hg.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hl12 := TauCeti.laverage_rpow_enorm_rpow_inv_eq (μ := volume.restrict P.toSet)
    (f := fun x ↦ f x - c) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)
  simp only [ENNReal.toReal_ofNat, Measure.restrict_apply_univ, ← one_div] at hl1 hl2 hl12
  have hvol_pos : (volume P.toSet) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (ENNReal.rpow_pos P.volume_toSet_pos P.volume_toSet_ne_top).ne'
  have hvol_top : (volume P.toSet) ^ ((1 : ℝ) / 2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) P.volume_toSet_ne_top
  rw [← ENNReal.mul_le_mul_iff_left hvol_pos hvol_top, add_mul, hl12, hl1, hl2,
    ENNReal.div_mul_cancel hvol_pos hvol_top, ENNReal.div_mul_cancel hvol_pos hvol_top,
    ENNReal.div_mul_cancel hvol_pos hvol_top,
    show (fun x ↦ f x - c) = (fun x ↦ f x - g x) + (fun x ↦ g x - c) by ext x; simp]
  exact eLpNorm_add_le (p := 2) one_le_two

private theorem four_mul_ceil_two_log_div_le {d k : ℕ} (hd : 1 ≤ d) (hk : 72 * d + 73 ≤ k) :
    4 * ⌈2 * Real.log k / ((d : ℝ) * Real.log 2)⌉₊ ≤ k ∧
      (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (⌈2 * Real.log k / ((d : ℝ) * Real.log 2)⌉₊ * d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  set m : ℕ := ⌈2 * Real.log k / ((d : ℝ) * Real.log 2)⌉₊
  refine ⟨?_, ?_⟩
  · have hhalf : 1 / 2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos two_pos]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlogk_le : Real.log k ≤ (k : ℝ) / 32 + 4 := by
      have hk32 : 0 < (k : ℝ) / 32 := by positivity
      have h1 : Real.log k = Real.log ((k : ℝ) / 32) + Real.log 32 := by
        rw [← Real.log_mul hk32.ne' (by norm_num)]; congr 1; ring
      have h3 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_le_sub_one_of_pos hk32]
    have hdiv_le : 2 * Real.log k / ((d : ℝ) * Real.log 2) ≤ 4 * Real.log k := by
      rw [div_le_iff₀ (mul_pos hd_pos hlog2)]
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 1 ≤ (d : ℝ) * (2 * Real.log 2) := by nlinarith
      calc 2 * Real.log k = (2 * Real.log k) * 1 := (mul_one _).symm
        _ ≤ (2 * Real.log k) * ((d : ℝ) * (2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (Real.log_nonneg hk_ge1))
        _ = 4 * Real.log k * ((d : ℝ) * Real.log 2) := by ring
    have hm_lt := Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hk_ge1))
        (mul_nonneg hd_pos.le hlog2.le))
    have hk_ge145 : (145 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 145 ≤ k by omega)
    exact_mod_cast
      (show (4 * m : ℝ) ≤ (k : ℝ) by linarith only [hm_lt, hdiv_le, hlogk_le, hk_ge145])
  · have hm_ge : 2 * Real.log k / ((d : ℝ) * Real.log 2) ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (mul_pos hd_pos hlog2)] at hm_ge
    calc (k : ℝ) ^ 2 = Real.exp (2 * Real.log k) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hk_pos, Real.rpow_two]
      _ ≤ Real.exp (((m * d : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = (2 : ℝ) ^ (m * d) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]

private noncomputable def lmoOscK2 (d : ℕ) : ℝ≥0 :=
  ((Real.log 2 + 1) *
    (Real.log (2 * Real.sqrt d + 2) + ((72 * d + 73 : ℕ) : ℝ) * Real.log 2 + 1)).toNNReal

private noncomputable def lmoOscK3 (d : ℕ) : ℝ≥0 :=
  ((Real.log 2 + 1) * (Real.log (Real.sqrt d + 1) + 1) *
    (2 * (Real.log (2 * Real.sqrt d + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
      4 * (Real.log (Real.sqrt d + 1) + 1))).toNNReal

private theorem cubeLogDist_le_lmoOscK3_mul {Q P : Cube d} {k : ℕ} {x : ℝ}
    (hQP : cubeLogDist Q ≤ (Real.log 2 + 1) * cubeLogDist P)
    (hLP : cubeLogDist P ≤ Real.log (2 * Real.sqrt d + 2) + ((k + 1 : ℝ) * Real.log 2) + 1)
    (hx1 : 1 ≤ x)
    (hxk : (Real.log 2 / 4) * (k : ℝ) + 1 ≤ (Real.log (Real.sqrt d + 1) + 1) * x) :
    cubeLogDist Q ≤ (lmoOscK3 d : ℝ) * x := by
  set sd := Real.sqrt d
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hsd1_ge1 : 1 ≤ Real.log (sd + 1) + 1 := by
    linarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ sd + 1)]
  have hnum_nn : 0 ≤ 2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) := by
    have : 0 ≤ Real.log (2 * sd + 2) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ 2 * sd + 2)
    positivity
  have hK3_eq : (lmoOscK3 d : ℝ) =
      (Real.log 2 + 1) * (Real.log (sd + 1) + 1) *
        (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
          4 * (Real.log (sd + 1) + 1)) :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (add_nonneg (div_nonneg hnum_nn hlog2.le) (mul_nonneg (by norm_num) (by linarith))))
  have h1 : Real.log (2 * sd + 2) + Real.log 2 + 1 ≤
      (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2) * x :=
    (le_trans ((le_div_iff₀ hlog2).2 (by
        nlinarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ 2 * sd + 2)]))
      (le_mul_of_one_le_right (div_nonneg hnum_nn hlog2.le) hx1))
  have h2 : (k : ℝ) * Real.log 2 ≤ 4 * (Real.log (sd + 1) + 1) * x := by
    have : (k : ℝ) * Real.log 2 ≤ 4 * ((Real.log (sd + 1) + 1) * x) := by linarith
    linarith
  have hLP_le : cubeLogDist P ≤
      (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
        4 * (Real.log (sd + 1) + 1)) * x := by linarith
  have hLP_mul : cubeLogDist P ≤
      (Real.log (sd + 1) + 1) *
        (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
          4 * (Real.log (sd + 1) + 1)) * x := by
    have hpos : 0 ≤ (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
        4 * (Real.log (sd + 1) + 1)) * x :=
      mul_nonneg (add_nonneg (div_nonneg hnum_nn hlog2.le)
        (mul_nonneg (by norm_num) (by linarith))) (zero_le_one.trans hx1)
    calc cubeLogDist P
        ≤ (2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
            4 * (Real.log (sd + 1) + 1)) * x := hLP_le
      _ ≤ (Real.log (sd + 1) + 1) *
            ((2 * (Real.log (2 * sd + 2) + 2 * Real.log 2 + 1) / Real.log 2 +
              4 * (Real.log (sd + 1) + 1)) * x) :=
          le_mul_of_one_le_left hpos hsd1_ge1
      _ = _ := by ring
  rw [hK3_eq]
  exact hQP.trans ((mul_le_mul_of_nonneg_left hLP_mul (by positivity)).trans_eq (by ring))

/-- **Localized $L^2$ oscillation bound for $\mathrm{LMO}$ functions** (`main.tex` §4.1):
`(⨍⁻ x in (2Q).toSet, ‖f x - f_{2Q}‖ₑ^2)^(1/2) ≤ C · ‖f‖_{LMO} / L(Q)`. -/
private theorem exists_l2_osc_near_origin [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (hfin : lmoSeminorm f ≠ ∞) {Q P : Cube d}
    (hQ_le_P : cubeLogDist Q ≤ (Real.log 2 + 1) * cubeLogDist P)
    (hP_gt2 : 2 < P.ℓ) (hP_near : ‖P.c‖ ≤ 2 * Real.sqrt d * P.ℓ) :
    (⨍⁻ x in P.toSet, ‖f x - cubeAvg f P‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
      (cubeJohnNirenbergL2Const d *
        (lmoOscK2 d + (2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d) : ℝ≥0) *
        lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  set sd := Real.sqrt d
  set C : ℝ≥0 :=
    cubeJohnNirenbergL2Const d * (lmoOscK2 d + (2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d)
  have hQ_pos := cubeLogDist_pos Q
  have hOfQ_pos : ENNReal.ofReal (cubeLogDist Q) ≠ 0 := (ENNReal.ofReal_pos.2 hQ_pos).ne'
  have hOfQ_top : ENNReal.ofReal (cubeLogDist Q) ≠ ∞ := ENNReal.ofReal_ne_top
  set t := Real.log P.ℓ / Real.log 2
  have ht_ge1 : 1 ≤ t := by
    rw [le_div_iff₀ hlog2, one_mul]; exact Real.log_le_log two_pos hP_gt2.le
  set k : ℕ := ⌊t⌋₊
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast ht_ge1)
  have h2k_le : (2 : ℝ) ^ k ≤ P.ℓ := by
    calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
      _ ≤ Real.exp (t * Real.log 2) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlog2.le)
      _ = P.ℓ := by rw [div_mul_cancel₀ _ hlog2.ne', Real.exp_log P.ℓ_pos]
  have hLP_upper : cubeLogDist P ≤ Real.log (2 * sd + 2) + ((k + 1 : ℝ) * Real.log 2) + 1 := by
    have hP_lt_2k1 : P.ℓ < (2 : ℝ) ^ (k + 1) := by
      have hmul : Real.log P.ℓ < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hlog2
        rw [div_mul_cancel₀ _ hlog2.ne'] at this; push_cast; exact this
      calc P.ℓ = Real.exp (Real.log P.ℓ) := (Real.exp_log P.ℓ_pos).symm
        _ < Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.2 hmul
        _ = (2 : ℝ) ^ (k + 1) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have hL_le : enclosingUnitSideLength P ≤ (2 * sd + 2) * (2 : ℝ) ^ (k + 1) := by
      have h1 := enclosingUnitSideLength_le_add_norm P
      have h2k1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two (by omega : 1 ≤ k + 1)
      nlinarith [P.ℓ_pos, Real.sqrt_nonneg d]
    have hdiv_le : enclosingUnitSideLength P / P.ℓ ≤ (2 * sd + 2) * (2 : ℝ) ^ (k + 1) :=
      (div_le_self (enclosingUnitSideLength_pos P).le (by linarith [hP_gt2])).trans hL_le
    have hlog := Real.log_le_log
      (lt_of_lt_of_le (enclosingUnitSideLength_pos P) (le_max_right _ _)) (max_le hdiv_le hL_le)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog; push_cast at hlog
    simp only [cubeLogDist_def]; linarith
  rcases le_or_gt k (72 * d + 72) with hk_small | hk_large
  · have hQ_le_K2 : cubeLogDist Q ≤ lmoOscK2 d := by
      rw [lmoOscK2, Real.coe_toNNReal _ (mul_nonneg (by positivity) (by
        have : 0 ≤ Real.log (2 * sd + 2) :=
          Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ 2 * sd + 2)
        positivity))]
      have hk_cast : (k : ℝ) + 1 ≤ ((72 * d + 73 : ℕ) : ℝ) := by
        exact_mod_cast (show k + 1 ≤ 72 * d + 73 by omega)
      exact hQ_le_P.trans
        (mul_le_mul_of_nonneg_left (by nlinarith [hLP_upper, hk_cast]) (by positivity))
    calc (⨍⁻ x in P.toSet, ‖f x - cubeAvg f P‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
        ≤ cubeJohnNirenbergL2Const d * lmoSeminorm f :=
          (setLAverage_enorm_sub_cubeAvg_sq_rpow_le hf P).trans
            (mul_le_mul_of_nonneg_left (cubeBMOSeminorm_le_lmoSeminorm f) zero_le)
      _ ≤ (C : ℝ≥0∞) * lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hOfQ_pos) (Or.inl hOfQ_top)]
          calc cubeJohnNirenbergL2Const d * lmoSeminorm f * ENNReal.ofReal (cubeLogDist Q)
              ≤ cubeJohnNirenbergL2Const d * lmoSeminorm f * (lmoOscK2 d : ℝ≥0∞) := by
                gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hQ_le_K2
            _ = (cubeJohnNirenbergL2Const d * lmoOscK2 d : ℝ≥0) * lmoSeminorm f := by
                push_cast; ring
            _ ≤ (C : ℝ≥0∞) * lmoSeminorm f := by
                gcongr; simp only [C]
                exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le
  · have hk_ge73 : 72 * d + 73 ≤ k := by omega
    obtain ⟨hm_bound, h2md_ge⟩ := four_mul_ceil_two_log_div_le (NeZero.pos d) hk_ge73
    set m : ℕ := ⌈2 * Real.log k / ((d : ℝ) * Real.log 2)⌉₊
    have hk2_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
      have hcast : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      linarith
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have hk_ge73_real : (73 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 73 ≤ k by omega)
    have hsd1_ge1 : 1 ≤ Real.log (sd + 1) + 1 := by
      linarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ sd + 1)]
    have hQ_le_K3_k : cubeLogDist Q ≤ (lmoOscK3 d : ℝ) * (k : ℝ) :=
      cubeLogDist_le_lmoOscK3_mul hQ_le_P hLP_upper hk1_real
        (by nlinarith [hlog2_le, hk_ge73_real, hsd1_ge1])
    have hcell_ℓ_ge : (2 : ℝ) ^ (k / 2) ≤ P.ℓ / (2 : ℝ) ^ m := by
      rw [le_div_iff₀ (pow_pos two_pos m), ← pow_add]
      exact le_trans
        (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (by omega : k / 2 + m ≤ k)) h2k_le
    let M0 : ℝ≥0 :=
      ((lmoOscK3 d : ℝ≥0∞) * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))).toNNReal
    have hM0_eq : (M0 : ℝ≥0∞) =
        (lmoOscK3 d : ℝ≥0∞) * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) :=
      ENNReal.coe_toNNReal
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.div_ne_top hfin hOfQ_pos))
    let Mstep : ℝ≥0 := (2 * 4 ^ d : ℝ≥0) * M0
    have hstep_osc : ∀ R : Cube d, R.toSet ⊆ P.toSet → cubeOsc (dyadicStepFun P m f) R ≤ Mstep := by
      intro R hRP
      refine (cubeOsc_dyadicStepFun_le_of_subset (M := M0) m
        (hf.integrableOn_isCompact P.isCompact_toSet) hRP fun S _ hSℓ ↦ ?_).trans_eq
        (by simp [Mstep])
      rw [hM0_eq]
      have hLS : ((k / 2 : ℕ) : ℝ) * Real.log 2 + 1 ≤ cubeLogDist S := by
        have h1 : (2 : ℝ) ^ (k / 2) ≤ max (enclosingUnitSideLength S / S.ℓ)
            (enclosingUnitSideLength S) :=
          (hcell_ℓ_ge.trans hSℓ).trans ((ℓ_le_enclosingUnitSideLength S).trans (le_max_right _ _))
        have hlog := Real.log_le_log (pow_pos two_pos (k / 2)) h1
        rw [Real.log_pow] at hlog; simp only [cubeLogDist_def]; linarith
      exact (cubeOsc_le_lmoSeminorm_div_cubeLogDist f S).trans (lmoSeminorm_div_cubeLogDist_le f
        (cubeLogDist_le_lmoOscK3_mul hQ_le_P hLP_upper (one_le_cubeLogDist S)
          (by nlinarith [hLS, hk2_ge, hlog2, hsd1_ge1, cubeLogDist_pos S])))
    have hstep_l2 :
        (⨍⁻ x in P.toSet, ‖dyadicStepFun P m f x - cubeAvg f P‖ₑ ^ (2 : ℝ) ∂volume) ^
            ((1 : ℝ) / 2) ≤
          cubeJohnNirenbergL2Const d * (2 * 4 ^ d : ℝ≥0) * lmoOscK3 d *
            (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) := by
      rw [← cubeAvg_dyadicStepFun_eq P m (hf.integrableOn_isCompact P.isCompact_toSet)]
      refine (setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local (M := Mstep)
        (integrableOn_dyadicStepFun P m f) hstep_osc).trans_eq ?_
      simp only [Mstep, ENNReal.coe_mul, hM0_eq]; ac_rfl
    let R0 : ℝ := (2 : ℝ) ^ (k / 2)
    have hR0_pos : 0 < R0 := pow_pos two_pos (k / 2)
    have h2R0_lt_h : 2 * R0 < P.ℓ / (2 : ℝ) ^ m := by
      have hp : (2 : ℝ) ^ (2 + k / 2) ≤ (2 : ℝ) ^ (k - m) := by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two (by omega : 2 + k / 2 ≤ k - m)
      have h4 : (2 : ℝ) ^ (2 + k / 2) = 4 * R0 := by simp only [R0, pow_add]; norm_num
      have hkm : (2 : ℝ) ^ (k - m) ≤ P.ℓ / (2 : ℝ) ^ m := by
        rw [le_div_iff₀ (pow_pos two_pos m), ← pow_add]
        exact le_trans
          (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (by omega : k - m + m ≤ k)) h2k_le
      linarith only [hR0_pos, hp, h4, hkm]
    set B := cubeJohnNirenbergL2Const d * lmoOscK3 d *
      (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))
    have hnear_term :
        (1 / (2 : ℝ≥0∞) ^ (m * d)) * (cubeJohnNirenbergL2Const d * lmoSeminorm f) ^ (2 : ℝ) ≤
          B ^ (2 : ℝ) := by
      have hsq : ENNReal.ofReal (cubeLogDist Q) ^ (2 : ℝ) ≤
          (lmoOscK3 d : ℝ≥0∞) ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (m * d) := by
        have hreal : cubeLogDist Q ^ 2 ≤ (lmoOscK3 d : ℝ) ^ 2 * (2 : ℝ) ^ (m * d) :=
          ((pow_le_pow_left₀ hQ_pos.le hQ_le_K3_k 2).trans_eq (mul_pow _ _ _)).trans
            (mul_le_mul_of_nonneg_left h2md_ge (sq_nonneg _))
        have h1 := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_pow hQ_pos.le, ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at h1
        simpa [ENNReal.rpow_natCast] using h1
      rw [one_div, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (by positivity)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
      calc (cubeJohnNirenbergL2Const d * lmoSeminorm f) ^ (2 : ℝ)
          = (cubeJohnNirenbergL2Const d *
              (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))) ^ (2 : ℝ) *
              ENNReal.ofReal (cubeLogDist Q) ^ (2 : ℝ) := by
              rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, mul_assoc,
                ENNReal.div_mul_cancel hOfQ_pos hOfQ_top]
        _ ≤ (cubeJohnNirenbergL2Const d *
              (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))) ^ (2 : ℝ) *
              ((lmoOscK3 d : ℝ≥0∞) ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (m * d)) :=
              mul_le_mul_of_nonneg_left hsq zero_le
        _ = (cubeJohnNirenbergL2Const d *
              (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))) ^ (2 : ℝ) *
              (lmoOscK3 d : ℝ≥0∞) ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (m * d) := by
              rw [← mul_assoc]
        _ = ((cubeJohnNirenbergL2Const d *
              (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))) *
              (lmoOscK3 d : ℝ≥0∞)) ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (m * d) := by
              rw [ENNReal.mul_rpow_of_nonneg
                (cubeJohnNirenbergL2Const d * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)))
                (lmoOscK3 d : ℝ≥0∞) zero_le_two]
        _ = B ^ (2 : ℝ) * (2 : ℝ≥0∞) ^ (m * d) := by
              dsimp only [B]; congr 2; ac_rfl
    have hdiff_l2 :
        (⨍⁻ x in P.toSet, ‖f x - dyadicStepFun P m f x‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
          ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B := by
      refine setLAverage_enorm_sub_dyadicStepFun_sq_rpow_le hf P m hR0_pos h2R0_lt_h hnear_term
        fun j hj ↦ ?_
      have hloc := setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local (M := M0)
        (hf.integrableOn_isCompact (dyadicSubcube P m j).isCompact_toSet) fun R hRj ↦ ?_
      · rw [hM0_eq] at hloc
        have hpow := ENNReal.rpow_le_rpow hloc (zero_le_two : (0 : ℝ) ≤ 2)
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          ← mul_assoc] at hpow
      · rw [hM0_eq]
        have hRc_gt : R0 < ‖R.c‖ := by
          by_contra hle; push Not at hle
          exact hj ⟨R.c, hRj R.center_mem_toSet, mem_closedBall_zero_iff.2 hle⟩
        have hlogR : ((k / 2 : ℕ) : ℝ) * Real.log 2 + 1 ≤ approxLogDist R := by
          have hle_sa : R0 ≤ max (scaleAnchor R / R.ℓ) (scaleAnchor R) :=
            hRc_gt.le.trans ((le_max_left ‖R.c‖ (max R.ℓ 1)).trans
              (le_max_right (scaleAnchor R / R.ℓ) (scaleAnchor R)))
          have hlog := Real.log_le_log hR0_pos hle_sa
          rw [Real.log_pow] at hlog; simp only [approxLogDist_def]; linarith
        have hapR' : (Real.log 2 / 4) * (k : ℝ) + 1 ≤ approxLogDist R := by
          have := mul_le_mul_of_nonneg_left hk2_ge hlog2.le; linarith
        have hcuR := approxLogDist_le_mul_cubeLogDist R
        exact (cubeOsc_le_lmoSeminorm_div_cubeLogDist f R).trans (lmoSeminorm_div_cubeLogDist_le f
          (cubeLogDist_le_lmoOscK3_mul hQ_le_P hLP_upper (one_le_cubeLogDist R)
            (hapR'.trans hcuR)))
    calc (⨍⁻ x in P.toSet, ‖f x - cubeAvg f P‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
        ≤ ((2 ^ d + 1 : ℝ≥0) : ℝ≥0∞) * B +
            cubeJohnNirenbergL2Const d * (2 * 4 ^ d : ℝ≥0) * lmoOscK3 d *
              (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) :=
          (l2_triangle_cubeAvg (hf.integrableOn_isCompact P.isCompact_toSet)
            (integrableOn_dyadicStepFun P m f) (cubeAvg f P)).trans
            (add_le_add hdiff_l2 hstep_l2)
      _ = ((cubeJohnNirenbergL2Const d *
            ((2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d) : ℝ≥0) : ℝ≥0∞) *
            (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) := by
          simp only [B]; push_cast; ring
      _ ≤ (C : ℝ≥0∞) * lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
          simp only [div_eq_mul_inv, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zero_le) zero_le
          exact ENNReal.coe_le_coe.2 (by
            simp only [C, mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le)

/-- **Localized $L^2$ oscillation bound for $\mathrm{LMO}$ functions** (`main.tex` §4.1):
`(⨍⁻ x in (2Q).toSet, ‖f x - f_{2Q}‖ₑ^2)^(1/2) ≤ C · ‖f‖_{LMO} / L(Q)`. -/
theorem exists_l2_osc_dilate_two_le_div_cubeLogDist :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyIntegrable f volume → ∀ Q : Cube d,
        (⨍⁻ x in (Q.dilate 2 two_pos).toSet,
          ‖f x - cubeAvg f (Q.dilate 2 two_pos)‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
          C * lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
  set sd := Real.sqrt d
  set K₁ : ℝ≥0 := (2 * (Real.log (2 * sd + 7) + 1) ^ 2 * (Real.log 2 + 1)).toNNReal
  set C : ℝ≥0 :=
    cubeJohnNirenbergL2Const d * (K₁ + (lmoOscK2 d + (2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d))
  have hK1_pos : 0 < K₁ := by
    simp only [K₁, Real.toNNReal_pos]
    have : 0 ≤ Real.log (2 * sd + 7) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ 2 * sd + 7)
    positivity
  have hC_pos : 0 < C := mul_pos cubeJohnNirenbergL2Const_pos
    (lt_of_lt_of_le hK1_pos (le_add_of_le_of_nonneg le_rfl zero_le))
  refine ⟨C, hC_pos, fun {f} hf Q ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · set P := Q.dilate 2 two_pos
    have hconst : ∀ x : EuclideanSpace ℝ (Fin 0), f x = cubeAvg f P := fun x ↦ by
      rw [show f = fun _ ↦ f x from funext fun y ↦ congrArg f (Subsingleton.elim y x),
        cubeAvg_const]
    have hae :
        (fun x ↦ ‖f x - cubeAvg f P‖ₑ ^ (2 : ℝ)) =ᵐ[volume.restrict P.toSet] fun _ ↦ 0 :=
      .of_forall fun x ↦ by simp [hconst x]
    rw [laverage_congr hae]; simp
  have : NeZero d := ⟨hd⟩
  rcases eq_or_ne (lmoSeminorm f) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC_pos.ne'),
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  set P := Q.dilate 2 two_pos
  have hQ_le_P := cubeLogDist_le_mul_dilate_two Q
  have hOfQ_pos : ENNReal.ofReal (cubeLogDist Q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (cubeLogDist_pos Q)).ne'
  have hcase1 : P.ℓ ≤ 2 ∨ 2 * sd * P.ℓ < ‖P.c‖ →
      (⨍⁻ x in P.toSet, ‖f x - cubeAvg f P‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) ≤
        C * lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
    intro hcase
    set M : ℝ≥0 := (K₁ * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q))).toNNReal
    have hM_eq : (M : ℝ≥0∞) =
        (K₁ : ℝ≥0∞) * (lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q)) :=
      ENNReal.coe_toNNReal
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.div_ne_top hfin hOfQ_pos))
    refine (setLAverage_enorm_sub_cubeAvg_sq_rpow_le_local (M := M)
      (hf.integrableOn_isCompact P.isCompact_toSet) fun R hRP ↦ ?_).trans ?_
    · rw [hM_eq]
      have hK1_eq : (K₁ : ℝ) = 2 * (Real.log (2 * sd + 7) + 1) ^ 2 * (Real.log 2 + 1) :=
        Real.coe_toNNReal _ (by positivity)
      have hlog_comp : cubeLogDist Q ≤ (K₁ : ℝ) * cubeLogDist R := by
        rw [hK1_eq]
        exact hQ_le_P.trans ((mul_le_mul_of_nonneg_left
          (cubeLogDist_le_of_subset_small_or_far hRP hcase) (by positivity)).trans_eq (by ring))
      exact (cubeOsc_le_lmoSeminorm_div_cubeLogDist f R).trans
        (lmoSeminorm_div_cubeLogDist_le f hlog_comp)
    · rw [hM_eq, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
      have hK1_le : (K₁ : ℝ≥0∞) ≤
          K₁ + (lmoOscK2 d + (2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d) := by
        exact_mod_cast le_add_of_nonneg_right zero_le
      calc (cubeJohnNirenbergL2Const d : ℝ≥0∞) * K₁ * lmoSeminorm f *
              (ENNReal.ofReal (cubeLogDist Q))⁻¹
          ≤ (cubeJohnNirenbergL2Const d : ℝ≥0∞) *
              (K₁ + (lmoOscK2 d + (2 * 4 ^ d + 2 ^ d + 1 : ℝ≥0) * lmoOscK3 d)) *
              lmoSeminorm f * (ENNReal.ofReal (cubeLogDist Q))⁻¹ := by gcongr
        _ = (C : ℝ≥0∞) * lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
            simp only [C, ENNReal.coe_mul, div_eq_mul_inv]; push_cast; rfl
  rcases le_or_gt P.ℓ 2 with hP_small | hP_gt2
  · exact hcase1 (Or.inl hP_small)
  rcases lt_or_ge (2 * sd * P.ℓ) ‖P.c‖ with hP_far | hP_near
  · exact hcase1 (Or.inr hP_far)
  refine (exists_l2_osc_near_origin hf hfin hQ_le_P hP_gt2 hP_near).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr; simp only [C]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le

/-! ### Logarithmic test functions and Lemmas 3.1–3.2 (`main.tex` §1.4, §3.2) -/

/-- The radial logarithmic function $x \mapsto \log \|x\|$ on $\mathbb{R}^d$. -/
noncomputable def logNormFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.log ‖x‖

/-- Unfolding identity for `logNormFun`. -/
theorem logNormFun_def (d : ℕ) :
    logNormFun d = fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖ := rfl

@[simp] theorem logNormFun_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    logNormFun d x = Real.log ‖x‖ := rfl

/-- The difference of shifted logarithms $\log_{s,-s}(x) = \log \|x - s\| - \log \|x + s\|$ on
$\mathbb{R}^d$. -/
noncomputable def logDiffFun (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log ‖x - s‖ - Real.log ‖x + s‖

/-- Unfolding identity for `logDiffFun`. -/
theorem logDiffFun_def (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    logDiffFun d s = fun x ↦ Real.log ‖x - s‖ - Real.log ‖x + s‖ := rfl

@[simp] theorem logDiffFun_apply (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    logDiffFun d s x = Real.log ‖x - s‖ - Real.log ‖x + s‖ := rfl

theorem logDiffFun_eq_sub_translate (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    logDiffFun d s x = logNormFun d (x - s) - logNormFun d (x + s) := rfl

@[simp] theorem logDiffFun_zero (d : ℕ) : logDiffFun d 0 = 0 := by ext x; simp

@[simp] theorem logDiffFun_neg (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    logDiffFun d (-s) = -logDiffFun d s := by ext x; simp [sub_eq_add_neg, add_comm]

/-- The radial logarithm `logNormFun d` belongs to `MemCubeBMO` in positive dimension. -/
theorem memCubeBMO_logNormFun [NeZero d] : MemCubeBMO (logNormFun d) :=
  memCubeBMO_iff_memBMO.2 TauCeti.memBMO_log_norm

/-- The homogeneous BMO seminorm of `logNormFun d` is finite in positive dimension. -/
theorem cubeBMOSeminorm_logNormFun_lt_top [NeZero d] :
    cubeBMOSeminorm (logNormFun d) < ∞ :=
  memCubeBMO_logNormFun.cubeBMOSeminorm_lt_top

private theorem abs_cubeAvg_logNormFun_sub_le_of_laverage [NeZero d] (Q : Cube d) (a : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hlav : ⨍⁻ x in Q.toSet, ‖logNormFun d x - a‖ₑ ∂volume ≤ ENNReal.ofReal B) :
    |cubeAvg (logNormFun d) Q - a| ≤ B := by
  have hint := memCubeBMO_logNormFun.integrableOn_cube Q
  have havg_eq : cubeAvg (logNormFun d) Q - a = cubeAvg (fun x ↦ logNormFun d x - a) Q := by
    simpa [sub_eq_add_neg] using (cubeAvg_add_const hint (-a)).symm
  have henorm : ‖cubeAvg (logNormFun d) Q - a‖ₑ ≤ ENNReal.ofReal B := by
    rw [havg_eq]; exact (enorm_cubeAvg_le _ Q).trans hlav
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hB] at henorm

/-- **Lemma 3.1** (`\label{l_ext}`, `main.tex` §3.2): the cube average of $\log \|x\|$ over
$Q = Q(c, \ell)$ differs from $\log \max(\|c\|, \ell)$ by at most a dimensional constant. -/
theorem exists_abs_cubeAvg_logNormFun_sub_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Cube d,
      |cubeAvg (logNormFun d) Q - Real.log (max ‖Q.c‖ Q.ℓ)| ≤ C := by
  set sd := Real.sqrt d; have hsd_nn : 0 ≤ sd := Real.sqrt_nonneg d
  set C : ℝ := max 1 ((6 * sd + 6) ^ d + Real.log (2 * sd + 2))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun Q ↦ ?_⟩
  rcases le_or_gt ((sd + 1) * Q.ℓ) ‖Q.c‖ with hfar | hnear
  · have hc_pos : 0 < ‖Q.c‖ := by nlinarith [Q.ℓ_pos]
    rw [max_eq_left (by nlinarith [Q.ℓ_pos] : Q.ℓ ≤ ‖Q.c‖)]
    refine (abs_cubeAvg_logNormFun_sub_le_of_laverage Q (Real.log ‖Q.c‖) zero_le_one ?_).trans
      (le_max_left _ _)
    rw [ENNReal.ofReal_one]
    refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_)
    filter_upwards [ae_restrict_mem Q.measurableSet_toSet] with x hx
    rw [logNormFun_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
    have hdist : ‖x - Q.c‖ ≤ sd * (Q.ℓ / 2) := by
      rw [← dist_eq_norm]; exact Q.dist_center_le_of_mem hx
    have hlo : ‖Q.c‖ / 2 ≤ ‖x‖ := by
      have : ‖Q.c‖ ≤ ‖x‖ + ‖x - Q.c‖ := by rw [norm_sub_rev]; exact norm_le_insert' Q.c x
      nlinarith [Q.ℓ_pos]
    have hhi : ‖x‖ ≤ 3 / 2 * ‖Q.c‖ := by
      have : ‖x‖ ≤ ‖Q.c‖ + ‖x - Q.c‖ := norm_le_insert' x Q.c
      nlinarith [Q.ℓ_pos]
    have hx_pos : 0 < ‖x‖ := by linarith
    have hq : 0 < ‖x‖ / ‖Q.c‖ := div_pos hx_pos hc_pos
    rw [← Real.log_div hx_pos.ne' hc_pos.ne', abs_le]
    refine ⟨?_, ?_⟩
    · have : (‖x‖ / ‖Q.c‖)⁻¹ ≤ 2 := by rw [inv_div, div_le_iff₀ hx_pos]; linarith
      linarith [Real.one_sub_inv_le_log_of_pos hq]
    · have : ‖x‖ / ‖Q.c‖ ≤ 2 := by rw [div_le_iff₀ hc_pos]; linarith
      linarith [Real.log_le_sub_one_of_pos hq]
  · set R := (2 * sd + 2) * Q.ℓ
    have hR : 0 < R := mul_pos (by positivity) Q.ℓ_pos
    have hQB : Q.toSet ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun x hx ↦ by
      rw [mem_ball_zero_iff]
      have hdist : ‖x - Q.c‖ ≤ sd * (Q.ℓ / 2) := by
        rw [← dist_eq_norm]; exact Q.dist_center_le_of_mem hx
      have : ‖x‖ ≤ ‖Q.c‖ + ‖x - Q.c‖ := norm_le_insert' x Q.c
      nlinarith [Q.ℓ_pos]
    set Qbig := Q.dilate (6 * sd + 6) (by positivity)
    have hBQ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Qbig.toSet := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx; rw [Cube.mem_toSet]; intro i
      simp only [Qbig, Cube.dilate_c, Cube.dilate_ℓ]
      have : |x i - Q.c i| ≤ ‖x‖ + ‖Q.c‖ :=
        (abs_sub _ _).trans (add_le_add (abs_apply_le_norm x i) (abs_apply_le_norm Q.c i))
      nlinarith [Q.ℓ_pos]
    have henorm : |cubeAvg (logNormFun d) Q - Real.log R| ≤ (6 * sd + 6) ^ d := by
      refine abs_cubeAvg_logNormFun_sub_le_of_laverage Q (Real.log R)
        (pow_nonneg (by positivity) d) ?_
      rw [setLAverage_eq]
      exact ENNReal.div_le_of_le_mul ((lintegral_mono_set hQB).trans
        ((TauCeti.setLIntegral_enorm_log_norm_sub_log_le hR).trans
          ((measure_mono hBQ).trans_eq (Q.volume_dilate_toSet (by positivity)))))
    have hM_pos : 0 < max ‖Q.c‖ Q.ℓ := lt_of_lt_of_le Q.ℓ_pos (le_max_right _ _)
    have hM_le : max ‖Q.c‖ Q.ℓ ≤ R := max_le (by nlinarith [Q.ℓ_pos]) (by nlinarith [Q.ℓ_pos])
    have hlog_diff : |Real.log R - Real.log (max ‖Q.c‖ Q.ℓ)| ≤ Real.log (2 * sd + 2) := by
      rw [← Real.log_div hR.ne' hM_pos.ne',
        abs_of_nonneg (Real.log_nonneg ((one_le_div hM_pos).2 hM_le))]
      exact Real.log_le_log (div_pos hR hM_pos)
        ((div_le_iff₀ hM_pos).2 (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    exact ((abs_sub_le _ (Real.log R) _).trans (add_le_add henorm hlog_diff)).trans
      (le_max_right _ _)

private def shiftCube (Q : Cube d) (s : EuclideanSpace ℝ (Fin d)) : Cube d :=
  ⟨Q.c - s, Q.ℓ, Q.ℓ_pos⟩

private theorem sub_right_preimage_shiftCube (Q : Cube d) (s : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x - s) ⁻¹' (shiftCube Q s).toSet = Q.toSet := by
  ext x; simp only [mem_preimage, Cube.mem_toSet, shiftCube, PiLp.sub_apply]
  exact forall_congr' fun i ↦ by rw [show x i - s i - (Q.c i - s i) = x i - Q.c i by ring]

private theorem cubeAvg_logNormFun_shift (s : EuclideanSpace ℝ (Fin d)) (Q : Cube d) :
    cubeAvg (fun x ↦ logNormFun d (x - s)) Q = cubeAvg (logNormFun d) (shiftCube Q s) := by
  have hvol : volume (shiftCube Q s).toSet = volume Q.toSet := by
    rw [(shiftCube Q s).volume_toSet, Q.volume_toSet]; rfl
  rw [cubeAvg_def, cubeAvg_def, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
    hvol]
  congr 1; rw [← sub_right_preimage_shiftCube Q s]
  exact (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (Homeomorph.subRight s).measurableEmbedding (logNormFun d) (shiftCube Q s).toSet

private theorem cubeBMOSeminorm_logNormFun_shift_le (s : EuclideanSpace ℝ (Fin d)) :
    cubeBMOSeminorm (fun x ↦ logNormFun d (x - s)) ≤ cubeBMOSeminorm (logNormFun d) := by
  refine cubeBMOSeminorm_le_iff.2 fun Q ↦ ?_
  have hosc :
      cubeOsc (fun x ↦ logNormFun d (x - s)) Q = cubeOsc (logNormFun d) (shiftCube Q s) := by
    simp only [cubeOsc_def]; refine iInf_congr fun b ↦ ?_
    have hvol : volume (shiftCube Q s).toSet = volume Q.toSet := by
      rw [(shiftCube Q s).volume_toSet, Q.volume_toSet]; rfl
    rw [setLAverage_eq, setLAverage_eq, hvol]; congr 1; rw [← sub_right_preimage_shiftCube Q s]
    have hcomp := (measurePreserving_sub_right volume s).setLIntegral_comp_emb
      (Homeomorph.subRight s).measurableEmbedding (fun y ↦ ‖logNormFun d y - b‖ₑ)
      ((Homeomorph.subRight s) ⁻¹' (shiftCube Q s).toSet)
    have himg := (Homeomorph.subRight s).image_preimage (shiftCube Q s).toSet
    simp only [Homeomorph.coe_subRight] at hcomp himg
    exact hcomp.trans (by rw [himg])
  rw [hosc]; exact cubeOsc_le_cubeBMOSeminorm (logNormFun d) (shiftCube Q s)

private theorem locallyIntegrable_logNormFun_shift [NeZero d] (s : EuclideanSpace ℝ (Fin d)) :
    LocallyIntegrable (fun x ↦ logNormFun d (x - s)) volume := by
  intro x; refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  rw [← (Homeomorph.subRight s).preimage_image (Metric.closedBall x 1)]
  exact ((measurePreserving_sub_right volume s).integrableOn_comp_preimage
    (Homeomorph.subRight s).measurableEmbedding).2
    (memCubeBMO_logNormFun.locallyIntegrable.integrableOn_isCompact
      ((isCompact_closedBall x 1).image (Homeomorph.subRight s).continuous))

/-- Shifted version of **Lemma 3.1**: the cube average of $\log \|x - s\|$ over $Q = Q(c, \ell)$
differs from $\log \max(\|c - s\|, \ell)$ by at most a dimensional constant independent of `s`
and `Q`. -/
theorem exists_abs_cubeAvg_logNormFun_shift_sub_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : EuclideanSpace ℝ (Fin d)) (Q : Cube d),
      |cubeAvg (fun x ↦ logNormFun d (x - s)) Q - Real.log (max ‖Q.c - s‖ Q.ℓ)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_cubeAvg_logNormFun_sub_le (d := d)
  exact ⟨C, hC, fun s Q ↦ by rw [cubeAvg_logNormFun_shift]; simpa [shiftCube] using hbound _⟩

/-- Cube average estimate for $\log_{s,-s}(x) = \log \|x - s\| - \log \|x + s\|$ (`\label{e_llast}`,
`main.tex` line 523). -/
theorem exists_abs_cubeAvg_logDiffFun_sub_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : EuclideanSpace ℝ (Fin d)) (Q : Cube d),
      |cubeAvg (logDiffFun d s) Q -
        (Real.log (max ‖Q.c - s‖ Q.ℓ) - Real.log (max ‖Q.c + s‖ Q.ℓ))| ≤ C := by
  obtain ⟨C, hC, hshift⟩ := exists_abs_cubeAvg_logNormFun_shift_sub_le (d := d)
  refine ⟨2 * C, by positivity, fun s Q ↦ ?_⟩
  have h1 := hshift s Q
  have h2 : |cubeAvg (fun x ↦ logNormFun d (x + s)) Q - Real.log (max ‖Q.c + s‖ Q.ℓ)| ≤ C := by
    simpa [sub_neg_eq_add] using hshift (-s) Q
  have havg :
      cubeAvg (logDiffFun d s) Q =
        cubeAvg (fun x ↦ logNormFun d (x - s)) Q - cubeAvg (fun x ↦ logNormFun d (x + s)) Q :=
    cubeAvg_sub ((locallyIntegrable_logNormFun_shift s).integrableOn_isCompact Q.isCompact_toSet)
      (by simpa [sub_neg_eq_add] using
        (locallyIntegrable_logNormFun_shift (-s)).integrableOn_isCompact Q.isCompact_toSet)
  rw [havg, show (cubeAvg (fun x ↦ logNormFun d (x - s)) Q -
      cubeAvg (fun x ↦ logNormFun d (x + s)) Q) -
      (Real.log (max ‖Q.c - s‖ Q.ℓ) - Real.log (max ‖Q.c + s‖ Q.ℓ)) =
      (cubeAvg (fun x ↦ logNormFun d (x - s)) Q - Real.log (max ‖Q.c - s‖ Q.ℓ)) -
      (cubeAvg (fun x ↦ logNormFun d (x + s)) Q - Real.log (max ‖Q.c + s‖ Q.ℓ)) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Membership of `logDiffFun d s` in `MemCubeBMO` for every `s ∈ ℝ^d`. -/
theorem memCubeBMO_logDiffFun [NeZero d] (s : EuclideanSpace ℝ (Fin d)) :
    MemCubeBMO (logDiffFun d s) := by
  have hs1 : MemCubeBMO (fun x ↦ logNormFun d (x - s)) :=
    memCubeBMO_iff.2 ⟨locallyIntegrable_logNormFun_shift s,
      (cubeBMOSeminorm_logNormFun_shift_le s).trans_lt cubeBMOSeminorm_logNormFun_lt_top⟩
  have hs2 : MemCubeBMO (fun x ↦ logNormFun d (x + s)) := by
    simpa [sub_neg_eq_add] using memCubeBMO_iff.2 ⟨locallyIntegrable_logNormFun_shift (-s),
      (cubeBMOSeminorm_logNormFun_shift_le (-s)).trans_lt cubeBMOSeminorm_logNormFun_lt_top⟩
  exact hs1.sub hs2

/-- **Lemma 3.2** (`\label{l_last}`, `main.tex` §3.2): the normed $\mathrm{BMO}(\mathbb{R}^d)$
norms $\|\log_{s,-s}\|^*_{\mathrm{BMO}}$ are uniformly bounded with respect to `s ∈ ℝ^d`. -/
theorem exists_cubeBMONorm_logDiffFun_le [NeZero d] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ s : EuclideanSpace ℝ (Fin d),
      cubeBMONorm (logDiffFun d s) ≤ C := by
  obtain ⟨Cavg, hCavg, havg_bound⟩ := exists_abs_cubeAvg_logDiffFun_sub_le (d := d)
  set B0 : ℝ≥0 := (cubeBMOSeminorm (logNormFun d)).toNNReal
  have hB0_eq : (B0 : ℝ≥0∞) = cubeBMOSeminorm (logNormFun d) :=
    ENNReal.coe_toNNReal cubeBMOSeminorm_logNormFun_lt_top.ne
  set C : ℝ≥0 := 2 * B0 + Cavg.toNNReal + 1
  refine ⟨C, by positivity, fun s ↦ ?_⟩
  have hsemi : cubeBMOSeminorm (logDiffFun d s) ≤ 2 * (B0 : ℝ≥0∞) := by
    have h3 : cubeBMOSeminorm (fun x ↦ logNormFun d (x + s)) ≤ cubeBMOSeminorm (logNormFun d) := by
      simpa [sub_neg_eq_add] using cubeBMOSeminorm_logNormFun_shift_le (-s)
    calc cubeBMOSeminorm (logDiffFun d s)
        ≤ cubeBMOSeminorm (fun x ↦ logNormFun d (x - s)) +
            cubeBMOSeminorm (fun x ↦ logNormFun d (x + s)) :=
          cubeBMOSeminorm_sub_le (locallyIntegrable_logNormFun_shift s).aestronglyMeasurable _
      _ ≤ cubeBMOSeminorm (logNormFun d) + cubeBMOSeminorm (logNormFun d) :=
          add_le_add (cubeBMOSeminorm_logNormFun_shift_le s) h3
      _ = 2 * (B0 : ℝ≥0∞) := by rw [hB0_eq, two_mul]
  have havg0 : ‖cubeAvg (logDiffFun d s) (unitCube d)‖ₑ ≤ (Cavg.toNNReal : ℝ≥0∞) := by
    have h0 := havg_bound s (unitCube d)
    simp only [unitCube_c, unitCube_ℓ, zero_sub, norm_neg, zero_add, sub_self, sub_zero] at h0
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hCavg.le]
    exact ENNReal.ofReal_le_ofReal h0
  rw [cubeBMONorm_def]
  calc cubeBMOSeminorm (logDiffFun d s) + ‖cubeAvg (logDiffFun d s) (unitCube d)‖ₑ
      ≤ 2 * (B0 : ℝ≥0∞) + (Cavg.toNNReal : ℝ≥0∞) := add_le_add hsemi havg0
    _ ≤ (C : ℝ≥0∞) := by
        simp only [C, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one]
        exact le_self_add

end LMOLogFunctions

end Papers.arxiv_2308_10887

end
