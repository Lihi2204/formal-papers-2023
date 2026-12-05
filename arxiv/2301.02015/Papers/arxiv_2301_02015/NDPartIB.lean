module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.NDPartI

/-!
# Negative Dependence Covariance Limits: Part I ($\upsilon_1 > 1$ Regimes and Unified Theorem)

Completes Part I of Theorem 2 (`\ref{thmGaussND}`) under `AssumptionFND` for $\upsilon_1 \ne 1$
and $\upsilon_2 \ne 1$ across all $\gamma > 0$, covering the case $\upsilon_1 > 1, \upsilon_2 > 1$
and the coordinate-swap reduction for $\upsilon_1 > 1, \upsilon_2 < 1$, for Donatas Surgailis,
*Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_nd_gt_one_gt_one`: covariance limit when $1 < \upsilon_1$ and
  $1 < \upsilon_2$.
- `tendsto_scaledCov_nd_partI`: unified Part I covariance limit for all $\upsilon_1 \ne 1$ and
  $\upsilon_2 \ne 1$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4, Theorem 2 Part I
  (lines 1114–1360).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

private lemma tendsto_scaledCov_nd_gt_one_gt_one_le {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) (hv₂ : 1 < v₂)
    (hgamma : 0 < gamma) (hgam1 : gamma ≤ 1) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  have hg₀_eq : ndGamma0 v₁ v₂ = 1 := by
    rw [ndGamma0_def, min_eq_right hv₁.le, min_eq_right hv₂.le, div_one]
  have hHp1 : ndHp1 v₁ = 0 := ndHp1_eq_zero_of_one_le hv₁.le
  have hHm2 : ndHm2 v₂ = 0 := ndHm2_eq_zero_of_one_le hv₂.le
  have hmain1 : Tendsto (fun lam : ℝ ↦
      scaledCov (fun u ↦ f (u.1, 0)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y) atTop
      (𝓝 (if gamma = 1 then ndKappaPlusSq v₁ L f * fbsKernel2D 0 (1 / 2) x y else 0)) :=
    tendsto_scaledCov_f_fst_gt_one hF hv₁ hgamma hgam1 x y
  have hmain2 : Tendsto (fun lam : ℝ ↦
      scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y) atTop
      (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) 0 x y)) :=
    tendsto_scaledCov_f_snd_gt_one hF hv₂ hgamma x y
  let g : ℝ × ℝ → ℝ := fun u ↦ f u - f (u.1, 0) - f (0, u.2)
  have hrem : Tendsto (fun lam : ℝ ↦
      scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y) atTop (𝓝 0) := by
    refine tendsto_scaledCov_zero_of_add_bound
      ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
      (integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst hF)
      (integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd hF)
      (fun u hu ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) x y
    · simp only [Pi.sub_apply]
      rw [f_sub_axes_eq hF hu]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · refine (tendsto_nd_remainder_sub_fst_fixed hF hv₁ hgamma hgam1 z).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
          show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow]
    · refine (tendsto_nd_remainder_sub_snd_fixed hF hv₂ hgamma z).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
          show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow]
  have hcon : (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) =ᶠ[atTop]
      fun lam : ℝ ↦
        (scaledCov (fun u ↦ f (u.1, 0)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y +
          scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y) +
          scaledCov g (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    have hnd : ndNorm v₁ v₂ gamma lam = lam ^ (1 / 2 : ℝ) := by
      rw [ndNorm_eq_rpow_of_ne_one hv₁.ne' hv₂.ne',
        ndH_of_le hF.v₂_pos (by rw [hg₀_eq]; exact hgam1), hHm2, mul_zero, add_zero]
    have hsc : scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y =
        scaledCov f (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y := by
      simp only [scaledCov_def, hnd]
    rw [hsc, scaledCov_eq_add_of_eq_on_piBox
      ((integrableOn_f_fst_piBox hF).add (integrableOn_f_snd_piBox hF))
      ((hF.integrableOn_f.sub (integrableOn_f_fst_piBox hF)).sub (integrableOn_f_snd_piBox hF))
      (fun u _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring),
      scaledCov_eq_add_of_eq_on_piBox (integrableOn_f_fst_piBox hF)
        (integrableOn_f_snd_piBox hF) (fun _ _ ↦ by simp only [Pi.add_apply])]
    rfl
  have hlim_eq :
      (if gamma = 1 then ndKappaPlusSq v₁ L f * fbsKernel2D 0 (1 / 2) x y else 0) +
          ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) 0 x y + 0 =
        if gamma = ndGamma0 v₁ v₂ then
          ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
        else if ndGamma0 v₁ v₂ < gamma then
          ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
        else
          ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y := by
    rw [hg₀_eq, hHp1, hHm2]
    rcases eq_or_lt_of_le hgam1 with rfl | hlt
    · simp only [↓reduceIte, add_zero]
    · simp only [hlt.ne, hlt.not_gt, ↓reduceIte, zero_add, add_zero]
  rw [← hlim_eq]
  exact ((hmain1.add hmain2).add hrem).congr' hcon.symm

/-- Part I Case 3: covariance convergence when $1 < \upsilon_1$ and $1 < \upsilon_2$. -/
theorem tendsto_scaledCov_nd_gt_one_gt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) (hv₂ : 1 < v₂) (hgamma : 0 < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  rcases le_or_gt gamma 1 with hgam1 | hgt1
  · exact tendsto_scaledCov_nd_gt_one_gt_one_le hF hv₁ hv₂ hgamma hgam1 x y
  · have hg₀_eq : ndGamma0 v₁ v₂ = 1 := by
      rw [ndGamma0_def, min_eq_right hv₁.le, min_eq_right hv₂.le, div_one]
    have hg₀'_eq : ndGamma0 v₂ v₁ = 1 := by
      rw [ndGamma0_def, min_eq_right hv₂.le, min_eq_right hv₁.le, div_one]
    have hginv_pos : 0 < gamma⁻¹ := inv_pos.mpr hgamma
    have hginv_lt : gamma⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    have hsw := (tendsto_scaledCov_nd_gt_one_gt_one_le hF.swap hv₂ hv₁ hginv_pos hginv_lt.le
      (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)).comp
      (tendsto_rpow_atTop hgamma)
    have hlim_eq :
        (if gamma⁻¹ = ndGamma0 v₂ v₁ then
            ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                fbsKernel2D (ndHp1 v₂) (1 / 2) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                  (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1) +
              ndKappaMinusSq v₁ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                fbsKernel2D (1 / 2) (ndHm2 v₁) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                  (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)
          else if ndGamma0 v₂ v₁ < gamma⁻¹ then
            ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
              fbsKernel2D (ndHp1 v₂) (1 / 2) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)
          else
            ndKappaMinusSq v₁ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
              fbsKernel2D (1 / 2) (ndHm2 v₁) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)) =
        (if gamma = ndGamma0 v₁ v₂ then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y) := by
      rw [hg₀_eq, hg₀'_eq]
      simp only [hginv_lt.ne, hginv_lt.not_gt, hgt1.ne', hgt1, ↓reduceIte,
        ndKappaMinusSq_swap, fbsKernel2D_swap, ndHm2_def, ndHp1_def]
    rw [hlim_eq] at hsw
    refine hsw.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [Function.comp_apply]
    refine scaledCov_swap f (fun l g ↦ ndNorm v₁ v₂ g l) (fun l g ↦ ndNorm v₂ v₁ g l)
      hlam hgamma ?_ x y
    rw [ndNorm_eq_rpow_of_ne_one hv₁.ne' hv₂.ne', ndNorm_eq_rpow_of_ne_one hv₂.ne' hv₁.ne',
      ← Real.rpow_mul hlam.le, ndH_swap hF.v₁_pos hF.v₂_pos hgamma]

/-- Unified Part I covariance limit (`\ref{thmGaussND}`) for all $\upsilon_1 \ne 1$ and
$\upsilon_2 \ne 1$. -/
theorem tendsto_scaledCov_nd_partI {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ ≠ 1) (hv₂ : v₂ ≠ 1) (hgamma : 0 < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov f (fun l g ↦ ndNorm v₁ v₂ g l) lam gamma x y) atTop
      (𝓝 (if gamma = ndGamma0 v₁ v₂ then
            if v₁ < 1 ∧ v₂ < 1 then
              spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
            else
              ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
                ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
          else if ndGamma0 v₁ v₂ < gamma then
            ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
          else
            ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y)) := by
  rcases lt_or_gt_of_ne hv₁ with hv₁_lt | hv₁_gt
  · rcases lt_or_gt_of_ne hv₂ with hv₂_lt | hv₂_gt
    · have h := tendsto_scaledCov_nd_lt_one_lt_one hF hv₁_lt hv₂_lt hgamma x y
      simpa only [hv₁_lt, hv₂_lt, and_self, ↓reduceIte] using h
    · have h := tendsto_scaledCov_nd_lt_one_gt_one hF hv₁_lt hv₂_gt hgamma x y
      have hnot : ¬ (v₁ < 1 ∧ v₂ < 1) := fun h' ↦ hv₂_gt.not_gt h'.2
      simpa only [hnot, ↓reduceIte] using h
  · rcases lt_or_gt_of_ne hv₂ with hv₂_lt | hv₂_gt
    · have hginv_pos : 0 < gamma⁻¹ := inv_pos.mpr hgamma
      have hsw := (tendsto_scaledCov_nd_lt_one_gt_one hF.swap hv₂_lt hv₁_gt hginv_pos
        (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)).comp
        (tendsto_rpow_atTop hgamma)
      have heq_iff : gamma⁻¹ = ndGamma0 v₂ v₁ ↔ gamma = ndGamma0 v₁ v₂ := by
        rw [ndGamma0_swap]; exact inv_inj
      have hlt_iff : ndGamma0 v₂ v₁ < gamma⁻¹ ↔ gamma < ndGamma0 v₁ v₂ := by
        rw [ndGamma0_swap]
        exact inv_lt_inv₀ (ndGamma0_pos hF.v₁_pos hF.v₂_pos) hgamma
      have hnot : ¬ (v₁ < 1 ∧ v₂ < 1) := fun h' ↦ hv₁_gt.not_gt h'.1
      have hlim_eq :
          (if gamma⁻¹ = ndGamma0 v₂ v₁ then
              ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                  fbsKernel2D (ndHp1 v₂) (1 / 2) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                    (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1) +
                ndKappaMinusSq v₁ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                  fbsKernel2D (1 / 2) (ndHm2 v₁) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                    (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)
            else if ndGamma0 v₂ v₁ < gamma⁻¹ then
              ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                fbsKernel2D (ndHp1 v₂) (1 / 2) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                  (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)
            else
              ndKappaMinusSq v₁ (fun u ↦ L u.swap) (fun u ↦ f u.swap) *
                fbsKernel2D (1 / 2) (ndHm2 v₁) (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
                  (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1)) =
          (if gamma = ndGamma0 v₁ v₂ then
              if v₁ < 1 ∧ v₂ < 1 then
                spectralKernel2D (fun u ↦ L u * anisoRadial v₁ v₂ u) x y
              else
                ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y +
                  ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y
            else if ndGamma0 v₁ v₂ < gamma then
              ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y
            else
              ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) (ndHm2 v₂) x y) := by
        simp only [ndKappaPlusSq_swap, ndKappaMinusSq_swap, fbsKernel2D_swap, ndHp1_def, ndHm2_def,
          hnot, ↓reduceIte]
        rcases lt_trichotomy gamma (ndGamma0 v₁ v₂) with hlt | rfl | hgt
        · have h1 : ¬ (gamma⁻¹ = ndGamma0 v₂ v₁) := mt heq_iff.mp hlt.ne
          have h2 : ndGamma0 v₂ v₁ < gamma⁻¹ := hlt_iff.mpr hlt
          simp only [h1, h2, hlt.ne, hlt.not_gt, ↓reduceIte]
        · have h1 : (ndGamma0 v₁ v₂)⁻¹ = ndGamma0 v₂ v₁ := (ndGamma0_swap v₁ v₂).symm
          simp only [h1, ↓reduceIte, add_comm]
        · have h1 : ¬ (gamma⁻¹ = ndGamma0 v₂ v₁) := mt heq_iff.mp hgt.ne'
          have h2 : ¬ (ndGamma0 v₂ v₁ < gamma⁻¹) := mt hlt_iff.mp hgt.not_gt
          simp only [h1, h2, hgt.ne', hgt, ↓reduceIte]
      rw [hlim_eq] at hsw
      refine hsw.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [Function.comp_apply]
      refine scaledCov_swap f (fun l g ↦ ndNorm v₁ v₂ g l) (fun l g ↦ ndNorm v₂ v₁ g l)
        hlam hgamma ?_ x y
      rw [ndNorm_eq_rpow_of_ne_one hv₁ hv₂, ndNorm_eq_rpow_of_ne_one hv₂ hv₁,
        ← Real.rpow_mul hlam.le, ndH_swap hF.v₁_pos hF.v₂_pos hgamma]
    · have h := tendsto_scaledCov_nd_gt_one_gt_one hF hv₁_gt hv₂_gt hgamma x y
      have hnot : ¬ (v₁ < 1 ∧ v₂ < 1) := fun h' ↦ hv₁_gt.not_gt h'.1
      simpa only [hnot, ↓reduceIte] using h

end Papers.arxiv_2301_02015
