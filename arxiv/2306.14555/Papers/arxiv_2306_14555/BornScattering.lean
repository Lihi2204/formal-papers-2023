module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application and analysis
   of MUSIC algorithm for anomaly detection in microwave imaging without a switching device",
   arXiv:2306.14555, https://arxiv.org/abs/2306.14555, DOI:
   https://doi.org/10.1016/j.ymssp.2025.113705. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14555.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Born Approximation and Rank-One Structure of the Bistatic Scattering Matrix

Formalizes the Section 2 transition from the exact 2D S-parameter integral
`\eqref{Sparameter1}` (`Papers.arxiv_2306_14555.scatteringParameter`) to the
Born-approximated matrix `\eqref{StructureMatrix}`
(`Papers.arxiv_2306_14555.bornScatteringMatrix`), including:

1. Non-vanishing characterization of the anomaly contrast `CircularAnomaly.contrastConst` and
   Born prefactor `Papers.arxiv_2306_14555.bornFactor`.
2. Exact 2D Lebesgue disk area `π α²` (`CircularAnomaly.volume_region`) and exact constant-field
   Born integration of `\eqref{Sparameter1}` (`scatteringParameter_const_eq_bornEntry`).
3. Explicit quantitative integral error bound between the exact total-field S-parameter and the
   Born rank-one entry (`norm_scatteringParameter_sub_bornEntry_le`).
4. Rank-one outer-product factorization `(bornScatteringMatrix bg anom arr).toEuclideanLin =
   bornFactor bg anom • (rankOne ℂ u v).toLinearMap` (`toEuclideanLin_bornScatteringMatrix`)
   and exact range dimension `finrank ℂ (LinearMap.range _) = 1`
   (`finrank_range_bornScatteringMatrix_eq_one`).

## Main declarations

* `Papers.arxiv_2306_14555.CircularAnomaly.contrastConst_ne_zero_iff`: non-vanishing contrast
  criterion.
* `Papers.arxiv_2306_14555.bornFactor_ne_zero`: non-vanishing of the Born scalar prefactor.
* `Papers.arxiv_2306_14555.CircularAnomaly.volume_region`,
  `Papers.arxiv_2306_14555.CircularAnomaly.volume_real_region`,
  `Papers.arxiv_2306_14555.CircularAnomaly.setIntegral_const_region`: area and constant integrals
  over `Σ = closedBall r_★ α`.
* `Papers.arxiv_2306_14555.scatteringParameter_born_integral_eq`,
  `Papers.arxiv_2306_14555.scatteringParameter_const_eq_bornEntry`,
  `Papers.arxiv_2306_14555.norm_scatteringParameter_sub_bornEntry_le`: Born reduction and error
  bound for `\eqref{ScatteringParameter}`.
* `Papers.arxiv_2306_14555.bornScatteringMatrix_eq_smul_vecMulVec`,
  `Papers.arxiv_2306_14555.toEuclideanLin_bornScatteringMatrix`,
  `Papers.arxiv_2306_14555.finrank_range_bornScatteringMatrix_le_one`,
  `Papers.arxiv_2306_14555.finrank_range_bornScatteringMatrix_eq_one`: `\eqref{StructureMatrix}`
  rank-one factorization.

## Source correspondence

* `MUSIC_Switching.tex`:
  Equations `\eqref{Sparameter}`, `\eqref{Sparameter1}`, `\eqref{ScatteringParameter}`, and
  `\eqref{StructureMatrix}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric
open scoped InnerProductSpace Real

namespace Papers.arxiv_2306_14555

/-! ### Non-vanishing of the contrast and Born scalar prefactor -/

/-- The constant interior contrast vanishes iff permittivity and conductivity match the
background. -/
theorem CircularAnomaly.contrastConst_eq_zero_iff {anom : CircularAnomaly}
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    anom.contrastConst bg = 0 ↔ anom.eps = bg.epsBg ∧ anom.sigma = bg.sigmaBg := by
  rw [CircularAnomaly.contrastConst_def, Complex.ext_iff]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero,
    add_zero, zero_re, add_im, mul_im, zero_add, zero_im, div_eq_zero_iff, sub_eq_zero]
  have heps : bg.epsBg ≠ 0 := hbg.2.1.ne'
  have hom : bg.angularFreq ≠ 0 := (bg.angularFreq_pos hbg).ne'
  have hden : bg.angularFreq * bg.epsBg ≠ 0 := mul_ne_zero hom heps
  tauto

/-- Non-vanishing criterion for `CircularAnomaly.contrastConst`. -/
theorem CircularAnomaly.contrastConst_ne_zero_iff {anom : CircularAnomaly}
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    anom.contrastConst bg ≠ 0 ↔ anom.eps ≠ bg.epsBg ∨ anom.sigma ≠ bg.sigmaBg := by
  rw [ne_eq, anom.contrastConst_eq_zero_iff hbg, not_and_or]

/-- For a physical background, physical circular anomaly, and non-matching contrast, the Born
scalar prefactor `bornFactor bg anom` is nonzero. -/
theorem bornFactor_ne_zero {bg : BackgroundMedium} {anom : CircularAnomaly}
    (hbg : bg.IsPhysical) (hanom : anom.IsPhysical)
    (hcon : anom.contrastConst bg ≠ 0) : bornFactor bg anom ≠ 0 := by
  rw [bornFactor_def]
  have hk2 : bg.wavenumber ^ 2 ≠ 0 := pow_ne_zero 2 (bg.wavenumber_ne_zero hbg)
  have harea : ((anom.radius ^ 2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero 2 hanom.1.ne') Real.pi_pos.ne'
  have hden : (4 * (bg.angularFreq : ℂ) * (bg.muBg : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
    · exact_mod_cast (bg.angularFreq_pos hbg).ne'
    · exact_mod_cast hbg.2.2.2.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hk2) harea) hden) hcon

/-! ### Disk Lebesgue area and Born integral evaluation -/

/-- Exact 2D Lebesgue measure `ENNReal.ofReal (α² π)` of the anomaly disk `Σ = closedBall r_★ α`.
-/
theorem CircularAnomaly.volume_region {anom : CircularAnomaly} (hα : 0 ≤ anom.radius) :
    MeasureTheory.volume anom.region = ENNReal.ofReal (anom.radius ^ 2 * Real.pi) := by
  rw [CircularAnomaly.region_def, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hα, ← ENNReal.ofReal_mul (sq_nonneg anom.radius)]

/-- Exact real 2D Lebesgue measure `α² π` of the anomaly disk `Σ`. -/
theorem CircularAnomaly.volume_real_region {anom : CircularAnomaly} (hα : 0 ≤ anom.radius) :
    MeasureTheory.volume.real anom.region = anom.radius ^ 2 * Real.pi := by
  rw [MeasureTheory.measureReal_def, anom.volume_region hα,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg anom.radius) Real.pi_pos.le)]

/-- Exact Bochner integral of a constant complex function over `Σ = closedBall r_★ α`. -/
theorem CircularAnomaly.setIntegral_const_region {anom : CircularAnomaly} (hα : 0 ≤ anom.radius)
    (c : ℂ) :
    ∫ _ in anom.region, c = ((anom.radius ^ 2 * Real.pi : ℝ) : ℂ) * c := by
  rw [MeasureTheory.setIntegral_const, anom.volume_real_region hα, Complex.real_smul]

/-- Under the Born field substitution `E_tot(a_n, r) = E_inc(a_n, r)` on `Σ`, the contrast factor
and incident-field reciprocity reduce `scatteringParameter` to the product integral of
`E_inc(a_n, r) E_inc(b_m, r)`. -/
theorem scatteringParameter_born_integral_eq (bg : BackgroundMedium) (anom : CircularAnomaly)
    (E_tot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2))
    (hborn : ∀ r ∈ anom.region, E_tot rxPos r = incidentField bg.wavenumber rxPos r) :
    scatteringParameter bg anom E_tot rxPos txPos =
      (I * bg.wavenumber ^ 2 / (4 * bg.angularFreq * bg.muBg)) * anom.contrastConst bg *
        ∫ r in anom.region,
          incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r := by
  rw [scatteringParameter_def]
  have hint :
      ∫ r in anom.region,
          anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r =
        ∫ r in anom.region,
          anom.contrastConst bg *
            (incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r) := by
    refine MeasureTheory.setIntegral_congr_fun ?_ fun r hr ↦ ?_
    · rw [CircularAnomaly.region_def]
      exact measurableSet_closedBall
    · rw [CircularAnomaly.contrastAt_of_mem hr, incidentField_comm, hborn r hr]
      ring
  rw [hint, MeasureTheory.integral_const_mul]
  ring

/-- When the incident and total fields on `Σ` equal their center values at `r_★`,
`scatteringParameter` evaluates identically to `bornScatteringEntry`. -/
theorem scatteringParameter_const_eq_bornEntry (bg : BackgroundMedium) (anom : CircularAnomaly)
    (hα : 0 ≤ anom.radius)
    (E_tot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2))
    (htx : ∀ r ∈ anom.region,
      incidentField bg.wavenumber r txPos = incidentField bg.wavenumber txPos anom.center)
    (hetot : ∀ r ∈ anom.region,
      E_tot rxPos r = incidentField bg.wavenumber rxPos anom.center) :
    scatteringParameter bg anom E_tot rxPos txPos =
      bornScatteringEntry bg anom rxPos txPos := by
  rw [scatteringParameter_def]
  have hint :
      ∫ r in anom.region,
          anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r =
        ∫ _ in anom.region,
          anom.contrastConst bg *
            (incidentField bg.wavenumber rxPos anom.center *
              incidentField bg.wavenumber txPos anom.center) := by
    refine MeasureTheory.setIntegral_congr_fun ?_ fun r hr ↦ ?_
    · rw [CircularAnomaly.region_def]
      exact measurableSet_closedBall
    · rw [CircularAnomaly.contrastAt_of_mem hr, htx r hr, hetot r hr]
      ring
  rw [hint, anom.setIntegral_const_region hα, bornScatteringEntry_def, bornFactor_def]
  ring

/-- Quantitative error bound between the exact S-parameter integral `scatteringParameter` and the
Born rank-one entry `bornScatteringEntry` in terms of the total-field discrepancy `δ_E` and
midpoint kernel variation `δ_G` on `Σ`. -/
theorem norm_scatteringParameter_sub_bornEntry_le (bg : BackgroundMedium)
    (anom : CircularAnomaly) (hα : 0 ≤ anom.radius)
    (E_tot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2)) {M_tx δ_G δ_E : ℝ}
    (hint : IntegrableOn
      (fun r ↦ anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r)
      anom.region)
    (htx : ∀ r ∈ anom.region, ‖incidentField bg.wavenumber r txPos‖ ≤ M_tx)
    (hetot : ∀ r ∈ anom.region,
      ‖E_tot rxPos r - incidentField bg.wavenumber rxPos r‖ ≤ δ_E)
    (hmid : ∀ r ∈ anom.region,
      ‖incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r -
        incidentField bg.wavenumber rxPos anom.center *
          incidentField bg.wavenumber txPos anom.center‖ ≤ δ_G) :
    ‖scatteringParameter bg anom E_tot rxPos txPos -
        bornScatteringEntry bg anom rxPos txPos‖ ≤
      ‖I * bg.wavenumber ^ 2 / (4 * bg.angularFreq * bg.muBg)‖ *
        ‖anom.contrastConst bg‖ * (anom.radius ^ 2 * Real.pi) * (δ_G + M_tx * δ_E) := by
  let c₀ : ℂ := I * bg.wavenumber ^ 2 / (4 * bg.angularFreq * bg.muBg)
  let c_mid : ℂ := anom.contrastConst bg *
    (incidentField bg.wavenumber rxPos anom.center *
      incidentField bg.wavenumber txPos anom.center)
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun r ↦
    anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r
  have hvol_lt : MeasureTheory.volume anom.region < ⊤ := by
    rw [anom.volume_region hα]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c_mid) anom.region :=
    integrableOn_const hvol_lt.ne
  have hborn_eq : bornScatteringEntry bg anom rxPos txPos =
      c₀ * ∫ _ in anom.region, c_mid := by
    rw [anom.setIntegral_const_region hα, bornScatteringEntry_def, bornFactor_def]
    simp only [c₀, c_mid]
    ring
  have hdiff_eq :
      scatteringParameter bg anom E_tot rxPos txPos - bornScatteringEntry bg anom rxPos txPos =
        c₀ * ∫ r in anom.region, (f r - c_mid) := by
    rw [scatteringParameter_def, hborn_eq]
    change c₀ * (∫ r in anom.region, f r) - c₀ * (∫ _ in anom.region, c_mid) =
      c₀ * ∫ r in anom.region, (f r - c_mid)
    rw [← mul_sub, ← MeasureTheory.integral_sub hint hconst_int]
  rw [hdiff_eq, norm_mul]
  have hpt : ∀ r ∈ anom.region,
      ‖f r - c_mid‖ ≤ ‖anom.contrastConst bg‖ * (δ_G + M_tx * δ_E) := by
    intro r hr
    have hsplit : f r - c_mid =
        anom.contrastConst bg *
          (incidentField bg.wavenumber r txPos *
              (E_tot rxPos r - incidentField bg.wavenumber rxPos r) +
            (incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r -
              incidentField bg.wavenumber rxPos anom.center *
                incidentField bg.wavenumber txPos anom.center)) := by
      simp only [f, c_mid]
      rw [CircularAnomaly.contrastAt_of_mem hr, incidentField_comm bg.wavenumber r txPos]
      ring
    rw [hsplit, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ‖incidentField bg.wavenumber r txPos *
            (E_tot rxPos r - incidentField bg.wavenumber rxPos r) +
          (incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r -
            incidentField bg.wavenumber rxPos anom.center *
              incidentField bg.wavenumber txPos anom.center)‖
        ≤ ‖incidentField bg.wavenumber r txPos‖ *
            ‖E_tot rxPos r - incidentField bg.wavenumber rxPos r‖ +
          ‖incidentField bg.wavenumber rxPos r * incidentField bg.wavenumber txPos r -
            incidentField bg.wavenumber rxPos anom.center *
              incidentField bg.wavenumber txPos anom.center‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ M_tx * δ_E + δ_G :=
          add_le_add
            (mul_le_mul (htx r hr) (hetot r hr) (norm_nonneg _)
              ((norm_nonneg _).trans (htx r hr)))
            (hmid r hr)
      _ = δ_G + M_tx * δ_E := add_comm _ _
  have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt
  rw [anom.volume_real_region hα] at hint_le
  calc
    ‖c₀‖ * ‖∫ r in anom.region, (f r - c_mid)‖
      ≤ ‖c₀‖ * (‖anom.contrastConst bg‖ * (δ_G + M_tx * δ_E) * (anom.radius ^ 2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = ‖c₀‖ * ‖anom.contrastConst bg‖ * (anom.radius ^ 2 * Real.pi) * (δ_G + M_tx * δ_E) := by
        ring

/-! ### Rank-one outer-product factorization of `bornScatteringMatrix` -/

/-- Exact matrix outer-product form of `bornScatteringMatrix`. -/
theorem bornScatteringMatrix_eq_smul_vecMulVec {N M : ℕ} (bg : BackgroundMedium)
    (anom : CircularAnomaly) (arr : BistaticArray N M) :
    bornScatteringMatrix bg anom arr =
      bornFactor bg anom •
        Matrix.vecMulVec (rxFieldVec bg.wavenumber arr anom.center)
          (star (txFieldConjVec bg.wavenumber arr anom.center)) := by
  ext n m
  simp only [bornScatteringMatrix_apply, bornScatteringEntry_def, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, rxFieldVec_apply, txFieldConjVec_apply, star_star,
    smul_eq_mul]
  ring

/-- Operator form of the Born outer product: `(bornScatteringMatrix bg anom arr).toEuclideanLin`
equals `bornFactor bg anom • (rankOne ℂ (rxFieldVec ...) (txFieldConjVec ...)).toLinearMap`. -/
theorem toEuclideanLin_bornScatteringMatrix {N M : ℕ} (bg : BackgroundMedium)
    (anom : CircularAnomaly) (arr : BistaticArray N M) :
    (bornScatteringMatrix bg anom arr).toEuclideanLin =
      bornFactor bg anom •
        (InnerProductSpace.rankOne ℂ
          (rxFieldVec bg.wavenumber arr anom.center)
          (txFieldConjVec bg.wavenumber arr anom.center)).toLinearMap := by
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
    bornScatteringMatrix_eq_smul_vecMulVec]

/-- The Born-approximated scattering matrix has rank at most `1`. -/
theorem finrank_range_bornScatteringMatrix_le_one {N M : ℕ} (bg : BackgroundMedium)
    (anom : CircularAnomaly) (arr : BistaticArray N M) :
    Module.finrank ℂ (LinearMap.range (bornScatteringMatrix bg anom arr).toEuclideanLin) ≤ 1 := by
  let u := rxFieldVec bg.wavenumber arr anom.center
  let v := txFieldConjVec bg.wavenumber arr anom.center
  have hle : LinearMap.range (bornScatteringMatrix bg anom arr).toEuclideanLin ≤ ℂ ∙ u := by
    rintro _ ⟨x, rfl⟩
    rw [toEuclideanLin_bornScatteringMatrix, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul,
      Submodule.mem_span_singleton]
    exact ⟨bornFactor bg anom * ⟪v, x⟫_ℂ, rfl⟩
  by_cases hu : u = 0
  · rw [hu, Submodule.span_zero_singleton, le_bot_iff] at hle
    rw [hle, finrank_bot]
    exact zero_le_one
  · exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hu)

/-- Under non-matching contrast and non-vanishing receiver/transmitter steering vectors at `r_★`,
the Born-approximated scattering matrix has exact rank `1`. -/
theorem finrank_range_bornScatteringMatrix_eq_one {N M : ℕ} (bg : BackgroundMedium)
    (anom : CircularAnomaly) (arr : BistaticArray N M)
    (hbf : bornFactor bg anom ≠ 0)
    (hrx : rxFieldVec bg.wavenumber arr anom.center ≠ 0)
    (htx : txFieldConjVec bg.wavenumber arr anom.center ≠ 0) :
    Module.finrank ℂ (LinearMap.range (bornScatteringMatrix bg anom arr).toEuclideanLin) = 1 := by
  let u := rxFieldVec bg.wavenumber arr anom.center
  let v := txFieldConjVec bg.wavenumber arr anom.center
  have hrange : LinearMap.range (bornScatteringMatrix bg anom arr).toEuclideanLin = ℂ ∙ u := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [toEuclideanLin_bornScatteringMatrix, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul,
        Submodule.mem_span_singleton]
      exact ⟨bornFactor bg anom * ⟪v, x⟫_ℂ, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      have hnv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr htx
      let cinv : ℂ := (bornFactor bg anom * ⟪v, v⟫_ℂ)⁻¹
      refine ⟨cinv • v, ?_⟩
      rw [toEuclideanLin_bornScatteringMatrix, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
        smul_smul]
      have hmul : bornFactor bg anom * (cinv * ⟪v, v⟫_ℂ) = 1 := by
        simp only [cinv]
        field_simp [hbf, hnv]
      rw [hmul, one_smul]
  rw [hrange, finrank_span_singleton hrx]

end Papers.arxiv_2306_14555

end

end
