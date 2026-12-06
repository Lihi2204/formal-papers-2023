/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Arianna Estefanía
   López-Ramírez, Luis Urquiza-Aguiar, and Diana Pamela Moya Osorio, "Novel Expressions for the
   Outage Probability and Diversity Gains in Fluid Antenna System", arXiv:2309.08441 (v1),
   https://arxiv.org/abs/2309.08441. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08441.BranchAsymptotics
public import Papers.arxiv_2309_08441.ChannelModel

/-!
# Stage 2 MGC-FAS Outage Probability, Diversity Order, and Notes (`arXiv:2309.08441v1`)

This module proves Proposition 1 (Eq. (9), Eq. (10a), Eq. (15), Eq. (16)), Remark 1,
Proposition 2 (Eq. (11)), and Remark 2 of `Main.tex` (`arXiv:2309.08441v1`), together with the
`M = 1` non-diversity specialization, the concrete intended-domain witness matching Figure 1
(`Main.tex:319`), and compiling counterexamples for the Eq. (5)/Eq. (7) and Eq. (16)
discrepancies documented in `README.md#formalization-notes` (see
`Papers/arxiv_2309_08441/CorrelatedCounterexample.lean` for the Discrepancy 3 correlated-branch
counterexamples).

## Main declarations

* `Papers.arxiv_2309_08441.mgcApproxCDF_eq_cdf_gammaScaleMeasure`,
  `Papers.arxiv_2309_08441.hasDerivAt_mgcApproxCDF`,
  `Papers.arxiv_2309_08441.mgcApproxOP_eq_cdf_gammaScaleMeasure`: exact shape--scale Gamma CDF
  and derivative identities for `mgcApproxCDF`, `mgcApproxPDF`, and `mgcApproxOP` (`Remark 1`,
  Eq. (9), Eq. (15a), Eq. (15b)).
* `Papers.arxiv_2309_08441.cdf_finiteGammaConv_branches_isEquivalent_mgcApproxCDF`,
  `Papers.arxiv_2309_08441.cdf_mgcFasGain_mgcPortMeasure_isEquivalent_mgcApproxCDF`,
  `Papers.arxiv_2309_08441.mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop`,
  `Papers.arxiv_2309_08441.mgcIndependentTubes_outageProb_isEquivalent_mgcApproxOP_atTop`:
  **Proposition 1** (Eq. (9), Eqs. (10a)–(10c), Eq. (15), Eq. (16)) proving that the Stage-2 sum
  of mutually independent sub-FAS branch gains `mgcFasGain` (retaining intra-branch correlation
  `μ_{k,j}^2` within each tube) has cumulative distribution asymptotically equivalent at `0⁺` to
  `mgcApproxCDF` and exact outage probability asymptotically equivalent as `γBar → ∞` to
  `mgcApproxOP`.
* `Papers.arxiv_2309_08441.mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop`,
  `Papers.arxiv_2309_08441.mgcPortMeasure_outageProb_isEquivalent_mgcAsymptoticOP_atTop`,
  `Papers.arxiv_2309_08441.mgcIndependentTubes_outageProb_isEquivalent_mgcAsymptoticOP_atTop`,
  `Papers.arxiv_2309_08441.mgcAsymptoticOP_eq_arrayGain_mul_rpow`: **Proposition 2** (Eq. (11))
  proving high-SNR asymptotic equivalence between `mgcApproxOP`, exact independent-branch MGC
  outage probability, and `mgcAsymptoticOP = mgcArrayGain * γBar ^ (-alphaMGC)`.
* `Papers.arxiv_2309_08441.tendsto_neg_log_mgcApproxOP_div_log_atTop`,
  `Papers.arxiv_2309_08441.tendsto_neg_log_mgcPortMeasure_outageProb_div_log_atTop`,
  `Papers.arxiv_2309_08441.alphaMGC_const_eq_mul`,
  `Papers.arxiv_2309_08441.mgcApproxOP_one_isEquivalent_nonDiversityFASOP`: **Remark 2** proving
  diversity order `G_d = alphaMGC` via the log-log high-SNR slope, its homogeneous reduction
  `G_d = L * m`, and the `M = 1` specialization to `nonDiversityFASOP`.
* `Papers.arxiv_2309_08441.fig1IntendedDomainWitness`: concrete intended-domain joint
  non-vacuity witness (`M = 2`, `K = 5`, `L = 10`, `W = 2`, `m = 1`, `Ω = 1`, `γTh = 1`).
* `Papers.arxiv_2309_08441.literalPaperBranchIntegral_not_isEquivalent_a0Branch`,
  `Papers.arxiv_2309_08441.literalApeq5Coeff_ne_matchedGammaCoeff`,
  `Papers.arxiv_2309_08441.literalApeq5Coeff_ne_mgcApproxPDFDenom`: compiling disproofs for
  Discrepancies 1 and 2 in `README.md#formalization-notes`.

## Source correspondence

* `Main.tex` (`arXiv:2309.08441v1`):
  - `Proposition 1` (Eq. (9), Eqs. (10a)–(10c), Eq. (15), Eq. (16)):
    `cdf_finiteGammaConv_branches_isEquivalent_mgcApproxCDF`,
    `cdf_mgcFasGain_mgcPortMeasure_isEquivalent_mgcApproxCDF`,
    `mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop`,
    `mgcIndependentTubes_outageProb_isEquivalent_mgcApproxOP_atTop`.
  - `Remark 1`: `mgcApproxOP_eq_cdf_gammaScaleMeasure`.
  - `Proposition 2` (Eq. (11)):
    `mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop`,
    `mgcPortMeasure_outageProb_isEquivalent_mgcAsymptoticOP_atTop`,
    `mgcIndependentTubes_outageProb_isEquivalent_mgcAsymptoticOP_atTop`,
    `mgcAsymptoticOP_eq_arrayGain_mul_rpow`.
  - `Remark 2`: `tendsto_neg_log_mgcApproxOP_div_log_atTop`,
    `tendsto_neg_log_mgcPortMeasure_outageProb_div_log_atTop`,
    `alphaMGC_const_eq_mul`.

## Formalization Notes

* Eq. (5)/Eq. (7) prefactor/exponent discrepancy (`r_1^{2m}` vs `r_1^{2m - 1}`):
  disproved in `literalPaperBranchIntegral_not_isEquivalent_a0Branch`.
* Eq. (16) uncancelled `Γ(α_j^{FAS})` factors in `c_0`:
  disproved in `literalApeq5Coeff_ne_matchedGammaCoeff` and
  `literalApeq5Coeff_ne_mgcApproxPDFDenom`.
* Inter-branch independence between Eq. (8) (`Main.tex:247`), Proposition 1 (`Main.tex:256–277`),
  and Appendix A (`Main.tex:419–423`, Parente Eq. (4)):
  disproved for correlated branches in `Papers/arxiv_2309_08441/CorrelatedCounterexample.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval BigOperators Asymptotics

namespace Papers.arxiv_2309_08441

/-! ### Stage-2 Gamma CDF/PDF identities and Remark 1 (Eq. (9), Eq. (15)) -/

/-- `mgcApproxCDF` equals the cumulative distribution function of the single shape--scale Gamma
measure `gammaScaleMeasure (alphaMGC K m) (betaMGC K m Ω μSq)` (Eq. (15b)). -/
theorem mgcApproxCDF_eq_cdf_gammaScaleMeasure {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) (x : ℝ) :
    mgcApproxCDF K m Ω μSq x =
      cdf (gammaScaleMeasure (alphaMGC K m) (betaMGC K m Ω μSq)) x := by
  have hα := alphaMGC_pos hM hK hm
  have hβ := betaMGC_pos hK hm hΩ hμ1
  rw [cdf_gammaScaleMeasure_eq_regularizedGamma hα hβ, TauCeti.regularizedGamma_eq_div,
    mgcApproxCDF_def]

/-- **Remark 1 (Eq. (9))**: for `0 < γBar`, `mgcApproxOP` evaluates
directly as the single-Gamma CDF `cdf (gammaScaleMeasure (alphaMGC K m) (betaMGC K m Ω μSq))
(γTh / γBar)` without multi-fold channel integration. -/
theorem mgcApproxOP_eq_cdf_gammaScaleMeasure {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1)
    (γBar γTh : ℝ) :
    mgcApproxOP K m Ω μSq γBar γTh =
      cdf (gammaScaleMeasure (alphaMGC K m) (betaMGC K m Ω μSq)) (γTh / γBar) := by
  rw [mgcApproxOP_eq_mgcApproxCDF, mgcApproxCDF_eq_cdf_gammaScaleMeasure hM hK hm hΩ hμ1]

/-- Fundamental derivative relation `(d/dx) \widetilde{F}_{g_{FAS}^{MGC}}(x) =
\widetilde{f}_{g_{FAS}^{MGC}}(x)` for `0 < x` (Eq. (15a) and Eq. (15b)). -/
theorem hasDerivAt_mgcApproxCDF {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mgcApproxCDF K m Ω μSq) (mgcApproxPDF K m Ω μSq x) x := by
  let α := alphaMGC K m
  let β := betaMGC K m Ω μSq
  have hα : 0 < α := alphaMGC_pos hM hK hm
  have hβ : 0 < β := betaMGC_pos hK hm hΩ hμ1
  have hdiv_pos : 0 < x / β := div_pos hx hβ
  have houter := TauCeti.hasDerivAt_lowerIncompleteGamma hα hdiv_pos
  have hinner : HasDerivAt (fun t : ℝ ↦ t / β) (1 / β) x := hasDerivAt_id x |>.div_const β
  have hcomp := (houter.comp x hinner).div_const (Real.Gamma α)
  have hfun : mgcApproxCDF K m Ω μSq =
      fun t : ℝ ↦ TauCeti.lowerIncompleteGamma α (t / β) / Real.Gamma α :=
    funext fun t ↦ mgcApproxCDF_def K m Ω μSq t
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [mgcApproxPDF_def, ite_eq_right (not_le.mpr hx)]
  dsimp only
  change (x / β) ^ (α - 1) * Real.exp (-(x / β)) * (1 / β) / Real.Gamma α =
    x ^ (α - 1) / (Real.Gamma α * β ^ α) * Real.exp (-(x / β))
  have hpow : (x / β) ^ (α - 1) * (1 / β) = x ^ (α - 1) / β ^ α := by
    have hβ_pow : β ^ (α - 1) * β = β ^ α := by
      conv_lhs => rhs; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ, sub_add_cancel]
    rw [Real.div_rpow hx.le hβ.le, div_mul_div_comm, mul_one, hβ_pow]
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hβa_ne : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ α).ne'
  calc (x / β) ^ (α - 1) * Real.exp (-(x / β)) * (1 / β) / Real.Gamma α
      = ((x / β) ^ (α - 1) * (1 / β)) * Real.exp (-(x / β)) / Real.Gamma α := by ring
    _ = (x ^ (α - 1) / β ^ α) * Real.exp (-(x / β)) / Real.Gamma α := by rw [hpow]
    _ = x ^ (α - 1) / (Real.Gamma α * β ^ α) * Real.exp (-(x / β)) := by
          field_simp [hG_ne, hβa_ne]

/-! ### Proposition 1: Two-stage asymptotic matching (Proposition 1, Eq. (9)) -/

/-- Key calibration identity `(betaMGC K m Ω μSq) ^ (alphaMGC K m) =
∏ j, (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j))` (Eq. (10a)). -/
theorem betaMGC_rpow_alphaMGC {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) :
    (betaMGC K m Ω μSq) ^ (alphaMGC K m) =
      ∏ j : Fin M, (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)) := by
  have hα := alphaMGC_pos hM hK hm
  have hprod_pos : 0 < ∏ j : Fin M,
      (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)) :=
    Finset.prod_pos fun j _ ↦
      Real.rpow_pos_of_pos (betaBranch_pos hK (hm j) (hΩ j) (hμ1 j)) _
  rw [betaMGC_eq_prod_rpow, ← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hα.ne',
    Real.rpow_one]

/-- Stage-2 linear CDF coefficient matching (Eq. (10a), Eq. (15b), and the
correctly cancelled sum-of-independent-branches formula behind Eq. (16)):
`(∏ j, a_{0,j} * Γ(α_j + 1)) / Γ(α_{MGC} + 1) = 1 / (Γ(α_{MGC} + 1) * β_{MGC}^{α_{MGC}})`. -/
theorem prod_a0Branch_mul_gamma_div_eq_mgcCoeff {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) :
    (∏ j : Fin M, a0Branch K (m j) (Ω j) (μSq j) * Real.Gamma (alphaBranch K (m j) + 1)) /
        Real.Gamma (alphaMGC K m + 1) =
      1 / (Real.Gamma (alphaMGC K m + 1) * (betaMGC K m Ω μSq) ^ (alphaMGC K m)) := by
  have hfac : ∀ j : Fin M,
      a0Branch K (m j) (Ω j) (μSq j) * Real.Gamma (alphaBranch K (m j) + 1) =
        ((betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)))⁻¹ := fun j ↦ by
    rw [← inv_gamma_add_one_mul_betaBranch_rpow hK (hm j) (hΩ j) (hμ1 j)]
    have hGj : Real.Gamma (alphaBranch K (m j) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [alphaBranch_pos hK (hm j)])).ne'
    field_simp [hGj]
  simp_rw [hfac]
  rw [Finset.prod_inv_distrib, ← betaMGC_rpow_alphaMGC hM hK hm hΩ hμ1]
  ring

/-- Stage-2 PDF denominator matching (Eq. (15a) and cancelled Eq. (16)):
`(∏ j, (β_j^{FAS})^{-α_j^{FAS}}) / Γ(α_{MGC}) = 1 / (Γ(α_{MGC}) * β_{MGC}^{α_{MGC}})`. -/
theorem prod_betaBranch_inv_rpow_div_gamma_eq_inv_mgcApproxPDFDenom {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) :
    (∏ j : Fin M, (betaBranch K (m j) (Ω j) (μSq j)) ^ (-(alphaBranch K (m j)))) /
        Real.Gamma (alphaMGC K m) =
      1 / (Real.Gamma (alphaMGC K m) * (betaMGC K m Ω μSq) ^ (alphaMGC K m)) := by
  have hfac : ∀ j : Fin M,
      (betaBranch K (m j) (Ω j) (μSq j)) ^ (-(alphaBranch K (m j))) =
        ((betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)))⁻¹ := fun j ↦
    Real.rpow_neg (betaBranch_pos hK (hm j) (hΩ j) (hμ1 j)).le _
  simp_rw [hfac]
  rw [Finset.prod_inv_distrib, ← betaMGC_rpow_alphaMGC hM hK hm hΩ hμ1]
  ring

/-- Small-argument asymptotic expansion of `mgcApproxCDF` (Eq. (15b)):
`mgcApproxCDF K m Ω μSq ~[𝓝[>] 0]
fun x ↦ x ^ (alphaMGC K m) / (Γ(alphaMGC K m + 1) * (betaMGC K m Ω μSq) ^ (alphaMGC K m))`. -/
theorem mgcApproxCDF_isEquivalent_nhdsGT_zero {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) :
    mgcApproxCDF K m Ω μSq ~[𝓝[>] 0]
      fun x : ℝ ↦ x ^ (alphaMGC K m) /
        (Real.Gamma (alphaMGC K m + 1) * (betaMGC K m Ω μSq) ^ (alphaMGC K m)) := by
  have hα := alphaMGC_pos hM hK hm
  have hβ := betaMGC_pos hK hm hΩ hμ1
  refine (cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero hα hβ).congr_left
    (Eventually.of_forall fun x ↦
      (mgcApproxCDF_eq_cdf_gammaScaleMeasure hM hK hm hΩ hμ1 x).symm)

/-- **Stage-2 finite Gamma convolution matching** (`Proposition 1`,
Eq. (15)–Eq. (16)): extending branch Gamma parameters
`(alphaBranch K (m j), betaBranch K (m j) (Ω j) (μSq j))` to `ℕ → ℝ`, the `M`-fold Gamma
convolution `finiteGammaConv M b c` is asymptotically equivalent at `0⁺` to
`mgcApproxCDF K m Ω μSq`. -/
theorem cdf_finiteGammaConv_branches_isEquivalent_mgcApproxCDF {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1) :
    let b : ℕ → ℝ := fun k ↦ if hk : k < M then alphaBranch K (m ⟨k, hk⟩) else 1
    let c : ℕ → ℝ := fun k ↦ if hk : k < M then betaBranch K (m ⟨k, hk⟩) (Ω ⟨k, hk⟩) (μSq ⟨k, hk⟩)
      else 1
    cdf (finiteGammaConv M b c) ~[𝓝[>] 0] mgcApproxCDF K m Ω μSq := by
  intro b c
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by
    dsimp only [b]
    split_ifs with hk
    · exact alphaBranch_pos hK (hm ⟨k, hk⟩)
    · exact one_pos
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
    dsimp only [c]
    split_ifs with hk
    · exact betaBranch_pos hK (hm ⟨k, hk⟩) (hΩ ⟨k, hk⟩) (hμ1 ⟨k, hk⟩)
    · exact one_pos
  have hB : ∑ k ∈ Finset.range M, b k = alphaMGC K m := by
    rw [alphaMGC_eq_sum_alphaBranch, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b]
    rw [dite_eq_left j.isLt]
  have hprod : ∏ k ∈ Finset.range M, c k ^ b k =
      ∏ j : Fin M, (betaBranch K (m j) (Ω j) (μSq j)) ^ (alphaBranch K (m j)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [b, c]
    rw [dite_eq_left j.isLt, dite_eq_left j.isLt]
  have hC : (∏ k ∈ Finset.range M, c k ^ b k) ^ (1 / ∑ k ∈ Finset.range M, b k) =
      betaMGC K m Ω μSq := by
    rw [hprod, hB, betaMGC_eq_prod_rpow]
  have hmatch := cdf_finiteGammaConv_isEquivalent_gammaScaleMeasure hM hb_pos hc_pos
  dsimp only at hmatch
  rw [hC, hB] at hmatch
  exact hmatch.congr_right (Eventually.of_forall fun x ↦
    (mgcApproxCDF_eq_cdf_gammaScaleMeasure hM hK hm hΩ hμ1 x).symm)

private theorem cdf_sum_independent_branches_isEquivalent_mgcApproxCDF {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {G : Fin M → Ω₀ → ℝ} (hind : iIndepFun G P) (hG_meas : ∀ j, AEMeasurable (G j) P)
    (hG_nonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ G j ω)
    (hG_cdf : ∀ j, cdf (P.map (G j)) ~[𝓝[>] 0] branchFASCDF K (m j) (Ω j) (μSq j)) :
    cdf (P.map fun ω ↦ ∑ j : Fin M, G j ω) ~[𝓝[>] 0] mgcApproxCDF K m Ω μSq := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hcdf_pow : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      cdf (P.map (G j)) ~[𝓝[>] 0]
        fun x : ℝ ↦ a0Branch K (m j) (Ω j) (μSq j) * x ^ (alphaBranch K (m j)) := by
    intro j _
    have hstage1 := (branchFASCDF_isEquivalent_nhdsGT_zero hK (hm j) (hΩ j) (hμ0 j) (hμ1 j))
    exact (hG_cdf j).trans (hstage1.congr_right (Eventually.of_forall fun x ↦ by
      rw [← alphaBranch_def]))
  have hsum := hind.cdf_sum_isEquivalent_nhdsGT_zero hG_meas hG_nonneg Finset.univ_nonempty
    (c := fun j ↦ a0Branch K (m j) (Ω j) (μSq j))
    (α := fun j ↦ alphaBranch K (m j))
    (fun j _ ↦ a0Branch_pos hK (hm j) (hΩ j) (hμ1 j))
    (fun j _ ↦ alphaBranch_pos hK (hm j))
    hcdf_pow
  have hsum_mgc : cdf (P.map fun ω ↦ ∑ j : Fin M, G j ω) ~[𝓝[>] 0]
      fun z : ℝ ↦ z ^ (alphaMGC K m) /
        (Real.Gamma (alphaMGC K m + 1) * (betaMGC K m Ω μSq) ^ (alphaMGC K m)) := by
    refine hsum.congr_right (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← alphaMGC_eq_sum_alphaBranch,
      prod_a0Branch_mul_gamma_div_eq_mgcCoeff hM hK hm hΩ hμ1]
    ring
  exact hsum_mgc.trans (mgcApproxCDF_isEquivalent_nhdsGT_zero hM hK hm hΩ hμ1).symm

private theorem mgcOutageProb_isEquivalent_mgcApproxOP_atTop_aux {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {G : Fin M → Ω₀ → ℝ} (hind : iIndepFun G P) (hG_meas : ∀ j, AEMeasurable (G j) P)
    (hG_nonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ G j ω)
    (hG_cdf : ∀ j, cdf (P.map (G j)) ~[𝓝[>] 0] branchFASCDF K (m j) (Ω j) (μSq j))
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ P.real {ω | mgcFasSNR γBar (∑ j : Fin M, G j ω) ≤ γTh}) ~[atTop]
      (fun γBar : ℝ ↦ mgcApproxOP K m Ω μSq γBar γTh) := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ j : Fin M, G j ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hG_meas j
  have : IsProbabilityMeasure (P.map fun ω ↦ ∑ j : Fin M, G j ω) :=
    (Measure.isProbabilityMeasure_map_iff hsum_meas).mpr inferInstance
  have hae_sum_nonneg : ∀ᵐ ω ∂P, 0 ≤ ∑ j : Fin M, G j ω := by
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin M, 0 ≤ G j ω := ae_all_iff.mpr hG_nonneg
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun j _ ↦ hω j
  have hdiv_tend : Tendsto (fun γBar : ℝ ↦ γTh / γBar) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    exact div_pos hγTh hγ
  have hcdf_eqv := (cdf_sum_independent_branches_isEquivalent_mgcApproxCDF
    hM hK hm hΩ hμ0 hμ1 hind hG_meas hG_nonneg hG_cdf).comp_tendsto hdiv_tend
  refine (hcdf_eqv.congr_left ?_).congr_right (Eventually.of_forall fun γBar ↦ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    dsimp only [Function.comp_apply]
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hsum_meas measurableSet_Iic]
    refine measureReal_congr ?_
    filter_upwards [hae_sum_nonneg] with ω hω
    exact (mgcFasSNR_le_iff hγ hω).symm
  · exact (mgcApproxOP_eq_mgcApproxCDF K m Ω μSq γBar γTh).symm

/-- **Proposition 1 — End-to-end MGC-FAS sum CDF asymptotic matching** (`Proposition 1`, Eq. (3),
Eq. (8), Eq. (9), Eqs. (10a)–(10c), Eqs. (12)–(16)): under the canonical correlated-port /
independent-tube measure `mgcPortMeasure K m Ω μSq`, the combined MGC channel gain `mgcFasGain`
has cumulative distribution function asymptotically equivalent at `0⁺` to `mgcApproxCDF K m Ω μSq`.
Note: `Main.tex:247` describes the joint branch PDF in Eq. (8) as correlated across branches and
`Proposition 1` (`Main.tex:256–277`) omits an explicit inter-branch independence hypothesis,
whereas Appendix A (`Main.tex:419–423`) applies the independent-summand asymptotic
`[Parente, Eq. (4)]`; mutually independent sub-FAS tubes (retaining full intra-branch correlation
`μ_{k,j}^2` within each tube) are required for exact asymptotic equivalence
(see `correlatedBranches_not_isEquivalent_mgcApproxCDF`). -/
theorem cdf_mgcFasGain_mgcPortMeasure_isEquivalent_mgcApproxCDF {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1) :
    cdf ((mgcPortMeasure K m Ω μSq).map mgcFasGain) ~[𝓝[>] 0] mgcApproxCDF K m Ω μSq := by
  have hG_meas : ∀ j : Fin M, AEMeasurable (fun ω : Fin M → Fin K → ℝ ↦ mgcBranchGain ω j)
      (mgcPortMeasure K m Ω μSq) := fun j ↦ by
    have heq : (fun ω : Fin M → Fin K → ℝ ↦ mgcBranchGain ω j) =
        fun ω ↦ fasGain (fun k ↦ ω j k) := funext fun ω ↦ mgcBranchGain_def ω j
    rw [heq]
    exact (measurable_fasGain fun k ↦ (measurable_pi_apply k).comp
      (measurable_pi_apply j)).aemeasurable
  have hG_nonneg : ∀ j : Fin M, ∀ᵐ ω ∂mgcPortMeasure K m Ω μSq, 0 ≤ mgcBranchGain ω j :=
    fun j ↦ ae_of_all _ fun ω ↦ mgcBranchGain_nonneg ω j
  have hG_cdf : ∀ j : Fin M,
      cdf ((mgcPortMeasure K m Ω μSq).map (fun ω ↦ mgcBranchGain ω j)) ~[𝓝[>] 0]
        branchFASCDF K (m j) (Ω j) (μSq j) := fun j ↦
    (Asymptotics.IsEquivalent.refl (l := 𝓝[>] 0)).congr_left (Eventually.of_forall fun x ↦
      (cdf_mgcBranchGain_mgcPortMeasure hK (hm j) (hΩ j) (hμ0 j) (hμ1 j) x).symm)
  have hsum := cdf_sum_independent_branches_isEquivalent_mgcApproxCDF
    hM hK hm hΩ hμ0 hμ1 (iIndepFun_mgcBranchGain_mgcPortMeasure K m Ω μSq)
    hG_meas hG_nonneg hG_cdf
  have hfun : (mgcFasGain : (Fin M → Fin K → ℝ) → ℝ) =
      fun ω ↦ ∑ j : Fin M, mgcBranchGain ω j := funext fun ω ↦ mgcFasGain_def ω
  rwa [hfun]

/-- **Proposition 1 — High-SNR MGC-FAS outage probability approximation** (`Proposition 1`,
Eq. (4), Eq. (9)): for any fixed threshold `0 < γTh`, under `mgcPortMeasure K m Ω μSq`
(mutually independent sub-FAS tubes with full intra-branch correlation `μ_{k,j}^2`, matching
Appendix A `Main.tex:419–423`), the exact MGC outage probability
`(mgcPortMeasure K m Ω μSq).real {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh}` is asymptotically
equivalent as `γBar → ∞` to the closed-form incomplete-Gamma expression
`mgcApproxOP K m Ω μSq γBar γTh`. -/
theorem mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ (mgcPortMeasure K m Ω μSq).real
      {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh}) ~[atTop]
      (fun γBar : ℝ ↦ mgcApproxOP K m Ω μSq γBar γTh) := by
  have hG_meas : ∀ j : Fin M, AEMeasurable (fun ω : Fin M → Fin K → ℝ ↦ mgcBranchGain ω j)
      (mgcPortMeasure K m Ω μSq) := fun j ↦ by
    have heq : (fun ω : Fin M → Fin K → ℝ ↦ mgcBranchGain ω j) =
        fun ω ↦ fasGain (fun k ↦ ω j k) := funext fun ω ↦ mgcBranchGain_def ω j
    rw [heq]
    exact (measurable_fasGain fun k ↦ (measurable_pi_apply k).comp
      (measurable_pi_apply j)).aemeasurable
  have hG_nonneg : ∀ j : Fin M, ∀ᵐ ω ∂mgcPortMeasure K m Ω μSq, 0 ≤ mgcBranchGain ω j :=
    fun j ↦ ae_of_all _ fun ω ↦ mgcBranchGain_nonneg ω j
  have hG_cdf : ∀ j : Fin M,
      cdf ((mgcPortMeasure K m Ω μSq).map (fun ω ↦ mgcBranchGain ω j)) ~[𝓝[>] 0]
        branchFASCDF K (m j) (Ω j) (μSq j) := fun j ↦
    (Asymptotics.IsEquivalent.refl (l := 𝓝[>] 0)).congr_left (Eventually.of_forall fun x ↦
      (cdf_mgcBranchGain_mgcPortMeasure hK (hm j) (hΩ j) (hμ0 j) (hμ1 j) x).symm)
  have haux := mgcOutageProb_isEquivalent_mgcApproxOP_atTop_aux
    hM hK hm hΩ hμ0 hμ1 (iIndepFun_mgcBranchGain_mgcPortMeasure K m Ω μSq)
    hG_meas hG_nonneg hG_cdf hγTh
  refine haux.congr_left (Eventually.of_forall fun γBar ↦ ?_)
  dsimp only
  congr 1
  ext ω
  simp [mgcFasGain_def]

/-- **Proposition 1 on arbitrary probability spaces** (`Proposition 1`, Eq. (9)):
for any probability space `(Ω₀, P)` and mutually independent measurable sub-FAS tube port-gain
vectors `g : Fin M → Ω₀ → Fin K → ℝ` distributed as `fasBranchPortMeasure K (m j) (Ω j) (μSq j)`,
the exact MGC outage probability is asymptotically equivalent as `γBar → ∞` to `mgcApproxOP`
(see `correlatedBranches_not_isEquivalent_mgcApproxOP` for why `hind : iIndepFun g P` cannot be
dropped). -/
theorem mgcIndependentTubes_outageProb_isEquivalent_mgcApproxOP_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Fin M → Ω₀ → Fin K → ℝ} (hind : iIndepFun g P) (hg_meas : ∀ j, Measurable (g j))
    (hmap : ∀ j, P.map (g j) = fasBranchPortMeasure K (m j) (Ω j) (μSq j))
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ P.real {ω | mgcFasSNR γBar (mgcFasGain (fun j k ↦ g j ω k)) ≤ γTh}) ~[atTop]
      (fun γBar : ℝ ↦ mgcApproxOP K m Ω μSq γBar γTh) := by
  have hfas_meas : Measurable (fasGain (L := K)) :=
    measurable_fasGain fun k ↦ measurable_pi_apply k
  let G : Fin M → Ω₀ → ℝ := fun j ω ↦ fasGain (g j ω)
  have hindG : iIndepFun G P := hind.comp (fun _ ↦ fasGain) (fun _ ↦ hfas_meas)
  have hG_meas : ∀ j, AEMeasurable (G j) P := fun j ↦ (hfas_meas.comp (hg_meas j)).aemeasurable
  have hG_nonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ G j ω := fun j ↦ ae_of_all _ fun ω ↦ fasGain_nonneg (g j ω)
  have hG_cdf : ∀ j, cdf (P.map (G j)) ~[𝓝[>] 0] branchFASCDF K (m j) (Ω j) (μSq j) := fun j ↦ by
    have hmapG : P.map (G j) = (fasBranchPortMeasure K (m j) (Ω j) (μSq j)).map fasGain := by
      rw [← hmap j, Measure.map_map hfas_meas (hg_meas j)]
      rfl
    exact (Asymptotics.IsEquivalent.refl (l := 𝓝[>] 0)).congr_left (Eventually.of_forall fun x ↦ by
      rw [hmapG, cdf_fasGain_fasBranchPortMeasure hK (hm j) (hΩ j) (hμ0 j) (hμ1 j)])
  have haux := mgcOutageProb_isEquivalent_mgcApproxOP_atTop_aux
    hM hK hm hΩ hμ0 hμ1 hindG hG_meas hG_nonneg hG_cdf hγTh
  refine haux.congr_left (Eventually.of_forall fun γBar ↦ ?_)
  dsimp only
  congr 1
  ext ω
  have hsum_eq : mgcFasGain (fun j k ↦ g j ω k) = ∑ j : Fin M, G j ω := by
    rw [mgcFasGain_def]
    refine Finset.sum_congr rfl fun j _ ↦ mgcBranchGain_def (fun j' k ↦ g j' ω k) j
  simp [hsum_eq]

/-! ### Proposition 2 & Remark 2: High-SNR asymptotics, diversity order, and array gain -/

/-- Array-gain factorization `OP^∞ = G_c * γ̄^{-G_d}` (`Main.tex:285`, Eq. (11)) for
`0 < γBar`, `0 < β_{MGC}`, and `0 ≤ γTh`. -/
theorem mgcAsymptoticOP_eq_arrayGain_mul_rpow {M K : ℕ} (hK : 0 < K)
    {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γBar γTh : ℝ} (hγBar : 0 < γBar) (hγTh : 0 ≤ γTh) :
    mgcAsymptoticOP K m Ω μSq γBar γTh =
      mgcArrayGain K m Ω μSq γTh * γBar ^ (-(alphaMGC K m)) := by
  have hβ := betaMGC_pos hK hm hΩ hμ1
  rw [mgcAsymptoticOP_def, mgcArrayGain_def]
  have hsplit : γTh / (betaMGC K m Ω μSq * γBar) =
      (γTh / betaMGC K m Ω μSq) * γBar⁻¹ := by ring
  rw [hsplit, Real.mul_rpow (div_nonneg hγTh hβ.le) (inv_pos.mpr hγBar).le,
    Real.inv_rpow hγBar.le, ← Real.rpow_neg hγBar.le]
  ring

/-- **Proposition 2 (Eq. (11))**: as `γBar → ∞` for fixed `0 < γTh`,
the closed-form MGC-FAS outage approximation `mgcApproxOP` is asymptotically equivalent to
`mgcAsymptoticOP`. -/
theorem mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ mgcApproxOP K m Ω μSq γBar γTh) ~[atTop]
      (fun γBar : ℝ ↦ mgcAsymptoticOP K m Ω μSq γBar γTh) := by
  let α := alphaMGC K m
  let β := betaMGC K m Ω μSq
  have hα : 0 < α := alphaMGC_pos hM hK hm
  have hβ : 0 < β := betaMGC_pos hK hm hΩ hμ1
  have harg_tend : Tendsto (fun γBar : ℝ ↦ γTh / (β * γBar)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hβ tendsto_id), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    exact div_pos hγTh (mul_pos hβ hγ)
  have hlow := (Real.lowerIncompleteGamma_isEquivalent hα).comp_tendsto harg_tend
  have hdiv := hlow.div (Asymptotics.IsEquivalent.refl
    (u := fun _ : ℝ ↦ Real.Gamma α) (l := atTop))
  refine (hdiv.congr_left (Eventually.of_forall fun γBar ↦ ?_)).congr_right
    (Eventually.of_forall fun γBar ↦ ?_)
  · exact (mgcApproxOP_def K m Ω μSq γBar γTh).symm
  · change ((γTh / (β * γBar)) ^ α / α) / Real.Gamma α =
      mgcAsymptoticOP K m Ω μSq γBar γTh
    rw [mgcAsymptoticOP_def, div_div]

/-- Corollary combining Proposition 1 and Proposition 2: under `mgcPortMeasure K m Ω μSq`, the
exact MGC outage probability is asymptotically equivalent as `γBar → ∞` to `mgcAsymptoticOP`. -/
theorem mgcPortMeasure_outageProb_isEquivalent_mgcAsymptoticOP_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ (mgcPortMeasure K m Ω μSq).real
      {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh}) ~[atTop]
      (fun γBar : ℝ ↦ mgcAsymptoticOP K m Ω μSq γBar γTh) :=
  (mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop hM hK hm hΩ hμ0 hμ1 hγTh).trans
    (mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop hM hK hm hΩ hμ1 hγTh)

/-- Corollary combining Proposition 1 and Proposition 2 on arbitrary probability spaces `(Ω₀, P)`
with mutually independent sub-FAS tubes. -/
theorem mgcIndependentTubes_outageProb_isEquivalent_mgcAsymptoticOP_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Fin M → Ω₀ → Fin K → ℝ} (hind : iIndepFun g P) (hg_meas : ∀ j, Measurable (g j))
    (hmap : ∀ j, P.map (g j) = fasBranchPortMeasure K (m j) (Ω j) (μSq j))
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ P.real {ω | mgcFasSNR γBar (mgcFasGain (fun j k ↦ g j ω k)) ≤ γTh}) ~[atTop]
      (fun γBar : ℝ ↦ mgcAsymptoticOP K m Ω μSq γBar γTh) :=
  (mgcIndependentTubes_outageProb_isEquivalent_mgcApproxOP_atTop
      hM hK hm hΩ hμ0 hμ1 hind hg_meas hmap hγTh).trans
    (mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop hM hK hm hΩ hμ1 hγTh)

/-- **Remark 2 — Diversity order slope (`Remark 2`, Eq. (11))**:
the asymptotic log-log outage slope `-log P_out^{MGC}(γ_th) / log γ̄` converges to
`G_d = alphaMGC K m` as `γ̄ → ∞`. -/
theorem tendsto_neg_log_mgcApproxOP_div_log_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    Tendsto (fun γBar : ℝ ↦ -Real.log (mgcApproxOP K m Ω μSq γBar γTh) / Real.log γBar)
      atTop (𝓝 (alphaMGC K m)) := by
  let α := alphaMGC K m
  let Gc := mgcArrayGain K m Ω μSq γTh
  have hα : 0 < α := alphaMGC_pos hM hK hm
  have hβ : 0 < betaMGC K m Ω μSq := betaMGC_pos hK hm hΩ hμ1
  have hGc_pos : 0 < Gc := by
    dsimp only [Gc]
    rw [mgcArrayGain_def]
    exact div_pos (Real.rpow_pos_of_pos (div_pos hγTh hβ) _)
      (mul_pos hα (Real.Gamma_pos_of_pos hα))
  have heqv := mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop hM hK hm hΩ hμ1 hγTh
  have hratio_one : Tendsto
      (fun γBar : ℝ ↦ mgcApproxOP K m Ω μSq γBar γTh / mgcAsymptoticOP K m Ω μSq γBar γTh)
      atTop (𝓝 1) := by
    have hsub := heqv.isLittleO
    have hlim : Tendsto (fun γBar : ℝ ↦
        (mgcApproxOP K m Ω μSq γBar γTh - mgcAsymptoticOP K m Ω μSq γBar γTh) /
          mgcAsymptoticOP K m Ω μSq γBar γTh) atTop (𝓝 0) :=
      hsub.tendsto_div_nhds_zero
    have hadd := hlim.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    have hasym_pos : 0 < mgcAsymptoticOP K m Ω μSq γBar γTh := by
      rw [mgcAsymptoticOP_eq_arrayGain_mul_rpow hK hm hΩ hμ1 hγ hγTh.le]
      exact mul_pos hGc_pos (Real.rpow_pos_of_pos hγ _)
    field_simp [hasym_pos.ne']
    ring
  have hlog_ratio : Tendsto
      (fun γBar : ℝ ↦ Real.log (mgcApproxOP K m Ω μSq γBar γTh /
        mgcAsymptoticOP K m Ω μSq γBar γTh)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hterm1 : Tendsto
      (fun γBar : ℝ ↦ -Real.log (mgcApproxOP K m Ω μSq γBar γTh /
        mgcAsymptoticOP K m Ω μSq γBar γTh) / Real.log γBar) atTop (𝓝 0) := by
    simpa using hlog_ratio.neg.div_atTop hlog_atTop
  have hterm2 : Tendsto (fun γBar : ℝ ↦ -Real.log Gc / Real.log γBar) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hsum_lim := (hterm1.add hterm2).add (tendsto_const_nhds (x := α))
  simp only [zero_add] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γBar hγ1
  have hγ_pos : 0 < γBar := zero_lt_one.trans hγ1
  have hlog_pos : 0 < Real.log γBar := Real.log_pos hγ1
  have hop_pos : 0 < mgcApproxOP K m Ω μSq γBar γTh := by
    rw [mgcApproxOP_def]
    have harg_pos : 0 < γTh / (betaMGC K m Ω μSq * γBar) :=
      div_pos hγTh (mul_pos hβ hγ_pos)
    have hlow_pos : 0 < TauCeti.lowerIncompleteGamma α (γTh / (betaMGC K m Ω μSq * γBar)) :=
      (Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma hα harg_pos.le).trans_lt'
        (mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos harg_pos _) hα))
    exact div_pos hlow_pos (Real.Gamma_pos_of_pos hα)
  have hasym_eq : mgcAsymptoticOP K m Ω μSq γBar γTh = Gc * γBar ^ (-α) :=
    mgcAsymptoticOP_eq_arrayGain_mul_rpow hK hm hΩ hμ1 hγ_pos hγTh.le
  have hasym_pos : 0 < mgcAsymptoticOP K m Ω μSq γBar γTh := by
    rw [hasym_eq]
    exact mul_pos hGc_pos (Real.rpow_pos_of_pos hγ_pos _)
  have hlog_asym : Real.log (mgcAsymptoticOP K m Ω μSq γBar γTh) =
      Real.log Gc - α * Real.log γBar := by
    rw [hasym_eq, Real.log_mul hGc_pos.ne' (Real.rpow_pos_of_pos hγ_pos _).ne',
      Real.log_rpow hγ_pos]
    ring
  rw [Real.log_div hop_pos.ne' hasym_pos.ne', hlog_asym]
  field_simp [hlog_pos.ne']
  ring

/-- **Remark 2 — Exact outage diversity order slope (`Remark 2`, Eq. (11))**: under
`mgcPortMeasure K m Ω μSq`, the exact outage probability log-log slope converges to
`G_d = alphaMGC K m` as `γ̄ → ∞`. -/
theorem tendsto_neg_log_mgcPortMeasure_outageProb_div_log_atTop {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) {m : Fin M → ℝ} (hm : ∀ j, 0 < m j)
    {Ω μSq : Fin M → Fin K → ℝ} (hΩ : ∀ j k, 0 < Ω j k)
    (hμ0 : ∀ j k, 0 ≤ μSq j k) (hμ1 : ∀ j k, μSq j k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    Tendsto (fun γBar : ℝ ↦
        -Real.log ((mgcPortMeasure K m Ω μSq).real
          {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh}) / Real.log γBar)
      atTop (𝓝 (alphaMGC K m)) := by
  let α := alphaMGC K m
  have hα : 0 < α := alphaMGC_pos hM hK hm
  have hβ : 0 < betaMGC K m Ω μSq := betaMGC_pos hK hm hΩ hμ1
  have heqv := mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop
    hM hK hm hΩ hμ0 hμ1 hγTh
  have hratio_one : Tendsto
      (fun γBar : ℝ ↦ (mgcPortMeasure K m Ω μSq).real
          {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} /
        mgcApproxOP K m Ω μSq γBar γTh)
      atTop (𝓝 1) := by
    have hlim : Tendsto (fun γBar : ℝ ↦
        ((mgcPortMeasure K m Ω μSq).real {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} -
          mgcApproxOP K m Ω μSq γBar γTh) / mgcApproxOP K m Ω μSq γBar γTh) atTop (𝓝 0) :=
      heqv.isLittleO.tendsto_div_nhds_zero
    have hadd := hlim.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    have hop_pos : 0 < mgcApproxOP K m Ω μSq γBar γTh := by
      rw [mgcApproxOP_def]
      have harg_pos : 0 < γTh / (betaMGC K m Ω μSq * γBar) :=
        div_pos hγTh (mul_pos hβ hγ)
      have hlow_pos : 0 < TauCeti.lowerIncompleteGamma α (γTh / (betaMGC K m Ω μSq * γBar)) :=
        (Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma hα harg_pos.le).trans_lt'
          (mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos harg_pos _) hα))
      exact div_pos hlow_pos (Real.Gamma_pos_of_pos hα)
    field_simp [hop_pos.ne']
    ring
  have hlog_ratio : Tendsto
      (fun γBar : ℝ ↦ Real.log ((mgcPortMeasure K m Ω μSq).real
          {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} /
        mgcApproxOP K m Ω μSq γBar γTh)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
  have hterm1 : Tendsto
      (fun γBar : ℝ ↦ -Real.log ((mgcPortMeasure K m Ω μSq).real
          {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} /
        mgcApproxOP K m Ω μSq γBar γTh) / Real.log γBar) atTop (𝓝 0) := by
    simpa using hlog_ratio.neg.div_atTop Real.tendsto_log_atTop
  have hterm2 := tendsto_neg_log_mgcApproxOP_div_log_atTop hM hK hm hΩ hμ1 hγTh
  have hsum_lim := hterm1.add hterm2
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ?_
  have hev_pos : ∀ᶠ γBar in atTop,
      0 < (mgcPortMeasure K m Ω μSq).real {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} /
        mgcApproxOP K m Ω μSq γBar γTh :=
    hratio_one.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev_pos, eventually_gt_atTop (1 : ℝ)] with γBar hrat hγ1
  have hγ_pos : 0 < γBar := zero_lt_one.trans hγ1
  have hop_pos : 0 < mgcApproxOP K m Ω μSq γBar γTh := by
    rw [mgcApproxOP_def]
    have harg_pos : 0 < γTh / (betaMGC K m Ω μSq * γBar) :=
      div_pos hγTh (mul_pos hβ hγ_pos)
    have hlow_pos : 0 < TauCeti.lowerIncompleteGamma α (γTh / (betaMGC K m Ω μSq * γBar)) :=
      (Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma hα harg_pos.le).trans_lt'
        (mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos harg_pos _) hα))
    exact div_pos hlow_pos (Real.Gamma_pos_of_pos hα)
  have hexact_pos :
      0 < (mgcPortMeasure K m Ω μSq).real {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ γTh} :=
    (div_pos_iff_of_pos_right hop_pos).mp hrat
  rw [Real.log_div hexact_pos.ne' hop_pos.ne']
  ring

/-- **Remark 2 — Homogeneous fading diversity order (`Remark 2`, `Main.tex:297`)**:
when all `M` sub-FAS branches experience identical Nakagami fading parameter `m_j = m₀` and
`L = M * K` total ports are split evenly across the `M` tubes, the diversity order reduces to
`alphaMGC K (fun _ : Fin M ↦ m₀) = L * m₀`. -/
theorem alphaMGC_const_eq_mul {M K L : ℕ} (hL : L = M * K) (m₀ : ℝ) :
    alphaMGC K (fun _ : Fin M ↦ m₀) = (L : ℝ) * m₀ := by
  subst hL
  rw [alphaMGC_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `M = 1` specialization: for a single tube (`M = 1`), `mgcApproxOP` is asymptotically equivalent
as `γBar → ∞` to the exact non-diversity outage probability `nonDiversityFASOP`. -/
theorem mgcApproxOP_one_isEquivalent_nonDiversityFASOP {L : ℕ} (hL : 0 < L)
    {m₀ : ℝ} (hm₀ : 0 < m₀) {Ω μSq : Fin L → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ mgcApproxOP L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) γBar γTh) ~[atTop]
      (fun γBar : ℝ ↦ nonDiversityFASOP L m₀ Ω μSq γBar γTh) := by
  have hm_vec : ∀ j : Fin 1, 0 < (fun _ : Fin 1 ↦ m₀) j := fun _ ↦ hm₀
  have hΩ_vec : ∀ (j : Fin 1) (k : Fin L), 0 < Ω k := fun _ k ↦ hΩ k
  have hμ_vec : ∀ (j : Fin 1) (k : Fin L), μSq k < 1 := fun _ k ↦ hμ1 k
  have hprop2 := mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop one_pos hL hm_vec hΩ_vec hμ_vec hγTh
  have hnondiv := nonDiversityFASOP_isEquivalent_atTop hL hm₀ hΩ hμ0 hμ1 hγTh
  have hasym_eq : ∀ γBar > (0 : ℝ),
      mgcAsymptoticOP L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) γBar γTh =
        a0Branch L m₀ Ω μSq * (γTh / γBar) ^ ((L : ℝ) * m₀) := by
    intro γBar hγ
    have hα1 : alphaMGC L (fun _ : Fin 1 ↦ m₀) = alphaBranch L m₀ := by
      simp [alphaMGC_def, alphaBranch_def]
    have hβ1 : (betaMGC L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq)) ^
        (alphaMGC L (fun _ : Fin 1 ↦ m₀)) =
        (betaBranch L m₀ Ω μSq) ^ (alphaBranch L m₀) := by
      rw [betaMGC_rpow_alphaMGC one_pos hL hm_vec hΩ_vec hμ_vec]
      simp
    have hβ_pos := betaMGC_pos hL hm_vec hΩ_vec hμ_vec
    rw [mgcAsymptoticOP_def]
    have hdiv_pow : (γTh / (betaMGC L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) * γBar)) ^
        (alphaMGC L (fun _ : Fin 1 ↦ m₀)) =
        (γTh / γBar) ^ ((L : ℝ) * m₀) / (betaBranch L m₀ Ω μSq) ^ (alphaBranch L m₀) := by
      rw [show γTh / (betaMGC L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) * γBar) =
          (γTh / γBar) / betaMGC L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) by ring,
        Real.div_rpow (div_pos hγTh hγ).le hβ_pos.le, hβ1, hα1, alphaBranch_def]
    rw [hdiv_pow, hα1]
    have hcal := inv_gamma_add_one_mul_betaBranch_rpow hL hm₀ hΩ hμ1
    have hα_pos := alphaBranch_pos hL hm₀
    rw [Real.Gamma_add_one hα_pos.ne'] at hcal
    have hden_ne : alphaBranch L m₀ * Real.Gamma (alphaBranch L m₀) ≠ 0 :=
      (mul_pos hα_pos (Real.Gamma_pos_of_pos hα_pos)).ne'
    have hβb_ne : (betaBranch L m₀ Ω μSq) ^ (alphaBranch L m₀) ≠ 0 :=
      (Real.rpow_pos_of_pos (betaBranch_pos hL hm₀ hΩ hμ1) _).ne'
    rw [← hcal]
    field_simp [hden_ne, hβb_ne]
  have hmid : (fun γBar : ℝ ↦
      mgcAsymptoticOP L (fun _ : Fin 1 ↦ m₀) (fun _ ↦ Ω) (fun _ ↦ μSq) γBar γTh) ~[atTop]
      (fun γBar : ℝ ↦ a0Branch L m₀ Ω μSq * (γTh / γBar) ^ ((L : ℝ) * m₀)) := by
    refine (Asymptotics.IsEquivalent.refl (l := atTop)).congr_left ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    exact (hasym_eq γBar hγ).symm
  exact (hprop2.trans hmid).trans hnondiv.symm

/-! ### Joint intended-domain non-vacuity witness (`Fig. 1`, `Main.tex:319`) -/

/-- Concrete intended-domain witness matching Figure 1 (`Main.tex:319`): `M = 2` sub-FAS branches,
`K = 5` ports per tube (`L = 10` total ports), total antenna size `W = 2` (so sub-FAS tube size
`W / M = 1`), Rayleigh/Nakagami parameter `m_j = 1`, unit average power `Ω_{j,k} = 1`, Clarke
spatial correlation `μSq_{j,k} = spatialCorrelationSq 5 1`, and threshold `γTh = 1`. Verifies
jointly that `0 ≤ μSq < 1`, `alphaMGC = 10`, `0 < betaMGC`, the Proposition 1 exact outage
equivalence `mgcPortMeasure.real {mgcFasSNR ≤ 1} ~ mgcApproxOP`, the Proposition 2 equivalence
`mgcApproxOP ~ mgcAsymptoticOP`, and the Remark 2 diversity-order slope `→ 10`. -/
theorem fig1IntendedDomainWitness :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Fin 2 → Fin 5 → ℝ := fun _ _ ↦ 1
    let μSq : Fin 2 → Fin 5 → ℝ := fun _ _ ↦ spatialCorrelationSq 5 1
    (∀ j k, 0 ≤ μSq j k ∧ μSq j k < 1) ∧
      alphaMGC 5 m = 10 ∧
      0 < betaMGC 5 m Ω μSq ∧
      ((fun γBar : ℝ ↦ (mgcPortMeasure 5 m Ω μSq).real
          {ω | mgcFasSNR γBar (mgcFasGain ω) ≤ 1}) ~[atTop]
        (fun γBar : ℝ ↦ mgcApproxOP 5 m Ω μSq γBar 1)) ∧
      ((fun γBar : ℝ ↦ mgcApproxOP 5 m Ω μSq γBar 1) ~[atTop]
        (fun γBar : ℝ ↦ mgcAsymptoticOP 5 m Ω μSq γBar 1)) ∧
      Tendsto (fun γBar : ℝ ↦ -Real.log (mgcApproxOP 5 m Ω μSq γBar 1) / Real.log γBar)
        atTop (𝓝 10) := by
  dsimp only
  have hμ0 : ∀ (j : Fin 2) (k : Fin 5), 0 ≤ spatialCorrelationSq 5 1 :=
    fun _ _ ↦ spatialCorrelationSq_nonneg 5 1
  have hμ1 : ∀ (j : Fin 2) (k : Fin 5), spatialCorrelationSq 5 1 < 1 :=
    fun _ _ ↦ spatialCorrelationSq_lt_one (by norm_num) one_ne_zero
  have hm : ∀ j : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hΩ : ∀ (j : Fin 2) (k : Fin 5), (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have hα : alphaMGC 5 (fun _ : Fin 2 ↦ (1 : ℝ)) = 10 := by
    have := alphaMGC_const_eq_mul (M := 2) (K := 5) (L := 10) (by norm_num) 1
    norm_num at this ⊢
    exact this
  refine ⟨fun j k ↦ ⟨hμ0 j k, hμ1 j k⟩, hα,
    betaMGC_pos (by norm_num) hm hΩ hμ1,
    mgcPortMeasure_outageProb_isEquivalent_mgcApproxOP_atTop
      (by norm_num) (by norm_num) hm hΩ hμ0 hμ1 one_pos,
    mgcApproxOP_isEquivalent_mgcAsymptoticOP_atTop (by norm_num) (by norm_num) hm hΩ hμ1 one_pos,
    ?_⟩
  rw [← hα]
  exact tendsto_neg_log_mgcApproxOP_div_log_atTop (by norm_num) (by norm_num) hm hΩ hμ1 one_pos

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

/-- **Discrepancy 1 counterexample (Eq. (5) and Eq. (7) vs Eq. (12))**:
at `K = 1`, `m = 1`, `Ω = 1`, the literal printed integral `literalPaperBranchIntegral` (with
integrand `r_1^{2m}` instead of `r_1^{2m - 1}`) is NOT asymptotically equivalent at `0⁺` to
`a0Branch * x ^ (K * m) = x` (since `∫_0^{√x} r^2 e^{-r^2} dr = O(x^{3/2}) = o(x)`). -/
theorem literalPaperBranchIntegral_not_isEquivalent_a0Branch :
    ¬ (literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) ~[𝓝[>] 0]
        fun x : ℝ ↦ a0Branch 1 1 (fun _ ↦ 1) (fun _ ↦ 0) * x ^ ((1 : ℝ) * 1)) := by
  intro heqv
  have ha0 : a0Branch 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
    rw [a0Branch_def, dite_eq_left one_pos]
    simp [Real.Gamma_one]
  have hrhs : (fun x : ℝ ↦ a0Branch 1 1 (fun _ ↦ 1) (fun _ ↦ 0) * x ^ ((1 : ℝ) * 1)) =
      fun x : ℝ ↦ x := by
    ext x
    rw [ha0]
    simp
  rw [hrhs] at heqv
  have hupper : ∀ x > (0 : ℝ),
      literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) x ≤ (2 / 3 : ℝ) * x * Real.sqrt x := by
    intro x hx
    rw [literalPaperBranchIntegral_def, dite_eq_left one_pos, ite_eq_right (not_le.mpr hx)]
    have h0 : (⟨0, one_pos⟩ : Fin 1) = 0 := rfl
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by
      ext k; fin_cases k; simp
    dsimp only
    simp only [h0, herase, Finset.prod_empty, mul_one, Real.Gamma_one, one_mul,
      Real.rpow_one, one_rpow, one_pow, div_one]
    have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 : ℝ) * Real.exp (-r ^ 2))
        volume 0 (Real.sqrt x) := by
      have hp : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 : ℝ)) volume 0 (Real.sqrt x) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hc : Continuous fun r : ℝ ↦ Real.exp (-r ^ 2) :=
        Real.continuous_exp.comp ((continuous_pow 2).neg)
      exact hp.mul_continuousOn hc.continuousOn
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 : ℝ)) volume 0 (Real.sqrt x) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hmono : ∫ r in (0 : ℝ)..Real.sqrt x, r ^ (2 : ℝ) * Real.exp (-r ^ 2) ≤
        ∫ r in (0 : ℝ)..Real.sqrt x, r ^ (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg x) hint1 hint2 fun r hr ↦ ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1 _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have heval : ∫ r in (0 : ℝ)..Real.sqrt x, r ^ (2 : ℝ) =
        (Real.sqrt x) ^ 3 / 3 := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 2))]
      norm_num
    have hsq3 : (Real.sqrt x) ^ 3 = x * Real.sqrt x := by
      calc (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ 2 * Real.sqrt x := by ring
        _ = x * Real.sqrt x := by rw [Real.sq_sqrt hx.le]
    linarith
  have hnonneg : ∀ x > (0 : ℝ),
      0 ≤ literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) x := by
    intro x hx
    rw [literalPaperBranchIntegral_def, dite_eq_left one_pos, ite_eq_right (not_le.mpr hx)]
    have h0 : (⟨0, one_pos⟩ : Fin 1) = 0 := rfl
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by
      ext k; fin_cases k; simp
    dsimp only
    simp only [h0, herase, Finset.prod_empty, mul_one, Real.Gamma_one, one_mul,
      Real.rpow_one, one_rpow, one_pow, div_one]
    refine mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg (Real.sqrt_nonneg x) fun r hr ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg hr.1 _) (Real.exp_pos _).le
  have hdiv_zero : Tendsto (fun x : ℝ ↦
      literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) x / x) (𝓝[>] 0) (𝓝 0) := by
    have hup_tend : Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt x) 0 :=
        (continuous_const.mul Real.continuous_sqrt).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_nonneg (hnonneg x hx) (le_of_lt hx)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      rw [div_le_iff₀ hx_pos]
      calc literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) x
          ≤ (2 / 3 : ℝ) * x * Real.sqrt x := hupper x hx_pos
        _ = (2 / 3 : ℝ) * Real.sqrt x * x := by ring
  have hdiv_one : Tendsto (fun x : ℝ ↦
      literalPaperBranchIntegral 1 1 (fun _ ↦ 1) (fun _ ↦ 0) x / x) (𝓝[>] 0) (𝓝 1) := by
    have hsub := heqv.isLittleO.tendsto_div_nhds_zero
    have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    simp only [Pi.sub_apply]
    field_simp [hx_ne]
    ring
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hdiv_zero hdiv_one
  norm_num at h01

/-- **Discrepancy 2 counterexample (Eq. (16) vs Eq. (10a) and Eq. (15a))**:
for `M = 2` branches with `α_j = 3` and `β_j = 1` (e.g. `K = 3, m_j = 1` or `K = 1, m_j = 3`),
`literalApeq5Coeff` retains uncancelled `Γ(3) = 2` factors in the denominator and evaluates to
`1 / (4 * Γ(6))`, disagreeing with the true matched Gamma PDF linear coefficient
`1 / (Γ(∑ α_j) * ∏ β_j^{α_j}) = 1 / Γ(6)` used in Eq. (10a). -/
theorem literalApeq5Coeff_ne_matchedGammaCoeff :
    let α : Fin 2 → ℝ := fun _ ↦ 3
    let β : Fin 2 → ℝ := fun _ ↦ 1
    literalApeq5Coeff α β ≠
      1 / (Real.Gamma (∑ j : Fin 2, α j) * ∏ j : Fin 2, (β j) ^ (α j)) := by
  dsimp only
  rw [literalApeq5Coeff_def]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG6_pos : 0 < Real.Gamma (6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hsum : (∑ _ : Fin 2, (3 : ℝ)) = 6 := by norm_num
  have hprod1 : (∏ _ : Fin 2, (1 : ℝ) / (Real.Gamma 3 * (1 : ℝ) ^ (3 : ℝ))) = 1 / 4 := by
    rw [Fin.prod_univ_two, hG3]
    norm_num
  have hprod2 : (∏ _ : Fin 2, (1 : ℝ) ^ (3 : ℝ)) = 1 := by norm_num
  rw [hsum, hprod1, hprod2, mul_one]
  intro heq
  have hG6_ne : Real.Gamma (6 : ℝ) ≠ 0 := hG6_pos.ne'
  have : (1 / 4 : ℝ) = 1 := by
    calc (1 / 4 : ℝ) = (1 / 4 / Real.Gamma 6) * Real.Gamma 6 := by field_simp [hG6_ne]
      _ = (1 / Real.Gamma 6) * Real.Gamma 6 := by rw [heq]
      _ = 1 := one_div_mul_cancel hG6_ne
  norm_num at this

/-- **Discrepancy 2 companion counterexample (`c_0 = \widetilde{c}_0` in `Main.tex:434`)**:
at `M = 2`, `α_j = 3`, `β_j = 1`, `literalApeq5Coeff α β` (`= 1 / 480`) also differs from the
denominator `\widetilde{c}_0 = Γ(∑ α_j) * ∏ β_j^{α_j}` (`= 120`) of Eq. (15a). -/
theorem literalApeq5Coeff_ne_mgcApproxPDFDenom :
    let α : Fin 2 → ℝ := fun _ ↦ 3
    let β : Fin 2 → ℝ := fun _ ↦ 1
    literalApeq5Coeff α β ≠
      Real.Gamma (∑ j : Fin 2, α j) * ∏ j : Fin 2, (β j) ^ (α j) := by
  dsimp only
  rw [literalApeq5Coeff_def]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG6 : Real.Gamma (6 : ℝ) = 120 := by
    rw [show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsum : (∑ _ : Fin 2, (3 : ℝ)) = 6 := by norm_num
  have hprod1 : (∏ _ : Fin 2, (1 : ℝ) / (Real.Gamma 3 * (1 : ℝ) ^ (3 : ℝ))) = 1 / 4 := by
    rw [Fin.prod_univ_two, hG3]
    norm_num
  have hprod2 : (∏ _ : Fin 2, (1 : ℝ) ^ (3 : ℝ)) = 1 := by norm_num
  rw [hsum, hprod1, hprod2, hG6]
  norm_num

end Papers.arxiv_2309_08441

end
