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

public import Papers.arxiv_2306_14555.AntennaOptimization

/-!
# Source Discrepancy Witnesses and Sharp Repairs

Formalizes compiling counterexamples on genuine canonical mathematical carriers satisfying all
standing assumptions of `arXiv:2306.14555` for each compiled-TeX discrepancy, paired with the
corresponding sharp repaired theorem proved earlier in the development:

1. **Test-vector normalization (`\eqref{TestVector}`, lines 314 & 322)**: `printedRxTestVec`
   (normalized by transmitter norm) and `printedTxTestVec` (constant sum over `n = 1..N` at fixed
   `m₀`) fail unit norm whenever `M ≠ N` even on disjoint circular arrays with physical lossless
   wavenumber (`norm_printedRxTestVec_ne_one`, `norm_printedTxTestVec_ne_one`); repaired by
   `rxTestVec` and `txTestVec` (`norm_rxTestVec`, `norm_txTestVec`).
2. **Swapped outer indices (`StructureImaging`, lines 347–348)**: `printedBesselErrorRx`
   (`∑_{m=1}^M` with fixed `θ_{n₀}`) yields `1 < ‖J₀(k ρ) + printedE_RX / N‖` on a genuine physical
   lossless array (`N = 2, M = 3`), refuting `\eqref{ProjectionF}`; repaired by `besselErrorRx`,
   `besselErrorTx`, and `norm_noiseProjLeft_farField_sq_eq_bessel`.
3. **Lossy-medium breakdown of `\eqref{ProjectionF}` (lines 373–475)**: for a genuine physical lossy
   background (`0 < bg.sigmaBg`, `Im(k) > 0`), `1 < ‖J₀(k ρ) + E_RX / N‖` can occur so
   `1 - ‖J₀(k ρ) + E_RX / N‖² < 0`, violating the lossless Bessel modulus identity; repaired by
   requiring `bg.IsLossless` in `norm_noiseProjLeft_farField_sq_eq_bessel` and proving the exact
   general complex-wavenumber identity `norm_noiseProjLeft_farField_sq_eq_inner`.
4. **High-frequency series limit & `N = 4` grating lobes (`Remark3`, lines 490–493)**: for a
   finite antipodal array (`N = 2`), `besselErrorRx` does not converge to `0` as `ω → +∞`
   (it converges to `2 ≠ 0`), and a uniform even origin-symmetric `N = 4` array admits off-center
   far-field grating peaks (`r ≠ r_★`), whereas `N = 8` (`A_★`, `B_★`) achieves global uniqueness
   (`farField_unique_peak_of_eight_gon`).

## Main declarations

* `Papers.arxiv_2306_14555.printedBesselErrorRx`: literal `∑_{m=1}^M` expression from line 347.
* `Papers.arxiv_2306_14555.norm_printedRxTestVec_ne_one`,
  `Papers.arxiv_2306_14555.norm_printedTxTestVec_ne_one`: unit-norm counterexamples for
  `\eqref{TestVector}`.
* `Papers.arxiv_2306_14555.norm_besselJ_add_printedBesselErrorRx_div_gt_one`: counterexample to
  line 347.
* `Papers.arxiv_2306_14555.lossy_farField_bessel_identity_false`: counterexample for
  `0 < bg.sigmaBg` to the lossless projection reduction in lines 373–475.
* `Papers.arxiv_2306_14555.tendsto_besselErrorRx_antipodal_two_highFreq`,
  `Papers.arxiv_2306_14555.farField_spurious_peak_of_four_gon`: counterexamples for `Remark3`.

## Source correspondence

* `MUSIC_Switching.tex`:
  Equations `\eqref{TestVector}` (lines 314, 322), Theorem `\label{StructureImaging}` (lines
  347–348, proof lines 373–475), and Remark `\label{Remark3}` (lines 490–493).

## Formalization Notes

* Every declaration in this module explicitly witnesses one of the four compiled-TeX discrepancies
  cataloged in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2306_14555

private lemma unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 := by
  intro h0
  have hn := norm_unitCircleVec θ
  rw [h0, norm_zero] at hn
  norm_num at hn

/-! ### Discrepancy 1: `\eqref{TestVector}` printed normalization factors -/

private lemma disjoint_two_rx_three_tx :
    (circularArray 1 (uniformCircleAngles 2 0 1)
      (uniformCircleAngles 3 (Real.pi / 4) 1)).AreDisjoint := by
  rw [BistaticArray.areDisjoint_iff, Set.disjoint_left]
  rintro x ⟨n, rfl⟩ ⟨m, hm⟩
  rw [circularArray_txPos, circularArray_rxPos] at hm
  have hsin : Real.sin (uniformCircleAngles 3 (Real.pi / 4) 1 m) =
      Real.sin (uniformCircleAngles 2 0 1 n) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hm
    simpa only [PiLp.smul_apply, smul_eq_mul, one_mul, unitCircleVec_apply_one] using h1
  have hrx_sin : Real.sin (uniformCircleAngles 2 0 1 n) = 0 := by
    have hn : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    rcases hn with rfl | rfl
    · rw [uniformCircleAngles_def]; simp
    · rw [uniformCircleAngles_def, show ((1 : Fin 2) : ℝ) = 1 by norm_num]
      simp [Real.sin_pi]
  rw [hrx_sin] at hsin
  have hm_val : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hm_val with rfl | rfl | rfl
  · rw [uniformCircleAngles_def] at hsin
    simp at hsin
  · rw [uniformCircleAngles_def, show ((1 : Fin 3) : ℝ) = 1 by norm_num,
      Nat.cast_ofNat] at hsin
    rw [show Real.pi / 4 + 1 * (2 * Real.pi * 1 / 3) = 11 * Real.pi / 12 by ring] at hsin
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < 11 * Real.pi / 12)
      (by linarith [Real.pi_pos] : 11 * Real.pi / 12 < Real.pi)
    linarith
  · rw [uniformCircleAngles_def, show ((2 : Fin 3) : ℝ) = 2 by norm_num,
      Nat.cast_ofNat] at hsin
    rw [show Real.pi / 4 + 1 * (2 * Real.pi * 2 / 3) = 7 * Real.pi / 12 + Real.pi by ring,
      Real.sin_add_pi] at hsin
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < 7 * Real.pi / 12)
      (by linarith [Real.pi_pos] : 7 * Real.pi / 12 < Real.pi)
    linarith

private lemma norm_incidentField_unitCircle_zero {k : ℝ} (θ : ℝ) :
    ‖incidentField (k : ℂ) ((1 : ℝ) • unitCircleVec θ) 0‖ =
      ‖(I / 4) * Complex.hankelH2 0 (k : ℂ)‖ := by
  rw [incidentField_def, sub_zero, norm_smul, Real.norm_of_nonneg zero_le_one, norm_unitCircleVec,
    mul_one, Complex.ofReal_one, mul_one]

/-- Counterexample for the mismatched receiver test-vector normalization: `printedRxTestVec` fails
to have unit norm whenever `N ≠ M` on a disjoint circular array of radius `1` with physical lossless
wavenumber. -/
theorem norm_printedRxTestVec_ne_one :
    let bg : BackgroundMedium := ⟨(2 * Real.pi)⁻¹, 1, 0, 1⟩
    let arr := circularArray 1 (uniformCircleAngles 2 0 1)
      (uniformCircleAngles 3 (Real.pi / 4) 1)
    bg.IsPhysical ∧ bg.IsLossless ∧ arr.AreDisjoint ∧
      arr.OnCircle 1 (uniformCircleAngles 2 0 1) (uniformCircleAngles 3 (Real.pi / 4) 1) ∧
      ‖printedRxTestVec bg.wavenumber arr 0‖ ≠ 1 := by
  intro bg arr
  have hbg : bg.IsPhysical := ⟨inv_pos.mpr (mul_pos two_pos Real.pi_pos), zero_lt_one, le_rfl,
    zero_lt_one⟩
  have hloss : bg.IsLossless := rfl
  have hdisj : arr.AreDisjoint := disjoint_two_rx_three_tx
  have hon : arr.OnCircle 1 (uniformCircleAngles 2 0 1)
      (uniformCircleAngles 3 (Real.pi / 4) 1) := circularArray_onCircle zero_lt_one _ _
  have hom : bg.angularFreq = 1 := by
    dsimp only [bg]; rw [BackgroundMedium.angularFreq_def]
    field_simp [Real.pi_ne_zero]
  have hk_real : bg.realWavenumber = 1 := by
    rw [BackgroundMedium.realWavenumber_def, hom]
    simp [bg]
  have hk : bg.wavenumber = (1 : ℂ) := by
    rw [bg.wavenumber_eq_realWavenumber hbg hloss, hk_real, Complex.ofReal_one]
  let c₀ : ℂ := (I / 4) * Complex.hankelH2 0 (1 : ℂ)
  have hc₀_ne : c₀ ≠ 0 := by
    have h := incidentField_ne_zero (k := 1) zero_lt_one (unitCircleVec_ne_zero 0)
    simpa only [incidentField_def, Complex.ofReal_one, sub_zero, norm_unitCircleVec, mul_one,
      c₀] using h
  have hrx_norm : ‖rxFieldVec bg.wavenumber arr 0‖ = Real.sqrt 2 * ‖c₀‖ := by
    rw [EuclideanSpace.norm_eq]
    have hterm (n : Fin 2) : ‖rxFieldVec bg.wavenumber arr 0 n‖ ^ 2 = ‖c₀‖ ^ 2 := by
      rw [rxFieldVec_apply, circularArray_rxPos, hk]
      simpa only [Complex.ofReal_one, c₀] using congrArg (· ^ 2)
        (norm_incidentField_unitCircle_zero (k := 1) (uniformCircleAngles 2 0 1 n))
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg c₀)]
  have htx_norm : ‖txFieldVec bg.wavenumber arr 0‖ = Real.sqrt 3 * ‖c₀‖ := by
    rw [EuclideanSpace.norm_eq]
    have hterm (m : Fin 3) : ‖txFieldVec bg.wavenumber arr 0 m‖ ^ 2 = ‖c₀‖ ^ 2 := by
      rw [txFieldVec_apply, circularArray_txPos, hk]
      simpa only [Complex.ofReal_one, c₀] using congrArg (· ^ 2)
        (norm_incidentField_unitCircle_zero (k := 1)
          (uniformCircleAngles 3 (Real.pi / 4) 1 m))
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (norm_nonneg c₀)]
  refine ⟨hbg, hloss, hdisj, hon, ?_⟩
  rw [printedRxTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (norm_nonneg _), hrx_norm, htx_norm]
  have hnorm_c : ‖c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hc₀_ne
  intro heq
  have hsq := congrArg (· ^ 2) heq
  have hval : ((Real.sqrt 3 * ‖c₀‖)⁻¹ * (Real.sqrt 2 * ‖c₀‖)) ^ 2 = 2 / 3 := by
    rw [mul_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt zero_le_two]
    field_simp [hnorm_c]
  rw [hval, one_pow] at hsq
  norm_num at hsq

/-- Counterexample for the mismatched transmitter test-vector normalization: `printedTxTestVec`
fails to have unit norm whenever `N ≠ M` on a disjoint circular array of radius `1` with physical
lossless wavenumber. -/
theorem norm_printedTxTestVec_ne_one :
    let bg : BackgroundMedium := ⟨(2 * Real.pi)⁻¹, 1, 0, 1⟩
    let arr := circularArray 1 (uniformCircleAngles 2 0 1)
      (uniformCircleAngles 3 (Real.pi / 4) 1)
    bg.IsPhysical ∧ bg.IsLossless ∧ arr.AreDisjoint ∧
      arr.OnCircle 1 (uniformCircleAngles 2 0 1) (uniformCircleAngles 3 (Real.pi / 4) 1) ∧
      ∀ m₀ : Fin 3, ‖printedTxTestVec bg.wavenumber arr m₀ 0‖ ≠ 1 := by
  intro bg arr
  have hbg : bg.IsPhysical := ⟨inv_pos.mpr (mul_pos two_pos Real.pi_pos), zero_lt_one, le_rfl,
    zero_lt_one⟩
  have hloss : bg.IsLossless := rfl
  have hdisj : arr.AreDisjoint := disjoint_two_rx_three_tx
  have hon : arr.OnCircle 1 (uniformCircleAngles 2 0 1)
      (uniformCircleAngles 3 (Real.pi / 4) 1) := circularArray_onCircle zero_lt_one _ _
  have hom : bg.angularFreq = 1 := by
    dsimp only [bg]; rw [BackgroundMedium.angularFreq_def]
    field_simp [Real.pi_ne_zero]
  have hk_real : bg.realWavenumber = 1 := by
    rw [BackgroundMedium.realWavenumber_def, hom]
    simp [bg]
  have hk : bg.wavenumber = (1 : ℂ) := by
    rw [bg.wavenumber_eq_realWavenumber hbg hloss, hk_real, Complex.ofReal_one]
  let c₀ : ℂ := (I / 4) * Complex.hankelH2 0 (1 : ℂ)
  have hc₀_ne : c₀ ≠ 0 := by
    have h := incidentField_ne_zero (k := 1) zero_lt_one (unitCircleVec_ne_zero 0)
    simpa only [incidentField_def, Complex.ofReal_one, sub_zero, norm_unitCircleVec, mul_one,
      c₀] using h
  have hnorm_c : ‖c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hc₀_ne
  refine ⟨hbg, hloss, hdisj, hon, fun m₀ ↦ ?_⟩
  have hsingle : ‖incidentField bg.wavenumber (arr.txPos m₀) 0‖ = ‖c₀‖ := by
    rw [circularArray_txPos, hk]
    simpa only [Complex.ofReal_one, c₀] using
      norm_incidentField_unitCircle_zero (k := 1) (uniformCircleAngles 3 (Real.pi / 4) 1 m₀)
  have hconj_norm : ‖txFieldConjVec bg.wavenumber arr 0‖ = Real.sqrt 3 * ‖c₀‖ := by
    rw [norm_txFieldConjVec, EuclideanSpace.norm_eq]
    have hterm (m : Fin 3) : ‖txFieldVec bg.wavenumber arr 0 m‖ ^ 2 = ‖c₀‖ ^ 2 := by
      rw [txFieldVec_apply, circularArray_txPos, hk]
      simpa only [Complex.ofReal_one, c₀] using congrArg (· ^ 2)
        (norm_incidentField_unitCircle_zero (k := 1)
          (uniformCircleAngles 3 (Real.pi / 4) 1 m))
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (norm_nonneg c₀)]
  rw [printedTxTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (by positivity), hsingle, hconj_norm]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  have hval : ((Real.sqrt (2 : ℕ) * ‖c₀‖)⁻¹ * (Real.sqrt 3 * ‖c₀‖)) ^ 2 = 3 / 2 := by
    rw [mul_pow, inv_pow, mul_pow, mul_pow, Nat.cast_ofNat, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hnorm_c]
  rw [hval, one_pow] at hsq
  norm_num at hsq

/-! ### Discrepancy 2: Theorem `StructureImaging` swapped outer sums (`lines 347–348`) -/

/-- Literal printed receiver-side Bessel disturbance expression summing over `m = 1..M` with free
index `n₀` instead of summing over `n = 1..N`. -/
def printedBesselErrorRx {N : ℕ} (M : ℕ) (k : ℂ) (θ : Fin N → ℝ) (n₀ : Fin N)
    (ρ φ : ℝ) : ℂ :=
  ∑ _ : Fin M, ∑' p : ℤ,
    if p = 0 then 0 else
      I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
        Complex.exp (I * (p : ℂ) * ((θ n₀ - φ : ℝ) : ℂ))

theorem printedBesselErrorRx_def {N : ℕ} (M : ℕ) (k : ℂ) (θ : Fin N → ℝ) (n₀ : Fin N)
    (ρ φ : ℝ) :
    printedBesselErrorRx M k θ n₀ ρ φ =
      ∑ _ : Fin M, ∑' p : ℤ,
        if p = 0 then 0 else
          I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (I * (p : ℂ) * ((θ n₀ - φ : ℝ) : ℂ)) := rfl

/-- Counterexample for swapped outer sums in the Bessel disturbance series: for a lossless physical
medium, `N = 2`, `M = 3`, `θ = (0, π)`, and `r - r_★ = (1, 0)` (`k = π`), the literal outer sum
over `m = 1..M` yields `1 < ‖J₀(k ρ) + printedBesselErrorRx / N‖`, making `1 - ‖·‖²` negative. -/
theorem norm_besselJ_add_printedBesselErrorRx_div_gt_one :
    let bg : BackgroundMedium := ⟨2⁻¹, 1, 0, 1⟩
    let θ := uniformCircleAngles 2 0 1
    let ρ : ℝ := 1
    let φ : ℝ := 0
    bg.IsPhysical ∧ bg.IsLossless ∧
      ∀ n₀ : Fin 2,
        1 < ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
          printedBesselErrorRx 3 bg.wavenumber θ n₀ ρ φ / (2 : ℂ)‖ := by
  intro bg θ ρ φ
  have hbg : bg.IsPhysical := ⟨by norm_num, zero_lt_one, le_rfl, zero_lt_one⟩
  have hloss : bg.IsLossless := rfl
  have hom : bg.angularFreq = Real.pi := by
    dsimp only [bg]; rw [BackgroundMedium.angularFreq_def]; ring
  have hk_real : bg.realWavenumber = Real.pi := by
    rw [BackgroundMedium.realWavenumber_def, hom]; simp [bg]
  have hk : bg.wavenumber = (Real.pi : ℂ) := by
    rw [bg.wavenumber_eq_realWavenumber hbg hloss, hk_real]
  refine ⟨hbg, hloss, fun n₀ ↦ ?_⟩
  have hsingle :
      (∑' p : ℤ, if p = 0 then (0 : ℂ) else
          I ^ p * Complex.besselJ (p : ℂ) (bg.wavenumber * (ρ : ℂ)) *
            Complex.exp (I * (p : ℂ) * ((θ n₀ - φ : ℝ) : ℂ))) =
        Complex.exp (I * bg.wavenumber * ((Real.cos (θ n₀) : ℝ) : ℂ)) -
          Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) := by
    have hsum := hasSum_jacobiAnger_cos (bg.wavenumber * (ρ : ℂ)) (θ n₀ - φ)
    have h0 := hasSum_ite_eq (0 : ℤ) (Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)))
    have hsub := (hsum.sub h0).tsum_eq
    have hcongr :
        (∑' p : ℤ, if p = 0 then (0 : ℂ) else
            I ^ p * Complex.besselJ (p : ℂ) (bg.wavenumber * (ρ : ℂ)) *
              Complex.exp (I * (p : ℂ) * ((θ n₀ - φ : ℝ) : ℂ))) =
          ∑' p : ℤ,
            (I ^ p * Complex.besselJ (p : ℂ) (bg.wavenumber * (ρ : ℂ)) *
                Complex.exp (I * (p : ℂ) * ((θ n₀ - φ : ℝ) : ℂ)) -
              if p = 0 then Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) else 0) := by
      refine tsum_congr fun p ↦ ?_
      by_cases hp : p = 0
      · subst hp; simp
      · simp [hp]
    rw [hcongr, hsub]
    simp [ρ, φ]
  have hn_val : n₀ = 0 ∨ n₀ = 1 := by fin_cases n₀ <;> simp
  have hexp_neg : Complex.exp (I * bg.wavenumber * ((Real.cos (θ n₀) : ℝ) : ℂ)) = -1 := by
    rw [hk]
    rcases hn_val with rfl | rfl
    · have hθ : θ 0 = 0 := by
        rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def]; simp
      rw [hθ, Real.cos_zero, Complex.ofReal_one, mul_one, mul_comm, Complex.exp_pi_mul_I]
    · have hθ : θ 1 = Real.pi := by
        rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def,
          show ((1 : Fin 2) : ℝ) = 1 by norm_num]
        ring
      rw [hθ, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
        mul_comm I (Real.pi : ℂ), Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  rw [printedBesselErrorRx_def, hsingle, hexp_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have halg :
      Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
          (3 : ℕ) * (-1 - Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))) / (2 : ℂ) =
        -((3 / 2 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) := by
    push_cast; ring
  have hJ_lt : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))‖ < 1 := by
    have h1 := abs_besselJ_zero_lt_one_of_ne_zero Real.pi_ne_zero
    have heq : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))‖ = |Real.besselJ 0 Real.pi| := by
      rw [hk, show ρ = 1 from rfl, Complex.ofReal_one, mul_one,
        show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm, ← Real.ofReal_besselJ_intCast,
        Complex.norm_real, Real.norm_eq_abs, Int.cast_zero]
    linarith
  rw [halg]
  have htri :
      ‖-((3 / 2 : ℝ) : ℂ)‖ - ‖((2⁻¹ : ℝ) : ℂ) * Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))‖ ≤
        ‖-((3 / 2 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))‖ :=
    norm_sub_norm_le _ _
  have hleft : ‖-((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hright :
      ‖((2⁻¹ : ℝ) : ℂ) * Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ))‖ < 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith
  linarith

/-! ### Discrepancy 3: Lossy-medium breakdown of `\eqref{ProjectionF}` (`lines 373–475`) -/

/-- Counterexample for lossy physical media (`0 < bg.sigmaBg`): on the physical lossy background
`bg = ⟨(2π)⁻¹, 3, 4, 1⟩` (`k = 2 + i`, `Im(k) = 1 > 0`) and disjoint circular array `N = M = 2`,
the right-hand side `1 - ‖J₀(k ρ) + E_RX / N‖²` is strictly negative at `r - r_★ = (2, 0)`, so the
lossless projection formula fails (`‖noiseProjLeft‖² ≥ 0 > 1 - ‖J₀ + E_RX/N‖²`), while the exact
complex-wavenumber formula `norm_noiseProjLeft_farField_sq_eq_inner` holds. -/
theorem lossy_farField_bessel_identity_false :
    let bg : BackgroundMedium := ⟨(2 * Real.pi)⁻¹, 3, 4, 1⟩
    let θ := uniformCircleAngles 2 0 1
    let ϑ := uniformCircleAngles 2 (Real.pi / 2) 1
    let arr := circularArray 100 θ ϑ
    let rStar : EuclideanSpace ℝ (Fin 2) := 0
    let r : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • unitCircleVec 0
    bg.IsPhysical ∧ ¬ bg.IsLossless ∧ 0 < bg.wavenumber.im ∧ arr.AreDisjoint ∧
      1 - ‖Complex.besselJ 0 (bg.wavenumber * (2 : ℂ)) +
          besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ)‖ ^ 2 < 0 ∧
      ‖noiseProjLeft (farFieldMatrix (1 : ℂ) bg.wavenumber θ ϑ rStar)
          (farFieldRxTestVec bg.wavenumber θ r)‖ ^ 2 ≠
        1 - ‖Complex.besselJ 0 (bg.wavenumber * (2 : ℂ)) +
          besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ)‖ ^ 2 := by
  intro bg θ ϑ arr rStar r
  have hbg : bg.IsPhysical :=
    ⟨inv_pos.mpr (mul_pos two_pos Real.pi_pos), by norm_num, by norm_num, zero_lt_one⟩
  have hnotloss : ¬ bg.IsLossless := by
    rw [BackgroundMedium.isLossless_iff]
    dsimp only [bg]; norm_num
  have him_pos : 0 < bg.wavenumber.im :=
    (bg.wavenumber_im_pos_iff hbg).mpr (by dsimp only [bg]; norm_num)
  have hθ0 : θ 0 = 0 := by
    rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def]; simp
  have hθ1 : θ 1 = Real.pi := by
    rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def,
      show ((1 : Fin 2) : ℝ) = 1 by norm_num]
    ring
  have hϑ0 : ϑ 0 = Real.pi / 2 := by
    rw [show ϑ = uniformCircleAngles 2 (Real.pi / 2) 1 from rfl, uniformCircleAngles_def]; simp
  have hϑ1 : ϑ 1 = 3 * Real.pi / 2 := by
    rw [show ϑ = uniformCircleAngles 2 (Real.pi / 2) 1 from rfl, uniformCircleAngles_def,
      show ((1 : Fin 2) : ℝ) = 1 by norm_num]
    ring
  have hdisj : arr.AreDisjoint := by
    rw [BistaticArray.areDisjoint_iff, Set.disjoint_left]
    rintro x ⟨n, rfl⟩ ⟨m, hm⟩
    rw [show arr = circularArray 100 θ ϑ from rfl, circularArray_txPos, circularArray_rxPos] at hm
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hm
    simp only [PiLp.smul_apply, smul_eq_mul, unitCircleVec_apply_zero] at h0
    have hn : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    have hm' : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    rcases hn with rfl | rfl <;> rcases hm' with rfl | rfl
    · rw [hϑ0, hθ0, Real.cos_pi_div_two, Real.cos_zero] at h0; norm_num at h0
    · rw [hϑ1, hθ0, Real.cos_zero, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two] at h0
      norm_num at h0
    · rw [hϑ0, hθ1, Real.cos_pi_div_two, Real.cos_pi] at h0; norm_num at h0
    · rw [hϑ1, hθ1, Real.cos_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two] at h0
      norm_num at h0
  have hom : bg.angularFreq = 1 := by
    dsimp only [bg]; rw [BackgroundMedium.angularFreq_def]
    field_simp [Real.pi_ne_zero]
  have hsq_k : bg.wavenumber ^ 2 = (2 + I : ℂ) ^ 2 := by
    rw [bg.wavenumber_sq, bg.complexPermittivity_def, hom]
    dsimp only [bg]; norm_num
    linear_combination -I_sq
  have hk_re : 0 < bg.wavenumber.re := bg.wavenumber_re_pos hbg
  have hk_sum_ne : bg.wavenumber + (2 + I : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero, Complex.zero_re] at hre
    linarith
  have hk_eq : bg.wavenumber = (2 + I : ℂ) := by
    have hmul : (bg.wavenumber - (2 + I)) * (bg.wavenumber + (2 + I)) = 0 := by
      linear_combination hsq_k
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk_sum_ne)
  have hpolar : r - rStar = (2 : ℝ) • unitCircleVec 0 := by simp [r, rStar]
  have hval := besselJ_add_besselErrorRx_div (by norm_num : 0 < 2) bg.wavenumber θ hpolar
  have hsum_eval :
      ((2 : ℕ) : ℂ)⁻¹ *
          ∑ n : Fin 2,
            Complex.exp (I * bg.wavenumber * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ)) =
        (2⁻¹ : ℝ) * (Complex.exp (-2 + 4 * I) + Complex.exp (2 - 4 * I)) := by
    rw [Fin.sum_univ_two, hk_eq]
    have hi0 : ⟪unitCircleVec (θ 0), r - rStar⟫_ℝ = 2 := by
      rw [hpolar, inner_unitCircleVec_polar _ _ 2 0 rfl, hθ0, sub_zero, Real.cos_zero, mul_one]
    have hi1 : ⟪unitCircleVec (θ 1), r - rStar⟫_ℝ = -2 := by
      rw [hpolar, inner_unitCircleVec_polar _ _ 2 0 rfl, hθ1, sub_zero, Real.cos_pi]
      ring
    rw [hi0, hi1]
    have ha0 : I * (2 + I) * ((2 : ℝ) : ℂ) = -2 + 4 * I := by
      push_cast; linear_combination 2 * I_sq
    have ha1 : I * (2 + I) * ((-2 : ℝ) : ℂ) = 2 - 4 * I := by
      push_cast; linear_combination -2 * I_sq
    rw [ha0, ha1]
    push_cast; ring
  have hnorm_ge :
      1 < ‖Complex.besselJ 0 (bg.wavenumber * (2 : ℂ)) +
          besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ)‖ := by
    rw [show besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ) =
        besselErrorRx bg.wavenumber θ 2 0 / ((2 : ℕ) : ℂ) by norm_num,
      show bg.wavenumber * (2 : ℂ) = bg.wavenumber * ((2 : ℝ) : ℂ) by norm_num,
      hval, hsum_eval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hrev := norm_sub_norm_le (Complex.exp (2 - 4 * I)) (-Complex.exp (-2 + 4 * I))
    rw [sub_neg_eq_add, norm_neg, add_comm (Complex.exp (2 - 4 * I))] at hrev
    have hn1 : ‖Complex.exp (2 - 4 * I)‖ = Real.exp 2 := by
      rw [show (2 - 4 * I : ℂ) = ((2 : ℝ) : ℂ) + ((-4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      simp
    have hn2 : ‖Complex.exp (-2 + 4 * I)‖ = Real.exp (-2) := by
      rw [show (-2 + 4 * I : ℂ) = ((-2 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      simp
    have hexp2 : (6 : ℝ) < Real.exp 2 := by
      have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hexp_neg2 : Real.exp (-2) < 1 := by
      rw [Real.exp_neg]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    rw [hn1, hn2] at hrev
    linarith
  have hneg :
      1 - ‖Complex.besselJ 0 (bg.wavenumber * (2 : ℂ)) +
          besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ)‖ ^ 2 < 0 := by
    have hnn := norm_nonneg (Complex.besselJ 0 (bg.wavenumber * (2 : ℂ)) +
      besselErrorRx bg.wavenumber θ 2 0 / (2 : ℂ))
    nlinarith
  refine ⟨hbg, hnotloss, him_pos, hdisj, hneg, ?_⟩
  have hnonneg :
      0 ≤ ‖noiseProjLeft (farFieldMatrix (1 : ℂ) bg.wavenumber θ ϑ rStar)
          (farFieldRxTestVec bg.wavenumber θ r)‖ ^ 2 := sq_nonneg _
  linarith

/-! ### Discrepancy 4: `Remark3` finite-array high-frequency limit and `N = 4` grating lobes -/

/-- Counterexample to high-frequency infinite-series vanishing: for a lossless physical medium and
a finite `N = 2` antipodal array `θ = (0, π)` with offset `r - r_★ = unitCircleVec (π / 2)`
orthogonal to the array axis, `besselErrorRx (k(ω)) θ 1 (π / 2)` does NOT vanish as `ω → +∞`;
instead it converges to `2`. -/
theorem tendsto_besselErrorRx_antipodal_two_highFreq {bg : BackgroundMedium} (hbg : bg.IsPhysical)
    (hloss : bg.IsLossless) :
    let θ := uniformCircleAngles 2 0 1
    Tendsto
      (fun ω : ℝ ↦
        besselErrorRx
          (BackgroundMedium.wavenumber ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩)
          θ 1 (Real.pi / 2))
      atTop (𝓝 (2 : ℂ)) := by
  intro θ
  let rStar : EuclideanSpace ℝ (Fin 2) := 0
  let r : EuclideanSpace ℝ (Fin 2) := unitCircleVec (Real.pi / 2)
  have hpolar : r - rStar = (1 : ℝ) • unitCircleVec (Real.pi / 2) := by
    simp [r, rStar]
  have heq (ω : ℝ) :
      besselErrorRx
          (BackgroundMedium.wavenumber ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩)
          θ 1 (Real.pi / 2) =
        (2 : ℂ) - (2 : ℂ) *
          Complex.besselJ 0
            (BackgroundMedium.wavenumber ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩ *
              (‖unitCircleVec (Real.pi / 2) - 0‖ : ℂ)) := by
    rw [besselErrorRx_eq_sum_sub _ θ hpolar, Fin.sum_univ_two]
    have hθ0 : θ 0 = 0 := by
      rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def]; simp
    have hθ1 : θ 1 = Real.pi := by
      rw [show θ = uniformCircleAngles 2 0 1 from rfl, uniformCircleAngles_def,
        show ((1 : Fin 2) : ℝ) = 1 by norm_num]
      ring
    have hi0 : ⟪unitCircleVec (θ 0), r - rStar⟫_ℝ = 0 := by
      rw [hpolar, inner_unitCircleVec_polar _ _ 1 (Real.pi / 2) rfl, hθ0, zero_sub,
        Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    have hi1 : ⟪unitCircleVec (θ 1), r - rStar⟫_ℝ = 0 := by
      rw [hpolar, inner_unitCircleVec_polar _ _ 1 (Real.pi / 2) rfl, hθ1,
        show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
    rw [hi0, hi1, sub_zero, norm_unitCircleVec]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one,
      Nat.cast_ofNat]
    ring
  simp_rw [heq]
  have hne : (unitCircleVec (Real.pi / 2) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    unitCircleVec_ne_zero (Real.pi / 2)
  have hlim0 := tendsto_besselJ_highFreq 0 hbg hloss hne
  have hsub :=
    (tendsto_const_nhds (x := (2 : ℂ))).sub ((tendsto_const_nhds (x := (2 : ℂ))).mul hlim0)
  simpa only [mul_zero, sub_zero, Int.cast_zero] using hsub

/-- Sharpness witness for uniform even circularity: origin symmetry and uniform spacing alone at
`N = 4` fail global uniqueness, admitting an off-center point `r ≠ r_★` where the far-field noise
projection vanishes (`F_RX(r) = +∞`), in contrast to `farField_unique_peak_of_eight_gon` for
`N = 8`. -/
theorem farField_spurious_peak_of_four_gon {c : ℂ} (hc : c ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (ϑ : Fin 4 → ℝ) (rStar : EuclideanSpace ℝ (Fin 2)) :
    let θ := uniformCircleAngles 4 0 1
    let r : EuclideanSpace ℝ (Fin 2) := rStar + (2 * Real.pi / k) • unitCircleVec 0
    r ≠ rStar ∧
      noiseProjLeft (farFieldMatrix c (k : ℂ) θ ϑ rStar)
        (farFieldRxTestVec (k : ℂ) θ r) = 0 := by
  intro θ r
  have hne : r ≠ rStar := by
    intro h0
    have hd : (2 * Real.pi / k) • unitCircleVec 0 = 0 := by
      have := congrArg (· - rStar) h0
      simpa [r] using this
    rcases smul_eq_zero.mp hd with hk0 | hu0
    · exact (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk) hk0
    · exact unitCircleVec_ne_zero 0 hu0
  have hpolar : r - rStar = (2 * Real.pi / k) • unitCircleVec 0 := by
    simp [r]
  refine ⟨hne, ?_⟩
  rw [← norm_eq_zero, ← sq_eq_zero_iff,
    norm_noiseProjLeft_farField_sq_eq_bessel (by norm_num) (by norm_num) hc k θ ϑ hpolar,
    sub_eq_zero, eq_comm,
    show ((k * (2 * Real.pi / k) : ℝ) : ℂ) = (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by
      push_cast; rfl,
    besselJ_add_besselErrorRx_div (by norm_num : 0 < 4) (k : ℂ) θ hpolar]
  have hterm (n : Fin 4) :
      Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ)) = 1 := by
    rw [inner_unitCircleVec_polar (θ n) (r - rStar) (2 * Real.pi / k) 0 hpolar, sub_zero]
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by fin_cases n <;> simp
    rcases hn with rfl | rfl | rfl | rfl
    · have hθ : θ 0 = 0 := by
        rw [show θ = uniformCircleAngles 4 0 1 from rfl, uniformCircleAngles_def]; simp
      rw [hθ, Real.cos_zero, mul_one, mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hk,
        Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm I, Complex.exp_two_pi_mul_I]
    · have hθ : θ 1 = Real.pi / 2 := by
        rw [show θ = uniformCircleAngles 4 0 1 from rfl, uniformCircleAngles_def,
          show ((1 : Fin 4) : ℝ) = 1 by norm_num]; ring
      rw [hθ, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    · have hθ : θ 2 = Real.pi := by
        rw [show θ = uniformCircleAngles 4 0 1 from rfl, uniformCircleAngles_def,
          show ((2 : Fin 4) : ℝ) = 2 by norm_num]; ring
      rw [hθ, Real.cos_pi, mul_neg_one, mul_assoc, ← Complex.ofReal_mul, mul_neg,
        mul_div_cancel₀ _ hk, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show I * -(2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · have hθ : θ 3 = 3 * Real.pi / 2 := by
        rw [show θ = uniformCircleAngles 4 0 1 from rfl, uniformCircleAngles_def,
          show ((3 : Fin 4) : ℝ) = 3 by norm_num]; ring
      rw [hθ, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simp_rw [hterm]
  simp

end Papers.arxiv_2306_14555

end

end
