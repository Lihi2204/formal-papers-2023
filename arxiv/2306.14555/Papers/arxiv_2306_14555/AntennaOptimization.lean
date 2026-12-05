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

public import Papers.arxiv_2306_14555.BesselStructure

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.NumberTheory.Real.Irrational

/-!
# Antenna Array Optimization, Harmonic Cancellation, and Unique Identification

Formalizes Section 3 (`\label{Remark3}` and `Corollary [Unique Identification]`):

1. **Termwise high-frequency Bessel decay (`Remark3`)**: for every `p : ℤ` and `r ≠ r_★`,
   `J_p(k(ω) ‖r - r_★‖) → 0` as `ω → +∞`, together with finite-truncation convergence.
2. **Series factorization and harmonic cancellation (`Remark3`)**: interchanging the finite antenna
   sum with the infinite Bessel series (`\label{Remark3}`, line 492), exact odd-harmonic
   cancellation for antipodal-pair antenna arrangements, and discrete root-of-unity orthogonality
   on uniform circular arrays `uniformCircleAngles`, proving that all harmonics `N ∤ p` vanish
   identically and `E_RX / N → 0` uniformly on bounded sets as `N → ∞`.
3. **Unique identification (`Corollary`)**:
   - Strict unit-disk interior bound `|J_0(x)| < 1` for all `x ≠ 0` (so the ideal continuum
     profile `(1 - |J_0(k ‖r - r_★‖)|²)^{-1/2}` identifies `r = r_★` uniquely on all of `ℝ²`).
   - Small-ball unique identification (`‖r - r_★‖ < π / |k|`) for any array with 3 non-collinear
     directions.
   - Uniform circular array unique identification on any bounded ROI `closedBall 0 R_Ω` for
     sufficiently large `N` (and `M`).
   - Global `ℝ²` unique identification for the optimal uniform `8`-gon circular array (`A_★`,
     `B_★`), proved unconditionally via `irrational_sqrt_two`, yielding exact unique peak
     localization on the far-field plane-wave model (`farField_unique_peak_of_eight_gon`).

## Main declarations

* `Papers.arxiv_2306_14555.tendsto_besselJ_highFreq`: `lim_{ω → +∞} J_p(k(ω) ‖r - r_★‖) = 0`.
* `Papers.arxiv_2306_14555.besselErrorRx_eq_tsum_sum`,
  `Papers.arxiv_2306_14555.besselErrorTx_eq_tsum_sum`: interchange of finite array sums and
  Bessel `tsum` (`Remark3`).
* `Papers.arxiv_2306_14555.sum_exp_antipodal_eq_zero_of_odd`: antipodal-pair cancellation of odd
  harmonics.
* `Papers.arxiv_2306_14555.uniformCircleAngles`,
  `Papers.arxiv_2306_14555.sum_exp_uniformCircle_eq`,
  `Papers.arxiv_2306_14555.besselErrorRx_uniformCircle_eq_tsum`,
  `Papers.arxiv_2306_14555.besselErrorTx_uniformCircle_eq_tsum`,
  `Papers.arxiv_2306_14555.tendsto_besselErrorRx_div_uniformCircle_atTop`,
  `Papers.arxiv_2306_14555.tendsto_besselErrorTx_div_uniformCircle_atTop`,
  `Papers.arxiv_2306_14555.tendsto_imagingFuncRx_uniformCircle_atTop`: uniform circular array
  harmonic cancellation and `N → ∞` continuum convergence.
* `Papers.arxiv_2306_14555.abs_besselJ_zero_lt_one_of_ne_zero`,
  `Papers.arxiv_2306_14555.norm_besselJ_zero_eq_one_iff`,
  `Papers.arxiv_2306_14555.norm_besselJ_add_besselErrorRx_div_eq_one_iff_of_small_ball`,
  `Papers.arxiv_2306_14555.exists_uniformCircle_unique_identification`,
  `Papers.arxiv_2306_14555.farField_unique_peak_of_large_uniformCircle`,
  `Papers.arxiv_2306_14555.norm_besselJ_add_besselErrorRx_div_eight_eq_one_iff`,
  `Papers.arxiv_2306_14555.farField_unique_peak_of_eight_gon`,
  `Papers.arxiv_2306_14555.exists_large_radius_born_musicIndicator_of_eight_gon`: unique
  identification (`Corollary`).

## Source correspondence

* `MUSIC_Switching.tex`:
  Remark `\label{Remark3}` (`lines 488–494`) and Corollary `Unique Identification`
  (`lines 498–501`).

## Formalization Notes

* Remark `Remark3` (`lines 490–492`) infers from `lim_{ω → +∞} J_p(k |r - r_★|) = 0` that the full
  infinite series `E_RX` and `E_TX` vanish as `ω → +∞`; while termwise and finite-truncation
  convergence hold (proved here), the infinite-sum limit interchange fails for finite arrays
  (proved in `Errata.lean`). Similarly, uniform even circularity alone (`N = 4`) permits off-center
  far-field grating peaks at `r_★ + (2π/k, 0)`, whereas `N = 8` (`A_★`, `B_★`) achieves global
  uniqueness.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2306_14555

/-! ### High-frequency termwise decay (`Remark3`, line 490) -/

/-- For every integer order `p : ℤ`, `Real.besselJ (p : ℝ) x → 0` as `x → +∞`. -/
theorem tendsto_besselJ_int_atTop (p : ℤ) :
    Tendsto (fun x : ℝ ↦ Real.besselJ (p : ℝ) x) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (p : ℝ)
  have hpow : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  rw [mul_zero] at hpow
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact hbd x hx

/-- For a lossless physical medium and `r ≠ r_★`, every individual Bessel mode
`J_p(k(ω) ‖r - r_★‖)` tends to `0` as angular frequency `ω → +∞`. -/
theorem tendsto_besselJ_highFreq (p : ℤ) {bg : BackgroundMedium} (hbg : bg.IsPhysical)
    (hloss : bg.IsLossless) {r rStar : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ rStar) :
    Tendsto
      (fun ω : ℝ ↦
        Complex.besselJ (p : ℂ)
          (BackgroundMedium.wavenumber ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩ *
            (‖r - rStar‖ : ℂ)))
      atTop (𝓝 0) := by
  have hslope : 0 < Real.sqrt (bg.muBg * bg.epsBg) * ‖r - rStar‖ :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hbg.2.2.2 hbg.2.1))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlin : Tendsto (fun ω : ℝ ↦ ω * (Real.sqrt (bg.muBg * bg.epsBg) * ‖r - rStar‖))
      atTop atTop :=
    Tendsto.atTop_mul_const hslope tendsto_id
  have hreal : Tendsto (fun ω : ℝ ↦
      Real.besselJ (p : ℝ) (ω * Real.sqrt (bg.muBg * bg.epsBg) * ‖r - rStar‖)) atTop (𝓝 0) :=
    ((tendsto_besselJ_int_atTop p).comp hlin).congr fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [mul_assoc]
  have hcmplx :
      Tendsto
        (fun ω : ℝ ↦
          Complex.besselJ (p : ℂ)
            ((ω * Real.sqrt (bg.muBg * bg.epsBg) * ‖r - rStar‖ : ℝ) : ℂ))
        atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr
      (fun ω ↦ Real.ofReal_besselJ_intCast p
        (ω * Real.sqrt (bg.muBg * bg.epsBg) * ‖r - rStar‖))
    simpa only [Complex.ofReal_zero] using hc
  refine hcmplx.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  let bgω : BackgroundMedium := ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩
  have hbgω : bgω.IsPhysical :=
    ⟨div_pos hω (mul_pos two_pos Real.pi_pos), hbg.2.1, hbg.2.2.1, hbg.2.2.2⟩
  have hlossω : bgω.IsLossless := hloss
  have hk : bgω.wavenumber = (bgω.realWavenumber : ℂ) :=
    bgω.wavenumber_eq_realWavenumber hbgω hlossω
  have hre : bgω.realWavenumber = ω * Real.sqrt (bg.muBg * bg.epsBg) := by
    rw [BackgroundMedium.realWavenumber_def, BackgroundMedium.angularFreq_def]
    dsimp only [bgω]
    field_simp [Real.pi_ne_zero]
  rw [show BackgroundMedium.wavenumber ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩ =
      bgω.wavenumber from rfl, hk, hre]
  push_cast
  rfl

/-- Any finite-order truncation (`|p| ≤ P`) of `besselErrorRx` converges to `0` as `ω → +∞`. -/
theorem tendsto_besselErrorRx_trunc_highFreq {N : ℕ} (P : ℕ) {bg : BackgroundMedium}
    (hbg : bg.IsPhysical) (hloss : bg.IsLossless) (θ : Fin N → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ rStar) (φ : ℝ) :
    Tendsto
      (fun ω : ℝ ↦
        ∑ n : Fin N, ∑ p ∈ Finset.Icc (-(P : ℤ)) P,
          if p = 0 then (0 : ℂ) else
            I ^ p *
              Complex.besselJ (p : ℂ)
                (BackgroundMedium.wavenumber
                    ⟨ω / (2 * Real.pi), bg.epsBg, bg.sigmaBg, bg.muBg⟩ *
                  (‖r - rStar‖ : ℂ)) *
              Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  have hzero : (0 : ℂ) = ∑ _ : Fin N, ∑ _ ∈ Finset.Icc (-(P : ℤ)) P, (0 : ℂ) := by simp
  conv_rhs => rw [hzero]
  refine tendsto_finsetSum Finset.univ fun n _ ↦
    tendsto_finsetSum (Finset.Icc (-(P : ℤ)) P) fun p _ ↦ ?_
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    exact tendsto_const_nhds (x := (0 : ℂ))
  · simp only [hp, ↓reduceIte]
    have ht := ((tendsto_const_nhds (x := I ^ p)).mul
      (tendsto_besselJ_highFreq p hbg hloss hne)).mul_const
      (Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)))
    simpa only [mul_zero, zero_mul] using ht

/-! ### Series factorization (`Remark3`, line 492) and antipodal-pair cancellation -/

/-- Series factorization for `besselErrorRx`:
`E_RX = ∑'_{p ≠ 0} i^p J_p(k ρ) ∑_n exp(i p (θ_n - φ))`. -/
theorem besselErrorRx_eq_tsum_sum {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ρ φ : ℝ) :
    besselErrorRx k θ ρ φ =
      ∑' p : ℤ,
        if p = 0 then 0
        else
          I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
            ∑ n : Fin N, Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)) := by
  rw [besselErrorRx_def, ← Summable.tsum_finsetSum (s := Finset.univ)
    fun n _ ↦ summable_jacobiAnger_cos_ne_zero (k * (ρ : ℂ)) (θ n - φ)]
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  · simp
  · rw [Finset.mul_sum]

/-- Series factorization for `besselErrorTx`:
`E_TX = ∑'_{q ≠ 0} i^q J_q(k ρ) ∑_m exp(i q (ϑ_m - φ))`. -/
theorem besselErrorTx_eq_tsum_sum {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) :
    besselErrorTx k ϑ ρ φ =
      ∑' q : ℤ,
        if q = 0 then 0
        else
          I ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
            ∑ m : Fin M, Complex.exp (I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ)) := by
  simpa only [besselErrorTx_def, besselErrorRx_def] using
    besselErrorRx_eq_tsum_sum k ϑ ρ φ

/-- Antipodal-pair cancellation: if `2 * L` antenna angles come in antipodal pairs
`θ (L + j) = θ j + π`, then the exponential sum vanishes for every odd harmonic `p`. -/
theorem sum_exp_antipodal_eq_zero_of_odd {L : ℕ} (θ : Fin (2 * L) → ℝ)
    (hanti : ∀ j : Fin L, θ ⟨L + j.1, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    {p : ℤ} (hp : Odd p) (φ : ℝ) :
    ∑ n : Fin (2 * L), Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)) = 0 := by
  let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
    { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨L + j.1, by omega⟩)
      invFun := fun n ↦
        if h : n.1 < L then Sum.inl ⟨n.1, h⟩ else Sum.inr ⟨n.1 - L, by omega⟩
      left_inv := by
        rintro (j | j)
        · simp [j.2]
        · have hnot : ¬ (L + j.1 < L) := by omega
          simp [hnot]
      right_inv := fun n ↦ by
        by_cases h : n.1 < L
        · simp [h]
        · dsimp
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hpi : Complex.exp (I * (p : ℂ) * (Real.pi : ℂ)) = -1 := by
    obtain ⟨m, rfl⟩ := hp
    have harg : I * (((2 * m + 1 : ℤ) : ℂ)) * (Real.pi : ℂ) =
        (Real.pi : ℂ) * I + m * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc ∑ j : Fin L,
          Complex.exp (I * (p : ℂ) * ((θ ⟨j.1, by omega⟩ - φ : ℝ) : ℂ)) +
        ∑ j : Fin L,
          Complex.exp (I * (p : ℂ) * ((θ ⟨L + j.1, by omega⟩ - φ : ℝ) : ℂ))
      = ∑ j : Fin L,
          (Complex.exp (I * (p : ℂ) * ((θ ⟨j.1, by omega⟩ - φ : ℝ) : ℂ)) +
            Complex.exp (I * (p : ℂ) * ((θ ⟨j.1, by omega⟩ + Real.pi - φ : ℝ) : ℂ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hanti j]
    _ = ∑ _ : Fin L, (0 : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hadd :
              I * (p : ℂ) * ((θ ⟨j.1, by omega⟩ + Real.pi - φ : ℝ) : ℂ) =
                I * (p : ℂ) * ((θ ⟨j.1, by omega⟩ - φ : ℝ) : ℂ) +
                  I * (p : ℂ) * (Real.pi : ℂ) := by
            push_cast; ring
          rw [hadd, Complex.exp_add, hpi]
          ring
    _ = 0 := Finset.sum_const_zero

/-- For any antipodally paired receiver array, all odd-order Bessel terms vanish in `E_RX`. -/
theorem besselErrorRx_antipodal_eq_tsum_even {L : ℕ} (k : ℂ) (θ : Fin (2 * L) → ℝ)
    (hanti : ∀ j : Fin L, θ ⟨L + j.1, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi) (ρ φ : ℝ) :
    besselErrorRx k θ ρ φ =
      ∑' p : ℤ,
        if p = 0 ∨ Odd p then 0
        else
          I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
            ∑ n : Fin (2 * L), Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)) := by
  rw [besselErrorRx_eq_tsum_sum]
  refine tsum_congr fun p ↦ ?_
  by_cases hp0 : p = 0
  · simp [hp0]
  · by_cases hodd : Odd p
    · rw [ite_eq_left (Or.inr hodd), ite_eq_right hp0,
        sum_exp_antipodal_eq_zero_of_odd θ hanti hodd φ, mul_zero]
    · simp [hp0, hodd]

/-! ### Uniform circular arrays: discrete orthogonality and continuum limit (`Remark3`) -/

/-- Uniformly spaced circular array angles `θ_0 + s * (2π n / N)` for `n : Fin N`. -/
def uniformCircleAngles (N : ℕ) (θ₀ s : ℝ) (n : Fin N) : ℝ :=
  θ₀ + s * (2 * Real.pi * (n : ℝ) / N)

theorem uniformCircleAngles_def (N : ℕ) (θ₀ s : ℝ) (n : Fin N) :
    uniformCircleAngles N θ₀ s n = θ₀ + s * (2 * Real.pi * (n : ℝ) / N) := rfl

private lemma exp_two_pi_I_mul_div_eq_one_iff (N : ℕ) (hN : 0 < N) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℤ) :
    Complex.exp (I * (p : ℂ) * (s : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ))) = 1 ↔ (N : ℤ) ∣ p := by
  rw [Complex.exp_eq_one_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨k, hk⟩
    have hq : (p : ℂ) * (s : ℂ) / (N : ℂ) = (k : ℂ) := by
      have hmul :
          (2 * (Real.pi : ℂ) * I) * ((p : ℂ) * (s : ℂ) / (N : ℂ)) =
            (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by
        calc (2 * (Real.pi : ℂ) * I) * ((p : ℂ) * (s : ℂ) / (N : ℂ))
            = I * (p : ℂ) * (s : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) hmul
    rcases hs with rfl | rfl
    · have hc : (p : ℂ) = (k : ℂ) * (N : ℂ) := by
        have hq' := hq
        simp only [Complex.ofReal_one, mul_one] at hq'
        exact (div_eq_iff hNc).mp hq'
      have hpk : p = k * (N : ℤ) := by exact_mod_cast hc
      exact ⟨k, by linarith⟩
    · have hc : (p : ℂ) = -(k : ℂ) * (N : ℂ) := by
        have hq' := hq
        simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_div] at hq'
        rw [neg_eq_iff_eq_neg] at hq'
        exact (div_eq_iff hNc).mp hq'
      have hpk : p = -k * (N : ℤ) := by exact_mod_cast hc
      exact ⟨-k, by linarith⟩
  · rintro ⟨k, rfl⟩
    rcases hs with rfl | rfl
    · refine ⟨k, ?_⟩
      push_cast; field_simp [hNc]
    · refine ⟨-k, ?_⟩
      push_cast; field_simp [hNc]

/-- Discrete orthogonality of roots of unity on `uniformCircleAngles`:
the sum over `n : Fin N` equals `N * exp(i p (θ₀ - φ))` when `N ∣ p`, and `0` otherwise. -/
theorem sum_exp_uniformCircle_eq {N : ℕ} (hN : 0 < N) (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℤ) (φ : ℝ) :
    ∑ n : Fin N, Complex.exp (I * (p : ℂ) * ((uniformCircleAngles N θ₀ s n - φ : ℝ) : ℂ)) =
      if (N : ℤ) ∣ p then (N : ℂ) * Complex.exp (I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ)) else 0 := by
  let ζ : ℂ := Complex.exp (I * (p : ℂ) * (s : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)))
  have hpow : ∀ n : Fin N,
      Complex.exp (I * (p : ℂ) * ((uniformCircleAngles N θ₀ s n - φ : ℝ) : ℂ)) =
        Complex.exp (I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ)) * ζ ^ (n : ℕ) := by
    intro n
    have harg :
        I * (p : ℂ) * ((uniformCircleAngles N θ₀ s n - φ : ℝ) : ℂ) =
          I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ) +
            (n : ℕ) * (I * (p : ℂ) * (s : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ))) := by
      rw [uniformCircleAngles_def]
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul]
  simp_rw [hpow, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m)]
  by_cases hdiv : (N : ℤ) ∣ p
  · have hζ : ζ = 1 := (exp_two_pi_I_mul_div_eq_one_iff N hN hs p).mpr hdiv
    simp [hdiv, hζ, mul_comm]
  · have hζ_ne : ζ ≠ 1 := mt (exp_two_pi_I_mul_div_eq_one_iff N hN hs p).mp hdiv
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rcases hs with rfl | rfl
      · have harg :
            (N : ℕ) * (I * (p : ℂ) * (1 : ℝ) * (2 * (Real.pi : ℂ) / (N : ℂ))) =
              (p : ℂ) * (2 * Real.pi * I) := by
          push_cast; field_simp [hNc]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      · have harg :
            (N : ℕ) * (I * (p : ℂ) * (-1 : ℝ) * (2 * (Real.pi : ℂ) / (N : ℂ))) =
              ((-p : ℤ) : ℂ) * (2 * Real.pi * I) := by
          push_cast; field_simp [hNc]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    have hsum0 : ∑ i ∈ Finset.range N, ζ ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    simp [hdiv, hsum0]

/-- Harmonic cancellation on a uniform circular array `uniformCircleAngles N θ₀ s`:
every harmonic `p` not divisible by `N` vanishes identically from `besselErrorRx`. -/
theorem besselErrorRx_uniformCircle_eq_tsum {N : ℕ} (hN : 0 < N) (k : ℂ) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (ρ φ : ℝ) :
    besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ =
      ∑' p : ℤ,
        if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then 0
        else
          (N : ℂ) * I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ)) := by
  rw [besselErrorRx_eq_tsum_sum]
  refine tsum_congr fun p ↦ ?_
  rw [sum_exp_uniformCircle_eq hN θ₀ hs p φ]
  by_cases hp0 : p = 0
  · simp [hp0]
  · by_cases hdiv : (N : ℤ) ∣ p
    · simp only [hp0, hdiv, not_true_eq_false, or_self, ↓reduceIte]
      ring
    · simp [hp0, hdiv]

/-- Harmonic cancellation on the transmitter side: on a uniform circular array
`uniformCircleAngles M ϑ₀ s`, every harmonic `q` not divisible by `M` vanishes from `besselErrorTx`.
-/
theorem besselErrorTx_uniformCircle_eq_tsum {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (ρ φ : ℝ) :
    besselErrorTx k (uniformCircleAngles M ϑ₀ s) ρ φ =
      ∑' q : ℤ,
        if q = 0 ∨ ¬ ((M : ℤ) ∣ q) then 0
        else
          (M : ℂ) * I ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (I * (q : ℂ) * ((ϑ₀ - φ : ℝ) : ℂ)) := by
  simpa only [besselErrorTx_def, besselErrorRx_def] using
    besselErrorRx_uniformCircle_eq_tsum hM k ϑ₀ hs ρ φ

private lemma norm_besselJ_natCast_le_exp (m : ℕ) (z : ℂ) :
    ‖Complex.besselJ (m : ℂ) z‖ ≤ Real.exp ((‖z‖ / 2) ^ 2) * ((‖z‖ / 2) ^ m / m.factorial) := by
  set C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
  have hterm_le (j : ℕ) :
      ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
    have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
    calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
        ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
      _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
  have hsum_dom :
      HasSum
        (fun j : ℕ ↦ (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
        (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
    have hexp : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
      simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
    exact hexp.mul_right _
  have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [← (Complex.hasSum_besselJ_natCast m z).tsum_eq]
  exact (norm_tsum_le_tsum_norm hsub_sum).trans
    ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)

private lemma norm_besselJ_intCast_le_exp (p : ℤ) (z : ℂ) :
    ‖Complex.besselJ (p : ℂ) z‖ ≤
      Real.exp ((‖z‖ / 2) ^ 2) * ((‖z‖ / 2) ^ p.natAbs / p.natAbs.factorial) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · simpa using norm_besselJ_natCast_le_exp m z
  · rw [Int.cast_neg, Complex.besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact norm_besselJ_natCast_le_exp m z

private lemma tsum_int_dvd_filter_le {N : ℕ} {g : ℕ → ℝ}
    (hg_nn : ∀ m : ℕ, 0 ≤ g m) (hg : Summable g) :
    (∑' p : ℤ, if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then (0 : ℝ) else g p.natAbs) ≤
      2 * ∑' m : ℕ, g (m + N) := by
  let F : ℤ → ℝ := fun p ↦ if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then 0 else g p.natAbs
  let G : ℕ → ℝ := fun m ↦ if (m : ℤ) = 0 ∨ ¬ ((N : ℤ) ∣ (m : ℤ)) then 0 else g m
  have hG : Summable G := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ by dsimp only [G]; split_ifs <;> [exact le_rfl; exact hg_nn m])
      (fun m ↦ by dsimp only [G]; split_ifs <;> [exact hg_nn m; exact le_rfl]) hg
  have hF : Summable F := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hG.congr fun m ↦ by simp [F, G, Int.natAbs_natCast], ?_⟩
    exact hG.congr fun m ↦ by simp [F, G, Int.natAbs_neg, Int.natAbs_natCast]
  have h1 : Summable fun m : ℕ ↦ F m := hF.comp_injective Nat.cast_injective
  have h2 : Summable fun m : ℕ ↦ F (-(m + 1 : ℕ)) :=
    hF.comp_injective fun a b h ↦ by omega
  have hsplit : ∑' p : ℤ, F p = (∑' m : ℕ, F m) + ∑' m : ℕ, F (-(m + 1 : ℕ)) :=
    tsum_of_nat_of_neg_add_one (f := F) h1 h2
  have hpos : (∑' m : ℕ, F m) = ∑' m : ℕ, G m :=
    tsum_congr fun m ↦ by simp [F, G, Int.natAbs_natCast]
  have hneg : (∑' m : ℕ, F (-(m + 1 : ℕ))) = ∑' m : ℕ, G m := by
    have hdrop0 := hG.tsum_eq_zero_add
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, zero_add] at hdrop0
    rw [hdrop0]
    refine tsum_congr fun m ↦ ?_
    have hcast : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    have hne1 : (-((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have hne2 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hdvd : ((N : ℤ) ∣ -((m + 1 : ℕ) : ℤ)) ↔ ((N : ℤ) ∣ ((m + 1 : ℕ) : ℤ)) := Int.dvd_neg
    dsimp only [F, G]
    simp only [hcast, hdvd, hne1, hne2, false_or]
  have hle_tail : (∑' m : ℕ, G m) ≤ ∑' m : ℕ, g (m + N) := by
    have hshift_sum : Summable fun m : ℕ ↦ g (m + N) := (summable_nat_add_iff N).mpr hg
    have hshift_filt : Summable fun m : ℕ ↦ G (m + N) := (summable_nat_add_iff N).mpr hG
    have hdrop : (∑' m : ℕ, G m) = ∑' m : ℕ, G (m + N) := by
      rw [← hG.sum_add_tsum_nat_add N]
      have hpref : ∑ m ∈ Finset.range N, G m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp [G]
        · have hndiv : ¬ ((N : ℤ) ∣ (m : ℤ)) := fun h ↦ by
            have := Int.le_of_dvd (Int.natCast_pos.mpr hmpos) h
            omega
          simp [G, hmpos.ne', hndiv]
      rw [hpref, zero_add]
    rw [hdrop]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hshift_filt hshift_sum
    dsimp only [G]
    split_ifs
    · exact hg_nn (m + N)
    · exact le_rfl
  change ∑' p : ℤ, F p ≤ 2 * ∑' m : ℕ, g (m + N)
  rw [hsplit, hpos, hneg, ← two_mul]
  exact mul_le_mul_of_nonneg_left hle_tail zero_le_two

/-- Uniform `B`-ball tail bound for `besselErrorRx / N` on a uniform circular array:
for `‖k‖ * |ρ| ≤ B`, `‖E_RX / N‖ ≤ 2 * exp((B / 2)²) * ∑'_{m ≥ N} (B / 2)^m / m!`. -/
theorem norm_besselErrorRx_div_uniformCircle_le {N : ℕ} (hN : 0 < N) (k : ℂ) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {ρ B : ℝ} (hB : ‖k * (ρ : ℂ)‖ ≤ B) (φ : ℝ) :
    ‖besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ ≤
      2 * Real.exp ((B / 2) ^ 2) *
        ∑' m : ℕ, (B / 2) ^ (m + N) / ((m + N).factorial : ℝ) := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans hB
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let f : ℤ → ℂ := fun p ↦
    if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then 0
    else I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
      Complex.exp (I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ))
  have hf_norm (p : ℤ) :
      ‖f p‖ ≤
        if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then 0
        else Real.exp ((B / 2) ^ 2) * ((B / 2) ^ p.natAbs / p.natAbs.factorial) := by
    dsimp only [f]
    split_ifs with hp
    · simp
    · rw [norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
        show I * (p : ℂ) * ((θ₀ - φ : ℝ) : ℂ) = ((p * (θ₀ - φ) : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_besselJ_intCast_le_exp p (k * (ρ : ℂ))).trans ?_
      have hre : Real.exp ((‖k * (ρ : ℂ)‖ / 2) ^ 2) ≤ Real.exp ((B / 2) ^ 2) :=
        Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have hpow : (‖k * (ρ : ℂ)‖ / 2) ^ p.natAbs ≤ (B / 2) ^ p.natAbs :=
        pow_le_pow_left₀ (by positivity) (by linarith) p.natAbs
      gcongr
  let g : ℕ → ℝ := fun m ↦ Real.exp ((B / 2) ^ 2) * ((B / 2) ^ m / m.factorial)
  have hg_sum : Summable g := (Real.summable_pow_div_factorial (B / 2)).mul_left _
  have hdom_sum : Summable fun p : ℤ ↦
      if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then (0 : ℝ) else g p.natAbs := by
    have hnat : Summable fun m : ℕ ↦
        if (m : ℤ) = 0 ∨ ¬ ((N : ℤ) ∣ (m : ℤ)) then (0 : ℝ) else g m := by
      refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_) hg_sum
      split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (by positivity); exact le_rfl]
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨by simpa using hnat, ?_⟩
    refine hnat.congr fun m ↦ ?_
    simp [Int.natAbs_natCast]
  have hf_sum : Summable (fun p : ℤ ↦ ‖f p‖) :=
    hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_norm
  have hdiv_eq :
      besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ) = ∑' p : ℤ, f p := by
    rw [besselErrorRx_uniformCircle_eq_tsum hN k θ₀ hs ρ φ, div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [f]
    split_ifs with hp
    · simp
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hNc, one_mul]
  rw [hdiv_eq]
  have hle1 : ‖∑' p : ℤ, f p‖ ≤ ∑' p : ℤ, ‖f p‖ := norm_tsum_le_tsum_norm hf_sum
  have hle2 : (∑' p : ℤ, ‖f p‖) ≤
      ∑' p : ℤ, (if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then (0 : ℝ) else g p.natAbs) :=
    Summable.tsum_le_tsum hf_norm hf_sum hdom_sum
  have hsplit_int :
      (∑' p : ℤ, (if p = 0 ∨ ¬ ((N : ℤ) ∣ p) then (0 : ℝ) else g p.natAbs)) ≤
        2 * ∑' m : ℕ, g (m + N) :=
    tsum_int_dvd_filter_le (fun m ↦ mul_nonneg (Real.exp_pos _).le (by positivity)) hg_sum
  have htsum_pull :
      2 * ∑' m : ℕ, g (m + N) =
        2 * Real.exp ((B / 2) ^ 2) * ∑' m : ℕ, (B / 2) ^ (m + N) / ((m + N).factorial : ℝ) := by
    simp only [g, tsum_mul_left]
    ring
  exact hle1.trans (hle2.trans (hsplit_int.trans_eq htsum_pull))

/-- Uniform continuum limit: for any fixed bound `B ≥ 0`, `‖E_RX / N‖ → 0`
uniformly on `‖k * ρ‖ ≤ B` as `N → ∞`. -/
theorem tendsto_besselErrorRx_div_uniformCircle_uniform {B : ℝ} (hB : 0 ≤ B) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∀ ε > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (k : ℂ) (ρ φ : ℝ), ‖k * (ρ : ℂ)‖ ≤ B →
        ‖besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ < ε := by
  intro ε hε
  let C : ℝ := 2 * Real.exp ((B / 2) ^ 2)
  have hC : 0 < C := by positivity
  let tail : ℕ → ℝ := fun N ↦ ∑' m : ℕ, (B / 2) ^ (m + N) / ((m + N).factorial : ℝ)
  have hsum : Summable fun m : ℕ ↦ (B / 2) ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial (B / 2)
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have ht := hsum.hasSum.tendsto_sum_nat
    have hsub :
        (fun N : ℕ ↦ (∑' m : ℕ, (B / 2) ^ m / (m.factorial : ℝ)) -
          ∑ m ∈ Finset.range N, (B / 2) ^ m / (m.factorial : ℝ)) = tail := by
      ext N
      rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [← hsub]
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, (B / 2) ^ m / (m.factorial : ℝ))).sub ht
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / C) (div_pos hε hC)
  refine ⟨max N₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun N hN k ρ φ hbd ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le one_pos ((le_max_right N₀ 1).trans hN)
  have hN_ge : N₀ ≤ N := (le_max_left N₀ 1).trans hN
  have htail_lt : tail N < ε / C := by
    have hd := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd
    exact hd
  calc ‖besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖
      ≤ C * tail N := norm_besselErrorRx_div_uniformCircle_le hNpos k θ₀ hs hbd φ
    _ < C * (ε / C) := mul_lt_mul_of_pos_left htail_lt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Pointwise limit `E_RX / N → 0` as `N → ∞` on uniform circular arrays. -/
theorem tendsto_besselErrorRx_div_uniformCircle_atTop (k : ℂ) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (ρ φ : ℝ) :
    Tendsto (fun N : ℕ ↦ besselErrorRx k (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, _, hbd⟩ :=
    tendsto_besselErrorRx_div_uniformCircle_uniform (norm_nonneg (k * (ρ : ℂ))) θ₀ hs ε hε
  exact ⟨N₀, fun N hN ↦ by simpa using hbd N hN k ρ φ le_rfl⟩

/-! ### Unique identification (`Corollary`, lines 498–501) -/

/-- For every nonzero real `x ≠ 0`, `|Real.besselJ 0 x| < 1` strictly. -/
theorem abs_besselJ_zero_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    |Real.besselJ 0 x| < 1 := by
  have hle : |Real.besselJ 0 x| ≤ 1 := by
    simpa only [Int.cast_zero] using Real.abs_besselJ_int_le_one 0 x
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsq : Real.besselJ 0 x ^ 2 = 1 := by
    rw [← sq_abs, heq, one_pow]
  have hs := Real.hasSum_besselJ_sq x
  have hsum3 :
      ∑ n ∈ ({0, 1, 2} : Finset ℤ), Real.besselJ n x ^ 2 ≤
        ∑' n : ℤ, Real.besselJ n x ^ 2 :=
    hs.summable.sum_le_tsum {0, 1, 2} fun n _ ↦ sq_nonneg _
  rw [hs.tsum_eq] at hsum3
  have h012 : Real.besselJ (0 : ℝ) x ^ 2 + Real.besselJ (1 : ℝ) x ^ 2 +
      Real.besselJ (2 : ℝ) x ^ 2 ≤ 1 := by
    simpa [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, add_assoc] using hsum3
  have hj1 : Real.besselJ 1 x = 0 := by
    nlinarith [sq_nonneg (Real.besselJ 1 x), sq_nonneg (Real.besselJ 2 x)]
  have hj2 : Real.besselJ 2 x = 0 := by
    nlinarith [sq_nonneg (Real.besselJ 1 x), sq_nonneg (Real.besselJ 2 x)]
  have hrec := Real.two_mul_self_mul_besselJ 1 x
  norm_num at hrec
  simp only [hj1, hj2, mul_zero, add_zero] at hrec
  have hj0 : Real.besselJ 0 x = 0 := (mul_eq_zero.mp hrec.symm).resolve_left hx
  rw [hj0, zero_pow two_ne_zero] at hsq
  norm_num at hsq

/-- For nonzero real `k ≠ 0`, `‖J_0(k ‖r - r_★‖)‖ = 1` iff `r = r_★` (unique peak of the
ideal continuum switching-device imaging profile). -/
theorem norm_besselJ_zero_eq_one_iff {k : ℝ} (hk : k ≠ 0)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ = 1 ↔ r = rStar := by
  have heq :
      ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ =
        |Real.besselJ 0 (k * ‖r - rStar‖)| := by
    rw [show (k : ℂ) * (‖r - rStar‖ : ℂ) = ((k * ‖r - rStar‖ : ℝ) : ℂ) by push_cast; rfl,
      show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm, ← Real.ofReal_besselJ_intCast,
      Complex.norm_real, Real.norm_eq_abs, Int.cast_zero]
  rw [heq]
  constructor
  · intro h1
    by_contra hne
    have hkx : k * ‖r - rStar‖ ≠ 0 := mul_ne_zero hk (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    linarith [abs_besselJ_zero_lt_one_of_ne_zero hkx]
  · rintro rfl
    simp

/-- For nonzero real `k ≠ 0`, `‖J_0(k ‖r - r_★‖)‖ < 1` iff `r ≠ r_★`. -/
theorem norm_besselJ_zero_lt_one_iff {k : ℝ} (hk : k ≠ 0)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ < 1 ↔ r ≠ rStar := by
  have hle : ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ ≤ 1 := by
    rw [show (k : ℂ) * (‖r - rStar‖ : ℂ) = ((k * ‖r - rStar‖ : ℝ) : ℂ) by push_cast; rfl,
      show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm, ← Real.ofReal_besselJ_intCast,
      Complex.norm_real, Real.norm_eq_abs, Int.cast_zero]
    simpa only [Int.cast_zero] using Real.abs_besselJ_int_le_one 0 (k * ‖r - rStar‖)
  rw [lt_iff_le_and_ne, ne_eq, norm_besselJ_zero_eq_one_iff hk]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hle, h⟩⟩

/-- Continuum limit: for `k ≠ 0` and `r ≠ r_★` (`r - r_★ = ρ θ_φ`), `imagingFuncRx` on uniform
circular arrays converges to the ideal radial Bessel profile `(1 - |J_0(k ρ)|²)^{-1/2}` as `N → ∞`.
-/
theorem tendsto_imagingFuncRx_uniformCircle_atTop {k : ℝ} (hk : k ≠ 0) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {r rStar : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ rStar)
    {ρ φ : ℝ} (hpolar : r - rStar = ρ • unitCircleVec φ) :
    Tendsto (fun N : ℕ ↦ imagingFuncRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ) atTop
      (𝓝 ((Real.sqrt (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ ^ 2))⁻¹)) := by
  have hρ_abs : |ρ| = ‖r - rStar‖ := by
    have hnorm := congrArg norm hpolar
    rw [norm_smul, Real.norm_eq_abs, norm_unitCircleVec, mul_one] at hnorm
    exact hnorm.symm
  have hJ_lt : ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ < 1 := by
    have hJ := (norm_besselJ_zero_lt_one_iff hk r rStar).mpr hne
    have hpos :
        ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ =
          ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ := by
      rcases abs_choice ρ with h1 | h1
      · rw [← hρ_abs, h1]
      · rw [← hρ_abs, h1, Complex.ofReal_neg, mul_neg,
          show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
          Complex.besselJ_int_neg (0 : ℤ), zpow_zero, one_mul]
    rw [hpos]
    exact hJ
  have hrad_pos : 0 < 1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ ^ 2 := by
    have hnn := norm_nonneg (Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)))
    nlinarith
  have herr := tendsto_besselErrorRx_div_uniformCircle_atTop (k : ℂ) θ₀ hs ρ φ
  have hsum : Tendsto (fun N : ℕ ↦
      Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
        besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ))
      atTop (𝓝 (Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  have hsq : Tendsto (fun N : ℕ ↦
      1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
        besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ ^ 2)
      atTop (𝓝 (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ ^ 2)) :=
    tendsto_const_nhds.sub ((continuous_norm.continuousAt.tendsto.comp hsum).pow 2)
  have hrt : Tendsto (fun N : ℕ ↦
      Real.sqrt (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
        besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ ^ 2))
      atTop (𝓝 (Real.sqrt (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ ^ 2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
  have hinv := hrt.inv₀ (Real.sqrt_pos.mpr hrad_pos).ne'
  simpa only [imagingFuncRx_def] using hinv

/-- Strict convexity on the complex unit circle: an average of unit-modulus numbers has modulus
`1` iff all summands are equal. -/
theorem norm_average_unit_eq_one_iff {N : ℕ} (hN : 0 < N) {z : Fin N → ℂ}
    (hz : ∀ n : Fin N, ‖z n‖ = 1) :
    ‖(N : ℂ)⁻¹ * ∑ n : Fin N, z n‖ = 1 ↔ ∀ n n' : Fin N, z n = z n' := by
  constructor
  · intro hw_norm
    let w : ℂ := (N : ℂ)⁻¹ * ∑ n : Fin N, z n
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    let u : ℂ := w⁻¹
    have hu_norm : ‖u‖ = 1 := by dsimp only [u, w]; rw [norm_inv, hw_norm, inv_one]
    have huw : u * w = 1 := inv_mul_cancel₀ hw_ne
    have hsum_re : ∑ n : Fin N, (u * z n).re = (N : ℝ) := by
      have h1 : (N : ℝ) * (u * w).re = (N : ℝ) := by rw [huw, Complex.one_re, mul_one]
      have h2 : (N : ℝ) * (u * w).re = ∑ n : Fin N, (u * z n).re := by
        have hmul : (N : ℂ) * (u * w) = ∑ n : Fin N, u * z n := by
          simp only [w]
          rw [← Finset.mul_sum]
          have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hNc]
        have hre := congrArg Complex.re hmul
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hre
        exact hre
      linarith
    have hle_one : ∀ n : Fin N, (u * z n).re ≤ 1 := fun n ↦
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hu_norm, hz n, mul_one])
    have hsum_diff : ∑ n : Fin N, (1 - (u * z n).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_re, sub_self]
    have heach_re : ∀ n : Fin N, (u * z n).re = 1 := by
      intro n
      have hnonneg : ∀ m ∈ Finset.univ, 0 ≤ 1 - (u * z m).re := fun m _ ↦ sub_nonneg.mpr (hle_one m)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_diff n (Finset.mem_univ n)
      linarith
    have heach_eq : ∀ n : Fin N, u * z n = 1 := fun n ↦ by
      have hnorm_sq : (u * z n).re ^ 2 + (u * z n).im ^ 2 = 1 := by
        have hsq := Complex.normSq_eq_norm_sq (u * z n)
        rw [Complex.normSq_apply, norm_mul, hu_norm, hz n, mul_one, one_pow] at hsq
        linarith
      rw [heach_re n, one_pow] at hnorm_sq
      have him : (u * z n).im = 0 := by nlinarith [sq_nonneg (u * z n).im]
      exact Complex.ext (heach_re n) him
    intro n n'
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    exact mul_left_cancel₀ hu_ne ((heach_eq n).trans (heach_eq n').symm)
  · intro heq
    let n₀ : Fin N := ⟨0, hN⟩
    have hsum : ∑ n : Fin N, z n = (N : ℂ) * z n₀ := by
      calc ∑ n : Fin N, z n = ∑ _ : Fin N, z n₀ := Finset.sum_congr rfl fun n _ ↦ heq n n₀
        _ = (N : ℂ) * z n₀ := by simp
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul, hz n₀]

/-- Equal exponentials `exp(i k ⟨θ_n, d⟩)` with `|k| ‖d‖ < π` imply `⟨θ_n - θ_m, d⟩ = 0`. -/
private lemma inner_sub_eq_zero_of_exp_eq_of_small {k : ℝ} (hk : k ≠ 0)
    {u v d : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsmall : |k| * ‖d‖ < Real.pi)
    (hexp : Complex.exp (I * (k : ℂ) * ((⟪u, d⟫_ℝ : ℝ) : ℂ)) =
      Complex.exp (I * (k : ℂ) * ((⟪v, d⟫_ℝ : ℝ) : ℂ))) :
    ⟪u - v, d⟫_ℝ = 0 := by
  have hdiv : Complex.exp (I * (k : ℂ) * ((⟪u - v, d⟫_ℝ : ℝ) : ℂ)) = 1 := by
    have hsub :
        I * (k : ℂ) * ((⟪u - v, d⟫_ℝ : ℝ) : ℂ) =
          I * (k : ℂ) * ((⟪u, d⟫_ℝ : ℝ) : ℂ) - I * (k : ℂ) * ((⟪v, d⟫_ℝ : ℝ) : ℂ) := by
      rw [inner_sub_left]; push_cast; ring
    rw [hsub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at hdiv
  obtain ⟨m, hm⟩ := hdiv
  have him : k * ⟪u - v, d⟫_ℝ = m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [mul_assoc] using this
  have hbd : |k * ⟪u - v, d⟫_ℝ| < 2 * Real.pi := by
    rw [abs_mul]
    have hcs : |⟪u - v, d⟫_ℝ| ≤ 2 * ‖d‖ := by
      calc |⟪u - v, d⟫_ℝ| ≤ ‖u - v‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖u‖ + ‖v‖) * ‖d‖ := mul_le_mul_of_nonneg_right (norm_sub_le u v) (norm_nonneg d)
        _ = 2 * ‖d‖ := by rw [hu, hv]; ring
    calc |k| * |⟪u - v, d⟫_ℝ| ≤ |k| * (2 * ‖d‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg k)
      _ = 2 * (|k| * ‖d‖) := by ring
      _ < 2 * Real.pi := by linarith
  have hm0 : m = 0 := by
    rw [him, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hbd
    have hmlt : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    by_contra h
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
    linarith
  rw [hm0, Int.cast_zero, zero_mul] at him
  exact (mul_eq_zero.mp him).resolve_left hk

private lemma eq_zero_of_inner_sub_eq_zero_three_angles {θ₀ θ₁ θ₂ : ℝ}
    (hdet : Real.sin (θ₁ - θ₀) + Real.sin (θ₂ - θ₁) + Real.sin (θ₀ - θ₂) ≠ 0)
    {d : EuclideanSpace ℝ (Fin 2)}
    (h1 : ⟪unitCircleVec θ₁ - unitCircleVec θ₀, d⟫_ℝ = 0)
    (h2 : ⟪unitCircleVec θ₂ - unitCircleVec θ₀, d⟫_ℝ = 0) :
    d = 0 := by
  have hd0 :
      (Real.cos θ₁ - Real.cos θ₀) * d 0 + (Real.sin θ₁ - Real.sin θ₀) * d 1 = 0 := by
    have := h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at this
    simpa [unitCircleVec_apply_zero, unitCircleVec_apply_one, mul_comm] using this
  have hd1 :
      (Real.cos θ₂ - Real.cos θ₀) * d 0 + (Real.sin θ₂ - Real.sin θ₀) * d 1 = 0 := by
    have := h2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at this
    simpa [unitCircleVec_apply_zero, unitCircleVec_apply_one, mul_comm] using this
  have hdet_eq :
      (Real.cos θ₁ - Real.cos θ₀) * (Real.sin θ₂ - Real.sin θ₀) -
          (Real.sin θ₁ - Real.sin θ₀) * (Real.cos θ₂ - Real.cos θ₀) =
        Real.sin (θ₁ - θ₀) + Real.sin (θ₂ - θ₁) + Real.sin (θ₀ - θ₂) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hmul0 :
      ((Real.cos θ₁ - Real.cos θ₀) * (Real.sin θ₂ - Real.sin θ₀) -
        (Real.sin θ₁ - Real.sin θ₀) * (Real.cos θ₂ - Real.cos θ₀)) * d 0 = 0 := by
    linear_combination (Real.sin θ₂ - Real.sin θ₀) * hd0 - (Real.sin θ₁ - Real.sin θ₀) * hd1
  have hmul1 :
      ((Real.cos θ₁ - Real.cos θ₀) * (Real.sin θ₂ - Real.sin θ₀) -
        (Real.sin θ₁ - Real.sin θ₀) * (Real.cos θ₂ - Real.cos θ₀)) * d 1 = 0 := by
    linear_combination (Real.cos θ₁ - Real.cos θ₀) * hd1 - (Real.cos θ₂ - Real.cos θ₀) * hd0
  rw [hdet_eq] at hmul0 hmul1
  have hz0 : d 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hdet
  have hz1 : d 1 = 0 := (mul_eq_zero.mp hmul1).resolve_left hdet
  ext i
  fin_cases i <;> simp [hz0, hz1]

private lemma uniformCircleAngles_three_det_ne_zero {N : ℕ} (hN : 3 ≤ N) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    Real.sin (uniformCircleAngles N θ₀ s ⟨1, by omega⟩ -
        uniformCircleAngles N θ₀ s ⟨0, by omega⟩) +
      Real.sin (uniformCircleAngles N θ₀ s ⟨2, by omega⟩ -
        uniformCircleAngles N θ₀ s ⟨1, by omega⟩) +
      Real.sin (uniformCircleAngles N θ₀ s ⟨0, by omega⟩ -
        uniformCircleAngles N θ₀ s ⟨2, by omega⟩) ≠ 0 := by
  let δ : ℝ := s * (2 * Real.pi / N)
  have h10 : uniformCircleAngles N θ₀ s ⟨1, by omega⟩ -
      uniformCircleAngles N θ₀ s ⟨0, by omega⟩ = δ := by
    dsimp only [uniformCircleAngles, δ]; push_cast; ring
  have h21 : uniformCircleAngles N θ₀ s ⟨2, by omega⟩ -
      uniformCircleAngles N θ₀ s ⟨1, by omega⟩ = δ := by
    dsimp only [uniformCircleAngles, δ]; push_cast; ring
  have h02 : uniformCircleAngles N θ₀ s ⟨0, by omega⟩ -
      uniformCircleAngles N θ₀ s ⟨2, by omega⟩ = -(2 * δ) := by
    dsimp only [uniformCircleAngles, δ]; push_cast; ring
  rw [h10, h21, h02, Real.sin_neg, Real.sin_two_mul, ← sub_eq_add_neg]
  have hid : Real.sin δ + Real.sin δ - 2 * Real.sin δ * Real.cos δ =
      2 * Real.sin δ * (1 - Real.cos δ) := by ring
  rw [hid]
  have hNpos : (0 : ℝ) < N := by positivity
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h2piN_pos : 0 < 2 * Real.pi / N := div_pos (mul_pos two_pos Real.pi_pos) hNpos
  have h2piN_le : 2 * Real.pi / N ≤ 2 * Real.pi / 3 :=
    div_le_div_of_nonneg_left (mul_pos two_pos Real.pi_pos).le (by positivity) hN3
  have h2piN_lt_pi : 2 * Real.pi / N < Real.pi := by linarith [Real.pi_pos]
  have hsin_ne : Real.sin δ ≠ 0 := by
    rcases hs with rfl | rfl
    · have : δ = 2 * Real.pi / N := by simp [δ]
      rw [this]
      exact (Real.sin_pos_of_pos_of_lt_pi h2piN_pos h2piN_lt_pi).ne'
    · have : δ = -(2 * Real.pi / N) := by simp [δ]
      rw [this, Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h2piN_pos h2piN_lt_pi).ne'
  have hcos_ne : 1 - Real.cos δ ≠ 0 := by
    intro h0
    have hcos1 : Real.cos δ = 1 := by linarith
    have hsin0 : Real.sin δ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq δ]
    exact hsin_ne (sq_eq_zero_iff.mp hsin0)
  exact mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) hcos_ne

/-- **Small-ball unique identification**: for any array containing 3 non-collinear directions
`(θ_i, θ_j, θ_l)` and points satisfying `|k| ‖r - r_★‖ < π`, `‖J_0(k ρ) + E_RX / N‖ = 1` iff
`r = r_★`. -/
theorem norm_besselJ_add_besselErrorRx_div_eq_one_iff_of_small_ball {N : ℕ} (hN : 0 < N)
    {k : ℝ} (hk : k ≠ 0) (θ : Fin N → ℝ) (i j l : Fin N)
    (hdet : Real.sin (θ j - θ i) + Real.sin (θ l - θ j) + Real.sin (θ i - θ l) ≠ 0)
    {r rStar : EuclideanSpace ℝ (Fin 2)} (hsmall : |k| * ‖r - rStar‖ < Real.pi)
    {ρ φ : ℝ} (hpolar : r - rStar = ρ • unitCircleVec φ) :
    ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) + besselErrorRx (k : ℂ) θ ρ φ / (N : ℂ)‖ = 1 ↔
      r = rStar := by
  rw [besselJ_add_besselErrorRx_div hN (k : ℂ) θ hpolar]
  have hunit : ∀ n : Fin N,
      ‖Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
    intro n
    rw [show I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_average_unit_eq_one_iff hN hunit]
  constructor
  · intro heq
    have h1 := inner_sub_eq_zero_of_exp_eq_of_small hk (norm_unitCircleVec (θ j))
      (norm_unitCircleVec (θ i)) hsmall (heq j i)
    have h2 := inner_sub_eq_zero_of_exp_eq_of_small hk (norm_unitCircleVec (θ l))
      (norm_unitCircleVec (θ i)) hsmall (heq l i)
    exact sub_eq_zero.mp (eq_zero_of_inner_sub_eq_zero_three_angles hdet h1 h2)
  · rintro rfl n n'
    simp

/-- **Large-`N` uniform circular array unique identification**: for any `k ≠ 0`, ROI radius
`R_Ω ≥ 0`, and `r_★ ∈ closedBall 0 R_Ω`, there exists `N₀ ≥ 3` such that for all `N ≥ N₀`, the
far-field denominator on `uniformCircleAngles N θ₀ s` vanishes on `closedBall 0 R_Ω` iff
`r = r_★`. -/
theorem exists_uniformCircle_unique_identification {k : ℝ} (hk : k ≠ 0) {R_Ω : ℝ}
    (hR : 0 ≤ R_Ω) (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ rStar r : EuclideanSpace ℝ (Fin 2), rStar ∈ closedBall 0 R_Ω → r ∈ closedBall 0 R_Ω →
        ∀ {ρ φ : ℝ}, r - rStar = ρ • unitCircleVec φ →
          (‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
              besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ = 1 ↔
            r = rStar) := by
  let a : ℝ := Real.pi / (2 * |k|)
  let b : ℝ := 2 * R_Ω + a + 1
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have ha_pos : 0 < a := div_pos Real.pi_pos (by positivity)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ |Real.besselJ 0 (k * x)|) (Icc a b) := by
    have hb0 : Continuous (Real.besselJ (0 : ℝ)) := by
      simpa only [Int.cast_zero] using Real.continuous_besselJ_int 0
    exact (hb0.comp (continuous_const.mul continuous_id)).abs.continuousOn
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀.1
  have hM_lt : |Real.besselJ 0 (k * x₀)| < 1 :=
    abs_besselJ_zero_lt_one_of_ne_zero (mul_ne_zero hk hx₀_pos.ne')
  let δ : ℝ := 1 - |Real.besselJ 0 (k * x₀)|
  have hδ : 0 < δ := sub_pos.mpr hM_lt
  obtain ⟨N₁, hN₁, htail⟩ := tendsto_besselErrorRx_div_uniformCircle_uniform
    (B := |k| * b) (by positivity) θ₀ hs (δ / 2) (half_pos hδ)
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN rStar r hrStar hr ρ φ hpolar ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_right N₁ 3).trans hN
  have hNpos : 0 < N := by omega
  by_cases hsmall : |k| * ‖r - rStar‖ < Real.pi
  · exact norm_besselJ_add_besselErrorRx_div_eq_one_iff_of_small_ball hNpos hk
      (uniformCircleAngles N θ₀ s) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (uniformCircleAngles_three_det_ne_zero hN3 θ₀ hs) hsmall hpolar
  · push Not at hsmall
    have hne : r ≠ rStar := by
      intro heq
      rw [heq, sub_self, norm_zero, mul_zero] at hsmall
      linarith [Real.pi_pos]
    have hρ_abs : |ρ| = ‖r - rStar‖ := by
      have hnorm := congrArg norm hpolar
      rw [norm_smul, Real.norm_eq_abs, norm_unitCircleVec, mul_one] at hnorm
      exact hnorm.symm
    have hdist_lo : a ≤ ‖r - rStar‖ := by
      have ha1 : a = Real.pi / (2 * |k|) := rfl
      rw [ha1, div_le_iff₀ (by positivity)]
      linarith [Real.pi_pos]
    have hdist_hi : ‖r - rStar‖ ≤ b := by
      have h1 : ‖r‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
      have h2 : ‖rStar‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hrStar
      calc ‖r - rStar‖ ≤ ‖r‖ + ‖rStar‖ := norm_sub_le r rStar
        _ ≤ R_Ω + R_Ω := add_le_add h1 h2
        _ ≤ b := by dsimp [b]; linarith
    have hJ_le : ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ ≤ |Real.besselJ 0 (k * x₀)| := by
      have heq : ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ = |Real.besselJ 0 (k * ‖r - rStar‖)| := by
        have hpos :
            ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ =
              ‖Complex.besselJ 0 ((k : ℂ) * (‖r - rStar‖ : ℂ))‖ := by
          rcases abs_choice ρ with h1 | h1
          · rw [← hρ_abs, h1]
          · rw [← hρ_abs, h1, Complex.ofReal_neg, mul_neg,
              show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
              Complex.besselJ_int_neg (0 : ℤ), zpow_zero, one_mul]
        rw [hpos, show (k : ℂ) * (‖r - rStar‖ : ℂ) = ((k * ‖r - rStar‖ : ℝ) : ℂ) by
          push_cast; rfl,
          show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm, ← Real.ofReal_besselJ_intCast,
          Complex.norm_real, Real.norm_eq_abs, Int.cast_zero]
      rw [heq]
      exact hx₀_max ⟨hdist_lo, hdist_hi⟩
    have hkρ_bd : ‖(k : ℂ) * (ρ : ℂ)‖ ≤ |k| * b := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        hρ_abs]
      exact mul_le_mul_of_nonneg_left hdist_hi (abs_nonneg k)
    have herr_lt :
        ‖besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ < δ / 2 :=
      htail N ((le_max_left N₁ 3).trans hN) (k : ℂ) ρ φ hkρ_bd
    have htot_lt :
        ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
            besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ < 1 := by
      calc ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
              besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖
          ≤ ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ))‖ +
              ‖besselErrorRx (k : ℂ) (uniformCircleAngles N θ₀ s) ρ φ / (N : ℂ)‖ :=
            norm_add_le _ _
        _ < |Real.besselJ 0 (k * x₀)| + δ / 2 := add_lt_add_of_le_of_lt hJ_le herr_lt
        _ = 1 - δ / 2 := by simp only [δ]; ring
        _ < 1 := by linarith
    constructor
    · intro h1; linarith
    · intro h; exact absurd h hne

private lemma eq_fin2_of_coords {a b : EuclideanSpace ℝ (Fin 2)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by
  ext i; fin_cases i <;> assumption

private lemma unitCircleVec_uniformEight_add_four (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (j : Fin 4) :
    unitCircleVec (uniformCircleAngles 8 θ₀ s ⟨j.1 + 4, by omega⟩) =
      -unitCircleVec (uniformCircleAngles 8 θ₀ s ⟨j.1, by omega⟩) := by
  have hang :
      uniformCircleAngles 8 θ₀ s ⟨j.1 + 4, by omega⟩ =
        uniformCircleAngles 8 θ₀ s ⟨j.1, by omega⟩ + s * Real.pi := by
    dsimp only [uniformCircleAngles]; push_cast; ring
  refine eq_fin2_of_coords ?_ ?_
  · rw [PiLp.neg_apply, unitCircleVec_apply_zero, unitCircleVec_apply_zero, hang]
    rcases hs with rfl | rfl
    · rw [one_mul, Real.cos_add_pi]
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi]
  · rw [PiLp.neg_apply, unitCircleVec_apply_one, unitCircleVec_apply_one, hang]
    rcases hs with rfl | rfl
    · rw [one_mul, Real.sin_add_pi]
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_pi]

private lemma unitCircleVec_uniformEight_one_three (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let u₀ := unitCircleVec (uniformCircleAngles 8 θ₀ s 0)
    let u₁ := unitCircleVec (uniformCircleAngles 8 θ₀ s 1)
    let u₂ := unitCircleVec (uniformCircleAngles 8 θ₀ s 2)
    let u₃ := unitCircleVec (uniformCircleAngles 8 θ₀ s 3)
    u₁ = (Real.sqrt 2 / 2) • (u₀ + u₂) ∧ u₃ = (Real.sqrt 2 / 2) • (-u₀ + u₂) := by
  intro u₀ u₁ u₂ u₃
  have h1 : uniformCircleAngles 8 θ₀ s 1 = uniformCircleAngles 8 θ₀ s 0 + s * (Real.pi / 4) := by
    dsimp only [uniformCircleAngles]
    rw [show ((1 : Fin 8) : ℝ) = 1 by norm_num, show ((0 : Fin 8) : ℝ) = 0 by norm_num]; ring
  have h2 : uniformCircleAngles 8 θ₀ s 2 = uniformCircleAngles 8 θ₀ s 0 + s * (Real.pi / 2) := by
    dsimp only [uniformCircleAngles]
    rw [show ((2 : Fin 8) : ℝ) = 2 by norm_num, show ((0 : Fin 8) : ℝ) = 0 by norm_num]; ring
  have h3 :
      uniformCircleAngles 8 θ₀ s 3 = uniformCircleAngles 8 θ₀ s 0 + s * (3 * Real.pi / 4) := by
    dsimp only [uniformCircleAngles]
    rw [show ((3 : Fin 8) : ℝ) = 3 by norm_num, show ((0 : Fin 8) : ℝ) = 0 by norm_num]; ring
  have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  constructor
  · refine eq_fin2_of_coords ?_ ?_
    · dsimp only [u₁, u₀, u₂]
      rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, unitCircleVec_apply_zero,
        unitCircleVec_apply_zero, unitCircleVec_apply_zero, h1, h2]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, Real.cos_add, Real.cos_add, Real.cos_pi_div_four,
          Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      · rw [show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 4) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 4 by ring,
          show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 2) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 2 by ring, Real.cos_sub, Real.cos_sub,
          Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring
    · dsimp only [u₁, u₀, u₂]
      rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, unitCircleVec_apply_one,
        unitCircleVec_apply_one, unitCircleVec_apply_one, h1, h2]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, Real.sin_add, Real.sin_add, Real.cos_pi_div_four,
          Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      · rw [show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 4) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 4 by ring,
          show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 2) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 2 by ring, Real.sin_sub, Real.sin_sub,
          Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring
  · refine eq_fin2_of_coords ?_ ?_
    · dsimp only [u₃, u₀, u₂]
      rw [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, unitCircleVec_apply_zero,
        unitCircleVec_apply_zero, unitCircleVec_apply_zero, h3, h2]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, Real.cos_add, Real.cos_add, hc3, hs3, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring
      · rw [show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (3 * Real.pi / 4) =
            uniformCircleAngles 8 θ₀ (-1) 0 - 3 * Real.pi / 4 by ring,
          show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 2) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 2 by ring, Real.cos_sub, Real.cos_sub, hc3,
          hs3, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    · dsimp only [u₃, u₀, u₂]
      rw [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, unitCircleVec_apply_one,
        unitCircleVec_apply_one, unitCircleVec_apply_one, h3, h2]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, Real.sin_add, Real.sin_add, hc3, hs3, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring
      · rw [show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (3 * Real.pi / 4) =
            uniformCircleAngles 8 θ₀ (-1) 0 - 3 * Real.pi / 4 by ring,
          show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 2) =
            uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 2 by ring, Real.sin_sub, Real.sin_sub, hc3,
          hs3, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma norm_sq_eq_inner_sq_uniformEight (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (d : EuclideanSpace ℝ (Fin 2)) :
    ‖d‖ ^ 2 =
      ⟪unitCircleVec (uniformCircleAngles 8 θ₀ s 0), d⟫_ℝ ^ 2 +
        ⟪unitCircleVec (uniformCircleAngles 8 θ₀ s 2), d⟫_ℝ ^ 2 := by
  have h2 : uniformCircleAngles 8 θ₀ s 2 = uniformCircleAngles 8 θ₀ s 0 + s * (Real.pi / 2) := by
    dsimp only [uniformCircleAngles]
    rw [show ((2 : Fin 8) : ℝ) = 2 by norm_num, show ((0 : Fin 8) : ℝ) = 0 by norm_num]; ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  have h0' : ⟪unitCircleVec (uniformCircleAngles 8 θ₀ s 0), d⟫_ℝ =
      Real.cos (uniformCircleAngles 8 θ₀ s 0) * d 0 +
        Real.sin (uniformCircleAngles 8 θ₀ s 0) * d 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [unitCircleVec_apply_zero, unitCircleVec_apply_one, mul_comm]
  have h2' : ⟪unitCircleVec (uniformCircleAngles 8 θ₀ s 2), d⟫_ℝ =
      Real.cos (uniformCircleAngles 8 θ₀ s 0 + s * (Real.pi / 2)) * d 0 +
        Real.sin (uniformCircleAngles 8 θ₀ s 0 + s * (Real.pi / 2)) * d 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [h2, unitCircleVec_apply_zero, unitCircleVec_apply_one, mul_comm]
  rw [h0', h2']
  rcases hs with rfl | rfl
  · rw [one_mul, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination -(d 0 ^ 2 + d 1 ^ 2) *
      Real.cos_sq_add_sin_sq (uniformCircleAngles 8 θ₀ 1 0)
  · rw [show uniformCircleAngles 8 θ₀ (-1) 0 + -1 * (Real.pi / 2) =
        uniformCircleAngles 8 θ₀ (-1) 0 - Real.pi / 2 by ring,
      Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination -(d 0 ^ 2 + d 1 ^ 2) *
      Real.cos_sq_add_sin_sq (uniformCircleAngles 8 θ₀ (-1) 0)

private lemma mul_eq_int_mul_pi_of_exp_eq_neg {k x : ℝ}
    (hxx : Complex.exp (I * (k : ℂ) * (x : ℂ)) = Complex.exp (I * (k : ℂ) * ((-x : ℝ) : ℂ))) :
    ∃ m : ℤ, k * x = m * Real.pi := by
  have h1 : Complex.exp (I * (k : ℂ) * ((2 * x : ℝ) : ℂ)) = 1 := by
    rw [show I * (k : ℂ) * ((2 * x : ℝ) : ℂ) =
      I * (k : ℂ) * (x : ℂ) - I * (k : ℂ) * ((-x : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_sub, hxx, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have him : k * (2 * x) = m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [mul_assoc] using this
  exact ⟨m, by linarith⟩

private lemma eq_zero_of_exp_uniformEight_eq {k : ℝ} (hk : k ≠ 0) (θ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {d : EuclideanSpace ℝ (Fin 2)}
    (heq : ∀ n n' : Fin 8,
      Complex.exp
          (I * (k : ℂ) * ((⟪unitCircleVec (uniformCircleAngles 8 θ₀ s n), d⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp
          (I * (k : ℂ) * ((⟪unitCircleVec (uniformCircleAngles 8 θ₀ s n'), d⟫_ℝ : ℝ) : ℂ))) :
    d = 0 := by
  let u₀ := unitCircleVec (uniformCircleAngles 8 θ₀ s 0)
  let u₁ := unitCircleVec (uniformCircleAngles 8 θ₀ s 1)
  let u₂ := unitCircleVec (uniformCircleAngles 8 θ₀ s 2)
  let u₃ := unitCircleVec (uniformCircleAngles 8 θ₀ s 3)
  let u₄ := unitCircleVec (uniformCircleAngles 8 θ₀ s 4)
  let u₆ := unitCircleVec (uniformCircleAngles 8 θ₀ s 6)
  have hu₄ : u₄ = -u₀ := unitCircleVec_uniformEight_add_four θ₀ hs 0
  have hu₆ : u₆ = -u₂ := unitCircleVec_uniformEight_add_four θ₀ hs 2
  obtain ⟨hu₁_comb, hu₃_comb⟩ := unitCircleVec_uniformEight_one_three θ₀ hs
  obtain ⟨a, ha⟩ := mul_eq_int_mul_pi_of_exp_eq_neg
    (by simpa [u₀, u₄, hu₄, inner_neg_left] using heq 0 4)
  obtain ⟨b, hb⟩ := mul_eq_int_mul_pi_of_exp_eq_neg
    (by simpa [u₂, u₆, hu₆, inner_neg_left] using heq 2 6)
  have hsq_eq_one : ∀ {y : ℝ},
      Complex.exp (I * (k : ℂ) * (y : ℂ)) = Complex.exp (I * (k : ℂ) * ((⟪u₀, d⟫_ℝ : ℝ) : ℂ)) →
        ∃ c : ℤ, k * y = c * Real.pi := by
    intro y hy
    have hsq : Complex.exp (I * (k : ℂ) * ((2 * y : ℝ) : ℂ)) = 1 := by
      rw [show I * (k : ℂ) * ((2 * y : ℝ) : ℂ) =
        I * (k : ℂ) * (y : ℂ) + I * (k : ℂ) * (y : ℂ) by push_cast; ring,
        Complex.exp_add, hy, ← Complex.exp_add]
      have hka : (k : ℂ) * (⟪u₀, d⟫_ℝ : ℂ) = (a : ℂ) * (Real.pi : ℂ) := by exact_mod_cast ha
      rw [show I * (k : ℂ) * ((⟪u₀, d⟫_ℝ : ℝ) : ℂ) + I * (k : ℂ) * ((⟪u₀, d⟫_ℝ : ℝ) : ℂ) =
          2 * I * ((k : ℂ) * (⟪u₀, d⟫_ℝ : ℂ)) by ring, hka,
        show 2 * I * ((a : ℂ) * (Real.pi : ℂ)) = (a : ℂ) * (2 * Real.pi * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [Complex.exp_eq_one_iff] at hsq
    obtain ⟨c, hc⟩ := hsq
    have him : k * (2 * y) = c * (2 * Real.pi) := by
      have := congrArg Complex.im hc; simpa [mul_assoc] using this
    exact ⟨c, by linarith⟩
  obtain ⟨c, hc⟩ := hsq_eq_one (by simpa [u₁, u₀] using heq 1 0)
  obtain ⟨e, he⟩ := hsq_eq_one (by simpa [u₃, u₀] using heq 3 0)
  have h1_val : k * ⟪u₁, d⟫_ℝ = (Real.sqrt 2 / 2) * (a + b : ℤ) * Real.pi := by
    dsimp only [u₁]
    rw [hu₁_comb, inner_smul_left, inner_add_left]
    simp only [starRingEnd_apply, star_trivial, Int.cast_add]
    linear_combination (Real.sqrt 2 / 2) * ha + (Real.sqrt 2 / 2) * hb
  have h3_val : k * ⟪u₃, d⟫_ℝ = (Real.sqrt 2 / 2) * (b - a : ℤ) * Real.pi := by
    dsimp only [u₃]
    rw [hu₃_comb, inner_smul_left, inner_add_left, inner_neg_left]
    simp only [starRingEnd_apply, star_trivial, Int.cast_sub]
    linear_combination -(Real.sqrt 2 / 2) * ha + (Real.sqrt 2 / 2) * hb
  have hirr : ∀ (m n : ℤ), (Real.sqrt 2 / 2) * (m : ℝ) * Real.pi = (n : ℝ) * Real.pi → m = 0 := by
    intro m n hmn
    have hmn' : (m : ℝ) * Real.sqrt 2 = (2 * n : ℤ) := by
      have hdiv := mul_right_cancel₀ Real.pi_ne_zero
        (show (Real.sqrt 2 / 2 * (m : ℝ)) * Real.pi = (n : ℝ) * Real.pi by linarith)
      push_cast; linarith
    by_contra hm0
    have hrat : Real.sqrt 2 = ((2 * n : ℤ) : ℝ) / (m : ℝ) := by
      field_simp [Int.cast_ne_zero.mpr hm0]; linarith
    refine irrational_sqrt_two ⟨(2 * n : ℤ) / (m : ℚ), ?_⟩
    push_cast at hrat ⊢; exact hrat.symm
  have hab_sum : a + b = 0 := hirr (a + b) c (by linarith)
  have hba_sub : b - a = 0 := hirr (b - a) e (by linarith)
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  have hiu₀ : ⟪u₀, d⟫_ℝ = 0 := by
    rw [ha0, Int.cast_zero, zero_mul] at ha; exact (mul_eq_zero.mp ha).resolve_left hk
  have hiu₂ : ⟪u₂, d⟫_ℝ = 0 := by
    rw [hb0, Int.cast_zero, zero_mul] at hb; exact (mul_eq_zero.mp hb).resolve_left hk
  have hnorm_sq := norm_sq_eq_inner_sq_uniformEight θ₀ hs d
  change ‖d‖ ^ 2 = ⟪u₀, d⟫_ℝ ^ 2 + ⟪u₂, d⟫_ℝ ^ 2 at hnorm_sq
  rw [hiu₀, hiu₂] at hnorm_sq
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg d] : ‖d‖ = 0)

/-- **Global `ℝ²` unique identification (optimal `8`-gon `A_★, B_★`)**: for any uniform `8`-gon
circular array `uniformCircleAngles 8 θ₀ s` (`s = ±1`) and ANY nonzero real wavenumber `k ≠ 0`,
`‖J_0(k ρ) + E_RX / 8‖ = 1` iff `r = r_★` unconditionally across all of `ℝ²`. -/
theorem norm_besselJ_add_besselErrorRx_div_eight_eq_one_iff {k : ℝ} (hk : k ≠ 0) (θ₀ : ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (r rStar : EuclideanSpace ℝ (Fin 2))
    {ρ φ : ℝ} (hpolar : r - rStar = ρ • unitCircleVec φ) :
    ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
          besselErrorRx (k : ℂ) (uniformCircleAngles 8 θ₀ s) ρ φ / (8 : ℂ)‖ = 1 ↔
      r = rStar := by
  rw [show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, besselJ_add_besselErrorRx_div
    (by norm_num : 0 < 8) (k : ℂ) (uniformCircleAngles 8 θ₀ s) hpolar]
  have hunit : ∀ n : Fin 8,
      ‖Complex.exp (I * (k : ℂ) *
        ((⟪unitCircleVec (uniformCircleAngles 8 θ₀ s n), r - rStar⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
    intro n
    rw [show I * (k : ℂ) * ((⟪unitCircleVec (uniformCircleAngles 8 θ₀ s n), r - rStar⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitCircleVec (uniformCircleAngles 8 θ₀ s n), r - rStar⟫_ℝ : ℝ) : ℂ) * I by
          push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_average_unit_eq_one_iff (by norm_num : 0 < 8) hunit]
  constructor
  · intro heq
    exact sub_eq_zero.mp (eq_zero_of_exp_uniformEight_eq hk θ₀ hs heq)
  · rintro rfl n n'
    simp

private lemma exists_polar_vec (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ ρ φ : ℝ, v = ρ • unitCircleVec φ := by
  by_cases h0 : v = 0
  · exact ⟨0, 0, by rw [h0, zero_smul]⟩
  · let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * I
    have hz_norm : ‖z‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_add_mul_I]
      simp [Real.norm_eq_abs, sq_abs]
    refine ⟨‖v‖, z.arg, ?_⟩
    ext i
    have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero, hz_norm] at hre
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, hz_norm] at him
    fin_cases i
    · simpa [z, unitCircleVec_apply_zero, PiLp.smul_apply, smul_eq_mul] using hre.symm
    · simpa [z, unitCircleVec_apply_one, PiLp.smul_apply, smul_eq_mul] using him.symm

/-- **Far-field unique peak localization (optimal `8`-gon `A_★, B_★`)**: for uniform `8`-gon
receiver and transmitter circular arrays (`s₁, s₂ ∈ {1, -1}`), lossless wavenumber `k ≠ 0`, and
`c ≠ 0`, both far-field noise projections vanish iff `r = r_★` globally on `ℝ²`. -/
theorem farField_unique_peak_of_eight_gon {c : ℂ} (hc : c ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (θ₀ ϑ₀ : ℝ) {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    (noiseProjLeft (farFieldMatrix c (k : ℂ) (uniformCircleAngles 8 θ₀ s₁)
          (uniformCircleAngles 8 ϑ₀ s₂) rStar)
        (farFieldRxTestVec (k : ℂ) (uniformCircleAngles 8 θ₀ s₁) r) = 0 ↔ r = rStar) ∧
      (noiseProjRight (farFieldMatrix c (k : ℂ) (uniformCircleAngles 8 θ₀ s₁)
            (uniformCircleAngles 8 ϑ₀ s₂) rStar)
          (farFieldTxTestVec (k : ℂ) (uniformCircleAngles 8 ϑ₀ s₂) r) = 0 ↔ r = rStar) := by
  let θ := uniformCircleAngles 8 θ₀ s₁
  let ϑ := uniformCircleAngles 8 ϑ₀ s₂
  obtain ⟨ρ', φ', hpolar⟩ := exists_polar_vec (r - rStar)
  constructor
  · rw [← norm_eq_zero, ← sq_eq_zero_iff,
      norm_noiseProjLeft_farField_sq_eq_bessel (by norm_num) (by norm_num) hc k θ ϑ hpolar,
      sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hnn := norm_nonneg (Complex.besselJ 0 ((k * ρ' : ℝ) : ℂ) +
      besselErrorRx (k : ℂ) θ ρ' φ' / (8 : ℂ))
    rw [or_iff_left (by linarith)]
    simpa [θ] using norm_besselJ_add_besselErrorRx_div_eight_eq_one_iff hk θ₀ hs₁ r rStar hpolar
  · rw [← norm_eq_zero, ← sq_eq_zero_iff,
      norm_noiseProjRight_farField_sq_eq_bessel (by norm_num) (by norm_num) hc k θ ϑ hpolar,
      sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hnn := norm_nonneg (Complex.besselJ 0 ((k * ρ' : ℝ) : ℂ) +
      besselErrorTx (k : ℂ) ϑ ρ' φ' / (8 : ℂ))
    rw [or_iff_left (by linarith)]
    simpa [ϑ, besselErrorTx_def, besselErrorRx_def] using
      norm_besselJ_add_besselErrorRx_div_eight_eq_one_iff hk ϑ₀ hs₂ r rStar hpolar

/-- Pointwise limit `E_TX / M → 0` as `M → ∞` on uniform circular arrays. -/
theorem tendsto_besselErrorTx_div_uniformCircle_atTop (k : ℂ) (ϑ₀ : ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (ρ φ : ℝ) :
    Tendsto (fun M : ℕ ↦ besselErrorTx k (uniformCircleAngles M ϑ₀ s) ρ φ / (M : ℂ))
      atTop (𝓝 0) := by
  simpa only [besselErrorTx_def, besselErrorRx_def] using
    tendsto_besselErrorRx_div_uniformCircle_atTop k ϑ₀ hs ρ φ

/-- **Large-`(N, M)` far-field unique peak identification**: for any `k ≠ 0`, ROI radius `R_Ω ≥ 0`,
and uniform circular families `θ₀, ϑ₀`, there exist `N₀, M₀ ≥ 3` such that for all `N ≥ N₀`,
`M ≥ M₀`, and `r_★, r ∈ closedBall 0 R_Ω`, both far-field noise projections vanish iff
`r = r_★`. -/
theorem farField_unique_peak_of_large_uniformCircle {c : ℂ} (hc : c ≠ 0) {k : ℝ} (hk : k ≠ 0)
    {R_Ω : ℝ} (hR : 0 ≤ R_Ω) (θ₀ ϑ₀ : ℝ) {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ∃ N₀ M₀ : ℕ, 3 ≤ N₀ ∧ 3 ≤ M₀ ∧ ∀ N M : ℕ, N₀ ≤ N → M₀ ≤ M →
      ∀ rStar r : EuclideanSpace ℝ (Fin 2), rStar ∈ closedBall 0 R_Ω → r ∈ closedBall 0 R_Ω →
        (noiseProjLeft (farFieldMatrix c (k : ℂ) (uniformCircleAngles N θ₀ s₁)
              (uniformCircleAngles M ϑ₀ s₂) rStar)
            (farFieldRxTestVec (k : ℂ) (uniformCircleAngles N θ₀ s₁) r) = 0 ↔ r = rStar) ∧
          (noiseProjRight (farFieldMatrix c (k : ℂ) (uniformCircleAngles N θ₀ s₁)
                (uniformCircleAngles M ϑ₀ s₂) rStar)
              (farFieldTxTestVec (k : ℂ) (uniformCircleAngles M ϑ₀ s₂) r) = 0 ↔
            r = rStar) := by
  obtain ⟨N₀, hN₀, hRx⟩ := exists_uniformCircle_unique_identification hk hR θ₀ hs₁
  obtain ⟨M₀, hM₀, hTx⟩ := exists_uniformCircle_unique_identification hk hR ϑ₀ hs₂
  refine ⟨N₀, M₀, hN₀, hM₀, fun N M hN hM rStar r hrStar hr ↦ ?_⟩
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := by omega
  obtain ⟨ρ, φ, hpolar⟩ := exists_polar_vec (r - rStar)
  let θ := uniformCircleAngles N θ₀ s₁
  let ϑ := uniformCircleAngles M ϑ₀ s₂
  constructor
  · rw [← norm_eq_zero, ← sq_eq_zero_iff,
      norm_noiseProjLeft_farField_sq_eq_bessel hNpos hMpos hc k θ ϑ hpolar,
      sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hnn := norm_nonneg (Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) +
      besselErrorRx (k : ℂ) θ ρ φ / (N : ℂ))
    rw [or_iff_left (by linarith)]
    simpa [θ, Complex.ofReal_mul] using hRx N hN rStar r hrStar hr hpolar
  · rw [← norm_eq_zero, ← sq_eq_zero_iff,
      norm_noiseProjRight_farField_sq_eq_bessel hNpos hMpos hc k θ ϑ hpolar,
      sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hnn := norm_nonneg (Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) +
      besselErrorTx (k : ℂ) ϑ ρ φ / (M : ℂ))
    rw [or_iff_left (by linarith)]
    simpa only [ϑ, besselErrorTx_def, besselErrorRx_def, Complex.ofReal_mul] using
      hTx M hM rStar r hrStar hr hpolar

/-- **Hankel `8`-gon MUSIC identification (optimal `8`-gon `A_★, B_★`)**: for a lossless
physical background, physical anomaly with nonzero contrast, and uniform `8`-gon arrays
`uniformCircleAngles 8 θ₀ s₁`, `uniformCircleAngles 8 ϑ₀ s₂` of radius `R`:
1. At `r = r_★`, both exact Hankel noise projections vanish for every `R > ‖r_★‖`.
2. For every off-center point `r ≠ r_★`, for all sufficiently large `R`, both exact Hankel noise
   projections are nonzero and `1 ≤ musicIndicator`. -/
theorem exists_large_radius_born_musicIndicator_of_eight_gon
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ₀ ϑ₀ : ℝ) {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let θ := uniformCircleAngles 8 θ₀ s₁
    let ϑ := uniformCircleAngles 8 ϑ₀ s₂
    (∀ R : ℝ, ‖anom.center‖ < R →
      noiseProjLeft (bornScatteringMatrix bg anom (circularArray R θ ϑ))
          (rxTestVec bg.wavenumber (circularArray R θ ϑ) anom.center) = 0 ∧
        noiseProjRight (bornScatteringMatrix bg anom (circularArray R θ ϑ))
          (txTestVec bg.wavenumber (circularArray R θ ϑ) anom.center) = 0) ∧
      (∀ r : EuclideanSpace ℝ (Fin 2), r ≠ anom.center →
        ∃ R₁ ≥ 1, ∀ R : ℝ, R₁ ≤ R →
          noiseProjLeft (bornScatteringMatrix bg anom (circularArray R θ ϑ))
              (rxTestVec bg.wavenumber (circularArray R θ ϑ) r) ≠ 0 ∧
            noiseProjRight (bornScatteringMatrix bg anom (circularArray R θ ϑ))
              (txTestVec bg.wavenumber (circularArray R θ ϑ) r) ≠ 0 ∧
            1 ≤ musicIndicator (bornScatteringMatrix bg anom (circularArray R θ ϑ))
              bg.wavenumber (circularArray R θ ϑ) r) := by
  intro θ ϑ
  have hbf : bornFactor bg anom ≠ 0 := bornFactor_ne_zero hbg hanom hcon
  have hk_pos : 0 < bg.realWavenumber := bg.realWavenumber_pos hbg
  have hk_eq : bg.wavenumber = (bg.realWavenumber : ℂ) :=
    bg.wavenumber_eq_realWavenumber hbg hloss
  have hvec_ne : ∀ (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)), ‖x‖ < R →
      rxFieldVec bg.wavenumber (circularArray R θ ϑ) x ≠ 0 ∧
        txFieldVec bg.wavenumber (circularArray R θ ϑ) x ≠ 0 := by
    intro R x hx
    have hR : 0 < R := (norm_nonneg x).trans_lt hx
    have hneq : ∀ α : ℝ, R • unitCircleVec α ≠ x := fun α heq ↦ by
      have hn := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg hR.le, norm_unitCircleVec, mul_one] at hn
      linarith
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 8) ↦ v 0) h0
      simp only [rxFieldVec_apply, PiLp.zero_apply, circularArray_rxPos, hk_eq] at h0'
      exact incidentField_ne_zero hk_pos (hneq _) h0'
    · have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 8) ↦ v 0) h0
      simp only [txFieldVec_apply, PiLp.zero_apply, circularArray_txPos, hk_eq] at h0'
      exact incidentField_ne_zero hk_pos (hneq _) h0'
  constructor
  · intro R hR
    have ⟨hrx, htx'⟩ := hvec_ne R anom.center hR
    have htx : txFieldConjVec bg.wavenumber (circularArray R θ ϑ) anom.center ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_txFieldConjVec, norm_ne_zero_iff]; exact htx'
    exact ⟨noiseProjLeft_born_center_eq_zero hbf hrx htx,
      noiseProjRight_born_center_eq_zero hbf hrx htx⟩
  · intro r hne
    obtain ⟨ρ, φ, hpolar⟩ := exists_polar_vec (r - anom.center)
    have hff := farField_unique_peak_of_eight_gon one_ne_zero hk_pos.ne' θ₀ ϑ₀ hs₁ hs₂
      anom.center r
    let dL : ℝ := Real.sqrt (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorRx bg.wavenumber θ ρ φ / (8 : ℂ)‖ ^ 2)
    let dR : ℝ := Real.sqrt (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorTx bg.wavenumber ϑ ρ φ / (8 : ℂ)‖ ^ 2)
    have hdL_pos : 0 < dL := by
      have hne0 := norm_pos_iff.mpr (mt hff.1.mp hne)
      rw [← Real.sqrt_sq (norm_nonneg _),
        norm_noiseProjLeft_farField_sq_eq_bessel (by norm_num) (by norm_num) one_ne_zero
          bg.realWavenumber θ ϑ hpolar] at hne0
      simpa [dL, hk_eq, Complex.ofReal_mul] using hne0
    have hdR_pos : 0 < dR := by
      have hne0 := norm_pos_iff.mpr (mt hff.2.mp hne)
      rw [← Real.sqrt_sq (norm_nonneg _),
        norm_noiseProjRight_farField_sq_eq_bessel (by norm_num) (by norm_num) one_ne_zero
          bg.realWavenumber θ ϑ hpolar] at hne0
      simpa [dR, hk_eq, Complex.ofReal_mul] using hne0
    obtain ⟨RL, hRL, CL, _, hbdL⟩ := norm_noiseProjLeft_born_sub_bessel_le (by norm_num : 0 < 8)
      (by norm_num : 0 < 8) hbg hloss hanom hcon θ ϑ (le_max_left ‖anom.center‖ ‖r‖)
    obtain ⟨RR, hRR, CR, _, hbdR⟩ := norm_noiseProjRight_born_sub_bessel_le (by norm_num : 0 < 8)
      (by norm_num : 0 < 8) hbg hloss hanom hcon θ ϑ (le_max_left ‖anom.center‖ ‖r‖)
    let R₁ : ℝ := max (max RL RR) (max (max (2 * CL / dL + 1) (2 * CR / dR + 1))
      (max (‖anom.center‖ + 1) (‖r‖ + 1)))
    refine ⟨R₁, le_trans hRL (le_trans (le_max_left _ _) (le_max_left _ _)), fun R hR ↦ ?_⟩
    have hR_RL : RL ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
    have hR_RR : RR ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
    have hR_CL : 2 * CL / dL + 1 ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
    have hR_CR : 2 * CR / dR + 1 ≤ R :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR))
    have hR_r : ‖r‖ < R := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hR))
      linarith
    have hR_pos : 0 < R := (norm_nonneg r).trans_lt hR_r
    have hL_bd := hbdL R hR_RL r (le_max_right _ _) hpolar
    have hR_bd := hbdR R hR_RR r (le_max_right _ _) hpolar
    have hCL_le : CL / R ≤ dL / 2 := by
      rw [div_le_iff₀ hR_pos]; have : 2 * CL / dL ≤ R := by linarith
      nlinarith [(div_le_iff₀ hdL_pos).mp this]
    have hCR_le : CR / R ≤ dR / 2 := by
      rw [div_le_iff₀ hR_pos]; have : 2 * CR / dR ≤ R := by linarith
      nlinarith [(div_le_iff₀ hdR_pos).mp this]
    have hneL : noiseProjLeft (bornScatteringMatrix bg anom (circularArray R θ ϑ))
        (rxTestVec bg.wavenumber (circularArray R θ ϑ) r) ≠ 0 :=
      norm_pos_iff.mp (by linarith [(abs_le.mp hL_bd).1])
    have hneR : noiseProjRight (bornScatteringMatrix bg anom (circularArray R θ ϑ))
        (txTestVec bg.wavenumber (circularArray R θ ϑ) r) ≠ 0 :=
      norm_pos_iff.mp (by linarith [(abs_le.mp hR_bd).1])
    have ⟨hrx_r, htx_r⟩ := hvec_ne R r hR_r
    refine ⟨hneL, hneR, ?_⟩
    rw [musicIndicator_def]
    linarith [rxMusicIndicator_ge_one_of_ne_zero _ bg.wavenumber (circularArray R θ ϑ) r hrx_r hneL,
      txMusicIndicator_ge_one_of_ne_zero _ bg.wavenumber (circularArray R θ ϑ) r htx_r hneR]

end Papers.arxiv_2306_14555

end

end
