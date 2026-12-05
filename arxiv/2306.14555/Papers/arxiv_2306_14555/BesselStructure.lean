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

public import Papers.arxiv_2306_14555.MusicProjection

/-!
# Far-Field Bessel Series Structure of the Non-Switching MUSIC Imaging Function

Formalizes Section 3 (`\label{StructureImaging}\label{Theorem}`, Equations
`\eqref{AsymptoticField}`, `\eqref{ProjectionF}`,
`\eqref{ProjectionG}`, and `\eqref{StructureImagingFunction}`):

1. Jacobi–Anger cosine expansion `exp(i z cos α) = ∑_{p ∈ ℤ} i^p J_p(z) exp(i p α)` and its
   conjugated companion, yielding exact finite-array series representations for `besselErrorRx` and
   `besselErrorTx`.
2. Exact Rank-One SVD and noise-projection identities on the plane-wave far-field model
   (`farFieldMatrix`, `farFieldRxTestVec`, `farFieldTxTestVec`), both in full complex-wavenumber
   generality and in the lossless Bessel-series form `\eqref{ProjectionF}`–`\eqref{ProjectionG}`.
3. Quantitative `O(R⁻¹)` convergence of the exact 2D Hankel Green's function MUSIC projections and
   imaging functions (`rxMusicIndicator`, `txMusicIndicator`, `musicIndicator`) to `imagingFuncRx`,
   `imagingFuncTx`, and `imagingFunc` as the circular array radius `R → ∞`
   (Theorem `StructureImaging`), building on
   `Complex.exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le`.
4. Structural decomposition (`Remark1`) at `r = r_★` and single-sided dominance bounds (`Remark2`).

## Main declarations

* `Papers.arxiv_2306_14555.hasSum_jacobiAnger_cos`,
  `Papers.arxiv_2306_14555.hasSum_jacobiAnger_cos_neg`: cosine-phase Jacobi–Anger expansions.
* `Papers.arxiv_2306_14555.besselJ_add_besselErrorRx_div`,
  `Papers.arxiv_2306_14555.besselJ_add_besselErrorTx_div`: exact evaluations of
  `J_0(k ρ) + E_RX / N` and `J_0(k ρ) + E_TX / M`.
* `Papers.arxiv_2306_14555.norm_noiseProjLeft_farField_sq_eq_inner`,
  `Papers.arxiv_2306_14555.norm_noiseProjRight_farField_sq_eq_inner`,
  `Papers.arxiv_2306_14555.norm_noiseProjLeft_farField_sq_eq_bessel`,
  `Papers.arxiv_2306_14555.norm_noiseProjRight_farField_sq_eq_bessel`,
  `Papers.arxiv_2306_14555.farField_musicIndicator_eq_imagingFunc`: exact far-field plane-wave
  projection identities (`\eqref{ProjectionF}`, `\eqref{ProjectionG}`,
  `\eqref{StructureImagingFunction}`).
* `Papers.arxiv_2306_14555.circularArray`: bistatic circular antenna array of radius `R` with
  prescribed receiver/transmitter angles.
* `Papers.arxiv_2306_14555.norm_noiseProjLeft_born_sub_bessel_le`,
  `Papers.arxiv_2306_14555.norm_noiseProjRight_born_sub_bessel_le`,
  `Papers.arxiv_2306_14555.abs_rxMusicIndicator_born_sub_imagingFuncRx_le`,
  `Papers.arxiv_2306_14555.abs_txMusicIndicator_born_sub_imagingFuncTx_le`,
  `Papers.arxiv_2306_14555.abs_musicIndicator_born_sub_imagingFunc_le`,
  `Papers.arxiv_2306_14555.tendsto_musicIndicator_born_atTop`: quantitative `O(R⁻¹)` far-field
  structure theorem on the genuine Hankel scattering matrix.
* `Papers.arxiv_2306_14555.imagingFunc_den_center_eq_zero`,
  `Papers.arxiv_2306_14555.imagingFuncRx_le_of_besselError_lt`,
  `Papers.arxiv_2306_14555.imagingFuncTx_le_of_besselError_lt`: Remarks `Remark1` and `Remark2`.

## Source correspondence

* `MUSIC_Switching.tex`:
  Theorem `\label{StructureImaging}` / `\label{Theorem}`, Equations
  `\eqref{StructureImagingFunction}`, `\eqref{AsymptoticField}`, `\eqref{ProjectionF}`,
  `\eqref{ProjectionG}`, Remark `\label{Remark1}`, and Remark `\label{Remark2}`.

## Formalization Notes

* The statement of Theorem `StructureImaging` (lines 347–348) prints swapped summation
  bounds/indices `∑_{m=1}^M ... θ_n` in `E_RX` and `∑_{n=1}^N ... ϑ_m` in `E_TX`; here
  `besselErrorRx` sums over `n : Fin N` and `besselErrorTx` sums over `m : Fin M` matching the
  proof (lines 437–461) and Remark `Remark3` (line 492). Moreover, the Bessel modulus
  simplification in lines 373–475 requires a real wavenumber (`bg.IsLossless`); the exact
  complex-wavenumber formula is also proved here.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2306_14555

/-! ### Jacobi–Anger cosine expansion and exact finite-array Bessel sums -/

/-- **Cosine-phase Jacobi–Anger expansion**:
`∑_{p ∈ ℤ} i^p J_p(z) exp(i p α) = exp(i z cos α)` for all `z : ℂ` and `α : ℝ`. -/
theorem hasSum_jacobiAnger_cos (z : ℂ) (α : ℝ) :
    HasSum
      (fun p : ℤ ↦
        I ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (I * (p : ℂ) * (α : ℂ)))
      (Complex.exp (I * z * Real.cos α)) := by
  have h := Complex.hasSum_jacobiAnger z (α + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at h
  refine h.congr_fun fun p ↦ ?_
  have hexp :
      Complex.exp (I * (p : ℂ) * ((α + Real.pi / 2 : ℝ) : ℂ)) =
        I ^ p * Complex.exp (I * (p : ℂ) * (α : ℂ)) := by
    have harg :
        I * (p : ℂ) * ((α + Real.pi / 2 : ℝ) : ℂ) =
          (p : ℂ) * ((Real.pi : ℂ) / 2 * I) + I * (p : ℂ) * (α : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [hexp]
  ring

/-- **Conjugated cosine-phase Jacobi–Anger expansion**:
`∑_{p ∈ ℤ} (-i)^p J_p(z) exp(-i p α) = exp(-i z cos α)` for all `z : ℂ` and `α : ℝ`. -/
theorem hasSum_jacobiAnger_cos_neg (z : ℂ) (α : ℝ) :
    HasSum
      (fun p : ℤ ↦
        (-I) ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (-I * (p : ℂ) * (α : ℂ)))
      (Complex.exp (-I * z * Real.cos α)) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_jacobiAnger_cos (-z) α)
  rw [show I * (-z) * Real.cos α = -I * z * Real.cos α by ring] at h
  refine h.congr_fun fun p ↦ ?_
  have hIp : I ^ (-p) = (-I) ^ p := by rw [zpow_neg, ← inv_zpow, inv_I]
  have hJp : Complex.besselJ ((-p : ℤ) : ℂ) (-z) = Complex.besselJ (p : ℂ) z := by
    rw [Complex.besselJ_int_neg (-p), Int.cast_neg, Complex.besselJ_neg_int p]
    have hsgn : (-1 : ℂ) ^ (-p) * (-1 : ℂ) ^ p = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    calc (-1 : ℂ) ^ (-p) * ((-1 : ℂ) ^ p * Complex.besselJ (p : ℂ) z)
        = ((-1 : ℂ) ^ (-p) * (-1 : ℂ) ^ p) * Complex.besselJ (p : ℂ) z := by ring
      _ = Complex.besselJ (p : ℂ) z := by rw [hsgn, one_mul]
  have hexp :
      Complex.exp (I * ((-p : ℤ) : ℂ) * (α : ℂ)) = Complex.exp (-I * (p : ℂ) * (α : ℂ)) := by
    congr 1; push_cast; ring
  simp only [Function.comp_apply, Equiv.neg_apply, hIp, hJp, hexp]

private theorem hasSum_jacobiAnger_cos_ite_zero (z : ℂ) (α : ℝ) :
    HasSum
      (fun p : ℤ ↦
        if p = 0 then 0
        else I ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (I * (p : ℂ) * (α : ℂ)))
      (Complex.exp (I * z * Real.cos α) - Complex.besselJ 0 z) := by
  have hs := hasSum_jacobiAnger_cos z α
  have h0 : HasSum (fun p : ℤ ↦ if p = 0 then Complex.besselJ 0 z else 0) (Complex.besselJ 0 z) :=
    hasSum_ite_eq 0 (Complex.besselJ 0 z)
  refine (hs.sub h0).congr_fun fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

private theorem hasSum_jacobiAnger_cos_neg_ite_zero (z : ℂ) (α : ℝ) :
    HasSum
      (fun p : ℤ ↦
        if p = 0 then 0
        else (-I) ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (-I * (p : ℂ) * (α : ℂ)))
      (Complex.exp (-I * z * Real.cos α) - Complex.besselJ 0 z) := by
  have hs := hasSum_jacobiAnger_cos_neg z α
  have h0 : HasSum (fun p : ℤ ↦ if p = 0 then Complex.besselJ 0 z else 0) (Complex.besselJ 0 z) :=
    hasSum_ite_eq 0 (Complex.besselJ 0 z)
  refine (hs.sub h0).congr_fun fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp]

/-- Summability of the cosine-phase Jacobi–Anger series for all `z : ℂ` and `α : ℝ`. -/
theorem summable_jacobiAnger_cos (z : ℂ) (α : ℝ) :
    Summable fun p : ℤ ↦
      I ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (I * (p : ℂ) * (α : ℂ)) :=
  (hasSum_jacobiAnger_cos z α).summable

/-- Summability of the nonzero-order cosine-phase Jacobi–Anger series for all `z : ℂ`, `α : ℝ`. -/
theorem summable_jacobiAnger_cos_ne_zero (z : ℂ) (α : ℝ) :
    Summable fun p : ℤ ↦
      if p = 0 then 0
      else I ^ p * Complex.besselJ (p : ℂ) z * Complex.exp (I * (p : ℂ) * (α : ℂ)) :=
  (hasSum_jacobiAnger_cos_ite_zero z α).summable

/-- Exact evaluation of `besselErrorRx`:
`E_RX = ∑_{n} exp(i k ⟨θ_n, r - r_★⟩) - N J_0(k ρ)` whenever `r - r_★ = ρ unitCircleVec φ`. -/
theorem besselErrorRx_eq_sum_sub {N : ℕ} (k : ℂ) (θ : Fin N → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    besselErrorRx k θ ρ φ =
      (∑ n : Fin N, Complex.exp (I * k * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ))) -
        (N : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ)) := by
  rw [besselErrorRx_def]
  have hterm (n : Fin N) :
      (∑' p : ℤ, if p = 0 then 0 else
        I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
          Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ))) =
        Complex.exp (I * k * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ)) -
          Complex.besselJ 0 (k * (ρ : ℂ)) := by
    rw [(hasSum_jacobiAnger_cos_ite_zero (k * (ρ : ℂ)) (θ n - φ)).tsum_eq,
      inner_unitCircleVec_polar (θ n) (r - rStar) ρ φ hpolar]
    congr 2; push_cast; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact evaluation of `besselErrorTx`:
`E_TX = ∑_{m} exp(i k ⟨ϑ_m, r - r_★⟩) - M J_0(k ρ)` whenever `r - r_★ = ρ unitCircleVec φ`. -/
theorem besselErrorTx_eq_sum_sub {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    besselErrorTx k ϑ ρ φ =
      (∑ m : Fin M, Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ))) -
        (M : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ)) := by
  rw [besselErrorTx_def]
  have hterm (m : Fin M) :
      (∑' q : ℤ, if q = 0 then 0 else
        I ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
          Complex.exp (I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ))) =
        Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) -
          Complex.besselJ 0 (k * (ρ : ℂ)) := by
    rw [(hasSum_jacobiAnger_cos_ite_zero (k * (ρ : ℂ)) (ϑ m - φ)).tsum_eq,
      inner_unitCircleVec_polar (ϑ m) (r - rStar) ρ φ hpolar]
    congr 2; push_cast; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact identity `J_0(k ρ) + E_RX / N = N⁻¹ ∑_n exp(i k ⟨θ_n, r - r_★⟩)` for `0 < N`. -/
theorem besselJ_add_besselErrorRx_div {N : ℕ} (hN : 0 < N) (k : ℂ) (θ : Fin N → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ) =
      (N : ℂ)⁻¹ *
        ∑ n : Fin N, Complex.exp (I * k * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [besselErrorRx_eq_sum_sub k θ hpolar]
  field_simp [hNc]; ring

/-- Exact identity `J_0(k ρ) + E_TX / M = M⁻¹ ∑_m exp(i k ⟨ϑ_m, r - r_★⟩)` for `0 < M`. -/
theorem besselJ_add_besselErrorTx_div {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ : Fin M → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorTx k ϑ ρ φ / (M : ℂ) =
      (M : ℂ)⁻¹ *
        ∑ m : Fin M, Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [besselErrorTx_eq_sum_sub k ϑ hpolar]
  field_simp [hMc]; ring

/-- Conjugated Bessel-series identity:
`J_0(k ρ) + M⁻¹ ∑_m ∑_{q ≠ 0} (-i)^q J_q(k ρ) e^{-i q (ϑ_m - φ)} = M⁻¹ ∑_m e^{-i k ⟨ϑ_m, r - r_★⟩}`.
-/
theorem besselJ_add_conjBesselErrorTx_div {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ : Fin M → ℝ)
    {r rStar : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    Complex.besselJ 0 (k * (ρ : ℂ)) +
      (∑ m : Fin M, ∑' q : ℤ,
        if q = 0 then 0 else
          (-I) ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (-I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ))) / (M : ℂ) =
      (M : ℂ)⁻¹ *
        ∑ m : Fin M, Complex.exp (-I * k * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm (m : Fin M) :
      (∑' q : ℤ, if q = 0 then 0 else
        (-I) ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
          Complex.exp (-I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ))) =
        Complex.exp (-I * k * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) -
          Complex.besselJ 0 (k * (ρ : ℂ)) := by
    rw [(hasSum_jacobiAnger_cos_neg_ite_zero (k * (ρ : ℂ)) (ϑ m - φ)).tsum_eq,
      inner_unitCircleVec_polar (ϑ m) (r - rStar) ρ φ hpolar]
    congr 2; push_cast; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hMc]; ring

/-! ### Exact SVD and noise-projection formulas on the plane-wave far-field model -/

section FarFieldModel

/-- Outer-product rank-one form of `farFieldMatrix c k θ ϑ rStar`. -/
theorem farFieldMatrix_eq_smul_vecMulVec {N M : ℕ} (c k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    farFieldMatrix c k θ ϑ rStar =
      c • Matrix.vecMulVec (farFieldRxVec k θ rStar) (star (farFieldTxConjVec k ϑ rStar)) := by
  ext n m
  simp only [farFieldMatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    farFieldRxVec_apply, farFieldTxConjVec_apply, star_star, smul_eq_mul]
  ring

/-- Operator rank-one form of `farFieldMatrix c k θ ϑ rStar`. -/
theorem toEuclideanLin_farFieldMatrix {N M : ℕ} (c k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    (farFieldMatrix c k θ ϑ rStar).toEuclideanLin =
      c • (InnerProductSpace.rankOne ℂ
        (farFieldRxVec k θ rStar) (farFieldTxConjVec k ϑ rStar)).toLinearMap := by
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
    farFieldMatrix_eq_smul_vecMulVec]

/-- For `0 < N`, the plane-wave receiver steering vector is nonzero. -/
theorem farFieldRxVec_ne_zero {N : ℕ} (hN : 0 < N) (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : farFieldRxVec k θ r ≠ 0 := by
  intro h0
  have he := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v ⟨0, hN⟩) h0
  simp only [farFieldRxVec_apply, PiLp.zero_apply] at he
  exact Complex.exp_ne_zero _ he

/-- For `0 < M`, the conjugated plane-wave transmitter steering vector is nonzero. -/
theorem farFieldTxConjVec_ne_zero {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : farFieldTxConjVec k ϑ r ≠ 0 := by
  intro h0
  have he := congrArg (fun v : EuclideanSpace ℂ (Fin M) ↦ v ⟨0, hM⟩) h0
  simp only [farFieldTxConjVec_apply, PiLp.zero_apply, star_eq_zero] at he
  exact Complex.exp_ne_zero _ he

/-- For `0 < N`, `farFieldRxTestVec k θ r` has unit norm for every `k : ℂ`. -/
theorem norm_farFieldRxTestVec {N : ℕ} (hN : 0 < N) (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ‖farFieldRxTestVec k θ r‖ = 1 := by
  rw [farFieldRxTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (farFieldRxVec_ne_zero hN k θ r))]

/-- For `0 < M`, `farFieldTxTestVec k ϑ r` has unit norm for every `k : ℂ`. -/
theorem norm_farFieldTxTestVec {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ‖farFieldTxTestVec k ϑ r‖ = 1 := by
  rw [farFieldTxTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (farFieldTxConjVec_ne_zero hM k ϑ r))]

/-- Exact complex-wavenumber receiver noise projection norm on the plane-wave far-field model. -/
theorem norm_noiseProjLeft_farField_sq_eq_inner {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    ‖noiseProjLeft (farFieldMatrix c k θ ϑ rStar) (farFieldRxTestVec k θ r)‖ ^ 2 =
      1 - ‖⟪farFieldRxVec k θ rStar, farFieldRxVec k θ r⟫_ℂ‖ ^ 2 /
        (‖farFieldRxVec k θ rStar‖ ^ 2 * ‖farFieldRxVec k θ r‖ ^ 2) := by
  have hu := farFieldRxVec_ne_zero hN k θ rStar
  have hv := farFieldTxConjVec_ne_zero hM k ϑ rStar
  rw [norm_noiseProjLeft_sq_eq (toEuclideanLin_farFieldMatrix c k θ ϑ rStar) hc hu hv,
    norm_farFieldRxTestVec hN k θ r, one_pow, farFieldRxTestVec_def, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have hnorm :
      ‖((‖farFieldRxVec k θ rStar‖⁻¹ : ℝ) : ℂ) *
          (((‖farFieldRxVec k θ r‖⁻¹ : ℝ) : ℂ) *
            ⟪farFieldRxVec k θ rStar, farFieldRxVec k θ r⟫_ℂ)‖ ^ 2 =
        ‖⟪farFieldRxVec k θ rStar, farFieldRxVec k θ r⟫_ℂ‖ ^ 2 /
          (‖farFieldRxVec k θ rStar‖ ^ 2 * ‖farFieldRxVec k θ r‖ ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_inv, abs_inv, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    ring
  rw [hnorm]

/-- Exact complex-wavenumber transmitter noise projection norm on the plane-wave far-field model. -/
theorem norm_noiseProjRight_farField_sq_eq_inner {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    ‖noiseProjRight (farFieldMatrix c k θ ϑ rStar) (farFieldTxTestVec k ϑ r)‖ ^ 2 =
      1 - ‖⟪farFieldTxConjVec k ϑ rStar, farFieldTxConjVec k ϑ r⟫_ℂ‖ ^ 2 /
        (‖farFieldTxConjVec k ϑ rStar‖ ^ 2 * ‖farFieldTxConjVec k ϑ r‖ ^ 2) := by
  have hu := farFieldRxVec_ne_zero hN k θ rStar
  have hv := farFieldTxConjVec_ne_zero hM k ϑ rStar
  rw [norm_noiseProjRight_sq_eq (toEuclideanLin_farFieldMatrix c k θ ϑ rStar) hc hu hv,
    norm_farFieldTxTestVec hM k ϑ r, one_pow, farFieldTxTestVec_def, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have hnorm :
      ‖((‖farFieldTxConjVec k ϑ rStar‖⁻¹ : ℝ) : ℂ) *
          (((‖farFieldTxConjVec k ϑ r‖⁻¹ : ℝ) : ℂ) *
            ⟪farFieldTxConjVec k ϑ rStar, farFieldTxConjVec k ϑ r⟫_ℂ)‖ ^ 2 =
        ‖⟪farFieldTxConjVec k ϑ rStar, farFieldTxConjVec k ϑ r⟫_ℂ‖ ^ 2 /
          (‖farFieldTxConjVec k ϑ rStar‖ ^ 2 * ‖farFieldTxConjVec k ϑ r‖ ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_inv, abs_inv, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    ring
  rw [hnorm]

/-- Norm `‖farFieldRxVec (k : ℂ) θ r‖ = √N` for real wavenumber `k : ℝ`. -/
theorem norm_farFieldRxVec_ofReal {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖farFieldRxVec (k : ℂ) θ r‖ = Real.sqrt N := by
  rw [EuclideanSpace.norm_eq]
  have hterm (n : Fin N) : ‖farFieldRxVec (k : ℂ) θ r n‖ ^ 2 = (1 : ℝ) := by
    rw [farFieldRxVec_apply,
      show I * (k : ℂ) * ((⟪unitCircleVec (θ n), r⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitCircleVec (θ n), r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Norm `‖farFieldTxConjVec (k : ℂ) ϑ r‖ = √M` for real wavenumber `k : ℝ`. -/
theorem norm_farFieldTxConjVec_ofReal {M : ℕ} (k : ℝ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖farFieldTxConjVec (k : ℂ) ϑ r‖ = Real.sqrt M := by
  rw [EuclideanSpace.norm_eq]
  have hterm (m : Fin M) : ‖farFieldTxConjVec (k : ℂ) ϑ r m‖ ^ 2 = (1 : ℝ) := by
    rw [farFieldTxConjVec_apply, norm_star,
      show I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Inner product `⟪farFieldRxVec (k : ℂ) θ rStar, farFieldRxVec (k : ℂ) θ r⟫_ℂ` for real `k`. -/
theorem inner_farFieldRxVec_ofReal {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    ⟪farFieldRxVec (k : ℂ) θ rStar, farFieldRxVec (k : ℂ) θ r⟫_ℂ =
      ∑ n : Fin N, Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RCLike.inner_apply, farFieldRxVec_apply, farFieldRxVec_apply, inner_sub_right]
  have hconj :
      starRingEnd ℂ (Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), rStar⟫_ℝ : ℝ) : ℂ))) =
        Complex.exp (-I * (k : ℂ) * ((⟪unitCircleVec (θ n), rStar⟫_ℝ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [hconj, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Inner product `⟪farFieldTxConjVec (k : ℂ) ϑ rStar, farFieldTxConjVec (k : ℂ) ϑ r⟫_ℂ` for real
`k`. -/
theorem inner_farFieldTxConjVec_ofReal {M : ℕ} (k : ℝ) (ϑ : Fin M → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    ⟪farFieldTxConjVec (k : ℂ) ϑ rStar, farFieldTxConjVec (k : ℂ) ϑ r⟫_ℂ =
      ∑ m : Fin M,
        Complex.exp (-I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RCLike.inner_apply, farFieldTxConjVec_apply, farFieldTxConjVec_apply, inner_sub_right,
    starRingEnd_apply]
  rw [star_star (Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), rStar⟫_ℝ : ℝ) : ℂ)))]
  have hconj :
      star (Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ))) =
        Complex.exp (-I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ)) := by
    change starRingEnd ℂ _ = _; rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [hconj, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Triangle-inequality bound `‖J_0(k ρ) + E_RX / N‖ ≤ 1` for real wavenumber `k : ℝ`. -/
theorem norm_besselJ_add_besselErrorRx_div_le_one {N : ℕ} (hN : 0 < N) (k : ℝ) (θ : Fin N → ℝ)
    (ρ φ : ℝ) :
    ‖Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) + besselErrorRx (k : ℂ) θ ρ φ / (N : ℂ)‖ ≤ 1 := by
  let r : EuclideanSpace ℝ (Fin 2) := ρ • unitCircleVec φ
  have hpolar : r - (0 : EuclideanSpace ℝ (Fin 2)) = ρ • unitCircleVec φ := sub_zero r
  rw [show ((k * ρ : ℝ) : ℂ) = (k : ℂ) * (ρ : ℂ) by push_cast; rfl,
    besselJ_add_besselErrorRx_div hN (k : ℂ) θ hpolar, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ n : Fin N, Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - 0⟫_ℝ : ℝ) : ℂ))‖ ≤
        (N : ℝ) := by
    calc ‖∑ n : Fin N, Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - 0⟫_ℝ : ℝ) : ℂ))‖
        ≤ ∑ n : Fin N,
            ‖Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - 0⟫_ℝ : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _ : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show I * (k : ℂ) * ((⟪unitCircleVec (θ n), r - 0⟫_ℝ : ℝ) : ℂ) =
              ((k * ⟪unitCircleVec (θ n), r - 0⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (N : ℝ)⁻¹ * ‖∑ n : Fin N, _‖
      ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- Triangle-inequality bound `‖J_0(k ρ) + E_TX / M‖ ≤ 1` for real wavenumber `k : ℝ`. -/
theorem norm_besselJ_add_besselErrorTx_div_le_one {M : ℕ} (hM : 0 < M) (k : ℝ) (ϑ : Fin M → ℝ)
    (ρ φ : ℝ) :
    ‖Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) + besselErrorTx (k : ℂ) ϑ ρ φ / (M : ℂ)‖ ≤ 1 := by
  simpa only [besselErrorTx_def, besselErrorRx_def] using
    norm_besselJ_add_besselErrorRx_div_le_one hM k ϑ ρ φ

/-- Exact receiver-side far-field Bessel-series projection identity on the lossless plane-wave
model. -/
theorem norm_noiseProjLeft_farField_sq_eq_bessel {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    {rStar r : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    ‖noiseProjLeft (farFieldMatrix c (k : ℂ) θ ϑ rStar) (farFieldRxTestVec (k : ℂ) θ r)‖ ^ 2 =
      1 - ‖Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) + besselErrorRx (k : ℂ) θ ρ φ / (N : ℂ)‖ ^ 2 := by
  rw [norm_noiseProjLeft_farField_sq_eq_inner hN hM hc (k : ℂ) θ ϑ rStar r,
    norm_farFieldRxVec_ofReal, norm_farFieldRxVec_ofReal, inner_farFieldRxVec_ofReal,
    Real.sq_sqrt (Nat.cast_nonneg N), ← sq,
    show ((k * ρ : ℝ) : ℂ) = (k : ℂ) * (ρ : ℂ) by push_cast; rfl,
    besselJ_add_besselErrorRx_div hN (k : ℂ) θ hpolar, norm_mul, norm_inv, Complex.norm_natCast,
    mul_pow, inv_pow, div_eq_inv_mul]

/-- Exact transmitter-side far-field Bessel-series projection identity on the lossless plane-wave
model. -/
theorem norm_noiseProjRight_farField_sq_eq_bessel {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    {rStar r : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    ‖noiseProjRight (farFieldMatrix c (k : ℂ) θ ϑ rStar) (farFieldTxTestVec (k : ℂ) ϑ r)‖ ^ 2 =
      1 - ‖Complex.besselJ 0 ((k * ρ : ℝ) : ℂ) + besselErrorTx (k : ℂ) ϑ ρ φ / (M : ℂ)‖ ^ 2 := by
  rw [norm_noiseProjRight_farField_sq_eq_inner hN hM hc (k : ℂ) θ ϑ rStar r,
    norm_farFieldTxConjVec_ofReal, norm_farFieldTxConjVec_ofReal, inner_farFieldTxConjVec_ofReal,
    Real.sq_sqrt (Nat.cast_nonneg M), ← sq,
    show ((k * ρ : ℝ) : ℂ) = (k : ℂ) * (ρ : ℂ) by push_cast; rfl,
    besselJ_add_besselErrorTx_div hM (k : ℂ) ϑ hpolar]
  have hconj :
      star (∑ m : Fin M,
          Complex.exp (I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ))) =
        ∑ m : Fin M,
          Complex.exp (-I * (k : ℂ) * ((⟪unitCircleVec (ϑ m), r - rStar⟫_ℝ : ℝ) : ℂ)) := by
    change starRingEnd ℂ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [← hconj, norm_mul, norm_star, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
    div_eq_inv_mul]

/-- Exact Bessel-series identity for the combined MUSIC indicator on the lossless plane-wave
far-field model. -/
theorem farField_musicIndicator_eq_imagingFunc {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    {rStar r : EuclideanSpace ℝ (Fin 2)} {ρ φ : ℝ}
    (hpolar : r - rStar = ρ • unitCircleVec φ) :
    2⁻¹ *
        ((‖noiseProjLeft (farFieldMatrix c (k : ℂ) θ ϑ rStar)
            (farFieldRxTestVec (k : ℂ) θ r)‖)⁻¹ +
          (‖noiseProjRight (farFieldMatrix c (k : ℂ) θ ϑ rStar)
            (farFieldTxTestVec (k : ℂ) ϑ r)‖)⁻¹) =
      imagingFunc (k : ℂ) θ ϑ ρ φ := by
  have hL :
      ‖noiseProjLeft (farFieldMatrix c (k : ℂ) θ ϑ rStar) (farFieldRxTestVec (k : ℂ) θ r)‖ =
        Real.sqrt
          (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
            besselErrorRx (k : ℂ) θ ρ φ / (N : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_noiseProjLeft_farField_sq_eq_bessel hN hM hc k θ ϑ hpolar]
    push_cast; rfl
  have hR :
      ‖noiseProjRight (farFieldMatrix c (k : ℂ) θ ϑ rStar) (farFieldTxTestVec (k : ℂ) ϑ r)‖ =
        Real.sqrt
          (1 - ‖Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) +
            besselErrorTx (k : ℂ) ϑ ρ φ / (M : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_noiseProjRight_farField_sq_eq_bessel hN hM hc k θ ϑ hpolar]
    push_cast; rfl
  rw [imagingFunc_def, imagingFuncRx_def, imagingFuncTx_def, hL, hR]

end FarFieldModel

/-! ### Quantitative `O(R⁻¹)` convergence of the Hankel MUSIC function (Theorem `StructureImaging`)
-/

/-- Circular bistatic antenna array of radius `R` with receiver angles `θ` and transmitter
angles `ϑ`. -/
def circularArray {N M : ℕ} (R : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) : BistaticArray N M where
  rxPos n := R • unitCircleVec (θ n)
  txPos m := R • unitCircleVec (ϑ m)

@[simp, grind =]
theorem circularArray_rxPos {N M : ℕ} (R : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (n : Fin N) :
    (circularArray R θ ϑ).rxPos n = R • unitCircleVec (θ n) := rfl

@[simp, grind =]
theorem circularArray_txPos {N M : ℕ} (R : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (m : Fin M) :
    (circularArray R θ ϑ).txPos m = R • unitCircleVec (ϑ m) := rfl

/-- Any `circularArray R θ ϑ` with `0 < R` satisfies `BistaticArray.OnCircle R θ ϑ`. -/
theorem circularArray_onCircle {N M : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) :
    (circularArray R θ ϑ).OnCircle R θ ϑ :=
  ⟨hR, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def farFieldKernelPrefactor (k R : ℝ) : ℂ :=
  ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) * Complex.exp (-I * ((k * R : ℝ) : ℂ))

private lemma norm_farFieldKernelPrefactor {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    ‖farFieldKernelPrefactor k R‖ = Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi * R)) := by
  rw [farFieldKernelPrefactor, norm_mul, norm_div,
    show (-1 + I : ℂ) = ((-1 : ℝ) : ℂ) + (1 : ℝ) * I by simp,
    Complex.norm_add_mul_I, show ‖(4 * (Real.sqrt (k * Real.pi * R) : ℂ))‖ =
      4 * Real.sqrt (k * Real.pi * R) by
        rw [show (4 * (Real.sqrt (k * Real.pi * R) : ℂ)) =
            ((4 * Real.sqrt (k * Real.pi * R) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    show -I * ((k * R : ℝ) : ℂ) = ((-(k * R) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  norm_num

private lemma farFieldKernelPrefactor_ne_zero {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    farFieldKernelPrefactor k R ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_farFieldKernelPrefactor hk hR]
  positivity

private lemma norm_unitNormalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) {ε : ℝ} (huv : ‖v - u‖ ≤ ε) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖u‖⁻¹ : ℝ) : ℂ) • u‖ ≤ 2 * ε / ‖u‖ := by
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsplit :
      ((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖u‖⁻¹ : ℝ) : ℂ) • u =
        ((‖u‖⁻¹ : ℝ) : ℂ) • (v - u) +
          (((‖u‖ - ‖v‖) / ‖u‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
    have hr1 : ((‖u‖ - ‖v‖) / ‖u‖ : ℝ) * ‖v‖⁻¹ = ‖v‖⁻¹ - ‖u‖⁻¹ := by
      field_simp [hu0, hv0]
    rw [smul_smul, ← Complex.ofReal_mul, hr1, Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  have hunit : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hv0]
  have htri :
      ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖u‖⁻¹ : ℝ) : ℂ) • u‖ ≤
        ‖((‖u‖⁻¹ : ℝ) : ℂ) • (v - u)‖ +
          ‖(((‖u‖ - ‖v‖) / ‖u‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  calc ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖u‖⁻¹ : ℝ) : ℂ) • u‖
      ≤ ‖((‖u‖⁻¹ : ℝ) : ℂ) • (v - u)‖ +
          ‖(((‖u‖ - ‖v‖) / ‖u‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ := htri
    _ = ‖u‖⁻¹ * ‖v - u‖ + |‖u‖ - ‖v‖| / ‖u‖ := by
        rw [norm_smul, norm_smul, hunit, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          abs_div, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖u‖⁻¹ * ε + ε / ‖u‖ := by
        gcongr
        exact (abs_norm_sub_norm_le u v).trans (by simpa [norm_sub_rev] using huv)
    _ = 2 * ε / ‖u‖ := by ring

private lemma abs_norm_sub_proj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u₁ u₂ f₁ f₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) :
    |‖f₁ - ⟪u₁, f₁⟫_ℂ • u₁‖ - ‖f₂ - ⟪u₂, f₂⟫_ℂ • u₂‖| ≤
      2 * ‖u₁ - u₂‖ + 2 * ‖f₁ - f₂‖ := by
  have hinner :
      ‖⟪u₁, f₁⟫_ℂ • u₁ - ⟪u₂, f₂⟫_ℂ • u₂‖ ≤ 2 * ‖u₁ - u₂‖ + ‖f₁ - f₂‖ := by
    have hsplit :
        ⟪u₁, f₁⟫_ℂ • u₁ - ⟪u₂, f₂⟫_ℂ • u₂ =
          ⟪u₁ - u₂, f₁⟫_ℂ • u₁ + ⟪u₂, f₁ - f₂⟫_ℂ • u₁ + ⟪u₂, f₂⟫_ℂ • (u₁ - u₂) := by
      rw [inner_sub_left, inner_sub_right, sub_smul, sub_smul]
      module
    have h1 : ‖⟪u₁ - u₂, f₁⟫_ℂ • u₁‖ ≤ ‖u₁ - u₂‖ := by
      rw [norm_smul, hu₁, mul_one]
      exact (norm_inner_le_norm (u₁ - u₂) f₁).trans_eq (by rw [hf₁, mul_one])
    have h2 : ‖⟪u₂, f₁ - f₂⟫_ℂ • u₁‖ ≤ ‖f₁ - f₂‖ := by
      rw [norm_smul, hu₁, mul_one]
      exact (norm_inner_le_norm u₂ (f₁ - f₂)).trans_eq (by rw [hu₂, one_mul])
    have h3 : ‖⟪u₂, f₂⟫_ℂ • (u₁ - u₂)‖ ≤ ‖u₁ - u₂‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((norm_inner_le_norm u₂ f₂).trans_eq (by rw [hu₂, hf₂, mul_one]))
    calc ‖⟪u₁, f₁⟫_ℂ • u₁ - ⟪u₂, f₂⟫_ℂ • u₂‖
        ≤ ‖⟪u₁ - u₂, f₁⟫_ℂ • u₁ + ⟪u₂, f₁ - f₂⟫_ℂ • u₁‖ + ‖⟪u₂, f₂⟫_ℂ • (u₁ - u₂)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (‖⟪u₁ - u₂, f₁⟫_ℂ • u₁‖ + ‖⟪u₂, f₁ - f₂⟫_ℂ • u₁‖) + ‖⟪u₂, f₂⟫_ℂ • (u₁ - u₂)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖u₁ - u₂‖ + ‖f₁ - f₂‖ + ‖u₁ - u₂‖ := add_le_add (add_le_add h1 h2) h3
      _ = 2 * ‖u₁ - u₂‖ + ‖f₁ - f₂‖ := by ring
  have hdiff :
      ‖(f₁ - ⟪u₁, f₁⟫_ℂ • u₁) - (f₂ - ⟪u₂, f₂⟫_ℂ • u₂)‖ ≤
        2 * ‖u₁ - u₂‖ + 2 * ‖f₁ - f₂‖ := by
    have hrew :
        (f₁ - ⟪u₁, f₁⟫_ℂ • u₁) - (f₂ - ⟪u₂, f₂⟫_ℂ • u₂) =
          (f₁ - f₂) - (⟪u₁, f₁⟫_ℂ • u₁ - ⟪u₂, f₂⟫_ℂ • u₂) := by abel
    calc ‖(f₁ - ⟪u₁, f₁⟫_ℂ • u₁) - (f₂ - ⟪u₂, f₂⟫_ℂ • u₂)‖
        ≤ ‖f₁ - f₂‖ + ‖⟪u₁, f₁⟫_ℂ • u₁ - ⟪u₂, f₂⟫_ℂ • u₂‖ := by
          rw [hrew]; exact norm_sub_le _ _
      _ ≤ ‖f₁ - f₂‖ + (2 * ‖u₁ - u₂‖ + ‖f₁ - f₂‖) := by gcongr
      _ = 2 * ‖u₁ - u₂‖ + 2 * ‖f₁ - f₂‖ := by ring
  exact (abs_norm_sub_norm_le _ _).trans hdiff

private lemma norm_sub_proj_eq_rotated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u f : E) (ω : ℂ) (hω : ‖ω‖ = 1) :
    ‖f - ⟪u, f⟫_ℂ • u‖ = ‖(ω • f) - ⟪ω • u, ω • f⟫_ℂ • (ω • u)‖ := by
  have hω_mul : ω * star ω = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hω] using Complex.mul_conj ω
  have h2 : (ω • f) - ⟪ω • u, ω • f⟫_ℂ • (ω • u) = ω • (f - ⟪u, f⟫_ℂ • u) := by
    rw [inner_smul_left, inner_smul_right, smul_smul, smul_sub, smul_smul]
    congr 1; congr 1
    calc starRingEnd ℂ ω * (ω * ⟪u, f⟫_ℂ) * ω
        = (ω * star ω) * (ω * ⟪u, f⟫_ℂ) := by rw [starRingEnd_apply]; ring
      _ = ω * ⟪u, f⟫_ℂ := by rw [hω_mul, one_mul]
  rw [h2, norm_smul, hω, one_mul]

private lemma norm_sub_proj_perturbation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} (hN : 0 < N) {c0 : ℂ} (hc0 : c0 ≠ 0) {u u_ff f f_ff : E}
    (hu_ff : ‖u_ff‖ = Real.sqrt N) (hf_ff : ‖f_ff‖ = Real.sqrt N)
    {ε : ℝ} (hε : ε / Real.sqrt N ≤ 1 / 2)
    (hu_bd : ‖c0⁻¹ • u - u_ff‖ ≤ ε) (hf_bd : ‖c0⁻¹ • f - f_ff‖ ≤ ε) :
    u ≠ 0 ∧ f ≠ 0 ∧
      |‖((‖f‖⁻¹ : ℝ) : ℂ) • f -
            ⟪((‖u‖⁻¹ : ℝ) : ℂ) • u, ((‖f‖⁻¹ : ℝ) : ℂ) • f⟫_ℂ •
              (((‖u‖⁻¹ : ℝ) : ℂ) • u)‖ -
          ‖((‖f_ff‖⁻¹ : ℝ) : ℂ) • f_ff -
            ⟪((‖u_ff‖⁻¹ : ℝ) : ℂ) • u_ff, ((‖f_ff‖⁻¹ : ℝ) : ℂ) • f_ff⟫_ℂ •
              (((‖u_ff‖⁻¹ : ℝ) : ℂ) • u_ff)‖| ≤
        8 * (ε / Real.sqrt N) := by
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hu_ff_ne : u_ff ≠ 0 := fun h ↦ by simp [h] at hu_ff; linarith
  have hf_ff_ne : f_ff ≠ 0 := fun h ↦ by simp [h] at hf_ff; linarith
  have hu_s_ne : c0⁻¹ • u ≠ 0 := by
    intro h0
    have hnorm : Real.sqrt N = ‖c0⁻¹ • u - u_ff‖ := by rw [h0, zero_sub, norm_neg, hu_ff]
    have hle : Real.sqrt N ≤ Real.sqrt N / 2 := by
      calc Real.sqrt N = ‖c0⁻¹ • u - u_ff‖ := hnorm
        _ ≤ ε := hu_bd
        _ = Real.sqrt N * (ε / Real.sqrt N) := by field_simp [hsqrt.ne']
        _ ≤ Real.sqrt N * (1 / 2) := mul_le_mul_of_nonneg_left hε hsqrt.le
        _ = Real.sqrt N / 2 := by ring
    linarith
  have hf_s_ne : c0⁻¹ • f ≠ 0 := by
    intro h0
    have hnorm : Real.sqrt N = ‖c0⁻¹ • f - f_ff‖ := by rw [h0, zero_sub, norm_neg, hf_ff]
    have hle : Real.sqrt N ≤ Real.sqrt N / 2 := by
      calc Real.sqrt N = ‖c0⁻¹ • f - f_ff‖ := hnorm
        _ ≤ ε := hf_bd
        _ = Real.sqrt N * (ε / Real.sqrt N) := by field_simp [hsqrt.ne']
        _ ≤ Real.sqrt N * (1 / 2) := mul_le_mul_of_nonneg_left hε hsqrt.le
        _ = Real.sqrt N / 2 := by ring
    linarith
  have hu_ne : u ≠ 0 := fun h ↦ hu_s_ne (by simp [h])
  have hf_ne : f ≠ 0 := fun h ↦ hf_s_ne (by simp [h])
  refine ⟨hu_ne, hf_ne, ?_⟩
  have hunit_u :
      ‖((‖c0⁻¹ • u‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • u) - ((‖u_ff‖⁻¹ : ℝ) : ℂ) • u_ff‖ ≤
        2 * (ε / Real.sqrt N) := by
    have h := norm_unitNormalize_sub_le hu_ff_ne hu_s_ne hu_bd
    rw [hu_ff] at h ⊢
    exact h.trans_eq (mul_div_assoc 2 ε (Real.sqrt N))
  have hunit_f :
      ‖((‖c0⁻¹ • f‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • f) - ((‖f_ff‖⁻¹ : ℝ) : ℂ) • f_ff‖ ≤
        2 * (ε / Real.sqrt N) := by
    have h := norm_unitNormalize_sub_le hf_ff_ne hf_s_ne hf_bd
    rw [hf_ff] at h ⊢
    exact h.trans_eq (mul_div_assoc 2 ε (Real.sqrt N))
  let ω : ℂ := ((‖c0‖ : ℝ) : ℂ) * c0⁻¹
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_inv,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc0)]
  have hω_u :
      ((‖c0⁻¹ • u‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • u) = ω • (((‖u‖⁻¹ : ℝ) : ℂ) • u) := by
    rw [norm_smul, norm_inv, mul_inv_rev, inv_inv, Complex.ofReal_mul, smul_smul, smul_smul]
    congr 1; simp only [ω]; ring
  have hω_f :
      ((‖c0⁻¹ • f‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • f) = ω • (((‖f‖⁻¹ : ℝ) : ℂ) • f) := by
    rw [norm_smul, norm_inv, mul_inv_rev, inv_inv, Complex.ofReal_mul, smul_smul, smul_smul]
    congr 1; simp only [ω]; ring
  have hnorm1 : ‖((‖c0⁻¹ • u‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • u)‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_s_ne)]
  have hnorm2 : ‖((‖u_ff‖⁻¹ : ℝ) : ℂ) • u_ff‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ff_ne)]
  have hnorm3 : ‖((‖c0⁻¹ • f‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • f)‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf_s_ne)]
  have hnorm4 : ‖((‖f_ff‖⁻¹ : ℝ) : ℂ) • f_ff‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf_ff_ne)]
  have hproj := abs_norm_sub_proj_le hnorm1 hnorm2 hnorm3 hnorm4
  rw [norm_sub_proj_eq_rotated (((‖u‖⁻¹ : ℝ) : ℂ) • u) (((‖f‖⁻¹ : ℝ) : ℂ) • f) ω hω_norm,
    ← hω_u, ← hω_f]
  calc |‖((‖c0⁻¹ • f‖⁻¹ : ℝ) : ℂ) • (c0⁻¹ • f) - _‖ - ‖((‖f_ff‖⁻¹ : ℝ) : ℂ) • f_ff - _‖|
      ≤ 2 * (2 * (ε / Real.sqrt N)) + 2 * (2 * (ε / Real.sqrt N)) :=
        hproj.trans (add_le_add (mul_le_mul_of_nonneg_left hunit_u (by norm_num))
          (mul_le_mul_of_nonneg_left hunit_f (by norm_num)))
    _ = 8 * (ε / Real.sqrt N) := by ring

private lemma norm_inv_sub_farFieldRxVec_le {N M : ℕ} {k rMax : ℝ} (hk : 0 < k) (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (R : ℝ), R₀ ≤ R →
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ rMax →
        ‖(farFieldKernelPrefactor k R)⁻¹ •
            rxFieldVec (k : ℂ) (circularArray R θ ϑ) x -
          farFieldRxVec (k : ℂ) θ x‖ ≤ Real.sqrt N * C / R := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ :=
    Complex.exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le hk hr
  let C : ℝ := 4 * Real.sqrt (k * Real.pi) / Real.sqrt 2 * C₀
  refine ⟨R₀, hR₀, C, by positivity, fun θ ϑ R hR x hx ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have hcne : farFieldKernelPrefactor k R ≠ 0 := farFieldKernelPrefactor_ne_zero hk hRpos
  have hcnorm : ‖(farFieldKernelPrefactor k R)⁻¹‖ =
      4 * Real.sqrt (k * Real.pi) / Real.sqrt 2 * R ^ (1 / 2 : ℝ) := by
    rw [norm_inv, norm_farFieldKernelPrefactor hk hRpos, inv_div,
      show k * Real.pi * R = (k * Real.pi) * R by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow R]
    ring
  have hdiff_coord (n : Fin N) :
      ‖(farFieldKernelPrefactor k R)⁻¹ *
          rxFieldVec (k : ℂ) (circularArray R θ ϑ) x n -
        farFieldRxVec (k : ℂ) θ x n‖ ≤ C / R := by
    have hsplit :
        (farFieldKernelPrefactor k R)⁻¹ *
            rxFieldVec (k : ℂ) (circularArray R θ ϑ) x n -
          farFieldRxVec (k : ℂ) θ x n =
          (farFieldKernelPrefactor k R)⁻¹ *
            (incidentField (k : ℂ) (R • unitCircleVec (θ n)) x -
              farFieldKernelPrefactor k R * farFieldRxVec (k : ℂ) θ x n) := by
      rw [rxFieldVec_apply, circularArray_rxPos, mul_sub, inv_mul_cancel_left₀ hcne]
    have hpt := hbd R hR (unitCircleVec (θ n)) x (norm_unitCircleVec (θ n)) hx
    have hker :
        incidentField (k : ℂ) (R • unitCircleVec (θ n)) x -
          farFieldKernelPrefactor k R * farFieldRxVec (k : ℂ) θ x n =
          (I / 4) * Complex.hankelH2 0 ((k * ‖R • unitCircleVec (θ n) - x‖ : ℝ) : ℂ) -
            ((-1 + I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
              Complex.exp (-I * ((k * R : ℝ) : ℂ)) *
              Complex.exp (I * ((k * ⟪unitCircleVec (θ n), x⟫_ℝ : ℝ) : ℂ)) := by
      rw [incidentField_def, farFieldKernelPrefactor, farFieldRxVec_apply]
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [hsplit, norm_mul, hker, hcnorm]
    calc (4 * Real.sqrt (k * Real.pi) / Real.sqrt 2 * R ^ (1 / 2 : ℝ)) *
          ‖(I / 4) * Complex.hankelH2 0 ((k * ‖R • unitCircleVec (θ n) - x‖ : ℝ) : ℂ) - _‖
        ≤ (4 * Real.sqrt (k * Real.pi) / Real.sqrt 2 * R ^ (1 / 2 : ℝ)) *
            (C₀ * R ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = C * (R ^ (1 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ))) := by simp only [C]; ring
      _ = C * R ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hRpos]; congr 2; norm_num
      _ = C / R := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [EuclideanSpace.norm_eq]
  have hsum_le :
      ∑ n : Fin N,
          ‖((farFieldKernelPrefactor k R)⁻¹ •
              rxFieldVec (k : ℂ) (circularArray R θ ϑ) x -
            farFieldRxVec (k : ℂ) θ x) n‖ ^ 2 ≤
        (N : ℝ) * (C / R) ^ 2 := by
    calc ∑ n : Fin N,
            ‖((farFieldKernelPrefactor k R)⁻¹ •
                rxFieldVec (k : ℂ) (circularArray R θ ϑ) x -
              farFieldRxVec (k : ℂ) θ x) n‖ ^ 2
        ≤ ∑ _ : Fin N, (C / R) ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hdiff_coord n) 2
      _ = (N : ℝ) * (C / R) ^ 2 := by simp
  calc Real.sqrt (∑ n : Fin N, _)
      ≤ Real.sqrt ((N : ℝ) * (C / R) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt N * (C / R) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (div_nonneg (by positivity) hRpos.le)]
    _ = Real.sqrt N * C / R := by ring

private lemma norm_inv_sub_farFieldTxConjVec_le {N M : ℕ} {k rMax : ℝ} (hk : 0 < k)
    (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (R : ℝ), R₀ ≤ R →
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ rMax →
        ‖(star (farFieldKernelPrefactor k R))⁻¹ •
            txFieldConjVec (k : ℂ) (circularArray R θ ϑ) x -
          farFieldTxConjVec (k : ℂ) ϑ x‖ ≤ Real.sqrt M * C / R := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ := norm_inv_sub_farFieldRxVec_le (N := M) (M := N) hk hr
  refine ⟨R₀, hR₀, C, hC, fun θ ϑ R hR x hx ↦ ?_⟩
  have hrx := hbd ϑ θ R hR x hx
  have heq :
      ‖(star (farFieldKernelPrefactor k R))⁻¹ •
          txFieldConjVec (k : ℂ) (circularArray R θ ϑ) x -
        farFieldTxConjVec (k : ℂ) ϑ x‖ =
        ‖(farFieldKernelPrefactor k R)⁻¹ •
            rxFieldVec (k : ℂ) (circularArray R ϑ θ) x -
          farFieldRxVec (k : ℂ) ϑ x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcoord :
        ((star (farFieldKernelPrefactor k R))⁻¹ •
            txFieldConjVec (k : ℂ) (circularArray R θ ϑ) x -
          farFieldTxConjVec (k : ℂ) ϑ x) m =
          star (((farFieldKernelPrefactor k R)⁻¹ •
              rxFieldVec (k : ℂ) (circularArray R ϑ θ) x -
            farFieldRxVec (k : ℂ) ϑ x) m) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, txFieldConjVec_apply,
        circularArray_txPos, farFieldTxConjVec_apply, rxFieldVec_apply, circularArray_rxPos,
        farFieldRxVec_apply, star_sub, star_mul, star_inv₀, mul_comm]
    rw [hcoord, norm_star]
  rw [heq]
  exact hrx

/-- **Receiver Hankel noise-projection asymptotic**: for a lossless physical background
(`k = bg.realWavenumber > 0`), physical anomaly with nonzero contrast, `0 < N`, `0 < M`, and
bounded region `‖r_★‖, ‖r‖ ≤ rMax`, the exact Hankel receiver noise-projection norm converges to
`√(1 - |J_0(k |r - r_★|) + E_RX / N|²)` at explicit rate `O(R⁻¹)` as `R → ∞`. -/
theorem norm_noiseProjLeft_born_sub_bessel_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) {rMax : ℝ} (hr : ‖anom.center‖ ≤ rMax) :
    ∃ R₁ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₁ ≤ R →
      ∀ r : EuclideanSpace ℝ (Fin 2), ‖r‖ ≤ rMax →
        ∀ {ρ φ : ℝ}, r - anom.center = ρ • unitCircleVec φ →
          |‖noiseProjLeft (bornScatteringMatrix bg anom (circularArray R θ ϑ))
                (rxTestVec bg.wavenumber (circularArray R θ ϑ) r)‖ -
              Real.sqrt
                (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
                  besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ ^ 2)| ≤
            C / R := by
  have hk_pos : 0 < bg.realWavenumber := bg.realWavenumber_pos hbg
  have hrMax_nonneg : 0 ≤ rMax := (norm_nonneg _).trans hr
  obtain ⟨R₀, hR₀, C₀, hC₀, hrx_bd⟩ :=
    norm_inv_sub_farFieldRxVec_le (N := N) (M := M) hk_pos hrMax_nonneg
  obtain ⟨R₀', hR₀', C₀', hC₀', htx_bd⟩ :=
    norm_inv_sub_farFieldTxConjVec_le (N := N) (M := M) hk_pos hrMax_nonneg
  let R₁ : ℝ := max (max R₀ R₀') (max (2 * C₀ + 1) (2 * C₀' + 1))
  refine ⟨R₁, le_trans hR₀ (le_trans (le_max_left _ _) (le_max_left _ _)), 8 * C₀,
    by positivity, fun R hR r hrr ρ φ hpolar ↦ ?_⟩
  have hR_R₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR_R₀' : R₀' ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR_C₀ : 2 * C₀ + 1 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hR_C₀' : 2 * C₀' + 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hR_pos : 0 < R := by linarith
  have hk_eq : bg.wavenumber = (bg.realWavenumber : ℂ) :=
    bg.wavenumber_eq_realWavenumber hbg hloss
  have hc_ne : farFieldKernelPrefactor bg.realWavenumber R ≠ 0 :=
    farFieldKernelPrefactor_ne_zero hk_pos hR_pos
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hC₀_half : Real.sqrt N * C₀ / R / Real.sqrt N ≤ 1 / 2 := by
    rw [show Real.sqrt N * C₀ / R / Real.sqrt N = C₀ / R by field_simp [hsqrtN.ne'],
      div_le_iff₀ hR_pos]
    linarith
  have hC₀'_half : Real.sqrt M * C₀' / R / Real.sqrt M ≤ 1 / 2 := by
    rw [show Real.sqrt M * C₀' / R / Real.sqrt M = C₀' / R by field_simp [hsqrtM.ne'],
      div_le_iff₀ hR_pos]
    linarith
  let arr := circularArray R θ ϑ
  have hrx_p := norm_sub_proj_perturbation hN hc_ne
    (norm_farFieldRxVec_ofReal bg.realWavenumber θ anom.center)
    (norm_farFieldRxVec_ofReal bg.realWavenumber θ r) hC₀_half
    (by simpa [hk_eq, arr] using hrx_bd θ ϑ R hR_R₀ anom.center hr)
    (by simpa [hk_eq, arr] using hrx_bd θ ϑ R hR_R₀ r hrr)
  have htx_p := norm_sub_proj_perturbation hM (star_ne_zero.mpr hc_ne)
    (norm_farFieldTxConjVec_ofReal bg.realWavenumber ϑ anom.center)
    (norm_farFieldTxConjVec_ofReal bg.realWavenumber ϑ r) hC₀'_half
    (by simpa [hk_eq, arr] using htx_bd θ ϑ R hR_R₀' anom.center hr)
    (by simpa [hk_eq, arr] using htx_bd θ ϑ R hR_R₀' r hrr)
  have hbf : bornFactor bg anom ≠ 0 := bornFactor_ne_zero hbg hanom hcon
  have hleft_eq :
      ‖noiseProjLeft (bornScatteringMatrix bg anom arr) (rxTestVec bg.wavenumber arr r)‖ =
        ‖((‖rxFieldVec bg.wavenumber arr r‖⁻¹ : ℝ) : ℂ) • rxFieldVec bg.wavenumber arr r -
            ⟪((‖rxFieldVec bg.wavenumber arr anom.center‖⁻¹ : ℝ) : ℂ) •
                rxFieldVec bg.wavenumber arr anom.center,
              ((‖rxFieldVec bg.wavenumber arr r‖⁻¹ : ℝ) : ℂ) •
                rxFieldVec bg.wavenumber arr r⟫_ℂ •
              (((‖rxFieldVec bg.wavenumber arr anom.center‖⁻¹ : ℝ) : ℂ) •
                rxFieldVec bg.wavenumber arr anom.center)‖ := by
    rw [noiseProjLeft_eq_sub_rankOne (toEuclideanLin_bornScatteringMatrix bg anom arr)
      hbf (by rw [hk_eq]; exact hrx_p.1) (by rw [hk_eq]; exact htx_p.1), sub_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, rxTestVec_def]
  have hff_eq :
      ‖noiseProjLeft (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ) θ ϑ anom.center)
            (farFieldRxTestVec (bg.realWavenumber : ℂ) θ r)‖ =
        ‖((‖farFieldRxVec (bg.realWavenumber : ℂ) θ r‖⁻¹ : ℝ) : ℂ) •
              farFieldRxVec (bg.realWavenumber : ℂ) θ r -
            ⟪((‖farFieldRxVec (bg.realWavenumber : ℂ) θ anom.center‖⁻¹ : ℝ) : ℂ) •
                farFieldRxVec (bg.realWavenumber : ℂ) θ anom.center,
              ((‖farFieldRxVec (bg.realWavenumber : ℂ) θ r‖⁻¹ : ℝ) : ℂ) •
                farFieldRxVec (bg.realWavenumber : ℂ) θ r⟫_ℂ •
              (((‖farFieldRxVec (bg.realWavenumber : ℂ) θ anom.center‖⁻¹ : ℝ) : ℂ) •
                farFieldRxVec (bg.realWavenumber : ℂ) θ anom.center)‖ := by
    rw [noiseProjLeft_eq_sub_rankOne (toEuclideanLin_farFieldMatrix (1 : ℂ) _ θ ϑ anom.center)
      one_ne_zero (farFieldRxVec_ne_zero hN _ θ anom.center)
      (farFieldTxConjVec_ne_zero hM _ ϑ anom.center),
      sub_apply, ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply,
      farFieldRxTestVec_def]
  have hff_bessel :
      ‖noiseProjLeft (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ) θ ϑ anom.center)
            (farFieldRxTestVec (bg.realWavenumber : ℂ) θ r)‖ =
        Real.sqrt
          (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
            besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_noiseProjLeft_farField_sq_eq_bessel hN hM one_ne_zero bg.realWavenumber θ ϑ hpolar,
      hk_eq]
    push_cast; rfl
  rw [hleft_eq, ← hff_bessel, hff_eq, hk_eq]
  calc |‖_‖ - ‖_‖|
      ≤ 8 * (Real.sqrt N * C₀ / R / Real.sqrt N) := hrx_p.2.2
    _ = 8 * C₀ / R := by field_simp [hsqrtN.ne']

/-- **Transmitter Hankel noise-projection asymptotic**: for a lossless physical background
(`k = bg.realWavenumber > 0`), physical anomaly with nonzero contrast, `0 < N`, `0 < M`, and
bounded region `‖r_★‖, ‖r‖ ≤ rMax`, the exact Hankel transmitter noise-projection norm converges
to `√(1 - |J_0(k |r - r_★|) + E_TX / M|²)` at explicit rate `O(R⁻¹)` as `R → ∞`. -/
theorem norm_noiseProjRight_born_sub_bessel_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) {rMax : ℝ} (hr : ‖anom.center‖ ≤ rMax) :
    ∃ R₁ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₁ ≤ R →
      ∀ r : EuclideanSpace ℝ (Fin 2), ‖r‖ ≤ rMax →
        ∀ {ρ φ : ℝ}, r - anom.center = ρ • unitCircleVec φ →
          |‖noiseProjRight (bornScatteringMatrix bg anom (circularArray R θ ϑ))
                (txTestVec bg.wavenumber (circularArray R θ ϑ) r)‖ -
              Real.sqrt
                (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
                  besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ ^ 2)| ≤
            C / R := by
  have hk_pos : 0 < bg.realWavenumber := bg.realWavenumber_pos hbg
  have hrMax_nonneg : 0 ≤ rMax := (norm_nonneg _).trans hr
  obtain ⟨R₀, hR₀, C₀, hC₀, hrx_bd⟩ :=
    norm_inv_sub_farFieldRxVec_le (N := N) (M := M) hk_pos hrMax_nonneg
  obtain ⟨R₀', hR₀', C₀', hC₀', htx_bd⟩ :=
    norm_inv_sub_farFieldTxConjVec_le (N := N) (M := M) hk_pos hrMax_nonneg
  let R₁ : ℝ := max (max R₀ R₀') (max (2 * C₀ + 1) (2 * C₀' + 1))
  refine ⟨R₁, le_trans hR₀ (le_trans (le_max_left _ _) (le_max_left _ _)), 8 * C₀',
    by positivity, fun R hR r hrr ρ φ hpolar ↦ ?_⟩
  have hR_R₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR_R₀' : R₀' ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hR_C₀ : 2 * C₀ + 1 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hR_C₀' : 2 * C₀' + 1 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hR_pos : 0 < R := by linarith
  have hk_eq : bg.wavenumber = (bg.realWavenumber : ℂ) :=
    bg.wavenumber_eq_realWavenumber hbg hloss
  have hc_ne : farFieldKernelPrefactor bg.realWavenumber R ≠ 0 :=
    farFieldKernelPrefactor_ne_zero hk_pos hR_pos
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hC₀_half : Real.sqrt N * C₀ / R / Real.sqrt N ≤ 1 / 2 := by
    rw [show Real.sqrt N * C₀ / R / Real.sqrt N = C₀ / R by field_simp [hsqrtN.ne'],
      div_le_iff₀ hR_pos]
    linarith
  have hC₀'_half : Real.sqrt M * C₀' / R / Real.sqrt M ≤ 1 / 2 := by
    rw [show Real.sqrt M * C₀' / R / Real.sqrt M = C₀' / R by field_simp [hsqrtM.ne'],
      div_le_iff₀ hR_pos]
    linarith
  let arr := circularArray R θ ϑ
  have hrx_p := norm_sub_proj_perturbation hN hc_ne
    (norm_farFieldRxVec_ofReal bg.realWavenumber θ anom.center)
    (norm_farFieldRxVec_ofReal bg.realWavenumber θ r) hC₀_half
    (by simpa [hk_eq, arr] using hrx_bd θ ϑ R hR_R₀ anom.center hr)
    (by simpa [hk_eq, arr] using hrx_bd θ ϑ R hR_R₀ r hrr)
  have htx_p := norm_sub_proj_perturbation hM (star_ne_zero.mpr hc_ne)
    (norm_farFieldTxConjVec_ofReal bg.realWavenumber ϑ anom.center)
    (norm_farFieldTxConjVec_ofReal bg.realWavenumber ϑ r) hC₀'_half
    (by simpa [hk_eq, arr] using htx_bd θ ϑ R hR_R₀' anom.center hr)
    (by simpa [hk_eq, arr] using htx_bd θ ϑ R hR_R₀' r hrr)
  have hbf : bornFactor bg anom ≠ 0 := bornFactor_ne_zero hbg hanom hcon
  have hright_eq :
      ‖noiseProjRight (bornScatteringMatrix bg anom arr) (txTestVec bg.wavenumber arr r)‖ =
        ‖((‖txFieldConjVec bg.wavenumber arr r‖⁻¹ : ℝ) : ℂ) •
              txFieldConjVec bg.wavenumber arr r -
            ⟪((‖txFieldConjVec bg.wavenumber arr anom.center‖⁻¹ : ℝ) : ℂ) •
                txFieldConjVec bg.wavenumber arr anom.center,
              ((‖txFieldConjVec bg.wavenumber arr r‖⁻¹ : ℝ) : ℂ) •
                txFieldConjVec bg.wavenumber arr r⟫_ℂ •
              (((‖txFieldConjVec bg.wavenumber arr anom.center‖⁻¹ : ℝ) : ℂ) •
                txFieldConjVec bg.wavenumber arr anom.center)‖ := by
    rw [noiseProjRight_eq_sub_rankOne (toEuclideanLin_bornScatteringMatrix bg anom arr)
      hbf (by rw [hk_eq]; exact hrx_p.1) (by rw [hk_eq]; exact htx_p.1), sub_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, txTestVec_def,
      ← norm_txFieldConjVec]
  have hff_eq :
      ‖noiseProjRight (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ) θ ϑ anom.center)
            (farFieldTxTestVec (bg.realWavenumber : ℂ) ϑ r)‖ =
        ‖((‖farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ r‖⁻¹ : ℝ) : ℂ) •
              farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ r -
            ⟪((‖farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ anom.center‖⁻¹ : ℝ) : ℂ) •
                farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ anom.center,
              ((‖farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ r‖⁻¹ : ℝ) : ℂ) •
                farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ r⟫_ℂ •
              (((‖farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ anom.center‖⁻¹ : ℝ) : ℂ) •
                farFieldTxConjVec (bg.realWavenumber : ℂ) ϑ anom.center)‖ := by
    rw [noiseProjRight_eq_sub_rankOne (toEuclideanLin_farFieldMatrix (1 : ℂ) _ θ ϑ anom.center)
      one_ne_zero (farFieldRxVec_ne_zero hN _ θ anom.center)
      (farFieldTxConjVec_ne_zero hM _ ϑ anom.center),
      sub_apply, ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply,
      farFieldTxTestVec_def]
  have hff_bessel :
      ‖noiseProjRight (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ) θ ϑ anom.center)
            (farFieldTxTestVec (bg.realWavenumber : ℂ) ϑ r)‖ =
        Real.sqrt
          (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
            besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_noiseProjRight_farField_sq_eq_bessel hN hM one_ne_zero bg.realWavenumber θ ϑ hpolar,
      hk_eq]
    push_cast; rfl
  rw [hright_eq, ← hff_bessel, hff_eq, hk_eq]
  calc |‖_‖ - ‖_‖|
      ≤ 8 * (Real.sqrt M * C₀' / R / Real.sqrt M) := htx_p.2.2
    _ = 8 * C₀' / R := by field_simp [hsqrtM.ne']

private lemma abs_inv_sub_inv_le_of_abs_sub_le {a b C R : ℝ} (hb : 0 < b)
    (hCR : C / R ≤ b / 2) (hab : |a - b| ≤ C / R) :
    |a⁻¹ - b⁻¹| ≤ (2 * C / b ^ 2) / R := by
  have ha_ge : b / 2 ≤ a := by linarith [(abs_le.mp hab).1]
  have ha_pos : 0 < a := by linarith
  have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha_pos.ne', hb.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos ha_pos hb), abs_sub_comm]
  calc |a - b| / (a * b)
      ≤ (C / R) / ((b / 2) * b) :=
        div_le_div₀ ((abs_nonneg _).trans hab) hab (by positivity)
          (mul_le_mul_of_nonneg_right ha_ge hb.le)
    _ = (2 * C / b ^ 2) / R := by ring

/-- **Receiver Hankel MUSIC imaging asymptotic**: away from far-field collinearity
(`‖J_0 + E_RX / N‖ < 1`), `rxMusicIndicator` converges to `imagingFuncRx` at rate `O(R⁻¹)`. -/
theorem abs_rxMusicIndicator_born_sub_imagingFuncRx_le {N M : ℕ} (hN : 1 < N) (hM : 1 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {ρ φ : ℝ} (hpolar : r - anom.center = ρ • unitCircleVec φ)
    (hlt : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ < 1) :
    ∃ R₂ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₂ ≤ R →
      |rxMusicIndicator (bornScatteringMatrix bg anom (circularArray R θ ϑ))
            bg.wavenumber (circularArray R θ ϑ) r -
          imagingFuncRx bg.wavenumber θ ρ φ| ≤
        C / R := by
  obtain ⟨R₁, hR₁, C₁, _, hbd⟩ := norm_noiseProjLeft_born_sub_bessel_le (Nat.zero_lt_of_lt hN)
    (Nat.zero_lt_of_lt hM) hbg hloss hanom hcon θ ϑ (le_max_left ‖anom.center‖ ‖r‖)
  let d := Real.sqrt (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
    besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr <| sub_pos.mpr <| by
    have hnn := norm_nonneg (Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ))
    simpa [one_pow] using sq_lt_sq' (by linarith) hlt
  let R₂ : ℝ := max R₁ (2 * C₁ / d + 1)
  refine ⟨R₂, le_trans hR₁ (le_max_left _ _), 2 * C₁ / d ^ 2, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [le_trans hR₁ (le_max_left R₁ (2 * C₁ / d + 1)), hR]
  have hCR : C₁ / R ≤ d / 2 := by
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * C₁ / d + 1 ≤ R := (le_max_right _ _).trans hR
    have h2d : 2 * C₁ / d ≤ R := by linarith
    nlinarith [(div_le_iff₀ hd_pos).mp h2d]
  rw [rxMusicIndicator_def, imagingFuncRx_def]
  exact abs_inv_sub_inv_le_of_abs_sub_le hd_pos hCR
    (hbd R ((le_max_left _ _).trans hR) r (le_max_right _ _) hpolar)

/-- **Transmitter Hankel MUSIC imaging asymptotic**: away from far-field collinearity
(`‖J_0 + E_TX / M‖ < 1`), `txMusicIndicator` converges to `imagingFuncTx` at rate `O(R⁻¹)`. -/
theorem abs_txMusicIndicator_born_sub_imagingFuncTx_le {N M : ℕ} (hN : 1 < N) (hM : 1 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {ρ φ : ℝ} (hpolar : r - anom.center = ρ • unitCircleVec φ)
    (hlt : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ < 1) :
    ∃ R₂ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₂ ≤ R →
      |txMusicIndicator (bornScatteringMatrix bg anom (circularArray R θ ϑ))
            bg.wavenumber (circularArray R θ ϑ) r -
          imagingFuncTx bg.wavenumber ϑ ρ φ| ≤
        C / R := by
  obtain ⟨R₁, hR₁, C₁, _, hbd⟩ := norm_noiseProjRight_born_sub_bessel_le (Nat.zero_lt_of_lt hN)
    (Nat.zero_lt_of_lt hM) hbg hloss hanom hcon θ ϑ (le_max_left ‖anom.center‖ ‖r‖)
  let d := Real.sqrt (1 - ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
    besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr <| sub_pos.mpr <| by
    have hnn := norm_nonneg (Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ))
    simpa [one_pow] using sq_lt_sq' (by linarith) hlt
  let R₂ : ℝ := max R₁ (2 * C₁ / d + 1)
  refine ⟨R₂, le_trans hR₁ (le_max_left _ _), 2 * C₁ / d ^ 2, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [le_trans hR₁ (le_max_left R₁ (2 * C₁ / d + 1)), hR]
  have hCR : C₁ / R ≤ d / 2 := by
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * C₁ / d + 1 ≤ R := (le_max_right _ _).trans hR
    have h2d : 2 * C₁ / d ≤ R := by linarith
    nlinarith [(div_le_iff₀ hd_pos).mp h2d]
  rw [txMusicIndicator_def, imagingFuncTx_def]
  exact abs_inv_sub_inv_le_of_abs_sub_le hd_pos hCR
    (hbd R ((le_max_left _ _).trans hR) r (le_max_right _ _) hpolar)

/-- Combined Hankel MUSIC imaging function asymptotic: when `1 < N`, `1 < M`, and away from
far-field collinearity (`‖J_0 + E_RX / N‖ < 1` and `‖J_0 + E_TX / M‖ < 1`), `musicIndicator`
converges to `imagingFunc = (F_RX + F_TX) / 2` at explicit rate `O(R⁻¹)`. -/
theorem abs_musicIndicator_born_sub_imagingFunc_le {N M : ℕ} (hN : 1 < N) (hM : 1 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {ρ φ : ℝ} (hpolar : r - anom.center = ρ • unitCircleVec φ)
    (hltx : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ < 1)
    (hlty : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ < 1) :
    ∃ R₂ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₂ ≤ R →
      |musicIndicator (bornScatteringMatrix bg anom (circularArray R θ ϑ))
            bg.wavenumber (circularArray R θ ϑ) r -
          imagingFunc bg.wavenumber θ ϑ ρ φ| ≤
        C / R := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hrx⟩ := abs_rxMusicIndicator_born_sub_imagingFuncRx_le hN hM hbg hloss
    hanom hcon θ ϑ r hpolar hltx
  obtain ⟨R₂, hR₂, C₂, hC₂, htx⟩ := abs_txMusicIndicator_born_sub_imagingFuncTx_le hN hM hbg hloss
    hanom hcon θ ϑ r hpolar hlty
  refine ⟨max R₁ R₂, le_trans hR₁ (le_max_left _ _), 2⁻¹ * (C₁ + C₂), by positivity, fun R hR ↦ ?_⟩
  rw [musicIndicator_def, imagingFunc_def,
    show 2⁻¹ * (rxMusicIndicator _ _ _ _ + txMusicIndicator _ _ _ _) -
        2⁻¹ * (imagingFuncRx _ _ _ _ + imagingFuncTx _ _ _ _) =
      2⁻¹ * ((rxMusicIndicator _ _ _ _ - imagingFuncRx _ _ _ _) +
        (txMusicIndicator _ _ _ _ - imagingFuncTx _ _ _ _)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc 2⁻¹ * |(rxMusicIndicator _ _ _ _ - imagingFuncRx _ _ _ _) +
          (txMusicIndicator _ _ _ _ - imagingFuncTx _ _ _ _)|
      ≤ 2⁻¹ * (|rxMusicIndicator _ _ _ _ - imagingFuncRx _ _ _ _| +
          |txMusicIndicator _ _ _ _ - imagingFuncTx _ _ _ _|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 2⁻¹ * (C₁ / R + C₂ / R) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hrx R ((le_max_left _ _).trans hR)) (htx R ((le_max_right _ _).trans hR)))
          (by norm_num)
    _ = 2⁻¹ * (C₁ + C₂) / R := by ring

/-- Filter limit formulation of `abs_musicIndicator_born_sub_imagingFunc_le` as `R → ∞`. -/
theorem tendsto_musicIndicator_born_atTop {N M : ℕ} (hN : 1 < N) (hM : 1 < M)
    {bg : BackgroundMedium} (hbg : bg.IsPhysical) (hloss : bg.IsLossless)
    {anom : CircularAnomaly} (hanom : anom.IsPhysical) (hcon : anom.contrastConst bg ≠ 0)
    (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 2))
    {ρ φ : ℝ} (hpolar : r - anom.center = ρ • unitCircleVec φ)
    (hltx : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorRx bg.wavenumber θ ρ φ / (N : ℂ)‖ < 1)
    (hlty : ‖Complex.besselJ 0 (bg.wavenumber * (ρ : ℂ)) +
      besselErrorTx bg.wavenumber ϑ ρ φ / (M : ℂ)‖ < 1) :
    Tendsto
      (fun R : ℝ ↦
        musicIndicator (bornScatteringMatrix bg anom (circularArray R θ ϑ))
          bg.wavenumber (circularArray R θ ϑ) r)
      atTop (𝓝 (imagingFunc bg.wavenumber θ ϑ ρ φ)) := by
  obtain ⟨R₂, _, C, hC, hbd⟩ := abs_musicIndicator_born_sub_imagingFunc_le hN hM hbg hloss hanom
    hcon θ ϑ r hpolar hltx hlty
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max R₂ (C / ε + 1), fun R hR ↦ ?_⟩
  have hR₂ : R₂ ≤ R := (le_max_left _ _).trans hR
  have hCε : C / ε + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith [div_nonneg hC hε.le]
  have hlt : C / R < ε := by
    rw [div_lt_iff₀ hR_pos]
    have h1 : C / ε < R := by linarith
    nlinarith [(div_lt_iff₀ hε).mp h1]
  exact (hbd R hR₂).trans_lt hlt

/-! ### Remarks `Remark1` (decomposition at `r_★`) and `Remark2` (one-sided dominance) -/

/-- At the anomaly center `r = r_★` (`ρ = 0`), `J_0(0) = 1` and all higher-order Bessel functions
vanish, so `besselErrorRx` vanishes identically. -/
@[simp]
theorem besselErrorRx_zero_radius {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (φ : ℝ) :
    besselErrorRx k θ 0 φ = 0 := by
  rw [besselErrorRx_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hz :
      (fun p : ℤ ↦ if p = 0 then (0 : ℂ) else
        I ^ p * Complex.besselJ (p : ℂ) (k * ((0 : ℝ) : ℂ)) *
          Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ))) = 0 := by
    ext p
    split_ifs with hp
    · rfl
    · have hp0 : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp
      simp [Complex.besselJ_zero, hp0]
  rw [hz]
  exact tsum_zero

/-- At `ρ = 0`, `besselErrorTx` vanishes identically. -/
@[simp]
theorem besselErrorTx_zero_radius {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (φ : ℝ) :
    besselErrorTx k ϑ 0 φ = 0 := by
  simpa only [besselErrorTx_def, besselErrorRx_def] using besselErrorRx_zero_radius k ϑ φ

/-- For `0 < N` and `0 < M`, at the anomaly center (`ρ = 0`), both receiver and transmitter
Bessel-series denominators equal `0`. -/
theorem imagingFunc_den_center_eq_zero {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (φ : ℝ) :
    1 - ‖Complex.besselJ 0 (k * (0 : ℝ)) + besselErrorRx k θ 0 φ / (N : ℂ)‖ ^ 2 = 0 ∧
      1 - ‖Complex.besselJ 0 (k * (0 : ℝ)) + besselErrorTx k ϑ 0 φ / (M : ℂ)‖ ^ 2 = 0 := by
  have hpolar : (0 : EuclideanSpace ℝ (Fin 2)) - 0 = (0 : ℝ) • unitCircleVec φ := by
    rw [sub_zero, zero_smul]
  constructor
  · rw [besselJ_add_besselErrorRx_div hN k θ hpolar]
    simp [Nat.cast_ne_zero.mpr hN.ne']
  · rw [besselJ_add_besselErrorTx_div hM k ϑ hpolar]
    simp [Nat.cast_ne_zero.mpr hM.ne']

/-- For `0 < N` and `0 < M`, both far-field noise projection norms vanish at the anomaly center
`r = r_★` (`ρ = 0`) because `J_0(0) = 1` and `E_RX = E_TX = 0`. -/
theorem norm_noiseProj_farField_center_eq_zero {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {c : ℂ} (hc : c ≠ 0) (k : ℝ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖noiseProjLeft (farFieldMatrix c (k : ℂ) θ ϑ rStar)
        (farFieldRxTestVec (k : ℂ) θ rStar)‖ = 0 ∧
      ‖noiseProjRight (farFieldMatrix c (k : ℂ) θ ϑ rStar)
        (farFieldTxTestVec (k : ℂ) ϑ rStar)‖ = 0 := by
  have hpolar : rStar - rStar = (0 : ℝ) • unitCircleVec 0 := by rw [sub_self, zero_smul]
  constructor
  · rw [← sq_eq_zero_iff, norm_noiseProjLeft_farField_sq_eq_bessel hN hM hc k θ ϑ hpolar]
    simpa [Complex.ofReal_zero] using (imagingFunc_den_center_eq_zero hN hM (k : ℂ) θ ϑ 0).1
  · rw [← sq_eq_zero_iff, norm_noiseProjRight_farField_sq_eq_bessel hN hM hc k θ ϑ hpolar]
    simpa [Complex.ofReal_zero] using (imagingFunc_den_center_eq_zero hN hM (k : ℂ) θ ϑ 0).2

/-- When `0 < N` and `‖E_RX‖ ≤ N δ` with `‖J_0(k ρ)‖ + δ < 1`, `imagingFuncRx` stays strictly
finite and bounded independently of `M`. -/
theorem imagingFuncRx_le_of_besselError_lt {N : ℕ} (hN : 0 < N) (k : ℂ) (θ : Fin N → ℝ)
    {ρ φ δ : ℝ} (hδ : ‖besselErrorRx k θ ρ φ‖ ≤ (N : ℝ) * δ)
    (hdom : ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ < 1) :
    1 ≤ imagingFuncRx k θ ρ φ ∧
      imagingFuncRx k θ ρ φ ≤
        (Real.sqrt (1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2))⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv : ‖besselErrorRx k θ ρ φ / (N : ℂ)‖ ≤ δ := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ hNpos).mpr (by simpa [mul_comm] using hδ)
  have hnn : 0 ≤ ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ :=
    norm_nonneg _
  have hle_sum :
      ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ≤
        ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ :=
    (norm_add_le _ _).trans (add_le_add le_rfl hdiv)
  have hsq_le :
      ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2 ≤
        (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2 :=
    pow_le_pow_left₀ hnn hle_sum 2
  have hrad_pos : 0 < 1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2 := by
    nlinarith [norm_nonneg (Complex.besselJ 0 (k * (ρ : ℂ)))]
  have hrad_le :
      1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2 ≤
        1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2 := by
    linarith
  have hrad_le_one :
      1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖]
  have hsqrt_pos :
      0 < Real.sqrt (1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2) :=
    Real.sqrt_pos.mpr hrad_pos
  have hsqrt_le :
      Real.sqrt (1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2) ≤
        Real.sqrt (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2) :=
    Real.sqrt_le_sqrt hrad_le
  have hsqrt_le_one :
      Real.sqrt (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2) ≤
        1 := by
    simp
  rw [imagingFuncRx_def]
  exact ⟨(one_le_inv₀ (hsqrt_pos.trans_le hsqrt_le)).mpr hsqrt_le_one,
    (inv_le_inv₀ (hsqrt_pos.trans_le hsqrt_le) hsqrt_pos).mpr hsqrt_le⟩

/-- When `0 < M` and `‖E_TX‖ ≤ M δ` with `‖J_0(k ρ)‖ + δ < 1`, `imagingFuncTx` stays strictly
finite and bounded independently of `N`. -/
theorem imagingFuncTx_le_of_besselError_lt {M : ℕ} (hM : 0 < M) (k : ℂ) (ϑ : Fin M → ℝ)
    {ρ φ δ : ℝ} (hδ : ‖besselErrorTx k ϑ ρ φ‖ ≤ (M : ℝ) * δ)
    (hdom : ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ < 1) :
    1 ≤ imagingFuncTx k ϑ ρ φ ∧
      imagingFuncTx k ϑ ρ φ ≤
        (Real.sqrt (1 - (‖Complex.besselJ 0 (k * (ρ : ℂ))‖ + δ) ^ 2))⁻¹ := by
  simpa only [imagingFuncTx_def, imagingFuncRx_def, besselErrorTx_def, besselErrorRx_def] using
    imagingFuncRx_le_of_besselError_lt hM k ϑ hδ hdom

end Papers.arxiv_2306_14555

end

end
