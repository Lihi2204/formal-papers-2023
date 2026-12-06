module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Shehab, Abdullateef Almohamad,
   Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero,
   "Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology",
   arXiv:2303.09476 (v1), https://arxiv.org/abs/2303.09476v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Papers.arxiv_2303_09476.ReceivedPower

/-!
# Sum Rate Upper Bound and Multi-User Interference Gap

Formalization of the interference-free upper bound on cascaded-IRS received power, per-user
$\mathrm{SINR}$, and achievable sum rate, together with strict looseness under multi-user
interference, exactness in the aligned single-user case, and an explicit non-degenerate two-user
complex witness. All proofs use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09476.cascadedChannelUpperScalar`,
  `Papers.arxiv_2303_09476.norm_cascadedChannelScalar_le`:
  entrywise complex-modulus matrix product (via canonical `Matrix.entrywiseAbs`) and the
  triangle-inequality upper bound on the cascaded channel scalar over all unit-modulus IRS
  reflection vectors.
* `Papers.arxiv_2303_09476.upperBoundPower`,
  `Papers.arxiv_2303_09476.upperBoundSINR`,
  `Papers.arxiv_2303_09476.upperBoundSumRate`,
  `Papers.arxiv_2303_09476.receivedPowerMatrix_le_upperBoundPower`,
  `Papers.arxiv_2303_09476.userSINR_le_upperBoundSINR`,
  `Papers.arxiv_2303_09476.sumRate_le_upperBoundSumRate`:
  interference-free upper-bound received power, $\mathrm{SINR}$ $\gamma_k^U$, and sum rate
  $R_{\mathrm{sum}}^U$, and proofs that they dominate the actual multi-user quantities.
* `Papers.arxiv_2303_09476.sumRate_lt_upperBoundSumRate_of_interference`,
  `Papers.arxiv_2303_09476.singleUser_aligned_eq_upperBoundSumRate`,
  `Papers.arxiv_2303_09476.singleUser_nonneg_real_eq_upperBoundSumRate`,
  `Papers.arxiv_2303_09476.exists_twoUser_nondegenerate_witness`:
  strict looseness of the upper bound under multi-user interference, tightness in an aligned
  single-user configuration, and an explicit two-user non-degenerate complex witness.

## Source correspondence

* `main.tex` (`arXiv:2303.09476v1`):
  Section IV (`main.tex:692-710`, sum rate $R_{\mathrm{sum}}$ and sum-rate maximization),
  Section IV-A (`main.tex:720-746`, upper-bound $\mathrm{SINR}$ $\gamma_k^U$ and upper-bound sum
  rate $R_{\mathrm{sum}}^U$).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09476

open scoped Matrix

/-! ### 1. Entrywise-Modulus Matrix Product and Cascaded Channel Upper Bound -/

section CascadedChannelBound

/-- Entrywise-modulus cascaded channel scalar
`(Matrix.entrywiseAbs hrᴴ * Matrix.entrywiseAbs Hᴴ * Matrix.entrywiseAbs htᴴ) 0 0`. -/
@[nolint defsWithUnderscore]
def cascadedChannelUpperScalar {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  (Matrix.entrywiseAbs hrᴴ * Matrix.entrywiseAbs Hᴴ * Matrix.entrywiseAbs htᴴ) 0 0

/-- Definitional expansion of `cascadedChannelUpperScalar`. -/
theorem cascadedChannelUpperScalar_def {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) :
    cascadedChannelUpperScalar hr H ht =
      (Matrix.entrywiseAbs hrᴴ * Matrix.entrywiseAbs Hᴴ * Matrix.entrywiseAbs htᴴ) 0 0 := by
  rfl

/-- Double-sum expansion of `cascadedChannelUpperScalar`. -/
theorem cascadedChannelUpperScalar_eq_sum {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) :
    cascadedChannelUpperScalar hr H ht =
      ∑ m : Fin M, ∑ n : Fin N, ‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ := by
  rw [cascadedChannelUpperScalar_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.entrywiseAbs_apply, Matrix.conjTranspose_apply, norm_star]
  ring

/-- Nonnegativity of `cascadedChannelUpperScalar`. -/
theorem cascadedChannelUpperScalar_nonneg {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) :
    0 ≤ cascadedChannelUpperScalar hr H ht := by
  rw [cascadedChannelUpperScalar_eq_sum]
  exact Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- For any unit-modulus IRS reflection vectors `φM` and `φN`, the modulus of
`cascadedChannelScalar hr H ht φM φN` is bounded above by `cascadedChannelUpperScalar hr H ht`. -/
theorem norm_cascadedChannelScalar_le {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) {φM : Fin M → ℂ} {φN : Fin N → ℂ}
    (hφM : IsUnitModulusReflection φM) (hφN : IsUnitModulusReflection φN) :
    ‖cascadedChannelScalar hr H ht φM φN‖ ≤ cascadedChannelUpperScalar hr H ht := by
  rw [isUnitModulusReflection_iff_norm_eq_one] at hφM hφN
  rw [cascadedChannelScalar_eq_sum, cascadedChannelUpperScalar_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  simp only [norm_mul, norm_star, hφM m, hφN n, mul_one]
  linarith [mul_comm (‖hr n 0‖ * ‖H m n‖) ‖ht 0 m‖,
    mul_assoc ‖ht 0 m‖ ‖H m n‖ ‖hr n 0‖, mul_comm ‖hr n 0‖ ‖H m n‖]

end CascadedChannelBound

/-! ### 2. Upper-Bound Received Power, SINR, and Sum Rate -/

section UpperBounds

private theorem norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Interference-free upper-bound received power
`(Real.sqrt L * cascadedChannelUpperScalar hr H ht) ^ 2 * Pt`. -/
@[nolint defsWithUnderscore]
def upperBoundPower {M N : ℕ} (L Pt : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  (Real.sqrt L * cascadedChannelUpperScalar hr H ht) ^ 2 * Pt

/-- Definitional expansion of `upperBoundPower`. -/
theorem upperBoundPower_def {M N : ℕ} (L Pt : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) :
    upperBoundPower L Pt hr H ht =
      (Real.sqrt L * cascadedChannelUpperScalar hr H ht) ^ 2 * Pt := by
  rfl

/-- Nonnegativity of `upperBoundPower` whenever `0 ≤ Pt`. -/
theorem upperBoundPower_nonneg {M N : ℕ} {L Pt : ℝ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (hPt : 0 ≤ Pt) :
    0 ≤ upperBoundPower L Pt hr H ht := by
  rw [upperBoundPower_def]
  exact mul_nonneg (sq_nonneg _) hPt

/-- Interference-free upper-bound signal-to-interference-plus-noise ratio
`upperBoundPower L Pt hr H ht / σsq`. -/
@[nolint defsWithUnderscore]
def upperBoundSINR {M N : ℕ} (L Pt σsq : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  upperBoundPower L Pt hr H ht / σsq

/-- Definitional expansion of `upperBoundSINR`. -/
theorem upperBoundSINR_def {M N : ℕ} (L Pt σsq : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) :
    upperBoundSINR L Pt σsq hr H ht = upperBoundPower L Pt hr H ht / σsq := by
  rfl

/-- Nonnegativity of `upperBoundSINR` whenever `0 ≤ Pt` and `0 < σsq`. -/
theorem upperBoundSINR_nonneg {M N : ℕ} {L Pt σsq : ℝ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (hPt : 0 ≤ Pt) (hσ : 0 < σsq) :
    0 ≤ upperBoundSINR L Pt σsq hr H ht := by
  rw [upperBoundSINR_def]
  exact div_nonneg (upperBoundPower_nonneg hr H ht hPt) hσ.le

/-- Interference-free upper bound on the achievable sum rate across all `K` users. -/
@[nolint defsWithUnderscore]
def upperBoundSumRate {K M N : ℕ} (L : Fin K → ℝ) (Pt σsq : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin K, userRate (upperBoundSINR (L k) Pt σsq hr H (ht k))

/-- Definitional expansion of `upperBoundSumRate`. -/
theorem upperBoundSumRate_def {K M N : ℕ} (L : Fin K → ℝ) (Pt σsq : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    upperBoundSumRate L Pt σsq hr H ht =
      ∑ k : Fin K, userRate (upperBoundSINR (L k) Pt σsq hr H (ht k)) := by
  rfl

/-- Nonnegativity of `upperBoundSumRate` whenever `0 ≤ Pt` and `0 < σsq`. -/
theorem upperBoundSumRate_nonneg {K M N : ℕ} {L : Fin K → ℝ} {Pt σsq : ℝ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ) (hPt : 0 ≤ Pt) (hσ : 0 < σsq) :
    0 ≤ upperBoundSumRate L Pt σsq hr H ht := by
  rw [upperBoundSumRate_def]
  exact Finset.sum_nonneg fun k _ ↦ userRate_nonneg (upperBoundSINR_nonneg hr H (ht k) hPt hσ)

/-- Under `0 ≤ L`, `0 ≤ Pt`, and unit-modulus IRS reflections `φM` and `φN`, the matrix-product
received power `receivedPowerMatrix` is bounded above by `upperBoundPower`. -/
theorem receivedPowerMatrix_le_upperBoundPower {M N : ℕ}
    (L Pt Ωk Ω₃ : ℝ) (hr : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin M) (Fin N) ℂ) (ht : Matrix (Fin 1) (Fin M) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (hL : 0 ≤ L) (hPt : 0 ≤ Pt)
    (hφM : IsUnitModulusReflection φM) (hφN : IsUnitModulusReflection φN) :
    receivedPowerMatrix L Pt Ωk Ω₃ hr H ht φM φN ≤
      upperBoundPower L Pt hr H ht := by
  rw [receivedPowerMatrix_def, upperBoundPower_def]
  refine mul_le_mul_of_nonneg_right ?_ hPt
  have hnorm :
      ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω₃ : ℂ)) *
          cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ =
        Real.sqrt L * ‖cascadedChannelScalar hr H ht φM φN‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg L), norm_exp_neg_I_mul_ofReal, mul_one]
  rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt hL]
  refine mul_le_mul_of_nonneg_left ?_ hL
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_cascadedChannelScalar_le hr H ht hφM hφN) 2

/-- Each user's $\mathrm{SINR}$ under unit-modulus IRS phase shifts is bounded above by
`upperBoundSINR`. -/
theorem userSINR_le_upperBoundSINR {K M N : ℕ}
    (L : Fin K → ℝ) (Pt σsq : ℝ) (Ω : Fin K → ℝ) (Ω₃ : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (hL : ∀ i : Fin K, 0 ≤ L i) (hPt : 0 ≤ Pt) (hσ : 0 < σsq)
    (hφM : IsUnitModulusReflection φM) (hφN : IsUnitModulusReflection φN)
    (k : Fin K) :
    userSINR (fun i ↦ receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN) σsq k ≤
      upperBoundSINR (L k) Pt σsq hr H (ht k) := by
  rw [userSINR_def, upperBoundSINR_def]
  have hPnonneg : ∀ i : Fin K,
      0 ≤ receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN :=
    fun i ↦ receivedPowerMatrix_nonneg (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN hPt
  have hInt :
      0 ≤ ∑ i ∈ Finset.univ.erase k,
        receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN :=
    Finset.sum_nonneg fun i _ ↦ hPnonneg i
  have hden :
      σsq ≤ (∑ i ∈ Finset.univ.erase k,
        receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN) + σsq := by
    linarith
  have hstep1 :
      receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN /
          ((∑ i ∈ Finset.univ.erase k,
            receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN) + σsq) ≤
        receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN / σsq :=
    div_le_div_of_nonneg_left (hPnonneg k) hσ hden
  have hstep2 :
      receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN / σsq ≤
        upperBoundPower (L k) Pt hr H (ht k) / σsq :=
    div_le_div_of_nonneg_right
      (receivedPowerMatrix_le_upperBoundPower (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN
        (hL k) hPt hφM hφN)
      hσ.le
  exact hstep1.trans hstep2

/-- For any unit-modulus IRS reflection vectors `φM` and `φN`, the multi-user sum rate is bounded
above by `upperBoundSumRate`. -/
theorem sumRate_le_upperBoundSumRate {K M N : ℕ}
    (L : Fin K → ℝ) (Pt σsq : ℝ) (Ω : Fin K → ℝ) (Ω₃ : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (hL : ∀ k : Fin K, 0 ≤ L k) (hPt : 0 ≤ Pt) (hσ : 0 < σsq)
    (hφM : IsUnitModulusReflection φM) (hφN : IsUnitModulusReflection φN) :
    sumRate (fun k ↦ receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN) σsq ≤
      upperBoundSumRate L Pt σsq hr H ht := by
  rw [sumRate_def, upperBoundSumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hPnonneg : ∀ i : Fin K,
      0 ≤ receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN :=
    fun i ↦ receivedPowerMatrix_nonneg (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN hPt
  have hSINRnonneg :
      0 ≤ userSINR (fun i ↦ receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN) σsq k :=
    userSINR_nonneg hPnonneg hσ k
  exact userRate_mono (by linarith)
    (userSINR_le_upperBoundSINR L Pt σsq Ω Ω₃ hr H ht φM φN hL hPt hσ hφM hφN k)

end UpperBounds

/-! ### 3. Strict Looseness Under Interference, Alignment Tightness, and Concrete Witness -/

section StrictnessAndWitness

/-- Strict looseness of the sum-rate upper bound: whenever at least two distinct users `k` and
`i ≠ k` both have strictly positive received power, the actual multi-user sum rate is strictly
less than `upperBoundSumRate`. -/
theorem sumRate_lt_upperBoundSumRate_of_interference {K M N : ℕ}
    (L : Fin K → ℝ) (Pt σsq : ℝ) (Ω : Fin K → ℝ) (Ω₃ : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (hL : ∀ j : Fin K, 0 ≤ L j) (hPt : 0 < Pt) (hσ : 0 < σsq)
    (hφM : IsUnitModulusReflection φM) (hφN : IsUnitModulusReflection φN)
    {k i : Fin K} (hik : i ≠ k)
    (hk : 0 < receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN)
    (hi : 0 < receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN) :
    sumRate (fun j ↦ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j) φM φN) σsq <
      upperBoundSumRate L Pt σsq hr H ht := by
  rw [sumRate_def, upperBoundSumRate_def]
  have hPnonneg : ∀ j : Fin K,
      0 ≤ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j) φM φN :=
    fun j ↦ receivedPowerMatrix_nonneg (L j) Pt (Ω j) Ω₃ hr H (ht j) φM φN hPt.le
  have hle : ∀ j ∈ Finset.univ,
      userRate (userSINR (fun m ↦ receivedPowerMatrix (L m) Pt (Ω m) Ω₃ hr H (ht m) φM φN) σsq j) ≤
        userRate (upperBoundSINR (L j) Pt σsq hr H (ht j)) := by
    intro j _
    have hjnonneg :
        0 ≤ userSINR (fun m ↦ receivedPowerMatrix (L m) Pt (Ω m) Ω₃ hr H (ht m) φM φN) σsq j :=
      userSINR_nonneg hPnonneg hσ j
    exact userRate_mono (by linarith)
      (userSINR_le_upperBoundSINR L Pt σsq Ω Ω₃ hr H ht φM φN hL hPt.le hσ hφM hφN j)
  refine Finset.sum_lt_sum hle ⟨k, Finset.mem_univ k, ?_⟩
  have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hi_le_sum :
      receivedPowerMatrix (L i) Pt (Ω i) Ω₃ hr H (ht i) φM φN ≤
        ∑ j ∈ Finset.univ.erase k,
          receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j) φM φN :=
    Finset.single_le_sum (fun j _ ↦ hPnonneg j) hmem
  have hden_lt :
      σsq < (∑ j ∈ Finset.univ.erase k,
        receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j) φM φN) + σsq := by
    linarith
  have hsinr_lt1 :
      userSINR (fun m ↦ receivedPowerMatrix (L m) Pt (Ω m) Ω₃ hr H (ht m) φM φN) σsq k <
        receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN / σsq := by
    rw [userSINR_def]
    exact div_lt_div_of_pos_left hk hσ hden_lt
  have hsinr_le2 :
      receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN / σsq ≤
        upperBoundSINR (L k) Pt σsq hr H (ht k) := by
    rw [upperBoundSINR_def]
    exact div_le_div_of_nonneg_right
      (receivedPowerMatrix_le_upperBoundPower (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN
        (hL k) hPt.le hφM hφN)
      hσ.le
  have hsinr_lt :
      userSINR (fun m ↦ receivedPowerMatrix (L m) Pt (Ω m) Ω₃ hr H (ht m) φM φN) σsq k <
        upperBoundSINR (L k) Pt σsq hr H (ht k) :=
    lt_of_lt_of_le hsinr_lt1 hsinr_le2
  have hknonneg :
      0 ≤ userSINR (fun m ↦ receivedPowerMatrix (L m) Pt (Ω m) Ω₃ hr H (ht m) φM φN) σsq k :=
    userSINR_nonneg hPnonneg hσ k
  rw [userRate_def, userRate_def]
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

/-- Exactness of the upper bound in a single-user (`K = 1`) configuration whenever the cascaded
channel scalar modulus aligns with `cascadedChannelUpperScalar`. -/
theorem singleUser_aligned_eq_upperBoundSumRate {M N : ℕ}
    (L : Fin 1 → ℝ) (Pt σsq : ℝ) (Ω : Fin 1 → ℝ) (Ω₃ : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Fin 1 → Matrix (Fin 1) (Fin M) ℂ)
    (φM : Fin M → ℂ) (φN : Fin N → ℂ)
    (halign : ‖cascadedChannelScalar hr H (ht 0) φM φN‖ =
      cascadedChannelUpperScalar hr H (ht 0)) :
    sumRate (fun k ↦ receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k) φM φN) σsq =
      upperBoundSumRate L Pt σsq hr H ht := by
  rw [sumRate_def, upperBoundSumRate_def, Fin.sum_univ_one, Fin.sum_univ_one]
  congr 1
  rw [userSINR_def, upperBoundSINR_def]
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [herase, Finset.sum_empty, zero_add]
  congr 1
  rw [receivedPowerMatrix_def, upperBoundPower_def]
  have hnorm :
      ‖(Real.sqrt (L 0) : ℂ) * Complex.exp (-Complex.I * (Ω₃ : ℂ)) *
          cascadedChannelScalar hr H (ht 0) φM φN * Complex.exp (-Complex.I * (Ω 0 : ℂ))‖ =
        Real.sqrt (L 0) * ‖cascadedChannelScalar hr H (ht 0) φM φN‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (L 0)), norm_exp_neg_I_mul_ofReal, mul_one]
  rw [hnorm, halign]

/-- Nonnegative real channels with zero IRS phase shifts achieve alignment of the cascaded
channel modulus to `cascadedChannelUpperScalar`. -/
theorem norm_cascadedChannelScalar_eq_of_nonneg_real {M N : ℕ}
    (hrReal : Matrix (Fin N) (Fin 1) ℝ) (HReal : Matrix (Fin M) (Fin N) ℝ)
    (htReal : Matrix (Fin 1) (Fin M) ℝ)
    (hhr : ∀ n : Fin N, 0 ≤ hrReal n 0)
    (hH : ∀ m : Fin M, ∀ n : Fin N, 0 ≤ HReal m n)
    (hht : ∀ m : Fin M, 0 ≤ htReal 0 m) :
    ‖cascadedChannelScalar (hrReal.map Complex.ofReal) (HReal.map Complex.ofReal)
        (htReal.map Complex.ofReal) (phaseShiftVec (fun _ ↦ 0)) (phaseShiftVec (fun _ ↦ 0))‖ =
      cascadedChannelUpperScalar (hrReal.map Complex.ofReal) (HReal.map Complex.ofReal)
        (htReal.map Complex.ofReal) := by
  rw [cascadedChannelScalar_eq_sum, cascadedChannelUpperScalar_eq_sum]
  have hsum :
      (∑ m : Fin M, ∑ n : Fin N,
        star ((hrReal.map Complex.ofReal) n 0) * phaseShiftVec (fun _ ↦ 0) n *
          star ((HReal.map Complex.ofReal) m n) * phaseShiftVec (fun _ ↦ 0) m *
          star ((htReal.map Complex.ofReal) 0 m)) =
        ((∑ m : Fin M, ∑ n : Fin N, htReal 0 m * HReal m n * hrReal n 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Matrix.map_apply, phaseShiftVec_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∑ m : Fin M, ∑ n : Fin N, htReal 0 m * HReal m n * hrReal n 0 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (hht m) (hH m n)) (hhr n)
  rw [abs_of_nonneg hnonneg]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hht m), abs_of_nonneg (hH m n), abs_of_nonneg (hhr n)]

/-- In a single-user (`K = 1`) system with nonnegative real channels and zero IRS phase shifts,
the achievable sum rate equals `upperBoundSumRate`. -/
theorem singleUser_nonneg_real_eq_upperBoundSumRate {M N : ℕ}
    (L : Fin 1 → ℝ) (Pt σsq : ℝ) (Ω : Fin 1 → ℝ) (Ω₃ : ℝ)
    (hrReal : Matrix (Fin N) (Fin 1) ℝ) (HReal : Matrix (Fin M) (Fin N) ℝ)
    (htReal : Fin 1 → Matrix (Fin 1) (Fin M) ℝ)
    (hhr : ∀ n : Fin N, 0 ≤ hrReal n 0)
    (hH : ∀ m : Fin M, ∀ n : Fin N, 0 ≤ HReal m n)
    (hht : ∀ m : Fin M, 0 ≤ htReal 0 0 m) :
    sumRate (fun k ↦ receivedPowerMatrix (L k) Pt (Ω k) Ω₃
      (hrReal.map Complex.ofReal) (HReal.map Complex.ofReal)
      ((htReal k).map Complex.ofReal)
      (phaseShiftVec (fun _ ↦ 0)) (phaseShiftVec (fun _ ↦ 0))) σsq =
      upperBoundSumRate L Pt σsq
        (hrReal.map Complex.ofReal) (HReal.map Complex.ofReal)
        (fun k ↦ (htReal k).map Complex.ofReal) :=
  singleUser_aligned_eq_upperBoundSumRate L Pt σsq Ω Ω₃
    (hrReal.map Complex.ofReal) (HReal.map Complex.ofReal)
    (fun k ↦ (htReal k).map Complex.ofReal)
    (phaseShiftVec (fun _ ↦ 0)) (phaseShiftVec (fun _ ↦ 0))
    (norm_cascadedChannelScalar_eq_of_nonneg_real hrReal HReal (htReal 0) hhr hH hht)

/-- Explicit non-degenerate two-user (`K = 2`, `M = 2`, `N = 2`) complex witness exhibiting
strictly positive sum rate and strict looseness `0 < sumRate < upperBoundSumRate`. -/
theorem exists_twoUser_nondegenerate_witness :
    ∃ (L : Fin 2 → ℝ) (Pt σsq : ℝ) (Ω : Fin 2 → ℝ) (Ω₃ : ℝ)
      (hr : Matrix (Fin 2) (Fin 1) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
      (ht : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ) (η ψ : Fin 2 → ℝ),
      (∀ k, 0 < L k) ∧ 0 < Pt ∧ 0 < σsq ∧
      (∀ n, hr n 0 ≠ 0) ∧ (∀ m n, H m n ≠ 0) ∧
      (H 0 0 * H 1 1 - H 0 1 * H 1 0 ≠ 0) ∧
      (∀ k m, ht k 0 m ≠ 0) ∧ ht 0 ≠ ht 1 ∧
      0 < sumRate (fun k ↦ receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k)
        (phaseShiftVec η) (phaseShiftVec ψ)) σsq ∧
      sumRate (fun k ↦ receivedPowerMatrix (L k) Pt (Ω k) Ω₃ hr H (ht k)
        (phaseShiftVec η) (phaseShiftVec ψ)) σsq <
        upperBoundSumRate L Pt σsq hr H ht := by
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let Pt : ℝ := 1
  let σsq : ℝ := 1
  let Ω : Fin 2 → ℝ := fun _ ↦ 0
  let Ω₃ : ℝ := 0
  let hr : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun n _ ↦ if n = 0 then 1 else Complex.I
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun m n ↦ if m = 0 ∧ n = 1 then Complex.I else 1
  let ht : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
    fun k ↦ Matrix.of fun _ m ↦
      if k = 0 then 1 else if m = 0 then 1 else -Complex.I
  let η : Fin 2 → ℝ := fun m ↦ if m = 0 then 0 else Real.pi / 2
  let ψ : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨L, Pt, σsq, Ω, Ω₃, hr, H, ht, η, ψ, ?_⟩
  have hη0 : phaseShiftVec η 0 = 1 := by
    simp [phaseShiftVec_apply, η]
  have hη1 : phaseShiftVec η 1 = -Complex.I := by
    rw [phaseShiftVec_apply]
    have harg : -Complex.I * ((η 1 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      simp only [η]
      norm_num
      ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hψ0 : phaseShiftVec ψ 0 = 1 := by
    simp [phaseShiftVec_apply, ψ]
  have hψ1 : phaseShiftVec ψ 1 = 1 := by
    simp [phaseShiftVec_apply, ψ]
  have hsc0 : cascadedChannelScalar hr H (ht 0) (phaseShiftVec η) (phaseShiftVec ψ) =
      -1 - Complex.I := by
    rw [cascadedChannelScalar_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hr, H, ht, hη0, hη1, hψ0, hψ1, Matrix.of_apply]
    norm_num
    ring
  have hsc1 : cascadedChannelScalar hr H (ht 1) (phaseShiftVec η) (phaseShiftVec ψ) =
      1 - Complex.I := by
    rw [cascadedChannelScalar_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hr, H, ht, hη0, hη1, hψ0, hψ1, Matrix.of_apply]
    norm_num
    ring
  have hP0_pos : 0 < receivedPowerMatrix (L 0) Pt (Ω 0) Ω₃ hr H (ht 0)
      (phaseShiftVec η) (phaseShiftVec ψ) := by
    rw [receivedPowerMatrix_def, hsc0]
    have hL0 : Real.sqrt (L 0) = 1 := by simp [L]
    have hnorm :
        ‖(Real.sqrt (L 0) : ℂ) * Complex.exp (-Complex.I * (Ω₃ : ℂ)) * (-1 - Complex.I) *
            Complex.exp (-Complex.I * (Ω 0 : ℂ))‖ =
          ‖-1 - Complex.I‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hL0, abs_one, one_mul,
        norm_exp_neg_I_mul_ofReal, mul_one]
    rw [hnorm]
    have hsq : ‖-1 - Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply]
    rw [hsq]
    norm_num [Pt]
  have hP1_pos : 0 < receivedPowerMatrix (L 1) Pt (Ω 1) Ω₃ hr H (ht 1)
      (phaseShiftVec η) (phaseShiftVec ψ) := by
    rw [receivedPowerMatrix_def, hsc1]
    have hL1 : Real.sqrt (L 1) = 1 := by simp [L]
    have hnorm :
        ‖(Real.sqrt (L 1) : ℂ) * Complex.exp (-Complex.I * (Ω₃ : ℂ)) * (1 - Complex.I) *
            Complex.exp (-Complex.I * (Ω 1 : ℂ))‖ =
          ‖1 - Complex.I‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hL1, abs_one, one_mul,
        norm_exp_neg_I_mul_ofReal, mul_one]
    rw [hnorm]
    have hsq : ‖1 - Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply]
    rw [hsq]
    norm_num [Pt]
  refine ⟨fun _ ↦ by norm_num [L], by norm_num [Pt], by norm_num [σsq], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro n
    fin_cases n <;> simp [hr, Complex.I_ne_zero]
  · intro m n
    fin_cases m <;> fin_cases n <;> simp [H, Complex.I_ne_zero]
  · simp [H]
    ring_nf
    intro hzero
    have him := congr_arg Complex.im hzero
    norm_num at him
  · intro k m
    fin_cases k <;> fin_cases m <;> simp [ht, Complex.I_ne_zero]
  · intro hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp only [ht, Matrix.of_apply] at h01
    norm_num at h01
    have him := congr_arg Complex.im h01
    norm_num at him
  · rw [sumRate_def, Fin.sum_univ_two]
    have hPnonneg : ∀ j : Fin 2,
        0 ≤ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
          (phaseShiftVec η) (phaseShiftVec ψ) :=
      fun j ↦ receivedPowerMatrix_nonneg (L j) Pt (Ω j) Ω₃ hr H (ht j)
        (phaseShiftVec η) (phaseShiftVec ψ) (by norm_num [Pt])
    have hsinr0_pos :
        0 < userSINR (fun j ↦ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
          (phaseShiftVec η) (phaseShiftVec ψ)) σsq 0 := by
      rw [userSINR_def]
      have hden_pos :
          0 < (∑ j ∈ Finset.univ.erase 0, receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
            (phaseShiftVec η) (phaseShiftVec ψ)) + σsq := by
        have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase 0,
            receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
              (phaseShiftVec η) (phaseShiftVec ψ) :=
          Finset.sum_nonneg fun j _ ↦ hPnonneg j
        linarith [show (0 : ℝ) < σsq by norm_num [σsq]]
      exact div_pos hP0_pos hden_pos
    have hr0_pos :
        0 < userRate (userSINR (fun j ↦ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
          (phaseShiftVec η) (phaseShiftVec ψ)) σsq 0) := by
      rw [userRate_def]
      exact Real.logb_pos (by norm_num) (by linarith)
    have hr1_nonneg :
        0 ≤ userRate (userSINR (fun j ↦ receivedPowerMatrix (L j) Pt (Ω j) Ω₃ hr H (ht j)
          (phaseShiftVec η) (phaseShiftVec ψ)) σsq 1) :=
      userRate_nonneg (userSINR_nonneg hPnonneg (by norm_num [σsq]) 1)
    linarith
  · exact sumRate_lt_upperBoundSumRate_of_interference L Pt σsq Ω Ω₃ hr H ht
      (phaseShiftVec η) (phaseShiftVec ψ)
      (fun _ ↦ by norm_num [L]) (by norm_num [Pt]) (by norm_num [σsq])
      (isUnitModulusReflection_phaseShiftVec η) (isUnitModulusReflection_phaseShiftVec ψ)
      (by decide : (1 : Fin 2) ≠ 0) hP0_pos hP1_pos

end StrictnessAndWitness

end Papers.arxiv_2303_09476
