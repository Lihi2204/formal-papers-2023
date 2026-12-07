module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Guangji Chen, Kaitao Meng,
   Shaodan Ma, Chau Yuen, Hing Cheung So, "3D Multi-Target Localization Via Intelligent
   Reflecting Surface: Protocol and Analysis", arXiv:2310.15574 (v2),
   https://arxiv.org/abs/2310.15574v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Multivariate.ProperComplexGaussian
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_15574.SignalModel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Stage-II IRS-Target DoA Estimation, Beam Scanning & CRB (`arXiv:2310.15574v2`)

Formalizes Section IV.0–IV.2 and Appendices C–D (`arXiv:2310.15574v2`) under standard Lean axioms:
Lemma 3 & Erratum #3, on-grid IRS sequential scanning & Eq. `(478)–(479)` grid erratum,
Case-1 FIM (Lemma 4, Erratum #4), Cramér–Rao bound `(40)`, `L502` shift invariance, Theorem 2
(`det = 0`, rank `≤ 2`), and 3-beam `PosDef` witness (see `StageTwoCase2` for Case 2). -/

public section
noncomputable section
namespace Papers.arxiv_2310_15574

open InformationTheory TauCeti.Probability
open ContinuousLinearMap (proj)
open scoped InnerProductSpace Matrix

/-! ## Section IV.0: Lemma 3 — Frobenius Link Powers and Erratum #3 -/

section Lemma3
open scoped Matrix.Norms.Frobenius

/-- Double-bounce BS–IRS–target–IRS–BS channel matrix `H_{B2I}^T Θ H_{ITI} Θ H_{B2I}`. -/
def doubleBounceChannelMatrix (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    Matrix (Fin NBSy × Fin NBSz) (Fin NBSy × Fin NBSz) ℂ :=
  (channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz)ᵀ * Matrix.diagonal wIRS *
    channelITI βITI μI2T νI2T Nry Nrz * Matrix.diagonal wIRS *
    channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz
theorem doubleBounceChannelMatrix_def (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    doubleBounceChannelMatrix βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz wIRS =
      (channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz)ᵀ * Matrix.diagonal wIRS *
        channelITI βITI μI2T νI2T Nry Nrz * Matrix.diagonal wIRS *
        channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz := by rfl
/-- Single-bounce BS–target–IRS–BS channel matrix `H_{B2I}^T Θ H_{BTI}`. -/
def singleBounceChannelMatrix (βB2I βBTI : ℂ) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    Matrix (Fin NBSy × Fin NBSz) (Fin NBSy × Fin NBSz) ℂ :=
  (channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz)ᵀ * Matrix.diagonal wIRS *
    channelBTI βBTI μI2T νI2T μT νT Nry Nrz NBSy NBSz
theorem singleBounceChannelMatrix_def (βB2I βBTI : ℂ) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    singleBounceChannelMatrix βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz wIRS =
      (channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz)ᵀ * Matrix.diagonal wIRS *
        channelBTI βBTI μI2T νI2T μT νT Nry Nrz NBSy NBSz := by rfl
/-- Frobenius link power `P₁` of the BS–IRS–target–IRS–BS double-bounce path. -/
def doubleBouncePower (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) : ℝ :=
  ‖doubleBounceChannelMatrix βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz wIRS‖ ^ 2
theorem doubleBouncePower_def (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    doubleBouncePower βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz wIRS = ‖
      doubleBounceChannelMatrix βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz wIRS‖ ^ 2 := by
  rfl
/-- Combined Frobenius link power `P₂` of the two single-bounce BS–target–IRS–BS paths. -/
def singleBouncePowerSum (βB2I βBTI : ℂ) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) : ℝ :=
  2 * ‖singleBounceChannelMatrix βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz wIRS‖ ^ 2
theorem singleBouncePowerSum_def (βB2I βBTI : ℂ) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    singleBouncePowerSum βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz wIRS = 2 *
      ‖singleBounceChannelMatrix βB2I βBTI μA νA μI νI μI2T νI2T μT νT
        Nry Nrz NBSy NBSz wIRS‖ ^ 2 := by
  rfl
private lemma irsGainFactor_matched (μA νA μI2T νI2T : ℝ) (Nry Nrz : ℕ) :
    irsGainFactor μA νA μI2T νI2T Nry Nrz
        (fun p ↦ star (upaResponse μA νA Nry Nrz p * upaResponse μI2T νI2T Nry Nrz p)) =
      ((Nry * Nrz : ℕ) : ℂ) := by
  rw [irsGainFactor_def, dotProduct]
  have ht (p : Fin Nry × Fin Nrz) :
      (upaResponse μA νA Nry Nrz * upaResponse μI2T νI2T Nry Nrz) p *
        star (upaResponse μA νA Nry Nrz p * upaResponse μI2T νI2T Nry Nrz p) = 1 := by
    rw [Pi.mul_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul,
      norm_upaResponse_apply, norm_upaResponse_apply, mul_one, one_pow, Complex.ofReal_one]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
private lemma frobenius_norm_sq_smul_vecMulVec_upa (c : ℂ) (μ₁ ν₁ μ₂ ν₂ : ℝ) (Ny Nz : ℕ) :
    ‖c • Matrix.vecMulVec (upaResponse μ₁ ν₁ Ny Nz) (upaResponse μ₂ ν₂ Ny Nz)‖ ^ 2 =
      ‖c‖ ^ 2 * ((Ny * Nz : ℕ) : ℝ) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have ht (p q : Fin Ny × Fin Nz) : Complex.normSq
      ((c • Matrix.vecMulVec (upaResponse μ₁ ν₁ Ny Nz) (upaResponse μ₂ ν₂ Ny Nz)) p q) =
      ‖c‖ ^ 2 := by simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Complex.normSq_eq_norm_sq, norm_mul, norm_upaResponse_apply, mul_one]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]; ring
private lemma vecMulVec_diag_mul {l m n : Type*} [Fintype m] [DecidableEq m]
    (u : l → ℂ) (v₁ w v₂ : m → ℂ) (z : n → ℂ) :
    Matrix.vecMulVec u v₁ * (Matrix.diagonal w * Matrix.vecMulVec v₂ z) =
      ((v₁ * v₂) ⬝ᵥ w) • Matrix.vecMulVec u z := by
  rw [show Matrix.diagonal w * Matrix.vecMulVec v₂ z = Matrix.vecMulVec (w * v₂) z from by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc],
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  congr 1; simp only [dotProduct, Pi.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma doubleBounceChannelMatrix_eq_smul (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    doubleBounceChannelMatrix βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz wIRS =
      (βITI * βB2I ^ 2 * (irsGainFactor μA νA μI2T νI2T Nry Nrz wIRS) ^ 2) •
        Matrix.vecMulVec (upaResponse μI νI NBSy NBSz) (upaResponse μI νI NBSy NBSz) := by
  rw [doubleBounceChannelMatrix_def, channelB2I_def, channelITI_def, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, vecMulVec_diag_mul]
  rw [irsGainFactor_def, mul_comm (upaResponse μI2T νI2T Nry Nrz)]; congr 1; ring
private lemma singleBounceChannelMatrix_eq_smul (βB2I βBTI : ℂ)
    (μA νA μI νI μI2T νI2T μT νT : ℝ) (Nry Nrz NBSy NBSz : ℕ) (wIRS : Fin Nry × Fin Nrz → ℂ) :
    singleBounceChannelMatrix βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz wIRS =
      (βBTI * βB2I * irsGainFactor μA νA μI2T νI2T Nry Nrz wIRS) •
        Matrix.vecMulVec (upaResponse μI νI NBSy NBSz) (upaResponse μT νT NBSy NBSz) := by
  rw [singleBounceChannelMatrix_def, channelB2I_def, channelBTI_def, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, vecMulVec_diag_mul,
    irsGainFactor_def]; rw [mul_assoc]
/-- Exact closed form `(power1)` for `doubleBouncePower` `P₁` under `q[t] = N_r`. -/
theorem doubleBouncePower_eq (βB2I βITI : ℂ) (μA νA μI νI μI2T νI2T : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) :
    doubleBouncePower βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz
        (fun p ↦ star (upaResponse μA νA Nry Nrz p * upaResponse μI2T νI2T Nry Nrz p)) =
      ‖βITI * βB2I ^ 2‖ ^ 2 * ((NBSy * NBSz : ℕ) : ℝ) ^ 2 * ((Nry * Nrz : ℕ) : ℝ) ^ 4 := by
  rw [doubleBouncePower_def, doubleBounceChannelMatrix_eq_smul, irsGainFactor_matched,
    frobenius_norm_sq_smul_vecMulVec_upa, norm_mul, norm_pow, Complex.norm_natCast, mul_pow,
    ← pow_mul]; ring
/-- Repaired exact closed form for `singleBouncePowerSum` `P₂` under `q[t] = N_r`, correcting
`|β_{ITI}|` to `|β_{BTI}|` in Eq. `(power2)`. -/
theorem singleBouncePowerSum_eq (βB2I βBTI : ℂ) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    (Nry Nrz NBSy NBSz : ℕ) :
    singleBouncePowerSum βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz
        (fun p ↦ star (upaResponse μA νA Nry Nrz p * upaResponse μI2T νI2T Nry Nrz p)) =
      2 * ‖βBTI * βB2I‖ ^ 2 * ((NBSy * NBSz : ℕ) : ℝ) ^ 2 * ((Nry * Nrz : ℕ) : ℝ) ^ 2 := by
  rw [singleBouncePowerSum_def, singleBounceChannelMatrix_eq_smul, irsGainFactor_matched,
    frobenius_norm_sq_smul_vecMulVec_upa, norm_mul, Complex.norm_natCast, mul_pow]; ring
/-- **Lemma 3 (repaired threshold)**: `P₁ ≥ P₂` iff `N_r ≥ √2 * ‖β_BTI‖ / (‖β_ITI‖ * ‖β_B2I‖)`. -/
theorem lemma3_doubleBounce_ge_singleBounce_iff {βB2I βITI βBTI : ℂ}
    (hB2I : βB2I ≠ 0) (hITI : βITI ≠ 0) (μA νA μI νI μI2T νI2T μT νT : ℝ)
    {Nry Nrz NBSy NBSz : ℕ} (hNry : 0 < Nry) (hNrz : 0 < Nrz) (hNBSy : 0 < NBSy)
    (hNBSz : 0 < NBSz) :
    let w := fun p ↦ star (upaResponse μA νA Nry Nrz p * upaResponse μI2T νI2T Nry Nrz p)
    doubleBouncePower βB2I βITI μA νA μI νI μI2T νI2T Nry Nrz NBSy NBSz w ≥
      singleBouncePowerSum βB2I βBTI μA νA μI νI μI2T νI2T μT νT Nry Nrz NBSy NBSz w ↔
        ((Nry * Nrz : ℕ) : ℝ) ≥ Real.sqrt 2 * ‖βBTI‖ / (‖βITI‖ * ‖βB2I‖) := by
  intro w; rw [doubleBouncePower_eq, singleBouncePowerSum_eq]
  set nr : ℝ := ((Nry * Nrz : ℕ) : ℝ); set nbs : ℝ := ((NBSy * NBSz : ℕ) : ℝ)
  have hnr : 0 < nr := Nat.cast_pos.mpr (Nat.mul_pos hNry hNrz)
  have hnbs : 0 < nbs := Nat.cast_pos.mpr (Nat.mul_pos hNBSy hNBSz)
  have hb2i : 0 < ‖βB2I‖ := norm_pos_iff.mpr hB2I; have hiti : 0 < ‖βITI‖ := norm_pos_iff.mpr hITI
  rw [ge_iff_le, ge_iff_le, show ‖βITI * βB2I ^ 2‖ ^ 2 * nbs ^ 2 * nr ^ 4 =
      (‖βITI‖ * ‖βB2I‖ * nr) ^ 2 * (‖βB2I‖ ^ 2 * nbs ^ 2 * nr ^ 2) by
        rw [norm_mul, norm_pow]; ring,
    show 2 * ‖βBTI * βB2I‖ ^ 2 * nbs ^ 2 * nr ^ 2 =
      (Real.sqrt 2 * ‖βBTI‖) ^ 2 * (‖βB2I‖ ^ 2 * nbs ^ 2 * nr ^ 2) by
        rw [norm_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
    mul_le_mul_iff_left₀ (by positivity), sq_le_sq₀ (by positivity) (by positivity),
    div_le_iff₀ (mul_pos hiti hb2i)]
  exact ⟨fun h ↦ h.trans_eq (by ring), fun h ↦ h.trans_eq (by ring)⟩
/-- Exact physical path-loss gain ratio `‖β_BTI‖ / ‖β_ITI‖ = d_{I2T} / d_{B2T}`. -/
theorem lemma3_physical_threshold {lam κ dB2T dI2T : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (hdB : 0 < dB2T) (hdI : 0 < dI2T) :
    ‖betaBTI lam κ dB2T dI2T‖ / ‖betaITI lam κ dI2T‖ = dI2T / dB2T := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, div_pow, norm_betaBTI_sq hκ.le, norm_betaITI_sq hκ.le]
  field_simp [hlam.ne', hκ.ne', Real.pi_ne_zero, hdB.ne', hdI.ne']
/-- **Erratum #3 compiling disproof**: explicit 3D Euclidean `3-4-5` configuration (`qBS = 0`,
`qI = [-4, 0, 0]`, `qT = [0, 3, 0]`, `lam = 1`, `N_r = 10 × 10 = 100`) satisfying the triangle
inequality, front half-space `qI 0 ≤ qT 0`, far-field `lam < d`, and `‖β_{B2I}‖ < 1`, while
refuting Eq. `(power2)` and Eq. `(No.:element)` (`N_r ≥ √2/‖β_{B2I}‖` holds yet `P₁ < P₂`). -/
theorem erratum_lemma3_power2_and_threshold :
    let qBS : EuclideanSpace ℝ (Fin 3) := 0
    let qI : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4, 0, 0]
    let qT : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3, 0]
    let dB2T := ‖qT - qBS‖
    let dI2T := ‖qT - qI‖
    let dB2I := ‖qI - qBS‖
    let lam : ℝ := 1
    let κ : ℝ := 1
    let βB2I := betaB2I lam dB2I
    let βITI := betaITI lam κ dI2T
    let βBTI := betaBTI lam κ dB2T dI2T
    let w : Fin 10 × Fin 10 → ℂ :=
      fun p ↦ star (upaResponse 0 0 10 10 p * upaResponse 0 0 10 10 p)
    let P₁ := doubleBouncePower βB2I βITI 0 0 0 0 0 0 10 10 1 1 w
    let P₂ := singleBouncePowerSum βB2I βBTI 0 0 0 0 0 0 0 0 10 10 1 1 w
    qT ≠ qBS ∧ qT ≠ qI ∧ qI ≠ qBS ∧ qI 0 ≤ qT 0 ∧
      lam < dB2T ∧ lam < dI2T ∧ lam < dB2I ∧ ‖βB2I‖ < 1 ∧
      P₂ ≠ 2 * ‖βITI * βB2I‖ ^ 2 * ((1 * 1 : ℕ) : ℝ) ^ 2 * ((10 * 10 : ℕ) : ℝ) ^ 2 ∧
      ((10 * 10 : ℕ) : ℝ) ≥ Real.sqrt 2 / ‖βB2I‖ ∧ P₁ < P₂ := by
  intro qBS qI qT dB2T dI2T dB2I lam κ βB2I βITI βBTI w P₁ P₂
  have hdB2T : dB2T = 3 := by
    have hsq : dB2T ^ 2 = 3 ^ 2 := by
      dsimp only [dB2T]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [qT, qBS]
    nlinarith [norm_nonneg (qT - qBS)]
  have hdB2I : dB2I = 4 := by
    have hsq : dB2I ^ 2 = 4 ^ 2 := by
      dsimp only [dB2I]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [qI, qBS]
    nlinarith [norm_nonneg (qI - qBS)]
  have hdI2T : dI2T = 5 := by
    have hsq : dI2T ^ 2 = 5 ^ 2 := by
      dsimp only [dI2T]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [qT, qI]; norm_num
    nlinarith [norm_nonneg (qT - qI)]
  have hneB : qT ≠ qBS := fun h ↦ by
    have : dB2T = 0 := by simp [dB2T, h]
    linarith
  have hneI : qT ≠ qI := fun h ↦ by
    have : dI2T = 0 := by simp [dI2T, h]
    linarith
  have hneBI : qI ≠ qBS := fun h ↦ by
    have : dB2I = 0 := by simp [dB2I, h]
    linarith
  have hfront : qI 0 ≤ qT 0 := by simp [qI, qT]
  have hb2i_sq : ‖βB2I‖ ^ 2 = 1 / (256 * Real.pi ^ 2) := by
    rw [norm_betaB2I_sq, hdB2I]; norm_num [lam]; ring
  have hb2i : ‖βB2I‖ = 1 / (16 * Real.pi) := by
    have hpos : 0 < 1 / (16 * Real.pi) := by positivity
    refine (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp ?_
    rw [hb2i_sq]; ring
  have hb2i_lt : ‖βB2I‖ < 1 := by
    rw [hb2i, div_lt_one (by positivity)]; linarith [Real.pi_gt_three]
  have hiti_sq : ‖βITI‖ ^ 2 = 1 / (40000 * Real.pi ^ 3) := by
    rw [norm_betaITI_sq zero_le_one, hdI2T]; norm_num [lam]; ring
  have hbti_sq : ‖βBTI‖ ^ 2 = 1 / (14400 * Real.pi ^ 3) := by
    rw [norm_betaBTI_sq zero_le_one, hdB2T, hdI2T]; norm_num [lam]; ring
  have hP1 : P₁ = 625 / (16384 * Real.pi ^ 7) := by
    dsimp only [P₁, w]
    rw [doubleBouncePower_eq, norm_mul, norm_pow, mul_pow, hiti_sq, hb2i_sq]
    norm_num; field_simp [Real.pi_ne_zero]; ring
  have hP2 : P₂ = 25 / (4608 * Real.pi ^ 5) := by
    dsimp only [P₂, w]
    rw [singleBouncePowerSum_eq, norm_mul, mul_pow, hbti_sq, hb2i_sq]
    norm_num; field_simp [Real.pi_ne_zero]; ring
  have hbad : 2 * ‖βITI * βB2I‖ ^ 2 * ((1 * 1 : ℕ) : ℝ) ^ 2 * ((10 * 10 : ℕ) : ℝ) ^ 2 =
      1 / (512 * Real.pi ^ 5) := by
    rw [norm_mul, mul_pow, hiti_sq, hb2i_sq]; norm_num; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hneB, hneI, hneBI, hfront, by rw [hdB2T]; norm_num, by rw [hdI2T]; norm_num,
    by rw [hdB2I]; norm_num, hb2i_lt, ?_, ?_, ?_⟩
  · rw [hP2, hbad]; intro h
    have hnum : (25 : ℝ) / 4608 = 1 / 512 := by
      have hp : Real.pi ^ 5 ≠ 0 := pow_ne_zero 5 Real.pi_ne_zero
      field_simp [hp] at h; linarith
    norm_num at hnum
  · rw [hb2i, div_div_eq_mul_div, div_one, ge_iff_le]
    have h100 : ((10 * 10 : ℕ) : ℝ) = 100 := by norm_num
    rw [h100]
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hsq : (Real.sqrt 2 * (16 * Real.pi)) ^ 2 ≤ (100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow]; nlinarith
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  · rw [hP1, hP2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpi : (225 : ℝ) < 32 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul : (625 : ℝ) * 4608 * Real.pi ^ 5 < 25 * 16384 * Real.pi ^ 7 := by
      nlinarith [pow_pos Real.pi_pos 5]
    nlinarith [pow_pos Real.pi_pos 5]
end Lemma3

/-! ## Section IV.1: On-Grid IRS Beam Scanning Codebook (`476–500`) -/

section OnGridScanning
/-- Uniform grid angle on `[-1, 1]` partitioned into `T₂ - 1` subintervals by `T₂` beams. -/
def irsGridAngle (T₂ : ℕ) (k : Fin T₂) : ℝ := -1 + 2 * (k : ℝ) / ((T₂ : ℝ) - 1)
theorem irsGridAngle_def :
    @irsGridAngle = fun (T₂ : ℕ) (k : Fin T₂) ↦ -1 + 2 * (k : ℝ) / ((T₂ : ℝ) - 1) := by rfl
@[simp] theorem irsGridAngle_apply (T₂ : ℕ) (k : Fin T₂) :
    irsGridAngle T₂ k = -1 + 2 * (k : ℝ) / ((T₂ : ℝ) - 1) := by rfl
/-- Raw literal grid formula written in Eqs. `(478)–(479)` with denominator `T₂` and offset
`k + 1`. -/
def irsRawGridAngle (T₂ : ℕ) (k : Fin T₂) : ℝ := -1 + 2 * ((k : ℝ) + 1) / (T₂ : ℝ)
theorem irsRawGridAngle_def :
    @irsRawGridAngle = fun (T₂ : ℕ) (k : Fin T₂) ↦ -1 + 2 * ((k : ℝ) + 1) / (T₂ : ℝ) := by rfl
@[simp] theorem irsRawGridAngle_apply (T₂ : ℕ) (k : Fin T₂) :
    irsRawGridAngle T₂ k = -1 + 2 * ((k : ℝ) + 1) / (T₂ : ℝ) := by rfl
/-- Grid bounds `irsGridAngle T₂ k ∈ [-1, 1]` for `2 ≤ T₂`. -/
theorem irsGridAngle_mem_Icc {T₂ : ℕ} (hT : 2 ≤ T₂) (k : Fin T₂) :
    -1 ≤ irsGridAngle T₂ k ∧ irsGridAngle T₂ k ≤ 1 := by
  have hT1 : (0 : ℝ) < (T₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T₂ := by exact_mod_cast hT
    linarith
  have hk_le : (k : ℝ) ≤ (T₂ : ℝ) - 1 := by
    have : (k.val + 1 : ℝ) ≤ T₂ := by exact_mod_cast k.isLt
    linarith
  rw [irsGridAngle_apply]
  refine ⟨by linarith [div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k.val)) hT1.le], ?_⟩
  have hdiv : 2 * (k : ℝ) / ((T₂ : ℝ) - 1) ≤ 2 := (div_le_iff₀ hT1).mpr (by linarith)
  linarith
/-- Strict monotonicity of `irsGridAngle T₂` for `2 ≤ T₂`. -/
theorem irsGridAngle_strictMono {T₂ : ℕ} (hT : 2 ≤ T₂) : StrictMono (irsGridAngle T₂) := by
  intro a b hab
  have hT1 : (0 : ℝ) < (T₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T₂ := by exact_mod_cast hT
    linarith
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  simp only [irsGridAngle_apply]; gcongr
/-- **Eqs. `(478)–(479)` grid erratum**: literal formula `irsRawGridAngle` omits the left endpoint
`-1` and disagrees with `irsGridAngle` (matching prose `L476` and `(497)–(498)`) on every index
`k` with `k + 1 < T₂`. -/
theorem erratum_irsCodebook_grid_eq29_30 {T₂ : ℕ} (hT : 2 ≤ T₂) :
    (∀ k : Fin T₂, -1 < irsRawGridAngle T₂ k) ∧
    (-1 ∉ Set.range (irsRawGridAngle T₂)) ∧
    irsGridAngle T₂ ⟨0, by omega⟩ = -1 ∧
    irsGridAngle T₂ ⟨T₂ - 1, by omega⟩ = 1 ∧
    (∀ k : Fin T₂, k.val + 1 < T₂ → irsRawGridAngle T₂ k ≠ irsGridAngle T₂ k) := by
  have hT0 : (0 : ℝ) < (T₂ : ℝ) := by exact_mod_cast (by omega : 0 < T₂)
  have hT1 : (0 : ℝ) < (T₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T₂ := by exact_mod_cast hT
    linarith
  have hlt : ∀ k : Fin T₂, -1 < irsRawGridAngle T₂ k := fun k ↦ by
    rw [irsRawGridAngle_apply]
    have : 0 < 2 * ((k : ℝ) + 1) / (T₂ : ℝ) := by positivity
    linarith
  refine ⟨hlt, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩; exact absurd hk (ne_of_gt (hlt k))
  · simp [irsGridAngle_apply]
  · simp only [irsGridAngle_apply, Nat.cast_sub (by omega : 1 ≤ T₂), Nat.cast_one]
    field_simp [hT1.ne']; ring
  · intro k hk heq
    simp only [irsRawGridAngle_apply, irsGridAngle_apply] at heq
    have hcross : 2 * ((k : ℝ) + 1) / (T₂ : ℝ) = 2 * (k : ℝ) / ((T₂ : ℝ) - 1) := by linarith
    rw [div_eq_div_iff hT0.ne' hT1.ne'] at hcross
    have hkR : (k : ℝ) + 1 < (T₂ : ℝ) := by exact_mod_cast hk
    linarith
/-- Steering-vector inner-product peak uniqueness on `|μ₁ - μ₂| < 2` whenever `2 ≤ N`. -/
theorem steeringVector_dotProduct_star_norm_sq_eq_iff {N : ℕ} (hN : 2 ≤ N) {μ₁ μ₂ : ℝ}
    (hdiff : |μ₁ - μ₂| < 2) :
    ‖steeringVector μ₁ N ⬝ᵥ star (steeringVector μ₂ N)‖ ^ 2 = (N : ℝ) ^ 2 ↔ μ₁ = μ₂ := by
  refine ⟨fun hsq ↦ ?_, fun h ↦ by subst h; exact (problem2_achieved μ₁ N).2⟩
  let w : Fin N → ℂ := fun k ↦ steeringVector μ₁ N k * star (steeringVector μ₂ N k)
  have hnorm_w (k : Fin N) : ‖w k‖ = 1 := by
    dsimp [w]
    rw [norm_mul, norm_steeringVector_apply, Complex.norm_conj, norm_steeringVector_apply, mul_one]
  have hsum_re : ∑ p : Fin N × Fin N, (w p.1 * star (w p.2)).re =
      ∑ _p : Fin N × Fin N, (1 : ℝ) := by
    have hexp : ‖∑ k : Fin N, w k‖ ^ 2 = ∑ p : Fin N × Fin N, (w p.1 * star (w p.2)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self]
      rw [map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm ((starRingEnd ℂ) (w j)) (w i)]; rfl
    have hcard : ∑ _p : Fin N × Fin N, (1 : ℝ) = (N : ℝ) ^ 2 := by
      simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    have hdot : steeringVector μ₁ N ⬝ᵥ star (steeringVector μ₂ N) = ∑ k : Fin N, w k := rfl
    rw [hdot, hexp] at hsq
    exact hsq.trans hcard.symm
  have hterm : (w ⟨1, by omega⟩ * star (w ⟨0, by omega⟩)).re = 1 := by
    refine (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin N × Fin N)))
      (f := fun p ↦ (w p.1 * star (w p.2)).re) (g := fun _ ↦ (1 : ℝ)) fun p _ ↦ ?_).mp
      hsum_re (⟨1, by omega⟩, ⟨0, by omega⟩) (Finset.mem_univ _)
    exact (Complex.re_le_norm _).trans_eq (by
      rw [norm_mul, norm_star, hnorm_w, hnorm_w, mul_one])
  have hw01 : w ⟨1, by omega⟩ * star (w ⟨0, by omega⟩) =
      Complex.exp (Complex.I * ((Real.pi * (μ₁ - μ₂) : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [star_mul, star_star]
    have hstar (φ : ℝ) (k : Fin N) : star (steeringVector φ N k) = steeringVector (-φ) N k :=
      congrFun (star_steeringVector φ N) k
    simp_rw [hstar]
    simp only [steeringVector_apply, ← Complex.exp_add]
    congr 1; simp; ring
  have hcos : Real.cos (Real.pi * (μ₁ - μ₂)) = 1 := by
    rw [hw01, show Complex.I * ((Real.pi * (μ₁ - μ₂) : ℝ) : ℂ) =
        ((Real.pi * (μ₁ - μ₂) : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re] at hterm
    exact hterm
  have hlt1 : -(2 * Real.pi) < Real.pi * (μ₁ - μ₂) := by
    have := abs_lt.mp hdiff; nlinarith [Real.pi_pos]
  have hlt2 : Real.pi * (μ₁ - μ₂) < 2 * Real.pi := by
    have := abs_lt.mp hdiff; nlinarith [Real.pi_pos]
  rcases mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hcos) with hpi0 | hsub
  · exact absurd hpi0 Real.pi_ne_zero
  · linarith
/-- Separable on-grid IRS scanning beam `b_r^*(μ_k, ν_l)` matching Eqs. `(478)–(479)`. -/
def irsScanBeam (Nry Nrz T₂y T₂z : ℕ) (k : Fin T₂y) (l : Fin T₂z) : Fin Nry × Fin Nrz → ℂ :=
  fun p ↦ star (steeringVector (irsGridAngle T₂y k) Nry) p.1 *
    star (steeringVector (irsGridAngle T₂z l) Nrz) p.2
theorem irsScanBeam_def (Nry Nrz T₂y T₂z : ℕ) (k : Fin T₂y) (l : Fin T₂z) :
    irsScanBeam Nry Nrz T₂y T₂z k l = fun p ↦ star (steeringVector (irsGridAngle T₂y k) Nry) p.1 *
      star (steeringVector (irsGridAngle T₂z l) Nrz) p.2 := by rfl
@[simp] theorem irsScanBeam_apply (Nry Nrz T₂y T₂z : ℕ) (k : Fin T₂y) (l : Fin T₂z)
    (p : Fin Nry × Fin Nrz) : irsScanBeam Nry Nrz T₂y T₂z k l p =
      star (steeringVector (irsGridAngle T₂y k) Nry) p.1 *
        star (steeringVector (irsGridAngle T₂z l) Nrz) p.2 := by rfl
/-- Noiseless Stage-II IRS scan signal `ỹ_{BS}^{II}[i, j]` matching Eq. `(492)`. -/
def irsScanSignal (α : ℂ) (μ ν : ℝ) (Nry Nrz : ℕ) (wy : Fin Nry → ℂ) (wz : Fin Nrz → ℂ) : ℂ :=
  α * (steeringVector μ Nry ⬝ᵥ wy) ^ 2 * (steeringVector ν Nrz ⬝ᵥ wz) ^ 2
theorem irsScanSignal_def (α : ℂ) (μ ν : ℝ) (Nry Nrz : ℕ) (wy : Fin Nry → ℂ) (wz : Fin Nrz → ℂ) :
    irsScanSignal α μ ν Nry Nrz wy wz =
      α * (steeringVector μ Nry ⬝ᵥ wy) ^ 2 * (steeringVector ν Nrz ⬝ᵥ wz) ^ 2 := by rfl
@[simp] theorem irsScanSignal_apply (α : ℂ) (μ ν : ℝ) (Nry Nrz : ℕ) (wy : Fin Nry → ℂ)
    (wz : Fin Nrz → ℂ) : irsScanSignal α μ ν Nry Nrz wy wz =
      α * (steeringVector μ Nry ⬝ᵥ wy) ^ 2 * (steeringVector ν Nrz ⬝ᵥ wz) ^ 2 := by rfl
private lemma upaResponse_dotProduct_sep (μ ν : ℝ) (Nry Nrz : ℕ) (wy : Fin Nry → ℂ)
    (wz : Fin Nrz → ℂ) :
    upaResponse μ ν Nry Nrz ⬝ᵥ (fun p : Fin Nry × Fin Nrz ↦ wy p.1 * wz p.2) =
      (steeringVector μ Nry ⬝ᵥ wy) * (steeringVector ν Nrz ⬝ᵥ wz) := by
  simp only [dotProduct, upaResponse_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem irsScanSignal_eq_upa (α : ℂ) (μ ν : ℝ) (Nry Nrz : ℕ) (wy : Fin Nry → ℂ)
    (wz : Fin Nrz → ℂ) :
    irsScanSignal α μ ν Nry Nrz wy wz =
      α * (upaResponse μ ν Nry Nrz ⬝ᵥ fun p ↦ wy p.1 * wz p.2) ^ 2 := by
  rw [irsScanSignal_apply, upaResponse_dotProduct_sep]; ring
private lemma upaResponse_dotProduct_irsScanBeam (μ ν : ℝ) (Nry Nrz T₂y T₂z : ℕ)
    (k : Fin T₂y) (l : Fin T₂z) :
    upaResponse μ ν Nry Nrz ⬝ᵥ irsScanBeam Nry Nrz T₂y T₂z k l =
      (steeringVector μ Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y k) Nry)) *
        (steeringVector ν Nrz ⬝ᵥ star (steeringVector (irsGridAngle T₂z l) Nrz)) :=
  upaResponse_dotProduct_sep _ _ _ _ _ _
/-- **Noiseless on-grid IRS beam-scanning recovery**: global ULA/UPA beam-gain maximization and
exact DoA recovery via Eqs. `(497)–(498)`. -/
theorem irsScanBeam_noiseless_exact {Nry Nrz T₁ T₂y T₂z : ℕ}
    (hNry : 0 < Nry) (hNrz : 0 < Nrz) (hTy : 2 ≤ T₂y) (hTz : 2 ≤ T₂z)
    {μ ν : ℝ} {k₀ : Fin T₂y} {l₀ : Fin T₂z}
    (hμ : μ = irsGridAngle T₂y k₀) (hν : ν = irsGridAngle T₂z l₀) :
    (∀ k : Fin T₂y,
      ‖steeringVector μ Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y k) Nry)‖ ^ 2 ≤
        (Nry : ℝ) ^ 2) ∧
    ‖steeringVector μ Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y k₀) Nry)‖ ^ 2 =
      (Nry : ℝ) ^ 2 ∧
    (∀ k : Fin T₂y, ∀ l : Fin T₂z,
      ‖upaResponse μ ν Nry Nrz ⬝ᵥ irsScanBeam Nry Nrz T₂y T₂z k l‖ ^ 2 ≤
        ((Nry * Nrz : ℕ) : ℝ) ^ 2) ∧
    ‖upaResponse μ ν Nry Nrz ⬝ᵥ irsScanBeam Nry Nrz T₂y T₂z k₀ l₀‖ ^ 2 =
      ((Nry * Nrz : ℕ) : ℝ) ^ 2 ∧ 0 < ((Nry * Nrz : ℕ) : ℝ) ^ 2 ∧
    (-1 + 2 / ((T₂y : ℝ) - 1) * (((T₁ + 1 + k₀.val : ℕ) : ℝ) - (T₁ : ℝ) - 1) = μ) ∧
    (-1 + 2 / ((T₂z : ℝ) - 1) *
      (((T₁ + T₂y + 1 + l₀.val : ℕ) : ℝ) - (T₂y : ℝ) - (T₁ : ℝ) - 1) = ν) := by
  have hy_ub : ∀ k : Fin T₂y,
      ‖steeringVector μ Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y k) Nry)‖ ^ 2 ≤
        (Nry : ℝ) ^ 2 := fun k ↦
    problem2_upper_bound μ Nry _ (norm_star_steeringVector_apply _ Nry)
  have hz_ub : ∀ l : Fin T₂z,
      ‖steeringVector ν Nrz ⬝ᵥ star (steeringVector (irsGridAngle T₂z l) Nrz)‖ ^ 2 ≤
        (Nrz : ℝ) ^ 2 := fun l ↦
    problem2_upper_bound ν Nrz _ (norm_star_steeringVector_apply _ Nrz)
  have hy_eq : ‖steeringVector μ Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y k₀) Nry)‖ ^ 2 =
      (Nry : ℝ) ^ 2 := by rw [hμ]; exact (problem2_achieved (irsGridAngle T₂y k₀) Nry).2
  have hz_eq : ‖steeringVector ν Nrz ⬝ᵥ star (steeringVector (irsGridAngle T₂z l₀) Nrz)‖ ^ 2 =
      (Nrz : ℝ) ^ 2 := by rw [hν]; exact (problem2_achieved (irsGridAngle T₂z l₀) Nrz).2
  have hne (T : ℕ) (hT : 2 ≤ T) : (T : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (by omega : 1 < T)))
  refine ⟨hy_ub, hy_eq, fun k l ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [upaResponse_dotProduct_irsScanBeam, norm_mul, mul_pow, Nat.cast_mul, mul_pow]
    exact mul_le_mul (hy_ub k) (hz_ub l) (sq_nonneg _) (sq_nonneg _)
  · rw [upaResponse_dotProduct_irsScanBeam, norm_mul, mul_pow, hy_eq, hz_eq, Nat.cast_mul,
      mul_pow]
  · have : 0 < Nry * Nrz := Nat.mul_pos hNry hNrz; positivity
  · rw [hμ, irsGridAngle_apply]; push_cast; field_simp [hne T₂y hTy]; ring
  · rw [hν, irsGridAngle_apply]; push_cast; field_simp [hne T₂z hTz]; ring
/-- **Sequential IRS scan criterion Eq. `(485)–(500)`**: sweeping `y`-beams for fixed nonzero
`wz₀` maximizes `‖ỹ_{BS}^{II}[i, j]‖²` uniquely (up to `±2` endpoint ambiguity) at `k₀`, and then
sweeping `z`-beams with `wy* = star (u(μ_{k₀}))` maximizes received power uniquely at `l₀`,
recovering `(μ, ν)` and `(μ_{I2T}^D, ν_{I2T}^D) = (μ - μA, ν - νA)`. -/
theorem irsScanBeam_noiseless_sequential {Nry Nrz T₁ T₂y T₂z : ℕ}
    (hNry : 2 ≤ Nry) (hNrz : 2 ≤ Nrz) (hTy : 2 ≤ T₂y) (hTz : 2 ≤ T₂z)
    {α : ℂ} (hα : α ≠ 0) (μA νA : ℝ) {μ ν : ℝ} {k₀ : Fin T₂y} {l₀ : Fin T₂z}
    (hμ : μ = irsGridAngle T₂y k₀) (hν : ν = irsGridAngle T₂z l₀)
    {wz₀ : Fin Nrz → ℂ} (hwz : steeringVector ν Nrz ⬝ᵥ wz₀ ≠ 0) :
    let wy := fun k : Fin T₂y ↦ star (steeringVector (irsGridAngle T₂y k) Nry)
    let wz := fun l : Fin T₂z ↦ star (steeringVector (irsGridAngle T₂z l) Nrz)
    (∀ k : Fin T₂y, ‖irsScanSignal α μ ν Nry Nrz (wy k) wz₀‖ ^ 2 ≤
      ‖irsScanSignal α μ ν Nry Nrz (wy k₀) wz₀‖ ^ 2) ∧
    (∀ k : Fin T₂y, |μ - irsGridAngle T₂y k| < 2 →
      (‖irsScanSignal α μ ν Nry Nrz (wy k) wz₀‖ ^ 2 =
        ‖irsScanSignal α μ ν Nry Nrz (wy k₀) wz₀‖ ^ 2 ↔ k = k₀)) ∧
    (∀ l : Fin T₂z, ‖irsScanSignal α μ ν Nry Nrz (wy k₀) (wz l)‖ ^ 2 ≤
      ‖irsScanSignal α μ ν Nry Nrz (wy k₀) (wz l₀)‖ ^ 2) ∧
    (∀ l : Fin T₂z, |ν - irsGridAngle T₂z l| < 2 →
      (‖irsScanSignal α μ ν Nry Nrz (wy k₀) (wz l)‖ ^ 2 =
        ‖irsScanSignal α μ ν Nry Nrz (wy k₀) (wz l₀)‖ ^ 2 ↔ l = l₀)) ∧
    (-1 + 2 / ((T₂y : ℝ) - 1) * (((T₁ + 1 + k₀.val : ℕ) : ℝ) - (T₁ : ℝ) - 1) - μA = μ - μA) ∧
    (-1 + 2 / ((T₂z : ℝ) - 1) *
      (((T₁ + T₂y + 1 + l₀.val : ℕ) : ℝ) - (T₂y : ℝ) - (T₁ : ℝ) - 1) - νA = ν - νA) := by
  intro wy wz
  have hbase := irsScanBeam_noiseless_exact (by omega : 0 < Nry) (by omega : 0 < Nrz)
    hTy hTz hμ hν (T₁ := T₁)
  have hnorm_eq (wy' : Fin Nry → ℂ) (wz' : Fin Nrz → ℂ) :
      ‖irsScanSignal α μ ν Nry Nrz wy' wz'‖ ^ 2 =
        ‖α‖ ^ 2 * (‖steeringVector μ Nry ⬝ᵥ wy'‖ ^ 2) ^ 2 *
          (‖steeringVector ν Nrz ⬝ᵥ wz'‖ ^ 2) ^ 2 := by
    rw [irsScanSignal_apply, norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow]
  have hy_eq : ‖steeringVector μ Nry ⬝ᵥ wy k₀‖ ^ 2 = (Nry : ℝ) ^ 2 := hbase.2.1
  have hz_eq : ‖steeringVector ν Nrz ⬝ᵥ wz l₀‖ ^ 2 = (Nrz : ℝ) ^ 2 := by
    rw [hν]; exact (problem2_achieved (irsGridAngle T₂z l₀) Nrz).2
  have hc_pos : 0 < ‖α‖ ^ 2 * (‖steeringVector ν Nrz ⬝ᵥ wz₀‖ ^ 2) ^ 2 := by
    have := norm_pos_iff.mpr hα; have := norm_pos_iff.mpr hwz; positivity
  have hy_pos : 0 < ‖α‖ ^ 2 * (‖steeringVector μ Nry ⬝ᵥ wy k₀‖ ^ 2) ^ 2 := by
    have := norm_pos_iff.mpr hα
    rw [hy_eq]
    have : (0 : ℝ) < Nry := by positivity
    positivity
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun l ↦ ?_, fun l hl ↦ ?_, by linarith [hbase.2.2.2.2.2.1],
    by linarith [hbase.2.2.2.2.2.2]⟩
  · rw [hnorm_eq, hnorm_eq, hy_eq]
    have hle := hbase.1 k
    have hsq : (‖steeringVector μ Nry ⬝ᵥ wy k‖ ^ 2) ^ 2 ≤ ((Nry : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hle 2
    nlinarith [mul_nonneg (sq_nonneg ‖α‖) (sq_nonneg (‖steeringVector ν Nrz ⬝ᵥ wz₀‖ ^ 2))]
  · rw [hnorm_eq, hnorm_eq, hy_eq]
    have hmul : ‖α‖ ^ 2 * (‖steeringVector μ Nry ⬝ᵥ wy k‖ ^ 2) ^ 2 *
          (‖steeringVector ν Nrz ⬝ᵥ wz₀‖ ^ 2) ^ 2 =
        ‖α‖ ^ 2 * ((Nry : ℝ) ^ 2) ^ 2 * (‖steeringVector ν Nrz ⬝ᵥ wz₀‖ ^ 2) ^ 2 ↔
        (‖steeringVector μ Nry ⬝ᵥ wy k‖ ^ 2) ^ 2 = ((Nry : ℝ) ^ 2) ^ 2 := by
      constructor
      · intro h; apply mul_left_cancel₀ hc_pos.ne'; linarith
      · intro h; rw [h]
    rw [hmul, sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _),
      steeringVector_dotProduct_star_norm_sq_eq_iff hNry hk, hμ]
    exact (irsGridAngle_strictMono hTy).injective.eq_iff.trans eq_comm
  · rw [hnorm_eq, hnorm_eq, hz_eq]
    have hle : ‖steeringVector ν Nrz ⬝ᵥ wz l‖ ^ 2 ≤ (Nrz : ℝ) ^ 2 :=
      problem2_upper_bound ν Nrz _ (norm_star_steeringVector_apply _ Nrz)
    have hsq : (‖steeringVector ν Nrz ⬝ᵥ wz l‖ ^ 2) ^ 2 ≤ ((Nrz : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hle 2
    nlinarith [hy_pos]
  · rw [hnorm_eq, hnorm_eq, hz_eq]
    rw [mul_eq_mul_left_iff, or_iff_left hy_pos.ne', sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _),
      steeringVector_dotProduct_star_norm_sq_eq_iff hNrz hl, hν]
    exact (irsGridAngle_strictMono hTz).injective.eq_iff.trans eq_comm
end OnGridScanning

/-! ## Section IV.2: Case-1 Model, Lemma 4, Erratum #4, Theorem 2 & 3-Beam Witness -/

section Case1
/-- Stage-II quadratic-form matrix `Q = q qᵀ` from Eq. `(504)` and `(1020)`. -/
def stageIIQMat (μ ν : ℝ) (Nry Nrz : ℕ) : Matrix (Fin Nry × Fin Nrz) (Fin Nry × Fin Nrz) ℂ :=
  upaGramMatrix μ ν Nry Nrz
theorem stageIIQMat_def : @stageIIQMat = upaGramMatrix := by rfl
@[simp] theorem stageIIQMat_apply (μ ν : ℝ) (Nry Nrz : ℕ) (p q : Fin Nry × Fin Nrz) :
    stageIIQMat μ ν Nry Nrz p q = upaResponse μ ν Nry Nrz p * upaResponse μ ν Nry Nrz q :=
  upaGramMatrix_apply μ ν Nry Nrz p q
/-- Azimuth derivative `Q_μ = q̇_μ qᵀ + q q̇_μᵀ` of `stageIIQMat` from Eq. `(1020)`. -/
def stageIIQDerivMu (μ ν : ℝ) (Nry Nrz : ℕ) :
    Matrix (Fin Nry × Fin Nrz) (Fin Nry × Fin Nrz) ℂ := upaGramDerivMu μ ν Nry Nrz
theorem stageIIQDerivMu_def : @stageIIQDerivMu = upaGramDerivMu := by rfl
@[simp] theorem stageIIQDerivMu_apply (μ ν : ℝ) (Nry Nrz : ℕ) (p q : Fin Nry × Fin Nrz) :
    stageIIQDerivMu μ ν Nry Nrz p q = upaDerivMu μ ν Nry Nrz p * upaResponse μ ν Nry Nrz q +
      upaResponse μ ν Nry Nrz p * upaDerivMu μ ν Nry Nrz q :=
  upaGramDerivMu_apply μ ν Nry Nrz p q
/-- Elevation derivative `Q_ν = q̇_ν qᵀ + q q̇_νᵀ` of `stageIIQMat` from Eq. `(1020)`. -/
def stageIIQDerivNu (μ ν : ℝ) (Nry Nrz : ℕ) :
    Matrix (Fin Nry × Fin Nrz) (Fin Nry × Fin Nrz) ℂ := upaGramDerivNu μ ν Nry Nrz
theorem stageIIQDerivNu_def : @stageIIQDerivNu = upaGramDerivNu := by rfl
@[simp] theorem stageIIQDerivNu_apply (μ ν : ℝ) (Nry Nrz : ℕ) (p q : Fin Nry × Fin Nrz) :
    stageIIQDerivNu μ ν Nry Nrz p q = upaDerivNu μ ν Nry Nrz p * upaResponse μ ν Nry Nrz q +
      upaResponse μ ν Nry Nrz p * upaDerivNu μ ν Nry Nrz q :=
  upaGramDerivNu_apply μ ν Nry Nrz p q
/-- Quadratic form identity `(q ⬝ᵥ w)^2 = wᵀ Q w` matching Eq. `(504)`. -/
theorem dotProduct_upaGramMatrix_self (μ ν : ℝ) (Nry Nrz : ℕ) (w : Fin Nry × Fin Nrz → ℂ) :
    (upaResponse μ ν Nry Nrz ⬝ᵥ w) ^ 2 = w ⬝ᵥ (stageIIQMat μ ν Nry Nrz *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, stageIIQMat_apply, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dotProduct_symm_outer {m : Type*} [Fintype m] (f g w : m → ℂ) :
    2 * (f ⬝ᵥ w) * (g ⬝ᵥ w) = w ⬝ᵥ ((Matrix.vecMulVec g f + Matrix.vecMulVec f g) *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.vecMulVec_apply]
  have h (p : m) : w p * ∑ q : m, (g p * f q + f p * g q) * w q =
      (g p * w p) * (∑ q, f q * w q) + (f p * w p) * (∑ q, g q * w q) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
/-- Quadratic form identity `2 (q ⬝ᵥ w) (q̇_μ ⬝ᵥ w) = wᵀ Q_μ w` matching Eq. `(995)`. -/
theorem dotProduct_upaGramDerivMu_self (μ ν : ℝ) (Nry Nrz : ℕ) (w : Fin Nry × Fin Nrz → ℂ) :
    2 * (upaResponse μ ν Nry Nrz ⬝ᵥ w) * (upaDerivMu μ ν Nry Nrz ⬝ᵥ w) =
      w ⬝ᵥ (stageIIQDerivMu μ ν Nry Nrz *ᵥ w) := by
  rw [stageIIQDerivMu_def, upaGramDerivMu_def]; exact dotProduct_symm_outer _ _ _
/-- Quadratic form identity `2 (q ⬝ᵥ w) (q̇_ν ⬝ᵥ w) = wᵀ Q_ν w`. -/
theorem dotProduct_upaGramDerivNu_self (μ ν : ℝ) (Nry Nrz : ℕ) (w : Fin Nry × Fin Nrz → ℂ) :
    2 * (upaResponse μ ν Nry Nrz ⬝ᵥ w) * (upaDerivNu μ ν Nry Nrz ⬝ᵥ w) =
      w ⬝ᵥ (stageIIQDerivNu μ ν Nry Nrz *ᵥ w) := by
  rw [stageIIQDerivNu_def, upaGramDerivNu_def]; exact dotProduct_symm_outer _ _ _
private lemma hasFDerivAt_upaResponse_coords {n : ℕ} (i j : Fin n) (Ny Nz : ℕ)
    (p : Fin Ny × Fin Nz) (η : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ upaResponse (x i) (x j) Ny Nz p)
      (((proj (R := ℝ) i).smulRight (upaDerivMu (η i) (η j) Ny Nz p)) +
        ((proj (R := ℝ) j).smulRight (upaDerivNu (η i) (η j) Ny Nz p))) η := by
  let cy := ((2 * (p.1 : ℝ) - (Ny : ℝ) + 1) * Real.pi / 2 : ℝ)
  let cz := ((2 * (p.2 : ℝ) - (Nz : ℝ) + 1) * Real.pi / 2 : ℝ)
  let L : (Fin n → ℝ) →L[ℝ] ℂ := ((proj (R := ℝ) i).smulRight (Complex.I * (cy : ℂ))) +
    ((proj (R := ℝ) j).smulRight (Complex.I * (cz : ℂ)))
  have hEq : (fun x : Fin n → ℝ ↦ upaResponse (x i) (x j) Ny Nz p) = fun x ↦ Complex.exp (L x) := by
    ext x; simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Complex.real_smul, upaResponse_apply, steeringVector_apply,
      ← Complex.exp_add]; congr 1; simp only [cy, cz]; push_cast; ring
  rw [hEq]; refine L.hasFDerivAt.cexp.congr_fderiv ?_
  ext v; rw [smul_apply, smul_eq_mul, (congrFun hEq η).symm]
  simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Complex.real_smul, upaDerivMu_apply, upaDerivNu_apply, upaResponse_apply, steeringDeriv_apply,
    cy, cz]; push_cast; ring
/-- Fréchet derivative of `x ↦ upaResponse (x i) (x j) Ny Nz ⬝ᵥ w` at `η`. -/
theorem hasFDerivAt_upaResponse_dot {n : ℕ} (i j : Fin n) (Ny Nz : ℕ)
    (w : Fin Ny × Fin Nz → ℂ) (η : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ upaResponse (x i) (x j) Ny Nz ⬝ᵥ w)
      (((proj (R := ℝ) i).smulRight (upaDerivMu (η i) (η j) Ny Nz ⬝ᵥ w)) +
        ((proj (R := ℝ) j).smulRight (upaDerivNu (η i) (η j) Ny Nz ⬝ᵥ w))) η := by
  refine (HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
    (hasFDerivAt_upaResponse_coords i j Ny Nz p η).mul_const (w p)).congr_fderiv ?_
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Complex.real_smul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Equality between effective isotropic noise `σ_eff = √(N_BS) * σ` and `(N_BS * σ²) • 1`. -/
theorem properComplexGaussianMeasure_effVar_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : κ → ℂ) (NBSy NBSz : ℕ) (σ : ℝ) :
    properComplexGaussianMeasure m ((((Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ) ^ 2 : ℝ) : ℂ) • 1) =
      properComplexGaussianMeasure m ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1) := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
/-- Transport `HasLinearScoreOpAt` across pointwise equal measure families. -/
theorem hasLinearScoreOpAt_congr {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P₁ P₂ : E → MeasureTheory.Measure Ω}
    (hP : ∀ η, P₁ η = P₂ η) {θ : E} {S : E →L[ℝ] MeasureTheory.Lp ℝ 2 (P₁ θ)}
    (h : HasLinearScoreOpAt P₁ θ S) : HasLinearScoreOpAt P₂ θ ((hP θ) ▸ S) := by
  have hfun : P₁ = P₂ := funext hP; cases hfun; exact h
/-- Slepian–Bangs linear score validity for variance `(NBSy * NBSz) * σ^2 • 1`. -/
theorem hasLinearScoreOpAt_properComplexGaussian_cov_eq {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {NBSy NBSz : ℕ} (hNBSy : 0 < NBSy) (hNBSz : 0 < NBSz) {σ : ℝ} (hσ : σ ≠ 0)
    {u : E → κ → ℂ} {u' : E →L[ℝ] (κ → ℂ)} {η₀ : E} (hu : HasFDerivAt u u' η₀) :
    HasLinearScoreOpAt
        (fun η ↦ properComplexGaussianMeasure (u η) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))
        η₀ ((properComplexGaussianMeasure_effVar_eq (u η₀) NBSy NBSz σ) ▸
          properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ) u u' η₀) :=
  hasLinearScoreOpAt_congr (fun η ↦ properComplexGaussianMeasure_effVar_eq (u η) NBSy NBSz σ)
    (hasLinearScoreOpAt_properComplexGaussian_isotropic
      (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.mul_pos hNBSy hNBSz)) hσ) hu)
/-- Transport `fisherMatrix` across a measure equality cast. -/
theorem fisherMatrix_measure_eq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ₁ μ₂ : MeasureTheory.Measure Ω} (hμ : μ₁ = μ₂)
    (S : (ι → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ₁) : fisherMatrix (hμ ▸ S) = fisherMatrix S := by
  cases hμ; rfl
/-- Stage-II Case-1 stacked mean vector `u_{IRS}^{II}(η)` on `η = ![μ, ν, Re α, Im α]`. -/
def caseIMean (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) : Fin T₂ → ℂ :=
  fun t ↦ ((η 2 : ℂ) + (η 3 : ℂ) * Complex.I) * (upaResponse (η 0) (η 1) Nry Nrz ⬝ᵥ wIRS t) ^ 2
theorem caseIMean_def (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) :
    caseIMean Nry Nrz T₂ wIRS = fun η t ↦
      ((η 2 : ℂ) + (η 3 : ℂ) * Complex.I) * (upaResponse (η 0) (η 1) Nry Nrz ⬝ᵥ wIRS t) ^ 2 := by
  rfl
@[simp] theorem caseIMean_apply (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) (t : Fin T₂) : caseIMean Nry Nrz T₂ wIRS η t =
      ((η 2 : ℂ) + (η 3 : ℂ) * Complex.I) * (upaResponse (η 0) (η 1) Nry Nrz ⬝ᵥ wIRS t) ^ 2 := by
  rfl
/-- Quadratic-matrix form `u_{IRS}^{II}[t] = α w[t]ᵀ Q w[t]` matching Eq. `(513)`. -/
theorem caseIMean_eq_quad (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) (t : Fin T₂) :
    caseIMean Nry Nrz T₂ wIRS η t = ((η 2 : ℂ) + (η 3 : ℂ) * Complex.I) *
      (wIRS t ⬝ᵥ (stageIIQMat (η 0) (η 1) Nry Nrz *ᵥ wIRS t)) := by
  rw [caseIMean_apply, dotProduct_upaGramMatrix_self]
/-- Partial sensitivity vectors `∂u_{IRS}^{II} / ∂η_k` (`k : Fin 4`) for Case-1 CRB. -/
def caseIPartial (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) (k : Fin 4) (t : Fin T₂) : ℂ :=
  let α : ℂ := (η 2 : ℂ) + (η 3 : ℂ) * Complex.I
  match k with
  | 0 => α * (wIRS t ⬝ᵥ (stageIIQDerivMu (η 0) (η 1) Nry Nrz *ᵥ wIRS t))
  | 1 => α * (wIRS t ⬝ᵥ (stageIIQDerivNu (η 0) (η 1) Nry Nrz *ᵥ wIRS t))
  | 2 => wIRS t ⬝ᵥ (stageIIQMat (η 0) (η 1) Nry Nrz *ᵥ wIRS t)
  | 3 => Complex.I * (wIRS t ⬝ᵥ (stageIIQMat (η 0) (η 1) Nry Nrz *ᵥ wIRS t))
/-- Fréchet derivative of `caseIMean` at `η : Fin 4 → ℝ`. -/
def caseIMeanDeriv (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin T₂ → ℂ) :=
  ∑ k : Fin 4, (proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).smulRight
    (caseIPartial Nry Nrz T₂ wIRS η k)
theorem caseIMeanDeriv_def (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) : caseIMeanDeriv Nry Nrz T₂ wIRS η = ∑ k : Fin 4,
      (proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).smulRight (caseIPartial Nry Nrz T₂ wIRS η k) := by
  rfl
/-- Componentwise evaluation of `caseIMeanDeriv` on a direction `v : Fin 4 → ℝ`. -/
theorem caseIMeanDeriv_apply (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η v : Fin 4 → ℝ) (t : Fin T₂) :
    caseIMeanDeriv Nry Nrz T₂ wIRS η v t = ((η 2 : ℂ) + (η 3 : ℂ) * Complex.I) *
        ((v 0 : ℂ) * (wIRS t ⬝ᵥ (stageIIQDerivMu (η 0) (η 1) Nry Nrz *ᵥ wIRS t)) +
         (v 1 : ℂ) * (wIRS t ⬝ᵥ (stageIIQDerivNu (η 0) (η 1) Nry Nrz *ᵥ wIRS t))) +
      ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) *
        (wIRS t ⬝ᵥ (stageIIQMat (η 0) (η 1) Nry Nrz *ᵥ wIRS t)) := by
  rw [caseIMeanDeriv_def, Fin.sum_univ_four]
  simp only [add_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul, caseIPartial]; ring
/-- Fréchet differentiability of the Stage-II Case-1 mean map `caseIMean`. -/
theorem hasFDerivAt_caseIMean (Nry Nrz T₂ : ℕ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η₀ : Fin 4 → ℝ) :
    HasFDerivAt (caseIMean Nry Nrz T₂ wIRS) (caseIMeanDeriv Nry Nrz T₂ wIRS η₀) η₀ := by
  let Lα : (Fin 4 → ℝ) →L[ℝ] ℂ := ((proj (R := ℝ) (2 : Fin 4)).smulRight (1 : ℂ)) +
    ((proj (R := ℝ) (3 : Fin 4)).smulRight Complex.I)
  have hα : HasFDerivAt (fun η : Fin 4 → ℝ ↦ (η 2 : ℂ) + (η 3 : ℂ) * Complex.I) Lα η₀ := by
    convert Lα.hasFDerivAt using 1; ext η; simp [Lα, Complex.real_smul]
  have hpt (t : Fin T₂) : HasFDerivAt (fun η : Fin 4 → ℝ ↦ caseIMean Nry Nrz T₂ wIRS η t)
      ((proj (R := ℝ) t).comp (caseIMeanDeriv Nry Nrz T₂ wIRS η₀)) η₀ := by
    have hq := (hasFDerivAt_upaResponse_dot (0 : Fin 4) 1 Nry Nrz (wIRS t) η₀).pow 2
    refine (hα.mul hq).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      caseIMeanDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Lα,
      smul_eq_mul, Complex.real_smul, ← dotProduct_upaGramMatrix_self,
      ← dotProduct_upaGramDerivMu_self, ← dotProduct_upaGramDerivNu_self]; ring
  exact (hasFDerivAt_pi.mpr hpt).congr_fderiv (by ext v t; rfl)
/-- Continuous linear score operator for the Stage-II Case-1 Gaussian model. -/
def caseIScoreOp (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (properComplexGaussianMeasure
      (caseIMean Nry Nrz T₂ wIRS η₀) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) :=
  (properComplexGaussianMeasure_effVar_eq (caseIMean Nry Nrz T₂ wIRS η₀) NBSy NBSz σ) ▸
    properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ)
      (caseIMean Nry Nrz T₂ wIRS) (caseIMeanDeriv Nry Nrz T₂ wIRS η₀) η₀
theorem caseIScoreOp_def (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    caseIScoreOp Nry Nrz NBSy NBSz T₂ σ wIRS η₀ =
      (properComplexGaussianMeasure_effVar_eq (caseIMean Nry Nrz T₂ wIRS η₀) NBSy NBSz σ) ▸
        properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ)
          (caseIMean Nry Nrz T₂ wIRS) (caseIMeanDeriv Nry Nrz T₂ wIRS η₀) η₀ := by rfl
/-- Slepian–Bangs score validity for the Stage-II Case-1 Gaussian law. -/
theorem hasLinearScoreOpAt_caseI (Nry Nrz : ℕ) {NBSy NBSz : ℕ} (T₂ : ℕ)
    (hNBSy : 0 < NBSy) (hNBSz : 0 < NBSz) {σ : ℝ} (hσ : σ ≠ 0)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    HasLinearScoreOpAt (fun η ↦ properComplexGaussianMeasure
        (caseIMean Nry Nrz T₂ wIRS η) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))
      η₀ (caseIScoreOp Nry Nrz NBSy NBSz T₂ σ wIRS η₀) :=
  hasLinearScoreOpAt_properComplexGaussian_cov_eq hNBSy hNBSz hσ
    (hasFDerivAt_caseIMean Nry Nrz T₂ wIRS η₀)
/-- Fisher information matrix `F_{η_{IRS}^{II}}` for the Stage-II Case-1 model. -/
def caseIFIM (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fisherMatrix (caseIScoreOp Nry Nrz NBSy NBSz T₂ σ wIRS η₀)
theorem caseIFIM_def (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀ =
      fisherMatrix (caseIScoreOp Nry Nrz NBSy NBSz T₂ σ wIRS η₀) := by rfl
private lemma star_quad_symm {m : Type*} [Fintype m] (M : Matrix m m ℂ) (hM : Mᵀ = M)
    (w : m → ℂ) : star (w ⬝ᵥ (M *ᵥ w)) = star w ⬝ᵥ (Mᴴ *ᵥ star w) := by
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hpq : M p q = M q p := congrFun (congrFun hM q) p; rw [hpq]; ring
private lemma stageIIQDerivMu_transpose (μ ν : ℝ) (Nry Nrz : ℕ) :
    (stageIIQDerivMu μ ν Nry Nrz)ᵀ = stageIIQDerivMu μ ν Nry Nrz := by
  ext p q; simp only [Matrix.transpose_apply, stageIIQDerivMu_apply]; ring
private lemma stageIIQDerivNu_transpose (μ ν : ℝ) (Nry Nrz : ℕ) :
    (stageIIQDerivNu μ ν Nry Nrz)ᵀ = stageIIQDerivNu μ ν Nry Nrz := by
  ext p q; simp only [Matrix.transpose_apply, stageIIQDerivNu_apply]; ring
private lemma caseIFIM_entry_raw (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) (i j : Fin 4) :
    caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀ i j = (2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) *
      (star (caseIPartial Nry Nrz T₂ wIRS η₀ i) ⬝ᵥ caseIPartial Nry Nrz T₂ wIRS η₀ j).re := by
  rw [caseIFIM_def, caseIScoreOp_def, fisherMatrix_measure_eq,
    fisherMatrix_properComplexGaussianIsotropicScoreOp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcol (k : Fin 4) : caseIMeanDeriv Nry Nrz T₂ wIRS η₀ (Pi.single k 1) =
      caseIPartial Nry Nrz T₂ wIRS η₀ k := by
    ext t; rw [caseIMeanDeriv_apply]; fin_cases k <;> simp [caseIPartial]
  rw [hcol i, hcol j]
private lemma dotProduct_star_mul {T₂ : ℕ} (a b : ℂ) (f g : Fin T₂ → ℂ) :
    star (fun t ↦ a * f t) ⬝ᵥ (fun t ↦ b * g t) = (star a * b) * (star f ⬝ᵥ g) := by
  simp only [dotProduct, Pi.star_apply, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma re_dotProduct_star_self {T₂ : ℕ} (f : Fin T₂ → ℂ) :
    (star f ⬝ᵥ f).re = ∑ t : Fin T₂, ‖f t‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
/-- **Lemma 4 (repaired)**: closed-form entries `(1004)–(1019)` of `caseIFIM`, with the corrected
index `T₁ + i` (varying `t : Fin T₂`) in the `(α, α)` block Eq. `(fisher_matrix_stageII_6)`. -/
theorem caseIFIM_entries (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    let F := caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀
    let c : ℝ := 2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)
    let α : ℂ := (η₀ 2 : ℂ) + (η₀ 3 : ℂ) * Complex.I
    let Q := stageIIQMat (η₀ 0) (η₀ 1) Nry Nrz
    let Qμ := stageIIQDerivMu (η₀ 0) (η₀ 1) Nry Nrz
    let Qν := stageIIQDerivNu (η₀ 0) (η₀ 1) Nry Nrz
    F.IsSymm ∧
    F 0 0 = c * ‖α‖ ^ 2 * ∑ t : Fin T₂, ‖wIRS t ⬝ᵥ (Qμ *ᵥ wIRS t)‖ ^ 2 ∧
    F 0 1 = c * ‖α‖ ^ 2 * (∑ t : Fin T₂,
      (star (wIRS t) ⬝ᵥ (Qμᴴ *ᵥ star (wIRS t))) * (wIRS t ⬝ᵥ (Qν *ᵥ wIRS t))).re ∧
    F 0 2 = c * (star α * ∑ t : Fin T₂,
      (star (wIRS t) ⬝ᵥ (Qμᴴ *ᵥ star (wIRS t))) * (wIRS t ⬝ᵥ (Q *ᵥ wIRS t))).re ∧
    F 0 3 = c * (Complex.I * star α * ∑ t : Fin T₂,
      (star (wIRS t) ⬝ᵥ (Qμᴴ *ᵥ star (wIRS t))) * (wIRS t ⬝ᵥ (Q *ᵥ wIRS t))).re ∧
    F 1 1 = c * ‖α‖ ^ 2 * ∑ t : Fin T₂, ‖wIRS t ⬝ᵥ (Qν *ᵥ wIRS t)‖ ^ 2 ∧
    F 1 2 = c * (star α * ∑ t : Fin T₂,
      (star (wIRS t) ⬝ᵥ (Qνᴴ *ᵥ star (wIRS t))) * (wIRS t ⬝ᵥ (Q *ᵥ wIRS t))).re ∧
    F 1 3 = c * (Complex.I * star α * ∑ t : Fin T₂,
      (star (wIRS t) ⬝ᵥ (Qνᴴ *ᵥ star (wIRS t))) * (wIRS t ⬝ᵥ (Q *ᵥ wIRS t))).re ∧
    F 2 2 = c * ∑ t : Fin T₂, ‖wIRS t ⬝ᵥ (Q *ᵥ wIRS t)‖ ^ 2 ∧
    F 2 3 = 0 ∧
    F 3 3 = c * ∑ t : Fin T₂, ‖wIRS t ⬝ᵥ (Q *ᵥ wIRS t)‖ ^ 2 := by
  intro F c α Q Qμ Qν
  have h0 : caseIPartial Nry Nrz T₂ wIRS η₀ 0 = fun t ↦ α * (wIRS t ⬝ᵥ (Qμ *ᵥ wIRS t)) := rfl
  have h1 : caseIPartial Nry Nrz T₂ wIRS η₀ 1 = fun t ↦ α * (wIRS t ⬝ᵥ (Qν *ᵥ wIRS t)) := rfl
  have h2 : caseIPartial Nry Nrz T₂ wIRS η₀ 2 = fun t ↦ wIRS t ⬝ᵥ (Q *ᵥ wIRS t) := rfl
  have h3 : caseIPartial Nry Nrz T₂ wIRS η₀ 3 =
      fun t ↦ Complex.I * (wIRS t ⬝ᵥ (Q *ᵥ wIRS t)) := rfl
  have hQμ : ∀ t, star (wIRS t ⬝ᵥ (Qμ *ᵥ wIRS t)) = star (wIRS t) ⬝ᵥ Qμᴴ *ᵥ star (wIRS t) :=
    fun t ↦ star_quad_symm _ (stageIIQDerivMu_transpose _ _ _ _) _
  have hQν : ∀ t, star (wIRS t ⬝ᵥ (Qν *ᵥ wIRS t)) = star (wIRS t) ⬝ᵥ Qνᴴ *ᵥ star (wIRS t) :=
    fun t ↦ star_quad_symm _ (stageIIQDerivNu_transpose _ _ _ _) _
  have hα : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hcross (a b : ℂ) (f g : Fin T₂ → ℂ) : c * (star (fun t ↦ a * f t) ⬝ᵥ fun t ↦ b * g t).re =
      c * ((star a * b) * ∑ t : Fin T₂, star (f t) * g t).re := by rw [dotProduct_star_mul]; rfl
  have hcross1 (a : ℂ) (f g : Fin T₂ → ℂ) : c * (star (fun t ↦ a * f t) ⬝ᵥ g).re =
      c * (star a * ∑ t : Fin T₂, star (f t) * g t).re := by simpa using hcross a 1 f g
  have hdiag (a : ℂ) (f : Fin T₂ → ℂ) : c * (star (fun t ↦ a * f t) ⬝ᵥ fun t ↦ a * f t).re =
      c * ‖a‖ ^ 2 * ∑ t : Fin T₂, ‖f t‖ ^ 2 := by
    rw [dotProduct_star_mul, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow], Complex.re_ofReal_mul,
      re_dotProduct_star_self]; ring
  have hdot_mul_I (f : Fin T₂ → ℂ) : star f ⬝ᵥ (fun t ↦ Complex.I * f t) =
      Complex.I * ((∑ t : Fin T₂, ‖f t‖ ^ 2 : ℝ) : ℂ) := by
    simpa [dotProduct, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using
      dotProduct_star_mul 1 Complex.I f f
  have hent (i j : Fin 4) := caseIFIM_entry_raw Nry Nrz NBSy NBSz T₂ σ wIRS η₀ i j
  refine ⟨isSymm_fisherMatrix _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hent 0 0).trans (by rw [h0]; exact hdiag α _)
  · exact (hent 0 1).trans (by
      rw [h0, h1, hcross, hα, Complex.re_ofReal_mul]; simp_rw [hQμ]; ring)
  · exact (hent 0 2).trans (by rw [h0, h2, hcross1]; simp_rw [hQμ])
  · exact (hent 0 3).trans (by
      rw [h0, h3, hcross, mul_comm (star α) Complex.I]; simp_rw [hQμ])
  · exact (hent 1 1).trans (by rw [h1]; exact hdiag α _)
  · exact (hent 1 2).trans (by rw [h1, h2, hcross1]; simp_rw [hQν])
  · exact (hent 1 3).trans (by
      rw [h1, h3, hcross, mul_comm (star α) Complex.I]; simp_rw [hQν])
  · exact (hent 2 2).trans (by rw [h2, re_dotProduct_star_self])
  · exact (hent 2 3).trans (by
      rw [h2, h3, hdot_mul_I, Complex.I_mul_re, Complex.ofReal_im, neg_zero, mul_zero])
  · exact (hent 3 3).trans (by
      rw [h3]; simpa only [Complex.norm_I, one_pow, mul_one] using hdiag Complex.I _)
/-- **Erratum #4 compiling disproof**: for `T₂ = 2`, `N_r = 2 × 1`, `N_{BS} = 1 × 1`, `σ = 1`,
and two unit-modulus IRS beams, `F 2 2 = 32 ≠ 64` refuting constant index `T₁ + 1` in
Eq. `(fisher_matrix_stageII_6)`. -/
theorem erratum_lemma4_constant_index :
    let wIRS : Fin 2 → Fin 2 × Fin 1 → ℂ := fun t p ↦
      if t = 0 then 1 else if p.1 = 0 then 1 else -1
    let η₀ : Fin 4 → ℝ := ![0, 0, 1, 0]
    let Q := stageIIQMat (η₀ 0) (η₀ 1) 2 1
    let F := caseIFIM 2 1 1 1 2 1 wIRS η₀
    (∀ t p, ‖wIRS t p‖ = 1) ∧
    F 2 2 ≠ (2 / (((1 * 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) *
      ∑ _i : Fin 2, ‖wIRS 0 ⬝ᵥ (Q *ᵥ wIRS 0)‖ ^ 2 := by
  intro wIRS η₀ Q F
  have hw0 : wIRS 0 ⬝ᵥ (Q *ᵥ wIRS 0) = 4 := by
    rw [← dotProduct_upaGramMatrix_self]; simp [η₀, wIRS, dotProduct]; norm_num
  have hw1 : wIRS 1 ⬝ᵥ (Q *ᵥ wIRS 1) = 0 := by
    rw [← dotProduct_upaGramMatrix_self]
    simp [η₀, wIRS, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hF22 : F 2 2 = 32 := by
    rw [show F 2 2 = _ from (caseIFIM_entries 2 1 1 1 2 1 wIRS η₀).2.2.2.2.2.2.2.2.1,
      Fin.sum_univ_two, hw0, hw1]; norm_num
  have hbad : (2 / (((1 * 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) *
      ∑ _i : Fin 2, ‖wIRS 0 ⬝ᵥ (Q *ᵥ wIRS 0)‖ ^ 2 = 64 := by rw [Fin.sum_univ_two, hw0]; norm_num
  exact ⟨fun t p ↦ by dsimp [wIRS]; split_ifs <;> simp, by rw [hF22, hbad]; norm_num⟩
/-- Real part of the Hermitian inner product of two constant complex vectors of length `T₂`. -/
theorem dotProduct_star_const_vec {T₂ : ℕ} (a b : ℂ) :
    (star (fun _ : Fin T₂ ↦ a) ⬝ᵥ fun _ : Fin T₂ ↦ b).re = (T₂ : ℝ) * (star a * b).re := by
  simp only [dotProduct, Pi.star_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
private lemma caseIFIM_const_entry (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (w₀ : Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) (i j : Fin 4) :
    caseIFIM Nry Nrz NBSy NBSz T₂ σ (fun _ ↦ w₀) η₀ i j =
      ((2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) * (T₂ : ℝ)) *
        (star (caseIPartial Nry Nrz 1 (fun _ ↦ w₀) η₀ i 0) *
          caseIPartial Nry Nrz 1 (fun _ ↦ w₀) η₀ j 0).re := by
  rw [caseIFIM_entry_raw]
  have hz (k : Fin 4) : caseIPartial Nry Nrz T₂ (fun _ ↦ w₀) η₀ k =
      fun _ ↦ caseIPartial Nry Nrz 1 (fun _ ↦ w₀) η₀ k 0 := by ext t; fin_cases k <;> rfl
  rw [hz i, hz j, dotProduct_star_const_vec]; ring
/-- **Theorem 2 (singular FIM determinant under a constant IRS beam)**: via
`Matrix.det_fromBlocks_of_commute_bottom`, constant `wIRS t = w₀` yields `det = 0`. -/
theorem caseIFIM_const_det_zero (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (w₀ : Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (caseIFIM Nry Nrz NBSy NBSz T₂ σ (fun _ ↦ w₀) η₀).det = 0 := by
  let F := caseIFIM Nry Nrz NBSy NBSz T₂ σ (fun _ ↦ w₀) η₀
  let γ : ℝ := (2 / (((NBSy * NBSz : ℕ) : ℝ) * σ ^ 2)) * (T₂ : ℝ)
  let z := fun k ↦ caseIPartial Nry Nrz 1 (fun _ ↦ w₀) η₀ k 0
  have hF_eq : ∀ i j : Fin 4, F i j = γ * (star (z i) * z j).re :=
    caseIFIM_const_entry Nry Nrz NBSy NBSz T₂ σ w₀ η₀
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have he : e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 1 ∧ e (Sum.inr 0) = 2 ∧ e (Sum.inr 1) = 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  let F₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ F (e (Sum.inl i)) (e (Sum.inl j))
  let F₁₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ F (e (Sum.inl i)) (e (Sum.inr j))
  let F₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ F (e (Sum.inr i)) (e (Sum.inl j))
  let F₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ F (e (Sum.inr i)) (e (Sum.inr j))
  have hsub : F.submatrix e e = Matrix.fromBlocks F₁₁ F₁₂ F₂₁ F₂₂ := by ext (i | i) (j | j) <;> rfl
  have hF₂₂_eq : F₂₂ = (γ * Complex.normSq (z 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, F₂₂, hF_eq,
        he.2.2.1, he.2.2.2, z, caseIPartial, Complex.mul_re, Complex.normSq_apply] <;> ring
  have hcomm : Commute F₂₁ F₂₂ := hF₂₂_eq ▸ Commute.smul_right (Commute.one_right _) _
  have hschur : F₁₁ * F₂₂ - F₁₂ * F₂₁ = 0 := by
    rw [hF₂₂_eq, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, F₁₁, F₁₂, F₂₁, hF_eq,
        he.1, he.2.1, he.2.2.1, he.2.2.2, z, caseIPartial, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.normSq_apply] <;> ring
  rw [← Matrix.det_submatrix_equiv_self e F, hsub,
    Matrix.det_fromBlocks_of_commute_bottom hcomm, hschur, Matrix.det_zero]
/-- **Theorem 2 (non-positive-definiteness)**: under a constant IRS beam `wIRS t = w₀`, the
Case-1 Fisher information matrix is not positive definite (so the CRB is infinite). -/
theorem caseIFIM_const_not_posDef (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (w₀ : Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    ¬ (caseIFIM Nry Nrz NBSy NBSz T₂ σ (fun _ ↦ w₀) η₀).PosDef := fun hpos ↦
  ne_of_gt hpos.det_pos (caseIFIM_const_det_zero Nry Nrz NBSy NBSz T₂ σ w₀ η₀)
/-- Real Gram matrices `F_{ij} = γ · Re(z_i^* z_j)` factor through `ℝ^2` and have rank `≤ 2`. -/
theorem rank_le_two_of_const_star_mul {n : ℕ} (γ : ℝ) (z : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin n) ℝ) (hF : ∀ i j, F i j = γ * (star (z i) * z j).re) :
    F.rank ≤ 2 := by
  let A : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ if k = 0 then γ * (z i).re else γ * (z i).im
  let B : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦ if k = 0 then (z j).re else (z j).im
  have hfac : F = A * B := by
    ext i j; rw [hF i j]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, A, B, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]; ring
  rw [hfac]; exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
/-- **Theorem 2 (rank bound)**: under a constant IRS beam `wIRS t = w₀`, the Case-1 Fisher
information matrix has rank at most `2`. -/
theorem caseIFIM_const_rank_le_two (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (w₀ : Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (caseIFIM Nry Nrz NBSy NBSz T₂ σ (fun _ ↦ w₀) η₀).rank ≤ 2 :=
  rank_le_two_of_const_star_mul _ _ _ (caseIFIM_const_entry Nry Nrz NBSy NBSz T₂ σ w₀ η₀)
/-- **Remark 1 / Table I 3-beam sharpness witness**: with a `2 × 2` IRS, `1 × 1` BS, `σ = 1`,
and `η₀ = ![0, 0, 1, 0]`, three explicit unit-modulus IRS beams render `caseIFIM` `PosDef`. -/
theorem exists_threeBeam_caseIFIM_posDef :
    ∃ (wIRS : Fin 3 → Fin 2 × Fin 2 → ℂ),
      (∀ t p, ‖wIRS t p‖ = 1) ∧ (caseIFIM 2 2 1 1 3 1 wIRS ![0, 0, 1, 0]).PosDef := by
  let wIRS : Fin 3 → Fin 2 × Fin 2 → ℂ := fun t p ↦ match t with
    | 0 => 1 | 1 => if p.1 = 0 then 1 else Complex.I | 2 => if p.2 = 0 then 1 else Complex.I
  refine ⟨wIRS, fun t p ↦ by fin_cases t <;> simp [wIRS] <;> split_ifs <;> simp, ?_⟩
  let η₀ : Fin 4 → ℝ := ![0, 0, 1, 0]
  rw [caseIFIM_def, caseIScoreOp_def, fisherMatrix_measure_eq, posDef_fisherMatrix_iff_injective,
    injective_iff_map_eq_zero]
  intro v hv
  have hsum_zero : ∑ t : Fin 3, ‖caseIMeanDeriv 2 2 3 wIRS η₀ v t‖ ^ 2 = 0 := by
    have hb : fisherBilin (properComplexGaussianIsotropicScoreOp (Real.sqrt ((1 * 1 : ℕ) : ℝ) * 1)
        (caseIMean 2 2 3 wIRS) (caseIMeanDeriv 2 2 3 wIRS η₀) η₀) v v = 0 := by
      rw [fisherBilin_apply, hv, inner_zero_left]
    rw [fisherBilin_properComplexGaussianIsotropicScoreOp, show 2 / (Real.sqrt ((1 * 1 : ℕ) : ℝ) *
      (1 : ℝ)) ^ 2 = 2 by norm_num, re_dotProduct_star_self] at hb; linarith
  have hv_zero (t : Fin 3) : caseIMeanDeriv 2 2 3 wIRS η₀ v t = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun
      ((Fintype.sum_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).mp hsum_zero) t))
  have hη : η₀ 0 = 0 ∧ η₀ 1 = 0 ∧ (η₀ 2 : ℂ) = 1 ∧ (η₀ 3 : ℂ) = 0 := by simp [η₀]
  have hstep (t : Fin 3) : 2 * (upaResponse 0 0 2 2 ⬝ᵥ wIRS t) *
      ((v 0 : ℂ) * (upaDerivMu 0 0 2 2 ⬝ᵥ wIRS t) + (v 1 : ℂ) * (upaDerivNu 0 0 2 2 ⬝ᵥ wIRS t)) +
      ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) * (upaResponse 0 0 2 2 ⬝ᵥ wIRS t) ^ 2 = 0 := by
    have ht := hv_zero t
    rw [caseIMeanDeriv_apply, ← dotProduct_upaGramMatrix_self, ← dotProduct_upaGramDerivMu_self,
      ← dotProduct_upaGramDerivNu_self, hη.1, hη.2.1, hη.2.2.1, hη.2.2.2, zero_mul, add_zero,
      one_mul] at ht; linear_combination ht
  have hq (w : Fin 2 × Fin 2 → ℂ) :
      upaResponse 0 0 2 2 ⬝ᵥ w = w (0, 0) + w (0, 1) + w (1, 0) + w (1, 1) ∧
      upaDerivMu 0 0 2 2 ⬝ᵥ w = Complex.I * ((Real.pi : ℂ) / 2) *
        (-w (0, 0) - w (0, 1) + w (1, 0) + w (1, 1)) ∧
      upaDerivNu 0 0 2 2 ⬝ᵥ w = Complex.I * ((Real.pi : ℂ) / 2) *
        (-w (0, 0) + w (0, 1) - w (1, 0) + w (1, 1)) :=
    ⟨by simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring,
     by simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring,
     by simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring⟩
  have hv23 : v 2 = 0 ∧ v 3 = 0 := by
    have ht0 := hstep 0
    rw [(hq (wIRS 0)).1, (hq (wIRS 0)).2.1, (hq (wIRS 0)).2.2] at ht0
    have hw0 : ∀ p, wIRS 0 p = 1 := fun _ ↦ rfl
    simp only [hw0] at ht0
    have h16 : ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) * 16 = 0 := by linear_combination ht0
    have hsum : (v 2 : ℂ) + (v 3 : ℂ) * Complex.I = 0 :=
      (mul_eq_zero.mp h16).resolve_right (by norm_num)
    exact ⟨by simpa using congrArg Complex.re hsum, by simpa using congrArg Complex.im hsum⟩
  have hv0 : v 0 = 0 := by
    have ht1 := hstep 1
    rw [(hq (wIRS 1)).1, (hq (wIRS 1)).2.1, (hq (wIRS 1)).2.2] at ht1
    simp [wIRS, hv23.1, hv23.2] at ht1
    have h1ne : (1 + 1 + Complex.I + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    have h2ne : (-1 - 1 + Complex.I + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    exact (ht1.resolve_left h1ne).resolve_right h2ne
  have hv1 : v 1 = 0 := by
    have ht2 := hstep 2
    rw [(hq (wIRS 2)).1, (hq (wIRS 2)).2.1, (hq (wIRS 2)).2.2] at ht2
    simp [wIRS, hv23.1, hv23.2, hv0] at ht2
    have h1ne : (1 + Complex.I + 1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    have h3ne : (-1 + Complex.I - 1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    exact (ht2.resolve_left h1ne).resolve_right h3ne
  ext k; fin_cases k <;> [exact hv0; exact hv1; exact hv23.1; exact hv23.2]
theorem caseIFIM_isSymm (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀).IsSymm :=
  isSymm_fisherMatrix _
theorem caseIFIM_posSemidef (Nry Nrz NBSy NBSz T₂ : ℕ) (σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀).PosSemidef :=
  posSemidef_fisherMatrix _
/-- **Case-1 Cramér–Rao bound Eq. `(537)`**: Loewner inequality and total-MSE trace lower bound
`tr(F⁻¹) ≤ ∑ i, Var(T_i)` for any unbiased `L²` estimator when `(caseIFIM ...).PosDef`
(witnessed on 3 unit-modulus beams by `exists_threeBeam_caseIFIM_posDef`). -/
theorem caseI_cramerRao {Nry Nrz NBSy NBSz T₂ : ℕ} {σ : ℝ}
    {wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ} {η₀ : Fin 4 → ℝ}
    (hpos : (caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀).PosDef)
    {T : (Fin T₂ → ℂ) → (Fin 4 → ℝ)}
    (hT : ∀ a : Fin 4, MeasureTheory.MemLp (fun z ↦ T z a) 2
      (properComplexGaussianMeasure (caseIMean Nry Nrz T₂ wIRS η₀)
        ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)))
    (hcov : ∀ v w : Fin 4 → ℝ, w ⬝ᵥ v = ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a
      ∂properComplexGaussianMeasure (caseIMean Nry Nrz T₂ wIRS η₀)
        ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))) *
      (caseIScoreOp Nry Nrz NBSy NBSz T₂ σ wIRS η₀ v) z
      ∂properComplexGaussianMeasure (caseIMean Nry Nrz T₂ wIRS η₀)
        ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) :
    (∀ w : Fin 4 → ℝ, w ⬝ᵥ ((caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀)⁻¹ *ᵥ w) ≤
      ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂properComplexGaussianMeasure
        (caseIMean Nry Nrz T₂ wIRS η₀) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))) ^ 2
        ∂properComplexGaussianMeasure (caseIMean Nry Nrz T₂ wIRS η₀)
          ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) ∧
    (caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS η₀)⁻¹.trace ≤
      ∑ i : Fin 4, ∫ z, (T z i - ∫ y, T y i ∂properComplexGaussianMeasure
        (caseIMean Nry Nrz T₂ wIRS η₀) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) ^ 2
        ∂properComplexGaussianMeasure (caseIMean Nry Nrz T₂ wIRS η₀)
          ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1) := by
  have hL (w : Fin 4 → ℝ) := dotProduct_mulVec_fisherMatrix_inv_le_integral
    hpos hT (J := 1) (fun v w' ↦ by simpa using hcov v w') w
  exact ⟨fun w ↦ by simpa [caseIFIM_def] using hL w, by
    simpa [caseIFIM_def, Matrix.trace, dotProduct, Matrix.mulVec, Pi.single_apply] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ ↦ hL (Pi.single i 1)⟩
/-- Case-1 mean vector reparameterized in `η = ![μ_{I2T}^D, ν_{I2T}^D, Re α, Im α]` via the
known shift `(μ, ν) = (μA + μ_{I2T}^D, νA + ν_{I2T}^D)` (`TeX L502` footnote). -/
def caseIShiftedMean (Nry Nrz T₂ : ℕ) (μA νA : ℝ) (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ)
    (η : Fin 4 → ℝ) : Fin T₂ → ℂ :=
  caseIMean Nry Nrz T₂ wIRS ![μA + η 0, νA + η 1, η 2, η 3]
theorem caseIShiftedMean_def (Nry Nrz T₂ : ℕ) (μA νA : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) :
    caseIShiftedMean Nry Nrz T₂ μA νA wIRS = fun η ↦
      caseIMean Nry Nrz T₂ wIRS ![μA + η 0, νA + η 1, η 2, η 3] := by rfl
theorem caseIShiftedMean_eq_caseIMean (Nry Nrz T₂ : ℕ) (μA νA : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η : Fin 4 → ℝ) :
    caseIShiftedMean Nry Nrz T₂ μA νA wIRS η =
      caseIMean Nry Nrz T₂ wIRS (η + ![μA, νA, 0, 0]) := by
  have hvec : ![μA + η 0, νA + η 1, η 2, η 3] = η + ![μA, νA, 0, 0] := by
    ext i; fin_cases i <;> simp [add_comm]
  dsimp only [caseIShiftedMean]; rw [hvec]
/-- Chain-rule Fréchet derivative of `caseIShiftedMean` at `η₀` (`TeX L502` footnote). -/
theorem hasFDerivAt_caseIShiftedMean (Nry Nrz T₂ : ℕ) (μA νA : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    HasFDerivAt (caseIShiftedMean Nry Nrz T₂ μA νA wIRS)
      (caseIMeanDeriv Nry Nrz T₂ wIRS ![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3]) η₀ := by
  have hvec : η₀ + ![μA, νA, 0, 0] = ![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3] := by
    ext i; fin_cases i <;> simp [add_comm]
  have hcomp := (hasFDerivAt_caseIMean Nry Nrz T₂ wIRS
    (η₀ + ![μA, νA, 0, 0])).comp η₀ ((hasFDerivAt_id η₀).add_const ![μA, νA, 0, 0])
  rw [ContinuousLinearMap.comp_id, hvec] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦
    caseIShiftedMean_eq_caseIMean Nry Nrz T₂ μA νA wIRS η)
/-- Score operator for `caseIShiftedMean` in coordinates `(μ_{I2T}^D, ν_{I2T}^D, α)`. -/
def caseIShiftedScoreOp (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (properComplexGaussianMeasure
      (caseIShiftedMean Nry Nrz T₂ μA νA wIRS η₀) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) :=
  (properComplexGaussianMeasure_effVar_eq
      (caseIShiftedMean Nry Nrz T₂ μA νA wIRS η₀) NBSy NBSz σ) ▸
    properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ)
      (caseIShiftedMean Nry Nrz T₂ μA νA wIRS)
      (caseIMeanDeriv Nry Nrz T₂ wIRS ![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3]) η₀
theorem caseIShiftedScoreOp_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    caseIShiftedScoreOp Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀ =
      (properComplexGaussianMeasure_effVar_eq
          (caseIShiftedMean Nry Nrz T₂ μA νA wIRS η₀) NBSy NBSz σ) ▸
        properComplexGaussianIsotropicScoreOp (Real.sqrt ((NBSy * NBSz : ℕ) : ℝ) * σ)
          (caseIShiftedMean Nry Nrz T₂ μA νA wIRS)
          (caseIMeanDeriv Nry Nrz T₂ wIRS ![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3]) η₀ := by rfl
theorem hasLinearScoreOpAt_caseIShifted (Nry Nrz : ℕ) {NBSy NBSz : ℕ} (T₂ : ℕ)
    (hNBSy : 0 < NBSy) (hNBSz : 0 < NBSz) (μA νA : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    HasLinearScoreOpAt (fun η ↦ properComplexGaussianMeasure
        (caseIShiftedMean Nry Nrz T₂ μA νA wIRS η) ((((NBSy * NBSz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1))
      η₀ (caseIShiftedScoreOp Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀) :=
  hasLinearScoreOpAt_properComplexGaussian_cov_eq hNBSy hNBSz hσ
    (hasFDerivAt_caseIShiftedMean Nry Nrz T₂ μA νA wIRS η₀)
/-- Fisher information matrix for the `(μ_{I2T}^D, ν_{I2T}^D, α)` parameterization (`L502` fn.). -/
def caseIShiftedFIM (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fisherMatrix (caseIShiftedScoreOp Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀)
theorem caseIShiftedFIM_def (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    caseIShiftedFIM Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀ =
      fisherMatrix (caseIShiftedScoreOp Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀) := by rfl
/-- **`TeX L502` footnote shift invariance**: the FIM in `(μ_{I2T}^D, ν_{I2T}^D, α)` equals
`caseIFIM` evaluated at `![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3]`. -/
theorem caseIShiftedFIM_eq_caseIFIM (Nry Nrz NBSy NBSz T₂ : ℕ) (μA νA σ : ℝ)
    (wIRS : Fin T₂ → Fin Nry × Fin Nrz → ℂ) (η₀ : Fin 4 → ℝ) :
    caseIShiftedFIM Nry Nrz NBSy NBSz T₂ μA νA σ wIRS η₀ =
      caseIFIM Nry Nrz NBSy NBSz T₂ σ wIRS ![μA + η₀ 0, νA + η₀ 1, η₀ 2, η₀ 3] := by
  ext i j
  rw [caseIShiftedFIM_def, caseIFIM_def, caseIShiftedScoreOp_def, caseIScoreOp_def,
    fisherMatrix_measure_eq, fisherMatrix_measure_eq,
    fisherMatrix_properComplexGaussianIsotropicScoreOp,
    fisherMatrix_properComplexGaussianIsotropicScoreOp]
end Case1

end Papers.arxiv_2310_15574
