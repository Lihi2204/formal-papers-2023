module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_10095.StarRisChannel

/-!
# Broadcasting and Unicasting Signal Models for STAR-RIS Symbiotic Radio

This module formalizes Sections II.B and II.C of `arXiv:2304.10095v1` under standard Lean axioms:

* Broadcasting signal model received signals, signal-to-noise ratios (SNRs), primary and secondary
  achievable rates via Bochner expectation over uniform BPSK secondary modulation, imperfect
  successive interference cancellation (SIC) intermediate signal, and maximum-ratio combining
  (MRC) secondary signal-to-interference-plus-noise ratio (SINR);
* Unicasting signal model received signals, inter-user interference, ordered imperfect-SIC
  decoding weights, achievable rates, and secondary SINR, together with single-user reduction to
  the broadcasting model.

## Main declarations

* `Papers.arxiv_2304_10095.broadcastPrimaryRate`,
  `Papers.arxiv_2304_10095.broadcastSecondaryDecodeRate`,
  `Papers.arxiv_2304_10095.broadcastSecondarySinr`
* `Papers.arxiv_2304_10095.unicastPrimaryRate`,
  `Papers.arxiv_2304_10095.unicastSecondaryDecodeRate`,
  `Papers.arxiv_2304_10095.unicastSecondarySinr`
* `Papers.arxiv_2304_10095.unicastPrimaryRate_fin_one`,
  `Papers.arxiv_2304_10095.unicastSecondarySinr_fin_one`

## Source correspondence

* Section II.B–II.C, `arxiv.tex` lines 185–285 (`arXiv:2304.10095v1`):
  - Broadcasting model , ,
    , ,
    , :
    `broadcastPrimarySignal`, `broadcastPrimaryRate_eq`, `broadcastSecondarySignal`,
    `broadcastSecondaryDecodeRate_eq`, `broadcastIntermediateVec`, `broadcastSecondarySinr`
  - Unicasting model , ,
    , , ,
    , , :
    `unicastPrimarySignal`, `unicastPrimarySinr`, `unicastPrimaryRate_eq`,
    `unicastSecondarySignal`, `unicastSecondaryPrimarySinr`, `unicastSecondaryDecodeRate_eq`,
    `unicastIntermediateSignal`, `unicastSecondarySinr`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace
open MeasureTheory

/-! ### Broadcasting Signal Model -/

section Broadcasting

variable {M N : ℕ}

/-- Baseband signal $y_{b,k}^{(p)}(l) = h_{p,k}^H w s + g_{p,k}^H \Theta_r F w s c + z_{p,k}$
received by a primary user in the broadcasting signal model. -/
noncomputable def broadcastPrimarySignal (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (s c zPk : ℂ) : ℂ :=
  ⟪hPk, w⟫_ℂ * s + ⟪cascadedVec gPk F vR, w⟫_ℂ * s * c + zPk

theorem broadcastPrimarySignal_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (s c zPk : ℂ) :
    broadcastPrimarySignal hPk gPk F vR w s c zPk =
      ⟪hPk, w⟫_ℂ * s + ⟪cascadedVec gPk F vR, w⟫_ℂ * s * c + zPk := by rfl

/-- Instantaneous SNR $\gamma_{p,k}(c) = \lvert h_{p,k}^H w + g_{p,k}^H \Theta_r F w c\rvert^2 /
\sigma_{p,k}^2$ for decoding the primary symbol given secondary symbol $c$. -/
noncomputable def broadcastPrimarySnr (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (c : ℂ) : ℝ :=
  ‖⟪hPk, w⟫_ℂ + ⟪cascadedVec gPk F vR, w⟫_ℂ * c‖ ^ 2 / σSq

theorem broadcastPrimarySnr_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (c : ℂ) :
    broadcastPrimarySnr hPk gPk F vR w σSq c =
      ‖⟪hPk, w⟫_ℂ + ⟪cascadedVec gPk F vR, w⟫_ℂ * c‖ ^ 2 / σSq := by rfl

/-- Achievable primary rate $R_{b,k}^{(p)} = \mathbb{E}_c[\log_2(1 + \gamma_{p,k}(c))]$ at a
primary user in the broadcasting signal model under uniform BPSK secondary modulation. -/
noncomputable def broadcastPrimaryRate (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) : ℝ :=
  ∫ c, Real.logb 2 (1 + broadcastPrimarySnr hPk gPk F vR w σSq c) ∂bpskMeasure

theorem broadcastPrimaryRate_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    broadcastPrimaryRate hPk gPk F vR w σSq =
      ∫ c, Real.logb 2 (1 + broadcastPrimarySnr hPk gPk F vR w σSq c) ∂bpskMeasure := by rfl

/-- Closed-form two-branch expression for the broadcasting primary user achievable rate
$R_{b,k}^{(p)}$. -/
theorem broadcastPrimaryRate_eq (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    broadcastPrimaryRate hPk gPk F vR w σSq =
      (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hPk, w⟫_ℂ + ⟪cascadedVec gPk F vR, w⟫_ℂ‖ ^ 2 / σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hPk, w⟫_ℂ - ⟪cascadedVec gPk F vR, w⟫_ℂ‖ ^ 2 / σSq) := by
  rw [broadcastPrimaryRate_def, integral_bpskMeasure]
  simp [broadcastPrimarySnr_def, sub_eq_add_neg]

/-- Baseband signal $y_{b,q}^{(s)}(l) = h_{s,q}^H w s + g_{s,q}^H \Theta_t F w s c + z_{s,q}$
received by a secondary user in the broadcasting signal model. -/
noncomputable def broadcastSecondarySignal (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (s c zSq : ℂ) : ℂ :=
  ⟪hSq, w⟫_ℂ * s + ⟪cascadedVec gSq F vT, w⟫_ℂ * s * c + zSq

theorem broadcastSecondarySignal_def (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (s c zSq : ℂ) :
    broadcastSecondarySignal hSq gSq F vT w s c zSq =
      ⟪hSq, w⟫_ℂ * s + ⟪cascadedVec gSq F vT, w⟫_ℂ * s * c + zSq := by rfl

/-- Achievable rate $R_{b,q}^{(s)}$ for decoding the primary symbol at a secondary user in the
broadcasting signal model via the transmission side of the STAR-RIS. -/
noncomputable def broadcastSecondaryDecodeRate (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) : ℝ :=
  ∫ c, Real.logb 2 (1 + broadcastPrimarySnr hSq gSq F vT w σSq c) ∂bpskMeasure

theorem broadcastSecondaryDecodeRate_def (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    broadcastSecondaryDecodeRate hSq gSq F vT w σSq =
      ∫ c, Real.logb 2 (1 + broadcastPrimarySnr hSq gSq F vT w σSq c) ∂bpskMeasure := by rfl

/-- Closed-form two-branch expression for the broadcasting secondary user primary-decoding rate
$R_{b,q}^{(s)}$. -/
theorem broadcastSecondaryDecodeRate_eq (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    broadcastSecondaryDecodeRate hSq gSq F vT w σSq =
      (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq, w⟫_ℂ + ⟪cascadedVec gSq F vT, w⟫_ℂ‖ ^ 2 / σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq, w⟫_ℂ - ⟪cascadedVec gSq F vT, w⟫_ℂ‖ ^ 2 / σSq) := by
  rw [broadcastSecondaryDecodeRate_def, integral_bpskMeasure]
  simp [broadcastPrimarySnr_def, sub_eq_add_neg]

/-- Intermediate signal vector $\hat{y}_{b,q} = (g_{s,q}^H \Theta_t F w) s c + \hat{s}_q + z_{s,q}$
over $L$ primary symbol slots after imperfect SIC at a secondary user in the broadcasting model. -/
noncomputable def broadcastIntermediateVec {L : ℕ} (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : EuclideanSpace ℂ (Fin N)) (sVec sRes zVec : Fin L → ℂ) (c : ℂ) : Fin L → ℂ :=
  fun l ↦ ⟪cascadedVec gSq F vT, w⟫_ℂ * sVec l * c + sRes l + zVec l

@[simp, grind =]
theorem broadcastIntermediateVec_apply {L : ℕ} (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : EuclideanSpace ℂ (Fin N)) (sVec sRes zVec : Fin L → ℂ) (c : ℂ) (l : Fin L) :
    broadcastIntermediateVec gSq F vT w sVec sRes zVec c l =
      ⟪cascadedVec gSq F vT, w⟫_ℂ * sVec l * c + sRes l + zVec l := by rfl

/-- Post-MRC secondary SINR $\gamma_{b,q} = L \lvert g_{s,q}^H \Theta_t F w\rvert^2 /
(\mu \lvert h_{s,q}^H w\rvert^2 + \sigma_{s,q}^2)$ for decoding $c$ at a secondary user in the
broadcasting model. -/
noncomputable def broadcastSecondarySinr (L : ℕ) (μ : ℝ) (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) : ℝ :=
  (L : ℝ) * ‖⟪cascadedVec gSq F vT, w⟫_ℂ‖ ^ 2 / (μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq)

theorem broadcastSecondarySinr_def (L : ℕ) (μ : ℝ) (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    broadcastSecondarySinr L μ hSq gSq F vT w σSq =
      (L : ℝ) * ‖⟪cascadedVec gSq F vT, w⟫_ℂ‖ ^ 2 / (μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq) := by rfl

/-- Increasing the imperfect-SIC residual factor $\mu$ monotonically decreases (or preserves) the
secondary SINR $\gamma_{b,q}$. -/
theorem broadcastSecondarySinr_antitone_sic (L : ℕ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : EuclideanSpace ℂ (Fin N)) {σSq : ℝ} (hσ : 0 < σSq) :
    broadcastSecondarySinr L μ₂ hSq gSq F vT w σSq ≤
      broadcastSecondarySinr L μ₁ hSq gSq F vT w σSq := by
  rw [broadcastSecondarySinr_def, broadcastSecondarySinr_def]
  have hnum : 0 ≤ (L : ℝ) * ‖⟪cascadedVec gSq F vT, w⟫_ℂ‖ ^ 2 := by positivity
  have hden1 : 0 < μ₁ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq := by positivity
  exact div_le_div_of_nonneg_left hnum hden1 (by gcongr)

end Broadcasting

/-! ### Unicasting Signal Model -/

section Unicasting

variable {K M N : ℕ}

/-- Baseband signal $y_{u,k}^{(p)}(l)$ received at primary user $k$ in the unicasting signal model,
decomposed into desired signal plus inter-user interference and AWGN. -/
noncomputable def unicastPrimarySignal (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (c zPk : ℂ) (k : Fin K) : ℂ :=
  ⟪hPk, w k⟫_ℂ * s k + ⟪cascadedVec gPk F vR, w k⟫_ℂ * s k * c +
    ∑ i ∈ Finset.univ.erase k, ⟪hPk, w i⟫_ℂ * s i +
    ∑ i ∈ Finset.univ.erase k, ⟪cascadedVec gPk F vR, w i⟫_ℂ * s i * c + zPk

theorem unicastPrimarySignal_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (c zPk : ℂ) (k : Fin K) :
    unicastPrimarySignal hPk gPk F vR w s c zPk k =
      ⟪hPk, w k⟫_ℂ * s k + ⟪cascadedVec gPk F vR, w k⟫_ℂ * s k * c +
        ∑ i ∈ Finset.univ.erase k, ⟪hPk, w i⟫_ℂ * s i +
        ∑ i ∈ Finset.univ.erase k, ⟪cascadedVec gPk F vR, w i⟫_ℂ * s i * c + zPk := by rfl

/-- Instantaneous SINR $\gamma_{u,k}^{(p)}(c)$ for decoding $s_k(l)$ at primary user $k$ in the
unicasting signal model. -/
noncomputable def unicastPrimarySinr (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (σSq : ℝ) (k : Fin K) (c : ℂ) : ℝ :=
  ‖⟪hPk, w k⟫_ℂ + ⟪cascadedVec gPk F vR, w k⟫_ℂ * c‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2) +
      (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2) + σSq)

theorem unicastPrimarySinr_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (σSq : ℝ) (k : Fin K) (c : ℂ) :
    unicastPrimarySinr hPk gPk F vR w σSq k c =
      ‖⟪hPk, w k⟫_ℂ + ⟪cascadedVec gPk F vR, w k⟫_ℂ * c‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2) +
          (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2) + σSq) := by rfl

/-- Achievable primary rate $R_{u,k}^{(p)} = \mathbb{E}_c[\log_2(1 + \gamma_{u,k}^{(p)}(c))]$ at
primary user $k$ in the unicasting signal model. -/
noncomputable def unicastPrimaryRate (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (σSq : ℝ) (k : Fin K) : ℝ :=
  ∫ c, Real.logb 2 (1 + unicastPrimarySinr hPk gPk F vR w σSq k c) ∂bpskMeasure

theorem unicastPrimaryRate_def (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (σSq : ℝ) (k : Fin K) :
    unicastPrimaryRate hPk gPk F vR w σSq k =
      ∫ c, Real.logb 2 (1 + unicastPrimarySinr hPk gPk F vR w σSq k c) ∂bpskMeasure := by rfl

/-- Closed-form two-branch expression for the unicasting primary user achievable rate
$R_{u,k}^{(p)}$. -/
theorem unicastPrimaryRate_eq (hPk : EuclideanSpace ℂ (Fin N))
    (gPk : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (σSq : ℝ) (k : Fin K) :
    unicastPrimaryRate hPk gPk F vR w σSq k =
      (1 / 2 : ℝ) * Real.logb 2
          (1 + ‖⟪hPk, w k⟫_ℂ + ⟪cascadedVec gPk F vR, w k⟫_ℂ‖ ^ 2 /
            ((∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2) +
              (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2) + σSq)) +
        (1 / 2 : ℝ) * Real.logb 2
          (1 + ‖⟪hPk, w k⟫_ℂ - ⟪cascadedVec gPk F vR, w k⟫_ℂ‖ ^ 2 /
            ((∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2) +
              (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2) + σSq)) := by
  rw [unicastPrimaryRate_def, integral_bpskMeasure]
  simp [unicastPrimarySinr_def, sub_eq_add_neg]

/-- Baseband signal $y_{u,q}^{(s)}(l) = \sum_k h_{s,q}^H w_k s_k + \sum_k g_{s,q}^H \Theta_t F w_k
s_k c + z_{s,q}$ received at secondary user $q$ in the unicasting signal model. -/
noncomputable def unicastSecondarySignal (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (c zSq : ℂ) : ℂ :=
  (∑ k : Fin K, ⟪hSq, w k⟫_ℂ * s k) + (∑ k : Fin K, ⟪cascadedVec gSq F vT, w k⟫_ℂ * s k * c) + zSq

theorem unicastSecondarySignal_def (hSq : EuclideanSpace ℂ (Fin N))
    (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vT : EuclideanSpace ℂ (Fin M)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (c zSq : ℂ) :
    unicastSecondarySignal hSq gSq F vT w s c zSq =
      (∑ k : Fin K, ⟪hSq, w k⟫_ℂ * s k) +
        (∑ k : Fin K, ⟪cascadedVec gSq F vT, w k⟫_ℂ * s k * c) + zSq := by rfl

/-- Ordered imperfect-SIC residual weight $\hat{\mu}_i$, equal to $\mu_i$ for previously decoded
streams $i < k$ and $1$ for not-yet-decoded streams $i > k$. -/
def sicOrderWeight (μ : Fin K → ℝ) (k i : Fin K) : ℝ :=
  if i < k then μ i else 1

theorem sicOrderWeight_def (μ : Fin K → ℝ) (k i : Fin K) :
    sicOrderWeight μ k i = if i < k then μ i else 1 := by rfl

@[simp, grind =]
theorem sicOrderWeight_of_lt (μ : Fin K → ℝ) {k i : Fin K} (h : i < k) :
    sicOrderWeight μ k i = μ i := by simp [sicOrderWeight_def, h]

@[simp, grind =]
theorem sicOrderWeight_of_le (μ : Fin K → ℝ) {k i : Fin K} (h : k ≤ i) :
    sicOrderWeight μ k i = 1 := by simp [sicOrderWeight_def, not_lt.mpr h]

/-- Instantaneous SINR $\gamma_{q,k}^{(s)}(c)$ for decoding stream $k$ at secondary user $q$ under
ordered imperfect SIC in the unicasting signal model. -/
noncomputable def unicastSecondaryPrimarySinr (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (k : Fin K) (c : ℂ) : ℝ :=
  ‖⟪hSq, w k⟫_ℂ + ⟪cascadedVec gSq F vT, w k⟫_ℂ * c‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2) +
      (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2) + σSq)

theorem unicastSecondaryPrimarySinr_def (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (k : Fin K) (c : ℂ) :
    unicastSecondaryPrimarySinr μ hSq gSq F vT w σSq k c =
      ‖⟪hSq, w k⟫_ℂ + ⟪cascadedVec gSq F vT, w k⟫_ℂ * c‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2) +
          (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2) + σSq) := by rfl

/-- Achievable rate $R_{q,k}^{(s)} = \mathbb{E}_c[\log_2(1 + \gamma_{q,k}^{(s)}(c))]$ for decoding
stream $k$ at secondary user $q$ in the unicasting signal model. -/
noncomputable def unicastSecondaryDecodeRate (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (k : Fin K) : ℝ :=
  ∫ c, Real.logb 2 (1 + unicastSecondaryPrimarySinr μ hSq gSq F vT w σSq k c) ∂bpskMeasure

theorem unicastSecondaryDecodeRate_def (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (k : Fin K) :
    unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k =
      ∫ c, Real.logb 2
        (1 + unicastSecondaryPrimarySinr μ hSq gSq F vT w σSq k c) ∂bpskMeasure := by rfl

/-- Closed-form two-branch expression for $R_{q,k}^{(s)}$ in the unicasting signal model. -/
theorem unicastSecondaryDecodeRate_eq (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) (k : Fin K) :
    unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k =
      (1 / 2 : ℝ) * Real.logb 2
          (1 + ‖⟪hSq, w k⟫_ℂ + ⟪cascadedVec gSq F vT, w k⟫_ℂ‖ ^ 2 /
            ((∑ i ∈ Finset.univ.erase k,
                (sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2 +
                  ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2)) + σSq)) +
        (1 / 2 : ℝ) * Real.logb 2
          (1 + ‖⟪hSq, w k⟫_ℂ - ⟪cascadedVec gSq F vT, w k⟫_ℂ‖ ^ 2 /
            ((∑ i ∈ Finset.univ.erase k,
                (sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2 +
                  ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2)) + σSq)) := by
  rw [unicastSecondaryDecodeRate_def, integral_bpskMeasure]
  simp [unicastSecondaryPrimarySinr_def, sub_eq_add_neg, Finset.sum_add_distrib]

/-- Remaining intermediate signal $\hat{y}_{u,q}(l)$ at secondary user $q$ after decoding and
canceling all $K$ primary streams under imperfect SIC. -/
noncomputable def unicastIntermediateSignal (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin K → ℂ) (c sTilde zSq : ℂ) : ℂ :=
  (∑ k : Fin K, ⟪cascadedVec gSq F vT, w k⟫_ℂ * s k * c) + sTilde + zSq

theorem unicastIntermediateSignal_def (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin K → ℂ) (c sTilde zSq : ℂ) :
    unicastIntermediateSignal gSq F vT w s c sTilde zSq =
      (∑ k : Fin K, ⟪cascadedVec gSq F vT, w k⟫_ℂ * s k * c) + sTilde + zSq := by rfl

/-- Post-MRC secondary SINR $\gamma_{u,q} = L \sum_{k=1}^K \lvert g_{s,q}^H \Theta_t F w_k\rvert^2
/ (\sum_{k=1}^K \mu_k \lvert h_{s,q}^H w_k\rvert^2 + \sigma_{s,q}^2)$ in the unicasting model. -/
noncomputable def unicastSecondarySinr (L : ℕ) (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) : ℝ :=
  ((L : ℝ) * ∑ k : Fin K, ‖⟪cascadedVec gSq F vT, w k⟫_ℂ‖ ^ 2) /
    ((∑ k : Fin K, μ k * ‖⟪hSq, w k⟫_ℂ‖ ^ 2) + σSq)

theorem unicastSecondarySinr_def (L : ℕ) (μ : Fin K → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    unicastSecondarySinr L μ hSq gSq F vT w σSq =
      ((L : ℝ) * ∑ k : Fin K, ‖⟪cascadedVec gSq F vT, w k⟫_ℂ‖ ^ 2) /
        ((∑ k : Fin K, μ k * ‖⟪hSq, w k⟫_ℂ‖ ^ 2) + σSq) := by rfl

end Unicasting

/-- For a single primary user ($K = 1$), the unicasting primary rate coincides identically with the
broadcasting primary rate. -/
theorem unicastPrimaryRate_fin_one {M N : ℕ} (hP : EuclideanSpace ℂ (Fin N))
    (gP : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ)
    (vR : EuclideanSpace ℂ (Fin M)) (w : Fin 1 → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    unicastPrimaryRate hP gP F vR w σSq 0 =
      broadcastPrimaryRate hP gP F vR (w 0) σSq := by
  rw [unicastPrimaryRate_eq, broadcastPrimaryRate_eq]
  simp

/-- For a single primary user ($K = 1$), the unicasting secondary SINR coincides identically with
the broadcasting secondary SINR. -/
theorem unicastSecondarySinr_fin_one {M N : ℕ} (L : ℕ) (μ : Fin 1 → ℝ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (vT : EuclideanSpace ℂ (Fin M))
    (w : Fin 1 → EuclideanSpace ℂ (Fin N)) (σSq : ℝ) :
    unicastSecondarySinr L μ hSq gSq F vT w σSq =
      broadcastSecondarySinr L (μ 0) hSq gSq F vT (w 0) σSq := by
  simp [unicastSecondarySinr_def, broadcastSecondarySinr_def]

end Papers.arxiv_2304_10095
