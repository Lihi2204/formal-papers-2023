module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Multiple Antennas", arXiv:2303.04321 (v1),
   https://arxiv.org/abs/2303.04321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2303_04321.MutualInformation

/-!
# Optimal Power Splitting Ratio Analysis (`arXiv:2303.04321v1`, Section IV & Appendix B)

Critical-point analysis and global minimization of the splitting noise factor `s(\rho)`,
including the discriminant `\Psi`, critical roots `\Upsilon` and `\Phi`, optimal splitting
ratio `\rho^*` (`\eqref{equ:oprhosp1-2}`, eqs. `(18)–(19)`), and monotonicity/minimality proofs
(`\eqref{equ:MIendsim20-11}`–`\eqref{equ:MIendsim24-1}`, `(B.15)–(B.20)`).

## Main declarations

- `Papers.arxiv_2303_04321.psiParam`, `Papers.arxiv_2303_04321.upsilonRoot`,
  `Papers.arxiv_2303_04321.phiRoot`, `Papers.arxiv_2303_04321.optSplittingRatio`:
  Discriminant `\Psi`, critical roots `\Upsilon` and `\Phi`, and optimal splitting ratio `\rho^*`
  (`\eqref{equ:oprhosp1-2}`, `\eqref{equ:MIendsim22-11}`, `\eqref{equ:MIendsim23-11}`).
- `Papers.arxiv_2303_04321.noiseFactorS`, `Papers.arxiv_2303_04321.sDerivQuad`,
  `Papers.arxiv_2303_04321.hasDerivAt_noiseFactorS`:
  Effective noise variance product `s(\rho)`, derivative numerator polynomial, and exact
  first derivative (`\eqref{equ:MIendsim20-11}`, `\eqref{equ:MIendsim21}`).
- `Papers.arxiv_2303_04321.upsilonRoot_mem_Ioo_and_phiRoot_gt_one`,
  `Papers.arxiv_2303_04321.noiseFactorS_upsilon_le`,
  `Papers.arxiv_2303_04321.noiseFactorS_strictAntiOn_Ioo_of_le`:
  Interior root location `\Upsilon \in (0, 1)` when
  `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, global minimization of `s(\rho)` at
  `\Upsilon`, and strict decrease on `(0, 1)` when
  `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`.

## Source correspondence

- **Section IV (`journal_wanchun.tex:319–337`)**: Optimal splitting ratio `\label{equ:oprhosp1-2}`
  (18), interior root `\label{equ:MIendsim22-11}` (19), and discriminant `\Psi`.
- **Appendix B (`journal_wanchun.tex:763–811`)**: Noise factor `\label{equ:MIendsim20-11}` (B.15),
  derivative `\label{equ:MIendsim21}` (B.17), outer root `\label{equ:MIendsim23-11}` (B.18),
  and interval localization (`journal_wanchun.tex:791`).

## Formalization Notes

In Appendix B (`\eqref{equ:MIendsim24-1}`, `journal_wanchun.tex:807`, eq. `(B.20)`), line 1 omits
`d^2/d\rho^2`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2303_04321

/-- Discriminant parameter `\Psi` (`Proposition 2`, `journal_wanchun.tex:335`):
`\Psi = \sigma_{\mathrm{cov}}^4 (\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2
- 2\sigma_{\mathrm{rec}}^2) (\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
\sigma_{\mathrm{rec}}^2 (\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2)`. -/
noncomputable def psiParam (σ_A σ_cov σ_rec : ℝ) : ℝ :=
  σ_cov ^ 4 * (σ_A ^ 2 + σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
    σ_rec ^ 2 * (σ_A ^ 2 + 2 * σ_rec ^ 2)

theorem psiParam_def (σ_A σ_cov σ_rec : ℝ) :
    psiParam σ_A σ_cov σ_rec =
      σ_cov ^ 4 * (σ_A ^ 2 + σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
        σ_rec ^ 2 * (σ_A ^ 2 + 2 * σ_rec ^ 2) := by
  unfold psiParam; rfl

/-- Interior critical root `\Upsilon` of `\mathrm{d}s/\mathrm{d}\rho = 0`
(`\eqref{equ:MIendsim22-11}`, eq. (19)):
`\Upsilon = \frac{\sigma_{\mathrm{cov}}^2(\sigma_{\mathrm{cov}}^2 - 2\sigma_{\mathrm{rec}}^2)
(\sigma_{\mathrm{A}}^2 + 2\sigma_{\mathrm{rec}}^2) - \sqrt{2\Psi}}{\sigma_{\mathrm{A}}^2
(\sigma_{\mathrm{cov}}^2 - 4\sigma_{\mathrm{rec}}^2)(\sigma_{\mathrm{cov}}^2
- 2\sigma_{\mathrm{rec}}^2)}`. -/
noncomputable def upsilonRoot (σ_A σ_cov σ_rec : ℝ) : ℝ :=
  (σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) -
      Real.sqrt (2 * psiParam σ_A σ_cov σ_rec)) /
    (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2))

theorem upsilonRoot_def (σ_A σ_cov σ_rec : ℝ) :
    upsilonRoot σ_A σ_cov σ_rec =
      (σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) -
          Real.sqrt (2 * psiParam σ_A σ_cov σ_rec)) /
        (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2)) := by
  unfold upsilonRoot; rfl

/-- Second critical root `\Phi` of `\mathrm{d}s/\mathrm{d}\rho = 0`
(`\eqref{equ:MIendsim23-11}`, eq. (B.18)). -/
noncomputable def phiRoot (σ_A σ_cov σ_rec : ℝ) : ℝ :=
  (σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) +
      Real.sqrt (2 * psiParam σ_A σ_cov σ_rec)) /
    (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2))

theorem phiRoot_def (σ_A σ_cov σ_rec : ℝ) :
    phiRoot σ_A σ_cov σ_rec =
      (σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) +
          Real.sqrt (2 * psiParam σ_A σ_cov σ_rec)) /
        (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2)) := by
  unfold phiRoot; rfl

/-- Optimal power splitting ratio `\rho^*` (`\eqref{equ:oprhosp1-2}`, eq. (18)):
`\Upsilon` when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, and `1` otherwise. -/
noncomputable def optSplittingRatio (σ_A σ_cov σ_rec : ℝ) : ℝ :=
  if σ_cov ^ 2 > 4 * σ_rec ^ 2 then upsilonRoot σ_A σ_cov σ_rec else 1

theorem optSplittingRatio_def (σ_A σ_cov σ_rec : ℝ) :
    optSplittingRatio σ_A σ_cov σ_rec =
      if σ_cov ^ 2 > 4 * σ_rec ^ 2 then upsilonRoot σ_A σ_cov σ_rec else 1 := by
  unfold optSplittingRatio; rfl

/-- Effective noise variance product `s(\rho)` (`\eqref{equ:MIendsim20-11}`, eq. (B.15)),
extended continuously to `\rho = 1` as `(\sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2)^2`
since `\lim_{\rho \to 1^-} s(\rho) = (\sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2)^2`. For
`\rho \ne 1`,
`s(\rho) = (\frac{\sigma_{\mathrm{cov}}^2}{\rho} + \sigma_{\mathrm{A}}^2)
(\sigma_{\mathrm{A}}^2 + \frac{(\sigma_{\mathrm{cov}}^2/\rho)
(2\sigma_{\mathrm{rec}}^2/(1-\rho))}{\sigma_{\mathrm{cov}}^2/\rho +
2\sigma_{\mathrm{rec}}^2/(1-\rho)})`. -/
noncomputable def noiseFactorS (σ_A σ_cov σ_rec ρ : ℝ) : ℝ :=
  if ρ = 1 then (σ_cov ^ 2 + σ_A ^ 2) ^ 2
  else
    (σ_cov ^ 2 / ρ + σ_A ^ 2) *
      (σ_A ^ 2 +
        ((σ_cov ^ 2 / ρ) * (2 * (σ_rec ^ 2 / (1 - ρ)))) /
          (σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ))))

theorem noiseFactorS_def (σ_A σ_cov σ_rec ρ : ℝ) (hρ : ρ ≠ 1) :
    noiseFactorS σ_A σ_cov σ_rec ρ =
      (σ_cov ^ 2 / ρ + σ_A ^ 2) *
        (σ_A ^ 2 +
          ((σ_cov ^ 2 / ρ) * (2 * (σ_rec ^ 2 / (1 - ρ)))) /
            (σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ)))) := by
  unfold noiseFactorS
  exact ite_eq_right hρ

@[simp] theorem noiseFactorS_one (σ_A σ_cov σ_rec : ℝ) :
    noiseFactorS σ_A σ_cov σ_rec 1 = (σ_cov ^ 2 + σ_A ^ 2) ^ 2 := by
  unfold noiseFactorS
  exact ite_eq_left rfl

/-- Quadratic numerator polynomial governing `\mathrm{d}s(\rho)/\mathrm{d}\rho = 0`
(`\eqref{equ:MIendsim21}`, eq. (B.17)). -/
noncomputable def sDerivQuad (σ_A σ_cov σ_rec ρ : ℝ) : ℝ :=
  σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * ρ ^ 2 -
    2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) * ρ +
    σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2)

theorem sDerivQuad_def (σ_A σ_cov σ_rec ρ : ℝ) :
    sDerivQuad σ_A σ_cov σ_rec ρ =
      σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * ρ ^ 2 -
        2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2) * ρ +
        σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2) := by
  unfold sDerivQuad; rfl

private lemma denom_s_ne_zero {σ_cov σ_rec ρ : ℝ} (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2 ≠ 0 := by
  have h1 : (-1 + ρ) * σ_cov ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hcov)
  have h2 : 0 < 2 * ρ * σ_rec ^ 2 := by positivity
  linarith

/-- Rational identity for `s(\rho)` (`\eqref{equ:MIendsim20-11}`, eq. (B.15)). -/
theorem noiseFactorS_eq_rational {σ_A σ_cov σ_rec ρ : ℝ} (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseFactorS σ_A σ_cov σ_rec ρ =
      ((ρ * σ_A ^ 2 + σ_cov ^ 2) *
          ((-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 - 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 -
            2 * σ_cov ^ 2 * σ_rec ^ 2)) /
        (ρ * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2)) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  have hden : (-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2 ≠ 0 := denom_s_ne_zero hcov hrec hρ0 hρ1
  have hsum : σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ)) ≠ 0 := by
    have : 0 < σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ)) := by
      have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
      positivity
    exact this.ne'
  unfold noiseFactorS
  rw [ite_eq_right hρ1.ne]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden1 : σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ)) =
      (σ_cov ^ 2 * (1 - ρ) + 2 * σ_rec ^ 2 * ρ) / (ρ * (1 - ρ)) := by
    field_simp [hρ0.ne', h1ρ]
  have hden2 : -((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) =
      σ_cov ^ 2 * (1 - ρ) + 2 * σ_rec ^ 2 * ρ := by ring
  have hpos : σ_cov ^ 2 * (1 - ρ) + 2 * σ_rec ^ 2 * ρ ≠ 0 := by positivity
  have hnum_frac :
      ((σ_cov ^ 2 / ρ) * (2 * (σ_rec ^ 2 / (1 - ρ)))) /
          (σ_cov ^ 2 / ρ + 2 * (σ_rec ^ 2 / (1 - ρ))) =
        (2 * σ_cov ^ 2 * σ_rec ^ 2) / (σ_cov ^ 2 * (1 - ρ) + 2 * σ_rec ^ 2 * ρ) := by
    rw [hden1]
    field_simp [hρ0.ne', h1ρ, hpos]
  rw [hnum_frac]
  have hneg : (-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2 =
      -(σ_cov ^ 2 * (1 - ρ) + 2 * σ_rec ^ 2 * ρ) := by linarith [hden2]
  rw [hneg]
  field_simp [hρ0.ne', hpos]
  ring

/-- `s(\rho) > 0` for all `\rho \in (0, 1)` when
`\sigma_{\mathrm{A}}, \sigma_{\mathrm{cov}}, \sigma_{\mathrm{rec}} > 0`. -/
theorem noiseFactorS_pos {σ_A σ_cov σ_rec ρ : ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < noiseFactorS σ_A σ_cov σ_rec ρ := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  unfold noiseFactorS
  rw [ite_eq_right hρ1.ne]
  positivity

/-- Factorization of `sDerivQuad` into its two roots `\Upsilon` and `\Phi`. -/
theorem sDerivQuad_factor {σ_A σ_cov σ_rec : ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (ρ : ℝ) :
    sDerivQuad σ_A σ_cov σ_rec ρ =
      σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
        (ρ - upsilonRoot σ_A σ_cov σ_rec) * (ρ - phiRoot σ_A σ_cov σ_rec) := by
  have h2 : 0 < σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_nonneg σ_rec]
  have hpsi : 0 ≤ 2 * psiParam σ_A σ_cov σ_rec := by
    unfold psiParam
    have h1 : 0 < σ_A ^ 2 + σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_pos_of_pos hA]
    positivity
  have hsq : Real.sqrt (2 * psiParam σ_A σ_cov σ_rec) ^ 2 = 2 * psiParam σ_A σ_cov σ_rec :=
    Real.sq_sqrt hpsi
  have h4ne : σ_cov ^ 2 - 4 * σ_rec ^ 2 ≠ 0 := (sub_pos.mpr hcond).ne'
  have h2ne : σ_cov ^ 2 - 2 * σ_rec ^ 2 ≠ 0 := h2.ne'
  set D : ℝ := σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (sq_pos_of_pos hA).ne' h4ne) h2ne
  set B : ℝ := σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * (σ_A ^ 2 + 2 * σ_rec ^ 2)
  set S : ℝ := Real.sqrt (2 * psiParam σ_A σ_cov σ_rec)
  have hU : upsilonRoot σ_A σ_cov σ_rec = (B - S) / D := rfl
  have hP : phiRoot σ_A σ_cov σ_rec = (B + S) / D := rfl
  rw [hU, hP]
  have hD_rhs :
      D * (ρ - (B - S) / D) * (ρ - (B + S) / D) =
        ((D * ρ - B) ^ 2 - S ^ 2) / D := by
    field_simp [hD]
    ring
  rw [hD_rhs, show S ^ 2 = 2 * psiParam σ_A σ_cov σ_rec from hsq]
  have hC_alg :
      B ^ 2 - 2 * psiParam σ_A σ_cov σ_rec =
        σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2) * D := by
    unfold psiParam
    dsimp only [D, B]
    ring
  have h_num_alg :
      (D * ρ - B) ^ 2 - 2 * psiParam σ_A σ_cov σ_rec =
        D * (D * ρ ^ 2 - 2 * B * ρ + σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2)) := by
    calc
      (D * ρ - B) ^ 2 - 2 * psiParam σ_A σ_cov σ_rec
        = D ^ 2 * ρ ^ 2 - 2 * D * B * ρ + (B ^ 2 - 2 * psiParam σ_A σ_cov σ_rec) := by ring
      _ = D ^ 2 * ρ ^ 2 - 2 * D * B * ρ + σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2) * D := by
          rw [hC_alg]
      _ = D * (D * ρ ^ 2 - 2 * B * ρ + σ_cov ^ 4 * (σ_A ^ 2 + 2 * σ_rec ^ 2)) := by ring
  rw [h_num_alg, mul_div_cancel_left₀ _ hD]
  unfold sDerivQuad
  dsimp only [D, B]
  ring

/-- When `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2` and
`\sigma_{\mathrm{A}}, \sigma_{\mathrm{cov}}, \sigma_{\mathrm{rec}} > 0`,
the critical root `\Upsilon` lies strictly in `(0, 1)` and `\Phi > 1`
(`Appendix B`, `journal_wanchun.tex:791`). -/
theorem upsilonRoot_mem_Ioo_and_phiRoot_gt_one {σ_A σ_cov σ_rec : ℝ} (hA : 0 < σ_A)
    (hcov : 0 < σ_cov) (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) :
    upsilonRoot σ_A σ_cov σ_rec ∈ Set.Ioo 0 1 ∧ 1 < phiRoot σ_A σ_cov σ_rec := by
  have h1 : 0 < σ_cov ^ 2 - 4 * σ_rec ^ 2 := sub_pos.mpr hcond
  have h2 : 0 < σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_nonneg σ_rec]
  have ha : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) := by
    positivity
  have hpsi_pos : 0 < 2 * psiParam σ_A σ_cov σ_rec := by
    unfold psiParam
    have h3 : 0 < σ_A ^ 2 + σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_pos_of_pos hA]
    positivity
  have hlt : upsilonRoot σ_A σ_cov σ_rec < phiRoot σ_A σ_cov σ_rec := by
    unfold upsilonRoot phiRoot
    have hsqrt_pos : 0 < Real.sqrt (2 * psiParam σ_A σ_cov σ_rec) := Real.sqrt_pos.mpr hpsi_pos
    exact div_lt_div_of_pos_right (by linarith) ha
  have hQ0 : 0 < sDerivQuad σ_A σ_cov σ_rec 0 := by
    unfold sDerivQuad
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_add]
    positivity
  have hQ1 : sDerivQuad σ_A σ_cov σ_rec 1 < 0 := by
    have hid :
        sDerivQuad σ_A σ_cov σ_rec 1 =
          -2 * σ_rec ^ 2 * (σ_A ^ 2 + σ_cov ^ 2) * (σ_cov ^ 2 - 4 * σ_rec ^ 2) := by
      unfold sDerivQuad
      ring
    rw [hid]
    have hpos_term :
        0 < 2 * σ_rec ^ 2 * (σ_A ^ 2 + σ_cov ^ 2) * (σ_cov ^ 2 - 4 * σ_rec ^ 2) := by
      positivity
    linarith
  rw [sDerivQuad_factor hA hcov hrec hcond 0] at hQ0
  rw [sDerivQuad_factor hA hcov hrec hcond 1] at hQ1
  rw [mul_assoc] at hQ0 hQ1
  have hprod0 : 0 < upsilonRoot σ_A σ_cov σ_rec * phiRoot σ_A σ_cov σ_rec := by
    have : 0 < (0 - upsilonRoot σ_A σ_cov σ_rec) * (0 - phiRoot σ_A σ_cov σ_rec) :=
      pos_of_mul_pos_right hQ0 ha.le
    linarith
  have hprod1 : (1 - upsilonRoot σ_A σ_cov σ_rec) * (1 - phiRoot σ_A σ_cov σ_rec) < 0 :=
    neg_of_mul_neg_right hQ1 ha.le
  have h_between : upsilonRoot σ_A σ_cov σ_rec < 1 ∧ 1 < phiRoot σ_A σ_cov σ_rec := by
    rcases lt_trichotomy (upsilonRoot σ_A σ_cov σ_rec) 1 with hu | hu_eq | hu
    · refine ⟨hu, ?_⟩
      by_contra hphi
      push Not at hphi
      nlinarith
    · rw [hu_eq, sub_self, zero_mul] at hprod1
      exact absurd hprod1 (lt_irrefl 0)
    · exfalso
      have : 1 < phiRoot σ_A σ_cov σ_rec := lt_trans hu hlt
      nlinarith
  have hu_pos : 0 < upsilonRoot σ_A σ_cov σ_rec := by
    by_contra hu0
    push Not at hu0
    have hphi_neg : phiRoot σ_A σ_cov σ_rec ≤ 0 := by
      by_contra hphi0
      push Not at hphi0
      nlinarith
    linarith [h_between.2]
  exact ⟨⟨hu_pos, h_between.1⟩, h_between.2⟩

/-- Derivative of `s(\rho)` (`\eqref{equ:MIendsim21}`, eq. (B.17)). -/
theorem hasDerivAt_noiseFactorS {σ_A σ_cov σ_rec ρ : ℝ} (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (noiseFactorS σ_A σ_cov σ_rec)
      (-σ_cov ^ 2 * sDerivQuad σ_A σ_cov σ_rec ρ /
        (ρ ^ 2 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ^ 2)) ρ := by
  have hden : (-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2 ≠ 0 := denom_s_ne_zero hcov hrec hρ0 hρ1
  have hden_full : ρ * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ≠ 0 :=
    mul_ne_zero hρ0.ne' hden
  have h_eq :
      noiseFactorS σ_A σ_cov σ_rec =ᶠ[𝓝 ρ]
        fun x ↦
          ((x * σ_A ^ 2 + σ_cov ^ 2) *
              ((-1 + x) * σ_A ^ 2 * σ_cov ^ 2 - 2 * x * σ_A ^ 2 * σ_rec ^ 2 -
                2 * σ_cov ^ 2 * σ_rec ^ 2)) /
            (x * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hρ0 hρ1] with x hx
    exact noiseFactorS_eq_rational hcov hrec hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hnum :
      HasDerivAt
        (fun x ↦
          (x * σ_A ^ 2 + σ_cov ^ 2) *
            ((-1 + x) * σ_A ^ 2 * σ_cov ^ 2 - 2 * x * σ_A ^ 2 * σ_rec ^ 2 -
              2 * σ_cov ^ 2 * σ_rec ^ 2))
        ((1 * σ_A ^ 2) *
            ((-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 - 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 -
              2 * σ_cov ^ 2 * σ_rec ^ 2) +
          (ρ * σ_A ^ 2 + σ_cov ^ 2) *
            (1 * σ_A ^ 2 * σ_cov ^ 2 - 2 * 1 * σ_A ^ 2 * σ_rec ^ 2)) ρ := by
    refine HasDerivAt.mul ?_ ?_
    · exact ((hasDerivAt_id ρ).mul_const _).add_const _
    · exact (((((hasDerivAt_id ρ).const_add (-1)).mul_const _).mul_const _).sub
        (((hasDerivAt_id ρ).const_mul 2).mul_const _ |>.mul_const _)).sub_const _
  have hd :
      HasDerivAt (fun x ↦ x * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2))
        (1 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) +
          ρ * (1 * σ_cov ^ 2 - 2 * 1 * σ_rec ^ 2)) ρ := by
    refine (hasDerivAt_id ρ).mul ?_
    exact (((hasDerivAt_id ρ).const_add (-1)).mul_const _).sub
      (((hasDerivAt_id ρ).const_mul 2).mul_const _)
  convert hnum.div hd hden_full using 1
  unfold sDerivQuad
  field_simp [hρ0.ne', hden]
  ring

/-- Global optimality of `\rho^* = \Upsilon` on `(0, 1)` when
`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`: `s(\Upsilon) \le s(\rho)` for all
`\rho \in (0, 1)`. -/
theorem noiseFactorS_upsilon_le {σ_A σ_cov σ_rec ρ : ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseFactorS σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec) ≤
      noiseFactorS σ_A σ_cov σ_rec ρ := by
  obtain ⟨⟨hu0, hu1⟩, hphi1⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have h1 : 0 < σ_cov ^ 2 - 4 * σ_rec ^ 2 := sub_pos.mpr hcond
  have h2 : 0 < σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_nonneg σ_rec]
  have ha : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) := by
    positivity
  set υ := upsilonRoot σ_A σ_cov σ_rec
  set φ := phiRoot σ_A σ_cov σ_rec
  rcases le_total ρ υ with hle | hge
  · have h_anti : AntitoneOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ioc 0 υ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 υ) ?_ ?_ ?_
      · intro x hx
        exact (hasDerivAt_noiseFactorS hcov hrec hx.1
          (hx.2.trans_lt hu1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_noiseFactorS hcov hrec hx.1
          (hx.2.trans hu1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_noiseFactorS hcov hrec hx.1 (hx.2.trans hu1)).deriv,
          sDerivQuad_factor hA hcov hrec hcond x]
        have hx_phi : x - φ < 0 := by linarith [hx.2, hu1, hphi1]
        have hx_u : x - υ < 0 := sub_neg.mpr hx.2
        have h_prod : 0 < (x - υ) * (x - φ) := mul_pos_of_neg_of_neg hx_u hx_phi
        have hQ : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - φ) := by
          rw [mul_assoc (σ_A ^ 2 * _ * _)]
          exact mul_pos ha h_prod
        have hnum : -σ_cov ^ 2 *
            (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
              (x - υ) * (x - φ)) ≤ 0 := by
          nlinarith [sq_pos_of_pos hcov]
        have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
          have hd := denom_s_ne_zero hcov hrec hx.1 (hx.2.trans hu1)
          exact mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_ne_zero hd)
        exact div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le
    exact h_anti ⟨hρ0, hle⟩ ⟨hu0, le_rfl⟩ hle
  · have h_mono : MonotoneOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ico υ 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico υ 1) ?_ ?_ ?_
      · intro x hx
        exact (hasDerivAt_noiseFactorS hcov hrec
          (hu0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hasDerivAt_noiseFactorS hcov hrec
          (hu0.trans hx.1) hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hasDerivAt_noiseFactorS hcov hrec (hu0.trans hx.1) hx.2).deriv,
          sDerivQuad_factor hA hcov hrec hcond x]
        have hx_phi : x - φ < 0 := by linarith [hx.2, hphi1]
        have hx_u : 0 < x - υ := sub_pos.mpr hx.1
        have h_prod : (x - υ) * (x - φ) < 0 := mul_neg_of_pos_of_neg hx_u hx_phi
        have hQ : σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - φ) < 0 := by
          rw [mul_assoc (σ_A ^ 2 * _ * _)]
          exact mul_neg_of_pos_of_neg ha h_prod
        have hnum : 0 ≤ -σ_cov ^ 2 *
            (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
              (x - υ) * (x - φ)) := by
          nlinarith [sq_pos_of_pos hcov]
        have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
          have hd := denom_s_ne_zero hcov hrec (hu0.trans hx.1) hx.2
          exact mul_pos (sq_pos_of_pos (hu0.trans hx.1)) (sq_pos_of_ne_zero hd)
        exact div_nonneg hnum hden_pos.le
    exact h_mono ⟨le_rfl, hu1⟩ ⟨hge, hρ1⟩ hge

/-- Strict uniqueness of the interior minimizer `\Upsilon` on `(0, 1)` when
`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`: `s(\Upsilon) = s(\rho)` iff
`\rho = \Upsilon`. -/
theorem noiseFactorS_upsilon_eq_iff {σ_A σ_cov σ_rec ρ : ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseFactorS σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec) =
      noiseFactorS σ_A σ_cov σ_rec ρ ↔ ρ = upsilonRoot σ_A σ_cov σ_rec := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨⟨hu0, hu1⟩, hphi1⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have h1 : 0 < σ_cov ^ 2 - 4 * σ_rec ^ 2 := sub_pos.mpr hcond
  have h2 : 0 < σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_nonneg σ_rec]
  have ha : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) := by
    positivity
  set υ := upsilonRoot σ_A σ_cov σ_rec
  set φ := phiRoot σ_A σ_cov σ_rec
  rcases lt_trichotomy ρ υ with hlt | rfl | hgt
  · exfalso
    have h_santi : StrictAntiOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ioc 0 υ) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 υ) ?_ ?_
      · intro x hx
        exact (hasDerivAt_noiseFactorS hcov hrec hx.1
          (hx.2.trans_lt hu1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_noiseFactorS hcov hrec hx.1 (hx.2.trans hu1)).deriv,
          sDerivQuad_factor hA hcov hrec hcond x]
        have hx_phi : x - φ < 0 := by linarith [hx.2, hu1, hphi1]
        have hx_u : x - υ < 0 := sub_neg.mpr hx.2
        have h_prod : 0 < (x - υ) * (x - φ) := mul_pos_of_neg_of_neg hx_u hx_phi
        have hQ : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - φ) := by
          rw [mul_assoc (σ_A ^ 2 * _ * _)]
          exact mul_pos ha h_prod
        have hnum : -σ_cov ^ 2 *
            (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
              (x - υ) * (x - φ)) < 0 := by
          nlinarith [sq_pos_of_pos hcov]
        have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
          have hd := denom_s_ne_zero hcov hrec hx.1 (hx.2.trans hu1)
          exact mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_ne_zero hd)
        exact div_neg_of_neg_of_pos hnum hden_pos
    have hlt_s := h_santi ⟨hρ0, hlt.le⟩ ⟨hu0, le_rfl⟩ hlt
    linarith
  · rfl
  · exfalso
    have h_smono : StrictMonoOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ico υ 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico υ 1) ?_ ?_
      · intro x hx
        exact (hasDerivAt_noiseFactorS hcov hrec
          (hu0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hasDerivAt_noiseFactorS hcov hrec (hu0.trans hx.1) hx.2).deriv,
          sDerivQuad_factor hA hcov hrec hcond x]
        have hx_phi : x - φ < 0 := by linarith [hx.2, hphi1]
        have hx_u : 0 < x - υ := sub_pos.mpr hx.1
        have h_prod : (x - υ) * (x - φ) < 0 := mul_neg_of_pos_of_neg hx_u hx_phi
        have hQ : σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - φ) < 0 := by
          rw [mul_assoc (σ_A ^ 2 * _ * _)]
          exact mul_neg_of_pos_of_neg ha h_prod
        have hnum : 0 < -σ_cov ^ 2 *
            (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
              (x - υ) * (x - φ)) := by
          nlinarith [sq_pos_of_pos hcov]
        have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
          have hd := denom_s_ne_zero hcov hrec (hu0.trans hx.1) hx.2
          exact mul_pos (sq_pos_of_pos (hu0.trans hx.1)) (sq_pos_of_ne_zero hd)
        exact div_pos hnum hden_pos
    have hlt_s := h_smono ⟨le_rfl, hu1⟩ ⟨hgt.le, hρ1⟩ hgt
    linarith

/-- When `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2` and `\sigma_{\mathrm{A}},
\sigma_{\mathrm{cov}}, \sigma_{\mathrm{rec}} > 0`, `s(\rho)` is strictly decreasing on `(0, 1)`,
so `\rho^* = 1` achieves the boundary infimum (`\eqref{equ:oprhosp1-2}`). -/
theorem noiseFactorS_strictAntiOn_Ioo_of_le {σ_A σ_cov σ_rec : ℝ} (hA : 0 < σ_A)
    (hcov : 0 < σ_cov) (hrec : 0 < σ_rec) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) :
    StrictAntiOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_noiseFactorS hcov hrec hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_noiseFactorS hcov hrec hx.1 hx.2).deriv]
    have hQ : 0 < sDerivQuad σ_A σ_cov σ_rec x := by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hA2 : 0 < σ_A ^ 2 := sq_pos_of_pos hA
      have hcov2 : 0 < σ_cov ^ 2 := sq_pos_of_pos hcov
      have hrec2 : 0 < σ_rec ^ 2 := sq_pos_of_pos hrec
      have h_inner_A :
          0 ≤ (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x ^ 2 -
            2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x + σ_cov ^ 4 := by
        have hid_exact :
            (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x ^ 2 -
              2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x + σ_cov ^ 4 =
            (1 - x) ^ 2 * σ_cov ^ 4 + 2 * (2 - 3 * x) * x * σ_cov ^ 2 * σ_rec ^ 2 +
              8 * x ^ 2 * σ_rec ^ 4 := by ring
        rw [hid_exact]
        by_cases hx23 : 0 ≤ 2 - 3 * x
        · have ht1 : 0 ≤ (1 - x) ^ 2 * σ_cov ^ 4 := by positivity
          have ht2 : 0 ≤ 2 * (2 - 3 * x) * x * σ_cov ^ 2 * σ_rec ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx23) hx.1.le)
              hcov2.le) hrec2.le
          have ht3 : 0 ≤ 8 * x ^ 2 * σ_rec ^ 4 := by positivity
          linarith
        · have hx_gt : 2 / 3 < x := by linarith
          have h_diff :
              (1 - x) ^ 2 * σ_cov ^ 4 + 2 * (2 - 3 * x) * x * σ_cov ^ 2 * σ_rec ^ 2 +
                8 * x ^ 2 * σ_rec ^ 4 - 16 * (1 - x) * σ_rec ^ 4 =
              (4 * σ_rec ^ 2 - σ_cov ^ 2) *
                ((2 * (3 * x - 2) * x - 8 * (1 - x) ^ 2) * σ_rec ^ 2 +
                  (1 - x) ^ 2 * (4 * σ_rec ^ 2 - σ_cov ^ 2)) := by ring
          have h_decomp :
              (1 - x) ^ 2 * σ_cov ^ 4 + 2 * (2 - 3 * x) * x * σ_cov ^ 2 * σ_rec ^ 2 +
                8 * x ^ 2 * σ_rec ^ 4 =
              16 * (1 - x) * σ_rec ^ 4 +
                (4 * σ_rec ^ 2 - σ_cov ^ 2) *
                  ((2 * (3 * x - 2) * x - 8 * (1 - x) ^ 2) * σ_rec ^ 2 +
                    (1 - x) ^ 2 * (4 * σ_rec ^ 2 - σ_cov ^ 2)) := by
            linarith [h_diff]
          have h_id2 :
              (1 - x) ^ 2 * σ_cov ^ 4 + 2 * (2 - 3 * x) * x * σ_cov ^ 2 * σ_rec ^ 2 +
                8 * x ^ 2 * σ_rec ^ 4 =
              ((1 - x) * σ_cov ^ 2 - (3 * x - 2) * x * σ_rec ^ 2 / (1 - x)) ^ 2 +
                (x ^ 2 * σ_rec ^ 4 / (1 - x) ^ 2) * (8 * (1 - x) ^ 2 - (3 * x - 2) ^ 2) := by
            field_simp [h1x.ne']
            ring
          by_cases hx_poly : 0 ≤ 8 * (1 - x) ^ 2 - (3 * x - 2) ^ 2
          · rw [h_id2]
            have ht1 :
                0 ≤ ((1 - x) * σ_cov ^ 2 - (3 * x - 2) * x * σ_rec ^ 2 / (1 - x)) ^ 2 :=
              sq_nonneg _
            have ht2 :
                0 ≤ (x ^ 2 * σ_rec ^ 4 / (1 - x) ^ 2) *
                  (8 * (1 - x) ^ 2 - (3 * x - 2) ^ 2) :=
              mul_nonneg (by positivity) hx_poly
            linarith
          · have h_lin : 0 < -2 * x ^ 2 + 12 * x - 8 := by
              have h_x4 : 0 < x ^ 2 + 4 * x - 4 := by
                have hid_poly :
                    8 * (1 - x) ^ 2 - (3 * x - 2) ^ 2 = -(x ^ 2 + 4 * x - 4) := by ring
                linarith
              nlinarith [hx.1, h1x, h_x4]
            have h_pos_f2 :
                0 ≤ (2 * (3 * x - 2) * x - 8 * (1 - x) ^ 2) * σ_rec ^ 2 +
                  (1 - x) ^ 2 * (4 * σ_rec ^ 2 - σ_cov ^ 2) := by
              have hid_p3 :
                  2 * (3 * x - 2) * x - 8 * (1 - x) ^ 2 = -2 * x ^ 2 + 12 * x - 8 := by ring
              rw [hid_p3]
              have ht1 : 0 ≤ (-2 * x ^ 2 + 12 * x - 8) * σ_rec ^ 2 :=
                mul_nonneg h_lin.le hrec2.le
              have ht2 : 0 ≤ (1 - x) ^ 2 * (4 * σ_rec ^ 2 - σ_cov ^ 2) :=
                mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcond)
              linarith
            rw [h_decomp]
            have h16pos : 0 ≤ 16 * (1 - x) * σ_rec ^ 4 := by positivity
            have h4sub : 0 ≤ 4 * σ_rec ^ 2 - σ_cov ^ 2 := sub_nonneg.mpr hcond
            linarith [mul_nonneg h4sub h_pos_f2]
      have h_split_exact :
          sDerivQuad σ_A σ_cov σ_rec x =
            σ_A ^ 2 * ((σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x ^ 2 -
              2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x + σ_cov ^ 4) +
            2 * σ_cov ^ 2 * σ_rec ^ 2 *
              ((1 - x) * σ_cov ^ 2 + x * (4 * σ_rec ^ 2 - σ_cov ^ 2)) := by
        unfold sDerivQuad
        ring
      rw [h_split_exact]
      have ht1 :
          0 ≤ σ_A ^ 2 * ((σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x ^ 2 -
            2 * σ_cov ^ 2 * (σ_cov ^ 2 - 2 * σ_rec ^ 2) * x + σ_cov ^ 4) :=
        mul_nonneg hA2.le h_inner_A
      have ht2 :
          0 < 2 * σ_cov ^ 2 * σ_rec ^ 2 *
            ((1 - x) * σ_cov ^ 2 + x * (4 * σ_rec ^ 2 - σ_cov ^ 2)) := by
        have hinner : 0 < (1 - x) * σ_cov ^ 2 + x * (4 * σ_rec ^ 2 - σ_cov ^ 2) := by
          have : 0 ≤ x * (4 * σ_rec ^ 2 - σ_cov ^ 2) := mul_nonneg hx.1.le (sub_nonneg.mpr hcond)
          nlinarith
        positivity
      linarith
    have hnum : -σ_cov ^ 2 * sDerivQuad σ_A σ_cov σ_rec x < 0 := by nlinarith [sq_pos_of_pos hcov]
    have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
      have hd := denom_s_ne_zero hcov hrec hx.1 hx.2
      exact mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_ne_zero hd)
    exact div_neg_of_neg_of_pos hnum hden_pos

/-- Left-hand boundary limit of `s(\rho)` as `\rho \to 1^-`:
`\lim_{\rho \to 1^-} s(\rho) = (\sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2)^2 = s(1)`. -/
theorem tendsto_noiseFactorS_nhdsLT_one {σ_A σ_cov σ_rec : ℝ} (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) :
    Tendsto (noiseFactorS σ_A σ_cov σ_rec) (𝓝[<] 1) (nhds ((σ_cov ^ 2 + σ_A ^ 2) ^ 2)) := by
  have h_ev :
      noiseFactorS σ_A σ_cov σ_rec =ᶠ[𝓝[<] 1]
        fun x ↦
          ((x * σ_A ^ 2 + σ_cov ^ 2) *
              ((-1 + x) * σ_A ^ 2 * σ_cov ^ 2 - 2 * x * σ_A ^ 2 * σ_rec ^ 2 -
                2 * σ_cov ^ 2 * σ_rec ^ 2)) /
            (x * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact noiseFactorS_eq_rational hcov hrec hx.1 hx.2
  rw [tendsto_congr' h_ev]
  have hden_ne : (1 : ℝ) * ((-1 + 1) * σ_cov ^ 2 - 2 * 1 * σ_rec ^ 2) ≠ 0 := by
    have : 0 < σ_rec ^ 2 := sq_pos_of_pos hrec
    linarith
  have hcont :
      ContinuousAt
        (fun x : ℝ ↦
          ((x * σ_A ^ 2 + σ_cov ^ 2) *
              ((-1 + x) * σ_A ^ 2 * σ_cov ^ 2 - 2 * x * σ_A ^ 2 * σ_rec ^ 2 -
                2 * σ_cov ^ 2 * σ_rec ^ 2)) /
            (x * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2))) 1 := by
    refine ContinuousAt.div ?_ ?_ hden_ne
    · fun_prop
    · fun_prop
  have hval :
      ((1 * σ_A ^ 2 + σ_cov ^ 2) *
          ((-1 + 1) * σ_A ^ 2 * σ_cov ^ 2 - 2 * 1 * σ_A ^ 2 * σ_rec ^ 2 -
            2 * σ_cov ^ 2 * σ_rec ^ 2)) /
        (1 * ((-1 + 1) * σ_cov ^ 2 - 2 * 1 * σ_rec ^ 2)) =
      (σ_cov ^ 2 + σ_A ^ 2) ^ 2 := by
    field_simp [hrec.ne']
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2303_04321
