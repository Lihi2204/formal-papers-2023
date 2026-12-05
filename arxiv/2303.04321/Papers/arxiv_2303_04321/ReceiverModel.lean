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

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Multi-Antenna ED-CD Splitting Receiver Model (`arXiv:2303.04321v1`, Section II)

Mathematical signal model of the $K$-antenna envelope-detection and coherent-detection (ED-CD)
splitting receiver, including raw RF-split baseband outputs, phase alignment and normalization,
linear branch combining, statistical equivalence of independent branch processing noises, and the
high-SNR parallel/orthogonal antenna noise decomposition.

## Main declarations

- `Papers.arxiv_2303_04321.rawCDSignal`, `Papers.arxiv_2303_04321.rawEDSignal`:
  Baseband CD and ED outputs at antenna $k$ (`\eqref{equ:CDreceiverc}`, `\eqref{equ:EDreceiverc}`).
- `Papers.arxiv_2303_04321.normCDSignal`, `Papers.arxiv_2303_04321.normEDSignal`,
  `Papers.arxiv_2303_04321.normCDSignal_eq`, `Papers.arxiv_2303_04321.normEDSignal_eq`:
  Phase-aligned and scaled per-antenna signals (`\eqref{equ:CDreceiver1s}`,
  `\eqref{equ:EDreceiverchs1s}`).
- `Papers.arxiv_2303_04321.combinedCDSignal`, `Papers.arxiv_2303_04321.combinedEDSignal`:
  Linearly combined CD and ED branch signals (`\eqref{equ:CDreceivermEDs}`,
  `\eqref{equ:PDreceiverchmEDs}`).
- `Papers.arxiv_2303_04321.hasLaw_phaseShift_complexGaussian1D`,
  `Papers.arxiv_2303_04321.hasLaw_sum_mul_complexGaussian1D`,
  `Papers.arxiv_2303_04321.hasLaw_sum_mul_gaussianReal`:
  Phase-rotation invariance and exact Gaussian distribution equivalence for independent weighted
  conversion and rectifier noises (`\eqref{equ:CDreceivermED1s}`, `\eqref{equ:PDreceiverchmED1s}`).
- `Papers.arxiv_2303_04321.parallelNoise`, `Papers.arxiv_2303_04321.perpNoise`,
  `Papers.arxiv_2303_04321.hasLaw_parallelNoise_perpNoise`,
  `Papers.arxiv_2303_04321.edBranch_norm_eq_sqrt`,
  `Papers.arxiv_2303_04321.tendsto_edBranch_highSNR_sub`:
  Parallel/orthogonal antenna noise decomposition, independent `\mathcal{N}(0, \sigma_A^2/2)`
  marginals, and high-SNR linearization (`\eqref{equ:EDreceiverchs1}`,
  `\eqref{equ:PDreceiverchmED1}`).

## Source correspondence

- **Section II (`journal_wanchun.tex:162–226`)**: Equations `\label{equ:CDreceiverc}` (1),
  `\label{equ:EDreceiverc}` (2), `\label{equ:CDreceiver1s}` (3),
  `\label{equ:EDreceiverchs1s}` (4), `\label{equ:CDreceivermEDs}` (5),
  `\label{equ:PDreceiverchmEDs}` (6), `\label{equ:CDreceivermED1s}` (7),
  `\label{equ:PDreceiverchmED1s}` (8).
- **Section III (`journal_wanchun.tex:257–270`)**: Parallel/orthogonal noise decomposition and
  equations `\label{equ:EDreceiverchs1}` (12) and `\label{equ:PDreceiverchmED1}` (13).

## Formalization Notes

None in Section II; high-SNR cone-frame and derivative errata in Appendices A–B are documented in
`README.md#formalization-notes`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Complex
open scoped Topology NNReal

namespace Papers.arxiv_2303_04321

/-- Raw baseband coherent-detection (CD) branch output `\tilde{Y}'_{1k}` at antenna `k`
(`\eqref{equ:CDreceiverc}`):
`\sqrt{\rho_k}(\sqrt{P}\tilde{h}_k \tilde{X} + \tilde{W}'_k) + \tilde{Z}'_k`. -/
noncomputable def rawCDSignal (P ρ_k : ℝ) (h_k X W'_k Z'_k : ℂ) : ℂ :=
  (Real.sqrt ρ_k : ℂ) * ((Real.sqrt P : ℂ) * h_k * X + W'_k) + Z'_k

theorem rawCDSignal_def (P ρ_k : ℝ) (h_k X W'_k Z'_k : ℂ) :
    rawCDSignal P ρ_k h_k X W'_k Z'_k =
      (Real.sqrt ρ_k : ℂ) * ((Real.sqrt P : ℂ) * h_k * X + W'_k) + Z'_k := by
  unfold rawCDSignal; rfl

/-- Raw baseband envelope-detection (ED) branch output `Y'_{2k}` at antenna `k`
(`\eqref{equ:EDreceiverc}`):
`\sqrt{1 - \rho_k} |\sqrt{P}\tilde{h}_k \tilde{X} + \tilde{W}'_k| + N_k`. -/
noncomputable def rawEDSignal (P ρ_k : ℝ) (h_k X W'_k : ℂ) (N_k : ℝ) : ℝ :=
  Real.sqrt (1 - ρ_k) * ‖(Real.sqrt P : ℂ) * h_k * X + W'_k‖ + N_k

theorem rawEDSignal_def (P ρ_k : ℝ) (h_k X W'_k : ℂ) (N_k : ℝ) :
    rawEDSignal P ρ_k h_k X W'_k N_k =
      Real.sqrt (1 - ρ_k) * ‖(Real.sqrt P : ℂ) * h_k * X + W'_k‖ + N_k := by
  unfold rawEDSignal; rfl

/-- When `\rho_k = 0`, the CD branch receives zero RF signal (`Section II`,
`journal_wanchun.tex:166`). -/
@[simp] theorem rawCDSignal_zero (P : ℝ) (h_k X W'_k Z'_k : ℂ) :
    rawCDSignal P 0 h_k X W'_k Z'_k = Z'_k := by
  simp [rawCDSignal]

/-- When `\rho_k = 1`, the ED branch receives zero RF signal (`Section II`,
`journal_wanchun.tex:166`). -/
@[simp] theorem rawEDSignal_one (P : ℝ) (h_k X W'_k : ℂ) (N_k : ℝ) :
    rawEDSignal P 1 h_k X W'_k N_k = N_k := by
  simp [rawEDSignal]

/-- Phase-aligned and normalized CD signal `\tilde{Y}_{1k}` at antenna `k`
(`\eqref{equ:CDreceiver1s}`):
`\tilde{X} + \tilde{W}_k / (\sqrt{P} |\tilde{h}_k|)
+ \tilde{Z}_k / (\sqrt{\rho_k P} |\tilde{h}_k|)`. -/
noncomputable def normCDSignal (P ρ_k hAbs_k : ℝ) (X W_k Z_k : ℂ) : ℂ :=
  X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ) +
    Z_k / ((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ)

theorem normCDSignal_def (P ρ_k hAbs_k : ℝ) (X W_k Z_k : ℂ) :
    normCDSignal P ρ_k hAbs_k X W_k Z_k =
      X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ) +
        Z_k / ((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ) := by
  unfold normCDSignal; rfl

/-- Normalized ED signal `Y_{2k}` at antenna `k` (`\eqref{equ:EDreceiverchs1s}`):
`|\tilde{X} + \tilde{W}_k / (\sqrt{P} |\tilde{h}_k|)|
+ N_k / (\sqrt{(1 - \rho_k) P} |\tilde{h}_k|)`. -/
noncomputable def normEDSignal (P ρ_k hAbs_k : ℝ) (X W_k : ℂ) (N_k : ℝ) : ℝ :=
  ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ +
    N_k / (Real.sqrt ((1 - ρ_k) * P) * hAbs_k)

theorem normEDSignal_def (P ρ_k hAbs_k : ℝ) (X W_k : ℂ) (N_k : ℝ) :
    normEDSignal P ρ_k hAbs_k X W_k N_k =
      ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ +
        N_k / (Real.sqrt ((1 - ρ_k) * P) * hAbs_k) := by
  unfold normEDSignal; rfl

/-- Exact derivation of the normalized CD signal (`\eqref{equ:CDreceiver1s}`) from the raw RF-split
CD signal (`\eqref{equ:CDreceiverc}`) via phase alignment `e^{-j\phi_k}` and linear scaling
by `(\sqrt{\rho_k P} |\tilde{h}_k|)^{-1}` when `h_k = hAbs_k * exp(j \phi_k)` with `hAbs_k > 0`,
`P > 0`, and `ρ_k > 0`. -/
theorem normCDSignal_eq {P ρ_k hAbs_k φ_k : ℝ} (hP : 0 < P) (hρ : 0 < ρ_k) (hh : 0 < hAbs_k)
    (X W'_k Z'_k : ℂ) :
    let h_k : ℂ := (hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))
    let rot : ℂ := Complex.exp (-Complex.I * (φ_k : ℂ))
    (rot * rawCDSignal P ρ_k h_k X W'_k Z'_k) /
        ((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ) =
      normCDSignal P ρ_k hAbs_k X (rot * W'_k) (rot * Z'_k) := by
  dsimp only [rawCDSignal, normCDSignal]
  have hrot_mul :
      Complex.exp (-Complex.I * (φ_k : ℂ)) * Complex.exp (Complex.I * (φ_k : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (φ_k : ℂ) + Complex.I * (φ_k : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsqrtρ : Real.sqrt ρ_k ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hsqrtρP : Real.sqrt (ρ_k * P) = Real.sqrt ρ_k * Real.sqrt P := Real.sqrt_mul hρ.le P
  have hden1 : (((Real.sqrt P * hAbs_k : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero hsqrtP hh.ne'
  have hden2 : (((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Real.sqrt_pos.mpr (mul_pos hρ hP)).ne' hh.ne'
  have hrot_expand :
      Complex.exp (-Complex.I * (φ_k : ℂ)) *
        ((Real.sqrt ρ_k : ℂ) *
          ((Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
            W'_k) + Z'_k) =
      ((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ) * X +
        (Real.sqrt ρ_k : ℂ) * (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) +
        Complex.exp (-Complex.I * (φ_k : ℂ)) * Z'_k := by
    calc
      Complex.exp (-Complex.I * (φ_k : ℂ)) *
          ((Real.sqrt ρ_k : ℂ) *
            ((Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
              W'_k) + Z'_k)
        = (Real.sqrt ρ_k : ℂ) * (Real.sqrt P : ℂ) * (hAbs_k : ℂ) *
            (Complex.exp (-Complex.I * (φ_k : ℂ)) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
          (Real.sqrt ρ_k : ℂ) * (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) +
          Complex.exp (-Complex.I * (φ_k : ℂ)) * Z'_k := by ring
      _ = ((Real.sqrt (ρ_k * P) * hAbs_k : ℝ) : ℂ) * X +
          (Real.sqrt ρ_k : ℂ) * (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) +
          Complex.exp (-Complex.I * (φ_k : ℂ)) * Z'_k := by
        rw [hrot_mul, mul_one, hsqrtρP]; push_cast; ring
  rw [hrot_expand, add_div, add_div]
  congr 1
  · congr 1
    · exact mul_div_cancel_left₀ X hden2
    · rw [hsqrtρP]; push_cast
      have h1 :
          (Real.sqrt ρ_k : ℂ) * (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
            ((Real.sqrt ρ_k : ℂ) * (Real.sqrt P : ℂ) * (hAbs_k : ℂ)) =
          (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) / ((Real.sqrt P : ℂ) * (hAbs_k : ℂ)) := by
        rw [mul_assoc (Real.sqrt ρ_k : ℂ)]
        exact mul_div_mul_left _ _ (by exact_mod_cast hsqrtρ)
      simpa using h1

/-- Exact derivation of the normalized ED signal (`\eqref{equ:EDreceiverchs1s}`) from the raw
RF-split ED signal (`\eqref{equ:EDreceiverc}`) by scaling with
`(\sqrt{(1 - \rho_k) P} |\tilde{h}_k|)^{-1}` when `h_k = hAbs_k * exp(j \phi_k)` with `hAbs_k > 0`,
`P > 0`, and `\rho_k < 1`. -/
theorem normEDSignal_eq {P ρ_k hAbs_k φ_k : ℝ} (hP : 0 < P) (hρ : ρ_k < 1) (hh : 0 < hAbs_k)
    (X W'_k : ℂ) (N_k : ℝ) :
    let h_k : ℂ := (hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))
    let rot : ℂ := Complex.exp (-Complex.I * (φ_k : ℂ))
    rawEDSignal P ρ_k h_k X W'_k N_k / (Real.sqrt ((1 - ρ_k) * P) * hAbs_k) =
      normEDSignal P ρ_k hAbs_k X (rot * W'_k) N_k := by
  dsimp only [rawEDSignal, normEDSignal]
  have h1ρ : 0 < 1 - ρ_k := sub_pos.mpr hρ
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsqrt1ρ : Real.sqrt (1 - ρ_k) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  have hsqrt1ρP : Real.sqrt ((1 - ρ_k) * P) = Real.sqrt (1 - ρ_k) * Real.sqrt P :=
    Real.sqrt_mul h1ρ.le P
  have hden : Real.sqrt P * hAbs_k ≠ 0 := mul_ne_zero hsqrtP hh.ne'
  have hrot_norm : ‖Complex.exp (-Complex.I * (φ_k : ℂ))‖ = 1 := by
    rw [show -Complex.I * (φ_k : ℂ) = ((-φ_k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-φ_k)
  have hrot_mul :
      Complex.exp (-Complex.I * (φ_k : ℂ)) * Complex.exp (Complex.I * (φ_k : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (φ_k : ℂ) + Complex.I * (φ_k : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hnorm_eq :
      ‖(Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X + W'_k‖ =
        (Real.sqrt P * hAbs_k) *
          ‖X + (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
            ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ := by
    have hvec :
        Complex.exp (-Complex.I * (φ_k : ℂ)) *
          ((Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
            W'_k) =
        ((Real.sqrt P * hAbs_k : ℝ) : ℂ) *
          (X + (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
            ((Real.sqrt P * hAbs_k : ℝ) : ℂ)) := by
      have hc : (((Real.sqrt P * hAbs_k : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hden
      calc
        Complex.exp (-Complex.I * (φ_k : ℂ)) *
            ((Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
              W'_k)
          = ((Real.sqrt P * hAbs_k : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (φ_k : ℂ)) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
            Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k := by push_cast; ring
        _ = ((Real.sqrt P * hAbs_k : ℝ) : ℂ) * X +
            Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k := by rw [hrot_mul, mul_one]
        _ = ((Real.sqrt P * hAbs_k : ℝ) : ℂ) *
            (X + (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
              ((Real.sqrt P * hAbs_k : ℝ) : ℂ)) := by
          rw [mul_add, mul_div_cancel₀ _ hc]
    calc
      ‖(Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X + W'_k‖
        = ‖Complex.exp (-Complex.I * (φ_k : ℂ))‖ *
            ‖(Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
              W'_k‖ := by rw [hrot_norm, one_mul]
      _ = ‖Complex.exp (-Complex.I * (φ_k : ℂ)) *
            ((Real.sqrt P : ℂ) * ((hAbs_k : ℂ) * Complex.exp (Complex.I * (φ_k : ℂ))) * X +
              W'_k)‖ := (norm_mul _ _).symm
      _ = ‖((Real.sqrt P * hAbs_k : ℝ) : ℂ) *
            (X + (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
              ((Real.sqrt P * hAbs_k : ℝ) : ℂ))‖ := by rw [hvec]
      _ = (Real.sqrt P * hAbs_k) *
            ‖X + (Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k) /
              ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg P) hh.le)]
  rw [add_div]
  congr 1
  rw [hnorm_eq, hsqrt1ρP]
  calc
    Real.sqrt (1 - ρ_k) *
        (Real.sqrt P * hAbs_k *
          ‖X + Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k /
            ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖) /
      (Real.sqrt (1 - ρ_k) * Real.sqrt P * hAbs_k)
      = (Real.sqrt (1 - ρ_k) * Real.sqrt P * hAbs_k) *
          ‖X + Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k /
            ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ /
        (Real.sqrt (1 - ρ_k) * Real.sqrt P * hAbs_k) := by ring
    _ = ‖X + Complex.exp (-Complex.I * (φ_k : ℂ)) * W'_k /
          ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ :=
      mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero hsqrt1ρ hsqrtP) hh.ne')

/-- Linearly combined CD branch signal `\tilde{R}_1` (`\eqref{equ:CDreceivermEDs}`):
`\sum_{k=1}^K \alpha_k \tilde{X} + \sum_{k=1}^K \alpha_k \frac{\tilde{W}_k}{\sqrt{P}|\tilde{h}_k|}
+ \sum_{k=1}^K \alpha_k \frac{\tilde{Z}_k}{\sqrt{\rho_k P}|\tilde{h}_k|}`. -/
noncomputable def combinedCDSignal {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ)
    (X : ℂ) (W Z : Fin K → ℂ) : ℂ :=
  (∑ k : Fin K, (α k : ℂ)) * X +
    ∑ k : Fin K, (α k : ℂ) * (W k / ((Real.sqrt P * hAbs k : ℝ) : ℂ)) +
    ∑ k : Fin K, (α k : ℂ) * (Z k / ((Real.sqrt (ρ k * P) * hAbs k : ℝ) : ℂ))

/-- Linearly combined ED branch signal `R_2` (`\eqref{equ:PDreceiverchmEDs}`):
`\sum_{k=1}^K \beta_k |\tilde{X} + \frac{\tilde{W}_k}{\sqrt{P}|\tilde{h}_k|}|
+ \sum_{k=1}^K \beta_k \frac{N_k}{\sqrt{(1-\rho_k)P}|\tilde{h}_k|}`. -/
noncomputable def combinedEDSignal {K : ℕ} (P : ℝ) (hAbs ρ β : Fin K → ℝ)
    (X : ℂ) (W : Fin K → ℂ) (N : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, β k * ‖X + W k / ((Real.sqrt P * hAbs k : ℝ) : ℂ)‖ +
    ∑ k : Fin K, β k * (N k / (Real.sqrt ((1 - ρ k) * P) * hAbs k))

theorem combinedCDSignal_def {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ)
    (X : ℂ) (W Z : Fin K → ℂ) :
    combinedCDSignal P hAbs ρ α X W Z =
      (∑ k : Fin K, (α k : ℂ)) * X +
        ∑ k : Fin K, (α k : ℂ) * (W k / ((Real.sqrt P * hAbs k : ℝ) : ℂ)) +
        ∑ k : Fin K, (α k : ℂ) * (Z k / ((Real.sqrt (ρ k * P) * hAbs k : ℝ) : ℂ)) := by
  unfold combinedCDSignal; rfl

theorem combinedEDSignal_def {K : ℕ} (P : ℝ) (hAbs ρ β : Fin K → ℝ)
    (X : ℂ) (W : Fin K → ℂ) (N : Fin K → ℝ) :
    combinedEDSignal P hAbs ρ β X W N =
      ∑ k : Fin K, β k * ‖X + W k / ((Real.sqrt P * hAbs k : ℝ) : ℂ)‖ +
        ∑ k : Fin K, β k * (N k / (Real.sqrt ((1 - ρ k) * P) * hAbs k)) := by
  unfold combinedEDSignal; rfl

/-- Identity showing `combinedCDSignal` equals the `\alpha`-weighted sum of `normCDSignal`. -/
theorem combinedCDSignal_eq_sum_normCDSignal {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ)
    (X : ℂ) (W Z : Fin K → ℂ) :
    combinedCDSignal P hAbs ρ α X W Z =
      ∑ k : Fin K, (α k : ℂ) * normCDSignal P (ρ k) (hAbs k) X (W k) (Z k) := by
  simp only [combinedCDSignal, normCDSignal, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

/-- Identity showing `combinedEDSignal` equals the `\beta`-weighted sum of `normEDSignal`. -/
theorem combinedEDSignal_eq_sum_normEDSignal {K : ℕ} (P : ℝ) (hAbs ρ β : Fin K → ℝ)
    (X : ℂ) (W : Fin K → ℂ) (N : Fin K → ℝ) :
    combinedEDSignal P hAbs ρ β X W N =
      ∑ k : Fin K, β k * normEDSignal P (ρ k) (hAbs k) X (W k) (N k) := by
  simp only [combinedEDSignal, normEDSignal, mul_add, Finset.sum_add_distrib]

/-- **Statistical equivalence of independent Gaussian noise combinations**
(`\eqref{equ:CDreceivermED1s}`, `\eqref{equ:PDreceiverchmED1s}`): if `(N_k)_{k \in s}` are mutually
independent zero-mean real Gaussian variables with variance `v`, then `\sum_{k \in s} c_k N_k`
has the zero-mean real Gaussian law `\mathcal{N}(0, (\sum_{k \in s} c_k^2) v)`. -/
theorem hasLaw_sum_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ℝ≥0)
    {N : ι → Ω → ℝ} (h_indep : iIndepFun N μ) (h_meas : ∀ i, AEMeasurable (N i) μ)
    (h_law : ∀ i ∈ s, HasLaw (N i) (gaussianReal 0 v) μ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * N i ω)
      (gaussianReal 0
        (NNReal.mk (∑ i ∈ s, c i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hvar0 : NNReal.mk (0 : ℝ) le_rfl * v = 0 := zero_mul v
    rw [hvar0, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | @insert a s ha ih =>
    have h_law_a : HasLaw (N a) (gaussianReal 0 v) μ := h_law a (Finset.mem_insert_self a s)
    have h_law_s : ∀ i ∈ s, HasLaw (N i) (gaussianReal 0 v) μ :=
      fun i hi ↦ h_law i (Finset.mem_insert_of_mem hi)
    have h_ca : HasLaw (fun ω ↦ c a * N a ω)
        (gaussianReal 0 (NNReal.mk (c a ^ 2) (sq_nonneg _) * v)) μ := by
      simpa using gaussianReal_const_mul h_law_a (c a)
    have h_cs := ih h_law_s
    have h_indep_c : iIndepFun (fun i ω ↦ c i * N i ω) μ :=
      h_indep.comp (fun i x ↦ c i * x) (fun i ↦ measurable_const_mul (c i))
    have h_indep_pair : IndepFun (fun ω ↦ c a * N a ω) (fun ω ↦ ∑ i ∈ s, c i * N i ω) μ := by
      refine (h_indep_c.indepFun_finsetSum_of_notMem₀
        (fun i ↦ (measurable_const_mul (c i)).comp_aemeasurable (h_meas i)) ha).symm.congr
        Filter.EventuallyEq.rfl ?_
      exact EventuallyEq.of_eq (funext fun ω ↦ Finset.sum_apply ω s fun j ω' ↦ c j * N j ω')
    have h_map_eq := gaussianReal_add_gaussianReal_of_indepFun h_indep_pair h_ca h_cs
    have h_var_eq :
        NNReal.mk (c a ^ 2) (sq_nonneg _) * v +
          NNReal.mk (∑ i ∈ s, c i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v =
        NNReal.mk (∑ i ∈ insert a s, c i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v := by
      ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Finset.sum_insert ha, add_mul]
    rw [zero_add, h_var_eq] at h_map_eq
    refine ⟨h_ca.aemeasurable.add h_cs.aemeasurable |>.congr ?_, ?_⟩
    · filter_upwards with ω
      simp [Finset.sum_insert ha]
    · convert h_map_eq using 2
      ext ω
      simp [Finset.sum_insert ha]

/-- **Phase-rotation invariance of centered proper complex Gaussian noise** (`Section II`,
`journal_wanchun.tex:189`): multiplying `\tilde{W}'_k \sim \mathcal{CN}(0, v)` by
`e^{-j\phi_k}` preserves the law `\mathcal{CN}(0, v)`. -/
theorem hasLaw_phaseShift_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v) (φ : ℝ)
    (hW : HasLaw W (complexGaussian1D 0 v) μ) :
    HasLaw (fun ω ↦ Complex.exp (-Complex.I * (φ : ℂ)) * W ω) (complexGaussian1D 0 v) μ := by
  let rot : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp only [rot]
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hmap : (complexGaussian1D 0 v).map (rot * ·) = complexGaussian1D 0 v := by
    rw [map_const_mul_complexGaussian1D rot 0 hv, mul_zero, hrot_norm, one_pow, mul_one]
  rw [← hmap]
  exact HasLaw.comp ⟨(measurable_const_mul rot).aemeasurable, rfl⟩ hW

/-- **Sum of two independent scalar proper complex Gaussians**: if `Z₁, Z₂` are independent with
laws `\mathcal{CN}(m₁, v₁)` and `\mathcal{CN}(m₂, v₂)` (`0 ≤ v₁, v₂`), then `Z₁ + Z₂` has law
`\mathcal{CN}(m₁ + m₂, v₁ + v₂)`. -/
theorem hasLaw_add_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z₁ Z₂ : Ω → ℂ} {m₁ m₂ : ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (h_indep : IndepFun Z₁ Z₂ μ)
    (h₁ : HasLaw Z₁ (complexGaussian1D m₁ v₁) μ)
    (h₂ : HasLaw Z₂ (complexGaussian1D m₂ v₂) μ) :
    HasLaw (fun ω ↦ Z₁ ω + Z₂ ω) (complexGaussian1D (m₁ + m₂) (v₁ + v₂)) μ := by
  have h1_r2 :
      HasLaw (fun ω ↦ complexToR2 (Z₁ ω))
        (multivariateGaussian (complexToR2 m₁)
          ((v₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) μ := by
    rw [← map_complexToR2_complexGaussian1D m₁ hv₁]
    exact HasLaw.comp ⟨complexToR2.measurable.aemeasurable, rfl⟩ h₁
  have h2_r2 :
      HasLaw (fun ω ↦ complexToR2 (Z₂ ω))
        (multivariateGaussian (complexToR2 m₂)
          ((v₂ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) μ := by
    rw [← map_complexToR2_complexGaussian1D m₂ hv₂]
    exact HasLaw.comp ⟨complexToR2.measurable.aemeasurable, rfl⟩ h₂
  have h_indep_r2 :
      IndepFun (fun ω ↦ complexToR2 (Z₁ ω)) (fun ω ↦ complexToR2 (Z₂ ω)) μ :=
    h_indep.comp complexToR2.measurable complexToR2.measurable
  have h_add_r2 := h_indep_r2.hasLaw_add h1_r2 h2_r2
  have hS₁ : ((v₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have hdiag : (v₁ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ v₁ / 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by positivity
  have hS₂ : ((v₂ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have hdiag : (v₂ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ v₂ / 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by positivity
  refine ⟨h₁.aemeasurable.add h₂.aemeasurable, ?_⟩
  apply MeasurableEquiv.map_measurableEquiv_injective complexToR2
  have hmap_comp :
      (μ.map fun ω ↦ Z₁ ω + Z₂ ω).map complexToR2 =
        μ.map (complexToR2 ∘ fun ω ↦ Z₁ ω + Z₂ ω) :=
    (HasLaw.comp ⟨complexToR2.measurable.aemeasurable, rfl⟩
      (⟨h₁.aemeasurable.add h₂.aemeasurable, rfl⟩ :
        HasLaw (fun ω ↦ Z₁ ω + Z₂ ω) (μ.map fun ω ↦ Z₁ ω + Z₂ ω) μ)).map_eq.symm
  rw [hmap_comp]
  have hfun : complexToR2 ∘ (fun ω ↦ Z₁ ω + Z₂ ω) =
      (fun ω ↦ complexToR2 (Z₁ ω)) + (fun ω ↦ complexToR2 (Z₂ ω)) := by
    ext ω i; simp
  rw [hfun, h_add_r2.map_eq]
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS₁ hS₂,
    map_complexToR2_complexGaussian1D (m₁ + m₂) (add_nonneg hv₁ hv₂), complexToR2_add, ← add_smul,
    ← add_div]

/-- **Statistical equivalence of independent complex Gaussian noise combinations**
(`\eqref{equ:CDreceivermED1s}`, eq. (7)): if `(Z_k)_{k \in s}` are mutually independent centered
proper complex Gaussian random variables `\mathcal{CN}(0, v)` (`0 ≤ v`), then
`\sum_{k \in s} c_k Z_k` has law `\mathcal{CN}(0, (\sum_{k \in s} c_k^2) v)`. -/
theorem hasLaw_sum_mul_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (c : ι → ℝ) {v : ℝ} (hv : 0 ≤ v)
    {Z : ι → Ω → ℂ} (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (h_law : ∀ i ∈ s, HasLaw (Z i) (complexGaussian1D 0 v) μ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, (c i : ℂ) * Z i ω)
      (complexGaussian1D 0 ((∑ i ∈ s, c i ^ 2) * v)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, complexGaussian1D_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | @insert a s ha ih =>
    have h_law_a : HasLaw (Z a) (complexGaussian1D 0 v) μ := h_law a (Finset.mem_insert_self a s)
    have h_law_s : ∀ i ∈ s, HasLaw (Z i) (complexGaussian1D 0 v) μ :=
      fun i hi ↦ h_law i (Finset.mem_insert_of_mem hi)
    have h_ca : HasLaw (fun ω ↦ (c a : ℂ) * Z a ω)
        (complexGaussian1D 0 (c a ^ 2 * v)) μ := by
      have hmap :
          (complexGaussian1D 0 v).map ((c a : ℂ) * ·) = complexGaussian1D 0 (c a ^ 2 * v) := by
        rw [map_const_mul_complexGaussian1D (c a : ℂ) 0 hv, mul_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, mul_comm v]
      rw [← hmap]
      exact HasLaw.comp ⟨(measurable_const_mul (c a : ℂ)).aemeasurable, rfl⟩ h_law_a
    have h_cs := ih h_law_s
    have h_indep_c : iIndepFun (fun i ω ↦ (c i : ℂ) * Z i ω) μ :=
      h_indep.comp (fun i x ↦ (c i : ℂ) * x) (fun i ↦ measurable_const_mul (c i : ℂ))
    have h_indep_pair :
        IndepFun (fun ω ↦ (c a : ℂ) * Z a ω) (fun ω ↦ ∑ i ∈ s, (c i : ℂ) * Z i ω) μ := by
      refine (h_indep_c.indepFun_finsetSum_of_notMem₀
        (fun i ↦ (measurable_const_mul (c i : ℂ)).comp_aemeasurable (h_meas i)) ha).symm.congr
        Filter.EventuallyEq.rfl ?_
      exact EventuallyEq.of_eq (funext fun ω ↦ Finset.sum_apply ω s fun j ω' ↦ (c j : ℂ) * Z j ω')
    have h_add := hasLaw_add_complexGaussian1D (mul_nonneg (sq_nonneg _) hv)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv) h_indep_pair h_ca h_cs
    have h_var : c a ^ 2 * v + (∑ i ∈ s, c i ^ 2) * v = (∑ i ∈ insert a s, c i ^ 2) * v := by
      rw [Finset.sum_insert ha, add_mul]
    rw [zero_add, h_var] at h_add
    refine h_add.congr ?_
    filter_upwards with ω
    simp [Finset.sum_insert ha]

/-- **Equivalent CD-branch conversion noise (`\eqref{equ:CDreceivermED1s}`, eq. (7))**:
when `Z_k` are i.i.d. `\mathcal{CN}(0, \sigma_{\mathrm{cov}}^2)`,
`\sum_{k=1}^K \alpha_k \frac{\tilde{Z}_k}{\sqrt{\rho_k P}|\tilde{h}_k|}` has the exact same law as
`\sqrt{\sum_{k=1}^K \frac{\alpha_k^2}{\rho_k P |\tilde{h}_k|^2}} \tilde{Z}` for
`\tilde{Z} \sim \mathcal{CN}(0, \sigma_{\mathrm{cov}}^2)`. -/
theorem hasLaw_cdBranchNoise_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {P σ_cov : ℝ} {hAbs ρ α : Fin K → ℝ}
    {Z : Fin K → Ω → ℂ} {Z₀ : Ω → ℂ} (hP : 0 < P) (hρ0 : ∀ k, 0 < ρ k)
    (hh : ∀ k, 0 < hAbs k) (h_indep : iIndepFun Z μ) (h_meas : ∀ k, AEMeasurable (Z k) μ)
    (h_law : ∀ k, HasLaw (Z k) (complexGaussian1D 0 (σ_cov ^ 2)) μ)
    (hZ₀ : HasLaw Z₀ (complexGaussian1D 0 (σ_cov ^ 2)) μ) :
    μ.map (fun ω ↦ ∑ k : Fin K, (α k : ℂ) * (Z k ω / ((Real.sqrt (ρ k * P) * hAbs k : ℝ) : ℂ))) =
      μ.map (fun ω ↦
        (Real.sqrt (∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2)) : ℂ) * Z₀ ω) := by
  let c : Fin K → ℝ := fun k ↦ α k / (Real.sqrt (ρ k * P) * hAbs k)
  have hsum_fun :
      (fun ω ↦ ∑ k : Fin K, (α k : ℂ) * (Z k ω / ((Real.sqrt (ρ k * P) * hAbs k : ℝ) : ℂ))) =
        fun ω ↦ ∑ k : Fin K, (c k : ℂ) * Z k ω := by
    ext ω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, Complex.ofReal_div]
    ring
  have hsq :
      ∑ k : Fin K, c k ^ 2 = ∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]
    have hρP : 0 < ρ k * P := mul_pos (hρ0 k) hP
    rw [div_pow,
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (Real.sqrt_pos.mpr hρP).ne' (hh k).ne'))
        (mul_ne_zero hρP.ne' (pow_ne_zero 2 (hh k).ne')),
      mul_pow, Real.sq_sqrt hρP.le]
  have hL :
      HasLaw (fun ω ↦ ∑ k : Fin K, (c k : ℂ) * Z k ω)
        (complexGaussian1D 0 ((∑ k : Fin K, c k ^ 2) * σ_cov ^ 2)) μ :=
    hasLaw_sum_mul_complexGaussian1D Finset.univ c (sq_nonneg σ_cov) h_indep h_meas
      fun k _ ↦ h_law k
  let g : ℝ := Real.sqrt (∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2))
  have hR_map :
      μ.map (fun ω ↦ (g : ℂ) * Z₀ ω) =
        complexGaussian1D 0 ((∑ k : Fin K, c k ^ 2) * σ_cov ^ 2) := by
    have hcomp := HasLaw.comp ⟨(measurable_const_mul (g : ℂ)).aemeasurable, rfl⟩ hZ₀
    have hcomp_eq :
        μ.map (fun ω ↦ (g : ℂ) * Z₀ ω) = (complexGaussian1D 0 (σ_cov ^ 2)).map ((g : ℂ) * ·) :=
      hcomp.map_eq
    rw [hcomp_eq, map_const_mul_complexGaussian1D (g : ℂ) 0 (sq_nonneg σ_cov), mul_zero,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hg2 : g ^ 2 = ∑ k : Fin K, c k ^ 2 := by
      dsimp only [g]
      rw [hsq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hρ0 k).le hP.le) (sq_nonneg _)))]
    rw [hg2, mul_comm (σ_cov ^ 2)]
  rw [hsum_fun, hL.map_eq]
  exact hR_map.symm

/-- **Equivalent ED-branch rectifier noise (`\eqref{equ:PDreceiverchmED1s}`, eq. (8))**:
when `N_k` are i.i.d. `\mathcal{N}(0, \sigma_{\mathrm{rec}}^2)`,
`\sum_{k=1}^K \beta_k \frac{N_k}{\sqrt{(1-\rho_k)P}|\tilde{h}_k|}` has the exact same law as
`\sqrt{\sum_{k=1}^K \frac{\beta_k^2}{(1-\rho_k) P |\tilde{h}_k|^2}} N` for
`N \sim \mathcal{N}(0, \sigma_{\mathrm{rec}}^2)`. -/
theorem hasLaw_edBranchNoise_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {P σ_rec : ℝ} {hAbs ρ β : Fin K → ℝ}
    {N : Fin K → Ω → ℝ} {N₀ : Ω → ℝ} (hP : 0 < P) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (h_indep : iIndepFun N μ) (h_meas : ∀ k, AEMeasurable (N k) μ)
    (h_law : ∀ k, HasLaw (N k) (gaussianReal 0 (NNReal.mk (σ_rec ^ 2) (sq_nonneg _))) μ)
    (hN₀ : HasLaw N₀ (gaussianReal 0 (NNReal.mk (σ_rec ^ 2) (sq_nonneg _))) μ) :
    μ.map (fun ω ↦ ∑ k : Fin K, β k * (N k ω / (Real.sqrt ((1 - ρ k) * P) * hAbs k))) =
      μ.map (fun ω ↦
        Real.sqrt (∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2)) * N₀ ω) := by
  let c : Fin K → ℝ := fun k ↦ β k / (Real.sqrt ((1 - ρ k) * P) * hAbs k)
  have hsum_fun :
      (fun ω ↦ ∑ k : Fin K, β k * (N k ω / (Real.sqrt ((1 - ρ k) * P) * hAbs k))) =
        fun ω ↦ ∑ k : Fin K, c k * N k ω := by
    ext ω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; ring
  have hsq :
      ∑ k : Fin K, c k ^ 2 = ∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]
    have h1ρ : 0 < 1 - ρ k := sub_pos.mpr (hρ1 k)
    have h1ρP : 0 < (1 - ρ k) * P := mul_pos h1ρ hP
    rw [div_pow,
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (Real.sqrt_pos.mpr h1ρP).ne' (hh k).ne'))
        (mul_ne_zero h1ρP.ne' (pow_ne_zero 2 (hh k).ne')),
      mul_pow, Real.sq_sqrt h1ρP.le]
  have hL :=
    hasLaw_sum_mul_gaussianReal Finset.univ c (NNReal.mk (σ_rec ^ 2) (sq_nonneg _)) h_indep h_meas
      fun k _ ↦ h_law k
  let g : ℝ := Real.sqrt (∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2))
  have hR := gaussianReal_const_mul hN₀ g
  have hvar :
      NNReal.mk (∑ k : Fin K, c k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) *
          NNReal.mk (σ_rec ^ 2) (sq_nonneg _) =
        NNReal.mk (g ^ 2) (sq_nonneg g) * NNReal.mk (σ_rec ^ 2) (sq_nonneg _) := by
    ext
    have hg2 : g ^ 2 = ∑ k : Fin K, c k ^ 2 := by
      dsimp only [g]
      rw [hsq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hρ1 k).le) hP.le)
          (sq_nonneg _)))]
    simp only [NNReal.coe_mul, NNReal.coe_mk, hg2]
  rw [hsum_fun, hL.map_eq, hR.map_eq, hvar, mul_zero]

/-- Unit phase direction `u_X` of a complex transmitted signal `X` (`X / ‖X‖` when `X ≠ 0`,
and `1` when `X = 0`). -/
noncomputable def signalUnitDir (X : ℂ) : ℂ :=
  if X = 0 then 1 else X / (‖X‖ : ℂ)

/-- The unit direction `signalUnitDir X` always has modulus `1`. -/
@[simp] theorem norm_signalUnitDir (X : ℂ) : ‖signalUnitDir X‖ = 1 := by
  unfold signalUnitDir
  split_ifs with hX
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg X),
      div_self (norm_ne_zero_iff.mpr hX)]

/-- Projection `W_{||k}` of antenna noise `W_k` onto the direction of `X` (`Section III`, p. 4). -/
noncomputable def parallelNoise (X W_k : ℂ) : ℝ :=
  (W_k * star (signalUnitDir X)).re

/-- Projection `W_{\perp k}` of antenna noise `W_k` orthogonal to `X` (`Section III`, p. 4). -/
noncomputable def perpNoise (X W_k : ℂ) : ℝ :=
  (W_k * star (signalUnitDir X)).im

/-- Orthogonal decomposition of `W_k` in the `(u_X, j u_X)` frame:
`W_k = (W_{||k} + j W_{\perp k}) u_X`. -/
theorem noise_eq_parallel_add_perp (X W_k : ℂ) :
    W_k = ((parallelNoise X W_k : ℂ) + Complex.I * (perpNoise X W_k : ℂ)) * signalUnitDir X := by
  have hre_im :
      (parallelNoise X W_k : ℂ) + Complex.I * (perpNoise X W_k : ℂ) =
        W_k * star (signalUnitDir X) := by
    simpa [parallelNoise, perpNoise, mul_comm Complex.I] using
      Complex.re_add_im (W_k * star (signalUnitDir X))
  have hu : star (signalUnitDir X) * signalUnitDir X = 1 := by
    rw [mul_comm]
    change signalUnitDir X * starRingEnd ℂ (signalUnitDir X) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_signalUnitDir]
    norm_num
  rw [hre_im, mul_assoc, hu, mul_one]

/-- **Joint law and independence of parallel and orthogonal noise projections**
(`Section III`, `journal_wanchun.tex:257–264`): for any deterministic transmitted signal `X : ℂ`
and centered proper complex Gaussian antenna noise `\tilde{W}_k \sim \mathcal{CN}(0, v)` (`0 ≤ v`),
the parallel projection `W_{||k}` and orthogonal projection `W_{\perp k}` are independent real
Gaussian random variables each with law `\mathcal{N}(0, v / 2)`. -/
theorem hasLaw_parallelNoise_perpNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v) (X : ℂ)
    (hW : HasLaw W (complexGaussian1D 0 v) μ) :
    HasLaw (fun ω ↦ parallelNoise X (W ω)) (gaussianReal 0 (v / 2).toNNReal) μ ∧
      HasLaw (fun ω ↦ perpNoise X (W ω)) (gaussianReal 0 (v / 2).toNNReal) μ ∧
      IndepFun (fun ω ↦ parallelNoise X (W ω)) (fun ω ↦ perpNoise X (W ω)) μ := by
  let u : ℂ := star (signalUnitDir X)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_signalUnitDir]
  have hW_rot : HasLaw (fun ω ↦ W ω * u) (complexGaussian1D 0 v) μ := by
    have hmap : (complexGaussian1D 0 v).map (· * u) = complexGaussian1D 0 v := by
      have hfun : (fun z : ℂ ↦ z * u) = (u * ·) := funext fun z ↦ mul_comm z u
      rw [hfun, map_const_mul_complexGaussian1D u 0 hv, mul_zero, hu_norm, one_pow, mul_one]
    exact HasLaw.comp ⟨(measurable_mul_const u).aemeasurable, hmap⟩ hW
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosSemidef := by
    have hdiag : S = Matrix.diagonal (fun _ ↦ v / 2) := by
      ext i j; by_cases hij : i = j <;> simp [S, hij]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by positivity
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ complexToR2 (W ω * u)
  have hZ : HasLaw Z (multivariateGaussian 0 S) μ := by
    refine HasLaw.comp ⟨complexToR2.measurable.aemeasurable, ?_⟩ hW_rot
    rw [map_complexToR2_complexGaussian1D 0 hv, complexToR2_zero]
  have heval0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have heval1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hfun_par :
      (fun ω ↦ parallelNoise X (W ω)) = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ Z := by
    ext ω
    simp [Z, parallelNoise, u, complexToR2_eval_zero]
  have hfun_perp :
      (fun ω ↦ perpNoise X (W ω)) = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘ Z := by
    ext ω
    simp [Z, perpNoise, u, complexToR2_eval_one]
  have hPar : HasLaw (fun ω ↦ parallelNoise X (W ω)) (gaussianReal 0 (v / 2).toNNReal) μ := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 0)
    have h_law0 : HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (gaussianReal 0 (v / 2).toNNReal) (multivariateGaussian 0 S) := by
      refine ⟨heval0.aemeasurable, ?_⟩
      simpa [S] using hmp.map_eq
    rw [hfun_par]
    exact h_law0.comp hZ
  have hPerp : HasLaw (fun ω ↦ perpNoise X (W ω)) (gaussianReal 0 (v / 2).toNNReal) μ := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 1)
    have h_law1 : HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (gaussianReal 0 (v / 2).toNNReal) (multivariateGaussian 0 S) := by
      refine ⟨heval1.aemeasurable, ?_⟩
      simpa [S] using hmp.map_eq
    rw [hfun_perp]
    exact h_law1.comp hZ
  refine ⟨hPar, hPerp, ?_⟩
  have : IsProbabilityMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Z), ← Measure.map_apply_of_aemeasurable hZ.aemeasurable
      MeasurableSet.univ, hZ.map_eq, measure_univ]⟩
  have h_indep_rest :
      IndepFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (fun x (i : {i : Fin 2 // i ≠ 0}) ↦ x i.1) (multivariateGaussian 0 S) :=
    (indepFun_eval_rest_multivariateGaussian_iff (0 : EuclideanSpace ℝ (Fin 2)) hS (0 : Fin 2)).mpr
      (by intro i hi; simp [S, hi])
  let idx1 : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have h_indep_01 :
      IndepFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (multivariateGaussian 0 S) := by
    simpa [Function.comp_def, idx1] using
      h_indep_rest.comp measurable_id (measurable_pi_apply idx1)
  have h_prod_01 :=
    (indepFun_iff_map_prod_eq_prod_map_map heval0.aemeasurable heval1.aemeasurable).mp h_indep_01
  rw [indepFun_iff_map_prod_eq_prod_map_map hPar.aemeasurable hPerp.aemeasurable]
  have hfun_prod :
      (fun ω ↦ (parallelNoise X (W ω), perpNoise X (W ω))) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ Z := by
    ext ω <;> simp [Z, parallelNoise, perpNoise, u, complexToR2_eval_zero, complexToR2_eval_one]
  have hmap_prod :
      μ.map (fun ω ↦ (parallelNoise X (W ω), perpNoise X (W ω))) =
        (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by
    rw [hfun_prod]
    exact (HasLaw.comp ⟨(heval0.prodMk heval1).aemeasurable, rfl⟩ hZ).map_eq
  have hmap_par :
      μ.map (fun ω ↦ parallelNoise X (W ω)) =
        (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    rw [hfun_par]
    exact (HasLaw.comp ⟨heval0.aemeasurable, rfl⟩ hZ).map_eq
  have hmap_perp :
      μ.map (fun ω ↦ perpNoise X (W ω)) =
        (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    rw [hfun_perp]
    exact (HasLaw.comp ⟨heval1.aemeasurable, rfl⟩ hZ).map_eq
  rw [hmap_prod, hmap_par, hmap_perp, h_prod_01]

/-- Exact envelope magnitude identity (`\eqref{equ:EDreceiverchs1}`):
`|\tilde{X} + \frac{\tilde{W}_k}{\sqrt{P}|\tilde{h}_k|}|
= \sqrt{(|\tilde{X}| + \frac{W_{||k}}{\sqrt{P}|\tilde{h}_k|})^2
  + (\frac{W_{\perp k}}{\sqrt{P}|\tilde{h}_k|})^2}`. -/
theorem edBranch_norm_eq_sqrt (P hAbs_k : ℝ) (X W_k : ℂ) :
    ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ =
      Real.sqrt ((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2 +
        (perpNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2) := by
  have hu_norm : ‖signalUnitDir X‖ = 1 := norm_signalUnitDir X
  have hu_conj_norm : ‖star (signalUnitDir X)‖ = 1 := by simp [hu_norm]
  have hX_eq : X * star (signalUnitDir X) = (‖X‖ : ℂ) := by
    unfold signalUnitDir
    split_ifs with hX
    · simp [hX]
    · change X * starRingEnd ℂ (X / (‖X‖ : ℂ)) = (‖X‖ : ℂ)
      rw [map_div₀, Complex.conj_ofReal]
      have hmul : X * starRingEnd ℂ X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        X * (starRingEnd ℂ X / (‖X‖ : ℂ)) = (X * starRingEnd ℂ X) / (‖X‖ : ℂ) :=
          mul_div_assoc' _ _ _
        _ = ((‖X‖ ^ 2 : ℝ) : ℂ) / (‖X‖ : ℂ) := by rw [hmul]
        _ = (‖X‖ : ℂ) := by
          have hn : (‖X‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hX
          rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
  have hrot :
      (X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)) * star (signalUnitDir X) =
        ((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) +
          Complex.I * ((perpNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) := by
    rw [add_mul, hX_eq]
    have hW :
        (W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)) * star (signalUnitDir X) =
          ((parallelNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) +
            Complex.I * ((perpNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, ← Complex.re_add_im (W_k * star (signalUnitDir X))]
      simp only [parallelNoise, perpNoise, Complex.ofReal_div, Complex.ofReal_mul]
      ring
    rw [hW]
    push_cast
    ring
  calc
    ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖
      = ‖(X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)) * star (signalUnitDir X)‖ := by
        rw [norm_mul, hu_conj_norm, mul_one]
    _ = ‖((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) +
          Complex.I * ((perpNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ)‖ := by
        rw [hrot]
    _ = Real.sqrt (((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ) +
          Complex.I * ((perpNoise X W_k / (Real.sqrt P * hAbs_k) : ℝ) : ℂ)).normSq :=
        Complex.norm_def _
    _ = Real.sqrt ((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2 +
          (perpNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2) := by
        congr 1
        set a : ℝ := ‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)
        set b : ℝ := perpNoise X W_k / (Real.sqrt P * hAbs_k)
        rw [Complex.normSq_apply]
        simp [sq]

/-- High-SNR envelope linearization (`\eqref{equ:PDreceiverchmED1}`): for `X ≠ 0` and fixed
channel gain `hAbs_k > 0` and noise `W_k`,
`|\tilde{X} + \frac{\tilde{W}_k}{\sqrt{P}|\tilde{h}_k|}|
- (|\tilde{X}| + \frac{W_{||k}}{\sqrt{P}|\tilde{h}_k|}) \to 0` as `P \to \infty`. -/
theorem tendsto_edBranch_highSNR_sub {hAbs_k : ℝ} (hh : 0 < hAbs_k) {X : ℂ} (hX : X ≠ 0)
    (W_k : ℂ) :
    Tendsto
      (fun P : ℝ ↦
        ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ -
          (‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)))
      atTop (nhds 0) := by
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have ht1 : Tendsto (fun P : ℝ ↦ parallelNoise X W_k / (Real.sqrt P * hAbs_k)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun P ↦
      (Real.sqrt_eq_rpow P).symm).atTop_mul_const hh
  have ht2 : Tendsto (fun P : ℝ ↦ perpNoise X W_k / (Real.sqrt P * hAbs_k)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun P ↦
      (Real.sqrt_eq_rpow P).symm).atTop_mul_const hh
  have h_ev :
      (fun P : ℝ ↦
        ‖X + W_k / ((Real.sqrt P * hAbs_k : ℝ) : ℂ)‖ -
          (‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k))) =ᶠ[atTop]
      (fun P : ℝ ↦
        Real.sqrt ((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2 +
          (perpNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2) -
        (‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k))) := by
    filter_upwards with P
    rw [edBranch_norm_eq_sqrt P hAbs_k X W_k]
  rw [tendsto_congr' h_ev]
  have hlim :
      Tendsto
        (fun P : ℝ ↦
          Real.sqrt ((‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2 +
            (perpNoise X W_k / (Real.sqrt P * hAbs_k)) ^ 2) -
          (‖X‖ + parallelNoise X W_k / (Real.sqrt P * hAbs_k)))
        atTop (nhds (Real.sqrt ((‖X‖ + 0) ^ 2 + 0 ^ 2) - (‖X‖ + 0))) := by
    refine Tendsto.sub ?_ (tendsto_const_nhds.add ht1)
    exact Tendsto.sqrt (((tendsto_const_nhds.add ht1).pow 2).add (ht2.pow 2))
  simpa [Real.sqrt_sq hXpos.le] using hlim

end Papers.arxiv_2303_04321
