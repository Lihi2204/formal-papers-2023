module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.FreeBoundary

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Non-Degenerate Physical Witness for the Joule-Heated Stefan Problem

Constructs an explicit, non-degenerate, non-constant electrical-contact witness satisfying all
hypotheses of `StefanJoule.exists_stefanPDESolution` (`Papers/arxiv_2311_03165/FreeBoundary.lean`)
with positive Joule heating ($k = 1$) and smooth, temperature-dependent trigonometric material
coefficients (`arXiv:2311.03165`, Section 3).

## Main declarations

* **Physical parameters and bounds**: `StefanJoule.witnessA`, `StefanJoule.witnessThetaM`,
  `StefanJoule.witnessThetaB`, `StefanJoule.witnessThetaIon`, `StefanJoule.witnessLamB`,
  `StefanJoule.witnessLb`, `StefanJoule.witnessGammaB`, `StefanJoule.witnessP`,
  `StefanJoule.witnessK`, `StefanJoule.witnessLm`, `StefanJoule.witnessGammaM`,
  `StefanJoule.witnessLLower`, `StefanJoule.witnessLUpper`, `StefanJoule.witnessNLower`,
  `StefanJoule.witnessNUpper`, `StefanJoule.witnessKUpper`, `StefanJoule.witnessLtilde1`,
  `StefanJoule.witnessLtilde2`, `StefanJoule.witnessKtilde1`, `StefanJoule.witnessKtilde2`,
  `StefanJoule.witnessNtilde1`, `StefanJoule.witnessNtilde2` (with `_def` lemmas).
* **Temperature-dependent material coefficients**: `StefanJoule.witnessC1`,
  `StefanJoule.witnessC2`, `StefanJoule.witnessGamma`, `StefanJoule.witnessLam`,
  `StefanJoule.witnessRho1`, `StefanJoule.witnessRho2` (with `_def`, `C^∞`/analytic
  `ContDiff` smoothness, non-constancy, uniform dimensionless bounds, and Lipschitz lemmas).
* **Derived parameter identities and bounds**: `StefanJoule.vaporA_witness`,
  `StefanJoule.vaporB_witness`, `StefanJoule.criticalPower_witness`,
  `StefanJoule.criticalPower_le_witnessP`, `StefanJoule.alpha0_witness`,
  `StefanJoule.stefanM_witness`, `StefanJoule.pStar_witness_bounds`.
* **Contraction thresholds and free-boundary envelope bounds**:
  `StefanJoule.epsilon1Rep_witness_two_lt_one`, `StefanJoule.one_lt_epsilon1Rep_witness_four`,
  `StefanJoule.xiBar1Rep_witness_bounds`, `StefanJoule.epsilon2Rep_witness_two_lt_one`,
  `StefanJoule.epsilon2Rep_witness_alpha0_lt_one`, `StefanJoule.two_lt_xiBar2Rep_witness`,
  `StefanJoule.xiHatRep_witness_bounds`, `StefanJoule.upperBoundZ1Rep_witness_le`,
  `StefanJoule.lowerBoundZ2Rep_witness_gt`.
* **Main non-vacuity theorem**: `StefanJoule.exists_stefanPDESolution_physicalWitness`.

## Source correspondence

Intended-domain non-vacuity witness for `StefanJoule.exists_stefanPDESolution` (`arXiv:2311.03165`,
Section 3).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Physical parameters, material coefficients, and uniform bounds -/

/-- Witness similarity scaling parameter $a = 1 / 20$. -/
def witnessA : ℝ := 1 / 20
/-- Defining formula for `StefanJoule.witnessA`. -/
theorem witnessA_def : witnessA = 1 / 20 := rfl

/-- Witness melting temperature $\theta_m = 1 / 10000$. -/
def witnessThetaM : ℝ := 1 / 10000
/-- Defining formula for `StefanJoule.witnessThetaM`. -/
theorem witnessThetaM_def : witnessThetaM = 1 / 10000 := rfl

/-- Witness boiling temperature $\theta_b = 1$. -/
def witnessThetaB : ℝ := 1
/-- Defining formula for `StefanJoule.witnessThetaB`. -/
theorem witnessThetaB_def : witnessThetaB = 1 := rfl

/-- Witness ionization temperature $\theta_{\mathrm{ion}} = 2$. -/
def witnessThetaIon : ℝ := 2
/-- Defining formula for `StefanJoule.witnessThetaIon`. -/
theorem witnessThetaIon_def : witnessThetaIon = 2 := rfl

/-- Witness vapor-zone thermal conductivity $\lambda_b = 1 / 4$. -/
def witnessLamB : ℝ := 1 / 4
/-- Defining formula for `StefanJoule.witnessLamB`. -/
theorem witnessLamB_def : witnessLamB = 1 / 4 := rfl

/-- Witness latent heat of boiling $L_b = 20$. -/
def witnessLb : ℝ := 20
/-- Defining formula for `StefanJoule.witnessLb`. -/
theorem witnessLb_def : witnessLb = 20 := rfl

/-- Witness vapor density $\gamma_b = 20$. -/
def witnessGammaB : ℝ := 20
/-- Defining formula for `StefanJoule.witnessGammaB`. -/
theorem witnessGammaB_def : witnessGammaB = 20 := rfl

/-- Witness arc power $P = \frac{3}{2}\sqrt{\pi}$. -/
def witnessP : ℝ := (3 / 2 : ℝ) * √Real.pi
/-- Defining formula for `StefanJoule.witnessP`. -/
theorem witnessP_def : witnessP = (3 / 2 : ℝ) * √Real.pi := rfl

/-- Witness electric current amplitude $k = 1$. -/
def witnessK : ℝ := 1
/-- Defining formula for `StefanJoule.witnessK`. -/
theorem witnessK_def : witnessK = 1 := rfl

/-- Witness latent heat of melting $l_m = 20$. -/
def witnessLm : ℝ := 20
/-- Defining formula for `StefanJoule.witnessLm`. -/
theorem witnessLm_def : witnessLm = 20 := rfl

/-- Witness melting-zone density $\gamma_m = 1$. -/
def witnessGammaM : ℝ := 1
/-- Defining formula for `StefanJoule.witnessGammaM`. -/
theorem witnessGammaM_def : witnessGammaM = 1 := rfl

/-- Non-constant liquid specific heat $c_1(\theta) = 1 + \frac{1}{10}\sin(2200\theta)$. -/
def witnessC1 (θ : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * Real.sin (2200 * θ)
/-- Defining formula for `StefanJoule.witnessC1`. -/
theorem witnessC1_def (θ : ℝ) : witnessC1 θ = 1 + (1 / 10 : ℝ) * Real.sin (2200 * θ) := rfl

/-- Non-constant solid specific heat $c_2(\theta) = 1 + \frac{1}{10}\sin\theta$. -/
def witnessC2 (θ : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * Real.sin θ
/-- Defining formula for `StefanJoule.witnessC2`. -/
theorem witnessC2_def (θ : ℝ) : witnessC2 θ = 1 + (1 / 10 : ℝ) * Real.sin θ := rfl

/-- Non-constant material density $\gamma(\theta) = 1 + \frac{1}{10}\cos\theta$. -/
def witnessGamma (θ : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * Real.cos θ
/-- Defining formula for `StefanJoule.witnessGamma`. -/
theorem witnessGamma_def (θ : ℝ) : witnessGamma θ = 1 + (1 / 10 : ℝ) * Real.cos θ := rfl

/-- Non-constant thermal conductivity $\lambda(\theta) = 1 + \frac{1}{10}\cos\theta$. -/
def witnessLam (θ : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * Real.cos θ
/-- Defining formula for `StefanJoule.witnessLam`. -/
theorem witnessLam_def (θ : ℝ) : witnessLam θ = 1 + (1 / 10 : ℝ) * Real.cos θ := rfl

/-- Non-constant liquid electrical resistivity
$\rho_1(\theta) = 10^{-4}(1 + \frac{1}{10}\cos\theta)$. -/
def witnessRho1 (θ : ℝ) : ℝ := (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.cos θ)
/-- Defining formula for `StefanJoule.witnessRho1`. -/
theorem witnessRho1_def (θ : ℝ) :
    witnessRho1 θ = (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.cos θ) := rfl

/-- Non-constant solid electrical resistivity
$\rho_2(\theta) = 10^{-4}(1 + \frac{1}{10}\sin\theta)$. -/
def witnessRho2 (θ : ℝ) : ℝ := (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.sin θ)
/-- Defining formula for `StefanJoule.witnessRho2`. -/
theorem witnessRho2_def (θ : ℝ) :
    witnessRho2 θ = (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.sin θ) := rfl

/-- Uniform lower bound $L_m = 9 / 10$ for `dimlessL`. -/
def witnessLLower : ℝ := 9 / 10
/-- Defining formula for `StefanJoule.witnessLLower`. -/
theorem witnessLLower_def : witnessLLower = 9 / 10 := rfl

/-- Uniform upper bound $L_M = 11 / 10$ for `dimlessL`. -/
def witnessLUpper : ℝ := 11 / 10
/-- Defining formula for `StefanJoule.witnessLUpper`. -/
theorem witnessLUpper_def : witnessLUpper = 11 / 10 := rfl

/-- Uniform lower bound $N_m = 4 / 5$ for `dimlessN`. -/
def witnessNLower : ℝ := 4 / 5
/-- Defining formula for `StefanJoule.witnessNLower`. -/
theorem witnessNLower_def : witnessNLower = 4 / 5 := rfl

/-- Uniform upper bound $N_M = 5 / 4$ for `dimlessN`. -/
def witnessNUpper : ℝ := 5 / 4
/-- Defining formula for `StefanJoule.witnessNUpper`. -/
theorem witnessNUpper_def : witnessNUpper = 5 / 4 := rfl

/-- Uniform upper bound $K_M = 5 / 4$ for `dimlessK`. -/
def witnessKUpper : ℝ := 5 / 4
/-- Defining formula for `StefanJoule.witnessKUpper`. -/
theorem witnessKUpper_def : witnessKUpper = 5 / 4 := rfl

/-- Lipschitz constant $\widetilde{L}_1 = 1 / 100000$ for liquid `dimlessL`. -/
def witnessLtilde1 : ℝ := 1 / 100000
/-- Defining formula for `StefanJoule.witnessLtilde1`. -/
theorem witnessLtilde1_def : witnessLtilde1 = 1 / 100000 := rfl

/-- Lipschitz constant $\widetilde{L}_2 = 1 / 100000$ for solid `dimlessL`. -/
def witnessLtilde2 : ℝ := 1 / 100000
/-- Defining formula for `StefanJoule.witnessLtilde2`. -/
theorem witnessLtilde2_def : witnessLtilde2 = 1 / 100000 := rfl

/-- Lipschitz constant $\widetilde{K}_1 = 1 / 100000$ for liquid `dimlessK`. -/
def witnessKtilde1 : ℝ := 1 / 100000
/-- Defining formula for `StefanJoule.witnessKtilde1`. -/
theorem witnessKtilde1_def : witnessKtilde1 = 1 / 100000 := rfl

/-- Lipschitz constant $\widetilde{K}_2 = 1 / 100000$ for solid `dimlessK`. -/
def witnessKtilde2 : ℝ := 1 / 100000
/-- Defining formula for `StefanJoule.witnessKtilde2`. -/
theorem witnessKtilde2_def : witnessKtilde2 = 1 / 100000 := rfl

/-- Lipschitz constant $\widetilde{N}_1 = 1 / 40$ for liquid `dimlessN`. -/
def witnessNtilde1 : ℝ := 1 / 40
/-- Defining formula for `StefanJoule.witnessNtilde1`. -/
theorem witnessNtilde1_def : witnessNtilde1 = 1 / 40 := rfl

/-- Lipschitz constant $\widetilde{N}_2 = 1 / 40000$ for solid `dimlessN`. -/
def witnessNtilde2 : ℝ := 1 / 40000
/-- Defining formula for `StefanJoule.witnessNtilde2`. -/
theorem witnessNtilde2_def : witnessNtilde2 = 1 / 40000 := rfl

/-! ### Non-constancy and dimensionless coefficient bounds -/

/-- `StefanJoule.witnessC1` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessC1 {n : WithTop ℕ∞} : ContDiff ℝ n witnessC1 := by
  rw [funext witnessC1_def]
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id)))

/-- `StefanJoule.witnessC2` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessC2 {n : WithTop ℕ∞} : ContDiff ℝ n witnessC2 := by
  rw [funext witnessC2_def]
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

/-- `StefanJoule.witnessGamma` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessGamma {n : WithTop ℕ∞} : ContDiff ℝ n witnessGamma := by
  rw [funext witnessGamma_def]
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)

/-- `StefanJoule.witnessLam` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessLam {n : WithTop ℕ∞} : ContDiff ℝ n witnessLam := by
  rw [funext witnessLam_def]
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)

/-- `StefanJoule.witnessRho1` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessRho1 {n : WithTop ℕ∞} : ContDiff ℝ n witnessRho1 := by
  rw [funext witnessRho1_def]
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))

/-- `StefanJoule.witnessRho2` is `ContDiff` of every order `n : WithTop ℕ∞`. -/
theorem contDiff_witnessRho2 {n : WithTop ℕ∞} : ContDiff ℝ n witnessRho2 := by
  rw [funext witnessRho2_def]
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))

/-- `StefanJoule.witnessC1` is non-constant: `witnessC1 0 ≠ witnessC1 (Real.pi / 4400)`. -/
theorem witnessC1_zero_ne : witnessC1 0 ≠ witnessC1 (Real.pi / 4400) := by
  rw [witnessC1, witnessC1, mul_zero, Real.sin_zero,
    show (2200 : ℝ) * (Real.pi / 4400) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- `StefanJoule.witnessC2` is non-constant: `witnessC2 0 ≠ witnessC2 (Real.pi / 2)`. -/
theorem witnessC2_zero_ne : witnessC2 0 ≠ witnessC2 (Real.pi / 2) := by
  rw [witnessC2, witnessC2, Real.sin_zero, Real.sin_pi_div_two]
  norm_num

/-- `StefanJoule.witnessGamma` is non-constant: `witnessGamma 0 ≠ witnessGamma (Real.pi / 2)`. -/
theorem witnessGamma_zero_ne : witnessGamma 0 ≠ witnessGamma (Real.pi / 2) := by
  rw [witnessGamma, witnessGamma, Real.cos_zero, Real.cos_pi_div_two]
  norm_num

/-- `StefanJoule.witnessLam` is non-constant: `witnessLam 0 ≠ witnessLam (Real.pi / 2)`. -/
theorem witnessLam_zero_ne : witnessLam 0 ≠ witnessLam (Real.pi / 2) := by
  rw [witnessLam, witnessLam, Real.cos_zero, Real.cos_pi_div_two]
  norm_num

/-- `StefanJoule.witnessRho1` is non-constant: `witnessRho1 0 ≠ witnessRho1 (Real.pi / 2)`. -/
theorem witnessRho1_zero_ne : witnessRho1 0 ≠ witnessRho1 (Real.pi / 2) := by
  rw [witnessRho1, witnessRho1, Real.cos_zero, Real.cos_pi_div_two]
  norm_num

/-- `StefanJoule.witnessRho2` is non-constant: `witnessRho2 0 ≠ witnessRho2 (Real.pi / 2)`. -/
theorem witnessRho2_zero_ne : witnessRho2 0 ≠ witnessRho2 (Real.pi / 2) := by
  rw [witnessRho2, witnessRho2, Real.sin_zero, Real.sin_pi_div_two]
  norm_num

private lemma sin_band (y : ℝ) :
    9 / 10 ≤ 1 + (1 / 10 : ℝ) * Real.sin y ∧ 1 + (1 / 10 : ℝ) * Real.sin y ≤ 11 / 10 :=
  ⟨by linarith [Real.neg_one_le_sin y], by linarith [Real.sin_le_one y]⟩

private lemma cos_band (y : ℝ) :
    9 / 10 ≤ 1 + (1 / 10 : ℝ) * Real.cos y ∧ 1 + (1 / 10 : ℝ) * Real.cos y ≤ 11 / 10 :=
  ⟨by linarith [Real.neg_one_le_cos y], by linarith [Real.cos_le_one y]⟩

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ d₁ d₂ M : ℝ}
    (ha : |a₁ - a₂| ≤ d₁) (hb : |b₁ - b₂| ≤ d₂) (hb₁ : |b₁| ≤ M) (ha₂ : |a₂| ≤ M) :
    |a₁ * b₁ - a₂ * b₂| ≤ M * d₁ + M * d₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a₁ - a₂| * |b₁| ≤ d₁ * M :=
    mul_le_mul ha hb₁ (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |a₂| * |b₁ - b₂| ≤ M * d₂ :=
    mul_le_mul ha₂ hb (abs_nonneg _) ((abs_nonneg _).trans ha₂)
  linarith

private lemma cos_lip_scaled (x y : ℝ) :
    |(1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))) -
        (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (y + 1)))| ≤
      (1 / 100000 : ℝ) * |x - y| := by
  rw [show (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))) -
      (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (y + 1))) =
      (1 / 10 : ℝ) * (Real.cos (1 / 10000 * (x + 1)) -
        Real.cos (1 / 10000 * (y + 1))) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have hc := Real.abs_cos_sub_cos_le (1 / 10000 * (x + 1)) (1 / 10000 * (y + 1))
  rw [show (1 / 10000 : ℝ) * (x + 1) - 1 / 10000 * (y + 1) =
      (1 / 10000 : ℝ) * (x - y) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)] at hc
  linarith

private lemma sin_lip_scaled (c x y : ℝ) (hc : 0 ≤ c) :
    |(1 + (1 / 10 : ℝ) * Real.sin (c * (1 / 10000 * (x + 1)))) -
        (1 + (1 / 10 : ℝ) * Real.sin (c * (1 / 10000 * (y + 1))))| ≤
      (c / 100000 : ℝ) * |x - y| := by
  rw [show (1 + (1 / 10 : ℝ) * Real.sin (c * (1 / 10000 * (x + 1)))) -
      (1 + (1 / 10 : ℝ) * Real.sin (c * (1 / 10000 * (y + 1)))) =
      (1 / 10 : ℝ) * (Real.sin (c * (1 / 10000 * (x + 1))) -
        Real.sin (c * (1 / 10000 * (y + 1)))) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have hs := Real.abs_sin_sub_sin_le
    (c * (1 / 10000 * (x + 1))) (c * (1 / 10000 * (y + 1)))
  rw [show c * (1 / 10000 * (x + 1)) - c * (1 / 10000 * (y + 1)) =
      (c / 10000) * (x - y) by ring,
    abs_mul, abs_of_nonneg (div_nonneg hc (by norm_num))] at hs
  linarith

/-- Uniform bounds `witnessLLower ≤ dimlessL witnessLam witnessThetaM x ≤ witnessLUpper`. -/
theorem dimlessL_witness_bounds (x : ℝ) :
    witnessLLower ≤ dimlessL witnessLam witnessThetaM x ∧
      dimlessL witnessLam witnessThetaM x ≤ witnessLUpper := by
  rw [dimlessL_def, witnessLam, witnessLLower, witnessLUpper]
  exact cos_band (witnessThetaM * (x + 1))

/-- Uniform bounds
`witnessNLower ≤ dimlessN witnessC1 witnessGamma witnessThetaM x ≤ witnessNUpper`. -/
theorem dimlessN_witnessC1_bounds (x : ℝ) :
    witnessNLower ≤ dimlessN witnessC1 witnessGamma witnessThetaM x ∧
      dimlessN witnessC1 witnessGamma witnessThetaM x ≤ witnessNUpper := by
  rw [dimlessN_def, witnessC1, witnessGamma, witnessNLower, witnessNUpper]
  have hs := sin_band (2200 * (witnessThetaM * (x + 1)))
  have hc := cos_band (witnessThetaM * (x + 1))
  exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform bounds
`witnessNLower ≤ dimlessN witnessC2 witnessGamma witnessThetaM x ≤ witnessNUpper`. -/
theorem dimlessN_witnessC2_bounds (x : ℝ) :
    witnessNLower ≤ dimlessN witnessC2 witnessGamma witnessThetaM x ∧
      dimlessN witnessC2 witnessGamma witnessThetaM x ≤ witnessNUpper := by
  rw [dimlessN_def, witnessC2, witnessGamma, witnessNLower, witnessNUpper]
  have hs := sin_band (witnessThetaM * (x + 1))
  have hc := cos_band (witnessThetaM * (x + 1))
  exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform bounds `0 ≤ dimlessK witnessRho1 witnessThetaM x ≤ witnessKUpper`. -/
theorem dimlessK_witnessRho1_bounds (x : ℝ) :
    0 ≤ dimlessK witnessRho1 witnessThetaM x ∧
      dimlessK witnessRho1 witnessThetaM x ≤ witnessKUpper := by
  rw [dimlessK_def, witnessRho1, witnessThetaM, witnessKUpper]
  have h : (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))) /
      (1 / 10000 : ℝ) = 1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1)) := by ring
  rw [h]
  have hc := cos_band (1 / 10000 * (x + 1))
  exact ⟨by linarith, by linarith⟩

/-- Uniform bounds `0 ≤ dimlessK witnessRho2 witnessThetaM x ≤ witnessKUpper`. -/
theorem dimlessK_witnessRho2_bounds (x : ℝ) :
    0 ≤ dimlessK witnessRho2 witnessThetaM x ∧
      dimlessK witnessRho2 witnessThetaM x ≤ witnessKUpper := by
  rw [dimlessK_def, witnessRho2, witnessThetaM, witnessKUpper]
  have h : (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (x + 1))) /
      (1 / 10000 : ℝ) = 1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (x + 1)) := by ring
  rw [h]
  have hs := sin_band (1 / 10000 * (x + 1))
  exact ⟨by linarith, by linarith⟩

/-- Global Lipschitz bound for `dimlessL witnessLam witnessThetaM`. -/
theorem dimlessL_witness_lip (x y : ℝ) :
    |dimlessL witnessLam witnessThetaM x - dimlessL witnessLam witnessThetaM y| ≤
      witnessLtilde1 * |x - y| := by
  simp only [dimlessL_def, witnessLam_def, witnessThetaM_def, witnessLtilde1_def]
  exact cos_lip_scaled x y

/-- Global Lipschitz bound for `dimlessK witnessRho1 witnessThetaM`. -/
theorem dimlessK_witnessRho1_lip (x y : ℝ) :
    |dimlessK witnessRho1 witnessThetaM x - dimlessK witnessRho1 witnessThetaM y| ≤
      witnessKtilde1 * |x - y| := by
  simp only [dimlessK_def, witnessRho1_def, witnessThetaM_def, witnessKtilde1_def]
  rw [show (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))) / (1 / 10000) -
      (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (y + 1))) / (1 / 10000) =
      (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))) -
      (1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (y + 1))) by ring]
  exact cos_lip_scaled x y

/-- Global Lipschitz bound for `dimlessK witnessRho2 witnessThetaM`. -/
theorem dimlessK_witnessRho2_lip (x y : ℝ) :
    |dimlessK witnessRho2 witnessThetaM x - dimlessK witnessRho2 witnessThetaM y| ≤
      witnessKtilde2 * |x - y| := by
  simp only [dimlessK_def, witnessRho2_def, witnessThetaM_def, witnessKtilde2_def]
  rw [show (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (x + 1))) / (1 / 10000) -
      (1 / 10000 : ℝ) * (1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (y + 1))) / (1 / 10000) =
      (1 + (1 / 10 : ℝ) * Real.sin (1 * (1 / 10000 * (x + 1)))) -
      (1 + (1 / 10 : ℝ) * Real.sin (1 * (1 / 10000 * (y + 1)))) by simp only [one_mul]; ring]
  simpa using sin_lip_scaled 1 x y zero_le_one

/-- Global Lipschitz bound for `dimlessN witnessC1 witnessGamma witnessThetaM`. -/
theorem dimlessN_witnessC1_lip (x y : ℝ) :
    |dimlessN witnessC1 witnessGamma witnessThetaM x -
        dimlessN witnessC1 witnessGamma witnessThetaM y| ≤
      witnessNtilde1 * |x - y| := by
  simp only [dimlessN_def, witnessC1_def, witnessGamma_def, witnessThetaM_def, witnessNtilde1_def]
  have ha := sin_lip_scaled 2200 x y (by norm_num)
  have hb := cos_lip_scaled x y
  have hcx := cos_band (1 / 10000 * (x + 1))
  have hsy := sin_band (2200 * (1 / 10000 * (y + 1)))
  have hM1 : |1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))| ≤ 11 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM2 : |1 + (1 / 10 : ℝ) * Real.sin (2200 * (1 / 10000 * (y + 1)))| ≤ 11 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul := abs_mul_sub_mul_le ha hb hM1 hM2
  linarith [abs_nonneg (x - y)]

/-- Global Lipschitz bound for `dimlessN witnessC2 witnessGamma witnessThetaM`. -/
theorem dimlessN_witnessC2_lip (x y : ℝ) :
    |dimlessN witnessC2 witnessGamma witnessThetaM x -
        dimlessN witnessC2 witnessGamma witnessThetaM y| ≤
      witnessNtilde2 * |x - y| := by
  simp only [dimlessN_def, witnessC2_def, witnessGamma_def, witnessThetaM_def, witnessNtilde2_def]
  have ha : |(1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (x + 1))) -
      (1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (y + 1)))| ≤
      (1 / 100000 : ℝ) * |x - y| := by
    simpa only [one_mul] using sin_lip_scaled 1 x y zero_le_one
  have hb := cos_lip_scaled x y
  have hcx := cos_band (1 / 10000 * (x + 1))
  have hsy := sin_band (1 / 10000 * (y + 1))
  have hM1 : |1 + (1 / 10 : ℝ) * Real.cos (1 / 10000 * (x + 1))| ≤ 11 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM2 : |1 + (1 / 10 : ℝ) * Real.sin (1 / 10000 * (y + 1))| ≤ 11 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul := abs_mul_sub_mul_le ha hb hM1 hM2
  linarith [abs_nonneg (x - y)]

/-! ### Derived vapor-zone and dimensionless parameter identities -/

/-- Exact evaluation `vaporA = 3 / 4` on the physical witness. -/
theorem vaporA_witness : vaporA witnessA witnessLb witnessGammaB witnessP = 3 / 4 := by
  rw [vaporA_def, witnessA, witnessLb, witnessGammaB, witnessP]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  norm_num

/-- Exact evaluation `vaporB = 1 / 8` on the physical witness. -/
theorem vaporB_witness :
    vaporB witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB = 1 / 8 := by
  rw [vaporB_def, witnessA, witnessThetaB, witnessThetaIon, witnessLamB, witnessLb, witnessGammaB]
  norm_num

/-- Exact evaluation `criticalPower = √(2 * π)` on the physical witness. -/
theorem criticalPower_witness :
    criticalPower witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB =
      √(2 * Real.pi) := by
  rw [criticalPower_def, witnessA, witnessThetaB, witnessThetaIon, witnessLamB, witnessLb,
    witnessGammaB]
  rw [show (1 / 4 : ℝ) * 20 * 20 * (2 - 1) = (10 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- The witness arc power exceeds the critical threshold: `criticalPower ≤ witnessP`. -/
theorem criticalPower_le_witnessP :
    criticalPower witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB ≤
      witnessP := by
  rw [criticalPower_witness, witnessP, Real.sqrt_mul (by norm_num)]
  have hsqrt2 : √(2 : ℝ) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)

/-- Exact evaluation `alpha0 = 1 / 2` on the physical witness. -/
theorem alpha0_witness :
    alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP =
      1 / 2 := by
  rw [alpha0_eq_vaporAB (by rw [witnessA]; norm_num) (by rw [witnessLb]; norm_num)
      (by rw [witnessGammaB]; norm_num),
    vaporA_witness, vaporB_witness]
  rw [show (3 / 4 : ℝ) ^ 2 - 4 * (1 / 8) = (1 / 4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact evaluation `stefanM = 1000` on the physical witness. -/
theorem stefanM_witness : stefanM witnessA witnessThetaM witnessLm witnessGammaM = 1000 := by
  rw [stefanM_def, witnessA, witnessThetaM, witnessLm, witnessGammaM]
  norm_num

/-- Quantitative enclosure `11250 ≤ pStar ≤ 15000` on the physical witness. -/
theorem pStar_witness_bounds :
    11250 ≤ pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
        witnessGammaB witnessP ∧
      pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
        witnessGammaB witnessP ≤ 15000 := by
  rw [pStar_def, pStarOf_def, alpha0_witness, witnessThetaM, witnessP]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have heq : (3 / 2 : ℝ) * √Real.pi * Real.exp (-(1 / 2 : ℝ) ^ 2) / (√Real.pi * (1 / 10000)) =
      15000 * Real.exp (-1 / 4) := by
    field_simp [hpi]
    ring_nf
  rw [heq]
  have hexp_lo : 3 / 4 ≤ Real.exp (-1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have hexp_hi : Real.exp (-1 / 4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-! ### Contraction threshold bounds and free-boundary verification -/

private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
  rw [mul_inv_cancel₀ hexp_pos.ne'] at h2
  linarith

private lemma mul_le_mul_of_le_of_nonneg {x X y Y : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ X) (hy : y ≤ Y) (hY0 : 0 ≤ Y) : x * y ≤ X * Y :=
  (mul_le_mul_of_nonneg_left hy hx0).trans (mul_le_mul_of_nonneg_right hx hY0)

private lemma inv_pi_sq_lt_inv_nine : 1 / Real.pi ^ 2 < 1 / 9 :=
  div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith [Real.pi_gt_three])

private lemma twenty_five_div_pi_sq_lt : 25 / Real.pi ^ 2 < 25 / 9 := by
  simpa [div_eq_mul_inv] using
    mul_lt_mul_of_pos_left inv_pi_sq_lt_inv_nine (by norm_num : (0 : ℝ) < 25)

private lemma sqrt_nUpper_div_lLower_le :
    √(witnessNUpper / witnessLLower) ≤ 5 / 4 := by
  rw [witnessNUpper, witnessLLower]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma sqrt_nLower_div_lUpper_le_one :
    √(witnessNLower / witnessLUpper) ≤ 1 := by
  rw [witnessNLower, witnessLUpper]
  exact Real.sqrt_le_one.mpr (by norm_num)

private lemma witnessK_prefactor_eq :
    witnessK ^ 2 / (16 * witnessA ^ 2 * Real.pi ^ 2) = 25 / Real.pi ^ 2 := by
  rw [witnessK, witnessA]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- At `z = 2`, the liquid contraction modulus is strictly less than `1`. -/
theorem epsilon1Rep_witness_two_lt_one :
    epsilon1Rep witnessA witnessK
      (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
        witnessGammaB witnessP)
      witnessNUpper witnessLLower witnessKUpper witnessNtilde1 witnessLtilde1 witnessKtilde1
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
      2 < 1 := by
  have hP := pStar_witness_bounds
  rw [alpha0_witness, epsilon1Rep_def]
  have hchi_eq : tildeChi1 witnessA witnessNUpper witnessLLower witnessNtilde1 witnessLtilde1
      (1 / 2) 2 = 437 / 4147200 := by
    rw [tildeChi1_def, witnessA, witnessNUpper, witnessLLower, witnessNtilde1, witnessLtilde1]
    norm_num
  have hchi_term :
      2 * (1 / 2 : ℝ) ^ 2 *
          pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP *
          tildeChi1 witnessA witnessNUpper witnessLLower witnessNtilde1 witnessLtilde1 (1 / 2) 2 ≤
        10925 / 13824 := by
    rw [hchi_eq]; linarith [hP.2]
  set E := Real.exp (witnessA ^ 2 * (witnessNUpper / witnessLLower) * (2 ^ 2 - (1 / 2) ^ 2))
  have hexp_le : E ≤ 2 :=
    exp_le_two_of_le_half (by rw [witnessA, witnessNUpper, witnessLLower]; norm_num)
  have hexp_pos : 0 < E := Real.exp_pos _
  have hlog1 : Real.log ((1 / 2 : ℝ) / 2) + 2 / (1 / 2) + (1 / 2) / 2 -
      (1 / 2) ^ 2 / (2 * 2 ^ 2) - 3 / 2 ≤ 87 / 32 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2) / 2)]
  have hlog3 : Real.log (2 / (1 / 2 : ℝ)) - (1 / 2) ^ 2 / (2 * 2 ^ 2) - 3 / 2 +
      2 * (1 / 2) / 2 ≤ 63 / 32 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / (1 / 2 : ℝ))]
  have hphi_le :
      tildePhi1Rep witnessA witnessK witnessNUpper witnessLLower witnessKUpper
        witnessNtilde1 witnessLtilde1 witnessKtilde1 (1 / 2) 2 ≤ 3 / 100 := by
    rw [tildePhi1Rep_def]
    have hpi := twenty_five_div_pi_sq_lt
    set C1 := (witnessK ^ 2 / (16 * witnessA ^ 2 * Real.pi ^ 2)) *
      (witnessKUpper / witnessLLower) * witnessA ^ 2 *
      (witnessNtilde1 / witnessLLower + witnessNUpper * witnessLtilde1 / witnessLLower ^ 2)
    set C2 := (witnessK ^ 2 / (16 * witnessA ^ 2 * Real.pi ^ 2)) *
      (witnessKUpper * witnessLtilde1 / witnessLLower ^ 2 + witnessKtilde1 / witnessLLower)
    have hC1_nn : 0 ≤ C1 := by
      dsimp only [C1]
      rw [witnessK, witnessA, witnessKUpper, witnessLLower, witnessNtilde1, witnessNUpper,
        witnessLtilde1]; positivity
    have hC1_le : C1 ≤ 1 / 3000 := by
      dsimp only [C1]
      rw [witnessK_prefactor_eq, witnessKUpper, witnessLLower, witnessA, witnessNtilde1,
        witnessNUpper, witnessLtilde1]; nlinarith [hpi]
    have hC2_nn : 0 ≤ C2 := by
      dsimp only [C2]; rw [witnessK, witnessA, witnessKUpper, witnessLtilde1, witnessLLower,
        witnessKtilde1]; positivity
    have hC2_le : C2 ≤ 1 / 10000 := by
      dsimp only [C2]; rw [witnessK_prefactor_eq, witnessKUpper, witnessLtilde1, witnessLLower,
        witnessKtilde1]; nlinarith [hpi]
    have hCE : C1 * E ≤ 1 / 1500 :=
      (mul_le_mul_of_le_of_nonneg hC1_nn hC1_le hexp_le (by norm_num)).trans (by norm_num)
    have hCE2 : C1 * E ^ 2 ≤ 1 / 750 :=
      (mul_le_mul_of_le_of_nonneg hC1_nn hC1_le (show E ^ 2 ≤ 4 by nlinarith [hexp_pos])
        (by norm_num)).trans (by norm_num)
    have ht1 : C1 * E * (Real.log ((1 / 2 : ℝ) / 2) + 2 / (1 / 2) + (1 / 2) / 2 -
        (1 / 2) ^ 2 / (2 * 2 ^ 2) - 3 / 2) ≤ 1 / 100 :=
      (mul_le_mul_of_le_of_nonneg (mul_nonneg hC1_nn hexp_pos.le) hCE hlog1
        (by norm_num)).trans (by norm_num)
    have ht2 : C2 * E * (1 / (2 * (1 / 2 : ℝ) ^ 2) + 1 / (2 * 2 ^ 2) -
        1 / ((1 / 2) * 2)) ≤ 1 / 100 := by
      have hC2E := mul_le_mul_of_le_of_nonneg hC2_nn hC2_le hexp_le (by norm_num)
      nlinarith
    have ht3 : C1 * E ^ 2 * (Real.log (2 / (1 / 2 : ℝ)) - (1 / 2) ^ 2 / (2 * 2 ^ 2) - 3 / 2 +
        2 * (1 / 2) / 2) ≤ 1 / 100 :=
      (mul_le_mul_of_le_of_nonneg (mul_nonneg hC1_nn (sq_nonneg E)) hCE2 hlog3
        (by norm_num)).trans (by norm_num)
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans (by norm_num)
  linarith

/-- At `z = 4`, the liquid contraction modulus strictly exceeds `1`. -/
theorem one_lt_epsilon1Rep_witness_four :
    1 < epsilon1Rep witnessA witnessK
      (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
        witnessGammaB witnessP)
      witnessNUpper witnessLLower witnessKUpper witnessNtilde1 witnessLtilde1 witnessKtilde1
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
      4 := by
  have hP := pStar_witness_bounds
  rw [alpha0_witness, epsilon1Rep_def]
  have hphi_nn : 0 ≤ tildePhi1Rep witnessA witnessK witnessNUpper witnessLLower witnessKUpper
      witnessNtilde1 witnessLtilde1 witnessKtilde1 (1 / 2) 4 :=
    tildePhi1Rep_nonneg (by rw [witnessLLower]; norm_num) (by rw [witnessNUpper]; norm_num)
      (by rw [witnessKUpper]; norm_num) (by rw [witnessNtilde1]; norm_num)
      (by rw [witnessLtilde1]; norm_num) (by rw [witnessKtilde1]; norm_num)
      (by norm_num) (by norm_num)
  have hchi_eq : tildeChi1 witnessA witnessNUpper witnessLLower witnessNtilde1 witnessLtilde1
      (1 / 2) 4 = 96313 / 373248000 := by
    rw [tildeChi1_def, witnessA, witnessNUpper, witnessLLower, witnessNtilde1, witnessLtilde1]
    norm_num
  have hchi_gt :
      1 < 2 * (1 / 2 : ℝ) ^ 2 *
        pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP *
        tildeChi1 witnessA witnessNUpper witnessLLower witnessNtilde1 witnessLtilde1 (1 / 2) 4 := by
    rw [hchi_eq]; linarith [hP.1]
  linarith

/-- The liquid contraction threshold lies strictly between `2` and `4`. -/
theorem xiBar1Rep_witness_bounds :
    2 < xiBar1Rep witnessA witnessK
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessNUpper witnessLLower witnessKUpper witnessNtilde1 witnessLtilde1 witnessKtilde1
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) ∧
      xiBar1Rep witnessA witnessK
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessNUpper witnessLLower witnessKUpper witnessNtilde1 witnessLtilde1 witnessKtilde1
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) < 4 := by
  have hcrit : 0 < criticalPower witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb
      witnessGammaB := by rw [criticalPower_witness]; positivity [Real.pi_pos]
  have hPstar : 0 < pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB
      witnessLb witnessGammaB witnessP :=
    pStar_pos (hcrit.trans_le criticalPower_le_witnessP) (by rw [witnessThetaM]; norm_num)
  have ha : 0 < witnessA := by rw [witnessA]; norm_num
  have hLm : 0 < witnessLLower := by rw [witnessLLower]; norm_num
  have hNM : 0 < witnessNUpper := by rw [witnessNUpper]; norm_num
  have hKM : 0 ≤ witnessKUpper := by rw [witnessKUpper]; norm_num
  have hNt1 : 0 ≤ witnessNtilde1 := by rw [witnessNtilde1]; norm_num
  have hLt1 : 0 < witnessLtilde1 := by rw [witnessLtilde1]; norm_num
  have hKt1 : 0 ≤ witnessKtilde1 := by rw [witnessKtilde1]; norm_num
  have hα₀ : 0 < alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb
      witnessGammaB witnessP := by rw [alpha0_witness]; norm_num
  have hgt := xiBar1Rep_gt (k := witnessK) ha hPstar hLm hNM hKM hNt1 hLt1 hKt1 hα₀
  have h1 := epsilon1Rep_xiBar1Rep (k := witnessK) ha hPstar hLm hNM hKM hNt1 hLt1 hKt1 hα₀
  have hmono := strictMonoOn_epsilon1Rep (a := witnessA) (k := witnessK)
    hPstar hLm hNM.le hKM hNt1 hLt1 hKt1 hα₀
  have h2_mem : (2 : ℝ) ∈ Set.Ici (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB
      witnessLb witnessGammaB witnessP) := by rw [alpha0_witness]; norm_num
  have h4_mem : (4 : ℝ) ∈ Set.Ici (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB
      witnessLb witnessGammaB witnessP) := by rw [alpha0_witness]; norm_num
  refine ⟨(hmono.lt_iff_lt h2_mem hgt.le).mp (epsilon1Rep_witness_two_lt_one.trans_eq h1.symm),
    (hmono.lt_iff_lt hgt.le h4_mem).mp (h1.symm ▸ one_lt_epsilon1Rep_witness_four)⟩

/-- At `z = 2`, the solid contraction modulus is strictly less than `1`. -/
theorem epsilon2Rep_witness_two_lt_one :
    epsilon2Rep witnessA witnessK witnessKUpper witnessLUpper witnessLLower
      witnessNUpper witnessNLower witnessNtilde2 witnessLtilde2 witnessKtilde2
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
      2 < 1 := by
  rw [alpha0_witness, epsilon2Rep_def]
  have hpi := twenty_five_div_pi_sq_lt
  set cphi := witnessKUpper * witnessLtilde2 / witnessLLower ^ 2 +
    witnessKUpper * witnessLUpper *
      (witnessLUpper * witnessNtilde2 + witnessNUpper * witnessLtilde2) /
      (witnessNLower * witnessLLower ^ 3) +
    witnessKtilde2 / witnessLLower
  have hcphi_nn : 0 ≤ cphi := by
    dsimp only [cphi]; rw [witnessKUpper, witnessLtilde2, witnessLLower, witnessLUpper,
      witnessNtilde2, witnessNUpper, witnessNLower, witnessKtilde2]; positivity
  have hcphi_le : cphi ≤ 1 / 1000 := by
    dsimp only [cphi]; rw [witnessKUpper, witnessLtilde2, witnessLLower, witnessLUpper,
      witnessNtilde2, witnessNUpper, witnessNLower, witnessKtilde2]; norm_num
  have hphi2_le : 2 * tildePhi2Rep witnessA witnessK witnessKUpper witnessLUpper witnessLLower
      witnessNUpper witnessNLower witnessNtilde2 witnessLtilde2 witnessKtilde2 (1 / 2) ≤
      1 / 50 := by
    rw [tildePhi2Rep_def, witnessK_prefactor_eq]
    have hmul : 2 * ((25 / Real.pi ^ 2) * cphi / (2 * (1 / 2 : ℝ) ^ 2)) ≤
        2 * ((25 / 9 : ℝ) * (1 / 1000 : ℝ) / (2 * (1 / 2 : ℝ) ^ 2)) := by gcongr
    exact hmul.trans (by norm_num)
  set g1 := gaussianRatio (witnessA * 2 * √(witnessNLower / witnessLUpper))
  set g2 := gaussianRatio (witnessA * 2 * √(witnessNUpper / witnessLLower))
  have hg1_arg_nn : 0 ≤ witnessA * 2 * √(witnessNLower / witnessLUpper) := by
    rw [witnessA, witnessNLower, witnessLUpper]; positivity
  have hg1_arg_le : witnessA * 2 * √(witnessNLower / witnessLUpper) ≤ 1 / 10 := by
    have h1 := sqrt_nLower_div_lUpper_le_one; rw [witnessA]; nlinarith
  have hg1_le : g1 ≤ 1 / 5 := (gaussianRatio_le_two_mul hg1_arg_nn).trans (by linarith)
  have hg2_arg_nn : 0 ≤ witnessA * 2 * √(witnessNUpper / witnessLLower) := by
    rw [witnessA, witnessNUpper, witnessLLower]; positivity
  have hg2_arg_le : witnessA * 2 * √(witnessNUpper / witnessLLower) ≤ 1 / 8 := by
    have h1 := sqrt_nUpper_div_lLower_le; rw [witnessA]; nlinarith
  have hg2_le : g2 ≤ 1 / 4 := (gaussianRatio_le_two_mul hg2_arg_nn).trans (by linarith)
  set num := 2 * witnessLUpper *
    (g1 * (witnessLUpper ^ 2 / (2 * witnessLLower ^ 2 * witnessNLower)) *
        (witnessLUpper * witnessNtilde2 + witnessNUpper * witnessLtilde2) +
      witnessLtilde2)
  set den := witnessLLower ^ 2 * (1 - g2)
  set fac := 1 + witnessK ^ 2 * witnessKUpper /
    (16 * witnessA ^ 2 * Real.pi ^ 2 * witnessLLower) * (1 / (1 / 2 : ℝ) ^ 2)
  have hnum_eq : num = (11 / 5 : ℝ) * (g1 * (121 / 3240000) + 1 / 100000) := by
    dsimp only [num]; rw [witnessLUpper, witnessLLower, witnessNLower, witnessNtilde2,
      witnessNUpper, witnessLtilde2]; ring
  have hnum_nn : 0 ≤ num := by
    have hg1_nn : 0 ≤ g1 := gaussianRatio_nonneg hg1_arg_nn; rw [hnum_eq]; positivity
  have hnum_le : num ≤ 1 / 20000 := by rw [hnum_eq]; nlinarith [hg1_le]
  have hden_ge : 1 / 2 ≤ den := by
    have hden_eq : den = (81 / 100 : ℝ) * (1 - g2) := by
      dsimp only [den]; rw [witnessLLower]; norm_num
    rw [hden_eq]; linarith [hg2_le]
  have hdiv_le : num / den ≤ 1 / 10000 :=
    (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans (by norm_num)
  have hfac_le : fac ≤ 17 := by
    have hfac_eq : fac = 1 + (25 / Real.pi ^ 2) * (witnessKUpper / witnessLLower * 4) := by
      dsimp only [fac]; rw [witnessK, witnessA]; field_simp [Real.pi_ne_zero]; ring
    rw [hfac_eq, witnessKUpper, witnessLLower]; nlinarith [hpi]
  have hterm2_le : num / den * fac ≤ 17 / 10000 :=
    (mul_le_mul_of_le_of_nonneg (div_nonneg hnum_nn (by linarith)) hdiv_le hfac_le
      (by norm_num)).trans (by norm_num)
  linarith

private lemma strictMonoOn_epsilon2Rep_witness :
    StrictMonoOn
      (epsilon2Rep witnessA witnessK witnessKUpper witnessLUpper witnessLLower
        witnessNUpper witnessNLower witnessNtilde2 witnessLtilde2 witnessKtilde2
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP))
      (Set.Ici (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
        witnessP)) :=
  strictMonoOn_epsilon2Rep
    (by rw [witnessA]; norm_num) (by rw [alpha0_witness]; norm_num)
    (by rw [witnessKUpper]; norm_num) (by rw [witnessLUpper]; norm_num)
    (by rw [witnessLLower]; norm_num) (by rw [witnessNUpper]; norm_num)
    (by rw [witnessNLower]; norm_num) (by rw [witnessLtilde2]; norm_num)
    (by rw [witnessLUpper, witnessNtilde2, witnessNUpper, witnessLtilde2]; norm_num)

/-- At `z = α₀ = 1 / 2`, the solid contraction modulus is strictly less than `1`. -/
theorem epsilon2Rep_witness_alpha0_lt_one :
    epsilon2Rep witnessA witnessK witnessKUpper witnessLUpper witnessLLower
      witnessNUpper witnessNLower witnessNtilde2 witnessLtilde2 witnessKtilde2
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP) <
      1 := by
  have hlt : alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
      witnessP < 2 := by rw [alpha0_witness]; norm_num
  have hmono := strictMonoOn_epsilon2Rep_witness
    Set.self_mem_Ici (by rw [alpha0_witness]; norm_num : (2 : ℝ) ∈ Set.Ici _) hlt
  exact hmono.trans epsilon2Rep_witness_two_lt_one

/-- The solid contraction threshold strictly exceeds `2`. -/
theorem two_lt_xiBar2Rep_witness :
    2 < xiBar2Rep witnessA witnessK witnessKUpper witnessLUpper witnessLLower
      witnessNUpper witnessNLower witnessNtilde2 witnessLtilde2 witnessKtilde2
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
        witnessP) := by
  have hgt := xiBar2Rep_gt (k := witnessK) (Ktilde₂ := witnessKtilde2)
    (by rw [witnessA]; norm_num) (by rw [alpha0_witness]; norm_num)
    (by rw [witnessKUpper]; norm_num) (by rw [witnessLUpper]; norm_num)
    (by rw [witnessLLower]; norm_num) (by rw [witnessNUpper]; norm_num)
    (by rw [witnessNLower]; norm_num) (by rw [witnessLtilde2]; norm_num)
    (by rw [witnessLUpper, witnessNtilde2, witnessNUpper, witnessLtilde2]; norm_num)
    epsilon2Rep_witness_alpha0_lt_one
  have h1 := epsilon2Rep_xiBar2Rep (k := witnessK) (Ktilde₂ := witnessKtilde2)
    (by rw [witnessA]; norm_num) (by rw [alpha0_witness]; norm_num)
    (by rw [witnessKUpper]; norm_num) (by rw [witnessLUpper]; norm_num)
    (by rw [witnessLLower]; norm_num) (by rw [witnessNUpper]; norm_num)
    (by rw [witnessNLower]; norm_num) (by rw [witnessLtilde2]; norm_num)
    (by rw [witnessLUpper, witnessNtilde2, witnessNUpper, witnessLtilde2]; norm_num)
    epsilon2Rep_witness_alpha0_lt_one
  have h2_mem : (2 : ℝ) ∈ Set.Ici (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB
      witnessLb witnessGammaB witnessP) := by rw [alpha0_witness]; norm_num
  exact (strictMonoOn_epsilon2Rep_witness.lt_iff_lt h2_mem hgt.le).mp
    (epsilon2Rep_witness_two_lt_one.trans_eq h1.symm)

/-- The joint contraction endpoint `StefanJoule.xiHatRep` satisfies `2 < xiHatRep < 4`. -/
theorem xiHatRep_witness_bounds :
    2 < xiHatRep witnessA witnessK
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
        witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) ∧
      xiHatRep witnessA witnessK
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
        witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) < 4 := by
  rw [xiHatRep_def]
  exact ⟨lt_min xiBar1Rep_witness_bounds.1 two_lt_xiBar2Rep_witness,
    (min_le_left _ _).trans_lt xiBar1Rep_witness_bounds.2⟩

/-- Upper free-boundary envelope condition at `ξ = xiHatRep` for the physical witness. -/
theorem upperBoundZ1Rep_witness_le :
    upperBoundZ1Rep witnessA witnessK
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessKUpper witnessLUpper witnessLLower witnessNUpper
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
        (xiHatRep witnessA witnessK
          (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP)
          witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
          witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
          (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
            witnessP))
        (xiHatRep witnessA witnessK
          (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP)
          witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
          witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
          (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
            witnessP)) ≤
      stefanM witnessA witnessThetaM witnessLm witnessGammaM *
        (xiHatRep witnessA witnessK
          (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP)
          witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
          witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
          (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
            witnessP)) ^ 3 := by
  have hP := pStar_witness_bounds
  have hxi := xiHatRep_witness_bounds
  set xiHat := xiHatRep witnessA witnessK
    (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
      witnessGammaB witnessP)
    witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
    witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
    (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
  have harg_nn : 0 ≤ witnessA * xiHat * √(witnessNUpper / witnessLLower) := by
    have hxi_pos : 0 < xiHat := by linarith [hxi.1]
    rw [witnessA, witnessNUpper, witnessLLower]; positivity
  have harg_le : witnessA * xiHat * √(witnessNUpper / witnessLLower) ≤ 1 / 4 := by
    have hs := sqrt_nUpper_div_lLower_le; rw [witnessA]; nlinarith [hxi.2]
  set g := gaussianRatio (witnessA * xiHat * √(witnessNUpper / witnessLLower))
  have hg_le : g ≤ 1 / 2 := (gaussianRatio_le_two_mul harg_nn).trans (by linarith)
  have hden_ge : 9 / 10 ≤ witnessLLower * xiHat * (1 - g) := by
    have hLm : witnessLLower = 9 / 10 := witnessLLower_def; rw [hLm]; nlinarith [hxi.1, hg_le]
  have hfrac_le : witnessLUpper / (witnessLLower * xiHat * (1 - g)) ≤ 11 / 9 := by
    rw [witnessLUpper]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge).trans (by norm_num)
  have hcoeff_nn : 0 ≤ witnessK ^ 2 * witnessKUpper / (16 * witnessA ^ 2 * Real.pi ^ 2) := by
    rw [witnessK, witnessKUpper, witnessA]; positivity [Real.pi_pos]
  have hcoeff_le :
      witnessK ^ 2 * witnessKUpper / (16 * witnessA ^ 2 * Real.pi ^ 2) ≤ 125 / 36 := by
    have heq : witnessK ^ 2 * witnessKUpper / (16 * witnessA ^ 2 * Real.pi ^ 2) =
        (25 / Real.pi ^ 2) * (5 / 4) := by
      rw [witnessK, witnessKUpper, witnessA]; field_simp [Real.pi_ne_zero]; norm_num
    rw [heq]; nlinarith [twenty_five_div_pi_sq_lt]
  have hZ1_le : upperBoundZ1Rep witnessA witnessK
      (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
        witnessGammaB witnessP)
      witnessKUpper witnessLUpper witnessLLower witnessNUpper
      (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB witnessP)
      xiHat xiHat ≤ 3800 := by
    rw [upperBoundZ1Rep_def, alpha0_witness]
    have h1 : (1 / 2 : ℝ) ^ 2 *
        pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP ≤ 3750 := by linarith [hP.2]
    have h2 : witnessK ^ 2 * witnessKUpper / (16 * witnessA ^ 2 * Real.pi ^ 2) *
        (1 / (1 / 2 : ℝ) + witnessLUpper / (witnessLLower * xiHat * (1 - g))) ≤
        (125 / 36) * (2 + 11 / 9) :=
      mul_le_mul_of_le_of_nonneg hcoeff_nn hcoeff_le (by linarith [hfrac_le]) (by norm_num)
    linarith
  have hM_ge : 8000 ≤ stefanM witnessA witnessThetaM witnessLm witnessGammaM * xiHat ^ 3 := by
    rw [stefanM_witness]
    have hcube : (2 : ℝ) ^ 3 ≤ xiHat ^ 3 := pow_le_pow_left₀ (by norm_num) hxi.1.le 3
    linarith
  linarith

/-- Lower free-boundary envelope condition at `ξ = α₀ = 1 / 2` for the physical witness. -/
theorem lowerBoundZ2Rep_witness_gt :
    stefanM witnessA witnessThetaM witnessLm witnessGammaM *
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) ^ 3 <
      lowerBoundZ2Rep witnessA
        (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
          witnessGammaB witnessP)
        witnessLUpper witnessLLower witnessNUpper
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP)
        (alpha0 witnessA witnessThetaB witnessThetaIon witnessLamB witnessLb witnessGammaB
          witnessP) := by
  have hP := pStar_witness_bounds
  rw [stefanM_witness, alpha0_witness, lowerBoundZ2Rep_self]
  have harg_nn : 0 ≤ witnessA * (1 / 2) * √(witnessNUpper / witnessLLower) := by
    rw [witnessA, witnessNUpper, witnessLLower]
    positivity
  have harg_le : witnessA * (1 / 2) * √(witnessNUpper / witnessLLower) ≤ 1 / 4 := by
    have hs := sqrt_nUpper_div_lLower_le
    rw [witnessA]
    nlinarith
  have hg_le : gaussianRatio (witnessA * (1 / 2) * √(witnessNUpper / witnessLLower)) ≤ 1 / 2 :=
    (gaussianRatio_le_two_mul harg_nn).trans (by linarith)
  have hden_ge :
      1 / 2 ≤ 1 - gaussianRatio (witnessA * (1 / 2) * √(witnessNUpper / witnessLLower)) := by
    linarith
  have hquot_le : witnessLUpper * (1 / 2) /
      (1 - gaussianRatio (witnessA * (1 / 2) * √(witnessNUpper / witnessLLower))) ≤ 11 / 10 := by
    rw [witnessLUpper]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge).trans (by norm_num)
  linarith [hP.1]

/-! ### Main intended-domain non-vacuity theorem -/

/-- Joint intended-domain satisfiability of all hypotheses of `StefanJoule.exists_stefanPDESolution`
on the concrete non-degenerate physical witness with `k = 1` and non-constant trigonometric
coefficients. -/
theorem exists_stefanPDESolution_physicalWitness :
    ∃ ξstar ∈ Set.Ioo (1 / 2 : ℝ)
        (xiHatRep witnessA witnessK
          (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP)
          witnessKUpper witnessLUpper witnessLLower witnessNUpper witnessNLower
          witnessNtilde1 witnessLtilde1 witnessKtilde1 witnessNtilde2 witnessLtilde2 witnessKtilde2
          (1 / 2)),
      ∃ u₁ u₂ : ℝ → ℝ,
        IsIntegralSystemSolution witnessA witnessK
          (pStar witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB witnessLb
            witnessGammaB witnessP)
          (stefanM witnessA witnessThetaM witnessLm witnessGammaM)
          (dimlessN witnessC1 witnessGamma witnessThetaM)
          (dimlessN witnessC2 witnessGamma witnessThetaM)
          (dimlessL witnessLam witnessThetaM) (dimlessL witnessLam witnessThetaM)
          (dimlessK witnessRho1 witnessThetaM) (dimlessK witnessRho2 witnessThetaM)
          (1 / 2) ξstar u₁ u₂ ∧
        IsStefanPDESolution witnessA witnessThetaM witnessThetaB witnessThetaIon witnessLamB
          witnessLb witnessGammaB witnessP witnessK witnessLm witnessGammaM
          witnessC1 witnessC2 witnessGamma witnessGamma witnessLam witnessLam
          witnessRho1 witnessRho2
          (fun r t ↦ witnessThetaM * u₁ (r / (2 * witnessA * √t)) + witnessThetaM)
          (fun r t ↦ witnessThetaM * u₂ (r / (2 * witnessA * √t)) + witnessThetaM)
          (boilingBoundary witnessA (1 / 2)) (boilingBoundary witnessA ξstar) := by
  rw [← alpha0_witness]
  exact exists_stefanPDESolution
    (by rw [witnessA]; norm_num)
    (by rw [witnessThetaM]; norm_num)
    (by rw [witnessLb]; norm_num)
    (by rw [witnessGammaB]; norm_num)
    (by rw [witnessLamB]; norm_num)
    (by rw [witnessThetaB, witnessThetaIon]; norm_num)
    criticalPower_le_witnessP
    (by rw [witnessLLower]; norm_num)
    (by rw [witnessNLower]; norm_num)
    (by rw [witnessLtilde1]; norm_num)
    (by rw [witnessLUpper, witnessNtilde2, witnessNUpper, witnessLtilde2]; norm_num)
    (fun x ↦ (dimlessL_witness_bounds x).1)
    (fun x ↦ ⟨(by rw [witnessNLower]; norm_num : (0 : ℝ) ≤ witnessNLower).trans
      (dimlessN_witnessC1_bounds x).1, (dimlessN_witnessC1_bounds x).2⟩)
    dimlessK_witnessRho1_bounds
    dimlessL_witness_bounds
    dimlessN_witnessC2_bounds
    dimlessK_witnessRho2_bounds
    dimlessN_witnessC1_lip
    dimlessL_witness_lip
    dimlessK_witnessRho1_lip
    dimlessN_witnessC2_lip
    dimlessL_witness_lip
    dimlessK_witnessRho2_lip
    epsilon2Rep_witness_alpha0_lt_one
    upperBoundZ1Rep_witness_le
    lowerBoundZ2Rep_witness_gt

end StefanJoule
end Papers.arxiv_2311_03165

end
