module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v2), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.StatisticalBti
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import TauCeti.Analysis.Matrix.Realify
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Quantile.Map

/-!
# Simulation Setup, Chi-Squared CSI Calibration, and Benchmark Schemes

Formalization of Section 5 (`\label{NumericalResults}`: 2D deployment geometry, distance-dependent
path loss, ULA Rician fading channels, chi-squared CSI error radius calibration, fair bounded-to-
statistical calibration bridge, passive/hybrid/non-robust benchmark schemes, and parameter
monotonicity) from Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai Hoang, and Ying-Chang Liang,
*Robust Secure Transmission for Active RIS Enabled Symbiotic Radio Multicast Communications*,
`arXiv:2304.02398v2` (`FINAL_VERSION.tex`), formalized under standard Lean axioms.

## Main declarations

- **Deployment geometry and Rician channel model**: `ptPos`, `suPos`, `risPos`, `euclideanDist2D`,
  `puInDisk`, `eveInDisk`, `exists_nodePositions_paper_defaults`, `pathLoss`, `ulaResponse`,
  `ulaResponse_l2NormSq`, `ricianLoSMatrix`, `ricianChannel`, `ricianChannel_weights_sq_sum`.
- **Chi-squared calibration and fair comparison bridge**: `statErrorStd`, `statErrorStd_sq`,
  `boundedRadiusCalibrated`, `boundedRadiusCalibrated_eq_sqrt_quantile_map`,
  `boundedRadiusCalibrated_eq_inverseRegularizedGamma`,
  `hasLaw_l2NormSq_isotropic_properComplexGaussian`, `prob_norm_le_boundedRadiusCalibrated_eq`,
  `prob_boundedCsiBall_ge_one_sub_add`, `feasibleP7_of_feasibleP1_calibrated_half`,
  `optimalPower_statistical_le_calibrated_bounded`.
- **Benchmark schemes and parameter monotonicity**: `constraintC5_mono`, `FeasiblePassiveP1`,
  `FeasiblePassiveP7`, `feasibleP1_of_feasiblePassiveP1`, `feasibleP7_of_feasiblePassiveP7`,
  `IsHybridRisVector`, `IsHalfActiveHybridRis`, `hybridRisPower`, `hybridRisPower_empty`,
  `hybridRisPower_univ`, `NonRobustEveConstraint`, `nonRobustEveConstraint_of_constraintC2`,
  `exists_nonRobust_not_constraintC2`, `feasibleP1_anti_γc`, `feasibleP1_anti_γs`,
  `feasibleP1_mono_η`, `feasibleP7_anti_γc`, `feasibleP7_anti_γs`, `feasibleP7_mono_η`.

## Source correspondence

- Section 5.1 (`FINAL_VERSION.tex` lines 696–742): deployment coordinates (`ptPos`, `suPos`,
  `risPos`, `puInDisk`, `eveInDisk`), `pathLoss`, `ulaResponse`,
  `ricianLoSMatrix`, `ricianChannel`, `statErrorStd`, `boundedRadiusCalibrated` `(34)`,
  `prob_norm_le_boundedRadiusCalibrated_eq`, `prob_boundedCsiBall_ge_one_sub_add`, and
  `feasibleP7_of_feasibleP1_calibrated_half`.
- Section 5.2 (`\label{SectionBechmark}`, `FINAL_VERSION.tex` lines 746–755): passive RIS
  (`FeasiblePassiveP1`, `FeasiblePassiveP7`, `(35)`), hybrid RIS with `M / 2` active elements
  (`IsHybridRisVector`, `IsHalfActiveHybridRis`, `hybridRisPower`), and non-robust Eve CSI
  (`NonRobustEveConstraint`).
- Section 5.3 (`FINAL_VERSION.tex` lines 837, 863–864, 876, 920): feasibility monotonicity in
  $\gamma_c$, $\gamma_s$, and $\eta$, statistical-versus-bounded calibrated power comparison, and
  non-robust infeasibility witness `exists_nonRobust_not_constraintC2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2304_02398

/-! ### 1. Deployment Geometry, Path Loss, and Rician Channel Model -/

/-- Primary transmitter position `(0, 0)` at the Cartesian origin. -/
def ptPos : ℝ × ℝ := (0, 0)
/-- Definitional formula for `ptPos`. -/
theorem ptPos_def : ptPos = ((0 : ℝ), (0 : ℝ)) := rfl

/-- Secondary user position `(pos.xs, 0)`. -/
def suPos {K Q : ℕ} (pos : NodePositions K Q) : ℝ × ℝ := (pos.xs, 0)
/-- Definitional formula for `suPos`. -/
theorem suPos_def {K Q : ℕ} (pos : NodePositions K Q) : suPos pos = (pos.xs, 0) := rfl

/-- Active RIS position `(pos.xr, pos.yr)`. -/
def risPos {K Q : ℕ} (pos : NodePositions K Q) : ℝ × ℝ := (pos.xr, pos.yr)
/-- Definitional formula for `risPos`. -/
theorem risPos_def {K Q : ℕ} (pos : NodePositions K Q) : risPos pos = (pos.xr, pos.yr) := rfl

/-- Exact 2D Euclidean distance $\sqrt{(a_1 - b_1)^2 + (a_2 - b_2)^2}$ on `ℝ × ℝ`. -/
def euclideanDist2D (a b : ℝ × ℝ) : ℝ := √((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
/-- Definitional formula for `euclideanDist2D`. -/
theorem euclideanDist2D_def (a b : ℝ × ℝ) :
    euclideanDist2D a b = √((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := rfl

/-- `euclideanDist2D` is nonnegative. -/
@[simp] theorem euclideanDist2D_nonneg (a b : ℝ × ℝ) : 0 ≤ euclideanDist2D a b :=
  Real.sqrt_nonneg _

/-- `euclideanDist2D` from a point to itself vanishes. -/
@[simp] theorem euclideanDist2D_self (a : ℝ × ℝ) : euclideanDist2D a a = 0 := by
  simp [euclideanDist2D_def]

/-- Symmetry of `euclideanDist2D`. -/
theorem euclideanDist2D_symm (a b : ℝ × ℝ) : euclideanDist2D a b = euclideanDist2D b a := by
  rw [euclideanDist2D_def, euclideanDist2D_def]; congr 1; ring

/-- `euclideanDist2D a b = 0` iff `a = b`. -/
@[simp] theorem euclideanDist2D_eq_zero_iff (a b : ℝ × ℝ) : euclideanDist2D a b = 0 ↔ a = b := by
  rw [euclideanDist2D_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp ?_))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)), by rintro rfl; simp⟩ <;>
    nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]

/-- Every primary user lies within Euclidean distance `rp` of `(pos.xp, 5)`. -/
def puInDisk {K Q : ℕ} (pos : NodePositions K Q) (rp : ℝ) : Prop :=
  ∀ k : Fin K, euclideanDist2D (pos.puPos k) (pos.xp, 5) ≤ rp
/-- Definitional characterization of `puInDisk`. -/
theorem puInDisk_def {K Q : ℕ} (pos : NodePositions K Q) (rp : ℝ) :
    puInDisk pos rp ↔ ∀ k, euclideanDist2D (pos.puPos k) (pos.xp, 5) ≤ rp := Iff.rfl

/-- Every eavesdropper lies within Euclidean distance `re` of `(pos.xe, -5)`. -/
def eveInDisk {K Q : ℕ} (pos : NodePositions K Q) (re : ℝ) : Prop :=
  ∀ q : Fin Q, euclideanDist2D (pos.evePos q) (pos.xe, -5) ≤ re
/-- Definitional characterization of `eveInDisk`. -/
theorem eveInDisk_def {K Q : ℕ} (pos : NodePositions K Q) (re : ℝ) :
    eveInDisk pos re ↔ ∀ q, euclideanDist2D (pos.evePos q) (pos.xe, -5) ≤ re := Iff.rfl

/-- Non-vacuity witness for `NodePositions`: the default simulation coordinates (`xs = 20`,
`xr = 16`, `yr = 2`, `xp = 80`, `xe = 80`, `rp = re = 5`) admit distinct PU and Eve positions
inside their respective disks. -/
theorem exists_nodePositions_paper_defaults :
    ∃ pos : NodePositions 2 2,
      pos.xs = 20 ∧ pos.xr = 16 ∧ pos.yr = 2 ∧ pos.xp = 80 ∧ pos.xe = 80 ∧
        pos.puPos 0 ≠ pos.puPos 1 ∧ pos.evePos 0 ≠ pos.evePos 1 ∧
        puInDisk pos 5 ∧ eveInDisk pos 5 := by
  let pos : NodePositions 2 2 :=
    { xs := 20, xr := 16, yr := 2, xp := 80, xe := 80,
      puPos := ![(80, 5), (83, 9)], evePos := ![(80, -5), (77, -9)] }
  refine ⟨pos, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Prod.fst h; norm_num [pos] at this
  · intro h; have := congrArg Prod.fst h; norm_num [pos] at this
  · intro k; fin_cases k
    · simp [pos]
    · dsimp only [pos, euclideanDist2D_def]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  · intro q; fin_cases q
    · simp [pos]
    · dsimp only [pos, euclideanDist2D_def]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩

/-- Large-scale path-loss model $D(d) = (\zeta / (4\pi))^2 d^{-\alpha}$. -/
def pathLoss (wavelength d α : ℝ) : ℝ := (wavelength / (4 * Real.pi)) ^ 2 * d ^ (-α)
/-- Definitional formula for `pathLoss`. -/
theorem pathLoss_def (wavelength d α : ℝ) :
    pathLoss wavelength d α = (wavelength / (4 * Real.pi)) ^ 2 * d ^ (-α) := rfl

/-- `pathLoss` is nonnegative for `0 ≤ d`. -/
theorem pathLoss_nonneg (wavelength : ℝ) {d : ℝ} (hd : 0 ≤ d) (α : ℝ) :
    0 ≤ pathLoss wavelength d α := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hd _)

/-- `pathLoss` is strictly positive when `wavelength ≠ 0` and `0 < d`. -/
theorem pathLoss_pos {wavelength d : ℝ} (hw : wavelength ≠ 0) (hd : 0 < d) (α : ℝ) :
    0 < pathLoss wavelength d α :=
  mul_pos (sq_pos_of_ne_zero (div_ne_zero hw (by positivity))) (Real.rpow_pos_of_pos hd _)

/-- Uniform linear array steering vector $\bm{\beta}_X(\varsigma)$. -/
def ulaResponse (X : ℕ) (ς : ℝ) : Fin X → ℂ :=
  fun i ↦ Complex.exp (Complex.I * ((Real.pi * (i : ℝ) * Real.sin ς : ℝ) : ℂ))
/-- Definitional formula for `ulaResponse`. -/
theorem ulaResponse_def (X : ℕ) (ς : ℝ) : ulaResponse X ς =
    fun i : Fin X ↦ Complex.exp (Complex.I * ((Real.pi * (i : ℝ) * Real.sin ς : ℝ) : ℂ)) := rfl

/-- Entrywise formula for `ulaResponse`. -/
@[simp, grind =] theorem ulaResponse_apply (X : ℕ) (ς : ℝ) (i : Fin X) : ulaResponse X ς i =
    Complex.exp (Complex.I * ((Real.pi * (i : ℝ) * Real.sin ς : ℝ) : ℂ)) := rfl

/-- Squared Euclidean norm of `ulaResponse X ς` equals `X`. -/
theorem ulaResponse_l2NormSq (X : ℕ) (ς : ℝ) : l2NormSq (ulaResponse X ς) = (X : ℝ) := by
  rw [l2NormSq_eq_sum]
  have hunit : ∀ i : Fin X, ‖ulaResponse X ς i‖ ^ 2 = 1 := fun i ↦ by
    rw [ulaResponse_apply, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Line-of-sight rank-one Rician matrix $\bm{\beta}_M(\varsigma_{\mathrm{AoA}})
\bm{\beta}_N^H(\varsigma_{\mathrm{AoD}})$. -/
def ricianLoSMatrix (M N : ℕ) (ςAoA ςAoD : ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.vecMulVec (ulaResponse M ςAoA) (star (ulaResponse N ςAoD))
/-- Definitional formula for `ricianLoSMatrix`. -/
theorem ricianLoSMatrix_def (M N : ℕ) (ςAoA ςAoD : ℝ) : ricianLoSMatrix M N ςAoA ςAoD =
    Matrix.vecMulVec (ulaResponse M ςAoA) (star (ulaResponse N ςAoD)) := rfl

/-- Entrywise formula for `ricianLoSMatrix`. -/
@[simp, grind =] theorem ricianLoSMatrix_apply (M N : ℕ) (ςAoA ςAoD : ℝ) (m : Fin M) (n : Fin N) :
    ricianLoSMatrix M N ςAoA ςAoD m n = ulaResponse M ςAoA m * star (ulaResponse N ςAoD n) := rfl

/-- Rician small-scale fading channel
$\sqrt{\kappa/(\kappa+1)} \bm{G}^{\mathrm{LoS}} + \sqrt{1/(\kappa+1)} \bm{G}^{\mathrm{NLoS}}$. -/
def ricianChannel {M N : ℕ} (κ : ℝ) (GLoS GNLoS : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  (√(κ / (κ + 1)) : ℂ) • GLoS + (√(1 / (κ + 1)) : ℂ) • GNLoS
/-- Definitional formula for `ricianChannel`. -/
theorem ricianChannel_def {M N : ℕ} (κ : ℝ) (GLoS GNLoS : Matrix (Fin M) (Fin N) ℂ) :
    ricianChannel κ GLoS GNLoS =
      (√(κ / (κ + 1)) : ℂ) • GLoS + (√(1 / (κ + 1)) : ℂ) • GNLoS := rfl

/-- Rician amplitude weights satisfy $(\sqrt{\kappa/(\kappa+1)})^2 + (\sqrt{1/(\kappa+1)})^2 = 1$
for `0 ≤ κ`. -/
theorem ricianChannel_weights_sq_sum {κ : ℝ} (hκ : 0 ≤ κ) :
    (√(κ / (κ + 1))) ^ 2 + (√(1 / (κ + 1))) ^ 2 = 1 := by
  have hden : 0 < κ + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le)]
  field_simp [hden.ne']

/-! ### 2. Chi-Squared CSI Calibration and Fair Comparison Bridge -/

/-- Statistical CSI standard deviation $\epsilon = \delta \|\hat{\bm{x}}\|_2$. -/
def statErrorStd {d : ℕ} (δ : ℝ) (xHat : Fin d → ℂ) : ℝ := δ * ‖WithLp.toLp 2 xHat‖
/-- Definitional formula for `statErrorStd`. -/
theorem statErrorStd_def {d : ℕ} (δ : ℝ) (xHat : Fin d → ℂ) :
    statErrorStd δ xHat = δ * ‖WithLp.toLp 2 xHat‖ := rfl

/-- Squared variance identity $\epsilon^2 = \delta^2 \|\hat{\bm{x}}\|_2^2$. -/
theorem statErrorStd_sq {d : ℕ} (δ : ℝ) (xHat : Fin d → ℂ) :
    statErrorStd δ xHat ^ 2 = δ ^ 2 * l2NormSq xHat := by
  rw [statErrorStd_def, mul_pow, l2NormSq_def]

/-- Calibrated bounded CSI uncertainty radius
$\xi = \sqrt{(\epsilon^2 / 2) F_{2d}^{-1}(1 - \rho)}$. -/
def boundedRadiusCalibrated (d : ℕ) (ε ρ : ℝ) : ℝ :=
  √((ε ^ 2 / 2) * (TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))).quantile (1 - ρ))
/-- Definitional formula for `boundedRadiusCalibrated`. -/
theorem boundedRadiusCalibrated_def (d : ℕ) (ε ρ : ℝ) : boundedRadiusCalibrated d ε ρ =
    √((ε ^ 2 / 2) *
      (TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))).quantile (1 - ρ)) := rfl

/-- `boundedRadiusCalibrated` is nonnegative. -/
@[simp] theorem boundedRadiusCalibrated_nonneg (d : ℕ) (ε ρ : ℝ) :
    0 ≤ boundedRadiusCalibrated d ε ρ := Real.sqrt_nonneg _

/-- Scaled chi-squared quantile form of `boundedRadiusCalibrated` for `0 < ρ < 1`. -/
theorem boundedRadiusCalibrated_eq_sqrt_quantile_map (d : ℕ) (ε : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : boundedRadiusCalibrated d ε ρ =
      √(((TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))).map
        ((ε ^ 2 / 2 : ℝ) * ·)).quantile (1 - ρ)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
  rw [boundedRadiusCalibrated_def, Measure.quantile_map_const_mul (by positivity)
    (by linarith : 0 < 1 - ρ) (by linarith : 1 - ρ < 1)]

/-- Regularized-gamma-inverse calibration formula
$\xi = \sqrt{\epsilon^2 P^{-1}(d, 1 - \rho)}$ for `0 < ρ < 1`. -/
theorem boundedRadiusCalibrated_eq_inverseRegularizedGamma (d : ℕ) (ε : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : boundedRadiusCalibrated d ε ρ =
      √(ε ^ 2 * TauCeti.inverseRegularizedGamma (d : ℝ) (1 - ρ)) := by
  rw [boundedRadiusCalibrated_def, TauCeti.Probability.quantile_chiSquaredMeasure (by positivity)
    ⟨by linarith, by linarith⟩, show (2 * (d : ℝ)) / 2 = (d : ℝ) by ring]
  congr 1; ring

private lemma scalar_smul_one_mul_conjTranspose {d : ℕ} (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * 1 *
      ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = ((c ^ 2 : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq,
    Complex.ofReal_pow]

private lemma measurable_l2NormSq {d : ℕ} : Measurable (l2NormSq : (Fin d → ℂ) → ℝ) := by
  rw [show (l2NormSq : (Fin d → ℂ) → ℝ) = fun z ↦ ∑ i, ‖z i‖ ^ 2 from funext l2NormSq_eq_sum]
  fun_prop

private lemma map_sqrtTwo_re_im_properComplexGaussianMeasure_zero_one {d : ℕ} :
    (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z : Fin d → ℂ ↦ Sum.elim (fun i ↦ √2 * (z i).re) (fun i ↦ √2 * (z i).im)) =
      Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1 := by
  have hcov : TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin d) (Fin d) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one]
  have hS : ((2⁻¹ : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have h1 : (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin d) (Fin d) ℂ)).map (TauCeti.complexToRealEuclidean (Fin d)) =
      ProbabilityTheory.multivariateGaussian 0
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) := by
    rw [TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero,
      hcov]
  have h2 := congrArg (Measure.map (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (0 : _) + √2 • x))
    h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS 0 √2, smul_zero, add_zero,
    smul_smul, Real.sq_sqrt zero_le_two, mul_inv_cancel₀ two_ne_zero, one_smul,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at h2
  have h3 := congrArg (Measure.map
    (WithLp.ofLp : EuclideanSpace ℝ (Fin d ⊕ Fin d) → Fin d ⊕ Fin d → ℝ)) h2
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h3
  have hlhs : (WithLp.ofLp ∘ (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ 0 + √2 • x) ∘
      TauCeti.complexToRealEuclidean (Fin d)) =
      fun z : Fin d → ℂ ↦ Sum.elim (fun i ↦ √2 * (z i).re) (fun i ↦ √2 * (z i).im) := by
    ext z k
    rcases k with i | i <;> simp [TauCeti.complexToRealEuclidean_apply]
  have hrhs : (WithLp.ofLp ∘
      (WithLp.toLp 2 : (Fin d ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin d ⊕ Fin d))) = id := by
    ext x k; rfl
  simpa only [hlhs, hrhs, Measure.map_id, PiLp.zero_apply] using h3

/-- The squared $\ell_2$-norm of $\Delta \sim \mathcal{CN}(0, \epsilon^2 \bm{I}_d)$ follows
`chiSquaredMeasure (2 * d)` scaled by `ε ^ 2 / 2`. -/
theorem hasLaw_l2NormSq_isotropic_properComplexGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δ : Ω → Fin d → ℂ} (ε : ℝ)
    (hΔ : HasLaw Δ (TauCeti.Probability.properComplexGaussianMeasure 0 (((ε ^ 2 : ℝ) : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ l2NormSq (Δ ω))
      ((TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))).map ((ε ^ 2 / 2 : ℝ) * ·)) P := by
  have haff : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
        (fun z : Fin d → ℂ ↦ (ε : ℂ) • z) =
      TauCeti.Probability.properComplexGaussianMeasure 0 (((ε ^ 2 : ℝ) : ℂ) • 1) := by
    have hm := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
      Matrix.PosSemidef.one ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) 0
    have hfun : (fun z : Fin d → ℂ ↦ ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ z + 0) =
        fun z ↦ (ε : ℂ) • z := by ext z i; simp [Matrix.smul_mulVec]
    rwa [hfun, Matrix.mulVec_zero, add_zero, scalar_smul_one_mul_conjTranspose] at hm
  have hchi_std : (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1).map
        (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ)) := by
    have hms := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d ⊕ Fin d) (1 : ℝ≥0)
    have hcard : (Fintype.card (Fin d ⊕ Fin d) : ℝ) = 2 * (d : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    rwa [show (fun x : ℝ ↦ ((1 : ℝ≥0) : ℝ) * x) = id by ext; simp, Measure.map_id, hcard] at hms
  have helim_meas : Measurable (fun z : Fin d → ℂ ↦
      Sum.elim (fun i ↦ √2 * (z i).re) (fun i ↦ √2 * (z i).im)) :=
    measurable_pi_iff.mpr fun k ↦ k.rec
      (fun i ↦ (Complex.continuous_re.comp (continuous_apply i)).measurable.const_mul √2)
      (fun i ↦ (Complex.continuous_im.comp (continuous_apply i)).measurable.const_mul √2)
  have hcomp : (l2NormSq ∘ fun z : Fin d → ℂ ↦ (ε : ℂ) • z) =
      ((ε ^ 2 / 2 : ℝ) * ·) ∘ (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2) ∘
        (fun z : Fin d → ℂ ↦ Sum.elim (fun i ↦ √2 * (z i).re) (fun i ↦ √2 * (z i).im)) := by
    ext z; rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, l2NormSq_smul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, l2NormSq_eq_sum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
    have hnorm : ∀ i : Fin d, ‖z i‖ ^ 2 = (z i).re ^ 2 + (z i).im ^ 2 := fun i ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp_rw [hnorm, Finset.sum_add_distrib]; ring
  have hmap_l2 : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ)
        (((ε ^ 2 : ℝ) : ℂ) • 1)).map l2NormSq =
      (TauCeti.Probability.chiSquaredMeasure (2 * (d : ℝ))).map ((ε ^ 2 / 2 : ℝ) * ·) := by
    rw [← haff, Measure.map_map measurable_l2NormSq (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable
        (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2)).comp helim_meas),
      ← Measure.map_map (by fun_prop) helim_meas,
      map_sqrtTwo_re_im_properComplexGaussianMeasure_zero_one, hchi_std]
  exact (HasLaw.mk measurable_l2NormSq.aemeasurable hmap_l2).comp hΔ

/-- Exact calibration identity: for `0 < d`, `0 < ε`, and `0 < ρ < 1`,
$\mathbb{P}[\|\Delta\|_2 \le \mathrm{boundedRadiusCalibrated}(d, \epsilon, \rho)] = 1 - \rho$. -/
theorem prob_norm_le_boundedRadiusCalibrated_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δ : Ω → Fin d → ℂ} (ε ρ : ℝ) (hd : 0 < d) (hε : 0 < ε)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hΔ : HasLaw Δ (TauCeti.Probability.properComplexGaussianMeasure 0 (((ε ^ 2 : ℝ) : ℂ) • 1)) P) :
    P.real {ω | ‖WithLp.toLp 2 (Δ ω)‖ ≤ boundedRadiusCalibrated d ε ρ} = 1 - ρ := by
  let k : ℝ := 2 * (d : ℝ); have hk : 0 < k := by dsimp [k]; positivity
  have h1ρ0 : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1ρ1 : 1 - ρ < 1 := by linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  let _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk
  let q : ℝ := (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - ρ)
  have hq0 : 0 ≤ q := by
    change 0 ≤ (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - ρ)
    rw [TauCeti.Probability.quantile_chiSquaredMeasure hk.le ⟨h1ρ0, h1ρ1⟩]
    exact mul_nonneg zero_le_two (TauCeti.inverseRegularizedGamma_nonneg _ _)
  have hc0 : 0 < ε ^ 2 / 2 := by positivity
  have hrad_sq : boundedRadiusCalibrated d ε ρ ^ 2 = (ε ^ 2 / 2) * q :=
    Real.sq_sqrt (mul_nonneg hc0.le hq0)
  have hset : {ω | ‖WithLp.toLp 2 (Δ ω)‖ ≤ boundedRadiusCalibrated d ε ρ} =
      {ω | l2NormSq (Δ ω) ≤ (ε ^ 2 / 2) * q} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← hrad_sq, l2NormSq_def]
    exact (sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 (Δ ω)))
      (boundedRadiusCalibrated_nonneg d ε ρ)).symm
  rw [hset, (hasLaw_l2NormSq_isotropic_properComplexGaussian ε hΔ).measureReal_eq measurableSet_Iic]
  change ((TauCeti.Probability.chiSquaredMeasure k).map
    (fun x : ℝ ↦ (ε ^ 2 / 2) * x)).real (Set.Iic ((ε ^ 2 / 2) * q)) = 1 - ρ
  rw [Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← Measure.real_def]
  have hpre : ((fun x : ℝ ↦ (ε ^ 2 / 2 : ℝ) * x) ⁻¹' Set.Iic ((ε ^ 2 / 2) * q)) = Set.Iic q := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, mul_le_mul_iff_right₀ hc0]
  rw [hpre, ← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms (TauCeti.Probability.chiSquaredMeasure k) h1ρ0 h1ρ1

/-- Union-bound probability lower bound for `BoundedCsiBall` with chi-squared calibrated radii:
if $\Delta \bm{h} \sim \mathcal{CN}(\bm{0}, \epsilon_h^2 \bm{I}_N)$ and
$\Delta \bm{g} \sim \mathcal{CN}(\bm{0}, \epsilon_g^2 \bm{I}_M)$, then
$\mathbb{P}[(\Delta\bm{h}, \Delta\bm{g}) \in \mathrm{BoundedCsiBall}(\xi_h, \xi_g)] \ge
1 - (\rho_h + \rho_g)$. -/
theorem prob_boundedCsiBall_ge_one_sub_add {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δh : Ω → Fin N → ℂ} {Δg : Ω → Fin M → ℂ}
    {εh εg ρh ρg : ℝ} (hN : 0 < N) (hM : 0 < M) (hεh : 0 < εh) (hεg : 0 < εg)
    (hρh0 : 0 < ρh) (hρh1 : ρh < 1) (hρg0 : 0 < ρg) (hρg1 : ρg < 1)
    (hΔh : HasLaw Δh
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((εh ^ 2 : ℝ) : ℂ) • 1)) P)
    (hΔg : HasLaw Δg
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((εg ^ 2 : ℝ) : ℂ) • 1)) P) :
    1 - (ρh + ρg) ≤ P.real {ω | BoundedCsiBall (boundedRadiusCalibrated N εh ρh)
      (boundedRadiusCalibrated M εg ρg) (Δh ω) (Δg ω)} := by
  set rh := boundedRadiusCalibrated N εh ρh; set rg := boundedRadiusCalibrated M εg ρg
  set Ah : Set Ω := {ω | ‖WithLp.toLp 2 (Δh ω)‖ ≤ rh}
  set Ag : Set Ω := {ω | ‖WithLp.toLp 2 (Δg ω)‖ ≤ rg}
  have hPh := prob_norm_le_boundedRadiusCalibrated_eq εh ρh hN hεh hρh0 hρh1 hΔh
  have hPg := prob_norm_le_boundedRadiusCalibrated_eq εg ρg hM hεg hρg0 hρg1 hΔg
  have hAg_null : NullMeasurableSet Ag P := by
    have hAg_eq : Ag = (fun ω ↦ l2NormSq (Δg ω)) ⁻¹' Set.Iic (rg ^ 2) := by
      ext ω; simp only [Ag, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, l2NormSq_def]
      exact (sq_le_sq₀ (norm_nonneg _) (boundedRadiusCalibrated_nonneg M εg ρg)).symm
    rw [hAg_eq]
    exact (measurable_l2NormSq.comp_aemeasurable hΔg.aemeasurable).nullMeasurableSet_preimage
      measurableSet_Iic
  have hunion_inter : P.real (Ah ∪ Ag) + P.real (Ah ∩ Ag) = P.real Ah + P.real Ag := by
    have h := measure_union_add_inter₀ Ah hAg_null
    have h1 := ENNReal.toReal_add (measure_ne_top P (Ah ∪ Ag)) (measure_ne_top P (Ah ∩ Ag))
    have h2 := ENNReal.toReal_add (measure_ne_top P Ah) (measure_ne_top P Ag)
    simp only [Measure.real_def]; linarith [congrArg ENNReal.toReal h]
  have hunion_le : P.real (Ah ∪ Ag) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  change 1 - (ρh + ρg) ≤ P.real (Ah ∩ Ag); linarith

/-- Fair calibration feasibility bridge: any `FeasibleP1` beamforming pair `(w, v)` calibrated at
half outage tolerance `ρ q / 2` per error ball is automatically `FeasibleP7` at outage tolerance
`ρ q` under isotropic CSCG CSI errors. -/
theorem feasibleP7_of_feasibleP1_calibrated_half {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (hM : 0 < M)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εh εg ρ : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) {w : Fin N → ℂ} {v : Fin M → ℂ}
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hparam : ∀ q : Fin Q, 0 < εh q ∧ 0 < εg q ∧ 0 < ρ q ∧ ρ q < 1)
    (hP1 : FeasibleP1 ch nc pt (fun q ↦ boundedRadiusCalibrated N (εh q) (ρ q / 2))
      (fun q ↦ boundedRadiusCalibrated M (εg q) (ρ q / 2)) w v) :
    FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
      (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) w v := by
  have hstat := hasStatisticalCsiLaw_isoErr εh εg iVec hi
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := hP1
  refine ⟨hstat, hC1, fun q ↦ ?_, hC3, hC4, hC5⟩
  obtain ⟨hεh, hεg, hρ0, hρ1⟩ := hparam q; obtain ⟨_, _, hlawH, hlawG⟩ := hstat q
  have hball := prob_boundedCsiBall_ge_one_sub_add hN hM hεh hεg (by linarith : 0 < ρ q / 2)
    (by linarith : ρ q / 2 < 1) (by linarith : 0 < ρ q / 2) (by linarith : ρ q / 2 < 1) hlawH hlawG
  have hsub : {ω | BoundedCsiBall (boundedRadiusCalibrated N (εh q) (ρ q / 2))
      (boundedRadiusCalibrated M (εg q) (ρ q / 2)) (isoErrH εh iVec q ω)
      (isoErrG εg iVec q ω)} ⊆ {ω | eveSnr ch nc (reflectionDiag v) w q
        (isoErrH εh iVec q ω) (isoErrG εg iVec q ω) ≤ pt.γe} := fun ω hω ↦ hC2 q _ _ hω
  linarith [measureReal_mono hsub (μ := P)]

/-- Any globally optimal statistical-CSI solution `(wStar, vStar)` of `P7` consumes no more total
active power than any `P1`-feasible pair `(w, v)` under half-split chi-squared calibration. -/
theorem optimalPower_statistical_le_calibrated_bounded {N M K Q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (hM : 0 < M)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εh εg ρ : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    {wStar w : Fin N → ℂ} {vStar v : Fin M → ℂ}
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hparam : ∀ q : Fin Q, 0 < εh q ∧ 0 < εg q ∧ 0 < ρ q ∧ ρ q < 1)
    (hopt7 : IsOptimalP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
      (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) wStar vStar)
    (hP1 : FeasibleP1 ch nc pt (fun q ↦ boundedRadiusCalibrated N (εh q) (ρ q / 2))
      (fun q ↦ boundedRadiusCalibrated M (εg q) (ρ q / 2)) w v) :
    totalPowerActive ch.G (reflectionDiag vStar) wStar nc.σISq pt.PSW pt.PDC ≤
      totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC :=
  hopt7.2 w v (feasibleP7_of_feasibleP1_calibrated_half hN hM ch nc pt εh εg ρ iVec hi hparam hP1)

/-! ### 3. Benchmark Schemes and Parameter Monotonicity -/

/-- Monotonicity of `ConstraintC5` in the maximum RIS amplitude factor `η`. -/
theorem constraintC5_mono {M : ℕ} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {v : Fin M → ℂ}
    (hv : ConstraintC5 η₁ v) : ConstraintC5 η₂ v := by
  rw [constraintC5_iff_risNormBound] at hv ⊢; exact fun m ↦ (hv m).trans hη

/-- Passive-RIS benchmark feasibility under statistical CSI (`σISq = 0`, `η = 1`). -/
def FeasiblePassiveP7 {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  FeasibleP7 P ch { nc with σISq := 0 } { pt with η := 1 } SigmaH SigmaG ρ Δh Δg w v
/-- Definitional characterization of `FeasiblePassiveP7`. -/
theorem feasiblePassiveP7_def {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ) (SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin Q → ℝ) (Δh : Fin Q → Ω → (Fin N → ℂ)) (Δg : Fin Q → Ω → (Fin M → ℂ))
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    FeasiblePassiveP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v ↔
      FeasibleP7 P ch { nc with σISq := 0 } { pt with η := 1 } SigmaH SigmaG ρ Δh Δg w v :=
  Iff.rfl

section PassiveAndHybridBenchmarks

variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds)

/-- Passive-RIS benchmark feasibility under bounded CSI (`σISq = 0`, `η = 1`). -/
def FeasiblePassiveP1 (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  FeasibleP1 ch { nc with σISq := 0 } { pt with η := 1 } ξh ξg w v
/-- Definitional characterization of `FeasiblePassiveP1`. -/
theorem feasiblePassiveP1_def (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    FeasiblePassiveP1 ch nc pt ξh ξg w v ↔
      FeasibleP1 ch { nc with σISq := 0 } { pt with η := 1 } ξh ξg w v := Iff.rfl

/-- Total system power consumption of a hybrid RIS with active element subset `A`. -/
def hybridRisPower (A : Finset (Fin M)) (w : Fin N → ℂ) (v : Fin M → ℂ) : ℝ :=
  ptPower w + (M : ℝ) * pt.PSW + (A.card : ℝ) * pt.PDC +
    ∑ m ∈ A, (‖(ch.G *ᵥ w) m‖ ^ 2 + nc.σISq) * ‖v m‖ ^ 2
/-- Definitional formula for `hybridRisPower`. -/
theorem hybridRisPower_def (A : Finset (Fin M)) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    hybridRisPower ch nc pt A w v = ptPower w + (M : ℝ) * pt.PSW + (A.card : ℝ) * pt.PDC +
      ∑ m ∈ A, (‖(ch.G *ᵥ w) m‖ ^ 2 + nc.σISq) * ‖v m‖ ^ 2 := rfl

/-- With no active elements (`A = ∅`), `hybridRisPower` reduces to `totalPowerPassive`. -/
@[simp] theorem hybridRisPower_empty (w : Fin N → ℂ) (v : Fin M → ℂ) :
    hybridRisPower ch nc pt ∅ w v = totalPowerPassive M w pt.PSW := by
  simp [hybridRisPower_def, totalPowerPassive_def]

/-- With all elements active (`A = Finset.univ`), `hybridRisPower` equals `totalPowerActive`. -/
@[simp] theorem hybridRisPower_univ (w : Fin N → ℂ) (v : Fin M → ℂ) :
    hybridRisPower ch nc pt Finset.univ w v =
      totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC := by
  rw [hybridRisPower_def, totalPowerActive_def, risCircuitPower_def, risOutputPower_reflectionDiag,
    Finset.card_univ, Fintype.card_fin, l2NormSq_eq_sum, l2NormSq_eq_sum]
  have hsum : ∑ m : Fin M, (‖(ch.G *ᵥ w) m‖ ^ 2 + nc.σISq) * ‖v m‖ ^ 2 =
      ∑ m : Fin M, ‖(reflectionDiag v *ᵥ (ch.G *ᵥ w)) m‖ ^ 2 +
        nc.σISq * ∑ m : Fin M, ‖v m‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [reflectionDiag_def, Matrix.mulVec_diagonal, norm_mul, mul_pow]; ring
  rw [hsum]; ring

/-- Non-robust eavesdropper SNR constraint evaluated solely at `Δh = 0`, `Δg = 0`. -/
def NonRobustEveConstraint (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, eveSnr ch nc (reflectionDiag v) w q 0 0 ≤ pt.γe
/-- Definitional characterization of `NonRobustEveConstraint`. -/
theorem nonRobustEveConstraint_def (w : Fin N → ℂ) (v : Fin M → ℂ) :
    NonRobustEveConstraint ch nc pt w v ↔
      ∀ q : Fin Q, eveSnr ch nc (reflectionDiag v) w q 0 0 ≤ pt.γe := Iff.rfl

end PassiveAndHybridBenchmarks

/-- Hybrid-RIS reflection amplitude constraint with active element subset `A : Finset (Fin M)`:
active elements satisfy `‖v m‖ ≤ η` while passive elements satisfy `‖v m‖ ≤ 1`. -/
def IsHybridRisVector {M : ℕ} (A : Finset (Fin M)) (η : ℝ) (v : Fin M → ℂ) : Prop :=
  (∀ m ∈ A, ‖v m‖ ≤ η) ∧ ∀ m, m ∉ A → ‖v m‖ ≤ 1
/-- Definitional characterization of `IsHybridRisVector`. -/
theorem isHybridRisVector_def {M : ℕ} (A : Finset (Fin M)) (η : ℝ) (v : Fin M → ℂ) :
    IsHybridRisVector A η v ↔ (∀ m ∈ A, ‖v m‖ ≤ η) ∧ ∀ m, m ∉ A → ‖v m‖ ≤ 1 := Iff.rfl

/-- Half-active hybrid-RIS benchmark constraint (`2 * A.card = M` active elements). -/
def IsHalfActiveHybridRis {M : ℕ} (A : Finset (Fin M)) (η : ℝ) (v : Fin M → ℂ) : Prop :=
  2 * A.card = M ∧ IsHybridRisVector A η v
/-- Definitional characterization of `IsHalfActiveHybridRis`. -/
theorem isHalfActiveHybridRis_def {M : ℕ} (A : Finset (Fin M)) (η : ℝ) (v : Fin M → ℂ) :
    IsHalfActiveHybridRis A η v ↔ 2 * A.card = M ∧ IsHybridRisVector A η v := Iff.rfl

/-- For `1 ≤ η`, passive RIS (`ConstraintC5 1 v`) embeds into `IsHybridRisVector A η v`, which in
turn embeds into active RIS (`ConstraintC5 η v`). -/
theorem passive_imp_hybrid_imp_active {M : ℕ} (A : Finset (Fin M)) {η : ℝ} (hη : 1 ≤ η)
    (v : Fin M → ℂ) :
    (ConstraintC5 1 v → IsHybridRisVector A η v) ∧
      (IsHybridRisVector A η v → ConstraintC5 η v) := by
  rw [constraintC5_iff_risNormBound, constraintC5_iff_risNormBound, isHybridRisVector_def]
  exact ⟨fun h1 ↦ ⟨fun m _ ↦ (h1 m).trans hη, fun m _ ↦ h1 m⟩,
    fun ⟨hA, hAc⟩ m ↦ if hm : m ∈ A then hA m hm else (hAc m hm).trans hη⟩

section BenchmarkProperties

variable {N M K Q : ℕ} {ch : ChannelWeights N M K Q} {nc : NoiseVariances K Q}
  {pt : PowerThresholds} {w : Fin N → ℂ} {v : Fin M → ℂ}

/-- When `nc.σISq = 0` and `1 ≤ pt.η`, every passive-RIS feasible pair in `FeasiblePassiveP1`
is feasible for `FeasibleP1`. -/
theorem feasibleP1_of_feasiblePassiveP1 {ξh ξg : Fin Q → ℝ} (hσI : nc.σISq = 0) (hη : 1 ≤ pt.η)
    (hpass : FeasiblePassiveP1 ch nc pt ξh ξg w v) : FeasibleP1 ch nc pt ξh ξg w v := by
  have hnc : { nc with σISq := 0 } = nc := by ext <;> simp [hσI]
  rw [feasiblePassiveP1_def, hnc] at hpass
  exact ⟨hpass.1, hpass.2.1, hpass.2.2.1, hpass.2.2.2.1, constraintC5_mono hη hpass.2.2.2.2⟩

/-- Robust bounded-CSI security `ConstraintC2` implies `NonRobustEveConstraint` whenever error
radii are nonnegative. -/
theorem nonRobustEveConstraint_of_constraintC2 {ξh ξg : Fin Q → ℝ}
    (hξh : ∀ q, 0 ≤ ξh q) (hξg : ∀ q, 0 ≤ ξg q)
    (hC2 : ConstraintC2 ch nc pt ξh ξg w v) : NonRobustEveConstraint ch nc pt w v :=
  fun q ↦ hC2 q 0 0 (zero_mem_boundedCsiBall (hξh q) (hξg q))

/-- Feasibility of `P1` is antitone in the secondary-symbol SNR requirement `γc`. -/
theorem feasibleP1_anti_γc {ξh ξg : Fin Q → ℝ} {γc₁ γc₂ : ℝ} (hγc : γc₁ ≤ γc₂)
    (h : FeasibleP1 ch nc { pt with γc := γc₂ } ξh ξg w v) :
    FeasibleP1 ch nc { pt with γc := γc₁ } ξh ξg w v :=
  ⟨h.1, h.2.1, h.2.2.1, hγc.trans h.2.2.2.1, h.2.2.2.2⟩

/-- Feasibility of `P1` is antitone in the primary-signal SNR requirement `γs`. -/
theorem feasibleP1_anti_γs {ξh ξg : Fin Q → ℝ} {γs₁ γs₂ : ℝ} (hγs : γs₁ ≤ γs₂)
    (h : FeasibleP1 ch nc { pt with γs := γs₂ } ξh ξg w v) :
    FeasibleP1 ch nc { pt with γs := γs₁ } ξh ξg w v :=
  ⟨fun k ↦ hγs.trans (h.1 k), h.2.1, hγs.trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Feasibility of `P1` is monotone in the RIS amplification bound `η`. -/
theorem feasibleP1_mono_η {ξh ξg : Fin Q → ℝ} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (h : FeasibleP1 ch nc { pt with η := η₁ } ξh ξg w v) :
    FeasibleP1 ch nc { pt with η := η₂ } ξh ξg w v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, constraintC5_mono hη h.2.2.2.2⟩

section StatMonotonicity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {SigmaH : Fin Q → Matrix (Fin N) (Fin N) ℂ} {SigmaG : Fin Q → Matrix (Fin M) (Fin M) ℂ}
  {ρ : Fin Q → ℝ} {Δh : Fin Q → Ω → (Fin N → ℂ)} {Δg : Fin Q → Ω → (Fin M → ℂ)}

/-- When `nc.σISq = 0` and `1 ≤ pt.η`, every passive-RIS feasible pair in `FeasiblePassiveP7`
is feasible for `FeasibleP7`. -/
theorem feasibleP7_of_feasiblePassiveP7 (hσI : nc.σISq = 0) (hη : 1 ≤ pt.η)
    (hpass : FeasiblePassiveP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v) :
    FeasibleP7 P ch nc pt SigmaH SigmaG ρ Δh Δg w v := by
  have hnc : { nc with σISq := 0 } = nc := by ext <;> simp [hσI]
  rw [feasiblePassiveP7_def, hnc] at hpass
  exact ⟨hpass.1, hpass.2.1, hpass.2.2.1, hpass.2.2.2.1, hpass.2.2.2.2.1,
    constraintC5_mono hη hpass.2.2.2.2.2⟩

/-- Feasibility of `P7` is antitone in the secondary-symbol SNR requirement `γc`. -/
theorem feasibleP7_anti_γc {γc₁ γc₂ : ℝ} (hγc : γc₁ ≤ γc₂)
    (h : FeasibleP7 P ch nc { pt with γc := γc₂ } SigmaH SigmaG ρ Δh Δg w v) :
    FeasibleP7 P ch nc { pt with γc := γc₁ } SigmaH SigmaG ρ Δh Δg w v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hγc.trans h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Feasibility of `P7` is antitone in the primary-signal SNR requirement `γs`. -/
theorem feasibleP7_anti_γs {γs₁ γs₂ : ℝ} (hγs : γs₁ ≤ γs₂)
    (h : FeasibleP7 P ch nc { pt with γs := γs₂ } SigmaH SigmaG ρ Δh Δg w v) :
    FeasibleP7 P ch nc { pt with γs := γs₁ } SigmaH SigmaG ρ Δh Δg w v :=
  ⟨h.1, fun k ↦ hγs.trans (h.2.1 k), h.2.2.1, hγs.trans h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Feasibility of `P7` is monotone in the RIS amplification bound `η`. -/
theorem feasibleP7_mono_η {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (h : FeasibleP7 P ch nc { pt with η := η₁ } SigmaH SigmaG ρ Δh Δg w v) :
    FeasibleP7 P ch nc { pt with η := η₂ } SigmaH SigmaG ρ Δh Δg w v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, constraintC5_mono hη h.2.2.2.2.2⟩

end StatMonotonicity

end BenchmarkProperties

/-- Non-degenerate system (`N = 2, M = 2, K = 1, Q = 1`, `0 < ξh 0, 0 < ξg 0`, `1 < pt.η`) where
`(w, v)` satisfies all primary/secondary/RIS constraints (`ConstraintC1`, `ConstraintC3`,
`ConstraintC4`, `ConstraintC5`) and `NonRobustEveConstraint` at the estimated CSI, yet violates
`ConstraintC2` under a feasible bounded CSI error perturbation. -/
theorem exists_nonRobust_not_constraintC2 :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v : Fin 2 → ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v ≠ 0 ∧
        ConstraintC1 ch nc pt w v ∧ NonRobustEveConstraint ch nc pt w v ∧
        ConstraintC3 ch nc pt w v ∧ ConstraintC4 ch nc pt w v ∧ ConstraintC5 pt.η v ∧
        ¬ ConstraintC2 ch nc pt ξh ξg w v := by
  let e₀ : Fin 2 → ℂ := ![1, 0]; let e₁ : Fin 2 → ℂ := ![0, 1]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ e₁,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 }
  let pt : PowerThresholds :=
    { γs := 1, γc := 4, γe := 1 / 2, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1; let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have he0_ne : e₀ ≠ 0 := by intro h; have := congrFun h 0; norm_num [e₀] at this
  have hge0 : star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀)) = 1 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnorm0 : l2NormSq (star e₀ ᵥ* reflectionDiag e₀) = 1 := by
    rw [l2NormSq_vecMul_reflectionDiag]; simp [e₀, Fin.sum_univ_two]
  have hdot0 : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Fin.sum_univ_two]
  refine ⟨ch, nc, pt, ξh, ξg, e₀, e₀, fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num [pt], by norm_num [pt], by norm_num [pt],
    zero_lt_one, zero_lt_one, he0_ne, he0_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [puSnr_def, avgBpskSnr_eq_parallelogram]
    change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hdot0, hge0, hnorm0]; norm_num
  · intro q; rw [eveSnr_def, avgBpskSnr_eq_parallelogram]
    simp [ch, nc, pt, e₀, e₁, dotProduct, Matrix.mulVec, Matrix.zero_vecMul, Fin.sum_univ_two]
  · rw [constraintC3_def, suPrimarySnr_def, avgBpskSnr_eq_parallelogram]
    change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hdot0, hge0, hnorm0]; norm_num
  · rw [constraintC4_def, suSecondarySnr_def]
    change (4 : ℝ) ≤ ((10 : ℝ) *
      ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
      (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
    rw [hge0, hnorm0]; norm_num
  · rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [e₀, pt]
  · intro hC2
    have heve := hC2 0 e₀ 0 (by
      rw [boundedCsiBall_iff_l2NormSq zero_le_one zero_le_one, l2NormSq_zero, l2NormSq_eq_sum]
      simp [e₀, Fin.sum_univ_two])
    rw [eveSnr_def, avgBpskSnr_eq_parallelogram] at heve
    have hd : star (ch.hEveHat 0 + e₀) ⬝ᵥ e₀ = 1 := by
      simp [ch, e₀, e₁, dotProduct, Fin.sum_univ_two]
    have hg : star (ch.gEveHat 0 + 0) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ e₀)) = 0 := by simp [ch]
    have hn : l2NormSq (star (ch.gEveHat 0 + 0) ᵥ* reflectionDiag e₀) = 0 := by
      simp [ch, Matrix.zero_vecMul]
    rw [hd, hg, hn] at heve; norm_num [nc, pt] at heve

end Papers.arxiv_2304_02398
