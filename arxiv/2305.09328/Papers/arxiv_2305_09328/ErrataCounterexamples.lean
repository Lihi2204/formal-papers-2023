module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_09328.NavigationAndCoverage
public import Papers.arxiv_2305_09328.OutageProbability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ProductMeasure
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.Probability.Distributions.NoncentralChi.Moments

/-!
# Intended-Domain Non-Vacuity Witness and Source-Discrepancy Counterexamples

This module provides:
1. A concrete intended-domain joint non-vacuity witness (`inac_joint_intended_domain_witness`)
   instantiating the 3D Earth–MEO-satellite geometry (`rₑ = 6378`, `rₘ = 20000`, `θ = π / 10`),
   co-phased `16`-element RIS passive beamforming, Rician fading channels (`K_r = 100`, `K_g = 0`),
   CO-INAC and NO-INAC power budgets, Gaussian squared-gain outage laws, and an invertible 4-link
   navigation Jacobian matrix `inacJacobianMatrix`.
2. Compiling counterexamples on genuine canonical carriers satisfying all standing assumptions of
   `arXiv:2305.09328v1` for the compiled-source statement discrepancies documented in
   `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2305_09328.inac_joint_intended_domain_witness`
- `Papers.arxiv_2305_09328.erratum_rician_mean_sign_of_K`
- `Papers.arxiv_2305_09328.erratum_risEffectiveVar_beta_sq`
- `Papers.arxiv_2305_09328.erratum_outageSeries_four_div_sqrt_pi`
- `Papers.arxiv_2305_09328.erratum_erf_series_converges_gt_one`
- `Papers.arxiv_2305_09328.erratum_diversityOrder_ne_m3`
- `Papers.arxiv_2305_09328.erratum_noInac_outage_typos`
- `Papers.arxiv_2305_09328.erratum_navigation_jacobian_sign`

## Source correspondence

Corresponds to `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Section V (`NOMA_RIS_INAC_Arxiv.tex:749–752`) nominal system parameters:
  `inac_joint_intended_domain_witness`.
- Section III-A, Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:336`) and Appendix A Eqs. (A.3)–(A.6)
  (`NOMA_RIS_INAC_Arxiv.tex:969–985`): `erratum_rician_mean_sign_of_K`.
- Section III-A, Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:336`) and Appendix A Eq. (A.8)
  (`NOMA_RIS_INAC_Arxiv.tex:992–996`): `erratum_risEffectiveVar_beta_sq`.
- Section III-C, Corollaries 1–2 Eqs. (21)–(22) (`NOMA_RIS_INAC_Arxiv.tex:408–437`), Remark 2
  (`NOMA_RIS_INAC_Arxiv.tex:443–445`), Section IV-B, Corollaries 3–4 Eqs. (44)–(45)
  (`NOMA_RIS_INAC_Arxiv.tex:675–701`), and Appendix C (`NOMA_RIS_INAC_Arxiv.tex:1074–1084`):
  `erratum_outageSeries_four_div_sqrt_pi` and `erratum_erf_series_converges_gt_one`.
- Section III-C, Proposition 1 Eq. (23) (`NOMA_RIS_INAC_Arxiv.tex:448–453`) and Section IV-B,
  Proposition 3 Eq. (46) (`NOMA_RIS_INAC_Arxiv.tex:708–713`): `erratum_diversityOrder_ne_m3`.
- Section IV-B, Theorems 3–4 Eqs. (42)–(43) (`NOMA_RIS_INAC_Arxiv.tex:647–670`):
  `erratum_noInac_outage_typos`.
- Section III-E, Eqs. (32)–(35) (`NOMA_RIS_INAC_Arxiv.tex:526–555`) and Algorithm 1
  (`NOMA_RIS_INAC_Arxiv.tex:589`): `erratum_navigation_jacobian_sign`.

## Formalization Notes

All discrepancies and their repaired statements are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter Matrix MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Nat NNReal Topology

namespace Papers.arxiv_2305_09328

/-! ### Helper Lemmas -/

private lemma posSemidef_unit_scalar {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun _ _ : Unit => (c : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique, Pi.star_apply,
    star_def]
  have h1 : starRingEnd ℂ (x default) * ((c : ℂ) * x default) =
      ((c * Complex.normSq (x default) : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm (starRingEnd ℂ (x default)) (x default),
      Complex.mul_conj, ← Complex.ofReal_mul]
  rw [h1]
  exact_mod_cast mul_nonneg hc (Complex.normSq_nonneg _)

private lemma ascPochhammer_eval_neg_half_neg (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (-1 / 2 : ℝ) < 0 := by
  induction k with
  | zero =>
    simp
    norm_num
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    have hpos : (0 : ℝ) < (-1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith [m.cast_nonneg (α := ℝ)]
    exact mul_neg_of_neg_of_pos ih hpos

private lemma one_not_neg_nat_local : ∀ k : ℕ, (1 : ℝ) ≠ -k := fun k => by
  linarith [k.cast_nonneg (α := ℝ)]

private lemma ascPochhammer_one_pos (n : ℕ) : 0 < (ascPochhammer ℝ n).eval (1 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_pos ih (by positivity)

private lemma erf_one_gt_half : (1 / 2 : ℝ) < TauCeti.Real.erf 1 := by
  have htrunc := abs_erf_sub_sum_le zero_le_one le_rfl 2
  have hsum2 : ∑ n ∈ Finset.range 2,
      (-1 : ℝ) ^ n * (1 : ℝ) ^ (2 * n + 1) / ((n ! : ℝ) * (2 * n + 1)) = 2 / 3 := by
    simp [Finset.sum_range_succ]
    norm_num
  rw [hsum2, one_pow, show (2 : ℕ)! = 2 by decide] at htrunc
  have herf_lb : (17 / 15 : ℝ) / √Real.pi ≤ TauCeti.Real.erf 1 := by
    have h := (abs_le.mp htrunc).1
    have hrew : (2 / √Real.pi) * (2 / 3) -
        (2 / √Real.pi) * (1 / (((2 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) + 1))) =
        (17 / 15 : ℝ) / √Real.pi := by
      push_cast
      ring
    linarith
  have hsq_gt : (1 / 4 : ℝ) < ((17 / 15 : ℝ) / √Real.pi) ^ 2 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hlt : (1 / 2 : ℝ) < (17 / 15 : ℝ) / √Real.pi := by
    have hlt_sq : (1 / 2 : ℝ) ^ 2 < ((17 / 15 : ℝ) / √Real.pi) ^ 2 := by norm_num; exact hsq_gt
    nlinarith [show (0 : ℝ) ≤ (17 / 15 : ℝ) / √Real.pi by positivity]
  exact lt_of_lt_of_le hlt herf_lb

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness verifying simultaneous consistency of the 3D Earth–MEO-satellite
triangle (`rₑ = 6378`, `rₘ = 20000`, `θ = π / 10`), co-phased `16`-element RIS fading parameters
(`K_r = 100`, `K_g = 0`), CO-INAC and NO-INAC power-allocation budgets, Gaussian squared-gain
outage probabilities in `(0, 1)`, and invertibility of the 4-link navigation Jacobian matrix. -/
theorem inac_joint_intended_domain_witness :
    ∃ (O U S : EuclideanSpace ℝ (Fin 3))
      (satPos : Fin 3 → EuclideanSpace ℝ (Fin 3)) (risPos x₀ : EuclideanSpace ℝ (Fin 3))
      (αM_co αU_co αM_no αU_no RM RU γ ρSq : ℝ) (m₃ v₃ : ℝ),
      dist U O = 6378 ∧ dist S O = 6378 + 20000 ∧
      EuclideanGeometry.angle O U S = Real.pi / 2 + Real.pi / 10 ∧
      EuclideanGeometry.angle U O S = geocentricCoverageAngle 6378 20000 (Real.pi / 10) ∧
      0 < satelliteSlantRange 6378 20000 (Real.pi / 10) ∧
      αM_co ^ 2 + αU_co ^ 2 = 1 ∧ αM_no ^ 2 + αU_no ^ 2 = 1 ∧
      0 < αM_co ^ 2 - αU_co ^ 2 * (2 ^ RM - 1) ∧
      0 < αU_no ^ 2 - αM_no ^ 2 * (2 ^ RU - 1) ∧
      0 < γ ∧ 0 < ρSq ∧ 0 < m₃ ∧ 0 < v₃ ∧
      0 < channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM_co αU_co RM γ ρSq) ∧
      channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM_co αU_co RM γ ρSq) < 1 ∧
      IsUnit (inacJacobianMatrix satPos risPos x₀).det := by
  let re : ℝ := 6378
  let rm : ℝ := 20000
  let θ : ℝ := Real.pi / 10
  let d : ℝ := satelliteSlantRange re rm θ
  have hθ0 : 0 ≤ θ := by positivity [Real.pi_pos]
  have hθ1 : θ ≤ Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hd_pos : 0 < d := satelliteSlantRange_pos (by norm_num) (by norm_num) hθ0 hθ1
  let O : EuclideanSpace ℝ (Fin 3) := 0
  let U : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 re
  let S : EuclideanSpace ℝ (Fin 3) :=
    (d * Real.sin θ) • EuclideanSpace.single 2 1 +
      (d * Real.cos θ) • EuclideanSpace.single 0 1 + U
  have hnorm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hnorm_e2 : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hU_dist : dist U O = re := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp [U, re]
  have hSU_eq : S - U = (d * Real.sin θ) • EuclideanSpace.single 2 1 +
      (d * Real.cos θ) • EuclideanSpace.single 0 1 := by
    simp [S]
  have hdot_orth : ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
      EuclideanSpace.single 0 1⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  have hSU_norm : ‖S - U‖ = d := by
    rw [hSU_eq, ← sq_eq_sq₀ (norm_nonneg _) hd_pos.le, norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, hdot_orth, hnorm_e2, hnorm_e0,
      Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (d * Real.sin θ), sq_abs (d * Real.cos θ)]
  have hR_sq : d ^ 2 + 2 * re * d * Real.sin θ = rm ^ 2 + 2 * re * rm := by
    have hd_def : d = √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) - re * Real.sin θ :=
      satelliteSlantRange_def re rm θ
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm)
    rw [hd_def]
    nlinarith
  have hS_dist : dist S O = re + rm := by
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    have hS_split : S = (re + d * Real.sin θ) • EuclideanSpace.single 2 1 +
        (d * Real.cos θ) • EuclideanSpace.single 0 1 := by
      ext i
      (fin_cases i <;> simp [S, U]); ring
    rw [hS_split, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hdot_orth, hnorm_e2, hnorm_e0,
      Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (re + d * Real.sin θ), sq_abs (d * Real.cos θ)]
  have hang : EuclideanGeometry.angle O U S = Real.pi / 2 + θ := by
    rw [EuclideanGeometry.angle]
    have hcos_eq : Real.cos (InnerProductGeometry.angle (O -ᵥ U) (S -ᵥ U)) =
        Real.cos (Real.pi / 2 + θ) := by
      rw [InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, zero_sub,
        norm_neg, ← dist_zero_right, hU_dist, hSU_norm]
      have hin : ⟪-U, S - U⟫_ℝ = -re * d * Real.sin θ := by
        rw [inner_neg_left, hSU_eq, inner_add_right, inner_smul_right, inner_smul_right]
        have hu0 : ⟪U, (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
          rw [EuclideanSpace.inner_single_right]
          simp [U]
        have hu2 : ⟪U, (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = re := by
          rw [EuclideanSpace.inner_single_right]
          simp [U]
        rw [hu0, hu2]
        ring
      rw [hin, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hre_ne : re ≠ 0 := by norm_num [re]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp
      ring
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
  have hgeo : EuclideanGeometry.angle U O S = geocentricCoverageAngle re rm θ :=
    geocentricAngle_eq_of_euclidean_triangle (by norm_num) (by norm_num) hθ0 hθ1
      hU_dist hS_dist hang
  let satPos : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 0 20000, EuclideanSpace.single 1 20000,
      EuclideanSpace.single 2 20000]
  let risPos : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-10)
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  have hjac_det : (inacJacobianMatrix satPos risPos x₀).det = -2 := by
    have hs0 : dist (EuclideanSpace.single 0 (20000 : ℝ) : EuclideanSpace ℝ (Fin 3)) x₀ = 20000 :=
      by rw [dist_zero_right, EuclideanSpace.norm_eq]; simp
    have hs1 : dist (EuclideanSpace.single 1 (20000 : ℝ) : EuclideanSpace ℝ (Fin 3)) x₀ = 20000 :=
      by rw [dist_zero_right, EuclideanSpace.norm_eq]; simp
    have hs2 : dist (EuclideanSpace.single 2 (20000 : ℝ) : EuclideanSpace ℝ (Fin 3)) x₀ = 20000 :=
      by rw [dist_zero_right, EuclideanSpace.norm_eq]; simp
    have hris : dist risPos x₀ = 10 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp [risPos]
    have hmat : inacJacobianMatrix satPos risPos x₀ =
        Matrix.of ![![(-1 : ℝ), 0, 0, 1], ![0, -1, 0, 1], ![0, 0, -1, 1], ![1, 0, 0, 1]] := by
      ext i j
      rw [inacJacobianMatrix_def]
      fin_cases i <;> fin_cases j <;>
        simp [pseudorangeJacobianRow_def, satPos, hs0, hs1, hs2, hris, risPos, x₀]
    rw [hmat, Matrix.det_fin_four]
    norm_num
  have hjac_unit : IsUnit (inacJacobianMatrix satPos risPos x₀).det := by
    rw [hjac_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let αM_co : ℝ := √(3 / 5)
  let αU_co : ℝ := √(2 / 5)
  let αM_no : ℝ := √(1 / 10)
  let αU_no : ℝ := √(9 / 10)
  let RM : ℝ := 1 / 2000
  let RU : ℝ := 1 / 1000
  have hMco2 : αM_co ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hUco2 : αU_co ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hMno2 : αM_no ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have hUno2 : αU_no ^ 2 = 9 / 10 := Real.sq_sqrt (by norm_num)
  have hbudget_co : αM_co ^ 2 + αU_co ^ 2 = 1 := by rw [hMco2, hUco2]; norm_num
  have hbudget_no : αM_no ^ 2 + αU_no ^ 2 = 1 := by rw [hMno2, hUno2]; norm_num
  have hpow_RM : (2 : ℝ) ^ RM ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : RM ≤ 1)
  have hpow_RU : (2 : ℝ) ^ RU ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : RU ≤ 1)
  have hcond_co : 0 < αM_co ^ 2 - αU_co ^ 2 * (2 ^ RM - 1) := by
    rw [hMco2, hUco2]; linarith
  have hcond_no : 0 < αU_no ^ 2 - αM_no ^ 2 * (2 ^ RU - 1) := by
    rw [hUno2, hMno2]; linarith
  let m₁ := ricianEnvelopeMean 100
  let m₂ := ricianEnvelopeMean 0
  let v₁ := ricianEnvelopeVar 100
  let v₂ := ricianEnvelopeVar 0
  let m₃ := risEffectiveMean (fun _ : Fin 16 => (1 : ℝ)) m₁ m₂
  let v₃ := risEffectiveVar (fun _ : Fin 16 => (1 : ℝ)) m₁ m₂ v₁ v₂
  have hm₁ : 0 < m₁ := ricianEnvelopeMean_pos (by norm_num)
  have hm₂ : 0 < m₂ := ricianEnvelopeMean_pos (by norm_num)
  have hv₁ : 0 ≤ v₁ := ricianEnvelopeVar_nonneg (by norm_num)
  have hv₂ : 0 < v₂ := by
    dsimp only [v₂]
    rw [ricianEnvelopeVar_zero]
    linarith [Real.pi_lt_four]
  have hm₃ : 0 < m₃ := by
    dsimp only [m₃]
    rw [risEffectiveMean_const]
    positivity
  have hv₃ : 0 < v₃ := by
    dsimp only [v₃]
    rw [risEffectiveVar_const]
    positivity
  have hω_pos : 0 < outageThresholdCoNav αM_co αU_co RM 1 1 := by
    rw [outageThresholdCoNav_def]
    have hε : 0 < (2 : ℝ) ^ RM - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ RM := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < RM)
      linarith
    positivity
  have hcdf_pos : 0 < channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM_co αU_co RM 1 1) :=
    channelGainSqCdf_pos m₃ hv₃ hω_pos
  have hcdf_lt : channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM_co αU_co RM 1 1) < 1 := by
    rw [channelGainSqCdf_def]
    have h1 := TauCeti.Real.erf_lt_one
      ((√(outageThresholdCoNav αM_co αU_co RM 1 1) + m₃) / √(2 * v₃))
    have h2 := TauCeti.Real.neg_one_lt_erf
      ((m₃ - √(outageThresholdCoNav αM_co αU_co RM 1 1)) / √(2 * v₃))
    linarith
  exact ⟨O, U, S, satPos, risPos, x₀, αM_co, αU_co, αM_no, αU_no, RM, RU, 1, 1, m₃, v₃,
    hU_dist, hS_dist, hang, hgeo, hd_pos, hbudget_co, hbudget_no,
    hcond_co, hcond_no, zero_lt_one, zero_lt_one, hm₃, hv₃,
    hcdf_pos, hcdf_lt, hjac_unit⟩

/-! ### Source-Discrepancy Counterexamples -/

/-- Counterexample for the Rician `₁F₁` argument sign: for Rician factor `K = 2` on a proper
complex Gaussian channel with LoS power `2 / 3` and NLoS variance `1 / 3`, the true envelope mean
`∫ z, ‖z default‖ ∂μ = √(π / (4 * (1 + 2))) * ₁F₁(-1/2; 1; -2)` is strictly positive, whereas the
positive-argument expression `√(π / (4 * (1 + 2))) * ₁F₁(-1/2; 1; 2)` is strictly negative. -/
theorem erratum_rician_mean_sign_of_K :
    let μ := properComplexGaussianMeasure (fun _ : Unit => (√((2 : ℝ) / 3) : ℂ))
      (Matrix.of fun _ _ : Unit => ((1 / 3 : ℝ) : ℂ))
    0 < ∫ z : Unit → ℂ, ‖z default‖ ∂μ ∧
      ∫ z : Unit → ℂ, ‖z default‖ ∂μ =
        √(Real.pi / (4 * (1 + 2))) * hypergeometric1F1 (-1 / 2) 1 (-2) ∧
      √(Real.pi / (4 * (1 + 2))) * hypergeometric1F1 (-1 / 2) 1 2 < 0 := by
  intro μ
  have hC := posSemidef_unit_scalar (by positivity : 0 ≤ (1 : ℝ) / 3)
  have hlaw : HasLaw (fun z : Unit → ℂ => z) μ μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hm : ‖(√((2 : ℝ) / 3) : ℂ)‖ = √((2 : ℝ) / (2 + 1)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
  have hmean := integral_rician_envelope (K := 2) (by norm_num) hlaw hC default hm
    (by simp; ring)
  have hpos : 0 < ∫ z : Unit → ℂ, ‖z default‖ ∂μ := by
    rw [hmean]; exact ricianEnvelopeMean_pos (by norm_num)
  have hsum := hasSum_hypergeometric1F1 (-1 / 2) one_not_neg_nat_local 2
  let t : ℕ → ℝ := fun n =>
    (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) / (ascPochhammer ℝ n).eval 1 * ((2 : ℝ) ^ n / (n ! : ℝ))
  have hterm_nonpos : ∀ n : ℕ, 1 ≤ n → t n ≤ 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    have hnum := ascPochhammer_eval_neg_half_neg k
    have hden := ascPochhammer_one_pos (k + 1)
    have hdiv : (ascPochhammer ℝ (k + 1)).eval (-1 / 2 : ℝ) /
        (ascPochhammer ℝ (k + 1)).eval 1 < 0 := div_neg_of_neg_of_pos hnum hden
    exact mul_nonpos_of_nonpos_of_nonneg hdiv.le (by positivity)
  let g : ℕ → ℝ := fun n => if n < 3 then t n else 0
  have hg_sum : HasSum g (t 0 + t 1 + t 2) := by
    have hf : ∀ n ∉ Finset.range 3, g n = 0 := fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      simp [g, not_lt.mpr hn]
    have hs : HasSum g (∑ i ∈ Finset.range 3, g i) :=
      hasSum_sum_of_ne_finset_zero hf
    have hsum_range : ∑ i ∈ Finset.range 3, g i = t 0 + t 1 + t 2 := by
      simp [g, Finset.sum_range_succ, add_assoc]
    rwa [hsum_range] at hs
  have hle_t : ∀ n : ℕ, t n ≤ g n := fun n => by
    dsimp only [g]
    split_ifs with hn
    · exact le_rfl
    · exact hterm_nonpos n (by omega)
  have h1F1_le : hypergeometric1F1 (-1 / 2) 1 2 ≤ t 0 + t 1 + t 2 :=
    hasSum_le hle_t hsum hg_sum
  have ht012 : t 0 + t 1 + t 2 = -1 / 4 := by
    have ht0 : t 0 = 1 := by simp [t]
    have ht1 : t 1 = -1 := by simp [t]
    have ht2 : t 2 = -1 / 4 := by
      dsimp only [t]
      rw [ascPochhammer_succ_right, ascPochhammer_succ_right, ascPochhammer_zero]
      simp [Polynomial.eval_mul, Polynomial.eval_add]
      norm_num
    rw [ht0, ht1, ht2]
    norm_num
  have h1F1_neg : hypergeometric1F1 (-1 / 2) 1 2 < 0 := by linarith
  have hsqrt_pos : 0 < √(Real.pi / (4 * (1 + 2))) :=
    Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  refine ⟨hpos, hmean.trans (ricianEnvelopeMean_def 2), mul_neg_of_pos_of_neg hsqrt_pos h1F1_neg⟩

/-- Counterexample for RIS reflection-amplitude scaling in the effective variance: for `L = 2 > 1`
independent Rayleigh RIS elements (`K_r = K_g = 0`) with uniform amplitude `β = 1 / 2 ∈ (0, 1]` on
a product of proper complex Gaussian measures, the exact cascaded amplitude variance scales as
`β ^ 2 * L = 1 / 2`, strictly differing from the linear-`β` expression
`β * L * (m₁ ^ 2 * v₁ + m₁ ^ 2 * v₁ + v₁ * v₁)`. -/
theorem erratum_risEffectiveVar_beta_sq :
    let μ₀ := properComplexGaussianMeasure (fun _ : Unit => (0 : ℂ))
      (Matrix.of fun _ _ : Unit => ((1 : ℝ) : ℂ))
    let P := Measure.pi (fun _ : Fin 2 × Bool => μ₀)
    let X : Fin 2 → (Fin 2 × Bool → Unit → ℂ) → ℝ := fun l ω => ‖ω (l, false) default‖
    let Y : Fin 2 → (Fin 2 × Bool → Unit → ℂ) → ℝ := fun l ω => ‖ω (l, true) default‖
    let m₁ := ricianEnvelopeMean 0
    let v₁ := ricianEnvelopeVar 0
    variance (fun ω => ∑ l : Fin 2, (1 / 2 : ℝ) * X l ω * Y l ω) P =
        risEffectiveVar (fun _ : Fin 2 => (1 / 2 : ℝ)) m₁ m₁ v₁ v₁ ∧
      variance (fun ω => ∑ l : Fin 2, (1 / 2 : ℝ) * X l ω * Y l ω) P ≠
        (1 / 2 : ℝ) * 2 * (m₁ ^ 2 * v₁ + m₁ ^ 2 * v₁ + v₁ * v₁) := by
  intro μ₀ P X Y m₁ v₁
  have hC := posSemidef_unit_scalar zero_le_one
  have hlaw_id : HasLaw (fun z : Unit → ℂ => z) μ₀ μ₀ := ⟨aemeasurable_id, Measure.map_id⟩
  let _ : IsProbabilityMeasure μ₀ := hlaw_id.isProbabilityMeasure
  let _ : IsProbabilityMeasure P := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hlaw_coord : ∀ p : Fin 2 × Bool, HasLaw (fun ω => ω p) μ₀ P := fun p =>
    ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval _ p).map_eq⟩
  have hLp_coord : ∀ p : Fin 2 × Bool,
      MemLp (fun ω : Fin 2 × Bool → Unit → ℂ => ‖ω p default‖) 2 P := fun p => by
    have hrice := (hlaw_coord p).norm_eval_properComplexGaussianMeasure hC default (by simp)
    exact (memLp_two_iff_integrable_sq hrice.aemeasurable.aestronglyMeasurable).2
      (integrable_pow_of_hasLaw_noncentralChiMeasure hrice 2)
  have hmeas_norm : Measurable fun z : Unit → ℂ => ‖z default‖ := by fun_prop
  have hind_all : iIndepFun (fun (p : Fin 2 × Bool) ω => ‖ω p default‖) P :=
    iIndepFun_pi fun _ => hmeas_norm.aemeasurable
  have hmeas_p : ∀ p : Fin 2 × Bool,
      Measurable (fun ω : Fin 2 × Bool → Unit → ℂ => ‖ω p default‖) :=
    fun p => hmeas_norm.comp (measurable_pi_apply p)
  have hindepXY : ∀ l : Fin 2, IndepFun (X l) (Y l) P := fun l =>
    hind_all.indepFun (by simp : (l, false) ≠ (l, true))
  have hpair : Pairwise fun l₁ l₂ : Fin 2 =>
      IndepFun (fun ω => X l₁ ω * Y l₁ ω) (fun ω => X l₂ ω * Y l₂ ω) P := by
    intro l₁ l₂ hne
    have h4 := hind_all.indepFun_prodMk_prodMk hmeas_p (l₁, false) (l₁, true)
      (l₂, false) (l₂, true) (by simp [hne]) (by simp) (by simp) (by simp [hne])
    exact h4.comp (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 * q.2)
      (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 * q.2)
  have hXmean : ∀ l : Fin 2, ∫ ω, X l ω ∂P = m₁ := fun l =>
    integral_rician_envelope (K := 0) le_rfl (hlaw_coord (l, false)) hC default (by simp) (by simp)
  have hYmean : ∀ l : Fin 2, ∫ ω, Y l ω ∂P = m₁ := fun l =>
    integral_rician_envelope (K := 0) le_rfl (hlaw_coord (l, true)) hC default (by simp) (by simp)
  have hXvar : ∀ l : Fin 2, variance (X l) P = v₁ := fun l =>
    (variance_rician_envelope (K := 0) le_rfl (hlaw_coord (l, false)) hC default
      (by simp) (by simp)).2
  have hYvar : ∀ l : Fin 2, variance (Y l) P = v₁ := fun l =>
    (variance_rician_envelope (K := 0) le_rfl (hlaw_coord (l, true)) hC default
      (by simp) (by simp)).2
  have hres := variance_risEffectiveAmplitude (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun l => hLp_coord (l, false)) (fun l => hLp_coord (l, true))
    hindepXY hpair hXmean hYmean hXvar hYvar
  have hm₁_pos : 0 < m₁ := ricianEnvelopeMean_pos le_rfl
  have hv₁_pos : 0 < v₁ := by
    dsimp only [v₁]
    rw [ricianEnvelopeVar_zero]
    linarith [Real.pi_lt_four]
  have hquad_pos : 0 < m₁ ^ 2 * v₁ + m₁ ^ 2 * v₁ + v₁ * v₁ := by positivity
  refine ⟨hres, ?_⟩
  rw [hres, risEffectiveVar_const]
  push_cast
  intro heq
  nlinarith

/-- Counterexample for the `4 / √π` prefactor in the binomial outage series: for `L = 2 > 1`
unit-modulus Rayleigh RIS elements (`K_r = K_g = 0`, `m₃ = π / 2 > 0`, `v₃ > 0`), CO-INAC power
allocation `αM = √3 / 2`, `αU = 1 / 2`, target rate `RM = 1`, `ρSq = 1`, and cascaded gain
`γ = 2 / (m₃ + √(2 * v₃)) ^ 2 > 0`, the exact outage probability lies strictly below `1`, whereas
multiplying the `2 / √π` series (`outageSeriesTerm`) by `2` yields a `4 / √π` series converging to
a value strictly greater than `1`. -/
theorem erratum_outageSeries_four_div_sqrt_pi :
    let m₁ := ricianEnvelopeMean 0
    let v₁ := ricianEnvelopeVar 0
    let m₃ := risEffectiveMean (fun _ : Fin 2 => (1 : ℝ)) m₁ m₁
    let v₃ := risEffectiveVar (fun _ : Fin 2 => (1 : ℝ)) m₁ m₁ v₁ v₁
    let αM : ℝ := √3 / 2
    let αU : ℝ := 1 / 2
    let γ : ℝ := 2 / (m₃ + √(2 * v₃)) ^ 2
    let ω := outageThresholdCoNav αM αU 1 γ 1
    let P := gaussianReal m₃ v₃.toNNReal
    0 < m₃ ∧ 0 < v₃ ∧ 0 < γ ∧
      αM ^ 2 + αU ^ 2 = 1 ∧ 0 < αM ^ 2 - αU ^ 2 * (2 ^ (1 : ℝ) - 1) ∧
      P.real {x | Real.logb 2 (1 + sinrCoNav αM αU (x ^ 2) γ 1) < 1} < 1 ∧
      ∃ S : ℝ, HasSum (fun n => 2 * outageSeriesTerm m₃ v₃ ω n) S ∧ 1 < S := by
  intro m₁ v₁ m₃ v₃ αM αU γ ω P
  have hm₁_pos : 0 < m₁ := ricianEnvelopeMean_pos le_rfl
  have hv₁_pos : 0 < v₁ := by
    dsimp only [v₁]; rw [ricianEnvelopeVar_zero]; linarith [Real.pi_lt_four]
  have hm₃ : 0 < m₃ := by dsimp only [m₃]; rw [risEffectiveMean_const]; positivity
  have hv₃ : 0 < v₃ := by dsimp only [v₃]; rw [risEffectiveVar_const]; positivity
  have hsum_pos : 0 < m₃ + √(2 * v₃) := by positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hαM2 : αM ^ 2 = 3 / 4 := by
    dsimp only [αM]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hαU2 : αU ^ 2 = 1 / 4 := by norm_num [αU]
  have hbudget : αM ^ 2 + αU ^ 2 = 1 := by rw [hαM2, hαU2]; norm_num
  have hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ (1 : ℝ) - 1) := by rw [hαM2, hαU2]; norm_num
  have hω_eq : ω = (m₃ + √(2 * v₃)) ^ 2 := by
    dsimp only [ω, γ]
    rw [outageThresholdCoNav_def, hαM2, hαU2]
    have hne : (m₃ + √(2 * v₃)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsqrt_ω : √ω = m₃ + √(2 * v₃) := by
    rw [hω_eq, Real.sqrt_sq hsum_pos.le]
  have hlaw : HasLaw (fun x : ℝ => x) P P := ⟨aemeasurable_id, Measure.map_id⟩
  have hop := outageProbCoNav_eq_cdf m₃ hv₃ hlaw hγ one_pos hcond
  have hcdf_lt1 : channelGainSqCdf m₃ v₃ ω < 1 := by
    rw [channelGainSqCdf_def]
    linarith [TauCeti.Real.erf_lt_one ((√ω + m₃) / √(2 * v₃)),
      TauCeti.Real.neg_one_lt_erf ((m₃ - √ω) / √(2 * v₃))]
  have hcdf_gt_half : (1 / 2 : ℝ) < channelGainSqCdf m₃ v₃ ω := by
    rw [channelGainSqCdf_def, hsqrt_ω]
    have hc_pos : 0 < √(2 * v₃) := Real.sqrt_pos.2 (by positivity)
    have harg2 : (m₃ - (m₃ + √(2 * v₃))) / √(2 * v₃) = -1 := by
      have : m₃ - (m₃ + √(2 * v₃)) = -√(2 * v₃) := by ring
      rw [this, neg_div, div_self hc_pos.ne']
    have harg1 : 1 ≤ (m₃ + √(2 * v₃) + m₃) / √(2 * v₃) := by
      rw [le_div_iff₀ hc_pos]
      linarith
    have herf_ge : TauCeti.Real.erf 1 ≤
        TauCeti.Real.erf ((m₃ + √(2 * v₃) + m₃) / √(2 * v₃)) :=
      TauCeti.Real.strictMono_erf.monotone harg1
    rw [harg2, TauCeti.Real.erf_neg]
    linarith [erf_one_gt_half]
  have hω_nn : 0 ≤ ω := by rw [hω_eq]; positivity
  have hhas := (hasSum_channelGainSqCdf m₃ hv₃ hω_nn).mul_left 2
  refine ⟨hm₃, hv₃, hγ, hbudget, hcond, ?_, 2 * channelGainSqCdf m₃ v₃ ω, hhas, by linarith⟩
  rwa [hop]

/-- Counterexample for the `z < 1` existence claim on the error-function and outage Taylor series:
for `L = 16 > 1` unit-modulus Rayleigh RIS elements (`K_r = K_g = 0`) and threshold `ω = 1`, the
upper argument `z = (√ω + m₃) / √(2 * v₃)` satisfies `2 < z` (hence `1 < z`), yet both the
Maclaurin series of `erf z` and the binomial outage series `outageSeriesTerm m₃ v₃ 1` converge to
their exact values. -/
theorem erratum_erf_series_converges_gt_one :
    let m₁ := ricianEnvelopeMean 0
    let v₁ := ricianEnvelopeVar 0
    let m₃ := risEffectiveMean (fun _ : Fin 16 => (1 : ℝ)) m₁ m₁
    let v₃ := risEffectiveVar (fun _ : Fin 16 => (1 : ℝ)) m₁ m₁ v₁ v₁
    let z := (√(1 : ℝ) + m₃) / √(2 * v₃)
    1 < z ∧
      HasSum (fun n : ℕ =>
        (2 / √Real.pi) * ((-1 : ℝ) ^ n * z ^ (2 * n + 1) / ((n ! : ℝ) * (2 * n + 1))))
        (TauCeti.Real.erf z) ∧
      HasSum (outageSeriesTerm m₃ v₃ 1) (channelGainSqCdf m₃ v₃ 1) := by
  intro m₁ v₁ m₃ v₃ z
  have hm₁_eq : m₁ = √Real.pi / 2 := ricianEnvelopeMean_zero
  have hv₁_eq : v₁ = 1 - Real.pi / 4 := ricianEnvelopeVar_zero
  have hm₁_sq : m₁ ^ 2 = Real.pi / 4 := by
    rw [hm₁_eq, div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hm₃_eq : m₃ = 4 * Real.pi := by
    dsimp only [m₃]
    rw [risEffectiveMean_const]
    have hmul : m₁ * m₁ = Real.pi / 4 := by simpa [sq] using hm₁_sq
    calc (1 : ℝ) * (16 : ℕ) * m₁ * m₁ = 16 * (m₁ * m₁) := by ring
      _ = 16 * (Real.pi / 4) := by rw [hmul]
      _ = 4 * Real.pi := by ring
  have hm₁_pos : 0 < m₁ := ricianEnvelopeMean_pos le_rfl
  have hv₁_pos : 0 < v₁ := by rw [hv₁_eq]; linarith [Real.pi_lt_four]
  have hv₃_pos : 0 < v₃ := by dsimp only [v₃]; rw [risEffectiveVar_const]; positivity
  have h2v₃_lt : 2 * v₃ < 36 := by
    dsimp only [v₃]
    rw [risEffectiveVar_const, hm₁_sq, hv₁_eq]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hden_pos : 0 < √(2 * v₃) := Real.sqrt_pos.2 (by positivity)
  have hden_lt : √(2 * v₃) < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hz_gt : 1 < z := by
    dsimp only [z]
    rw [one_lt_div hden_pos, Real.sqrt_one, hm₃_eq]
    linarith [Real.pi_gt_three]
  exact ⟨hz_gt, hasSum_erf z, hasSum_channelGainSqCdf m₃ hv₃_pos zero_le_one⟩

/-- Counterexample for the high-SNR diversity order under the Gaussian CLT channel model: for
`L = 10 > 1` unit-modulus Rayleigh RIS elements (`K_r = K_g = 0`, `m₃ = 5 * π / 2`), the exact
high-SNR outage slope `- lim_{snr → ∞} log(P_out(snr)) / log(snr)` equals `1 / 2`, whereas
`m₃ = 5 * π / 2 ≠ 1 / 2`. -/
theorem erratum_diversityOrder_ne_m3 :
    let m₁ := ricianEnvelopeMean 0
    let v₁ := ricianEnvelopeVar 0
    let m₃ := risEffectiveMean (fun _ : Fin 10 => (1 : ℝ)) m₁ m₁
    let v₃ := risEffectiveVar (fun _ : Fin 10 => (1 : ℝ)) m₁ m₁ v₁ v₁
    let αM : ℝ := √(3 / 5)
    let αU : ℝ := √(2 / 5)
    m₃ = 5 * Real.pi / 2 ∧ 0 < v₃ ∧
      Tendsto (fun snr : ℝ =>
          -Real.log (channelGainSqCdf m₃ v₃ (outageThresholdCoNav αM αU 1 (1 * snr) 1)) /
            Real.log snr)
        atTop (𝓝 (1 / 2)) ∧
      m₃ ≠ 1 / 2 := by
  intro m₁ v₁ m₃ v₃ αM αU
  have hm₃ : m₃ = 5 * Real.pi / 2 := by
    dsimp only [m₃, m₁]
    rw [risEffectiveMean_const, ricianEnvelopeMean_zero]
    have hsq : (√Real.pi / 2) * (√Real.pi / 2) = Real.pi / 4 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le]
      norm_num
    calc (1 : ℝ) * (10 : ℕ) * (√Real.pi / 2) * (√Real.pi / 2)
        = 10 * ((√Real.pi / 2) * (√Real.pi / 2)) := by ring
      _ = 10 * (Real.pi / 4) := by rw [hsq]
      _ = 5 * Real.pi / 2 := by ring
  have hm₁_pos : 0 < m₁ := ricianEnvelopeMean_pos le_rfl
  have hv₁_pos : 0 < v₁ := by
    dsimp only [v₁]
    rw [ricianEnvelopeVar_zero]
    linarith [Real.pi_lt_four]
  have hv₃_pos : 0 < v₃ := by
    dsimp only [v₃]
    rw [risEffectiveVar_const]
    positivity
  have hcond : 0 < αM ^ 2 - αU ^ 2 * (2 ^ (1 : ℝ) - 1) := by
    dsimp only [αM, αU]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have htend := tendsto_diversityOrder_coNav (m₃ := m₃) (v₃ := v₃) hv₃_pos one_pos one_pos hcond
  have hne : m₃ ≠ 1 / 2 := by
    rw [hm₃]
    linarith [Real.pi_gt_three]
  exact ⟨hm₃, hv₃_pos, htend, hne⟩

/-- Counterexample for the printed NO-INAC closed-form outage expressions: for `L = 2 > 1`
unit-modulus Rayleigh RIS elements (`m₃ = π / 2 > 1`, `v₃ > 0`), `αU = √3 / 2`, `αM = 1 / 2`,
`RM = 1`, `RU = 1`, `γ = 4`, and `ρSq = 1` (`ω_{NO,C} = 1 / 2`, `ω_{NO,N} = 1`),
- the expression `(1/2)(erf((m₃ + √ω_{NO,C})/√(2v₃)) - erf((m₃ + √ω_{NO,C})/√(2v₃)))` with `+` in
  both terms equals `0`, whereas the true uni-cast outage probability is strictly positive;
- the expression `(1/2)(erf(√(m₃ + ω_{NO,N})/√(2v₃)) - erf((m₃ + √ω_{NO,N})/√(2v₃)))` is strictly
  negative (`< 0`), whereas the true multi-cast outage probability is strictly positive. -/
theorem erratum_noInac_outage_typos :
    let m₁ := ricianEnvelopeMean 0
    let v₁ := ricianEnvelopeVar 0
    let m₃ := risEffectiveMean (fun _ : Fin 2 => (1 : ℝ)) m₁ m₁
    let v₃ := risEffectiveVar (fun _ : Fin 2 => (1 : ℝ)) m₁ m₁ v₁ v₁
    let αU : ℝ := √3 / 2
    let αM : ℝ := 1 / 2
    let ωC := outageThresholdNoComm αM αU 1 4 1
    let ωN := outageThresholdNoNav αM αU 1 1 4 1
    let P := gaussianReal m₃ v₃.toNNReal
    αM ^ 2 + αU ^ 2 = 1 ∧ 0 < αU ^ 2 - αM ^ 2 * (2 ^ (1 : ℝ) - 1) ∧
      ωC = 1 / 2 ∧ ωN = 1 ∧
      (1 / 2 : ℝ) * (TauCeti.Real.erf ((m₃ + √ωC) / √(2 * v₃)) -
        TauCeti.Real.erf ((m₃ + √ωC) / √(2 * v₃))) = 0 ∧
      0 < P.real {x | Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) < 1} ∧
      (1 / 2 : ℝ) * (TauCeti.Real.erf (√(m₃ + ωN) / √(2 * v₃)) -
        TauCeti.Real.erf ((m₃ + √ωN) / √(2 * v₃))) < 0 ∧
      0 < P.real {x | Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) < 1} +
        P.real {x | 1 < Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) ∧
          Real.logb 2 (1 + sinrNoNav αM (x ^ 2) 4 1) < 1} := by
  intro m₁ v₁ m₃ v₃ αU αM ωC ωN P
  have hm₃_eq : m₃ = Real.pi / 2 := by
    dsimp only [m₃, m₁]
    rw [risEffectiveMean_const, ricianEnvelopeMean_zero]
    have hsq : (√Real.pi / 2) * (√Real.pi / 2) = Real.pi / 4 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le]; norm_num
    calc (1 : ℝ) * (2 : ℕ) * (√Real.pi / 2) * (√Real.pi / 2)
        = 2 * ((√Real.pi / 2) * (√Real.pi / 2)) := by ring
      _ = 2 * (Real.pi / 4) := by rw [hsq]
      _ = Real.pi / 2 := by ring
  have hm₁_pos : 0 < m₁ := ricianEnvelopeMean_pos le_rfl
  have hv₁_pos : 0 < v₁ := by
    dsimp only [v₁]; rw [ricianEnvelopeVar_zero]; linarith [Real.pi_lt_four]
  have hv₃ : 0 < v₃ := by dsimp only [v₃]; rw [risEffectiveVar_const]; positivity
  have hαU2 : αU ^ 2 = 3 / 4 := by
    dsimp only [αU]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hαM2 : αM ^ 2 = 1 / 4 := by norm_num [αM]
  have hbudget : αM ^ 2 + αU ^ 2 = 1 := by rw [hαM2, hαU2]; norm_num
  have hcond : 0 < αU ^ 2 - αM ^ 2 * (2 ^ (1 : ℝ) - 1) := by rw [hαU2, hαM2]; norm_num
  have hωC : ωC = 1 / 2 := by
    dsimp only [ωC]; rw [outageThresholdNoComm_def, hαU2, hαM2]; norm_num
  have hωN : ωN = 1 := by
    dsimp only [ωN]; rw [outageThresholdNoNav_def, hαM2]
    rw [show outageThresholdNoComm αM αU 1 4 1 = ωC from rfl, hωC]; norm_num
  have hlaw : HasLaw (fun x : ℝ => x) P P := ⟨aemeasurable_id, Measure.map_id⟩
  have hαM_ne : αM ≠ 0 := by norm_num [αM]
  have hopC := outageProbNoComm_eq_cdf m₃ hv₃ hlaw (by norm_num : (0 : ℝ) < 4) one_pos hcond
  have hopN := outageProbNoNav_eq_cdf (RM := 1) m₃ hv₃ hlaw hαM_ne
    (by norm_num : (0 : ℝ) < 4) one_pos hcond
  have hopC_pos : 0 < P.real {x | Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) < 1} := by
    rw [hopC, show outageThresholdNoComm αM αU 1 4 1 = ωC from rfl, hωC]
    exact channelGainSqCdf_pos m₃ hv₃ (by norm_num)
  have hopN_pos : 0 < P.real {x | Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) < 1} +
      P.real {x | 1 < Real.logb 2 (1 + sinrNoComm αM αU (x ^ 2) 4 1) ∧
        Real.logb 2 (1 + sinrNoNav αM (x ^ 2) 4 1) < 1} := by
    rw [hopN, show outageThresholdNoNav αM αU 1 1 4 1 = ωN from rfl, hωN]
    exact channelGainSqCdf_pos m₃ hv₃ one_pos
  have hprinted_N_neg : (1 / 2 : ℝ) * (TauCeti.Real.erf (√(m₃ + ωN) / √(2 * v₃)) -
      TauCeti.Real.erf ((m₃ + √ωN) / √(2 * v₃))) < 0 := by
    have hm₃_gt1 : 1 < m₃ := by rw [hm₃_eq]; linarith [Real.pi_gt_three]
    have hc_pos : 0 < √(2 * v₃) := Real.sqrt_pos.2 (by positivity)
    have hlt_num : √(m₃ + ωN) < m₃ + √ωN := by
      rw [hωN, Real.sqrt_one]
      exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    have hlt_div : √(m₃ + ωN) / √(2 * v₃) < (m₃ + √ωN) / √(2 * v₃) :=
      div_lt_div_of_pos_right hlt_num hc_pos
    linarith [TauCeti.Real.strictMono_erf hlt_div]
  exact ⟨hbudget, hcond, hωC, hωN, by ring, hopC_pos, hprinted_N_neg, hopN_pos⟩

/-- Counterexample for the unnegated spatial Jacobian row and warm-start coordinate swap:
1. For `satPos = (10, 0, 0)`, `x₀ = 0`, `x = (1, 0, 0)`, `c = 1`, `dt₀ = 0`, and `dt = 2`, the
   exact pseudorange increment `directPseudorange satPos 1 x 2 - directPseudorange satPos 1 x₀ 0`
   and Fréchet derivative `pseudorangeJacobian satPos x₀ 1 (x - x₀, 2)` both equal `1` (and `-1` at
   `dt = 0`), whereas the unnegated spatial row gives `3` at `dt = 2` (equaling neither `1` nor
   `-1`) and `+1` at `dt = 0`.
2. For `priorPos = (1, 2, 3)`, the warm-start state `lsmInitialEstimate false priorPos` equals
   `![1, 2, 3, 0]`, differing from the `y`/`z`-transposed vector `![1, 3, 2, 0]`. -/
theorem erratum_navigation_jacobian_sign :
    let satPos : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 10
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let priorPos : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1 +
        (3 : ℝ) • EuclideanSpace.single 2 1
    directPseudorange satPos 1 x 0 - directPseudorange satPos 1 x₀ 0 = -1 ∧
      pseudorangeJacobian satPos x₀ 1 (x - x₀, 0) = -1 ∧
      (∑ i : Fin 3, ((satPos i - x₀ i) / dist satPos x₀) * (x i - x₀ i)) + 1 * (0 - 0) = 1 ∧
      directPseudorange satPos 1 x 2 - directPseudorange satPos 1 x₀ 0 = 1 ∧
      pseudorangeJacobian satPos x₀ 1 (x - x₀, 2) = 1 ∧
      (∑ i : Fin 3, ((satPos i - x₀ i) / dist satPos x₀) * (x i - x₀ i)) + 1 * (2 - 0) = 3 ∧
      lsmInitialEstimate false priorPos ≠ ![priorPos 0, priorPos 2, priorPos 1, 0] := by
  intro satPos x₀ x priorPos
  have hd0 : dist satPos x₀ = 10 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp [satPos]
  have hdiff_vec : satPos - x = EuclideanSpace.single 0 (9 : ℝ) := by
    ext i
    (fin_cases i <;> simp [satPos, x]); norm_num
  have hdx : dist satPos x = 9 := by
    rw [dist_eq_norm, hdiff_vec, EuclideanSpace.norm_eq]
    simp
  have h1 : directPseudorange satPos 1 x 0 - directPseudorange satPos 1 x₀ 0 = -1 := by
    rw [directPseudorange_def, directPseudorange_def, hdx, hd0]
    norm_num
  have hinner : ⟪satPos - x₀, x - x₀⟫_ℝ = 10 := by
    simp only [x₀, sub_zero, satPos, x]
    rw [EuclideanSpace.inner_single_left]
    simp
  have h2 : pseudorangeJacobian satPos x₀ 1 (x - x₀, 0) = -1 := by
    rw [pseudorangeJacobian_apply_div, hinner, hd0]
    norm_num
  have h3 : (∑ i : Fin 3, ((satPos i - x₀ i) / dist satPos x₀) * (x i - x₀ i)) +
      (1 : ℝ) * (0 - 0) = 1 := by
    simp [hd0, satPos, x₀, x, PiLp.single_apply]
  have h4 : directPseudorange satPos 1 x 2 - directPseudorange satPos 1 x₀ 0 = 1 := by
    rw [directPseudorange_def, directPseudorange_def, hdx, hd0]
    norm_num
  have h5 : pseudorangeJacobian satPos x₀ 1 (x - x₀, 2) = 1 := by
    rw [pseudorangeJacobian_apply_div, hinner, hd0]
    norm_num
  have h6 : (∑ i : Fin 3, ((satPos i - x₀ i) / dist satPos x₀) * (x i - x₀ i)) +
      (1 : ℝ) * (2 - 0) = 3 := by
    simp [hd0, satPos, x₀, x, PiLp.single_apply]
    norm_num
  have hswap : lsmInitialEstimate false priorPos ≠ ![priorPos 0, priorPos 2, priorPos 1, 0] := by
    rw [lsmInitialEstimate_false]
    intro heq
    have hval := congrFun heq 1
    simp [priorPos] at hval
  exact ⟨h1, h2, h3, h4, h5, h6, hswap⟩

end Papers.arxiv_2305_09328
