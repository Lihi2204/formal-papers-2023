module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs

import Papers.arxiv_2305_00250.ScatteringWitness
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Far-Field Asymptotics and Dihedral Equivariance of DSM Index Functions

Formalizes the unconditional far-field asymptotics of the 2D and outgoing 3D Helmholtz Green's
functions, the convergence `Φ^R(x) → Φ^∞(x)` as the measurement radius `R → ∞` (Section 2,
`C_N = 1`), the orthogonal and dihedral (`O(2)`) equivariance of the 2D Lippmann–Schwinger
scattering problem and DSM index functions on all of `ℝ²` under rotations `ℛ_φ` and reflections
`𝒮_d` (Theorem 2, Section 3.1.1), the discrete cyclic shift identity for equispaced incident
directions (Section 3.1.2), the non-injectivity of the average index function (Remark 2), and the
rotation-averaged DSM-DL reconstruction identities.

## Main declarations

* `Papers.arxiv_2305_00250.freeSpaceGreen_two_asymptotic`: unconditional `O(R^{-(3/2)})`
  far-field expansion of `freeSpaceGreen 2`.
* `Papers.arxiv_2305_00250.freeSpaceGreenOutgoing_three_asymptotic`: unconditional `O(R^{-2})`
  far-field expansion of `freeSpaceGreenOutgoing 3`.
* `Papers.arxiv_2305_00250.farFieldIndexOutgoing_asymptotic`: convergence
  `nearFieldIndexOutgoing N k R us x → farFieldIndex N k uInf x` with rate `O(1/R)` for
  `N ∈ {2, 3}` (without assuming Green's function asymptotics).
* `Papers.arxiv_2305_00250.farFieldIndex_two_asymptotic`: convergence
  `nearFieldIndex 2 k R us x → farFieldIndex 2 k uInf x` with rate `O(1/R)`.
* `Papers.arxiv_2305_00250.farFieldIndexOutgoing_asymptotic_nonvacuity`: joint non-vacuity
  witness for `N = 2` and `N = 3`.
* `Papers.arxiv_2305_00250.isLippmannSchwingerSolution_comp_linearIsometryEquiv`: invariance of
  the Lippmann–Schwinger scattered-field equation under orthogonal transformations of `ℝ^N`.
* `Papers.arxiv_2305_00250.nearFieldIndex_linearIsometryEquiv`: equivariance of the near-field
  DSM index function under orthogonal transformations for all `x ∈ ℝ^N`.
* `Papers.arxiv_2305_00250.theorem2_reflection_symmetry`: reflection symmetry
  `Φ(x; 𝒮_d(ε_r), d) = 𝒮_d(Φ(·; ε_r, d))(x)` on all of `ℝ²` (Theorem 2, first identity).
* `Papers.arxiv_2305_00250.theorem2_rotation_equivariance`: rotation equivariance
  `Φ(x; ℛ_φ(ε_r), d) = ℛ_φ(Φ(·; ε_r, R_{-φ}(d)))(x)` on all of `ℝ²` (Theorem 2, second identity).
* `Papers.arxiv_2305_00250.corollary_equispaced_rotation_equivariance`: cyclic index shift
  `Φ(x; ℛ_{φ_j}(ε_r), d_i) = ℛ_{φ_j}(Φ(·; ε_r, d_{i - j}))(x)` for `N_i` equispaced angles.
* `Papers.arxiv_2305_00250.theorem2_and_equispaced_nonvacuity`: joint non-vacuity witness for
  Theorem 2 and Eq. (26) on a concrete inhomogeneous asymmetric small-contrast 2D scatterer
  (`ε_r ≢ 1`, `u^s ≢ 0`, `Φ ≠ 0` inside `B(0, 1)`), with full orthogonal uniqueness.
* `Papers.arxiv_2305_00250.remark2_averageIndexFunction_not_injective`: non-injectivity of the
  average index function `Φ_{ave}` when `N_i ≥ 2`.
* `Papers.arxiv_2305_00250.rotationAveragedReconstruction_eq_of_equivariant`,
  `Papers.arxiv_2305_00250.twoTermRotationAveragedReconstruction_eq_of_equivariant`:
  equivariance collapse of the rotation-averaged reconstructions in eqs. (29) and (31).

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Equations (14)–(16), `\label{conver_Ind}`: far-field asymptotic expansion and
    `Φ^R(x) = Φ^∞(x) + O(1/R)`.
  * Remark 2 (lines 254–256): non-injectivity of `Φ_{ave}`.
  * Theorem 2 (`\label{sym_equa,roata_qua,thm_Rota}`, lines 305–332): reflection symmetry
    `\label{sym_equa}` and rotation equivariance `\label{roata_qua}` of `Φ(x; ε_r, d)`.
  * Equation (26) (`\label{equa26}`, lines 338–346): equispaced incident wave cyclic shift.
  * Equation (29) (`\label{average}`, lines 363–366): rotation-averaged DSM-DL reconstruction.
  * Equation (31) (lines 445–447): two-term `π`-rotation-averaged DSM-DL reconstruction.

## Formalization Notes

Equations (15)–(16) hold unconditionally in `ℝ²` (`freeSpaceGreen 2`) and for the outgoing `ℝ³`
kernel `freeSpaceGreenOutgoing 3`; see `Papers/arxiv_2305_00250/ErrataCounterexamples.lean` and
`README.md#formalization-notes` for the sign discrepancy in the literal Eq. (4) `ℝ³` formula
`freeSpaceGreen 3`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Unconditional far-field asymptotics of 2D and outgoing 3D Green's functions -/

/-- Phase Lipschitz bound `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real `a, b`. -/
private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfact : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> [push_cast; skip] <;> ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  set t : ℝ := a - b
  have hexp : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, ← Real.cos_sq_add_sin_sq (t / 2)] at this
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsq_eq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    have h1 : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 2 * (1 - Real.cos t) := by
      nlinarith [Real.cos_sq_add_sin_sq t]
    rw [h1, hcos, mul_pow, sq_abs]; ring
  rw [hsq_eq]
  have hsin : 2 * |Real.sin (t / 2)| ≤ |t| := by
    calc 2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = |t| := by rw [abs_div, abs_two]; ring
  exact pow_le_pow_left₀ (by positivity) hsin 2

/-- **2D Green's function far-field asymptotic (`dl_dsm27april23.tex`, eq. (15), `N = 2`)**:
for `k > 0` and `x ∈ ℝ²`, there exist `R₀ > ‖x‖` and `C_G ≥ 0` such that for all `R ≥ R₀` and
`ŷ ∈ 𝕊¹`,
`‖G(x, R ŷ) - (exp(i k R) / R^{1/2}) G^∞(x, ŷ)‖ ≤ (C_G / R) / R^{1/2}`. -/
theorem freeSpaceGreen_two_asymptotic {k : ℝ} (hk : 0 < k) (x : Euc 2) :
    ∃ R₀ : ℝ, ‖x‖ < R₀ ∧ ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ yHat : sphere (0 : Euc 2) 1,
        ‖freeSpaceGreen 2 k x (R • (yHat : Euc 2)) -
          (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
            ((R ^ (((2 : ℝ) - 1) / 2) : ℝ) : ℂ)) *
            farFieldGreen 2 k x yHat‖ ≤
          (C_G / R) / R ^ (((2 : ℝ) - 1) / 2) := by
  obtain ⟨R₁, hR₁, C, hC, hbd⟩ :=
    Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le hk (norm_nonneg x)
  refine ⟨max R₁ (‖x‖ + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _), C, hC,
    fun R hR yHat ↦ ?_⟩
  have hR_ge1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR_ge1
  have hxR : ‖x‖ < R := lt_of_lt_of_le (by linarith) ((le_max_right R₁ (‖x‖ + 1)).trans hR)
  have hyHat : ‖(yHat : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
  have hne : x ≠ R • (yHat : Euc 2) := fun h ↦ by
    have hn := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hyHat, mul_one] at hn
    linarith
  have hd_pos : 0 < ‖R • (yHat : Euc 2) - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hmain_conj :
      freeSpaceGreen 2 k x (R • (yHat : Euc 2)) =
        -star ((Complex.I / 4) * Complex.hankelH2Int 0 (k * ‖R • (yHat : Euc 2) - x‖)) := by
    rw [freeSpaceGreen_two hne, norm_sub_rev,
      show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
      Complex.hankelH1_intCast_ofReal 0 (mul_pos hk hd_pos)]
    simp only [star_mul, star_div₀, RCLike.star_def, Complex.conj_I, map_ofNat,
      Complex.star_hankelH2Int]
    ring
  have hfar_conj :
      (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((R ^ (((2 : ℝ) - 1) / 2) : ℝ) : ℂ)) * farFieldGreen 2 k x yHat =
        -star (((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
          Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((k * ⟪(yHat : Euc 2), x⟫_ℝ : ℝ) : ℂ))) := by
    have hpow_sqrt : R ^ (((2 : ℝ) - 1) / 2) = Real.sqrt R := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hexp_pi4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
      rw [show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hsqrt_prod :
        Real.sqrt (8 * k * Real.pi) * Real.sqrt R =
          2 * Real.sqrt 2 * Real.sqrt (k * Real.pi * R) := by
      rw [← Real.sqrt_mul (by positivity),
        show 8 * k * Real.pi * R = 4 * 2 * (k * Real.pi * R) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsqkR_ne : ((Real.sqrt (k * Real.pi * R) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hamp :
        (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) / ((Real.sqrt R : ℝ) : ℂ) =
          (1 + Complex.I) / (4 * ((Real.sqrt (k * Real.pi * R) : ℝ) : ℂ)) := by
      rw [hexp_pi4, div_div, ← Complex.ofReal_mul, hsqrt_prod]
      push_cast
      field_simp [hsq2_ne, hsqkR_ne]
      ring
    rw [farFieldGreen_two, hpow_sqrt]
    simp only [star_mul, star_div₀, star_add, star_neg, star_one, RCLike.star_def,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg]
    simp only [map_ofNat, neg_neg]
    have hinner : ⟪(yHat : Euc 2), x⟫_ℝ = ⟪x, (yHat : Euc 2)⟫_ℝ := real_inner_comm _ _
    have hphase_eq :
        Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 2)⟫_ℝ : ℂ)) =
          Complex.exp (-Complex.I * ((k * ⟪x, (yHat : Euc 2)⟫_ℝ : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have hphaseR_eq :
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) =
          Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hphase_eq, hphaseR_eq, hinner]
    calc (Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) / ((Real.sqrt R : ℝ) : ℂ)) *
          ((Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
              ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪x, (yHat : Euc 2)⟫_ℝ : ℝ) : ℂ)))
        = ((Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
              ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) / ((Real.sqrt R : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪x, (yHat : Euc 2)⟫_ℝ : ℝ) : ℂ)) := by ring
      _ = ((1 + Complex.I) / (4 * ((Real.sqrt (k * Real.pi * R) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪x, (yHat : Euc 2)⟫_ℝ : ℝ) : ℂ)) := by rw [hamp]
      _ = -(((-1 - Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k * ⟪x, (yHat : Euc 2)⟫_ℝ : ℝ) : ℂ))) := by ring
      _ = _ := by ring
  rw [hmain_conj, hfar_conj, neg_sub_neg, ← star_sub, norm_star, norm_sub_rev]
  have hle := hbd R hR_ge1 (yHat : Euc 2) x hyHat le_rfl
  refine hle.trans_eq ?_
  have hrpow : (R * R ^ (((2 : ℝ) - 1) / 2))⁻¹ = R ^ (-(3 / 2 : ℝ)) := by
    calc (R * R ^ (((2 : ℝ) - 1) / 2))⁻¹
        = (R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ))⁻¹ := by
          rw [Real.rpow_one, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num]
      _ = (R ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_add hR_pos]; norm_num
      _ = R ^ (-(3 / 2 : ℝ)) := (Real.rpow_neg hR_pos.le (3 / 2 : ℝ)).symm
  calc C * R ^ (-(3 / 2 : ℝ))
      = C * (R * R ^ (((2 : ℝ) - 1) / 2))⁻¹ := by rw [hrpow]
    _ = (C / R) / R ^ (((2 : ℝ) - 1) / 2) := by rw [← div_eq_mul_inv, div_div]

/-- **Outgoing 3D Green's function far-field asymptotic
(`dl_dsm27april23.tex`, eq. (15), `N = 3`)**: for `k > 0` and `x ∈ ℝ³`, with `R₀ = 2 ‖x‖ + 1` and
`C_G = (2 ‖x‖ + k ‖x‖²) / (4π)`, `‖G_{out}(x, R ŷ) - (exp(i k R) / R) G^∞(x, ŷ)‖ ≤ (C_G / R) / R`
for all `R ≥ R₀` and `ŷ ∈ 𝕊²`. -/
theorem freeSpaceGreenOutgoing_three_asymptotic {k : ℝ} (hk : 0 < k) (x : Euc 3) :
    ∃ R₀ : ℝ, ‖x‖ < R₀ ∧ ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ yHat : sphere (0 : Euc 3) 1,
        ‖freeSpaceGreenOutgoing 3 k x (R • (yHat : Euc 3)) -
          (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
            ((R ^ (((3 : ℝ) - 1) / 2) : ℝ) : ℂ)) *
            farFieldGreen 3 k x yHat‖ ≤
          (C_G / R) / R ^ (((3 : ℝ) - 1) / 2) := by
  refine ⟨2 * ‖x‖ + 1, by linarith [norm_nonneg x], (2 * ‖x‖ + k * ‖x‖ ^ 2) / (4 * Real.pi),
    by positivity, fun R hR yHat ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [norm_nonneg x]
  have hpow : R ^ (((3 : ℝ) - 1) / 2) = R := by
    rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]
  rw [hpow]
  have hyHat : ‖(yHat : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
  have hRy : ‖R • (yHat : Euc 3)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hyHat, mul_one]
  set d : ℝ := ‖x - R • (yHat : Euc 3)‖
  have hxR : 2 * ‖x‖ ≤ R := by linarith
  have hd_lo : R / 2 ≤ d := by
    have htri := norm_sub_norm_le (R • (yHat : Euc 3)) x
    rw [norm_sub_rev, hRy] at htri
    linarith
  have hd_pos : 0 < d := by linarith
  have hne : x ≠ R • (yHat : Euc 3) := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
  have hR_sub_d : |R - d| ≤ ‖x‖ := by
    have h1 := norm_sub_le x (R • (yHat : Euc 3))
    have h2 := norm_sub_norm_le (R • (yHat : Euc 3)) x
    rw [hRy] at h1 h2
    rw [norm_sub_rev] at h2
    change d ≤ ‖x‖ + R at h1
    change R - ‖x‖ ≤ d at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinner_abs : |⟪x, (yHat : Euc 3)⟫_ℝ| ≤ ‖x‖ := by
    simpa [hyHat] using abs_real_inner_le_norm x (yHat : Euc 3)
  set b : ℝ := R - ⟪x, (yHat : Euc 3)⟫_ℝ
  have hb_lo : R / 2 ≤ b := by linarith [(abs_le.mp hinner_abs).2]
  have hd_sub_b : |d - b| ≤ ‖x‖ ^ 2 / R := by
    have hd_sq : d ^ 2 = R ^ 2 - 2 * R * ⟪x, (yHat : Euc 3)⟫_ℝ + ‖x‖ ^ 2 := by
      dsimp [d]
      rw [norm_sub_sq_real, hRy, real_inner_smul_right]
      ring
    have hsq_diff : d ^ 2 - b ^ 2 = ‖x‖ ^ 2 - ⟪x, (yHat : Euc 3)⟫_ℝ ^ 2 := by
      rw [hd_sq]; dsimp [b]; ring
    have hinner_sq : ⟪x, (yHat : Euc 3)⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hinner_abs 2
    have hmul_nn : 0 ≤ (d - b) * (d + b) := by
      rw [show (d - b) * (d + b) = d ^ 2 - b ^ 2 by ring]
      linarith
    have hd_ge_b : 0 ≤ d - b := nonneg_of_mul_nonneg_left hmul_nn (by linarith)
    rw [abs_of_nonneg hd_ge_b, le_div_iff₀ hR_pos]
    calc (d - b) * R ≤ (d - b) * (d + b) := mul_le_mul_of_nonneg_left (by linarith) hd_ge_b
      _ = d ^ 2 - b ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ⟪x, (yHat : Euc 3)⟫_ℝ]
  have hsplit :
      freeSpaceGreenOutgoing 3 k x (R • (yHat : Euc 3)) -
          (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ)) * farFieldGreen 3 k x yHat =
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * ((1 / d - 1 / R : ℝ) : ℂ) +
            (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))) / (R : ℂ)) := by
    rw [freeSpaceGreenOutgoing_three hne, farFieldGreen_three]
    have hexp_b :
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * ((k * b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [b]
      push_cast; ring
    push_cast
    calc Complex.exp (Complex.I * ((k : ℂ) * (d : ℂ))) / (4 * (Real.pi : ℂ) * (d : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (R : ℂ) *
            (1 / (4 * (Real.pi : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ)))
        = (1 / (4 * (Real.pi : ℂ))) *
            (Complex.exp (Complex.I * ((k : ℂ) * (d : ℂ))) / (d : ℂ) -
              (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ))) / (R : ℂ)) := by
          ring
      _ = (1 / (4 * (Real.pi : ℂ))) *
            (Complex.exp (Complex.I * ((k : ℂ) * (d : ℂ))) * ((d : ℂ)⁻¹ - (R : ℂ)⁻¹) +
              (Complex.exp (Complex.I * ((k : ℂ) * (d : ℂ))) -
                Complex.exp (Complex.I * ((k : ℂ) * (b : ℂ)))) / (R : ℂ)) := by
          rw [hexp_b]; push_cast; ring
      _ = _ := by ring
  have hterm1 :
      ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * ((1 / d - 1 / R : ℝ) : ℂ)‖ ≤
        2 * ‖x‖ / R ^ 2 := by
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show (1 / d - 1 / R : ℝ) = (R - d) / (d * R) by
        field_simp [hd_pos.ne', hR_pos.ne'],
      abs_div, abs_of_pos (mul_pos hd_pos hR_pos)]
    calc |R - d| / (d * R) ≤ ‖x‖ / (d * R) :=
          div_le_div_of_nonneg_right hR_sub_d (mul_pos hd_pos hR_pos).le
      _ ≤ ‖x‖ / ((R / 2) * R) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hd_lo hR_pos.le)
      _ = 2 * ‖x‖ / R ^ 2 := by field_simp [hR_pos.ne']
  have hterm2 :
      ‖(Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))) / (R : ℂ)‖ ≤
        k * ‖x‖ ^ 2 / R ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hexp_lip :
        ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))‖ ≤ k * (‖x‖ ^ 2 / R) :=
      calc ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))‖
          ≤ |k * d - k * b| := norm_exp_I_mul_sub_le (k * d) (k * b)
        _ = k * |d - b| := by rw [← mul_sub, abs_mul, abs_of_pos hk]
        _ ≤ k * (‖x‖ ^ 2 / R) := mul_le_mul_of_nonneg_left hd_sub_b hk.le
    calc ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))‖ / R
        ≤ (k * (‖x‖ ^ 2 / R)) / R := div_le_div_of_nonneg_right hexp_lip hR_pos.le
      _ = k * ‖x‖ ^ 2 / R ^ 2 := by ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (4 * Real.pi)) *
        ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * ((1 / d - 1 / R : ℝ) : ℂ) +
          (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * b : ℝ) : ℂ))) / (R : ℂ)‖
      ≤ (1 / (4 * Real.pi)) * (2 * ‖x‖ / R ^ 2 + k * ‖x‖ ^ 2 / R ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
          (by positivity)
    _ = ((2 * ‖x‖ + k * ‖x‖ ^ 2) / (4 * Real.pi) / R) / R := by ring

/-! ### Far-field asymptotic convergence `Φ^R(x) → Φ^∞(x)` -/

/-- Uniform bound on `farFieldGreen N k x ŷ` over `ŷ ∈ 𝕊^{N-1}`. -/
private lemma farFieldGreen_bound {N : ℕ} (k : ℝ) (x : Euc N) :
    ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ yHat : sphere (0 : Euc N) 1, ‖farFieldGreen N k x yHat‖ ≤ M_G := by
  by_cases hN2 : N = 2
  · refine ⟨1 / Real.sqrt (8 * k * Real.pi), by positivity, fun yHat ↦ ?_⟩
    rw [farFieldGreen_def]
    split_ifs
    rw [norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show Complex.I * (Real.pi / 4 : ℝ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I,
      show -Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ) =
        ((-(k * ⟪x, (yHat : Euc N)⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine ⟨1 / (4 * Real.pi), by positivity, fun yHat ↦ ?_⟩
    rw [farFieldGreen_def]
    split_ifs
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      show -Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ) =
        ((-(k * ⟪x, (yHat : Euc N)⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Auxiliary remainder bound for `u^s(R ŷ) * star(G(x, R ŷ)) - u^∞(ŷ) * star(G^∞(x, ŷ))` on
`𝕊^{N-1}` under `O(1/R)` far-field asymptotics (`1 ≤ N`). -/
private lemma farField_integrand_error_bound {N : ℕ} (hN : 1 ≤ N) {R C_u C_G M_u M_G : ℝ}
    (hR : 0 < R) (hCu : 0 ≤ C_u) (hMu : 0 ≤ M_u)
    {k : ℝ} {us_R G_R uInf GInf : ℂ}
    (hus : ‖us_R - (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
        ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf‖ ≤
      (C_u / R) / R ^ (((N : ℝ) - 1) / 2))
    (hG : ‖G_R - (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
        ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)) * GInf‖ ≤
      (C_G / R) / R ^ (((N : ℝ) - 1) / 2))
    (huInf_bound : ‖uInf‖ ≤ M_u) (hGInf_bound : ‖GInf‖ ≤ M_G) :
    ‖((R ^ (N - 1) : ℝ) : ℂ) * (us_R * star G_R) - uInf * star GInf‖ ≤
      (C_u * M_G + M_u * C_G + C_u * C_G / R) / R := by
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using Nat.cast_sub hN
  set α : ℂ := Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
    ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)
  set ru : ℂ := us_R - α * uInf
  set rG : ℂ := G_R - α * GInf
  have hα_norm : ‖α‖ = (R ^ (((N : ℝ) - 1) / 2))⁻¹ := by
    rw [norm_div, show Complex.I * (k : ℂ) * (R : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), one_div]
  have hα_mul : ((R ^ (N - 1) : ℝ) : ℂ) * (α * star α) = 1 := by
    have hexp_mul :
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
          star (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ))) = 1 := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← Complex.exp_add]
      have hzero : Complex.I * (k : ℂ) * (R : ℂ) + -Complex.I * (k : ℂ) * (R : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    have hsq : R ^ (((N : ℝ) - 1) / 2) * R ^ (((N : ℝ) - 1) / 2) = R ^ (N - 1) := by
      rw [← Real.rpow_add hR, add_halves, ← hN1, Real.rpow_natCast]
    calc ((R ^ (N - 1) : ℝ) : ℂ) * (α * star α)
        = ((R ^ (N - 1) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
              star (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)))) /
              (((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ) *
                ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ))) := by
          simp only [α, star_div₀, RCLike.star_def, Complex.conj_ofReal]
          ring
      _ = ((R ^ (N - 1) : ℝ) : ℂ) *
            (1 / ((R ^ (N - 1) : ℝ) : ℂ)) := by
          rw [hexp_mul]
          congr 2
          exact_mod_cast hsq
      _ = 1 := mul_one_div_cancel (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hR.ne'))
  have hdecomp :
      ((R ^ (N - 1) : ℝ) : ℂ) * (us_R * star G_R) - uInf * star GInf =
        ((R ^ (N - 1) : ℝ) : ℂ) *
          (ru * star α * star GInf + α * uInf * star rG + ru * star rG) := by
    have hus_eq : us_R = α * uInf + ru := (add_sub_cancel _ _).symm
    have hG_eq : G_R = α * GInf + rG := (add_sub_cancel _ _).symm
    rw [hus_eq, hG_eq]
    calc ((R ^ (N - 1) : ℝ) : ℂ) * ((α * uInf + ru) * star (α * GInf + rG)) - uInf * star GInf
        = (((R ^ (N - 1) : ℝ) : ℂ) * (α * star α)) * (uInf * star GInf) - uInf * star GInf +
            ((R ^ (N - 1) : ℝ) : ℂ) *
              (ru * star α * star GInf + α * uInf * star rG + ru * star rG) := by
          simp only [star_add, star_mul]
          ring
      _ = ((R ^ (N - 1) : ℝ) : ℂ) *
            (ru * star α * star GInf + α * uInf * star rG + ru * star rG) := by
          rw [hα_mul, one_mul, sub_self, zero_add]
  rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le _)]
  have hpow_rel :
      R ^ (N - 1) * ((R ^ (((N : ℝ) - 1) / 2))⁻¹ * (R ^ (((N : ℝ) - 1) / 2))⁻¹) = 1 := by
    have hsq : R ^ (((N : ℝ) - 1) / 2) * R ^ (((N : ℝ) - 1) / 2) = R ^ (N - 1) := by
      rw [← Real.rpow_add hR, add_halves, ← hN1, Real.rpow_natCast]
    rw [← mul_inv, hsq, mul_inv_cancel₀ (pow_ne_zero _ hR.ne')]
  have htri :
      ‖ru * star α * star GInf + α * uInf * star rG + ru * star rG‖ ≤
        ‖ru‖ * ‖α‖ * ‖GInf‖ + ‖α‖ * ‖uInf‖ * ‖rG‖ + ‖ru‖ * ‖rG‖ := by
    calc ‖ru * star α * star GInf + α * uInf * star rG + ru * star rG‖
        ≤ ‖ru * star α * star GInf + α * uInf * star rG‖ + ‖ru * star rG‖ := norm_add_le _ _
      _ ≤ ‖ru * star α * star GInf‖ + ‖α * uInf * star rG‖ + ‖ru * star rG‖ := by
          gcongr
          exact norm_add_le _ _
      _ = ‖ru‖ * ‖α‖ * ‖GInf‖ + ‖α‖ * ‖uInf‖ * ‖rG‖ + ‖ru‖ * ‖rG‖ := by
          simp only [norm_mul, norm_star]
  have hru : ‖ru‖ ≤ (C_u / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹ := by
    simpa [ru, div_eq_mul_inv] using hus
  have hrG : ‖rG‖ ≤ (C_G / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹ := by
    simpa [rG, div_eq_mul_inv] using hG
  calc R ^ (N - 1) * ‖ru * star α * star GInf + α * uInf * star rG + ru * star rG‖
      ≤ R ^ (N - 1) * (‖ru‖ * ‖α‖ * ‖GInf‖ + ‖α‖ * ‖uInf‖ * ‖rG‖ + ‖ru‖ * ‖rG‖) := by
        gcongr
    _ ≤ R ^ (N - 1) *
          (((C_u / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹) * (R ^ (((N : ℝ) - 1) / 2))⁻¹ * M_G +
            (R ^ (((N : ℝ) - 1) / 2))⁻¹ * M_u * ((C_G / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹) +
            ((C_u / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹) *
              ((C_G / R) * (R ^ (((N : ℝ) - 1) / 2))⁻¹)) := by
        rw [hα_norm]
        gcongr
    _ = (R ^ (N - 1) * ((R ^ (((N : ℝ) - 1) / 2))⁻¹ * (R ^ (((N : ℝ) - 1) / 2))⁻¹)) *
          ((C_u * M_G + M_u * C_G + C_u * C_G / R) / R) := by
        ring
    _ = (C_u * M_G + M_u * C_G + C_u * C_G / R) / R := by
        rw [hpow_rel, one_mul]

private lemma farFieldIndexOutgoing_asymptotic_aux {N : ℕ} (hN : 1 ≤ N) [Nontrivial (Euc N)]
    {k R₀ C_u C_G M_u M_G : ℝ}
    (hk : 0 < k) (x : Euc N) (hxR₀ : ‖x‖ < R₀)
    (hCu : 0 ≤ C_u) (hCG : 0 ≤ C_G) (hMu : 0 ≤ M_u) (hMG : 0 ≤ M_G)
    (us : Euc N → ℂ) (uInf : sphere (0 : Euc N) 1 → ℂ)
    (huInf_meas : Measurable uInf)
    (huInf_bound : ∀ yHat : sphere (0 : Euc N) 1, ‖uInf yHat‖ ≤ M_u)
    (hGInf_bound : ∀ yHat : sphere (0 : Euc N) 1, ‖farFieldGreen N k x yHat‖ ≤ M_G)
    (hus_meas : ∀ R : ℝ, 0 < R →
      Measurable (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)))
    (hus_asymp : ∀ R : ℝ, R₀ ≤ R → ∀ yHat : sphere (0 : Euc N) 1,
      ‖us (R • (yHat : Euc N)) -
        (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf yHat‖ ≤
        (C_u / R) / R ^ (((N : ℝ) - 1) / 2))
    (hG_asymp : ∀ R : ℝ, R₀ ≤ R → ∀ yHat : sphere (0 : Euc N) 1,
      ‖freeSpaceGreenOutgoing N k x (R • (yHat : Euc N)) -
        (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)) * farFieldGreen N k x yHat‖ ≤
        (C_G / R) / R ^ (((N : ℝ) - 1) / 2)) :
    (∀ R : ℝ, R₀ ≤ R →
      |nearFieldIndexOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x -
        farFieldIndex N k uInf x| ≤
        (unitSphereArea N * (C_u * M_G + M_u * C_G + C_u * C_G / R₀)) / R) ∧
    Tendsto
      (fun R : ℝ ↦ nearFieldIndexOutgoing N k R
        (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x)
      atTop (𝓝 (farFieldIndex N k uInf x)) := by
  have hR₀ : 0 < R₀ := lt_of_le_of_lt (norm_nonneg x) hxR₀
  have hGInf_meas : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦
      star (farFieldGreen N k x yHat)) :=
    continuous_star.measurable.comp (measurable_farFieldGreen N k x)
  have hbound : ∀ R : ℝ, R₀ ≤ R →
      |nearFieldIndexOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x -
        farFieldIndex N k uInf x| ≤
        (unitSphereArea N * (C_u * M_G + M_u * C_G + C_u * C_G / R₀)) / R := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR
    have hxR : ‖x‖ < R := lt_of_lt_of_le hxR₀ hR
    have hG_meas : Measurable (fun y : sphere (0 : Euc N) R ↦
        star (freeSpaceGreenOutgoing N k x (y : Euc N))) :=
      continuous_star.measurable.comp (continuous_freeSpaceGreenOutgoing_sphere hk hxR).measurable
    have hmeas1 : Measurable (fun y : sphere (0 : Euc N) R ↦
        us (y : Euc N) * star (freeSpaceGreenOutgoing N k x (y : Euc N))) :=
      (hus_meas R hRpos).mul hG_meas
    have h1 :
        dsmOperatorOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x =
          ((unitSphereArea N : ℝ) : ℂ) *
            ∫ yHat : sphere (0 : Euc N) 1,
              ((R ^ (N - 1) : ℝ) : ℂ) *
                (us (R • (yHat : Euc N)) *
                  star (freeSpaceGreenOutgoing N k x (R • (yHat : Euc N))))
              ∂TauCeti.Probability.uniformSphereMeasure (Euc N) := by
      rw [dsmOperatorOutgoing_def, integral_sphereSurfaceMeasure hRpos hmeas1]
      simp only [coe_unitToSphere, Complex.ofReal_mul, mul_assoc]
      congr 1
      rw [← integral_const_mul]
    have hmeas2 : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦
        uInf yHat * star (farFieldGreen N k x yHat)) :=
      huInf_meas.mul hGInf_meas
    have h2 :
        (∫ yHat : sphere (0 : Euc N) 1,
          uInf yHat * star (farFieldGreen N k x yHat) ∂sphereSurfaceMeasure N 1) =
          ((unitSphereArea N : ℝ) : ℂ) *
            ∫ yHat : sphere (0 : Euc N) 1,
              uInf yHat * star (farFieldGreen N k x yHat)
              ∂TauCeti.Probability.uniformSphereMeasure (Euc N) := by
      have hid : unitToSphere 1 zero_lt_one = Homeomorph.refl (sphere (0 : Euc N) 1) := by
        ext yHat
        simp
      rw [integral_sphereSurfaceMeasure zero_lt_one hmeas2, hid]
      simp
    have hdiff_norm :
        ‖dsmOperatorOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x -
          ∫ yHat : sphere (0 : Euc N) 1,
            uInf yHat * star (farFieldGreen N k x yHat) ∂sphereSurfaceMeasure N 1‖ ≤
          (unitSphereArea N * (C_u * M_G + M_u * C_G + C_u * C_G / R₀)) / R := by
      rw [h1, h2, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (unitSphereArea_pos N).le]
      set f₁ : sphere (0 : Euc N) 1 → ℂ := fun yHat ↦
        ((R ^ (N - 1) : ℝ) : ℂ) *
          (us (R • (yHat : Euc N)) * star (freeSpaceGreenOutgoing N k x (R • (yHat : Euc N))))
      set f₂ : sphere (0 : Euc N) 1 → ℂ := fun yHat ↦
        uInf yHat * star (farFieldGreen N k x yHat)
      have hf₁_meas : Measurable f₁ := by
        have hscale : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦ unitToSphere R hRpos yHat) :=
          (unitToSphere R hRpos).continuous.measurable
        have hcomp1 : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦ us (R • (yHat : Euc N))) := by
          have hc : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦
              us (unitToSphere R hRpos yHat)) := (hus_meas R hRpos).comp hscale
          simpa only [coe_unitToSphere] using hc
        have hcomp2 : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦
            star (freeSpaceGreenOutgoing N k x (R • (yHat : Euc N)))) := by
          have hc : Measurable (fun yHat : sphere (0 : Euc N) 1 ↦
              star (freeSpaceGreenOutgoing N k x (unitToSphere R hRpos yHat))) :=
            hG_meas.comp hscale
          simpa only [coe_unitToSphere] using hc
        exact measurable_const.mul (hcomp1.mul hcomp2)
      have hf₂_meas : Measurable f₂ := huInf_meas.mul hGInf_meas
      have hf₁_int : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure (Euc N)) := by
        refine Integrable.of_bound hf₁_meas.aestronglyMeasurable
          (M_u * M_G + (C_u * M_G + M_u * C_G + C_u * C_G / R) / R)
          (Eventually.of_forall fun yHat ↦ ?_)
        have herr := farField_integrand_error_bound hN hRpos hCu hMu
          (hus_asymp R hR yHat) (hG_asymp R hR yHat) (huInf_bound yHat) (hGInf_bound yHat)
        have hmain : ‖f₂ yHat‖ ≤ M_u * M_G := by
          simp only [f₂, norm_mul, norm_star]
          exact mul_le_mul (huInf_bound yHat) (hGInf_bound yHat) (norm_nonneg _) hMu
        calc ‖f₁ yHat‖ = ‖(f₁ yHat - f₂ yHat) + f₂ yHat‖ := by ring_nf
          _ ≤ ‖f₁ yHat - f₂ yHat‖ + ‖f₂ yHat‖ := norm_add_le _ _
          _ ≤ (C_u * M_G + M_u * C_G + C_u * C_G / R) / R + M_u * M_G := add_le_add herr hmain
          _ = M_u * M_G + (C_u * M_G + M_u * C_G + C_u * C_G / R) / R := add_comm _ _
      have hf₂_int : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure (Euc N)) := by
        refine Integrable.of_bound hf₂_meas.aestronglyMeasurable (M_u * M_G)
          (Eventually.of_forall fun yHat ↦ ?_)
        simp only [f₂, norm_mul, norm_star]
        exact mul_le_mul (huInf_bound yHat) (hGInf_bound yHat) (norm_nonneg _) hMu
      rw [← integral_sub hf₁_int hf₂_int]
      have hint_bound :
          ‖∫ yHat, (f₁ yHat - f₂ yHat)
              ∂TauCeti.Probability.uniformSphereMeasure (Euc N)‖ ≤
            (C_u * M_G + M_u * C_G + C_u * C_G / R₀) / R := by
        calc ‖∫ yHat, (f₁ yHat - f₂ yHat)
                ∂TauCeti.Probability.uniformSphereMeasure (Euc N)‖
            ≤ ∫ yHat, ‖f₁ yHat - f₂ yHat‖
                ∂TauCeti.Probability.uniformSphereMeasure (Euc N) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _yHat : sphere (0 : Euc N) 1,
                (C_u * M_G + M_u * C_G + C_u * C_G / R₀) / R
                ∂TauCeti.Probability.uniformSphereMeasure (Euc N) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun yHat ↦ ?_)
              have herr := farField_integrand_error_bound hN hRpos hCu hMu
                (hus_asymp R hR yHat) (hG_asymp R hR yHat) (huInf_bound yHat) (hGInf_bound yHat)
              refine herr.trans (div_le_div_of_nonneg_right ?_ hRpos.le)
              have hdiv : C_u * C_G / R ≤ C_u * C_G / R₀ :=
                div_le_div_of_nonneg_left (mul_nonneg hCu hCG) hR₀ hR
              linarith
          _ = (C_u * M_G + M_u * C_G + C_u * C_G / R₀) / R := by
              rw [integral_const, probReal_univ, one_smul]
      calc unitSphereArea N *
            ‖∫ yHat, (f₁ yHat - f₂ yHat)
                ∂TauCeti.Probability.uniformSphereMeasure (Euc N)‖
          ≤ unitSphereArea N * ((C_u * M_G + M_u * C_G + C_u * C_G / R₀) / R) :=
            mul_le_mul_of_nonneg_left hint_bound (unitSphereArea_pos N).le
        _ = (unitSphereArea N * (C_u * M_G + M_u * C_G + C_u * C_G / R₀)) / R := by ring
    rw [nearFieldIndexOutgoing_def, farFieldIndex_def]
    exact (abs_norm_sub_norm_le _ _).trans hdiff_norm
  refine ⟨hbound, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := unitSphereArea N * (C_u * M_G + M_u * C_G + C_u * C_G / R₀)
  have hC : 0 ≤ C := mul_nonneg (unitSphereArea_pos N).le (by positivity)
  refine ⟨max R₀ (C / ε + 1), fun R hR ↦ ?_⟩
  rw [Real.dist_eq]
  have hR₀' : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR₀'
  have hR_big : C / ε < R := by
    have h1 : C / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
    linarith
  calc |nearFieldIndexOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x -
        farFieldIndex N k uInf x|
      ≤ C / R := hbound R hR₀'
    _ < ε := by
      rw [div_lt_iff₀ hRpos]
      have h2 : C < R * ε := by
        have := (div_lt_iff₀ hε).mp hR_big
        linarith
      linarith

/-- **Far-field asymptotic convergence of the outgoing near-field DSM index function**
(`\label{conver_Ind}`, `N ∈ {2, 3}`, `C_N = 1`): for `k > 0` and `x ∈ ℝ^N`, if `u^s(y)`
satisfies `u^s(y) = exp(i k ‖y‖) ‖y‖^{-(N-1)/2} (u^∞(ŷ) + O(1/‖y‖))` uniformly on `∂B(0, R)`
for `R ≥ R₁`, then there exist `R₀ ≥ R₁` and `C ≥ 0` such that
`|Φ^R(x) - Φ^∞(x)| ≤ C / R` for all `R ≥ R₀` and `Φ^R(x) → Φ^∞(x)` as `R → ∞`. -/
theorem farFieldIndexOutgoing_asymptotic {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R₁ C_u M_u : ℝ} (hk : 0 < k) (x : Euc N)
    (hCu : 0 ≤ C_u) (hMu : 0 ≤ M_u)
    (us : Euc N → ℂ) (uInf : sphere (0 : Euc N) 1 → ℂ)
    (huInf_meas : Measurable uInf)
    (huInf_bound : ∀ yHat : sphere (0 : Euc N) 1, ‖uInf yHat‖ ≤ M_u)
    (hus_meas : ∀ R : ℝ, 0 < R →
      Measurable (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)))
    (hus_asymp : ∀ R : ℝ, R₁ ≤ R → ∀ yHat : sphere (0 : Euc N) 1,
      ‖us (R • (yHat : Euc N)) -
        (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((R ^ (((N : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf yHat‖ ≤
        (C_u / R) / R ^ (((N : ℝ) - 1) / 2)) :
    ∃ R₀ ≥ R₁, ∃ C ≥ 0,
      (∀ R : ℝ, R₀ ≤ R →
        |nearFieldIndexOutgoing N k R (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x -
          farFieldIndex N k uInf x| ≤ C / R) ∧
      Tendsto
        (fun R : ℝ ↦ nearFieldIndexOutgoing N k R
          (fun y : sphere (0 : Euc N) R ↦ us (y : Euc N)) x)
        atTop (𝓝 (farFieldIndex N k uInf x)) := by
  obtain ⟨M_G, hMG, hGInf_bound⟩ := farFieldGreen_bound k x
  rcases hN with rfl | rfl
  · obtain ⟨R_G, hxR_G, C_G, hCG, hG⟩ := freeSpaceGreen_two_asymptotic hk x
    set R₀ := max R₁ R_G
    have hR₀_ge1 : R₁ ≤ R₀ := le_max_left _ _
    have hxR₀ : ‖x‖ < R₀ := lt_of_lt_of_le hxR_G (le_max_right _ _)
    have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (norm_nonneg x) hxR₀
    obtain ⟨hb, ht⟩ := farFieldIndexOutgoing_asymptotic_aux (N := 2) (by decide) hk x hxR₀
      hCu hCG hMu hMG us uInf huInf_meas huInf_bound hGInf_bound hus_meas
      (fun R hR ↦ hus_asymp R (hR₀_ge1.trans hR))
      (fun R hR yHat ↦ by
        rw [freeSpaceGreenOutgoing_two]
        exact hG R ((le_max_right R₁ R_G).trans hR) yHat)
    exact ⟨R₀, hR₀_ge1, unitSphereArea 2 * (C_u * M_G + M_u * C_G + C_u * C_G / R₀),
      mul_nonneg (unitSphereArea_pos 2).le (by positivity), hb, ht⟩
  · obtain ⟨R_G, hxR_G, C_G, hCG, hG⟩ := freeSpaceGreenOutgoing_three_asymptotic hk x
    set R₀ := max R₁ R_G
    have hR₀_ge1 : R₁ ≤ R₀ := le_max_left _ _
    have hxR₀ : ‖x‖ < R₀ := lt_of_lt_of_le hxR_G (le_max_right _ _)
    have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (norm_nonneg x) hxR₀
    obtain ⟨hb, ht⟩ := farFieldIndexOutgoing_asymptotic_aux (N := 3) (by decide) hk x hxR₀
      hCu hCG hMu hMG us uInf huInf_meas huInf_bound hGInf_bound hus_meas
      (fun R hR ↦ hus_asymp R (hR₀_ge1.trans hR))
      (fun R hR yHat ↦ hG R ((le_max_right R₁ R_G).trans hR) yHat)
    exact ⟨R₀, hR₀_ge1, unitSphereArea 3 * (C_u * M_G + M_u * C_G + C_u * C_G / R₀),
      mul_nonneg (unitSphereArea_pos 3).le (by positivity), hb, ht⟩

/-- **2D far-field asymptotic convergence (`\label{conver_Ind}`, `N = 2`, `C₂ = 1`)**:
for `k > 0` and `x ∈ ℝ²`, `nearFieldIndex 2 k R us x → farFieldIndex 2 k uInf x` at rate
`O(1 / R)`. -/
theorem farFieldIndex_two_asymptotic
    {k R₁ C_u M_u : ℝ} (hk : 0 < k) (x : Euc 2)
    (hCu : 0 ≤ C_u) (hMu : 0 ≤ M_u)
    (us : Euc 2 → ℂ) (uInf : sphere (0 : Euc 2) 1 → ℂ)
    (huInf_meas : Measurable uInf)
    (huInf_bound : ∀ yHat : sphere (0 : Euc 2) 1, ‖uInf yHat‖ ≤ M_u)
    (hus_meas : ∀ R : ℝ, 0 < R →
      Measurable (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)))
    (hus_asymp : ∀ R : ℝ, R₁ ≤ R → ∀ yHat : sphere (0 : Euc 2) 1,
      ‖us (R • (yHat : Euc 2)) -
        (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((R ^ (((2 : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf yHat‖ ≤
        (C_u / R) / R ^ (((2 : ℝ) - 1) / 2)) :
    ∃ R₀ ≥ R₁, ∃ C ≥ 0,
      (∀ R : ℝ, R₀ ≤ R →
        |nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)) x -
          farFieldIndex 2 k uInf x| ≤ C / R) ∧
      Tendsto
        (fun R : ℝ ↦ nearFieldIndex 2 k R
          (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)) x)
        atTop (𝓝 (farFieldIndex 2 k uInf x)) := by
  simpa only [nearFieldIndexOutgoing_two] using
    farFieldIndexOutgoing_asymptotic (Or.inl rfl) hk x hCu hMu us uInf huInf_meas huInf_bound
      hus_meas hus_asymp

/-- Joint non-vacuity witness for `farFieldIndexOutgoing_asymptotic` (`N = 3` and `N = 2`)
at `k = 1`, `x = e₀`, `u^∞ ≡ 1`, and outgoing spherical waves
`u^s(y) = exp(i ‖y‖) / ‖y‖^{(N-1)/2}`. -/
theorem farFieldIndexOutgoing_asymptotic_nonvacuity :
    (let x₃ : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let us₃ : Euc 3 → ℂ := fun y ↦
      if y = 0 then 0 else Complex.exp (Complex.I * (‖y‖ : ℂ)) / (‖y‖ : ℂ)
    let uInf₃ : sphere (0 : Euc 3) 1 → ℂ := fun _ ↦ 1
    uInf₃ ≠ 0 ∧ ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ R : ℝ, R₀ ≤ R →
        |nearFieldIndexOutgoing 3 1 R (fun y : sphere (0 : Euc 3) R ↦ us₃ (y : Euc 3)) x₃ -
          farFieldIndex 3 1 uInf₃ x₃| ≤ C / R) ∧
      Tendsto
        (fun R : ℝ ↦ nearFieldIndexOutgoing 3 1 R
          (fun y : sphere (0 : Euc 3) R ↦ us₃ (y : Euc 3)) x₃)
        atTop (𝓝 (farFieldIndex 3 1 uInf₃ x₃))) ∧
    (let x₂ : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
    let us₂ : Euc 2 → ℂ := fun y ↦
      if y = 0 then 0 else Complex.exp (Complex.I * (‖y‖ : ℂ)) / ((Real.sqrt ‖y‖ : ℝ) : ℂ)
    let uInf₂ : sphere (0 : Euc 2) 1 → ℂ := fun _ ↦ 1
    uInf₂ ≠ 0 ∧ ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ R : ℝ, R₀ ≤ R →
        |nearFieldIndex 2 1 R (fun y : sphere (0 : Euc 2) R ↦ us₂ (y : Euc 2)) x₂ -
          farFieldIndex 2 1 uInf₂ x₂| ≤ C / R) ∧
      Tendsto
        (fun R : ℝ ↦ nearFieldIndex 2 1 R
          (fun y : sphere (0 : Euc 2) R ↦ us₂ (y : Euc 2)) x₂)
        atTop (𝓝 (farFieldIndex 2 1 uInf₂ x₂))) := by
  constructor
  · intro x₃ us₃ uInf₃
    have hu_ne : uInf₃ ≠ 0 := fun h ↦ by
      have h0 := congrFun h ⟨x₃, by simp [x₃]⟩
      simp [uInf₃] at h0
    have hus_m : ∀ R : ℝ, 0 < R →
        Measurable (fun y : sphere (0 : Euc 3) R ↦ us₃ (y : Euc 3)) := by
      intro R hR
      have heq : (fun y : sphere (0 : Euc 3) R ↦ us₃ (y : Euc 3)) =
          fun _ ↦ Complex.exp (Complex.I * (R : ℂ)) / (R : ℂ) := by
        ext y
        have hy : ‖(y : Euc 3)‖ = R := mem_sphere_zero_iff_norm.mp y.2
        have hne : (y : Euc 3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact hR.ne')
        simp [us₃, hne, hy]
      rw [heq]; exact measurable_const
    have hus_a : ∀ R : ℝ, (2 : ℝ) ≤ R → ∀ yHat : sphere (0 : Euc 3) 1,
        ‖us₃ (R • (yHat : Euc 3)) -
          (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (R : ℂ)) /
            ((R ^ (((3 : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf₃ yHat‖ ≤
          ((0 : ℝ) / R) / R ^ (((3 : ℝ) - 1) / 2) := by
      intro R hR yHat
      have hRpos : 0 < R := by linarith
      have hy : ‖(yHat : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
      have hRy : ‖R • (yHat : Euc 3)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hRpos.le, hy, mul_one]
      have hne : R • (yHat : Euc 3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hRy]; exact hRpos.ne')
      simp [us₃, hne, hRy, uInf₃, show ((3 : ℝ) - 1) / 2 = 1 by norm_num]
    exact ⟨hu_ne, farFieldIndexOutgoing_asymptotic (Or.inr rfl) zero_lt_one x₃ le_rfl zero_le_one
      us₃ uInf₃ measurable_const (fun _ ↦ by simp [uInf₃]) hus_m hus_a⟩
  · intro x₂ us₂ uInf₂
    have hu_ne : uInf₂ ≠ 0 := fun h ↦ by
      have h0 := congrFun h ⟨x₂, by simp [x₂]⟩
      simp [uInf₂] at h0
    have hus_m : ∀ R : ℝ, 0 < R →
        Measurable (fun y : sphere (0 : Euc 2) R ↦ us₂ (y : Euc 2)) := by
      intro R hR
      have heq : (fun y : sphere (0 : Euc 2) R ↦ us₂ (y : Euc 2)) =
          fun _ ↦ Complex.exp (Complex.I * (R : ℂ)) / ((Real.sqrt R : ℝ) : ℂ) := by
        ext y
        have hy : ‖(y : Euc 2)‖ = R := mem_sphere_zero_iff_norm.mp y.2
        have hne : (y : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact hR.ne')
        simp [us₂, hne, hy]
      rw [heq]; exact measurable_const
    have hus_a : ∀ R : ℝ, (2 : ℝ) ≤ R → ∀ yHat : sphere (0 : Euc 2) 1,
        ‖us₂ (R • (yHat : Euc 2)) -
          (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (R : ℂ)) /
            ((R ^ (((2 : ℝ) - 1) / 2) : ℝ) : ℂ)) * uInf₂ yHat‖ ≤
          ((0 : ℝ) / R) / R ^ (((2 : ℝ) - 1) / 2) := by
      intro R hR yHat
      have hRpos : 0 < R := by linarith
      have hy : ‖(yHat : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp yHat.2
      have hRy : ‖R • (yHat : Euc 2)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hRpos.le, hy, mul_one]
      have hne : R • (yHat : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (by rw [hRy]; exact hRpos.ne')
      have hsq : R ^ (((2 : ℝ) - 1) / 2) = Real.sqrt R := by
        rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      simp [us₂, hne, hRy, uInf₂, hsq]
    exact ⟨hu_ne, farFieldIndex_two_asymptotic zero_lt_one x₂ le_rfl zero_le_one
      us₂ uInf₂ measurable_const (fun _ ↦ by simp [uInf₂]) hus_m hus_a⟩

/-! ### Orthogonal equivariance of Lippmann–Schwinger solutions and DSM index functions -/

/-- Orthogonal equivariance of the Lippmann–Schwinger integral equation: for any linear isometry
equivalence `T : Euc N ≃ₗᵢ[ℝ] Euc N`, `u^s` solves the Lippmann–Schwinger equation for medium
`ε_r` and incident plane wave direction `T⁻¹ d` if and only if `x ↦ u^s(T⁻¹ x)` solves it for
medium `x ↦ ε_r(T⁻¹ x)` and incident plane wave direction `d`. -/
theorem isLippmannSchwingerSolution_comp_linearIsometryEquiv {N : ℕ} (k : ℝ)
    (T : Euc N ≃ₗᵢ[ℝ] Euc N) (εr : Euc N → ℝ) (d : Euc N) (us : Euc N → ℂ) :
    IsLippmannSchwingerSolution k εr (incidentPlaneWave k (T.symm d)) us ↔
      IsLippmannSchwingerSolution k (fun x ↦ εr (T.symm x)) (incidentPlaneWave k d)
        (fun x ↦ us (T.symm x)) := by
  have hinner : ∀ y : Euc N, ⟪T y, d⟫_ℝ = ⟪y, T.symm d⟫_ℝ := by
    intro y
    calc ⟪T y, d⟫_ℝ = ⟪T y, T (T.symm d)⟫_ℝ := by rw [T.apply_symm_apply]
      _ = ⟪y, T.symm d⟫_ℝ := T.inner_map_map y (T.symm d)
  have hwave : ∀ y : Euc N,
      incidentPlaneWave k d (T y) = incidentPlaneWave k (T.symm d) y := by
    intro y
    simp only [incidentPlaneWave_def, hinner]
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hkernel : ∀ (x y : Euc N),
      freeSpaceGreen N k x (T y) *
          inducedCurrentDensity (fun z ↦ εr (T.symm z))
            (incidentPlaneWave k d + fun z ↦ us (T.symm z)) (T y) =
        freeSpaceGreen N k (T.symm x) y *
          inducedCurrentDensity εr (incidentPlaneWave k (T.symm d) + us) y := by
    intro x y
    have hG : freeSpaceGreen N k x (T y) = freeSpaceGreen N k (T.symm x) y := by
      calc freeSpaceGreen N k x (T y) = freeSpaceGreen N k (T (T.symm x)) (T y) := by
            rw [T.apply_symm_apply]
        _ = freeSpaceGreen N k (T.symm x) y := freeSpaceGreen_linearIsometryEquiv k T _ _
    simp only [hG, inducedCurrentDensity_def, Pi.add_apply,
      LinearIsometryEquiv.symm_apply_apply, hwave]
  simp_rw [isLippmannSchwingerSolution_def]
  constructor
  · intro h x
    obtain ⟨hint, heq⟩ := h (T.symm x)
    have hint_comp :
        Integrable
          (fun y : Euc N ↦
            freeSpaceGreen N k x y *
              inducedCurrentDensity (fun z ↦ εr (T.symm z))
                (incidentPlaneWave k d + fun z ↦ us (T.symm z)) y)
          volume := by
      rw [← hmp.integrable_comp_emb T.toHomeomorph.measurableEmbedding]
      convert hint using 1
      ext y
      exact hkernel x y
    refine ⟨hint_comp, ?_⟩
    rw [heq]
    congr 1
    rw [← hmp.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
      (g := fun y : Euc N ↦ freeSpaceGreen N k x y *
        inducedCurrentDensity (fun z ↦ εr (T.symm z))
          (incidentPlaneWave k d + fun z ↦ us (T.symm z)) y)]
    congr 1
    ext y
    exact (hkernel x y).symm
  · intro h z
    obtain ⟨hint, heq⟩ := h (T z)
    have hint_orig :
        Integrable
          (fun y : Euc N ↦
            freeSpaceGreen N k z y *
              inducedCurrentDensity εr (incidentPlaneWave k (T.symm d) + us) y)
          volume := by
      have hint' := (hmp.integrable_comp_emb T.toHomeomorph.measurableEmbedding).mpr hint
      convert hint' using 1
      ext y
      simpa using (hkernel (T z) y).symm
    refine ⟨hint_orig, ?_⟩
    have hTz := heq
    rw [LinearIsometryEquiv.symm_apply_apply] at hTz
    rw [hTz]
    congr 1
    rw [← hmp.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
      (g := fun y : Euc N ↦ freeSpaceGreen N k (T z) y *
        inducedCurrentDensity (fun w ↦ εr (T.symm w))
          (incidentPlaneWave k d + fun w ↦ us (T.symm w)) y)]
    congr 1
    ext y
    have hk' := hkernel (T z) y
    rw [LinearIsometryEquiv.symm_apply_apply] at hk'
    exact hk'

/-- Orthogonal equivariance of the near-field DSM index function: for `k > 0`, any linear isometry
equivalence `T : Euc N ≃ₗᵢ[ℝ] Euc N`, and any evaluation point `x ∈ ℝ^N`, if
`us_T(y) = us(T⁻¹ y)` on `∂B(0, R)`, then `Φ(x; us_T) = Φ(T⁻¹ x; us)`. -/
theorem nearFieldIndex_linearIsometryEquiv {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (T : Euc N ≃ₗᵢ[ℝ] Euc N) (us : sphere (0 : Euc N) R → ℂ)
    (hus_meas : Measurable us) (x : Euc N) :
    nearFieldIndex N k R
      (fun y : sphere (0 : Euc N) R ↦
        us ⟨T.symm (y : Euc N), by simp⟩) x =
      nearFieldIndex N k R us (T.symm x) := by
  rw [nearFieldIndex_def, nearFieldIndex_def]
  congr 1
  rw [dsmOperator_def, dsmOperator_def]
  set e : sphere (0 : Euc N) R → sphere (0 : Euc N) R :=
    Subtype.map T fun y hy ↦ by
      simp only [mem_sphere_iff_norm, sub_zero, norm_map] at hy ⊢; exact hy
  have he_meas : Measurable e := T.continuous.measurable.subtype_map _
  have hmap := linearIsometryEquiv_map_sphereSurfaceMeasure (N := N) R T
  have hG_meas : Measurable (fun y : sphere (0 : Euc N) R ↦
      star (freeSpaceGreen N k x (y : Euc N))) :=
    continuous_star.measurable.comp (measurable_freeSpaceGreen_sphere hk x)
  calc ∫ y : sphere (0 : Euc N) R,
        us ⟨T.symm (y : Euc N), by simp⟩ *
          star (freeSpaceGreen N k x (y : Euc N))
        ∂sphereSurfaceMeasure N R
      = ∫ y : sphere (0 : Euc N) R,
          us ⟨T.symm (y : Euc N), by simp⟩ *
            star (freeSpaceGreen N k x (y : Euc N))
          ∂((sphereSurfaceMeasure N R).map e) := by rw [hmap]
    _ = ∫ z : sphere (0 : Euc N) R,
          us ⟨T.symm (T (z : Euc N)), by simp⟩ *
            star (freeSpaceGreen N k x (T (z : Euc N)))
          ∂sphereSurfaceMeasure N R := by
        rw [integral_map he_meas.aemeasurable]
        · rfl
        · have h1 : Measurable (fun y : sphere (0 : Euc N) R ↦
              us ⟨T.symm (y : Euc N), by simp⟩) :=
            hus_meas.comp
              (T.symm.continuous.measurable.subtype_map fun _ hy ↦ by
                simp only [mem_sphere_iff_norm, sub_zero, norm_map] at hy ⊢
                exact hy)
          exact (h1.mul hG_meas).aestronglyMeasurable
    _ = ∫ z : sphere (0 : Euc N) R,
          us z * star (freeSpaceGreen N k (T.symm x) (z : Euc N))
          ∂sphereSurfaceMeasure N R := by
        congr 1
        ext z
        have hz : (⟨T.symm (T (z : Euc N)), by simp⟩ : sphere (0 : Euc N) R) = z :=
          Subtype.ext (T.symm_apply_apply (z : Euc N))
        have hG : freeSpaceGreen N k x (T (z : Euc N)) =
            freeSpaceGreen N k (T.symm x) (z : Euc N) := by
          calc freeSpaceGreen N k x (T (z : Euc N))
              = freeSpaceGreen N k (T (T.symm x)) (T (z : Euc N)) := by
                rw [T.apply_symm_apply]
            _ = freeSpaceGreen N k (T.symm x) (z : Euc N) :=
                freeSpaceGreen_linearIsometryEquiv k T _ _
        rw [hz, hG]

/-! ### Theorem 2: Reflection symmetry and rotation equivariance -/

/-- **Theorem 2, Part 1** — Reflection symmetry of the 2D DSM index function:
for `k > 0`, a unit incident direction `d ∈ ℝ²` (`‖d‖ = 1`), and any `x ∈ ℝ²`, if `u^s` and
`u^s_{refl}` are the scattered fields solving the Lippmann–Schwinger equation for `(ε_r, d)` and
`(𝒮_d(ε_r), d)` (with uniqueness for `(𝒮_d(ε_r), d)`), then
`Φ(x; 𝒮_d(ε_r), d) = 𝒮_d(Φ(·; ε_r, d))(x)`. -/
theorem theorem2_reflection_symmetry {k R : ℝ} (hk : 0 < k) (d : Euc 2) (hd : ‖d‖ = 1)
    (εr : Euc 2 → ℝ) (us usRefl : Euc 2 → ℂ)
    (hus : IsLippmannSchwingerSolution k εr (incidentPlaneWave k d) us)
    (husRefl : IsLippmannSchwingerSolution k (reflectOp d hd εr) (incidentPlaneWave k d) usRefl)
    (huniq : ∀ v₁ v₂ : Euc 2 → ℂ,
      IsLippmannSchwingerSolution k (reflectOp d hd εr) (incidentPlaneWave k d) v₁ →
      IsLippmannSchwingerSolution k (reflectOp d hd εr) (incidentPlaneWave k d) v₂ →
      v₁ = v₂)
    (hus_meas : Measurable (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)))
    (x : Euc 2) :
    nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRefl (y : Euc 2)) x =
      reflectOp d hd
        (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2))) x := by
  let T := reflectEquiv d hd
  have hd_fix : T.symm d = d := by
    change (reflectEquiv d hd).symm d = d
    rw [reflectEquiv_symm]
    exact reflectEquiv_self d hd
  have hεr : (fun z ↦ εr (T.symm z)) = reflectOp d hd εr := by
    ext z
    simp [T, reflectOp_apply]
  have hus_refl_sol :
      IsLippmannSchwingerSolution k (reflectOp d hd εr) (incidentPlaneWave k d)
        (fun z ↦ us (T.symm z)) := by
    rw [← hεr]
    refine (isLippmannSchwingerSolution_comp_linearIsometryEquiv k T εr d us).mp ?_
    rwa [hd_fix]
  have heq_us : usRefl = fun z ↦ us (T.symm z) := huniq usRefl _ husRefl hus_refl_sol
  rw [heq_us, reflectOp_apply]
  simpa [T, reflectEquiv_symm] using
    nearFieldIndex_linearIsometryEquiv hk T
      (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)) hus_meas x

/-- **Theorem 2, Part 2** — Rotation equivariance of the 2D DSM index
function: for `k > 0`, any rotation angle `φ ∈ ℝ`, incident direction `d ∈ ℝ²`, and any `x ∈ ℝ²`,
if `u^s` and `u^s_{rot}` are the scattered fields solving the Lippmann–Schwinger equation for
`(ε_r, R_{-φ}(d))` and `(ℛ_φ(ε_r), d)` (with uniqueness for `(ℛ_φ(ε_r), d)`), then
`Φ(x; ℛ_φ(ε_r), d) = ℛ_φ(Φ(·; ε_r, R_{-φ}(d)))(x)`. -/
theorem theorem2_rotation_equivariance {k R : ℝ} (hk : 0 < k) (φ : ℝ) (d : Euc 2)
    (εr : Euc 2 → ℝ) (us usRot : Euc 2 → ℂ)
    (hus : IsLippmannSchwingerSolution k εr (incidentPlaneWave k (rotationEquiv (-φ) d)) us)
    (husRot : IsLippmannSchwingerSolution k (rotationOp φ εr) (incidentPlaneWave k d) usRot)
    (huniq : ∀ v₁ v₂ : Euc 2 → ℂ,
      IsLippmannSchwingerSolution k (rotationOp φ εr) (incidentPlaneWave k d) v₁ →
      IsLippmannSchwingerSolution k (rotationOp φ εr) (incidentPlaneWave k d) v₂ →
      v₁ = v₂)
    (hus_meas : Measurable (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)))
    (x : Euc 2) :
    nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRot (y : Euc 2)) x =
      rotationOp φ
        (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2))) x := by
  let T := rotationEquiv φ
  have hεr : (fun z ↦ εr (T.symm z)) = rotationOp φ εr := by
    ext z
    simp [T, rotationOp_apply]
  have hus_rot_sol :
      IsLippmannSchwingerSolution k (rotationOp φ εr) (incidentPlaneWave k d)
        (fun z ↦ us (T.symm z)) := by
    rw [← hεr]
    refine (isLippmannSchwingerSolution_comp_linearIsometryEquiv k T εr d us).mp ?_
    simpa [T] using hus
  have heq_us : usRot = fun z ↦ us (T.symm z) := huniq usRot _ husRot hus_rot_sol
  rw [heq_us, rotationOp_apply]
  simpa [T] using
    nearFieldIndex_linearIsometryEquiv hk T
      (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)) hus_meas x

/-! ### Discrete cyclic data augmentation and Remark 2 -/

/-- Rotating the `i`-th equispaced direction `d_i` by `-φ_j` yields `d_{i - j}` in `Fin N_i`. -/
theorem rotationEquiv_neg_equispacedDirection {N_i : ℕ} [NeZero N_i] (i j : Fin N_i) :
    rotationEquiv (-discreteRotationAngle N_i j) (equispacedDirection N_i i) =
      equispacedDirection N_i (i - j) := by
  have hN : (N_i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_i)
  have hmod : ((i - j : Fin N_i) : ℕ) = ((i : ℕ) + (N_i - (j : ℕ))) % N_i := by
    rw [Fin.sub_def, Nat.add_comm (N_i - (j : ℕ)) (i : ℕ)]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (i : ℕ) + (N_i - (j : ℕ)) =
      N_i * q + ((i - j : Fin N_i) : ℕ) := by
    refine ⟨((i : ℕ) + (N_i - (j : ℕ))) / N_i, ?_⟩
    rw [hmod]
    exact (Nat.div_add_mod _ _).symm
  have hj_le : (j : ℕ) ≤ N_i := j.2.le
  have hangle :
      2 * Real.pi * (i : ℝ) / (N_i : ℝ) + -discreteRotationAngle N_i j =
        2 * Real.pi * ((i - j : Fin N_i) : ℝ) / (N_i : ℝ) + ((q - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hsub_cast : ((N_i - (j : ℕ) : ℕ) : ℝ) = (N_i : ℝ) - (j : ℝ) := Nat.cast_sub hj_le
    have hq_real : (i : ℝ) + ((N_i : ℝ) - (j : ℝ)) =
        (N_i : ℝ) * (q : ℝ) + ((i - j : Fin N_i) : ℝ) := by
      rw [← hsub_cast]
      exact_mod_cast hq
    rw [discreteRotationAngle_def]
    calc 2 * Real.pi * (i : ℝ) / (N_i : ℝ) + -(2 * Real.pi * (j : ℝ) / (N_i : ℝ))
        = (2 * Real.pi * ((i : ℝ) + ((N_i : ℝ) - (j : ℝ))) -
            (N_i : ℝ) * (2 * Real.pi)) / (N_i : ℝ) := by
          field_simp [hN]
          ring
      _ = (2 * Real.pi * ((N_i : ℝ) * (q : ℝ) + ((i - j : Fin N_i) : ℝ)) -
            (N_i : ℝ) * (2 * Real.pi)) / (N_i : ℝ) := by
          rw [hq_real]
      _ = 2 * Real.pi * ((i - j : Fin N_i) : ℝ) / (N_i : ℝ) +
            ((q - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          field_simp [hN]
          ring
  rw [equispacedDirection_def, rotationEquiv_unitVector, hangle, equispacedDirection_def]
  ext idx
  fin_cases idx
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.cos_add_int_mul_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sin_add_int_mul_two_pi]

/-- **Equation (26)** — Cyclic index-function augmentation identity for `N_i`
equispaced incident plane waves: rotating the medium by `φ_j = 2π j / N_i` transforms the `i`-th
index function into `ℛ_{φ_j}` applied to the `(i - j)`-th unrotated index function on `ℝ²`. -/
theorem corollary_equispaced_rotation_equivariance {N_i : ℕ} [NeZero N_i]
    {k R : ℝ} (hk : 0 < k) (i j : Fin N_i) (εr : Euc 2 → ℝ) (us usRot : Euc 2 → ℂ)
    (hus : IsLippmannSchwingerSolution k εr
      (incidentPlaneWave k (equispacedDirection N_i (i - j))) us)
    (husRot : IsLippmannSchwingerSolution k (rotationOp (discreteRotationAngle N_i j) εr)
      (incidentPlaneWave k (equispacedDirection N_i i)) usRot)
    (huniq : ∀ v₁ v₂ : Euc 2 → ℂ,
      IsLippmannSchwingerSolution k (rotationOp (discreteRotationAngle N_i j) εr)
        (incidentPlaneWave k (equispacedDirection N_i i)) v₁ →
      IsLippmannSchwingerSolution k (rotationOp (discreteRotationAngle N_i j) εr)
        (incidentPlaneWave k (equispacedDirection N_i i)) v₂ →
      v₁ = v₂)
    (hus_meas : Measurable (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)))
    (x : Euc 2) :
    nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRot (y : Euc 2)) x =
      rotationOp (discreteRotationAngle N_i j)
        (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2))) x := by
  refine theorem2_rotation_equivariance hk (discreteRotationAngle N_i j)
    (equispacedDirection N_i i) εr us usRot ?_ husRot huniq hus_meas x
  rwa [rotationEquiv_neg_equispacedDirection i j]

/-- Joint non-vacuity witness for Theorem 2 (`theorem2_reflection_symmetry`,
`theorem2_rotation_equivariance`) and Eq. (26) (`corollary_equispaced_rotation_equivariance`) on a
concrete inhomogeneous asymmetric small-contrast 2D scatterer `ε_r` supported inside `B(0, 1)`,
proving unconditional orthogonal uniqueness across all transformed media `T(ε_r)` and all fields
`v₁, v₂ : Euc 2 → ℂ`, genuine scattered-field existence, non-vanishing `u^s ≠ 0` and
`nearFieldIndex ≠ 0` inside `B(0, 1)`, and Theorem 2 / Eq. (26) equivariance at `x = !₂[3, 4]`. -/
theorem theorem2_and_equispaced_nonvacuity :
    let k : ℝ := 1
    let R : ℝ := 2
    let d : Euc 2 := !₂[1, 0]
    let x : Euc 2 := !₂[3, 4]
    let hd : ‖d‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [d]
    (0 < k ∧ ‖d‖ = 1 ∧ R < ‖x‖) ∧
      ∃ (εr : Euc 2 → ℝ) (us usRefl usRotPre usRot usEqPre usEqRot : Euc 2 → ℂ),
        (∀ y ∉ Metric.ball (0 : Euc 2) 1, εr y = 1) ∧
        (∃ y ∈ Metric.ball (0 : Euc 2) 1, 1 < εr y) ∧
        reflectOp d hd εr ≠ εr ∧
        rotationOp (Real.pi / 3) εr ≠ εr ∧
        rotationOp (discreteRotationAngle 4 2) εr ≠ εr ∧
        us ≠ 0 ∧ usRefl ≠ 0 ∧ usRotPre ≠ 0 ∧ usRot ≠ 0 ∧ usEqPre ≠ 0 ∧ usEqRot ≠ 0 ∧
        (∃ x₀ ∈ Metric.ball (0 : Euc 2) 1,
          nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2)) x₀ ≠ 0) ∧
        IsLippmannSchwingerSolution k εr (incidentPlaneWave k d) us ∧
        IsLippmannSchwingerSolution k (reflectOp d hd εr) (incidentPlaneWave k d) usRefl ∧
        IsLippmannSchwingerSolution k εr
          (incidentPlaneWave k (rotationEquiv (-(Real.pi / 3)) d)) usRotPre ∧
        IsLippmannSchwingerSolution k (rotationOp (Real.pi / 3) εr)
          (incidentPlaneWave k d) usRot ∧
        IsLippmannSchwingerSolution k εr
          (incidentPlaneWave k (equispacedDirection 4 (1 - 2))) usEqPre ∧
        IsLippmannSchwingerSolution k (rotationOp (discreteRotationAngle 4 2) εr)
          (incidentPlaneWave k (equispacedDirection 4 1)) usEqRot ∧
        (∀ (T : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (ui v₁ v₂ : Euc 2 → ℂ),
          IsLippmannSchwingerSolution k (fun z ↦ εr (T.symm z)) ui v₁ →
          IsLippmannSchwingerSolution k (fun z ↦ εr (T.symm z)) ui v₂ →
          v₁ = v₂) ∧
        nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRefl (y : Euc 2)) x =
          reflectOp d hd
            (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ us (y : Euc 2))) x ∧
        nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRot (y : Euc 2)) x =
          rotationOp (Real.pi / 3)
            (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usRotPre (y : Euc 2))) x ∧
        nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usEqRot (y : Euc 2)) x =
          rotationOp (discreteRotationAngle 4 2)
            (nearFieldIndex 2 k R (fun y : sphere (0 : Euc 2) R ↦ usEqPre (y : Euc 2))) x := by
  intro k R d x hd
  have hx_norm : ‖x‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [x]; norm_num
  obtain ⟨εr, hsupp, hinhom, hrefl_ne, hrot3_ne, hrotpi_ne, huniq, hexist, hnontriv⟩ :=
    exists_inhomogeneous_small_contrast_witness
  obtain ⟨us, hus_cont, hus_bd, hus_sol⟩ := hexist (LinearIsometryEquiv.refl ℝ (Euc 2)) d
  have hus_sol' : IsLippmannSchwingerSolution k εr (incidentPlaneWave k d) us := hus_sol
  obtain ⟨hus_ne, x₀, hx₀_ball, hx₀_ne⟩ := hnontriv d hd us hus_cont hus_bd hus_sol'
  let Trefl := reflectEquiv d hd
  obtain ⟨usRefl, _, _, husRefl_sol0⟩ := hexist Trefl d
  have hεr_refl : (fun z ↦ εr (Trefl.symm z)) = reflectOp d hd εr := by
    ext z; simp [Trefl, reflectOp_apply]
  have husRefl_sol : IsLippmannSchwingerSolution k (reflectOp d hd εr)
      (incidentPlaneWave k d) usRefl := by
    simpa [hεr_refl] using husRefl_sol0
  have husRefl_eq : usRefl = fun z ↦ us (Trefl.symm z) := by
    refine huniq Trefl (incidentPlaneWave 1 d) usRefl (fun z ↦ us (Trefl.symm z)) husRefl_sol0 ?_
    refine (isLippmannSchwingerSolution_comp_linearIsometryEquiv 1 Trefl εr d us).mp ?_
    have hfix : Trefl.symm d = d := by
      change (reflectEquiv d hd).symm d = d
      rw [reflectEquiv_symm]
      exact reflectEquiv_self d hd
    rwa [hfix]
  have husRefl_ne : usRefl ≠ 0 := fun h0 ↦ hus_ne (funext fun z ↦ by
    have := congrFun h0 (Trefl z)
    simpa [husRefl_eq] using this)
  let φ₃ : ℝ := Real.pi / 3
  let Trot := rotationEquiv φ₃
  obtain ⟨usRotPre, husRotPre_cont, husRotPre_bd, husRotPre_sol0⟩ :=
    hexist (LinearIsometryEquiv.refl ℝ (Euc 2)) (rotationEquiv (-φ₃) d)
  have husRotPre_sol :
      IsLippmannSchwingerSolution k εr (incidentPlaneWave k (rotationEquiv (-φ₃) d)) usRotPre :=
    husRotPre_sol0
  have hd_rotPre : ‖rotationEquiv (-φ₃) d‖ = 1 := by
    rw [(rotationEquiv (-φ₃)).norm_map d, hd]
  obtain ⟨husRotPre_ne, _⟩ :=
    hnontriv (rotationEquiv (-φ₃) d) hd_rotPre usRotPre husRotPre_cont husRotPre_bd husRotPre_sol
  obtain ⟨usRot, _, _, husRot_sol0⟩ := hexist Trot d
  have hεr_rot : (fun z ↦ εr (Trot.symm z)) = rotationOp φ₃ εr := by
    ext z; simp [Trot, rotationOp_apply]
  have husRot_sol :
      IsLippmannSchwingerSolution k (rotationOp φ₃ εr) (incidentPlaneWave k d) usRot := by
    simpa [hεr_rot] using husRot_sol0
  have husRot_eq : usRot = fun z ↦ usRotPre (Trot.symm z) := by
    refine huniq Trot (incidentPlaneWave 1 d) usRot (fun z ↦ usRotPre (Trot.symm z)) husRot_sol0 ?_
    refine (isLippmannSchwingerSolution_comp_linearIsometryEquiv 1 Trot εr d usRotPre).mp ?_
    simpa [Trot, rotationEquiv_symm] using husRotPre_sol
  have husRot_ne : usRot ≠ 0 := fun h0 ↦ husRotPre_ne (funext fun z ↦ by
    have := congrFun h0 (Trot z)
    simpa [husRot_eq] using this)
  let φπ : ℝ := discreteRotationAngle 4 2
  let Teq := rotationEquiv φπ
  obtain ⟨usEqPre, husEqPre_cont, husEqPre_bd, husEqPre_sol0⟩ :=
    hexist (LinearIsometryEquiv.refl ℝ (Euc 2)) (equispacedDirection 4 (1 - 2))
  have husEqPre_sol :
      IsLippmannSchwingerSolution k εr (incidentPlaneWave k (equispacedDirection 4 (1 - 2)))
        usEqPre :=
    husEqPre_sol0
  have hd_eqPre : ‖equispacedDirection 4 (1 - 2)‖ = 1 := norm_equispacedDirection 4 (1 - 2)
  obtain ⟨husEqPre_ne, _⟩ :=
    hnontriv (equispacedDirection 4 (1 - 2)) hd_eqPre usEqPre husEqPre_cont husEqPre_bd husEqPre_sol
  obtain ⟨usEqRot, _, _, husEqRot_sol0⟩ := hexist Teq (equispacedDirection 4 1)
  have hεr_eq : (fun z ↦ εr (Teq.symm z)) = rotationOp φπ εr := by
    ext z; simp [Teq, rotationOp_apply]
  have husEqRot_sol :
      IsLippmannSchwingerSolution k (rotationOp φπ εr)
        (incidentPlaneWave k (equispacedDirection 4 1)) usEqRot := by
    simpa [hεr_eq] using husEqRot_sol0
  have husEqRot_eq : usEqRot = fun z ↦ usEqPre (Teq.symm z) := by
    refine huniq Teq (incidentPlaneWave 1 (equispacedDirection 4 1)) usEqRot
      (fun z ↦ usEqPre (Teq.symm z)) husEqRot_sol0 ?_
    refine (isLippmannSchwingerSolution_comp_linearIsometryEquiv 1 Teq εr
      (equispacedDirection 4 1) usEqPre).mp ?_
    have hdir : Teq.symm (equispacedDirection 4 1) = equispacedDirection 4 (1 - 2) := by
      change (rotationEquiv φπ).symm (equispacedDirection 4 1) = equispacedDirection 4 (1 - 2)
      rw [rotationEquiv_symm]
      exact rotationEquiv_neg_equispacedDirection 1 2
    rwa [hdir]
  have husEqRot_ne : usEqRot ≠ 0 := fun h0 ↦ husEqPre_ne (funext fun z ↦ by
    have := congrFun h0 (Teq z)
    simpa [husEqRot_eq] using this)
  have hrefl := theorem2_reflection_symmetry (k := k) (R := R) zero_lt_one d hd εr us usRefl
    hus_sol' husRefl_sol
    (fun v₁ v₂ hv₁ hv₂ ↦ huniq Trefl _ v₁ v₂ (by rwa [hεr_refl]) (by rwa [hεr_refl]))
    (hus_cont.comp continuous_subtype_val).measurable x
  have hrot := theorem2_rotation_equivariance (k := k) (R := R) zero_lt_one φ₃ d εr usRotPre
    usRot husRotPre_sol husRot_sol
    (fun v₁ v₂ hv₁ hv₂ ↦ huniq Trot _ v₁ v₂ (by rwa [hεr_rot]) (by rwa [hεr_rot]))
    (husRotPre_cont.comp continuous_subtype_val).measurable x
  have heq26 := corollary_equispaced_rotation_equivariance (N_i := 4) (k := k) (R := R)
    zero_lt_one 1 2 εr usEqPre usEqRot husEqPre_sol husEqRot_sol
    (fun v₁ v₂ hv₁ hv₂ ↦ huniq Teq _ v₁ v₂ (by rwa [hεr_eq]) (by rwa [hεr_eq]))
    (husEqPre_cont.comp continuous_subtype_val).measurable x
  refine ⟨⟨zero_lt_one, hd, by rw [hx_norm]; norm_num [R]⟩,
    εr, us, usRefl, usRotPre, usRot, usEqPre, usEqRot,
    hsupp, hinhom, hrefl_ne, hrot3_ne, hrotpi_ne,
    hus_ne, husRefl_ne, husRotPre_ne, husRot_ne, husEqPre_ne, husEqRot_ne,
    ⟨x₀, hx₀_ball, hx₀_ne⟩,
    hus_sol', husRefl_sol, husRotPre_sol, husRot_sol, husEqPre_sol, husEqRot_sol,
    huniq, hrefl, hrot, heq26⟩

/-- **Remark 2 (lines 254–256)**: for `N_i ≥ 2` incident waves, passing from the multi-channel
tuple `(Φ_p)_{p : Fin N_i}` to the average index function `Φ_{ave}` is not injective. -/
theorem remark2_averageIndexFunction_not_injective {N N_i : ℕ} (hN : 2 ≤ N_i) :
    ¬ Function.Injective (averageIndexFunction (N := N) N_i) := by
  intro hinj
  let i₀ : Fin N_i := ⟨0, by omega⟩
  let i₁ : Fin N_i := ⟨1, by omega⟩
  have hne_idx : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let Φ₁ : Fin N_i → Euc N → ℝ := fun p _ ↦ if p = i₀ then 1 else 0
  let Φ₂ : Fin N_i → Euc N → ℝ := fun p _ ↦ if p = i₁ then 1 else 0
  have have_eq : averageIndexFunction N_i Φ₁ = averageIndexFunction N_i Φ₂ := by
    ext x
    simp [averageIndexFunction_def, Φ₁, Φ₂]
  have hΦ_eq := hinj have_eq
  have h0 := congrFun (congrFun hΦ_eq i₀) 0
  simp [Φ₁, Φ₂, hne_idx] at h0

/-- **Rotation-averaged DSM-DL reconstruction (`\label{average}`, eq. (29))**: if a network
`𝒢_Θ` commutes with cyclic channel shifts and spatial rotations `ℛ_{φ_j}`, the rotation-averaged
reconstruction equals the single-pass reconstruction `𝒢_Θ(Φ^d_{ε_r})`. -/
theorem rotationAveragedReconstruction_eq_of_equivariant {N_i : ℕ} [NeZero N_i]
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (augmentedChannels : Fin N_i → (Fin N_i → Euc 2 → ℝ))
    (hequiv : ∀ j : Fin N_i,
      rotationOp (-discreteRotationAngle N_i j) (net (augmentedChannels j)) =
        net (augmentedChannels 0)) :
    rotationAveragedReconstruction N_i net augmentedChannels = net (augmentedChannels 0) := by
  ext x
  rw [rotationAveragedReconstruction_def]
  simp only [hequiv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (N_i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_i)
  rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- **Two-term `π`-rotation-averaged DSM-DL reconstruction (`dl_dsm27april23.tex`, eq. (31))**:
if `𝒢_Θ` satisfies `ℛ_π(𝒢_Θ(Φ_{ℛ_π(ε_r)})) = 𝒢_Θ(Φ_{ε_r})`, then the two-term average equals
`𝒢_Θ(Φ_{ε_r})`. -/
theorem twoTermRotationAveragedReconstruction_eq_of_equivariant {N_i : ℕ}
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (channels0 channelsPi : Fin N_i → Euc 2 → ℝ)
    (hequiv : rotationOp Real.pi (net channelsPi) = net channels0) :
    twoTermRotationAveragedReconstruction N_i net channels0 channelsPi = net channels0 := by
  ext x
  rw [twoTermRotationAveragedReconstruction_def, hequiv]
  ring

end Papers.arxiv_2305_00250
