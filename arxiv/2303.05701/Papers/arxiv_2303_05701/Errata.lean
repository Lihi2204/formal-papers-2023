module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05701.Algorithm

import Mathlib.Analysis.Matrix.Order

/-!
# Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

This module establishes:
1. A concrete, non-degenerate intended-domain witness (`K = 3 ≠ N = 2`, blocked LoS `F = 0`,
   active IRS gain `‖b_l‖ = 2 > 1`, UPA steering vector `steeringVector 2 1`, and 4-ary quantized
   phase-shift vector `u ∈ Ω_4^2`) jointly satisfying `IsActiveIrsGain`, `IsP1Feasible`,
   `IsP3Feasible`, `0 < SNR_c`, `0 < SNR_r`, `0 < SNR_T`, and PSD kernel conditions.
2. Explicit Lean counterexamples and dimension-mismatch checks for the compiled source
discrepancies in
   `ICASSP_2023.tex` (`arXiv:2303.05701v1`).

## Main declarations

- `witnessSteering`, `witnessGain`, `witnessPhase`, `witnessF`, `witnessH`, `witnessG`,
  `witnessP`, `witnessRD`, `activeIrsIsac_joint_nonvacuity`: joint non-vacuity on a genuine
  non-degenerate active-IRS ISAC configuration.
- `erratum_upa_steering_norm_ne`: UPA `a_x ⊗ a_x` dimension mismatch when `L_x ≠ L_y`
  (`ICASSP_2023.tex:105`).
- `erratum_polyphaseSetLiteral_missing_one`, `erratum_polyphaseSet_two_not_subset_three`:
  literal `Ψ_M` excluding zero phase (`\eqref{ST1}`, `ICASSP_2023.tex:113`) and level vs bit-depth
  constellation inclusion (`ICASSP_2023.tex:472`).
- `erratum_commChannel_nonSquare`: non-square `F ∈ ℂ^{3 × 2}` NLoS channel (`134,136`).
- `erratum_tildeOmega_missing_conjTranspose`: unconjugated `(2,2)` corner `F̃ Q̂ F̃` failing
  nonnegativity and `SNR_c` (`\eqref{St10}`, `\eqref{eq:tran}`, `186,216`).
- `erratum_kron_vec_dim_mismatch`, `erratum_penalty_missing_trace`: spurious `\vec` and
  missing `\Tr{\cdot}` in the Frobenius penalty (`\eqref{St6}`, `312,313,322`).
- `erratum_hatOmega_not_posDef_at_maxEigenvalue`: `\hat{Ω}` at `λ_M = λ_max(\breve{Ω})` is PSD
  but never positive definite (`323`).
- `erratum_calE_quadForm_offset`, `erratum_calK_quadForm_offset`: `2 τ` / `2 \breve{τ}` `(2,2)`
  block offsets (`\eqref{St18}`, `\eqref{St19}`, `\eqref{St22}`, `358,369,396`).
- `erratum_powerIterStepB_strict_power_loss`, `erratum_powerIterStepP_strict_power_loss`:
  strict power loss under pre-truncation normalization (`\eqref{St20}`, `\eqref{St26}`, `376,440`).
- `erratum_marli_zero_params_not_unimodular`: `ν_1 = ν_2 = 0` retaining non-unit amplitude
  (`412-415`).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_05701

/-! ### 1. Non-Degenerate Active-IRS ISAC Joint Non-Vacuity Witness (`K = 3, N = 2, L = 2`) -/

section NonVacuityWitness

/-- Concrete `2 × 1` UPA steering vector at Nyquist spacing `d = 0.5 λ`, `(θ_h, θ_v) = (0, π/2)`,
yielding `![1, -1]`. -/
def witnessSteering : Fin 2 × Fin 1 → ℂ :=
  steeringVector 2 1 (1 / 2) 1 0 (Real.pi / 2)

/-- Concrete active IRS gain vector with uniform gain `2` (`‖b_l‖ = 2 > 1`). -/
def witnessGain : Fin 2 × Fin 1 → ℂ :=
  fun _ ↦ 2

/-- Concrete 4-ary polyphase vector `(1, j) ∈ Ω_4^{2 × 1}`. -/
def witnessPhase : Fin 2 × Fin 1 → ℂ :=
  fun p ↦ if p.1.1 = 0 then 1 else Complex.I

/-- Blocked LoS direct channel matrix `F = 0 ∈ ℂ^{3 × 2}` (`Fig. 1`, `K = 3 ≠ N = 2`). -/
def witnessF : Matrix (Fin 3) (Fin 2) ℂ :=
  0

/-- IRS-to-users NLoS channel matrix `H ∈ ℂ^{3 × (2 × 1)}`. -/
def witnessH : Matrix (Fin 3) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun i p ↦ if i.1 = 0 ∧ p.1.1 = 0 then 1 else 0

/-- DFBS-to-IRS NLoS channel matrix `G ∈ ℂ^{(2 × 1) × 2}`. -/
def witnessG : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
  Matrix.of fun p j ↦ if p.1.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- DFBS precoder matrix `P ∈ ℂ^{2 × 3}` (`‖P‖_F^2 = 1`). -/
def witnessP : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ if i.1 = 0 ∧ k.1 = 0 then 1 else 0

/-- Target DFBS transmit covariance `R_D = P Pᴴ ∈ ℂ^{2 × 2}`. -/
def witnessRD : Matrix (Fin 2) (Fin 2) ℂ :=
  txCovariance witnessP

private lemma witnessGain_active : IsActiveIrsGain witnessGain := by
  rw [isActiveIrsGain_iff]
  intro l
  norm_num [witnessGain]

private lemma witnessGain_normSq : ‖WithLp.toLp 2 witnessGain‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [witnessGain, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num

private lemma witnessPhase_mem : witnessPhase ∈ polyphaseSet (Fin 2 × Fin 1) 4 := by
  rw [mem_polyphaseSet_iff]
  intro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · refine ⟨0, mem_quantizedPhaseSet_iff.mpr ⟨0, by norm_num, by simp⟩, ?_⟩
    simp [witnessPhase]
  · refine ⟨Real.pi / 2, mem_quantizedPhaseSet_iff.mpr ⟨1, by norm_num, by ring⟩, ?_⟩
    simp [witnessPhase, mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]

private lemma witnessP_normSq : ‖witnessP‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_euclidNormSq_vec, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.vec_eq_uncurry,
    Function.uncurry_apply_pair, witnessP, Matrix.of_apply]
  norm_num

private lemma witness_commChannel_apply_zero :
    commChannelMatrix witnessF witnessH witnessG
      (irsResponseVector witnessGain witnessPhase) 0 0 = 2 := by
  rw [commChannelMatrix_def, Matrix.add_apply, witnessF, Matrix.zero_apply, zero_add,
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, witnessH, witnessG, witnessGain, witnessPhase]

private lemma witness_radarTarget_apply_zero :
    radarTargetMatrix 1 witnessSteering witnessG
      (irsResponseVector witnessGain witnessPhase) 0 0 = 4 := by
  rw [radarTargetMatrix_def]
  simp only [one_smul, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
    Pi.mul_apply, irsResponseVector_apply, witnessG, Matrix.of_apply, witnessGain, witnessPhase,
    witnessSteering, steeringVector_apply, steeringAxis_apply]
  simp
  norm_num

private lemma snrComm_witness_pos :
    0 < snrComm 1
      (commChannelMatrix witnessF witnessH witnessG
        (irsResponseVector witnessGain witnessPhase))
      witnessP := by
  rw [snrComm_eq_frobenius_norm_sq]
  have hnorm : 0 < ‖commChannelMatrix witnessF witnessH witnessG
      (irsResponseVector witnessGain witnessPhase) * witnessP‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h0
    have hentry : (commChannelMatrix witnessF witnessH witnessG
        (irsResponseVector witnessGain witnessPhase) * witnessP) 0 0 = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : commChannelMatrix witnessF witnessH witnessG
          (irsResponseVector witnessGain witnessPhase) 0 0 = 2 := witness_commChannel_apply_zero
      simp [witnessP, h1]
    rw [hentry, Matrix.zero_apply] at h00
    exact two_ne_zero h00
  rw [inv_one, one_mul]
  exact sq_pos_of_pos hnorm

private lemma snrRadar_witness_pos :
    0 < snrRadar 1
      (radarTargetMatrix 1 witnessSteering witnessG
        (irsResponseVector witnessGain witnessPhase))
      witnessP := by
  rw [snrRadar_eq_frobenius_norm_sq]
  have hnorm : 0 < ‖radarTargetMatrix 1 witnessSteering witnessG
      (irsResponseVector witnessGain witnessPhase) * witnessP‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℂ ↦ M 0 0) h0
    have hentry : (radarTargetMatrix 1 witnessSteering witnessG
        (irsResponseVector witnessGain witnessPhase) * witnessP) 0 0 = 4 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : radarTargetMatrix 1 witnessSteering witnessG
          (irsResponseVector witnessGain witnessPhase) 0 0 = 4 := witness_radarTarget_apply_zero
      simp [witnessP, h1]
    rw [hentry, Matrix.zero_apply] at h00
    norm_num at h00
  rw [inv_one, one_mul]
  exact sq_pos_of_pos hnorm

/-- **Joint intended-domain non-vacuity**: on a non-degenerate active-IRS ISAC configuration
(`K = 3 ≠ N = 2`, `L = 2 × 1`, `M = 4`, blocked LoS `F = 0`, active gain `‖b_l‖ = 2 > 1`),
`IsActiveIrsGain`, `IsP1Feasible`, `IsP3Feasible`, strict positivity of `SNR_c`, `SNR_r`, `SNR_T`,
and positive semidefiniteness of `checkOmega` and `checkZ` all hold simultaneously. -/
theorem activeIrsIsac_joint_nonvacuity :
    IsActiveIrsGain witnessGain ∧
      witnessPhase ∈ polyphaseSet (Fin 2 × Fin 1) 4 ∧
      witnessRD.IsHermitian ∧ witnessRD.PosSemidef ∧
      IsP1Feasible 4 witnessRD 1 8 witnessGain witnessPhase witnessP ∧
      IsP3Feasible witnessRD 1 1 witnessP ∧
      0 < snrComm 1
        (commChannelMatrix witnessF witnessH witnessG
          (irsResponseVector witnessGain witnessPhase))
        witnessP ∧
      0 < snrRadar 1
        (radarTargetMatrix 1 witnessSteering witnessG
          (irsResponseVector witnessGain witnessPhase))
        witnessP ∧
      0 < snrTotalOfParams (1 / 2) 1 1 1 witnessSteering witnessF witnessH witnessG
        witnessGain witnessPhase witnessP ∧
      (checkOmega (1 / 2) 1 1 1 witnessSteering witnessF witnessH witnessG witnessP
        (irsResponseVector witnessGain witnessPhase)).PosSemidef ∧
      (checkZ (Fin 3) (1 / 2) 1 1
        (radarTargetMatrix 1 witnessSteering witnessG
          (irsResponseVector witnessGain witnessPhase))
        (commChannelMatrix witnessF witnessH witnessG
          (irsResponseVector witnessGain witnessPhase))).PosSemidef := by
  have hRD_psd : witnessRD.PosSemidef := txCovariance_posSemidef witnessP
  have hP1 : IsP1Feasible 4 witnessRD 1 8 witnessGain witnessPhase witnessP := by
    rw [isP1Feasible_iff]
    exact ⟨(txCovariance_def witnessP).symm, witnessP_normSq, witnessGain_normSq,
      witnessPhase_mem⟩
  have hP3 : IsP3Feasible witnessRD 1 1 witnessP := by
    rw [isP3Feasible_iff]
    refine ⟨?_, witnessP_normSq⟩
    have hsub : witnessP * witnessPᴴ - witnessRD = 0 := by
      rw [witnessRD, txCovariance_def, sub_self]
    rw [hsub, norm_zero]
    norm_num
  have hC := snrComm_witness_pos
  have hR := snrRadar_witness_pos
  have hT : 0 < snrTotalOfParams (1 / 2) 1 1 1 witnessSteering witnessF witnessH witnessG
      witnessGain witnessPhase witnessP := by
    rw [snrTotalOfParams_def, snrTotal_def]
    linarith
  have hOm := checkOmega_posSemidef (β := 1 / 2) (σrSq := 1) (σcSq := 1) (by norm_num)
    (by norm_num) zero_le_one zero_le_one 1 witnessSteering witnessF witnessH witnessG witnessP
    (irsResponseVector witnessGain witnessPhase)
  have hZ := checkZ_posSemidef (Fin 3) (β := 1 / 2) (σrSq := 1) (σcSq := 1) (by norm_num)
    (by norm_num) zero_le_one zero_le_one
    (radarTargetMatrix 1 witnessSteering witnessG
      (irsResponseVector witnessGain witnessPhase))
    (commChannelMatrix witnessF witnessH witnessG
      (irsResponseVector witnessGain witnessPhase))
  exact ⟨witnessGain_active, witnessPhase_mem, hRD_psd.isHermitian, hRD_psd, hP1, hP3,
    hC, hR, hT, hOm, hZ⟩

end NonVacuityWitness

/-! ### 2. Compiled-Source Discrepancy Counterexamples (`ICASSP_2023.tex`) -/

/-- **Erratum (`ICASSP_2023.tex:105`)**: when `0 < L_x` and `L_x ≠ L_y`, the printed Kronecker
formula `a_x ⊗ a_x` has squared Euclidean norm `L_x^2` whereas the `L_x × L_y` UPA steering vector
`steeringVector Lx Ly d lam θh θv` has squared Euclidean norm `L_x L_y ≠ L_x^2`. -/
theorem erratum_upa_steering_norm_ne {Lx Ly : ℕ} (hLx : 0 < Lx) (hne : Lx ≠ Ly)
    (d lam θh θv : ℝ) :
    ‖WithLp.toLp 2 (steeringVector Lx Lx d lam θh θv)‖ ^ 2 ≠
      ‖WithLp.toLp 2 (steeringVector Lx Ly d lam θh θv)‖ ^ 2 := by
  have hnorm : ∀ m n : ℕ, ‖WithLp.toLp 2 (steeringVector m n d lam θh θv)‖ ^ 2 =
      ((m * n : ℕ) : ℝ) := fun m n ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have ht : ∀ p : Fin m × Fin n,
        ‖(WithLp.toLp 2 (steeringVector m n d lam θh θv)) p‖ ^ 2 = 1 := fun p ↦ by
      change ‖steeringVector m n d lam θh θv p‖ ^ 2 = 1
      rw [norm_steeringVector_apply, one_pow]
    rw [Finset.sum_congr rfl fun p _ ↦ ht p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hnorm Lx Lx, hnorm Lx Ly]
  exact_mod_cast (mul_left_cancel_iff_of_pos hLx).ne.mpr hne

/-- **Erratum (`ICASSP_2023.tex:113`, `\eqref{ST1}`)**: for every `M > 0`, the zero-phase vector
`fun _ : Fin 1 ↦ 1` lies in `polyphaseSet (Fin 1) M`, whereas the paper's literal set
`polyphaseSetLiteral` (`Ψ_M = {1, 2π/M, ..., 2π(M-1)/M}`) omits `1` since every literal angle lies
strictly in `(0, 2π)`. -/
theorem erratum_polyphaseSetLiteral_missing_one {M : ℕ} (hM : 0 < M) :
    (fun _ : Fin 1 ↦ (1 : ℂ)) ∈ polyphaseSet (Fin 1) M ∧
      (fun _ : Fin 1 ↦ (1 : ℂ)) ∉ polyphaseSetLiteral (Fin 1) M := by
  refine ⟨?_, ?_⟩
  · rw [mem_polyphaseSet_iff]
    intro _
    exact ⟨0, zero_mem_quantizedPhaseSet hM, by simp⟩
  · rw [mem_polyphaseSetLiteral_iff]
    intro hlit
    rcases hlit 0 with ⟨ω, hω, h1⟩
    rw [mem_quantizedPhaseSetLiteral_iff] at hω
    have hlt0 : 0 < ω := by
      rcases hω with rfl | ⟨k, hk1, _, rfl⟩
      · exact zero_lt_one
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        positivity
    have hlt2pi : ω < 2 * Real.pi := by
      rcases hω with rfl | ⟨k, _, hkM, rfl⟩
      · linarith [Real.two_le_pi]
      · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hklt : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hkM
        calc 2 * Real.pi * (k : ℝ) / (M : ℝ)
            < 2 * Real.pi * (M : ℝ) / (M : ℝ) := by gcongr
          _ = 2 * Real.pi := by field_simp [hMpos.ne']
    have hexp : Complex.exp (Complex.I * (ω : ℂ)) = Complex.exp 0 := by
      simpa using h1.symm
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, zero_mul, Complex.I_im,
      Complex.ofReal_re, one_mul, add_zero, Complex.im_ofNat, Complex.re_ofNat,
      Complex.intCast_im, Complex.intCast_re, mul_zero, Complex.mul_re, mul_one,
      zero_add, sub_zero] at him
    have hn0 : 0 < n := by
      by_contra hle
      have hnr : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hle)
      have hpos2pi : 0 ≤ 2 * Real.pi := by positivity
      have : ω ≤ 0 := by
        rw [him]
        exact mul_nonpos_of_nonpos_of_nonneg hnr hpos2pi
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have : 2 * Real.pi ≤ ω := by
      rw [him]
      nlinarith [Real.two_le_pi]
    linarith

/-- **Erratum (`ICASSP_2023.tex:472`)**: increasing `M` arbitrarily (e.g. `2 → 3`) need not enlarge
`polyphaseSet ι M`, since `-1` lies in `Ω_2^1` but not `Ω_3^1` (inclusion holds when the level
count multiplies by `r > 0`, as in increasing bit depth `b ↦ b + 1`). -/
theorem erratum_polyphaseSet_two_not_subset_three :
    (fun _ : Fin 1 ↦ (-1 : ℂ)) ∈ polyphaseSet (Fin 1) 2 ∧
      (fun _ : Fin 1 ↦ (-1 : ℂ)) ∉ polyphaseSet (Fin 1) 3 := by
  refine ⟨?_, ?_⟩
  · rw [mem_polyphaseSet_iff]
    intro _
    refine ⟨Real.pi, mem_quantizedPhaseSet_iff.mpr ⟨1, by norm_num, by ring⟩, ?_⟩
    simp [mul_comm Complex.I]
  · intro h3
    rcases (mem_polyphaseSet_iff.mp h3) 0 with ⟨ω, hω, hneg1⟩
    rcases mem_quantizedPhaseSet_iff.mp hω with ⟨k, hk3, rfl⟩
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (3 : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      calc Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (3 : ℝ) : ℝ) : ℂ))
          = -1 := by simpa using hneg1.symm
        _ = Complex.exp (Complex.I * (Real.pi : ℂ)) := by simp [mul_comm Complex.I]
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, zero_mul, Complex.I_im,
      Complex.ofReal_re, one_mul, add_zero, Complex.add_im, Complex.im_ofNat, Complex.re_ofNat,
      Complex.intCast_im, Complex.intCast_re, mul_zero, Complex.mul_re, zero_add,
      sub_zero] at him
    have hk_eq : (2 * (k : ℝ) / 3 : ℝ) = 1 + 2 * (n : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at him ⊢
      linarith
    have hmod : 2 * (k : ℤ) = 3 * (1 + 2 * n) := by
      have hcast : ((2 * (k : ℤ) : ℤ) : ℝ) = ((3 * (1 + 2 * n) : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    omega

/-- **Erratum (`ICASSP_2023.tex:134,136`)**: for `K = 3 ≠ N = 2`, the conformable channel
`commChannelMatrix witnessF witnessH witnessG (irsResponseVector witnessGain witnessPhase)` lives
in `Matrix (Fin 3) (Fin 2) ℂ` (of entry cardinality `6`), whereas square `N × N` has cardinality
`4 ≠ 6`. -/
theorem erratum_commChannel_nonSquare :
    commChannelMatrix witnessF witnessH witnessG
        (irsResponseVector witnessGain witnessPhase) 0 0 = 2 ∧
      Fintype.card (Fin 3 × Fin 2) ≠ Fintype.card (Fin 2 × Fin 2) := by
  exact ⟨witness_commChannel_apply_zero, by decide⟩

/-- **Erratum (`ICASSP_2023.tex:186,216`, `\eqref{St10}`, `\eqref{eq:tran}`)**: omitting `ᴴ` on the
first factor of `F̃ Q̂ F̃` replaces `star (tildeF F) ⬝ᵥ (hatQ κ P *ᵥ tildeF F)` by
`tildeF F ⬝ᵥ (hatQ κ P *ᵥ tildeF F)`. For `F = !![I]` (`K = N = L = μ = 1`, `H = 0`, `G = 0`,
`P = 1`, `σ_c^2 = 1`), the true `snrComm` and `tildeOmega` quadratic form equal `1`, whereas the
unconjugated `(2,2)` corner and quadratic form equal `-1 < 0`. -/
theorem erratum_tildeOmega_missing_conjTranspose :
    let F : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let G : Matrix (Fin 1) (Fin 1) ℂ := 0
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let v : Fin 1 → ℂ := 0
    let tildeOmegaLit : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ :=
      Matrix.fromBlocks (tildeQ H G P) (Matrix.replicateCol Unit (alphaVec F H G P))
        (Matrix.replicateRow Unit (star (alphaVec F H G P)))
        (Matrix.of fun _ _ ↦ tildeF F ⬝ᵥ (hatQ (Fin 1) P *ᵥ tildeF F))
    snrComm 1 (commChannelMatrix F H G v) P = 1 ∧
      (star (barVec v) ⬝ᵥ (tildeOmega 1 F H G P *ᵥ barVec v)).re = 1 ∧
      (star (barVec v) ⬝ᵥ (tildeOmegaLit *ᵥ barVec v)).re = -1 := by
  intro F H G P v tildeOmegaLit
  have hQ1 : hatQ (Fin 1) P = (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
    rw [hatQ_def]
    simp [P]
  have hsnr : snrComm 1 (commChannelMatrix F H G v) P = 1 := by
    rw [snrComm_def, commChannelMatrix_def]
    simp [H, G, P, F, Matrix.trace, Matrix.mul_apply]
  have hrepaired : (star (barVec v) ⬝ᵥ (tildeOmega 1 F H G P *ᵥ barVec v)).re = 1 := by
    rw [← snrComm_eq_quadForm, hsnr]
  have hlit : (star (barVec v) ⬝ᵥ (tildeOmegaLit *ᵥ barVec v)).re = -1 := by
    have hdot : star (barVec v) ⬝ᵥ (tildeOmegaLit *ᵥ barVec v) =
        tildeF F ⬝ᵥ (hatQ (Fin 1) P *ᵥ tildeF F) := by
      simp [tildeOmegaLit, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v, barVec_inl,
        barVec_inr, H, G]
    have hcorner : tildeF F ⬝ᵥ (hatQ (Fin 1) P *ᵥ tildeF F) = -1 := by
      rw [hQ1, Matrix.one_mulVec]
      simp only [tildeF_def, dotProduct, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair,
        Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply, F, Complex.I_mul_I]
    rw [hdot, hcorner]
    simp
  exact ⟨hsnr, hrepaired, hlit⟩

/-- **Erratum (`ICASSP_2023.tex:312,322`, `\eqref{St6}`)**: for `K = 1` and `N = 2`, the Kronecker
product `I_K ⊗ vec(P Pᴴ)` (modeled with `Matrix.replicateCol Unit (P * Pᴴ).vec`) has dimension
`4 × 1` rather than the `(KN) × (KN)` (`2 × 2`) shape of `breveOmega`. -/
theorem erratum_kron_vec_dim_mismatch :
    Fintype.card (Fin 1 × (Fin 2 × Fin 2)) ≠ Fintype.card (Fin 1 × Fin 2) ∧
      Fintype.card (Fin 1 × Unit) ≠ Fintype.card (Fin 1 × Fin 2) := by
  decide

/-- **Erratum (`ICASSP_2023.tex:313`)**: in the expansion of `‖P Pᴴ - R_D‖_F^2`, the constant
term is `Tr(R_Dᴴ R_D) = ‖R_D‖_F^2` rather than the matrix `R_Dᴴ R_D`. On the non-degenerate
active-IRS witness (`P = witnessP`, `R_D = witnessRD`, `P_T = 1 > 0`), `‖R_D‖_F^2 = 1` whereas
`(R_Dᴴ * R_D) 1 1 = 0 ≠ 1` (and on `P = R_D = I_2`, `P_T = 2`, `‖R_D‖_F^2 = 2` while each
diagonal entry of `R_Dᴴ * R_D` is `1 ≠ 2`). -/
theorem erratum_penalty_missing_trace :
    ‖witnessRD‖ ^ 2 = 1 ∧ (witnessRDᴴ * witnessRD) 1 1 = 0 := by
  have hRD : ‖witnessRD‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_euclidNormSq_vec, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.vec_eq_uncurry,
      Function.uncurry_apply_pair, witnessRD, txCovariance_def, witnessP, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_three]
    norm_num
  have hdiag : (witnessRDᴴ * witnessRD) 1 1 = 0 := by
    simp [witnessRD, txCovariance_def, witnessP, Matrix.mul_apply]
  exact ⟨hRD, hdiag⟩

/-- **Erratum (`ICASSP_2023.tex:323`)**: for every nonempty `μ` and `ν`, setting `λ_M` to the
exact maximum eigenvalue of `\breve{Ω}` yields a `PosSemidef` matrix `hatOmega` that is **not**
positive definite (`hatOmega` has a zero eigenvalue whenever `R_D` is Hermitian). -/
theorem erratum_hatOmega_not_posDef_at_maxEigenvalue {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] [Nonempty μ] [Nonempty ν]
    (β σrSq σcSq lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ}
    (hRD : RD.IsHermitian) (P : Matrix ν μ ℂ) :
    let hB := breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P
    (hatOmega β σrSq σcSq hB.maxEigenvalue lam γ R C RD P).PosSemidef ∧
      ¬ (hatOmega β σrSq σcSq hB.maxEigenvalue lam γ R C RD P).PosDef := by
  intro hB
  refine ⟨hatOmega_posSemidef_of_maxEigenvalue_le β σrSq σcSq hB.maxEigenvalue lam γ R C hRD P
    le_rfl, ?_⟩
  intro hpd
  rcases hB.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨i₀, hi₀⟩
  have hconj : (hatOmega β σrSq σcSq hB.maxEigenvalue lam γ R C RD P) =
      Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((hB.maxEigenvalue - hB.eigenvalues i : ℝ) : ℂ)) := by
    rw [hatOmega_def]
    have hdiag : Matrix.diagonal (fun i : μ × ν ↦
        ((hB.maxEigenvalue - hB.eigenvalues i : ℝ) : ℂ)) =
        (hB.maxEigenvalue : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
          Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [sub_eq_add_neg]
      · simp [hij]
    rw [hdiag, map_sub, map_smul, map_one, ← hB.spectral_theorem]
  rw [hconj, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe),
    Matrix.posDef_diagonal_iff] at hpd
  have hpos := hpd i₀
  rw [hi₀, sub_self, Complex.ofReal_zero] at hpos
  exact lt_irrefl (0 : ℂ) hpos

/-- **Erratum (`ICASSP_2023.tex:358,369`, `\eqref{St18}`, `\eqref{St19}`)**: on the active-IRS
ISAC witness (`IsActiveIrsGain witnessGain`, `P_{IRS} = 8`, `P_T = 1`, `β = 1/2`, `τ = 1`,
`λ' = λ_max(\check{Ω}^{(1)})`), the paper's literal `calE` (with `(2,2)` entry `2 τ P_{IRS}`)
differs from `regLagrangianB_obj` by `2 τ = 2`, whereas `calEExact` matches it identically. -/
theorem erratum_calE_quadForm_offset :
    let lam' := (checkOmega1_isHermitian (1 / 2) 1 1 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessGain witnessPhase).maxEigenvalue
    regLagrangianB_obj (1 / 2) 1 1 lam' 1 1 witnessSteering witnessF witnessH witnessG
      witnessP witnessPhase witnessGain witnessGain ≠
      (star (barBarVec witnessGain) ⬝ᵥ
        (calE (1 / 2) 1 1 lam' 1 8 1 witnessSteering witnessF witnessH witnessG witnessP
          witnessPhase witnessGain *ᵥ barBarVec witnessGain)).re ∧
    regLagrangianB_obj (1 / 2) 1 1 lam' 1 1 witnessSteering witnessF witnessH witnessG
      witnessP witnessPhase witnessGain witnessGain =
      (star (barBarVec witnessGain) ⬝ᵥ
        (calEExact (1 / 2) 1 1 lam' 1 8 1 witnessSteering witnessF witnessH witnessG witnessP
          witnessPhase witnessGain *ᵥ barBarVec witnessGain)).re := by
  intro lam'
  have h1 := regLagrangianB_eq_calE_quadForm_add (1 / 2) 1 1 lam' 1 8 1 witnessSteering witnessF
    witnessH witnessG witnessP witnessPhase witnessGain_normSq witnessGain_normSq
  have h2 := regLagrangianB_eq_calEExact_quadForm (1 / 2) 1 1 lam' 1 8 1 witnessSteering witnessF
    witnessH witnessG witnessP witnessPhase witnessGain_normSq witnessGain_normSq
  exact ⟨by rw [h1]; linarith, h2⟩

/-- **Erratum (`ICASSP_2023.tex:396`, `\eqref{St22}`)**: on the active-IRS ISAC witness
(`IsActiveIrsGain witnessGain`, `witnessPhase ∈ Ω_4^{2×1}`, `P_T = 1`, `β = 1/2`, `\breve{τ} = 1`,
`λ_u = λ_max(\check{Ω}^{(2)})`, and `\breve{λ} = λ_max(\mathcal{K}_0)` so `calK.PosSemidef`),
the paper's literal `calK` (with `(2,2)` entry `\breve{λ} - 2 \breve{τ} L`) differs from
`\breve{λ} (L + 2) - regLagrangianU_obj` by `2 \breve{τ} = 2`, whereas `calKExact` matches it
identically. -/
theorem erratum_calK_quadForm_offset :
    let lamU := (checkOmega2_isHermitian (1 / 2) 1 1 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessGain witnessPhase).maxEigenvalue
    let breveLam := (calKPre_isHermitian (1 / 2) 1 1 lamU 1 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessGain witnessPhase).maxEigenvalue
    (calK (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering witnessF witnessH witnessG witnessP
      witnessGain witnessPhase).PosSemidef ∧
    (star (barBarVec witnessPhase) ⬝ᵥ
      (calK (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering witnessF witnessH witnessG witnessP
        witnessGain witnessPhase *ᵥ barBarVec witnessPhase)).re ≠
      breveLam * ((Fintype.card (Fin 2 × Fin 1) : ℝ) + 2) -
        regLagrangianU_obj (1 / 2) 1 1 lamU 1 1 witnessSteering witnessF witnessH witnessG
          witnessP witnessGain witnessPhase witnessPhase ∧
    (star (barBarVec witnessPhase) ⬝ᵥ
      (calKExact (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering witnessF witnessH witnessG witnessP
        witnessGain witnessPhase *ᵥ barBarVec witnessPhase)).re =
      breveLam * ((Fintype.card (Fin 2 × Fin 1) : ℝ) + 2) -
        regLagrangianU_obj (1 / 2) 1 1 lamU 1 1 witnessSteering witnessF witnessH witnessG
          witnessP witnessGain witnessPhase witnessPhase := by
  intro lamU breveLam
  have hu : ∀ l : Fin 2 × Fin 1, ‖witnessPhase l‖ = 1 :=
    norm_apply_eq_one_of_mem_polyphaseSet witnessPhase_mem
  have hK_psd : (calK (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering witnessF witnessH witnessG
      witnessP witnessGain witnessPhase).PosSemidef :=
    calK_posSemidef_of_maxEigenvalue_le (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering witnessF
      witnessH witnessG witnessP witnessGain witnessPhase le_rfl
  have h1 := regLagrangianU_eq_calK_quadForm_add (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering
    witnessF witnessH witnessG witnessP witnessGain hu hu
  have h2 := regLagrangianU_eq_calKExact_quadForm (1 / 2) 1 1 breveLam lamU 1 1 witnessSteering
    witnessF witnessH witnessG witnessP witnessGain hu hu
  exact ⟨hK_psd, by rw [h1]; linarith, h2⟩

/-- **Erratum (`ICASSP_2023.tex:376`, `\eqref{St20}`)**: normalizing `\check{\mathcal{E}}(b_i)
\bar{\bar{b}}_j` before `\bar{I}` truncation violates `‖b_j^{(t+1)}‖_2^2 = P_{IRS}` on the
active-IRS ISAC witness (`IsActiveIrsGain witnessGain`, `P_{IRS} = 8`, `β = 1/2`, `τ = 1`,
`K = checkCalE ...` positive semidefinite with `\check{λ} = max(λ_max(\mathcal{E}), 100)`),
producing `‖b_j^{(t+1)}‖_2^2 < 8`. -/
theorem erratum_powerIterStepB_strict_power_loss :
    let lam' := (checkOmega1_isHermitian (1 / 2) 1 1 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessGain witnessPhase).maxEigenvalue
    let hE := calE_isHermitian (1 / 2) 1 1 lam' 1 8 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessPhase witnessGain
    let checkLam := max hE.maxEigenvalue 100
    let K := checkCalE (1 / 2) 1 1 checkLam lam' 1 8 1 witnessSteering witnessF witnessH
      witnessG witnessP witnessPhase witnessGain
    K.PosSemidef ∧
      ‖WithLp.toLp 2 witnessGain‖ ^ 2 = 8 ∧
      ‖WithLp.toLp 2 (powerIterStepB 8 K witnessGain)‖ ^ 2 < 8 := by
  intro lam' hE checkLam K
  have hK_psd : K.PosSemidef :=
    checkCalE_posSemidef_of_maxEigenvalue_le (1 / 2) 1 1 checkLam lam' 1 8 1 witnessSteering
      witnessF witnessH witnessG witnessP witnessPhase witnessGain (le_max_left _ _)
  have htail : (K *ᵥ barBarVec witnessGain) (Sum.inr ()) ≠ 0 := by
    have hK_blk : K =
        Matrix.fromBlocks
          (((checkLam - lam' : ℝ) : ℂ) •
              (1 : Matrix ((Fin 2 × Fin 1) ⊕ Unit) ((Fin 2 × Fin 1) ⊕ Unit) ℂ) +
            checkOmega1 (1 / 2) 1 1 1 witnessSteering witnessF witnessH witnessG witnessP
              witnessGain witnessPhase)
          (Matrix.replicateCol Unit ((1 : ℂ) • barVec witnessGain))
          (Matrix.replicateRow Unit ((1 : ℂ) • star (barVec witnessGain)))
          (Matrix.of fun _ _ ↦ ((checkLam - 2 * 1 * 8 : ℝ) : ℂ)) :=
      checkCalE_eq_blocks (1 / 2) 1 1 checkLam lam' 1 8 1 witnessSteering witnessF witnessH
        witnessG witnessP witnessPhase witnessGain
    have hentry : (K *ᵥ barBarVec witnessGain) (Sum.inr ()) = ((checkLam - 7 : ℝ) : ℂ) := by
      rw [hK_blk]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateRow_apply,
        Matrix.of_apply, Pi.star_apply, barBarVec_inl, barBarVec_inr, Pi.smul_apply, smul_eq_mul,
        one_mul, mul_one, barVec_inl, barVec_inr, witnessGain, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_ofNat, star_one]
      push_cast
      ring
    rw [hentry]
    have hge : (100 : ℝ) ≤ checkLam := le_max_right _ _
    have hne : checkLam - 7 ≠ 0 := by linarith
    exact Complex.ofReal_ne_zero.mpr hne
  exact ⟨hK_psd, witnessGain_normSq,
    norm_sq_powerIterStepB_lt_of_tail_ne (by norm_num) K witnessGain (Or.inr htail)⟩

/-- **Erratum (`ICASSP_2023.tex:436,440`, `\eqref{St26}`)**: normalizing `\mathcal{B}(\tilde{p}_i)
\bar{\tilde{p}}_j` before `\tilde{I}` truncation violates `‖P‖_F^2 = P_T` on the active-IRS ISAC
witness (`P_T = 1`, `R_D = witnessRD`, `γ = 1`, `\check{τ} = 1`, `B = calB ...` positive
semidefinite with `λ = max(λ_max(\mathcal{B}_0), 10)`), producing `‖P_j^{(t+1)}‖_F^2 < 1`;
additionally `\tilde{I}` acts on `(K N) × (K N + 1)` rather than `L × (L + 1)` (`6 ≠ 2`). -/
theorem erratum_powerIterStepP_strict_power_loss :
    let v := irsResponseVector witnessGain witnessPhase
    let R := radarTargetMatrix 1 witnessSteering witnessG v
    let C := commChannelMatrix witnessF witnessH witnessG v
    let lam0 := (checkZ_isHermitian (Fin 3) (1 / 2) 1 1 R C).maxEigenvalue
    let hRD : witnessRD.IsHermitian := by
      dsimp only [witnessRD]
      exact (txCovariance_posSemidef witnessP).isHermitian
    let hB0 := calBPre_isHermitian (1 / 2) 1 1 lam0 1 1 1 R C hRD witnessP
    let lam := max hB0.maxEigenvalue 10
    let B := calB (1 / 2) 1 1 lam lam0 1 1 1 R C witnessRD witnessP
    B.PosSemidef ∧
      ‖witnessP‖ ^ 2 = 1 ∧ ‖powerIterStepP 1 B witnessP‖ ^ 2 < 1 ∧
      Fintype.card (Fin 3 × Fin 2) ≠ Fintype.card (Fin 2 × Fin 1) := by
  intro v R C lam0 hRD hB0 lam B
  have hB_psd : B.PosSemidef :=
    calB_posSemidef_of_maxEigenvalue_le (1 / 2) 1 1 lam lam0 1 1 1 R C hRD witnessP
      (le_max_left _ _)
  have htail : (B *ᵥ barVec witnessP.vec) (Sum.inr ()) ≠ 0 := by
    have hentry : (B *ᵥ barVec witnessP.vec) (Sum.inr ()) = ((lam - 1 : ℝ) : ℂ) := by
      dsimp only [B]
      rw [calB_def]
      have hnorm : (∑ x : Fin 3 × Fin 2, star witnessP.vec x * witnessP.vec x) = 1 := by
        change star witnessP.vec ⬝ᵥ witnessP.vec = 1
        rw [← frobenius_norm_sq_eq_dotProduct_vec, witnessP_normSq]
        norm_num
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateRow_apply,
        Matrix.of_apply, barVec_inl, barVec_inr, Pi.smul_apply, smul_eq_mul, one_mul, mul_one,
        Complex.ofReal_one]
      rw [hnorm]
      push_cast
      ring
    rw [hentry]
    have hge : (10 : ℝ) ≤ lam := le_max_right _ _
    have hne : lam - 1 ≠ 0 := by linarith
    exact Complex.ofReal_ne_zero.mpr hne
  exact ⟨hB_psd, witnessP_normSq,
    frobenius_norm_sq_powerIterStepP_lt_of_tail_ne zero_lt_one B witnessP htail, by decide⟩

/-- **Erratum (`ICASSP_2023.tex:412-415`)**: at `ν_1 = ν_2 = 0`, `marliRelaxationScalar M 0 0 t z`
reduces to `z` itself rather than the unit-modulus projection `e^{j arg(z)}`, so for `z = 2` it
has norm `2 ≠ 1` regardless of `M > 0` and `t`. -/
theorem erratum_marli_zero_params_not_unimodular {M : ℕ} (hM : 0 < M) (t : ℝ) :
    ‖marliRelaxationScalar M 0 0 t (2 : ℂ)‖ = 2 ∧
      ‖marliRelaxationScalar M 0 0 t (2 : ℂ)‖ ≠ 1 := by
  rw [marliRelaxationScalar_zero_params hM.ne' t (2 : ℂ)]
  norm_num

end Papers.arxiv_2303_05701
