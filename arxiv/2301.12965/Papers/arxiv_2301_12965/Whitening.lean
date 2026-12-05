module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12965.Reformulation

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Centering-Whitening Operator, Procrustes Optimality, and Monotone Decrease

Centered covariance properties, unconditional projector identities for `Z_t Φ̃_t H_m`, feasibility
and Procrustes optimality under positive-definite centered covariance, affine loss preservation
under whitening, and monotone convergence of the QMF alternating minimization sequence for Zhai,
Chen, and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `mul_centerMat_mul_transpose_eq`, `posSemidef_centerCov`: centered Gram covariance identity and
  positive semidefiniteness of `Φ̃ H_m Φ̃ᵀ`.
* `whitenMat_mul_center_mulVec_ones`, `whitenMat_mul_center_idem`,
  `isFeasiblePhi_whitenMat_of_posDef`: centering annihilation, unconditional projector identities,
  and Stiefel-centered feasibility under positive definiteness.
* `frobNormSq_whitenMat_le`, `qmfLoss_qmfBestR_whitenMat_eq`: Procrustes optimality of
  centering-whitening over `IsFeasiblePhi` and unconditional minimal-loss preservation.
* `qmfLoss_seq_step`, `exists_tendsto_qmfLoss_seq`: one-step monotone decrease chain and monotone
  convergence of `ℓ(R_{t+1}, Φ_t)` and `ℓ(R_{t+1}, Φ̃_{t+1})` along `IsQMFAlgSeq`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{model}` (`\eqref{equ:19}`) and
  Section `\ref{sec:4}` (`\eqref{equ:52}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix Filter Topology

section Whiten

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Centered Gram covariance identity `Φ̃ H_m Φ̃ᵀ = (Φ̃ H_m) (Φ̃ H_m)ᵀ`. -/
theorem mul_centerMat_mul_transpose_eq {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    Φtilde * centerMat m * Φtildeᵀ = (Φtilde * centerMat m) * (Φtilde * centerMat m)ᵀ := by
  calc Φtilde * centerMat m * Φtildeᵀ
      = Φtilde * (centerMat m * centerMat m) * Φtildeᵀ := by rw [centerMat_idempotent]
    _ = Φtilde * (centerMat m * (centerMat m)ᵀ) * Φtildeᵀ := by rw [(centerMat_isSymm m).eq]
    _ = (Φtilde * centerMat m) * (Φtilde * centerMat m)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]

/-- Positive semidefiniteness of the centered row covariance `Φ̃ H_m Φ̃ᵀ`. -/
theorem posSemidef_centerCov {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (Φtilde * centerMat m * Φtildeᵀ).PosSemidef := by
  rw [mul_centerMat_mul_transpose_eq]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (Φtilde * centerMat m)

private lemma isSymm_whitenMat {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (whitenMat Φtilde).IsSymm := by
  rw [whitenMat_def]
  exact (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

private lemma whitenMat_sq {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    whitenMat Φtilde * whitenMat Φtilde =
      (Φtilde * centerMat m * Φtildeᵀ).covariancePseudoInverse := by
  rw [whitenMat_def]
  have h := (posSemidef_covariancePseudoInverse
    (Φtilde * centerMat m * Φtildeᵀ)).sqrt_mul_transpose_sqrt
  have hsym : (CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ).covariancePseudoInverse)ᵀ =
      CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ).covariancePseudoInverse := by
    simpa [whitenMat_def] using (isSymm_whitenMat Φtilde).eq
  rwa [hsym] at h

private lemma sqrt_cov_mul_whitenMat_mul_cov {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ) * whitenMat Φtilde *
      (Φtilde * centerMat m * Φtildeᵀ) = Φtilde * centerMat m * Φtildeᵀ := by
  let S := Φtilde * centerMat m * Φtildeᵀ
  have hS : S.PosSemidef := posSemidef_centerCov Φtilde
  have h1 : CFC.sqrt S = cfc Real.sqrt S := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ S hS.nonneg]
    exact cfc_congr fun x hx ↦ by
      simp [Real.coe_toNNReal x (spectrum_nonneg_of_nonneg hS.nonneg hx)]
  have h2 : whitenMat Φtilde = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S := by
    have hsq : cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S * cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S =
        S.covariancePseudoInverse := by
      rw [← cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
        (S.finite_real_spectrum.continuousOn _),
        covariancePseudoInverse_of_posSemidef hS]
      exact cfc_congr fun x hx ↦
        Real.mul_self_sqrt (inv_nonneg.mpr (spectrum_nonneg_of_nonneg hS.nonneg hx))
    have hnn : 0 ≤ cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S :=
      cfc_nonneg fun x _ ↦ Real.sqrt_nonneg _
    rw [whitenMat_def]
    exact CFC.sqrt_unique hsq hnn
  have hleft : CFC.sqrt S * whitenMat Φtilde * S =
      cfc Real.sqrt S * cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S * cfc (fun x : ℝ ↦ x) S := by
    rw [h1, h2, cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
  rw [hleft, ← cfc_mul _ _ S Real.continuous_sqrt.continuousOn
      (S.finite_real_spectrum.continuousOn _),
    ← cfc_mul _ (fun x : ℝ ↦ x) S (S.finite_real_spectrum.continuousOn _) continuousOn_id]
  conv_rhs => change S; rw [← cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hS.nonneg hx
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp
  · rw [← Real.sqrt_mul hx0, mul_inv_cancel₀ hxpos.ne', Real.sqrt_one, one_mul]

private lemma sqrt_cov_mul_whiten_center {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ) * (whitenMat Φtilde * Φtilde * centerMat m) =
      Φtilde * centerMat m := by
  let S := Φtilde * centerMat m * Φtildeᵀ
  let C := Φtilde * centerMat m
  let P := CFC.sqrt S
  let Z := whitenMat Φtilde
  let D := (P * Z - 1) * C
  have hS : S = C * Cᵀ := mul_centerMat_mul_transpose_eq Φtilde
  have hDD : D * Dᵀ = 0 := by
    calc D * Dᵀ = (P * Z - 1) * (C * Cᵀ) * (P * Z - 1)ᵀ := by
          simp only [D, transpose_mul, Matrix.mul_assoc]
      _ = (P * Z * S - S) * (P * Z - 1)ᵀ := by rw [← hS, Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [sqrt_cov_mul_whitenMat_mul_cov, sub_self, Matrix.zero_mul]
  have hD : D = 0 := eq_zero_of_mul_transpose_eq_zero hDD
  have hC : P * Z * C = C := by
    have := hD; dsimp [D] at this; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this
  change P * (Z * Φtilde * centerMat m) = C
  rw [Matrix.mul_assoc Z, ← Matrix.mul_assoc P, hC]

/-- Centering annihilation `(Z_t Φ̃_t H_m) *ᵥ 1_m = 0` holds unconditionally. -/
theorem whitenMat_mul_center_mulVec_ones {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (whitenMat Φtilde * Φtilde * centerMat m) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [← mulVec_mulVec, centerMat_mulVec_ones, mulVec_zero]

/-- Unconditional projector properties of the whitened matrix `Φ_w = Z_t Φ̃_t H_m`:
`Φ_w Φ_wᵀ` is symmetric idempotent and satisfies `(Φ_w Φ_wᵀ) Φ_w = Φ_w`. -/
theorem whitenMat_mul_center_idem {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    let Φw := whitenMat Φtilde * Φtilde * centerMat m
    (Φw * Φwᵀ).IsSymm ∧ (Φw * Φwᵀ) * (Φw * Φwᵀ) = Φw * Φwᵀ ∧ (Φw * Φwᵀ) * Φw = Φw := by
  intro Φw
  let S := Φtilde * centerMat m * Φtildeᵀ
  let Z := whitenMat Φtilde
  have hS : S.PosSemidef := posSemidef_centerCov Φtilde
  have hP : Φw * Φwᵀ = Z * S * Z := by
    calc Φw * Φwᵀ = Z * ((Φtilde * centerMat m) * (Φtilde * centerMat m)ᵀ) * Zᵀ := by
          simp only [Φw, Z, transpose_mul, Matrix.mul_assoc]
      _ = Z * S * Z := by rw [← mul_centerMat_mul_transpose_eq, (isSymm_whitenMat Φtilde).eq]
  have hsym : (Φw * Φwᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  have hidem : (Φw * Φwᵀ) * (Φw * Φwᵀ) = Φw * Φwᵀ := by
    rw [hP]
    calc (Z * S * Z) * (Z * S * Z) = Z * (S * (Z * Z) * S) * Z := by simp only [Matrix.mul_assoc]
      _ = Z * (S * S.covariancePseudoInverse * S) * Z := by rw [whitenMat_sq]
      _ = Z * S * Z := by rw [mul_covariancePseudoInverse_mul hS]
  have hE : (Φw - (Φw * Φwᵀ) * Φw) * (Φw - (Φw * Φwᵀ) * Φw)ᵀ = 0 := by
    let P := Φw * Φwᵀ
    have hsub : Φw - P * Φw = (1 - P) * Φw := by rw [Matrix.sub_mul, Matrix.one_mul]
    calc (Φw - P * Φw) * (Φw - P * Φw)ᵀ
        = ((1 - P) * Φw) * ((1 - P) * Φw)ᵀ := by rw [hsub]
      _ = (1 - P) * P * (1 - P) := by
            rw [transpose_mul, transpose_sub, transpose_one, show Pᵀ = P from hsym.eq,
              ← Matrix.mul_assoc ((1 - P) * Φw), Matrix.mul_assoc (1 - P) Φw Φwᵀ]
      _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hidem, sub_self, Matrix.zero_mul]
  exact ⟨hsym, hidem,
    (sub_eq_zero.mp (eq_zero_of_mul_transpose_eq_zero hE)).symm⟩

/-- When `Φ̃ H_m Φ̃ᵀ` is positive definite, `Z_t Φ̃ H_m` satisfies `IsFeasiblePhi`. -/
theorem isFeasiblePhi_whitenMat_of_posDef {d m : ℕ} {Φtilde : Matrix (Fin d) (Fin m) ℝ}
    (hS : (Φtilde * centerMat m * Φtildeᵀ).PosDef) :
    IsFeasiblePhi (whitenMat Φtilde * Φtilde * centerMat m) := by
  rw [isFeasiblePhi_iff]
  refine ⟨?_, whitenMat_mul_center_mulVec_ones Φtilde⟩
  let S := Φtilde * centerMat m * Φtildeᵀ
  let Z := whitenMat Φtilde
  have hZcomm : Commute Z S := by
    have hP : S.covariancePseudoInverse.IsHermitian :=
      (posSemidef_covariancePseudoInverse S).isHermitian
    have hPS : S.covariancePseudoInverse * S = S * S.covariancePseudoInverse :=
      (commute_covariancePseudoInverse S).symm.eq
    have hmul := hP.cfc_mul_eq_mul_cfc hP hPS Real.sqrt
    have hZcfc : Z = cfc Real.sqrt S.covariancePseudoInverse := by
      dsimp only [Z]
      rw [whitenMat_def, CFC.sqrt_eq_cfc,
        cfc_nnreal_eq_real _ _ (posSemidef_covariancePseudoInverse S).nonneg]
      exact cfc_congr fun x hx ↦ by
        simp [Real.coe_toNNReal x (spectrum_nonneg_of_nonneg
          (posSemidef_covariancePseudoInverse S).nonneg hx)]
    change Z * S = S * Z
    rw [hZcfc]; exact hmul
  calc (Z * Φtilde * centerMat m) * (Z * Φtilde * centerMat m)ᵀ
      = Z * ((Φtilde * centerMat m) * (Φtilde * centerMat m)ᵀ) * Zᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = Z * S * Z := by rw [← mul_centerMat_mul_transpose_eq, (isSymm_whitenMat Φtilde).eq]
    _ = Z * (S * Z) := Matrix.mul_assoc Z S Z
    _ = Z * (Z * S) := by rw [hZcomm.eq]
    _ = (Z * Z) * S := (Matrix.mul_assoc Z Z S).symm
    _ = S.covariancePseudoInverse * S := by rw [whitenMat_sq]
    _ = S⁻¹ * S := by rw [covariancePseudoInverse_of_posDef hS]
    _ = 1 := nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)

/-- **Procrustes optimality**: when `Φ̃ H_m Φ̃ᵀ` is positive definite, the whitened matrix
`Φ_w = Z_t Φ̃ H_m` minimizes `‖Φ - Φ̃‖_F^2` over the feasible set `IsFeasiblePhi`. -/
theorem frobNormSq_whitenMat_le {d m : ℕ} {Φtilde : Matrix (Fin d) (Fin m) ℝ}
    (hS : (Φtilde * centerMat m * Φtildeᵀ).PosDef)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) :
    frobNormSq (whitenMat Φtilde * Φtilde * centerMat m - Φtilde) ≤
      frobNormSq (Φ - Φtilde) := by
  let C := Φtilde * centerMat m
  let S := C * Cᵀ
  let Φw := whitenMat Φtilde * Φtilde * centerMat m
  have hΦw_feas := isFeasiblePhi_whitenMat_of_posDef hS
  have hsplit : ∀ Ψ : Matrix (Fin d) (Fin m) ℝ, IsFeasiblePhi Ψ →
      frobNormSq (Ψ - Φtilde) = frobNormSq (Ψ - C) + frobNormSq (C - Φtilde) := by
    intro Ψ hΨ
    have hΨc : Ψ * centerMat m = Ψ := by
      ext i j
      have h1 := congrFun (congrFun (mul_centerMat_eq_sub_mean Ψ) i) j
      have hsum0 : ∑ k : Fin m, Ψ i k = 0 := by
        simpa [mulVec, dotProduct] using congr_fun ((isFeasiblePhi_iff Ψ).mp hΨ).2 i
      simpa [Matrix.sub_apply, Matrix.replicateCol_apply, hsum0] using h1
    have horth : (Ψ - C) * (C - Φtilde)ᵀ = 0 := by
      have hΨC : Ψ - C = (Ψ - Φtilde) * centerMat m := by
        rw [Matrix.sub_mul, hΨc]
      have hCΦ : C - Φtilde = Φtilde * (centerMat m - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [hΨC, hCΦ, transpose_mul, transpose_sub, transpose_one, (centerMat_isSymm m).eq]
      calc (Ψ - Φtilde) * centerMat m * ((centerMat m - 1) * Φtildeᵀ)
          = (Ψ - Φtilde) * (centerMat m * (centerMat m - 1)) * Φtildeᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Ψ - Φtilde) * (centerMat m * centerMat m - centerMat m * 1) * Φtildeᵀ := by
              rw [Matrix.mul_sub]
        _ = 0 := by
              rw [Matrix.mul_one, centerMat_idempotent, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    rw [show Ψ - Φtilde = (Ψ - C) + (C - Φtilde) by abel]
    exact frobNormSq_add_of_mul_transpose_eq_zero horth
  rw [hsplit Φw hΦw_feas, hsplit Φ hΦ, add_le_add_iff_right]
  let P := CFC.sqrt S
  let R := CFC.sqrt P
  have hP_psd : P.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hR_sym : Rᵀ = R := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have hRR : R * R = P := by
    have h := hP_psd.sqrt_mul_transpose_sqrt; rwa [hR_sym] at h
  have hC_eq : C = P * Φw := by
    have h := sqrt_cov_mul_whiten_center Φtilde
    simpa [P, S, C, Φw, mul_centerMat_mul_transpose_eq] using h.symm
  have hcs : 0 ≤ frobNormSq (R * Φw - R * Φ) := frobNormSq_nonneg _
  have htr : (C * Φᵀ).trace ≤ (C * Φwᵀ).trace := by
    rw [frobNormSq_eq_trace_mul_transpose] at hcs
    have hmul_eq : (R * Φw - R * Φ) * (R * Φw - R * Φ)ᵀ =
        R * (Φw * Φwᵀ) * R + R * (Φ * Φᵀ) * R - R * (Φw * Φᵀ) * R - R * (Φ * Φwᵀ) * R := by
      rw [transpose_sub, transpose_mul R Φw, transpose_mul R Φ, hR_sym, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]; abel
    rw [hmul_eq, ((isFeasiblePhi_iff Φw).mp hΦw_feas).1, ((isFeasiblePhi_iff Φ).mp hΦ).1,
      Matrix.mul_one, hRR] at hcs
    have htr1 : (R * (Φw * Φᵀ) * R).trace = (C * Φᵀ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc R R, hRR, ← Matrix.mul_assoc P Φw Φᵀ, ← hC_eq]
    have htr2 : (R * (Φ * Φwᵀ) * R).trace = (C * Φᵀ).trace := by
      have hsym : (R * (Φ * Φwᵀ) * R)ᵀ = R * (Φw * Φᵀ) * R := by
        simp [transpose_mul, hR_sym, Matrix.mul_assoc]
      rw [← trace_transpose, hsym, htr1]
    have htrw : (C * Φwᵀ).trace = P.trace := by
      rw [hC_eq, Matrix.mul_assoc, ((isFeasiblePhi_iff Φw).mp hΦw_feas).1, Matrix.mul_one]
    simp only [trace_sub, trace_add, htr1, htr2] at hcs
    linarith [htrw]
  have hdiff : ∀ Ψ : Matrix (Fin d) (Fin m) ℝ, IsFeasiblePhi Ψ →
      frobNormSq (Ψ - C) = (1 : Matrix (Fin d) (Fin d) ℝ).trace + (C * Cᵀ).trace -
        2 * (C * Ψᵀ).trace := fun Ψ hΨ ↦ by
    rw [frobNormSq_eq_trace_mul_transpose, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, ((isFeasiblePhi_iff Ψ).mp hΨ).1]
    have hsym : (Ψ * Cᵀ).trace = (C * Ψᵀ).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose]
    simp only [trace_sub, hsym]; ring
  rw [hdiff Φw hΦw_feas, hdiff Φ hΦ]; linarith

/-- Unconditional `\eqref{equ:52}` equality: whitening preserves `min_R ℓ(R, ·)` for any `Φ̃`,
even when `Φ̃ H_m Φ̃ᵀ` is singular. -/
theorem qmfLoss_qmfBestR_whitenMat_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X (qmfBestR X (whitenMat Φtilde * Φtilde * centerMat m))
      (whitenMat Φtilde * Φtilde * centerMat m) =
      qmfLoss X (qmfBestR X Φtilde) Φtilde := by
  let u : Fin d → ℝ := fun i ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Φtilde i j
  let Φw := whitenMat Φtilde * Φtilde * centerMat m
  have h1 : Φw =
      whitenMat Φtilde * Φtilde + Matrix.replicateCol (Fin m) (-(whitenMat Φtilde *ᵥ u)) := by
    have hmul := congrArg (whitenMat Φtilde * ·) (mul_centerMat_eq_sub_mean Φtilde)
    have hrep : whitenMat Φtilde * Matrix.replicateCol (Fin m) u =
        Matrix.replicateCol (Fin m) (whitenMat Φtilde *ᵥ u) := by
      ext i j; simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [Matrix.mul_sub, hrep] at hmul
    rw [show Φw = whitenMat Φtilde * (Φtilde * centerMat m) from Matrix.mul_assoc _ _ _, hmul]
    ext i j; simp [sub_eq_add_neg]
  have h2 : Φtilde = CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ) * Φw +
      Matrix.replicateCol (Fin m) u := by
    have hsub : Φtilde = Φtilde * centerMat m + Matrix.replicateCol (Fin m) u := by
      ext i j
      have h1 := congrFun (congrFun (mul_centerMat_eq_sub_mean Φtilde) i) j
      simp only [Matrix.sub_apply, Matrix.replicateCol_apply] at h1
      change Φtilde i j = (Φtilde * centerMat m) i j + u i
      linarith [h1]
    rwa [← sqrt_cov_mul_whiten_center Φtilde] at hsub
  have hT1 : liftT Φw =
      liftAffineMat (whitenMat Φtilde) (-(whitenMat Φtilde *ᵥ u)) * liftT Φtilde := by
    rw [h1, liftT_affine]
  have hT2 : liftT Φtilde =
      liftAffineMat (CFC.sqrt (Φtilde * centerMat m * Φtildeᵀ)) u * liftT Φw := by
    conv_lhs => rw [h2, liftT_affine]
  change qmfLoss X (qmfBestR X Φw) Φw = qmfLoss X (qmfBestR X Φtilde) Φtilde
  rw [qmfLoss_qmfBestR_eq, qmfLoss_qmfBestR_eq, ← iInf_qmfLoss_eq, ← iInf_qmfLoss_eq]
  exact le_antisymm (iInf_qmfLoss_le_of_liftT_factor X hT2)
    (iInf_qmfLoss_le_of_liftT_factor X hT1)

end Whiten

/-- One-step monotone decrease chain `\eqref{equ:52}` along a QMF algorithm sequence. -/
theorem qmfLoss_seq_step {D d m : ℕ} {X : Matrix (Fin D) (Fin m) ℝ}
    {R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ}
    {Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsQMFAlgSeq X R Φtilde Φ) {t : ℕ} (ht : 1 ≤ t) :
    qmfLoss X (R (t + 1)) (Φ t) = qmfLoss X (qmfBestR X (Φ t)) (Φ t) ∧
    qmfLoss X (qmfBestR X (Φ t)) (Φ t) = qmfLoss X (qmfBestR X (Φtilde t)) (Φtilde t) ∧
    qmfLoss X (qmfBestR X (Φtilde t)) (Φtilde t) ≤ qmfLoss X (R t) (Φtilde t) ∧
    qmfLoss X (R t) (Φtilde t) ≤ qmfLoss X (R t) (Φ (t - 1)) := by
  have ht1 := (isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t + 1) (by omega)
  have ht0 := (isQMFAlgSeq_iff X R Φtilde Φ).mp hseq t ht
  exact ⟨by rw [ht1.1]; rfl, by rw [ht0.2.2, qmfLoss_qmfBestR_whitenMat_eq],
    qmfLoss_qmfBestR_le X (R t) (Φtilde t), ht0.2.1 (Φ (t - 1))⟩

/-- Monotone convergence `\eqref{equ:52}` of `ℓ(R_{t+1}, Φ_t)` and `ℓ(R_{t+1}, Φ̃_{t+1})`. -/
theorem exists_tendsto_qmfLoss_seq {D d m : ℕ} {X : Matrix (Fin D) (Fin m) ℝ}
    {R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ}
    {Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsQMFAlgSeq X R Φtilde Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun t ↦ qmfLoss X (R (t + 1)) (Φ t)) atTop (nhds L) ∧
      Tendsto (fun t ↦ qmfLoss X (R (t + 1)) (Φtilde (t + 1))) atTop (nhds L) := by
  let f : ℕ → ℝ := fun t ↦ qmfLoss X (R (t + 1)) (Φ t)
  have hanti : Antitone f := antitone_nat_of_succ_le fun t ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := qmfLoss_seq_step hseq (t := t + 1) (by omega)
    dsimp [f]; simpa [Nat.add_sub_cancel] using h1.le.trans (h2.le.trans (h3.trans h4))
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ qmfLoss_nonneg X (R (t + 1)) (Φ t)⟩
  have hlim : Tendsto f atTop (nhds (⨅ t, f t)) := tendsto_atTop_ciInf hanti hbdd
  have hL0 : 0 ≤ ⨅ t, f t := le_ciInf fun t ↦ qmfLoss_nonneg X (R (t + 1)) (Φ t)
  have hlim2 :
      Tendsto (fun t ↦ qmfLoss X (R (t + 1)) (Φtilde (t + 1))) atTop (nhds (⨅ t, f t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim.comp (tendsto_add_atTop_nat 1)) hlim
      (fun t ↦ ?_) (fun t ↦ ?_)
    · obtain ⟨h1, h2, h3, _⟩ := qmfLoss_seq_step hseq (t := t + 1) (by omega)
      dsimp [f, Function.comp_def]; linarith
    · obtain ⟨_, _, _, h4⟩ := qmfLoss_seq_step hseq (t := t + 1) (by omega)
      dsimp [f]; simpa [Nat.add_sub_cancel] using h4
  exact ⟨⨅ t, f t, hL0, hlim, hlim2⟩

end Papers.arxiv_2301_12965
