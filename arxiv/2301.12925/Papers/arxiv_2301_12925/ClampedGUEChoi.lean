module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.ClampedGUEMoments

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Clamped-GUE Choi-State Ensemble and Pairwise Trace-Norm Concentration

Constructs the clamped-GUE quantum channel ensemble `clampedGUEChannel` with Choi state
`J_z = (1 / D) I + (2 β / D) (X(z) - Tr₂(X(z)) ⊗ (I / dout))`, verifies complete positivity,
trace preservation, exact traceless perturbation identity, operator-order bounds, Euclidean
Lipschitz continuity, partial-trace variance bound, and proves the exponential pairwise
separation tail `P(‖J_z - J_{z'}‖₁ ≤ 2 ε) ≤ exp(-D² / 4800)` at `β = 3 ε` for `D ≥ 256`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section ClampedGUEChoiFamily

private local instance instIsProbGaussPiChoi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- Elementary Cauchy–Schwarz / Jensen bound `(E[f])² ≤ E[f²]` on a probability space. -/
private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Integrable f ν) (hf2 : Integrable (fun ω ↦ f ω ^ 2) ν) :
    (∫ ω, f ω ∂ν) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂ν := by
  let c : ℝ := ∫ ω, f ω ∂ν
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ ω, (f ω - c) ^ 2 = f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω ↦ by ring
  simp_rw [hexp] at hnn
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) ν := hf2.sub (hf.const_mul (2 * c))
  rw [integral_add hsub (integrable_const (c ^ 2)), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂ν) - 2 * c * c + c ^ 2 at hnn
  linarith only [hnn]

/-- Partial trace preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {din dout : ℕ}
    {M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  have hsum : partialTraceRight M =
      ∑ b : Fin dout, M.submatrix (fun a : Fin din ↦ (a, b)) (fun a : Fin din ↦ (a, b)) := by
    ext i j
    simp [partialTraceRight_apply, Matrix.sum_apply]
  rw [hsum]
  exact posSemidef_sum univ fun b _ ↦ hM.submatrix _

/-- **Clamped-GUE Choi state**:
`J_z = (1 / (din * dout)) • I + (2 β / (din * dout)) • (X(z) - Tr₂(X(z)) ⊗ (I / dout))`. -/
noncomputable def clampedGUEChoiState (din dout : ℕ) (β : ℝ)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  let D : ℕ := din * dout
  let X := reindexMat (din := din) (dout := dout) (clampedGUE D z)
  (((D : ℂ)⁻¹) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
    (((2 * β / (D : ℝ) : ℝ) : ℂ)) •
      (X - partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))

/-- The traceless perturbation `X(z) - Tr₂(X(z)) ⊗ (I / dout)` is invariant under replacing
`clampedGUE D z` by its traceless projection `clampedGUE₀ D z`. -/
theorem clampedGUE_perturbation_eq_traceless {din dout : ℕ} (hdout : 0 < dout)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    let D := din * dout
    let X := reindexMat (din := din) (dout := dout) (clampedGUE D z)
    let X₀ := reindexMat (din := din) (dout := dout) (clampedGUE₀ D z)
    X - partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
      X₀ - partialTraceRight X₀ ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
  intro D X X₀
  have hdout_ne : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
  have hX0 : X₀ = X - ((clampedGUE D z).trace * (D : ℂ)⁻¹) •
      (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) := by
    dsimp only [X, X₀]
    rw [clampedGUE₀_eq, reindexMat_sub, reindexMat_smul, reindexMat_one]
  rw [hX0]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [partialTraceRight_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    kroneckerMap_apply, smul_eq_mul, Finset.sum_sub_distrib]
  have htr : ∑ k : Fin dout, (clampedGUE D z).trace * (D : ℂ)⁻¹ *
      (if (a, k) = (c, k) then (1 : ℂ) else 0) =
      (clampedGUE D z).trace * (D : ℂ)⁻¹ * (if a = c then (dout : ℂ) else 0) := by
    rw [← Finset.mul_sum]
    by_cases hac : a = c <;> simp [hac]
  rw [htr]
  by_cases hac : a = c <;> by_cases hbe : b = e
  · subst hac; subst hbe
    simp only [ite_true, mul_one]
    field_simp [hdout_ne]; ring
  · simp [hac, hbe]
  · simp [hac, hbe]
  · simp [hac, hbe]

/-- Two-sided Loewner order bound `-2 I ≼ X(z) - Tr₂(X(z)) ⊗ (I / dout) ≼ 2 I`. -/
theorem clampedGUE_perturbation_loewner_bounds {din dout : ℕ} (hdout : 0 < dout)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    let D := din * dout
    let X := reindexMat (din := din) (dout := dout) (clampedGUE D z)
    let Δ := X - partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))
    ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + Δ).PosSemidef ∧
    ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - Δ).PosSemidef := by
  intro D X Δ
  have hX_ge : (1 + X).PosSemidef := by
    have h1 : (1 + clampedGUE D z).PosSemidef := by
      have := Matrix.le_iff.mp (neg_one_le_clampedGUE D z)
      simpa [sub_neg_eq_add, add_comm] using this
    dsimp only [X]
    rw [← reindexMat_one, ← reindexMat_add]
    exact reindexMat_posSemidef (din := din) (dout := dout) h1
  have hX_le : (1 - X).PosSemidef := by
    have h1 : (1 - clampedGUE D z).PosSemidef := Matrix.le_iff.mp (clampedGUE_le_one D z)
    dsimp only [X]
    rw [← reindexMat_one, ← reindexMat_sub]
    exact reindexMat_posSemidef (din := din) (dout := dout) h1
  have hpt_one : partialTraceRight (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) =
      (dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hpt_le : (1 - partialTraceRight X ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).PosSemidef := by
    have hpt1 : partialTraceRight (1 - X) =
        (dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) - partialTraceRight X := by
      ext i j
      have := congrFun (congrFun hpt_one i) j
      simp only [partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib] at this ⊢
      rw [this]
    have hps : ((dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) -
        partialTraceRight X).PosSemidef :=
      hpt1 ▸ posSemidef_partialTraceRight hX_le
    have hkr := hps.kronecker (PosSemidef.one (n := Fin dout) |>.smul
      (show (0 : ℝ) ≤ (dout : ℝ)⁻¹ by positivity))
    have heq : ((dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) - partialTraceRight X) ⊗ₖ
        (((dout : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
        1 - partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      by_cases hac : a = c <;> by_cases hbe : b = e
      · subst hac; subst hbe
        have hdout_ne : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
        simp only [ite_true, mul_one, sub_mul, mul_inv_cancel₀ hdout_ne]
      · simp [hac, hbe]
      · simp [hac, hbe]
      · simp [hac, hbe]
    rwa [heq] at hkr
  have hpt_ge : (1 + partialTraceRight X ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).PosSemidef := by
    have hpt1 : partialTraceRight (1 + X) =
        (dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) + partialTraceRight X := by
      ext i j
      have := congrFun (congrFun hpt_one i) j
      simp only [partialTraceRight_apply, Matrix.add_apply, Finset.sum_add_distrib] at this ⊢
      rw [this]
    have hps : ((dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) +
        partialTraceRight X).PosSemidef :=
      hpt1 ▸ posSemidef_partialTraceRight hX_ge
    have hkr := hps.kronecker (PosSemidef.one (n := Fin dout) |>.smul
      (show (0 : ℝ) ≤ (dout : ℝ)⁻¹ by positivity))
    have heq : ((dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) + partialTraceRight X) ⊗ₖ
        (((dout : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
        1 + partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      by_cases hac : a = c <;> by_cases hbe : b = e
      · subst hac; subst hbe
        have hdout_ne : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
        simp only [ite_true, mul_one, add_mul, mul_inv_cancel₀ hdout_ne]
      · simp [hac, hbe]
      · simp [hac, hbe]
      · simp [hac, hbe]
    rwa [heq] at hkr
  refine ⟨?_, ?_⟩
  · have heq : (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + Δ =
        (1 + X) + (1 - partialTraceRight X ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      ext p q; simp [Δ, Complex.real_smul]; ring
    rw [heq]; exact hX_ge.add hpt_le
  · have heq : (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - Δ =
        (1 - X) + (1 + partialTraceRight X ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      ext p q; simp [Δ, Complex.real_smul]; ring
    rw [heq]; exact hX_le.add hpt_ge

/-- `clampedGUEChoiState` is a valid Choi state for `0 < din`, `0 < dout`, and `0 ≤ β ≤ 1/4`. -/
theorem isChoiState_clampedGUEChoiState {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    IsChoiState din dout (clampedGUEChoiState din dout β z) := by
  let D : ℕ := din * dout
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let X := reindexMat (din := din) (dout := dout) (clampedGUE D z)
  refine ⟨?_, ?_⟩
  · have hsum_ps := (clampedGUE_perturbation_loewner_bounds hdout z).1
    have hsplit : clampedGUEChoiState din dout β z =
        (((1 - 4 * β) / (D : ℝ) : ℝ) •
          (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
        ((2 * β / (D : ℝ) : ℝ) •
          ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) +
            (X - partialTraceRight X ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))))) := by
      ext p q
      simp only [clampedGUEChoiState, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul, smul_eq_mul, X, D]
      push_cast
      have hDne : (din : ℂ) * (dout : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hdin.ne') (Nat.cast_ne_zero.mpr hdout.ne')
      field_simp [hDne]
      ring
    rw [hsplit]
    exact (PosSemidef.one.smul (div_nonneg (by linarith) hDpos.le)).add
      (hsum_ps.smul (div_nonneg (by linarith) hDpos.le))
  · ext i j
    simp only [clampedGUEChoiState, partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ((din * dout : ℕ) : ℂ)⁻¹ * ∑ k : Fin dout, (if (i, k) = (j, k) then (1 : ℂ) else 0) =
        (din : ℂ)⁻¹ * (if i = j then (1 : ℂ) else 0) := by
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        have hd1 : (din : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdin.ne'
        have hd2 : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
        field_simp [hd1, hd2]
      · simp [hij]
    have h2 : ∑ k : Fin dout, reindexMat (din := din) (dout := dout) (clampedGUE (din * dout) z)
          (i, k) (j, k) -
        (∑ k : Fin dout, reindexMat (din := din) (dout := dout) (clampedGUE (din * dout) z)
          (i, k) (j, k)) * ((dout : ℂ)⁻¹ * ∑ _k : Fin dout, (if True then (1 : ℂ) else 0)) = 0 := by
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have hd2 : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
      field_simp [hd2]
      ring
    rw [h1, h2, mul_zero, add_zero]

/-- Quantum channel associated with `clampedGUEChoiState`. -/
noncomputable def clampedGUEChannel {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) : QuantumChannel din dout :=
  QuantumChannel.ofChoiState hdin (clampedGUEChoiState din dout β z)
    (isChoiState_clampedGUEChoiState hdin hdout hβ0 hβ1 z)

theorem choiState_clampedGUEChannel {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    choiState (clampedGUEChannel hdin hdout hβ0 hβ1 z) = clampedGUEChoiState din dout β z :=
  choiState_ofChoiState hdin _ _

/-- Difference between `clampedGUEChoiState` and the completely depolarizing Choi state,
expressed in terms of the traceless perturbation `clampedGUE₀`. -/
theorem clampedGUEChoiState_sub_depolarizing {din dout : ℕ} (hdout : 0 < dout)
    (β : ℝ) (z : Fin (din * dout) × Fin (din * dout) → ℝ) :
    let D := din * dout
    let H := reindexMat (din := din) (dout := dout) (clampedGUE₀ D z)
    clampedGUEChoiState din dout β z - choiState (depolarizingChannel din dout hdout) =
      (((2 * β / (D : ℝ) : ℝ) : ℂ)) •
        (H - partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
  intro D H
  rw [choiState_depolarizingChannel hdout, ← clampedGUE_perturbation_eq_traceless hdout z]
  ext p q
  simp [clampedGUEChoiState, D, Nat.cast_mul]

/-- Trace norm of `A ⊗ (I / dout)` is bounded by `√din · ‖A‖₂`. -/
private theorem traceNorm_kronecker_inv_one_le {din dout : ℕ} (hdout : 0 < dout)
    (A : Matrix (Fin din) (Fin din) ℂ) :
    (A ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).traceNorm ≤
      Real.sqrt din * frobNorm A := by
  have hdout_pos : (0 : ℝ) < dout := Nat.cast_pos.mpr hdout
  calc (A ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).traceNorm
      ≤ Real.sqrt (Fintype.card (Fin din × Fin dout)) *
          frobNorm (A ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) :=
        traceNorm_le_sqrt_card_mul_frobNorm _
    _ = Real.sqrt din * frobNorm A := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg din), frobNorm_kronecker, frobNorm_smul,
          norm_inv, Complex.norm_natCast, frobNorm_one, Fintype.card_fin]
        have hsq : Real.sqrt dout * ((dout : ℝ)⁻¹ * Real.sqrt dout) = 1 := by
          have : Real.sqrt dout * Real.sqrt dout = dout := Real.mul_self_sqrt hdout_pos.le
          field_simp [hdout_pos.ne']; linarith
        linear_combination (Real.sqrt din * frobNorm A) * hsq

/-- Pairwise Euclidean Lipschitz bound for `(z, z') ↦ ‖J_z - J_{z'}‖₁` on `ι ⊕ ι → ℝ`. -/
theorem clampedGUEChoiState_pairwise_lipschitz {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {β : ℝ} (hβ : 0 ≤ β) :
    let D := din * dout
    let ι := Fin D × Fin D
    let f : (ι ⊕ ι → ℝ) → ℝ := fun q ↦
      (clampedGUEChoiState din dout β (fun i ↦ q (Sum.inl i)) -
        clampedGUEChoiState din dout β (fun i ↦ q (Sum.inr i))).traceNorm
    ∀ q₁ q₂, |f q₁ - f q₂| ≤ (4 * Real.sqrt 2 * β / (D : ℝ)) * eucNorm (q₁ - q₂) := by
  intro D ι f q₁ q₂
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsingle : ∀ z w : ι → ℝ,
      (clampedGUEChoiState din dout β z - clampedGUEChoiState din dout β w).traceNorm ≤
        (4 * β / (D : ℝ)) * eucNorm (z - w) := fun z w ↦ by
    let Δ := reindexMat (din := din) (dout := dout) (clampedGUE D z - clampedGUE D w)
    have hdiff : clampedGUEChoiState din dout β z - clampedGUEChoiState din dout β w =
        (((2 * β / (D : ℝ) : ℝ) : ℂ)) •
          (Δ - partialTraceRight Δ ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      have hΔ : Δ = reindexMat (din := din) (dout := dout) (clampedGUE (din * dout) z) -
          reindexMat (din := din) (dout := dout) (clampedGUE (din * dout) w) := by
        dsimp only [Δ, D]; exact reindexMat_sub _ _
      rw [hΔ]
      ext p q
      simp only [clampedGUEChoiState, partialTraceRight_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
        Finset.sum_sub_distrib, D]
      ring
    rw [hdiff, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) hDpos.le)]
    have htri : (Δ - partialTraceRight Δ ⊗ₖ
        (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).traceNorm ≤
        2 * Real.sqrt D * frobNorm Δ := by
      rw [sub_eq_add_neg]
      calc (Δ + -(partialTraceRight Δ ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).traceNorm
          ≤ Δ.traceNorm + (-(partialTraceRight Δ ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).traceNorm :=
            Matrix.traceNorm_add_le _ _
        _ = Δ.traceNorm + (partialTraceRight Δ ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).traceNorm := by
            rw [Matrix.traceNorm_neg]
        _ ≤ Real.sqrt D * frobNorm Δ + Real.sqrt din * frobNorm (partialTraceRight Δ) := by
            refine add_le_add ?_ (traceNorm_kronecker_inv_one_le hdout _)
            simpa [Fintype.card_prod, Fintype.card_fin, D] using
              traceNorm_le_sqrt_card_mul_frobNorm Δ
        _ ≤ Real.sqrt D * frobNorm Δ + Real.sqrt din * (Real.sqrt dout * frobNorm Δ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (by simpa [Fintype.card_fin] using frobNorm_partialTraceRight_le Δ)
              (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt D * frobNorm Δ := by
            rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg din), ← Nat.cast_mul]; ring
    have hfrob : frobNorm Δ ≤ (Real.sqrt D)⁻¹ * eucNorm (z - w) := by
      rw [frobNorm_reindexMat]; exact frobNorm_clampedGUE_sub_le hD z w
    calc (2 * β / (D : ℝ)) * (Δ - partialTraceRight Δ ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).traceNorm
        ≤ (2 * β / (D : ℝ)) * (2 * Real.sqrt D * ((Real.sqrt D)⁻¹ * eucNorm (z - w))) := by
          refine mul_le_mul_of_nonneg_left
            (htri.trans (mul_le_mul_of_nonneg_left hfrob (by positivity)))
            (div_nonneg (by linarith) hDpos.le)
      _ = (4 * β / (D : ℝ)) * eucNorm (z - w) := by
          have h1 : Real.sqrt D * (Real.sqrt D)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hDpos).ne'
          linear_combination (4 * β / (D : ℝ) * eucNorm (z - w)) * h1
  let z₁ := fun i ↦ q₁ (Sum.inl i)
  let w₁ := fun i ↦ q₁ (Sum.inr i)
  let z₂ := fun i ↦ q₂ (Sum.inl i)
  let w₂ := fun i ↦ q₂ (Sum.inr i)
  have hrev : ∀ A B : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ,
      |A.traceNorm - B.traceNorm| ≤ (A - B).traceNorm := fun A B ↦ by
    rw [abs_le]
    constructor
    · have := Matrix.traceNorm_add_le (B - A) A
      rw [sub_add_cancel, ← neg_sub A B, Matrix.traceNorm_neg] at this; linarith
    · have := Matrix.traceNorm_add_le (A - B) B
      rw [sub_add_cancel] at this; linarith
  have h1 : |f q₁ - f q₂| ≤
      (clampedGUEChoiState din dout β z₁ - clampedGUEChoiState din dout β z₂).traceNorm +
      (clampedGUEChoiState din dout β w₁ - clampedGUEChoiState din dout β w₂).traceNorm := by
    refine (hrev _ _).trans ?_
    have heq : (clampedGUEChoiState din dout β z₁ - clampedGUEChoiState din dout β w₁) -
        (clampedGUEChoiState din dout β z₂ - clampedGUEChoiState din dout β w₂) =
        (clampedGUEChoiState din dout β z₁ - clampedGUEChoiState din dout β z₂) +
        -(clampedGUEChoiState din dout β w₁ - clampedGUEChoiState din dout β w₂) := by abel
    rw [heq]
    exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
  have hcs : eucNorm (z₁ - z₂) + eucNorm (w₁ - w₂) ≤ Real.sqrt 2 * eucNorm (q₁ - q₂) := by
    have hsq : eucNorm (q₁ - q₂) ^ 2 = eucNorm (z₁ - z₂) ^ 2 + eucNorm (w₁ - w₂) ^ 2 := by
      simp only [eucNorm_sq, Fintype.sum_sum_type, Pi.sub_apply, z₁, z₂, w₁, w₂]
    have h2 : (eucNorm (z₁ - z₂) + eucNorm (w₁ - w₂)) ^ 2 ≤ 2 * eucNorm (q₁ - q₂) ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (eucNorm (z₁ - z₂) - eucNorm (w₁ - w₂))]
    have h3 : (Real.sqrt 2 * eucNorm (q₁ - q₂)) ^ 2 = 2 * eucNorm (q₁ - q₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hrhs_nn : 0 ≤ Real.sqrt 2 * eucNorm (q₁ - q₂) :=
      mul_nonneg (Real.sqrt_nonneg 2) (eucNorm_nonneg (q₁ - q₂))
    nlinarith only [h2, h3, hrhs_nn, eucNorm_nonneg (z₁ - z₂), eucNorm_nonneg (w₁ - w₂)]
  calc |f q₁ - f q₂|
      ≤ (4 * β / (D : ℝ)) * eucNorm (z₁ - z₂) + (4 * β / (D : ℝ)) * eucNorm (w₁ - w₂) :=
        h1.trans (add_le_add (hsingle z₁ z₂) (hsingle w₁ w₂))
    _ = (4 * β / (D : ℝ)) * (eucNorm (z₁ - z₂) + eucNorm (w₁ - w₂)) := by ring
    _ ≤ (4 * β / (D : ℝ)) * (Real.sqrt 2 * eucNorm (q₁ - q₂)) :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg (by linarith) hDpos.le)
    _ = (4 * Real.sqrt 2 * β / (D : ℝ)) * eucNorm (q₁ - q₂) := by ring

/-- Partial-trace second moment of traceless `clampedGUE₀`:
`E[‖Tr₂(reindexMat (X₀(z)))‖₂²] ≤ (D * din / (D² - 1)) * E[Tr(X²)]`. -/
theorem integral_frobNorm_partialTraceRight_clampedGUE₀_sq_le {din dout : ℕ}
    (hdin : 0 < din) (hdout : 0 < dout) (hD2 : 2 ≤ din * dout) :
    let D := din * dout
    let μ := gaussPi (Fin D × Fin D)
    (∫ z, frobNorm (partialTraceRight (reindexMat (din := din) (dout := dout)
        (clampedGUE₀ D z))) ^ 2 ∂μ) ≤
      ((D : ℝ) * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) *
        ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ := by
  intro D μ
  have hD : 0 < D := Nat.mul_pos hdin hdout
  let B : (Fin D × Fin D → ℝ) → Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
    fun z ↦ reindexMat (din := din) (dout := dout) (clampedGUE₀ D z)
  have hrew : ∀ z, frobNorm (partialTraceRight (B z)) ^ 2 =
      (∑ a : Fin din, ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
        clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
        clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b'))).re := fun z ↦ by
    rw [frobNorm_sq, re_trace_conjTranspose_mul_self, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [partialTraceRight_apply]
    have hconj : star (∑ b' : Fin dout, B z (a, b') (c, b')) =
        ∑ b' : Fin dout, B z (c, b') (a, b') := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have hH := reindexMat_isHermitian (din := din) (dout := dout) (clampedGUE₀_isHermitian D z)
      simpa [B] using congrFun (congrFun hH.eq (c, b')) (a, b')
    have hns : ((Complex.normSq (∑ b : Fin dout, B z (a, b) (c, b)) : ℝ) : ℂ) =
        (∑ b : Fin dout, B z (a, b) (c, b)) * (∑ b' : Fin dout, B z (c, b') (a, b')) := by
      rw [← hconj, Complex.star_def, Complex.mul_conj]
    rw [← Complex.ofReal_re (Complex.normSq _), hns]
    simp only [Finset.sum_mul, Finset.mul_sum, B, reindexMat_apply]
    rw [Finset.sum_comm]
  change (∫ z, frobNorm (partialTraceRight (B z)) ^ 2 ∂μ) ≤ _
  simp_rw [hrew]
  have hint_t : ∀ (a c : Fin din) (b b' : Fin dout), Integrable (fun z ↦
      clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
      clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b'))) μ := fun a c b b' ↦ by
    have hcont : Continuous (fun z ↦
        clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
        clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b'))) :=
      (((continuous_apply _).comp ((continuous_apply _).comp (continuous_clampedGUE₀ hD))).mul
        ((continuous_apply _).comp ((continuous_apply _).comp (continuous_clampedGUE₀ hD))))
    refine (integrable_const (4 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hX0 := clampedGUE₀_opNorm_le_two hD z
    rw [norm_mul]
    have h1 := (norm_entry_le_opNorm _ (finProdFinEquiv (a, b))
      (finProdFinEquiv (c, b))).trans hX0
    have h2 := (norm_entry_le_opNorm _ (finProdFinEquiv (c, b'))
      (finProdFinEquiv (a, b'))).trans hX0
    nlinarith [norm_nonneg (clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b))),
      norm_nonneg (clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b')))]
  have hre_comm : (∫ z, (∑ a : Fin din, ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
      clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
      clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b'))).re ∂μ) =
      (∫ z, ∑ a : Fin din, ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
        clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
        clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b')) ∂μ).re :=
    Complex.reCLM.integral_comp_comm (integrable_finsetSum univ fun a _ ↦
      integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun b _ ↦
        integrable_finsetSum univ fun b' _ ↦ hint_t a c b b')
  rw [hre_comm, integral_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun c _ ↦
    integrable_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun b' _ ↦ hint_t a c b b']
  have heval : (∑ a : Fin din, ∫ z, ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
      clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
      clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b')) ∂μ) =
      ((((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) *
        ((D : ℝ) * (din : ℝ) ^ 2 * (dout : ℝ) - (din : ℝ) * (dout : ℝ) ^ 2) : ℝ) : ℂ) := by
    have ha : ∀ a : Fin din, (∫ z, ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
        clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) *
        clampedGUE₀ D z (finProdFinEquiv (c, b')) (finProdFinEquiv (a, b')) ∂μ) =
        (((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) : ℂ) /
          ((D : ℂ) * ((D : ℂ) ^ 2 - 1))) *
        ∑ c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
          ((D : ℂ) * (if b = b' then (1 : ℂ) else 0) - (if a = c then (1 : ℂ) else 0)) :=
      fun a ↦ by
        rw [integral_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun b _ ↦
          integrable_finsetSum univ fun b' _ ↦ hint_t a c b b', Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun b' _ ↦ hint_t a c b b',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum univ fun b' _ ↦ hint_t a c b b', Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [integral_clampedGUE₀_entry_mul hD2]
        congr 1
        by_cases hbb : b = b' <;> by_cases hac : a = c <;>
          simp [hbb, hac, D]
    simp_rw [ha, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hS1 : ∑ _a : Fin din, ∑ _c : Fin din, ∑ b : Fin dout, ∑ b' : Fin dout,
        (D : ℂ) * (if b = b' then (1 : ℂ) else 0) = (D : ℂ) * (din : ℂ) ^ 2 * (dout : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hS2 : ∑ a : Fin din, ∑ c : Fin din, ∑ _b : Fin dout, ∑ _b' : Fin dout,
        (if a = c then (1 : ℂ) else 0) = (din : ℂ) * (dout : ℂ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hS1, hS2]
    push_cast; ring
  rw [heval, Complex.ofReal_re]
  have hD_cast : (D : ℝ) = (din : ℝ) * (dout : ℝ) := Nat.cast_mul din dout
  have hD2_r : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hden_pos : 0 < (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by nlinarith
  have htrX0_le_X : (∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) ≤
      ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ :=
    integral_mono (integrable_trace_clampedGUE₀_sq hD) (integrable_trace_clampedGUE_sq hD)
      fun z ↦ trace_clampedGUE₀_sq_le hD z
  have htrX0_nn : 0 ≤ ∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ :=
    integral_nonneg fun z ↦ by
      rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE₀_isHermitian D z)]
      exact sq_nonneg _
  have hfac : (D : ℝ) * (din : ℝ) ^ 2 * (dout : ℝ) - (din : ℝ) * (dout : ℝ) ^ 2 ≤
      (D : ℝ) ^ 2 * (din : ℝ) := by
    have h1 : (D : ℝ) * (din : ℝ) ^ 2 * (dout : ℝ) = (D : ℝ) ^ 2 * (din : ℝ) := by
      rw [hD_cast]; ring
    have h2 : (0 : ℝ) ≤ (din : ℝ) * (dout : ℝ) ^ 2 := by positivity
    linarith only [h1, h2]
  calc ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) *
        ((D : ℝ) * (din : ℝ) ^ 2 * (dout : ℝ) - (din : ℝ) * (dout : ℝ) ^ 2)
      ≤ ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) * ((D : ℝ) ^ 2 * (din : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (div_nonneg htrX0_nn hden_pos.le)
    _ ≤ ((∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) * ((D : ℝ) ^ 2 * (din : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htrX0_le_X hden_pos.le)
          (by positivity)
    _ = ((D : ℝ) * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) *
          ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ := by
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        have hD2ne : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hDne, hD2ne]

/-- **Pairwise exponential concentration tail for the Clamped-GUE Choi state family**:
for `1 ≤ din`, `4 ≤ dout`, `256 ≤ din * dout`, and `0 < ε ≤ 1/16`, at `β = 3 ε`
(which ensures `|Φ_z| ≤ 12 ε ≤ 3/4`),
`P_{(z,z')}(‖J_z - J_{z'}‖₁ ≤ 2 ε) ≤ exp (-(din * dout)² / 4800)`. -/
theorem clampedGUEChoiState_pairwise_tail {din dout : ℕ}
    (hdin : 1 ≤ din) (hdout : 4 ≤ dout) (hD256 : 256 ≤ din * dout)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let D := din * dout
    let ι := Fin D × Fin D
    ((gaussPi ι).prod (gaussPi ι)).real
        {p | (clampedGUEChoiState din dout (3 * ε) p.1 -
          clampedGUEChoiState din dout (3 * ε) p.2).traceNorm ≤ 2 * ε} ≤
      Real.exp (-((D : ℝ) ^ 2) / 4800) := by
  intro D ι
  have hdin_pos : 0 < din := by omega
  have hdout_pos : 0 < dout := by omega
  have hD : 0 < D := Nat.mul_pos hdin_pos hdout_pos
  have hD2 : 2 ≤ D := by omega
  have hD128 : 128 ≤ D := by omega
  have hD256_r : (256 : ℝ) ≤ D := by exact_mod_cast hD256
  have hdout4_r : (4 : ℝ) ≤ dout := by exact_mod_cast hdout
  let μ := gaussPi ι
  let β : ℝ := 3 * ε
  let fProd : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦
    (clampedGUEChoiState din dout β p.1 - clampedGUEChoiState din dout β p.2).traceNorm
  let fSum : (ι ⊕ ι → ℝ) → ℝ := fun q ↦ fProd (sumGaussEquiv ι q)
  let α : ℝ := (D : ℝ)⁻¹ * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ
  have hα_ge : (499 / 1000 : ℝ) ≤ α := by
    have hge := integral_trace_clampedGUE_sq_ge hD
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (Nat.cast_nonneg D))
    have hsimp : (D : ℝ)⁻¹ * ((D : ℝ) / 2 - (4 * (D : ℝ))⁻¹) =
        1 / 2 - 1 / (4 * (D : ℝ) ^ 2) := by
      field_simp [show (D : ℝ) ≠ 0 by linarith]
    rw [hsimp] at hmul
    have h1 : 1 / (4 * (D : ℝ) ^ 2) ≤ (1 / 1000 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have htrX2_eq : (∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ) = α * (D : ℝ) := by
    dsimp only [α]; field_simp [show (D : ℝ) ≠ 0 by linarith]
  have hE_X_tr1 : (994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) ≤
      ∫ p : (ι → ℝ) × (ι → ℝ),
        (reindexMat (din := din) (dout := dout)
          (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm ∂(μ.prod μ) :=
    integral_traceNorm_clampedGUE_sub_ge hdin (by omega) hD128
  -- Upper bound expected traceless partial-trace term `≤ 0.355 * √α * D`
  let P : (ι → ℝ) → Matrix (Fin din) (Fin din) ℂ := fun z ↦
    partialTraceRight (reindexMat (din := din) (dout := dout) (clampedGUE₀ D z))
  have hP_cont : Continuous P := by
    refine continuous_pi fun a ↦ continuous_pi fun c ↦ ?_
    have hrew : (fun z : ι → ℝ ↦ P z a c) = fun z ↦
        ∑ b : Fin dout, clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b)) :=
      funext fun z ↦ by simp only [P, partialTraceRight_apply, reindexMat_apply]
    rw [hrew]
    have hsum : ∀ s : Finset (Fin dout),
        Continuous (fun z : ι → ℝ ↦
          ∑ b ∈ s, clampedGUE₀ D z (finProdFinEquiv (a, b)) (finProdFinEquiv (c, b))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert b s hb ih =>
        simp_rw [Finset.sum_insert hb]
        exact ((continuous_apply _).comp ((continuous_apply _).comp
          (continuous_clampedGUE₀ hD))).add ih
    exact hsum univ
  have hP_bdd : ∀ z : ι → ℝ, frobNorm (P z) ≤ 2 * (D : ℝ) := fun z ↦ by
    have hX0 := clampedGUE₀_opNorm_le_two hD z
    have h1 := frobNorm_partialTraceRight_le
      (reindexMat (din := din) (dout := dout) (clampedGUE₀ D z))
    rw [Fintype.card_fin, frobNorm_reindexMat] at h1
    have h2 := frobNorm_le_sqrt_card_mul_opNorm (clampedGUE₀ D z)
    rw [Fintype.card_fin] at h2
    have h3 : Real.sqrt dout ≤ Real.sqrt D := Real.sqrt_le_sqrt (by
      exact_mod_cast Nat.le_mul_of_pos_left dout hdin_pos)
    have h4 : frobNorm (clampedGUE₀ D z) ≤ 2 * Real.sqrt D := by
      nlinarith [Real.sqrt_nonneg (D : ℝ)]
    calc frobNorm (P z) ≤ Real.sqrt dout * frobNorm (clampedGUE₀ D z) := h1
      _ ≤ Real.sqrt D * (2 * Real.sqrt D) :=
          mul_le_mul h3 h4 (frobNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt D * Real.sqrt D) := by ring
      _ = 2 * (D : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg D)]
  have hP_herm : ∀ z, (P z).IsHermitian := fun z ↦ by
    ext a c
    simp only [P, Matrix.conjTranspose_apply, partialTraceRight_apply, reindexMat_apply,
      star_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have := congrFun (congrFun (clampedGUE₀_isHermitian D z).eq (finProdFinEquiv (a, b)))
      (finProdFinEquiv (c, b))
    simpa using this
  have hcont_Pdiff : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ frobNorm (P p.1 - P p.2)) := by
    have hrew : (fun p : (ι → ℝ) × (ι → ℝ) ↦ frobNorm (P p.1 - P p.2)) =
        fun p ↦ Real.sqrt (∑ a : Fin din, ∑ c : Fin din, Complex.normSq ((P p.1 - P p.2) a c)) :=
      funext fun p ↦ frobNorm_eq_sqrt_sum_normSq _
    rw [hrew]
    refine Real.continuous_sqrt.comp ?_
    have hsum1 : ∀ s : Finset (Fin din),
        Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
          ∑ a ∈ s, ∑ c : Fin din, Complex.normSq ((P p.1 - P p.2) a c)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum2 : ∀ t : Finset (Fin din),
            Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
              ∑ c ∈ t, Complex.normSq ((P p.1 - P p.2) a c)) := by
          intro t; induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert c t hc ih2 =>
            simp_rw [Finset.sum_insert hc]
            exact (Complex.continuous_normSq.comp ((continuous_apply c).comp
              ((continuous_apply a).comp
                ((hP_cont.comp continuous_fst).sub (hP_cont.comp continuous_snd))))).add ih2
        exact (hsum2 univ).add ih
    exact hsum1 univ
  have hint_Pdiff : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ frobNorm (P p.1 - P p.2))
      (μ.prod μ) :=
    (integrable_const (4 * (D : ℝ))).mono' hcont_Pdiff.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _), sub_eq_add_neg]
        have := frobNorm_add_le (P p.1) (-P p.2)
        have hneg : frobNorm (-P p.2) = frobNorm (P p.2) := by
          simpa using frobNorm_smul (-1 : ℂ) (P p.2)
        linarith [hP_bdd p.1, hP_bdd p.2])
  have hE_Pdiff_sq : (∫ p : (ι → ℝ) × (ι → ℝ), frobNorm (P p.1 - P p.2) ^ 2 ∂(μ.prod μ)) ≤
      (2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α := by
    have hexp : ∀ p : (ι → ℝ) × (ι → ℝ), frobNorm (P p.1 - P p.2) ^ 2 =
        frobNorm (P p.1) ^ 2 + frobNorm (P p.2) ^ 2 - 2 * (P p.1 * P p.2).trace.re := fun p ↦ by
      rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, Matrix.conjTranspose_sub, (hP_herm p.1).eq,
        (hP_herm p.2).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (P p.2) (P p.1)]
      simp only [Complex.sub_re]; ring
    simp_rw [hexp]
    have hcont_Psq : Continuous (fun z : ι → ℝ ↦ frobNorm (P z) ^ 2) := by
      have hrew : (fun z : ι → ℝ ↦ frobNorm (P z) ^ 2) = fun z ↦ (P z * P z).trace.re :=
        funext fun z ↦ (isHermitian_trace_mul_self_eq_frobNorm_sq (hP_herm z)).symm
      rw [hrew]; exact continuous_trace_re_of_continuous (hP_cont.mul hP_cont)
    have hint_Psq : Integrable (fun z ↦ frobNorm (P z) ^ 2) μ :=
      (integrable_const ((2 * (D : ℝ)) ^ 2)).mono' hcont_Psq.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (frobNorm_nonneg _) (hP_bdd z) 2)
    have hint_Pcross : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ (P p.1 * P p.2).trace.re)
        (μ.prod μ) := by
      refine (integrable_const ((2 * (D : ℝ)) ^ 2)).mono'
        (continuous_trace_re_of_continuous
          ((hP_cont.comp continuous_fst).mul (hP_cont.comp continuous_snd))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs : |(P p.1 * P p.2).trace.re| ≤ frobNorm (P p.1) * frobNorm (P p.2) := by
        calc |(P p.1 * P p.2).trace.re|
            ≤ ‖(P p.1 * P p.2).trace‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ a : Fin din, ∑ c : Fin din, ‖P p.1 a c‖ * ‖P p.2 c a‖ := by
              rw [Matrix.trace]
              calc ‖∑ a : Fin din, (P p.1 * P p.2) a a‖
                  ≤ ∑ a : Fin din, ‖∑ c : Fin din, P p.1 a c * P p.2 c a‖ := norm_sum_le _ _
                _ ≤ ∑ a : Fin din, ∑ c : Fin din, ‖P p.1 a c‖ * ‖P p.2 c a‖ :=
                    Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
                      (Finset.sum_le_sum fun c _ ↦ by rw [norm_mul])
          _ = ∑ q : Fin din × Fin din, ‖P p.1 q.1 q.2‖ * ‖P p.2 q.2 q.1‖ :=
              (Fintype.sum_prod_type
                (fun q : Fin din × Fin din ↦ ‖P p.1 q.1 q.2‖ * ‖P p.2 q.2 q.1‖)).symm
          _ ≤ Real.sqrt (∑ q : Fin din × Fin din, ‖P p.1 q.1 q.2‖ ^ 2) *
              Real.sqrt (∑ q : Fin din × Fin din, ‖P p.2 q.2 q.1‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt univ _ _
          _ = frobNorm (P p.1) * frobNorm (P p.2) := by
              congr 1
              · rw [frobNorm_eq_sqrt_sum_normSq, Fintype.sum_prod_type]
                congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
                  (Complex.normSq_eq_norm_sq _).symm
              · rw [frobNorm_eq_sqrt_sum_normSq, Fintype.sum_prod_type, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
                  (Complex.normSq_eq_norm_sq _).symm
      exact hcs.trans (by
        have := mul_le_mul (hP_bdd p.1) (hP_bdd p.2) (frobNorm_nonneg _) (by positivity)
        linarith [sq (2 * (D : ℝ))])
    have hP12 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        frobNorm (P p.1) ^ 2 + frobNorm (P p.2) ^ 2) (μ.prod μ) :=
      (hint_Psq.comp_fst μ).add (hint_Psq.comp_snd μ)
    have h2Pc : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        2 * (P p.1 * P p.2).trace.re) (μ.prod μ) :=
      hint_Pcross.const_mul 2
    rw [integral_sub hP12 h2Pc,
      integral_add (hint_Psq.comp_fst μ) (hint_Psq.comp_snd μ), integral_const_mul]
    have hP0 : (∫ w, P w ∂μ) = 0 := by
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin din) (Fin din) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ partialTraceRight (reindexMat (din := din) (dout := dout) M)
            map_add' := fun M N ↦ by
              ext a c; simp [partialTraceRight_apply, reindexMat_apply, Finset.sum_add_distrib]
            map_smul' := fun r M ↦ by
              ext a c
              simp [partialTraceRight_apply, reindexMat_apply, Finset.mul_sum, Complex.real_smul] }
      have hintX0 : Integrable (clampedGUE₀ D) μ :=
        (integrable_const (2 : ℝ)).mono' (continuous_clampedGUE₀ hD).aestronglyMeasurable
          (ae_of_all _ fun w ↦ clampedGUE₀_opNorm_le_two hD w)
      change (∫ w, L (clampedGUE₀ D w) ∂μ) = 0
      rw [L.integral_comp_comm hintX0, integral_clampedGUE₀_eq_zero hD, map_zero]
    have hcross0 : (∫ p : (ι → ℝ) × (ι → ℝ), (P p.1 * P p.2).trace.re ∂(μ.prod μ)) = 0 := by
      rw [integral_prod _ hint_Pcross]
      have h0 : ∀ z, (∫ w, (P z * P w).trace.re ∂μ) = 0 := fun z ↦ by
        let L : Matrix (Fin din) (Fin din) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ (P z * M).trace.re
            map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun r M ↦ by
              simp [Matrix.trace_smul, Complex.real_smul] }
        have hintP : Integrable P μ :=
          (integrable_const (2 * (D : ℝ))).mono' hP_cont.aestronglyMeasurable
            (ae_of_all _ fun w ↦ (opNorm_le_frobNorm (P w)).trans (hP_bdd w))
        change (∫ w, L (P w) ∂μ) = 0
        rw [L.integral_comp_comm hintP, hP0, map_zero]
      simp_rw [h0, integral_zero]
    have h1 : (∫ p : (ι → ℝ) × (ι → ℝ), frobNorm (P p.1) ^ 2 ∂(μ.prod μ)) =
        ∫ z, frobNorm (P z) ^ 2 ∂μ := by
      rw [integral_prod _ (hint_Psq.comp_fst μ)]; simp [integral_const, probReal_univ]
    have h2 : (∫ p : (ι → ℝ) × (ι → ℝ), frobNorm (P p.2) ^ 2 ∂(μ.prod μ)) =
        ∫ z, frobNorm (P z) ^ 2 ∂μ := by
      rw [integral_prod _ (hint_Psq.comp_snd μ)]; simp [integral_const, probReal_univ]
    rw [h1, h2, hcross0]
    have hle := integral_frobNorm_partialTraceRight_clampedGUE₀_sq_le hdin_pos hdout_pos hD2
    dsimp only at hle
    rw [htrX2_eq] at hle
    have hrew : 2 * (((D : ℝ) * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * (α * (D : ℝ))) =
        (2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α := by ring
    linarith
  have hE_Pdiff : (∫ p : (ι → ℝ) × (ι → ℝ), frobNorm (P p.1 - P p.2) ∂(μ.prod μ)) ≤
      Real.sqrt ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α) := by
    have hint2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ frobNorm (P p.1 - P p.2) ^ 2)
        (μ.prod μ) :=
      (integrable_const ((4 * (D : ℝ)) ^ 2)).mono' (hcont_Pdiff.pow 2).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri : frobNorm (P p.1 - P p.2) ≤ 4 * (D : ℝ) := by
            rw [sub_eq_add_neg]
            have := frobNorm_add_le (P p.1) (-P p.2)
            have hneg : frobNorm (-P p.2) = frobNorm (P p.2) := by
              simpa using frobNorm_smul (-1 : ℂ) (P p.2)
            linarith [hP_bdd p.1, hP_bdd p.2]
          exact pow_le_pow_left₀ (frobNorm_nonneg _) htri 2)
    have hjensen := sq_integral_le_integral_sq hint_Pdiff hint2
    have hsq := hjensen.trans hE_Pdiff_sq
    have hL_nn : 0 ≤ ∫ p, frobNorm (P p.1 - P p.2) ∂(μ.prod μ) :=
      integral_nonneg fun _ ↦ frobNorm_nonneg _
    have hR_nn : 0 ≤ (2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α := by
      have : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith only [hD256_r]
      have : 0 ≤ α := by linarith only [hα_ge]
      positivity
    nlinarith only [hsq, hL_nn, Real.sq_sqrt hR_nn,
      Real.sqrt_nonneg ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α)]
  -- Bound `E[|Tr X(z)|] ≤ π`
  have hint_tr_abs : Integrable (fun z ↦ |(clampedGUE D z).trace.re|) μ := by
    have hlip : ∀ u v, |(clampedGUE D u).trace.re - (clampedGUE D v).trace.re| ≤
        1 * eucNorm (u - v) := fun u v ↦ by simpa using abs_trace_clampedGUE_sub_le hD u v
    refine (integrable_const (D : ℝ)).mono'
      (continuous_abs.comp (continuous_of_eucLipschitz zero_le_one hlip)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |(clampedGUE D z).trace.re| ≤ ‖(clampedGUE D z).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin D, ‖clampedGUE D z i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (norm_entry_le_opNorm _ i i).trans (clampedGUE_opNorm_le_one D z)
      _ = D := by simp
  have hE_absTr : (∫ z, |(clampedGUE D z).trace.re| ∂μ) ≤ Real.pi := by
    have hlip : ∀ u v, |(clampedGUE D u).trace.re - (clampedGUE D v).trace.re| ≤
        1 * eucNorm (u - v) := fun u v ↦ by simpa using abs_trace_clampedGUE_sub_le hD u v
    have hcont : Continuous (fun z ↦ |(clampedGUE D z).trace.re|) :=
      continuous_abs.comp (continuous_of_eucLipschitz zero_le_one hlip)
    have hbdd : ∀ z, |(clampedGUE D z).trace.re| ≤ D := fun z ↦ by
      calc |(clampedGUE D z).trace.re| ≤ ‖(clampedGUE D z).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin D, ‖clampedGUE D z i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            (norm_entry_le_opNorm _ i i).trans (clampedGUE_opNorm_le_one D z)
        _ = D := by simp
    have hint2 : Integrable (fun z ↦ |(clampedGUE D z).trace.re| ^ 2) μ :=
      (integrable_const ((D : ℝ) ^ 2)).mono' (hcont.pow 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd z) 2)
    have hj := sq_integral_le_integral_sq hint_tr_abs hint2
    simp_rw [sq_abs] at hj
    have hsq := hj.trans (integral_trace_clampedGUE_sq_le hD)
    have hL_nn : 0 ≤ ∫ z, |(clampedGUE D z).trace.re| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith only [hsq, hL_nn, Real.pi_pos]
  -- Pointwise lower bound on `fProd p`
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith only [hε0]
  have hfProd_pt : ∀ p : (ι → ℝ) × (ι → ℝ),
      (2 * β / (D : ℝ)) *
        ((reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm -
         Real.sqrt din * frobNorm (P p.1 - P p.2) -
         |(clampedGUE D p.1).trace.re| - |(clampedGUE D p.2).trace.re|) ≤ fProd p := fun p ↦ by
    let Δ := reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2)
    let K1 := (P p.1 - P p.2) ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))
    let K2 := (((clampedGUE D p.1).trace - (clampedGUE D p.2).trace) * (D : ℂ)⁻¹) •
      (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)
    have hdiff_eq : clampedGUEChoiState din dout β p.1 - clampedGUEChoiState din dout β p.2 =
        (((2 * β / (D : ℝ) : ℝ) : ℂ)) • (Δ - K1 - K2) := by
      have hp1 := clampedGUE_perturbation_eq_traceless (din := din) hdout_pos p.1
      have hp2 := clampedGUE_perturbation_eq_traceless (din := din) hdout_pos p.2
      dsimp only at hp1 hp2
      have hsub0 : reindexMat (din := din) (dout := dout) (clampedGUE₀ D p.1) -
          reindexMat (din := din) (dout := dout) (clampedGUE₀ D p.2) = Δ - K2 := by
        dsimp only [Δ, K2]
        rw [clampedGUE₀_eq, clampedGUE₀_eq, reindexMat_sub, reindexMat_sub, reindexMat_sub,
          reindexMat_smul, reindexMat_smul, reindexMat_one]
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        ring
      calc clampedGUEChoiState din dout β p.1 - clampedGUEChoiState din dout β p.2
          = (((2 * β / (D : ℝ) : ℝ) : ℂ)) •
              ((reindexMat (clampedGUE (din * dout) p.1) -
                  partialTraceRight (reindexMat (clampedGUE (din * dout) p.1)) ⊗ₖ
                    (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) -
               (reindexMat (clampedGUE (din * dout) p.2) -
                  partialTraceRight (reindexMat (clampedGUE (din * dout) p.2)) ⊗ₖ
                    (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))) := by
            ext x y; simp only [clampedGUEChoiState, Matrix.add_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, D]; ring
        _ = (((2 * β / (D : ℝ) : ℝ) : ℂ)) • (Δ - K1 - K2) := by
            rw [hp1, hp2]
            congr 1
            have hK1_eq : partialTraceRight (reindexMat (clampedGUE₀ (din * dout) p.1)) ⊗ₖ
                  (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) -
                partialTraceRight (reindexMat (clampedGUE₀ (din * dout) p.2)) ⊗ₖ
                  (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) = K1 := by
              ext ⟨a, b⟩ ⟨c, e⟩
              simp only [K1, P, Matrix.sub_apply, kroneckerMap_apply, D]; ring
            have hsub0' : reindexMat (clampedGUE₀ (din * dout) p.1) -
                reindexMat (clampedGUE₀ (din * dout) p.2) = Δ - K2 := hsub0
            ext x y
            have h1 := congrFun (congrFun hsub0' x) y
            have h2 := congrFun (congrFun hK1_eq x) y
            simp only [Matrix.sub_apply] at h1 h2 ⊢
            linear_combination h1 - h2
    have hcoeff_nn : 0 ≤ 2 * β / (D : ℝ) :=
      div_nonneg (by linarith only [hβ_nn]) (Nat.cast_nonneg D)
    change (2 * β / (D : ℝ)) * _ ≤ (clampedGUEChoiState din dout β p.1 -
      clampedGUEChoiState din dout β p.2).traceNorm
    rw [hdiff_eq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hcoeff_nn]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    have htri : Δ.traceNorm ≤ (Δ - K1 - K2).traceNorm + K1.traceNorm + K2.traceNorm := by
      have h1 := Matrix.traceNorm_add_le (Δ - K1 - K2) (K1 + K2)
      have heq : (Δ - K1 - K2) + (K1 + K2) = Δ := by abel
      rw [heq] at h1
      have h2 := Matrix.traceNorm_add_le K1 K2
      linarith only [h1, h2]
    have hK1 : K1.traceNorm ≤ Real.sqrt din * frobNorm (P p.1 - P p.2) :=
      traceNorm_kronecker_inv_one_le hdout_pos (P p.1 - P p.2)
    have hK2 : K2.traceNorm ≤ |(clampedGUE D p.1).trace.re| + |(clampedGUE D p.2).trace.re| := by
      rw [Matrix.traceNorm_smul, norm_mul, norm_inv, Complex.norm_natCast]
      have h1norm : (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ).traceNorm =
          (D : ℝ) := by
        rw [posSemidef_traceNorm_eq_re_trace PosSemidef.one, Matrix.trace_one,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Complex.natCast_re]
      rw [h1norm, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      have hre_z : ∀ z : ι → ℝ,
          (clampedGUE D z).trace = (((clampedGUE D z).trace.re : ℝ) : ℂ) := fun z ↦
        complex_eq_ofReal_re_of_star_eq (by
          rw [← Matrix.trace_conjTranspose, (clampedGUE_isHermitian D z).eq])
      rw [hre_z p.1, hre_z p.2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sub _ _
    linarith
  -- Step 1: Integrate `hfProd_pt` to get `2.55 * ε ≤ ∫ p, fProd p ∂(μ.prod μ)`
  let K : ℝ := 4 * Real.sqrt 2 * β / (D : ℝ)
  have hK_pos : 0 < K := by dsimp only [K, β]; positivity
  have hfSum_lip : ∀ q₁ q₂ : ι ⊕ ι → ℝ, |fSum q₁ - fSum q₂| ≤ K * eucNorm (q₁ - q₂) := by
    intro q₁ q₂
    have h := clampedGUEChoiState_pairwise_lipschitz hdin_pos hdout_pos hβ_nn q₁ q₂
    dsimp only at h
    simpa only [fSum, fProd, sumGaussEquiv_apply, K, D] using h
  have hfSum_int : Integrable fSum (gaussPi (ι ⊕ ι)) :=
    integrable_of_eucLipschitz hK_pos.le hfSum_lip
  have hmp_sum := measurePreserving_sumGaussEquiv ι
  have hfProd_int : Integrable fProd (μ.prod μ) :=
    (hmp_sum.integrable_comp_emb (sumGaussEquiv ι).measurableEmbedding).mp hfSum_int
  have hE_fProd : (255 / 100 : ℝ) * ε ≤ ∫ p, fProd p ∂(μ.prod μ) := by
    have hint_u : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (reindexMat (din := din) (dout := dout)
          (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm) (μ.prod μ) := by
      have hlip_u : ∀ q₁ q₂ : ι ⊕ ι → ℝ,
          |(reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₁ ∘ Sum.inr))).traceNorm -
           (reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₂ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inr))).traceNorm| ≤
          Real.sqrt 2 * eucNorm (q₁ - q₂) := fun q₁ q₂ ↦ by
        have h1 : ∀ A B : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ,
            |A.traceNorm - B.traceNorm| ≤ (A - B).traceNorm := fun A B ↦ by
          rw [abs_le]; constructor
          · have := Matrix.traceNorm_add_le (B - A) A
            rw [sub_add_cancel, ← neg_sub A B, Matrix.traceNorm_neg] at this; linarith
          · have := Matrix.traceNorm_add_le (A - B) B
            rw [sub_add_cancel] at this; linarith
        refine (h1 _ _).trans ?_
        have h2 := traceNorm_le_sqrt_card_mul_frobNorm
          (reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₁ ∘ Sum.inr)) -
           reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₂ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inr)))
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← reindexMat_sub,
          frobNorm_reindexMat] at h2
        have heq : (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₁ ∘ Sum.inr)) -
            (clampedGUE D (q₂ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inr)) =
            (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inl)) +
            -(clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr)) := by abel
        rw [heq] at h2
        have htri := frobNorm_add_le (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inl))
          (-(clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr)))
        have hneg : frobNorm (-(clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr))) =
            frobNorm (clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr)) := by
          have h := frobNorm_smul (-1 : ℂ)
            (clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr))
          simp only [neg_one_smul, norm_neg, norm_one, one_mul] at h
          exact h
        rw [hneg] at htri
        have h3 := frobNorm_clampedGUE_sub_le hD (q₁ ∘ Sum.inl) (q₂ ∘ Sum.inl)
        have h4 := frobNorm_clampedGUE_sub_le hD (q₁ ∘ Sum.inr) (q₂ ∘ Sum.inr)
        have hcs : eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
            eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)) ≤ Real.sqrt 2 * eucNorm (q₁ - q₂) := by
          have hsq : eucNorm (q₁ - q₂) ^ 2 =
              eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) ^ 2 +
              eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)) ^ 2 := by
            simp [eucNorm_sq, Fintype.sum_sum_type]
          have h2le : (eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
              eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr))) ^ 2 ≤ 2 * eucNorm (q₁ - q₂) ^ 2 := by
            rw [hsq]; nlinarith [sq_nonneg (eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) -
              eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)))]
          have h3eq : (Real.sqrt 2 * eucNorm (q₁ - q₂)) ^ 2 = 2 * eucNorm (q₁ - q₂) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have hrhs_nn : 0 ≤ Real.sqrt 2 * eucNorm (q₁ - q₂) :=
            mul_nonneg (Real.sqrt_nonneg 2) (eucNorm_nonneg (q₁ - q₂))
          nlinarith only [h2le, h3eq, hrhs_nn,
            eucNorm_nonneg ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)),
            eucNorm_nonneg ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr))]
        have hinv : Real.sqrt D * (Real.sqrt D)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne'
        have hfrob_le : frobNorm (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inl) +
            -(clampedGUE D (q₁ ∘ Sum.inr) - clampedGUE D (q₂ ∘ Sum.inr))) ≤
            (Real.sqrt D)⁻¹ * (eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
              eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr))) := by
          linarith only [htri, h3, h4]
        have hstep : (reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₁ ∘ Sum.inr)) -
            reindexMat (din := din) (dout := dout)
              (clampedGUE D (q₂ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inr))).traceNorm ≤
            Real.sqrt D * ((Real.sqrt D)⁻¹ * (eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
              eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)))) := by
          rw [← reindexMat_sub, heq]
          exact h2.trans (mul_le_mul_of_nonneg_left hfrob_le (Real.sqrt_nonneg (D : ℝ)))
        calc (reindexMat (din := din) (dout := dout)
                (clampedGUE D (q₁ ∘ Sum.inl) - clampedGUE D (q₁ ∘ Sum.inr)) -
              reindexMat (din := din) (dout := dout)
                (clampedGUE D (q₂ ∘ Sum.inl) - clampedGUE D (q₂ ∘ Sum.inr))).traceNorm
            ≤ Real.sqrt D * ((Real.sqrt D)⁻¹ * (eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
                eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)))) := hstep
          _ = eucNorm ((q₁ ∘ Sum.inl) - (q₂ ∘ Sum.inl)) +
                eucNorm ((q₁ ∘ Sum.inr) - (q₂ ∘ Sum.inr)) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ Real.sqrt 2 * eucNorm (q₁ - q₂) := hcs
      have hint_u_sum : Integrable ((fun p : (ι → ℝ) × (ι → ℝ) ↦
          (reindexMat (din := din) (dout := dout)
            (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm) ∘
              sumGaussEquiv ι) (gaussPi (ι ⊕ ι)) := by
        have hcomp : ((fun p : (ι → ℝ) × (ι → ℝ) ↦
            (reindexMat (din := din) (dout := dout)
              (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm) ∘ sumGaussEquiv ι) =
            fun q : ι ⊕ ι → ℝ ↦ (reindexMat (din := din) (dout := dout)
              (clampedGUE D (q ∘ Sum.inl) - clampedGUE D (q ∘ Sum.inr))).traceNorm :=
          funext fun q ↦ by simp only [Function.comp_apply, sumGaussEquiv_apply]; rfl
        rw [hcomp]
        exact integrable_of_eucLipschitz (Real.sqrt_nonneg 2) hlip_u
      exact (hmp_sum.integrable_comp_emb (sumGaussEquiv ι).measurableEmbedding).mp hint_u_sum
    have hL1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm -
        Real.sqrt din * frobNorm (P p.1 - P p.2)) (μ.prod μ) :=
      hint_u.sub (hint_Pdiff.const_mul _)
    have hL2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm -
        Real.sqrt din * frobNorm (P p.1 - P p.2) - |(clampedGUE D p.1).trace.re|) (μ.prod μ) :=
      hL1.sub (hint_tr_abs.comp_fst μ)
    have hL_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (2 * β / (D : ℝ)) *
          ((reindexMat (din := din) (dout := dout)
              (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm -
           Real.sqrt din * frobNorm (P p.1 - P p.2) -
           |(clampedGUE D p.1).trace.re| - |(clampedGUE D p.2).trace.re|)) (μ.prod μ) :=
      (hL2.sub (hint_tr_abs.comp_snd μ)).const_mul _
    have hmono := integral_mono hL_int hfProd_int hfProd_pt
    rw [integral_const_mul, integral_sub hL2 (hint_tr_abs.comp_snd μ),
      integral_sub hL1 (hint_tr_abs.comp_fst μ), integral_sub hint_u (hint_Pdiff.const_mul _),
      integral_const_mul] at hmono
    have htr1 : (∫ p : (ι → ℝ) × (ι → ℝ), |(clampedGUE D p.1).trace.re| ∂(μ.prod μ)) ≤
        Real.pi := by
      rw [integral_prod _ (hint_tr_abs.comp_fst μ)]
      simpa [integral_const, probReal_univ] using hE_absTr
    have htr2 : (∫ p : (ι → ℝ) × (ι → ℝ), |(clampedGUE D p.2).trace.re| ∂(μ.prod μ)) ≤
        Real.pi := by
      rw [integral_prod _ (hint_tr_abs.comp_snd μ)]
      simpa [integral_const, probReal_univ] using hE_absTr
    have hpt_num : Real.sqrt din *
        Real.sqrt ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α) ≤
        (355 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) := by
      have hden_pos : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith only [hD256_r]
      have hα_nn : 0 ≤ α := by linarith only [hα_ge]
      have hsqL : (Real.sqrt din *
          Real.sqrt ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α)) ^ 2 =
          (2 * (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (din : ℝ) ^ 2 * α := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg din), Real.sq_sqrt (by positivity)]; ring
      have hsqR : ((355 / 1000 : ℝ) * Real.sqrt α * (D : ℝ)) ^ 2 =
          (355 / 1000 : ℝ) ^ 2 * α * (D : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hα_nn]
      have hdin_le : (din : ℝ) ^ 2 * 16 ≤ (D : ℝ) ^ 2 := by
        have hD_eq : (D : ℝ) = (din : ℝ) * (dout : ℝ) := Nat.cast_mul din dout
        rw [hD_eq, mul_pow]
        have hdout_sq : (16 : ℝ) ≤ (dout : ℝ) ^ 2 := by nlinarith only [hdout4_r]
        nlinarith only [hdout_sq, sq_nonneg (din : ℝ)]
      have hratio : 2 * (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1) ≤ (355 / 1000 : ℝ) ^ 2 * 16 := by
        rw [div_le_iff₀ hden_pos]; nlinarith only [hD256_r]
      have hsq_le : (Real.sqrt din *
          Real.sqrt ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α)) ^ 2 ≤
          ((355 / 1000 : ℝ) * Real.sqrt α * (D : ℝ)) ^ 2 := by
        rw [hsqL, hsqR]
        calc (2 * (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (din : ℝ) ^ 2 * α
            ≤ ((355 / 1000 : ℝ) ^ 2 * 16) * (din : ℝ) ^ 2 * α :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) hα_nn
          _ = (355 / 1000 : ℝ) ^ 2 * α * ((din : ℝ) ^ 2 * 16) := by ring
          _ ≤ (355 / 1000 : ℝ) ^ 2 * α * (D : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hdin_le (by positivity)
      have hL_nn : 0 ≤ Real.sqrt din *
          Real.sqrt ((2 * (D : ℝ) ^ 2 * (din : ℝ) / ((D : ℝ) ^ 2 - 1)) * α) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hR_nn : 0 ≤ (355 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) := by positivity
      nlinarith only [hsq_le, hL_nn, hR_nn]
    have hsqrtα : (706 / 1000 : ℝ) ≤ Real.sqrt α := by
      have hsq : ((706 / 1000 : ℝ)) ^ 2 ≤ α := by linarith only [hα_ge]
      nlinarith only [hsq, Real.sq_sqrt (show (0 : ℝ) ≤ α by linarith only [hα_ge]),
        Real.sqrt_nonneg α]
    have hpi_lt : Real.pi < 315 / 100 := by
      have h := Real.pi_lt_d2
      norm_num at h ⊢
      linarith only [h]
    have hinside : (425 / 1000 : ℝ) * (D : ℝ) ≤
        (994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) - (355 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) -
          Real.pi - Real.pi := by
      nlinarith only [hD256_r, hsqrtα, hpi_lt]
    have hcomb : (425 / 1000 : ℝ) * (D : ℝ) ≤
        (∫ p, (reindexMat (din := din) (dout := dout)
            (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm ∂(μ.prod μ)) -
          Real.sqrt din * (∫ p, frobNorm (P p.1 - P p.2) ∂(μ.prod μ)) -
          (∫ p, |(clampedGUE D p.1).trace.re| ∂(μ.prod μ)) -
          (∫ p, |(clampedGUE D p.2).trace.re| ∂(μ.prod μ)) := by
      have hpt_comb :=
        (mul_le_mul_of_nonneg_left hE_Pdiff (Real.sqrt_nonneg (din : ℝ))).trans hpt_num
      linarith only [hinside, hE_X_tr1, hpt_comb, htr1, htr2]
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (show (0 : ℝ) ≤ 2 * β / (D : ℝ) from
        div_nonneg (by linarith only [hβ_nn]) (Nat.cast_nonneg D))
    have hLHS_eq : (2 * β / (D : ℝ)) * ((425 / 1000 : ℝ) * (D : ℝ)) = (255 / 100 : ℝ) * ε := by
      dsimp only [β]; field_simp [show (D : ℝ) ≠ 0 by linarith only [hD256_r]]; ring
    linarith only [hmono, hmul, hLHS_eq]
  -- Step 2: Apply Pisier's Gaussian lower-tail bound on `gaussPi (ι ⊕ ι)`
  have hmean_eq : (∫ q, fSum q ∂gaussPi (ι ⊕ ι)) = ∫ p, fProd p ∂(μ.prod μ) := by
    have h1 := integral_map (μ := gaussPi (ι ⊕ ι)) hmp_sum.measurable.aemeasurable
      (by rw [hmp_sum.map_eq]; exact hfProd_int.aestronglyMeasurable)
    rw [hmp_sum.map_eq] at h1
    exact h1.symm
  have hmeas_eq : (μ.prod μ).real {p | fProd p ≤ 2 * ε} =
      (gaussPi (ι ⊕ ι)).real {q | fSum q ≤ 2 * ε} := by
    have hset : (sumGaussEquiv ι) ⁻¹' {p | fProd p ≤ 2 * ε} = {q | fSum q ≤ 2 * ε} := rfl
    have hmset : MeasurableSet {p | fProd p ≤ 2 * ε} := by
      have hcont_fProd : Continuous fProd := by
        have hcont_sum : Continuous fSum := continuous_of_eucLipschitz hK_pos.le hfSum_lip
        have hinv_cont : Continuous (sumGaussEquiv ι).symm := by
          refine continuous_pi fun k ↦ ?_
          have hrew : (fun p : (ι → ℝ) × (ι → ℝ) ↦ (sumGaussEquiv ι).symm p k) =
              fun p ↦ Sum.elim p.1 p.2 k :=
            funext fun p ↦ congrFun (sumGaussEquiv_symm_apply ι p) k
          rw [hrew]
          cases k with
          | inl i => exact (continuous_apply i).comp continuous_fst
          | inr i => exact (continuous_apply i).comp continuous_snd
        have heq : fProd = fSum ∘ (sumGaussEquiv ι).symm := funext fun p ↦ by
          change fProd p = fProd ((sumGaussEquiv ι) ((sumGaussEquiv ι).symm p))
          rw [(sumGaussEquiv ι).apply_symm_apply]
        rw [heq]; exact hcont_sum.comp hinv_cont
      exact measurableSet_le hcont_fProd.measurable measurable_const
    rw [← hmp_sum.map_eq, Measure.real, Measure.map_apply hmp_sum.measurable hmset, hset,
      Measure.real]
  change (μ.prod μ).real {p | fProd p ≤ 2 * ε} ≤ Real.exp (-((D : ℝ) ^ 2) / 4800)
  rw [hmeas_eq]
  have hsub : {q | fSum q ≤ 2 * ε} ⊆
      {q | fSum q - ∫ y, fSum y ∂gaussPi (ι ⊕ ι) ≤ -((55 / 100 : ℝ) * ε)} := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    rw [hmean_eq]; linarith only [hq, hE_fProd]
  have htail := gaussPi_lipschitz_lower_tail fSum hK_pos
    (show (0 : ℝ) ≤ (55 / 100 : ℝ) * ε by positivity) hfSum_lip
  have hmono_m : (gaussPi (ι ⊕ ι)).real {q | fSum q ≤ 2 * ε} ≤
      (gaussPi (ι ⊕ ι)).real
        {q | fSum q - ∫ y, fSum y ∂gaussPi (ι ⊕ ι) ≤ -((55 / 100 : ℝ) * ε)} :=
    measureReal_mono hsub
  refine (hmono_m.trans htail).trans (Real.exp_le_exp.mpr ?_)
  have hKsq : K ^ 2 = 288 * ε ^ 2 / (D : ℝ) ^ 2 := by
    dsimp only [K, β]
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hKsq]
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2; nlinarith only [hpi, Real.pi_pos]
  have hDne : (D : ℝ) ≠ 0 := by linarith only [hD256_r]
  have hεne : ε ≠ 0 := hε0.ne'
  have hL : -2 * ((55 / 100 : ℝ) * ε) ^ 2 / (Real.pi ^ 2 * (288 * ε ^ 2 / (D : ℝ) ^ 2)) =
      -(605 / 1000 : ℝ) * (D : ℝ) ^ 2 / (288 * Real.pi ^ 2) := by
    field_simp [hDne, hεne, Real.pi_ne_zero]; ring
  rw [hL, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hpi2, sq_nonneg (D : ℝ)]

end ClampedGUEChoiFamily

end Papers.arxiv_2301_12925
