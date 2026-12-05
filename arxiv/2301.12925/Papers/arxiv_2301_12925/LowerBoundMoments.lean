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

public import Papers.arxiv_2301_12925.ClampedGUEChoi
public import Papers.arxiv_2301_12925.LowerBoundInfo

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Haar and Clamped-GUE Second-Moment Bounds for Process Tomography

This module establishes the second-moment bounds of Section 2.2 (`main.tex:515-564`) uniformly
for arbitrary ancilla dimension `d_anc : ℕ` (resolving the `main.tex:528` ancilla-dimension typo):

1. **Haar-unitary channel ensemble** (`haarChoiState`, `haarChannel`,
   `haarChannel_perturbation_bound`, `haarChannel_second_moment_le`: `≤ 8 ε² / D`).
2. **Clamped-GUE channel ensemble** (`clampedGUEChannel_perturbation_bound`,
   `clampedGUEChannel_second_moment_le`: `≤ 16 β² / D`).
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section SecondMomentBounds

private local instance instIsProbGaussPiSM (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- **Haar-unitary Choi state** (`main.tex:267`):
`J_U = (1 / D) I + (ε / D) (U + Uᴴ - Tr₂(U + Uᴴ) ⊗ (I / dout))`. -/
noncomputable def haarChoiState {din dout : ℕ}
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) (ε : ℝ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  let D : ℕ := din * dout
  let H := reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ)
  (((D : ℂ)⁻¹) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
    (((ε / (D : ℝ) : ℝ) : ℂ)) •
      (H - partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))

/-- Difference between `haarChoiState U ε` and the depolarizing Choi state. -/
theorem haarChoiState_sub_depolarizing {din dout : ℕ} (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) (ε : ℝ) :
    let D : ℕ := din * dout
    let H := reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ)
    haarChoiState U ε - choiState (depolarizingChannel din dout hdout) =
      (((ε / (D : ℝ) : ℝ) : ℂ)) •
        (H - partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
  intro D H
  rw [choiState_depolarizingChannel hdout, haarChoiState]
  have hD : ((din : ℂ) * (dout : ℂ))⁻¹ = ((D : ℂ)⁻¹) := by simp [D]
  rw [hD, add_sub_cancel_left]

/-- Two-sided Loewner order bound `-4 I ≼ (U + Uᴴ) - Tr₂(U + Uᴴ) ⊗ (I / dout) ≼ 4 I`. -/
theorem haarChoiState_perturbation_loewner_bounds {din dout : ℕ} (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) :
    let H := reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ)
    let Δ := H - partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))
    ((4 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + Δ).PosSemidef ∧
    ((4 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - Δ).PosSemidef := by
  intro H Δ
  have hU_herm : (U.1 + U.1ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hU_op : ‖U.1 + U.1ᴴ‖ ≤ 2 := by
    have hU := opNorm_unitary_le_one U
    have hUh : ‖U.1ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
    exact (norm_add_le _ _).trans (by linarith only [hU, hUh])
  have hstar_ray : ∀ {A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ} (_ : A.IsHermitian)
      (x : Fin (din * dout) → ℂ), (star x ⬝ᵥ A.mulVec x).im = 0 := fun {A} hA x ↦ by
    have hs : star (star x ⬝ᵥ A.mulVec x) = star x ⬝ᵥ A.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
      rw [hij]; ring
    have him := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith only [him]
  have hray_norm : ∀ x : Fin (din * dout) → ℂ,
      let v : EuclideanSpace ℂ (Fin (din * dout)) := WithLp.toLp 2 x
      star x ⬝ᵥ (((2 : ℝ) •
          (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)).mulVec x) =
        ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    intro v
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
      EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_ofNat, v]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hray_bound : ∀ x : Fin (din * dout) → ℂ,
      let v : EuclideanSpace ℂ (Fin (din * dout)) := WithLp.toLp 2 x
      |(star x ⬝ᵥ (U.1 + U.1ᴴ).mulVec x).re| ≤ 2 * ‖v‖ ^ 2 := fun x ↦ by
    intro v
    calc |(star x ⬝ᵥ (U.1 + U.1ᴴ).mulVec x).re|
        ≤ ‖star x ⬝ᵥ (U.1 + U.1ᴴ).mulVec x‖ := Complex.abs_re_le_norm _
      _ = ‖@inner ℂ _ _ v (Matrix.toEuclideanLin (U.1 + U.1ᴴ) v)‖ := by
          have hin : star x ⬝ᵥ (U.1 + U.1ᴴ).mulVec x =
              @inner ℂ _ _ v (Matrix.toEuclideanLin (U.1 + U.1ᴴ) v) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
              Matrix.toEuclideanLin, v]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact mul_comm _ _
          rw [hin]
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (U.1 + U.1ᴴ) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖U.1 + U.1ᴴ‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec _ v) (norm_nonneg _)
      _ = ‖U.1 + U.1ᴴ‖ * ‖v‖ ^ 2 := by ring
      _ ≤ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hU_op (sq_nonneg _)
  have hH_ge :
      ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + H).PosSemidef := by
    have h1 : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) +
        (U.1 + U.1ᴴ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hH2 : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) +
          (U.1 + U.1ᴴ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, star_trivial, hU_herm.eq]
      refine ⟨hH2, fun x ↦ ?_⟩
      rw [Complex.nonneg_iff]
      refine ⟨?_, (hstar_ray hH2 x).symm⟩
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hray_norm x, Complex.ofReal_re]
      linarith only [(abs_le.mp (hray_bound x)).1]
    have hrew : (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + H =
        reindexMat ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) +
          (U.1 + U.1ᴴ)) := by
      have hsc : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)) =
          ((2 : ℂ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)) := by
        ext i j; simp [Complex.real_smul]
      have hsc' : ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) =
          ((2 : ℂ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) := by
        ext i j; simp [Complex.real_smul]
      rw [hsc, hsc', reindexMat_add, reindexMat_smul, reindexMat_one]
    rw [hrew]; exact reindexMat_posSemidef h1
  have hH_le :
      ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - H).PosSemidef := by
    have h1 : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) -
        (U.1 + U.1ᴴ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hH2 : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) -
          (U.1 + U.1ᴴ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, star_trivial, hU_herm.eq]
      refine ⟨hH2, fun x ↦ ?_⟩
      rw [Complex.nonneg_iff]
      refine ⟨?_, (hstar_ray hH2 x).symm⟩
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hray_norm x, Complex.ofReal_re]
      linarith only [(abs_le.mp (hray_bound x)).2]
    have hrew : (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - H =
        reindexMat ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) -
          (U.1 + U.1ᴴ)) := by
      have hsc : ((2 : ℝ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)) =
          ((2 : ℂ) • (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)) := by
        ext i j; simp [Complex.real_smul]
      have hsc' : ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) =
          ((2 : ℂ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) := by
        ext i j; simp [Complex.real_smul]
      rw [hsc, hsc', reindexMat_sub, reindexMat_smul, reindexMat_one]
    rw [hrew]; exact reindexMat_posSemidef h1
  have hpt_one : partialTraceRight (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) =
      (dout : ℂ) • (1 : Matrix (Fin din) (Fin din) ℂ) := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hpt_le : ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) -
      partialTraceRight H ⊗ₖ
        (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).PosSemidef := by
    have hpt1 : partialTraceRight ((2 : ℝ) •
        (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - H) =
        ((2 : ℂ) * (dout : ℂ)) • (1 : Matrix (Fin din) (Fin din) ℂ) - partialTraceRight H := by
      ext i j
      have := congrFun (congrFun hpt_one i) j
      simp only [partialTraceRight_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_ofNat, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at this ⊢
      rw [this]; ring
    have hps := hpt1 ▸ posSemidef_partialTraceRight hH_le
    have hkr := hps.kronecker (PosSemidef.one (n := Fin dout) |>.smul
      (show (0 : ℝ) ≤ (dout : ℝ)⁻¹ by positivity))
    have heq : (((2 : ℂ) * (dout : ℂ)) • (1 : Matrix (Fin din) (Fin din) ℂ) -
          partialTraceRight H) ⊗ₖ
        (((dout : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
        (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) -
          partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
      by_cases hac : a = c <;> by_cases hbe : b = e
      · subst hac; subst hbe
        simp only [ite_true, mul_one, sub_mul, mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hdout.ne')]
      · simp [hac, hbe]
      · simp [hac, hbe]
      · simp [hac, hbe]
    rwa [heq] at hkr
  have hpt_ge : ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) +
      partialTraceRight H ⊗ₖ
        (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).PosSemidef := by
    have hpt1 : partialTraceRight ((2 : ℝ) •
        (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + H) =
        ((2 : ℂ) * (dout : ℂ)) • (1 : Matrix (Fin din) (Fin din) ℂ) + partialTraceRight H := by
      ext i j
      have := congrFun (congrFun hpt_one i) j
      simp only [partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_ofNat, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at this ⊢
      rw [this]; ring
    have hps := hpt1 ▸ posSemidef_partialTraceRight hH_ge
    have hkr := hps.kronecker (PosSemidef.one (n := Fin dout) |>.smul
      (show (0 : ℝ) ≤ (dout : ℝ)⁻¹ by positivity))
    have heq : (((2 : ℂ) * (dout : ℂ)) • (1 : Matrix (Fin din) (Fin din) ℂ) +
          partialTraceRight H) ⊗ₖ
        (((dout : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
        (2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) +
          partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
      by_cases hac : a = c <;> by_cases hbe : b = e
      · subst hac; subst hbe
        simp only [ite_true, mul_one, add_mul, mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hdout.ne')]
      · simp [hac, hbe]
      · simp [hac, hbe]
      · simp [hac, hbe]
    rwa [heq] at hkr
  refine ⟨?_, ?_⟩
  · have heq : (4 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + Δ =
        ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) + H) +
        ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) -
          partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      ext p q; simp [Δ, Complex.real_smul]; ring
    rw [heq]; exact hH_ge.add hpt_le
  · have heq : (4 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - Δ =
        ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) - H) +
        ((2 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) +
          partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      ext p q; simp [Δ, Complex.real_smul]; ring
    rw [heq]; exact hH_le.add hpt_ge

/-- `haarChoiState U ε` is a valid Choi state for `0 < din`, `0 < dout`, and `0 ≤ ε ≤ 1/4`
(`main.tex:269`). -/
theorem isChoiState_haarChoiState {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    IsChoiState din dout (haarChoiState U ε) := by
  let D : ℕ := din * dout
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨?_, ?_⟩
  · have hsum_ps := (haarChoiState_perturbation_loewner_bounds hdout U).1
    have hsplit : haarChoiState U ε =
        (((1 - 4 * ε) / (D : ℝ) : ℝ) •
          (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) +
        ((ε / (D : ℝ) : ℝ) •
          ((4 : ℝ) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) +
            (reindexMat (U.1 + U.1ᴴ) - partialTraceRight (reindexMat (U.1 + U.1ᴴ)) ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))))) := by
      ext p q
      simp only [haarChoiState, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Complex.real_smul, smul_eq_mul, D]
      push_cast
      have hDne : (din : ℂ) * (dout : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hdin.ne') (Nat.cast_ne_zero.mpr hdout.ne')
      field_simp [hDne]; ring
    rw [hsplit]
    exact (PosSemidef.one.smul (div_nonneg (by linarith only [hε1]) hDpos.le)).add
      (hsum_ps.smul (div_nonneg hε0 hDpos.le))
  · ext i j
    simp only [haarChoiState, partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply,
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
    have h2 : ∑ k : Fin dout, reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ) (i, k) (j, k) -
        (∑ k : Fin dout, reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ) (i, k) (j, k)) *
          ((dout : ℂ)⁻¹ * ∑ _k : Fin dout, (if True then (1 : ℂ) else 0)) = 0 := by
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have hd2 : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
      field_simp [hd2]; ring
    rw [h1, h2, mul_zero, add_zero]

/-- Quantum channel associated with `haarChoiState U ε` (`main.tex:267`). -/
noncomputable def haarChannel {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    QuantumChannel din dout :=
  QuantumChannel.ofChoiState hdin (haarChoiState U ε)
    (isChoiState_haarChoiState hdin hdout U hε0 hε1)

theorem choiState_haarChannel {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    choiState (haarChannel hdin hdout U hε0 hε1) = haarChoiState U ε :=
  choiState_ofChoiState hdin _ _

/-- Pointwise perturbation bound `|⟨φ | (id ⊗ (N_U - D))(ρ) | φ⟩| ≤ 4 ε · ⟨φ | (id ⊗ D)(ρ) | φ⟩`
(`main.tex:431`), valid for every ancilla dimension `d : ℕ`. -/
theorem haarChannel_perturbation_bound {d din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (U : Matrix.unitaryGroup (Fin (din * dout)) ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ} (hρ : ρ.PosSemidef)
    (φ : Fin d × Fin dout → ℂ) :
    |(star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((haarChannel hdin hdout U hε0 hε1).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re| ≤
      (4 * ε) * (star φ ⬝ᵥ (tensorIdMap (Fin d)
        (depolarizingChannel din dout hdout).toLinearMap ρ).mulVec φ).re := by
  let D := din * dout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos hdin hdout)
  rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin,
    quadForm_depolarizing_eq_trace_probeChoiMat hdin hdout, choiState_haarChannel]
  have hchoi_dep : choiState (depolarizingChannel din dout hdout) =
      (((D : ℂ)⁻¹) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) := by
    rw [choiState_depolarizingChannel hdout, Nat.cast_mul]
  let H := reindexMat (din := din) (dout := dout) (U.1 + U.1ᴴ)
  let Δ := H - partialTraceRight H ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))
  have hsub : haarChoiState U ε - choiState (depolarizingChannel din dout hdout) =
      (((ε / (D : ℝ) : ℝ) : ℂ)) • Δ := by
    rw [hchoi_dep]; ext p q; simp [haarChoiState, Δ, H, D]
  rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg (div_nonneg hε0 hDpos.le)]
  have hbounds := haarChoiState_perturbation_loewner_bounds hdout U
  have habs := abs_re_trace_mul_le_of_loewner hbounds.1 hbounds.2 (probeChoiMat_posSemidef hρ φ)
  have hreD : ((((D : ℂ)⁻¹) * (probeChoiMat ρ φ).trace)).re =
      (D : ℝ)⁻¹ * (probeChoiMat ρ φ).trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hreD]
  calc (ε / (D : ℝ)) * |(Δ * probeChoiMat ρ φ).trace.re|
      ≤ (ε / (D : ℝ)) * (4 * (probeChoiMat ρ φ).trace.re) :=
        mul_le_mul_of_nonneg_left habs (div_nonneg hε0 hDpos.le)
    _ = (4 * ε) * ((D : ℝ)⁻¹ * (probeChoiMat ρ φ).trace.re) := by ring

/-- Pointwise perturbation bound for `clampedGUEChannel`:
`|⟨φ | (id ⊗ (N_z - D))(ρ) | φ⟩| ≤ 4 β · ⟨φ | (id ⊗ D)(ρ) | φ⟩`, valid for every ancilla
dimension `d : ℕ`. -/
theorem clampedGUEChannel_perturbation_bound {d din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (z : Fin (din * dout) × Fin (din * dout) → ℝ)
    {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ} (hρ : ρ.PosSemidef)
    (φ : Fin d × Fin dout → ℂ) :
    |(star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((clampedGUEChannel hdin hdout hβ0 hβ1 z).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re| ≤
      (4 * β) * (star φ ⬝ᵥ (tensorIdMap (Fin d)
        (depolarizingChannel din dout hdout).toLinearMap ρ).mulVec φ).re := by
  let D := din * dout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos hdin hdout)
  rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin,
    quadForm_depolarizing_eq_trace_probeChoiMat hdin hdout, choiState_clampedGUEChannel]
  let X := reindexMat (din := din) (dout := dout) (clampedGUE D z)
  let Δ := X - partialTraceRight X ⊗ₖ (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))
  have hsub : clampedGUEChoiState din dout β z - choiState (depolarizingChannel din dout hdout) =
      (((2 * β / (D : ℝ) : ℝ) : ℂ)) • Δ := by
    have h0 := clampedGUEChoiState_sub_depolarizing (din := din) hdout β z
    have htr0 := clampedGUE_perturbation_eq_traceless (din := din) hdout z
    dsimp only at h0 htr0
    rw [h0, ← htr0]
  rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, abs_mul,
    abs_of_nonneg (div_nonneg (by linarith only [hβ0]) hDpos.le)]
  have hbounds := clampedGUE_perturbation_loewner_bounds hdout z
  have habs := abs_re_trace_mul_le_of_loewner hbounds.1 hbounds.2 (probeChoiMat_posSemidef hρ φ)
  have hreD : ((((D : ℂ)⁻¹) * (probeChoiMat ρ φ).trace)).re =
      (D : ℝ)⁻¹ * (probeChoiMat ρ φ).trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hreD]
  calc (2 * β / (D : ℝ)) * |(Δ * probeChoiMat ρ φ).trace.re|
      ≤ (2 * β / (D : ℝ)) * (2 * (probeChoiMat ρ φ).trace.re) :=
        mul_le_mul_of_nonneg_left habs (div_nonneg (by linarith only [hβ0]) hDpos.le)
    _ = (4 * β) * ((D : ℝ)⁻¹ * (probeChoiMat ρ φ).trace.re) := by ring

/-- Given PSD `S` on `Fin din × Fin dout`, the projected difference
`H = unreindexMat (S - Tr₂(S) ⊗ (I / dout))` is Hermitian and satisfies
`Tr(H²) ≤ 2 · (Tr S)²`. -/
theorem probeChoiMat_diff_trace_sq_le {din dout : ℕ} (hdout : 0 < dout)
    {S : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hS : S.PosSemidef) :
    let H₁ := unreindexMat S
    let H₂ := unreindexMat (partialTraceRight S ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
    (H₁ - H₂).IsHermitian ∧
    ((H₁ - H₂) * (H₁ - H₂)).trace.re ≤ 2 * (S.trace.re) ^ 2 := by
  intro H₁ H₂
  have hH₁ : H₁.PosSemidef := unreindexMat_posSemidef hS
  have hH₂_b : (partialTraceRight S ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))).PosSemidef := by
    have hsc : (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
        (((dout : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
      ext a b; simp [Complex.real_smul]
    rw [hsc]
    exact (posSemidef_partialTraceRight hS).kronecker
      (PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg dout)))
  have hH₂ : H₂.PosSemidef := unreindexMat_posSemidef hH₂_b
  refine ⟨hH₁.isHermitian.sub hH₂.isHermitian, ?_⟩
  have hexp : ((H₁ - H₂) * (H₁ - H₂)).trace.re =
      (H₁ * H₁).trace.re + (H₂ * H₂).trace.re - 2 * (H₁ * H₂).trace.re := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm H₂ H₁]
    simp only [Complex.sub_re]; ring
  rw [hexp]
  have h1 := posSemidef_trace_sq_le_sq_trace hH₁
  have h2 := posSemidef_trace_sq_le_sq_trace hH₂
  have hcross := posSemidef_trace_mul_nonneg hH₁ hH₂
  have htr1 : H₁.trace.re = S.trace.re := by rw [unreindexMat_trace]
  have htr2 : H₂.trace.re = S.trace.re := by
    rw [unreindexMat_trace, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdout.ne'), mul_one]
    have hpt : (partialTraceRight S).trace = S.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply, Fintype.sum_prod_type]
    rw [hpt]
  rw [htr1] at h1
  rw [htr2] at h2
  linarith only [h1, h2, hcross]

/-- **Exact Haar second-moment bound (`main.tex:561-564`)** for **arbitrary ancilla dimension
`d : ℕ`** (resolving the `main.tex:528` typo):
`E_U[(⟨φ | (id ⊗ M_U)(ρ) | φ⟩.re)²] ≤ (8 ε² / (din * dout)) · (⟨φ | (id ⊗ D)(ρ) | φ⟩.re)²`. -/
theorem haarChannel_second_moment_le {d din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ} (hρ : ρ.PosSemidef)
    (φ : Fin d × Fin dout → ℂ) :
    (∫ U : Matrix.unitaryGroup (Fin (din * dout)) ℂ,
      ((star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((haarChannel hdin hdout U hε0 hε1).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re) ^ 2
      ∂unitaryHaar (din * dout)) ≤
      (8 * ε ^ 2 / ((din * dout : ℕ) : ℝ)) *
        ((star φ ⬝ᵥ (tensorIdMap (Fin d)
          (depolarizingChannel din dout hdout).toLinearMap ρ).mulVec φ).re) ^ 2 := by
  let D : ℕ := din * dout
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let S := probeChoiMat ρ φ
  have hS : S.PosSemidef := probeChoiMat_posSemidef hρ φ
  let H₁ := unreindexMat S
  let H₂ := unreindexMat (partialTraceRight S ⊗ₖ
    (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
  let H := H₁ - H₂
  have hH_props := probeChoiMat_diff_trace_sq_le hdout hS
  have hH : H.IsHermitian := hH_props.1
  have hH_sq : (H * H).trace.re ≤ 2 * (S.trace.re) ^ 2 := hH_props.2
  have hchoi_dep : choiState (depolarizingChannel din dout hdout) =
      (((D : ℂ)⁻¹) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)) := by
    rw [choiState_depolarizingChannel hdout, Nat.cast_mul]
  have hpt : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      (star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((haarChannel hdin hdout U hε0 hε1).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re =
      (2 * ε / (D : ℝ)) * (U.1 * H).trace.re := fun U ↦ by
    rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin, choiState_haarChannel]
    have hsub : haarChoiState U ε - choiState (depolarizingChannel din dout hdout) =
        (((ε / (D : ℝ) : ℝ) : ℂ)) •
          (reindexMat (U.1 + U.1ᴴ) -
            partialTraceRight (reindexMat (U.1 + U.1ᴴ)) ⊗ₖ
              (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      rw [hchoi_dep]; ext p q; simp [haarChoiState, D]
    rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have htr_adj : ((reindexMat (U.1 + U.1ᴴ) -
        partialTraceRight (reindexMat (U.1 + U.1ᴴ)) ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) * S).trace =
        ((U.1 + U.1ᴴ) * H).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub, trace_partialTraceRight_kronecker_mul]
      have h1 : (reindexMat (U.1 + U.1ᴴ) * S).trace = ((U.1 + U.1ᴴ) * H₁).trace := by
        rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
      have h2 : (reindexMat (U.1 + U.1ᴴ) * (partialTraceRight S ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).trace =
          ((U.1 + U.1ᴴ) * H₂).trace := by
        rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
      rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]
    have hre_sym : ((U.1 + U.1ᴴ) * H).trace.re = 2 * (U.1 * H).trace.re := by
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have hconj : (U.1ᴴ * H).trace = star (U.1 * H).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, Matrix.trace_mul_comm]
      rw [hconj, Complex.star_def, Complex.conj_re]; ring
    rw [htr_adj, hre_sym]; ring
  simp_rw [hpt]
  have hle_normSq : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      ((2 * ε / (D : ℝ)) * (U.1 * H).trace.re) ^ 2 ≤
      (4 * ε ^ 2 / (D : ℝ) ^ 2) * Complex.normSq (U.1 * H).trace := fun U ↦ by
    rw [mul_pow, show (2 * ε / (D : ℝ)) ^ 2 = 4 * ε ^ 2 / (D : ℝ) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Complex.normSq_apply]; nlinarith only [sq_nonneg (U.1 * H).trace.im]
  have hcont_tr : Continuous (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ (U.1 * H).trace) := by
    have hrew : (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ (U.1 * H).trace) =
        fun U ↦ ∑ a : Fin D, ∑ b : Fin D, U.1 a b * H b a := by
      funext U; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hrew]
    have hsum : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (f : α → Matrix.unitaryGroup (Fin D) ℂ → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun U ↦ ∑ i ∈ s, f i U) := by
      intro α _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum univ (fun a U ↦ ∑ b : Fin D, U.1 a b * H b a) fun a _ ↦
      hsum univ (fun b U ↦ U.1 a b * H b a) fun b _ ↦
        (continuous_unitary_entry a b).mul continuous_const
  have hint_L : Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦
      ((2 * ε / (D : ℝ)) * (U.1 * H).trace.re) ^ 2) (unitaryHaar D) :=
    integrable_of_continuous_unitaryHaar
      ((continuous_const.mul (Complex.continuous_re.comp hcont_tr)).pow 2)
  have hint_R : Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦
      (4 * ε ^ 2 / (D : ℝ) ^ 2) * Complex.normSq (U.1 * H).trace) (unitaryHaar D) :=
    integrable_of_continuous_unitaryHaar
      (continuous_const.mul (Complex.continuous_normSq.comp hcont_tr))
  have hmono := integral_mono hint_L hint_R hle_normSq
  rw [integral_const_mul] at hmono
  -- Evaluate `∫ U, normSq (Tr(U H)) ∂unitaryHaar D = (1 / D) * Tr(H²)` via `haar_entry_mul_conj`
  have hE_normSq : (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
      Complex.normSq (U.1 * H).trace ∂unitaryHaar D) = (D : ℝ)⁻¹ * (H * H).trace.re := by
    have hexp : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
        Complex.normSq (U.1 * H).trace =
        (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (H b a * star (H e c)) * (U.1 a b * star (U.1 c e))).re := fun U ↦ by
      rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, ← Complex.star_def]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    simp_rw [hexp]
    have hint_t : ∀ a b c e : Fin D, Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦
        (H b a * star (H e c)) * (U.1 a b * star (U.1 c e))) (unitaryHaar D) := fun a b c e ↦
      integrable_of_continuous_unitaryHaar <| continuous_const.mul <|
        (continuous_unitary_entry a b).mul (continuous_star.comp (continuous_unitary_entry c e))
    have hre_comm : (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
        (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (H b a * star (H e c)) * (U.1 a b * star (U.1 c e))).re ∂unitaryHaar D) =
        (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
          ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
            (H b a * star (H e c)) * (U.1 a b * star (U.1 c e)) ∂unitaryHaar D).re :=
      Complex.reCLM.integral_comp_comm (integrable_finsetSum univ fun a _ ↦
        integrable_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun c _ ↦
          integrable_finsetSum univ fun e _ ↦ hint_t a b c e)
    rw [hre_comm, integral_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦
      integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hint_t a b c e]
    have heval : (∑ a : Fin D, ∫ U, ∑ b, ∑ c, ∑ e,
        (H b a * star (H e c)) * (U.1 a b * star (U.1 c e)) ∂unitaryHaar D) =
        ((D : ℂ)⁻¹) * (H * H).trace := by
      have ha : ∀ a : Fin D, (∫ U, ∑ b, ∑ c, ∑ e,
          (H b a * star (H e c)) * (U.1 a b * star (U.1 c e)) ∂unitaryHaar D) =
          (D : ℂ)⁻¹ * ∑ b : Fin D, H a b * H b a := fun a ↦ by
        rw [integral_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun c _ ↦
          integrable_finsetSum univ fun e _ ↦ hint_t a b c e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hint_t a b c e]
        rw [Finset.sum_eq_single a (fun c _ hca ↦ by
          rw [integral_finsetSum univ fun e _ ↦ hint_t a b c e]
          exact Finset.sum_eq_zero fun e _ ↦ by
            rw [integral_const_mul, haar_entry_mul_conj]; simp [Ne.symm hca]) (by simp)]
        rw [integral_finsetSum univ fun e _ ↦ hint_t a b a e]
        rw [Finset.sum_eq_single b (fun e _ heb ↦ by
          rw [integral_const_mul, haar_entry_mul_conj]; simp [Ne.symm heb]) (by simp)]
        rw [integral_const_mul, haar_entry_mul_conj]
        simp only [and_self, ite_true]
        have hba : star (H b a) = H a b := by
          simpa using congrFun (congrFun hH.eq a) b
        rw [hba]; ring
      simp_rw [ha, ← Finset.mul_sum]
      rfl
    rw [heval, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hE_normSq] at hmono
  rw [quadForm_depolarizing_eq_trace_probeChoiMat hdin hdout]
  have hreD : ((((D : ℂ)⁻¹) * S.trace)).re = (D : ℝ)⁻¹ * S.trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  change _ ≤ (8 * ε ^ 2 / (D : ℝ)) * ((((D : ℂ)⁻¹) * S.trace).re) ^ 2
  rw [hreD]
  calc (∫ U, ((2 * ε / (D : ℝ)) * (U.1 * H).trace.re) ^ 2 ∂unitaryHaar D)
      ≤ (4 * ε ^ 2 / (D : ℝ) ^ 2) * ((D : ℝ)⁻¹ * (H * H).trace.re) := hmono
    _ ≤ (4 * ε ^ 2 / (D : ℝ) ^ 2) * ((D : ℝ)⁻¹ * (2 * (S.trace.re) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_sq (by positivity)) (by positivity)
    _ = (8 * ε ^ 2 / (D : ℝ)) * ((D : ℝ)⁻¹ * S.trace.re) ^ 2 := by ring

/-- **Clamped-GUE second-moment bound** for arbitrary ancilla dimension `d : ℕ` (`2 ≤ din * dout`):
`E_z[(⟨φ | (id ⊗ M_z)(ρ) | φ⟩.re)²] ≤ (16 β² / (din * dout)) · (⟨φ | (id ⊗ D)(ρ) | φ⟩.re)²`. -/
theorem clampedGUEChannel_second_moment_le {d din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (hD2 : 2 ≤ din * dout) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ} (hρ : ρ.PosSemidef)
    (φ : Fin d × Fin dout → ℂ) :
    (∫ z : Fin (din * dout) × Fin (din * dout) → ℝ,
      ((star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((clampedGUEChannel hdin hdout hβ0 hβ1 z).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re) ^ 2
      ∂gaussPi (Fin (din * dout) × Fin (din * dout))) ≤
      (16 * β ^ 2 / ((din * dout : ℕ) : ℝ)) *
        ((star φ ⬝ᵥ (tensorIdMap (Fin d)
          (depolarizingChannel din dout hdout).toLinearMap ρ).mulVec φ).re) ^ 2 := by
  let D : ℕ := din * dout
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let S := probeChoiMat ρ φ
  have hS : S.PosSemidef := probeChoiMat_posSemidef hρ φ
  let H₁ := unreindexMat S
  let H₂ := unreindexMat (partialTraceRight S ⊗ₖ
    (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
  let H := H₁ - H₂
  have hH_props := probeChoiMat_diff_trace_sq_le hdout hS
  have hH : H.IsHermitian := hH_props.1
  have hH_sq : (H * H).trace.re ≤ 2 * (S.trace.re) ^ 2 := hH_props.2
  have hpt : ∀ z : Fin D × Fin D → ℝ,
      (star φ ⬝ᵥ (tensorIdMap (Fin d)
        ((clampedGUEChannel hdin hdout hβ0 hβ1 z).toLinearMap -
          (depolarizingChannel din dout hdout).toLinearMap) ρ).mulVec φ).re =
      (2 * β / (D : ℝ)) * (clampedGUE₀ D z * H).trace.re := fun z ↦ by
    rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin, choiState_clampedGUEChannel]
    have hsub := clampedGUEChoiState_sub_depolarizing (din := din) hdout β z
    dsimp only at hsub
    rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have htr_adj : ((reindexMat (clampedGUE₀ D z) -
        partialTraceRight (reindexMat (clampedGUE₀ D z)) ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) * S).trace =
        (clampedGUE₀ D z * H).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub, trace_partialTraceRight_kronecker_mul]
      have h1 : (reindexMat (clampedGUE₀ D z) * S).trace = (clampedGUE₀ D z * H₁).trace := by
        rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
      have h2 : (reindexMat (clampedGUE₀ D z) * (partialTraceRight S ⊗ₖ
          (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).trace =
          (clampedGUE₀ D z * H₂).trace := by
        rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
      rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]
    rw [htr_adj]
  simp_rw [hpt, mul_pow, integral_const_mul]
  have hcov := integral_sq_re_trace_clampedGUE₀_mul_le hD2 hH
  rw [quadForm_depolarizing_eq_trace_probeChoiMat hdin hdout]
  have hreD : ((((D : ℂ)⁻¹) * S.trace)).re = (D : ℝ)⁻¹ * S.trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  change _ ≤ (16 * β ^ 2 / (D : ℝ)) * ((((D : ℂ)⁻¹) * S.trace).re) ^ 2
  rw [hreD]
  calc (2 * β / (D : ℝ)) ^ 2 *
        (∫ z, ((clampedGUE₀ D z * H).trace.re) ^ 2 ∂gaussPi (Fin D × Fin D))
      ≤ (2 * β / (D : ℝ)) ^ 2 * ((2 / (D : ℝ)) * (H * H).trace.re) :=
        mul_le_mul_of_nonneg_left hcov (sq_nonneg _)
    _ ≤ (2 * β / (D : ℝ)) ^ 2 * ((2 / (D : ℝ)) * (2 * (S.trace.re) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_sq (by positivity)) (sq_nonneg _)
    _ = (16 * β ^ 2 / (D : ℝ)) * ((D : ℝ)⁻¹ * S.trace.re) ^ 2 := by ring

end SecondMomentBounds

end Papers.arxiv_2301_12925
