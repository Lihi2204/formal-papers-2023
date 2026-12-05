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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2301_12925.Defs
public import Papers.arxiv_2301_12925.HaarCalculus

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_12925.ChoiProjection
import Papers.arxiv_2301_12925.Lieb

/-!
# Moments and Bounds of the Algorithm 1 Choi Estimator (`arXiv:2301.12925`)

This module constructs the single-pair joint sample distribution `pairMeasure` and proves the
boundedness, unbiasedness (`integral_sampleChoiEstimator`), and second-moment operator-norm bound
(`opNorm_integral_sampleChoiEstimator_sub_sq`) used in the Matrix Bernstein analysis of Algorithm 1
(`main.tex:637-783`).
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators ENNReal MatrixOrder

section Algorithm1AndAnalysis

private theorem cont_sum_est {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Single-pair sample space `(V, U, i, j)` for Algorithm 1 (`main.tex:633-637`). -/
abbrev PairSample (din dout : ℕ) :=
  Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ × Fin dout × Fin dout

private noncomputable def uProj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ

private noncomputable def estOut {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d + 1 : ℝ) • uProj U x) - 1

/-- Single-pair unbiased Choi estimator `J_t` of Algorithm 1 (`main.tex:637`). -/
noncomputable def sampleChoiEstimator {din dout : ℕ} (hdin : 0 < din)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  ((din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ estOut U i)) -
    (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ estOut U j

private theorem isHermitian_real_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private theorem isHermitian_uProj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    (uProj U x).IsHermitian := by
  rw [uProj, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

private theorem uProj_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    uProj U x * uProj U x = uProj U x := by
  have hU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
  have hs : Matrix.single x x (1 : ℂ) * Matrix.single x x (1 : ℂ) = Matrix.single x x (1 : ℂ) := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb, Matrix.single_apply]
    · intro k _ hkx; simp [Ne.symm hkx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  calc uProj U x * uProj U x
      = U.1 * Matrix.single x x 1 * (U.1ᴴ * U.1) * Matrix.single x x 1 * U.1ᴴ := by
        simp [uProj, Matrix.mul_assoc]
    _ = U.1 * (Matrix.single x x 1 * Matrix.single x x 1) * U.1ᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U.1]
    _ = uProj U x := by rw [hs, uProj]

private theorem opNorm_uProj_le_one {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    ‖uProj U x‖ ≤ 1 := by
  have hdens : IsDensityMatrix (uProj U x) := by
    refine ⟨?_, ?_⟩
    · have h1 : (Matrix.single x x (1 : ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply,
          and_comm], ?_⟩
        intro v
        have hval : star v ⬝ᵥ (Matrix.single x x (1 : ℂ) *ᵥ v) =
            star (v x) * v x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single x]
            · simp
            · intro k _ hkx; simp [Ne.symm hkx]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro k _ hkx
            exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hkx])
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hval, Complex.star_def, Complex.conj_mul', Complex.nonneg_iff, ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, rfl⟩
      exact h1.mul_mul_conjTranspose_same U.1
    · rw [uProj, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul, Matrix.trace_single_eq_same]
  exact opNorm_le_one_of_isDensityMatrix hdens

private theorem opNorm_haarPureState_transpose_le_one {d : ℕ} (hd : 0 < d)
    (V : Matrix.unitaryGroup (Fin d) ℂ) : ‖(haarPureState d hd V)ᵀ‖ ≤ 1 := by
  let w : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ star ((V : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩))
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (V.1ᴴ * V.1) ⟨0, hd⟩ ⟨0, hd⟩ = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp V.2,
          Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    nlinarith [norm_nonneg w]
  have heq : (haarPureState d hd V)ᵀ = pureState w := by
    ext i j
    rw [Matrix.transpose_apply, haarPureState_apply, pureState_apply]
    simp only [w, star_star, mul_comm]
  rw [heq]
  exact opNorm_le_one_of_isDensityMatrix (isDensityMatrix_pureState hw)

private theorem haarPureState_transpose_mul_self {d : ℕ} (hd : 0 < d)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (haarPureState d hd V)ᵀ * (haarPureState d hd V)ᵀ = (haarPureState d hd V)ᵀ := by
  have h1 : ∑ k : Fin d, star (V.1 k ⟨0, hd⟩) * V.1 k ⟨0, hd⟩ = 1 := by
    have h : (V.1ᴴ * V.1) ⟨0, hd⟩ ⟨0, hd⟩ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp V.2, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  ext i j
  rw [Matrix.mul_apply, Matrix.transpose_apply, haarPureState_apply]
  calc ∑ k : Fin d, (haarPureState d hd V)ᵀ i k * (haarPureState d hd V)ᵀ k j
      = ∑ k : Fin d, (V.1 j ⟨0, hd⟩ * star (V.1 i ⟨0, hd⟩)) *
          (star (V.1 k ⟨0, hd⟩) * V.1 k ⟨0, hd⟩) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_apply, Matrix.transpose_apply, haarPureState_apply,
          haarPureState_apply]
        ring
    _ = (V.1 j ⟨0, hd⟩ * star (V.1 i ⟨0, hd⟩)) *
          ∑ k : Fin d, star (V.1 k ⟨0, hd⟩) * V.1 k ⟨0, hd⟩ := (Finset.mul_sum _ _ _).symm
    _ = V.1 j ⟨0, hd⟩ * star (V.1 i ⟨0, hd⟩) := by rw [h1, mul_one]

private theorem isHermitian_estOut {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    (estOut U x).IsHermitian := by
  rw [estOut]
  exact (isHermitian_real_smul (d + 1 : ℝ) (isHermitian_uProj U x)).sub Matrix.isHermitian_one

/-- The single-pair Choi estimator `sampleChoiEstimator` is Hermitian. -/
theorem isHermitian_sampleChoiEstimator {din dout : ℕ} (hdin : 0 < din)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) : (sampleChoiEstimator hdin V U i j).IsHermitian := by
  have hvH : (haarPureState din hdin V)ᵀ.IsHermitian := by
    have h := (isDensityMatrix_haarPureState hdin V).posSemidef.isHermitian
    rw [Matrix.IsHermitian] at h ⊢
    ext a b
    have hab := congrFun (congrFun h b) a
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hab
  have hkron : ∀ {A : Matrix (Fin din) (Fin din) ℂ} {B : Matrix (Fin dout) (Fin dout) ℂ},
      A.IsHermitian → B.IsHermitian → (A ⊗ₖ B).IsHermitian := fun hA hB ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]
  exact (isHermitian_real_smul _ (hkron hvH (isHermitian_estOut U i))).sub
    (hkron Matrix.isHermitian_one (isHermitian_estOut U j))

private theorem estOut_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    estOut U x * estOut U x = ((d : ℝ) - 1) • estOut U x + (d : ℝ) • 1 := by
  rw [estOut, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, uProj_mul_self]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul]
  push_cast
  by_cases hab : a = b <;> simp [hab] <;> ring

private theorem opNorm_estOut_le {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    ‖estOut U x‖ ≤ (d : ℝ) + 2 := by
  rw [estOut]
  calc ‖((d + 1 : ℝ) • uProj U x) - 1‖
      ≤ ‖(d + 1 : ℝ) • uProj U x‖ + ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := norm_sub_le _ _
    _ = |(d + 1 : ℝ)| * ‖uProj U x‖ + ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (d + 1 : ℝ) * 1 + 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left (opNorm_uProj_le_one U x) (by positivity))
          opNorm_one_le
    _ = (d : ℝ) + 2 := by ring

/-- Uniform operator-norm bound `‖J_t - J_N‖ ≤ 10 din dout`. -/
theorem opNorm_sampleChoiEstimator_sub_le {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (N : QuantumChannel din dout)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) :
    ‖sampleChoiEstimator hdin V U i j - choiState N‖ ≤ 10 * (din : ℝ) * (dout : ℝ) := by
  have h1 : ‖(din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ estOut U i)‖ ≤
      ((din : ℝ) + 1) * ((dout : ℝ) + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (opNorm_kronecker_le _ _).trans
      ((mul_le_mul (opNorm_haarPureState_transpose_le_one hdin V) (opNorm_estOut_le U i)
        (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have h2 : ‖(1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ estOut U j‖ ≤ (dout : ℝ) + 2 :=
    (opNorm_kronecker_le _ _).trans
      ((mul_le_mul opNorm_one_le (opNorm_estOut_le U j) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
  have h3 : ‖choiState N‖ ≤ 1 := opNorm_le_one_of_isDensityMatrix (isDensityMatrix_choiState hdin N)
  have hdin1 : (1 : ℝ) ≤ din := by exact_mod_cast hdin
  have hdout1 : (1 : ℝ) ≤ dout := by exact_mod_cast hdout
  have hsub1 : ‖sampleChoiEstimator hdin V U i j - choiState N‖ ≤
      ‖sampleChoiEstimator hdin V U i j‖ + ‖choiState N‖ := norm_sub_le _ _
  have hsub2 : ‖sampleChoiEstimator hdin V U i j‖ ≤
      ‖(din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ estOut U i)‖ +
        ‖(1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ estOut U j‖ := norm_sub_le _ _
  nlinarith

/-- Born probability of observing `(i, j)` for unitaries `(V, U)` on channel `N`. -/
@[expose] noncomputable def pairProb {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) : ℝ :=
  POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i *
    POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j

/-- The maximally mixed state `I / d` is a valid density matrix for `0 < d`. -/
theorem isDensityMatrix_maxMixed {d : ℕ} (hd : 0 < d) :
    IsDensityMatrix (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) where
  posSemidef := by
    have hnn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
    have heq : ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext a b; simp [Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hnn
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]

/-- `pairProb` is nonnegative. -/
theorem pairProb_nonneg {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) : 0 ≤ pairProb hdin N V U i j :=
  mul_nonneg
    (POVM.densityProb_nonneg _ (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)).1 i)
    (POVM.densityProb_nonneg _ (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin)).1 j)

private theorem sum_pairProb {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ) :
    ∑ ij : Fin dout × Fin dout, pairProb hdin N V U ij.1 ij.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∑ i : Fin dout,
      POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i = 1 := by
    rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)).2,
      Complex.one_re]
  have h2 : ∑ j : Fin dout,
      POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j = 1 := by
    rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin)).2,
      Complex.one_re]
  simp only [pairProb]
  simp_rw [← Finset.mul_sum, h2, mul_one, h1]

private theorem continuous_densityProb_rotated {d : ℕ} {α : Type*} [TopologicalSpace α]
    (ρ : α → Matrix (Fin d) (Fin d) ℂ) (hρ : Continuous ρ) (x : Fin d) :
    Continuous (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦
      POVM.densityProb (rotatedBasisPOVM p.2) (ρ p.1) x) := by
  have heq : (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦
      POVM.densityProb (rotatedBasisPOVM p.2) (ρ p.1) x) =
      fun p ↦ ((p.2.1ᴴ * ρ p.1 * p.2.1) x x).re := by
    funext ⟨a, U⟩
    exact densityProb_rotatedBasisPOVM U (ρ a) x
  rw [heq]
  have hmul : Continuous (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦
      (p.2.1ᴴ * ρ p.1 * p.2.1) x x) := by
    have hsum : (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦ (p.2.1ᴴ * ρ p.1 * p.2.1) x x) =
        fun p ↦ ∑ k : Fin d, ∑ l : Fin d,
          star (p.2.1 k x) * ρ p.1 k l * p.2.1 l x := by
      funext ⟨a, U⟩
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [hsum]
    refine cont_sum_est univ _ fun k _ ↦ cont_sum_est univ _ fun l _ ↦ ?_
    have hU : ∀ r : Fin d, Continuous (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦ p.2.1 r x) :=
      fun r ↦ (continuous_unitary_entry r x).comp continuous_snd
    have hρkl : Continuous (fun p : α × Matrix.unitaryGroup (Fin d) ℂ ↦ ρ p.1 k l) :=
      ((continuous_apply l).comp ((continuous_apply k).comp (hρ.comp continuous_fst)))
    exact ((continuous_star.comp (hU k)).mul hρkl).mul (hU l)
  exact Complex.continuous_re.comp hmul

/-- Continuity of `(V, U) ↦ pairProb hdin N V U i j`. -/
theorem continuous_pairProb {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) (i j : Fin dout) :
    Continuous (fun VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ ↦
      pairProb hdin N VU.1 VU.2 i j) := by
  have hN : Continuous (fun X : Matrix (Fin din) (Fin din) ℂ ↦ N X) :=
    N.toLinearMap.continuous_of_finiteDimensional
  have h1 := continuous_densityProb_rotated (fun V ↦ N (haarPureState din hdin V))
    (hN.comp (continuous_haarPureState hdin)) i
  have h2 := continuous_densityProb_rotated
    (fun _ : Matrix.unitaryGroup (Fin din) ℂ ↦ N (((din : ℂ)⁻¹) • 1)) continuous_const j
  exact h1.mul h2

/-- Single-pair joint probability measure on `(V, U, i, j)` induced by Haar `(V, U)` and Born's
rule for channel `N`. -/
@[expose] noncomputable def pairMeasure {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) : Measure (PairSample din dout) :=
  let μVU := (unitaryHaar din).prod (unitaryHaar dout)
  ∑ ij : Fin dout × Fin dout,
    (μVU.withDensity (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2))).map
      (fun VU ↦ (VU.1, VU.2, ij.1, ij.2))

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Evaluation of `pairMeasure` on a measurable set `s` as a finite sum of weighted Haar
integrals over outcome pairs `(i, j)`. -/
theorem pairMeasure_apply {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) {s : Set (PairSample din dout)} (hs : MeasurableSet s) :
    pairMeasure hdin N s =
      ∑ ij : Fin dout × Fin dout,
        ∫⁻ VU, ({VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ |
          (VU.1, VU.2, ij.1, ij.2) ∈ s}).indicator
          (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2)) VU
          ∂((unitaryHaar din).prod (unitaryHaar dout)) := by
  rw [pairMeasure, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hemb_ij : Measurable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
      Matrix.unitaryGroup (Fin dout) ℂ ↦ (VU.1, VU.2, ij.1, ij.2)) :=
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
  rw [Measure.map_apply hemb_ij hs, withDensity_apply _ (hemb_ij hs),
    ← lintegral_indicator (hemb_ij hs)]
  rfl

/-- `pairMeasure hdin N` is a probability measure. -/
theorem isProbabilityMeasure_pairMeasure {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) : IsProbabilityMeasure (pairMeasure hdin N) := by
  let μVU := (unitaryHaar din).prod (unitaryHaar dout)
  have : IsProbabilityMeasure μVU := Measure.prod.instIsProbabilityMeasure _ _
  refine ⟨?_⟩
  rw [pairMeasure, finset_sum_measure_apply]
  have hterm : ∀ ij : Fin dout × Fin dout,
      ((μVU.withDensity (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2))).map
        (fun VU ↦ (VU.1, VU.2, ij.1, ij.2))) Set.univ =
      ∫⁻ VU, ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2) ∂μVU := fun ij ↦ by
    have hm : Measurable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦ (VU.1, VU.2, ij.1, ij.2)) :=
      measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [Finset.sum_congr rfl fun ij _ ↦ hterm ij]
  have hlsum : ∀ (s : Finset (Fin dout × Fin dout)),
      (∑ ij ∈ s, ∫⁻ VU, ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2) ∂μVU) =
      ∫⁻ VU, (∑ ij ∈ s, ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2)) ∂μVU := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hma : Measurable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
          Matrix.unitaryGroup (Fin dout) ℂ ↦
          ENNReal.ofReal (pairProb hdin N VU.1 VU.2 a.1 a.2)) :=
        ENNReal.measurable_ofReal.comp (continuous_pairProb hdin N a.1 a.2).measurable
      rw [Finset.sum_insert ha, ih, ← lintegral_add_left hma]
      simp_rw [Finset.sum_insert ha]
  rw [hlsum]
  have h1 : ∀ VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
      ∑ ij : Fin dout × Fin dout, ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2) = 1 := by
    intro ⟨V, U⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ ↦ pairProb_nonneg hdin N V U ij.1 ij.2),
      sum_pairProb hdin N V U, ENNReal.ofReal_one]
  simp_rw [h1, lintegral_const, measure_univ, one_mul]

private theorem integrable_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure α) (f : α → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (μ : ι → Measure α) (f : α → E) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    (∫ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_int := integrable_finset_sum_measure s μ f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `pairProb` is at most `1`. -/
theorem pairProb_le_one {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout)
    (V : Matrix.unitaryGroup (Fin din) ℂ) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (i j : Fin dout) : pairProb hdin N V U i j ≤ 1 := by
  rw [← sum_pairProb hdin N V U]
  exact Finset.single_le_sum (fun p _ ↦ pairProb_nonneg hdin N V U p.1 p.2)
    (Finset.mem_univ (i, j))

private theorem integral_pairMeasure {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PairSample din dout → E) (hf : Continuous f) {C : ℝ} (hC : ∀ s, ‖f s‖ ≤ C) :
    (∫ s, f s ∂pairMeasure hdin N) =
      ∫ VU, (∑ ij : Fin dout × Fin dout,
        pairProb hdin N VU.1 VU.2 ij.1 ij.2 • f (VU.1, VU.2, ij.1, ij.2))
        ∂((unitaryHaar din).prod (unitaryHaar dout)) := by
  let μVU := (unitaryHaar din).prod (unitaryHaar dout)
  have : IsProbabilityMeasure μVU := Measure.prod.instIsProbabilityMeasure _ _
  let emb : Fin dout × Fin dout →
      Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ → PairSample din dout :=
    fun ij VU ↦ (VU.1, VU.2, ij.1, ij.2)
  have hemb_meas : ∀ ij, Measurable (emb ij) := fun ij ↦
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
  have hfin : ∀ ij : Fin dout × Fin dout,
      IsFiniteMeasure ((μVU.withDensity
        (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2))).map (emb ij)) := by
    intro ij
    refine ⟨?_⟩
    rw [Measure.map_apply (hemb_meas ij) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc (∫⁻ VU, ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2) ∂μVU)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μVU :=
          lintegral_mono fun VU ↦
            ENNReal.ofReal_le_one.mpr (pairProb_le_one hdin N VU.1 VU.2 ij.1 ij.2)
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hint_nu : ∀ ij ∈ (univ : Finset (Fin dout × Fin dout)),
      Integrable f ((μVU.withDensity
        (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2))).map (emb ij)) := by
    intro ij _
    have := hfin ij
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [pairMeasure, integral_finset_sum_measure univ _ f hint_nu]
  have hterm : ∀ ij : Fin dout × Fin dout,
      (∫ s, f s ∂((μVU.withDensity
        (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2))).map (emb ij))) =
      ∫ VU, pairProb hdin N VU.1 VU.2 ij.1 ij.2 • f (emb ij VU) ∂μVU := fun ij ↦ by
    rw [integral_map (hemb_meas ij).aemeasurable hf.aestronglyMeasurable]
    have hdens_meas : Measurable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2)) :=
      ENNReal.measurable_ofReal.comp (continuous_pairProb hdin N ij.1 ij.2).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun VU ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)]
  simp_rw [hterm]
  have hint_VU : ∀ ij : Fin dout × Fin dout,
      Integrable (fun VU ↦ pairProb hdin N VU.1 VU.2 ij.1 ij.2 • f (emb ij VU)) μVU := fun ij ↦ by
    have hcont : Continuous (fun VU ↦ pairProb hdin N VU.1 VU.2 ij.1 ij.2 • f (emb ij VU)) :=
      (continuous_pairProb hdin N ij.1 ij.2).smul
        (hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    refine Integrable.of_bound hcont.aestronglyMeasurable (max C 0) (ae_of_all _ fun VU ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)]
    exact (mul_le_mul_of_nonneg_left (hC _) (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)).trans
      ((mul_le_mul_of_nonneg_right (pairProb_le_one hdin N VU.1 VU.2 ij.1 ij.2)
        (le_max_right C 0)).trans_eq (one_mul _) |>.trans'
        (mul_le_mul_of_nonneg_left (le_max_left C 0) (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)))
  rw [← integral_finsetSum univ fun ij _ ↦ hint_VU ij]

private theorem continuous_uProj {d : ℕ} (x : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ uProj U x) := by
  refine continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
  have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ uProj U x k l) =
      fun U ↦ U.1 k x * star (U.1 l x) := funext fun U ↦ by
    rw [uProj, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [Matrix.conjTranspose_apply]
      · intro r _ hrx; simp [hrx.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hrx
      rw [Matrix.mul_apply]
      exact mul_eq_zero_of_left (Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm hrx]) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]
  exact (continuous_unitary_entry k x).mul (continuous_star.comp (continuous_unitary_entry l x))

private theorem continuous_estOut {d : ℕ} (x : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ estOut U x) :=
  ((continuous_uProj x).const_smul (d + 1 : ℝ)).sub continuous_const

private theorem continuous_kronecker {α β : Type*} {X : Type*}
    [TopologicalSpace X] {f : X → Matrix α α ℂ} {g : X → Matrix β β ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x ⊗ₖ g x) :=
  continuous_pi fun p ↦ continuous_pi fun q ↦
    ((continuous_apply q.1).comp ((continuous_apply p.1).comp hf)).mul
      ((continuous_apply q.2).comp ((continuous_apply p.2).comp hg))

/-- Continuity of the single-pair Choi estimator on `PairSample`. -/
theorem continuous_sampleChoiEstimator {din dout : ℕ} (hdin : 0 < din) :
    Continuous (fun s : PairSample din dout ↦
      sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  have h1 : Continuous (fun s : PairSample din dout ↦ (haarPureState din hdin s.1)ᵀ) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply a).comp ((continuous_apply b).comp
        ((continuous_haarPureState hdin).comp continuous_fst))
  have h2 : Continuous (fun s : PairSample din dout ↦ estOut s.2.1 s.2.2.1) := by
    rw [continuous_iff_continuousAt]
    intro ⟨V, U, i, j⟩
    have hconst : ContinuousAt (fun s : PairSample din dout ↦ estOut s.2.1 i) (V, U, i, j) :=
      (continuous_estOut i).continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
    refine hconst.congr ?_
    have hnh : {s : PairSample din dout | s.2.2.1 = i} ∈ nhds (V, U, i, j) :=
      IsOpen.mem_nhds (isOpen_discrete {i} |>.preimage
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) rfl
    filter_upwards [hnh] with s hs
    simp [hs]
  have h3 : Continuous (fun s : PairSample din dout ↦ estOut s.2.1 s.2.2.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨V, U, i, j⟩
    have hconst : ContinuousAt (fun s : PairSample din dout ↦ estOut s.2.1 j) (V, U, i, j) :=
      (continuous_estOut j).continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
    refine hconst.congr ?_
    have hnh : {s : PairSample din dout | s.2.2.2 = j} ∈ nhds (V, U, i, j) :=
      IsOpen.mem_nhds (isOpen_discrete {j} |>.preimage
        (continuous_snd.comp (continuous_snd.comp continuous_snd))) rfl
    filter_upwards [hnh] with s hs
    simp [hs]
  exact ((continuous_kronecker h1 h2).const_smul (din + 1 : ℝ)).sub
    (continuous_kronecker continuous_const h3)

private theorem integral_haar_estOut_weighted {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (∫ U, (∑ x : Fin d, POVM.densityProb (rotatedBasisPOVM U) ρ x • estOut U x)
      ∂unitaryHaar d) = ρ := by
  have h := haar_povm_measurement_unbiased hd hρ
  convert h using 3 with U
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ext a b; simp [estOut, uProj, Complex.real_smul]

/-- Unbiasedness of the single-pair Choi estimator (`main.tex:713-723`). -/
theorem integral_sampleChoiEstimator {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (N : QuantumChannel din dout) :
    (∫ s, sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2 ∂pairMeasure hdin N) =
      choiState N := by
  have hC : ∀ s : PairSample din dout,
      ‖sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2‖ ≤ 10 * (din : ℝ) * (dout : ℝ) + 1 := by
    intro s
    have h1 := opNorm_sampleChoiEstimator_sub_le hdin hdout N s.1 s.2.1 s.2.2.1 s.2.2.2
    have h2 : ‖choiState N‖ ≤ 1 :=
      opNorm_le_one_of_isDensityMatrix (isDensityMatrix_choiState hdin N)
    have h3 : sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2 =
        (sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2 - choiState N) + choiState N := by abel
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  rw [integral_pairMeasure hdin N _ (continuous_sampleChoiEstimator hdin) hC]
  have hinner_eq : ∀ VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
      (∑ ij : Fin dout × Fin dout,
        pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
          sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2) =
      ((din + 1 : ℝ) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
        ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
          (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) -
      (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
        (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
          (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j) := by
    intro ⟨V, U⟩
    have hp1 : ∑ i : Fin dout,
        POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i = 1 := by
      rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)).2,
        Complex.one_re]
    have hq1 : ∑ j : Fin dout,
        POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j = 1 := by
      rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin)).2,
        Complex.one_re]
    rw [Fintype.sum_prod_type]
    simp_rw [sampleChoiEstimator, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, pairProb,
        Complex.real_smul, Finset.mul_sum]
      calc ∑ i : Fin dout, ∑ j : Fin dout,
              ((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i *
                POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
              (((din + 1 : ℝ) : ℂ) * ((haarPureState din hdin V)ᵀ a c * estOut U i b e))
          = ∑ i : Fin dout, (((din + 1 : ℝ) : ℂ) *
              ((haarPureState din hdin V)ᵀ a c *
                ((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i : ℂ) *
                  estOut U i b e))) *
              ((∑ j : Fin dout,
                POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hq1, Complex.ofReal_one, mul_one]
    · ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, pairProb,
        Complex.real_smul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ j : Fin dout, ∑ i : Fin dout,
              ((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i *
                POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
              ((1 : Matrix (Fin din) (Fin din) ℂ) a c * estOut U j b e)
          = ∑ j : Fin dout,
              ((1 : Matrix (Fin din) (Fin din) ℂ) a c *
                ((POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℂ) *
                  estOut U j b e)) *
              ((∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
                (N (haarPureState din hdin V)) i : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hp1, Complex.ofReal_one, mul_one]
  simp_rw [hinner_eq]
  have hint_prod : Integrable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
      Matrix.unitaryGroup (Fin dout) ℂ ↦
      ((din + 1 : ℝ) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
        ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
          (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) -
      (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
        (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
          (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j))
      ((unitaryHaar din).prod (unitaryHaar dout)) := by
    have hcont : Continuous (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        ∑ ij : Fin dout × Fin dout,
          pairProb hdin N VU.1 VU.2 ij.1 ij.2 • sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2) :=
      cont_sum_est univ _ fun ij _ ↦
        (continuous_pairProb hdin N ij.1 ij.2).smul
          ((continuous_sampleChoiEstimator hdin).comp
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    have hfun_eq : (fun VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ ↦
        ((din + 1 : ℝ) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
          ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) -
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j)) =
        fun VU ↦ ∑ ij : Fin dout × Fin dout,
          pairProb hdin N VU.1 VU.2 ij.1 ij.2 • sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2 :=
      funext fun VU ↦ (hinner_eq VU).symm
    rw [hfun_eq]
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (10 * (din : ℝ) * (dout : ℝ) + 1) (ae_of_all _ fun VU ↦ ?_)
    have hterm_le : ∀ ij : Fin dout × Fin dout,
        ‖pairProb hdin N VU.1 VU.2 ij.1 ij.2 • sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2‖ ≤
        pairProb hdin N VU.1 VU.2 ij.1 ij.2 * (10 * (din : ℝ) * (dout : ℝ) + 1) := fun ij ↦ by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)]
      exact mul_le_mul_of_nonneg_left (hC (VU.1, VU.2, ij.1, ij.2))
        (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)
    calc ‖∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
            sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2‖
        ≤ ∑ ij : Fin dout × Fin dout, ‖pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
            sampleChoiEstimator hdin VU.1 VU.2 ij.1 ij.2‖ := norm_sum_le _ _
      _ ≤ ∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 *
            (10 * (din : ℝ) * (dout : ℝ) + 1) := Finset.sum_le_sum fun ij _ ↦ hterm_le ij
      _ = 10 * (din : ℝ) * (dout : ℝ) + 1 := by
          rw [← Finset.sum_mul, sum_pairProb hdin N VU.1 VU.2, one_mul]
  rw [integral_prod _ hint_prod]
  have hU_int : ∀ V : Matrix.unitaryGroup (Fin din) ℂ,
      (∫ U, (((din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ
          ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
            (N (haarPureState din hdin V)) i • estOut U i)) -
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut U j)) ∂unitaryHaar dout) =
      ((din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V))) -
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1) := fun V ↦ by
    have hcont1 : Continuous (fun U : Matrix.unitaryGroup (Fin dout) ℂ ↦
        ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
          (N (haarPureState din hdin V)) i • estOut U i) :=
      cont_sum_est univ _ fun i _ ↦
        ((continuous_densityProb_rotated (fun _ : Unit ↦ N (haarPureState din hdin V))
            continuous_const i).comp ((continuous_const (y := ())).prodMk continuous_id)).smul
          (continuous_estOut i)
    have hcont2 : Continuous (fun U : Matrix.unitaryGroup (Fin dout) ℂ ↦
        ∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
          (N (((din : ℂ)⁻¹) • 1)) j • estOut U j) :=
      cont_sum_est univ _ fun j _ ↦
        ((continuous_densityProb_rotated (fun _ : Unit ↦ N (((din : ℂ)⁻¹) • 1))
            continuous_const j).comp ((continuous_const (y := ())).prodMk continuous_id)).smul
          (continuous_estOut j)
    let L1 : Matrix (Fin dout) (Fin dout) ℂ →L[ℝ]
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ M)
          map_add' := fun X Y ↦ by rw [Matrix.kronecker_add, smul_add]
          map_smul' := fun r X ↦ by
            simp only [RingHom.id_apply]
            ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
    let L2 : Matrix (Fin dout) (Fin dout) ℂ →L[ℝ]
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ M
          map_add' := fun X Y ↦ Matrix.kronecker_add _ _ _
          map_smul' := fun r X ↦ by
            simp only [RingHom.id_apply]
            ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
    have hi1 := integrable_of_continuous_unitaryHaar hcont1
    have hi2 := integrable_of_continuous_unitaryHaar hcont2
    change (∫ U, L1 (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
        (N (haarPureState din hdin V)) i • estOut U i) -
      L2 (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
        (N (((din : ℂ)⁻¹) • 1)) j • estOut U j) ∂unitaryHaar dout) = _
    rw [integral_sub (L1.integrable_comp hi1) (L2.integrable_comp hi2),
      L1.integral_comp_comm hi1, L2.integral_comp_comm hi2,
      integral_haar_estOut_weighted hdout
        (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)),
      integral_haar_estOut_weighted hdout (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin))]
    rfl
  simp_rw [hU_int]
  have hcont_V : Continuous (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
      (haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V)) :=
    continuous_kronecker
      (continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply a).comp ((continuous_apply b).comp (continuous_haarPureState hdin)))
      (N.toLinearMap.continuous_of_finiteDimensional.comp (continuous_haarPureState hdin))
  have hiV_smul : Integrable (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
      (din + 1 : ℝ) • ((haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V)))
      (unitaryHaar din) := (integrable_of_continuous_unitaryHaar hcont_V).smul (din + 1 : ℝ)
  rw [integral_sub hiV_smul (integrable_const _),
    integral_smul, integral_const, probReal_univ, one_smul, ← choiState_eq_haar_expectation hdin N]

private theorem integral_haarPureState_transpose {d : ℕ} (hd : 0 < d) :
    (∫ V, (haarPureState d hd V)ᵀ ∂unitaryHaar d) = ((d : ℝ)⁻¹) • 1 := by
  have hcont : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ (haarPureState d hd V)ᵀ) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply a).comp ((continuous_apply b).comp (continuous_haarPureState hd))
  have hint := integrable_of_continuous_unitaryHaar hcont
  ext a b
  have heval : (∫ V, (haarPureState d hd V)ᵀ ∂unitaryHaar d) a b =
      ∫ V, (haarPureState d hd V)ᵀ a b ∂unitaryHaar d :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).integral_comp_comm hint).symm
  rw [heval]
  have hent : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      (haarPureState d hd V)ᵀ a b = V.1 b ⟨0, hd⟩ * star (V.1 a ⟨0, hd⟩) := fun V ↦ by
    rw [Matrix.transpose_apply, haarPureState_apply]
  simp_rw [hent, haar_entry_mul_conj b ⟨0, hd⟩ a ⟨0, hd⟩]
  simp [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, eq_comm]

/-- Matrix variance bound `‖E[(J_t - J_N)²]‖ ≤ 33 din dout` (`main.tex:752-783`). -/
theorem opNorm_integral_sampleChoiEstimator_sub_sq {din dout : ℕ}
    (hdin : 0 < din) (hdout : 0 < dout) (N : QuantumChannel din dout) :
    ‖∫ s, (sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2 - choiState N) *
        (sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2 - choiState N)
      ∂pairMeasure hdin N‖ ≤ 33 * (din : ℝ) * (dout : ℝ) := by
  have : IsProbabilityMeasure (pairMeasure hdin N) := isProbabilityMeasure_pairMeasure hdin N
  let A : PairSample din dout → Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
    fun s ↦ (din + 1 : ℝ) • ((haarPureState din hdin s.1)ᵀ ⊗ₖ estOut s.2.1 s.2.2.1)
  let B : PairSample din dout → Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
    fun s ↦ (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ estOut s.2.1 s.2.2.2
  let J := choiState N
  have hA_cont : Continuous A := by
    have h1 : Continuous (fun s : PairSample din dout ↦ (haarPureState din hdin s.1)ᵀ) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply a).comp ((continuous_apply b).comp
          ((continuous_haarPureState hdin).comp continuous_fst))
    have h2 : Continuous (fun s : PairSample din dout ↦ estOut s.2.1 s.2.2.1) := by
      rw [continuous_iff_continuousAt]
      intro ⟨V, U, i, j⟩
      refine ((continuous_estOut i).continuousAt.comp
        (continuous_fst.comp continuous_snd).continuousAt).congr ?_
      have hnh : {s : PairSample din dout | s.2.2.1 = i} ∈ nhds (V, U, i, j) :=
        IsOpen.mem_nhds (isOpen_discrete {i} |>.preimage
          (continuous_fst.comp (continuous_snd.comp continuous_snd))) rfl
      filter_upwards [hnh] with s hs; simp [hs]
    exact (continuous_kronecker h1 h2).const_smul (din + 1 : ℝ)
  have hB_cont : Continuous B := by
    have h3 : Continuous (fun s : PairSample din dout ↦ estOut s.2.1 s.2.2.2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨V, U, i, j⟩
      refine ((continuous_estOut j).continuousAt.comp
        (continuous_fst.comp continuous_snd).continuousAt).congr ?_
      have hnh : {s : PairSample din dout | s.2.2.2 = j} ∈ nhds (V, U, i, j) :=
        IsOpen.mem_nhds (isOpen_discrete {j} |>.preimage
          (continuous_snd.comp (continuous_snd.comp continuous_snd))) rfl
      filter_upwards [hnh] with s hs; simp [hs]
    exact continuous_kronecker continuous_const h3
  have hA_bdd : ∀ s, ‖A s‖ ≤ ((din : ℝ) + 1) * ((dout : ℝ) + 2) := fun s ↦ by
    rw [show A s = (din + 1 : ℝ) • ((haarPureState din hdin s.1)ᵀ ⊗ₖ estOut s.2.1 s.2.2.1) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((opNorm_kronecker_le _ _).trans
        ((mul_le_mul (opNorm_haarPureState_transpose_le_one hdin s.1) (opNorm_estOut_le _ _)
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))) (by positivity)
  have hB_bdd : ∀ s, ‖B s‖ ≤ (dout : ℝ) + 2 := fun s ↦
    (opNorm_kronecker_le _ _).trans
      ((mul_le_mul opNorm_one_le (opNorm_estOut_le _ _) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
  have hA2_bdd : ∀ s, ‖A s * A s‖ ≤ (((din : ℝ) + 1) * ((dout : ℝ) + 2)) ^ 2 := fun s ↦
    (norm_mul_le _ _).trans (by
      rw [sq]; exact mul_le_mul (hA_bdd s) (hA_bdd s) (norm_nonneg _) (by positivity))
  have hB2_bdd : ∀ s, ‖B s * B s‖ ≤ ((dout : ℝ) + 2) ^ 2 := fun s ↦
    (norm_mul_le _ _).trans (by
      rw [sq]; exact mul_le_mul (hB_bdd s) (hB_bdd s) (norm_nonneg _) (by positivity))
  have hD_bdd : ∀ s, ‖(A s - B s - J) * (A s - B s - J)‖ ≤ (10 * (din : ℝ) * (dout : ℝ)) ^ 2 :=
    fun s ↦
    (norm_mul_le _ _).trans (by
      rw [sq]
      exact mul_le_mul (opNorm_sampleChoiEstimator_sub_le hdin hdout N s.1 s.2.1 s.2.2.1 s.2.2.2)
        (opNorm_sampleChoiEstimator_sub_le hdin hdout N s.1 s.2.1 s.2.2.1 s.2.2.2)
        (norm_nonneg _) (by positivity))
  have hint_D : Integrable (fun s ↦ (A s - B s - J) * (A s - B s - J)) (pairMeasure hdin N) :=
    Integrable.of_bound (((hA_cont.sub hB_cont).sub continuous_const).mul
      ((hA_cont.sub hB_cont).sub continuous_const)).aestronglyMeasurable _ (ae_of_all _ hD_bdd)
  have hint_A2 : Integrable (fun s ↦ A s * A s) (pairMeasure hdin N) :=
    Integrable.of_bound (hA_cont.mul hA_cont).aestronglyMeasurable _ (ae_of_all _ hA2_bdd)
  have hint_B2 : Integrable (fun s ↦ B s * B s) (pairMeasure hdin N) :=
    Integrable.of_bound (hB_cont.mul hB_cont).aestronglyMeasurable _ (ae_of_all _ hB2_bdd)
  have hpsd_D : (∫ s, (A s - B s - J) * (A s - B s - J) ∂pairMeasure hdin N).PosSemidef := by
    refine integral_posSemidef hint_D (ae_of_all _ fun s ↦ ?_)
    have hH : (A s - B s - J).IsHermitian :=
      (isHermitian_sampleChoiEstimator hdin s.1 s.2.1 s.2.2.1 s.2.2.2).sub
        (isChoiState_choiState N).posSemidef.isHermitian
    simpa [hH.eq] using Matrix.posSemidef_self_mul_conjTranspose (A s - B s - J)
  have hle_int : (∫ s, (A s - B s - J) * (A s - B s - J) ∂pairMeasure hdin N) ≤
      (3 : ℝ) • ((∫ s, A s * A s ∂pairMeasure hdin N) +
        (∫ s, B s * B s ∂pairMeasure hdin N) + J * J) := by
    have hint_AB : Integrable (fun s ↦ A s * A s + B s * B s) (pairMeasure hdin N) :=
      hint_A2.add hint_B2
    have hint_ABJ : Integrable (fun s ↦ A s * A s + B s * B s + J * J) (pairMeasure hdin N) :=
      hint_AB.add (integrable_const _)
    have hrhs_eq : (3 : ℝ) • ((∫ s, A s * A s ∂pairMeasure hdin N) +
        (∫ s, B s * B s ∂pairMeasure hdin N) + J * J) =
        ∫ s, (3 : ℝ) • (A s * A s + B s * B s + J * J) ∂pairMeasure hdin N := by
      rw [integral_smul, integral_add hint_AB (integrable_const _),
        integral_add hint_A2 hint_B2, integral_const, probReal_univ, one_smul]
    rw [hrhs_eq]
    refine integral_matrix_le_integral hint_D (hint_ABJ.smul (3 : ℝ)) (ae_of_all _ fun s ↦ ?_)
    have hvH : (haarPureState din hdin s.1)ᵀ.IsHermitian := by
      have h := (isDensityMatrix_haarPureState hdin s.1).posSemidef.isHermitian
      rw [Matrix.IsHermitian] at h ⊢
      ext a b
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun h b) a
    have hAH : (A s).IsHermitian := by
      have hk : ((haarPureState din hdin s.1)ᵀ ⊗ₖ estOut s.2.1 s.2.2.1).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hvH.eq, (isHermitian_estOut _ _).eq]
      exact isHermitian_real_smul _ hk
    have hBH : (B s).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (isHermitian_estOut _ _).eq]
    exact sq_sub_sub_le_three_sum_sq hAH hBH (isChoiState_choiState N).posSemidef.isHermitian
  -- Exact evaluation of `∫ B s * B s`
  have hB2_eval : (∫ s, B s * B s ∂pairMeasure hdin N) =
      (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
        (((dout : ℝ) - 1) • N (((din : ℂ)⁻¹) • 1) + (dout : ℝ) • 1) := by
    rw [integral_pairMeasure hdin N (fun s ↦ B s * B s) (hB_cont.mul hB_cont) hB2_bdd]
    have hrew : ∀ VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
        (∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
          (B (VU.1, VU.2, ij.1, ij.2) * B (VU.1, VU.2, ij.1, ij.2))) =
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (((dout : ℝ) - 1) • (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j) + (dout : ℝ) • 1) := fun ⟨V, U⟩ ↦ by
      have hp1 : ∑ i : Fin dout,
          POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i = 1 := by
        rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)).2,
          Complex.one_re]
      have hq1 : ∑ j : Fin dout,
          POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j = 1 := by
        rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin)).2,
          Complex.one_re]
      have hsq : ∀ j : Fin dout, B (V, U, j, j) * B (V, U, j, j) =
          (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ (((dout : ℝ) - 1) • estOut U j + (dout : ℝ) • 1) :=
        fun j ↦ by simp only [B, ← Matrix.mul_kronecker_mul, Matrix.one_mul, estOut_mul_self]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        pairProb, Complex.real_smul, Finset.mul_sum]
      have hstep : ∀ j : Fin dout,
          (∑ i : Fin dout, ((POVM.densityProb (rotatedBasisPOVM U)
            (N (haarPureState din hdin V)) i *
            POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
            (B (V, U, i, j) * B (V, U, i, j)) (a, b) (c, e)) =
          ((POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
            ((1 : Matrix (Fin din) (Fin din) ℂ) a c *
              ((((dout : ℝ) - 1 : ℝ) : ℂ) * estOut U j b e +
                ((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e)) := fun j ↦ by
        have hBj : ∀ i : Fin dout, B (V, U, i, j) * B (V, U, i, j) =
            (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ (((dout : ℝ) - 1) • estOut U j +
              (dout : ℝ) • 1) :=
          fun i ↦ by simp only [B, ← Matrix.mul_kronecker_mul, Matrix.one_mul, estOut_mul_self]
        calc ∑ i : Fin dout, ((POVM.densityProb (rotatedBasisPOVM U)
                (N (haarPureState din hdin V)) i *
                POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
                (B (V, U, i, j) * B (V, U, i, j)) (a, b) (c, e)
            = ((∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
                (N (haarPureState din hdin V)) i : ℝ) : ℂ) *
              (((POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
                ((1 : Matrix (Fin din) (Fin din) ℂ) a c *
                  ((((dout : ℝ) - 1 : ℝ) : ℂ) * estOut U j b e +
                    ((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e))) := by
              rw [Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hBj i]
              simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
                Complex.real_smul]
              push_cast; ring
          _ = _ := by rw [hp1, Complex.ofReal_one, one_mul]
      simp_rw [hstep, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · calc ∑ j : Fin dout,
              ((POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
              ((1 : Matrix (Fin din) (Fin din) ℂ) a c *
                (((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e))
            = ((∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
                (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
              ((1 : Matrix (Fin din) (Fin din) ℂ) a c *
                (((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e)) := by
              rw [Complex.ofReal_sum, Finset.sum_mul]
          _ = _ := by rw [hq1, Complex.ofReal_one, one_mul]
    simp_rw [hrew]
    have hcontU : Continuous (fun U : Matrix.unitaryGroup (Fin dout) ℂ ↦
        ∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
          (N (((din : ℂ)⁻¹) • 1)) j • estOut U j) :=
      cont_sum_est univ _ fun j _ ↦
        ((continuous_densityProb_rotated (fun _ : Unit ↦ N (((din : ℂ)⁻¹) • 1))
            continuous_const j).comp ((continuous_const (y := ())).prodMk continuous_id)).smul
          (continuous_estOut j)
    let LB : Matrix (Fin dout) (Fin dout) ℂ →L[ℝ]
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ (((dout : ℝ) - 1) • M)
          map_add' := fun X Y ↦ by rw [smul_add, Matrix.kronecker_add]
          map_smul' := fun r X ↦ by
            simp only [RingHom.id_apply]
            ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
    have hiU := integrable_of_continuous_unitaryHaar hcontU
    have hprod_int : Integrable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (((dout : ℝ) - 1) • (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j) +
            (dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
        ((unitaryHaar din).prod (unitaryHaar dout)) := by
      have hsplit : ∀ VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
          (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
            (((dout : ℝ) - 1) • (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
              (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j) +
              (dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) =
          LB (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut VU.2 j) +
          (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
            ((dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := fun VU ↦ by
        rw [Matrix.kronecker_add]; rfl
      simp_rw [hsplit]
      exact ((LB.integrable_comp hiU).comp_snd _).add (integrable_const _)
    rw [integral_prod _ hprod_int]
    have hconstV : ∀ V : Matrix.unitaryGroup (Fin din) ℂ,
        (∫ U, (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (((dout : ℝ) - 1) • (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
            (N (((din : ℂ)⁻¹) • 1)) j • estOut U j) +
            (dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) ∂unitaryHaar dout) =
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          (((dout : ℝ) - 1) • N (((din : ℂ)⁻¹) • 1) +
            (dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := fun _ ↦ by
      simp_rw [Matrix.kronecker_add]
      change (∫ U, LB (∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
          (N (((din : ℂ)⁻¹) • 1)) j • estOut U j) +
        (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ
          ((dout : ℝ) • (1 : Matrix (Fin dout) (Fin dout) ℂ)) ∂unitaryHaar dout) = _
      rw [integral_add (LB.integrable_comp hiU) (integrable_const _),
        integral_const, probReal_univ, one_smul, LB.integral_comp_comm hiU,
        integral_haar_estOut_weighted hdout (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin))]
      rfl
    rw [integral_congr_ae (ae_of_all _ hconstV), integral_const, probReal_univ, one_smul]
  -- Exact evaluation of `∫ A s * A s`
  have hA2_eval : (∫ s, A s * A s ∂pairMeasure hdin N) =
      (((din : ℝ) + 1) * ((dout : ℝ) - 1)) •
        (J + (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1)) +
      (((din : ℝ) + 1) ^ 2 * (dout : ℝ) / (din : ℝ)) • 1 := by
    rw [integral_pairMeasure hdin N (fun s ↦ A s * A s) (hA_cont.mul hA_cont) hA2_bdd]
    have hrew : ∀ VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
        (∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
          (A (VU.1, VU.2, ij.1, ij.2) * A (VU.1, VU.2, ij.1, ij.2))) =
        (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
          (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) +
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin VU.1)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) :=
            fun ⟨V, U⟩ ↦ by
      have hp1 : ∑ i : Fin dout,
          POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i = 1 := by
        rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V)).2,
          Complex.one_re]
      have hq1 : ∑ j : Fin dout,
          POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j = 1 := by
        rw [POVM.sum_densityProb, (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin)).2,
          Complex.one_re]
      have hAi : ∀ i j : Fin dout, A (V, U, i, j) * A (V, U, i, j) =
          (((din : ℝ) + 1) ^ 2) • ((haarPureState din hdin V)ᵀ ⊗ₖ
            (((dout : ℝ) - 1) • estOut U i + (dout : ℝ) • 1)) := fun i j ↦ by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
          haarPureState_transpose_mul_self hdin V, estOut_mul_self, sq]
      rw [Fintype.sum_prod_type]
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        pairProb, Complex.real_smul, Finset.mul_sum]
      have hstep : ∀ i : Fin dout,
          (∑ j : Fin dout, ((POVM.densityProb (rotatedBasisPOVM U)
            (N (haarPureState din hdin V)) i *
            POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
            (A (V, U, i, j) * A (V, U, i, j)) (a, b) (c, e)) =
          ((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i : ℝ) : ℂ) *
            ((((din : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
            ((haarPureState din hdin V)ᵀ a c *
              ((((dout : ℝ) - 1 : ℝ) : ℂ) * estOut U i b e +
                ((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e)) := fun i ↦ by
        calc ∑ j : Fin dout, ((POVM.densityProb (rotatedBasisPOVM U)
                (N (haarPureState din hdin V)) i *
                POVM.densityProb (rotatedBasisPOVM U) (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
                (A (V, U, i, j) * A (V, U, i, j)) (a, b) (c, e)
            = ((∑ j : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
                (N (((din : ℂ)⁻¹) • 1)) j : ℝ) : ℂ) *
              (((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i : ℝ) : ℂ) *
                ((((din : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
                ((haarPureState din hdin V)ᵀ a c *
                  ((((dout : ℝ) - 1 : ℝ) : ℂ) * estOut U i b e +
                    ((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e))) := by
              rw [Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hAi i j]
              simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.add_apply,
                Complex.real_smul]
              push_cast; ring
          _ = _ := by rw [hq1, Complex.ofReal_one, one_mul]
      simp_rw [hstep, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      · calc ∑ i : Fin dout,
              ((POVM.densityProb (rotatedBasisPOVM U) (N (haarPureState din hdin V)) i : ℝ) : ℂ) *
              ((((din : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
              ((haarPureState din hdin V)ᵀ a c *
                (((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e))
            = ((∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
                (N (haarPureState din hdin V)) i : ℝ) : ℂ) *
              (((((din : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
                ((haarPureState din hdin V)ᵀ a c *
                  (((dout : ℝ) : ℂ) * (1 : Matrix (Fin dout) (Fin dout) ℂ) b e))) := by
              rw [Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = _ := by rw [hp1, Complex.ofReal_one, one_mul]; push_cast; ring
    simp_rw [hrew]
    have hcont_all : Continuous (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
          (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) +
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin VU.1)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ))) := by
      have hc0 : Continuous (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
          Matrix.unitaryGroup (Fin dout) ℂ ↦
          ∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
            (A (VU.1, VU.2, ij.1, ij.2) * A (VU.1, VU.2, ij.1, ij.2))) :=
        cont_sum_est univ _ fun ij _ ↦
          (continuous_pairProb hdin N ij.1 ij.2).smul
            ((hA_cont.mul hA_cont).comp
              (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      simpa only [← hrew] using hc0
    have hint_all : Integrable (fun VU : Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) • ((haarPureState din hdin VU.1)ᵀ ⊗ₖ
          (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM VU.2)
            (N (haarPureState din hdin VU.1)) i • estOut VU.2 i)) +
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin VU.1)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)))
        ((unitaryHaar din).prod (unitaryHaar dout)) := by
      refine Integrable.of_bound hcont_all.aestronglyMeasurable
        ((((din : ℝ) + 1) * ((dout : ℝ) + 2)) ^ 2) (ae_of_all _ fun VU ↦ ?_)
      rw [← hrew VU]
      calc ‖∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
              (A (VU.1, VU.2, ij.1, ij.2) * A (VU.1, VU.2, ij.1, ij.2))‖
          ≤ ∑ ij : Fin dout × Fin dout, ‖pairProb hdin N VU.1 VU.2 ij.1 ij.2 •
              (A (VU.1, VU.2, ij.1, ij.2) * A (VU.1, VU.2, ij.1, ij.2))‖ := norm_sum_le _ _
        _ ≤ ∑ ij : Fin dout × Fin dout, pairProb hdin N VU.1 VU.2 ij.1 ij.2 *
              (((din : ℝ) + 1) * ((dout : ℝ) + 2)) ^ 2 := by
            refine Finset.sum_le_sum fun ij _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)]
            exact mul_le_mul_of_nonneg_left (hA2_bdd _) (pairProb_nonneg hdin N VU.1 VU.2 ij.1 ij.2)
        _ = (((din : ℝ) + 1) * ((dout : ℝ) + 2)) ^ 2 := by
            rw [← Finset.sum_mul, sum_pairProb hdin N VU.1 VU.2, one_mul]
    rw [integral_prod _ hint_all]
    have hU_step : ∀ V : Matrix.unitaryGroup (Fin din) ℂ,
        (∫ U, ((((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) • ((haarPureState din hdin V)ᵀ ⊗ₖ
            (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
              (N (haarPureState din hdin V)) i • estOut U i)) +
          (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
            ((haarPureState din hdin V)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)))
          ∂unitaryHaar dout) =
        (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) •
          ((haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V)) +
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin V)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) := fun V ↦ by
      have hcontU : Continuous (fun U : Matrix.unitaryGroup (Fin dout) ℂ ↦
          ∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
            (N (haarPureState din hdin V)) i • estOut U i) :=
        cont_sum_est univ _ fun i _ ↦
          ((continuous_densityProb_rotated (fun _ : Unit ↦ N (haarPureState din hdin V))
              continuous_const i).comp ((continuous_const (y := ())).prodMk continuous_id)).smul
            (continuous_estOut i)
      let LA : Matrix (Fin dout) (Fin dout) ℂ →L[ℝ]
          Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) •
              ((haarPureState din hdin V)ᵀ ⊗ₖ M)
            map_add' := fun X Y ↦ by rw [Matrix.kronecker_add, smul_add]
            map_smul' := fun r X ↦ by
              simp only [RingHom.id_apply]
              ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
      have hiU := integrable_of_continuous_unitaryHaar hcontU
      change (∫ U, LA (∑ i : Fin dout, POVM.densityProb (rotatedBasisPOVM U)
          (N (haarPureState din hdin V)) i • estOut U i) +
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin V)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ))
          ∂unitaryHaar dout) = _
      rw [integral_add (LA.integrable_comp hiU) (integrable_const _),
        integral_const, probReal_univ, one_smul, LA.integral_comp_comm hiU,
        integral_haar_estOut_weighted hdout
          (N.isDensityMatrix_map (isDensityMatrix_haarPureState hdin V))]
      rfl
    simp_rw [hU_step]
    have hcV1 : Continuous (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
        (haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V)) :=
      continuous_kronecker
        (continuous_pi fun a ↦ continuous_pi fun b ↦
          (continuous_apply a).comp ((continuous_apply b).comp (continuous_haarPureState hdin)))
        (N.toLinearMap.continuous_of_finiteDimensional.comp (continuous_haarPureState hdin))
    have hcV2 : Continuous (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
        (haarPureState din hdin V)ᵀ) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply a).comp ((continuous_apply b).comp (continuous_haarPureState hdin))
    let LK : Matrix (Fin din) (Fin din) ℂ →L[ℝ]
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)
          map_add' := fun X Y ↦ Matrix.add_kronecker _ _ _
          map_smul' := fun r X ↦ by
            simp only [RingHom.id_apply]
            ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
    have hiV1 := integrable_of_continuous_unitaryHaar hcV1
    have hiV2 := integrable_of_continuous_unitaryHaar hcV2
    have hiV1s : Integrable (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
        (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) •
          ((haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V))) (unitaryHaar din) :=
      hiV1.smul (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1))
    have hiV2s : Integrable (fun V : Matrix.unitaryGroup (Fin din) ℂ ↦
        (((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
          ((haarPureState din hdin V)ᵀ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)))
        (unitaryHaar din) :=
      (LK.integrable_comp hiV2).smul (((din : ℝ) + 1) ^ 2 * (dout : ℝ))
    rw [integral_add hiV1s hiV2s, integral_smul, integral_smul]
    change _ + _ • (∫ V, LK _ ∂unitaryHaar din) = _
    rw [LK.integral_comp_comm hiV2, integral_haarPureState_transpose hdin]
    have hJeq : ((din + 1 : ℝ) •
        ∫ V, (haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V) ∂unitaryHaar din) =
        J + (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1) := by
      have h := choiState_eq_haar_expectation hdin N
      change J = _ at h
      rw [h]; abel
    have hsmul1 : (((din : ℝ) + 1) ^ 2 * ((dout : ℝ) - 1)) •
        (∫ V, (haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V) ∂unitaryHaar din) =
        (((din : ℝ) + 1) * ((dout : ℝ) - 1)) •
          ((din + 1 : ℝ) • ∫ V, (haarPureState din hdin V)ᵀ ⊗ₖ N (haarPureState din hdin V)
            ∂unitaryHaar din) := by
      rw [smul_smul]; congr 1; ring
    rw [hsmul1, hJeq]
    congr 1
    ext ⟨a, b⟩ ⟨c, e⟩
    change ((((din : ℝ) + 1) ^ 2 * (dout : ℝ)) •
      ((((din : ℝ)⁻¹ • (1 : Matrix (Fin din) (Fin din) ℂ)) ⊗ₖ
        (1 : Matrix (Fin dout) (Fin dout) ℂ)))) (a, b) (c, e) = _
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul]
    by_cases hac : a = c <;> by_cases hbe : b = e <;>
      simp [hac, hbe, Prod.mk.injEq, div_eq_mul_inv]
  -- Combine operator norm bounds
  have hnorm_le := opNorm_le_of_posSemidef_le hpsd_D hle_int
  have hN_mix : ‖N (((din : ℂ)⁻¹) • 1)‖ ≤ 1 :=
    opNorm_le_one_of_isDensityMatrix (N.isDensityMatrix_map (isDensityMatrix_maxMixed hdin))
  have hJ_le : ‖J‖ ≤ 1 := opNorm_le_one_of_isDensityMatrix (isDensityMatrix_choiState hdin N)
  have hdin1 : (1 : ℝ) ≤ din := by exact_mod_cast hdin
  have hdout1 : (1 : ℝ) ≤ dout := by exact_mod_cast hdout
  have hnorm_B2 : ‖∫ s, B s * B s ∂pairMeasure hdin N‖ ≤ 2 * (din : ℝ) * (dout : ℝ) := by
    rw [hB2_eval]
    refine (opNorm_kronecker_le _ _).trans ?_
    refine (mul_le_mul opNorm_one_le (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (dout : ℝ) - 1),
      abs_of_nonneg (Nat.cast_nonneg dout)]
    have h1 := mul_le_mul_of_nonneg_left hN_mix (by linarith : (0 : ℝ) ≤ (dout : ℝ) - 1)
    have h2 := mul_le_mul_of_nonneg_left (opNorm_one_le (n := Fin dout)) (Nat.cast_nonneg dout)
    nlinarith
  have hnorm_A2 : ‖∫ s, A s * A s ∂pairMeasure hdin N‖ ≤ 8 * (din : ℝ) * (dout : ℝ) := by
    rw [hA2_eval]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(((din : ℝ) + 1) * ((dout : ℝ) - 1)) •
        (J + (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1))‖ ≤
        4 * (din : ℝ) * (dout : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      have hsum : ‖J + (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        have hk : ‖(1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1)‖ ≤ 1 :=
          (opNorm_kronecker_le _ _).trans
            ((mul_le_mul opNorm_one_le hN_mix (norm_nonneg _) zero_le_one).trans (by linarith))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by nlinarith : (0 : ℝ) ≤
        ((din : ℝ) + 1) * ((dout : ℝ) - 1))
      nlinarith
    have ht2 : ‖(((din : ℝ) + 1) ^ 2 * (dout : ℝ) / (din : ℝ)) •
        (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)‖ ≤
        4 * (din : ℝ) * (dout : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (((din : ℝ) + 1) ^ 2 * (dout : ℝ) / (din : ℝ)) ≤ 4 * (din : ℝ) * (dout : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hdin)]
        have hdin_sq : ((din : ℝ) + 1) ^ 2 ≤ 4 * (din : ℝ) * (din : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hdin_sq (Nat.cast_nonneg dout)
        linarith
      exact (mul_le_mul_of_nonneg_left opNorm_one_le (by positivity)).trans (by linarith)
    linarith
  have hnorm_J2 : ‖J * J‖ ≤ (din : ℝ) * (dout : ℝ) :=
    (norm_mul_le J J).trans (by nlinarith [norm_nonneg J])
  calc ‖∫ s, (A s - B s - J) * (A s - B s - J) ∂pairMeasure hdin N‖
      ≤ ‖(3 : ℝ) • ((∫ s, A s * A s ∂pairMeasure hdin N) +
          (∫ s, B s * B s ∂pairMeasure hdin N) + J * J)‖ := hnorm_le
    _ = 3 * ‖(∫ s, A s * A s ∂pairMeasure hdin N) +
          (∫ s, B s * B s ∂pairMeasure hdin N) + J * J‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    _ ≤ 3 * (‖∫ s, A s * A s ∂pairMeasure hdin N‖ +
          ‖∫ s, B s * B s ∂pairMeasure hdin N‖ + ‖J * J‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have htri1 := norm_add_le
          ((∫ s, A s * A s ∂pairMeasure hdin N) + (∫ s, B s * B s ∂pairMeasure hdin N)) (J * J)
        have htri2 := norm_add_le
          (∫ s, A s * A s ∂pairMeasure hdin N) (∫ s, B s * B s ∂pairMeasure hdin N)
        linarith
    _ ≤ 33 * (din : ℝ) * (dout : ℝ) := by linarith


end Algorithm1AndAnalysis

end Papers.arxiv_2301_12925
