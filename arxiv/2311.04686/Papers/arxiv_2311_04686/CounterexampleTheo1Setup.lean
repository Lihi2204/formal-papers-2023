module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin
public import Papers.arxiv_2311_04686.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04686.CounterexampleHelpers
import Papers.arxiv_2311_04686.LinearAlgebra
import Papers.arxiv_2311_04686.PerformanceGuarantee

/-!
# Setup and 90-Degree Symmetry for the Theorem 1 Counterexample (`arXiv:2311.04686`)

This module constructs the 4-point 2D dataset family `theo1X D` (`(-1, 0), (1, 0), (0, -D),
(0, D)`), computes the exact R-TCA spectrum and IVT choice of `D(γ) ∈ (1, 2]` with unit normalized
spectral gap, and establishes the 90-degree frequency rotation symmetry `rot90` together with the
limit operator `limitOp` and its spectral gap and orthogonality under `rotQ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2311_04686

/-! ### 1. The 4-Point Family `X(D)`, Exact R-TCA Spectrum, and IVT Selection of `D(γ)` -/

section FourPointSpectrum

/-- The 4-point 2D dataset `(-1, 0), (1, 0), (0, -D), (0, D)`. -/
@[expose] def theo1X (D : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 0, 0], ![0, 0, -D, D]]

/-- Balanced source/target indicator placing the first two points in the source domain. -/
@[expose] def theo1IsSource : Fin 4 → Bool := fun i ↦ decide ((i : ℕ) < 2)

/-- MMD label vector for `theo1IsSource`. -/
@[expose] def theo1ℓ : Fin 4 → ℝ := tcaLabelVec theo1IsSource

/-- Constant unit vector `(1/2, 1/2, 1/2, 1/2)`. -/
@[expose] def e0 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Source antisymmetric unit vector `(1/√2, -1/√2, 0, 0)`. -/
@[expose] def eA : Fin 4 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0, 0]

/-- Target antisymmetric unit vector `(0, 0, 1/√2, -1/√2)`. -/
@[expose] def eB : Fin 4 → ℝ := ![0, 0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

/-- Balanced label unit vector `(1/2, 1/2, -1/2, -1/2)`. -/
@[expose] def eL : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]

/-- `(√2)⁻¹ * (√2)⁻¹ = 1 / 2`. -/
private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- First coordinate of `theo1X D` is independent of `D`. -/
theorem theo1X_row0_eq (D : ℝ) (j : Fin 4) : theo1X D 0 j = theo1X 1 0 j := by
  fin_cases j <;> rfl

/-- Action of the centering matrix `H₄` on the orthonormal basis `{e0, eA, eB, eL}`. -/
theorem centeringMatrix_mulVec_basis :
    centeringMatrix 4 *ᵥ e0 = 0 ∧ centeringMatrix 4 *ᵥ eA = eA ∧
      centeringMatrix 4 *ᵥ eB = eB ∧ centeringMatrix 4 *ᵥ eL = eL := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [centeringMatrix_mulVec_apply, Fin.sum_univ_four, e0] <;> norm_num
  · exact centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eA])
  · exact centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eB])
  · exact centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eL])

/-- Dot products of `cos`/`sin` of row 0 of `theo1X D` against `{eL, eA, eB}`. -/
theorem trig_theo1X_row0_dots (D : ℝ) :
    (fun i ↦ Real.cos (theo1X D 0 i)) ⬝ᵥ eL = Real.cos 1 - 1 ∧
      (fun i ↦ Real.sin (theo1X D 0 i)) ⬝ᵥ eL = 0 ∧
      (fun i ↦ Real.cos (theo1X D 0 i)) ⬝ᵥ eA = 0 ∧
      (fun i ↦ Real.sin (theo1X D 0 i)) ⬝ᵥ eA = -Real.sqrt 2 * Real.sin 1 ∧
      (fun i ↦ Real.cos (theo1X D 0 i)) ⬝ᵥ eB = 0 ∧
      (fun i ↦ Real.sin (theo1X D 0 i)) ⬝ᵥ eB = 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_four, theo1X, eL]; ring
  · simp [dotProduct, Fin.sum_univ_four, theo1X, eL]
  · simp [dotProduct, Fin.sum_univ_four, theo1X, eA]
  · simp only [dotProduct, Fin.sum_univ_four, theo1X, eA, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_neg, Real.sin_zero,
      zero_mul, add_zero]
    conv_rhs => rw [← hsq2]
    ring
  · simp [dotProduct, Fin.sum_univ_four, theo1X, eB]
  · simp [dotProduct, Fin.sum_univ_four, theo1X, eB]

/-- Source/target counts and explicit label vector for `theo1IsSource`. -/
theorem theo1_label_vals :
    sourceCount theo1IsSource = 2 ∧ targetCount theo1IsSource = 2 ∧
      theo1ℓ = eL := by
  have hS : sourceCount theo1IsSource = 2 := by rw [sourceCount_eq_card]; decide
  have hT : targetCount theo1IsSource = 2 := by rw [targetCount_eq_card]; decide
  refine ⟨hS, hT, ?_⟩
  ext i
  fin_cases i
  · change tcaLabelVec theo1IsSource 0 = 1 / 2
    rw [tcaLabelVec_apply, show theo1IsSource 0 = true by decide]; simp [hS]
  · change tcaLabelVec theo1IsSource 1 = 1 / 2
    rw [tcaLabelVec_apply, show theo1IsSource 1 = true by decide]; simp [hS]
  · change tcaLabelVec theo1IsSource 2 = -(1 / 2)
    rw [tcaLabelVec_apply, show theo1IsSource 2 = false by decide]; simp [hT]
  · change tcaLabelVec theo1IsSource 3 = -(1 / 2)
    rw [tcaLabelVec_apply, show theo1IsSource 3 = false by decide]; simp [hT]

/-- For `D > 0`, the columns of `theo1X D` are pairwise distinct and the Gaussian kernel is PD. -/
theorem theo1X_distinct_and_posDef {D : ℝ} (hD : 0 < D) :
    (∀ i j : Fin 4, i ≠ j → (fun d ↦ theo1X D d i) ≠ (fun d ↦ theo1X D d j)) ∧
    (gaussianKernelMatrix 1 (theo1X D)).PosDef := by
  let v : Fin 2 → ℝ := ![1, 2 / D]
  have hv_inj : Function.Injective (fun j : Fin 4 ↦ ∑ d : Fin 2, v d * theo1X D d j) := by
    intro i j hij
    dsimp only at hij
    have hval : ∀ k : Fin 4, ∑ d : Fin 2, v d * theo1X D d k = ![-1, 1, -2, 2] k := fun k ↦ by
      fin_cases k <;> simp [Fin.sum_univ_two, v, theo1X] <;> field_simp [hD.ne']
    rw [hval i, hval j] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  refine ⟨fun i j hij hcol ↦ hij (hv_inj ?_),
    gaussianKernelMatrix_posDef_of_exists_sep one_ne_zero _ ⟨v, hv_inj⟩⟩
  refine Finset.sum_congr rfl fun d _ ↦ by rw [congrFun hcol d]

/-- The four vectors `![eB, eA, eL, e0]` form an orthonormal basis of `ℝ^4`. -/
theorem theo1_basis_orthonormal :
    let B : Fin 4 → Fin 4 → ℝ := ![eB, eA, eL, e0]
    ∀ i j : Fin 4, B i ⬝ᵥ B j = if i = j then 1 else 0 := by
  dsimp only
  intro i j
  have hsq2 := inv_sqrt_two_mul_self
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four, e0, eA, eB, eL] <;> linarith

/-- Orthonormal basis expansion in `{eB, eA, eL, e0}`. -/
theorem theo1_basis_expand (x : Fin 4 → ℝ) :
    x = (eB ⬝ᵥ x) • eB + (eA ⬝ᵥ x) • eA + (eL ⬝ᵥ x) • eL + (e0 ⬝ᵥ x) • e0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, inv_sqrt_two_mul_self]
  ext i
  fin_cases i <;>
    simp [dotProduct, Fin.sum_univ_four, e0, eA, eB, eL] <;>
    · ring_nf; rw [hsq2]; ring

/-- Parseval identity in `{eB, eA, eL, e0}`. -/
theorem theo1_basis_parseval (x : Fin 4 → ℝ) :
    x ⬝ᵥ x = (eB ⬝ᵥ x) ^ 2 + (eA ⬝ᵥ x) ^ 2 + (eL ⬝ᵥ x) ^ 2 + (e0 ⬝ᵥ x) ^ 2 := by
  have hsq2 := inv_sqrt_two_mul_self
  simp only [dotProduct, Fin.sum_univ_four, e0, eA, eB, eL, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add]
  have h1 : ((Real.sqrt 2)⁻¹ * x 0 + -(Real.sqrt 2)⁻¹ * x 1) ^ 2 =
      ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (x 0 - x 1) ^ 2 := by ring
  have h2 : ((Real.sqrt 2)⁻¹ * x 2 + -(Real.sqrt 2)⁻¹ * x 3) ^ 2 =
      ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (x 2 - x 3) ^ 2 := by ring
  rw [h1, h2, hsq2]
  ring

/-- Explicit entries of `gaussianKernelMatrix 1 (theo1X D)`. -/
theorem theo1_kernel_entries (D : ℝ) :
    let K := gaussianKernelMatrix 1 (theo1X D)
    let a := Real.exp (-2)
    let b := Real.exp (-2 * D ^ 2)
    let c := Real.exp (-(1 + D ^ 2) / 2)
    K 0 0 = 1 ∧ K 1 1 = 1 ∧ K 2 2 = 1 ∧ K 3 3 = 1 ∧
    K 0 1 = a ∧ K 1 0 = a ∧ K 2 3 = b ∧ K 3 2 = b ∧
    K 0 2 = c ∧ K 0 3 = c ∧ K 1 2 = c ∧ K 1 3 = c ∧
    K 2 0 = c ∧ K 3 0 = c ∧ K 2 1 = c ∧ K 3 1 = c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [gaussianKernelMatrix_apply, theo1X, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      first | (norm_num; done) | (congr 1; ring)

/-- Exact action of `rTcaOperator (gaussianKernelMatrix 1 (theo1X D)) theo1ℓ γ` on
`{eB, eA, eL, e0}`. -/
theorem theo1_rTca_eigenvecs (D γ : ℝ) (hγ : 0 < γ) :
    let K := gaussianKernelMatrix 1 (theo1X D)
    let A := rTcaOperator K theo1ℓ γ
    let dL := eL ⬝ᵥ (K *ᵥ eL)
    A *ᵥ eB = ((1 - Real.exp (-2 * D ^ 2)) / γ) • eB ∧
    A *ᵥ eA = ((1 - Real.exp (-2)) / γ) • eA ∧
    A *ᵥ eL = (dL / (γ + dL)) • eL ∧
    A *ᵥ e0 = (0 : ℝ) • e0 := by
  dsimp only
  set K := gaussianKernelMatrix 1 (theo1X D)
  set A := rTcaOperator K theo1ℓ γ
  set dL := eL ⬝ᵥ (K *ᵥ eL)
  set a := Real.exp (-2)
  set b := Real.exp (-2 * D ^ 2)
  have hℓ : theo1ℓ = eL := theo1_label_vals.2.2
  have hK := gaussianKernelMatrix_isHermitian 1 (theo1X D)
  obtain ⟨hK00, hK11, hK22, hK33, hK01, hK10, hK23, hK32,
    hK02, hK03, hK12, hK13, hK20, hK30, hK21, hK31⟩ := theo1_kernel_entries D
  have hHe0 : centeringMatrix 4 *ᵥ e0 = 0 := by
    ext i; fin_cases i <;>
      simp [centeringMatrix_mulVec_apply, Fin.sum_univ_four, e0] <;> norm_num
  have hHeA : centeringMatrix 4 *ᵥ eA = eA :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eA])
  have hHeB : centeringMatrix 4 *ᵥ eB = eB :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eB])
  have hHeL : centeringMatrix 4 *ᵥ eL = eL :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eL])
  have hKeA : K *ᵥ eA = (1 - a) • eA := by
    ext i; fin_cases i
    · change (K *ᵥ eA) 0 = ((1 - a) • eA) 0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, a, Fin.sum_univ_four,
        eA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK00, hK01]; ring
    · change (K *ᵥ eA) 1 = ((1 - a) • eA) 1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, a, Fin.sum_univ_four,
        eA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK10, hK11]; ring
    · change (K *ᵥ eA) 2 = ((1 - a) • eA) 2
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, a, Fin.sum_univ_four,
        eA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK20, hK21]; ring
    · change (K *ᵥ eA) 3 = ((1 - a) • eA) 3
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, a, Fin.sum_univ_four,
        eA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK30, hK31]; ring
  have hKeB : K *ᵥ eB = (1 - b) • eB := by
    ext i; fin_cases i
    · change (K *ᵥ eB) 0 = ((1 - b) • eB) 0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, b, Fin.sum_univ_four,
        eB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK02, hK03]; ring
    · change (K *ᵥ eB) 1 = ((1 - b) • eB) 1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, b, Fin.sum_univ_four,
        eB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK12, hK13]; ring
    · change (K *ᵥ eB) 2 = ((1 - b) • eB) 2
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, b, Fin.sum_univ_four,
        eB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK22, hK23]; ring
    · change (K *ᵥ eB) 3 = ((1 - b) • eB) 3
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, K, b, Fin.sum_univ_four,
        eB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hK32, hK33]; ring
  have hℓKeA : (K *ᵥ eL) ⬝ᵥ eA = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isSymm, hKeA,
      smul_dotProduct, smul_eq_mul]
    have h0 : eA ⬝ᵥ eL = 0 := by
      simpa using theo1_basis_orthonormal 1 2
    rw [h0, mul_zero]
  have hℓKeB : (K *ᵥ eL) ⬝ᵥ eB = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isSymm, hKeB,
      smul_dotProduct, smul_eq_mul]
    have h0 : eB ⬝ᵥ eL = 0 := by
      simpa using theo1_basis_orthonormal 0 2
    rw [h0, mul_zero]
  have hHKeL : centeringMatrix 4 *ᵥ (K *ᵥ eL) = dL • eL := by
    have h1 := theo1_basis_expand (centeringMatrix 4 *ᵥ (K *ᵥ eL))
    have hc0 : e0 ⬝ᵥ (centeringMatrix 4 *ᵥ (K *ᵥ eL)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose, hHe0,
        zero_dotProduct]
    have hcA : eA ⬝ᵥ (centeringMatrix 4 *ᵥ (K *ᵥ eL)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose, hHeA,
        dotProduct_comm, hℓKeA]
    have hcB : eB ⬝ᵥ (centeringMatrix 4 *ᵥ (K *ᵥ eL)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose, hHeB,
        dotProduct_comm, hℓKeB]
    have hcL : eL ⬝ᵥ (centeringMatrix 4 *ᵥ (K *ᵥ eL)) = dL := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose, hHeL]
    rw [hc0, hcA, hcB, hcL] at h1
    simpa using h1
  have hdL_nn : 0 ≤ dL := by
    have hpsd := gaussianKernelMatrix_posSemidef_of_ne_zero one_ne_zero (theo1X D)
    simpa [dL, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 eL
  have hden_ne : γ + dL ≠ 0 := by linarith
  have hop_smul : ∀ (c : ℝ) (v : Fin 4 → ℝ), MulOpposite.op c • v = c • v := fun c v ↦ by
    ext i; simp [mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [hℓ, rTcaOperator_eq_smul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHeB, schurTcaKernel_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hℓKeB, hop_smul, zero_smul, smul_zero, sub_zero, hKeB,
      Matrix.mulVec_smul, hHeB, smul_smul, div_eq_inv_mul]
  · dsimp only [A]
    rw [hℓ, rTcaOperator_eq_smul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHeA, schurTcaKernel_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hℓKeA, hop_smul, zero_smul, smul_zero, sub_zero, hKeA,
      Matrix.mulVec_smul, hHeA, smul_smul, div_eq_inv_mul]
  · dsimp only [A]
    rw [hℓ, rTcaOperator_eq_smul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHeL, schurTcaKernel_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, show (K *ᵥ eL) ⬝ᵥ eL = dL from dotProduct_comm _ _, hop_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hHKeL, smul_smul, smul_smul,
      ← sub_smul, smul_smul]
    congr 1
    dsimp only [dL] at hden_ne ⊢
    field_simp [hγ.ne', hden_ne]
    ring
  · dsimp only [A]
    rw [rTcaOperator_eq_smul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHe0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, zero_smul]

/-- For a `4 × 4` Hermitian matrix with an explicit orthonormal eigenbasis and descending
eigenvalues `μ 0 ≥ μ 1 ≥ μ 2 ≥ μ 3`, the top two ordered eigenvalues equal `μ 0` and `μ 1`. -/
theorem hermitianEigVal_top_two_of_eigenbasis {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsHermitian) (v : Fin 4 → Fin 4 → ℝ) (μ : Fin 4 → ℝ)
    (horth : ∀ i j : Fin 4, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hparseval : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = ∑ i : Fin 4, (v i ⬝ᵥ x) ^ 2)
    (hexpand : ∀ x : Fin 4 → ℝ, x = ∑ i : Fin 4, (v i ⬝ᵥ x) • v i)
    (heig : ∀ i : Fin 4, A *ᵥ v i = μ i • v i)
    (hdesc : ∀ i j : Fin 4, i ≤ j → μ j ≤ μ i) :
    Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ = μ 0 ∧
      Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ = μ 1 := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hbas_eig : ∀ i : Fin 4, A *ᵥ (bas i).ofLp =
      Matrix.OrderedSVD.hermitianEigVal hA i • (bas i).ofLp := fun i ↦ by
    have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) i
    rw [Matrix.OrderedSVD.hermitianEigVal_def]
    exact congrArg WithLp.ofLp h
  have hbas_orth : ∀ i j : Fin 4, (bas i).ofLp ⬝ᵥ (bas j).ofLp = if i = j then 1 else 0 :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h := EuclideanSpace.norm_sq_eq (bas i)
        rw [bas.norm_eq_one i, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      · simp only [hij, ↓reduceIte]
        have h : ⟪bas i, bas j⟫_ℝ = 0 := bas.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
  have hquad_v : ∀ x : Fin 4 → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin 4, μ i * (v i ⬝ᵥ x) ^ 2 := fun x ↦ by
    conv_lhs => rw [hexpand x]
    rw [Matrix.mulVec_sum, dotProduct_comm, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_comm, dotProduct_sum, Finset.sum_eq_single i]
    · rw [Matrix.mulVec_smul, heig i, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        horth i i, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp only [↓reduceIte]; ring
    · intro j _ hji
      simp only [Matrix.mulVec_smul, heig j, smul_dotProduct, dotProduct_smul, horth i j,
        hji.symm, ↓reduceIte, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hquad_bas : ∀ x : Fin 4 → ℝ,
      x ⬝ᵥ (A *ᵥ x) =
        ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hA i * ((bas i).ofLp ⬝ᵥ x) ^ 2 := fun x ↦ by
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 x
    have hy : y = ∑ i : Fin 4, (bas.repr y i) • bas i := (bas.sum_repr y).symm
    have hcoeff : ∀ i : Fin 4, bas.repr y i = (bas i).ofLp ⬝ᵥ x := fun i ↦ by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, y, mul_comm]
    have hAx : Matrix.toEuclideanLin A y =
        ∑ i : Fin 4, (bas.repr y i * Matrix.OrderedSVD.hermitianEigVal hA i) • bas i := by
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)),
        Matrix.OrderedSVD.hermitianEigVal_def, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]; rfl
    have hinn : x ⬝ᵥ (A *ᵥ x) = ⟪y, Matrix.toEuclideanLin A y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.toLpLin_apply, y, mul_comm]
    rw [hinn, hAx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply, hcoeff i]
    ring
  have hbas_parseval : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = ∑ i : Fin 4, ((bas i).ofLp ⬝ᵥ x) ^ 2 := fun x ↦ by
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 x
    have h1 : ∑ i : Fin 4, (bas.repr y i) ^ 2 = ‖y‖ ^ 2 := by
      rw [← bas.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hcoeff : ∀ i : Fin 4, bas.repr y i = (bas i).ofLp ⬝ᵥ x := fun i ↦ by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, y, mul_comm]
    simp_rw [← hcoeff, h1, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, y, Real.norm_eq_abs, sq]
  have hlam0_ge : μ 0 ≤ Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ := by
    have h1 := hquad_bas (v 0)
    simp only [heig 0, dotProduct_smul, horth 0 0, ↓reduceIte, smul_eq_mul, mul_one] at h1
    have h2 : ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hA i * ((bas i).ofLp ⬝ᵥ v 0) ^ 2 ≤
        Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ *
          ∑ i : Fin 4, ((bas i).ofLp ⬝ᵥ v 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Matrix.OrderedSVD.hermitianEigVal_antitone hA (Fin.zero_le i)) (sq_nonneg _)
    simp only [← hbas_parseval (v 0), horth 0 0, ↓reduceIte, mul_one] at h2
    linarith
  have hlam0_le : Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ ≤ μ 0 := by
    have h1 := hquad_v (bas ⟨0, by omega⟩).ofLp
    simp only [hbas_eig ⟨0, by omega⟩, dotProduct_smul, hbas_orth ⟨0, by omega⟩ ⟨0, by omega⟩,
      ↓reduceIte, smul_eq_mul, mul_one] at h1
    have h2 : ∑ i : Fin 4, μ i * (v i ⬝ᵥ (bas ⟨0, by omega⟩).ofLp) ^ 2 ≤
        μ 0 * ∑ i : Fin 4, (v i ⬝ᵥ (bas ⟨0, by omega⟩).ofLp) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hdesc 0 i (Fin.zero_le i)) (sq_nonneg _)
    simp only [← hparseval _, hbas_orth ⟨0, by omega⟩ ⟨0, by omega⟩, ↓reduceIte, mul_one] at h2
    linarith
  have hunit_orth : ∀ (w0 w1 z : Fin 4 → ℝ),
      w0 ⬝ᵥ w0 = 1 → w1 ⬝ᵥ w1 = 1 → w0 ⬝ᵥ w1 = 0 →
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ z ⬝ᵥ (α • w0 + β • w1) = 0 := fun w0 w1 z _ _ _ ↦ by
    let c0 := z ⬝ᵥ w1
    let c1 := -(z ⬝ᵥ w0)
    by_cases h0 : c0 = 0 ∧ c1 = 0
    · refine ⟨1, 0, by norm_num, ?_⟩
      simp only [one_smul, zero_smul, add_zero]; dsimp only [c1] at h0; linarith
    · have hpos : 0 < c0 ^ 2 + c1 ^ 2 := by
        by_cases hc0 : c0 = 0
        · linarith [sq_pos_of_ne_zero (show c1 ≠ 0 from fun h ↦ h0 ⟨hc0, h⟩), sq_nonneg c0]
        · linarith [sq_pos_of_ne_zero hc0, sq_nonneg c1]
      let r := Real.sqrt (c0 ^ 2 + c1 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      refine ⟨c0 / r, c1 / r, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [c0, c1]; field_simp [hr.ne']; ring
  have hlam1_ge : μ 1 ≤ Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ := by
    obtain ⟨α, β, hαβ, horth0⟩ := hunit_orth (v 0) (v 1) (bas ⟨0, by omega⟩).ofLp
      (by simpa using horth 0 0) (by simpa using horth 1 1) (by simpa using horth 0 1)
    let x := α • v 0 + β • v 1
    have hx_norm : x ⬝ᵥ x = 1 := by
      dsimp only [x]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        horth 0 0, horth 1 1, horth 0 1, horth 1 0, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
      linarith
    have hlb : μ 1 ≤ x ⬝ᵥ (A *ᵥ x) := by
      have hq : x ⬝ᵥ (A *ᵥ x) = α ^ 2 * μ 0 + β ^ 2 * μ 1 := by
        dsimp only [x]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, heig 0, heig 1,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          horth 0 0, horth 1 1, horth 0 1, horth 1 0, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
        ring
      rw [hq]
      have h10 := hdesc 0 1 (by decide)
      have hmul : α ^ 2 * μ 1 ≤ α ^ 2 * μ 0 := mul_le_mul_of_nonneg_left h10 (sq_nonneg α)
      have hsum : μ 1 = α ^ 2 * μ 1 + β ^ 2 * μ 1 := by
        rw [← add_mul, hαβ, one_mul]
      linarith
    have hub : x ⬝ᵥ (A *ᵥ x) ≤ Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ := by
      rw [hquad_bas x]
      have hterm : ∀ i : Fin 4,
          Matrix.OrderedSVD.hermitianEigVal hA i * ((bas i).ofLp ⬝ᵥ x) ^ 2 ≤
            Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ * ((bas i).ofLp ⬝ᵥ x) ^ 2 :=
        fun i ↦ by
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi; rw [horth0]; simp
          · have hge1 : (⟨1, by omega⟩ : Fin 4) ≤ i := by
              rw [Fin.le_iff_val_le_val]
              have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
              change 1 ≤ (i : ℕ); omega
            exact mul_le_mul_of_nonneg_right
              (Matrix.OrderedSVD.hermitianEigVal_antitone hA hge1) (sq_nonneg _)
      calc
        ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hA i * ((bas i).ofLp ⬝ᵥ x) ^ 2
            ≤ ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ *
                ((bas i).ofLp ⬝ᵥ x) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ * (x ⬝ᵥ x) := by
              rw [← Finset.mul_sum, ← hbas_parseval x]
        _ = Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ := by rw [hx_norm, mul_one]
    linarith
  have hlam1_le : Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ ≤ μ 1 := by
    obtain ⟨α, β, hαβ, horth0⟩ := hunit_orth (bas ⟨0, by omega⟩).ofLp (bas ⟨1, by omega⟩).ofLp
      (v 0) (by simpa using hbas_orth ⟨0, by omega⟩ ⟨0, by omega⟩)
      (by simpa using hbas_orth ⟨1, by omega⟩ ⟨1, by omega⟩)
      (by simpa using hbas_orth ⟨0, by omega⟩ ⟨1, by omega⟩)
    let x := α • (bas ⟨0, by omega⟩).ofLp + β • (bas ⟨1, by omega⟩).ofLp
    have hx_norm : x ⬝ᵥ x = 1 := by
      dsimp only [x]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hbas_orth ⟨0, by omega⟩ ⟨0, by omega⟩, hbas_orth ⟨1, by omega⟩ ⟨1, by omega⟩,
        hbas_orth ⟨0, by omega⟩ ⟨1, by omega⟩, hbas_orth ⟨1, by omega⟩ ⟨0, by omega⟩,
        ↓reduceIte, Fin.mk.injEq, zero_ne_one, one_ne_zero, smul_eq_mul]
      linarith
    have hlb : Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) := by
      have hq : x ⬝ᵥ (A *ᵥ x) =
          α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ +
          β ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ := by
        dsimp only [x]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hbas_eig ⟨0, by omega⟩,
          hbas_eig ⟨1, by omega⟩, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          hbas_orth ⟨0, by omega⟩ ⟨0, by omega⟩, hbas_orth ⟨1, by omega⟩ ⟨1, by omega⟩,
          hbas_orth ⟨0, by omega⟩ ⟨1, by omega⟩, hbas_orth ⟨1, by omega⟩ ⟨0, by omega⟩,
          ↓reduceIte, Fin.mk.injEq, zero_ne_one, one_ne_zero, smul_eq_mul]
        ring
      rw [hq]
      have hanti := Matrix.OrderedSVD.hermitianEigVal_antitone hA
        (show (⟨0, by omega⟩ : Fin 4) ≤ ⟨1, by omega⟩ by decide)
      have hmul : α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ ≤
          α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ :=
        mul_le_mul_of_nonneg_left hanti (sq_nonneg α)
      have hsum : Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ =
          α ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ +
            β ^ 2 * Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ := by
        rw [← add_mul, hαβ, one_mul]
      linarith
    have hub : x ⬝ᵥ (A *ᵥ x) ≤ μ 1 := by
      rw [hquad_v x]
      have hterm : ∀ i : Fin 4, μ i * (v i ⬝ᵥ x) ^ 2 ≤ μ 1 * (v i ⬝ᵥ x) ^ 2 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; rw [horth0]; simp
        · have hge1 : (1 : Fin 4) ≤ i := by
            rw [Fin.le_iff_val_le_val]
            have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
            change 1 ≤ (i : ℕ); omega
          exact mul_le_mul_of_nonneg_right (hdesc 1 i hge1) (sq_nonneg _)
      calc
        ∑ i : Fin 4, μ i * (v i ⬝ᵥ x) ^ 2 ≤ ∑ i : Fin 4, μ 1 * (v i ⬝ᵥ x) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = μ 1 * (x ⬝ᵥ x) := by rw [← Finset.mul_sum, ← hparseval x]
        _ = μ 1 := by rw [hx_norm, mul_one]
    linarith
  exact ⟨le_antisymm hlam0_le hlam0_ge, le_antisymm hlam1_le hlam1_ge⟩

/-- Entrywise continuity implies continuity in the `ℓ²` operator norm on
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_matrix_of_entries_l2 {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i j : Fin n, Continuous fun x ↦ f x i j) :
    Continuous f := by
  have heq : f = fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (f x i j) • Matrix.single i j (1 : ℝ) := by
    ext x a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia; simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [heq]
  have hterm : ∀ i j : Fin n, Continuous fun x ↦ (f x i j) • Matrix.single i j (1 : ℝ) :=
    fun i j ↦ (hf i j).smul continuous_const
  fun_prop

/-- For `0 < γ ≤ 1 / 100`, IVT selects `D ∈ (1, 2]` with `D - 1 ≤ 2 e⁸ γ` and exact normalized
spectral gap `(λ₀(A_R) - λ₁(A_R)) / ‖K‖₂ = 1`. -/
theorem theo1_exists_D_gap_one {γ : ℝ} (hγ0 : 0 < γ) (hγ_le : γ ≤ 1 / 100) :
    ∃ D : ℝ, 1 < D ∧ D ≤ 2 ∧ D - 1 ≤ 2 * Real.exp 8 * γ ∧
      (Matrix.OrderedSVD.hermitianEigVal
          (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 (theo1X D)) theo1ℓ γ)
          ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal
          (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 (theo1X D)) theo1ℓ γ)
          ⟨1, by omega⟩) / ‖gaussianKernelMatrix 1 (theo1X D)‖ = 1 := by
  let f : ℝ → ℝ := fun D ↦
    (Real.exp (-2) - Real.exp (-2 * D ^ 2)) / (γ * ‖gaussianKernelMatrix 1 (theo1X D)‖)
  have hK_cont : Continuous (fun D : ℝ ↦ gaussianKernelMatrix 1 (theo1X D)) := by
    refine continuous_matrix_of_entries_l2 fun i j ↦ ?_
    simp_rw [gaussianKernelMatrix_apply, theo1X, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        fun_prop
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Continuous.div (by fun_prop) (continuous_const.mul hK_cont.norm) fun D ↦ ?_
    exact mul_ne_zero hγ0.ne' (norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X D)).ne'
  have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
  have hf2 : 1 ≤ f 2 := by
    dsimp only [f]
    have hK_le4 : ‖gaussianKernelMatrix 1 (theo1X 2)‖ ≤ 4 :=
      (one_le_div (norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X 2))).mp
        (by simpa [intrinsicDim_gaussianKernelMatrix] using
          one_le_intrinsicDim_gaussianKernelMatrix (by omega) 1 (theo1X 2))
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)]
    have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have ha_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
      have h1 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) h1
    have hb_lt : Real.exp (-8) < 1 / 256 := by
      have h1 : (256 : ℝ) < Real.exp 8 := by
        have h2 : (4 : ℝ) < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
        have h4 : (16 : ℝ) < Real.exp 4 := by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
        rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 4]
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h1
    have hKpos := norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X 2)
    rw [one_le_div (mul_pos hγ0 hKpos)]
    have harg : -2 * (2 : ℝ) ^ 2 = -8 := by norm_num
    rw [harg]
    nlinarith
  obtain ⟨D, hD_mem, hfD⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn
      ⟨by rw [hf1]; norm_num, hf2⟩
  have hD_gt1 : 1 < D := by
    rcases lt_or_eq_of_le hD_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, hf1] at hfD; norm_num at hfD
  have hD_le2 : D ≤ 2 := hD_mem.2
  have hK_le4 : ‖gaussianKernelMatrix 1 (theo1X D)‖ ≤ 4 :=
    (one_le_div (norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X D))).mp
      (by simpa [intrinsicDim_gaussianKernelMatrix] using
        one_le_intrinsicDim_gaussianKernelMatrix (by omega) 1 (theo1X D))
  have hKpos := norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X D)
  have hexp_diff : Real.exp (-2) - Real.exp (-2 * D ^ 2) =
      γ * ‖gaussianKernelMatrix 1 (theo1X D)‖ := by
    dsimp only [f] at hfD
    exact (div_eq_one_iff_eq (mul_pos hγ0 hKpos).ne').mp hfD
  have hD_sub : D - 1 ≤ 2 * Real.exp 8 * γ := by
    have h2D2_gt : 2 < 2 * D ^ 2 := by nlinarith
    have h2D2_le8 : 2 * D ^ 2 ≤ 8 := by nlinarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ Real.exp (-t)) h2D2_gt
      (Continuous.continuousOn (by fun_prop))
      (fun x _ ↦ DifferentiableAt.differentiableWithinAt (by fun_prop))
    have hderiv_c : deriv (fun t : ℝ ↦ Real.exp (-t)) c = -Real.exp (-c) := by
      simpa using ((hasDerivAt_id c).neg.exp).deriv
    rw [hderiv_c, eq_div_iff (by linarith), show -(2 * D ^ 2) = -2 * D ^ 2 by ring] at hc_eq
    have hc_le8 : c ≤ 8 := le_trans hc_mem.2.le h2D2_le8
    have hexp_c : Real.exp (-8) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
    have hmul_lb : Real.exp (-8) * (2 * D ^ 2 - 2) ≤ Real.exp (-2) - Real.exp (-2 * D ^ 2) := by
      have : Real.exp (-2) - Real.exp (-2 * D ^ 2) = Real.exp (-c) * (2 * D ^ 2 - 2) := by linarith
      rw [this]
      exact mul_le_mul_of_nonneg_right hexp_c (by linarith)
    have hD2 : 2 * (D - 1) ≤ 2 * D ^ 2 - 2 := by nlinarith
    have h1 : Real.exp (-8) * (2 * (D - 1)) ≤ 4 * γ := by
      have h2 := mul_le_mul_of_nonneg_left hD2 (Real.exp_pos (-8)).le
      nlinarith
    have hmul8 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 8).le
    have hcancel : Real.exp 8 * (Real.exp (-8) * (2 * (D - 1))) = 2 * (D - 1) := by
      rw [← mul_assoc, ← Real.exp_add, show (8 : ℝ) + -8 = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hAR_eigs :
      Matrix.OrderedSVD.hermitianEigVal
        (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 (theo1X D)) theo1ℓ γ)
        ⟨0, by omega⟩ = (1 - Real.exp (-2 * D ^ 2)) / γ ∧
      Matrix.OrderedSVD.hermitianEigVal
        (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 (theo1X D)) theo1ℓ γ)
        ⟨1, by omega⟩ = (1 - Real.exp (-2)) / γ := by
    let K := gaussianKernelMatrix 1 (theo1X D)
    let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 (theo1X D)) theo1ℓ γ
    let dL := eL ⬝ᵥ (K *ᵥ eL)
    have hdL_nn : 0 ≤ dL := by
      have hpsd := gaussianKernelMatrix_posSemidef_of_ne_zero one_ne_zero (theo1X D)
      simpa [dL, K, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 eL
    obtain ⟨hB, hA, hL, h0⟩ := theo1_rTca_eigenvecs D γ hγ0
    let v : Fin 4 → Fin 4 → ℝ := ![eB, eA, eL, e0]
    let μ : Fin 4 → ℝ := ![(1 - Real.exp (-2 * D ^ 2)) / γ, (1 - Real.exp (-2)) / γ,
      dL / (γ + dL), 0]
    have ha_lt : Real.exp (-2) < 1 / 4 := by
      have he_gt2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)]
      have h1 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h1
    have hμ01 : μ 1 ≤ μ 0 := by
      simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : Real.exp (-2 * D ^ 2) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith)
      exact div_le_div_of_nonneg_right (by linarith) hγ0.le
    have hμ12 : μ 2 ≤ μ 1 := by
      simp only [μ, Matrix.cons_val_one, Matrix.cons_val]
      have hL_lt1 : dL / (γ + dL) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hA_gt1 : 1 < (1 - Real.exp (-2)) / γ := by rw [one_lt_div hγ0]; linarith
      linarith
    have hμ23 : μ 3 ≤ μ 2 := by
      simp only [μ, Matrix.cons_val]; positivity
    exact hermitianEigVal_top_two_of_eigenbasis hAR v μ theo1_basis_orthonormal
      (fun x ↦ by
        rw [theo1_basis_parseval x, Fin.sum_univ_four]
        simp [v])
      (fun x ↦ by
        rw [Fin.sum_univ_four]
        simpa [v] using theo1_basis_expand x)
      (fun i ↦ by
        fin_cases i
        · exact hB
        · exact hA
        · exact hL
        · exact h0)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
  refine ⟨D, hD_gt1, hD_le2, hD_sub, ?_⟩
  rw [hAR_eigs.1, hAR_eigs.2]
  have hsub : (1 - Real.exp (-2 * D ^ 2)) / γ - (1 - Real.exp (-2)) / γ =
      (Real.exp (-2) - Real.exp (-2 * D ^ 2)) / γ := by ring
  rw [hsub, hexp_diff, div_div, mul_comm γ, div_self (mul_pos hKpos hγ0).ne']

end FourPointSpectrum

/-! ### 2. 90-Degree Frequency Rotation Symmetry and Limit Operator `B_0(ω)` -/

section Rot90AndLimit

/-- 90-degree rotation `(v₀, v₁) ↦ (-v₁, v₀)` in frequency space. -/
@[expose] def rot90Row (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun d ↦ if d = 0 then -(v 1) else v 0

/-- Row-wise 90-degree rotation on `N` frequency rows. -/
@[expose] def rot90 (N : ℕ) (ω : Fin N → Fin 2 → ℝ) : Fin N → Fin 2 → ℝ := fun r ↦ rot90Row (ω r)

/-- First coordinate of `rot90 N ω r` is `-(ω r 1)`. -/
theorem rot90_apply_zero {N : ℕ} (ω : Fin N → Fin 2 → ℝ) (r : Fin N) :
    rot90 N ω r 0 = -(ω r 1) := rfl

/-- Second coordinate of `rot90 N ω r` is `ω r 0`. -/
theorem rot90_apply_one {N : ℕ} (ω : Fin N → Fin 2 → ℝ) (r : Fin N) :
    rot90 N ω r 1 = ω r 0 := rfl

/-- Sample permutation corresponding to `rot90` on `theo1X 1`. -/
@[expose] def rotPerm : Fin 4 → Fin 4 := ![3, 2, 0, 1]

/-- Permutation matrix `rotQ` associated with `rotPerm`. -/
@[expose] def rotQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = rotPerm i then 1 else 0

/-- Action of `rotQ` on a vector in `ℝ^4`. -/
theorem rotQ_mulVec (v : Fin 4 → ℝ) (i : Fin 4) : (rotQ *ᵥ v) i = v (rotPerm i) := by
  simp [Matrix.mulVec, dotProduct, rotQ]

/-- `rotQ * rotQᵀ = 1`. -/
theorem rotQ_mul_transpose : rotQ * rotQᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotQ, rotPerm, Function.swap, Fin.sum_univ_four]

/-- `rotQᵀ * rotQ = 1`. -/
theorem rotQ_transpose_mul : rotQᵀ * rotQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotQ, rotPerm, Function.swap, Fin.sum_univ_four]

/-- Action of `rotQ` on `{eA, eB, eL, e0}`. -/
theorem rotQ_basis :
    rotQ *ᵥ eA = eB ∧ rotQ *ᵥ eB = -eA ∧ rotQ *ᵥ eL = -eL ∧ rotQ *ᵥ e0 = e0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [rotQ_mulVec, rotPerm, e0, eA, eB, eL])

/-- `rotQ` commutes with the centering matrix `H₄`. -/
theorem rotQ_centering : rotQ * centeringMatrix 4 * rotQᵀ = centeringMatrix 4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotQ, rotPerm, Function.swap, centeringMatrix_apply, Fin.sum_univ_four]

/-- Any vector orthogonal to `e0` and `eL` is orthogonal to its `rotQ`-image. -/
theorem rotQ_orth_of_span {u : Fin 4 → ℝ} (hu0 : e0 ⬝ᵥ u = 0) (huL : eL ⬝ᵥ u = 0) :
    (rotQ *ᵥ u) ⬝ᵥ u = 0 := by
  have hexp := theo1_basis_expand u
  rw [hu0, huL, zero_smul, zero_smul, add_zero, add_zero] at hexp
  conv_lhs => rw [hexp]
  have hAA : eA ⬝ᵥ eA = 1 := by simpa using theo1_basis_orthonormal 1 1
  have hBB : eB ⬝ᵥ eB = 1 := by simpa using theo1_basis_orthonormal 0 0
  have hAB : eA ⬝ᵥ eB = 0 := by simpa using theo1_basis_orthonormal 1 0
  have hBA : eB ⬝ᵥ eA = 0 := by simpa using theo1_basis_orthonormal 0 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, rotQ_basis.1, rotQ_basis.2.1,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct,
    smul_eq_mul, hAA, hBB, hAB, hBA]
  ring

/-- Atom-level equivariance of `rffAtomMatrix` on `theo1X 1` under `rot90Row`. -/
theorem rffAtomMatrix_rot90Row (v : Fin 2 → ℝ) :
    rffAtomMatrix (rot90Row v) (theo1X 1) = rotQ * rffAtomMatrix v (theo1X 1) * rotQᵀ := by
  ext i j
  have hmul : (rotQ * rffAtomMatrix v (theo1X 1) * rotQᵀ) i j =
      rffAtomMatrix v (theo1X 1) (rotPerm i) (rotPerm j) := by
    simp [Matrix.mul_apply, rotQ]
  rw [hmul, rffAtomMatrix_apply, rffAtomMatrix_apply]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, rot90Row, rotPerm, theo1X] <;> ring

/-- Gram-level equivariance of `rffGramMatrix` on `theo1X 1` under `rot90`. -/
theorem rffGramMatrix_rot90 {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    rffGramMatrix (Matrix.of (rot90 N ω)) (theo1X 1) =
      rotQ * rffGramMatrix (Matrix.of ω) (theo1X 1) * rotQᵀ := by
  rw [rffGramMatrix_eq_avg_atoms, rffGramMatrix_eq_avg_atoms, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change rffAtomMatrix (rot90Row (ω r)) (theo1X 1) =
    rotQ * rffAtomMatrix (ω r) (theo1X 1) * rotQᵀ
  exact rffAtomMatrix_rot90Row (ω r)

/-- `rot90 N` preserves the i.i.d. standard Gaussian row product measure. -/
theorem measurePreserving_rot90 (N : ℕ) :
    let μN := Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1
    MeasurePreserving (rot90 N) μN μN := by
  dsimp only
  have hrow_eq : rffRowMeasure 2 1 = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    rw [rffRowMeasure_eq_pi]; simp
  have hrow_mp : MeasurePreserving rot90Row (rffRowMeasure 2 1) (rffRowMeasure 2 1) := by
    rw [hrow_eq]
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
    have he := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
    have hswap : MeasurePreserving Prod.swap
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      Measure.measurePreserving_swap
    have hneg : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)⟩
    have hmap : MeasurePreserving (Prod.map (fun x : ℝ ↦ -x) id)
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      hneg.prod (MeasurePreserving.id _)
    have hcomp := (he.symm.comp hmap).comp (hswap.comp he)
    have hfun : ((⇑e.symm ∘ Prod.map (fun x : ℝ ↦ -x) id) ∘ Prod.swap ∘ ⇑e) = rot90Row := by
      ext v d
      fin_cases d <;> simp [e, rot90Row]
    rwa [hfun] at hcomp
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hrow_mp

/-- Label quadratic form `d(ω) = eLᵀ K̂₁(ω) eL` for `D = 1`. -/
@[expose] def limitDenom {N : ℕ} (ω : Fin N → Fin 2 → ℝ) : ℝ :=
  eL ⬝ᵥ (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ eL)

/-- Numerator polynomial controlling the spectral gap of the `γ → 0` limit operator `limitOp`. -/
@[expose] def limitGapPoly {N : ℕ} (ω : Fin N → Fin 2 → ℝ) : ℝ :=
  let K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  limitDenom ω * (eA ⬝ᵥ (K1 *ᵥ eA) - eB ⬝ᵥ (K1 *ᵥ eB)) -
    ((eA ⬝ᵥ (K1 *ᵥ eL)) ^ 2 - (eB ⬝ᵥ (K1 *ᵥ eL)) ^ 2)

/-- Limit operator `B₀(ω) = H (K̂₁(ω) - d(ω)⁻¹ (K̂₁(ω) eL)(K̂₁(ω) eL)ᵀ) H`. -/
@[expose] def limitOp {N : ℕ} (ω : Fin N → Fin 2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  centeringMatrix 4 *
    (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) *
    centeringMatrix 4

/-- `limitDenom ω ≥ 0` because the RFF Gram matrix is positive semidefinite. -/
theorem limitDenom_nonneg {N : ℕ} (ω : Fin N → Fin 2 → ℝ) : 0 ≤ limitDenom ω := by
  simpa [limitDenom, star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (rffGramMatrix_posSemidef (Matrix.of ω) (theo1X 1))).2 eL

/-- Difference between a quadratic form on `eL` and `limitDenom ω`. -/
theorem limitDenom_sub_quad {N : ℕ} (ω : Fin N → Fin 2 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    eL ⬝ᵥ (M *ᵥ eL) - limitDenom ω =
      eL ⬝ᵥ ((M - rffGramMatrix (Matrix.of ω) (theo1X 1)) *ᵥ eL) := by
  dsimp only [limitDenom]; rw [Matrix.sub_mulVec, dotProduct_sub]

/-- Centered difference between `schurTcaKernel M eL γ` and `limitOp ω`. -/
theorem centeringMatrix_schur_sub_limitOp {N : ℕ} (ω : Fin N → Fin 2 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ) :
    let K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
    centeringMatrix 4 * schurTcaKernel M eL γ * centeringMatrix 4 - limitOp ω =
      centeringMatrix 4 * (schurTcaKernel M eL γ -
        (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))) *
        centeringMatrix 4 := by
  unfold limitOp; rw [← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Continuity of `limitDenom` in the frequency array `ω`. -/
theorem continuous_limitDenom (N : ℕ) : Continuous (limitDenom (N := N)) := by
  have hK : ∀ a b : Fin 4,
      Continuous (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X 1) a b) :=
    fun a b ↦ by
      have heq : (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X 1) a b) =
          fun ω ↦ (N : ℝ)⁻¹ * ∑ r : Fin N,
            Real.cos (∑ c : Fin 2, ω r c * (theo1X 1 c a - theo1X 1 c b)) := by
        ext ω; rw [rffGramMatrix_eq_avg_atoms]
        simp [Matrix.smul_apply, Matrix.sum_apply, rffAtomMatrix_apply]
      rw [heq]; fun_prop
  have heq : limitDenom (N := N) = fun ω ↦ ∑ i : Fin 4, eL i *
      ∑ j : Fin 4, rffGramMatrix (Matrix.of ω) (theo1X 1) i j * eL j := by
    ext ω; simp only [limitDenom, dotProduct, Matrix.mulVec]
  rw [heq]; fun_prop

/-- Continuity of `limitGapPoly` in the frequency array `ω`. -/
theorem continuous_limitGapPoly (N : ℕ) : Continuous (limitGapPoly (N := N)) := by
  have hK : ∀ a b : Fin 4,
      Continuous (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X 1) a b) :=
    fun a b ↦ by
      have heq : (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X 1) a b) =
          fun ω ↦ (N : ℝ)⁻¹ * ∑ r : Fin N,
            Real.cos (∑ c : Fin 2, ω r c * (theo1X 1 c a - theo1X 1 c b)) := by
        ext ω; rw [rffGramMatrix_eq_avg_atoms]
        simp [Matrix.smul_apply, Matrix.sum_apply, rffAtomMatrix_apply]
      rw [heq]; fun_prop
  have hq : ∀ x y : Fin 4 → ℝ, Continuous (fun ω : Fin N → Fin 2 → ℝ ↦
      x ⬝ᵥ (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ y)) := fun x y ↦ by
    have heq : (fun ω : Fin N → Fin 2 → ℝ ↦ x ⬝ᵥ (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ y)) =
        fun ω ↦ ∑ i : Fin 4, x i *
          ∑ j : Fin 4, rffGramMatrix (Matrix.of ω) (theo1X 1) i j * y j := by
      ext ω; simp only [dotProduct, Matrix.mulVec]
    rw [heq]; fun_prop
  unfold limitGapPoly
  exact ((continuous_limitDenom N).mul ((hq eA eA).sub (hq eB eB))).sub
    (((hq eA eL).pow 2).sub ((hq eB eL).pow 2))

/-- Polynomial expansion of `limitDenom ω * limitGapPoly ω` in terms of RFF quadratic forms. -/
theorem limitDenom_mul_limitGapPoly_eq {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    let K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
    limitDenom ω * limitGapPoly ω =
      (eL ⬝ᵥ (K1 *ᵥ eL)) *
        ((eL ⬝ᵥ (K1 *ᵥ eL)) * (eA ⬝ᵥ (K1 *ᵥ eA) - eB ⬝ᵥ (K1 *ᵥ eB)) -
          ((eA ⬝ᵥ (K1 *ᵥ eL)) ^ 2 - (eB ⬝ᵥ (K1 *ᵥ eL)) ^ 2)) := rfl

/-- Evaluation of `limitDenom` and `limitGapPoly` at the constant `(1, 0)` frequency array. -/
theorem limitDenom_and_gapPoly_const_e0 {N : ℕ} (hN : 1 ≤ N) :
    let ωstar : Fin N → Fin 2 → ℝ := fun _ d ↦ if d = 0 then 1 else 0
    limitDenom ωstar = (Real.cos 1 - 1) ^ 2 ∧
      limitGapPoly ωstar = (Real.cos 1 - 1) ^ 2 * (2 * Real.sin 1 ^ 2) := by
  let ωstar : Fin N → Fin 2 → ℝ := fun _ d ↦ if d = 0 then 1 else 0
  have hK_star : rffGramMatrix (Matrix.of ωstar) (theo1X 1) =
      rffAtomMatrix (fun d ↦ if d = 0 then (1 : ℝ) else 0) (theo1X 1) := by
    rw [rffGramMatrix_eq_avg_atoms]
    have hrow : ∀ r : Fin N, Matrix.of ωstar r = fun d ↦ if d = 0 then (1 : ℝ) else 0 :=
      fun _ ↦ rfl
    simp_rw [hrow]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hq_atom : ∀ x y : Fin 4 → ℝ,
      x ⬝ᵥ (rffAtomMatrix (fun d ↦ if d = 0 then (1 : ℝ) else 0) (theo1X 1) *ᵥ y) =
        ((fun i ↦ Real.cos (theo1X 1 0 i)) ⬝ᵥ x) *
          ((fun i ↦ Real.cos (theo1X 1 0 i)) ⬝ᵥ y) +
        ((fun i ↦ Real.sin (theo1X 1 0 i)) ⬝ᵥ x) *
          ((fun i ↦ Real.sin (theo1X 1 0 i)) ⬝ᵥ y) := fun x y ↦ by
    rw [rffAtomMatrix_eq_vecMulVec_add, Matrix.add_mulVec, dotProduct_add,
      Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      op_smul_eq_mul, op_smul_eq_mul]
    have hc : (fun i : Fin 4 ↦ Real.cos (∑ d : Fin 2, (if d = 0 then (1 : ℝ) else 0) *
        theo1X 1 d i)) = fun i ↦ Real.cos (theo1X 1 0 i) := by ext i; simp
    have hs : (fun i : Fin 4 ↦ Real.sin (∑ d : Fin 2, (if d = 0 then (1 : ℝ) else 0) *
        theo1X 1 d i)) = fun i ↦ Real.sin (theo1X 1 0 i) := by ext i; simp
    rw [hc, hs, dotProduct_comm x, dotProduct_comm x]
  obtain ⟨hcL, hsL, hcA, hsA, hcB, hsB⟩ := trig_theo1X_row0_dots 1
  have hd_val : limitDenom ωstar = (Real.cos 1 - 1) ^ 2 := by
    unfold limitDenom; rw [hK_star, hq_atom, hcL, hsL]; ring
  refine ⟨hd_val, ?_⟩
  unfold limitGapPoly; dsimp only
  rw [hd_val, hK_star, hq_atom eA eA, hq_atom eB eB, hq_atom eA eL, hq_atom eB eL,
    hcA, hsA, hcB, hsB, hcL, hsL]
  have hsq : (-Real.sqrt 2 * Real.sin 1) * (-Real.sqrt 2 * Real.sin 1) =
      2 * Real.sin 1 ^ 2 := by
    calc
      (-Real.sqrt 2 * Real.sin 1) * (-Real.sqrt 2 * Real.sin 1)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sin 1 ^ 2 := by ring
      _ = 2 * Real.sin 1 ^ 2 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]; ring

/-- `limitDenom` is invariant under `rot90`. -/
theorem limitDenom_rot90 {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    limitDenom (rot90 N ω) = limitDenom ω := by
  unfold limitDenom
  rw [rffGramMatrix_rot90, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hQt : rotQᵀ *ᵥ eL = -eL := by
    have h1 := congrArg (rotQᵀ *ᵥ ·) rotQ_basis.2.2.1
    rw [Matrix.mulVec_mulVec, rotQ_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1
    simpa using h2.symm
  rw [hQt, dotProduct_comm, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  exact dotProduct_comm _ _

/-- `limitGapPoly` flips sign under `rot90`. -/
theorem limitGapPoly_rot90 {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    limitGapPoly (rot90 N ω) = -limitGapPoly ω := by
  unfold limitGapPoly; dsimp only
  rw [limitDenom_rot90, rffGramMatrix_rot90]
  have hQt_L : rotQᵀ *ᵥ eL = -eL := by
    have h1 := congrArg (rotQᵀ *ᵥ ·) rotQ_basis.2.2.1
    rw [Matrix.mulVec_mulVec, rotQ_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1; simpa using h2.symm
  have hQt_A : rotQᵀ *ᵥ eA = -eB := by
    have h1 := congrArg (rotQᵀ *ᵥ ·) rotQ_basis.2.1
    rw [Matrix.mulVec_mulVec, rotQ_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1; simpa using h2.symm
  have hQt_B : rotQᵀ *ᵥ eB = eA := by
    have h1 := congrArg (rotQᵀ *ᵥ ·) rotQ_basis.1
    rw [Matrix.mulVec_mulVec, rotQ_transpose_mul, Matrix.one_mulVec] at h1
    exact h1.symm
  set K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  have hquad : ∀ x y : Fin 4 → ℝ,
      x ⬝ᵥ ((rotQ * K1 * rotQᵀ) *ᵥ y) = (rotQᵀ *ᵥ x) ⬝ᵥ (K1 *ᵥ (rotQᵀ *ᵥ y)) := fun x y ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hquad eA eA, hquad eB eB, hquad eA eL, hquad eB eL, hQt_A, hQt_B, hQt_L]
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, neg_sq]
  ring

/-- `limitOp` is equivariant under `rot90` via conjugation by `rotQ`. -/
theorem limitOp_rot90 {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    limitOp (rot90 N ω) = rotQ * limitOp ω * rotQᵀ := by
  unfold limitOp; dsimp only
  rw [limitDenom_rot90, rffGramMatrix_rot90]
  set K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  have hQt_L : rotQᵀ *ᵥ eL = -eL := by
    have h1 := congrArg (rotQᵀ *ᵥ ·) rotQ_basis.2.2.1
    rw [Matrix.mulVec_mulVec, rotQ_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1; simpa using h2.symm
  have hvec : (rotQ * K1 * rotQᵀ) *ᵥ eL = -(rotQ *ᵥ (K1 *ᵥ eL)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQt_L,
      Matrix.mulVec_neg, Matrix.mulVec_neg]
  have hvv : Matrix.vecMulVec ((rotQ * K1 * rotQᵀ) *ᵥ eL) ((rotQ * K1 * rotQᵀ) *ᵥ eL) =
      rotQ * Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL) * rotQᵀ := by
    rw [hvec]
    let v := K1 *ᵥ eL
    change Matrix.vecMulVec (-(rotQ *ᵥ v)) (-(rotQ *ᵥ v)) = rotQ * Matrix.vecMulVec v v * rotQᵀ
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hinner : rotQ * K1 * rotQᵀ -
      (limitDenom ω)⁻¹ • Matrix.vecMulVec ((rotQ * K1 * rotQᵀ) *ᵥ eL) ((rotQ * K1 * rotQᵀ) *ᵥ eL) =
      rotQ * (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) * rotQᵀ := by
    rw [hvv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hinner]
  have hH1 : centeringMatrix 4 * rotQ = rotQ * centeringMatrix 4 := by
    have h := congrArg (· * rotQ) rotQ_centering
    simpa [Matrix.mul_assoc, rotQ_transpose_mul] using h.symm
  have hH2 : rotQᵀ * centeringMatrix 4 = centeringMatrix 4 * rotQᵀ := by
    have h := congrArg (rotQᵀ * ·) rotQ_centering
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rotQ_transpose_mul, Matrix.one_mul] at h
    exact h.symm
  calc
    centeringMatrix 4 * (rotQ * (K1 - (limitDenom ω)⁻¹ •
        Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) * rotQᵀ) * centeringMatrix 4
        = (centeringMatrix 4 * rotQ) * (K1 - (limitDenom ω)⁻¹ •
            Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) * (rotQᵀ * centeringMatrix 4) := by
          simp only [Matrix.mul_assoc]
    _ = (rotQ * centeringMatrix 4) * (K1 - (limitDenom ω)⁻¹ •
            Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) * (centeringMatrix 4 * rotQᵀ) := by
          rw [hH1, hH2]
    _ = rotQ * (centeringMatrix 4 * (K1 - (limitDenom ω)⁻¹ •
            Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) * centeringMatrix 4) * rotQᵀ := by
          simp only [Matrix.mul_assoc]

/-- `limitOp ω` is Hermitian. -/
theorem limitOp_isHermitian {N : ℕ} (ω : Fin N → Fin 2 → ℝ) :
    (limitOp ω).IsHermitian := by
  unfold limitOp; dsimp only
  have hvvT : (Matrix.vecMulVec (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ eL)
      (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ eL))ᵀ =
      Matrix.vecMulVec (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ eL)
        (rffGramMatrix (Matrix.of ω) (theo1X 1) *ᵥ eL) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, centeringMatrix_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    (rffGramMatrix_isSymm _ _).eq, hvvT, Matrix.mul_assoc]

/-- For any real Hermitian `n × n` matrix and index `i`, the singleton eigenspan equals the span
of the `i`-th basis eigenvector. -/
theorem hermitianEigenSpan_singleton {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    Submodule.span ℝ {hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i} =
      Matrix.OrderedSVD.hermitianEigenSpan hA {i} := by
  dsimp only
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i
  have hb_mem : b ∈ Matrix.OrderedSVD.hermitianEigenSpan hA {i} := by
    rw [Matrix.OrderedSVD.hermitianEigenSpan_def]
    exact (hsym.eigenvectorBasis_mem_eigenvectorSpan_iff
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i).mpr (Set.mem_singleton i)
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [OrthonormalBasis.norm_eq_one]; norm_num)
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb_mem) ?_
  rw [Matrix.OrderedSVD.finrank_hermitianEigenSpan, Set.ncard_singleton,
    finrank_span_singleton hb_ne]

/-- Spectral gap lower bound and `rotQ`-orthogonality of the top eigenvector of `limitOp ω`. -/
theorem limitOp_spectrum_and_orth {N : ℕ} (ω : Fin N → Fin 2 → ℝ)
    (hd : 0 < limitDenom ω) (hP : limitGapPoly ω ≠ 0) :
    let hB0 := limitOp_isHermitian ω
    |limitGapPoly ω| / limitDenom ω ≤
      Matrix.OrderedSVD.hermitianEigVal hB0 ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hB0 ⟨1, by omega⟩ ∧
    ∀ u : Fin 4 → ℝ, u ⬝ᵥ u = 1 →
      WithLp.toLp 2 u ∈ Matrix.OrderedSVD.hermitianEigenSpan hB0 {⟨0, by omega⟩} →
      (rotQ *ᵥ u) ⬝ᵥ u = 0 := by
  dsimp only
  set K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  set d := limitDenom ω
  set B := limitOp ω
  set hBherm := limitOp_isHermitian ω
  have hop_smul : ∀ (c : ℝ) (v : Fin 4 → ℝ), MulOpposite.op c • v = c • v := fun c v ↦ by
    ext i; simp [mul_comm]
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hBherm, fun x ↦ ?_⟩
    simp only [star_trivial]
    let y := centeringMatrix 4 *ᵥ x
    have hxy : x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (K1 *ᵥ y) - d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) ^ 2 := by
      dsimp only [B, limitOp, y]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose,
        dotProduct_comm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        hop_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (K1 *ᵥ eL) (centeringMatrix 4 *ᵥ x),
        dotProduct_comm (K1 *ᵥ (centeringMatrix 4 *ᵥ x)), sq]
    rw [hxy]
    have hK1_psd := rffGramMatrix_posSemidef (Matrix.of ω) (theo1X 1)
    have hquad_nn : ∀ t : ℝ, 0 ≤ (y - t • eL) ⬝ᵥ (K1 *ᵥ (y - t • eL)) := fun t ↦ by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK1_psd).2 (y - t • eL)
    have h0 := hquad_nn (d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)))
    have hsymK : eL ⬝ᵥ (K1 *ᵥ y) = y ⬝ᵥ (K1 *ᵥ eL) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (rffGramMatrix_isSymm _ _).eq, dotProduct_comm]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymK] at h0
    have hd_eq : eL ⬝ᵥ (K1 *ᵥ eL) = d := rfl
    rw [hd_eq] at h0
    have halg : y ⬝ᵥ (K1 *ᵥ y) - d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) * (y ⬝ᵥ (K1 *ᵥ eL)) -
        (d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) * (y ⬝ᵥ (K1 *ᵥ eL)) -
          d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) * (d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) * d)) =
        y ⬝ᵥ (K1 *ᵥ y) - d⁻¹ * (y ⬝ᵥ (K1 *ᵥ eL)) ^ 2 := by
      field_simp [hd.ne']; ring
    linarith
  have hHe0 : centeringMatrix 4 *ᵥ e0 = 0 := by
    ext i; fin_cases i <;>
      simp [centeringMatrix_mulVec_apply, Fin.sum_univ_four, e0] <;> norm_num
  have hHeA : centeringMatrix 4 *ᵥ eA = eA :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eA])
  have hHeB : centeringMatrix 4 *ᵥ eB = eB :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eB])
  have hHeL : centeringMatrix 4 *ᵥ eL = eL :=
    centeringMatrix_mulVec_of_sum_eq_zero (by simp [Fin.sum_univ_four, eL])
  have hBe0 : B *ᵥ e0 = 0 := by
    dsimp only [B, limitOp]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHe0,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hBeL : B *ᵥ eL = 0 := by
    dsimp only [B, limitOp]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHeL,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      show (K1 *ᵥ eL) ⬝ᵥ eL = d from dotProduct_comm _ _, hop_smul, smul_smul,
      inv_mul_cancel₀ hd.ne', one_smul, sub_self, Matrix.mulVec_zero]
  set a11 := eA ⬝ᵥ (B *ᵥ eA)
  set a12 := eA ⬝ᵥ (B *ᵥ eB)
  set a22 := eB ⬝ᵥ (B *ᵥ eB)
  have ha_diff : a11 - a22 = limitGapPoly ω / d := by
    have hq : ∀ v : Fin 4 → ℝ, centeringMatrix 4 *ᵥ v = v →
        v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (K1 *ᵥ v) - d⁻¹ * (v ⬝ᵥ (K1 *ᵥ eL)) ^ 2 := fun v hv ↦ by
      dsimp only [B, limitOp]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose, hv,
        dotProduct_comm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        hop_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (K1 *ᵥ eL) v, dotProduct_comm (K1 *ᵥ v) v, sq]
    dsimp only [a11, a22, limitGapPoly]
    rw [hq eA hHeA, hq eB hHeB]
    field_simp [hd.ne']
    ring
  set disc := Real.sqrt ((a11 - a22) ^ 2 + 4 * a12 ^ 2)
  have hdisc_pos : 0 < disc := by
    dsimp only [disc]
    refine Real.sqrt_pos.mpr ?_
    have hne : a11 - a22 ≠ 0 := by rw [ha_diff]; exact div_ne_zero hP hd.ne'
    linarith [sq_pos_of_ne_zero hne, sq_nonneg a12]
  have hdisc_sq : disc ^ 2 = (a11 - a22) ^ 2 + 4 * a12 ^ 2 := Real.sq_sqrt (by positivity)
  set lamP := (a11 + a22 + disc) / 2
  set lamM := (a11 + a22 - disc) / 2
  obtain ⟨c1, s1, hcs_sq, hM_v1, hM_v2⟩ :
      ∃ c1 s1 : ℝ, c1 ^ 2 + s1 ^ 2 = 1 ∧
        (a11 * c1 + a12 * s1 = lamP * c1 ∧ a12 * c1 + a22 * s1 = lamP * s1) ∧
        (a11 * (-s1) + a12 * c1 = lamM * (-s1) ∧ a12 * (-s1) + a22 * c1 = lamM * c1) := by
    by_cases h12 : a12 = 0
    · by_cases hge : a22 ≤ a11
      · have hd_eq : disc = a11 - a22 := by
          dsimp only [disc]; rw [h12]; simp [Real.sqrt_sq (by linarith : 0 ≤ a11 - a22)]
        refine ⟨1, 0, by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [lamP, lamM] <;>
          rw [hd_eq, h12] <;> ring
      · have hd_eq : disc = a22 - a11 := by
          dsimp only [disc]; rw [h12]
          have : (a11 - a22) ^ 2 = (a22 - a11) ^ 2 := by ring
          rw [this]; simp [Real.sqrt_sq (by linarith : 0 ≤ a22 - a11)]
        refine ⟨0, 1, by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [lamP, lamM] <;>
          rw [hd_eq, h12] <;> ring
    · let r := Real.sqrt (a12 ^ 2 + (lamP - a11) ^ 2)
      have hr2 : r ^ 2 = a12 ^ 2 + (lamP - a11) ^ 2 := Real.sq_sqrt (by positivity)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr
        (by linarith [sq_pos_of_ne_zero h12, sq_nonneg (lamP - a11)])
      have hchar : (lamP - a11) * (lamP - a22) = a12 ^ 2 := by
        have : (lamP - a11) * (lamP - a22) = (disc ^ 2 - (a11 - a22) ^ 2) / 4 := by
          dsimp only [lamP]; ring
        rw [this, hdisc_sq]; ring
      have htr : lamP + lamM = a11 + a22 := by dsimp only [lamP, lamM]; ring
      have hM_eq : lamM = a11 + a22 - lamP := by linarith
      refine ⟨a12 / r, (lamP - a11) / r, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [div_pow, div_pow, ← add_div, hr2, div_self (by positivity)]
      · field_simp [hr_pos.ne']; ring
      · field_simp [hr_pos.ne']; nlinarith [hchar, show a12 * a12 = a12 ^ 2 by ring]
      · rw [hM_eq]; field_simp [hr_pos.ne']; nlinarith [hchar, show a12 * a12 = a12 ^ 2 by ring]
      · rw [hM_eq]; field_simp [hr_pos.ne']; ring
  let wP : Fin 4 → ℝ := c1 • eA + s1 • eB
  let wM : Fin 4 → ℝ := (-s1) • eA + c1 • eB
  have hB_map : ∀ α β : ℝ,
      B *ᵥ (α • eA + β • eB) = (a11 * α + a12 * β) • eA + (a12 * α + a22 * β) • eB :=
    fun α β ↦ by
      have hexp := theo1_basis_expand (B *ᵥ (α • eA + β • eB))
      have hBsym : B.IsSymm := hBherm.isSymm
      have hc0 : e0 ⬝ᵥ (B *ᵥ (α • eA + β • eB)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsym, hBe0, zero_dotProduct]
      have hcL : eL ⬝ᵥ (B *ᵥ (α • eA + β • eB)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsym, hBeL, zero_dotProduct]
      have h21 : eB ⬝ᵥ (B *ᵥ eA) = a12 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsym, dotProduct_comm]
      have hcA : eA ⬝ᵥ (B *ᵥ (α • eA + β • eB)) = a11 * α + a12 * β := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [a11, a12]; ring
      have hcB : eB ⬝ᵥ (B *ᵥ (α • eA + β • eB)) = a12 * α + a22 * β := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h21]
        dsimp only [a22]; ring
      rw [hc0, hcL, hcA, hcB] at hexp
      simpa [add_comm] using hexp
  have hBwP : B *ᵥ wP = lamP • wP := by
    dsimp only [wP]; rw [hB_map, hM_v1.1, hM_v1.2, smul_add, smul_smul, smul_smul]
  have hBwM : B *ᵥ wM = lamM • wM := by
    dsimp only [wM]; rw [hB_map, hM_v2.1, hM_v2.2, smul_add, smul_smul, smul_smul]
  have hAA : eA ⬝ᵥ eA = 1 := by simpa using theo1_basis_orthonormal 1 1
  have hBB : eB ⬝ᵥ eB = 1 := by simpa using theo1_basis_orthonormal 0 0
  have hAB : eA ⬝ᵥ eB = 0 := by simpa using theo1_basis_orthonormal 1 0
  have hBA : eB ⬝ᵥ eA = 0 := by simpa using theo1_basis_orthonormal 0 1
  have hAL : eA ⬝ᵥ eL = 0 := by simpa using theo1_basis_orthonormal 1 2
  have hA0 : eA ⬝ᵥ e0 = 0 := by simpa using theo1_basis_orthonormal 1 3
  have hBL : eB ⬝ᵥ eL = 0 := by simpa using theo1_basis_orthonormal 0 2
  have hBe0_dot : eB ⬝ᵥ e0 = 0 := by simpa using theo1_basis_orthonormal 0 3
  have hLL : eL ⬝ᵥ eL = 1 := by simpa using theo1_basis_orthonormal 2 2
  have h00 : e0 ⬝ᵥ e0 = 1 := by simpa using theo1_basis_orthonormal 3 3
  have hL0 : eL ⬝ᵥ e0 = 0 := by simpa using theo1_basis_orthonormal 2 3
  have hlamM_nn : 0 ≤ lamM := by
    have h1 : 0 ≤ wM ⬝ᵥ (B *ᵥ wM) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2 wM
    have hnorm : wM ⬝ᵥ wM = 1 := by
      dsimp only [wM]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hAA, hBB, hAB, hBA, smul_eq_mul]
      linarith
    rw [hBwM, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at h1
    exact h1
  let v : Fin 4 → Fin 4 → ℝ := ![wP, wM, eL, e0]
  let μ : Fin 4 → ℝ := ![lamP, lamM, 0, 0]
  have hv_orth : ∀ i j : Fin 4, v i ⬝ᵥ v j = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [v, wP, wM, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hAA, hBB, hAB, hBA, hAL, hA0, hBL, hBe0_dot, hLL, h00, hL0,
        dotProduct_comm eL eA, dotProduct_comm eL eB, dotProduct_comm e0 eA,
        dotProduct_comm e0 eB, dotProduct_comm e0 eL] <;>
      linarith
  have hv_parseval : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = ∑ i : Fin 4, (v i ⬝ᵥ x) ^ 2 := fun x ↦ by
    rw [theo1_basis_parseval x, Fin.sum_univ_four]
    simp only [v, wP, wM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_dotProduct, smul_dotProduct, smul_eq_mul]
    have : (c1 * (eA ⬝ᵥ x) + s1 * (eB ⬝ᵥ x)) ^ 2 + (-s1 * (eA ⬝ᵥ x) + c1 * (eB ⬝ᵥ x)) ^ 2 =
        (c1 ^ 2 + s1 ^ 2) * ((eA ⬝ᵥ x) ^ 2 + (eB ⬝ᵥ x) ^ 2) := by ring
    rw [this, hcs_sq]
    ring
  have hv_expand : ∀ x : Fin 4 → ℝ, x = ∑ i : Fin 4, (v i ⬝ᵥ x) • v i := fun x ↦ by
    rw [Fin.sum_univ_four]
    simp only [v, wP, wM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_dotProduct, smul_dotProduct, smul_eq_mul]
    conv_lhs => rw [theo1_basis_expand x]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (c1 * (eA ⬝ᵥ x) + s1 * (eB ⬝ᵥ x)) * (c1 * eA i + s1 * eB i) +
        (-s1 * (eA ⬝ᵥ x) + c1 * (eB ⬝ᵥ x)) * (-s1 * eA i + c1 * eB i) =
        (c1 ^ 2 + s1 ^ 2) * ((eA ⬝ᵥ x) * eA i + (eB ⬝ᵥ x) * eB i) := by ring
    rw [h1, hcs_sq]; ring
  have htop2 := hermitianEigVal_top_two_of_eigenbasis hBherm v μ hv_orth hv_parseval hv_expand
    (fun i ↦ by
      fin_cases i
      · exact hBwP
      · exact hBwM
      · simpa [v, μ] using hBeL
      · simpa [v, μ] using hBe0)
    (fun i j hij ↦ by
      have hlamP_ge_M : lamM ≤ lamP := by dsimp only [lamP, lamM]; linarith
      fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> linarith)
  refine ⟨?_, ?_⟩
  · rw [htop2.1, htop2.2]
    simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff_eq : lamP - lamM = disc := by dsimp only [lamP, lamM]; ring
    rw [hdiff_eq]
    have habs_le : |a11 - a22| ≤ disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a12])
    rwa [ha_diff, abs_div, abs_of_pos hd] at habs_le
  · intro u _ hmem
    have hlamP_pos : 0 < lamP := by dsimp only [lamP, lamM] at *; linarith
    have heig_u : B *ᵥ u = lamP • u := by
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBherm
      have hspan := hermitianEigenSpan_singleton hBherm ⟨0, by omega⟩
      dsimp only at hspan
      rw [← hspan, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hbas0 := hsym.apply_eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩
      have hbu : B *ᵥ u = Matrix.OrderedSVD.hermitianEigVal hBherm ⟨0, by omega⟩ • u := by
        have h1 : Matrix.toEuclideanLin B (WithLp.toLp 2 u) =
            Matrix.OrderedSVD.hermitianEigVal hBherm ⟨0, by omega⟩ • WithLp.toLp 2 u := by
          rw [← hc, map_smul, hbas0, Matrix.OrderedSVD.hermitianEigVal_def, smul_comm]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact congrArg WithLp.ofLp h1
      rwa [htop2.1] at hbu
    have hu0 : e0 ⬝ᵥ u = 0 := by
      have h1 : lamP * (e0 ⬝ᵥ u) = 0 := by
        calc
          lamP * (e0 ⬝ᵥ u) = e0 ⬝ᵥ (lamP • u) := by rw [dotProduct_smul, smul_eq_mul]
          _ = e0 ⬝ᵥ (B *ᵥ u) := by rw [heig_u]
          _ = (B *ᵥ e0) ⬝ᵥ u := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBherm.isSymm]
          _ = 0 := by rw [hBe0, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left hlamP_pos.ne'
    have huL : eL ⬝ᵥ u = 0 := by
      have h1 : lamP * (eL ⬝ᵥ u) = 0 := by
        calc
          lamP * (eL ⬝ᵥ u) = eL ⬝ᵥ (lamP • u) := by rw [dotProduct_smul, smul_eq_mul]
          _ = eL ⬝ᵥ (B *ᵥ u) := by rw [heig_u]
          _ = (B *ᵥ eL) ⬝ᵥ u := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBherm.isSymm]
          _ = 0 := by rw [hBeL, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left hlamP_pos.ne'
    exact rotQ_orth_of_span hu0 huL

end Rot90AndLimit

end Papers.arxiv_2311_04686
