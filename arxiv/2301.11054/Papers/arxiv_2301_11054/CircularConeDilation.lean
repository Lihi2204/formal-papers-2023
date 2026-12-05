module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Optimization.Conic.HermitianSemidefinite
import PaperLib.Optimization.Conic.ProperCone
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2301_11054.CircularConeAndoBound

/-!
# Ando Dilation for the Circular Cone's Largest Operator System

This module proves that the level-$n$ cone of the largest abstract operator system
$\mathcal{C}(D)^{\mathrm{lrg}}$ over the circular cone $D$ is an explicit free spectrahedral
shadow in terms of the Pauli matrices $(I_2, M_1, M_2, M_3)$ (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».mem_largestOver_circularCone_iff_exists_pauliM3`.

## Source correspondence

- `OSaNRfinal.tex:247-263` (Theorem 3.6): Pauli free spectrahedral shadow characterization of
  $\mathcal{C}(D)_n^{\mathrm{lrg}}$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

private def pauliDiagChange : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 0 then -Complex.I else Complex.I

private lemma pauliDiagChange_mul_conjTranspose :
    pauliDiagChange * pauliDiagChangeᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliDiagChange, Matrix.mul_apply, Fin.sum_univ_two] ; ring

private def prodFinTwoSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun p ↦ (p, 0)) (fun p ↦ (p, 1))
  invFun q := if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1
  left_inv x := by cases x <;> simp
  right_inv q := by
    rcases q with ⟨p, j⟩
    fin_cases j <;> simp

private lemma pauliShadow_posSemidef_iff_fromBlocks {n : ℕ}
    {N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) ℂ}
    (hN₁ : N₁.IsHermitian) (hN₂ : N₂.IsHermitian) :
    (N₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₁ ⊗ₖ pauliM1 + N₂ ⊗ₖ pauliM2 +
        N₃ ⊗ₖ pauliM3).PosSemidef ↔
      (Matrix.fromBlocks (N₀ + N₃) (N₁ + Complex.I • N₂)
        (N₁ + Complex.I • N₂)ᴴ (N₀ - N₃)).PosSemidef := by
  let L := N₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₁ ⊗ₖ pauliM1 + N₂ ⊗ₖ pauliM2 + N₃ ⊗ₖ pauliM3
  let K : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pauliDiagChange
  have hK_ct : Kᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pauliDiagChangeᴴ := by
    ext ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
    by_cases hp : p₁ = p₂
    · subst hp; simp [K, Matrix.conjTranspose_apply]
    · simp [K, hp, Ne.symm hp, Matrix.conjTranspose_apply]
  have hKK : K * Kᴴ = (2 : ℂ) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
    rw [hK_ct, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pauliDiagChange_mul_conjTranspose]
    ext ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
    by_cases hp : p₁ = p₂ <;> by_cases ha : a₁ = a₂ <;> simp [hp, ha, Prod.ext_iff]
  have hT_ct : (N₁ + Complex.I • N₂)ᴴ = N₁ - Complex.I • N₂ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hN₁.eq, hN₂.eq]
    simp [sub_eq_add_neg]
  let B := Matrix.fromBlocks (N₀ + N₃) (N₁ + Complex.I • N₂) (N₁ + Complex.I • N₂)ᴴ (N₀ - N₃)
  have hconj : (Kᴴ * L * K).submatrix (prodFinTwoSumEquiv n) (prodFinTwoSumEquiv n) =
      (2 : ℝ) • B := by
    have hsum : Kᴴ * L * K =
        N₀ ⊗ₖ (pauliDiagChangeᴴ * 1 * pauliDiagChange) +
        N₁ ⊗ₖ (pauliDiagChangeᴴ * pauliM1 * pauliDiagChange) +
        N₂ ⊗ₖ (pauliDiagChangeᴴ * pauliM2 * pauliDiagChange) +
        N₃ ⊗ₖ (pauliDiagChangeᴴ * pauliM3 * pauliDiagChange) := by
      rw [hK_ct]
      simp only [L, K, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    rw [hsum]
    ext x y
    cases x <;> cases y <;>
      simp [B, hT_ct, prodFinTwoSumEquiv, pauliDiagChange, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.real_smul] <;> ring
  constructor
  · intro hL
    have h1 : (Kᴴ * L * K).PosSemidef := hL.conjTranspose_mul_mul_same K
    have h2 : ((2 : ℝ) • B).PosSemidef := hconj ▸ h1.submatrix (prodFinTwoSumEquiv n)
    simpa [B] using h2.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  · intro hB
    have h1 : ((2 : ℝ) • B).PosSemidef := hB.smul (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : (Kᴴ * L * K).PosSemidef := by
      have hs := h1.submatrix (prodFinTwoSumEquiv n).symm
      convert hs using 1
      ext q₁ q₂
      rw [← hconj, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    have h3 : (K * (Kᴴ * L * K) * Kᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using h2.conjTranspose_mul_mul_same Kᴴ
    have h4 : K * (Kᴴ * L * K) * Kᴴ = (4 : ℝ) • L := by
      calc K * (Kᴴ * L * K) * Kᴴ = (K * Kᴴ) * L * (K * Kᴴ) := by simp only [Matrix.mul_assoc]
        _ = ((2 : ℂ) • 1) * L * ((2 : ℂ) • 1) := by rw [hKK]
        _ = (4 : ℝ) • L := by
          ext q₁ q₂
          simp [Complex.real_smul]; ring
    rw [h4] at h3
    simpa using h3.smul (by norm_num : (0 : ℝ) ≤ 4⁻¹)

private lemma hermTraceInner_nonneg_of_posSemidef_pair {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re :=
  hA.hermTraceInner_nonneg hB

/-- **Ando's dilation / free spectrahedral shadow theorem for `circularCone`**:
a Hermitian triple `A` belongs to the level-`n` cone of `OperatorSystemOrder.largestOver` over
`circularCone` if and only if it extends by a fourth Hermitian matrix `N₃` satisfying the Pauli
linear matrix inequality
$N_0 \otimes I_2 + N_1 \otimes M_1 + N_2 \otimes M_2 + N_3 \otimes M_3 \ge 0$. -/
theorem mem_largestOver_circularCone_iff_exists_pauliM3 {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) (EuclideanSpace ℂ (Fin 3)))) :
    A ∈ (OperatorSystemOrder.largestOver circularCone isRegular_circularCone).cone n ↔
      ∃ N₃ : Matrix (Fin n) (Fin n) ℂ, N₃.IsHermitian ∧
        ((coordHermMatrixEquiv 3 n A 0 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (coordHermMatrixEquiv 3 n A 1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pauliM1 +
          (coordHermMatrixEquiv 3 n A 2 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pauliM2 +
          N₃ ⊗ₖ pauliM3).PosSemidef := by
  let N : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun i ↦ (coordHermMatrixEquiv 3 n A i : Matrix (Fin n) (Fin n) ℂ)
  have hN (i : Fin 3) : (N i).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv 3 n A i).prop
  change A ∈ (OperatorSystemOrder.largestOver circularCone isRegular_circularCone).cone n ↔
    ∃ N₃ : Matrix (Fin n) (Fin n) ℂ, N₃.IsHermitian ∧
      (N 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + N 1 ⊗ₖ pauliM1 + N 2 ⊗ₖ pauliM2 +
        N₃ ⊗ₖ pauliM3).PosSemidef
  constructor
  · intro hA
    rw [OperatorSystemOrder.mem_largestOver_cone_iff] at hA
    let T : Matrix (Fin n) (Fin n) ℂ := N 1 + Complex.I • N 2
    have hN₀_psd : (N 0).PosSemidef := by
      rw [isHermitian_posSemidef_iff_re_nonneg (hN 0)]
      intro v
      exact (mem_circularCone_iff.mp (hA v)).1
    have hN₀_norm_bound (v : Fin n → ℂ) :
        ‖star v ⬝ᵥ (T *ᵥ v)‖ ≤ (star v ⬝ᵥ (N 0 *ᵥ v)).re := by
      have hv := mem_circularCone_iff.mp (hA v)
      have him1 : (star v ⬝ᵥ (N 1 *ᵥ v)).im = 0 := herm_quad_im_eq_zero (hN 1) v
      have him2 : (star v ⬝ᵥ (N 2 *ᵥ v)).im = 0 := herm_quad_im_eq_zero (hN 2) v
      have hTv_eq : star v ⬝ᵥ (T *ᵥ v) =
          ((star v ⬝ᵥ (N 1 *ᵥ v)).re : ℂ) + Complex.I * ((star v ⬝ᵥ (N 2 *ᵥ v)).re : ℂ) := by
        dsimp only [T]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        apply Complex.ext <;> simp [him1, him2]
      rw [hTv_eq]
      have hsq_ns : ‖((star v ⬝ᵥ (N 1 *ᵥ v)).re : ℂ) +
          Complex.I * ((star v ⬝ᵥ (N 2 *ᵥ v)).re : ℂ)‖ ^ 2 =
          (star v ⬝ᵥ (N 1 *ᵥ v)).re ^ 2 + (star v ⬝ᵥ (N 2 *ᵥ v)).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      nlinarith [hv.1, hv.2, norm_nonneg (((star v ⬝ᵥ (N 1 *ᵥ v)).re : ℂ) +
        Complex.I * ((star v ⬝ᵥ (N 2 *ᵥ v)).re : ℂ))]
    have hpert (k : ℕ) : ∃ Hk : Matrix.HermFrobenius (Fin n),
        (Matrix.fromBlocks (N 0 + ((1 : ℝ) / (k + 1) : ℂ) • 1 + Hk.toMatrix) T Tᴴ
          (N 0 + ((1 : ℝ) / (k + 1) : ℂ) • 1 - Hk.toMatrix)).PosSemidef := by
      let ε : ℝ := 1 / (k + 1 : ℝ)
      have hε : 0 < ε := by positivity
      let M₀ : Matrix (Fin n) (Fin n) ℂ := N 0 + (ε : ℂ) • 1
      have hM₀_herm : M₀.IsHermitian := by
        refine (hN 0).add ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      have hM₀_pd : M₀.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hM₀_herm, fun x hx ↦ ?_⟩
        rw [RCLike.pos_iff]
        refine ⟨?_, herm_quad_im_eq_zero hM₀_herm x⟩
        have hre : (star x ⬝ᵥ (M₀ *ᵥ x)).re =
            (star x ⬝ᵥ (N 0 *ᵥ x)).re + ε * (star x ⬝ᵥ x).re := by
          simp only [M₀, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        have hx0 : 0 ≤ (star x ⬝ᵥ (N 0 *ᵥ x)).re := hN₀_psd.re_dotProduct_nonneg x
        have hxx : 0 < (star x ⬝ᵥ x).re := by
          have hne : ∃ i, x i ≠ 0 := by
            by_contra h0; push Not at h0; exact hx (funext h0)
          obtain ⟨i, hi⟩ := hne
          have hsum : (star x ⬝ᵥ x).re = ∑ j : Fin n, Complex.normSq (x j) := by
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
              Complex.ofReal_re]
          rw [hsum]
          exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
            ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
        have hpos : 0 < (star x ⬝ᵥ (M₀ *ᵥ x)).re := by nlinarith
        exact hpos
      let R : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt M₀
      have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₀)
      have hRR : R * R = M₀ := CFC.sqrt_mul_sqrt_self M₀ hM₀_pd.posSemidef.nonneg
      have hR_herm : R.IsHermitian := hR_psd.isHermitian
      have hR_pd : R.PosDef := hR_psd.posDef_iff_mulVec_injective.mpr fun x y hxy ↦
        hM₀_pd.mulVec_injective <| by rw [← hRR, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec]
      let S : Matrix (Fin n) (Fin n) ℂ := R⁻¹
      have hS_herm : S.IsHermitian := hR_pd.inv.isHermitian
      have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit
      have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hR_det
      have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hR_det
      let T₁ : Matrix (Fin n) (Fin n) ℂ := S * T * S
      have hT₁_strict (v : Fin n → ℂ) (hv : v ≠ 0) :
          ‖star v ⬝ᵥ (T₁ *ᵥ v)‖ < (star v ⬝ᵥ v).re := by
        let w : Fin n → ℂ := S *ᵥ v
        have hw : w ≠ 0 := by
          intro hw0
          have hv0 : v = 0 := by
            calc v = (R * S) *ᵥ v := by rw [hRS, Matrix.one_mulVec]
              _ = R *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hw0, Matrix.mulVec_zero]
          exact hv hv0
        have hq : star v ⬝ᵥ (T₁ *ᵥ v) = star w ⬝ᵥ (T *ᵥ w) := by
          calc star v ⬝ᵥ ((S * T * S) *ᵥ v)
              = star v ⬝ᵥ (S *ᵥ (T *ᵥ (S *ᵥ v))) := by
                  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = (star v ᵥ* S) ⬝ᵥ (T *ᵥ w) := by rw [← Matrix.dotProduct_mulVec]
            _ = star w ⬝ᵥ (T *ᵥ w) := by rw [Matrix.star_mulVec, hS_herm.eq]
        have hM₀w : (star w ⬝ᵥ (M₀ *ᵥ w)).re = (star v ⬝ᵥ v).re := by
          have h1 : star w ⬝ᵥ (M₀ *ᵥ w) = star v ⬝ᵥ v := by
            calc star w ⬝ᵥ (M₀ *ᵥ w)
                = star (S *ᵥ v) ⬝ᵥ ((R * R) *ᵥ (S *ᵥ v)) := by rw [hRR]
              _ = (star v ᵥ* S) ⬝ᵥ ((R * R * S) *ᵥ v) := by
                    rw [Matrix.star_mulVec, hS_herm.eq, Matrix.mulVec_mulVec]
              _ = star v ⬝ᵥ (S *ᵥ ((R * R * S) *ᵥ v)) :=
                    (Matrix.dotProduct_mulVec _ _ _).symm
              _ = star v ⬝ᵥ ((S * (R * (R * S))) *ᵥ v) := by
                    rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
              _ = star v ⬝ᵥ v := by rw [hRS, Matrix.mul_one, hSR, Matrix.one_mulVec]
          rw [h1]
        have hww : 0 < (star w ⬝ᵥ w).re := by
          have hne : ∃ i, w i ≠ 0 := by
            by_contra h0; push Not at h0; exact hw (funext h0)
          obtain ⟨i, hi⟩ := hne
          have hsum : (star w ⬝ᵥ w).re = ∑ j : Fin n, Complex.normSq (w j) := by
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
              Complex.ofReal_re]
          rw [hsum]
          exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
            ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
        have hM₀w_gt : (star w ⬝ᵥ (N 0 *ᵥ w)).re < (star w ⬝ᵥ (M₀ *ᵥ w)).re := by
          have hre : (star w ⬝ᵥ (M₀ *ᵥ w)).re =
              (star w ⬝ᵥ (N 0 *ᵥ w)).re + ε * (star w ⬝ᵥ w).re := by
            simp only [M₀, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
              dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith
        rw [hq, ← hM₀w]
        exact (hN₀_norm_bound w).trans_lt hM₀w_gt
      obtain ⟨H₁, hH₁_herm, hH₁_psd⟩ := exists_hermitian_dilation_of_strict T₁ hT₁_strict
      let H_mat : Matrix (Fin n) (Fin n) ℂ := R * H₁ * R
      have hH_mat_herm : H_mat.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR_herm.eq,
          hH₁_herm.eq, ← Matrix.mul_assoc]
      let BR : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks R 0 0 R
      have hB_psd : (Matrix.fromBlocks (M₀ + H_mat) T Tᴴ (M₀ - H_mat)).PosSemidef := by
        have hc := hH₁_psd.conjTranspose_mul_mul_same BR
        have hRTR : R * T₁ * R = T := by
          calc R * (S * T * S) * R = (R * S) * T * (S * R) := by simp only [Matrix.mul_assoc]
            _ = T := by rw [hRS, hSR, Matrix.one_mul, Matrix.mul_one]
        have hRT'R : R * T₁ᴴ * R = Tᴴ := by
          have h1 := congrArg Matrix.conjTranspose hRTR
          simpa [Matrix.conjTranspose_mul, hR_herm.eq, Matrix.mul_assoc] using h1
        have heq : BRᴴ * Matrix.fromBlocks (1 + H₁) T₁ T₁ᴴ (1 - H₁) * BR =
            Matrix.fromBlocks (M₀ + H_mat) T Tᴴ (M₀ - H_mat) := by
          simp [BR, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hR_herm.eq,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hRR, H_mat, hRTR, hRT'R,
            Matrix.mul_assoc]
        rwa [heq] at hc
      refine ⟨Matrix.HermFrobenius.ofIsHermitian H_mat hH_mat_herm, ?_⟩
      simpa [M₀, ε, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hB_psd
    choose Hseq hHseq using hpert
    let bound : ℝ := ‖Matrix.HermFrobenius.ofIsHermitian (N 0 + 1)
      ((hN 0).add Matrix.isHermitian_one)‖
    let K_box : Set (Matrix.HermFrobenius (Fin n)) := Metric.closedBall 0 bound
    have hK_comp : IsCompact K_box := isCompact_closedBall 0 bound
    have hHseq_mem (k : ℕ) : Hseq k ∈ K_box := by
      rw [Metric.mem_closedBall, dist_zero_right]
      let ε : ℝ := 1 / (k + 1 : ℝ)
      have hε : 0 < ε := by positivity
      let M₀ : Matrix (Fin n) (Fin n) ℂ := N 0 + (ε : ℂ) • 1
      have hpsd := hHseq k
      have hM₀_eq : M₀ = N 0 + ((1 : ℝ) / (k + 1) : ℂ) • 1 := by simp [M₀, ε]
      have hplus : (M₀ + (Hseq k).toMatrix).PosSemidef := by
        have hsub : (Matrix.fromBlocks (M₀ + (Hseq k).toMatrix) T Tᴴ
            (M₀ - (Hseq k).toMatrix)).submatrix Sum.inl Sum.inl = M₀ + (Hseq k).toMatrix := by
          ext i j; rfl
        rw [← hsub, hM₀_eq]; exact hpsd.submatrix Sum.inl
      have hminus : (M₀ - (Hseq k).toMatrix).PosSemidef := by
        have hsub : (Matrix.fromBlocks (M₀ + (Hseq k).toMatrix) T Tᴴ
            (M₀ - (Hseq k).toMatrix)).submatrix Sum.inr Sum.inr = M₀ - (Hseq k).toMatrix := by
          ext i j; rfl
        rw [← hsub, hM₀_eq]; exact hpsd.submatrix Sum.inr
      have hM₀_herm : M₀.IsHermitian := by
        refine (hN 0).add ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one]
      let M₀H : Matrix.HermFrobenius (Fin n) := Matrix.HermFrobenius.ofIsHermitian M₀ hM₀_herm
      have hsq_le : ‖Hseq k‖ ^ 2 ≤ ‖M₀H‖ ^ 2 := by
        have hpm : (M₀ + (Hseq k).toMatrix) * (M₀ - (Hseq k).toMatrix) =
            (M₀ * M₀ - (Hseq k).toMatrix * (Hseq k).toMatrix) +
              ((Hseq k).toMatrix * M₀ - M₀ * (Hseq k).toMatrix) := by
          simp only [Matrix.add_mul, Matrix.mul_sub]
          abel
        have hcomm_tr : ((Hseq k).toMatrix * M₀ - M₀ * (Hseq k).toMatrix).trace = 0 := by
          rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
        have htr_nonneg : 0 ≤ (((M₀ + (Hseq k).toMatrix) * (M₀ - (Hseq k).toMatrix)).trace).re :=
          hermTraceInner_nonneg_of_posSemidef_pair hplus hminus
        have htr_eq : (((M₀ + (Hseq k).toMatrix) * (M₀ - (Hseq k).toMatrix)).trace).re =
            ‖M₀H‖ ^ 2 - ‖Hseq k‖ ^ 2 := by
          rw [hpm, Matrix.trace_add, hcomm_tr, add_zero, Matrix.trace_sub, Complex.sub_re,
            ← Matrix.HermFrobenius.toMatrix_ofIsHermitian M₀ hM₀_herm,
            ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq,
            ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq]
        linarith
      have hnorm_H_M₀ : ‖Hseq k‖ ≤ ‖M₀H‖ := by
        nlinarith [norm_nonneg (Hseq k), norm_nonneg M₀H]
      have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      let B₁ : Matrix.HermFrobenius (Fin n) :=
        Matrix.HermFrobenius.ofIsHermitian (N 0 + 1) ((hN 0).add Matrix.isHermitian_one)
      have hdiff_psd : ((N 0 + 1) - M₀).PosSemidef := by
        have h1 : (N 0 + 1) - M₀ = (1 - ε : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext p q; simp [M₀, Complex.real_smul]; ring
        rw [h1]
        exact Matrix.PosSemidef.one.smul (by linarith : 0 ≤ 1 - ε)
      have hM₀_psd : M₀.PosSemidef := by
        have hε1 : ((ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
          simpa [Complex.real_smul] using Matrix.PosSemidef.one.smul hε.le
        exact hN₀_psd.add hε1
      have hB₁_psd : (N 0 + 1).PosSemidef := hN₀_psd.add Matrix.PosSemidef.one
      have htr_1 : 0 ≤ ((((N 0 + 1) - M₀) * M₀).trace).re :=
        hermTraceInner_nonneg_of_posSemidef_pair hdiff_psd hM₀_psd
      have htr_2 : 0 ≤ (((N 0 + 1) * ((N 0 + 1) - M₀)).trace).re :=
        hermTraceInner_nonneg_of_posSemidef_pair hB₁_psd hdiff_psd
      have hM₀H_sq_le : ‖M₀H‖ ^ 2 ≤ bound ^ 2 := by
        have hsub1 : ((((N 0 + 1) - M₀) * M₀).trace).re =
            (((N 0 + 1) * M₀).trace).re - ‖M₀H‖ ^ 2 := by
          rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
            ← Matrix.HermFrobenius.toMatrix_ofIsHermitian M₀ hM₀_herm,
            ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq]
        have hsub2 : (((N 0 + 1) * ((N 0 + 1) - M₀)).trace).re =
            bound ^ 2 - (((N 0 + 1) * M₀).trace).re := by
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
          change (((N 0 + 1) * (N 0 + 1)).trace).re - (((N 0 + 1) * M₀).trace).re = _
          rw [← Matrix.HermFrobenius.toMatrix_ofIsHermitian (N 0 + 1)
            ((hN 0).add Matrix.isHermitian_one), ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq]
        linarith
      have hM₀H_le : ‖M₀H‖ ≤ bound := by
        nlinarith [norm_nonneg M₀H, norm_nonneg B₁]
      exact hnorm_H_M₀.trans hM₀H_le
    obtain ⟨N₃H, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hHseq_mem
    refine ⟨N₃H.toMatrix, N₃H.isHermitian_toMatrix, ?_⟩
    rw [pauliShadow_posSemidef_iff_fromBlocks (hN 1) (hN 2)]
    let B_seq : ℕ → Matrix.HermFrobenius (Fin n ⊕ Fin n) := fun m ↦
      Matrix.HermFrobenius.ofIsHermitian
        (Matrix.fromBlocks (N 0 + ((1 : ℝ) / (φ m + 1) : ℂ) • 1 + (Hseq (φ m)).toMatrix) T Tᴴ
          (N 0 + ((1 : ℝ) / (φ m + 1) : ℂ) • 1 - (Hseq (φ m)).toMatrix)) <| by
        simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, (hN 0).eq,
          (Hseq (φ m)).isHermitian_toMatrix.eq]
    have hB_mem (m : ℕ) : B_seq m ∈ ProperCone.hermPsdCone (Fin n ⊕ Fin n) := by
      rw [ProperCone.mem_hermPsdCone_iff]
      exact hHseq (φ m)
    let B_lim : Matrix.HermFrobenius (Fin n ⊕ Fin n) :=
      Matrix.HermFrobenius.ofIsHermitian
        (Matrix.fromBlocks (N 0 + N₃H.toMatrix) T Tᴴ (N 0 - N₃H.toMatrix)) <| by
          simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, (hN 0).eq,
            N₃H.isHermitian_toMatrix.eq]
    have hε_lim : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (φ m + 1 : ℝ)) Filter.atTop (𝓝 0) := by
      have hcast : Filter.Tendsto (fun m : ℕ ↦ (φ m : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcast
    have hB_lim : Filter.Tendsto B_seq Filter.atTop (𝓝 B_lim) := by
      have h1 : Filter.Tendsto (fun m ↦ B_seq m - B_lim) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have hH_dist : ∀ᶠ m in Filter.atTop, ‖Hseq (φ m) - N₃H‖ < δ / 4 := by
          simpa [dist_eq_norm] using
            (Metric.tendsto_nhds.mp hφ_lim (δ / 4) (by positivity))
        let K1 := ‖Matrix.HermFrobenius.ofIsHermitian
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) Matrix.isHermitian_one‖
        have hε_dist : ∀ᶠ m in Filter.atTop,
            ‖((1 : ℝ) / (φ m + 1 : ℝ)) •
              Matrix.HermFrobenius.ofIsHermitian (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
                Matrix.isHermitian_one‖ < δ / 4 := by
          have hsmall : ∀ᶠ m in Filter.atTop, (1 : ℝ) / (φ m + 1 : ℝ) < (δ / 4) / (K1 + 1) :=
            hε_lim.eventually (gt_mem_nhds (div_pos (by positivity) (by positivity)))
          filter_upwards [hsmall] with m hm
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hK1 : 0 < K1 + 1 := by positivity
          have hK1_nn : 0 ≤ K1 := norm_nonneg _
          have hle1 : (1 : ℝ) / (φ m + 1 : ℝ) * K1 < ((δ / 4) / (K1 + 1)) * (K1 + 1) := by
            have hpos : 0 < (1 : ℝ) / (φ m + 1 : ℝ) := by positivity
            nlinarith
          have hle2 : ((δ / 4) / (K1 + 1)) * (K1 + 1) = δ / 4 := by
            field_simp [hK1.ne']
          linarith
        filter_upwards [hH_dist, hε_dist] with m hmH hmε
        rw [dist_zero_right]
        let E₁ : Matrix.HermFrobenius (Fin n ⊕ Fin n) :=
          ((1 : ℝ) / (φ m + 1 : ℝ)) • Matrix.HermFrobenius.ofIsHermitian
            (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) Matrix.isHermitian_one
        let E₂ : Matrix.HermFrobenius (Fin n ⊕ Fin n) :=
          Matrix.HermFrobenius.ofIsHermitian
            (Matrix.fromBlocks ((Hseq (φ m) - N₃H).toMatrix) 0 0 (-(Hseq (φ m) - N₃H).toMatrix))
            <| by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
        have hE₂m : E₂.toMatrix =
            Matrix.fromBlocks ((Hseq (φ m) - N₃H).toMatrix) 0 0
              (-(Hseq (φ m) - N₃H).toMatrix) :=
          Matrix.HermFrobenius.toMatrix_ofIsHermitian _ _
        have hdiff_eq : B_seq m - B_lim = E₁ + E₂ := by
          apply Matrix.HermFrobenius.toMatrix_injective
          have hBseq_m : (B_seq m).toMatrix =
              Matrix.fromBlocks
                (N 0 + ((1 : ℝ) / (φ m + 1) : ℂ) • 1 + (Hseq (φ m)).toMatrix) T Tᴴ
                (N 0 + ((1 : ℝ) / (φ m + 1) : ℂ) • 1 - (Hseq (φ m)).toMatrix) :=
            Matrix.HermFrobenius.toMatrix_ofIsHermitian _ _
          have hBlim_m : B_lim.toMatrix =
              Matrix.fromBlocks (N 0 + N₃H.toMatrix) T Tᴴ (N 0 - N₃H.toMatrix) :=
            Matrix.HermFrobenius.toMatrix_ofIsHermitian _ _
          have hE₁m : E₁.toMatrix =
              ((1 : ℝ) / (φ m + 1 : ℝ)) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
            simp [E₁, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
          ext x y
          cases x <;> cases y <;>
            simp [hBseq_m, hBlim_m, hE₁m, hE₂m, Matrix.one_apply, Complex.real_smul] <;> ring
        have hE₂_norm : ‖E₂‖ ^ 2 = 2 * ‖Hseq (φ m) - N₃H‖ ^ 2 := by
          rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq,
            Matrix.HermFrobenius.norm_sq_eq_re_trace_sq]
          have htr_blocks (A B C D : Matrix (Fin n) (Fin n) ℂ) :
              (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
            simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
          rw [hE₂m, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
            zero_add, neg_mul_neg, htr_blocks, Complex.add_re]
          ring
        have hE₂_le : ‖E₂‖ ≤ 2 * ‖Hseq (φ m) - N₃H‖ := by
          have hsq : ‖E₂‖ ^ 2 ≤ (2 * ‖Hseq (φ m) - N₃H‖) ^ 2 := by
            nlinarith [hE₂_norm, sq_nonneg ‖Hseq (φ m) - N₃H‖]
          nlinarith [norm_nonneg E₂, norm_nonneg (Hseq (φ m) - N₃H)]
        calc ‖B_seq m - B_lim‖ = ‖E₁ + E₂‖ := by rw [hdiff_eq]
          _ ≤ ‖E₁‖ + ‖E₂‖ := norm_add_le _ _
          _ < δ / 4 + 2 * (δ / 4) := by linarith
          _ < δ := by linarith
      simpa using h1.add_const B_lim
    exact ProperCone.mem_hermPsdCone_iff.mp ((ProperCone.hermPsdCone _).isClosed.mem_of_tendsto
      hB_lim (Filter.Eventually.of_forall hB_mem))
  · rintro ⟨N₃, hN₃, hL⟩
    rw [pauliShadow_posSemidef_iff_fromBlocks (hN 1) (hN 2)] at hL
    rw [OperatorSystemOrder.mem_largestOver_cone_iff]
    intro v
    rw [mem_circularCone_iff]
    have hN₀_re : 0 ≤ (star v ⬝ᵥ (N 0 *ᵥ v)).re := by
      have h1 := hL.re_dotProduct_nonneg (Sum.elim v 0)
      have h2 := hL.re_dotProduct_nonneg (Sum.elim 0 v)
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Pi.star_apply, Pi.zero_apply, star_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add] at h1 h2
      change 0 ≤ (star v ⬝ᵥ ((N 0 + N₃) *ᵥ v)).re at h1
      change 0 ≤ (star v ⬝ᵥ ((N 0 - N₃) *ᵥ v)).re at h2
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at h1
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h2
      linarith
    refine ⟨hN₀_re, ?_⟩
    let q₁ : ℝ := (star v ⬝ᵥ (N 1 *ᵥ v)).re
    let q₂ : ℝ := (star v ⬝ᵥ (N 2 *ᵥ v)).re
    let r : ℝ := Real.sqrt (q₁ ^ 2 + q₂ ^ 2)
    have hr_sq : r ^ 2 = q₁ ^ 2 + q₂ ^ 2 := Real.sq_sqrt (by positivity)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (q₁ ^ 2 + q₂ ^ 2)) with hr0 | hr_pos
    · have hr2 : r ^ 2 = 0 := by dsimp only [r]; rw [← hr0]; ring
      nlinarith [sq_nonneg (star v ⬝ᵥ (N 0 *ᵥ v)).re]
    · let c : ℂ := ((q₁ / r : ℝ) : ℂ) - Complex.I * ((q₂ / r : ℝ) : ℂ)
      have hc_norm : conj c * c = 1 := by
        have hre : (q₁ / r) ^ 2 + (q₂ / r) ^ 2 = 1 := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp [hr_ne]
          linarith [hr_sq]
        simp only [c, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        apply Complex.ext
        · simp [Complex.mul_re]; linarith
        · simp [Complex.mul_im]; ring
      let w : Fin n ⊕ Fin n → ℂ := Sum.elim (-v) (c • v)
      have hw := hL.re_dotProduct_nonneg w
      have hTv : star v ⬝ᵥ ((N 1 + Complex.I • N 2) *ᵥ v) = (q₁ : ℂ) + Complex.I * (q₂ : ℂ) := by
        have him1 : (star v ⬝ᵥ (N 1 *ᵥ v)).im = 0 := herm_quad_im_eq_zero (hN 1) v
        have him2 : (star v ⬝ᵥ (N 2 *ᵥ v)).im = 0 := herm_quad_im_eq_zero (hN 2) v
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        apply Complex.ext <;> simp [q₁, q₂, him1, him2]
      have hThv : star v ⬝ᵥ ((N 1 + Complex.I • N 2)ᴴ *ᵥ v) =
          (q₁ : ℂ) - Complex.I * (q₂ : ℂ) := by
        have h1 : star v ⬝ᵥ ((N 1 + Complex.I • N 2)ᴴ *ᵥ v) =
            star (star v ⬝ᵥ ((N 1 + Complex.I • N 2) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.star_dotProduct]
        rw [h1, hTv]
        apply Complex.ext <;> simp [RCLike.star_def]
      have hw_val : (star w ⬝ᵥ ((Matrix.fromBlocks (N 0 + N₃) (N 1 + Complex.I • N 2)
          (N 1 + Complex.I • N 2)ᴴ (N 0 - N₃)) *ᵥ w)).re =
          2 * (star v ⬝ᵥ (N 0 *ᵥ v)).re - 2 * r := by
        have hdot : star w ⬝ᵥ ((Matrix.fromBlocks (N 0 + N₃) (N 1 + Complex.I • N 2)
            (N 1 + Complex.I • N 2)ᴴ (N 0 - N₃)) *ᵥ w) =
            star (-v) ⬝ᵥ ((N 0 + N₃) *ᵥ (-v) + (N 1 + Complex.I • N 2) *ᵥ (c • v)) +
              star (c • v) ⬝ᵥ ((N 1 + Complex.I • N 2)ᴴ *ᵥ (-v) + (N 0 - N₃) *ᵥ (c • v)) := by
          simp [w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hdot, star_neg, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_neg,
          Matrix.mulVec_smul, star_smul, dotProduct_add, dotProduct_add, neg_dotProduct,
          dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_neg, smul_dotProduct, dotProduct_smul, hTv, hThv]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
          smul_eq_mul, mul_neg, RCLike.star_def]
        have hmul_c : conj c * (c * (star v ⬝ᵥ (N 0 *ᵥ v) - star v ⬝ᵥ (N₃ *ᵥ v))) =
            star v ⬝ᵥ (N 0 *ᵥ v) - star v ⬝ᵥ (N₃ *ᵥ v) := by
          rw [← mul_assoc, hc_norm, one_mul]
        rw [hmul_c]
        have hcr : (-(c * ((q₁ : ℂ) + Complex.I * (q₂ : ℂ))) +
            -(conj c * ((q₁ : ℂ) - Complex.I * (q₂ : ℂ)))).re = -2 * r := by
          simp only [c, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
            Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          have hrr : (q₁ / r * q₁ + q₂ / r * q₂) = r := by
            have hr_ne : r ≠ 0 := hr_pos.ne'
            field_simp [hr_ne]
            linarith [hr_sq]
          linarith
        simp only [Complex.add_re, Complex.sub_re, Complex.neg_re] at hcr ⊢
        linarith
      have hw' : 0 ≤ (star w ⬝ᵥ ((Matrix.fromBlocks (N 0 + N₃) (N 1 + Complex.I • N 2)
          (N 1 + Complex.I • N 2)ᴴ (N 0 - N₃)) *ᵥ w)).re := hw
      rw [hw_val] at hw'
      have hle : r ≤ (star v ⬝ᵥ (N 0 *ᵥ v)).re := by linarith
      nlinarith [hr_sq, Real.sqrt_nonneg (q₁ ^ 2 + q₂ ^ 2)]

end Papers.arxiv_2301_11054

end
