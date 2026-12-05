/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.GershgorinRadius
public import PaperLib.Analysis.Matrix.LogDetSubmodular
public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2312_05470.Algorithms
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.OptimalTime
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# Numerical Stabilization, Gershgorin Reference Time, and DPP MAP Inference

Formalizes Sections 5.2–5.3 of `main.tex` and Section E of
`supplement.tex` (`arXiv:2312.05470`):

1. **Cancellation-free sign stability (§5.2, `main.tex:1170-1201`)**:
   - Every lower-triangular Z-matrix with strictly positive diagonal is a nonsingular M-matrix
     with entrywise nonnegative inverse (`isNonsingularMMatrix_of_isLowerTriangular`,
     `inv_isEntrywiseNonneg_of_isLowerTriangular`).
   - Application to the incremental `π`-Cholesky factor `C^{(k)}_{SS}` of `-K_{SS}`:
     `(C^{(k)}_{SS})⁻¹ ≥ O` and `-K_{SS}⁻¹ = Π_S (C^{(k)}_{SS}⁻¹)ᵀ C^{(k)}_{SS}⁻¹ ≥ O`, giving a
     cancellation-free sign-definite Type A block multiplication `V_A *ᵥ p` for `0 ≤ p` and
     the stable off-diagonal sum update `eq:stable-diagonal` replacing `eq:unstable-diagonal`.
2. **Gershgorin reference time & linear-system reduction (§5.3, `main.tex:1202-1226, 1276`)**:
   `rcmcRefTimeGershgorin_pos`, spectral vs Gershgorin bounds (`D.perronRoot ≤ ρ̂(D)`,
   `σ̂(K_{SS}) ≤ σ(K_{SS})`), and exact reduction of `σ̂(K_{SS})` to the unique positive linear
   systems `K_{SS} *ᵥ u = -1` and `v ᵥ* K_{SS} = -1` (with repaired minus signs).
3. **DPP MAP inference and greedy equivalence (Supplement §E, `supplement.tex:581-610`)**:
   Determinant Schur splitting `det K = det K_{SS} * det D`, grounded graph-Laplacian positive
   definiteness, `logPrincipalMinor` shift identity `eq:logdet-KSS`, restricted submodularity and
   diminishing marginal returns on proper subsets, step marginal gain identity
   `f(insert j S) - f(S) = Real.log |D_{jj}|`, and greedy argmax equivalence with Algorithm 1.
4. **Concrete `Fin 3` witness**: verifies every §5.2, §5.3, and §E property on a genuine
   3-state reversible rate constant matrix.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι → ℝ}
    (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
  Matrix.inv_eq_right_inv (diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (hu i))

/-! ### 1. Numerical Stabilization & Triangular M-Matrix Inversion (§5.2) -/

section NumericalStabilization

/-- Every lower-triangular real Z-matrix with strictly positive diagonal entries is a nonsingular
M-matrix (`main.tex:1176-1177`). -/
theorem isNonsingularMMatrix_of_isLowerTriangular {α : Type*} [LinearOrder α] [Fintype α]
    [DecidableEq α] {L : Matrix α α ℝ} (hLT : L.IsLowerTriangular) (hZ : L.IsZMatrix)
    (hdiag : ∀ i : α, 0 < L i i) : L.IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ, Matrix.isPMatrix_iff.mpr fun s _ ↦ ?_⟩
  have hsubLT : (L.submatrix (Subtype.val : s → α) Subtype.val).IsLowerTriangular :=
    fun _ _ hab ↦ hLT hab
  rw [Matrix.principalMinor_def, Matrix.det_of_isLowerTriangular _ hsubLT]
  exact Finset.prod_pos fun x _ ↦ hdiag x.1

/-- Every lower-triangular real Z-matrix with strictly positive diagonal entries is invertible and
has entrywise nonnegative inverse (`main.tex:1177`). -/
theorem inv_isEntrywiseNonneg_of_isLowerTriangular {α : Type*} [LinearOrder α] [Fintype α]
    [DecidableEq α] {L : Matrix α α ℝ} (hLT : L.IsLowerTriangular) (hZ : L.IsZMatrix)
    (hdiag : ∀ i : α, 0 < L i i) : IsUnit L ∧ L⁻¹.IsEntrywiseNonneg :=
  have hM := isNonsingularMMatrix_of_isLowerTriangular hLT hZ hdiag
  ⟨hM.isUnit, hM.inv_isEntrywiseNonneg⟩

/-- **Cholesky factor sign stability (`main.tex:1176-1177`)**: along any sequence of `k` active
pivots (`D^{(m)}_{j_m j_m} < 0`), the leading Cholesky factor `C^{(k)}_{SS}` of `-K_{SS}` is a
lower-triangular nonsingular M-matrix (positive diagonal, nonpositive strict lower triangle) whose
inverse is entrywise nonnegative, yielding the nonnegative factorization
`-K_{SS}⁻¹ = Π_S (C^{(k)}_{SS}⁻¹)ᵀ C^{(k)}_{SS}⁻¹ ≥ O`. -/
theorem incrementalCholesky_subblock_mmatrix_and_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (σ : Fin (Fintype.card ι) ≃ ι) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hpiv : ∀ m : Fin k,
      let jm := σ ⟨m.1, m.2.trans_le hk⟩
      ∃ hm : jm ∈ ((prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩) m.1)ᶜ : Finset ι),
        schurComplement K (prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩) m.1)
          ⟨jm, hm⟩ ⟨jm, hm⟩ < 0) :
    let j : Fin k → ι := fun t ↦ σ ⟨t.1, t.2.trans_le hk⟩
    let Ck_SS : Matrix (Fin k) (Fin k) ℝ := (incrementalCholeskyMat K π j le_rfl).submatrix j id
    Ck_SS.IsLowerTriangular ∧
      (∀ a : Fin k, 0 < Ck_SS a a) ∧
      Ck_SS.IsZMatrix ∧
      Ck_SS.IsNonsingularMMatrix ∧
      Ck_SS⁻¹.IsEntrywiseNonneg ∧
      IsUnit (K.submatrix j j) ∧
      -(K.submatrix j j)⁻¹ = Matrix.diagonal (π ∘ j) * (Ck_SS⁻¹)ᵀ * Ck_SS⁻¹ ∧
      (-(K.submatrix j j)⁻¹).IsEntrywiseNonneg := by
  intro j Ck_SS
  obtain ⟨_, hCk_lt, hCk_prod⟩ := prop_incremental_update_cholesky hK σ hk hpiv
  have hj_inj : Function.Injective j := fun a b hab ↦ by
    have heq := σ.injective hab; exact Fin.ext (Fin.mk.inj heq)
  have hdiag : ∀ a : Fin k, 0 < Ck_SS a a := fun a ↦ by
    obtain ⟨hm, hneg⟩ := hpiv a
    dsimp only [Ck_SS, j]
    rw [Matrix.submatrix_apply, id_eq, incrementalCholeskyMat_def, Matrix.of_apply]
    rw [incrementalCholeskyCol_eq_laplacianSchur hK.pi_pos _ hm hneg hm, laplacianSchur_def]
    simp only [Matrix.neg_apply, Matrix.mul_diagonal, Function.comp_apply]
    have hq : 0 < -(schurComplement K (prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩)
        a.1) ⟨σ ⟨a.1, a.2.trans_le hk⟩, hm⟩ ⟨σ ⟨a.1, a.2.trans_le hk⟩, hm⟩ *
        π (σ ⟨a.1, a.2.trans_le hk⟩)) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hK.pi_pos _))
    exact div_pos hq (Real.sqrt_pos.mpr hq)
  have hZ : Ck_SS.IsZMatrix := Matrix.isZMatrix_iff.mpr fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hCk_lt hlt).le
    · obtain ⟨hm, hneg⟩ := hpiv b
      dsimp only [Ck_SS, j]
      rw [Matrix.submatrix_apply, id_eq, incrementalCholeskyMat_def, Matrix.of_apply,
        incrementalCholeskyCol_def]
      by_cases ha : σ ⟨a.1, a.2.trans_le hk⟩ ∈
          ((prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩) b.1)ᶜ : Finset ι)
      · simp only [ha, hm, ↓reduceDIte]
        have hS_b : IsUnit K⟦prefixPivotSet j b.1, prefixPivotSet j b.1⟧ :=
          (incrementalCholeskyMat_mul_transpose_add_laplacianSchur hK (r := k) (j := j) hpiv b.1
            b.2.le).1
        have _ : Nonempty ((prefixPivotSet j b.1)ᶜ : Finset ι) := ⟨⟨j b, hm⟩⟩
        have hD_rcm := hK.schurComplement_isRateConstantMatrix (prefixPivotSet j b.1) hS_b
        have hne_ab : (⟨j a, ha⟩ : ((prefixPivotSet j b.1)ᶜ : Finset ι)) ≠ ⟨j b, hm⟩ :=
          fun h ↦ hab (hj_inj (congrArg Subtype.val h))
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
          (hD_rcm.isMetzler.offDiag hne_ab)
      · simp [ha]
  have hM := isNonsingularMMatrix_of_isLowerTriangular hCk_lt hZ hdiag
  have hinv_nn : Ck_SS⁻¹.IsEntrywiseNonneg := hM.inv_isEntrywiseNonneg
  have hπj_ne : ∀ a : Fin k, (π ∘ j) a ≠ 0 := fun a ↦ (hK.pi_pos (j a)).ne'
  have hCCT : Ck_SS * Ck_SSᵀ = (-(K.submatrix j j)) * Matrix.diagonal (π ∘ j) := by
    have h1 : piAdjoint (π ∘ j) (fun _ : Fin k ↦ 1) Ck_SS =
        Ck_SSᵀ * (Matrix.diagonal (π ∘ j))⁻¹ := by
      rw [piAdjoint_eq_diagonal_mul_inv hπj_ne, Matrix.diagonal_one, Matrix.one_mul]
    have hCk_prod' : Ck_SS * piAdjoint (π ∘ j) (fun _ ↦ 1) Ck_SS = (-K).submatrix j j :=
      hCk_prod
    rw [h1, ← Matrix.mul_assoc] at hCk_prod'
    have hm := congrArg (· * Matrix.diagonal (π ∘ j)) hCk_prod'
    rw [Matrix.mul_assoc, inv_diagonal_eq hπj_ne,
      diag_mul_diag_eq_one fun a ↦ inv_mul_cancel₀ (hπj_ne a), Matrix.mul_one] at hm
    simpa [Matrix.submatrix_neg] using hm
  have hπj_unit : IsUnit (Matrix.diagonal (π ∘ j)) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hπj_ne a).isUnit
  have hKjj_neg_unit : IsUnit (-(K.submatrix j j)) := by
    have hprod_unit : IsUnit ((-(K.submatrix j j)) * Matrix.diagonal (π ∘ j)) := by
      rw [← hCCT]; exact hM.isUnit.mul (Matrix.isUnit_iff_isUnit_det _ |>.mpr <| by
        rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
    have hinvD_unit : IsUnit (Matrix.diagonal (π ∘ j))⁻¹ := by
      rw [inv_diagonal_eq hπj_ne, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun a _ ↦ inv_ne_zero (hπj_ne a)).isUnit
    have h1 := hprod_unit.mul hinvD_unit
    rwa [Matrix.mul_assoc, inv_diagonal_eq hπj_ne,
      diag_mul_diag_eq_one fun a ↦ mul_inv_cancel₀ (hπj_ne a), Matrix.mul_one] at h1
  have hKjj_unit : IsUnit (K.submatrix j j) := by simpa using hKjj_neg_unit.neg
  have hnegK_inv : (-(K.submatrix j j))⁻¹ = -(K.submatrix j j)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKjj_unit)])
  have hinv_CCT : (Ck_SS * Ck_SSᵀ)⁻¹ = (Ck_SS⁻¹)ᵀ * Ck_SS⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hinv_eq : -(K.submatrix j j)⁻¹ =
      Matrix.diagonal (π ∘ j) * (Ck_SS⁻¹)ᵀ * Ck_SS⁻¹ := by
    have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp hπj_unit
    have hdetK := (Matrix.isUnit_iff_isUnit_det _).mp hKjj_neg_unit
    have hmul_inv : (-(K.submatrix j j) * Matrix.diagonal (π ∘ j))⁻¹ =
        (Matrix.diagonal (π ∘ j))⁻¹ * (-(K.submatrix j j))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (π ∘ j)),
        Matrix.mul_nonsing_inv _ hdetD, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetK]
    have hcc := congrArg (fun M ↦ Matrix.diagonal (π ∘ j) * M) (congrArg Inv.inv hCCT)
    rw [hinv_CCT, hmul_inv,
      ← Matrix.mul_assoc (Matrix.diagonal (π ∘ j)) (Matrix.diagonal (π ∘ j))⁻¹,
      Matrix.mul_nonsing_inv _ hdetD, Matrix.one_mul, hnegK_inv] at hcc
    simpa [Matrix.mul_assoc] using hcc.symm
  have hnegK_inv_nn : (-(K.submatrix j j)⁻¹).IsEntrywiseNonneg := by
    rw [hinv_eq]
    have hD_nn : (Matrix.diagonal (π ∘ j)).IsEntrywiseNonneg :=
      Matrix.IsEntrywiseNonneg.diagonal fun a ↦ (hK.pi_pos (j a)).le
    have hT_nn : (Ck_SS⁻¹)ᵀ.IsEntrywiseNonneg :=
      Matrix.isEntrywiseNonneg_iff.mpr fun a b ↦ hinv_nn.apply b a
    exact (hD_nn.mul hT_nn).mul hinv_nn
  exact ⟨hCk_lt, hdiag, hZ, hM, hinv_nn, hKjj_unit, hinv_eq, hnegK_inv_nn⟩

/-- **Cancellation-free Type A matrix-vector product (`main.tex:1174-1179`)**:
for any `S : Finset ι` with invertible `K_{SS}` and nonnegative initial vector `0 ≤ p`, every
building block `K_{ST}`, `K_{TS}`, `-K_{SS}⁻¹`, and `V_{TT, A}` is entrywise nonnegative,
`(V_A *ᵥ p)_T = V_{TT, A} *ᵥ (K_{TS} *ᵥ ((-K_{SS}⁻¹) *ᵥ p_S) + p_T) ≥ 0`,
`(V_A *ᵥ p)_S = (-K_{SS}⁻¹) *ᵥ (K_{ST} *ᵥ (V_A *ᵥ p)_T) ≥ 0`, and `∀ i, 0 ≤ (V_A *ᵥ p) i`. -/
theorem typeA_cancellation_free_signs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    K⟦S, Sᶜ⟧.IsEntrywiseNonneg ∧
      K⟦Sᶜ, S⟧.IsEntrywiseNonneg ∧
      (-K⟦S, S⟧⁻¹).IsEntrywiseNonneg ∧
      (rcmcVTT .typeA K S).IsEntrywiseNonneg ∧
      (∀ i : ι, 0 ≤ (rcmcMatrix .typeA K S *ᵥ p) i) ∧
      (fun j : (Sᶜ : Finset ι) ↦ (rcmcMatrix .typeA K S *ᵥ p) j.1) =
        rcmcVTT .typeA K S *ᵥ
          (K⟦Sᶜ, S⟧ *ᵥ ((-K⟦S, S⟧⁻¹) *ᵥ (fun i : S ↦ p i.1)) +
            (fun j : (Sᶜ : Finset ι) ↦ p j.1)) ∧
      (fun i : S ↦ (rcmcMatrix .typeA K S *ᵥ p) i.1) =
        (-K⟦S, S⟧⁻¹) *ᵥ
          (K⟦S, Sᶜ⟧ *ᵥ (fun j : (Sᶜ : Finset ι) ↦ (rcmcMatrix .typeA K S *ᵥ p) j.1)) := by
  have hST : K⟦S, Sᶜ⟧.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
    hK.isMetzler.offDiag fun h ↦ Finset.mem_compl.mp j.2 (h ▸ i.2)
  have hTS : K⟦Sᶜ, S⟧.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
    hK.isMetzler.offDiag fun h ↦ Finset.mem_compl.mp i.2 (h ▸ j.2)
  have hKss_nn : (-K⟦S, S⟧⁻¹).IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun r c ↦
    neg_nonneg.mpr (hK.submatrix_inv_nonpos_of_isUnit Subtype.val_injective hS r c)
  have hVTT_nn : (rcmcVTT .typeA K S).IsEntrywiseNonneg := by
    rw [rcmcVTT_typeA]
    exact Matrix.IsEntrywiseNonneg.diagonal fun j ↦ inv_nonneg.mpr (colSum_rcmcM_pos hK hS j).le
  have hVp_nn : ∀ i : ι, 0 ≤ (rcmcMatrix .typeA K S *ᵥ p) i :=
    (rcmcMatrix_typeA_isEntrywiseNonneg hK hS).mulVec_nonneg hp
  have hT_eq : (fun j : (Sᶜ : Finset ι) ↦ (rcmcMatrix .typeA K S *ᵥ p) j.1) =
      rcmcVTT .typeA K S *ᵥ
        (K⟦Sᶜ, S⟧ *ᵥ ((-K⟦S, S⟧⁻¹) *ᵥ (fun i : S ↦ p i.1)) +
          (fun j : (Sᶜ : Finset ι) ↦ p j.1)) := by
    have hV_sub : (rcmcMatrix .typeA K S).submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id =
        rcmcVTT .typeA K S * rcmcOmega K S := by
      rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint .typeA S]
      change (piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix
        (Subtype.val : (Sᶜ : Finset ι) → ι) id * rcmcVTT .typeA K S * rcmcOmega K S = _
      rw [(piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S).2, Matrix.one_mul]
    ext j
    have hj : (rcmcMatrix .typeA K S *ᵥ p) j.1 =
        ((rcmcMatrix .typeA K S).submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) id *ᵥ p) j := rfl
    rw [hj, hV_sub, ← Matrix.mulVec_mulVec, rcmcOmega_mulVec]
    congr 1; ext r
    simp only [Pi.add_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
  have hS_eq : (fun i : S ↦ (rcmcMatrix .typeA K S *ᵥ p) i.1) =
      (-K⟦S, S⟧⁻¹) *ᵥ
        (K⟦S, Sᶜ⟧ *ᵥ (fun j : (Sᶜ : Finset ι) ↦ (rcmcMatrix .typeA K S *ᵥ p) j.1)) := by
    have hmem := (mem_qssaSubspace_iff_submatrix_eq hS _).mp
      (rcmcMatrix_mulVec_mem_qssaSubspace hK .typeA hS p)
    simpa [Matrix.neg_mulVec] using hmem
  exact ⟨hST, hTS, hKss_nn, hVTT_nn, hVp_nn, hT_eq, hS_eq⟩

/-- **Stable diagonal Schur update (`eq:unstable-diagonal`, `eq:stable-diagonal`,
`main.tex:1187-1200`)**:
at each elimination step from `D = schurComplement K S` (`j : (Sᶜ : Finset ι)` with `D_{jj} < 0`)
to `D' = schurComplement K (insert j.1 S)`, the unstable formula `D u' u' - D u' j * D j u' / D j j`
subtracts two nonpositive numbers (`D u' u' ≤ 0`, `D u' j * D j u' / D j j ≤ 0`), whereas `D' u u`
equals the negated nonnegative off-diagonal column sum `-∑ k ∈ Finset.univ.erase u, D' k u`. -/
theorem stable_diagonal_schur_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) {j : (Sᶜ : Finset ι)} (hjj : schurComplement K S j j < 0)
    (u : ↥((insert j.1 S)ᶜ : Finset ι)) :
    let D := schurComplement K S
    let D' := schurComplement K (insert j.1 S)
    let u' := (insertComplEquiv S j.2 u).1
    D u' u' ≤ 0 ∧
      D u' j * D j u' / D j j ≤ 0 ∧
      D' u u = D u' u' - D u' j * D j u' / D j j ∧
      D' u u = -∑ k ∈ Finset.univ.erase u, D' k u ∧
      (∀ k : ↥((insert j.1 S)ᶜ : Finset ι), k ≠ u → 0 ≤ D' k u) := by
  intro D D' u'
  have _ : Nonempty (Sᶜ : Finset ι) := ⟨j⟩
  have _ : Nonempty ↥((insert j.1 S)ᶜ : Finset ι) := ⟨u⟩
  have hD := hK.schurComplement_isRateConstantMatrix S hS
  have hins : IsUnit K⟦insert j.1 S, insert j.1 S⟧ :=
    isUnit_subblock_insert_of_pivot_ne_zero hS j.2 hjj.ne
  have hD' := hK.schurComplement_isRateConstantMatrix (insert j.1 S) hins
  have huj : u' ≠ j := fun h ↦
    (Finset.mem_compl.mp (insertComplEquiv S j.2 u).2) (Finset.mem_singleton.mpr h)
  have hquot : D u' j * D j u' / D j j ≤ 0 := div_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hD.isMetzler.offDiag huj) (hD.isMetzler.offDiag huj.symm)) hjj.le
  have hstep : D' u u = D u' u' - D u' j * D j u' / D j j := by
    change schurComplement K (insert j.1 S) u u = _
    rw [← improvedUpdateD_eq_schurComplement_insert hS j.2 hjj.ne, Matrix.submatrix_apply,
      improvedUpdateD_apply]
  have hcol : D' u u + ∑ k ∈ Finset.univ.erase u, D' k u = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ D' k u) (Finset.mem_univ u)]
    exact hD'.colSum_eq_zero u
  exact ⟨hD.diag_nonpos u', hquot, hstep, eq_neg_of_add_eq_zero_left hcol,
    fun k hku ↦ hD'.isMetzler.offDiag hku⟩

end NumericalStabilization

/-! ### 2. Gershgorin Reference Time & Linear-System Reduction (§5.3) -/

section GershgorinReferenceTime

/-- **Gershgorin bounds on spectral parameters (`main.tex:1206-1219`)**:
`D.perronRoot ≤ D.gershgorinSpectralBound` unconditionally and
`K⟦S, S⟧.invGershgorinBound ≤ minAbsEig K⟦S, S⟧` when `S.Nonempty`. -/
theorem gershgorin_spectral_bounds_of_subblock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (S : Finset ι) :
    (schurComplement K S).perronRoot ≤ (schurComplement K S).gershgorinSpectralBound ∧
      (S.Nonempty → K⟦S, S⟧.invGershgorinBound ≤ minAbsEig K⟦S, S⟧) :=
  ⟨Matrix.perronRoot_le_gershgorinSpectralBound _, fun hne ↦
    let _ : Nonempty S := hne.to_subtype
    invGershgorinBound_le_minAbsEig K⟦S, S⟧⟩

/-- Positivity of `rcmcRefTimeGershgorin K S` whenever `S.Nonempty`, `K_{SS}` is invertible, and
`schurComplement K S ≠ 0`. -/
theorem rcmcRefTimeGershgorin_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {S : Finset ι} (hne : S.Nonempty) (hS : IsUnit K⟦S, S⟧)
    (hD_ne : schurComplement K S ≠ 0) :
    0 < (schurComplement K S).gershgorinSpectralBound ∧
      0 < K⟦S, S⟧.invGershgorinBound ∧
      0 < rcmcRefTimeGershgorin K S := by
  let _ : Nonempty S := hne.to_subtype
  have ha : 0 < (schurComplement K S).gershgorinSpectralBound :=
    Matrix.gershgorinSpectralBound_pos hD_ne
  have hb : 0 < K⟦S, S⟧.invGershgorinBound := Matrix.invGershgorinBound_pos_of_isUnit hS
  rw [rcmcRefTimeGershgorin_def]
  exact ⟨ha, hb, optimalTime_pos ha hb⟩

/-- **Linear-system evaluation of `σ̂(K_{SS})` and `t^{(k)}_{gershgorin}` (`main.tex:1220-1226`,
repaired with minus signs)**: for `S.Nonempty` and invertible `K_{SS}`, `(-K_{SS})` is a
nonsingular M-matrix, there exist unique positive solutions `u` and `v` to `K_{SS} *ᵥ u = -1` and
`v ᵥ* K_{SS} = -1`, and `σ̂(K_{SS}) = (min (sup' u) (sup' v))⁻¹`. -/
theorem gershgorin_linear_system_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {S : Finset ι}
    (hne : S.Nonempty) (hS : IsUnit K⟦S, S⟧) :
    let _ : Nonempty S := hne.to_subtype
    (-K⟦S, S⟧).IsNonsingularMMatrix ∧
      (∃! u : S → ℝ, K⟦S, S⟧ *ᵥ u = -1 ∧ ∀ i : S, 0 < u i) ∧
      (∃! v : S → ℝ, v ᵥ* K⟦S, S⟧ = -1 ∧ ∀ j : S, 0 < v j) ∧
      ∀ (u v : S → ℝ), K⟦S, S⟧ *ᵥ u = -1 → v ᵥ* K⟦S, S⟧ = -1 →
        (K⟦S, S⟧⁻¹).gershgorinSpectralBound =
            min (Finset.univ.sup' Finset.univ_nonempty u)
              (Finset.univ.sup' Finset.univ_nonempty v) ∧
          K⟦S, S⟧.invGershgorinBound =
            (min (Finset.univ.sup' Finset.univ_nonempty u)
              (Finset.univ.sup' Finset.univ_nonempty v))⁻¹ ∧
          rcmcRefTimeGershgorin K S =
            optimalTime (schurComplement K S).gershgorinSpectralBound
              (min (Finset.univ.sup' Finset.univ_nonempty u)
                (Finset.univ.sup' Finset.univ_nonempty v))⁻¹ := by
  let _ : Nonempty S := hne.to_subtype
  have hM : (-K⟦S, S⟧).IsNonsingularMMatrix :=
    hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hS
  refine ⟨hM, Matrix.exists_pos_mulVec_eq_neg_one_of_neg_isNonsingularMMatrix hM,
    Matrix.exists_pos_vecMul_eq_neg_one_of_neg_isNonsingularMMatrix hM, fun u v hu hv ↦ ?_⟩
  have h1 := Matrix.gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix hM hu hv
  have h2 := Matrix.invGershgorinBound_eq_inv_min_sup'_of_neg_isNonsingularMMatrix hM hu hv
  exact ⟨h1, h2, by rw [rcmcRefTimeGershgorin_def, h2]⟩

end GershgorinReferenceTime

/-! ### 3. Steady-State Selection and MAP Inference for DPPs (Supplement §E) -/

section DPPMapInference

/-- **Determinant Schur factorization (`supplement.tex:588`)**:
`K.det = K.principalMinor S * (schurComplement K S).det` whenever `K_{SS}` is invertible. -/
theorem det_eq_principalMinor_mul_det_schurComplement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    K.det = K.principalMinor S * (schurComplement K S).det := by
  rw [schurComplement_def]; exact Matrix.det_eq_principalMinor_mul_det_finsetSchurComplement K S hS

/-- **Grounded graph-Laplacian positive definiteness (`supplement.tex:590`)**: when `(-K)` is an
almost non-singular M-matrix, every proper principal subblock `(graphLaplacian K π)⟦U, U⟧`
(`U ≠ Finset.univ`) is symmetric positive definite. -/
theorem IsRateConstantMatrix.graphLaplacian_submatrix_posDef_of_ne_univ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (halm : (-K).IsAlmostNonsingularMMatrix) {U : Finset ι} (hU : U ≠ Finset.univ) :
    (graphLaplacian K π)⟦U, U⟧.PosDef := by
  have hU_unit := hK.isUnit_submatrix_of_isAlmostNonsingularMMatrix halm hU
  have hπU : ∀ x : U, 0 < (π ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1
  have hPiPos : IsPiPosDef (π ∘ Subtype.val) (-K⟦U, U⟧) :=
    (isPiNegDef_def _ _).mp (hK.isPiNegDef_submatrix_of_isUnit hU_unit)
  have hPD := (isPiPosDef_iff_posDef_mul_diagonal hπU (-K⟦U, U⟧)).mp hPiPos
  have heq : (-K⟦U, U⟧) * Matrix.diagonal (π ∘ Subtype.val) = (graphLaplacian K π)⟦U, U⟧ := by
    ext r c; simp [graphLaplacian_def, Matrix.mul_diagonal]
  rwa [heq] at hPD

/-- **Log-determinant shift identity (`eq:logdet-KSS`, `supplement.tex:593`)**:
for any proper subset `U ≠ Finset.univ` under `(-K).IsAlmostNonsingularMMatrix` and `S ⊆ U`,
`K.logPrincipalMinor S = (graphLaplacian K π).logPrincipalMinor S - ∑ i ∈ S, Real.log (π i)`. -/
theorem IsRateConstantMatrix.logPrincipalMinor_eq_graphLaplacian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (halm : (-K).IsAlmostNonsingularMMatrix) {U : Finset ι} (hU : U ≠ Finset.univ)
    {S : Finset ι} (hSU : S ⊆ U) :
    K.logPrincipalMinor S =
      (graphLaplacian K π).logPrincipalMinor S - ∑ i ∈ S, Real.log (π i) := by
  have hPD := hK.graphLaplacian_submatrix_posDef_of_ne_univ halm hU
  have hrec : -(graphLaplacian K π * Matrix.diagonal (fun i ↦ (π i)⁻¹)) = K := by
    rw [← rateMatrixOfLaplacian_def]; exact rateMatrixOfLaplacian_graphLaplacian hK.pi_ne_zero
  have hid := Matrix.logPrincipalMinor_neg_mul_diagonal_inv_eq hPD
    (fun i _ ↦ hK.pi_pos i) hSU
  rwa [hrec] at hid

/-- **Restricted DPP submodularity (`supplement.tex:596-598`)**: when `(-K)` is an almost
non-singular M-matrix, for any proper subset `U ≠ Finset.univ`,
`S ↦ K.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)` is `TauCeti.IsSubmodular`
on `Finset U`, with union–intersection inequality and diminishing marginal returns for subsets
of `U`. -/
theorem IsRateConstantMatrix.isSubmodular_logPrincipalMinor_subblock {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (halm : (-K).IsAlmostNonsingularMMatrix) {U : Finset ι} (hU : U ≠ Finset.univ) :
    TauCeti.IsSubmodular (fun S : Finset U ↦
      K.logPrincipalMinor (S.map ⟨Subtype.val, Subtype.val_injective⟩)) ∧
      (∀ X Y : Finset ι, X ⊆ U → Y ⊆ U →
        K.logPrincipalMinor (X ∪ Y) + K.logPrincipalMinor (X ∩ Y) ≤
          K.logPrincipalMinor X + K.logPrincipalMinor Y) ∧
      (∀ X Y : Finset ι, ∀ i : ι, X ⊆ Y → Y ⊆ U → i ∈ U → i ∉ Y →
        K.logPrincipalMinor (insert i Y) - K.logPrincipalMinor Y ≤
          K.logPrincipalMinor (insert i X) - K.logPrincipalMinor X) := by
  have hPD := hK.graphLaplacian_submatrix_posDef_of_ne_univ halm hU
  have hrec : -(graphLaplacian K π * Matrix.diagonal (fun i ↦ (π i)⁻¹)) = K := by
    rw [← rateMatrixOfLaplacian_def]; exact rateMatrixOfLaplacian_graphLaplacian hK.pi_ne_zero
  have hsub := Matrix.isSubmodular_logPrincipalMinor_neg_mul_diagonal_inv_subblock hPD
    (fun i _ ↦ hK.pi_pos i)
  have huni : ∀ X Y : Finset ι, X ⊆ U → Y ⊆ U →
      K.logPrincipalMinor (X ∪ Y) + K.logPrincipalMinor (X ∩ Y) ≤
        K.logPrincipalMinor X + K.logPrincipalMinor Y := fun X Y hX hY ↦ by
    have h := Matrix.logPrincipalMinor_neg_mul_diagonal_inv_union_add_inter_le hPD
      (fun i _ ↦ hK.pi_pos i) hX hY
    rwa [hrec] at h
  rw [hrec] at hsub
  refine ⟨hsub, huni, fun X Y i hXY hYU hiU hiY ↦ ?_⟩
  have hX_ins : insert i X ⊆ U := Finset.insert_subset hiU (hXY.trans hYU)
  have h := huni (insert i X) Y hX_ins hYU
  have hu_eq : insert i X ∪ Y = insert i Y := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hXY]
  have hi_eq : insert i X ∩ Y = X := by
    rw [Finset.insert_inter_of_notMem hiY, Finset.inter_eq_left.mpr hXY]
  rw [hu_eq, hi_eq] at h; linarith

/-- **Greedy marginal gain equals `Real.log |D_{jj}|` (`supplement.tex:600-608`)**:
if `K_{SS}` is invertible and `j ∈ Sᶜ` has nonzero Schur pivot `D_{jj} ≠ 0`, then
`K.logPrincipalMinor (insert j.1 S) - K.logPrincipalMinor S = Real.log |schurComplement K S j j|`.
-/
theorem logPrincipalMinor_insert_sub_eq_log_abs_schurComplement {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {j : (Sᶜ : Finset ι)} (hpiv : schurComplement K S j j ≠ 0) :
    K.logPrincipalMinor (insert j.1 S) - K.logPrincipalMinor S =
      Real.log |schurComplement K S j j| := by
  have hpiv_eq : schurComplement K S j j =
      K j.1 j.1 - (fun s : S ↦ K j.1 s) ⬝ᵥ (K⟦S, S⟧⁻¹ *ᵥ (fun s : S ↦ K s j.1)) := by
    rw [schurComplement_def, Matrix.finsetSchurComplement_apply]
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg (K j.1 j.1 - ·) (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_)
    change K j.1 _ * K⟦S, S⟧⁻¹ _ _ * K _ j.1 = _; ring
  rw [hpiv_eq] at hpiv ⊢
  exact Matrix.logPrincipalMinor_insert_sub_eq_log_abs_schur K (Finset.mem_compl.mp j.2) hS hpiv

/-- **Greedy algorithm equivalence (`supplement.tex:600-609`)**:
when `(-K)` is an almost non-singular M-matrix and `|Sᶜ| ≥ 2` (`(Sᶜ : Finset ι).Nontrivial`),
every candidate `i : (Sᶜ : Finset ι)` satisfies `D_{ii} < 0` and `insert i.1 S ≠ Finset.univ`,
so `j₀` maximizes `|D_{jj}|` in Algorithm 1 if and only if `j₀` maximizes the DPP log-determinant
marginal gain `K.logPrincipalMinor (insert j.1 S) - K.logPrincipalMinor S`. -/
theorem greedy_argmax_abs_diag_iff_argmax_logPrincipalMinor_gain {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (halm : (-K).IsAlmostNonsingularMMatrix) {S : Finset ι} (hnt : (Sᶜ : Finset ι).Nontrivial)
    (j₀ : (Sᶜ : Finset ι)) :
    (∀ i : (Sᶜ : Finset ι), |schurComplement K S i i| ≤ |schurComplement K S j₀ j₀|) ↔
      (∀ i : (Sᶜ : Finset ι),
        K.logPrincipalMinor (insert i.1 S) - K.logPrincipalMinor S ≤
          K.logPrincipalMinor (insert j₀.1 S) - K.logPrincipalMinor S) := by
  have hSne : S ≠ Finset.univ := fun h ↦ by
    have hE : (Sᶜ : Finset ι) = ∅ := by rw [h, Finset.compl_univ]
    obtain ⟨a, ha, b, _, hab⟩ := hnt
    rw [hE] at ha; exact Finset.notMem_empty a ha
  have hS : IsUnit K⟦S, S⟧ := hK.isUnit_submatrix_of_isAlmostNonsingularMMatrix halm hSne
  have hpiv_neg (i : (Sᶜ : Finset ι)) : schurComplement K S i i < 0 := by
    have hins_ne : insert i.1 S ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hnt
      have ha' : a ∈ insert i.1 S := huniv ▸ Finset.mem_univ a
      have hb' : b ∈ insert i.1 S := huniv ▸ Finset.mem_univ b
      rcases Finset.mem_insert.mp ha' with rfl | haS
      · rcases Finset.mem_insert.mp hb' with rfl | hbS
        · exact hab rfl
        · exact Finset.mem_compl.mp hb hbS
      · exact Finset.mem_compl.mp ha haS
    have hins_unit : IsUnit K⟦insert i.1 S, insert i.1 S⟧ :=
      hK.isUnit_submatrix_of_isAlmostNonsingularMMatrix halm hins_ne
    have hdet_eq : K.principalMinor (insert i.1 S) =
        K.principalMinor S * schurComplement K S i i := by
      rw [Matrix.principalMinor_insert_eq_mul_schur K (Finset.mem_compl.mp i.2) hS]
      congr 1
      rw [schurComplement_def, Matrix.finsetSchurComplement_apply]
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congrArg (K i.1 i.1 - ·) (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_)
      simp only [Matrix.submatrix_apply]; ring
    have hpiv_ne : schurComplement K S i i ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdet_eq
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hins_unit).ne_zero
        ((Matrix.principalMinor_def K (insert i.1 S)).symm.trans hdet_eq)
    have _ : Nonempty (Sᶜ : Finset ι) := ⟨i⟩
    exact lt_of_le_of_ne ((hK.schurComplement_isRateConstantMatrix S hS).diag_nonpos i) hpiv_ne
  have hgain (i : (Sᶜ : Finset ι)) :
      K.logPrincipalMinor (insert i.1 S) - K.logPrincipalMinor S =
        Real.log |schurComplement K S i i| :=
    logPrincipalMinor_insert_sub_eq_log_abs_schurComplement K hS (hpiv_neg i).ne
  simp_rw [hgain]
  exact forall_congr' fun i ↦ (Real.log_le_log_iff (abs_pos.mpr (hpiv_neg i).ne)
    (abs_pos.mpr (hpiv_neg j₀).ne)).symm

end DPPMapInference

/-! ### 4. Concrete `Fin 3` Positive Witness -/

section Witness

/-- Concrete `Fin 3` positive witness verifying §5.2 Cholesky M-matrix sign stability,
cancellation-free Type A multiplication, stable diagonal update, §5.3 Gershgorin linear-system
reduction `σ̂(K_{SS}) = (min (sup' u) (sup' v))⁻¹`, and §E DPP MAP greedy equivalence on
`K = !![-9, 3, 1; 6, -6, 2; 3, 3, -3]`, `π = ![1 / 6, 1 / 3, 1 / 2]`, `S = {0}`. -/
theorem stabilizationAndDPP_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
    let S : Finset (Fin 3) := {0}
    let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
    let j : Fin 1 → Fin 3 := fun t ↦ σ ⟨t.1, by omega⟩
    let C1_SS : Matrix (Fin 1) (Fin 1) ℝ := (incrementalCholeskyMat K π j le_rfl).submatrix j id
    let p : Fin 3 → ℝ := ![1, 0, 0]
    let u : S → ℝ := fun _ ↦ 1 / 9
    IsRateConstantMatrix K π ∧
      (-K).IsAlmostNonsingularMMatrix ∧
      IsUnit K⟦S, S⟧ ∧
      C1_SS.IsNonsingularMMatrix ∧
      C1_SS⁻¹.IsEntrywiseNonneg ∧
      -(K.submatrix j j)⁻¹ = Matrix.diagonal (π ∘ j) * (C1_SS⁻¹)ᵀ * C1_SS⁻¹ ∧
      (∀ i : Fin 3, 0 ≤ (rcmcMatrix .typeA K S *ᵥ p) i) ∧
      rcmcMatrix .typeA K S *ᵥ p = ![1 / 5, 1 / 2, 3 / 10] ∧
      K⟦S, S⟧ *ᵥ u = -1 ∧
      u ᵥ* K⟦S, S⟧ = -1 ∧
      K⟦S, S⟧.invGershgorinBound = 9 ∧
      (schurComplement K S).gershgorinSpectralBound = 20 / 3 ∧
      rcmcRefTimeGershgorin K S = optimalTime (20 / 3) 9 ∧
      ((graphLaplacian K π)⟦({0, 1} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3))⟧).PosDef ∧
      (∀ i : (Sᶜ : Finset (Fin 3)), |schurComplement K S i i| ≤
        |schurComplement K S ⟨1, by decide⟩ ⟨1, by decide⟩|) ∧
      (∀ i : (Sᶜ : Finset (Fin 3)),
        K.logPrincipalMinor (insert i.1 S) - K.logPrincipalMinor S ≤
          K.logPrincipalMinor (insert (1 : Fin 3) S) - K.logPrincipalMinor S) := by
  dsimp only
  let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
  let S : Finset (Fin 3) := {0}
  let σ : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
  let j : Fin 1 → Fin 3 := fun t ↦ σ ⟨t.1, by omega⟩
  let C1_SS : Matrix (Fin 1) (Fin 1) ℝ := (incrementalCholeskyMat K π j le_rfl).submatrix j id
  let p : Fin 3 → ℝ := ![1, 0, 0]
  let u : S → ℝ := fun _ ↦ 1 / 9
  have hK : IsRateConstantMatrix K π := by
    refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun a b hab ↦ ?_,
      fun b ↦ by fin_cases b <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun a ↦ by fin_cases a <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [K, π] <;> norm_num⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [K]
  have hZ : (-K).IsZMatrix := hK.neg_isMMatrix.isZMatrix
  have hIrr : (-K).IsBlockIrreducible := by
    refine Matrix.isBlockIrreducible_iff.mpr ⟨⟨0⟩, fun hred ↦ ?_⟩
    obtain ⟨s, hs, hs_ne, hzero⟩ := (Matrix.isBlockReducible_iff).mp hred
    rcases (Finset.mem_univ (0 : Fin 3)) with _
    have hpos (a b : Fin 3) (ha : a ∉ s) (hb : b ∈ s) : K a b = 0 := by
      have hz := hzero a ha b hb; simpa using hz
    obtain ⟨a₀, ha₀⟩ := hs
    have hnot : ∃ b : Fin 3, b ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨b₀, hb₀⟩ := hnot
    fin_cases a₀ <;> fin_cases b₀
    · exact hb₀ ha₀
    · have h1 := hpos 1 0 hb₀ ha₀; norm_num [K] at h1
    · have h2 := hpos 2 0 hb₀ ha₀; norm_num [K] at h2
    · have h0 := hpos 0 1 hb₀ ha₀; norm_num [K] at h0
    · exact hb₀ ha₀
    · have h2 := hpos 2 1 hb₀ ha₀; norm_num [K] at h2
    · have h0 := hpos 0 2 hb₀ ha₀; norm_num [K] at h0
    · have h1 := hpos 1 2 hb₀ ha₀; norm_num [K] at h1
    · exact hb₀ ha₀
  have halm : (-K).IsAlmostNonsingularMMatrix :=
    ((Matrix.IsZMatrix.isAlmostNonsingularMMatrix_and_det_eq_zero_iff hZ).mpr
      ⟨hIrr, π, hK.pi_pos, by rw [Matrix.neg_mulVec, hK.mulVec_pi_eq_zero, neg_zero]⟩).1
  · have _ : Nonempty S := ⟨⟨0, by decide⟩⟩
    have hS : IsUnit K⟦S, S⟧ :=
      hK.isUnit_submatrix_of_isAlmostNonsingularMMatrix halm (by decide)
    have hk1 : (1 : ℕ) ≤ Fintype.card (Fin 3) := by decide
    have hpiv : ∀ m : Fin 1,
        let jm := σ ⟨m.1, m.2.trans_le hk1⟩
        ∃ hm : jm ∈ ((prefixPivotSet (fun t : Fin 1 ↦ σ ⟨t.1, t.2.trans_le hk1⟩) m.1)ᶜ :
            Finset (Fin 3)),
          schurComplement K (prefixPivotSet (fun t : Fin 1 ↦ σ ⟨t.1, t.2.trans_le hk1⟩) m.1)
            ⟨jm, hm⟩ ⟨jm, hm⟩ < 0 := by
      intro m; fin_cases m
      refine ⟨by rw [prefixPivotSet_zero]; exact Finset.mem_compl.mpr (Finset.notMem_empty _), ?_⟩
      have hD_empty (T : Finset (Fin 3)) (hT : T = ∅) (a b : (Tᶜ : Finset (Fin 3))) :
          schurComplement K T a b = K a.1 b.1 := by
        subst hT; rw [schurComplement_def, Matrix.finsetSchurComplement_empty]; rfl
      rw [hD_empty _ (prefixPivotSet_zero _)]; norm_num [σ, K]
    obtain ⟨_, _, _, hCM, hCinv_nn, _, hinv_eq, _⟩ :=
      incrementalCholesky_subblock_mmatrix_and_inv_nonneg hK σ hk1 hpiv
    have hp_nn : ∀ i : Fin 3, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
    obtain ⟨_, _, _, _, hVp_nn, _, _⟩ := typeA_cancellation_free_signs hK hS hp_nn
    let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
    have huniqS (x : S) : x = i0 := Subtype.ext (Finset.mem_singleton.mp x.2)
    have hsumS (f : S → ℝ) : (∑ x : S, f x) = f i0 :=
      Finset.sum_eq_single i0 (fun x _ hx ↦ absurd (huniqS x) hx)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hKu : K⟦S, S⟧ *ᵥ u = -1 := by
      ext x; rw [huniqS x]
      simp only [Matrix.mulVec, dotProduct, hsumS, i0, u, Matrix.submatrix_apply, Pi.neg_apply,
        Pi.one_apply]
      change K 0 0 * (1 / 9) = -1; norm_num [K]
    have huK : u ᵥ* K⟦S, S⟧ = -1 := by
      ext x; rw [huniqS x]
      simp only [Matrix.vecMul, dotProduct, hsumS, i0, u, Matrix.submatrix_apply, Pi.neg_apply,
        Pi.one_apply]
      change (1 / 9) * K 0 0 = -1; norm_num [K]
    obtain ⟨_, _, _, hred⟩ := gershgorin_linear_system_reduction hK ⟨0, by decide⟩ hS
    obtain ⟨_, hinvG, htG⟩ := hred u u hKu huK
    have hsup_u : Finset.univ.sup' Finset.univ_nonempty u = 1 / 9 := by
      refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) ?_
      exact Finset.le_sup' (f := u) (Finset.mem_univ i0)
    rw [hsup_u, min_self] at hinvG htG
    have hinvG9 : K⟦S, S⟧.invGershgorinBound = 9 := by rw [hinvG]; norm_num
    let j1 : (Sᶜ : Finset (Fin 3)) := ⟨1, by decide⟩
    let j2 : (Sᶜ : Finset (Fin 3)) := ⟨2, by decide⟩
    have hi0 : i0.1 = 0 := rfl
    have hj1 : j1.1 = 1 := rfl
    have hj2 : j2.1 = 2 := rfl
    have hKss_inv : K⟦S, S⟧⁻¹ i0 i0 = -1 / 9 := by
      have hm := congrFun (congrFun (Matrix.mul_nonsing_inv K⟦S, S⟧
        ((Matrix.isUnit_iff_isUnit_det _).mp hS)) i0) i0
      rw [Matrix.mul_apply, hsumS, Matrix.one_apply_eq] at hm
      have hK00 : K⟦S, S⟧ i0 i0 = -9 := by
        simp only [Matrix.submatrix_apply, hi0]; norm_num [K]
      rw [hK00] at hm; linarith
    have hD_vals : schurComplement K S j1 j1 = -4 ∧ schurComplement K S j1 j2 = 8 / 3 ∧
        schurComplement K S j2 j1 = 4 ∧ schurComplement K S j2 j2 = -8 / 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · rw [schurComplement_def, Matrix.finsetSchurComplement_apply]
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, hsumS, hKss_inv, hi0]
          try rw [hj1]
          try rw [hj2]
          norm_num [K]
    have _ : Nonempty (Sᶜ : Finset (Fin 3)) := ⟨j1⟩
    have hunivT : (Finset.univ : Finset (Sᶜ : Finset (Fin 3))) = {j1, j2} := by decide
    have hj12 : j1 ≠ j2 := by decide
    have hsumT (f : (Sᶜ : Finset (Fin 3)) → ℝ) :
        (∑ x : (Sᶜ : Finset (Fin 3)), f x) = f j1 + f j2 := by
      rw [hunivT, Finset.sum_pair hj12]
    have hrowD : Finset.univ.sup' Finset.univ_nonempty
        (fun a : (Sᶜ : Finset (Fin 3)) ↦ ∑ b, ‖schurComplement K S a b‖) = 20 / 3 := by
      refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
      · rcases a with ⟨a, ha⟩; fin_cases a
        · exact absurd ha (by decide)
        · rw [hunivT, Finset.sum_pair hj12]
          change |schurComplement K S j1 j1| + |schurComplement K S j1 j2| ≤ 20 / 3
          rw [hD_vals.1, hD_vals.2.1]; norm_num
        · rw [hunivT, Finset.sum_pair hj12]
          change |schurComplement K S j2 j1| + |schurComplement K S j2 j2| ≤ 20 / 3
          rw [hD_vals.2.2.1, hD_vals.2.2.2]; norm_num
      · refine le_trans ?_ (Finset.le_sup' (f := fun a : (Sᶜ : Finset (Fin 3)) ↦
            ∑ b, ‖schurComplement K S a b‖) (Finset.mem_univ j1))
        rw [hunivT, Finset.sum_pair hj12]
        change 20 / 3 ≤ |schurComplement K S j1 j1| + |schurComplement K S j1 j2|
        rw [hD_vals.1, hD_vals.2.1]; norm_num
    have hcolD : Finset.univ.sup' Finset.univ_nonempty
        (fun b : (Sᶜ : Finset (Fin 3)) ↦ ∑ a, ‖schurComplement K S a b‖) = 8 := by
      refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
      · rcases b with ⟨b, hb⟩; fin_cases b
        · exact absurd hb (by decide)
        · rw [hunivT, Finset.sum_pair hj12]
          change |schurComplement K S j1 j1| + |schurComplement K S j2 j1| ≤ 8
          rw [hD_vals.1, hD_vals.2.2.1]; norm_num
        · rw [hunivT, Finset.sum_pair hj12]
          change |schurComplement K S j1 j2| + |schurComplement K S j2 j2| ≤ 8
          rw [hD_vals.2.1, hD_vals.2.2.2]; norm_num
      · refine le_trans ?_ (Finset.le_sup' (f := fun b : (Sᶜ : Finset (Fin 3)) ↦
            ∑ a, ‖schurComplement K S a b‖) (Finset.mem_univ j1))
        rw [hunivT, Finset.sum_pair hj12]
        change 8 ≤ |schurComplement K S j1 j1| + |schurComplement K S j2 j1|
        rw [hD_vals.1, hD_vals.2.2.1]; norm_num
    have hD_gersh : (schurComplement K S).gershgorinSpectralBound = 20 / 3 := by
      rw [Matrix.gershgorinSpectralBound_eq, hrowD, hcolD]; norm_num
    have hM_vals : rcmcM K S j1 j1 = 11 / 9 ∧ rcmcM K S j1 j2 = 2 / 27 ∧
        rcmcM K S j2 j1 = 1 / 9 ∧ rcmcM K S j2 j2 = 28 / 27 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · rw [rcmcM_def]
          simp only [Matrix.add_apply, Matrix.mul_apply, hsumS, hKss_inv, Matrix.submatrix_apply,
            hi0]
          try rw [hj1]
          try rw [hj2]
          norm_num [Matrix.one_apply, K, hj12, hj12.symm]
    have hVTT_vals : rcmcVTT .typeA K S j1 j1 = 3 / 4 ∧ rcmcVTT .typeA K S j2 j2 = 9 / 10 := by
      refine ⟨?_, ?_⟩
      · rw [rcmcVTT_typeA, Matrix.diagonal_apply_eq, hunivT, Finset.sum_pair hj12,
          hM_vals.1, hM_vals.2.2.1]
        norm_num
      · rw [rcmcVTT_typeA, Matrix.diagonal_apply_eq, hunivT, Finset.sum_pair hj12,
          hM_vals.2.1, hM_vals.2.2.2]
        norm_num
    obtain ⟨_, _, _, _, hVp_nn, hVp_T, hVp_S⟩ := typeA_cancellation_free_signs hK hS hp_nn
    have hVp1 : (rcmcMatrix .typeA K S *ᵥ p) 1 = 1 / 2 := by
      have h1 := congrFun hVp_T j1
      simp only [Matrix.mulVec, dotProduct, hsumS, hsumT, rcmcVTT_typeA, Matrix.diagonal_apply,
        hj12, ↓reduceIte, zero_mul, add_zero, Matrix.neg_apply, hKss_inv,
        Matrix.submatrix_apply, Pi.add_apply, hM_vals.1, hM_vals.2.2.1, hi0, hj1] at h1
      rw [Matrix.mulVec, dotProduct, h1]; norm_num [K, p]
    have hVp2 : (rcmcMatrix .typeA K S *ᵥ p) 2 = 3 / 10 := by
      have h2 := congrFun hVp_T j2
      simp only [Matrix.mulVec, dotProduct, hsumS, hsumT, rcmcVTT_typeA, Matrix.diagonal_apply,
        hj12.symm, ↓reduceIte, zero_mul, zero_add, Matrix.neg_apply, hKss_inv,
        Matrix.submatrix_apply, Pi.add_apply, hM_vals.2.1, hM_vals.2.2.2, hi0, hj2] at h2
      rw [Matrix.mulVec, dotProduct, h2]; norm_num [K, p]
    have hVp0 : (rcmcMatrix .typeA K S *ᵥ p) 0 = 1 / 5 := by
      have h0 := congrFun hVp_S i0
      conv_rhs at h0 =>
        rw [Matrix.mulVec, dotProduct, hsumS, Matrix.neg_apply, hKss_inv,
          Matrix.mulVec, dotProduct, hsumT]
      simp only [Matrix.submatrix_apply, hi0, hj1, hj2] at h0
      rw [h0, hVp1, hVp2]; norm_num [K]
    have hVp_eq : rcmcMatrix .typeA K S *ᵥ p = ![1 / 5, 1 / 2, 3 / 10] := by
      ext a; fin_cases a <;> [exact hVp0; exact hVp1; exact hVp2]
    have hPD01 : ((graphLaplacian K π)⟦({0, 1} : Finset (Fin 3)),
        ({0, 1} : Finset (Fin 3))⟧).PosDef :=
      hK.graphLaplacian_submatrix_posDef_of_ne_univ halm (by decide)
    have hmaxD : ∀ i : (Sᶜ : Finset (Fin 3)),
        |schurComplement K S i i| ≤ |schurComplement K S j1 j1| := fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact absurd hi (by decide)
      · exact le_rfl
      · change |schurComplement K S j2 j2| ≤ |schurComplement K S j1 j1|
        rw [hD_vals.1, hD_vals.2.2.2]; norm_num
    have hnt : (Sᶜ : Finset (Fin 3)).Nontrivial := ⟨1, by decide, 2, by decide, by decide⟩
    have hmaxGain := (greedy_argmax_abs_diag_iff_argmax_logPrincipalMinor_gain hK halm hnt j1).mp
      hmaxD
    exact ⟨hK, halm, hS, hCM, hCinv_nn, hinv_eq, hVp_nn, hVp_eq, hKu, huK, hinvG9, hD_gersh,
      by rw [htG, hD_gersh]; norm_num, hPD01, hmaxD, hmaxGain⟩

end Witness

end Papers.arxiv_2312_05470

