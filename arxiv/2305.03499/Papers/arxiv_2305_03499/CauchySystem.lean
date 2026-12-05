module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03499.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Block Cauchy System, Determinants, Minor Proportionality, and Rank Analysis

Determinant factorization (`e_detK`), direct/adjoint determinant equality, 2D Euler
characteristic determinant (`e_detEulerChar`), minor proportionality relations (`e_prop1`),
rank-7 / rank-1 adjugate structure along acoustic characteristics `C±`, and rank-6 / null
adjugate structure along streamtraces `S` for `arXiv:2305.03499v1` (§2.2–§2.5).

## Main declarations

- Block Cauchy determinants: `cauchyMatrix_det_of_ne_zero`, `cauchyMatrix_det`,
  `cauchyMatrix_adjoint_det`.
- Euler characteristic dispersion: `det_eulerFluxJac_char`,
  `cauchyMatrix_euler_det_eq_zero_iff`.
- Minor proportionality: `cauchyMinorX_eq_neg_mul_cauchyMinorY_of_ne`,
  `cauchyMatrix_det_eq_dx_mul_minorX_add_dy_mul_minorY`,
  `cauchyMinorX_diag_eq_neg_mul_cauchyMinorY_of_det_eq_zero`,
  `cauchyMinorX_eq_neg_mul_cauchyMinorY_of_det_eq_zero`.
- Acoustic characteristic (`C±`) rank-7 and rank-1 adjugate:
  `cauchyMatrix_rank_eq_seven_of_rank_eq_three`,
  `cauchyMatrix_adjugate_rank_eq_one_of_rank_eq_three`,
  `eulerFluxJac_char_rank_eq_three`.
- Streamtrace (`S`) rank-6 and null adjugate:
  `cauchyMatrix_rank_eq_six_of_rank_eq_two`,
  `cauchyMatrix_adjugate_eq_zero_of_rank_eq_two`,
  `cauchyMinorX_eq_zero_of_rank_eq_two`,
  `cauchyMinorY_eq_zero_of_rank_eq_two`,
  `eulerFluxJac_streamtrace_rank_eq_two`.

## Source correspondence

- `article_arxiv_v3.tex` §2.2–§2.3 (lines 284–410, eqs. `e_detK`, `e_detEulerChar`, `e_ctraj`,
  `e_ccp`, `e_ccm`, `e_prop1`).
- `article_arxiv_v3.tex` §2.4 (lines 413–449): rank-7 block Cauchy system and rank-1 adjugate
  along `C⁺` and `C⁻`.
- `article_arxiv_v3.tex` §2.5 (lines 452–491, eq. `e_aofst`): rank-6 block Cauchy system and
  vanishing of all `7 × 7` minors along streamtraces `S`.
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Block Cauchy Determinant (`e_detK`) -/

/-- Schur-complement determinant factorization `|K| = dx⁴ det(B - (dy / dx) A)` for `dx ≠ 0`. -/
theorem cauchyMatrix_det_of_ne_zero {K : Type*} [Field K] {dx : K} (hdx : dx ≠ 0) (dy : K)
    (A B : Matrix (Fin 4) (Fin 4) K) :
    (cauchyMatrix dx dy A B).det = dx ^ 4 * (B - (dy / dx) • A).det := by
  rw [cauchyMatrix_def]
  have hC : A * (dx⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K)) *
      (dx • (1 : Matrix (Fin 4) (Fin 4) K)) = A := by
    simp [smul_smul, hdx]
  rw [Matrix.det_fromBlocks_of_mul_eq_left (dy • (1 : Matrix (Fin 4) (Fin 4) K)) B hC]
  have hdet1 : (dx • (1 : Matrix (Fin 4) (Fin 4) K)).det = dx ^ 4 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hschur : B - A * (dx⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K)) *
      (dy • (1 : Matrix (Fin 4) (Fin 4) K)) = B - (dy / dx) • A := by
    simp [smul_smul, div_eq_mul_inv]
  rw [hdet1, hschur]

private lemma det_fromBlocks_zero₁₁_fin4 {R : Type*} [CommRing R]
    (X Y Z : Matrix (Fin 4) (Fin 4) R) :
    (fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) X Y Z).det = X.det * Y.det := by
  let e : Equiv.Perm (Fin 4 ⊕ Fin 4) := Equiv.sumComm (Fin 4) (Fin 4)
  have hsign : (Equiv.Perm.sign e : R) = 1 := by
    have hs : Equiv.Perm.sign e = 1 := by decide
    simp [hs]
  let M' : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R :=
    (fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) X Y Z).submatrix id e
  have hM' : M' = fromBlocks X 0 Z Y := by
    ext (r | r) (c | c) <;> simp [M', e]
  have hperm : M'.det = (Equiv.Perm.sign e : R) *
      (fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) X Y Z).det := by
    have h := Matrix.det_permute e (fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) X Y Z)ᵀ
    rw [Matrix.det_transpose] at h
    have hT : ((fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) X Y Z)ᵀ.submatrix e id)ᵀ = M' := by
      ext i j; simp [M']
    rw [← hT, Matrix.det_transpose]
    exact h
  rw [hsign, one_mul, hM', Matrix.det_fromBlocks_zero₁₂] at hperm
  exact hperm.symm

/-- General `8 × 8` block Cauchy determinant identity `|K| = det(-dx B + dy A)` valid for all
`(dx, dy) ∈ K²`, including the vertical direction `dx = 0`. -/
theorem cauchyMatrix_det {K : Type*} [Field K] (dx dy : K)
    (A B : Matrix (Fin 4) (Fin 4) K) :
    (cauchyMatrix dx dy A B).det = (-dx • B + dy • A).det := by
  by_cases hdx : dx = 0
  · subst hdx
    rw [cauchyMatrix_def, zero_smul, det_fromBlocks_zero₁₁_fin4,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
      neg_zero, zero_smul, zero_add, Matrix.det_smul, Fintype.card_fin]
  · rw [cauchyMatrix_det_of_ne_zero hdx dy A B]
    have hsmul : -dx • (B - (dy / dx) • A) = -dx • B + dy • A := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      field_simp [hdx]
      ring
    rw [← hsmul, Matrix.det_smul, Fintype.card_fin]
    ring

/-! ### 2. Direct & Adjoint Determinant Equality and Euler Characteristic Dispersion -/

/-- Direct `(A, B)` and adjoint `(-Aᵀ, -Bᵀ)` block Cauchy systems share the exact same
determinant (`e_detEulerChar`). -/
theorem cauchyMatrix_adjoint_det {K : Type*} [Field K] (dx dy : K)
    (A B : Matrix (Fin 4) (Fin 4) K) :
    (cauchyMatrix dx dy (-Aᵀ) (-Bᵀ)).det = (cauchyMatrix dx dy A B).det := by
  rw [cauchyMatrix_det, cauchyMatrix_det]
  have hmat : -dx • (-Bᵀ) + dy • (-Aᵀ) = -(-dx • B + dy • A)ᵀ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  rw [hmat, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin]
  ring

/-- Explicit `4 × 4` characteristic determinant of the 2D compressible Euler flux Jacobian pencil
`-dx B + dy A`, factoring into the double streamtrace factor `(-v dx + u dy)²` and the two
acoustic wave factors `(-v dx + u dy)² - c² (dx² + dy²)` (`e_detEulerChar`). -/
theorem det_eulerFluxJac_char (γ u v H c dx dy : ℝ)
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v)) :
    (-dx • eulerFluxJacY γ u v H + dy • eulerFluxJacX γ u v H).det =
      (-v * dx + u * dy) ^ 2 * ((-v * dx + u * dy) ^ 2 - c ^ 2 * (dx ^ 2 + dy ^ 2)) := by
  rw [Matrix.det_fin_four]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
    Matrix.of_apply, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  rw [hc, kineticEnergy_def]
  ring

/-- Singularity characterization of the `8 × 8` Euler Cauchy matrix (`e_ctraj`, `e_ccp`,
`e_ccm`): `|K| = 0` if and only if `(dx, dy)` lies along a streamtrace `S` or an acoustic
characteristic `C⁺` or `C⁻`. -/
theorem cauchyMatrix_euler_det_eq_zero_iff (γ u v H c dx dy dl : ℝ)
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hdl : dl = Real.sqrt (dx ^ 2 + dy ^ 2)) :
    (cauchyMatrix dx dy (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)).det = 0 ↔
      -v * dx + u * dy = 0 ∨
        -v * dx + u * dy + c * dl = 0 ∨
        -v * dx + u * dy - c * dl = 0 := by
  rw [cauchyMatrix_det, det_eulerFluxJac_char γ u v H c dx dy hc]
  have hdl2 : dl ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [hdl, Real.sq_sqrt (by positivity)]
  have hfac : (-v * dx + u * dy) ^ 2 * ((-v * dx + u * dy) ^ 2 - c ^ 2 * (dx ^ 2 + dy ^ 2)) =
      (-v * dx + u * dy) ^ 2 * ((-v * dx + u * dy + c * dl) * (-v * dx + u * dy - c * dl)) := by
    rw [← hdl2]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff]

/-! ### 3. Minor Proportionality Relations (`e_prop1`) -/

private def swapColPerm (j : Fin 4) : Equiv.Perm (Fin 7) :=
  match j with
  | 0 => { toFun := ![3, 0, 1, 2, 4, 5, 6], invFun := ![1, 2, 3, 0, 4, 5, 6],
           left_inv := by intro x; fin_cases x <;> rfl,
           right_inv := by intro x; fin_cases x <;> rfl }
  | 1 => { toFun := ![0, 4, 1, 2, 3, 5, 6], invFun := ![0, 2, 3, 4, 1, 5, 6],
           left_inv := by intro x; fin_cases x <;> rfl,
           right_inv := by intro x; fin_cases x <;> rfl }
  | 2 => { toFun := ![0, 1, 5, 2, 3, 4, 6], invFun := ![0, 1, 3, 4, 5, 2, 6],
           left_inv := by intro x; fin_cases x <;> rfl,
           right_inv := by intro x; fin_cases x <;> rfl }
  | 3 => { toFun := ![0, 1, 2, 6, 3, 4, 5], invFun := ![0, 1, 2, 4, 5, 6, 3],
           left_inv := by intro x; fin_cases x <;> rfl,
           right_inv := by intro x; fin_cases x <;> rfl }

private lemma sign_swapColPerm (j : Fin 4) : Equiv.Perm.sign (swapColPerm j) = -1 := by
  fin_cases j <;> decide

private def minorXMat {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) : Matrix (Fin 7) (Fin 7) R :=
  ((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl m)).cast rfl))

private def minorYMat {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) : Matrix (Fin 7) (Fin 7) R :=
  ((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl))

private def colXTarget (j : Fin 4) (c : Fin 7) : Fin 4 ⊕ Fin 4 :=
  (finSumFinEquiv (m := 4) (n := 4)).symm
    (((finSumFinEquiv (m := 4) (n := 4) (Sum.inl j)).cast rfl).succAbove (swapColPerm j c))

private lemma succAbove_swapColPerm_eq (j : Fin 4) (c : Fin 7) :
    ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl j)).cast rfl).succAbove (swapColPerm j c) =
    finSumFinEquiv (m := 4) (n := 4) (colXTarget j c) :=
  (Equiv.apply_symm_apply _ _).symm

private lemma colXTarget_eq_inr_iff (j : Fin 4) (c : Fin 7) :
    colXTarget j c = Sum.inr j ↔ c = ⟨j.val, by omega⟩ := by
  fin_cases j <;> fin_cases c <;> decide

private lemma colXTarget_ne_inl (j : Fin 4) (c : Fin 7) :
    colXTarget j c ≠ Sum.inl j := by
  fin_cases j <;> fin_cases c <;> decide

private def colYTarget (j : Fin 4) (c : Fin 7) : Fin 4 ⊕ Fin 4 :=
  (finSumFinEquiv (m := 4) (n := 4)).symm
    (((finSumFinEquiv (m := 4) (n := 4) (Sum.inr j)).cast rfl).succAbove c)

private lemma succAbove_inr_eq (j : Fin 4) (c : Fin 7) :
    ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr j)).cast rfl).succAbove c =
    finSumFinEquiv (m := 4) (n := 4) (colYTarget j c) :=
  (Equiv.apply_symm_apply _ _).symm

private lemma colYTarget_eq_inl_iff (j : Fin 4) (c : Fin 7) :
    colYTarget j c = Sum.inl j ↔ c = ⟨j.val, by omega⟩ := by
  fin_cases j <;> fin_cases c <;> decide

private lemma colYTarget_ne_inr (j : Fin 4) (c : Fin 7) :
    colYTarget j c ≠ Sum.inr j := by
  fin_cases j <;> fin_cases c <;> decide

private lemma finSumFinEquiv_succAbove_inl {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) (hij : i ≠ j) (c : Fin 7) :
    ((minorXMat dx dy A B i j).submatrix id (swapColPerm j))
        ⟨if i < j then j.val - 1 else j.val, by have hj := j.isLt; split_ifs <;> omega⟩ c =
      (if c = ⟨j.val, by omega⟩ then dy else 0) ∧
      (minorYMat dx dy A B i j)
        ⟨if i < j then j.val - 1 else j.val, by have hj := j.isLt; split_ifs <;> omega⟩ c =
      (if c = ⟨j.val, by omega⟩ then dx else 0) := by
  have hrow : ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl i)).cast rfl).succAbove
      ⟨if i < j then j.val - 1 else j.val, by have hj := j.isLt; split_ifs <;> omega⟩ =
      finSumFinEquiv (m := 4) (n := 4) (Sum.inl j) := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  refine ⟨?_, ?_⟩
  · dsimp only [minorXMat, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.coe_fn_mk, id]
    simp only [hrow, succAbove_swapColPerm_eq, Equiv.symm_apply_apply, cauchyMatrix_def]
    by_cases hc : c = ⟨j.val, by omega⟩
    · have ht : colXTarget j c = Sum.inr j := (colXTarget_eq_inr_iff j c).mpr hc
      rw [ht]
      simp [hc]
    · have ht1 : colXTarget j c ≠ Sum.inr j := fun h ↦ hc ((colXTarget_eq_inr_iff j c).mp h)
      have ht2 : colXTarget j c ≠ Sum.inl j := colXTarget_ne_inl j c
      simp only [hc, ↓reduceIte]
      cases hcol : colXTarget j c with
      | inl k =>
        have hjk : j ≠ k := fun h ↦ ht2 (hcol.trans (congrArg Sum.inl h.symm))
        simp [Matrix.one_apply_ne hjk]
      | inr k =>
        have hjk : j ≠ k := fun h ↦ ht1 (hcol.trans (congrArg Sum.inr h.symm))
        simp [Matrix.one_apply_ne hjk]
  · dsimp only [minorYMat, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.coe_fn_mk]
    simp only [hrow, succAbove_inr_eq, Equiv.symm_apply_apply, cauchyMatrix_def]
    by_cases hc : c = ⟨j.val, by omega⟩
    · have ht : colYTarget j c = Sum.inl j := (colYTarget_eq_inl_iff j c).mpr hc
      rw [ht]
      simp [hc]
    · have ht1 : colYTarget j c ≠ Sum.inl j := fun h ↦ hc ((colYTarget_eq_inl_iff j c).mp h)
      have ht2 : colYTarget j c ≠ Sum.inr j := colYTarget_ne_inr j c
      simp only [hc, ↓reduceIte]
      cases hcol : colYTarget j c with
      | inl k =>
        have hjk : j ≠ k := fun h ↦ ht1 (hcol.trans (congrArg Sum.inl h.symm))
        simp [Matrix.one_apply_ne hjk]
      | inr k =>
        have hjk : j ≠ k := fun h ↦ ht2 (hcol.trans (congrArg Sum.inr h.symm))
        simp [Matrix.one_apply_ne hjk]

/-- Off-diagonal minor proportionality `K^j_{ix} = -t K^j_{iy}` for `i ≠ j` along `dy = t dx`,
holding unconditionally regardless of whether `|K| = 0` (`e_prop1`). -/
theorem cauchyMinorX_eq_neg_mul_cauchyMinorY_of_ne {R : Type*} [CommRing R]
    (dx t : R) (A B : Matrix (Fin 4) (Fin 4) R)
    {i j : Fin 4} (hij : i ≠ j) :
    cauchyMinorX dx (t * dx) A B i j = -t * cauchyMinorY dx (t * dx) A B i j := by
  rw [cauchyMinorX_def, cauchyMinorY_def]
  change (minorXMat dx (t * dx) A B i j).det = -t * (minorYMat dx (t * dx) A B i j).det
  let MX := minorXMat dx (t * dx) A B i j
  let MY := minorYMat dx (t * dx) A B i j
  let σ := swapColPerm j
  let MX' : Matrix (Fin 7) (Fin 7) R := MX.submatrix id σ
  have hdetσ : MX'.det = -MX.det := by
    have hperm := Matrix.det_permute σ MXᵀ
    rw [Matrix.det_transpose] at hperm
    have hT : (MXᵀ.submatrix σ id)ᵀ = MX' := by ext r c; simp [MX']
    rw [← hT, Matrix.det_transpose, hperm, sign_swapColPerm j]
    simp
  let colIdx : Fin 7 := ⟨j.val, by omega⟩
  let rowIdxJ : Fin 7 := ⟨if i < j then j.val - 1 else j.val, by
    have hj : j.val < 4 := j.isLt
    split_ifs <;> omega⟩
  let D : Matrix (Fin 7) (Fin 7) R := MX'.updateCol colIdx (MX'.col colIdx + (-t) • MY.col colIdx)
  have hDdet : D.det = MX'.det + (-t) * MY.det := by
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
    have hleft : MX'.updateCol colIdx (MX'.col colIdx) = MX' := by
      ext r c; by_cases hc : c = colIdx <;> simp [hc]
    have hsame : MX'.updateCol colIdx (MY.col colIdx) = MY := by
      ext r c
      by_cases hc : c = colIdx
      · subst hc; simp [Matrix.updateCol_self, Matrix.col_apply]
      · simp only [Matrix.updateCol_ne hc]
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | (fin_cases r <;> fin_cases c <;>
              first | exact absurd rfl hc | rfl)
    rw [hleft, hsame]
  have hDzero : D.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero rowIdxJ
    intro c
    have hspec := finSumFinEquiv_succAbove_inl dx (t * dx) A B i j hij c
    rcases hspec with ⟨hMX', hMY⟩
    by_cases hc : c = colIdx
    · subst hc
      simp only [D, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, Matrix.col_apply,
        smul_eq_mul]
      dsimp only [MX', MX, MY, σ, rowIdxJ, colIdx]
      rw [hMX', hMY]
      have htrue : (⟨j.val, (by omega : j.val < 7)⟩ : Fin 7) = ⟨j.val, by omega⟩ := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd htrue h, ite_eq_left_iff.mpr fun h ↦ absurd htrue h]
      ring
    · dsimp only [D]
      rw [Matrix.updateCol_ne hc]
      dsimp only [MX', MX, σ, rowIdxJ]
      rw [hMX']
      by_cases h : c = ⟨j.val, by omega⟩
      · exact absurd h hc
      · exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  linear_combination hDdet - hDzero + hdetσ

/-- Laplace expansion along row `inl j` of the `8 × 8` block Cauchy matrix:
`|K| = dx K^j_{jx} + dy K^j_{jy}` for every `j ∈ Fin 4`. -/
theorem cauchyMatrix_det_eq_dx_mul_minorX_add_dy_mul_minorY
    {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    (cauchyMatrix dx dy A B).det =
      dx * cauchyMinorX dx dy A B j j + dy * cauchyMinorY dx dy A B j j := by
  rw [cauchyMinorX_def, cauchyMinorY_def]
  change (cauchyMatrix dx dy A B).det =
    dx * (minorXMat dx dy A B j j).det + dy * (minorYMat dx dy A B j j).det
  let M8 : Matrix (Fin 8) (Fin 8) R :=
    (cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv
  have hdet8 : (cauchyMatrix dx dy A B).det = M8.det := by
    simp [M8]
  let r0 : Fin 8 := (finSumFinEquiv (m := 4) (n := 4) (Sum.inl j)).cast rfl
  rw [hdet8, Matrix.det_eq_sum_mul_adjugate_row M8 r0, Fin.sum_univ_eight]
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hs0 : finSumFinEquiv (m := 4) (n := 4) (Sum.inl 0) = 0 := rfl
  have hs1 : finSumFinEquiv (m := 4) (n := 4) (Sum.inl 1) = 1 := rfl
  have hs2 : finSumFinEquiv (m := 4) (n := 4) (Sum.inl 2) = 2 := rfl
  have hs3 : finSumFinEquiv (m := 4) (n := 4) (Sum.inl 3) = 3 := rfl
  have hr0 : finSumFinEquiv (m := 4) (n := 4) (Sum.inr 0) = 4 := rfl
  have hr1 : finSumFinEquiv (m := 4) (n := 4) (Sum.inr 1) = 5 := rfl
  have hr2 : finSumFinEquiv (m := 4) (n := 4) (Sum.inr 2) = 6 := rfl
  have hr3 : finSumFinEquiv (m := 4) (n := 4) (Sum.inr 3) = 7 := rfl
  have hi0 : (finSumFinEquiv (m := 4) (n := 4)).symm 0 = Sum.inl 0 := by decide
  have hi1 : (finSumFinEquiv (m := 4) (n := 4)).symm 1 = Sum.inl 1 := by decide
  have hi2 : (finSumFinEquiv (m := 4) (n := 4)).symm 2 = Sum.inl 2 := by decide
  have hi3 : (finSumFinEquiv (m := 4) (n := 4)).symm 3 = Sum.inl 3 := by decide
  have hi4 : (finSumFinEquiv (m := 4) (n := 4)).symm 4 = Sum.inr 0 := by decide
  have hi5 : (finSumFinEquiv (m := 4) (n := 4)).symm 5 = Sum.inr 1 := by decide
  have hi6 : (finSumFinEquiv (m := 4) (n := 4)).symm 6 = Sum.inr 2 := by decide
  have hi7 : (finSumFinEquiv (m := 4) (n := 4)).symm 7 = Sum.inr 3 := by decide
  fin_cases j <;>
    (simp [M8, r0, minorXMat, minorYMat, cauchyMatrix_def,
       hs0, hs1, hs2, hs3, hr0, hr1, hr2, hr3, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7];
     ring)

/-- Diagonal minor proportionality `K^j_{jx} = -t K^j_{jy}` along any characteristic direction
(`|K| = 0`, `dx ≠ 0`) (`e_prop1`). -/
theorem cauchyMinorX_diag_eq_neg_mul_cauchyMinorY_of_det_eq_zero {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hdet : (cauchyMatrix dx (t * dx) A B).det = 0) (j : Fin 4) :
    cauchyMinorX dx (t * dx) A B j j = -t * cauchyMinorY dx (t * dx) A B j j := by
  have hexp := cauchyMatrix_det_eq_dx_mul_minorX_add_dy_mul_minorY dx (t * dx) A B j
  rw [hdet] at hexp
  have hfac : dx * (cauchyMinorX dx (t * dx) A B j j + t * cauchyMinorY dx (t * dx) A B j j) =
      0 := by
    linear_combination -hexp
  rcases mul_eq_zero.mp hfac with h0 | hsum
  · exact absurd h0 hdx
  · linear_combination hsum

/-- Complete minor proportionality `K^i_{jx} = -t K^i_{jy}` for all `i, j ∈ Fin 4` along any
characteristic direction (`|K| = 0`, `dx ≠ 0`) (`e_prop1`). -/
theorem cauchyMinorX_eq_neg_mul_cauchyMinorY_of_det_eq_zero {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hdet : (cauchyMatrix dx (t * dx) A B).det = 0) (i j : Fin 4) :
    cauchyMinorX dx (t * dx) A B i j = -t * cauchyMinorY dx (t * dx) A B i j := by
  by_cases hij : i = j
  · subst hij
    exact cauchyMinorX_diag_eq_neg_mul_cauchyMinorY_of_det_eq_zero hdx t A B hdet i
  · exact cauchyMinorX_eq_neg_mul_cauchyMinorY_of_ne dx t A B hij

/-! ### 4. Rank-7 & Rank-1 Adjugate Theorem along `C⁺` / `C⁻` (§2.4) -/

private lemma isUnit_smul_one_fin4 {K : Type*} [Field K] {dx : K} (hdx : dx ≠ 0) :
    IsUnit (dx • (1 : Matrix (Fin 4) (Fin 4) K)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  exact (pow_ne_zero 4 hdx).isUnit

private lemma inv_smul_one_fin4 {K : Type*} [Field K] {dx : K} (hdx : dx ≠ 0) :
    (dx • (1 : Matrix (Fin 4) (Fin 4) K))⁻¹ = dx⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K) := by
  apply Matrix.inv_eq_left_inv
  simp [smul_smul, hdx]

private lemma cauchyMatrix_rank_eq_four_add {K : Type*} [Field K] {dx : K} (hdx : dx ≠ 0)
    (t : K) (A B : Matrix (Fin 4) (Fin 4) K) :
    (cauchyMatrix dx (t * dx) A B).rank = 4 + (B - t • A).rank := by
  rw [cauchyMatrix_def,
    Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ (isUnit_smul_one_fin4 hdx),
    Fintype.card_fin, inv_smul_one_fin4 hdx]
  have hschur : B - A * (dx⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K)) *
      ((t * dx) • (1 : Matrix (Fin 4) (Fin 4) K)) = B - t • A := by
    simp [smul_smul, hdx]
  rw [hschur]

/-- Along an acoustic characteristic `C±` where `rank(B - t A) = 3` and `dx ≠ 0`, the `8 × 8`
block Cauchy matrix `K` has rank `7` (§2.4). -/
theorem cauchyMatrix_rank_eq_seven_of_rank_eq_three {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 3) :
    (cauchyMatrix dx (t * dx) A B).rank = 7 := by
  rw [cauchyMatrix_rank_eq_four_add hdx t A B, hr]

/-- Along an acoustic characteristic `C±` where `rank(B - t A) = 3` and `dx ≠ 0`, the adjugate
matrix of `K` has rank `1`, so all compatibility equations are proportional to a single
independent characteristic relation (§2.4). -/
theorem cauchyMatrix_adjugate_rank_eq_one_of_rank_eq_three {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 3) :
    (cauchyMatrix dx (t * dx) A B).adjugate.rank = 1 := by
  rw [Matrix.rank_adjugate_eq_one_iff (by decide : 2 ≤ Fintype.card (Fin 4 ⊕ Fin 4)),
    cauchyMatrix_rank_eq_seven_of_rank_eq_three hdx t A B hr]
  decide

/-- The 2D compressible Euler characteristic pencil `B - t A` has exact rank `3` along any
acoustic characteristic slope `t` solving `charQuadResidual γ u v H t = 0` (`γ ≠ 1`, `c ≠ 0`). -/
theorem eulerFluxJac_char_rank_eq_three (γ u v H c t : ℝ)
    (hγ : γ ≠ 1) (hc0 : c ≠ 0)
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hchar : charQuadResidual γ u v H t = 0) :
    (eulerFluxJacY γ u v H - t • eulerFluxJacX γ u v H).rank = 3 := by
  set M := eulerFluxJacY γ u v H - t • eulerFluxJacX γ u v H
  have hdet0 : M.det = 0 := by
    have h1 : M = -(-(1 : ℝ) • eulerFluxJacY γ u v H + t • eulerFluxJacX γ u v H) := by
      ext i j
      simp only [M, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [h1, Matrix.det_neg, Fintype.card_fin, det_eulerFluxJac_char γ u v H c 1 t hc]
    have hq : (-v * 1 + u * t) ^ 2 - c ^ 2 * (1 ^ 2 + t ^ 2) = 0 := by
      have hres := hchar
      rw [charQuadResidual_def] at hres
      rw [hc]
      linear_combination -hres
    rw [hq, mul_zero, mul_zero]
  have hlt4 : M.rank < 4 := by
    have hlt := Matrix.det_eq_zero_iff_rank_lt_card.mp hdet0
    simpa using hlt
  have htu : t * u - v ≠ 0 := by
    intro hzero
    have hres := hchar
    rw [charQuadResidual_def, hzero] at hres
    have hc2 : c ^ 2 * (1 + t ^ 2) = 0 := by
      rw [hc]
      linear_combination hres
    have hpos : (1 + t ^ 2) ≠ 0 := by positivity
    exact hc0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc2).resolve_right hpos))
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := M.submatrix ![0, 1, 2] ![1, 2, 3]
  have hdet3 : M3.det = (γ - 1) * (1 + t ^ 2) * (t * u - v) := by
    rw [Matrix.det_fin_three]
    simp only [M3, M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
      Matrix.of_apply, Fin.isValue]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    ring
  have hne3 : M3.det ≠ 0 := by
    rw [hdet3]
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hγ) ?_) htu
    positivity
  have hrank3 : M3.rank = 3 := by
    have hunit : IsUnit M3 := (Matrix.isUnit_iff_isUnit_det M3).mpr (Ne.isUnit hne3)
    simpa using Matrix.rank_of_isUnit M3 hunit
  have hge3 : 3 ≤ M.rank := by
    rw [← hrank3]
    exact Matrix.rank_submatrix_le M ![0, 1, 2] ![1, 2, 3]
  omega

/-! ### 5. Rank-6 & Null Adjugate Theorem along Streamtraces `S` (§2.5) -/

/-- Along a streamtrace `S` where `rank(B - t A) = 2` and `dx ≠ 0`, the `8 × 8` block Cauchy
matrix `K` has rank `6` (§2.5). -/
theorem cauchyMatrix_rank_eq_six_of_rank_eq_two {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 2) :
    (cauchyMatrix dx (t * dx) A B).rank = 6 := by
  rw [cauchyMatrix_rank_eq_four_add hdx t A B, hr]

/-- Along a streamtrace `S` where `rank(B - t A) = 2` and `dx ≠ 0`, the adjugate matrix of `K`
is identically zero (§2.5). -/
theorem cauchyMatrix_adjugate_eq_zero_of_rank_eq_two {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 2) :
    (cauchyMatrix dx (t * dx) A B).adjugate = 0 := by
  rw [Matrix.adjugate_eq_zero_iff, cauchyMatrix_rank_eq_six_of_rank_eq_two hdx t A B hr]
  decide

private lemma det_submatrix_succAbove_eq_zero_of_adjugate_eq_zero {K : Type*} [Field K]
    {M : Matrix (Fin 8) (Fin 8) K} (hadj : M.adjugate = 0) (r c : Fin 8) :
    (M.submatrix r.succAbove c.succAbove).det = 0 := by
  have hentry : M.adjugate c r = 0 := by simp [hadj]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at hentry
  have hsign : ((-1 : K) ^ (r.val + c.val)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hentry).resolve_left hsign

/-- Every `7 × 7` `x`-derivative minor `K^l_{mx}` vanishes identically along a streamtrace `S`
where `rank(B - t A) = 2` and `dx ≠ 0` (§2.5). -/
theorem cauchyMinorX_eq_zero_of_rank_eq_two {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 2) (l m : Fin 4) :
    cauchyMinorX dx (t * dx) A B l m = 0 := by
  rw [cauchyMinorX_def]
  have hadj :
      ((cauchyMatrix dx (t * dx) A B).reindex finSumFinEquiv finSumFinEquiv).adjugate = 0 := by
    rw [Matrix.adjugate_reindex, cauchyMatrix_adjugate_eq_zero_of_rank_eq_two hdx t A B hr]
    ext i j; simp
  exact det_submatrix_succAbove_eq_zero_of_adjugate_eq_zero hadj _ _

/-- Every `7 × 7` `y`-derivative minor `K^l_{my}` vanishes identically along a streamtrace `S`
where `rank(B - t A) = 2` and `dx ≠ 0` (§2.5). -/
theorem cauchyMinorY_eq_zero_of_rank_eq_two {K : Type*} [Field K]
    {dx : K} (hdx : dx ≠ 0) (t : K) (A B : Matrix (Fin 4) (Fin 4) K)
    (hr : (B - t • A).rank = 2) (l m : Fin 4) :
    cauchyMinorY dx (t * dx) A B l m = 0 := by
  rw [cauchyMinorY_def]
  have hadj :
      ((cauchyMatrix dx (t * dx) A B).reindex finSumFinEquiv finSumFinEquiv).adjugate = 0 := by
    rw [Matrix.adjugate_reindex, cauchyMatrix_adjugate_eq_zero_of_rank_eq_two hdx t A B hr]
    ext i j; simp
  exact det_submatrix_succAbove_eq_zero_of_adjugate_eq_zero hadj _ _

/-- The 2D compressible Euler streamtrace pencil `B - (v / u) A` has exact rank `2` whenever
`u ≠ 0` and `γ ≠ 1` (§2.5). -/
theorem eulerFluxJac_streamtrace_rank_eq_two (γ u v H : ℝ)
    (hu : u ≠ 0) (hγ : γ ≠ 1) :
    (eulerFluxJacY γ u v H - (v / u) • eulerFluxJacX γ u v H).rank = 2 := by
  set S := eulerFluxJacY γ u v H - (v / u) • eulerFluxJacX γ u v H
  let US : Matrix (Fin 4) (Fin 4) ℝ := u • S
  have hUS_rank : US.rank = S.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors S (mem_nonZeroDivisors_of_ne_zero hu)
  rw [← hUS_rank]
  let S2 : Matrix (Fin 2) (Fin 2) ℝ := US.submatrix ![0, 2] ![2, 3]
  have hdet2 : S2.det = (γ - 1) * u ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [S2, US, S, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def, Matrix.of_apply, Fin.isValue]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hu]
  have hne2 : S2.det ≠ 0 := by
    rw [hdet2]
    exact mul_ne_zero (sub_ne_zero.mpr hγ) (pow_ne_zero 2 hu)
  have hrank2 : S2.rank = 2 := by
    have hunit : IsUnit S2 := (Matrix.isUnit_iff_isUnit_det S2).mpr (Ne.isUnit hne2)
    simpa using Matrix.rank_of_isUnit S2 hunit
  have hge2 : 2 ≤ US.rank := by
    rw [← hrank2]
    exact Matrix.rank_submatrix_le US ![0, 2] ![2, 3]
  have hle2 : US.rank ≤ 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    let span02 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {US 0, US 2}
    have hrow1 : US 1 = u⁻¹ • ((2 * kineticEnergy u v) • US 0 - v • US 2) := by
      ext j
      fin_cases j
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
          Matrix.of_apply, Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        ring
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
          Matrix.of_apply, Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        ring
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
          Matrix.of_apply, Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        ring
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
          Matrix.of_apply, Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
    have hrow3 : US 3 = H • US 0 := by
      ext j
      fin_cases j
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def, Matrix.of_apply,
          Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        exact Or.inr (by ring)
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def, Matrix.of_apply,
          Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        ring
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def, Matrix.of_apply,
          Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        ring
      · dsimp only [US, S]
        simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def, Matrix.of_apply,
          Fin.isValue]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
        field_simp [hu]
        exact Or.inr (by ring)
    have hsub : Submodule.span ℝ (Set.range US) ≤ span02 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (by simp)
      · change US 1 ∈ span02
        rw [hrow1]
        exact span02.smul_mem _ (span02.sub_mem
          (span02.smul_mem _ (Submodule.subset_span (by simp)))
          (span02.smul_mem _ (Submodule.subset_span (by simp))))
      · exact Submodule.subset_span (by simp)
      · change US 3 ∈ span02
        rw [hrow3]
        exact span02.smul_mem _ (Submodule.subset_span (by simp))
    have hfin : Module.finrank ℝ span02 ≤ 2 := by
      classical
      calc Module.finrank ℝ span02
          ≤ ({US 0, US 2} : Set (Fin 4 → ℝ)).toFinset.card := finrank_span_le_card _
        _ ≤ 2 := by
          simpa using Finset.card_insert_le (US 0) {US 2}
    exact (Submodule.finrank_mono hsub).trans hfin
  omega

/-- For the adjoint Cauchy problem `(-Aᵀ, -Bᵀ)` along any acoustic characteristic slope `t` solving
`charQuadResidual γ u v H t = 0`, the pencil `(-Bᵀ) - t (-Aᵀ)` also has exact rank `3` (§2.4).
-/
theorem adjointEulerFluxJac_char_rank_eq_three (γ u v H c t : ℝ)
    (hγ : γ ≠ 1) (hc0 : c ≠ 0)
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hchar : charQuadResidual γ u v H t = 0) :
    (-(eulerFluxJacY γ u v H)ᵀ - t • (-(eulerFluxJacX γ u v H)ᵀ)).rank = 3 := by
  have hmat : -(eulerFluxJacY γ u v H)ᵀ - t • (-(eulerFluxJacX γ u v H)ᵀ) =
      (-1 : ℝ) • (eulerFluxJacY γ u v H - t • eulerFluxJacX γ u v H)ᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmat,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    Matrix.rank_transpose]
  exact eulerFluxJac_char_rank_eq_three γ u v H c t hγ hc0 hc hchar

/-- Along an acoustic characteristic `C±`, the adjoint `8 × 8` block Cauchy matrix has rank `7`
and adjugate rank `1` (§2.4). -/
theorem cauchyMatrix_adjoint_char_rank {γ u v H c dx t : ℝ}
    (hdx : dx ≠ 0) (hγ : γ ≠ 1) (hc0 : c ≠ 0)
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hchar : charQuadResidual γ u v H t = 0) :
    (cauchyMatrix dx (t * dx) (-(eulerFluxJacX γ u v H)ᵀ) (-(eulerFluxJacY γ u v H)ᵀ)).rank = 7 ∧
      (cauchyMatrix dx (t * dx) (-(eulerFluxJacX γ u v H)ᵀ)
        (-(eulerFluxJacY γ u v H)ᵀ)).adjugate.rank = 1 :=
  ⟨cauchyMatrix_rank_eq_seven_of_rank_eq_three hdx t _ _
      (adjointEulerFluxJac_char_rank_eq_three γ u v H c t hγ hc0 hc hchar),
   cauchyMatrix_adjugate_rank_eq_one_of_rank_eq_three hdx t _ _
      (adjointEulerFluxJac_char_rank_eq_three γ u v H c t hγ hc0 hc hchar)⟩

/-- For the adjoint Cauchy problem `(-Aᵀ, -Bᵀ)` along a streamtrace `t = v / u`, the pencil
`(-Bᵀ) - (v / u) (-Aᵀ)` also has exact rank `2` (§2.5). -/
theorem adjointEulerFluxJac_streamtrace_rank_eq_two (γ u v H : ℝ)
    (hu : u ≠ 0) (hγ : γ ≠ 1) :
    (-(eulerFluxJacY γ u v H)ᵀ - (v / u) • (-(eulerFluxJacX γ u v H)ᵀ)).rank = 2 := by
  have hmat : -(eulerFluxJacY γ u v H)ᵀ - (v / u) • (-(eulerFluxJacX γ u v H)ᵀ) =
      (-1 : ℝ) • (eulerFluxJacY γ u v H - (v / u) • eulerFluxJacX γ u v H)ᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmat,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    Matrix.rank_transpose]
  exact eulerFluxJac_streamtrace_rank_eq_two γ u v H hu hγ

/-- Along a streamtrace `S`, the adjoint `8 × 8` block Cauchy matrix has rank `6` and identically
zero adjugate (§2.5). -/
theorem cauchyMatrix_adjoint_streamtrace_rank {γ u v H dx : ℝ}
    (hdx : dx ≠ 0) (hu : u ≠ 0) (hγ : γ ≠ 1) :
    (cauchyMatrix dx (v / u * dx) (-(eulerFluxJacX γ u v H)ᵀ)
      (-(eulerFluxJacY γ u v H)ᵀ)).rank = 6 ∧
    (cauchyMatrix dx (v / u * dx) (-(eulerFluxJacX γ u v H)ᵀ)
      (-(eulerFluxJacY γ u v H)ᵀ)).adjugate = 0 :=
  ⟨cauchyMatrix_rank_eq_six_of_rank_eq_two hdx (v / u) _ _
      (adjointEulerFluxJac_streamtrace_rank_eq_two γ u v H hu hγ),
   cauchyMatrix_adjugate_eq_zero_of_rank_eq_two hdx (v / u) _ _
      (adjointEulerFluxJac_streamtrace_rank_eq_two γ u v H hu hγ)⟩

end

end Papers.arxiv_2305_03499
