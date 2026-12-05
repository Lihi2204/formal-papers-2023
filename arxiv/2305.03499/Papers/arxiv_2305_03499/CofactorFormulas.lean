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
public import Papers.arxiv_2305_03499.CauchySystem
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Explicit `4 × 4` Cofactor Reduction, 32 Euler Cofactors & Normalized Equations

Generic `4 × 4` block cofactor reduction for `cauchyMinorX` and `cauchyMinorY` (§2.3), explicit
polynomial formulas for all 32 `7 × 7` cofactors `K^l_{mx}` and `K^l_{my}` of the 2D compressible
Euler block Cauchy system (§3.2 and Appendix A), and the four normalized compatibility equations
along characteristic curves of slope `t = dy / dx` (`e_drhodx2`–`e_drhoEdx2`).

## Main declarations

- Generic `4 × 4` cofactor reduction (§2.3): `cauchyMinorY_eq_det_updateCol`,
  `cauchyMinorX_offDiag_eq_det_updateCol`, `cauchyMinorX_diag_eq_det_updateCol`,
  `euler_updateCol_A_det`.
- Cramer's rule & compatibility equations (§2.3, eqs. `e_solcaua`, `e_solcaub`, `e_cdrodx`):
  `cauchyMatrix_mulVec_sol_x`, `cauchyMatrix_mulVec_sol_y`,
  `cauchyMatrix_compat_x_of_det_eq_zero`, `cauchyMatrix_compat_y_of_det_eq_zero`.
- All 16 explicit `7 × 7` `x`-derivative Euler cofactors (§3.2 & Appendix A):
  `cauchyMinorX_euler_0_0` through `cauchyMinorX_euler_3_3`.

## Source correspondence

- `article_arxiv_v3.tex` §2.3 (lines 307–399, eqs. `e_solcaua`, `e_solcaub`, `e_prop1`): Cramer's
  rule and reduction of `K^l_{mx}` and `K^l_{my}` to `4 × 4` determinants after eliminating `dy`
  entries in the top `3 × 7` block.
- `article_arxiv_v3.tex` §3.2 (lines 711–755, eq. `e_cdrodx`): explicit formulas for `K^1_{1x}`,
  `K^2_{1x}`, `K^3_{1x}`, `K^4_{1x}`.
- `article_arxiv_v3.tex` Appendix A (lines 1167–1197): explicit polynomial formulas for the
  remaining 12 `x`-derivative cofactors `K^l_{2x}`, `K^l_{3x}`, `K^l_{4x}`.

## Formalization notes

See `Papers/arxiv_2305_03499/README.md` (`## Formalization Notes`) regarding the sign of `K^3_{1x}`
and `K^3_{1y}` in `article_arxiv_v3.tex` §2.3 (lines 378 and 389);
`cauchyMinorY_eq_det_updateCol` and `cauchyMinorX_offDiag_eq_det_updateCol` give the exact signs,
which match §3.2 (line 754) and Appendix A (line 1204).
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Generic `4 × 4` Block Cofactor Reduction (§2.3) -/

private def putLast (l : Fin 4) : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => l.succAbove 0
    | ⟨1, _⟩ => l.succAbove 1
    | ⟨2, _⟩ => l.succAbove 2
    | ⟨3, _⟩ => l
  invFun i :=
    if i < l then Fin.castLT i (by omega)
    else if i = l then 3
    else ⟨i.val - 1, by omega⟩
  left_inv x := by fin_cases l <;> fin_cases x <;> decide
  right_inv x := by fin_cases l <;> fin_cases x <;> decide

private def minorColPerm (l : Fin 4) : Equiv.Perm (Fin 7) :=
  (finSumFinEquiv (m := 4) (n := 3)).symm.trans
    (((putLast l).sumCongr (Equiv.refl (Fin 3))).trans (finSumFinEquiv (m := 4) (n := 3)))

private lemma sign_minorColPerm (l : Fin 4) :
    (Equiv.Perm.sign (minorColPerm l) : ℤ) = (-1 : ℤ) ^ (l.val + 1) := by
  fin_cases l <;> decide

private def minorYBlockU12 {R : Type*} [CommRing R] (t dx : R) (l m : Fin 4) :
    Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun r c ↦
    match c with
    | ⟨0, _⟩ => 0
    | ⟨k + 1, hk⟩ => if m.succAbove ⟨k, by omega⟩ = l.succAbove r then t * dx else 0

private def minorYBlockU22 {R : Type*} (A B : Matrix (Fin 4) (Fin 4) R)
    (l m : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match c with
    | ⟨0, _⟩ => A r l
    | ⟨k + 1, hk⟩ => B r (m.succAbove ⟨k, by omega⟩)

private def schur4Y {R : Type*} [CommRing R] (t : R) (A B : Matrix (Fin 4) (Fin 4) R)
    (l m : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    match c with
    | ⟨0, _⟩ => A r l
    | ⟨k + 1, hk⟩ =>
        let j : Fin 4 := m.succAbove ⟨k, by omega⟩
        B r j - if j = l then 0 else t * A r j

private lemma schur4Y_det {R : Type*} [CommRing R] (t : R) (A B : Matrix (Fin 4) (Fin 4) R)
    (l m : Fin 4) :
    (schur4Y t A B l m).det = (-1 : R) ^ m.val *
      ((B - t • A).updateCol m (A.col l)).det := by
  fin_cases l <;> fin_cases m <;>
    (rw [Matrix.det_fin_four, Matrix.det_fin_four];
     simp [schur4Y, Fin.succAbove])
  all_goals ring

private lemma succAbove_inl_zero (l : Fin 4) :
    ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl).succAbove 0 =
      finSumFinEquiv (m := 4) (n := 4) (Sum.inl (l.succAbove 0)) := by
  fin_cases l <;> decide

private lemma minor_row_castAdd (l : Fin 4) (r : Fin 3) :
    (finSumFinEquiv (m := 4) (n := 4)).symm
      (((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl).succAbove
        (finSumFinEquiv (m := 3) (n := 4) (Sum.inl r))) =
      Sum.inl (l.succAbove r) := by
  fin_cases l <;> fin_cases r <;> decide

private lemma minor_row_natAdd (l : Fin 4) (r : Fin 4) :
    (finSumFinEquiv (m := 4) (n := 4)).symm
      (((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl).succAbove
        (finSumFinEquiv (m := 3) (n := 4) (Sum.inr r))) =
      Sum.inr r := by
  fin_cases l <;> fin_cases r <;> decide

private lemma minor_col_castAdd (l m : Fin 4) (c : Fin 3) :
    (finSumFinEquiv (m := 4) (n := 4)).symm
      (((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl).succAbove
        (minorColPerm l (finSumFinEquiv (m := 3) (n := 4) (Sum.inl c)))) =
      Sum.inl (l.succAbove c) := by
  fin_cases l <;> fin_cases m <;> fin_cases c <;> decide

private lemma minor_col_natAdd_zero (l m : Fin 4) :
    (finSumFinEquiv (m := 4) (n := 4)).symm
      (((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl).succAbove
        (minorColPerm l (finSumFinEquiv (m := 3) (n := 4) (Sum.inr 0)))) =
      Sum.inl l := by
  fin_cases l <;> fin_cases m <;> decide

private lemma minor_col_natAdd_succ (l m : Fin 4) (k : Fin 3) :
    (finSumFinEquiv (m := 4) (n := 4)).symm
      (((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl).succAbove
        (minorColPerm l (finSumFinEquiv (m := 3) (n := 4) (Sum.inr (Fin.succ k))))) =
      Sum.inr (m.succAbove k) := by
  fin_cases l <;> fin_cases m <;> fin_cases k <;> decide

/-- Generic `4 × 4` reduction for `K^{l+1}_{(m+1)y}` (`dy = t dx`) (§2.3, lines 387–390):
`K^l_{my} = (-1)^(l + m + 1) dx³ det((B - t A)[m ← A_l])`. -/
theorem cauchyMinorY_eq_det_updateCol {K : Type*} [Field K]
    (dx t : K) (A B : Matrix (Fin 4) (Fin 4) K) (l m : Fin 4) :
    cauchyMinorY dx (t * dx) A B l m =
      (-1 : K) ^ (l.val + m.val + 1) * dx ^ 3 *
        ((B - t • A).updateCol m (A.col l)).det := by
  by_cases hdx : dx = 0
  · subst hdx
    rw [cauchyMinorY_def]
    simp only [zero_mul, zero_pow (by decide : 3 ≠ 0), mul_zero]
    let M7 := ((cauchyMatrix (0 : K) 0 A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
      (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
      (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl))
    change M7.det = 0
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro c
    dsimp only [M7, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.coe_fn_mk]
    rw [succAbove_inl_zero l, Equiv.symm_apply_apply, cauchyMatrix_def]
    cases (finSumFinEquiv (m := 4) (n := 4)).symm
        (((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl).succAbove c) <;>
      simp
  · let MY : Matrix (Fin 7) (Fin 7) K :=
      ((cauchyMatrix dx (t * dx) A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl))
    let e : Fin 3 ⊕ Fin 4 ≃ Fin 7 := finSumFinEquiv
    let MYB : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) K :=
      MY.submatrix e (minorColPerm l ∘ e)
    have hMYB_det : MYB.det = (-1 : K) ^ (l.val + 1) * MY.det := by
      have h1 : MYB = (MY.submatrix id (minorColPerm l)).reindex e.symm e.symm := by
        ext r c; simp [MYB]
      rw [h1, Matrix.det_reindex_self, ← Matrix.det_transpose (MY.submatrix id (minorColPerm l)),
        Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
      have hs : ((Equiv.Perm.sign (minorColPerm l) : ℤ) : K) = (-1 : K) ^ (l.val + 1) := by
        simpa using congrArg (Int.cast : ℤ → K) (sign_minorColPerm l)
      rw [show ((Equiv.Perm.sign (minorColPerm l) : ℤˣ) : K) =
        ((Equiv.Perm.sign (minorColPerm l) : ℤ) : K) from rfl, hs]
    let U₁₁ : Matrix (Fin 3) (Fin 3) K := dx • 1
    let U₁₂ : Matrix (Fin 3) (Fin 4) K := minorYBlockU12 t dx l m
    let U₂₁ : Matrix (Fin 4) (Fin 3) K := A.submatrix id l.succAbove
    let U₂₂ : Matrix (Fin 4) (Fin 4) K := minorYBlockU22 A B l m
    have hMYB_blocks : MYB = fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ := by
      ext (r | r') (c | c')
      · dsimp only [MYB, MY, e, U₁₁, Matrix.submatrix_apply, Matrix.reindex_apply,
          Equiv.coe_fn_mk, Function.comp_apply, fromBlocks_apply₁₁]
        rw [minor_row_castAdd, minor_col_castAdd, cauchyMatrix_def]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : l.succAbove r ≠ l.succAbove c := fun h ↦ hrc (Fin.succAbove_right_injective h)
          simp [hrc, hne]
      · dsimp only [MYB, MY, e, U₁₂, minorYBlockU12, Matrix.submatrix_apply, Matrix.reindex_apply,
          Equiv.coe_fn_mk, Function.comp_apply, fromBlocks_apply₁₂, Matrix.of_apply]
        rcases c' with ⟨_ | k, hk⟩
        · rw [minor_row_castAdd, show (⟨0, hk⟩ : Fin 4) = 0 from rfl,
            minor_col_natAdd_zero, cauchyMatrix_def]
          have hne : l.succAbove r ≠ l := Fin.succAbove_ne l r
          simp [hne]
        · rw [minor_row_castAdd,
            show (⟨k + 1, hk⟩ : Fin 4) = Fin.succ ⟨k, by omega⟩ from rfl,
            minor_col_natAdd_succ, cauchyMatrix_def]
          by_cases hrc : m.succAbove ⟨k, by omega⟩ = l.succAbove r
          · simp [hrc]
          · have hne : l.succAbove r ≠ m.succAbove ⟨k, by omega⟩ := Ne.symm hrc
            simp [hrc, hne]
      · dsimp only [MYB, MY, e, U₂₁, Matrix.submatrix_apply, Matrix.reindex_apply,
          Equiv.coe_fn_mk, Function.comp_apply, fromBlocks_apply₂₁, id]
        rw [minor_row_natAdd, minor_col_castAdd, cauchyMatrix_def]
        rfl
      · dsimp only [MYB, MY, e, U₂₂, minorYBlockU22, Matrix.submatrix_apply, Matrix.reindex_apply,
          Equiv.coe_fn_mk, Function.comp_apply, fromBlocks_apply₂₂, Matrix.of_apply]
        rcases c' with ⟨_ | k, hk⟩
        · rw [minor_row_natAdd, show (⟨0, hk⟩ : Fin 4) = 0 from rfl,
            minor_col_natAdd_zero, cauchyMatrix_def]
          rfl
        · rw [minor_row_natAdd,
            show (⟨k + 1, hk⟩ : Fin 4) = Fin.succ ⟨k, by omega⟩ from rfl,
            minor_col_natAdd_succ, cauchyMatrix_def]
          rfl
    have hC : U₂₁ * (dx⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)) * U₁₁ = U₂₁ := by
      simp [U₁₁, smul_smul, hdx]
    have hschur : MYB.det =
        dx ^ 3 * (U₂₂ - U₂₁ * (dx⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)) * U₁₂).det := by
      rw [hMYB_blocks, Matrix.det_fromBlocks_of_mul_eq_left U₁₂ U₂₂ hC]
      have hd1 : U₁₁.det = dx ^ 3 := by
        rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [hd1]
    have hS4_eq :
        U₂₂ - U₂₁ * (dx⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)) * U₁₂ = schur4Y t A B l m := by
      ext r c
      dsimp only [schur4Y, U₂₂, U₂₁, U₁₂, minorYBlockU22, minorYBlockU12]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.submatrix_apply, Matrix.of_apply, id, smul_eq_mul]
      rcases c with ⟨_ | k, hk⟩
      · simp
      · by_cases hjl : m.succAbove ⟨k, by omega⟩ = l
        · simp [hjl]
        · simp only [hjl, ↓reduceIte]
          obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hjl
          have hsum :
              (∑ x : Fin 3,
                (∑ j : Fin 3,
                  A r (l.succAbove j) * (dx⁻¹ * if j = x then 1 else 0)) *
                  if m.succAbove ⟨k, by omega⟩ = l.succAbove x then t * dx else 0) =
              t * A r (m.succAbove ⟨k, by omega⟩) := by
            rw [Finset.sum_eq_single idx]
            · rw [Finset.sum_eq_single idx]
              · simp only [↓reduceIte, mul_one, hidx]
                field_simp [hdx]
              · intro j _ hj
                simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ idx) hmem
            · intro x _ hx
              have hne : m.succAbove ⟨k, by omega⟩ ≠ l.succAbove x := by
                rw [← hidx]
                exact fun h ↦ hx (Fin.succAbove_right_injective h).symm
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ idx) hmem
          rw [hsum]
    rw [cauchyMinorY_def]
    change MY.det = (-1 : K) ^ (l.val + m.val + 1) * dx ^ 3 *
      ((B - t • A).updateCol m (A.col l)).det
    have hMY_elim : (-1 : K) ^ (l.val + 1) * MY.det =
        (-1 : K) ^ (l.val + 1) * ((-1 : K) ^ (l.val + m.val + 1) * dx ^ 3 *
          ((B - t • A).updateCol m (A.col l)).det) := by
      rw [← hMYB_det, hschur, hS4_eq, schur4Y_det]
      have hpow : (-1 : K) ^ (l.val + 1) * (-1 : K) ^ (l.val + m.val + 1) = (-1 : K) ^ m.val := by
        rw [← pow_add]
        fin_cases l <;> fin_cases m <;> norm_num
      calc
        dx ^ 3 * ((-1 : K) ^ m.val * ((B - t • A).updateCol m (A.col l)).det)
          = (-1 : K) ^ m.val * (dx ^ 3 * ((B - t • A).updateCol m (A.col l)).det) := by ring
        _ = ((-1 : K) ^ (l.val + 1) * (-1 : K) ^ (l.val + m.val + 1)) *
              (dx ^ 3 * ((B - t • A).updateCol m (A.col l)).det) := by rw [hpow]
        _ = (-1 : K) ^ (l.val + 1) * ((-1 : K) ^ (l.val + m.val + 1) * dx ^ 3 *
              ((B - t • A).updateCol m (A.col l)).det) := by ring
    have hsign_ne : ((-1 : K) ^ (l.val + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hsign_ne hMY_elim

/-- Generic `4 × 4` reduction for off-diagonal `K^{l+1}_{(m+1)x}` (`l ≠ m`, `dy = t dx`) (§2.3):
`K^l_{mx} = (-1)^(l + m) t dx³ det((B - t A)[m ← A_l])`. -/
theorem cauchyMinorX_offDiag_eq_det_updateCol {K : Type*} [Field K]
    (dx t : K) (A B : Matrix (Fin 4) (Fin 4) K) {l m : Fin 4} (hlm : l ≠ m) :
    cauchyMinorX dx (t * dx) A B l m =
      (-1 : K) ^ (l.val + m.val) * t * dx ^ 3 *
        ((B - t • A).updateCol m (A.col l)).det := by
  rw [cauchyMinorX_eq_neg_mul_cauchyMinorY_of_ne dx t A B hlm,
    cauchyMinorY_eq_det_updateCol dx t A B l m]
  have hpow : (-1 : K) ^ (l.val + m.val + 1) = -((-1 : K) ^ (l.val + m.val)) := by
    rw [pow_succ]; ring
  rw [hpow]
  ring

/-- Generic `4 × 4` reduction for diagonal `K^{l+1}_{(l+1)x}` (`dy = t dx`) (§2.3, line 376):
`K^l_{lx} = dx³ det((B - t A)[l ← B_l])`. -/
theorem cauchyMinorX_diag_eq_det_updateCol {K : Type*} [Field K]
    (dx t : K) (A B : Matrix (Fin 4) (Fin 4) K) (l : Fin 4) :
    cauchyMinorX dx (t * dx) A B l l =
      dx ^ 3 * ((B - t • A).updateCol l (B.col l)).det := by
  by_cases hdx : dx = 0
  · subst hdx
    rw [cauchyMinorX_def]
    simp only [zero_mul, zero_pow (by decide : 3 ≠ 0), mul_zero]
    let M7 := ((cauchyMatrix (0 : K) 0 A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
      (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
      (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
    change M7.det = 0
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro c
    dsimp only [M7, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.coe_fn_mk]
    rw [succAbove_inl_zero l, Equiv.symm_apply_apply, cauchyMatrix_def]
    cases (finSumFinEquiv (m := 4) (n := 4)).symm
        (((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl).succAbove c) <;>
      simp
  · have hlap := cauchyMatrix_det_eq_dx_mul_minorX_add_dy_mul_minorY dx (t * dx) A B l
    have hdetK : (cauchyMatrix dx (t * dx) A B).det = dx ^ 4 * (B - t • A).det := by
      rw [cauchyMatrix_det_of_ne_zero hdx (t * dx) A B, mul_div_cancel_right₀ t hdx]
    rw [hdetK, cauchyMinorY_eq_det_updateCol dx t A B l l] at hlap
    have hsign : (-1 : K) ^ (l.val + l.val + 1) = -1 := by
      fin_cases l <;> norm_num
    rw [hsign] at hlap
    have hcol : (B - t • A).det =
        ((B - t • A).updateCol l (B.col l)).det -
          t * ((B - t • A).updateCol l (A.col l)).det := by
      have hdecomp : (B - t • A).col l = B.col l + (-t) • A.col l := by
        ext r; simp [sub_eq_add_neg, neg_smul]
      have hup : (B - t • A).updateCol l ((B - t • A).col l) = B - t • A := by
        ext r c; by_cases hc : c = l <;> simp [hc]
      rw [← hup, hdecomp, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
      have hup1 : ((B - t • A).updateCol l (B.col l + (-t) • A.col l)).updateCol l (B.col l) =
          (B - t • A).updateCol l (B.col l) := by
        ext r c; by_cases hc : c = l <;> simp [hc]
      have hup2 : ((B - t • A).updateCol l (B.col l + (-t) • A.col l)).updateCol l (A.col l) =
          (B - t • A).updateCol l (A.col l) := by
        ext r c; by_cases hc : c = l <;> simp [hc]
      rw [hup1, hup2]
      ring
    rw [hcol] at hlap
    have hcancel : dx * (cauchyMinorX dx (t * dx) A B l l -
        dx ^ 3 * ((B - t • A).updateCol l (B.col l)).det) = 0 := by
      linear_combination -hlap
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hdx)

/-! ### 2. Cramer's Rule & Compatibility Equations for the 8×8 Block Cauchy System (§2.3) -/

private lemma adjugate_cauchyMatrix_inl_inl {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (m l : Fin 4) :
    (cauchyMatrix dx dy A B).adjugate (Sum.inl m) (Sum.inl l) =
      (-1 : R) ^ (l.val + m.val) * cauchyMinorX dx dy A B l m := by
  let M8 := (cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv
  have h1 : (cauchyMatrix dx dy A B).adjugate (Sum.inl m) (Sum.inl l) =
      M8.adjugate (finSumFinEquiv (m := 4) (n := 4) (Sum.inl m))
        (finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)) := by
    simp [M8]
  rw [h1, Matrix.adjugate_fin_succ_eq_det_submatrix, cauchyMinorX_def]
  fin_cases l <;> fin_cases m <;> rfl

private lemma adjugate_cauchyMatrix_inr_inl {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (m l : Fin 4) :
    (cauchyMatrix dx dy A B).adjugate (Sum.inr m) (Sum.inl l) =
      (-1 : R) ^ (l.val + (m.val + 4)) * cauchyMinorY dx dy A B l m := by
  let M8 := (cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv
  have h1 : (cauchyMatrix dx dy A B).adjugate (Sum.inr m) (Sum.inl l) =
      M8.adjugate (finSumFinEquiv (m := 4) (n := 4) (Sum.inr m))
        (finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)) := by
    simp [M8]
  rw [h1, Matrix.adjugate_fin_succ_eq_det_submatrix, cauchyMinorY_def]
  fin_cases l <;> fin_cases m <;> rfl

/-- Cramer's rule for `x`-derivatives in the `8 × 8` block Cauchy system (`e_solcaua`, `e_solcaub`):
if `K *ᵥ sol = [dζ, 0]`, then `|K| * sol(x, m) = ∑ l, (-1)^(l + m) K^l_{mx} dζ_l`. -/
theorem cauchyMatrix_mulVec_sol_x {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (dζ : Fin 4 → R) (sol : Fin 4 ⊕ Fin 4 → R)
    (hsol : (cauchyMatrix dx dy A B) *ᵥ sol = Sum.elim dζ 0) (m : Fin 4) :
    (cauchyMatrix dx dy A B).det * sol (Sum.inl m) =
      ∑ l : Fin 4, (-1 : R) ^ (l.val + m.val) * cauchyMinorX dx dy A B l m * dζ l := by
  have hadj := congrFun (congrArg ((cauchyMatrix dx dy A B).adjugate *ᵥ ·) hsol) (Sum.inl m)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul] at hadj
  rw [hadj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [adjugate_cauchyMatrix_inl_inl, mul_assoc]

/-- Cramer's rule for `y`-derivatives in the `8 × 8` block Cauchy system (`e_solcaua`, `e_solcaub`):
if `K *ᵥ sol = [dζ, 0]`, then `|K| * sol(y, m) = ∑ l, (-1)^(l + m) K^l_{my} dζ_l`. -/
theorem cauchyMatrix_mulVec_sol_y {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (dζ : Fin 4 → R) (sol : Fin 4 ⊕ Fin 4 → R)
    (hsol : (cauchyMatrix dx dy A B) *ᵥ sol = Sum.elim dζ 0) (m : Fin 4) :
    (cauchyMatrix dx dy A B).det * sol (Sum.inr m) =
      ∑ l : Fin 4, (-1 : R) ^ (l.val + m.val) * cauchyMinorY dx dy A B l m * dζ l := by
  have hadj := congrFun (congrArg ((cauchyMatrix dx dy A B).adjugate *ᵥ ·) hsol) (Sum.inr m)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul] at hadj
  rw [hadj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hpow : ∀ l : Fin 4, (-1 : R) ^ (l.val + (m.val + 4)) = (-1 : R) ^ (l.val + m.val) := by
    intro l
    rw [show l.val + (m.val + 4) = (l.val + m.val) + 4 by omega, pow_add]
    norm_num
  simp [adjugate_cauchyMatrix_inr_inl, hpow, mul_assoc]

/-- Compatibility condition along characteristic directions (`|K| = 0`) from boundedness of
`∂ζ_m / ∂x` (`e_cdrodx` and counterparts). -/
theorem cauchyMatrix_compat_x_of_det_eq_zero {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (dζ : Fin 4 → R) (sol : Fin 4 ⊕ Fin 4 → R)
    (hsol : (cauchyMatrix dx dy A B) *ᵥ sol = Sum.elim dζ 0)
    (hdet : (cauchyMatrix dx dy A B).det = 0) (m : Fin 4) :
    ∑ l : Fin 4, (-1 : R) ^ (l.val + m.val) * cauchyMinorX dx dy A B l m * dζ l = 0 := by
  rw [← cauchyMatrix_mulVec_sol_x dx dy A B dζ sol hsol m, hdet, zero_mul]

/-- Compatibility condition along characteristic directions (`|K| = 0`) from boundedness of
`∂ζ_m / ∂y`. -/
theorem cauchyMatrix_compat_y_of_det_eq_zero {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (dζ : Fin 4 → R) (sol : Fin 4 ⊕ Fin 4 → R)
    (hsol : (cauchyMatrix dx dy A B) *ᵥ sol = Sum.elim dζ 0)
    (hdet : (cauchyMatrix dx dy A B).det = 0) (m : Fin 4) :
    ∑ l : Fin 4, (-1 : R) ^ (l.val + m.val) * cauchyMinorY dx dy A B l m * dζ l = 0 := by
  rw [← cauchyMatrix_mulVec_sol_y dx dy A B dζ sol hsol m, hdet, zero_mul]

/-! ### 3. Explicit Formulas for the 16 `x`-Derivative Euler Cofactors (§3.2 & Appendix A) -/

private lemma euler_updateCol_B_det (γ u v H t : ℝ) (l : Fin 4) :
    ((eulerFluxJacY γ u v H - t • eulerFluxJacX γ u v H).updateCol l
      ((eulerFluxJacY γ u v H).col l)).det =
    match l with
    | 0 => -(u * t - v) *
        (v * (u * t - v) ^ 2 - (γ - 1) * v * (1 + t ^ 2) * H +
          (γ - 1) * (u * t + v) * kineticEnergy u v +
          2 * (γ - 1) * t ^ 2 * v * kineticEnergy u v)
    | 1 => (u * t - v) *
        ((γ - 1) ^ 2 * t * u * kineticEnergy u v +
          (γ - 1) * kineticEnergy u v * (u * t - v) +
          v ^ 2 * (u * t - v) + (γ - 1) * H * v -
          (γ - 1) ^ 2 * H * t * u + (γ - 1) * t * u * kineticEnergy u v)
    | 2 => (u * t - v) *
        (-v ^ 3 + 3 * t * u * v ^ 2 - (γ - 1) * H * (u * t - v) -
          2 * t ^ 2 * u ^ 2 * v + (γ - 1) ^ 2 * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) * H * t ^ 2 * v - (γ - 1) ^ 2 * H * t ^ 2 * v +
          (γ - 1) * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) * kineticEnergy u v * (u * t - v))
    | 3 => (u * t - v) *
        (-(γ - 1) * H * (u * t - v) - (γ - 1) * v * kineticEnergy u v -
          v * (u * t - v) ^ 2 - (γ - 1) ^ 2 * t * u * kineticEnergy u v -
          (γ - 1) * t ^ 2 * v * kineticEnergy u v -
          (γ - 1) ^ 2 * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) ^ 2 * H * t * u + (γ - 1) ^ 2 * H * t ^ 2 * v) := by
  fin_cases l <;>
    (rw [Matrix.det_fin_four];
     simp only [Matrix.updateCol_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.col_apply,
       smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
       Matrix.of_apply, Fin.isValue];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'];
     ring)

/-- Explicit `4 × 4` determinant `det((B - t A)[m ← A_l])` for the 2D compressible Euler flux
Jacobians across all `l, m ∈ Fin 4`. -/
theorem euler_updateCol_A_det (γ u v H t : ℝ) (l m : Fin 4) :
    ((eulerFluxJacY γ u v H - t • eulerFluxJacX γ u v H).updateCol m
      ((eulerFluxJacX γ u v H).col l)).det =
    match l, m with
    | 0, 0 => -(u * t - v) *
        (u * (u * t - v) ^ 2 + 2 * (γ - 1) * u * kineticEnergy u v +
          (γ - 1) * t * v * kineticEnergy u v + (γ - 1) * t ^ 2 * u * kineticEnergy u v -
          (γ - 1) * H * (1 + t ^ 2) * u)
    | 1, 0 => (u * t - v) * (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v)
    | 2, 0 => (u * t - v) * (-2 * t * kineticEnergy u v + γ * v * (t * v + u))
    | 3, 0 => -(u * t - v) * (γ - 1) * (t * v + u)
    | 0, 1 => (γ - 1) * kineticEnergy u v * (u * t - v) *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v)
    | 1, 1 => -(u * t - v) *
        ((γ - 1) * kineticEnergy u v * (t * (u * t - v) - γ * u) + t ^ 2 * u ^ 3 +
          2 * u * v ^ 2 - 3 * t * u ^ 2 * v +
          (γ - 1) * H * ((γ - 2) * u - t * (u * t - v)))
    | 2, 1 => (u * t - v) *
        (-u ^ 2 * (u * t - v) +
          (γ - 1) * ((γ + 1) * v - t * u) * kineticEnergy u v +
          (γ - 1) * H * (t * u - (γ - 1) * v))
    | 3, 1 => -(γ - 1) * (u * t - v) *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v)
    | 0, 2 => -(γ - 1) * t * kineticEnergy u v * (u * t - v) *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v)
    | 1, 2 => (u * t - v) *
        ((γ - 1) * ((γ + 1) * t * u - v) * kineticEnergy u v +
          v ^ 2 * (u * t - v) +
          (γ - 1) * H * (v - (γ - 1) * t * u))
    | 2, 2 => -(u * t - v) * t *
        ((γ - 1) * H * ((γ - 1) * v - t * u) - 2 * (γ - 1) * v * kineticEnergy u v -
          (γ - 1) ^ 2 * v * kineticEnergy u v + u ^ 2 * (u * t - v) +
          (γ - 1) * t * u * kineticEnergy u v)
    | 3, 2 => (γ - 1) * t * (u * t - v) *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v)
    | 0, 3 => -(γ - 1) * kineticEnergy u v * (u * t - v) * (u + t * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H)
    | 1, 3 => (u * t - v) *
        (2 * (γ - 1) * kineticEnergy u v + γ * (u * t - v) * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H)
    | 2, 3 => (u * t - v) *
        (-u * (u * t - v) + (γ - 1) * t * v ^ 2 + (γ - 1) * u * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H)
    | 3, 3 => -(u * t - v) *
        (u * (u * t - v) ^ 2 + γ * (γ - 1) * u * kineticEnergy u v +
          (γ - 1) * t ^ 2 * u * kineticEnergy u v +
          (γ - 1) ^ 2 * t * v * kineticEnergy u v -
          (γ - 1) ^ 2 * H * u - (γ - 1) ^ 2 * H * t * v -
          (γ - 1) * H * t ^ 2 * u + (γ - 1) * H * t * v) := by
  fin_cases l <;> fin_cases m <;>
    (rw [Matrix.det_fin_four];
     simp only [Matrix.updateCol_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.col_apply,
       smul_eq_mul, eulerFluxJacX_apply, eulerFluxJacY_apply, kineticEnergy_def,
       Matrix.of_apply, Fin.isValue];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'];
     ring)

/-- Explicit polynomial formula for `K^1_{1x}` (`m = 0, l = 0`) (§3.2, line 752). -/
theorem cauchyMinorX_euler_0_0 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 0 =
      -dx ^ 3 * (u * t - v) *
        (v * (u * t - v) ^ 2 - (γ - 1) * v * (1 + t ^ 2) * H +
          (γ - 1) * (u * t + v) * kineticEnergy u v +
          2 * (γ - 1) * t ^ 2 * v * kineticEnergy u v) := by
  rw [cauchyMinorX_diag_eq_det_updateCol, euler_updateCol_B_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{1x}` (`m = 0, l = 1`) (§3.2, line 753). -/
theorem cauchyMinorX_euler_0_1 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 0 =
      -dx ^ 2 * (t * dx) * (u * t - v) *
        (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{1x}` (`m = 0, l = 2`) (§3.2, line 754). -/
theorem cauchyMinorX_euler_0_2 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 0 =
      dx ^ 2 * (t * dx) * (u * t - v) *
        (-2 * t * kineticEnergy u v + γ * v * (t * v + u)) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{1x}` (`m = 0, l = 3`) (§3.2, line 744). -/
theorem cauchyMinorX_euler_0_3 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 0 =
      dx ^ 2 * (t * dx) * (u * t - v) * (γ - 1) * (t * v + u) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{2x}` (`m = 1, l = 0`) (Appendix A, line 1173). -/
theorem cauchyMinorX_euler_1_0 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 1 =
      -dx ^ 3 * (γ - 1) * t * kineticEnergy u v * (u * t - v) *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{2x}` (`m = 1, l = 1`) (Appendix A, line 1174). -/
theorem cauchyMinorX_euler_1_1 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 1 =
      dx ^ 3 * (u * t - v) *
        ((γ - 1) ^ 2 * t * u * kineticEnergy u v +
          (γ - 1) * kineticEnergy u v * (u * t - v) +
          v ^ 2 * (u * t - v) + (γ - 1) * H * v -
          (γ - 1) ^ 2 * H * t * u + (γ - 1) * t * u * kineticEnergy u v) := by
  rw [cauchyMinorX_diag_eq_det_updateCol, euler_updateCol_B_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{2x}` (`m = 1, l = 2`) (Appendix A, line 1175). -/
theorem cauchyMinorX_euler_1_2 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 1 =
      -dx ^ 3 * t * (u * t - v) *
        (-u ^ 2 * (u * t - v) +
          (γ - 1) * ((γ + 1) * v - t * u) * kineticEnergy u v +
          (γ - 1) * H * (t * u - (γ - 1) * v)) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{2x}` (`m = 1, l = 3`) (Appendix A, line 1176). -/
theorem cauchyMinorX_euler_1_3 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 1 =
      -dx ^ 3 * (γ - 1) * t * (u * t - v) *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{3x}` (`m = 2, l = 0`) (Appendix A, line 1182). -/
theorem cauchyMinorX_euler_2_0 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 2 =
      -dx ^ 3 * (γ - 1) * t ^ 2 * kineticEnergy u v * (u * t - v) *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{3x}` (`m = 2, l = 1`) (Appendix A, line 1183). -/
theorem cauchyMinorX_euler_2_1 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 2 =
      -dx ^ 3 * t * (u * t - v) *
        ((γ - 1) * ((γ + 1) * t * u - v) * kineticEnergy u v +
          v ^ 2 * (u * t - v) +
          (γ - 1) * H * (v - (γ - 1) * t * u)) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{3x}` (`m = 2, l = 2`) (Appendix A, lines 1184–1185). -/
theorem cauchyMinorX_euler_2_2 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 2 =
      dx ^ 3 * (u * t - v) *
        (-v ^ 3 + 3 * t * u * v ^ 2 - (γ - 1) * H * (u * t - v) -
          2 * t ^ 2 * u ^ 2 * v + (γ - 1) ^ 2 * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) * H * t ^ 2 * v - (γ - 1) ^ 2 * H * t ^ 2 * v +
          (γ - 1) * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) * kineticEnergy u v * (u * t - v)) := by
  rw [cauchyMinorX_diag_eq_det_updateCol, euler_updateCol_B_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{3x}` (`m = 2, l = 3`) (Appendix A, line 1186). -/
theorem cauchyMinorX_euler_2_3 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 2 =
      -dx ^ 3 * (γ - 1) * t ^ 2 * (u * t - v) *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{4x}` (`m = 3, l = 0`) (Appendix A, line 1192). -/
theorem cauchyMinorX_euler_3_0 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 3 =
      dx ^ 3 * (γ - 1) * t * kineticEnergy u v * (u * t - v) * (u + t * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{4x}` (`m = 3, l = 1`) (Appendix A, line 1193). -/
theorem cauchyMinorX_euler_3_1 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 3 =
      dx ^ 3 * t * (u * t - v) *
        (2 * (γ - 1) * kineticEnergy u v + γ * (u * t - v) * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{4x}` (`m = 3, l = 2`) (Appendix A, line 1194). -/
theorem cauchyMinorX_euler_3_2 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 3 =
      -dx ^ 3 * t * (u * t - v) *
        (-u * (u * t - v) + (γ - 1) * t * v ^ 2 + (γ - 1) * u * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorX_offDiag_eq_det_updateCol _ _ _ _ (by decide), euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{4x}` (`m = 3, l = 3`) (Appendix A, lines 1195–1196). -/
theorem cauchyMinorX_euler_3_3 (γ u v H dx t : ℝ) :
    cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 3 =
      dx ^ 3 * (u * t - v) *
        (-(γ - 1) * H * (u * t - v) - (γ - 1) * v * kineticEnergy u v -
          v * (u * t - v) ^ 2 - (γ - 1) ^ 2 * t * u * kineticEnergy u v -
          (γ - 1) * t ^ 2 * v * kineticEnergy u v -
          (γ - 1) ^ 2 * t ^ 2 * v * kineticEnergy u v +
          (γ - 1) ^ 2 * H * t * u + (γ - 1) ^ 2 * H * t ^ 2 * v) := by
  rw [cauchyMinorX_diag_eq_det_updateCol, euler_updateCol_B_det]
  norm_num; ring

end

end Papers.arxiv_2305_03499
