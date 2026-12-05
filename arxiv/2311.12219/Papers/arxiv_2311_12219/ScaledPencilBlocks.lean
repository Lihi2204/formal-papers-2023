/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.ScaledPencilU

import PaperLib.Analysis.Spectral.RiccatiDecoupling.NilpotentSylvester
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Zero-Evaluation Blocks, Nilpotency, and Characteristic Polynomial of `\wh V(0)`

This module evaluates all nine blocks of `\wh V(0)` whenever `M 0 = D_{11}` and `W_{\rho+1}` is
invertible, proves nilpotency of `V_{11}` and `V_{33}^{-1} U_{33}`, invertibility of `V_{33}`, and
derives the exact factorization `pencilCharPoly_hatPencil_zero` for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Section 3).

## Main declarations

* `Papers.arxiv_2311_12219.hatV11`, `Papers.arxiv_2311_12219.hatV21`,
  `Papers.arxiv_2311_12219.hatV22`, `Papers.arxiv_2311_12219.hatZRight`,
  `Papers.arxiv_2311_12219.hatV23`, `Papers.arxiv_2311_12219.hatV33`:
  zero-evaluation blocks of `\wh V(0)`.
* `Papers.arxiv_2311_12219.hatBlock11_hatPencilV_zero`–
  `Papers.arxiv_2311_12219.hatBlock33_hatPencilV_zero`:
  evaluation of all nine block projections of `hatPencilV Ξ Ξc D ρ M 0`.
* `Papers.arxiv_2311_12219.isNilpotent_hatV11`, `Papers.arxiv_2311_12219.isUnit_hatV33`,
  `Papers.arxiv_2311_12219.isNilpotent_hatV33_inv_mul_hatU33`,
  `Papers.arxiv_2311_12219.pencilCharPoly_hatPencil_zero`:
  nilpotency, invertibility, and characteristic polynomial factorization at `z = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{whuv})` (`lines 763-863`): `hatV11`–`hatV33`, `isNilpotent_hatV11`,
  `isUnit_hatV33`, `isNilpotent_hatV33_inv_mul_hatU33`, `pencilCharPoly_hatPencil_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Zero-evaluation blocks of `\wh V(0)` -/

section HatVPencilZero

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Nilpotent `(1,1)` block `V_{11} = diag(N_1, ..., N_{ρ-1})` of `\wh V(0)`. -/
def hatV11 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Matrix (HatIdx1 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.blk.1 = q.blk.1 ∧ (p.sub : ℕ) + 1 = (q.sub : ℕ) ∧ (p.rep : ℕ) = (q.rep : ℕ)
    then 1 else 0

/-- Definitional unfolding of `hatV11`. -/
theorem hatV11_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    hatV11 s ρ = Matrix.of fun p q ↦
      if p.blk.1 = q.blk.1 ∧ (p.sub : ℕ) + 1 = (q.sub : ℕ) ∧ (p.rep : ℕ) = (q.rep : ℕ)
      then 1 else 0 := by rfl

/-- Entrywise formula for `hatV11`. -/
@[simp, grind =]
theorem hatV11_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p q : HatIdx1 s ρ) :
    hatV11 s ρ p q =
      if p.blk.1 = q.blk.1 ∧ (p.sub : ℕ) + 1 = (q.sub : ℕ) ∧ (p.rep : ℕ) = (q.rep : ℕ)
      then 1 else 0 := by rfl

private lemma hatV11_pow_ne_zero {k : ℕ} {s : Fin k → ℕ} {ρ : Fin k} (m : ℕ)
    (p q : HatIdx1 s ρ) (h : ((hatV11 s ρ) ^ m) p q ≠ 0) :
    p.sub.1 + m ≤ q.sub.1 := by
  induction m generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq] at h
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hr1 : ((hatV11 s ρ) ^ m) p r ≠ 0 := left_ne_zero_of_mul hr
    have hr2 : hatV11 s ρ r q ≠ 0 := right_ne_zero_of_mul hr
    have hle := ih p r hr1
    rw [hatV11_apply] at hr2
    split_ifs at hr2 with hcond
    · omega
    · simp at hr2

/-- `hatV11 s ρ` is nilpotent (`(hatV11 s ρ) ^ ρ.1 = 0`). -/
theorem isNilpotent_hatV11 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    IsNilpotent (hatV11 s ρ) := by
  refine ⟨ρ.1, ?_⟩
  ext p q
  rw [Matrix.zero_apply]
  by_contra h
  have hle := hatV11_pow_ne_zero ρ.1 p q h
  have hq : q.sub.1 < q.blk.1.1 + 1 := q.sub.isLt
  have hblk : q.blk.1.1 < ρ.1 := q.blk.2
  omega

/-- Lower-left block `V_{21}` of `\wh V(0)` carrying `S_1, ..., S_{ρ-1}` (`line 785`). -/
noncomputable def hatV21 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx2 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then jordanS Ξ Ξc D ρ q.blk.1 p.rep q.rep else 0

/-- Definitional unfolding of `hatV21`. -/
theorem hatV21_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatV21 Ξ Ξc D ρ = Matrix.of fun p q ↦
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then jordanS Ξ Ξc D ρ q.blk.1 p.rep q.rep else 0 :=
  by rfl

/-- Entrywise formula for `hatV21`. -/
@[simp, grind =]
theorem hatV21_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx2 s ρ) (q : HatIdx1 s ρ) :
    hatV21 Ξ Ξc D ρ p q =
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then jordanS Ξ Ξc D ρ q.blk.1 p.rep q.rep else 0 :=
  by rfl

/-- Middle block `V_{22} = \Theta_\rho` of `\wh V(0)` indexed by `HatIdx2 s ρ`. -/
noncomputable def hatV22 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ :=
  (jordanTheta Ξ Ξc D ρ).submatrix (hatIdx2Equiv s ρ) (hatIdx2Equiv s ρ)

/-- Definitional unfolding of `hatV22`. -/
theorem hatV22_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatV22 Ξ Ξc D ρ = (jordanTheta Ξ Ξc D ρ).submatrix (hatIdx2Equiv s ρ) (hatIdx2Equiv s ρ) :=
  by rfl

/-- Entrywise formula for `hatV22`. -/
@[simp, grind =]
theorem hatV22_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p q : HatIdx2 s ρ) :
    hatV22 Ξ Ξc D ρ p q = jordanTheta Ξ Ξc D ρ (p.sub, p.rep) (q.sub, q.rep) := by rfl

/-- `hatV22 Ξ Ξc D ρ` is a unit if and only if `jordanTheta Ξ Ξc D ρ` is a unit. -/
theorem isUnit_hatV22_iff (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    IsUnit (hatV22 Ξ Ξc D ρ) ↔ IsUnit (jordanTheta Ξ Ξc D ρ) := by
  simp only [isUnit_iff_isUnit_det, hatV22_def, det_submatrix_equiv_self]

/-- Characteristic polynomial of `hatV22 Ξ Ξc D ρ` equals `(jordanTheta Ξ Ξc D ρ).charpoly`. -/
theorem charpoly_hatV22 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    (hatV22 Ξ Ξc D ρ).charpoly = (jordanTheta Ξ Ξc D ρ).charpoly := by
  rw [← pencilCharPoly_one, ← pencilCharPoly_one (jordanTheta Ξ Ξc D ρ), hatV22_def]
  simp only [pencilCharPoly_def]
  rw [show ((X : ℂ[X]) • (1 : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ).map C -
      ((jordanTheta Ξ Ξc D ρ).submatrix (hatIdx2Equiv s ρ) (hatIdx2Equiv s ρ)).map C) =
      ((X : ℂ[X]) • (1 : Matrix (Fin (ρ.1 + 1) × Fin (s ρ)) _ ℂ).map C -
        (jordanTheta Ξ Ξc D ρ).map C).submatrix (hatIdx2Equiv s ρ) (hatIdx2Equiv s ρ) from by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.one_apply]
    have hp : hatIdx2Equiv s ρ p = (p.sub, p.rep) := rfl
    have hq : hatIdx2Equiv s ρ q = (q.sub, q.rep) := rfl
    rw [hp, hq]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hpq' : (p.sub, p.rep) ≠ (q.sub, q.rep) := fun h ↦
        hpq (HatIdx2.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      simp [hpq, hpq']]
  exact det_submatrix_equiv_self (hatIdx2Equiv s ρ) _

/-- Top-right block `Z_{\rho+1,\rho+1..k}` inside `V_{33}` (`lines 727-732`). -/
noncomputable def hatZRight (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (TailSuccTopIdx s ρ) (HatIdx3Bot s ρ) ℂ :=
  Matrix.of fun p q ↦
    if q.sub.1 + 1 ≤ q.blk.1.1 - ρ.1 then
      jordanB Ξ Ξc D p.1.1 q.blk.1 (Fin.last p.1.1.1) q.sub.succ p.2 q.rep
    else 0

/-- Definitional unfolding of `hatZRight`. -/
theorem hatZRight_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatZRight Ξ Ξc D ρ = Matrix.of fun p q ↦
      if q.sub.1 + 1 ≤ q.blk.1.1 - ρ.1 then
        jordanB Ξ Ξc D p.1.1 q.blk.1 (Fin.last p.1.1.1) q.sub.succ p.2 q.rep
      else 0 := by rfl

/-- Entrywise formula for `hatZRight`. -/
@[simp, grind =]
theorem hatZRight_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : TailSuccTopIdx s ρ) (q : HatIdx3Bot s ρ) :
    hatZRight Ξ Ξc D ρ p q =
      if q.sub.1 + 1 ≤ q.blk.1.1 - ρ.1 then
        jordanB Ξ Ξc D p.1.1 q.blk.1 (Fin.last p.1.1.1) q.sub.succ p.2 q.rep
      else 0 := by rfl

/-- `(2,3)` block `V_{23}` of `\wh V(0)` (`lines 790-797`). -/
noncomputable def hatV23 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx2 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun p q ↦ match q with
  | .inl q' => if p.sub = Fin.last ρ.1 then jordanWTopRight Ξ Ξc D ρ p.rep q' else 0
  | .inr q' =>
      if p.sub = Fin.last ρ.1 ∧ q'.sub.1 + 1 ≤ q'.blk.1.1 - ρ.1 then
        jordanB Ξ Ξc D ρ q'.blk.1 (Fin.last ρ.1) q'.sub.succ p.rep q'.rep
      else 0

/-- Definitional unfolding of `hatV23`. -/
theorem hatV23_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatV23 Ξ Ξc D ρ = Matrix.of fun p q ↦ match q with
    | .inl q' => if p.sub = Fin.last ρ.1 then jordanWTopRight Ξ Ξc D ρ p.rep q' else 0
    | .inr q' =>
        if p.sub = Fin.last ρ.1 ∧ q'.sub.1 + 1 ≤ q'.blk.1.1 - ρ.1 then
          jordanB Ξ Ξc D ρ q'.blk.1 (Fin.last ρ.1) q'.sub.succ p.rep q'.rep
        else 0 := by rfl

/-- Entrywise formula for `hatV23`. -/
@[simp, grind =]
theorem hatV23_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx2 s ρ) (q : HatIdx3 s ρ) :
    hatV23 Ξ Ξc D ρ p q = match q with
    | .inl q' => if p.sub = Fin.last ρ.1 then jordanWTopRight Ξ Ξc D ρ p.rep q' else 0
    | .inr q' =>
        if p.sub = Fin.last ρ.1 ∧ q'.sub.1 + 1 ≤ q'.blk.1.1 - ρ.1 then
          jordanB Ξ Ξc D ρ q'.blk.1 (Fin.last ρ.1) q'.sub.succ p.rep q'.rep
        else 0 := by rfl

/-- `(3,3)` block `V_{33}` of `\wh V(0)` (`lines 799-805`). -/
noncomputable def hatV33 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx3 s ρ) (HatIdx3 s ρ) ℂ :=
  fromBlocks (jordanWSucc Ξ Ξc D ρ) (hatZRight Ξ Ξc D ρ) 0 1

/-- Definitional unfolding of `hatV33`. -/
theorem hatV33_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatV33 Ξ Ξc D ρ = fromBlocks (jordanWSucc Ξ Ξc D ρ) (hatZRight Ξ Ξc D ρ) 0 1 := by rfl

private lemma zero_pow_scaledExpB_pos {ρ i j : Fin k} {l : Fin (i.1 + 1)} {m : Fin (j.1 + 1)}
    (hi : i < ρ) : (0 : ℂ) ^ scaledExpB ρ i j l m = 0 := by
  refine zero_pow fun h0 ↦ ?_
  have h := (scaledExpB_eq_zero_iff ρ i j l m).mp h0
  exact hi.not_ge h.1.1

private lemma zero_pow_scaledExpB_castSucc {ρ ip : Fin k} (lp : Fin ip.1)
    (j : Fin k) (m : Fin (j.1 + 1)) : (0 : ℂ) ^ scaledExpB ρ ip j lp.castSucc m = 0 := by
  refine zero_pow fun h0 ↦ ?_
  have h := (scaledExpB_eq_zero_iff ρ ip j lp.castSucc m).mp h0
  have hl := congrArg Fin.val h.1.2
  simp only [Fin.val_castSucc, Fin.val_last] at hl
  exact lp.isLt.ne hl

/-- At `z = 0`, block `(1,1)` of `hatPencilV` equals `hatV11 s ρ`. -/
theorem hatBlock11_hatPencilV_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) :
    hatBlock11 (hatPencilV Ξ Ξc D ρ M 0) = hatV11 s ρ := by
  ext p q
  rw [hatBlock11_apply, hatPencilV_def, submatrix_mul_hatG_inl, hatPermL_apply_inl, hatV11_apply]
  simp only [scaledV_apply, zero_pow_scaledExpB_pos p.blk.2, zero_mul, add_zero]
  have hsum0 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      jordanNilp s ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : p.blk.1 ≠ i.1 := (p.blk.2.trans i.2).ne
      simp [jordanNilp_apply, hne]
    · rfl
  rw [hsum0, add_zero, jordanNilp_apply]

/-- At `z = 0`, block `(1,2)` of `hatPencilV` equals `0`. -/
theorem hatBlock12_hatPencilV_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) :
    hatBlock12 (hatPencilV Ξ Ξc D ρ M 0) = 0 := by
  ext p q
  rw [hatBlock12_apply, hatPencilV_def, submatrix_mul_hatG_inr_inl, hatPermL_apply_inl,
    Matrix.zero_apply]
  simp only [scaledV_apply, zero_pow_scaledExpB_pos p.blk.2, zero_mul, add_zero]
  have h1 : jordanNilp s ⟨p.blk.1, p.sub, p.rep⟩ ⟨ρ, q.sub, q.rep⟩ = 0 := by
    simp [jordanNilp_apply, p.blk.2.ne]
  have h2 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      jordanNilp s ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      simp [jordanNilp_apply, (p.blk.2.trans i.2).ne]
    · rfl
  rw [h1, h2, add_zero]

/-- At `z = 0`, block `(1,3)` of `hatPencilV` equals `0`. -/
theorem hatBlock13_hatPencilV_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) :
    hatBlock13 (hatPencilV Ξ Ξc D ρ M 0) = 0 := by
  ext p q
  rw [hatBlock13_apply, hatPencilV_def, submatrix_mul_hatG_inr_inr, Matrix.zero_apply,
    hatPermL_apply_inl]
  rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩ <;>
    simp [scaledV_apply, zero_pow_scaledExpB_pos p.blk.2, jordanNilp_apply, (p.blk.2.trans hjq).ne]

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D`, block `(2,1)` of `hatPencilV` equals
`hatV21 Ξ Ξc D ρ`. -/
theorem hatBlock21_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    hatBlock21 (hatPencilV Ξ Ξc D ρ M 0) = hatV21 Ξ Ξc D ρ := by
  ext ⟨lp, up⟩ ⟨⟨jq, hjq⟩, lq, uq⟩
  rw [hatBlock21_apply, hatPencilV_def, submatrix_mul_hatG_inl, hatV21_apply]
  simp only [hatPermL_apply_inr_inl, scaledV_apply, hM0]
  have hnilp1 : jordanNilp s ⟨ρ, lp, up⟩ ⟨jq, lq, uq⟩ = 0 := by
    simp [jordanNilp_apply, hjq.ne']
  have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u, jordanNilp s ⟨ρ, lp, up⟩ ⟨i.1, 0, u⟩ = 0 :=
    fun i u ↦ by simp [jordanNilp_apply, i.2.ne]
  simp only [hnilp1, zero_add, hnilp2]
  by_cases hlast : lp = Fin.last ρ.1
  · subst hlast
    by_cases hq0 : lq.1 = 0
    · have hq_eq : lq = 0 := Fin.ext hq0
      subst hq_eq
      have hexp1 : scaledExpB ρ ρ jq (Fin.last ρ.1) 0 = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, Nat.zero_le _⟩
      have hexp2 : ∀ i : { i : Fin k // ρ < i },
          scaledExpB ρ ρ i.1 (Fin.last ρ.1) 0 = 0 := fun i ↦ by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, Nat.zero_le _⟩
      simp [hexp1, hexp2, jordanS_def, jordanB_apply, jordanWTopRight_def, Matrix.mul_apply,
        Fintype.sum_sigma]
    · have hexp_pos : 0 < scaledExpB ρ ρ jq (Fin.last ρ.1) lq :=
        Nat.pos_of_ne_zero fun h0 ↦
          hq0 (Nat.eq_zero_of_le_zero (by
            have h' := (scaledExpB_eq_zero_iff ρ ρ jq (Fin.last ρ.1) lq).mp h0
            have : jq.1 < ρ.1 := hjq; omega))
      simp [hq0, zero_pow hexp_pos.ne']
  · have hpos1 : 0 < scaledExpB ρ ρ jq lp lq :=
      Nat.pos_of_ne_zero fun h0 ↦ hlast ((scaledExpB_eq_zero_iff ρ ρ jq lp lq).mp h0).1.2
    have hpos2 : ∀ i : { i : Fin k // ρ < i }, 0 < scaledExpB ρ ρ i.1 lp 0 := fun i ↦
      Nat.pos_of_ne_zero fun h0 ↦ hlast ((scaledExpB_eq_zero_iff ρ ρ i.1 lp 0).mp h0).1.2
    simp only [hlast, false_and, ↓reduceIte, zero_pow hpos1.ne', zero_mul]
    split_ifs <;> simp [fun i ↦ (hpos2 i).ne']

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D`, block `(2,2)` of `hatPencilV` equals
`hatV22 Ξ Ξc D ρ`. -/
theorem hatBlock22_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    hatBlock22 (hatPencilV Ξ Ξc D ρ M 0) = hatV22 Ξ Ξc D ρ := by
  ext ⟨lp, up⟩ ⟨lq, uq⟩
  rw [hatBlock22_apply, hatPencilV_def, submatrix_mul_hatG_inr_inl, hatV22_apply, jordanTheta_apply]
  simp only [hatPermL_apply_inr_inl, scaledV_apply, hM0]
  have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u, jordanNilp s ⟨ρ, lp, up⟩ ⟨i.1, 0, u⟩ = 0 :=
    fun i u ↦ by simp [jordanNilp_apply, i.2.ne]
  simp only [hnilp2, zero_add]
  by_cases hq0 : lq.1 = 0
  · have hq_eq : lq = 0 := Fin.ext hq0
    subst hq_eq
    have hnilp1 : jordanNilp s ⟨ρ, lp, up⟩ ⟨ρ, 0, uq⟩ = 0 := by simp [jordanNilp_apply]
    by_cases hlast : lp = Fin.last ρ.1
    · subst hlast
      have hexp1 : scaledExpB ρ ρ ρ (Fin.last ρ.1) 0 = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, Nat.zero_le _⟩
      have hexp2 : ∀ i : { i : Fin k // ρ < i },
          scaledExpB ρ ρ i.1 (Fin.last ρ.1) 0 = 0 := fun i ↦ by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, Nat.zero_le _⟩
      simp only [hnilp1, zero_add, hexp1, pow_zero, one_mul, Fin.val_zero, and_self, ↓reduceIte,
        hexp2, Fin.val_last, Nat.add_one_ne_zero, jordanS_def, Matrix.add_apply, jordanB_apply,
        jordanWTopRight_def, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
    · have hpos1 : 0 < scaledExpB ρ ρ ρ lp 0 :=
        Nat.pos_of_ne_zero fun h0 ↦ hlast ((scaledExpB_eq_zero_iff ρ ρ ρ lp 0).mp h0).1.2
      have hpos2 : ∀ i : { i : Fin k // ρ < i }, 0 < scaledExpB ρ ρ i.1 lp 0 := fun i ↦
        Nat.pos_of_ne_zero fun h0 ↦ hlast ((scaledExpB_eq_zero_iff ρ ρ i.1 lp 0).mp h0).1.2
      have hne_val : lp.1 ≠ ρ.1 := fun h ↦ hlast (Fin.ext (by simp [h]))
      simp [zero_pow hpos1.ne', zero_pow (hpos2 _).ne', hne_val]
  · have hpos1 : 0 < scaledExpB ρ ρ ρ lp lq :=
      Nat.pos_of_ne_zero fun h0 ↦
        hq0 (Nat.eq_zero_of_le_zero (by
          have h' := (scaledExpB_eq_zero_iff ρ ρ ρ lp lq).mp h0
          rw [Nat.sub_self] at h'; exact h'.2))
    simp only [hq0, ↓reduceIte, zero_pow hpos1.ne', zero_mul, add_zero, jordanNilp_apply,
      Matrix.one_apply, and_false]
    by_cases h1 : lp.1 + 1 = lq.1 <;> by_cases h2 : (up : ℕ) = (uq : ℕ)
    · obtain rfl : up = uq := Fin.ext h2; simp [h1]
    · have hne : up ≠ uq := fun h ↦ h2 (congrArg Fin.val h); simp [h1, h2, hne]
    · simp [h1]
    · simp [h1]

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D`, block `(2,3)` of `hatPencilV` equals
`hatV23 Ξ Ξc D ρ`. -/
theorem hatBlock23_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    hatBlock23 (hatPencilV Ξ Ξc D ρ M 0) = hatV23 Ξ Ξc D ρ := by
  ext ⟨lp, up⟩ q
  rw [hatBlock23_apply, hatPencilV_def, submatrix_mul_hatG_inr_inr, hatV23_apply,
    hatPermL_apply_inr_inl]
  rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩
  · simp only [hatPermR_apply_inr_inr_inl, scaledV_apply, hM0]
    have hnilp : jordanNilp s ⟨ρ, lp, up⟩ ⟨jq, 0, uq⟩ = 0 := by simp [jordanNilp_apply, hjq.ne]
    rw [hnilp, zero_add]
    by_cases hlast : lp = Fin.last ρ.1
    · subst hlast
      have hexp : scaledExpB ρ ρ jq (Fin.last ρ.1) 0 = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, Nat.zero_le _⟩
      simp [hexp, jordanB_apply]
    · have hpos : 0 < scaledExpB ρ ρ jq lp 0 :=
        Nat.pos_of_ne_zero fun h0 ↦ hlast ((scaledExpB_eq_zero_iff ρ ρ jq lp 0).mp h0).1.2
      simp [hlast, zero_pow hpos.ne']
  · simp only [hatPermR_apply_inr_inr_inr, scaledV_apply, hM0]
    have hnilp : jordanNilp s ⟨ρ, lp, up⟩ ⟨jq, mq.succ, uq⟩ = 0 := by
      simp [jordanNilp_apply, hjq.ne]
    rw [hnilp, zero_add]
    by_cases hlp : lp = Fin.last ρ.1 <;> by_cases hmq : mq.1 + 1 ≤ jq.1 - ρ.1
    · subst hlp
      have hexp : scaledExpB ρ ρ jq (Fin.last ρ.1) mq.succ = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨le_rfl, rfl⟩, by simpa using hmq⟩
      simp [hexp, hmq, jordanB_apply]
    · subst hlp
      have hpos : 0 < scaledExpB ρ ρ jq (Fin.last ρ.1) mq.succ :=
        Nat.pos_of_ne_zero fun h0 ↦
          hmq (by simpa using ((scaledExpB_eq_zero_iff ρ ρ jq (Fin.last ρ.1) mq.succ).mp h0).2)
      simp [show ¬ (mq.1 < jq.1 - ρ.1) by omega, zero_pow hpos.ne']
    · have hpos : 0 < scaledExpB ρ ρ jq lp mq.succ :=
        Nat.pos_of_ne_zero fun h0 ↦
          hlp ((scaledExpB_eq_zero_iff ρ ρ jq lp mq.succ).mp h0).1.2
      simp [hlp, zero_pow hpos.ne']
    · have hpos : 0 < scaledExpB ρ ρ jq lp mq.succ :=
        Nat.pos_of_ne_zero fun h0 ↦
          hlp ((scaledExpB_eq_zero_iff ρ ρ jq lp mq.succ).mp h0).1.2
      simp [hlp, zero_pow hpos.ne']

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D` and `IsUnit (jordanWSucc Ξ Ξc D ρ)`, block `(3,1)`
of `hatPencilV` equals `0`. -/
theorem hatBlock31_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    hatBlock31 (hatPencilV Ξ Ξc D ρ M 0) = 0 := by
  ext p ⟨⟨jq, hjq⟩, lq, uq⟩
  rw [hatBlock31_apply, hatPencilV_def, submatrix_mul_hatG_inl, Matrix.zero_apply]
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩
  · have hnilp1 : jordanNilp s ⟨ip, Fin.last ip.1, up⟩ ⟨jq, lq, uq⟩ = 0 := by
      simp [jordanNilp_apply, (hjq.trans hip).ne']
    have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u,
        jordanNilp s ⟨ip, Fin.last ip.1, up⟩ ⟨i.1, 0, u⟩ = 0 := fun i u ↦ by
      simp [jordanNilp_apply]
    by_cases hq0 : lq.1 = 0
    · have hq_eq : lq = 0 := Fin.ext hq0
      subst hq_eq
      have hexp1 : scaledExpB ρ ip jq (Fin.last ip.1) 0 = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, Nat.zero_le _⟩
      have hexp2 : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ip i.1 (Fin.last ip.1) 0 = 0 :=
        fun i ↦ by rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, Nat.zero_le _⟩
      have heq := congrFun (congrFun (jordanG_eq hWSucc jq) ⟨⟨ip, hip⟩, up⟩) uq
      simp only [Matrix.mul_apply, Matrix.neg_apply, jordanWSucc_apply, jordanZ_apply,
        jordanB_apply, Fintype.sum_sigma] at heq
      simp only [hatPermL_apply_inr_inr_inl, scaledV_apply, hnilp1, zero_add, hnilp2, hM0,
        hexp1, pow_zero, one_mul, Fin.val_zero, ↓reduceIte, hexp2]
      rw [add_comm]
      exact eq_neg_iff_add_eq_zero.mp heq
    · have hexp1 : 0 < scaledExpB ρ ip jq (Fin.last ip.1) lq :=
        Nat.pos_of_ne_zero fun h0 ↦ hq0 (Nat.eq_zero_of_le_zero (by
          have h' := (scaledExpB_eq_zero_iff ρ ip jq (Fin.last ip.1) lq).mp h0
          have : jq.1 < ρ.1 := hjq; omega))
      simp only [hatPermL_apply_inr_inr_inl, scaledV_apply, hnilp1,
        zero_pow hexp1.ne', zero_mul, hq0, ↓reduceIte, add_zero]
  · have hnilp1 : jordanNilp s ⟨ip, Fin.castSucc lp, up⟩ ⟨jq, lq, uq⟩ = 0 := by
      simp [jordanNilp_apply, (hjq.trans hip).ne']
    have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u,
        jordanNilp s ⟨ip, Fin.castSucc lp, up⟩ ⟨i.1, 0, u⟩ = 0 := fun i u ↦ by
      simp [jordanNilp_apply]
    simp only [hatPermL_apply_inr_inr_inr, scaledV_apply, hnilp1, hnilp2,
      zero_pow_scaledExpB_castSucc, zero_mul, add_zero, Finset.sum_const_zero, ite_self]

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D` and `IsUnit (jordanWSucc Ξ Ξc D ρ)`, block `(3,2)`
of `hatPencilV` equals `0`. -/
theorem hatBlock32_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    hatBlock32 (hatPencilV Ξ Ξc D ρ M 0) = 0 := by
  ext p ⟨lq, uq⟩
  rw [hatBlock32_apply, hatPencilV_def, submatrix_mul_hatG_inr_inl, Matrix.zero_apply]
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩
  · have hnilp1 : jordanNilp s ⟨ip, Fin.last ip.1, up⟩ ⟨ρ, lq, uq⟩ = 0 := by
      simp [jordanNilp_apply, hip.ne']
    have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u,
        jordanNilp s ⟨ip, Fin.last ip.1, up⟩ ⟨i.1, 0, u⟩ = 0 := fun i u ↦ by
      simp [jordanNilp_apply]
    by_cases hq0 : lq.1 = 0
    · have hq_eq : lq = 0 := Fin.ext hq0
      subst hq_eq
      have hexp1 : scaledExpB ρ ip ρ (Fin.last ip.1) 0 = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, Nat.zero_le _⟩
      have hexp2 : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ip i.1 (Fin.last ip.1) 0 = 0 :=
        fun i ↦ by rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, Nat.zero_le _⟩
      have heq := congrFun (congrFun (jordanG_eq hWSucc ρ) ⟨⟨ip, hip⟩, up⟩) uq
      simp only [Matrix.mul_apply, Matrix.neg_apply, jordanWSucc_apply, jordanZ_apply,
        jordanB_apply, Fintype.sum_sigma] at heq
      simp only [hatPermL_apply_inr_inr_inl, scaledV_apply, hnilp1, zero_add, hnilp2, hM0,
        hexp1, pow_zero, one_mul, Fin.val_zero, ↓reduceIte, hexp2]
      rw [add_comm]
      exact eq_neg_iff_add_eq_zero.mp heq
    · have hexp1 : 0 < scaledExpB ρ ip ρ (Fin.last ip.1) lq :=
        Nat.pos_of_ne_zero fun h0 ↦ hq0 (Nat.eq_zero_of_le_zero (by
          have h' := (scaledExpB_eq_zero_iff ρ ip ρ (Fin.last ip.1) lq).mp h0
          rw [Nat.sub_self] at h'; exact h'.2))
      simp only [hatPermL_apply_inr_inr_inl, scaledV_apply, hnilp1,
        zero_pow hexp1.ne', zero_mul, hq0, ↓reduceIte, add_zero]
  · have hnilp1 : jordanNilp s ⟨ip, Fin.castSucc lp, up⟩ ⟨ρ, lq, uq⟩ = 0 := by
      simp [jordanNilp_apply, hip.ne']
    have hnilp2 : ∀ (i : { i : Fin k // ρ < i }) u,
        jordanNilp s ⟨ip, Fin.castSucc lp, up⟩ ⟨i.1, 0, u⟩ = 0 := fun i u ↦ by
      simp [jordanNilp_apply]
    simp only [hatPermL_apply_inr_inr_inr, scaledV_apply, hnilp1, hnilp2,
      zero_pow_scaledExpB_castSucc, zero_mul, add_zero, Finset.sum_const_zero, ite_self]

/-- At `z = 0` with `M 0 = jordanD11 Ξ Ξc D`, block `(3,3)` of `hatPencilV` equals
`hatV33 Ξ Ξc D ρ`. -/
theorem hatBlock33_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    hatBlock33 (hatPencilV Ξ Ξc D ρ M 0) = hatV33 Ξ Ξc D ρ := by
  ext p q
  rw [hatBlock33_apply, hatPencilV_def, submatrix_mul_hatG_inr_inr, hatV33_def]
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩ <;>
    rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩
  · have hexp : scaledExpB ρ ip jq (Fin.last ip.1) 0 = 0 := by
      rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, Nat.zero_le _⟩
    simp [hatPermL_apply_inr_inr_inl, hatPermR_apply_inr_inr_inl, scaledV_apply, hexp,
      hM0, jordanWSucc_apply, jordanB_apply, jordanNilp_apply]
  · have hnilp : jordanNilp s ⟨ip, Fin.last ip.1, up⟩ ⟨jq, mq.succ, uq⟩ = 0 := by
      simp only [jordanNilp_apply, Fin.val_last, Fin.val_succ]
      split_ifs with hcond
      · exfalso; obtain ⟨rfl, hm, _⟩ := hcond; have := mq.isLt; omega
      · rfl
    simp only [hatPermL_apply_inr_inr_inl, hatPermR_apply_inr_inr_inr, scaledV_apply, hnilp,
      zero_add, fromBlocks_apply₁₂, hatZRight_apply, hM0]
    by_cases hcond : mq.1 + 1 ≤ jq.1 - ρ.1
    · have hexp : scaledExpB ρ ip jq (Fin.last ip.1) mq.succ = 0 := by
        rw [scaledExpB_eq_zero_iff]; exact ⟨⟨hip.le, rfl⟩, by simpa using hcond⟩
      simp [hexp, hcond, jordanB_apply]
    · have hpos : 0 < scaledExpB ρ ip jq (Fin.last ip.1) mq.succ :=
        Nat.pos_of_ne_zero fun h0 ↦ hcond (by
          have h' := (scaledExpB_eq_zero_iff ρ ip jq (Fin.last ip.1) mq.succ).mp h0
          simpa using h'.2)
      simp [zero_pow hpos.ne', hcond]
  · simp [hatPermL_apply_inr_inr_inr, hatPermR_apply_inr_inr_inl, scaledV_apply,
      zero_pow_scaledExpB_castSucc, jordanNilp_apply]
  · simp only [hatPermL_apply_inr_inr_inr, hatPermR_apply_inr_inr_inr, scaledV_apply,
      zero_pow_scaledExpB_castSucc, zero_mul, add_zero, jordanNilp_apply, fromBlocks_apply₂₂,
      Matrix.one_apply, Fin.val_castSucc, Fin.val_succ]
    by_cases hpq : (⟨⟨ip, hip⟩, lp, up⟩ : HatIdx3Bot s ρ) = ⟨⟨jq, hjq⟩, mq, uq⟩
    · cases hpq; simp
    · simp only [hpq, ↓reduceIte]
      split_ifs with hcond
      · exfalso; apply hpq
        obtain ⟨h1, h2, h3⟩ := hcond
        have hipq : (⟨ip, hip⟩ : { i : Fin k // ρ < i }) = ⟨jq, hjq⟩ := Subtype.ext h1
        cases hipq
        have hl : lp = mq := Fin.ext (by omega)
        have hu : up = uq := Fin.ext h3
        cases hl; cases hu; rfl
      · rfl

/-- `hatV33 Ξ Ξc D ρ` is a unit whenever `jordanWSucc Ξ Ξc D ρ` is a unit. -/
theorem isUnit_hatV33 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    IsUnit (hatV33 Ξ Ξc D ρ) := by
  rw [hatV33_def, isUnit_fromBlocks_zero₂₁]
  exact ⟨hWSucc, isUnit_one⟩

private def hatU33Top {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Matrix (TailSuccTopIdx s ρ) (HatIdx3Bot s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 = q.blk.1 ∧ q.sub.1 + 1 = p.1.1.1 ∧ (p.2 : ℕ) = (q.rep : ℕ) then 1 else 0

private def hatU33Bot {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Matrix (HatIdx3Bot s ρ) (HatIdx3Bot s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.blk.1 = q.blk.1 ∧ p.blk.1.1 - ρ.1 ≤ p.sub.1 ∧ p.sub.1 = q.sub.1 + 1 ∧
      (p.rep : ℕ) = (q.rep : ℕ) then 1 else 0

private lemma hatU33_eq_fromBlocks {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    hatU33 s ρ = fromBlocks 0 (hatU33Top s ρ) 0 (hatU33Bot s ρ) := by
  ext (p | p) (q | q) <;> simp [hatU33Top, hatU33Bot]

private lemma hatU33Bot_pow_ne_zero {k : ℕ} {s : Fin k → ℕ} {ρ : Fin k} (m : ℕ)
    (p q : HatIdx3Bot s ρ) (h : ((hatU33Bot s ρ) ^ m) p q ≠ 0) :
    q.sub.1 + m ≤ p.sub.1 := by
  induction m generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq] at h
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hle := ih p r (left_ne_zero_of_mul hr)
    have hr2 := right_ne_zero_of_mul hr
    dsimp only [hatU33Bot, Matrix.of_apply] at hr2
    split_ifs at hr2 with hcond
    · omega
    · simp at hr2

private lemma isNilpotent_hatU33Bot {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    IsNilpotent (hatU33Bot s ρ) := by
  refine ⟨k, ?_⟩
  ext p q
  rw [Matrix.zero_apply]
  by_contra h
  have hle := hatU33Bot_pow_ne_zero k p q h
  have hp1 : p.sub.1 < p.blk.1.1 := p.sub.isLt
  have hp2 : p.blk.1.1 < k := p.blk.1.isLt
  omega

/-- `(hatV33 Ξ Ξc D ρ)⁻¹ * hatU33 s ρ` is nilpotent whenever `jordanWSucc Ξ Ξc D ρ` is a unit. -/
theorem isNilpotent_hatV33_inv_mul_hatU33 {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    IsNilpotent ((hatV33 Ξ Ξc D ρ)⁻¹ * hatU33 s ρ) := by
  have hinv_eq : (hatV33 Ξ Ξc D ρ)⁻¹ =
      fromBlocks (jordanWSucc Ξ Ξc D ρ)⁻¹
        (-((jordanWSucc Ξ Ξc D ρ)⁻¹ * hatZRight Ξ Ξc D ρ)) 0 1 := by
    rw [hatV33_def]
    simpa only [inv_one, Matrix.mul_one] using
      inv_fromBlocks_zero₂₁_of_isUnit_iff (jordanWSucc Ξ Ξc D ρ) (hatZRight Ξ Ξc D ρ)
        (1 : Matrix (HatIdx3Bot s ρ) (HatIdx3Bot s ρ) ℂ) (iff_of_true hWSucc isUnit_one)
  rw [hinv_eq, hatU33_eq_fromBlocks, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.one_mul]
  exact isNilpotent_fromBlocks_zero_left (isNilpotent_hatU33Bot s ρ)

private lemma charpoly_hatV11 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    (hatV11 s ρ).charpoly = (X : ℂ[X]) ^ Fintype.card (HatIdx1 s ρ) := by
  let b : HatIdx1 s ρ → ℕ := fun p ↦ p.sub.1
  have htri : (hatV11 s ρ).BlockTriangular b := by
    intro p q hpq
    simp only [b] at hpq
    simp only [hatV11_apply]
    split_ifs with h
    · omega
    · rfl
  rw [htri.charpoly]
  have hblk (a : ℕ) : (hatV11 s ρ).toSquareBlock b a = 0 := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    have hsub : p.sub.1 = q.sub.1 := hp.trans hq.symm
    simp [toSquareBlock_def, hatV11_apply, hsub]
  have hdiag (a : ℕ) :
      ((hatV11 s ρ).toSquareBlock b a).charpoly =
        (X : ℂ[X]) ^ Fintype.card { p : HatIdx1 s ρ // b p = a } := by
    rw [hblk a, charpoly_zero]
  simp_rw [hdiag, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.card_univ]; symm
  simpa only [Finset.card_univ, Fintype.card_subtype] using
    Finset.card_eq_sum_card_fiberwise (f := b) (s := Finset.univ)
      (t := Finset.univ.image b) (fun x _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ x))

/-- Factorization of the zero-evaluation deflated pencil characteristic polynomial (`(\ref{whuv})`):
`pencilCharPoly (hatPencilU Ξ Ξc D ρ 0) (hatPencilV Ξ Ξc D ρ M 0)` equals
`C (-hatV33 Ξ Ξc D ρ).det * X ^ Fintype.card (HatIdx1 s ρ) *
  (jordanS Ξ Ξc D ρ ρ).charpoly.comp (X ^ (ρ.1 + 1))`. -/
theorem pencilCharPoly_hatPencil_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM0 : M 0 = jordanD11 Ξ Ξc D) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    pencilCharPoly (hatPencilU Ξ Ξc D ρ 0) (hatPencilV Ξ Ξc D ρ M 0) =
      C (-hatV33 Ξ Ξc D ρ).det * (X : ℂ[X]) ^ Fintype.card (HatIdx1 s ρ) *
        (jordanS Ξ Ξc D ρ ρ).charpoly.comp (X ^ (ρ.1 + 1)) := by
  let e : (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ⊕ HatIdx3 s ρ ≃ HatIdx s ρ := Equiv.sumAssoc _ _ _
  have hsub : pencilCharPoly (hatPencilU Ξ Ξc D ρ 0) (hatPencilV Ξ Ξc D ρ M 0) =
      pencilCharPoly ((hatPencilU Ξ Ξc D ρ 0).submatrix e e)
        ((hatPencilV Ξ Ξc D ρ M 0).submatrix e e) := by
    simp only [pencilCharPoly_def]
    rw [← det_submatrix_equiv_self e]
    congr 1
  have hU : (hatPencilU Ξ Ξc D ρ 0).submatrix e e =
      fromBlocks (1 : Matrix (HatIdx1 s ρ ⊕ HatIdx2 s ρ) (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ℂ) 0 0
        (hatU33 s ρ) := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · simpa [e, Matrix.one_apply] using congrFun (congrFun (hatBlock11_hatPencilU Ξ Ξc D ρ 0) i) j
      · simpa [e] using congrFun (congrFun (hatBlock12_hatPencilU Ξ Ξc D ρ 0) i) j
      · simpa [e] using congrFun (congrFun (hatBlock21_hatPencilU Ξ Ξc D ρ 0) i) j
      · simpa [e, Matrix.one_apply] using congrFun (congrFun (hatBlock22_hatPencilU Ξ Ξc D ρ 0) i) j
    · rcases i with i | i
      · simpa [e] using congrFun (congrFun (hatBlock13_hatPencilU Ξ Ξc D ρ 0) i) j
      · simpa [e] using congrFun (congrFun (hatBlock23_hatPencilU Ξ Ξc D ρ 0) i) j
    · rcases j with j | j
      · simpa [e] using congrFun (congrFun (hatBlock31_hatPencilU_zero Ξ Ξc D ρ) i) j
      · simpa [e] using congrFun (congrFun (hatBlock32_hatPencilU_zero Ξ Ξc D ρ) i) j
    · simpa [e] using congrFun (congrFun (hatBlock33_hatPencilU_zero Ξ Ξc D ρ) i) j
  let V₁₂ : Matrix (HatIdx1 s ρ ⊕ HatIdx2 s ρ) (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ℂ :=
    fromBlocks (hatV11 s ρ) 0 (hatV21 Ξ Ξc D ρ) (hatV22 Ξ Ξc D ρ)
  let V₁₃ : Matrix (HatIdx1 s ρ ⊕ HatIdx2 s ρ) (HatIdx3 s ρ) ℂ :=
    fromRows 0 (hatV23 Ξ Ξc D ρ)
  have hV : (hatPencilV Ξ Ξc D ρ M 0).submatrix e e =
      fromBlocks V₁₂ V₁₃ 0 (hatV33 Ξ Ξc D ρ) := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · simpa [e, V₁₂] using congrFun (congrFun (hatBlock11_hatPencilV_zero Ξ Ξc D ρ M) i) j
      · simpa [e, V₁₂] using congrFun (congrFun (hatBlock12_hatPencilV_zero Ξ Ξc D ρ M) i) j
      · simpa [e, V₁₂] using congrFun (congrFun (hatBlock21_hatPencilV_zero hM0) i) j
      · simpa [e, V₁₂] using congrFun (congrFun (hatBlock22_hatPencilV_zero hM0) i) j
    · rcases i with i | i
      · simpa [e, V₁₃] using congrFun (congrFun (hatBlock13_hatPencilV_zero Ξ Ξc D ρ M) i) j
      · simpa [e, V₁₃] using congrFun (congrFun (hatBlock23_hatPencilV_zero hM0) i) j
    · rcases j with j | j
      · simpa [e] using congrFun (congrFun (hatBlock31_hatPencilV_zero hM0 hWSucc) i) j
      · simpa [e] using congrFun (congrFun (hatBlock32_hatPencilV_zero hM0 hWSucc) i) j
    · simpa [e] using congrFun (congrFun (hatBlock33_hatPencilV_zero hM0) i) j
  have h12 : pencilCharPoly 1 V₁₂ =
      (X : ℂ[X]) ^ Fintype.card (HatIdx1 s ρ) *
        (jordanS Ξ Ξc D ρ ρ).charpoly.comp (X ^ (ρ.1 + 1)) := by
    rw [pencilCharPoly_one, ← Matrix.charpoly_transpose]
    have htr : V₁₂ᵀ = fromBlocks (hatV11 s ρ)ᵀ (hatV21 Ξ Ξc D ρ)ᵀ 0 (hatV22 Ξ Ξc D ρ)ᵀ := by
      ext (i | i) (j | j) <;> simp [V₁₂]
    rw [htr, ← pencilCharPoly_one,
      show (1 : Matrix (HatIdx1 s ρ ⊕ HatIdx2 s ρ) (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ℂ) =
        fromBlocks 1 0 0 1 from by ext (i | i) (j | j) <;> simp [Matrix.one_apply],
      pencilCharPoly_fromBlocks_zero, pencilCharPoly_one, pencilCharPoly_one,
      Matrix.charpoly_transpose, Matrix.charpoly_transpose, charpoly_hatV11, charpoly_hatV22,
      charpoly_jordanTheta]
  rw [hsub, hU, hV, pencilCharPoly_fromBlocks_zero, h12,
    pencilCharPoly_eq_C_of_isNilpotent (isUnit_hatV33 hWSucc)
      (isNilpotent_hatV33_inv_mul_hatU33 hWSucc)]
  ring

end HatVPencilZero

end Papers.arxiv_2311_12219
