module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2309_12687.IdentityBased.RelaxationCalculus

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Bordered Hessian Principal Minors (`lemma_prin_minor`)

This module formalizes Appendix B Lemma B.3 (`\label{lemma_prin_minor}`) of Pai, Karamchandani,
and Nair (`arXiv:2309.12687v1`), proving that when all communities have been observed
(`∀ j, 1 ≤ S j`) and `∑ j, S j + K < t`, the last `K - 1` leading principal minors of the
bordered Hessian of `paperFt` at `dOpt S 0 1 (gammaZero S 0 1 t)` alternate in sign and are
strictly nonzero.

## Main declarations

- `borderedHessian`, `borderedHessian_def`: `(K + 1) × (K + 1)` bordered Hessian matrix of
  `f_t(d')` under the linear constraint `d'_a - d'_b ≤ 0`.
- `borderedHessian_leadingMinor_eq`: exact closed-form rank-1 determinant formula for the
  `l × l` leading principal minor (`3 ≤ l ≤ K + 1`).
- `lemma_prin_minor`: strict alternating sign `0 < (-1)^(l + 1) * det M_l` for `3 ≤ l ≤ K + 1`.

## Source correspondence

From `revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- `\label{lemma_prin_minor}`: `borderedHessian_leadingMinor_eq`, `lemma_prin_minor`.
-/

@[expose] public section

open Matrix Real Set

namespace Papers.arxiv_2309_12687

section BorderedHessian

private lemma erase_pair_card' {K : ℕ} {a b : Fin K} (hab : a ≠ b) :
    (((Finset.univ.erase a).erase b).card : ℝ) = (K : ℝ) - 2 := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 : 2 ≤ K := by
    rw [← Fintype.card_fin K]; exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub h2, Nat.cast_ofNat]

private lemma erase_pair_sum' {K : ℕ} {a b : Fin K} (hab : a ≠ b) (f : Fin K → ℝ) :
    f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j = ∑ j : Fin K, f j := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase a) f hb,
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]

/-- Bordered Hessian matrix of `f_t(d')` under constraint `h^{a,b}(d') = d'_a - d'_b ≤ 0`. -/
noncomputable def borderedHessian {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ)
    (d' : Fin K → ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  let gradH : Fin K → ℝ := fun j ↦ (if j = a then 1 else 0) - (if j = b then 1 else 0)
  let C : ℝ := (t : ℝ) / (∑ i : Fin K, d' i) ^ 2
  let D : Fin K → ℝ := fun j ↦ ((S j : ℝ) + 1) / ((d' j + 1) * (d' j - (S j : ℝ)))
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 gradH j)
    (fun i' ↦ Fin.cases (gradH i') (fun j' ↦ C + if i' = j' then -D i' else 0) j) i

theorem borderedHessian_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) (d' : Fin K → ℝ) :
    borderedHessian S a b t d' = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 0 (fun j' ↦ (if j' = a then 1 else 0) - (if j' = b then 1 else 0)) j)
        (fun i' ↦ Fin.cases ((if i' = a then 1 else 0) - (if i' = b then 1 else 0))
          (fun j' ↦ (t : ℝ) / (∑ m : Fin K, d' m) ^ 2 +
            if i' = j' then -(((S i' : ℝ) + 1) / ((d' i' + 1) * (d' i' - (S i' : ℝ)))) else 0)
          j) i := rfl

private lemma det_diagonal_sub_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (hE : ∀ i, E i ≠ 0) (C : ℝ) (w : n → ℝ) :
    (Matrix.diagonal (fun i ↦ -E i) + Matrix.vecMulVec (fun i ↦ C * w i) w).det =
      (-1 : ℝ) ^ Fintype.card n * (∏ i, E i) * (1 - C * ∑ i, w i ^ 2 / E i) := by
  have hfac : Matrix.diagonal (fun i ↦ -E i) + Matrix.vecMulVec (fun i ↦ C * w i) w =
      Matrix.diagonal (fun i ↦ -E i) * (1 - Matrix.vecMulVec (fun i ↦ (C * w i) / E i) w) := by
    ext i j; rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_sub]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, mul_one, ↓reduceIte]; field_simp [hE i]; ring
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_add, hij, ↓reduceIte]; field_simp [hE i]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, TauCeti.det_one_sub_vecMulVec,
    show (∏ i : n, -E i) = (-1 : ℝ) ^ Fintype.card n * ∏ i : n, E i by simp [Finset.prod_neg],
    show (w ⬝ᵥ fun i ↦ C * w i / E i) = C * ∑ i : n, w i ^ 2 / E i by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]

private def borderedMat (n : ℕ) (C : ℝ) (D : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 1 then 1 else if j.1 = 2 then -1 else 0
    else if j.1 = 0 then if i.1 = 1 then 1 else if i.1 = 2 then -1 else 0
    else C + if i = j then -D ⟨i.1 - 1, by omega⟩ else 0

private lemma borderedMat_row0 (n : ℕ) (C : ℝ) (D : Fin (n + 2) → ℝ) (j : Fin (n + 3)) :
    borderedMat n C D 0 j = if j.1 = 1 then 1 else if j.1 = 2 then -1 else 0 := by
  simp [borderedMat]

private lemma borderedMat_col0 (n : ℕ) (C : ℝ) (D : Fin (n + 2) → ℝ) (i : Fin (n + 3)) :
    borderedMat n C D i 0 = if i.1 = 1 then 1 else if i.1 = 2 then -1 else 0 := by
  by_cases hi : i = 0
  · subst hi; simp [borderedMat]
  · simp [borderedMat, hi]

private lemma borderedMat_pos (n : ℕ) (C : ℝ) (D : Fin (n + 2) → ℝ)
    {i j : Fin (n + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    borderedMat n C D i j = C + if i = j then -D ⟨i.1 - 1, by omega⟩ else 0 := by
  simp [borderedMat, hi, hj]

private lemma det_bordered_rank1 (n : ℕ) (C : ℝ) (D : Fin (n + 2) → ℝ)
    (hD01 : D ⟨0, by omega⟩ + D ⟨1, by omega⟩ ≠ 0) (hD : ∀ i, D i ≠ 0) :
    (borderedMat n C D).det = (-1 : ℝ) ^ (n + 4) * (D ⟨0, by omega⟩ + D ⟨1, by omega⟩) *
      (∏ k : Fin n, D ⟨k.1 + 2, by omega⟩) *
      (1 - 4 * C / (D ⟨0, by omega⟩ + D ⟨1, by omega⟩) -
        ∑ k : Fin n, C / D ⟨k.1 + 2, by omega⟩) := by
  let A := borderedMat n C D
  let i1 : Fin (n + 3) := ⟨1, by omega⟩; let i2 : Fin (n + 3) := ⟨2, by omega⟩
  let A₁ := A.updateRow i2 (A i2 + A i1)
  let A₂ := A₁.updateCol i2 (fun i ↦ A₁ i i2 + A₁ i i1)
  have hne21 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
  have hdet1 : A.det = A₂.det :=
    ((Matrix.det_updateCol_add_self A₁ hne21).trans (Matrix.det_updateRow_add_self A hne21)).symm
  have hA₂ : ∀ i j, A₂ i j = A i j + (if i = i2 then A i1 j else 0) +
      (if j = i2 then A i i1 + (if i = i2 then A i1 i1 else 0) else 0) := fun i j ↦ by
    by_cases hi : i = i2 <;> by_cases hj : j = i2 <;>
      simp [A₂, A₁, hi, hj, Matrix.updateRow_apply]
  have h0_ne_i2 : (0 : Fin (n + 3)) ≠ i2 := by simp [i2, Fin.ext_iff]
  have hrow0 : ∀ j : Fin (n + 3), A₂ 0 j = if j = i1 then 1 else 0 := fun j ↦ by
    rw [hA₂]; simp only [h0_ne_i2, ↓reduceIte, add_zero, A, borderedMat_row0]
    have h1 : i1.1 = 1 := rfl
    rcases eq_or_ne j.1 1 with hj1 | hj1 <;> rcases eq_or_ne j.1 2 with hj2 | hj2 <;>
      simp [Fin.ext_iff, i1, i2, hj1, hj2]
  let M₃ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := A₂.submatrix Fin.succ i1.succAbove
  have hdet2 : A₂.det = -M₃.det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single i1 (fun j _ hj ↦ by simp [hrow0 j, hj])
      (by simp)]
    simp [M₃, show (i1 : ℕ) = 1 from rfl, hrow0 i1]
  have hcol0 : ∀ i : Fin (n + 2), M₃ i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    have h0 : i1.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [i1])
    change A₂ i.succ (i1.succAbove 0) = _
    rw [h0, hA₂]; simp only [h0_ne_i2, ↓reduceIte, add_zero, A, borderedMat_col0]
    have h1 : i1.1 = 1 := rfl
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · simp [Fin.ext_iff, i2, hi0]
    · rcases eq_or_ne i.1 1 with hi1 | hi1 <;> simp [Fin.ext_iff, i2, h1, hi0, hi1]
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := M₃.submatrix Fin.succ Fin.succ
  have hdet3 : M₃.det = B.det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hcol0 i, hi])
      (by simp)]
    simp [B, hcol0 0]
  let w : Fin (n + 1) → ℝ := fun p ↦ if p = 0 then 2 else 1
  let E : Fin (n + 1) → ℝ := fun p ↦
    if p = 0 then D ⟨0, by omega⟩ + D ⟨1, by omega⟩ else D p.succ
  have hB_eq : B = Matrix.diagonal (fun p ↦ -E p) + Matrix.vecMulVec (fun p ↦ C * w p) w := by
    ext p q
    have hs : i1.succAbove q.succ = q.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simp [i1, Fin.le_def])
    change A₂ p.succ.succ (i1.succAbove q.succ) = _
    rw [hs, hA₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    have hp0 : p.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have hq0 : q.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have hi10 : i1 ≠ 0 := by simp [i1]
    rw [show A p.succ.succ q.succ.succ = C + if p.succ.succ = q.succ.succ then
          -D ⟨p.succ.succ.1 - 1, by omega⟩ else 0 from borderedMat_pos n C D hp0 hq0,
      show A i1 q.succ.succ = C + if i1 = q.succ.succ then -D ⟨i1.1 - 1, by omega⟩ else 0 from
          borderedMat_pos n C D hi10 hq0,
      show A p.succ.succ i1 = C + if p.succ.succ = i1 then -D ⟨p.succ.succ.1 - 1, by omega⟩ else 0
          from borderedMat_pos n C D hp0 hi10,
      show A i1 i1 = C + if i1 = i1 then -D ⟨i1.1 - 1, by omega⟩ else 0 from
          borderedMat_pos n C D hi10 hi10]
    have hp2 : p.succ.succ = i2 ↔ p = 0 := by
      rw [Fin.ext_iff]; simp [i2, Fin.val_succ]
    have hq2 : q.succ.succ = i2 ↔ q = 0 := by
      rw [Fin.ext_iff]; simp [i2, Fin.val_succ]
    have hp1 : p.succ.succ ≠ i1 := ne_of_apply_ne Fin.val (by simp [i1])
    have hq1 : i1 ≠ q.succ.succ := ne_of_apply_ne Fin.val (by simp [i1])
    have hpq : p.succ.succ = q.succ.succ ↔ p = q := by
      rw [Fin.ext_iff, Fin.ext_iff]; simp [Fin.val_succ]
    have hidx : (⟨p.succ.succ.1 - 1, by omega⟩ : Fin (n + 2)) = p.succ := by ext; simp
    have hi1_idx : (⟨i1.1 - 1, by omega⟩ : Fin (n + 2)) = 0 := by ext; simp [i1]
    simp only [hp2, hq2, hp1, hq1, hpq, hidx, hi1_idx, ↓reduceIte]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp only [hp, hq, ↓reduceIte, w, E]
    · subst hp hq; simp [show (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ from rfl]; ring
    · simp [Ne.symm hq]; ring
    · ring
    · by_cases hpq' : p = q
      · simp [hpq']; ring
      · simp [hpq']
  have hE_ne : ∀ p : Fin (n + 1), E p ≠ 0 := fun p ↦ by
    by_cases hp : p = 0 <;> [simpa [E, hp] using hD01; simpa [E, hp] using hD p.succ]
  rw [hdet1, hdet2, hdet3, hB_eq, det_diagonal_sub_add_vecMulVec E hE_ne C w,
    Fintype.card_fin, Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, w, E, one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hpow : -((-1 : ℝ) ^ (n + 1)) = (-1 : ℝ) ^ (n + 4) := by
    rw [show n + 4 = (n + 1) + 3 by omega, pow_add]; norm_num; ring
  rw [show (∏ k : Fin n, D k.succ.succ) = ∏ k : Fin n, D ⟨k.1 + 2, by omega⟩ from rfl,
    show (∑ k : Fin n, 1 / D k.succ.succ) = ∑ k : Fin n, 1 / D ⟨k.1 + 2, by omega⟩ from rfl]
  calc -((-1 : ℝ) ^ (n + 1) * ((D ⟨0, by omega⟩ + D ⟨1, by omega⟩) *
        ∏ k : Fin n, D ⟨k.1 + 2, by omega⟩) *
      (1 - C * (4 / (D ⟨0, by omega⟩ + D ⟨1, by omega⟩) +
        ∑ k : Fin n, 1 / D ⟨k.1 + 2, by omega⟩)))
      = (-((-1 : ℝ) ^ (n + 1))) * (D ⟨0, by omega⟩ + D ⟨1, by omega⟩) *
          (∏ k : Fin n, D ⟨k.1 + 2, by omega⟩) *
          (1 - 4 * C / (D ⟨0, by omega⟩ + D ⟨1, by omega⟩) -
            ∑ k : Fin n, C / D ⟨k.1 + 2, by omega⟩) := by
        simp only [mul_add, Finset.mul_sum, mul_one_div]; ring
    _ = _ := by rw [hpow]

/-- Exact formula for the `l × l` leading principal minor of `borderedHessian` at `a = 0, b = 1`,
matching Appendix B of `revised_appendix_identitybased.tex`. -/
theorem borderedHessian_leadingMinor_eq {K : ℕ} (hK : 2 ≤ K) (S : Fin K → ℕ) (t : ℕ)
    {d' : Fin K → ℝ} (hd' : ∀ j, (S j : ℝ) < d' j) {l : ℕ} (hl3 : 3 ≤ l) (hl : l ≤ K + 1) :
    let a : Fin K := ⟨0, by omega⟩
    let b : Fin K := ⟨1, by omega⟩
    let C : ℝ := (t : ℝ) / (∑ i : Fin K, d' i) ^ 2
    let D : Fin K → ℝ := fun j ↦ ((S j : ℝ) + 1) / ((d' j + 1) * (d' j - (S j : ℝ)))
    ((borderedHessian S a b t d').submatrix (Fin.castLE hl) (Fin.castLE hl)).det =
      (-1 : ℝ) ^ (l + 1) * (D a + D b) * (∏ k : Fin (l - 3), D ⟨k.1 + 2, by omega⟩) *
        (1 - 4 * C / (D a + D b) - ∑ k : Fin (l - 3), C / D ⟨k.1 + 2, by omega⟩) := by
  intro a b C D
  let n : ℕ := l - 3; have hnl : l = n + 3 := by omega
  have hD_pos : ∀ j : Fin K, 0 < D j := fun j ↦ div_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (S j)])
    (mul_pos (by linarith [hd' j, Nat.cast_nonneg (α := ℝ) (S j)]) (sub_pos.mpr (hd' j)))
  let D' : Fin (n + 2) → ℝ := fun i ↦ D ⟨i.1, by omega⟩
  have hgrad : ∀ k : Fin (n + 2),
      ((if (⟨k.1, by omega⟩ : Fin K) = a then (1 : ℝ) else 0) -
        (if (⟨k.1, by omega⟩ : Fin K) = b then 1 else 0)) =
      if k.1 = 0 then 1 else if k.1 = 1 then -1 else 0 := fun ⟨k, hk⟩ ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [a, b, Fin.ext_iff]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [a, b, Fin.ext_iff]
      · simp [a, b, Fin.ext_iff, hk0, hk1]
  have hsub : ((borderedHessian S a b t d').submatrix (Fin.castLE hl) (Fin.castLE hl)).det =
      (borderedMat n C D').det := by
    rw [← Matrix.det_reindex_self (finCongr hnl)]; congr 1; ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | i <;> rcases j with _ | j
    · change borderedHessian S a b t d' 0 0 = borderedMat n C D' 0 0
      rw [borderedHessian_def, Matrix.of_apply, borderedMat_row0]; rfl
    · change borderedHessian S a b t d' 0 (⟨j, by omega⟩ : Fin K).succ =
        borderedMat n C D' 0 (⟨j, by omega⟩ : Fin (n + 2)).succ
      rw [borderedHessian_def, Matrix.of_apply, borderedMat_row0]; simpa using hgrad ⟨j, by omega⟩
    · change borderedHessian S a b t d' (⟨i, by omega⟩ : Fin K).succ 0 =
        borderedMat n C D' (⟨i, by omega⟩ : Fin (n + 2)).succ 0
      rw [borderedHessian_def, Matrix.of_apply, borderedMat_col0]; simpa using hgrad ⟨i, by omega⟩
    · change borderedHessian S a b t d' (⟨i, by omega⟩ : Fin K).succ
          (⟨j, by omega⟩ : Fin K).succ =
        borderedMat n C D' (⟨i, by omega⟩ : Fin (n + 2)).succ
          (⟨j, by omega⟩ : Fin (n + 2)).succ
      rw [borderedMat_pos n C D' (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)]
      simp [borderedHessian_def, C, D', D, show ((⟨i, by omega⟩ : Fin K) = ⟨j, by omega⟩) ↔
        ((⟨i, by omega⟩ : Fin (n + 2)).succ = (⟨j, by omega⟩ : Fin (n + 2)).succ) by
          simp [Fin.ext_iff]]
  rw [hsub, det_bordered_rank1 n C D' (by linarith [hD_pos a, hD_pos b]) (fun i ↦ (hD_pos _).ne'),
    show n + 4 = l + 1 by omega]

private lemma sum_inv_hessian_lt_one {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    let γ₀ := gammaZero S a b t
    let d := dOpt S a b γ₀
    let C := (t : ℝ) / (∑ i : Fin K, d i) ^ 2
    let D : Fin K → ℝ := fun j ↦ ((S j : ℝ) + 1) / ((d j + 1) * (d j - (S j : ℝ)))
    4 * C / (D a + D b) + ∑ k ∈ (Finset.univ.erase a).erase b, C / D k < 1 := by
  intro γ₀ d C D
  obtain ⟨hγ₀, hroot⟩ := gammaZero_spec hK hS hab ht
  have hγ₀_pos := hγ₀.1; have h1γ₀ : 0 < 1 - γ₀ := sub_pos.mpr hγ₀.2
  have h1pγ₀ : 0 < 1 + γ₀ := by linarith [hγ₀.1]
  have h1γ₀2 : 0 < 1 - γ₀ ^ 2 := by nlinarith [hγ₀.1, hγ₀.2]
  let N : ℝ := ∑ i : Fin K, d i
  have hN_pos : 0 < N := Finset.sum_pos
    (fun j _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (dOpt_gt_S S a b hγ₀ j)) ⟨a, Finset.mem_univ a⟩
  have hC_eq : C = Real.log (1 / γ₀) / N := by
    have hg := sum_dOpt_mul_log_eq_g1Fun hS hab hγ₀; rw [hroot] at hg
    change Real.log (1 / γ₀) * N = (t : ℝ) at hg
    change (t : ℝ) / N ^ 2 = Real.log (1 / γ₀) / N; field_simp [hN_pos.ne']; linarith
  have hdb_eq : d b = d a := (dOpt_eq_comm S a b γ₀).symm
  have hda_gt : (S a : ℝ) < d a := dOpt_gt_S S a b hγ₀ a
  have hdb_gt : (S b : ℝ) < d a := hdb_eq ▸ dOpt_gt_S S a b hγ₀ b
  have hd1_pos : 0 < d a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (S a)]
  have hDa_db : 2 * (1 - γ₀) / (γ₀ * (d a + 1)) ≤ D a + D b := by
    have hsq : γ₀ ^ 2 * (d a + 1) ^ 2 = (d a - (S a : ℝ)) * (d a - (S b : ℝ)) := by
      simpa [d, dOpt_eq_of_eq S a b γ₀ (Or.inl rfl)] using
        dOpt_pair_sq_eq (sa := (S a : ℝ)) (sb := (S b : ℝ)) hγ₀
    have hsum_ge : 2 * γ₀ * (d a + 1) ≤ (d a - (S a : ℝ)) + (d a - (S b : ℝ)) :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg ((d a - (S a : ℝ)) - (d a - (S b : ℝ))), hsq])
        (by positivity)
    have h1 : D a + D b = ((d a - (S a : ℝ)) + (d a - (S b : ℝ))) /
        (γ₀ ^ 2 * (d a + 1) ^ 2) - 2 / (d a + 1) := by
      dsimp only [D]; rw [hdb_eq, hsq]
      field_simp [hd1_pos.ne', (sub_pos.mpr hda_gt).ne', (sub_pos.mpr hdb_gt).ne']; ring
    have h2 : 2 * γ₀ * (d a + 1) / (γ₀ ^ 2 * (d a + 1) ^ 2) - 2 / (d a + 1) ≤ D a + D b := by
      rw [h1]; exact sub_le_sub_right (div_le_div_of_nonneg_right hsum_ge (by positivity)) _
    have h3 : 2 * (1 - γ₀) / (γ₀ * (d a + 1)) =
        2 * γ₀ * (d a + 1) / (γ₀ ^ 2 * (d a + 1) ^ 2) - 2 / (d a + 1) := by
      rw [div_sub_div _ _ (by positivity) hd1_pos.ne',
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / γ₀) := Real.log_nonneg ((one_le_div hγ₀_pos).mpr hγ₀.2.le)
  have hda1 : d a + 1 = ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) / (2 * (1 - γ₀ ^ 2)) := by
    change dOpt S a b γ₀ a + 1 = _; rw [dOpt_eq_of_eq S a b γ₀ (Or.inl rfl)]
    field_simp [h1γ₀2.ne']; ring
  have h4_bd : 4 * C / (D a + D b) ≤
      γ₀ * Real.log (1 / γ₀) * ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) /
        ((1 + γ₀) * (1 - γ₀) ^ 2 * N) := by
    refine (div_le_div_of_nonneg_left (by rw [hC_eq]; positivity)
      (by positivity : 0 < 2 * (1 - γ₀) / (γ₀ * (d a + 1))) hDa_db).trans_eq ?_
    rw [hC_eq, hda1]; field_simp [hN_pos.ne', h1γ₀.ne', h1pγ₀.ne', h1γ₀2.ne', hγ₀_pos.ne']; ring
  have hC_rest : ∀ k ∈ (Finset.univ.erase a).erase b,
      C / D k = γ₀ * Real.log (1 / γ₀) * ((S k : ℝ) + 1) / ((1 - γ₀) ^ 2 * N) := fun k hk ↦ by
    have hdk : d k = ((S k : ℝ) + γ₀) / (1 - γ₀) := dOpt_eq_of_ne S a b γ₀
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    dsimp only [D]; rw [hC_eq, hdk]
    field_simp [hN_pos.ne', h1γ₀.ne', (by positivity : (S k : ℝ) + 1 ≠ 0)]; ring
  have hsum_eq : 4 * C / (D a + D b) + ∑ k ∈ (Finset.univ.erase a).erase b, C / D k ≤
      (γ₀ * Real.log (1 / γ₀) / ((1 - γ₀) ^ 2 * N)) *
        (∑ k ∈ (Finset.univ.erase a).erase b, ((S k : ℝ) + 1) +
          ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) / (1 + γ₀)) := by
    rw [Finset.sum_congr rfl hC_rest, ← Finset.sum_div]
    have hrew : (γ₀ * Real.log (1 / γ₀) / ((1 - γ₀) ^ 2 * N)) *
          (∑ k ∈ (Finset.univ.erase a).erase b, ((S k : ℝ) + 1) +
            ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) / (1 + γ₀)) =
        γ₀ * Real.log (1 / γ₀) * ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) /
            ((1 + γ₀) * (1 - γ₀) ^ 2 * N) +
          (∑ k ∈ (Finset.univ.erase a).erase b, γ₀ * Real.log (1 / γ₀) * ((S k : ℝ) + 1)) /
            ((1 - γ₀) ^ 2 * N) := by
      rw [← Finset.mul_sum]; field_simp [hN_pos.ne', h1γ₀.ne', h1pγ₀.ne']; ring
    linarith [h4_bd]
  have hN_formula : (1 - γ₀) * N = (∑ k ∈ (Finset.univ.erase a).erase b, (S k : ℝ)) +
      γ₀ * ((K : ℝ) - 2) +
      ((S a : ℝ) + (S b : ℝ) + 2 * γ₀ ^ 2 + rFun (S a) (S b) γ₀) / (1 + γ₀) := by
    have hN_raw : N =
        ((∑ k ∈ (Finset.univ.erase a).erase b, (S k : ℝ)) + γ₀ * ((K : ℝ) - 2)) / (1 - γ₀) +
        ((S a : ℝ) + (S b : ℝ) + 2 * γ₀ ^ 2 + rFun (S a) (S b) γ₀) / (1 - γ₀ ^ 2) := by
      have h0 := sum_dOpt_eq S hab ⟨hγ₀.1.le, hγ₀.2⟩
      dsimp only at h0; rw [erase_pair_card' hab] at h0; exact h0
    rw [hN_raw]; field_simp [h1γ₀.ne', h1pγ₀.ne', h1γ₀2.ne']; ring
  have hnum_split : ∑ k ∈ (Finset.univ.erase a).erase b, ((S k : ℝ) + 1) +
      ((S a : ℝ) + (S b : ℝ) + rFun (S a) (S b) γ₀ + 2) / (1 + γ₀) =
      (1 - γ₀) * N + (K : ℝ) * (1 - γ₀) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, erase_pair_card' hab,
      hN_formula]; field_simp [h1pγ₀.ne']; ring
  have hN_lb : (K : ℝ) * (1 + γ₀) ≤ (1 - γ₀) * N := by
    have hr_lb := rFun_ge_mul (sa := (S a : ℝ)) (sb := (S b : ℝ)) hγ₀_pos.le hγ₀.2.le
    have hsum_all := erase_pair_sum' hab fun j ↦ (S j : ℝ)
    have hfrac : (S a : ℝ) + (S b : ℝ) + 2 * γ₀ ≤
        ((S a : ℝ) + (S b : ℝ) + 2 * γ₀ ^ 2 + rFun (S a) (S b) γ₀) / (1 + γ₀) := by
      rw [le_div_iff₀ h1pγ₀]; linarith
    have hK_le : (K : ℝ) ≤ ∑ j : Fin K, (S j : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        (Nat.one_le_cast.mpr (hS j) : (1 : ℝ) ≤ S j)
    linarith [hN_formula]
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h2 : (K : ℝ) * (1 - γ₀) / ((1 - γ₀) * N) ≤ (1 - γ₀) / (1 + γ₀) :=
    (div_le_div_of_nonneg_left (mul_nonneg hK_pos.le h1γ₀.le) (mul_pos hK_pos h1pγ₀) hN_lb).trans_eq
      (mul_div_mul_left _ _ hK_pos.ne')
  have hfac_bd : (γ₀ * Real.log (1 / γ₀) / ((1 - γ₀) ^ 2 * N)) *
      ((1 - γ₀) * N + (K : ℝ) * (1 - γ₀)) ≤ 2 * γ₀ * Real.log (1 / γ₀) / (1 - γ₀ ^ 2) := by
    rw [show (γ₀ * Real.log (1 / γ₀) / ((1 - γ₀) ^ 2 * N)) * ((1 - γ₀) * N + (K : ℝ) * (1 - γ₀)) =
        (γ₀ * Real.log (1 / γ₀) / (1 - γ₀)) * (1 + (K : ℝ) * (1 - γ₀) / ((1 - γ₀) * N)) by
          field_simp [h1γ₀.ne', hN_pos.ne'],
      ← show (γ₀ * Real.log (1 / γ₀) / (1 - γ₀)) * (1 + (1 - γ₀) / (1 + γ₀)) =
        2 * γ₀ * Real.log (1 / γ₀) / (1 - γ₀ ^ 2) by
          field_simp [h1γ₀.ne', h1pγ₀.ne', h1γ₀2.ne']; ring]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg (mul_nonneg hγ₀_pos.le hlog_nn) h1γ₀.le)
  rw [hnum_split] at hsum_eq
  exact (hsum_eq.trans hfac_bd).trans_lt (lemma_diff hγ₀)

/-- **Alternating principal minors of the bordered Hessian (`lemma_prin_minor`).**
For `2 ≤ K`, `∀ j, 1 ≤ S j`, `∑ j, S j + K < t`, and `3 ≤ l ≤ K + 1`, the `l × l` leading
principal minor at `a = 0, b = 1` and `d* = dOpt S 0 1 (gammaZero S 0 1 t)` has strict sign
`(-1) ^ (l + 1)`. -/
theorem lemma_prin_minor {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) {l : ℕ} (hl3 : 3 ≤ l) (hl : l ≤ K + 1) :
    0 < (-1 : ℝ) ^ (l + 1) *
      ((borderedHessian S ⟨0, by omega⟩ ⟨1, by omega⟩ t
        (dOpt S ⟨0, by omega⟩ ⟨1, by omega⟩ (gammaZero S ⟨0, by omega⟩ ⟨1, by omega⟩ t))).submatrix
          (Fin.castLE hl) (Fin.castLE hl)).det := by
  let a : Fin K := ⟨0, by omega⟩; let b : Fin K := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  obtain ⟨hγ₀, _⟩ := gammaZero_spec hK hS hab ht
  set d := dOpt S a b (gammaZero S a b t)
  have hd_gt : ∀ j, (S j : ℝ) < d j := dOpt_gt_S S a b hγ₀
  rw [borderedHessian_leadingMinor_eq hK S t hd_gt hl3 hl]; dsimp only
  set C : ℝ := (t : ℝ) / (∑ i : Fin K, d i) ^ 2
  set D : Fin K → ℝ := fun j ↦ ((S j : ℝ) + 1) / ((d j + 1) * (d j - (S j : ℝ)))
  have hC_pos : 0 < C := div_pos (by exact_mod_cast (by omega : 0 < t))
    (sq_pos_of_pos (Finset.sum_pos
      (fun j _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (hd_gt j)) ⟨a, Finset.mem_univ a⟩))
  have hD_pos : ∀ j, 0 < D j := fun j ↦ div_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (S j)])
    (mul_pos (by linarith [hd_gt j, Nat.cast_nonneg (α := ℝ) (S j)]) (sub_pos.mpr (hd_gt j)))
  have hsub_le : ∑ k : Fin (l - 3), C / D ⟨k.1 + 2, by omega⟩ ≤
      ∑ k ∈ (Finset.univ.erase a).erase b, C / D k := by
    let f : Fin (l - 3) → Fin K := fun k ↦ ⟨k.1 + 2, by omega⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (by
      have := congrArg Fin.val hij; dsimp only [f] at this; omega)
    have hf_mem : ∀ k : Fin (l - 3), f k ∈ (Finset.univ.erase a).erase b := fun k ↦
      Finset.mem_erase.mpr ⟨Fin.ext_iff.mp.mt (by dsimp [f, b]; omega),
        Finset.mem_erase.mpr ⟨Fin.ext_iff.mp.mt (by dsimp [f, a]; omega), Finset.mem_univ _⟩⟩
    calc ∑ k : Fin (l - 3), C / D (f k)
        = ∑ m ∈ Finset.univ.image f, C / D m :=
            (Finset.sum_image (f := fun m ↦ C / D m) fun x _ y _ h ↦ hf_inj h).symm
      _ ≤ ∑ m ∈ (Finset.univ.erase a).erase b, C / D m := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun k _ ↦ hf_mem k)
          fun m _ _ ↦ div_nonneg hC_pos.le (hD_pos m).le
  have hX_pos : 0 < (D a + D b) * (∏ k : Fin (l - 3), D ⟨k.1 + 2, by omega⟩) *
      (1 - 4 * C / (D a + D b) - ∑ k : Fin (l - 3), C / D ⟨k.1 + 2, by omega⟩) :=
    mul_pos (mul_pos (add_pos (hD_pos a) (hD_pos b)) (Finset.prod_pos fun k _ ↦ hD_pos _))
      (by linarith [sum_inv_hessian_lt_one hK hS hab ht, hsub_le])
  have hpow_sq : (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (l + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← mul_assoc]; nth_rw 2 [mul_assoc]; rw [← mul_assoc, hpow_sq, one_mul]; exact hX_pos

end BorderedHessian

end Papers.arxiv_2309_12687
