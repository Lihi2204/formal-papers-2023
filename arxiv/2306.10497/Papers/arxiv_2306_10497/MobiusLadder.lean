module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10497.Sequences
public import Papers.arxiv_2306_10497.Graphs

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

/-!
# Incidence Pseudoinverse, Resistance, Kirchhoff Index, and Laplacian Pseudoinverse of `M_n`

This module formalizes Section 5 (`M\"obius ladder graph`) of Azimi and Farrokhi Derakhshandeh
Ghouchan, *Explicit formulas for matrices associated to ladder, circular ladder, and Mobius ladder
graphs* (`arXiv:2306.10497`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2306_10497.mlRatio`, `Papers.arxiv_2306_10497.mlEps`,
  `Papers.arxiv_2306_10497.mlEpsNat`, `Papers.arxiv_2306_10497.mobiusLadderH`: ratio
  `(a_{n+1} - a_n) / (a_{n+1} + a_n + 2)`, sign factor `ε_j`, and candidate pseudoinverse `H`.
* `Papers.arxiv_2306_10497.mobiusLadderH_mulVec_one`,
  `Papers.arxiv_2306_10497.mobiusLadderQ_mul_mobiusLadderH`,
  `Papers.arxiv_2306_10497.isSymm_mobiusLadderH_mul_mobiusLadderQ`,
  `Papers.arxiv_2306_10497.mobiusLadderQ_pinv_eq`: proof that `Q(M_n)⁺ = H` for all `1 ≤ n`,
  with entrywise formulas `mobiusLadderQ_pinv_cycle_near`, `mobiusLadderQ_pinv_cycle_far`, and
  `mobiusLadderQ_pinv_spoke`.
* `Papers.arxiv_2306_10497.mobiusLadder_effectiveResistance`,
  `Papers.arxiv_2306_10497.mobiusLadderSimple_effectiveResistance`: effective resistance on `M_n`
  (`Corollary \label{Mobius ladder: resistance}`).
* `Papers.arxiv_2306_10497.mobiusLadder_kirchhoffIndex`,
  `Papers.arxiv_2306_10497.mobiusLadderSimple_kirchhoffIndex`: repaired Kirchhoff index formula
  `Kf(M_n) = n^2 * (a_{n+1} - a_n) / (a_{n+1} + a_n + 2) + (1 / 6) * n * (n^2 - 1)`
  (`Corollary \label{Mobius ladder: Kirchhoff index}`).
* `Papers.arxiv_2306_10497.mobiusLadderLPlus`,
  `Papers.arxiv_2306_10497.mobiusLadder_laplacian_pinv_eq`,
  `Papers.arxiv_2306_10497.mobiusLadder_laplacian_pinv_apply`,
  `Papers.arxiv_2306_10497.mobiusLadderSimple_laplacian_pinv_eq`: Moore--Penrose pseudoinverse
  of `L(M_n)` (`Corollary \label{Mobius ladder: mpinv of laplacian matrix}`).

## Source correspondence

* `main.tex` (Section 5, `arXiv:2306.10497`):
  * Theorem `\label{Mobius ladder: mpinv}` (`main.tex:694-703`): `mobiusLadderH`,
    `mobiusLadderQ_pinv_eq`, `mobiusLadderQ_pinv_cycle_near`, `mobiusLadderQ_pinv_cycle_far`,
    `mobiusLadderQ_pinv_spoke`.
  * Corollary `\label{Mobius ladder: resistance}` (`main.tex:763-766`):
    `mobiusLadder_effectiveResistance`, `mobiusLadderSimple_effectiveResistance`.
  * Corollary `\label{Mobius ladder: Kirchhoff index}` (`main.tex:775-778`, repaired LHS `Kf(M_n)`):
    `mobiusLadder_kirchhoffIndex`, `mobiusLadderSimple_kirchhoffIndex`.
  * Corollary `\label{Mobius ladder: mpinv of laplacian matrix}` (`main.tex:782-786`):
    `mobiusLadderLPlus`, `mobiusLadder_laplacian_pinv_eq`, `mobiusLadder_laplacian_pinv_apply`,
    `mobiusLadderSimple_laplacian_pinv_eq`.

## Formalization Notes

In `main.tex:777` (`Corollary \label{Mobius ladder: Kirchhoff index}`), the left-hand side is
printed as `Kf(CL_n)` rather than `Kf(M_n)`. This module formalizes the intended identity for
`M_n`; the refutation of the literal `Kf(CL_n)` statement is recorded separately in
`Papers/arxiv_2306_10497/Errata.lean`.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Definitions of `mlRatio`, `mlEps`, `mobiusLadderH`, and `mobiusLadderLPlus` -/

/-- The ratio `(a_{n + 1} - a_n) / (a_{n + 1} + a_n + 2)` appearing in `M_n` formulas. -/
noncomputable def mlRatio (n : ℕ) : ℝ :=
  ((seqA (n + 1) - seqA n : ℤ) : ℝ) / ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ)

theorem mlRatio_def (n : ℕ) :
    mlRatio n = ((seqA (n + 1) - seqA n : ℤ) : ℝ) / ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) :=
  by rfl

/-- Sign factor `ε_j = (-1)^{⌊j / n⌋}` on `Fin (2 * n)` (`1` for `j < n`, `-1` for `n ≤ j`). -/
noncomputable def mlEps {n : ℕ} (j : Fin (2 * n)) : ℝ :=
  if j.val < n then 1 else -1

theorem mlEps_def {n : ℕ} (j : Fin (2 * n)) :
    mlEps j = if j.val < n then 1 else -1 := by rfl

/-- Natural-number cyclic sign factor `ε_m = (-1)^{⌊(m mod 2n) / n⌋}`. -/
noncomputable def mlEpsNat (n m : ℕ) : ℝ :=
  if m % (2 * n) < n then 1 else -1

theorem mlEpsNat_def (n m : ℕ) :
    mlEpsNat n m = if m % (2 * n) < n then 1 else -1 := by rfl

@[simp]
theorem mlEpsNat_fin {n : ℕ} (j : Fin (2 * n)) : mlEpsNat n j.val = mlEps j := by
  rw [mlEpsNat_def, mlEps_def, Nat.mod_eq_of_lt j.isLt]

/-- Candidate Moore--Penrose pseudoinverse `H` of the oriented incidence matrix `Q(M_n)`. -/
noncomputable def mobiusLadderH (n : ℕ) : Matrix (MobiusEdge n) (MobiusVertex n) ℝ :=
  Matrix.of fun e i ↦ match e with
    | .inl j =>
      let d := (j - i).val
      let s : ℝ := if d < n then 1 else -1
      let t := d % n
      (-s) * ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * mlRatio n +
        (s * (seqA (t + 1) : ℝ) + 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ))
    | .inr k =>
      let d := ((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val
      let s : ℝ := if d < n then 1 else -1
      let t := d % n
      s * (((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * mlRatio n -
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4)

theorem mobiusLadderH_def (n : ℕ) :
    mobiusLadderH n = Matrix.of fun e i ↦ match e with
      | .inl j =>
        let d := (j - i).val
        let s : ℝ := if d < n then 1 else -1
        let t := d % n
        (-s) * ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * mlRatio n +
          (s * (seqA (t + 1) : ℝ) + 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ))
      | .inr k =>
        let d := ((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val
        let s : ℝ := if d < n then 1 else -1
        let t := d % n
        s * (((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * mlRatio n -
          ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4) := by rfl

@[simp]
theorem mobiusLadderH_inl (n : ℕ) (j i : MobiusVertex n) :
    mobiusLadderH n (.inl j) i =
      (-(if (j - i).val < n then (1 : ℝ) else -1)) *
          ((2 * seqA ((j - i).val % n + 1) - seqA ((j - i).val % n) : ℤ) : ℝ) / 4 *
          mlRatio n +
        ((if (j - i).val < n then (1 : ℝ) else -1) *
            (seqA ((j - i).val % n + 1) : ℝ) + 1) / 4 -
        (2 * (((j - i).val % n : ℕ) : ℝ) + 1) / (4 * (n : ℝ)) := by rfl

@[simp]
theorem mobiusLadderH_inr (n : ℕ) (k : Fin n) (i : MobiusVertex n) :
    mobiusLadderH n (.inr k) i =
      (if ((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val < n then (1 : ℝ) else -1) *
        (((seqA (((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val % n + 1) +
            seqA (((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val % n) : ℤ) : ℝ) / 4 * mlRatio n -
          ((seqA (((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val % n + 1) -
            seqA (((⟨k.1, by omega⟩ : Fin (2 * n)) - i).val % n) : ℤ) : ℝ) / 4) := by rfl

/-- Candidate Moore--Penrose pseudoinverse `L⁺` of the Laplacian matrix `L(M_n)`. -/
noncomputable def mobiusLadderLPlus (n : ℕ) : Matrix (MobiusVertex n) (MobiusVertex n) ℝ :=
  Matrix.of fun i j ↦
    let t := min (j - i).val (2 * n - (j - i).val)
    ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 8 * mlRatio n -
      ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 8 - (t : ℝ) / 4 +
      (t : ℝ) ^ 2 / (4 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 24

theorem mobiusLadderLPlus_def (n : ℕ) :
    mobiusLadderLPlus n = Matrix.of fun i j ↦
      let t := min (j - i).val (2 * n - (j - i).val)
      ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 8 * mlRatio n -
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 8 - (t : ℝ) / 4 +
        (t : ℝ) ^ 2 / (4 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by rfl

@[simp]
theorem mobiusLadderLPlus_apply (n : ℕ) (i j : MobiusVertex n) :
    mobiusLadderLPlus n i j =
      ((seqA (min (j - i).val (2 * n - (j - i).val) + 1) +
          seqA (min (j - i).val (2 * n - (j - i).val)) : ℤ) : ℝ) / 8 * mlRatio n -
        ((seqA (min (j - i).val (2 * n - (j - i).val) + 1) -
          seqA (min (j - i).val (2 * n - (j - i).val)) : ℤ) : ℝ) / 8 -
        ((min (j - i).val (2 * n - (j - i).val) : ℕ) : ℝ) / 4 +
        ((min (j - i).val (2 * n - (j - i).val) : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ)) +
        ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by rfl

/-! ### 2. Private Sequence, Binet, Summation, and Modular Helpers -/

private noncomputable def mlCyc (n : ℕ) (δ : Fin (2 * n)) : ℝ :=
  let d := δ.val
  let s : ℝ := if d < n then 1 else -1
  let t := d % n
  (-s) * ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * mlRatio n +
    (s * (seqA (t + 1) : ℝ) + 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ))

private noncomputable def mlSpk (n : ℕ) (δ : Fin (2 * n)) : ℝ :=
  let d := δ.val
  let s : ℝ := if d < n then 1 else -1
  let t := d % n
  s * (((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * mlRatio n -
    ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4)

private lemma mobiusLadderH_inl_eq (n : ℕ) (j i : MobiusVertex n) :
    mobiusLadderH n (.inl j) i = mlCyc n (j - i) := by
  rw [mobiusLadderH_inl]
  rfl

private lemma mobiusLadderH_inr_eq (n : ℕ) (k : Fin n) (i : MobiusVertex n) :
    mobiusLadderH n (.inr k) i = mlSpk n (⟨k.1, by omega⟩ - i) := by
  rw [mobiusLadderH_inr]
  rfl

private lemma mlDenom_ne_zero (n : ℕ) : ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast seqA_add_add_two_ne_zero n

private lemma mlRatio_mul_denom (n : ℕ) :
    mlRatio n * ((seqA (n + 1) + seqA n + 2 : ℤ) : ℝ) = ((seqA (n + 1) - seqA n : ℤ) : ℝ) := by
  rw [mlRatio_def, div_mul_cancel₀ _ (mlDenom_ne_zero n)]

private lemma seqA_pell_cancel (n : ℕ) :
    ((seqA n - 1 : ℤ) : ℝ) +
      ((1 + 2 * seqA n - seqA (n + 1) : ℤ) : ℝ) * mlRatio n = 0 := by
  have hsq : ((seqA (n + 1) + seqA n : ℤ) : ℝ) ^ 2 =
      3 * ((seqA (n + 1) - seqA n : ℤ) : ℝ) ^ 2 + 4 := by
    exact_mod_cast seqA_add_sq_eq n
  have hden := mlDenom_ne_zero n
  have hm := mlRatio_mul_denom n
  push_cast at hsq hm
  have h0 : (((seqA n - 1 : ℤ) : ℝ) +
      ((1 + 2 * seqA n - seqA (n + 1) : ℤ) : ℝ) * mlRatio n) *
      ((seqA (n + 1) : ℝ) + seqA n + 2) = 0 := by
    push_cast
    linear_combination (1 + 2 * (seqA n : ℝ) - seqA (n + 1)) * hm + (1 / 2 : ℝ) * hsq
  push_cast at hden h0 ⊢
  exact (mul_eq_zero.mp h0).resolve_right hden

private lemma seqA_binet_add (m : ℕ) :
    ((seqA (m + 1) + seqA m : ℤ) : ℝ) = lambdaSeq ^ m + lambdaSeq⁻¹ ^ m := by
  push_cast
  rw [seqA_binet_real (m + 1), seqA_binet_real m, pow_succ', pow_succ']
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ((3 - Real.sqrt 3) / 6) * lambdaSeq + ((3 - Real.sqrt 3) / 6) = 1 := by
    rw [lambdaSeq_def]; linarith [hsq]
  have h2 : ((3 + Real.sqrt 3) / 6) * lambdaSeq⁻¹ + ((3 + Real.sqrt 3) / 6) = 1 := by
    rw [lambdaSeq_inv_eq]; linarith [hsq]
  linear_combination (lambdaSeq ^ m) * h1 + (lambdaSeq⁻¹ ^ m) * h2

private lemma seqA_symm_ratio_mul (t k : ℕ) :
    ((seqA (t + 1) + seqA t + seqA (k + 1) + seqA k : ℤ) : ℝ) * (seqS (t + k) : ℝ) =
      ((seqS t + seqS k : ℤ) : ℝ) * ((seqA (t + k + 1) + seqA (t + k) + 2 : ℤ) : ℝ) := by
  have hVt := seqA_binet_add t
  have hVk := seqA_binet_add k
  have hVtk := seqA_binet_add (t + k)
  have hSt := seqS_binet_real t
  have hSk := seqS_binet_real k
  have hStk := seqS_binet_real (t + k)
  set X : ℝ := lambdaSeq ^ t; set Y : ℝ := lambdaSeq⁻¹ ^ t
  set Z : ℝ := lambdaSeq ^ k; set W : ℝ := lambdaSeq⁻¹ ^ k
  have hXY : X * Y = 1 := by
    dsimp [X, Y]; rw [← mul_pow, mul_inv_cancel₀ lambdaSeq_pos.ne', one_pow]
  have hZW : Z * W = 1 := by
    dsimp [Z, W]; rw [← mul_pow, mul_inv_cancel₀ lambdaSeq_pos.ne', one_pow]
  push_cast at hVt hVk hVtk ⊢
  rw [show (seqA (t + 1) : ℝ) + seqA t + seqA (k + 1) + seqA k =
      ((seqA (t + 1) : ℝ) + seqA t) + ((seqA (k + 1) : ℝ) + seqA k) by ring,
    hVt, hVk, hVtk, hSt, hSk, hStk, pow_add lambdaSeq t k, pow_add lambdaSeq⁻¹ t k]
  linear_combination (Real.sqrt 3 / 3) * (Z - W) * hXY +
    (Real.sqrt 3 / 3) * (X - Y) * hZW

private lemma seqA_symm_ratio_alpha {t n : ℕ} (ht : t ≤ n) :
    ((seqA (t + 1) + seqA t + seqA (n - t + 1) + seqA (n - t) : ℤ) : ℝ) * mlRatio n =
      ((seqA (t + 1) - seqA t + seqA (n - t + 1) - seqA (n - t) : ℤ) : ℝ) := by
  have hmul := seqA_symm_ratio_mul t (n - t)
  rw [Nat.add_sub_cancel' ht] at hmul
  have h2Sn : ((seqA (n + 1) - seqA n : ℤ) : ℝ) = 2 * (seqS n : ℝ) := by
    exact_mod_cast (two_mul_seqS_eq_sub n).symm
  have h2St : ((seqA (t + 1) - seqA t : ℤ) : ℝ) = 2 * (seqS t : ℝ) := by
    exact_mod_cast (two_mul_seqS_eq_sub t).symm
  have h2Snt : ((seqA (n - t + 1) - seqA (n - t) : ℤ) : ℝ) = 2 * (seqS (n - t) : ℝ) := by
    exact_mod_cast (two_mul_seqS_eq_sub (n - t)).symm
  have hden := mlDenom_ne_zero n
  have hm := mlRatio_mul_denom n
  push_cast at hmul hm h2Sn h2St h2Snt hden
  set V : ℝ := (seqA (t + 1) : ℝ) + seqA t + seqA (n - t + 1) + seqA (n - t)
  set P2 : ℝ := (seqA (n + 1) : ℝ) + seqA n + 2
  have hzero : (V * mlRatio n -
      ((seqA (t + 1) : ℝ) - seqA t + seqA (n - t + 1) - seqA (n - t))) * P2 = 0 := by
    linear_combination V * hm + V * h2Sn - P2 * (h2St + h2Snt) + 2 * hmul
  push_cast
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hden)

private lemma sum_range_two_mul_add_one (m : ℕ) :
    ∑ t ∈ Finset.range m, (2 * (t : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_cast_real (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    6 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_Ico_two_mul_seqA_succ_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, ((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) =
      ((seqA (b + 1) + seqA b - seqA (a + 1) - seqA a : ℤ) : ℝ) / 2 := by
  have hsum : ∑ k ∈ Finset.Ico a b, (seqS (k + 1) + seqS k) =
      ∑ k ∈ Finset.Ico (a + 1) (b + 1), seqS k + ∑ k ∈ Finset.Ico a b, seqS k := by
    rw [Finset.sum_add_distrib, ← Finset.sum_Ico_add (fun k ↦ seqS k) a b 1]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  have h2a := two_mul_sum_Ico_seqS (Nat.add_le_add_right hab 1)
  have h2b := two_mul_sum_Ico_seqS hab
  have h2sum : 2 * ∑ k ∈ Finset.Ico a b, (2 * seqA (k + 1) - seqA k) =
      seqA (b + 1) + seqA b - seqA (a + 1) - seqA a := by
    simp_rw [two_mul_seqA_succ_sub]; rw [hsum, mul_add, h2a, h2b]; ring
  have h2sumR : (2 : ℝ) * ∑ k ∈ Finset.Ico a b, ((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) =
      ((seqA (b + 1) + seqA b - seqA (a + 1) - seqA a : ℤ) : ℝ) := by exact_mod_cast h2sum
  linarith

private lemma sum_Ico_seqA_succ {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (seqA (k + 1) : ℝ) = ((seqS b - seqS a : ℤ) : ℝ) := by
  have h : (∑ k ∈ Finset.Ico a b, seqA (k + 1)) = seqS b - seqS a := by
    rw [seqS_eq_sum_range b, seqS_eq_sum_range a, ← Nat.Ico_zero_eq_range,
      ← Nat.Ico_zero_eq_range]
    linarith [Finset.sum_Ico_consecutive (fun k ↦ seqA (k + 1)) (Nat.zero_le a) hab]
  exact_mod_cast h

private lemma mod_n_of_ge {n d : ℕ} (hd : n ≤ d) (hlt : d < 2 * n) : d % n = d - n := by
  conv_lhs => rw [show d = (d - n) + n by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mlCyc_lt {n : ℕ} {δ : Fin (2 * n)} (hd : δ.val < n) :
    mlCyc n δ = -((2 * seqA (δ.val + 1) - seqA δ.val : ℤ) : ℝ) / 4 * mlRatio n +
      ((seqA (δ.val + 1) : ℝ) + 1) / 4 - (2 * (δ.val : ℝ) + 1) / (4 * (n : ℝ)) := by
  dsimp only [mlCyc]
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc), Nat.mod_eq_of_lt hd]
  ring

private lemma mlCyc_ge {n : ℕ} {δ : Fin (2 * n)} (hd : n ≤ δ.val) :
    mlCyc n δ = ((2 * seqA (δ.val - n + 1) - seqA (δ.val - n) : ℤ) : ℝ) / 4 * mlRatio n -
      ((seqA (δ.val - n + 1) : ℝ) - 1) / 4 - (2 * ((δ.val - n : ℕ) : ℝ) + 1) / (4 * (n : ℝ)) := by
  dsimp only [mlCyc]
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (not_lt.mpr hd)), mod_n_of_ge hd δ.isLt]
  ring

private lemma mlSpk_lt {n : ℕ} {δ : Fin (2 * n)} (hd : δ.val < n) :
    mlSpk n δ = ((seqA (δ.val + 1) + seqA δ.val : ℤ) : ℝ) / 4 * mlRatio n -
      ((seqA (δ.val + 1) - seqA δ.val : ℤ) : ℝ) / 4 := by
  dsimp only [mlSpk]
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc), Nat.mod_eq_of_lt hd]
  ring

private lemma mlSpk_ge {n : ℕ} {δ : Fin (2 * n)} (hd : n ≤ δ.val) :
    mlSpk n δ = -(((seqA (δ.val - n + 1) + seqA (δ.val - n) : ℤ) : ℝ) / 4 * mlRatio n -
      ((seqA (δ.val - n + 1) - seqA (δ.val - n) : ℤ) : ℝ) / 4) := by
  dsimp only [mlSpk]
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (not_lt.mpr hd)), mod_n_of_ge hd δ.isLt]
  ring

private lemma mlSpk_neg_eq {n : ℕ} (hn : 1 ≤ n) (δ : Fin (2 * n)) :
    mlSpk n (-δ) = mlSpk n δ := by
  have : NeZero (2 * n) := ⟨by omega⟩
  by_cases hd0 : δ = 0
  · subst hd0; simp
  have hpos : 0 < δ.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hd0)
  have hlt := δ.isLt
  have hnegv : (-δ).val = 2 * n - δ.val := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  rcases lt_trichotomy δ.val n with h1 | h1 | h1
  · rw [mlSpk_ge (by omega : n ≤ (-δ).val), mlSpk_lt h1, show (-δ).val - n = n - δ.val by omega]
    have hsym := seqA_symm_ratio_alpha h1.le
    push_cast at hsym ⊢; linarith
  · rw [show -δ = δ from Fin.ext (by omega)]
  · have hle : δ.val - n ≤ n := by omega
    rw [mlSpk_lt (by omega : (-δ).val < n), mlSpk_ge h1.le,
      show (-δ).val = n - (δ.val - n) by omega]
    have hsym := seqA_symm_ratio_alpha hle
    push_cast at hsym ⊢; linarith

private lemma fin_sub_nu_val {n : ℕ} [NeZero (2 * n)] (δ : Fin (2 * n)) :
    (δ - ⟨n, by have := NeZero.ne (2 * n); omega⟩).val =
      if δ.val < n then δ.val + n else δ.val - n := by
  have hne := NeZero.ne (2 * n)
  let ν : Fin (2 * n) := ⟨n, by omega⟩
  have h2ν : ν + ν = 0 := Fin.ext (by
    change (n + n) % (2 * n) = 0; rw [show n + n = 2 * n by omega, Nat.mod_self])
  have hadd : δ - ν = δ + ν := by
    rw [sub_eq_add_neg, show -ν = ν from neg_eq_of_add_eq_zero_right h2ν]
  have hlt := δ.isLt
  by_cases hd : δ.val < n
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc), hadd]
    change (δ.val + n) % (2 * n) = δ.val + n; exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hd), hadd]
    change (δ.val + n) % (2 * n) = δ.val - n
    rw [show δ.val + n = (δ.val - n) + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma mlSpk_shift_n {n : ℕ} (hn : 1 ≤ n) (δ : Fin (2 * n)) :
    mlSpk n (δ - ⟨n, by omega⟩) = -mlSpk n δ := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hv := fin_sub_nu_val δ
  by_cases hd : δ.val < n
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc)] at hv
    rw [mlSpk_lt hd, mlSpk_ge (by omega : n ≤ (δ - ⟨n, by omega⟩).val), hv, Nat.add_sub_cancel]
  · have hd' : n ≤ δ.val := not_lt.mp hd
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hd)] at hv
    rw [mlSpk_ge hd', mlSpk_lt (by omega : (δ - ⟨n, by omega⟩).val < n), hv, neg_neg]

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ d : Fin (2 * n), f d =
      ∑ t : Fin n, (f ⟨t.1, by omega⟩ + f ⟨n + t.1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n))
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have he1 : e (.inl t) = ⟨t.1, by omega⟩ := Fin.ext rfl
  have he2 : e (.inr t) = ⟨n + t.1, by omega⟩ := Fin.ext (by simp [e, Nat.add_comm])
  rw [he1, he2]

/-! ### 3. Matrix Identities `H * 1 = 0`, `Q * H = I - J / (2n)`, `(H * Q)ᵀ = H * Q`, and `Q⁺ = H`
-/

/-- **Row-sum identity for `H`**: `mobiusLadderH n *ᵥ 1 = 0` for all `1 ≤ n`. -/
theorem mobiusLadderH_mulVec_one {n : ℕ} (hn : 1 ≤ n) : mobiusLadderH n *ᵥ 1 = 0 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rcases e with j | k
  · simp_rw [mobiusLadderH_inl_eq]
    rw [Fintype.sum_equiv (Equiv.subLeft j) (fun x ↦ mlCyc n (j - x)) (mlCyc n) fun _ ↦ rfl,
      sum_fin_two_mul]
    have hpair : ∑ t : Fin n, (mlCyc n ⟨t.1, by omega⟩ + mlCyc n ⟨n + t.1, by omega⟩) =
        ∑ t : Fin n, (1 / 2 - (2 * (t.1 : ℝ) + 1) / (2 * (n : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mlCyc_lt (by dsimp; omega), mlCyc_ge (by dsimp; omega)]
      dsimp only; rw [show n + t.1 - n = t.1 by omega]; ring
    rw [hpair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun t ↦ (2 * (t : ℝ) + 1) / (2 * (n : ℝ))),
      ← Finset.sum_div, sum_range_two_mul_add_one]
    field_simp [hnR]; ring
  · simp_rw [mobiusLadderH_inr_eq]
    have hsum : ∑ x : Fin (2 * n), mlSpk n (⟨k.1, by omega⟩ - x) =
        ∑ d : Fin (2 * n), mlSpk n d :=
      Fintype.sum_equiv (Equiv.subLeft (⟨k.1, by omega⟩ : Fin (2 * n))) _ _ fun _ ↦ rfl
    rw [hsum, sum_fin_two_mul]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [mlSpk_lt (by dsimp; omega), mlSpk_ge (by dsimp; omega)]
    dsimp only; rw [show n + t.1 - n = t.1 by omega]; ring

private lemma ml_qh_step_sum {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) (δ : Fin (2 * n)) :
    mlCyc n δ - mlCyc n (δ - 1) + mlSpk n δ =
      (if δ = 0 then (1 : ℝ) else 0) - (2 * (n : ℝ))⁻¹ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1val : (1 : Fin (2 * n)).val = 1 := by
    change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hpred : ∀ x : Fin (2 * n), x ≠ 0 → (x - 1).val = x.val - 1 := fun x hx ↦ by
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx)
    have hp : (⟨x.val - 1, by omega⟩ : Fin (2 * n)) + 1 = x := Fin.ext (by
      change ((x.val - 1) + (1 : Fin (2 * n)).val) % (2 * n) = x.val
      rw [h1val, Nat.sub_add_cancel hxpos, Nat.mod_eq_of_lt x.isLt])
    rw [(eq_sub_of_add_eq hp).symm]
  have hpell := seqA_pell_cancel n
  have hlt := δ.isLt
  by_cases hd0 : δ = 0
  · subst hd0
    have hzero_pred : ((0 : Fin (2 * n)) - 1).val = 2 * n - 1 := by
      have hp : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) + 1 = 0 := Fin.ext (by
        change ((2 * n - 1) + (1 : Fin (2 * n)).val) % (2 * n) = 0
        rw [h1val, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self])
      rw [(eq_sub_of_add_eq hp).symm]
    simp only [↓reduceIte]
    rw [mlCyc_lt (by dsimp; omega), mlCyc_ge (by omega : n ≤ ((0 : Fin (2 * n)) - 1).val),
      mlSpk_lt (by dsimp; omega), hzero_pred, show 2 * n - 1 - n = n - 1 by omega,
      show n - 1 + 1 = n by omega, show (0 : Fin (2 * n)).val = 0 by rfl, Nat.zero_add,
      seqA_one, seqA_zero]
    have hrec : seqA (n + 1) = 4 * seqA n - seqA (n - 1) := by
      have h := seqA_add_two (n - 1)
      rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
    have hrecR : (seqA (n + 1) : ℝ) = 4 * (seqA n : ℝ) - (seqA (n - 1) : ℝ) := by
      exact_mod_cast hrec
    have hpol : -(1 / (4 * (n : ℝ))) + (2 * ((n - 1 : ℕ) : ℝ) + 1) / (4 * (n : ℝ)) =
        1 / 2 - (2 * (n : ℝ))⁻¹ := by
      push_cast [show 1 ≤ n by omega]; field_simp [hnR]; ring
    push_cast at hpell ⊢
    linear_combination (1 / 4 : ℝ) * hpell + (1 / 4 : ℝ) * mlRatio n * hrecR + hpol
  · simp only [hd0, ↓reduceIte]
    have hdpos : 0 < δ.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hd0)
    have hdp := hpred δ hd0
    rcases lt_trichotomy δ.val n with h1 | h1 | h1
    · rw [mlCyc_lt h1, mlCyc_lt (by omega : (δ - 1).val < n), mlSpk_lt h1, hdp,
        show δ.val - 1 + 1 = δ.val by omega]
      have hrec : seqA (δ.val + 1) = 4 * seqA δ.val - seqA (δ.val - 1) := by
        have h := seqA_add_two (δ.val - 1)
        rwa [show δ.val - 1 + 2 = δ.val + 1 by omega, show δ.val - 1 + 1 = δ.val by omega] at h
      have hrecR : (seqA (δ.val + 1) : ℝ) =
          4 * (seqA δ.val : ℝ) - (seqA (δ.val - 1) : ℝ) := by exact_mod_cast hrec
      have hpol : -(2 * (δ.val : ℝ) + 1) / (4 * (n : ℝ)) +
          (2 * ((δ.val : ℝ) - 1) + 1) / (4 * (n : ℝ)) = -(2 * (n : ℝ))⁻¹ := by
        field_simp [hnR]; ring
      push_cast [hdpos]
      linear_combination -(1 / 4 : ℝ) * mlRatio n * hrecR + hpol
    · rw [mlCyc_ge h1.symm.le, mlCyc_lt (by omega : (δ - 1).val < n), mlSpk_ge h1.symm.le,
        hdp, h1, Nat.sub_self, show n - 1 + 1 = n by omega, Nat.zero_add, seqA_one, seqA_zero]
      have hrec : seqA (n + 1) = 4 * seqA n - seqA (n - 1) := by
        have h := seqA_add_two (n - 1)
        rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
      have hrecR : (seqA (n + 1) : ℝ) = 4 * (seqA n : ℝ) - (seqA (n - 1) : ℝ) := by
        exact_mod_cast hrec
      have hpol : -(1 / (4 * (n : ℝ))) + (2 * ((n - 1 : ℕ) : ℝ) + 1) / (4 * (n : ℝ)) =
          1 / 2 - (2 * (n : ℝ))⁻¹ := by
        push_cast [show 1 ≤ n by omega]; field_simp [hnR]; ring
      push_cast at hpell ⊢
      linear_combination -(1 / 4 : ℝ) * hpell - (1 / 4 : ℝ) * mlRatio n * hrecR + hpol
    · rw [mlCyc_ge h1.le, mlCyc_ge (by omega : n ≤ (δ - 1).val), mlSpk_ge h1.le, hdp,
        show δ.val - 1 - n = δ.val - n - 1 by omega, show δ.val - n - 1 + 1 = δ.val - n by omega]
      have hrec : seqA (δ.val - n + 1) = 4 * seqA (δ.val - n) - seqA (δ.val - n - 1) := by
        have h := seqA_add_two (δ.val - n - 1)
        rwa [show δ.val - n - 1 + 2 = δ.val - n + 1 by omega,
          show δ.val - n - 1 + 1 = δ.val - n by omega] at h
      have hrecR : (seqA (δ.val - n + 1) : ℝ) =
          4 * (seqA (δ.val - n) : ℝ) - (seqA (δ.val - n - 1) : ℝ) := by exact_mod_cast hrec
      have hle' : 1 ≤ δ.val - n := by omega
      have hle'' : n ≤ δ.val := h1.le
      have hpol : -(2 * ((δ.val : ℝ) - n) + 1) / (4 * (n : ℝ)) +
          (2 * (((δ.val : ℝ) - n) - 1) + 1) / (4 * (n : ℝ)) = -(2 * (n : ℝ))⁻¹ := by
        field_simp [hnR]; ring
      push_cast [hle', hle'']
      linear_combination (1 / 4 : ℝ) * mlRatio n * hrecR + hpol

private lemma ml_hq_mixed {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) (δ : Fin (2 * n)) :
    mlCyc n δ - mlCyc n (δ - ⟨n, by omega⟩) = mlSpk n δ - mlSpk n (δ + 1) := by
  have h1val : (1 : Fin (2 * n)).val = 1 := by
    change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hlt := δ.isLt
  have hv := fin_sub_nu_val δ
  have hm := mlRatio_mul_denom n
  push_cast at hm
  by_cases hd : δ.val < n
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc)] at hv
    rw [mlCyc_lt hd, mlCyc_ge (by omega : n ≤ (δ - ⟨n, by omega⟩).val), hv,
      Nat.add_sub_cancel, mlSpk_lt hd]
    by_cases htop : δ.val + 1 < n
    · have hval1 : (δ + 1).val = δ.val + 1 := by
        change (δ.val + (1 : Fin (2 * n)).val) % (2 * n) = δ.val + 1
        rw [h1val, Nat.mod_eq_of_lt (by omega)]
      rw [mlSpk_lt (by omega : (δ + 1).val < n), hval1]
      have hrec : seqA (δ.val + 2) = 4 * seqA (δ.val + 1) - seqA δ.val := seqA_add_two δ.val
      have hrecR : (seqA (δ.val + 2) : ℝ) = 4 * (seqA (δ.val + 1) : ℝ) - (seqA δ.val : ℝ) := by
        exact_mod_cast hrec
      push_cast
      linear_combination ((1 / 4 : ℝ) * mlRatio n - 1 / 4) * hrecR
    · have hdeq : δ.val = n - 1 := by omega
      have hval1 : (δ + 1).val = n := by
        change (δ.val + (1 : Fin (2 * n)).val) % (2 * n) = n
        rw [h1val, hdeq, show n - 1 + 1 = n by omega, Nat.mod_eq_of_lt (by omega)]
      rw [mlSpk_ge (by omega : n ≤ (δ + 1).val), hval1, Nat.sub_self, seqA_one, seqA_zero, hdeq,
        show n - 1 + 1 = n by omega]
      have hrec : seqA (n + 1) = 4 * seqA n - seqA (n - 1) := by
        have h := seqA_add_two (n - 1)
        rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
      have hrecR : (seqA (n + 1) : ℝ) = 4 * (seqA n : ℝ) - (seqA (n - 1) : ℝ) := by
        exact_mod_cast hrec
      push_cast
      linear_combination -(1 / 4 : ℝ) * (hm - (mlRatio n - 1) * hrecR)
  · have hd' : n ≤ δ.val := not_lt.mp hd
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hd)] at hv
    rw [mlCyc_ge hd', mlCyc_lt (by omega : (δ - ⟨n, by omega⟩).val < n), hv, mlSpk_ge hd']
    by_cases htop : δ.val + 1 < 2 * n
    · have hval1 : (δ + 1).val = δ.val + 1 := by
        change (δ.val + (1 : Fin (2 * n)).val) % (2 * n) = δ.val + 1
        rw [h1val, Nat.mod_eq_of_lt htop]
      rw [mlSpk_ge (by omega : n ≤ (δ + 1).val), hval1,
        show δ.val + 1 - n = (δ.val - n) + 1 by omega]
      have hrec : seqA (δ.val - n + 2) = 4 * seqA (δ.val - n + 1) - seqA (δ.val - n) :=
        seqA_add_two (δ.val - n)
      have hrecR : (seqA (δ.val - n + 2) : ℝ) =
          4 * (seqA (δ.val - n + 1) : ℝ) - (seqA (δ.val - n) : ℝ) := by exact_mod_cast hrec
      push_cast
      linear_combination -((1 / 4 : ℝ) * mlRatio n - 1 / 4) * hrecR
    · have hdeq : δ.val = 2 * n - 1 := by omega
      have hval1 : (δ + 1).val = 0 := by
        change (δ.val + (1 : Fin (2 * n)).val) % (2 * n) = 0
        rw [h1val, hdeq, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      rw [mlSpk_lt (by omega : (δ + 1).val < n), hval1, seqA_one, seqA_zero, hdeq,
        show 2 * n - 1 - n = n - 1 by omega, show n - 1 + 1 = n by omega]
      have hrec : seqA (n + 1) = 4 * seqA n - seqA (n - 1) := by
        have h := seqA_add_two (n - 1)
        rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
      have hrecR : (seqA (n + 1) : ℝ) = 4 * (seqA n : ℝ) - (seqA (n - 1) : ℝ) := by
        exact_mod_cast hrec
      push_cast
      linear_combination (1 / 4 : ℝ) * (hm - (mlRatio n - 1) * hrecR)

private lemma mobiusLadderH_one_inl (j i : MobiusVertex 1) :
    mobiusLadderH 1 (.inl j) i = if j = i then (1 / 6 : ℝ) else -(1 / 6) := by
  have hm : mlRatio 1 = 1 / 3 := by
    rw [mlRatio_def, seqA_two, seqA_one]; norm_num
  rw [mobiusLadderH_inl, hm]
  fin_cases j <;> fin_cases i <;> simp [seqA_one, seqA_zero] <;> norm_num

private lemma mobiusLadderH_one_inr (k : Fin 1) (i : MobiusVertex 1) :
    mobiusLadderH 1 (.inr k) i = if i = 0 then (1 / 6 : ℝ) else -(1 / 6) := by
  have hm : mlRatio 1 = 1 / 3 := by
    rw [mlRatio_def, seqA_two, seqA_one]; norm_num
  rw [mobiusLadderH_inr, hm]
  fin_cases k; fin_cases i <;> simp [seqA_one, seqA_zero] <;> norm_num

/-- **Azimi--Bapat--Estaji cut matrix identity for `M_n`**:
`mobiusLadderQ n * mobiusLadderH n = 1 - (2 * n)⁻¹ • allOnesMatrix (MobiusVertex n)`. -/
theorem mobiusLadderQ_mul_mobiusLadderH {n : ℕ} (hn : 1 ≤ n) :
    mobiusLadderQ n * mobiusLadderH n =
      1 - ((2 * n : ℝ)⁻¹) • allOnesMatrix (MobiusVertex n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · ext u v
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, allOnesMatrix_apply, Fintype.sum_sum_type, mobiusLadderQ_apply,
      mlSrc_inl, mlTgt_inl, mlSrc_inr, mlTgt_inr, mobiusLadderH_one_inl, mobiusLadderH_one_inr]
    fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two] <;> norm_num
  have : NeZero (2 * n) := ⟨by omega⟩
  have h1val : (1 : Fin (2 * n)).val = 1 := by
    change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
  ext u v
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Fintype.sum_sum_type]
  have hcyc : ∑ j : Fin (2 * n), mobiusLadderQ n u (.inl j) * mobiusLadderH n (.inl j) v =
      mlCyc n (u - v) - mlCyc n (u - v - 1) := by
    have hne_pred : u - 1 ≠ u := fun h ↦ by
      have hv := congrArg Fin.val (eq_add_of_sub_eq h)
      rw [Fin.val_add, h1val] at hv
      have := u.isLt
      by_cases hlt : u.val + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show u.val + 1 = 2 * n by omega, Nat.mod_self] at hv; omega
    have hterm : ∀ j : Fin (2 * n),
        mobiusLadderQ n u (.inl j) * mobiusLadderH n (.inl j) v =
          (if j = u then mlCyc n (u - v) else 0) -
            (if j = u - 1 then mlCyc n (u - v - 1) else 0) := fun j ↦ by
      rw [mobiusLadderQ_apply, mlSrc_inl, mlTgt_inl_add_one, mobiusLadderH_inl_eq]
      have hij : (u = j + 1) ↔ j = u - 1 :=
        ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
      by_cases hju : j = u
      · subst hju
        have hne2 : j ≠ j + 1 := fun h ↦ hne_pred (eq_sub_of_add_eq h.symm).symm
        simp [hne_pred.symm, hne2]
      · by_cases hjp : j = u - 1
        · subst hjp
          simp [hne_pred.symm, sub_add_cancel u 1, sub_right_comm]
        · have hne2 : u ≠ j + 1 := fun h ↦ hjp (hij.mp h)
          simp [hju, Ne.symm hju, hjp, hne2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let k0 : Fin n := ⟨u.val % n, Nat.mod_lt _ hn⟩
  have hspk : ∑ k : Fin n, mobiusLadderQ n u (.inr k) * mobiusLadderH n (.inr k) v =
      mlSpk n (u - v) := by
    by_cases hu : u.val < n
    · have hterm : ∀ k : Fin n,
          mobiusLadderQ n u (.inr k) * mobiusLadderH n (.inr k) v =
            if k = k0 then mlSpk n (u - v) else 0 := fun k ↦ by
        rw [mobiusLadderQ_apply, mlSrc_inr, mlTgt_inr, mobiusLadderH_inr_eq]
        have hnt : u ≠ ⟨k.1 + n, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        by_cases hk : k = k0
        · subst hk
          have hs : u = ⟨k0.1, by omega⟩ := Fin.ext (by simp [k0, Nat.mod_eq_of_lt hu])
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hs hc),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnt), ← hs]
          simp
        · have hs : u ≠ ⟨k.1, by omega⟩ := fun h ↦ hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [k0] at hv ⊢
            rw [Nat.mod_eq_of_lt hu]; exact hv.symm))
          simp [hs, hnt, hk]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hu' : n ≤ u.val := not_lt.mp hu
      have hult := u.isLt
      have htgt_val : k0.1 + n = u.val := by
        dsimp [k0]; rw [mod_n_of_ge hu' hult]; omega
      have hterm : ∀ k : Fin n,
          mobiusLadderQ n u (.inr k) * mobiusLadderH n (.inr k) v =
            if k = k0 then mlSpk n (u - v) else 0 := fun k ↦ by
        rw [mobiusLadderQ_apply, mlSrc_inr, mlTgt_inr, mobiusLadderH_inr_eq]
        have hns : u ≠ ⟨k.1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        by_cases hk : k = k0
        · subst hk
          have ht : u = ⟨k0.1 + n, by omega⟩ := Fin.ext htgt_val.symm
          have hν : (⟨k0.1, by omega⟩ : Fin (2 * n)) = u - ⟨n, by omega⟩ := by
            have h' : (⟨k0.1, by omega⟩ : Fin (2 * n)) + ⟨n, by omega⟩ = u := Fin.ext (by
              change (k0.1 + n) % (2 * n) = u.val; rw [htgt_val, Nat.mod_eq_of_lt hult])
            exact eq_sub_of_add_eq h'
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hns),
            ite_eq_left_iff.mpr (fun h ↦ absurd ht h), hν, sub_right_comm, mlSpk_shift_n hn]
          simp
        · have ht : u ≠ ⟨k.1 + n, by omega⟩ := fun h ↦ hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [k0] at hv ⊢
            rw [mod_n_of_ge hu' hult]; omega))
          simp [hns, ht, hk]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hcyc, hspk, ml_qh_step_sum hn2 (u - v)]
  simp only [sub_eq_zero]; ring

/-- **Symmetry of `H * Q`**:
`(mobiusLadderH n * mobiusLadderQ n)ᵀ = mobiusLadderH n * mobiusLadderQ n` for all `1 ≤ n`. -/
theorem isSymm_mobiusLadderH_mul_mobiusLadderQ {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderH n * mobiusLadderQ n)ᵀ = mobiusLadderH n * mobiusLadderQ n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h1val : (1 : Fin (2 * n)).val = 1 := by
    change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hHQ : ∀ (e₁ e₂ : MobiusEdge n),
      (mobiusLadderH n * mobiusLadderQ n) e₁ e₂ =
        mobiusLadderH n e₁ (mlSrc e₂) - mobiusLadderH n e₁ (mlTgt e₂) := fun e₁ e₂ ↦ by
    have hne : mlSrc e₂ ≠ mlTgt e₂ := by
      rcases e₂ with j₂ | k₂
      · rw [mlSrc_inl, mlTgt_inl_add_one]; intro h
        have hv := congrArg Fin.val h; rw [Fin.val_add, h1val] at hv
        have hj := j₂.isLt
        by_cases hjm : j₂.1 + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hjm] at hv; omega
        · rw [show j₂.1 + 1 = 2 * n by omega, Nat.mod_self] at hv; omega
      · rw [mlSrc_inr, mlTgt_inr]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [Matrix.mul_apply]
    have hterm : ∀ v : Fin (2 * n),
        mobiusLadderH n e₁ v * mobiusLadderQ n v e₂ =
          (if v = mlSrc e₂ then mobiusLadderH n e₁ (mlSrc e₂) else 0) -
            (if v = mlTgt e₂ then mobiusLadderH n e₁ (mlTgt e₂) else 0) := fun v ↦ by
      rw [mobiusLadderQ_apply]
      by_cases hs : v = mlSrc e₂
      · subst hs; simp [hne]
      · by_cases ht : v = mlTgt e₂
        · subst ht; simp [hne.symm]
        · simp [hs, ht]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext e₁ e₂
  rw [Matrix.transpose_apply, hHQ e₂ e₁, hHQ e₁ e₂]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rcases e₁ with j₁ | k₁ <;> rcases e₂ with j₂ | k₂ <;>
      simp only [mlSrc_inl, mlTgt_inl, mlSrc_inr, mlTgt_inr,
        mobiusLadderH_one_inl, mobiusLadderH_one_inr]
    · fin_cases j₁ <;> fin_cases j₂ <;> simp
    · fin_cases k₂; fin_cases j₁ <;> simp
    · fin_cases k₁; fin_cases j₂ <;> simp
    · fin_cases k₁; fin_cases k₂; rfl
  rcases e₁ with j₁ | k₁ <;> rcases e₂ with j₂ | k₂
  · simp only [mlSrc_inl, mlTgt_inl_add_one, mobiusLadderH_inl_eq]
    rw [show j₂ - j₁ = -(j₁ - j₂) by abel, show j₁ - (j₂ + 1) = j₁ - j₂ - 1 by abel,
      show j₂ - (j₁ + 1) = -(j₁ - j₂) - 1 by abel]
    have h1 := ml_qh_step_sum hn2 (j₂ - j₁)
    have h2 := ml_qh_step_sum hn2 (j₁ - j₂)
    rw [show j₂ - j₁ = -(j₁ - j₂) by abel] at h1
    have hsp := mlSpk_neg_eq hn (j₁ - j₂)
    have hzero : (-(j₁ - j₂) = 0) ↔ (j₁ - j₂ = 0) := neg_eq_zero
    simp_rw [hzero, hsp] at h1; linarith
  · have hk2 := k₂.isLt
    let vk : Fin (2 * n) := ⟨k₂.1, by omega⟩
    have hvk_tgt : mlTgt (.inr k₂) = vk + ⟨n, by omega⟩ := Fin.ext (by
      rw [mlTgt_inr]; change k₂.1 + n = (k₂.1 + n) % (2 * n); rw [Nat.mod_eq_of_lt (by omega)])
    simp only [mlSrc_inr, mlSrc_inl, mlTgt_inl_add_one, hvk_tgt,
      mobiusLadderH_inl_eq, mobiusLadderH_inr_eq]
    change mlSpk n (vk - j₁) - mlSpk n (vk - (j₁ + 1)) =
      mlCyc n (j₁ - vk) - mlCyc n (j₁ - (vk + ⟨n, by omega⟩))
    rw [show vk - (j₁ + 1) = -((j₁ - vk) + 1) by abel, show vk - j₁ = -(j₁ - vk) by abel,
      show j₁ - (vk + ⟨n, by omega⟩) = (j₁ - vk) - ⟨n, by omega⟩ by abel,
      mlSpk_neg_eq hn, mlSpk_neg_eq hn, ml_hq_mixed hn2]
  · have hk1 := k₁.isLt
    let vk : Fin (2 * n) := ⟨k₁.1, by omega⟩
    have hvk_tgt : mlTgt (.inr k₁) = vk + ⟨n, by omega⟩ := Fin.ext (by
      rw [mlTgt_inr]; change k₁.1 + n = (k₁.1 + n) % (2 * n); rw [Nat.mod_eq_of_lt (by omega)])
    simp only [mlSrc_inl, mlTgt_inl_add_one, mlSrc_inr, hvk_tgt,
      mobiusLadderH_inl_eq, mobiusLadderH_inr_eq]
    change mlCyc n (j₂ - vk) - mlCyc n (j₂ - (vk + ⟨n, by omega⟩)) =
      mlSpk n (vk - j₂) - mlSpk n (vk - (j₂ + 1))
    rw [show vk - (j₂ + 1) = -((j₂ - vk) + 1) by abel, show vk - j₂ = -(j₂ - vk) by abel,
      show j₂ - (vk + ⟨n, by omega⟩) = (j₂ - vk) - ⟨n, by omega⟩ by abel,
      mlSpk_neg_eq hn, mlSpk_neg_eq hn, ml_hq_mixed hn2]
  · have hk1 := k₁.isLt; have hk2 := k₂.isLt
    let vk₁ : Fin (2 * n) := ⟨k₁.1, by omega⟩
    let vk₂ : Fin (2 * n) := ⟨k₂.1, by omega⟩
    have h1_tgt : mlTgt (.inr k₁) = vk₁ + ⟨n, by omega⟩ := Fin.ext (by
      rw [mlTgt_inr]; change k₁.1 + n = (k₁.1 + n) % (2 * n); rw [Nat.mod_eq_of_lt (by omega)])
    have h2_tgt : mlTgt (.inr k₂) = vk₂ + ⟨n, by omega⟩ := Fin.ext (by
      rw [mlTgt_inr]; change k₂.1 + n = (k₂.1 + n) % (2 * n); rw [Nat.mod_eq_of_lt (by omega)])
    simp only [mlSrc_inr, h1_tgt, h2_tgt, mobiusLadderH_inr_eq]
    change mlSpk n (vk₂ - vk₁) - mlSpk n (vk₂ - (vk₁ + ⟨n, by omega⟩)) =
      mlSpk n (vk₁ - vk₂) - mlSpk n (vk₁ - (vk₂ + ⟨n, by omega⟩))
    rw [show vk₂ - (vk₁ + ⟨n, by omega⟩) = (vk₂ - vk₁) - ⟨n, by omega⟩ by abel,
      show vk₁ - (vk₂ + ⟨n, by omega⟩) = (vk₁ - vk₂) - ⟨n, by omega⟩ by abel,
      mlSpk_shift_n hn, mlSpk_shift_n hn, show vk₂ - vk₁ = -(vk₁ - vk₂) by abel, mlSpk_neg_eq hn]

/-- **Theorem `\label{Mobius ladder: mpinv}`**: for every `1 ≤ n`, `(mobiusLadderQ n).pinv =
mobiusLadderH n`. -/
theorem mobiusLadderQ_pinv_eq {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderQ n).pinv = mobiusLadderH n := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · have hJQ : allOnesMatrix (MobiusVertex n) * mobiusLadderQ n = 0 := by
      ext u e
      rw [Matrix.mul_apply]
      simp_rw [allOnesMatrix_apply, one_mul, mobiusLadderQ_apply, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, Matrix.zero_apply]
    rw [Matrix.mul_assoc, show mobiusLadderQ n * (mobiusLadderH n * mobiusLadderQ n) =
        (mobiusLadderQ n * mobiusLadderH n) * mobiusLadderQ n from (Matrix.mul_assoc _ _ _).symm,
      mobiusLadderQ_mul_mobiusLadderH hn, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      hJQ, smul_zero, sub_zero]
  · have hHJ : mobiusLadderH n * allOnesMatrix (MobiusVertex n) = 0 := by
      ext e v
      have hcol : (mobiusLadderH n * allOnesMatrix (MobiusVertex n)) e v =
          (mobiusLadderH n *ᵥ 1) e := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol, mobiusLadderH_mulVec_one hn, Matrix.zero_apply, Pi.zero_apply]
    rw [Matrix.mul_assoc, mobiusLadderQ_mul_mobiusLadderH hn, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, hHJ, smul_zero, sub_zero]
  · rw [mobiusLadderQ_mul_mobiusLadderH hn]
    exact Matrix.IsHermitian.sub Matrix.isHermitian_one
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        isHermitian_allOnesMatrix.eq])
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_mobiusLadderH_mul_mobiusLadderQ hn

/-- Cycle near-arc entry of `(mobiusLadderQ n).pinv` (`main.tex:697`): for `0 ≤ t < n`,
`q^+_{e_{i+t}, u_i}`. -/
theorem mobiusLadderQ_pinv_cycle_near {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t < n) :
    (mobiusLadderQ n).pinv (.inl (i + ⟨t, by omega⟩)) i =
      -((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * mlRatio n +
        ((seqA (t + 1) : ℝ) + 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [mobiusLadderQ_pinv_eq hn, mobiusLadderH_inl_eq, add_sub_cancel_left, mlCyc_lt ht]

/-- Cycle far-arc entry of `(mobiusLadderQ n).pinv` (`main.tex:698`): for `0 ≤ t < n`,
`q^+_{e_{n+i+t}, u_i}`. -/
theorem mobiusLadderQ_pinv_cycle_far {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t < n) :
    (mobiusLadderQ n).pinv (.inl (⟨n, by omega⟩ + i + ⟨t, by omega⟩)) i =
      ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * mlRatio n -
        ((seqA (t + 1) : ℝ) - 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [mobiusLadderQ_pinv_eq hn, mobiusLadderH_inl_eq]
  have hd : (⟨n, by omega⟩ + i + ⟨t, by omega⟩) - i = ⟨n + t, by omega⟩ := by
    rw [show (⟨n, by omega⟩ + i + ⟨t, by omega⟩) - i = (⟨n, by omega⟩ + ⟨t, by omega⟩) by abel]
    exact Fin.ext (by change (n + t) % (2 * n) = n + t; exact Nat.mod_eq_of_lt (by omega))
  rw [hd, mlCyc_ge (by dsimp; omega)]
  dsimp only; rw [show n + t - n = t by omega]

/-- Signed spoke entry of `(mobiusLadderQ n).pinv` (`main.tex:700`): for `0 ≤ t < n`,
`ε_{i+t} * q^+_{f_{i+t}, u_i}`. -/
theorem mobiusLadderQ_pinv_spoke {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t < n) :
    mlEps (i + ⟨t, by omega⟩) *
        (mobiusLadderQ n).pinv (.inr ⟨(i.1 + t) % n, Nat.mod_lt _ hn⟩) i =
      ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * mlRatio n -
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [mobiusLadderQ_pinv_eq hn, mobiusLadderH_inr_eq]
  let jrot : Fin (2 * n) := i + ⟨t, by omega⟩
  have hjmod : jrot.val % n = (i.1 + t) % n := by
    change ((i.1 + t) % (2 * n)) % n = (i.1 + t) % n
    exact Nat.mod_mod_of_dvd (i.1 + t) ⟨2, by omega⟩
  have hlt2n : (i.1 + t) % n < 2 * n := lt_of_lt_of_le (Nat.mod_lt _ hn) (by omega)
  by_cases hlt : jrot.val < n
  · have hvk : (⟨(i.1 + t) % n, hlt2n⟩ : Fin (2 * n)) = jrot := Fin.ext (by
      change (i.1 + t) % n = jrot.val; rw [← hjmod, Nat.mod_eq_of_lt hlt])
    rw [hvk, show jrot - i = ⟨t, by omega⟩ by dsimp [jrot]; abel, mlEps_def,
      ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc), one_mul, mlSpk_lt (by dsimp; exact ht)]
  · have hge : n ≤ jrot.val := not_lt.mp hlt
    have hmod_sub : (i.1 + t) % n = jrot.val - n := by
      rw [← hjmod, mod_n_of_ge hge jrot.isLt]
    have hvk : (⟨(i.1 + t) % n, hlt2n⟩ : Fin (2 * n)) = jrot - ⟨n, by omega⟩ := by
      have h : (⟨(i.1 + t) % n, hlt2n⟩ : Fin (2 * n)) + ⟨n, by omega⟩ = jrot := Fin.ext (by
        change ((i.1 + t) % n + n) % (2 * n) = jrot.val
        rw [hmod_sub, show jrot.val - n + n = jrot.val by omega, Nat.mod_eq_of_lt jrot.isLt])
      exact eq_sub_of_add_eq h
    rw [hvk, show (jrot - ⟨n, by omega⟩) - i = ⟨t, by omega⟩ - ⟨n, by omega⟩ by
        dsimp [jrot]; abel, mlSpk_shift_n hn, mlEps_def,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hlt), mlSpk_lt (by dsimp; exact ht)]
    ring

/-! ### 4. Effective Resistance, Kirchhoff Index, and Laplacian Pseudoinverse of `M_n` -/

private noncomputable def mlRes (n t : ℕ) : ℝ :=
  -((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) / 4 * mlRatio n +
    ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 + (t : ℝ) / 2 - (t : ℝ) ^ 2 / (2 * (n : ℝ))

private lemma mlRes_zero (n : ℕ) : mlRes n 0 = 0 := by simp [mlRes]

private lemma sum_mlCyc_near_prefix {n t : ℕ} [NeZero (2 * n)] (hn : 1 ≤ n) (ht : t ≤ n) :
    ∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) k) = mlRes n t / 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) k) =
      ∑ k ∈ Finset.range t, ((-((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) / 4 * mlRatio n) +
        ((seqA (k + 1) : ℝ) + 1) / 4 - (2 * (k : ℝ) + 1) / (4 * (n : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hkval : (Fin.ofNat (2 * n) k).val = k := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [mlCyc_lt (by rw [hkval]; omega), hkval]
  rw [hterm]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Nat.Ico_zero_eq_range]
  have h1 := sum_Ico_two_mul_seqA_succ_sub (Nat.zero_le t)
  have h2 := sum_Ico_seqA_succ (Nat.zero_le t)
  have h3 : ∑ k ∈ Finset.Ico 0 t, ((seqA (k + 1) : ℝ) + 1) = (seqS t : ℝ) + (t : ℝ) := by
    rw [Finset.sum_add_distrib, h2]; simp
  have h4 : ∑ k ∈ Finset.Ico 0 t, (2 * (k : ℝ) + 1) = (t : ℝ) ^ 2 := by
    rw [Nat.Ico_zero_eq_range, sum_range_two_mul_add_one]
  rw [h1, h3, h4, mlRes, seqA_one, seqA_zero]
  have h2St : (2 : ℝ) * (seqS t : ℝ) = ((seqA (t + 1) - seqA t : ℤ) : ℝ) := by
    exact_mod_cast two_mul_seqS_eq_sub t
  have hSt : (seqS t : ℝ) = ((seqA (t + 1) : ℝ) - (seqA t : ℝ)) / 2 := by
    push_cast at h2St; linarith
  push_cast; rw [hSt]; field_simp [hnR]; ring

private lemma sum_mlCyc_far_suffix {n t : ℕ} [NeZero (2 * n)] (hn : 1 ≤ n) (ht : t ≤ n) :
    -∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) (n + (n - (t - k)))) =
      mlRes n t / 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℝ := fun m ↦
    if hm : m < n then mlCyc n ⟨n + m, by omega⟩ else 0
  have hreidx : ∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) (n + (n - (t - k)))) =
      ∑ m ∈ Finset.Ico (n - t) n, f m := by
    refine Finset.sum_bij (fun k _ ↦ n - (t - k)) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · have hk' := Finset.mem_range.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hk₁' := Finset.mem_range.mp hk₁; have hk₂' := Finset.mem_range.mp hk₂; omega
    · have hm' := Finset.mem_Ico.mp hm
      exact ⟨t - (n - m), Finset.mem_range.mpr (by omega), by omega⟩
    · have hk' := Finset.mem_range.mp hk
      dsimp only [f]
      rw [dite_eq_left (by omega : n - (t - k) < n)]
      congr 1
      refine Fin.ext ?_
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n + (n - (t - k)) < 2 * n)]
  rw [hreidx]
  have hterm : ∑ m ∈ Finset.Ico (n - t) n, f m =
      ∑ m ∈ Finset.Ico (n - t) n, (((2 * seqA (m + 1) - seqA m : ℤ) : ℝ) / 4 * mlRatio n -
        ((seqA (m + 1) : ℝ) - 1) / 4 - (2 * (m : ℝ) + 1) / (4 * (n : ℝ))) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Ico.mp hm
    dsimp only [f]
    rw [dite_eq_left hm'.2, mlCyc_ge (by dsimp; omega)]
    dsimp only; rw [show n + m - n = m by omega]
  rw [hterm]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have h1 := sum_Ico_two_mul_seqA_succ_sub (Nat.sub_le n t)
  have h2 := sum_Ico_seqA_succ (Nat.sub_le n t)
  have h3 : ∑ m ∈ Finset.Ico (n - t) n, ((seqA (m + 1) : ℝ) - 1) =
      ((seqS n - seqS (n - t) : ℤ) : ℝ) - (t : ℝ) := by
    rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Nat.card_Ico,
      show n - (n - t) = t by omega, nsmul_eq_mul, mul_one]
  have h4 : ∑ m ∈ Finset.Ico (n - t) n, (2 * (m : ℝ) + 1) =
      2 * (n : ℝ) * (t : ℝ) - (t : ℝ) ^ 2 := by
    have hsplit := Finset.sum_Ico_consecutive (fun m ↦ 2 * (m : ℝ) + 1) (Nat.zero_le (n - t))
      (Nat.sub_le n t)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, sum_range_two_mul_add_one,
      sum_range_two_mul_add_one, Nat.cast_sub ht] at hsplit
    linarith
  rw [h1, h3, h4, mlRes]
  have hm := mlRatio_mul_denom n
  have h2Sn : (2 : ℝ) * (seqS n : ℝ) = ((seqA (n + 1) - seqA n : ℤ) : ℝ) := by
    exact_mod_cast two_mul_seqS_eq_sub n
  have h2Snt : (2 : ℝ) * (seqS (n - t) : ℝ) = ((seqA (n - t + 1) - seqA (n - t) : ℤ) : ℝ) := by
    exact_mod_cast two_mul_seqS_eq_sub (n - t)
  have hsym := seqA_symm_ratio_alpha ht
  have hSn : (seqS n : ℝ) = ((seqA (n + 1) : ℝ) - (seqA n : ℝ)) / 2 := by
    push_cast at h2Sn; linarith
  have hSnt : (seqS (n - t) : ℝ) = ((seqA (n - t + 1) : ℝ) - (seqA (n - t) : ℝ)) / 2 := by
    push_cast at h2Snt; linarith
  have htn : (2 * (n : ℝ) * (t : ℝ) - (t : ℝ) ^ 2) / (4 * (n : ℝ)) =
      (t : ℝ) / 2 - (t : ℝ) ^ 2 / (4 * (n : ℝ)) := by field_simp [hnR]; ring
  push_cast at hm hsym ⊢
  rw [hSn, hSnt, htn]
  linear_combination -(1 / 8 : ℝ) * hm + (1 / 8 : ℝ) * hsym

/-- **Corollary `\label{Mobius ladder: resistance}`**: for `1 ≤ n`, all `i : Fin (2 * n)`, and all
`0 ≤ t ≤ n`, effective resistance between `u_i` and `u_{i+t}` in `mobiusLadderNet n`. -/
theorem mobiusLadder_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t ≤ n) :
    (mobiusLadderNet n).effectiveResistance i (i + ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩) =
      -((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) / 4 * mlRatio n +
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 + (t : ℝ) / 2 - (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let vs : ℕ → Fin (2 * n) := fun k ↦ i + ⟨k % (2 * n), Nat.mod_lt _ (by omega)⟩
  let es : ℕ → MobiusEdge n := fun k ↦ .inl (vs k)
  have hu : vs 0 = i := by simp [vs]
  have hstep : ∀ k < t, mlSrc (es k) = vs k ∧ mlTgt (es k) = vs (k + 1) := fun k hk ↦ by
    refine ⟨mlSrc_inl _, Fin.ext ?_⟩
    rw [mlTgt_inl]
    change ((i.1 + k % (2 * n)) % (2 * n) + 1) % (2 * n) = (i.1 + (k + 1) % (2 * n)) % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega : k < 2 * n), Nat.mod_eq_of_lt (by omega : k + 1 < 2 * n),
      Nat.mod_add_mod, add_assoc]
  rw [mobiusLadderNet_def, orientedWalkResistance_forward
    ((mobiusLadderMultigraph_def n) ▸ mobiusLadderMultigraph_connected hn)
    t vs es hu rfl hstep]
  dsimp only [es]
  simp_rw [← mobiusLadderQ_def, mobiusLadderQ_pinv_eq hn, mobiusLadderH_inl_eq]
  have hleft : ∑ k ∈ Finset.range t, mlCyc n (vs k - i) = mlRes n t / 2 := by
    have heq : ∑ k ∈ Finset.range t, mlCyc n (vs k - i) =
        ∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [vs]; rw [add_sub_cancel_left]
      congr 1
    rw [heq, sum_mlCyc_near_prefix hn ht]
  have hright : -∑ k ∈ Finset.range t, mlCyc n (vs k - vs t) = mlRes n t / 2 := by
    have heq : ∑ k ∈ Finset.range t, mlCyc n (vs k - vs t) =
        ∑ k ∈ Finset.range t, mlCyc n (Fin.ofNat (2 * n) (n + (n - (t - k)))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < t := Finset.mem_range.mp hk
      have hdiff : vs k - vs t = Fin.ofNat (2 * n) (n + (n - (t - k))) := by
        have hsum : Fin.ofNat (2 * n) (n + (n - (t - k))) + vs t = vs k := Fin.ext (by
          dsimp only [vs]
          rw [Fin.val_add, Fin.val_ofNat, Fin.val_add, Fin.val_add]
          change ((n + (n - (t - k))) % (2 * n) + (i.1 + t % (2 * n)) % (2 * n)) % (2 * n) =
            (i.1 + k % (2 * n)) % (2 * n)
          rw [Nat.mod_eq_of_lt (by omega : k < 2 * n), Nat.mod_eq_of_lt (by omega : t < 2 * n),
            Nat.mod_eq_of_lt (by omega : n + (n - (t - k)) < 2 * n),
            Nat.add_mod_mod, show n + (n - (t - k)) + (i.1 + t) = (i.1 + k) + 2 * n by omega,
            Nat.add_mod_right])
        exact (eq_sub_of_add_eq hsum).symm
      rw [hdiff]
    rw [heq, sum_mlCyc_far_suffix hn ht]
  rw [Finset.sum_sub_distrib, hleft, sub_eq_add_neg, hright, add_halves, mlRes]

/-- Simple-graph form of `mobiusLadder_effectiveResistance` for `2 ≤ n`. -/
theorem mobiusLadderSimple_effectiveResistance {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t ≤ n) :
    (mobiusLadderSimpleGraph n).effectiveResistance 1 i
        (i + ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩) =
      -((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) / 4 * mlRatio n +
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 + (t : ℝ) / 2 - (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  rw [← mobiusLadderResistance_eq_simple hn]
  exact mobiusLadder_effectiveResistance (by omega) i ht

private lemma mobiusLadder_effectiveResistance_pair {n : ℕ} (hn : 1 ≤ n) (u v : Fin (2 * n)) :
    (mobiusLadderNet n).effectiveResistance u v =
      mlRes n (min (v - u).val (2 * n - (v - u).val)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hlt := (v - u).isLt
  by_cases hd : (v - u).val ≤ n
  · rw [min_eq_left (by omega : (v - u).val ≤ 2 * n - (v - u).val)]
    have hd' : v - u = ⟨(v - u).val % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt).symm
    have hv : u + ⟨(v - u).val % (2 * n), Nat.mod_lt _ (by omega)⟩ = v := by
      rw [← hd', add_sub_cancel]
    conv_lhs => rhs; rw [← hv]
    exact mobiusLadder_effectiveResistance hn u hd
  · rw [min_eq_right (by omega : 2 * n - (v - u).val ≤ (v - u).val),
      ResistorNetwork.effectiveResistance_symm]
    let t := 2 * n - (v - u).val
    have ht : t ≤ n := by omega
    have hu : v + ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩ = u := by
      have h0 : (v - u) + ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩ = 0 := Fin.ext (by
        change ((v - u).val + t % (2 * n)) % (2 * n) = 0
        rw [Nat.mod_eq_of_lt (by omega : t < 2 * n),
          show (v - u).val + t = 2 * n by omega, Nat.mod_self])
      rw [show v = u + (v - u) by rw [add_sub_cancel], add_assoc, h0, add_zero]
    conv_lhs => rhs; rw [← hu]
    exact mobiusLadder_effectiveResistance hn v ht

private lemma mobiusLadder_effectiveResistance_sum_row {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n)) :
    ∑ j : Fin (2 * n), (mobiusLadderNet n).effectiveResistance i j =
      (n : ℝ) * mlRatio n + ((n : ℝ) ^ 2 - 1) / 6 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreidx : ∑ j : Fin (2 * n), (mobiusLadderNet n).effectiveResistance i j =
      ∑ d : Fin (2 * n), (mobiusLadderNet n).effectiveResistance i (i + d) :=
    Fintype.sum_equiv (Equiv.addLeft i).symm _ _ fun j ↦ by simp
  have hterm : ∀ d : Fin (2 * n), (mobiusLadderNet n).effectiveResistance i (i + d) =
      if d.val ≤ n then mlRes n d.val else mlRes n (2 * n - d.val) := fun d ↦ by
    rw [mobiusLadder_effectiveResistance_pair hn i (i + d), add_sub_cancel_left]
    by_cases hd : d.val ≤ n
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc),
        min_eq_left (by have := d.isLt; omega)]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hd),
        min_eq_right (by have := d.isLt; omega)]
  rw [hreidx]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range
    (fun d ↦ if d ≤ n then mlRes n d else mlRes n (2 * n - d))]
  have hsplit : ∑ d ∈ Finset.range (2 * n), (if d ≤ n then mlRes n d else mlRes n (2 * n - d)) =
      2 * ∑ t ∈ Finset.range n, mlRes n t + mlRes n n := by
    rw [show Finset.range (2 * n) = Finset.range (n + n) from congrArg Finset.range (by omega),
      Finset.sum_range_add]
    have h1 : ∑ d ∈ Finset.range n, (if d ≤ n then mlRes n d else mlRes n (2 * n - d)) =
        ∑ t ∈ Finset.range n, mlRes n t := Finset.sum_congr rfl fun d hd ↦
      ite_eq_left_iff.mpr (fun hc ↦ absurd (Finset.mem_range.mp hd).le hc)
    have h2 : ∑ d ∈ Finset.range n,
          (if n + d ≤ n then mlRes n (n + d) else mlRes n (2 * n - (n + d))) =
        mlRes n n + ∑ t ∈ Finset.Ico 1 n, mlRes n t := by
      rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range (by omega),
        Finset.sum_range_succ']
      simp only [add_zero, le_refl, ↓reduceIte]
      rw [add_comm _ (mlRes n n)]
      congr 1
      refine Finset.sum_bij (fun d _ ↦ n - (d + 1)) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
        (fun t ht ↦ ?_) (fun d hd ↦ ?_)
      · have hd' := Finset.mem_range.mp hd; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have hd₁' := Finset.mem_range.mp hd₁; have hd₂' := Finset.mem_range.mp hd₂; omega
      · have ht' := Finset.mem_Ico.mp ht
        exact ⟨n - t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · have hd' := Finset.mem_range.mp hd
        rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
        congr 1; omega
    have h3 : ∑ t ∈ Finset.Ico 1 n, mlRes n t = ∑ t ∈ Finset.range n, mlRes n t := by
      have hcon := Finset.sum_Ico_consecutive (fun t ↦ mlRes n t) (Nat.zero_le 1) hn
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, Finset.sum_range_one, mlRes_zero,
        zero_add] at hcon
      exact hcon
    rw [h1, h2, h3]; ring
  rw [hsplit]
  have hsum_res : ∑ t ∈ Finset.range n, mlRes n t =
      -((seqS n + seqS (n - 1) + 1 - 2 * (n : ℤ) : ℤ) : ℝ) / 4 * mlRatio n +
        ((seqA n - 1 : ℤ) : ℝ) / 4 + (n : ℝ) * ((n : ℝ) - 1) / 4 -
        (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / (12 * (n : ℝ)) := by
    simp_rw [mlRes, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, Finset.sum_neg_distrib]
    have hA1 : ∑ t ∈ Finset.range n, (seqA (t + 1) : ℝ) = (seqS n : ℝ) := by
      exact_mod_cast (seqS_eq_sum_range n).symm
    have hA0 : ∑ t ∈ Finset.range n, (seqA t : ℝ) = (seqS (n - 1) : ℝ) + 1 := by
      have h := sum_range_succ_seqA (n - 1); rw [show n - 1 + 1 = n by omega] at h; exact_mod_cast h
    have hS1 : ∑ t ∈ Finset.range n, ((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) =
        ((seqS n + seqS (n - 1) + 1 - 2 * (n : ℤ) : ℤ) : ℝ) := by
      have : ∀ t : ℕ, ((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) =
          (seqA (t + 1) : ℝ) + (seqA t : ℝ) - 2 := fun _ ↦ by push_cast; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA1, hA0,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hS2 :
        ∑ t ∈ Finset.range n, ((seqA (t + 1) - seqA t : ℤ) : ℝ) = ((seqA n - 1 : ℤ) : ℝ) := by
      have : ∀ t : ℕ, ((seqA (t + 1) - seqA t : ℤ) : ℝ) =
          (seqA (t + 1) : ℝ) - (seqA t : ℝ) := fun _ ↦ by push_cast; ring
      simp_rw [this]; rw [Finset.sum_range_sub (fun k ↦ (seqA k : ℝ)), seqA_zero]
      push_cast; ring
    have hlin : ∑ t ∈ Finset.range n, (t : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      linarith [sum_range_cast_real n]
    have hsq : ∑ t ∈ Finset.range n, (t : ℝ) ^ 2 =
        (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
      linarith [sum_range_sq_cast_real n]
    rw [hS1, hS2, hlin, hsq]; ring
  rw [hsum_res, mlRes]
  have hSn1 : seqS n = seqS (n - 1) + seqA n := by
    have h := seqS_succ (n - 1); rwa [show n - 1 + 1 = n by omega] at h
  have h2Sn : 2 * seqS n = seqA (n + 1) - seqA n := two_mul_seqS_eq_sub n
  have hsum_id : (seqS n + seqS (n - 1) + 1 - 2 * (n : ℤ) : ℤ) =
      seqA (n + 1) - 2 * seqA n + 1 - 2 * (n : ℤ) := by omega
  rw [hsum_id]
  have hseq_part : 2 * (-((seqA (n + 1) - 2 * seqA n + 1 - 2 * (n : ℤ) : ℤ) : ℝ) / 4 *
        mlRatio n + ((seqA n - 1 : ℤ) : ℝ) / 4) +
      (-((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) / 4 * mlRatio n +
        ((seqA (n + 1) - seqA n : ℤ) : ℝ) / 4) = (n : ℝ) * mlRatio n := by
    have hden := mlDenom_ne_zero n
    have hm := mlRatio_mul_denom n
    have hsq : ((seqA (n + 1) + seqA n : ℤ) : ℝ) ^ 2 =
        3 * ((seqA (n + 1) - seqA n : ℤ) : ℝ) ^ 2 + 4 := by exact_mod_cast seqA_add_sq_eq n
    push_cast at hden hm hsq
    have hzero : ((2 * (-((seqA (n + 1) : ℝ) - 2 * seqA n + 1 - 2 * (n : ℝ)) / 4 * mlRatio n +
          ((seqA n : ℝ) - 1) / 4) +
        (-((seqA (n + 1) : ℝ) + seqA n - 2) / 4 * mlRatio n +
          ((seqA (n + 1) : ℝ) - seqA n) / 4)) - (n : ℝ) * mlRatio n) *
        ((seqA (n + 1) : ℝ) + seqA n + 2) = 0 := by
      have h4 : 4 * (((2 * (-((seqA (n + 1) : ℝ) - 2 * seqA n + 1 - 2 * (n : ℝ)) / 4 * mlRatio n +
            ((seqA n : ℝ) - 1) / 4) +
          (-((seqA (n + 1) : ℝ) + seqA n - 2) / 4 * mlRatio n +
            ((seqA (n + 1) : ℝ) - seqA n) / 4)) - (n : ℝ) * mlRatio n) *
          ((seqA (n + 1) : ℝ) + seqA n + 2)) = 0 := by
        linear_combination hsq - 3 * ((seqA (n + 1) : ℝ) - seqA n) * hm
      linarith
    push_cast; exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hden)
  have hpoly_part : 2 * ((n : ℝ) * ((n : ℝ) - 1) / 4 -
        (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / (12 * (n : ℝ))) +
      (n : ℝ) / 2 - (n : ℝ) ^ 2 / (2 * (n : ℝ)) = ((n : ℝ) ^ 2 - 1) / 6 := by
    field_simp [hnR]; ring
  linarith

/-- **Corollary `\label{Mobius ladder: Kirchhoff index}` (repaired LHS `Kf(M_n)`)**: for all
`1 ≤ n`, `Kf(M_n) = n^2 * (a_{n+1} - a_n) / (a_{n+1} + a_n + 2) + (1 / 6) * n * (n^2 - 1)`. -/
theorem mobiusLadder_kirchhoffIndex {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderNet n).kirchhoffIndex =
      (n : ℝ) ^ 2 * mlRatio n + (1 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  rw [ResistorNetwork.kirchhoffIndex_def]
  simp_rw [mobiusLadder_effectiveResistance_sum_row hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Simple-graph form of `mobiusLadder_kirchhoffIndex` for `2 ≤ n`. -/
theorem mobiusLadderSimple_kirchhoffIndex {n : ℕ} (hn : 2 ≤ n) :
    (mobiusLadderSimpleGraph n).kirchhoffIndex =
      (n : ℝ) ^ 2 * mlRatio n + (1 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  rw [← mobiusLadderKirchhoff_eq_simple hn]
  exact mobiusLadder_kirchhoffIndex (by omega)

/-- **Corollary `\label{Mobius ladder: mpinv of laplacian matrix}`**: for all `1 ≤ n`,
`(mobiusLadderQ n * (mobiusLadderQ n)ᵀ).pinv = mobiusLadderLPlus n`. -/
theorem mobiusLadder_laplacian_pinv_eq {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).pinv = mobiusLadderLPlus n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : (mobiusLadderNet n).laplacianMatrix = mobiusLadderQ n * (mobiusLadderQ n)ᵀ := by
    rw [mobiusLadderNet_def, mobiusLadderQ_def, toResistorNetwork_laplacianMatrix]
  have hP_herm : (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).pinv =
      (mobiusLadderNet n).laplacianMatrix.hermitianPseudoInverse := by
    rw [hL, mobiusLadderQ_def]
    exact (isHermitian_directedIncidenceMatrix_mul_transpose
      mlTgt mlSrc).pinv_eq_hermitianPseudoInverse
  set P := (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).pinv
  set M := mobiusLadderLPlus n
  have hP_row : ∀ u : MobiusVertex n, ∑ v : MobiusVertex n, P u v = 0 := fun u ↦ by
    have h0 := congrFun (congrFun
      (mobiusLadderNet n).hermitianPseudoInverse_laplacianMatrix_mul_allOnes u) u
    simpa [P, hP_herm, Matrix.mul_apply, allOnesMatrix_apply] using h0
  have hM_eq : ∀ u v : MobiusVertex n,
      M u v = -(1 / 2 : ℝ) * (mobiusLadderNet n).effectiveResistance u v +
        (mlRatio n / 4 + ((n : ℝ) - (n : ℝ)⁻¹) / 24) := fun u v ↦ by
    rw [mobiusLadder_effectiveResistance_pair hn u v]
    dsimp only [M]; rw [mobiusLadderLPlus_apply]; dsimp only [mlRes]; push_cast; ring
  have hM_row : ∀ u : MobiusVertex n, ∑ v : MobiusVertex n, M u v = 0 := fun u ↦ by
    simp_rw [hM_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      mobiusLadder_effectiveResistance_sum_row hn u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hnR]; ring
  have hR_P : ∀ u v : MobiusVertex n,
      (mobiusLadderNet n).effectiveResistance u v = P u u + P v v - 2 * P u v := by
    intro u v
    dsimp only [P]
    rw [mobiusLadderNet_def, mobiusLadderQ_def]
    exact orientedResistance_eq_pinv_laplacian
      ((mobiusLadderMultigraph_def n) ▸ mobiusLadderMultigraph_connected hn) u v
  have hR_M : ∀ u v : MobiusVertex n,
      (mobiusLadderNet n).effectiveResistance u v = M u u + M v v - 2 * M u v := fun u v ↦ by
    rw [hM_eq u u, hM_eq v v, hM_eq u v,
      (mobiusLadderNet n).effectiveResistance_self u,
      (mobiusLadderNet n).effectiveResistance_self v]
    ring
  set D := M - P
  have hD_row : ∀ u : MobiusVertex n, ∑ v : MobiusVertex n, D u v = 0 := fun u ↦ by
    simp only [D, Matrix.sub_apply, Finset.sum_sub_distrib, hM_row u, hP_row u, sub_zero]
  have hD_diff : ∀ u v : MobiusVertex n, D u u + D v v - 2 * D u v = 0 := fun u v ↦ by
    simp only [D, Matrix.sub_apply]; linarith [hR_M u v, hR_P u v]
  have hD_sum_diag : ∀ u : MobiusVertex n,
      (2 * (n : ℝ)) * D u u + ∑ v : MobiusVertex n, D v v = 0 := fun u ↦ by
    have hsum := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hD_diff u v
    simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      hD_row u, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hsum
    exact hsum
  have hD_tr : ∑ v : MobiusVertex n, D v v = 0 := by
    have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ hD_sum_diag u
    simp only [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat] at hsum
    nlinarith [show (0 : ℝ) < 2 * (n : ℝ) by positivity]
  have hD_diag : ∀ u : MobiusVertex n, D u u = 0 := fun u ↦ by
    have hu := hD_sum_diag u; rw [hD_tr, add_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by positivity)
  symm; ext u v; rw [← sub_eq_zero]
  change D u v = 0
  linarith [hD_diff u v, hD_diag u, hD_diag v]

/-- Entrywise formula for `(L(M_n))⁺` (`main.tex:784`) for `1 ≤ n`, all `i : Fin (2 * n)`, and
`0 ≤ t < n`. -/
theorem mobiusLadder_laplacian_pinv_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n))
    {t : ℕ} (ht : t < n) :
    (mobiusLadderQ n * (mobiusLadderQ n)ᵀ).pinv i (i + ⟨t, by omega⟩) =
      ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 8 * mlRatio n -
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 8 - (t : ℝ) / 4 +
        (t : ℝ) ^ 2 / (4 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [mobiusLadder_laplacian_pinv_eq hn, mobiusLadderLPlus_apply, add_sub_cancel_left]
  have hmin : min (⟨t, by omega⟩ : Fin (2 * n)).val
      (2 * n - (⟨t, by omega⟩ : Fin (2 * n)).val) = t := min_eq_left (by dsimp; omega)
  rw [hmin]

/-- Simple-graph form of `mobiusLadder_laplacian_pinv_eq` for `2 ≤ n`. -/
theorem mobiusLadderSimple_laplacian_pinv_eq {n : ℕ} (hn : 2 ≤ n) :
    ((mobiusLadderSimpleGraph n).lapMatrix ℝ).pinv = mobiusLadderLPlus n := by
  rw [← mobiusLadderQ_mul_transpose_eq_lapMatrix hn]
  exact mobiusLadder_laplacian_pinv_eq (by omega)

end Papers.arxiv_2306_10497
