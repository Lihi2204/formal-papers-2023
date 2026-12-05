module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-One Updates for Unit Lower- and Upper-Triangular Factorizations

Formalization of the Gill–Golub–Murray–Saunders (1974) Algorithm C1 rank-one `LDLᵀ` update and its
index-reversed upper-triangular `TGTᵀ` counterpart used in Sections 2.1, 2.6, and 3 of Brust and
Gill (`arXiv:2312.06884v1`). All results are proved under standard Lean axioms.

## Main declarations

* `ldltRankOneC1Vec`, `ldltRankOneC1PartialSum`, `ldltRankOneC1Alpha`, `ldltRankOneC1Diag`,
  `ldltRankOneC1Beta`, `ldltRankOneC1Factor`, `ldltRankOneC1Lower`, `ldltRankOneUpdateC1`,
  `one_add_mul_sum_sq_div_pos_of_nonneg`, `ldltRankOneC1PartialSum_pos`,
  `isUnitLowerTriangular_ldltRankOneC1Factor`, `isUnitLowerTriangular_ldltRankOneC1Lower`,
  `ldltRankOneC1Diag_pos`, `prod_ldltRankOneC1Diag`, `ldltRankOneC1_factorization`,
  `ldltRankOneUpdateC1_spec`, `ldltRankOneUpdateC1_fin_two_example`:
  Algorithm C1 rank-one `LDLᵀ` update preserving unit lower triangularity, positive pivots, the
  exact rank-one factorization identity, and determinant scaling, with a `2 × 2` worked example.
* `tgtRankOneUpdate`, `tgtRankOneUpdate_spec`, `one_add_mul_sum_sq_div_pos_of_posDef`:
  index-reversed upper unitriangular (`Matrix.IsUpperUnitriangular`) `TGTᵀ` rank-one updates and the
  Sherman–Morrison–Woodbury denominator positivity criterion for positive-definite updates.

## Source correspondence

Corresponds to `arXiv:2312.06884v1` (`article.tex`):

* Section 2.1 (`\label{sec:updates}`, line 216, citing Algorithm C1 of Gill, Golub, Murray &
  Saunders 1974): `ldltRankOneUpdateC1`, `ldltRankOneUpdateC1_spec`,
  `ldltRankOneUpdateC1_fin_two_example`.
* Section 2.6 (`\label{eq:bfgsup1}`–`\label{eq:bfgsup2}`) and Section 3 (Algorithm 4, line 488):
  `tgtRankOneUpdate`, `tgtRankOneUpdate_spec`, `one_add_mul_sum_sq_div_pos_of_posDef`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06884

open scoped Matrix

/-! ### 1. Gill–Golub–Murray–Saunders (1974) Algorithm C1 rank-one `LDLᵀ` update -/

section AlgorithmC1

variable {n : ℕ}

private lemma filter_lt_succ_eq_insert (m : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (m.succ : ℕ)) =
      insert m (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (m.castSucc : ℕ))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

private lemma not_mem_filter_lt_self (m : Fin n) :
    m ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (m.castSucc : ℕ)) := by simp

private lemma sum_filter_lt_sub_succ (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ)),
      (f j.castSucc - f j.succ) = f 0 - f k := by
  induction k using Fin.induction with
  | zero =>
    rw [show Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ((0 : Fin (n + 1)) : ℕ)) = ∅ by
      ext j; simp, Finset.sum_empty, sub_self]
  | succ m ih =>
    rw [filter_lt_succ_eq_insert, Finset.sum_insert (not_mem_filter_lt_self m), ih]; ring

private lemma prod_filter_lt_div_succ {g : Fin (n + 1) → ℝ} (hg : ∀ k, g k ≠ 0) (k : Fin (n + 1)) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ)),
      (g j.succ / g j.castSucc) = g k / g 0 := by
  induction k using Fin.induction with
  | zero =>
    rw [show Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < ((0 : Fin (n + 1)) : ℕ)) = ∅ by
      ext j; simp, Finset.prod_empty, div_self (hg 0)]
  | succ m ih =>
    rw [filter_lt_succ_eq_insert, Finset.prod_insert (not_mem_filter_lt_self m), ih,
      div_mul_div_cancel₀ (hg m.castSucc)]

/-- Solution vector `p = L⁻¹ a` for the Gill–Golub–Murray–Saunders Algorithm C1 rank-one update. -/
noncomputable def ldltRankOneC1Vec (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : Fin n → ℝ :=
  L⁻¹ *ᵥ a

/-- Definitional formula for `ldltRankOneC1Vec`. -/
theorem ldltRankOneC1Vec_def (L : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    ldltRankOneC1Vec L a = L⁻¹ *ᵥ a := by rfl

/-- Partial-sum denominator sequence `s_k = 1 + α ∑_{j < k} p_j² / d_j` for Algorithm C1. -/
noncomputable def ldltRankOneC1PartialSum (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (k : Fin (n + 1)) : ℝ :=
  1 + α * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ)),
    ldltRankOneC1Vec L a j ^ 2 / d j

/-- Definitional formula for `ldltRankOneC1PartialSum`. -/
theorem ldltRankOneC1PartialSum_def (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (k : Fin (n + 1)) :
    ldltRankOneC1PartialSum L d a α k =
      1 + α * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ)),
        ldltRankOneC1Vec L a j ^ 2 / d j := by rfl

@[simp, grind =] theorem ldltRankOneC1PartialSum_zero (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : ldltRankOneC1PartialSum L d a α 0 = 1 := by
  simp [ldltRankOneC1PartialSum]

@[simp, grind =] theorem ldltRankOneC1PartialSum_last (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) :
    ldltRankOneC1PartialSum L d a α (Fin.last n) =
      1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j := by
  simp [ldltRankOneC1PartialSum, ldltRankOneC1Vec]

/-- One-step recurrence `s_{j+1} = s_j + α p_j² / d_j` for `ldltRankOneC1PartialSum`. -/
theorem ldltRankOneC1PartialSum_succ (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (j : Fin n) :
    ldltRankOneC1PartialSum L d a α j.succ =
      ldltRankOneC1PartialSum L d a α j.castSucc + α * (ldltRankOneC1Vec L a j ^ 2 / d j) := by
  simp only [ldltRankOneC1PartialSum, filter_lt_succ_eq_insert,
    Finset.sum_insert (not_mem_filter_lt_self j)]
  ring

/-- Scaled weight sequence `t_k = α / s_k` for Algorithm C1. -/
noncomputable def ldltRankOneC1Alpha (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (k : Fin (n + 1)) : ℝ :=
  α / ldltRankOneC1PartialSum L d a α k

/-- Definitional formula for `ldltRankOneC1Alpha`. -/
theorem ldltRankOneC1Alpha_def (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (k : Fin (n + 1)) :
    ldltRankOneC1Alpha L d a α k = α / ldltRankOneC1PartialSum L d a α k := by rfl

@[simp, grind =] theorem ldltRankOneC1Alpha_zero (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : ldltRankOneC1Alpha L d a α 0 = α := by simp [ldltRankOneC1Alpha]

/-- Updated diagonal pivot vector `d̃_j = d_j s_{j+1} / s_j` for Algorithm C1. -/
noncomputable def ldltRankOneC1Diag (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (j : Fin n) : ℝ :=
  d j * ldltRankOneC1PartialSum L d a α j.succ / ldltRankOneC1PartialSum L d a α j.castSucc

/-- Definitional formula for `ldltRankOneC1Diag`. -/
theorem ldltRankOneC1Diag_def (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (j : Fin n) :
    ldltRankOneC1Diag L d a α j =
      d j * ldltRankOneC1PartialSum L d a α j.succ /
        ldltRankOneC1PartialSum L d a α j.castSucc := by rfl

/-- Multiplier vector `β_j = t_j p_j / d̃_j` for Algorithm C1. -/
noncomputable def ldltRankOneC1Beta (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (j : Fin n) : ℝ :=
  ldltRankOneC1Alpha L d a α j.castSucc * ldltRankOneC1Vec L a j / ldltRankOneC1Diag L d a α j

/-- Definitional formula for `ldltRankOneC1Beta`. -/
theorem ldltRankOneC1Beta_def (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (j : Fin n) :
    ldltRankOneC1Beta L d a α j =
      ldltRankOneC1Alpha L d a α j.castSucc * ldltRankOneC1Vec L a j /
        ldltRankOneC1Diag L d a α j := by rfl

/-- Unit-lower-triangular right factor `L̂` of Algorithm C1 with subdiagonal entries `p_i β_j`. -/
noncomputable def ldltRankOneC1Factor (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if j < i then ldltRankOneC1Vec L a i * ldltRankOneC1Beta L d a α j else 0

/-- Definitional formula for `ldltRankOneC1Factor`. -/
theorem ldltRankOneC1Factor_def (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    ldltRankOneC1Factor L d a α = Matrix.of fun i j ↦
      if i = j then 1
      else if j < i then ldltRankOneC1Vec L a i * ldltRankOneC1Beta L d a α j
      else 0 := by rfl

@[simp, grind =] theorem ldltRankOneC1Factor_apply_diag (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) (i : Fin n) : ldltRankOneC1Factor L d a α i i = 1 := by
  simp [ldltRankOneC1Factor]

@[simp, grind =] theorem ldltRankOneC1Factor_apply_of_lt (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) {i j : Fin n} (hji : j < i) :
    ldltRankOneC1Factor L d a α i j = ldltRankOneC1Vec L a i * ldltRankOneC1Beta L d a α j := by
  simp [ldltRankOneC1Factor, hji.ne', hji]

@[simp, grind =] theorem ldltRankOneC1Factor_apply_of_gt (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) {i j : Fin n} (hij : i < j) :
    ldltRankOneC1Factor L d a α i j = 0 := by
  simp [ldltRankOneC1Factor, hij.ne, not_lt.mpr hij.le]

/-- Updated lower-triangular factor `L̃ = L * L̂` produced by Algorithm C1. -/
noncomputable def ldltRankOneC1Lower (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  L * ldltRankOneC1Factor L d a α

/-- Definitional formula for `ldltRankOneC1Lower`. -/
theorem ldltRankOneC1Lower_def (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    ldltRankOneC1Lower L d a α = L * ldltRankOneC1Factor L d a α := by rfl

/-- Gill–Golub–Murray–Saunders (1974) Algorithm C1 rank-one `LDLᵀ` update returning `(L̃, d̃)`. -/
noncomputable def ldltRankOneUpdateC1 (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  (ldltRankOneC1Lower L d a α, ldltRankOneC1Diag L d a α)

/-- Definitional formula for `ldltRankOneUpdateC1`. -/
theorem ldltRankOneUpdateC1_def (L : Matrix (Fin n) (Fin n) ℝ) (d a : Fin n → ℝ) (α : ℝ) :
    ldltRankOneUpdateC1 L d a α =
      (ldltRankOneC1Lower L d a α, ldltRankOneC1Diag L d a α) := by rfl

@[simp, grind =] theorem ldltRankOneUpdateC1_fst (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) :
    (ldltRankOneUpdateC1 L d a α).1 = ldltRankOneC1Lower L d a α := by rfl

@[simp, grind =] theorem ldltRankOneUpdateC1_snd (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) :
    (ldltRankOneUpdateC1 L d a α).2 = ldltRankOneC1Diag L d a α := by rfl

/-- Whenever `d > 0` and `α ≥ 0`, the Algorithm C1 determinant scaling factor
`1 + α ∑ p_j² / d_j` is automatically strictly positive. -/
theorem one_add_mul_sum_sq_div_pos_of_nonneg (L : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j := by
  have hsum : 0 ≤ ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hd j).le
  linarith [mul_nonneg hα hsum]

/-- All partial sums `s_k` are strictly positive whenever `d > 0` and `0 < 1 + α ∑ p_j² / d_j`. -/
theorem ldltRankOneC1PartialSum_pos {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) (k : Fin (n + 1)) :
    0 < ldltRankOneC1PartialSum L d a α k := by
  rw [ldltRankOneC1PartialSum_def]
  rw [← ldltRankOneC1Vec_def] at hs
  set S_k := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ)),
    ldltRankOneC1Vec L a j ^ 2 / d j
  set S_all := ∑ j : Fin n, ldltRankOneC1Vec L a j ^ 2 / d j
  have hnonneg : ∀ j : Fin n, 0 ≤ ldltRankOneC1Vec L a j ^ 2 / d j :=
    fun j ↦ div_nonneg (sq_nonneg _) (hd j).le
  by_cases hα : 0 ≤ α
  · linarith [mul_nonneg hα (Finset.sum_nonneg fun j _ ↦ hnonneg j : 0 ≤ S_k)]
  · linarith [mul_le_mul_of_nonpos_left (Finset.sum_le_univ_sum_of_nonneg hnonneg : S_k ≤ S_all)
      (lt_of_not_ge hα).le]

/-- The right factor `L̂` of Algorithm C1 is always unit lower triangular. -/
theorem isUnitLowerTriangular_ldltRankOneC1Factor (L : Matrix (Fin n) (Fin n) ℝ)
    (d a : Fin n → ℝ) (α : ℝ) : (ldltRankOneC1Factor L d a α).IsUnitLowerTriangular := by
  exact ⟨fun _ _ hij ↦ ldltRankOneC1Factor_apply_of_gt L d a α hij,
    fun i ↦ ldltRankOneC1Factor_apply_diag L d a α i⟩

/-- When `L` is unit lower triangular, the updated factor `L̃ = L * L̂` is unit lower triangular. -/
theorem isUnitLowerTriangular_ldltRankOneC1Lower {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsUnitLowerTriangular) (d a : Fin n → ℝ) (α : ℝ) :
    (ldltRankOneC1Lower L d a α).IsUnitLowerTriangular := by
  exact hL.mul (isUnitLowerTriangular_ldltRankOneC1Factor L d a α)

/-- Every updated diagonal pivot `d̃_j` is strictly positive whenever `d > 0` and
`0 < 1 + α ∑ p_j² / d_j`. -/
theorem ldltRankOneC1Diag_pos {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) (j : Fin n) :
    0 < ldltRankOneC1Diag L d a α j := by
  rw [ldltRankOneC1Diag_def]
  exact div_pos (mul_pos (hd j) (ldltRankOneC1PartialSum_pos hd a hs j.succ))
    (ldltRankOneC1PartialSum_pos hd a hs j.castSucc)

/-- Exact determinant scaling identity: `∏ j, d̃_j = (1 + α ∑ p_j² / d_j) * ∏ j, d_j`. -/
theorem prod_ldltRankOneC1Diag {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) :
    ∏ j : Fin n, ldltRankOneC1Diag L d a α j =
      (1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) * ∏ j : Fin n, d j := by
  have hne : ∀ k : Fin (n + 1), ldltRankOneC1PartialSum L d a α k ≠ 0 :=
    fun k ↦ (ldltRankOneC1PartialSum_pos hd a hs k).ne'
  have hsplit : ∏ j : Fin n, ldltRankOneC1Diag L d a α j =
      (∏ j : Fin n, d j) * ∏ j : Fin n,
        (ldltRankOneC1PartialSum L d a α j.succ / ldltRankOneC1PartialSum L d a α j.castSucc) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [ldltRankOneC1Diag_def, mul_div_assoc]
  have htele := prod_filter_lt_div_succ hne (Fin.last n)
  rw [show Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (Fin.last n : ℕ)) = Finset.univ by
    ext j; simp, ldltRankOneC1PartialSum_last, ldltRankOneC1PartialSum_zero, div_one] at htele
  rw [hsplit, htele, mul_comm]

private lemma c1_beta_sq_mul_diag {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) (j : Fin n) :
    ldltRankOneC1Beta L d a α j ^ 2 * ldltRankOneC1Diag L d a α j =
      ldltRankOneC1Alpha L d a α j.castSucc - ldltRankOneC1Alpha L d a α j.succ := by
  have hs0 : ldltRankOneC1PartialSum L d a α j.castSucc ≠ 0 :=
    (ldltRankOneC1PartialSum_pos hd a hs j.castSucc).ne'
  have hs1 : ldltRankOneC1PartialSum L d a α j.succ ≠ 0 :=
    (ldltRankOneC1PartialSum_pos hd a hs j.succ).ne'
  have hd0 : d j ≠ 0 := (hd j).ne'
  have hstep : d j * (ldltRankOneC1PartialSum L d a α j.succ -
      ldltRankOneC1PartialSum L d a α j.castSucc) = α * ldltRankOneC1Vec L a j ^ 2 := by
    have h := ldltRankOneC1PartialSum_succ L d a α j
    have hsub : ldltRankOneC1PartialSum L d a α j.succ -
        ldltRankOneC1PartialSum L d a α j.castSucc = α * (ldltRankOneC1Vec L a j ^ 2 / d j) := by
      linarith
    rw [hsub]; field_simp [hd0]
  simp only [ldltRankOneC1Beta_def, ldltRankOneC1Diag_def, ldltRankOneC1Alpha_def]
  field_simp [hs0, hs1, hd0]
  linear_combination -α * hstep

private lemma c1_factor_mul_diag_mul_transpose_of_le {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) {i k : Fin n} (hki : k ≤ i) :
    (ldltRankOneC1Factor L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
        (ldltRankOneC1Factor L d a α)ᵀ) i k =
      (Matrix.diagonal d + α • Matrix.vecMulVec (ldltRankOneC1Vec L a) (ldltRankOneC1Vec L a))
        i k := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ))]
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < (k.castSucc : ℕ)),
      ldltRankOneC1Factor L d a α i j * ldltRankOneC1Diag L d a α j *
        ldltRankOneC1Factor L d a α k j =
      ldltRankOneC1Factor L d a α i k * ldltRankOneC1Diag L d a α k := by
    rw [Finset.sum_eq_single k, ldltRankOneC1Factor_apply_diag, mul_one]
    · intro j hj hjk
      have hkj : k < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hjk.symm
      rw [ldltRankOneC1Factor_apply_of_gt L d a α hkj, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp⟩))
  have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ)),
      ldltRankOneC1Factor L d a α i j * ldltRankOneC1Diag L d a α j *
        ldltRankOneC1Factor L d a α k j =
      ldltRankOneC1Vec L a i * ldltRankOneC1Vec L a k *
        (α - ldltRankOneC1Alpha L d a α k.castSucc) := by
    calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ)),
            ldltRankOneC1Vec L a i * ldltRankOneC1Vec L a k *
              (ldltRankOneC1Alpha L d a α j.castSucc - ldltRankOneC1Alpha L d a α j.succ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := (Finset.mem_filter.mp hj).2
          rw [ldltRankOneC1Factor_apply_of_lt L d a α (lt_of_lt_of_le hjk hki),
            ldltRankOneC1Factor_apply_of_lt L d a α hjk, ← c1_beta_sq_mul_diag hd a hs j]
          ring
      _ = _ := by
          rw [← Finset.mul_sum, sum_filter_lt_sub_succ (ldltRankOneC1Alpha L d a α) k.castSucc,
            ldltRankOneC1Alpha_zero]
  rw [htail, hhead]
  rcases eq_or_lt_of_le hki with rfl | hlt
  · rw [ldltRankOneC1Factor_apply_diag, one_mul]
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hs0 : ldltRankOneC1PartialSum L d a α k.castSucc ≠ 0 :=
      (ldltRankOneC1PartialSum_pos hd a hs k.castSucc).ne'
    have hd0 : d k ≠ 0 := (hd k).ne'
    have hd'_eq : ldltRankOneC1Diag L d a α k =
        d k + ldltRankOneC1Vec L a k * ldltRankOneC1Vec L a k *
          ldltRankOneC1Alpha L d a α k.castSucc := by
      simp only [ldltRankOneC1Diag_def, ldltRankOneC1Alpha_def, ldltRankOneC1PartialSum_succ]
      field_simp [hs0, hd0]
    rw [hd'_eq]; ring
  · rw [ldltRankOneC1Factor_apply_of_lt L d a α hlt]
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne d hlt.ne', zero_add, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hβd : ldltRankOneC1Beta L d a α k * ldltRankOneC1Diag L d a α k =
        ldltRankOneC1Alpha L d a α k.castSucc * ldltRankOneC1Vec L a k := by
      rw [ldltRankOneC1Beta_def]; exact div_mul_cancel₀ _ (ldltRankOneC1Diag_pos hd a hs k).ne'
    linear_combination ldltRankOneC1Vec L a i * hβd

private lemma c1_factor_mul_diag_mul_transpose {L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) :
    ldltRankOneC1Factor L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
        (ldltRankOneC1Factor L d a α)ᵀ =
      Matrix.diagonal d + α • Matrix.vecMulVec (ldltRankOneC1Vec L a) (ldltRankOneC1Vec L a) := by
  ext i k
  rcases le_total k i with hki | hik
  · exact c1_factor_mul_diag_mul_transpose_of_le hd a hs hki
  · have hsymL : (ldltRankOneC1Factor L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
        (ldltRankOneC1Factor L d a α)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hsymR : (Matrix.diagonal d +
        α • Matrix.vecMulVec (ldltRankOneC1Vec L a) (ldltRankOneC1Vec L a)).IsSymm := by
      ext r s
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs; ring
      · simp [hrs, Ne.symm hrs, mul_comm]
    rw [← hsymL.apply i k, ← hsymR.apply i k]
    exact c1_factor_mul_diag_mul_transpose_of_le hd a hs hik

/-- Exact factorization identity for Gill–Golub–Murray–Saunders (1974) Algorithm C1:
`L̃ diag(d̃) L̃ᵀ = L diag(d) Lᵀ + α a aᵀ`. -/
theorem ldltRankOneC1_factorization {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsUnitLowerTriangular) {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) :
    ldltRankOneC1Lower L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
        (ldltRankOneC1Lower L d a α)ᵀ =
      L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a := by
  have hLp : L *ᵥ ldltRankOneC1Vec L a = a := by
    rw [ldltRankOneC1Vec_def, Matrix.mulVec_mulVec, hL.mul_inv, Matrix.one_mulVec]
  have hvec : L * Matrix.vecMulVec (ldltRankOneC1Vec L a) (ldltRankOneC1Vec L a) * Lᵀ =
      Matrix.vecMulVec a a := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    calc ∑ r : Fin n,
            (∑ s : Fin n, L i s * (ldltRankOneC1Vec L a s * ldltRankOneC1Vec L a r)) * L k r
        = (L *ᵥ ldltRankOneC1Vec L a) i * (L *ᵥ ldltRankOneC1Vec L a) k := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = a i * a k := by rw [hLp]
  calc ldltRankOneC1Lower L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
          (ldltRankOneC1Lower L d a α)ᵀ
      = L * (ldltRankOneC1Factor L d a α * Matrix.diagonal (ldltRankOneC1Diag L d a α) *
          (ldltRankOneC1Factor L d a α)ᵀ) * Lᵀ := by
        rw [ldltRankOneC1Lower_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = L * Matrix.diagonal d * Lᵀ +
          α • (L * Matrix.vecMulVec (ldltRankOneC1Vec L a) (ldltRankOneC1Vec L a) * Lᵀ) := by
        rw [c1_factor_mul_diag_mul_transpose hd a hs, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul]
    _ = L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a := by rw [hvec]

/-- Complete specification of the Gill–Golub–Murray–Saunders (1974) Algorithm C1 rank-one `LDLᵀ`
update: unit lower triangularity, strict positivity of updated pivots, exact factorization
identity, and exact determinant scaling identity. -/
theorem ldltRankOneUpdateC1_spec {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsUnitLowerTriangular) {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) :
    let res := ldltRankOneUpdateC1 L d a α
    res.1.IsUnitLowerTriangular ∧
      (∀ j, 0 < res.2 j) ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ =
        L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a ∧
      ∏ j : Fin n, res.2 j =
        (1 + α * ∑ j : Fin n, (L⁻¹ *ᵥ a) j ^ 2 / d j) * ∏ j : Fin n, d j := by
  exact ⟨isUnitLowerTriangular_ldltRankOneC1Lower hL d a α, ldltRankOneC1Diag_pos hd a hs,
    ldltRankOneC1_factorization hL hd a hs, prod_ldltRankOneC1Diag hd a hs⟩

/-- Concrete `2 × 2` worked example for Algorithm C1 on `L = Matrix.of ![![1, 0], ![2, 1]]`,
`d = ![1, 2]`, `α = 3`, `a = ![1, 1]`, verifying all hypotheses, exact updated factors
`L̃ = Matrix.of ![![1, 0], ![5 / 4, 1]]` and `d̃ = ![4, 11 / 4]`, and the full Algorithm C1
specification. -/
theorem ldltRankOneUpdateC1_fin_two_example :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
    let d : Fin 2 → ℝ := ![1, 2]
    let a : Fin 2 → ℝ := ![1, 1]
    let α : ℝ := 3
    let res := ldltRankOneUpdateC1 L d a α
    L.IsUnitLowerTriangular ∧
      (∀ j, 0 < d j) ∧
      0 < 1 + α * ∑ j : Fin 2, (L⁻¹ *ᵥ a) j ^ 2 / d j ∧
      res.1 = Matrix.of ![![1, 0], ![5 / 4, 1]] ∧
      res.2 = ![4, 11 / 4] ∧
      res.1.IsUnitLowerTriangular ∧
      (∀ j, 0 < res.2 j) ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ =
        L * Matrix.diagonal d * Lᵀ + α • Matrix.vecMulVec a a ∧
      ∏ j : Fin 2, res.2 j =
        (1 + α * ∑ j : Fin 2, (L⁻¹ *ᵥ a) j ^ 2 / d j) * ∏ j : Fin 2, d j := by
  intro L d a α res
  have hL : L.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [L]⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp [L]
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hd : ∀ j, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hs : 0 < 1 + α * ∑ j : Fin 2, (L⁻¹ *ᵥ a) j ^ 2 / d j :=
    one_add_mul_sum_sq_div_pos_of_nonneg L hd a (by norm_num [α])
  have hspec := ldltRankOneUpdateC1_spec hL hd a hs
  have hp : ldltRankOneC1Vec L a = ![1, -1] := by
    have hmul : L *ᵥ (![1, -1] : Fin 2 → ℝ) = a := by
      ext i; fin_cases i <;> simp [L, a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [ldltRankOneC1Vec_def, ← hmul, Matrix.mulVec_mulVec, hL.inv_mul, Matrix.one_mulVec]
  have hs0 : ldltRankOneC1PartialSum L d a α 0 = 1 := ldltRankOneC1PartialSum_zero L d a α
  have hs1 : ldltRankOneC1PartialSum L d a α 1 = 4 := by
    change ldltRankOneC1PartialSum L d a α (0 : Fin 2).succ = 4
    rw [ldltRankOneC1PartialSum_succ, show (0 : Fin 2).castSucc = 0 from rfl, hs0, hp]
    norm_num [d, α]
  have hs2 : ldltRankOneC1PartialSum L d a α 2 = 11 / 2 := by
    change ldltRankOneC1PartialSum L d a α (1 : Fin 2).succ = 11 / 2
    rw [ldltRankOneC1PartialSum_succ, show (1 : Fin 2).castSucc = 1 from rfl, hs1, hp]
    norm_num [d, α]
  have hd_eq : res.2 = ![4, 11 / 4] := by
    ext j; fin_cases j <;> simp only [res, ldltRankOneUpdateC1_snd, ldltRankOneC1Diag_def]
    · change d 0 * ldltRankOneC1PartialSum L d a α 1 / ldltRankOneC1PartialSum L d a α 0 = 4
      rw [hs0, hs1]; norm_num [d]
    · change d 1 * ldltRankOneC1PartialSum L d a α 2 / ldltRankOneC1PartialSum L d a α 1 = 11 / 4
      rw [hs1, hs2]; norm_num [d]
  have hβ0 : ldltRankOneC1Beta L d a α 0 = 3 / 4 := by
    rw [ldltRankOneC1Beta_def, ldltRankOneC1Alpha_def]
    change α / ldltRankOneC1PartialSum L d a α 0 * ldltRankOneC1Vec L a 0 / res.2 0 = 3 / 4
    rw [hs0, hp, hd_eq]; norm_num [α]
  have hF00 : ldltRankOneC1Factor L d a α 0 0 = 1 := ldltRankOneC1Factor_apply_diag L d a α 0
  have hF01 : ldltRankOneC1Factor L d a α 0 1 = 0 :=
    ldltRankOneC1Factor_apply_of_gt L d a α (by decide)
  have hF10 : ldltRankOneC1Factor L d a α 1 0 = -3 / 4 := by
    rw [ldltRankOneC1Factor_apply_of_lt L d a α (by decide), hp, hβ0]; norm_num
  have hF11 : ldltRankOneC1Factor L d a α 1 1 = 1 := ldltRankOneC1Factor_apply_diag L d a α 1
  have hL_eq : res.1 = Matrix.of ![![1, 0], ![5 / 4, 1]] := by
    ext i j; fin_cases i <;> fin_cases j
    · change (L * ldltRankOneC1Factor L d a α) 0 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, hF00, hF10]; norm_num [L]
    · change (L * ldltRankOneC1Factor L d a α) 0 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hF01, hF11]; norm_num [L]
    · change (L * ldltRankOneC1Factor L d a α) 1 0 = 5 / 4
      rw [Matrix.mul_apply, Fin.sum_univ_two, hF00, hF10]; norm_num [L]
    · change (L * ldltRankOneC1Factor L d a α) 1 1 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, hF01, hF11]; norm_num [L]
  exact ⟨hL, hd, hs, hL_eq, hd_eq, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

end AlgorithmC1

/-! ### 2. Upper unitriangular matrices and `TGTᵀ` rank-one updates -/

section UpperTriangularTGT

variable {n : ℕ}

private lemma isUnit_of_isUpperUnitriangular {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) : IsUnit T :=
  (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det

private lemma mul_inv_of_isUpperUnitriangular {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv T hT.isUnit_det

private lemma inv_mul_of_isUpperUnitriangular {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) : T⁻¹ * T = 1 :=
  Matrix.nonsing_inv_mul T hT.isUnit_det

private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma rev_lt_rev_iff (i j : Fin n) : Fin.rev j < Fin.rev i ↔ i < j := by
  simp only [Fin.lt_def, Fin.val_rev]; omega

private lemma submatrix_rev_isUnitLowerTriangular {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) : (T.submatrix Fin.rev Fin.rev).IsUnitLowerTriangular :=
  ⟨fun i j hij ↦ hT.isUpperTriangular ((rev_lt_rev_iff i j).mpr hij),
    fun i ↦ hT.apply_diag (Fin.rev i)⟩

private lemma isUpperUnitriangular_of_submatrix_rev_isUnitLowerTriangular
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsUnitLowerTriangular) :
    (L.submatrix Fin.rev Fin.rev).IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun i j hij ↦ hL.1 ((rev_lt_rev_iff j i).mpr hij), fun i ↦ hL.2 (Fin.rev i)⟩

private lemma submatrix_rev_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).submatrix Fin.rev Fin.rev =
      A.submatrix Fin.rev Fin.rev + B.submatrix Fin.rev Fin.rev := by ext i j; simp

private lemma submatrix_rev_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A).submatrix Fin.rev Fin.rev = c • A.submatrix Fin.rev Fin.rev := by ext i j; simp

private lemma submatrix_rev_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).submatrix Fin.rev Fin.rev =
      A.submatrix Fin.rev Fin.rev * B.submatrix Fin.rev Fin.rev := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (finRevEquiv n) fun k ↦ A (Fin.rev i) k * B k (Fin.rev j)).symm

private lemma submatrix_rev_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ).submatrix Fin.rev Fin.rev = (A.submatrix Fin.rev Fin.rev)ᵀ := by ext i j; simp

private lemma submatrix_rev_diagonal (g : Fin n → ℝ) :
    (Matrix.diagonal g).submatrix Fin.rev Fin.rev = Matrix.diagonal (g ∘ Fin.rev) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal, hij]

private lemma submatrix_rev_vecMulVec (a : Fin n → ℝ) :
    (Matrix.vecMulVec a a).submatrix Fin.rev Fin.rev =
      Matrix.vecMulVec (a ∘ Fin.rev) (a ∘ Fin.rev) := by ext i j; simp [Matrix.vecMulVec_apply]

private lemma submatrix_rev_inv (T : Matrix (Fin n) (Fin n) ℝ) :
    (T⁻¹).submatrix Fin.rev Fin.rev = (T.submatrix Fin.rev Fin.rev)⁻¹ := by
  by_cases hU : IsUnit T.det
  · symm; apply Matrix.inv_eq_right_inv
    rw [← submatrix_rev_mul, Matrix.mul_nonsing_inv T hU]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · have hsub_det : (T.submatrix Fin.rev Fin.rev).det = T.det := by
      rw [show T.submatrix Fin.rev Fin.rev = Matrix.reindex (finRevEquiv n) (finRevEquiv n) T by
        ext i j; rfl, Matrix.det_reindex_self]
    have hnot : ¬ IsUnit (T.submatrix Fin.rev Fin.rev).det := by rwa [hsub_det]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hU, Matrix.nonsing_inv_apply_not_isUnit _ hnot]
    ext i j; simp

private lemma submatrix_rev_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A *ᵥ v) ∘ Fin.rev = (A.submatrix Fin.rev Fin.rev) *ᵥ (v ∘ Fin.rev) := by
  ext i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (finRevEquiv n) fun k ↦ A (Fin.rev i) k * v k).symm

/-- Rank-one update of an upper-triangular inverse factorization `T diag(g) Tᵀ + α a aᵀ`,
computed via `Fin.rev` index reversal and Algorithm C1 (`ldltRankOneUpdateC1`). -/
noncomputable def tgtRankOneUpdate (T : Matrix (Fin n) (Fin n) ℝ) (g a : Fin n → ℝ)
    (α : ℝ) : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  let res := ldltRankOneUpdateC1 (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev) (a ∘ Fin.rev) α
  (res.1.submatrix Fin.rev Fin.rev, res.2 ∘ Fin.rev)

/-- Definitional formula for `tgtRankOneUpdate`. -/
theorem tgtRankOneUpdate_def (T : Matrix (Fin n) (Fin n) ℝ) (g a : Fin n → ℝ) (α : ℝ) :
    tgtRankOneUpdate T g a α =
      let res := ldltRankOneUpdateC1 (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev) (a ∘ Fin.rev) α
      (res.1.submatrix Fin.rev Fin.rev, res.2 ∘ Fin.rev) := by rfl

/-- First projection of `tgtRankOneUpdate`. -/
theorem tgtRankOneUpdate_fst (T : Matrix (Fin n) (Fin n) ℝ) (g a : Fin n → ℝ) (α : ℝ) :
    (tgtRankOneUpdate T g a α).1 =
      (ldltRankOneC1Lower (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev) (a ∘ Fin.rev) α).submatrix
        Fin.rev Fin.rev := by rfl

/-- Second projection of `tgtRankOneUpdate`. -/
theorem tgtRankOneUpdate_snd (T : Matrix (Fin n) (Fin n) ℝ) (g a : Fin n → ℝ) (α : ℝ) :
    (tgtRankOneUpdate T g a α).2 =
      ldltRankOneC1Diag (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev) (a ∘ Fin.rev) α ∘ Fin.rev := by
  rfl

/-- Exact specification of `tgtRankOneUpdate`: preserves `Matrix.IsUpperUnitriangular`, positivity
of diagonal entries, and `T' diag(g') T'ᵀ = T diag(g) Tᵀ + α a aᵀ`. -/
theorem tgtRankOneUpdate_spec {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (a : Fin n → ℝ) {α : ℝ}
    (hs : 0 < 1 + α * ∑ j : Fin n, (T⁻¹ *ᵥ a) j ^ 2 / g j) :
    let res := tgtRankOneUpdate T g a α
    res.1.IsUpperUnitriangular ∧
      (∀ j, 0 < res.2 j) ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ =
        T * Matrix.diagonal g * Tᵀ + α • Matrix.vecMulVec a a := by
  have hg' : ∀ j, 0 < (g ∘ Fin.rev) j := fun j ↦ hg (Fin.rev j)
  have hs' : 0 < 1 + α * ∑ j : Fin n,
      ((T.submatrix Fin.rev Fin.rev)⁻¹ *ᵥ (a ∘ Fin.rev)) j ^ 2 / (g ∘ Fin.rev) j := by
    have hfun : (fun j : Fin n ↦
          ((T.submatrix Fin.rev Fin.rev)⁻¹ *ᵥ (a ∘ Fin.rev)) j ^ 2 / (g ∘ Fin.rev) j) =
        fun j : Fin n ↦ (T⁻¹ *ᵥ a) (finRevEquiv n j) ^ 2 / g (finRevEquiv n j) := by
      ext j; rw [← submatrix_rev_inv, ← submatrix_rev_mulVec]; rfl
    rwa [hfun, Equiv.sum_comp (finRevEquiv n) fun j ↦ (T⁻¹ *ᵥ a) j ^ 2 / g j]
  obtain ⟨hL_res, hg_res, hfac, -⟩ :=
    ldltRankOneUpdateC1_spec (submatrix_rev_isUnitLowerTriangular hT) hg' (a ∘ Fin.rev) hs'
  refine ⟨isUpperUnitriangular_of_submatrix_rev_isUnitLowerTriangular hL_res,
    fun j ↦ hg_res (Fin.rev j), ?_⟩
  have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.submatrix Fin.rev Fin.rev) hfac
  have hL_id : (ldltRankOneUpdateC1 (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev)
      (a ∘ Fin.rev) α).1.submatrix Fin.rev Fin.rev = (tgtRankOneUpdate T g a α).1 := rfl
  have hg_id : (ldltRankOneUpdateC1 (T.submatrix Fin.rev Fin.rev) (g ∘ Fin.rev)
      (a ∘ Fin.rev) α).2 ∘ Fin.rev = (tgtRankOneUpdate T g a α).2 := rfl
  rw [submatrix_rev_mul, submatrix_rev_mul, submatrix_rev_transpose, submatrix_rev_diagonal,
    submatrix_rev_add, submatrix_rev_smul, submatrix_rev_mul, submatrix_rev_mul,
    submatrix_rev_transpose, submatrix_rev_diagonal, submatrix_rev_vecMulVec] at hsub
  have hT_id : (T.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = T := by ext i j; simp
  have hg_inv : (g ∘ Fin.rev) ∘ Fin.rev = g := by ext i; simp
  have ha_inv : (a ∘ Fin.rev) ∘ Fin.rev = a := by ext i; simp
  simpa only [hL_id, hg_id, hT_id, hg_inv, ha_inv] using hsub

/-- Automatic Sherman–Morrison–Woodbury positivity criterion: if `T` is upper unitriangular,
`g > 0`, and `T diag(g) Tᵀ + α a aᵀ` is positive definite, then the Algorithm C1 denominator
`1 + α ∑_j (T⁻¹ a)_j² / g_j` is strictly positive. -/
theorem one_add_mul_sum_sq_div_pos_of_posDef {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (a : Fin n → ℝ)
    {α : ℝ} (hpd : (T * Matrix.diagonal g * Tᵀ + α • Matrix.vecMulVec a a).PosDef) :
    0 < 1 + α * ∑ j : Fin n, (T⁻¹ *ᵥ a) j ^ 2 / g j := by
  set p : Fin n → ℝ := T⁻¹ *ᵥ a
  set S : ℝ := ∑ j : Fin n, p j ^ 2 / g j
  by_cases hp : p = 0
  · rw [show 1 + α * S = 1 by simp [S, hp]]; exact zero_lt_one
  · have hS_pos : 0 < S := by
      obtain ⟨j₀, hj₀⟩ : ∃ j, p j ≠ 0 := by
        by_contra hnot; push Not at hnot; exact hp (funext hnot)
      exact Finset.sum_pos' (fun j _ ↦ div_nonneg (sq_nonneg _) (hg j).le)
        ⟨j₀, Finset.mem_univ j₀, div_pos (sq_pos_of_ne_zero hj₀) (hg j₀)⟩
    let u : Fin n → ℝ := fun j ↦ p j / g j
    let v : Fin n → ℝ := (T⁻¹)ᵀ *ᵥ u
    have hTv : Tᵀ *ᵥ v = u := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inv_mul_of_isUpperUnitriangular hT,
        Matrix.transpose_one, Matrix.one_mulVec]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hu0 : u = 0 := by rw [← hTv, hv0, Matrix.mulVec_zero]
      exact hp (funext fun j ↦ ((div_eq_zero_iff.mp (congrFun hu0 j)).resolve_right (hg j).ne'))
    have hquad_pos :
        0 < dotProduct v ((T * Matrix.diagonal g * Tᵀ + α • Matrix.vecMulVec a a) *ᵥ v) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hv_ne
    have h1 : dotProduct v ((T * Matrix.diagonal g * Tᵀ) *ᵥ v) = S := by
      calc dotProduct v ((T * Matrix.diagonal g * Tᵀ) *ᵥ v)
          = dotProduct (Tᵀ *ᵥ v) (Matrix.diagonal g *ᵥ (Tᵀ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec v T (Matrix.diagonal g *ᵥ (Tᵀ *ᵥ v)),
              ← Matrix.mulVec_transpose]
        _ = ∑ j : Fin n, (p j / g j) * (g j * (p j / g j)) := by
            rw [hTv]; simp only [dotProduct, Matrix.mulVec_diagonal, u]
        _ = S := Finset.sum_congr rfl fun j _ ↦ by field_simp [(hg j).ne']
    have h2 : dotProduct v a = S := by
      have ha : a = T *ᵥ p := by
        rw [Matrix.mulVec_mulVec, mul_inv_of_isUpperUnitriangular hT, Matrix.one_mulVec]
      calc dotProduct v a = dotProduct v (T *ᵥ p) := by rw [ha]
        _ = dotProduct u p := by
            rw [Matrix.dotProduct_mulVec v T p, ← Matrix.mulVec_transpose, hTv]
        _ = S := Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad_eq :
        dotProduct v ((T * Matrix.diagonal g * Tᵀ + α • Matrix.vecMulVec a a) *ᵥ v) =
          S * (1 + α * S) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1,
        dotProduct_comm a v, h2]
      ring
    exact (mul_pos_iff_of_pos_left hS_pos).mp (hquad_eq ▸ hquad_pos)

end UpperTriangularTGT

end Papers.arxiv_2312_06884

end
