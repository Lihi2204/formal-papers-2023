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
public import Papers.arxiv_2306_10497.LadderSpanningTrees

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

/-!
# Moore–Penrose Inverses, Effective Resistance, and Kirchhoff Index of Ladder Graphs

This module formalizes Section 3 (`ladder graph`) of Azimi and Farrokhi Derakhshandeh Ghouchan,
*Explicit formulas for matrices associated to ladder, circular ladder, and Mobius ladder graphs*
(`arXiv:2306.10497`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2306_10497.ladderB`, `Papers.arxiv_2306_10497.ladderC`,
  `Papers.arxiv_2306_10497.ladderD`, `Papers.arxiv_2306_10497.ladderH`: block entries and
  candidate Moore–Penrose inverse `H` of the oriented incidence matrix `Q(L_n)`.
* `Papers.arxiv_2306_10497.ladderH_mulVec_one`,
  `Papers.arxiv_2306_10497.ladderQ_mul_ladderH`,
  `Papers.arxiv_2306_10497.isSymm_ladderH_mul_ladderQ`,
  `Papers.arxiv_2306_10497.ladderQ_pinv_eq`,
  `Papers.arxiv_2306_10497.ladderQ_pinv_spoke`,
  `Papers.arxiv_2306_10497.ladderQ_pinv_rim`: verification that `Q(L_n)⁺ = H` for all `1 ≤ n`.
* `Papers.arxiv_2306_10497.ladderScriptB`,
  `Papers.arxiv_2306_10497.ladderScriptB_mulVec_one`,
  `Papers.arxiv_2306_10497.ladder_effectiveResistance_spoke_eq_ratio`,
  `Papers.arxiv_2306_10497.ladder_effectiveResistance_spoke`,
  `Papers.arxiv_2306_10497.ladderScriptB_diag_eq`: properties of `\mathcal{B} = 2 s(L_n) B`
  and spoke contraction spanning-tree counts `s(L_n / f_i)`.
* `Papers.arxiv_2306_10497.ladder_effectiveResistance_of_le`,
  `Papers.arxiv_2306_10497.ladder_effectiveResistance`,
  `Papers.arxiv_2306_10497.ladderSimple_effectiveResistance`,
  `Papers.arxiv_2306_10497.ladderBoxProd_effectiveResistance`: closed-form resistance distance on
  `L_n` and `P_n □ P_2`.
* `Papers.arxiv_2306_10497.ladder_kirchhoffIndex`,
  `Papers.arxiv_2306_10497.ladderSimple_kirchhoffIndex`,
  `Papers.arxiv_2306_10497.ladderBoxProd_kirchhoffIndex`: Kirchhoff index of `L_n` and
  `P_n □ P_2`.

## Source correspondence

* `main.tex` (Section 3, `arXiv:2306.10497`):
  * Candidate inverse (`main.tex:204-224`): `ladderB`, `ladderC`, `ladderD`,
    `ladderH`.
  * Moore–Penrose lemmas & theorem (`main.tex:227-306`): `ladderH_mulVec_one`,
    `ladderQ_mul_ladderH`,
    `isSymm_ladderH_mul_ladderQ`, `ladderQ_pinv_eq`.
  * Corollary on `\mathcal{B}` and `s(L_n / f_i)` (`main.tex:316-335`): `ladderScriptB`,
    `ladderScriptB_mulVec_one`,
    `ladder_effectiveResistance_spoke_eq_ratio`, `ladder_effectiveResistance_spoke`,
    `ladderScriptB_diag_eq`.
  * Resistance distance theorem (`main.tex:339-376`): `ladder_effectiveResistance_of_le`,
    `ladder_effectiveResistance`, `ladderSimple_effectiveResistance`,
    `ladderBoxProd_effectiveResistance`.
  * Kirchhoff index corollary (`main.tex:380-392`): `ladder_kirchhoffIndex`,
    `ladderSimple_kirchhoffIndex`, `ladderBoxProd_kirchhoffIndex`.

## Formalization Notes

* `main.tex:339-342`: the displayed formula
  `r(u_i^\varepsilon, u_j^{\varepsilon'}) = d/2 - \varepsilon\varepsilon' a_i a_{n-j+1}/(2 s_n)`
  `+ \alpha(i, j)` omits the ordering condition `i ≤ j` needed for the asymmetric middle term
  `a_i a_{n-j+1}`. Here `ladder_effectiveResistance_of_le` formalizes the sharp `i ≤ j`
  statement, while `ladder_effectiveResistance` gives the general `min`/`max` formula valid for
  all `i, j`.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators Graph

/-! ### 1. Candidate Moore–Penrose Inverse `B, C, D, H` -/

/-- The `n × n` spoke block `B = [b_{i, j}]` of `Q(L_n)⁺`, in 0-based indexing:
`b_{i, j} = a_{min i j + 1} * a_{n - max i j} / (2 * s_n)`. -/
noncomputable def ladderB (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))

/-- Definitional formula for `ladderB`. -/
theorem ladderB_def (n : ℕ) :
    ladderB n = Matrix.of fun i j ↦
      ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- Entrywise formula for `ladderB n`. -/
@[simp] theorem ladderB_apply (n : ℕ) (i j : Fin n) :
    ladderB n i j =
      ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- Symmetry `(ladderB n)ᵀ = ladderB n`. -/
theorem ladderB_transpose (n : ℕ) : (ladderB n)ᵀ = ladderB n := by
  ext i j
  simp only [Matrix.transpose_apply, ladderB_apply, min_comm, max_comm]

/-- The `(n - 1) × n` same-rail rim block `C = [c_{i, j}]` of `Q(L_n)⁺` in 0-based indexing. -/
noncomputable def ladderC (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then
      (if i.1 = j.1 then (1 : ℝ) else 0) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
        ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
    else
      (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
        ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ))

/-- Definitional formula for `ladderC`. -/
theorem ladderC_def (n : ℕ) :
    ladderC n = Matrix.of fun i j ↦
      if i.1 ≤ j.1 then
        (if i.1 = j.1 then (1 : ℝ) else 0) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
      else
        (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
          ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- Entrywise formula for `ladderC n`. -/
@[simp] theorem ladderC_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderC n i j =
      if i.1 ≤ j.1 then
        (if i.1 = j.1 then (1 : ℝ) else 0) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
      else
        (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
          ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- The `(n - 1) × n` opposite-rail rim block `D = [d_{i, j}]` of `Q(L_n)⁺` in 0-based
indexing. -/
noncomputable def ladderD (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then
      -((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
        ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
    else
      (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
        ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ))

/-- Definitional formula for `ladderD`. -/
theorem ladderD_def (n : ℕ) :
    ladderD n = Matrix.of fun i j ↦
      if i.1 ≤ j.1 then
        -((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
          ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
      else
        (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- Entrywise formula for `ladderD n`. -/
@[simp] theorem ladderD_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderD n i j =
      if i.1 ≤ j.1 then
        -((i.1 : ℝ) + 1) / (2 * (n : ℝ)) +
          ((seqA (n - j.1) * seqS (i.1 + 1) : ℤ) : ℝ) / (2 * (seqS n : ℝ))
      else
        (1 / 2 : ℝ) - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (j.1 + 1) * seqS (n - (i.1 + 1)) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) := by
  rfl

/-- Explicit candidate Moore–Penrose inverse `H` of `ladderQ n` with block form
`[[B, -B], [C, D], [D, C]]`. -/
noncomputable def ladderH (n : ℕ) : Matrix (LadderEdge n) (LadderVertex n) ℝ :=
  Matrix.of fun e v ↦ match e, v.2 with
    | .inl i, true => ladderB n i v.1
    | .inl i, false => -ladderB n i v.1
    | .inr (.inl i), true => ladderC n i v.1
    | .inr (.inl i), false => ladderD n i v.1
    | .inr (.inr i), true => ladderD n i v.1
    | .inr (.inr i), false => ladderC n i v.1

/-- Definitional formula for `ladderH`. -/
theorem ladderH_def (n : ℕ) :
    ladderH n = Matrix.of fun e v ↦ match e, v.2 with
      | .inl i, true => ladderB n i v.1
      | .inl i, false => -ladderB n i v.1
      | .inr (.inl i), true => ladderC n i v.1
      | .inr (.inl i), false => ladderD n i v.1
      | .inr (.inr i), true => ladderD n i v.1
      | .inr (.inr i), false => ladderC n i v.1 := by
  rfl

/-- Top-rail spoke entry `(H)_{f_i, u_j^+} = B_{i, j}`. -/
@[simp] theorem ladderH_inl_true (n : ℕ) (i j : Fin n) :
    ladderH n (.inl i) (j, true) = ladderB n i j := by
  rfl

/-- Bottom-rail spoke entry `(H)_{f_i, u_j^-} = -B_{i, j}`. -/
@[simp] theorem ladderH_inl_false (n : ℕ) (i j : Fin n) :
    ladderH n (.inl i) (j, false) = -ladderB n i j := by
  rfl

/-- Top-rail top-rim entry `(H)_{e_i^+, u_j^+} = C_{i, j}`. -/
@[simp] theorem ladderH_inr_inl_true (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderH n (.inr (.inl i)) (j, true) = ladderC n i j := by
  rfl

/-- Bottom-rail top-rim entry `(H)_{e_i^+, u_j^-} = D_{i, j}`. -/
@[simp] theorem ladderH_inr_inl_false (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderH n (.inr (.inl i)) (j, false) = ladderD n i j := by
  rfl

/-- Top-rail bottom-rim entry `(H)_{e_i^-, u_j^+} = D_{i, j}`. -/
@[simp] theorem ladderH_inr_inr_true (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderH n (.inr (.inr i)) (j, true) = ladderD n i j := by
  rfl

/-- Bottom-rail bottom-rim entry `(H)_{e_i^-, u_j^-} = C_{i, j}`. -/
@[simp] theorem ladderH_inr_inr_false (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderH n (.inr (.inr i)) (j, false) = ladderC n i j := by
  rfl

/-! ### 2. Pseudoinverse Lemmas and Theorem -/

section PseudoInverseHelpers

private lemma seqS_cast_ne_zero {n : ℕ} (hn : 1 ≤ n) : (seqS n : ℝ) ≠ 0 := by
  exact_mod_cast (seqS_pos hn).ne'

private lemma seqS_succ_real (m : ℕ) :
    (seqS (m + 1) : ℝ) = (seqS m : ℝ) + (seqA (m + 1) : ℝ) := by
  exact_mod_cast seqS_succ m

private lemma seqA_succ_real (m : ℕ) :
    (seqA (m + 1) : ℝ) = (seqA m : ℝ) + 2 * (seqS m : ℝ) := by
  exact_mod_cast (by linarith [two_mul_seqS_eq_sub m] : seqA (m + 1) = seqA m + 2 * seqS m)

private lemma seqS_step_rel_real {n k : ℕ} (hk : k + 2 ≤ n) :
    (seqS n : ℝ) =
      (seqA (k + 1) : ℝ) * (seqA (n - (k + 1)) : ℝ) +
        (seqA (k + 1) : ℝ) * (seqS (n - (k + 2)) : ℝ) +
        (seqA (n - k) : ℝ) * (seqS (k + 1) : ℝ) := by
  have hmul := seqS_eq_mul_add_mul (n := n) (k := k + 1) (by omega)
  have hsucc := seqS_succ (n - (k + 2))
  rw [show n - (k + 2) + 1 = n - (k + 1) by omega] at hsucc
  rw [show n - (k + 1) + 1 = n - k by omega, hsucc] at hmul
  exact_mod_cast (by linarith :
    seqS n = seqA (k + 1) * seqA (n - (k + 1)) +
      seqA (k + 1) * seqS (n - (k + 2)) + seqA (n - k) * seqS (k + 1))

private lemma ladderC_add_ladderD (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    ladderC n i j + ladderD n i j =
      (if j.1 ≤ i.1 then (1 : ℝ) else 0) - ((i.1 : ℝ) + 1) / (n : ℝ) := by
  rw [ladderC_apply, ladderD_apply]
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · have hle : i.1 ≤ j.1 := hij.le
    have hne : i.1 ≠ j.1 := hij.ne
    have hnot : ¬ (j.1 ≤ i.1) := by omega
    simp only [hle, hne, hnot, ↓reduceIte]
    ring
  · simp only [heq, le_refl, ↓reduceIte]
    ring
  · have hnot : ¬ (i.1 ≤ j.1) := by omega
    simp only [hnot, hji.le, ↓reduceIte]
    ring

private noncomputable def cExt (n k j : ℕ) : ℝ :=
  if k ≤ j + 1 then
    (if k = j + 1 then (1 : ℝ) else 0) - (k : ℝ) / (2 * (n : ℝ)) -
      ((seqA (n - j) * seqS k : ℤ) : ℝ) / (2 * (seqS n : ℝ))
  else
    (1 / 2 : ℝ) - (k : ℝ) / (2 * (n : ℝ)) +
      ((seqA (j + 1) * seqS (n - k) : ℤ) : ℝ) / (2 * (seqS n : ℝ))

private noncomputable def dExt (n k j : ℕ) : ℝ :=
  if k ≤ j + 1 then
    -(k : ℝ) / (2 * (n : ℝ)) +
      ((seqA (n - j) * seqS k : ℤ) : ℝ) / (2 * (seqS n : ℝ))
  else
    (1 / 2 : ℝ) - (k : ℝ) / (2 * (n : ℝ)) -
      ((seqA (j + 1) * seqS (n - k) : ℤ) : ℝ) / (2 * (seqS n : ℝ))

private lemma cExt_zero (n j : ℕ) : cExt n 0 j = 0 := by
  simp [cExt]

private lemma dExt_zero (n j : ℕ) : dExt n 0 j = 0 := by
  simp [dExt]

private lemma cExt_self {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : cExt n n j.1 = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hj := j.isLt
  by_cases heq : n = j.1 + 1
  · simp only [cExt, ← heq, le_refl, ↓reduceIte]
    rw [show n - j.1 = 1 by omega, seqA_one]
    push_cast
    field_simp [hn0, hs0]
    ring
  · have hnot : ¬ (n ≤ j.1 + 1) := by omega
    simp only [cExt, hnot, ↓reduceIte, Nat.sub_self, seqS_zero, mul_zero, Int.cast_zero, zero_div,
      add_zero]
    field_simp [hn0]
    ring

private lemma dExt_self {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : dExt n n j.1 = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hj := j.isLt
  by_cases heq : n = j.1 + 1
  · simp only [dExt, ← heq, le_refl, ↓reduceIte]
    rw [show n - j.1 = 1 by omega, seqA_one]
    push_cast
    field_simp [hn0, hs0]
    ring
  · have hnot : ¬ (n ≤ j.1 + 1) := by omega
    simp only [dExt, hnot, ↓reduceIte, Nat.sub_self, seqS_zero, mul_zero, Int.cast_zero, zero_div,
      sub_zero]
    field_simp [hn0]
    ring

private lemma cExt_succ_eq_ladderC (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    cExt n (i.1 + 1) j.1 = ladderC n i j := by
  rw [cExt, ladderC_apply]
  simp only [Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
  push_cast
  rfl

private lemma dExt_succ_eq_ladderD (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    dExt n (i.1 + 1) j.1 = ladderD n i j := by
  rw [dExt, ladderD_apply]
  simp only [Nat.add_le_add_iff_right]
  push_cast
  rfl

private lemma ladderB_add_cExt_diff {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ladderB n i j + cExt n (i.1 + 1) j.1 - cExt n i.1 j.1 =
      (if i = j then (1 : ℝ) else 0) - (2 * (n : ℝ))⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hi := i.isLt
  have hj := j.isLt
  rw [ladderB_apply, cExt, cExt]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hne : i ≠ j := Fin.ne_of_lt hij
    have hmin : min i.1 j.1 = i.1 := Nat.min_eq_left hij.le
    have hmax : max i.1 j.1 = j.1 := Nat.max_eq_right hij.le
    have h1 : i.1 + 1 ≤ j.1 + 1 := by omega
    have h2 : i.1 ≤ j.1 + 1 := by omega
    have hne1 : i.1 + 1 ≠ j.1 + 1 := by omega
    have hne2 : i.1 ≠ j.1 + 1 := by omega
    simp only [h1, h2, hne1, hne2, hne, hmin, hmax, ↓reduceIte]
    push_cast
    rw [seqS_succ_real i.1]
    field_simp [hn0, hs0]
    ring
  · obtain rfl : i = j := Fin.ext hij
    have h2 : i.1 ≤ i.1 + 1 := Nat.le_succ i.1
    have hne2 : i.1 ≠ i.1 + 1 := by omega
    simp only [le_refl, h2, hne2, min_self, max_self, ↓reduceIte]
    push_cast
    rw [seqS_succ_real i.1]
    field_simp [hn0, hs0]
    ring
  · have hne : i ≠ j := Fin.ne_of_gt hji
    have hmin : min i.1 j.1 = j.1 := Nat.min_eq_right hji.le
    have hmax : max i.1 j.1 = i.1 := Nat.max_eq_left hji.le
    have hnot1 : ¬ (i.1 + 1 ≤ j.1 + 1) := by omega
    simp only [hnot1, hne, hmin, hmax, ↓reduceIte]
    by_cases hstep : i.1 = j.1 + 1
    · rw [hstep]
      have hrel := seqS_step_rel_real (n := n) (k := j.1) (by omega)
      simp only [le_refl, ↓reduceIte]
      rw [show j.1 + 1 + 1 = j.1 + 2 by omega]
      push_cast
      field_simp [hn0, hs0]
      rw [hrel]
      ring
    · have hnot2 : ¬ (i.1 ≤ j.1 + 1) := by omega
      have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      simp only [hnot2, ↓reduceIte]
      push_cast
      rw [hsub, seqS_succ_real (n - (i.1 + 1)), ← hsub]
      field_simp [hn0, hs0]
      ring

private lemma neg_ladderB_add_dExt_diff {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    -ladderB n i j + dExt n (i.1 + 1) j.1 - dExt n i.1 j.1 = -(2 * (n : ℝ))⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hi := i.isLt
  have hj := j.isLt
  rw [ladderB_apply, dExt, dExt]
  rcases lt_or_ge j.1 i.1 with hji | hij
  · have hmin : min i.1 j.1 = j.1 := Nat.min_eq_right hji.le
    have hmax : max i.1 j.1 = i.1 := Nat.max_eq_left hji.le
    have hnot1 : ¬ (i.1 + 1 ≤ j.1 + 1) := by omega
    simp only [hnot1, hmin, hmax, ↓reduceIte]
    by_cases hstep : i.1 = j.1 + 1
    · rw [hstep]
      have hrel := seqS_step_rel_real (n := n) (k := j.1) (by omega)
      simp only [le_refl, ↓reduceIte]
      rw [show j.1 + 1 + 1 = j.1 + 2 by omega]
      push_cast
      field_simp [hn0, hs0]
      rw [hrel]
      ring
    · have hnot2 : ¬ (i.1 ≤ j.1 + 1) := by omega
      have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      simp only [hnot2, ↓reduceIte]
      push_cast
      rw [hsub, seqS_succ_real (n - (i.1 + 1)), ← hsub]
      field_simp [hn0, hs0]
      ring
  · have hmin : min i.1 j.1 = i.1 := Nat.min_eq_left hij
    have hmax : max i.1 j.1 = j.1 := Nat.max_eq_right hij
    have h1 : i.1 + 1 ≤ j.1 + 1 := by omega
    have h2 : i.1 ≤ j.1 + 1 := by omega
    simp only [h1, h2, hmin, hmax, ↓reduceIte]
    push_cast
    rw [seqS_succ_real i.1]
    field_simp [hn0, hs0]
    ring

private lemma ladderC_sub_ladderD_eq_ladderB_diff {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1))
    (j : Fin n) :
    ladderC n i j - ladderD n i j =
      ladderB n j ⟨i.1, by omega⟩ - ladderB n j ⟨i.1 + 1, by omega⟩ := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hi := i.isLt
  have hj := j.isLt
  rw [ladderC_apply, ladderD_apply, ladderB_apply, ladderB_apply]
  dsimp only
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hne : i.1 ≠ j.1 := hij.ne
    have hmin1 : min j.1 i.1 = i.1 := Nat.min_eq_right hij.le
    have hmax1 : max j.1 i.1 = j.1 := Nat.max_eq_left hij.le
    have hmin2 : min j.1 (i.1 + 1) = i.1 + 1 := Nat.min_eq_right hij
    have hmax2 : max j.1 (i.1 + 1) = j.1 := Nat.max_eq_left hij
    simp only [hij.le, hne, hmin1, hmax1, hmin2, hmax2, ↓reduceIte]
    rw [show i.1 + 1 + 1 = i.1 + 2 by omega]
    push_cast
    rw [seqA_succ_real (i.1 + 1)]
    field_simp [hs0]
    ring
  · have hmin1 : min j.1 i.1 = j.1 := by rw [hij, min_self]
    have hmax1 : max j.1 i.1 = j.1 := by rw [hij, max_self]
    have hmin2 : min j.1 (i.1 + 1) = j.1 := by rw [hij]; exact Nat.min_eq_left (Nat.le_succ _)
    have hmax2 : max j.1 (i.1 + 1) = j.1 + 1 := by
      rw [hij]; exact Nat.max_eq_right (Nat.le_succ _)
    have hmul : (seqS n : ℝ) =
        (seqA (j.1 + 1) : ℝ) * (seqS (n - (j.1 + 1)) : ℝ) +
          (seqA (n - j.1) : ℝ) * (seqS (j.1 + 1) : ℝ) := by
      have h := seqS_eq_mul_add_mul (n := n) (k := j.1 + 1) (by omega)
      rw [show n - (j.1 + 1) + 1 = n - j.1 by omega] at h
      exact_mod_cast h
    have hsub : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
    rw [hmin1, hmax1, hmin2, hmax2, hij]
    simp only [le_refl, ↓reduceIte]
    push_cast
    rw [hsub, seqA_succ_real (n - (j.1 + 1))]
    field_simp [hs0]
    rw [hmul, hsub, seqA_succ_real (n - (j.1 + 1))]
    ring
  · have hnot : ¬ (i.1 ≤ j.1) := by omega
    have hmin1 : min j.1 i.1 = j.1 := Nat.min_eq_left hji.le
    have hmax1 : max j.1 i.1 = i.1 := Nat.max_eq_right hji.le
    have hmin2 : min j.1 (i.1 + 1) = j.1 := Nat.min_eq_left (by omega)
    have hmax2 : max j.1 (i.1 + 1) = i.1 + 1 := Nat.max_eq_right (by omega)
    have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    simp only [hnot, hmin1, hmax1, hmin2, hmax2, ↓reduceIte]
    push_cast
    rw [hsub, seqA_succ_real (n - (i.1 + 1))]
    field_simp [hs0]
    ring

private lemma ladderD_sub_succ {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    ladderD n i ⟨j.1, by omega⟩ - ladderD n i ⟨j.1 + 1, by omega⟩ =
      ((seqS (min i.1 j.1 + 1) * seqS (n - max i.1 j.1 - 1) : ℤ) : ℝ) / (seqS n : ℝ) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hi := i.isLt
  have hj := j.isLt
  rw [ladderD_apply, ladderD_apply]
  rcases lt_or_ge i.1 (j.1 + 1) with hij | hji
  · have hle : i.1 ≤ j.1 := by omega
    have hmin : min i.1 j.1 = i.1 := Nat.min_eq_left hle
    have hmax : max i.1 j.1 = j.1 := Nat.max_eq_right hle
    have hsub : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
    simp only [hle, hij.le, hmin, hmax, ↓reduceIte]
    rw [show n - j.1 - 1 = n - (j.1 + 1) by omega]
    push_cast
    rw [hsub, seqA_succ_real (n - (j.1 + 1))]
    field_simp [hs0]
    ring
  · by_cases hstep : i.1 = j.1 + 1
    · have hnot : ¬ (i.1 ≤ j.1) := by omega
      have hmin : min i.1 j.1 = j.1 := Nat.min_eq_right (by omega)
      have hmax : max i.1 j.1 = i.1 := Nat.max_eq_left (by omega)
      have hmul : (seqS n : ℝ) =
          (seqA (j.1 + 2) : ℝ) * (seqS (n - (j.1 + 2)) : ℝ) +
            (seqA (n - (j.1 + 1)) : ℝ) * (seqS (j.1 + 2) : ℝ) := by
        have h := seqS_eq_mul_add_mul (n := n) (k := j.1 + 2) (by omega)
        rw [show n - (j.1 + 2) + 1 = n - (j.1 + 1) by omega] at h
        exact_mod_cast h
      have h2S : (seqA (j.1 + 2) : ℝ) = (seqA (j.1 + 1) : ℝ) + 2 * (seqS (j.1 + 1) : ℝ) := by
        have h := seqA_succ_real (j.1 + 1)
        rwa [show j.1 + 1 + 1 = j.1 + 2 by omega] at h
      simp only [hnot, hstep.le, hmin, hmax, ↓reduceIte]
      rw [hstep, show j.1 + 1 + 1 = j.1 + 2 by omega,
        show n - (j.1 + 1) - 1 = n - (j.1 + 2) by omega]
      push_cast
      field_simp [hs0]
      rw [hmul, h2S]
      ring
    · have hnot1 : ¬ (i.1 ≤ j.1) := by omega
      have hnot2 : ¬ (i.1 ≤ j.1 + 1) := by omega
      have hmin : min i.1 j.1 = j.1 := Nat.min_eq_right (by omega)
      have hmax : max i.1 j.1 = i.1 := Nat.max_eq_left (by omega)
      simp only [hnot1, hnot2, hmin, hmax, ↓reduceIte]
      rw [show j.1 + 1 + 1 = j.1 + 2 by omega, show n - i.1 - 1 = n - (i.1 + 1) by omega]
      push_cast
      rw [seqA_succ_real (j.1 + 1)]
      field_simp [hs0]
      ring

private lemma ladderC_sub_succ {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    ladderC n i ⟨j.1, by omega⟩ - ladderC n i ⟨j.1 + 1, by omega⟩ =
      (if i = j then (1 : ℝ) else 0) -
        ((seqS (min i.1 j.1 + 1) * seqS (n - max i.1 j.1 - 1) : ℤ) : ℝ) / (seqS n : ℝ) := by
  have h1 := ladderC_add_ladderD n i ⟨j.1, by omega⟩
  have h2 := ladderC_add_ladderD n i ⟨j.1 + 1, by omega⟩
  have hD := ladderD_sub_succ hn i j
  have hind : (if j.1 ≤ i.1 then (1 : ℝ) else 0) - (if j.1 + 1 ≤ i.1 then (1 : ℝ) else 0) =
      if i = j then (1 : ℝ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases hji : j.1 ≤ i.1
      · have hji1 : j.1 + 1 ≤ i.1 := by omega
        simp [hji, hji1, hij]
      · have hji1 : ¬ (j.1 + 1 ≤ i.1) := by omega
        simp [hji, hji1, hij]
  linarith

private lemma sum_fin_sub_one_eq {n : ℕ} (f : Fin (n - 1) → ℝ) (i : Fin n) :
    (∑ k : Fin (n - 1), if i = (⟨k.1, by omega⟩ : Fin n) then f k else 0) =
      if hilt : i.1 < n - 1 then f ⟨i.1, hilt⟩ else 0 := by
  split_ifs with hilt
  · rw [Finset.sum_eq_single (⟨i.1, hilt⟩ : Fin (n - 1))]
    · simp
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; exact hv.symm)) hk
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hv := congrArg Fin.val h
    dsimp at hv
    have := k.isLt
    omega

private lemma sum_fin_sub_one_succ_eq {n : ℕ} (f : Fin (n - 1) → ℝ) (i : Fin n) :
    (∑ k : Fin (n - 1), if i = (⟨k.1 + 1, by omega⟩ : Fin n) then f k else 0) =
      if hipos : 0 < i.1 then f ⟨i.1 - 1, by have := i.isLt; omega⟩ else 0 := by
  split_ifs with hipos
  · have hik : i.1 - 1 < n - 1 := by have := i.isLt; omega
    rw [Finset.sum_eq_single (⟨i.1 - 1, hik⟩ : Fin (n - 1))]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) h
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega)) hk
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hv := congrArg Fin.val h
    dsimp at hv
    omega

private lemma sum_rim_cExt_dExt {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (b' : Bool)
    (f : Fin (n - 1) → ℝ)
    (hf : ∀ k : Fin (n - 1), f k = if b' then cExt n (k.1 + 1) j.1 else dExt n (k.1 + 1) j.1) :
    (∑ k : Fin (n - 1), ((if i = (⟨k.1, by omega⟩ : Fin n) then (1 : ℝ) else 0) -
        if i = (⟨k.1 + 1, by omega⟩ : Fin n) then 1 else 0) * f k) =
      if b' then cExt n (i.1 + 1) j.1 - cExt n i.1 j.1
      else dExt n (i.1 + 1) j.1 - dExt n i.1 j.1 := by
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    sum_fin_sub_one_eq, sum_fin_sub_one_succ_eq]
  have h1 : (if hilt : i.1 < n - 1 then f ⟨i.1, hilt⟩ else 0) =
      if b' then cExt n (i.1 + 1) j.1 else dExt n (i.1 + 1) j.1 := by
    by_cases hilt : i.1 < n - 1
    · simp only [hilt, ↓reduceDIte]
      exact hf ⟨i.1, hilt⟩
    · simp only [hilt, ↓reduceDIte]
      have hi_eq : i.1 + 1 = n := by have := i.isLt; omega
      rw [hi_eq]
      cases b' <;> [exact (dExt_self hn j).symm; exact (cExt_self hn j).symm]
  have h2 : (if hipos : 0 < i.1 then f ⟨i.1 - 1, by have := i.isLt; omega⟩ else 0) =
      if b' then cExt n i.1 j.1 else dExt n i.1 j.1 := by
    by_cases hipos : 0 < i.1
    · have hik : i.1 - 1 < n - 1 := by have := i.isLt; omega
      simp only [hipos, ↓reduceDIte]
      rw [hf ⟨i.1 - 1, hik⟩]
      dsimp only
      rw [Nat.sub_add_cancel hipos]
    · simp only [hipos, ↓reduceDIte]
      have hi0 : i.1 = 0 := by omega
      rw [hi0]
      cases b' <;> [exact (dExt_zero n j.1).symm; exact (cExt_zero n j.1).symm]
  rw [h1, h2]
  cases b' <;> rfl

end PseudoInverseHelpers

/-- **Lemma**: the row sums of `ladderH n` vanish for `1 ≤ n`. -/
theorem ladderH_mulVec_one {n : ℕ} (hn : 1 ≤ n) :
    ladderH n *ᵥ (1 : LadderVertex n → ℝ) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrim : ∀ i : Fin (n - 1),
      ∑ j : Fin n, (ladderC n i j + ladderD n i j) = 0 := fun i ↦ by
    simp_rw [ladderC_add_ladderD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcount : ∑ j : Fin n, (if j.1 ≤ i.1 then (1 : ℝ) else 0) = (i.1 : ℝ) + 1 := by
      have hi_lt : i.1 + 1 ≤ n := by omega
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ i.1 then (1 : ℝ) else 0)]
      have hsplit : ∑ j ∈ Finset.range n, (if j ≤ i.1 then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range (i.1 + 1), (1 : ℝ) +
            ∑ j ∈ Finset.Ico (i.1 + 1) n, (0 : ℝ) := by
        rw [← Finset.sum_range_add_sum_Ico _ hi_lt]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := (Finset.mem_Ico.mp hj).1
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hsplit, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    rw [hcount]
    field_simp [hn0]
    ring
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rcases e with i | i | i
  · simp [ladderH_inl_true, ladderH_inl_false]
  · simpa [ladderH_inr_inl_true, ladderH_inr_inl_false] using hrim i
  · simpa [ladderH_inr_inr_true, ladderH_inr_inr_false, add_comm] using hrim i

/-- **Lemma**: `Q(L_n) * H = I - (2n)⁻¹ • J` for `1 ≤ n`. -/
theorem ladderQ_mul_ladderH {n : ℕ} (hn : 1 ≤ n) :
    ladderQ n * ladderH n = 1 - ((2 * (n : ℝ))⁻¹) • allOnesMatrix (LadderVertex n) := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hspoke : ∑ k : Fin n, ladderQ n (i, b) (.inl k) * ladderH n (.inl k) (j, b') =
      (if b = b' then (1 : ℝ) else -1) * ladderB n i j := by
    cases b <;> cases b' <;>
      simp [ladderQ_apply, ladderSrc_inl, ladderTgt_inl, ladderH_inl_true, ladderH_inl_false]
  have hrim_top :
      ∑ k : Fin (n - 1), ladderQ n (i, b) (.inr (.inl k)) * ladderH n (.inr (.inl k)) (j, b') =
        if b then (if b' then cExt n (i.1 + 1) j.1 - cExt n i.1 j.1
          else dExt n (i.1 + 1) j.1 - dExt n i.1 j.1)
        else 0 := by
    cases b
    · simp [ladderQ_apply, ladderSrc_inr_inl, ladderTgt_inr_inl]
    · simp only [ladderQ_apply, ladderSrc_inr_inl, ladderTgt_inr_inl, Prod.mk.injEq, and_true,
        ↓reduceIte]
      exact sum_rim_cExt_dExt hn i j b' _ fun k ↦ by
        cases b' <;> [exact (dExt_succ_eq_ladderD n k j).symm;
          exact (cExt_succ_eq_ladderC n k j).symm]
  have hrim_bot :
      ∑ k : Fin (n - 1), ladderQ n (i, b) (.inr (.inr k)) * ladderH n (.inr (.inr k)) (j, b') =
        if b then 0
        else (if b' then dExt n (i.1 + 1) j.1 - dExt n i.1 j.1
          else cExt n (i.1 + 1) j.1 - cExt n i.1 j.1) := by
    cases b
    · simp only [ladderQ_apply, ladderSrc_inr_inr, ladderTgt_inr_inr, Prod.mk.injEq, and_true,
        ↓reduceIte, Bool.false_eq_true]
      have hres := sum_rim_cExt_dExt hn i j (!b')
        (fun k ↦ ladderH n (.inr (.inr k)) (j, b')) fun k ↦ by
          cases b' <;> [exact (cExt_succ_eq_ladderC n k j).symm;
            exact (dExt_succ_eq_ladderD n k j).symm]
      rw [hres]
      cases b' <;> rfl
    · simp [ladderQ_apply, ladderSrc_inr_inr, ladderTgt_inr_inr]
  rw [hspoke, hrim_top, hrim_bot]
  cases b <;> cases b'
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_add, Prod.mk.injEq, and_true]
    simpa [← add_sub_assoc] using ladderB_add_cExt_diff hn i j
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, zero_add, Prod.mk.injEq,
      and_false, zero_sub]
    simpa [← add_sub_assoc] using neg_ladderB_add_dExt_diff hn i j
  · simp only [Bool.true_eq_false, ↓reduceIte, neg_mul, one_mul, add_zero, Prod.mk.injEq,
      and_false, zero_sub]
    simpa [← add_sub_assoc] using neg_ladderB_add_dExt_diff hn i j
  · simp only [↓reduceIte, one_mul, add_zero, Prod.mk.injEq, and_true]
    simpa [← add_sub_assoc] using ladderB_add_cExt_diff hn i j

/-- **Lemma**: `H * Q(L_n)` is symmetric for `1 ≤ n`. -/
theorem isSymm_ladderH_mul_ladderQ {n : ℕ} (hn : 1 ≤ n) :
    (ladderH n * ladderQ n)ᵀ = ladderH n * ladderQ n := by
  have hHQ : ∀ e₁ e₂ : LadderEdge n,
      (ladderH n * ladderQ n) e₁ e₂ =
        ladderH n e₁ (ladderSrc e₂) - ladderH n e₁ (ladderTgt e₂) := fun e₁ e₂ ↦ by
    rw [Matrix.mul_apply]
    simp_rw [ladderQ_apply, mul_sub, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  ext e₁ e₂
  rw [Matrix.transpose_apply, hHQ, hHQ]
  rcases e₁ with i₁ | i₁ | i₁ <;> rcases e₂ with i₂ | i₂ | i₂
  · simp only [ladderSrc_inl, ladderTgt_inl, ladderH_inl_true, ladderH_inl_false, sub_neg_eq_add]
    have hB : ladderB n i₂ i₁ = ladderB n i₁ i₂ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (ladderB_transpose n) i₁) i₂
    rw [hB]
  · simp only [ladderSrc_inr_inl, ladderTgt_inr_inl, ladderSrc_inl, ladderTgt_inl,
      ladderH_inl_true, ladderH_inr_inl_true, ladderH_inr_inl_false]
    exact ladderC_sub_ladderD_eq_ladderB_diff hn i₂ i₁
  · simp only [ladderSrc_inr_inr, ladderTgt_inr_inr, ladderSrc_inl, ladderTgt_inl,
      ladderH_inl_false, ladderH_inr_inr_true, ladderH_inr_inr_false]
    have h := ladderC_sub_ladderD_eq_ladderB_diff hn i₂ i₁
    linarith
  · simp only [ladderSrc_inl, ladderTgt_inl, ladderSrc_inr_inl, ladderTgt_inr_inl,
      ladderH_inr_inl_true, ladderH_inr_inl_false, ladderH_inl_true]
    exact (ladderC_sub_ladderD_eq_ladderB_diff hn i₁ i₂).symm
  · simp only [ladderSrc_inr_inl, ladderTgt_inr_inl, ladderH_inr_inl_true]
    rw [ladderC_sub_succ hn i₂ i₁, ladderC_sub_succ hn i₁ i₂]
    by_cases hij : i₁ = i₂ <;> simp [hij, eq_comm, min_comm, max_comm]
  · simp only [ladderSrc_inr_inr, ladderTgt_inr_inr, ladderSrc_inr_inl, ladderTgt_inr_inl,
      ladderH_inr_inl_false, ladderH_inr_inr_true]
    rw [ladderD_sub_succ hn i₂ i₁, ladderD_sub_succ hn i₁ i₂, min_comm, max_comm]
  · simp only [ladderSrc_inl, ladderTgt_inl, ladderSrc_inr_inr, ladderTgt_inr_inr,
      ladderH_inr_inr_true, ladderH_inr_inr_false, ladderH_inl_false]
    have h := ladderC_sub_ladderD_eq_ladderB_diff hn i₁ i₂
    linarith
  · simp only [ladderSrc_inr_inl, ladderTgt_inr_inl, ladderSrc_inr_inr, ladderTgt_inr_inr,
      ladderH_inr_inr_true, ladderH_inr_inl_false]
    rw [ladderD_sub_succ hn i₂ i₁, ladderD_sub_succ hn i₁ i₂, min_comm, max_comm]
  · simp only [ladderSrc_inr_inr, ladderTgt_inr_inr, ladderH_inr_inr_false]
    rw [ladderC_sub_succ hn i₂ i₁, ladderC_sub_succ hn i₁ i₂]
    by_cases hij : i₁ = i₂ <;> simp [hij, eq_comm, min_comm, max_comm]

/-- **Theorem**: the Moore–Penrose pseudoinverse of `Q(L_n)`
equals `ladderH n` for all `1 ≤ n`. -/
theorem ladderQ_pinv_eq {n : ℕ} (hn : 1 ≤ n) : (ladderQ n).pinv = ladderH n := by
  have hQH := ladderQ_mul_ladderH hn
  have hH1 := ladderH_mulVec_one hn
  have hJQ : allOnesMatrix (LadderVertex n) * ladderQ n = 0 := by
    ext u e
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [allOnesMatrix_apply, one_mul, ladderQ_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hHJ : ladderH n * allOnesMatrix (LadderVertex n) = 0 := by
    ext e v
    simpa [Matrix.mul_apply, allOnesMatrix_apply, Matrix.mulVec, dotProduct] using congrFun hH1 e
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hQH, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJQ, smul_zero, sub_zero]
  · rw [Matrix.mul_assoc, hQH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hHJ, smul_zero,
      sub_zero]
  · rw [hQH, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul]
    have hJ : (allOnesMatrix (LadderVertex n))ᵀ = allOnesMatrix (LadderVertex n) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_allOnesMatrix (V := LadderVertex n)).eq
    rw [hJ]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_ladderH_mul_ladderQ hn

/-- Spoke entry of `Q(L_n)⁺` for `1 ≤ n`: `(Q(L_n)⁺)_{f_i, u_j^b} = ± b_{i, j}`. -/
theorem ladderQ_pinv_spoke {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (b : Bool) :
    (ladderQ n).pinv (.inl i) (j, b) = (if b then (1 : ℝ) else -1) * ladderB n i j := by
  rw [ladderQ_pinv_eq hn]
  cases b <;> simp

/-- Rim entry of `Q(L_n)⁺` for `1 ≤ n`: `(Q(L_n)⁺)_{e_i^{b'}, u_j^b}` equals `C_{i, j}` when
`b = b'` and `D_{i, j}` when `b ≠ b'`. -/
theorem ladderQ_pinv_rim {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) (j : Fin n) (b b' : Bool) :
    (ladderQ n).pinv (if b' then .inr (.inl i) else .inr (.inr i)) (j, b) =
      if b = b' then ladderC n i j else ladderD n i j := by
  rw [ladderQ_pinv_eq hn]
  cases b <;> cases b' <;> simp

/-! ### 3. Corollary on `\mathcal{B}` and Spoke Contractions `s(L_n / f_i)` -/

/-- The scaled spoke matrix `\mathcal{B} = 2 s(L_n) B = 2 s_n B`. -/
noncomputable def ladderScriptB (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * (seqS n : ℝ)) • ladderB n

/-- Definitional formula for `ladderScriptB`. -/
theorem ladderScriptB_def (n : ℕ) : ladderScriptB n = (2 * (seqS n : ℝ)) • ladderB n := by
  rfl

/-- Spanning-tree form `\mathcal{B} = 2 s(L_n) B`. -/
theorem ladderScriptB_eq_two_mul_spanningTreeCount (n : ℕ) :
    ladderScriptB n = (2 * ((ladderMultigraph n).spanningTreeCount : ℝ)) • ladderB n := by
  rw [ladderScriptB_def, ladder_spanningTreeCount_real]

/-- Entrywise formula for `ladderScriptB n`:
`\mathcal{B}_{i, j} = a_{min i j + 1} * a_{n - max i j}`. -/
@[simp] theorem ladderScriptB_apply (n : ℕ) (i j : Fin n) :
    ladderScriptB n i j = ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) := by
  have hn : 1 ≤ n := Nat.one_le_of_lt i.isLt
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  rw [ladderScriptB_def, Matrix.smul_apply, smul_eq_mul, ladderB_apply]
  field_simp [hs0]

/-- Symmetry `(ladderScriptB n)ᵀ = ladderScriptB n`. -/
theorem ladderScriptB_transpose (n : ℕ) : (ladderScriptB n)ᵀ = ladderScriptB n := by
  rw [ladderScriptB_def, Matrix.transpose_smul, ladderB_transpose]

/-- **Corollary (part 1, `main.tex:317,322-327`)**: `\mathcal{B} *ᵥ 1 = s_n • 1`. -/
theorem ladderScriptB_mulVec_one {n : ℕ} (hn : 1 ≤ n) :
    ladderScriptB n *ᵥ (1 : Fin n → ℝ) = (seqS n : ℝ) • 1 := by
  have hconn := ladderMultigraph_connected hn
  rw [ladderMultigraph_def] at hconn
  have hrow_sum : ∀ j : Fin n, ∑ i : Fin n, ladderB n i j = 1 / 2 := fun j ↦ by
    have hsum :
        ∑ k : Fin n, ∑ e : LadderEdge n,
            ladderQ n (k, true) e * (ladderQ n).pinv e (j, true) =
          1 / 2 := by
      have hcut : ∀ k : Fin n,
          ∑ e : LadderEdge n, ladderQ n (k, true) e * (ladderQ n).pinv e (j, true) =
            (if k = j then (1 : ℝ) else 0) - (2 * (n : ℝ))⁻¹ := fun k ↦ by
        rw [ladderQ_def]
        simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Prod.mk.injEq, mul_comm,
          Nat.cast_mul, Nat.cast_ofNat] using
          orientedCut_sum_mul_pinv_apply hconn (k, true) (j, true)
      simp only [hcut, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.sum_mul] at hsum
    have hcolQ : ∀ e : LadderEdge n, ∑ k : Fin n, ladderQ n (k, true) e =
        match e with | .inl _ => 1 | .inr (.inl _) => 0 | .inr (.inr _) => 0 := fun e ↦ by
      rcases e with i | i | i
      · simp [ladderQ_apply, ladderSrc_inl, ladderTgt_inl]
      · simp [ladderQ_apply, ladderSrc_inr_inl, ladderTgt_inr_inl]
      · simp [ladderQ_apply, ladderSrc_inr_inr, ladderTgt_inr_inr]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simp_rw [hcolQ, one_mul, zero_mul, Finset.sum_const_zero, add_zero, ladderQ_pinv_eq hn,
      ladderH_inl_true] at hsum
    exact hsum
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul,
    ladderScriptB_def, Matrix.smul_apply, ← Finset.mul_sum]
  have hcol : ∑ j : Fin n, ladderB n i j = ∑ j : Fin n, ladderB n j i :=
    Finset.sum_congr rfl fun j _ ↦ congrFun (congrFun (ladderB_transpose n) j) i
  rw [hcol, hrow_sum i]
  ring

/-- Spanning-tree form of `\mathcal{B} *ᵥ 1`: `\mathcal{B} *ᵥ 1 = s(L_n) • 1`. -/
theorem ladderScriptB_mulVec_one_spanningTreeCount {n : ℕ} (hn : 1 ≤ n) :
    ladderScriptB n *ᵥ (1 : Fin n → ℝ) = ((ladderMultigraph n).spanningTreeCount : ℝ) • 1 := by
  rw [ladder_spanningTreeCount_real]
  exact ladderScriptB_mulVec_one hn

/-- Electrical resistance across spoke `f_i` equals the spanning-tree contraction ratio
`s(L_n / f_i) / s(L_n)` (`main.tex:329`). -/
theorem ladder_effectiveResistance_spoke_eq_ratio {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (ladderNet n).effectiveResistance (i, true) (i, false) =
      (((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) /
        ((ladderMultigraph n).spanningTreeCount : ℝ) := by
  classical
  have hconn : (toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))).Connected := by
    rw [← ladderMultigraph_def]
    exact ladderMultigraph_connected hn
  have he : (toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))).IsLink (.inl i)
      (i, true) (i, false) :=
    (toMultigraph_isLink ladderTgt ladderSrc (.inl i) (i, true) (i, false)).mpr
      (.inr ⟨ladderTgt_inl i, ladderSrc_inl i⟩)
  have huv : ((i, true) : LadderVertex n) ≠ (i, false) := by simp
  have hf : Sum.inl i ∈ E(toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))) := by
    rw [toMultigraph_edgeSet]
    exact Set.mem_univ _
  have hnloop :
      ∀ x, ¬ (toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))).IsLoopAt (.inl i) x :=
    fun x h ↦ by
      have hx := (toMultigraph_isLink ladderTgt ladderSrc (.inl i) x x).mp h
      rw [ladderTgt_inl, ladderSrc_inl] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact huv (h2.trans h1.symm)
  have h1 := toMultigraph_effectiveResistance_eq_toResistorNetwork
    (ladderTgt (n := n)) (ladderSrc (n := n)) (i, true) (i, false)
  have h2 := Graph.effectiveResistance_eq_spanningTreeProb
    (toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))) hconn he huv
  have h3 := Graph.spanningTreeProb_eq_div_contract hf hnloop
  rw [← ladderNet_def] at h1
  rw [← h1, h2, h3, ← ladderMultigraph_def]

/-- Closed-form effective resistance across spoke `f_i`:
`r(u_i^+, u_i^-) = a_{i + 1} * a_{n - i} / s_n`. -/
theorem ladder_effectiveResistance_spoke {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (ladderNet n).effectiveResistance (i, true) (i, false) =
      ((seqA (i.1 + 1) * seqA (n - i.1) : ℤ) : ℝ) / (seqS n : ℝ) := by
  have hconn := ladderMultigraph_connected hn
  rw [ladderMultigraph_def] at hconn
  let vs : ℕ → LadderVertex n := fun k ↦ if k = 0 then (i, true) else (i, false)
  let es : ℕ → LadderEdge n := fun _ ↦ .inl i
  have hv0 : vs 0 = (i, true) := rfl
  have hv1 : vs 1 = (i, false) := rfl
  have hstep : ∀ k < 1, ladderSrc (es k) = vs k ∧ ladderTgt (es k) = vs (k + 1) := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [vs, es]
  rw [ladderNet_def, orientedWalkResistance_forward hconn 1 vs es hv0 hv1 hstep,
    Finset.sum_range_one, ← ladderQ_def, ladderQ_pinv_spoke hn i i true,
    ladderQ_pinv_spoke hn i i false]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, ladderB_apply, min_self, max_self]
  ring

/-- **Corollary (part 2, `main.tex:318,332`)**: `\mathcal{B}_{i, i} = a_{i + 1} * a_{n - i}`. -/
theorem ladderScriptB_diag_eq_seqA (n : ℕ) (i : Fin n) :
    ladderScriptB n i i = (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ) := by
  rw [ladderScriptB_apply, min_self, max_self, Int.cast_mul]

/-- **Corollary (part 2, `main.tex:318,332`)**: `\mathcal{B}_{i, i} = s(L_n / f_i)`. -/
theorem ladderScriptB_diag_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ladderScriptB n i i =
      (((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) := by
  rw [ladderScriptB_diag_eq_seqA, ladder_contract_spoke_spanningTreeCount_real hn i]

/-! ### 4. Resistance Distance -/

section ResistanceHelpers

private lemma sum_fin_ladderC_left {n d : ℕ} (hn : 1 ≤ n) {i j : Fin n}
    (hd : i.1 + (d + 1) = j.1) :
    (∑ k : Fin (d + 1),
        ladderC n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ i) =
      ((d + 1 : ℕ) : ℝ) / 2 -
        (∑ k : Fin (d + 1), ((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ))) +
        ((seqA (i.1 + 1) * seqA (n - i.1) - seqA (i.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) /
          (4 * (seqS n : ℝ)) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hj := j.isLt
  have hsum_tail_S :
      2 * (∑ k : Fin d, (seqS (n - (i.1 + k.1 + 2)) : ℝ)) =
        (seqA (n - i.1 - 1) : ℝ) - (seqA (n - j.1) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (seqS (n - (i.1 + k + 2)) : ℝ)) d]
    have hbij :
        ∑ k ∈ Finset.range d, seqS (n - (i.1 + k + 2)) =
          ∑ m ∈ Finset.Ico (n - j.1) (n - i.1 - 1), seqS m := by
      refine Finset.sum_bij (fun k _ ↦ n - (i.1 + k + 2))
        (fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have hk₁' := Finset.mem_range.mp hk₁
          have hk₂' := Finset.mem_range.mp hk₂
          omega)
        (fun m hm ↦ by
          have hm' := Finset.mem_Ico.mp hm
          exact ⟨n - i.1 - 2 - m, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    have hico := two_mul_sum_Ico_seqS (a := n - j.1) (b := n - i.1 - 1) (by omega)
    rw [← hbij] at hico
    exact_mod_cast hico
  have hS_tail :
      (∑ k : Fin d, (seqS (n - (i.1 + k.1 + 2)) : ℝ)) =
        ((seqA (n - i.1 - 1) : ℝ) - (seqA (n - j.1) : ℝ)) / 2 := by
    linarith
  have h2S_i : (seqS (i.1 + 1) : ℝ) = ((seqA (i.1 + 2) : ℝ) - (seqA (i.1 + 1) : ℝ)) / 2 := by
    have h : (2 : ℝ) * (seqS (i.1 + 1) : ℝ) = (seqA (i.1 + 2) : ℝ) - (seqA (i.1 + 1) : ℝ) := by
      exact_mod_cast two_mul_seqS_eq_sub (i.1 + 1)
    linarith
  have h2Sn : (seqS n : ℝ) = ((seqA (n + 1) : ℝ) - (seqA n : ℝ)) / 2 := by
    have h : (2 : ℝ) * (seqS n : ℝ) = (seqA (n + 1) : ℝ) - (seqA n : ℝ) := by
      exact_mod_cast two_mul_seqS_eq_sub n
    linarith
  have hsub_A : (seqA (n + 1) : ℝ) - (seqA n : ℝ) =
      (seqA (i.1 + 2) : ℝ) * (seqA (n - i.1) : ℝ) -
        (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1 - 1) : ℝ) := by
    have h := seqA_succ_sub_eq (n := n) (k := i.1 + 1) (by omega)
    rw [show n - (i.1 + 1) + 1 = n - i.1 by omega, show n - (i.1 + 1) = n - i.1 - 1 by omega,
      show i.1 + 1 + 1 = i.1 + 2 by omega] at h
    exact_mod_cast h
  rw [Fin.sum_univ_succ]
  have hfirst : ladderC n ⟨i.1, by omega⟩ i =
      1 - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
        ((seqA (n - i.1) : ℝ) * (seqS (i.1 + 1) : ℝ)) / (2 * (seqS n : ℝ)) := by
    rw [ladderC_apply]
    simp
  have htail_entry : ∀ k : Fin d,
      ladderC n ⟨i.1 + (k.succ).1, by have := k.isLt; omega⟩ i =
        (1 / 2 : ℝ) - ((i.1 + (k.succ).1 : ℝ) + 1) / (2 * (n : ℝ)) +
          ((seqA (i.1 + 1) : ℝ) / (2 * (seqS n : ℝ))) * (seqS (n - (i.1 + k.1 + 2)) : ℝ) :=
    fun k ↦ by
      rw [ladderC_apply]
      dsimp only
      simp only [Fin.val_succ]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        show i.1 + (k.1 + 1) + 1 = i.1 + k.1 + 2 by omega]
      push_cast
      ring
  have htail_sum :
      ∑ k : Fin d, ladderC n ⟨i.1 + (k.succ).1, by have := k.isLt; omega⟩ i =
        (d : ℝ) / 2 -
          (∑ k : Fin d, ((i.1 + (k.succ).1 : ℝ) + 1) / (2 * (n : ℝ))) +
          ((seqA (i.1 + 1) : ℝ) / (2 * (seqS n : ℝ))) *
            ∑ k : Fin d, (seqS (n - (i.1 + k.1 + 2)) : ℝ) := by
    simp_rw [htail_entry, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  change ladderC n ⟨i.1, by omega⟩ i +
      (∑ k : Fin d, ladderC n ⟨i.1 + (k.succ).1, by have := k.isLt; omega⟩ i) = _
  rw [hfirst, htail_sum, hS_tail, Fin.sum_univ_succ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero]
  set S_k : ℝ := ∑ k : Fin d, ((i.1 + (k.succ).1 : ℝ) + 1) / (2 * (n : ℝ))
  have hcomb :
      1 - ((i.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (n - i.1) : ℝ) * (seqS (i.1 + 1) : ℝ)) / (2 * (seqS n : ℝ)) +
          ((d : ℝ) / 2 - S_k +
            ((seqA (i.1 + 1) : ℝ) / (2 * (seqS n : ℝ))) *
              (((seqA (n - i.1 - 1) : ℝ) - (seqA (n - j.1) : ℝ)) / 2)) =
        ((d + 1 : ℕ) : ℝ) / 2 - (((i.1 : ℝ) + 1) / (2 * (n : ℝ)) + S_k) +
          ((seqA (i.1 + 1) * seqA (n - i.1) - seqA (i.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) /
            (4 * (seqS n : ℝ)) := by
    rw [h2S_i]
    push_cast
    field_simp [hs0]
    rw [h2Sn, hsub_A]
    ring
  exact hcomb

private lemma sum_fin_ladderC_right {n d : ℕ} (hn : 1 ≤ n) {i j : Fin n}
    (hd : i.1 + (d + 1) = j.1) :
    (∑ k : Fin (d + 1),
        ladderC n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ j) =
      -(∑ k : Fin (d + 1), ((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ))) +
        ((seqA (i.1 + 1) * seqA (n - j.1) - seqA (j.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) /
          (4 * (seqS n : ℝ)) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hterm : ∀ k : Fin (d + 1),
      ladderC n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ j =
        -((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ)) -
          ((seqA (n - j.1) : ℝ) / (2 * (seqS n : ℝ))) * (seqS (i.1 + k.1 + 1) : ℝ) := fun k ↦ by
    have hk := k.isLt
    have hle : i.1 + k.1 ≤ j.1 := by omega
    have hne : i.1 + k.1 ≠ j.1 := by omega
    rw [ladderC_apply]
    simp only [hle, hne, ↓reduceIte]
    push_cast
    ring
  have hsum_seqS :
      2 * (∑ k : Fin (d + 1), (seqS (i.1 + k.1 + 1) : ℝ)) =
        (seqA (j.1 + 1) : ℝ) - (seqA (i.1 + 1) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (seqS (i.1 + k + 1) : ℝ)) (d + 1)]
    have hbij :
        ∑ k ∈ Finset.range (d + 1), seqS (i.1 + k + 1) =
          ∑ m ∈ Finset.Ico (i.1 + 1) (j.1 + 1), seqS m := by
      refine Finset.sum_bij (fun k _ ↦ i.1 + k + 1)
        (fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          have hm' := Finset.mem_Ico.mp hm
          exact ⟨m - (i.1 + 1), Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    have hico := two_mul_sum_Ico_seqS (a := i.1 + 1) (b := j.1 + 1) (by omega)
    rw [← hbij] at hico
    exact_mod_cast hico
  have hS :
      ∑ k : Fin (d + 1), (seqS (i.1 + k.1 + 1) : ℝ) =
        ((seqA (j.1 + 1) : ℝ) - (seqA (i.1 + 1) : ℝ)) / 2 := by
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hS, neg_div, Finset.sum_neg_distrib]
  push_cast
  field_simp [hs0]
  ring

private lemma sum_fin_ladderD_right {n d : ℕ} (hn : 1 ≤ n) {i j : Fin n}
    (hd : i.1 + (d + 1) = j.1) :
    (∑ k : Fin (d + 1),
        ladderD n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ j) =
      -(∑ k : Fin (d + 1), ((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ))) +
        ((seqA (j.1 + 1) * seqA (n - j.1) - seqA (i.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) /
          (4 * (seqS n : ℝ)) := by
  have hterm : ∀ k : Fin (d + 1),
      ladderD n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ j =
        -2 * (((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ))) -
          ladderC n ⟨i.1 + k.1, by have := k.isLt; have := j.isLt; omega⟩ j := fun k ↦ by
    have hk := k.isLt
    have hadd := ladderC_add_ladderD n ⟨i.1 + k.1, by have := j.isLt; omega⟩ j
    have hnot : ¬ (j.1 ≤ i.1 + k.1) := by omega
    simp only [hnot, ↓reduceIte, zero_sub] at hadd
    push_cast at hadd
    have hdiv :
        -2 * (((i.1 + k.1 : ℝ) + 1) / (2 * (n : ℝ))) = -(((i.1 + k.1 : ℝ) + 1) / (n : ℝ)) := by
      ring
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fin_ladderC_right hn hd]
  push_cast
  ring

private def railFlipIso (n : ℕ) : ladderSimpleGraph n ≃g ladderSimpleGraph n where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := Prod.ext rfl (Bool.not_not p.2)
  right_inv p := Prod.ext rfl (Bool.not_not p.2)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, ladderSimpleGraph_adj]
    cases u.2 <;> cases v.2 <;> simp

private lemma ladder_effectiveResistance_flip {n : ℕ} (i j : Fin n) (b b' : Bool) :
    (ladderNet n).effectiveResistance (i, !b) (j, !b') =
      (ladderNet n).effectiveResistance (i, b) (j, b') := by
  rw [ladderResistance_eq_simple, ladderResistance_eq_simple]
  exact SimpleGraph.effectiveResistance_map_iso (railFlipIso n) 1 (i, b) (j, b')

private lemma ladder_effectiveResistance_true_of_lt {n : ℕ} (hn : 1 ≤ n) {i j : Fin n}
    (hij : i.1 < j.1) (b' : Bool) :
    (ladderNet n).effectiveResistance (i, true) (j, b') =
      ((j.1 - i.1 : ℕ) : ℝ) / 2 -
        (if b' then (1 : ℝ) else -1) *
          ((seqA (i.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  have hconn := ladderMultigraph_connected hn
  rw [ladderMultigraph_def] at hconn
  rw [ladder_contract_spoke_spanningTreeCount_real hn i,
    ladder_contract_spoke_spanningTreeCount_real hn j]
  set d := j.1 - i.1 - 1
  have hd : i.1 + (d + 1) = j.1 := by omega
  have hsub_eq : j.1 - i.1 = d + 1 := by omega
  have hj_lt := j.isLt
  cases b'
  · let vs : ℕ → LadderVertex n := fun k ↦
      if hk : k ≤ d + 1 then (⟨i.1 + k, by omega⟩, true) else (j, false)
    let es : ℕ → LadderEdge n := fun k ↦
      if hk : k < d + 1 then .inr (.inl ⟨i.1 + k, by omega⟩) else .inl j
    have hv0 : vs 0 = (i, true) := by simp [vs]
    have hvd : vs (d + 2) = (j, false) := by simp [vs]
    have hstep : ∀ k < d + 2, ladderSrc (es k) = vs k ∧ ladderTgt (es k) = vs (k + 1) :=
      fun k hk ↦ by
        by_cases hkd : k < d + 1
        · have hk1 : k + 1 ≤ d + 1 := hkd
          simp only [vs, es, hkd, hkd.le, hk1, ↓reduceDIte, ladderSrc_inr_inl, ladderTgt_inr_inl,
            add_assoc, and_self]
        · have hkeq : k = d + 1 := by omega
          subst hkeq
          simp only [vs, es, lt_irrefl, le_refl, ↓reduceDIte, show ¬ (d + 1 + 1 ≤ d + 1) by omega,
            ladderSrc_inl, ladderTgt_inl]
          exact ⟨Prod.ext (Fin.ext hd.symm) rfl, trivial⟩
    rw [ladderNet_def, orientedWalkResistance_forward hconn (d + 2) vs es hv0 hvd hstep,
      Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    simp_rw [← ladderQ_def]
    have hcongr :
        (∑ k : Fin (d + 1),
            ((ladderQ n).pinv (es k.1) (i, true) - (ladderQ n).pinv (es k.1) (j, false))) =
          ∑ k : Fin (d + 1),
            (ladderC n ⟨i.1 + k.1, by have := k.isLt; omega⟩ i -
              ladderD n ⟨i.1 + k.1, by have := k.isLt; omega⟩ j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk := k.isLt
        have hesk : es k.1 = .inr (.inl ⟨i.1 + k.1, by omega⟩) := by
          simp only [es, hk, ↓reduceDIte]
        rw [hesk, ladderQ_pinv_eq hn, ladderH_inr_inl_true, ladderH_inr_inl_false]
    have hesd : es (d + 1) = .inl j := by simp [es]
    rw [hcongr, hesd, ladderQ_pinv_spoke hn j i true, ladderQ_pinv_spoke hn j j false,
      Finset.sum_sub_distrib, sum_fin_ladderC_left hn hd, sum_fin_ladderD_right hn hd,
      ladderB_apply, ladderB_apply]
    have hmin1 : min j.1 i.1 = i.1 := Nat.min_eq_right hij.le
    have hmax1 : max j.1 i.1 = j.1 := Nat.max_eq_left hij.le
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, sub_neg_eq_add, hmin1, hmax1,
      min_self, max_self, hsub_eq]
    push_cast
    field_simp [hs0]
    ring
  · let vs : ℕ → LadderVertex n := fun k ↦ (⟨i.1 + min k (d + 1), by omega⟩, true)
    let es : ℕ → LadderEdge n := fun k ↦ .inr (.inl ⟨i.1 + min k d, by omega⟩)
    have hv0 : vs 0 = (i, true) := by simp [vs]
    have hvd : vs (d + 1) = (j, true) := by
      simp only [vs, min_self]
      exact Prod.ext (Fin.ext hd) rfl
    have hstep : ∀ k < d + 1, ladderSrc (es k) = vs k ∧ ladderTgt (es k) = vs (k + 1) :=
      fun k hk ↦ by
        simp only [vs, es, ladderSrc_inr_inl, ladderTgt_inr_inl,
          show min k d = k by omega, show min k (d + 1) = k by omega,
          show min (k + 1) (d + 1) = k + 1 by omega, add_assoc, and_self]
    rw [ladderNet_def, orientedWalkResistance_forward hconn (d + 1) vs es hv0 hvd hstep,
      ← Fin.sum_univ_eq_sum_range]
    simp_rw [← ladderQ_def]
    have hcongr :
        (∑ k : Fin (d + 1),
            ((ladderQ n).pinv (es k.1) (i, true) - (ladderQ n).pinv (es k.1) (j, true))) =
          ∑ k : Fin (d + 1),
            (ladderC n ⟨i.1 + k.1, by have := k.isLt; omega⟩ i -
              ladderC n ⟨i.1 + k.1, by have := k.isLt; omega⟩ j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk := k.isLt
        have hesk : es k.1 = .inr (.inl ⟨i.1 + k.1, by omega⟩) := by
          simp [es, show min k.1 d = k.1 by omega]
        rw [hesk, ladderQ_pinv_eq hn, ladderH_inr_inl_true, ladderH_inr_inl_true]
    rw [hcongr, Finset.sum_sub_distrib, sum_fin_ladderC_left hn hd, sum_fin_ladderC_right hn hd]
    simp only [↓reduceIte, one_mul, hsub_eq]
    push_cast
    field_simp [hs0]
    ring

private lemma dist_le_walk_length_ladderSimple {n : ℕ} {u v : LadderVertex n}
    (w : (ladderSimpleGraph n).Walk u v) :
    max u.1.1 v.1.1 - min u.1.1 v.1.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases (ladderSimpleGraph_adj n a b).mp hadj with ⟨hpath, _⟩ | ⟨heq, _⟩
    · have hstep := SimpleGraph.pathGraph_adj.mp hpath
      omega
    · have hval : a.1.1 = b.1.1 := congrArg Fin.val heq
      omega

private lemma exists_walk_length_ladderSimple {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.1 + d = v.1 →
      ∃ w : (ladderSimpleGraph n).Walk (u, true) (v, true), w.length = d
  | 0, u, v, huv => by
    obtain rfl : u = v := Fin.ext (by omega)
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, huv => by
    let u' : Fin n := ⟨u.1 + 1, by have := v.isLt; omega⟩
    have hadj : (ladderSimpleGraph n).Adj (u, true) (u', true) :=
      (ladderSimpleGraph_adj n _ _).mpr (.inl ⟨SimpleGraph.pathGraph_adj.mpr (.inl rfl), rfl⟩)
    obtain ⟨w', hw'⟩ := exists_walk_length_ladderSimple d u' v (by dsimp [u']; omega)
    exact ⟨.cons hadj w', by simp [hw']⟩

end ResistanceHelpers

/-- Graph distance along the top rail of `ladderSimpleGraph n`:
`dist(u_i^+, u_j^+) = max i j - min i j`. -/
theorem ladderSimpleGraph_dist_true (n : ℕ) (i j : Fin n) :
    (ladderSimpleGraph n).dist (i, true) (j, true) = max i.1 j.1 - min i.1 j.1 := by
  have hed : (ladderSimpleGraph n).edist (i, true) (j, true) =
      ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rcases le_total i.1 j.1 with hij | hji
      · obtain ⟨w, hw⟩ := exists_walk_length_ladderSimple (j.1 - i.1) i j (by omega)
        exact (SimpleGraph.edist_le w).trans_eq (by
          rw [hw, Nat.max_eq_right hij, Nat.min_eq_left hij])
      · obtain ⟨w, hw⟩ := exists_walk_length_ladderSimple (i.1 - j.1) j i (by omega)
        exact (SimpleGraph.edist_le w.reverse).trans_eq (by
          rw [SimpleGraph.Walk.length_reverse, hw, Nat.max_eq_left hji, Nat.min_eq_right hji])
    · rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      exact Nat.cast_le.mpr (dist_le_walk_length_ladderSimple w)
  rw [SimpleGraph.dist, hed, ENat.toNat_natCast]

/-- **Theorem (`\label{ladder graph: resistance distance matrix}`, ordered `i ≤ j` form)**:
for `1 ≤ n` and `i ≤ j`,
`r(u_i^ε, u_j^{ε'}) = (j - i)/2 - εε' a_{i+1} a_{n-j}/(2 s_n) + (s(L_n/f_i) + s(L_n/f_j))/(4 s_n)`.
-/
theorem ladder_effectiveResistance_of_le {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≤ j)
    (b b' : Bool) :
    (ladderNet n).effectiveResistance (i, b) (j, b') =
      ((j.1 - i.1 : ℕ) : ℝ) / 2 -
        (if b = b' then (1 : ℝ) else -1) *
          ((seqA (i.1 + 1) * seqA (n - j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [ladder_contract_spoke_spanningTreeCount_real hn i, Nat.sub_self, Nat.cast_zero, zero_div,
      zero_sub]
    cases b <;> cases b'
    · rw [ResistorNetwork.effectiveResistance_self]; simp; field_simp [hs0]; ring
    · rw [ResistorNetwork.effectiveResistance_symm, ladder_effectiveResistance_spoke hn i]
      simp; field_simp [hs0]; ring
    · rw [ladder_effectiveResistance_spoke hn i]
      simp; field_simp [hs0]; ring
    · rw [ResistorNetwork.effectiveResistance_self]; simp; field_simp [hs0]; ring
  · cases b
    · rw [show (i, false) = (i, !true) from rfl, show (j, b') = (j, !!b') from by cases b' <;> rfl,
        ladder_effectiveResistance_flip]
      have hres := ladder_effectiveResistance_true_of_lt hn hlt (!b')
      cases b' <;> simpa using hres
    · simpa using ladder_effectiveResistance_true_of_lt hn hlt b'

/-- **Theorem (`\label{ladder graph: resistance distance matrix}`, general symmetric form)**:
closed-form effective resistance on `ladderNet n` for all `i, j : Fin n` and `b, b' : Bool`. -/
theorem ladder_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (b b' : Bool) :
    (ladderNet n).effectiveResistance (i, b) (j, b') =
      ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) / 2 -
        (if b = b' then (1 : ℝ) else -1) *
          ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  rcases le_total i j with hij | hji
  · rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
    exact ladder_effectiveResistance_of_le hn hij b b'
  · rw [ResistorNetwork.effectiveResistance_symm, Nat.min_eq_right hji, Nat.max_eq_left hji,
      ladder_effectiveResistance_of_le hn hji b' b]
    have hite : (if b' = b then (1 : ℝ) else -1) = if b = b' then (1 : ℝ) else -1 := by
      by_cases hbb : b = b'
      · subst hbb; simp
      · simp [hbb, Ne.symm hbb]
    rw [hite, add_comm (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)]

/-- Distance-annotated form of `ladder_effectiveResistance` matching
`d = d(u_i^+, u_j^+)` in `main.tex:341-342`. -/
theorem ladder_effectiveResistance_dist {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (b b' : Bool) :
    (ladderNet n).effectiveResistance (i, b) (j, b') =
      ((ladderSimpleGraph n).dist (i, true) (j, true) : ℝ) / 2 -
        (if b = b' then (1 : ℝ) else -1) *
          ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  rw [ladderSimpleGraph_dist_true]
  exact ladder_effectiveResistance hn i j b b'

/-- Simple-graph form of `ladder_effectiveResistance` on `ladderSimpleGraph n` (`1 ≤ n`). -/
theorem ladderSimple_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (b b' : Bool) :
    (ladderSimpleGraph n).effectiveResistance 1 (i, b) (j, b') =
      ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) / 2 -
        (if b = b' then (1 : ℝ) else -1) *
          ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  rw [← ladderResistance_eq_simple]
  exact ladder_effectiveResistance hn i j b b'

/-- Box-product form of `ladder_effectiveResistance` on `P_n □ P_2` (`1 ≤ n`). -/
theorem ladderBoxProd_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (c₁ c₂ : Fin 2) :
    ((pathGraph n).boxProd (pathGraph 2)).effectiveResistance 1 (i, c₁) (j, c₂) =
      ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) / 2 -
        (if c₁ = c₂ then (1 : ℝ) else -1) *
          ((seqA (min i.1 j.1 + 1) * seqA (n - max i.1 j.1) : ℤ) : ℝ) / (2 * (seqS n : ℝ)) +
        ((((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) +
          (((ladderMultigraph n).contractEdges {Sum.inl j}).spanningTreeCount : ℝ)) /
          (4 * (seqS n : ℝ)) := by
  let b₁ : Bool := decide (c₁ = 0)
  let b₂ : Bool := decide (c₂ = 0)
  have hc₁ : ladderSimpleIsoBoxProd n (i, b₁) = (i, c₁) := by
    rw [ladderSimpleIsoBoxProd_apply]
    fin_cases c₁ <;> rfl
  have hc₂ : ladderSimpleIsoBoxProd n (j, b₂) = (j, c₂) := by
    rw [ladderSimpleIsoBoxProd_apply]
    fin_cases c₂ <;> rfl
  have hbb : (b₁ = b₂) ↔ (c₁ = c₂) := by
    fin_cases c₁ <;> fin_cases c₂ <;> simp [b₁, b₂]
  rw [← hc₁, ← hc₂, SimpleGraph.effectiveResistance_map_iso (ladderSimpleIsoBoxProd n),
    ladderSimple_effectiveResistance hn]
  simp only [hbb]

/-! ### 5. Kirchhoff Index Corollary (`main.tex:380-392`) -/

section KirchhoffHelpers

private lemma sum_range_cast_nat (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_max_sub_min_eq (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) =
      2 * (pathGraph n).kirchhoffIndex := by
  rw [SimpleGraph.kirchhoffIndex_pathGraph]
  suffices h : ∑ i : Fin n, ∑ j : Fin n, ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 by
    rw [h]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, max_self, min_self,
      Nat.sub_self, Nat.cast_zero, add_zero]
    have hright : ∀ i : Fin n, ((max i.1 n - min i.1 n : ℕ) : ℝ) = (n : ℝ) - (i.1 : ℝ) :=
      fun i ↦ by
        rw [Nat.max_eq_right i.isLt.le, Nat.min_eq_left i.isLt.le, Nat.cast_sub i.isLt.le]
    have hleft : ∀ j : Fin n, ((max n j.1 - min n j.1 : ℕ) : ℝ) = (n : ℝ) - (j.1 : ℝ) :=
      fun j ↦ by
        rw [Nat.max_eq_left j.isLt.le, Nat.min_eq_right j.isLt.le, Nat.cast_sub j.isLt.le]
    simp_rw [hright, hleft, Finset.sum_add_distrib, ih, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ))]
    have hsum := sum_range_cast_nat n
    push_cast
    linarith

private lemma sum_fin_seqA_mul_eq (n : ℕ) :
    ∑ i : Fin n, (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ) =
      (((n : ℝ) + 1) * (seqS n : ℝ) + (n : ℝ) * (seqA n : ℝ)) / 3 := by
  have hbij :
      ∑ i : Fin n, (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (seqA k : ℝ) * (seqA (n + 1 - k) : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun i _ ↦ by rw [show n + 1 - (i.1 + 1) = n - i.1 by omega])
  rw [hbij, sum_seqA_mul_eq_real']

end KirchhoffHelpers

/-- **Corollary (`main.tex:380-392`)**: Kirchhoff index of `ladderNet n` for all `1 ≤ n`:
`Kf(L_n) = (n ^ 2 / 3) * (n + 1 + a_n / s_n)`. -/
theorem ladder_kirchhoffIndex {n : ℕ} (hn : 1 ≤ n) :
    (ladderNet n).kirchhoffIndex =
      ((n : ℝ) ^ 2 / 3) * ((n : ℝ) + 1 + (seqA n : ℝ) / (seqS n : ℝ)) := by
  have hs0 : (seqS n : ℝ) ≠ 0 := seqS_cast_ne_zero hn
  rw [ResistorNetwork.kirchhoffIndex_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hquad : ∀ i j : Fin n,
      ((ladderNet n).effectiveResistance (i, true) (j, true) +
          (ladderNet n).effectiveResistance (i, true) (j, false)) +
        ((ladderNet n).effectiveResistance (i, false) (j, true) +
          (ladderNet n).effectiveResistance (i, false) (j, false)) =
        2 * ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) +
          (((seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ)) +
            ((seqA (j.1 + 1) : ℝ) * (seqA (n - j.1) : ℝ))) / (seqS n : ℝ) := fun i j ↦ by
    rw [ladder_effectiveResistance hn i j true true, ladder_effectiveResistance hn i j true false,
      ladder_effectiveResistance hn i j false true, ladder_effectiveResistance hn i j false false,
      ladder_contract_spoke_spanningTreeCount_real hn i,
      ladder_contract_spoke_spanningTreeCount_real hn j]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, one_mul, neg_mul]
    ring
  simp_rw [← Finset.sum_add_distrib, hquad, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsym_sum :
      ∑ i : Fin n, ∑ j : Fin n,
          (((seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ)) +
            ((seqA (j.1 + 1) : ℝ) * (seqA (n - j.1) : ℝ))) / (seqS n : ℝ) =
        2 * (n : ℝ) * (∑ i : Fin n, (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ)) /
          (seqS n : ℝ) := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hsym_sum, sum_max_sub_min_eq n, SimpleGraph.kirchhoffIndex_pathGraph, sum_fin_seqA_mul_eq]
  field_simp [hs0]
  ring

/-- Simple-graph Kirchhoff index of `ladderSimpleGraph n` for all `1 ≤ n`. -/
theorem ladderSimple_kirchhoffIndex {n : ℕ} (hn : 1 ≤ n) :
    (ladderSimpleGraph n).kirchhoffIndex =
      ((n : ℝ) ^ 2 / 3) * ((n : ℝ) + 1 + (seqA n : ℝ) / (seqS n : ℝ)) := by
  rw [← ladderKirchhoff_eq_simple]
  exact ladder_kirchhoffIndex hn

/-- Box-product Kirchhoff index of `P_n □ P_2` for all `1 ≤ n`. -/
theorem ladderBoxProd_kirchhoffIndex {n : ℕ} (hn : 1 ≤ n) :
    ((pathGraph n).boxProd (pathGraph 2)).kirchhoffIndex =
      ((n : ℝ) ^ 2 / 3) * ((n : ℝ) + 1 + (seqA n : ℝ) / (seqS n : ℝ)) := by
  rw [(ladderSimpleIsoBoxProd n).kirchhoffIndex_eq]
  exact ladderSimple_kirchhoffIndex hn

end Papers.arxiv_2306_10497
