module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Choi, Hyosang Kang, Jeonghoon Rhee,
   Youchan Oh, "The boundary of Rauzy fractal and discrete tilings", arXiv:2308.10213 (v1),
   https://arxiv.org/abs/2308.10213v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10213.ConstructionA

/-!
# Rauzy Fractal Construction B and Layer Comparison

Formalization of Section 4 ("Rauzy fractal construction B", including Figure 6) of
Choi–Kang–Rhee–Oh, *The boundary of Rauzy fractal and discrete tilings* (`arXiv:2308.10213v1`),
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10213.bVec`, `Papers.arxiv_2308_10213.bVecSum`: B-type generating
  vectors `s_i^(j)`, their closed forms in terms of `rauzyLayerBase`, and their partial sums
  `∑ k ≤ j, s_i^(k)`.
* `Papers.arxiv_2308_10213.bLayerNat`, `Papers.arxiv_2308_10213.bLayer`,
  `Papers.arxiv_2308_10213.bChild`, `Papers.arxiv_2308_10213.bCell`: B-layers `W_i`,
  seven-child transitions, hexagonal cells matching `aCell`, and the trimmed concatenation identity
  for `tribonacciWord 6`.
* `Papers.arxiv_2308_10213.bMaxLen`, `Papers.arxiv_2308_10213.aLayer_subset_bLayer`,
  `Papers.arxiv_2308_10213.aLayer_ssubset_bLayer`,
  `Papers.arxiv_2308_10213.bLayer_subset_aLayer_union_succ_zero`,
  `Papers.arxiv_2308_10213.iUnion_bLayer_eq_iUnion_aLayer`,
  `Papers.arxiv_2308_10213.rauzySet_eq_iUnion_bLayer`: length bounds, strict sandwiching
  `V_i ⊂ W_i ⊆ V_i ∪ V_{i+1}^(0)`, and Theorem 2 (`R = ⋃ i : ℤ, W_i`).
* `Papers.arxiv_2308_10213.not_bLayer_subset_aLayerPart_succ_zero`,
  `Papers.arxiv_2308_10213.bVec_succ_four_add_six_ne`,
  `bVec_succ_one_ne_sub_self`: verified counterexamples for source discrepancies
  in Section 4.

## Source correspondence

* `\label{eq-sn-1}`–`\label{eq-sn-9}`: `bVec`, `bVec_zero_zero`–`bVec_zero_six`,
  `bVec_succ_zero`–`bVec_succ_six`.
* `\label{eqn-sn-bn-1}`–`\label{eqn-sn-bn-3}`, `\label{eqn-s0-b0-1}`–`\label{eqn-s0-b0-3}`:
  `bVec_apply_zero`–`bVec_apply_six`.
* `\label{eq-sn-sum-bn-1}`–`\label{eq-sn-sum-bn-7}`: `bVecSum`, `bVecSum_zero`–`bVecSum_six`,
  `add_bVecSum_castSucc_eq_aChild`.
* `\label{eqn:wiwi-1}`, Figure 6: `bLayerNat`, `bLayer`, `bChild`, `bCell`, `bCell_eq_aCell`,
  `mem_bLayer_iff_exists_bChild`.
* `\label{eqn:a6-patt}`: `tribonacciWord_six_eq_trimmed_concat`.
* `\label{eqn:viwi}`, `\label{thm:main-2}`: `bMaxLen`, `aLayer_subset_bLayer`,
  `aLayer_ssubset_bLayer`, `bLayer_subset_aLayer_union_succ_zero`,
  `iUnion_bLayer_eq_iUnion_aLayer`, `rauzySet_eq_iUnion_bLayer`.

## Formalization Notes

* `\label{eqn:viwi}` asserts `W_i ⊂ V_{i+1}^(0)` for all `i ≥ 0`. Because `b_i^(0) ∈ V_i ⊂ W_i`
  has word length `L_{3i} < L_{3i+3}` whereas every element of `V_{i+1}^(0)` has length at least
  `L_{3i+3}`, `not_bLayer_subset_aLayerPart_succ_zero` refutes `W_i ⊆ V_{i+1}^(0)` for every
  `i : ℕ`; the sharp inclusion is `V_i ⊂ W_i ⊆ V_i ∪ V_{i+1}^(0)`
  (`aLayer_ssubset_bLayer`, `bLayer_subset_aLayer_union_succ_zero`).
* In `\label{eq-sn1-bn}`, line 1094 prints `s_{k+1}^(4) + s_{k+1}^(6) = b_{k+1}^(0)` instead of
  `s_{k+1}^(4) = s_{k+1}^(6) = b_{k+1}^(0)` (`bVec_succ_four_add_six_ne`), and line 1098 prints
  `b_{k+1}^(0) - b_{k+1}^(0)` instead of `b_{k+1}^(1) - b_{k+1}^(0)`
  (`bVec_succ_one_ne_sub_self`).
-/

@[expose] public section

namespace Papers.arxiv_2308_10213

/-! ### 1. B-type generating vectors, closed forms, and partial sums -/

section BVectors

/-- The B-type generating vectors `s_i^(j)` (`i : ℕ`, `j : Fin 7`) in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def bVec : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => rauzyU 0
  | 0, 1 => rauzyU 1
  | 0, 2 => rauzyU 0
  | 0, 3 => rauzyU 2
  | 0, 4 => rauzyU 0
  | 0, 5 => rauzyU 1
  | 0, 6 => rauzyU 0
  | i + 1, 0 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6
  | i + 1, 1 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5
  | i + 1, 2 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6
  | i + 1, 3 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3
  | i + 1, 4 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6
  | i + 1, 5 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5
  | i + 1, 6 =>
    bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6

/-- Definitional expansion of `bVec`. -/
theorem bVec_def (i : ℕ) (j : Fin 7) :
    bVec i j =
      match i with
      | 0 =>
        match j with
        | 0 => rauzyU 0
        | 1 => rauzyU 1
        | 2 => rauzyU 0
        | 3 => rauzyU 2
        | 4 => rauzyU 0
        | 5 => rauzyU 1
        | 6 => rauzyU 0
      | k + 1 =>
        match j with
        | 0 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5 + bVec k 6
        | 1 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5
        | 2 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5 + bVec k 6
        | 3 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3
        | 4 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5 + bVec k 6
        | 5 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5
        | 6 => bVec k 0 + bVec k 1 + bVec k 2 + bVec k 3 + bVec k 4 + bVec k 5 + bVec k 6 := by
  cases i <;> fin_cases j <;> rfl

/-- Evaluation of `bVec 0 0`. -/
theorem bVec_zero_zero : bVec 0 0 = rauzyU 0 := rfl

/-- Evaluation of `bVec 0 1`. -/
theorem bVec_zero_one : bVec 0 1 = rauzyU 1 := rfl

/-- Evaluation of `bVec 0 2`. -/
theorem bVec_zero_two : bVec 0 2 = rauzyU 0 := rfl

/-- Evaluation of `bVec 0 3`. -/
theorem bVec_zero_three : bVec 0 3 = rauzyU 2 := rfl

/-- Evaluation of `bVec 0 4`. -/
theorem bVec_zero_four : bVec 0 4 = rauzyU 0 := rfl

/-- Evaluation of `bVec 0 5`. -/
theorem bVec_zero_five : bVec 0 5 = rauzyU 1 := rfl

/-- Evaluation of `bVec 0 6`. -/
theorem bVec_zero_six : bVec 0 6 = rauzyU 0 := rfl

/-- Recursive evaluation of `bVec (i + 1) 0`. -/
theorem bVec_succ_zero (i : ℕ) :
    bVec (i + 1) 0 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6 := rfl

/-- Recursive evaluation of `bVec (i + 1) 1`. -/
theorem bVec_succ_one (i : ℕ) :
    bVec (i + 1) 1 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 := rfl

/-- Recursive evaluation of `bVec (i + 1) 2`. -/
theorem bVec_succ_two (i : ℕ) :
    bVec (i + 1) 2 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6 := rfl

/-- Recursive evaluation of `bVec (i + 1) 3`. -/
theorem bVec_succ_three (i : ℕ) :
    bVec (i + 1) 3 = bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 := rfl

/-- Recursive evaluation of `bVec (i + 1) 4`. -/
theorem bVec_succ_four (i : ℕ) :
    bVec (i + 1) 4 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6 := rfl

/-- Recursive evaluation of `bVec (i + 1) 5`. -/
theorem bVec_succ_five (i : ℕ) :
    bVec (i + 1) 5 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 := rfl

/-- Recursive evaluation of `bVec (i + 1) 6`. -/
theorem bVec_succ_six (i : ℕ) :
    bVec (i + 1) 6 =
      bVec i 0 + bVec i 1 + bVec i 2 + bVec i 3 + bVec i 4 + bVec i 5 + bVec i 6 := rfl

private lemma bVec_closed_forms (i : ℕ) :
    bVec i 0 = rauzyLayerBase i 0 ∧
    bVec i 1 = rauzyLayerBase i 1 - rauzyLayerBase i 0 ∧
    bVec i 2 = rauzyLayerBase i 0 ∧
    bVec i 3 = rauzyLayerBase i 2 - rauzyLayerBase i 0 - rauzyLayerBase i 1 ∧
    bVec i 4 = rauzyLayerBase i 0 ∧
    bVec i 5 = rauzyLayerBase i 1 - rauzyLayerBase i 0 ∧
    bVec i 6 = rauzyLayerBase i 0 := by
  induction i with
  | zero =>
    have hb0 : rauzyLayerBase 0 0 = rauzyU 0 := by
      rw [rauzyLayerBase_def, Nat.mul_zero, Fin.val_zero, Nat.add_zero, rauzyBasePoint_zero]
    have hb1 : rauzyLayerBase 0 1 = rauzyU 0 + rauzyU 1 := by
      rw [rauzyLayerBase_def, Nat.mul_zero, Fin.val_one, Nat.zero_add, rauzyBasePoint_one]
    have hb2 : rauzyLayerBase 0 2 = (2 : ℝ) • rauzyU 0 + rauzyU 1 + rauzyU 2 := by
      rw [rauzyLayerBase_def, Nat.mul_zero, Fin.val_two, Nat.zero_add, rauzyBasePoint_two]
    rw [two_smul] at hb2
    rw [bVec_zero_zero, bVec_zero_one, bVec_zero_two, bVec_zero_three, bVec_zero_four,
      bVec_zero_five, bVec_zero_six, hb0, hb1, hb2]
    refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩ <;> abel
  | succ i ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ih
    rw [bVec_succ_zero, bVec_succ_one, bVec_succ_two, bVec_succ_three, bVec_succ_four,
      bVec_succ_five, bVec_succ_six, h0, h1, h2, h3, h4, h5, h6,
      rauzyLayerBase_succ_two, rauzyLayerBase_succ_one, rauzyLayerBase_succ_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> abel

/-- Closed form `bVec i 0 = rauzyLayerBase i 0`. -/
theorem bVec_apply_zero (i : ℕ) : bVec i 0 = rauzyLayerBase i 0 :=
  (bVec_closed_forms i).1

/-- Closed form `bVec i 1 = rauzyLayerBase i 1 - rauzyLayerBase i 0`. -/
theorem bVec_apply_one (i : ℕ) : bVec i 1 = rauzyLayerBase i 1 - rauzyLayerBase i 0 :=
  (bVec_closed_forms i).2.1

/-- Closed form `bVec i 2 = rauzyLayerBase i 0`. -/
theorem bVec_apply_two (i : ℕ) : bVec i 2 = rauzyLayerBase i 0 :=
  (bVec_closed_forms i).2.2.1

/-- Closed form `bVec i 3 = rauzyLayerBase i 2 - rauzyLayerBase i 0 - rauzyLayerBase i 1`. -/
theorem bVec_apply_three (i : ℕ) :
    bVec i 3 = rauzyLayerBase i 2 - rauzyLayerBase i 0 - rauzyLayerBase i 1 :=
  (bVec_closed_forms i).2.2.2.1

/-- Closed form `bVec i 4 = rauzyLayerBase i 0`. -/
theorem bVec_apply_four (i : ℕ) : bVec i 4 = rauzyLayerBase i 0 :=
  (bVec_closed_forms i).2.2.2.2.1

/-- Closed form `bVec i 5 = rauzyLayerBase i 1 - rauzyLayerBase i 0`. -/
theorem bVec_apply_five (i : ℕ) : bVec i 5 = rauzyLayerBase i 1 - rauzyLayerBase i 0 :=
  (bVec_closed_forms i).2.2.2.2.2.1

/-- Closed form `bVec i 6 = rauzyLayerBase i 0`. -/
theorem bVec_apply_six (i : ℕ) : bVec i 6 = rauzyLayerBase i 0 :=
  (bVec_closed_forms i).2.2.2.2.2.2

/-- Partial sum `∑ k ≤ j, bVec i k` of the B-type generating vectors. -/
noncomputable def bVecSum (i : ℕ) (j : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin 7, if k ≤ j then bVec i k else 0

/-- Definitional expansion of `bVecSum`. -/
theorem bVecSum_def (i : ℕ) (j : Fin 7) :
    bVecSum i j = ∑ k : Fin 7, if k ≤ j then bVec i k else 0 := rfl

private lemma sum_univ_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
  rfl

/-- Explicit partial sum `bVecSum i 0 = rauzyLayerBase i 0`. -/
theorem bVecSum_zero (i : ℕ) : bVecSum i 0 = rauzyLayerBase i 0 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num [bVec_apply_zero]

/-- Explicit partial sum `bVecSum i 1 = rauzyLayerBase i 1`. -/
theorem bVecSum_one (i : ℕ) : bVecSum i 1 = rauzyLayerBase i 1 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num [bVec_apply_zero, bVec_apply_one]

/-- Explicit partial sum `bVecSum i 2 = rauzyLayerBase i 0 + rauzyLayerBase i 1`. -/
theorem bVecSum_two (i : ℕ) : bVecSum i 2 = rauzyLayerBase i 0 + rauzyLayerBase i 1 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num
  rw [bVec_apply_zero, bVec_apply_one, bVec_apply_two]
  abel

/-- Explicit partial sum `bVecSum i 3 = rauzyLayerBase i 2`. -/
theorem bVecSum_three (i : ℕ) : bVecSum i 3 = rauzyLayerBase i 2 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num
  rw [bVec_apply_zero, bVec_apply_one, bVec_apply_two, bVec_apply_three]
  abel

/-- Explicit partial sum `bVecSum i 4 = rauzyLayerBase i 0 + rauzyLayerBase i 2`. -/
theorem bVecSum_four (i : ℕ) : bVecSum i 4 = rauzyLayerBase i 0 + rauzyLayerBase i 2 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num
  rw [bVec_apply_zero, bVec_apply_one, bVec_apply_two, bVec_apply_three, bVec_apply_four]
  abel

/-- Explicit partial sum `bVecSum i 5 = rauzyLayerBase i 1 + rauzyLayerBase i 2`. -/
theorem bVecSum_five (i : ℕ) : bVecSum i 5 = rauzyLayerBase i 1 + rauzyLayerBase i 2 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num
  rw [bVec_apply_zero, bVec_apply_one, bVec_apply_two, bVec_apply_three, bVec_apply_four,
    bVec_apply_five]
  abel

/-- Explicit partial sum `bVecSum i 6 = rauzyLayerBase (i + 1) 0`. -/
theorem bVecSum_six (i : ℕ) : bVecSum i 6 = rauzyLayerBase (i + 1) 0 := by
  rw [bVecSum_def, sum_univ_seven]
  simp only [Fin.le_def]
  norm_num
  rw [bVec_apply_zero, bVec_apply_one, bVec_apply_two, bVec_apply_three, bVec_apply_four,
    bVec_apply_five, bVec_apply_six, rauzyLayerBase_succ_zero]
  abel

/-- Adding `bVecSum i j.castSucc` (`j : Fin 6`) to `x` reproduces the A-type child
`aChild i x j`. -/
theorem add_bVecSum_castSucc_eq_aChild (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) :
    x + bVecSum i j.castSucc = aChild i x j := by
  fin_cases j
  · simp [bVecSum_zero]
  · simp [bVecSum_one]
  · simp [bVecSum_two, add_assoc]
  · simp [bVecSum_three]
  · simp [bVecSum_four, add_assoc]
  · simp [bVecSum_five, add_assoc]

end BVectors

/-! ### 2. B-layers, children, cells, and the trimmed concatenation pattern -/

section BLayers

/-- Natural-number-indexed B-layers, shifted by `1` so that `bLayerNat 0 = W_{-1} = {0}` and
`bLayerNat (n + 1) = W_n` for `n : ℕ`. -/
noncomputable def bLayerNat : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {0}
  | n + 1 =>
    { y | ∃ x ∈ ⋃ k : Fin (n + 1), bLayerNat k.1, ∃ j : Fin 7, y = x + bVecSum n j }

/-- Base B-layer `bLayerNat 0 = {0}`. -/
theorem bLayerNat_zero : bLayerNat 0 = {0} := by
  rw [bLayerNat]

/-- Recursive step for `bLayerNat (n + 1)`. -/
theorem bLayerNat_succ (n : ℕ) :
    bLayerNat (n + 1) =
      { y | ∃ x ∈ ⋃ k : Fin (n + 1), bLayerNat k.1, ∃ j : Fin 7, y = x + bVecSum n j } := by
  rw [bLayerNat]

/-- The integer-indexed B-layer `W_i` (`W_{-1} = {0}`, `W_i = ∅` for `i < -1`, and
`W_i = bLayerNat (i + 1).toNat` for `i ≥ 0`). -/
noncomputable def bLayer (i : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if i < -1 then ∅ else bLayerNat (i + 1).toNat

/-- Definitional expansion of `bLayer`. -/
theorem bLayer_def (i : ℤ) :
    bLayer i = if i < -1 then ∅ else bLayerNat (i + 1).toNat := rfl

/-- At index `-1`, `bLayer (-1) = {0}`. -/
@[simp]
theorem bLayer_neg_one : bLayer (-1) = {0} := by
  simp [bLayer_def, bLayerNat_zero]

/-- At nonnegative index `(n : ℤ)`, `bLayer (n : ℤ) = bLayerNat (n + 1)`. -/
theorem bLayer_ofNat (n : ℕ) : bLayer (n : ℤ) = bLayerNat (n + 1) := by
  rw [bLayer_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rfl

/-- For `i < -1`, `bLayer i = ∅`. -/
theorem bLayer_lt_neg_one {i : ℤ} (hi : i < -1) : bLayer i = ∅ :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hi h)

private lemma iUnion_Ico_bLayer_eq_iUnion_fin (n : ℕ) :
    (⋃ k ∈ Set.Ico (-1 : ℤ) (n : ℤ), bLayer k) = ⋃ k : Fin (n + 1), bLayerNat k.1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, hy⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk0
    · rw [bLayer_neg_one] at hy
      exact ⟨⟨0, Nat.succ_pos n⟩, by simpa [bLayerNat_zero] using hy⟩
    · have hk_nonneg : 0 ≤ k := by omega
      lift k to ℕ using hk_nonneg
      rw [bLayer_ofNat] at hy
      exact ⟨⟨k + 1, by omega⟩, hy⟩
  · rintro ⟨⟨m, hm⟩, hy⟩
    cases m with
    | zero =>
      refine ⟨-1, ⟨le_rfl, by omega⟩, ?_⟩
      simpa [bLayer_neg_one, bLayerNat_zero] using hy
    | succ m' =>
      refine ⟨(m' : ℤ), ⟨by omega, by omega⟩, ?_⟩
      rwa [bLayer_ofNat]

/-- Membership characterization for `bLayer (i : ℤ)` (`i : ℕ`) in terms of the cumulative union of
preceding B-layers `⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k`. -/
theorem mem_bLayer_nonneg_iff {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ bLayer (i : ℤ) ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k, ∃ j : Fin 7, y = x + bVecSum i j := by
  rw [bLayer_ofNat, bLayerNat_succ, iUnion_Ico_bLayer_eq_iUnion_fin]
  rfl

/-- The seven level-`i` B-type children `x + bVecSum i j` (`j : Fin 7`) of a point `x`. -/
noncomputable def bChild (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 7) :
    EuclideanSpace ℝ (Fin 2) :=
  x + bVecSum i j

/-- Definitional expansion of `bChild`. -/
theorem bChild_def (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 7) :
    bChild i x j = x + bVecSum i j := rfl

/-- The outer six B-type children coincide with the six A-type children `aChild i x j`. -/
@[simp, grind =]
theorem bChild_castSucc (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) :
    bChild i x j.castSucc = aChild i x j :=
  add_bVecSum_castSucc_eq_aChild i x j

/-- The seventh (interior) B-type child equals `x + rauzyLayerBase (i + 1) 0`. -/
theorem bChild_six (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bChild i x 6 = x + rauzyLayerBase (i + 1) 0 := by
  rw [bChild_def, bVecSum_six]

/-- The hexagonal B-cell of `x` at level `i`, formed by the convex hull of its outer six
children. -/
noncomputable def bCell (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range fun j : Fin 6 ↦ bChild i x j.castSucc)

/-- Definitional expansion of `bCell`. -/
theorem bCell_def (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bCell i x = convexHull ℝ (Set.range fun j : Fin 6 ↦ bChild i x j.castSucc) := rfl

/-- Every B-cell coincides with the corresponding hexagonal A-cell `aCell i x`. -/
theorem bCell_eq_aCell (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bCell i x = aCell i x := by
  simp only [bCell_def, aCell_def, bChild_castSucc]

/-- Every outer child `bChild i x j.castSucc` belongs to `bCell i x`. -/
theorem bChild_castSucc_mem_bCell (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) :
    bChild i x j.castSucc ∈ bCell i x := by
  rw [bCell_eq_aCell, bChild_castSucc]
  exact aChild_mem_aCell i x j

/-- Every B-type child of a point from an earlier B-layer lies in `bLayer (i : ℤ)`. -/
theorem bChild_mem_bLayer_of_mem_prev {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k) (j : Fin 7) :
    bChild i x j ∈ bLayer (i : ℤ) :=
  mem_bLayer_nonneg_iff.mpr ⟨x, hx, j, rfl⟩

/-- A point lies in `bLayer (i : ℤ)` (`i : ℕ`) if and only if it is one of the seven level-`i`
B-type children of a point in an earlier B-layer. -/
theorem mem_bLayer_iff_exists_bChild {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ bLayer (i : ℤ) ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k, ∃ j : Fin 7, bChild i x j = y := by
  rw [mem_bLayer_nonneg_iff]
  constructor
  · rintro ⟨x, hx, j, rfl⟩
    exact ⟨x, hx, j, rfl⟩
  · rintro ⟨x, hx, j, rfl⟩
    exact ⟨x, hx, j, rfl⟩

/-- Verification of the pseudo self-replicating trimmed concatenation pattern for
`tribonacciWord 6` in terms of prefixes of `tribonacciWord 3`. -/
theorem tribonacciWord_six_eq_trimmed_concat :
    tribonacciWord 6 =
      (tribonacciWord 3).take 7 ++ (tribonacciWord 3).take 6 ++
        (tribonacciWord 3).take 7 ++ (tribonacciWord 3).take 4 ++
        (tribonacciWord 3).take 7 ++ (tribonacciWord 3).take 6 ++
        (tribonacciWord 3).take 7 := by
  rw [tribonacciWord_succ_succ_succ 3, tribonacciWord_succ_succ_succ 2,
    tribonacciWord_succ_succ_succ 1]
  simp only [Nat.reduceAdd, tribonacciWord_three, tribonacciWord_two, tribonacciWord_one]
  decide

end BLayers

/-! ### 3. Comparison with A-layers and the B-layer decomposition theorem -/

section ComparisonAndTheorem2

/-- Upper bound `∑_{k=1}^i tribonacciLen (3 * k)` on word lengths of points in cumulative
B-layers up to level `i - 1`. -/
def bMaxLen : ℕ → ℕ
  | 0 => 0
  | i + 1 => tribonacciLen (3 * i + 3) + bMaxLen i

/-- Base value `bMaxLen 0 = 0`. -/
@[simp]
theorem bMaxLen_zero : bMaxLen 0 = 0 := rfl

/-- Recursive step `bMaxLen (i + 1) = tribonacciLen (3 * i + 3) + bMaxLen i`. -/
@[simp]
theorem bMaxLen_succ (i : ℕ) : bMaxLen (i + 1) = tribonacciLen (3 * i + 3) + bMaxLen i := rfl

private lemma bMaxLen_lt_pair :
    ∀ i : ℕ, (1 ≤ i → bMaxLen i < tribonacciLen (3 * i) + tribonacciLen (3 * i - 1)) ∧
      bMaxLen i < tribonacciLen (3 * i + 1)
  | 0 => by
    refine ⟨fun h ↦ by omega, ?_⟩
    rw [bMaxLen_zero, tribonacciLen_one]
    decide
  | i + 1 => by
    obtain ⟨_, ih_succ⟩ := bMaxLen_lt_pair i
    have hlt1 : tribonacciLen (3 * i + 1) < tribonacciLen (3 * i + 2) :=
      tribonacciLen_lt_succ (3 * i + 1)
    have hlt_pair :
        bMaxLen (i + 1) <
          tribonacciLen (3 * (i + 1)) + tribonacciLen (3 * (i + 1) - 1) := by
      rw [bMaxLen_succ, show 3 * (i + 1) = 3 * i + 3 by omega,
        show 3 * i + 3 - 1 = 3 * i + 2 by omega]
      omega
    have hrec :
        tribonacciLen (3 * (i + 1) + 1) =
          tribonacciLen (3 * (i + 1)) + tribonacciLen (3 * (i + 1) - 1) +
            tribonacciLen (3 * (i + 1) - 2) :=
      tribonacciLen_succ_eq_add_pair (by omega)
    have hpos : 0 < tribonacciLen (3 * (i + 1) - 2) := tribonacciLen_pos _
    exact ⟨fun _ ↦ hlt_pair, by omega⟩

/-- For `1 ≤ i`, `bMaxLen i < tribonacciLen (3 * i) + tribonacciLen (3 * i - 1)`. -/
theorem bMaxLen_lt_add_pred {i : ℕ} (hi : 1 ≤ i) :
    bMaxLen i < tribonacciLen (3 * i) + tribonacciLen (3 * i - 1) :=
  (bMaxLen_lt_pair i).1 hi

/-- For every `i : ℕ`, `bMaxLen i < tribonacciLen (3 * i + 1)`. -/
theorem bMaxLen_lt_succ (i : ℕ) : bMaxLen i < tribonacciLen (3 * i + 1) :=
  (bMaxLen_lt_pair i).2

/-- Base-point identity `b_m + b_m = b_{m+1} + b_{m-3}` for `3 ≤ m`. -/
theorem rauzyBasePoint_add_self {m : ℕ} (hm : 3 ≤ m) :
    rauzyBasePoint m + rauzyBasePoint m =
      rauzyBasePoint (m + 1) + rauzyBasePoint (m - 3) := by
  have hm3 := rauzyBasePoint_succ_succ_succ (m - 3)
  rw [show m - 3 + 3 = m by omega, show m - 3 + 2 = m - 1 by omega,
    show m - 3 + 1 = m - 2 by omega] at hm3
  have hm2 := rauzyBasePoint_succ_succ_succ (m - 2)
  rw [show m - 2 + 3 = m + 1 by omega, show m - 2 + 2 = m by omega,
    show m - 2 + 1 = m - 1 by omega] at hm2
  rw [hm2]
  conv_lhs => rhs; rw [hm3]
  abel

/-- Base-point identity `b_m + b_m + b_{m+1} = b_{m+2} + b_{m-2} + b_{m-3}` for `3 ≤ m`. -/
theorem two_rauzyBasePoint_add_succ {m : ℕ} (hm : 3 ≤ m) :
    rauzyBasePoint m + rauzyBasePoint m + rauzyBasePoint (m + 1) =
      rauzyBasePoint (m + 2) + rauzyBasePoint (m - 2) + rauzyBasePoint (m - 3) := by
  have h1 := rauzyBasePoint_add_self hm
  have h2 := rauzyBasePoint_add_self (show 3 ≤ m + 1 by omega)
  rw [show m + 1 - 3 = m - 2 by omega] at h2
  calc
    rauzyBasePoint m + rauzyBasePoint m + rauzyBasePoint (m + 1)
        = rauzyBasePoint (m + 1) + rauzyBasePoint (m - 3) + rauzyBasePoint (m + 1) := by rw [h1]
    _ = (rauzyBasePoint (m + 1) + rauzyBasePoint (m + 1)) + rauzyBasePoint (m - 3) := by abel
    _ = rauzyBasePoint (m + 2) + rauzyBasePoint (m - 2) + rauzyBasePoint (m - 3) := by rw [h2]

private lemma add_rauzyBasePoint_of_lt {m : ℕ} (hm : 3 ≤ m)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ rauzySet)
    (hlt : rauzyLength z < tribonacciLen m) :
    (z + rauzyBasePoint m = rauzyPoint (rauzyLength z + tribonacciLen m)) ∧
    (z + rauzyBasePoint m + rauzyBasePoint (m + 1) =
      rauzyPoint (rauzyLength z + tribonacciLen m + tribonacciLen (m + 1))) := by
  have hzm : z + rauzyBasePoint m = rauzyPoint (rauzyLength z + tribonacciLen m) := by
    calc
      z + rauzyBasePoint m
          = rauzyPoint (rauzyLength z) + rauzyPoint (tribonacciLen m) := by
            rw [rauzyPoint_rauzyLength hz, rauzyBasePoint_def]
      _ = rauzyPoint (tribonacciLen m + rauzyLength z) := rauzyPoint_add_tribonacciLen_of_lt hlt
      _ = rauzyPoint (rauzyLength z + tribonacciLen m) := by rw [add_comm]
  refine ⟨hzm, ?_⟩
  rcases lt_or_ge (rauzyLength z) (tribonacciLen (m - 1)) with hlt1 | hge1
  · have hrec :
        tribonacciLen (m + 1) =
          tribonacciLen m + tribonacciLen (m - 1) + tribonacciLen (m - 2) :=
      tribonacciLen_succ_eq_add_pair (by omega)
    have hpos : 0 < tribonacciLen (m - 2) := tribonacciLen_pos (m - 2)
    have hlt_m1 : rauzyLength z + tribonacciLen m < tribonacciLen (m + 1) := by omega
    rw [hzm, rauzyBasePoint_def, rauzyPoint_add_tribonacciLen_of_lt hlt_m1]
    congr 1
    omega
  · let l' : ℕ := rauzyLength z - tribonacciLen (m - 1)
    have hl_eq : rauzyLength z = tribonacciLen (m - 1) + l' := by dsimp [l']; omega
    have hrec_m :
        tribonacciLen m =
          tribonacciLen (m - 1) + tribonacciLen (m - 2) + tribonacciLen (m - 3) := by
      have h := tribonacciLen_succ_succ_succ (m - 3)
      rwa [show m - 3 + 3 = m by omega, show m - 3 + 2 = m - 1 by omega,
        show m - 3 + 1 = m - 2 by omega] at h
    have hl'_lt_pair : l' < tribonacciLen (m - 2) + tribonacciLen (m - 3) := by
      dsimp [l']
      omega
    have hpair_le : tribonacciLen (m - 2) + tribonacciLen (m - 3) ≤ tribonacciLen (m - 1) := by
      rcases eq_or_lt_of_le hm with rfl | hm4
      · decide
      · have h := tribonacciLen_succ_succ_succ (m - 4)
        rw [show m - 4 + 3 = m - 1 by omega, show m - 4 + 2 = m - 2 by omega,
          show m - 4 + 1 = m - 3 by omega] at h
        omega
    have hl'_lt : l' < tribonacciLen (m - 1) := lt_of_lt_of_le hl'_lt_pair hpair_le
    have hz_eq : z = rauzyPoint l' + rauzyBasePoint (m - 1) := by
      conv_lhs => rw [← rauzyPoint_rauzyLength hz]
      rw [hl_eq, rauzyBasePoint_def]
      exact (rauzyPoint_add_tribonacciLen_of_lt hl'_lt).symm
    have hb_rec :
        rauzyBasePoint (m - 1) + rauzyBasePoint m + rauzyBasePoint (m + 1) =
          rauzyBasePoint (m + 2) := by
      have h := rauzyBasePoint_succ_succ_succ (m - 1)
      rw [show m - 1 + 3 = m + 2 by omega, show m - 1 + 2 = m + 1 by omega,
        show m - 1 + 1 = m by omega] at h
      rw [h]
      abel
    have hl'_lt_m2 : l' < tribonacciLen (m + 2) :=
      lt_trans hl'_lt (tribonacciLen_strictMono (by omega))
    have hrec_m2 :
        tribonacciLen (m + 2) =
          tribonacciLen (m + 1) + tribonacciLen m + tribonacciLen (m - 1) :=
      tribonacciLen_succ_eq_add_pair (by omega)
    calc
      z + rauzyBasePoint m + rauzyBasePoint (m + 1)
          = (rauzyPoint l' + rauzyBasePoint (m - 1)) + rauzyBasePoint m +
              rauzyBasePoint (m + 1) := by rw [hz_eq]
      _ = rauzyPoint l' +
            (rauzyBasePoint (m - 1) + rauzyBasePoint m + rauzyBasePoint (m + 1)) := by abel
      _ = rauzyPoint l' + rauzyBasePoint (m + 2) := by rw [hb_rec]
      _ = rauzyPoint (tribonacciLen (m + 2) + l') := by
            rw [rauzyBasePoint_def, rauzyPoint_add_tribonacciLen_of_lt hl'_lt_m2]
      _ = rauzyPoint (rauzyLength z + tribonacciLen m + tribonacciLen (m + 1)) := by
            congr 1
            omega

private lemma add_rauzyBasePoint_of_eq_add {m : ℕ} (hm : 3 ≤ m)
    {y z : EuclideanSpace ℝ (Fin 2)}
    (hly : rauzyLength y < tribonacciLen (m - 2))
    (hy1 : y + rauzyBasePoint (m - 3) = rauzyPoint (rauzyLength y + tribonacciLen (m - 3)))
    (hy2 : y + rauzyBasePoint (m - 3) + rauzyBasePoint (m - 2) =
      rauzyPoint (rauzyLength y + tribonacciLen (m - 3) + tribonacciLen (m - 2)))
    (hz_eq : z = y + rauzyBasePoint m)
    (hlz : rauzyLength z = rauzyLength y + tribonacciLen m) :
    (z + rauzyBasePoint m = rauzyPoint (rauzyLength z + tribonacciLen m)) ∧
    (z + rauzyBasePoint m + rauzyBasePoint (m + 1) =
      rauzyPoint (rauzyLength z + tribonacciLen m + tribonacciLen (m + 1))) := by
  have hrec_m :
      tribonacciLen m =
        tribonacciLen (m - 1) + tribonacciLen (m - 2) + tribonacciLen (m - 3) := by
    have h := tribonacciLen_succ_succ_succ (m - 3)
    rwa [show m - 3 + 3 = m by omega, show m - 3 + 2 = m - 1 by omega,
      show m - 3 + 1 = m - 2 by omega] at h
  have hrec_m1 :
      tribonacciLen (m + 1) =
        tribonacciLen m + tribonacciLen (m - 1) + tribonacciLen (m - 2) :=
    tribonacciLen_succ_eq_add_pair (by omega)
  have hrec_m2 :
      tribonacciLen (m + 2) =
        tribonacciLen (m + 1) + tribonacciLen m + tribonacciLen (m - 1) :=
    tribonacciLen_succ_eq_add_pair (by omega)
  have hlen1 : rauzyLength y + tribonacciLen (m - 3) < tribonacciLen (m + 1) := by
    have h1 : tribonacciLen (m - 2) < tribonacciLen (m - 1) :=
      tribonacciLen_strictMono (by omega)
    have h2 : tribonacciLen (m - 3) < tribonacciLen m :=
      tribonacciLen_strictMono (by omega)
    omega
  have hlen2 :
      rauzyLength y + tribonacciLen (m - 3) + tribonacciLen (m - 2) < tribonacciLen (m + 2) := by
    have h1 : tribonacciLen (m - 2) < tribonacciLen (m - 1) :=
      tribonacciLen_strictMono (by omega)
    have h2 : tribonacciLen (m - 3) < tribonacciLen m :=
      tribonacciLen_strictMono (by omega)
    have h3 : tribonacciLen (m - 2) < tribonacciLen (m + 1) :=
      tribonacciLen_strictMono (by omega)
    omega
  have h_self := rauzyBasePoint_add_self hm
  have h_two := two_rauzyBasePoint_add_succ hm
  refine ⟨?_, ?_⟩
  · calc
      z + rauzyBasePoint m = y + (rauzyBasePoint m + rauzyBasePoint m) := by rw [hz_eq]; abel
      _ = y + (rauzyBasePoint (m + 1) + rauzyBasePoint (m - 3)) := by rw [h_self]
      _ = (y + rauzyBasePoint (m - 3)) + rauzyBasePoint (m + 1) := by abel
      _ = rauzyPoint (rauzyLength y + tribonacciLen (m - 3)) +
            rauzyPoint (tribonacciLen (m + 1)) := by rw [hy1, rauzyBasePoint_def]
      _ = rauzyPoint (tribonacciLen (m + 1) + (rauzyLength y + tribonacciLen (m - 3))) :=
            rauzyPoint_add_tribonacciLen_of_lt hlen1
      _ = rauzyPoint (rauzyLength z + tribonacciLen m) := by congr 1; omega
  · calc
      z + rauzyBasePoint m + rauzyBasePoint (m + 1)
          = y + (rauzyBasePoint m + rauzyBasePoint m + rauzyBasePoint (m + 1)) := by
            rw [hz_eq]; abel
      _ = y + (rauzyBasePoint (m + 2) + rauzyBasePoint (m - 2) +
            rauzyBasePoint (m - 3)) := by rw [h_two]
      _ = (y + rauzyBasePoint (m - 3) + rauzyBasePoint (m - 2)) +
            rauzyBasePoint (m + 2) := by abel
      _ = rauzyPoint (rauzyLength y + tribonacciLen (m - 3) + tribonacciLen (m - 2)) +
            rauzyPoint (tribonacciLen (m + 2)) := by rw [hy2, rauzyBasePoint_def]
      _ = rauzyPoint (tribonacciLen (m + 2) +
            (rauzyLength y + tribonacciLen (m - 3) + tribonacciLen (m - 2))) :=
            rauzyPoint_add_tribonacciLen_of_lt hlen2
      _ = rauzyPoint (rauzyLength z + tribonacciLen m + tribonacciLen (m + 1)) := by
            congr 1; omega

private def BLayerInv (i : ℕ) : Prop :=
  (∀ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k,
    x ∈ rauzySet ∧
    rauzyLength x ≤ bMaxLen i ∧
    x + rauzyBasePoint (3 * i) = rauzyPoint (rauzyLength x + tribonacciLen (3 * i)) ∧
    x + rauzyBasePoint (3 * i) + rauzyBasePoint (3 * i + 1) =
      rauzyPoint (rauzyLength x + tribonacciLen (3 * i) + tribonacciLen (3 * i + 1)) ∧
    (rauzyLength x < tribonacciLen (3 * i) ∨
      ∃ (_ : 1 ≤ i), ∃ y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) ((i - 1 : ℕ) : ℤ), bLayer k,
        x = y + rauzyBasePoint (3 * i) ∧
        rauzyLength x = rauzyLength y + tribonacciLen (3 * i))) ∧
  ((⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k) ⊆
    ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k)

private lemma bLayerInv_zero : BLayerInv 0 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_Ico] at hx
    obtain ⟨k, ⟨hk1, hk2⟩, hxk⟩ := hx
    obtain rfl : k = -1 := by omega
    rw [bLayer_neg_one, Set.mem_singleton_iff] at hxk
    subst hxk
    refine ⟨zero_mem_rauzySet, by simp, ?_, ?_, Or.inl (by simp [tribonacciLen_zero])⟩
    · simp [rauzyBasePoint_def, tribonacciLen_zero]
    · have h12 : rauzyPoint 1 + rauzyPoint 2 = rauzyPoint 3 := by
        have h := rauzyPoint_add_tribonacciLen_of_lt (n := 1) (l := 1)
          (by rw [tribonacciLen_one]; decide)
        simpa only [tribonacciLen_one, add_comm] using h
      simpa only [zero_add, Nat.mul_zero, Nat.zero_add, rauzyLength_zero,
        tribonacciLen_zero, tribonacciLen_one, rauzyBasePoint_def] using h12
  · simp only [Set.mem_iUnion, Set.mem_Ico] at hx ⊢
    obtain ⟨k, ⟨hk1, hk2⟩, hxk⟩ := hx
    obtain rfl : k = -1 := by omega
    rw [aLayer_neg_one, Set.mem_singleton_iff] at hxk
    exact ⟨-1, ⟨le_rfl, by omega⟩, by simp [hxk]⟩

private lemma bLayer_step_props {i : ℕ} (hinv : BLayerInv i) :
    (aLayer (i : ℤ) ⊆ bLayer (i : ℤ)) ∧
    (bLayer (i : ℤ) ⊆ aLayer (i : ℤ) ∪ aLayerPart (i + 1) 0) ∧
    (∀ z ∈ bLayer (i : ℤ),
      z ∈ rauzySet ∧
      rauzyLength z ≤ bMaxLen (i + 1) ∧
      (rauzyLength z < tribonacciLen (3 * (i + 1)) ∨
        ∃ y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k,
          z = y + rauzyBasePoint (3 * (i + 1)) ∧
          rauzyLength z = rauzyLength y + tribonacciLen (3 * (i + 1)))) := by
  obtain ⟨hU, hsubU⟩ := hinv
  have ha_sub : aLayer (i : ℤ) ⊆ bLayer (i : ℤ) := by
    intro y hy
    obtain ⟨x, hx, c, rfl⟩ := mem_aLayer_iff_exists_aChild.mp hy
    rw [← add_bVecSum_castSucc_eq_aChild]
    exact mem_bLayer_nonneg_iff.mpr ⟨x, hsubU hx, c.castSucc, rfl⟩
  have hb_props :
      ∀ z ∈ bLayer (i : ℤ),
        (z ∈ aLayer (i : ℤ) ∪ aLayerPart (i + 1) 0) ∧
        z ∈ rauzySet ∧
        rauzyLength z ≤ bMaxLen (i + 1) ∧
        (rauzyLength z < tribonacciLen (3 * (i + 1)) ∨
          ∃ y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k,
            z = y + rauzyBasePoint (3 * (i + 1)) ∧
            rauzyLength z = rauzyLength y + tribonacciLen (3 * (i + 1))) := by
    intro z hz
    obtain ⟨x, hx, j, rfl⟩ := mem_bLayer_nonneg_iff.mp hz
    obtain ⟨hx_set, hlen_max, hx0, hx01, hx_alt⟩ := hU x hx
    let l := rauzyLength x
    have hl_eq : rauzyPoint l = x := rauzyPoint_rauzyLength hx_set
    have hl_lt1 : l < tribonacciLen (3 * i + 1) :=
      lt_of_le_of_lt hlen_max (bMaxLen_lt_succ i)
    have hL01 : tribonacciLen (3 * i) < tribonacciLen (3 * i + 1) :=
      tribonacciLen_lt_succ (3 * i)
    have hL12 : tribonacciLen (3 * i + 1) < tribonacciLen (3 * i + 2) :=
      tribonacciLen_lt_succ (3 * i + 1)
    have hL23 : tribonacciLen (3 * i + 2) < tribonacciLen (3 * i + 3) :=
      tribonacciLen_lt_succ (3 * i + 2)
    have hrec3 :
        tribonacciLen (3 * i + 3) =
          tribonacciLen (3 * i + 2) + tribonacciLen (3 * i + 1) + tribonacciLen (3 * i) :=
      tribonacciLen_succ_succ_succ (3 * i)
    have hb_succ : bMaxLen (i + 1) = tribonacciLen (3 * i + 3) + bMaxLen i := bMaxLen_succ i
    have h3i_succ : 3 * (i + 1) = 3 * i + 3 := by omega
    have hL3_succ : tribonacciLen (3 * (i + 1)) = tribonacciLen (3 * i + 3) := by rw [h3i_succ]
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      fin_cases j <;> simp
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hz_eq : x + bVecSum i 0 = rauzyPoint (l + tribonacciLen (3 * i)) := by
        rw [bVecSum_zero, rauzyLayerBase_def, Fin.val_zero, Nat.add_zero]
        exact hx0
      have hlen_lt : l + tribonacciLen (3 * i) < tribonacciLen (3 * i + 3) := by omega
      have hmemA : x + bVecSum i 0 ∈ aLayer (i : ℤ) :=
        mem_aLayer_iff_tribonacciLen.mpr ⟨l + tribonacciLen (3 * i), by omega, hlen_lt, hz_eq.symm⟩
      have hlz : rauzyLength (x + bVecSum i 0) = l + tribonacciLen (3 * i) := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
    · have hz_eq : x + bVecSum i 1 = rauzyPoint (tribonacciLen (3 * i + 1) + l) := by
        rw [bVecSum_one, rauzyLayerBase_def, Fin.val_one, ← hl_eq, rauzyBasePoint_def]
        exact rauzyPoint_add_tribonacciLen_of_lt hl_lt1
      have hlen_lt : tribonacciLen (3 * i + 1) + l < tribonacciLen (3 * i + 3) := by omega
      have hmemA : x + bVecSum i 1 ∈ aLayer (i : ℤ) :=
        mem_aLayer_iff_tribonacciLen.mpr
          ⟨tribonacciLen (3 * i + 1) + l, by omega, hlen_lt, hz_eq.symm⟩
      have hlz : rauzyLength (x + bVecSum i 1) = tribonacciLen (3 * i + 1) + l := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
    · have hz_eq :
          x + bVecSum i 2 = rauzyPoint (l + tribonacciLen (3 * i) + tribonacciLen (3 * i + 1)) := by
        rw [bVecSum_two, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_one,
          Nat.add_zero, ← add_assoc]
        exact hx01
      have hlen_lt :
          l + tribonacciLen (3 * i) + tribonacciLen (3 * i + 1) < tribonacciLen (3 * i + 3) := by
        omega
      have hmemA : x + bVecSum i 2 ∈ aLayer (i : ℤ) :=
        mem_aLayer_iff_tribonacciLen.mpr
          ⟨l + tribonacciLen (3 * i) + tribonacciLen (3 * i + 1), by omega, hlen_lt, hz_eq.symm⟩
      have hlz :
          rauzyLength (x + bVecSum i 2) =
            l + tribonacciLen (3 * i) + tribonacciLen (3 * i + 1) := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
    · have hl_lt2 : l < tribonacciLen (3 * i + 2) := lt_trans hl_lt1 hL12
      have hz_eq : x + bVecSum i 3 = rauzyPoint (tribonacciLen (3 * i + 2) + l) := by
        rw [bVecSum_three, rauzyLayerBase_def, Fin.val_two, ← hl_eq, rauzyBasePoint_def]
        exact rauzyPoint_add_tribonacciLen_of_lt hl_lt2
      have hlen_lt : tribonacciLen (3 * i + 2) + l < tribonacciLen (3 * i + 3) := by omega
      have hmemA : x + bVecSum i 3 ∈ aLayer (i : ℤ) :=
        mem_aLayer_iff_tribonacciLen.mpr
          ⟨tribonacciLen (3 * i + 2) + l, by omega, hlen_lt, hz_eq.symm⟩
      have hlz : rauzyLength (x + bVecSum i 3) = tribonacciLen (3 * i + 2) + l := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
    · have hsum_le2 : tribonacciLen (3 * i + 1) + tribonacciLen (3 * i) ≤
          tribonacciLen (3 * i + 2) := by
        cases i with
        | zero => decide
        | succ k =>
          have h := tribonacciLen_succ_succ_succ (3 * k + 2)
          rw [show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega,
            show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by omega,
            show 3 * k + 2 + 1 = 3 * (k + 1) by omega] at h
          omega
      have hl0_lt2 : l + tribonacciLen (3 * i) < tribonacciLen (3 * i + 2) := by omega
      have hz_eq :
          x + bVecSum i 4 =
            rauzyPoint (tribonacciLen (3 * i + 2) + (l + tribonacciLen (3 * i))) := by
        rw [bVecSum_four, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_two,
          Nat.add_zero, ← add_assoc, hx0, rauzyBasePoint_def]
        exact rauzyPoint_add_tribonacciLen_of_lt hl0_lt2
      have hlen_lt :
          tribonacciLen (3 * i + 2) + (l + tribonacciLen (3 * i)) <
            tribonacciLen (3 * i + 3) := by omega
      have hmemA : x + bVecSum i 4 ∈ aLayer (i : ℤ) :=
        mem_aLayer_iff_tribonacciLen.mpr
          ⟨tribonacciLen (3 * i + 2) + (l + tribonacciLen (3 * i)), by omega, hlen_lt, hz_eq.symm⟩
      have hlz :
          rauzyLength (x + bVecSum i 4) =
            tribonacciLen (3 * i + 2) + (l + tribonacciLen (3 * i)) := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
    · have hl1_lt2 : tribonacciLen (3 * i + 1) + l < tribonacciLen (3 * i + 2) := by
        cases i with
        | zero =>
          rw [Nat.mul_zero, Nat.zero_add, tribonacciLen_one, tribonacciLen_two]
          rw [bMaxLen_zero] at hlen_max
          change l ≤ 0 at hlen_max
          omega
        | succ k =>
          have hpred := bMaxLen_lt_add_pred (i := k + 1) (by omega)
          have hrec2 := tribonacciLen_succ_eq_add_pair (n := 3 * (k + 1) + 1) (by omega)
          rw [show 3 * (k + 1) + 1 + 1 = 3 * (k + 1) + 2 by omega,
            show 3 * (k + 1) + 1 - 1 = 3 * (k + 1) by omega,
            show 3 * (k + 1) + 1 - 2 = 3 * (k + 1) - 1 by omega] at hrec2
          change l ≤ bMaxLen (k + 1) at hlen_max
          omega
      have hz_eq :
          x + bVecSum i 5 =
            rauzyPoint (tribonacciLen (3 * i + 2) + (tribonacciLen (3 * i + 1) + l)) := by
        rw [bVecSum_five, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_one, Fin.val_two,
          ← add_assoc, ← hl_eq, rauzyBasePoint_def,
          rauzyPoint_add_tribonacciLen_of_lt hl_lt1, rauzyBasePoint_def]
        exact rauzyPoint_add_tribonacciLen_of_lt hl1_lt2
      have hlz :
          rauzyLength (x + bVecSum i 5) =
            tribonacciLen (3 * i + 2) + (tribonacciLen (3 * i + 1) + l) := by
        rw [hz_eq, rauzyLength_rauzyPoint]
      rcases hx_alt with hlt0 | ⟨hi1, y, hy, hxy, hly⟩
      · have hlen_lt :
            tribonacciLen (3 * i + 2) + (tribonacciLen (3 * i + 1) + l) <
              tribonacciLen (3 * i + 3) := by omega
        have hmemA : x + bVecSum i 5 ∈ aLayer (i : ℤ) :=
          mem_aLayer_iff_tribonacciLen.mpr
            ⟨tribonacciLen (3 * i + 2) + (tribonacciLen (3 * i + 1) + l),
              by omega, hlen_lt, hz_eq.symm⟩
        refine ⟨Or.inl hmemA, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_, Or.inl ?_⟩ <;> omega
      · have hy_mem_Ui : y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k := by
          simp only [Set.mem_iUnion, Set.mem_Ico] at hy ⊢
          rcases hy with ⟨k, ⟨hk1, hk2⟩, hyk⟩
          exact ⟨k, ⟨hk1, by omega⟩, hyk⟩
        obtain ⟨hy_set, hy_max, _, _, _⟩ := hU y hy_mem_Ui
        have hy_lt : rauzyLength y < tribonacciLen (3 * (i + 1)) :=
          lt_of_le_of_lt hy_max
            (lt_trans (bMaxLen_lt_succ i) (tribonacciLen_strictMono (by omega)))
        have hy_mem_Ai : y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) ((i + 1 : ℕ) : ℤ), aLayer k := by
          rw [iUnion_Ico_aLayer_eq (i + 1)]
          exact ⟨rauzyLength y, hy_lt, rauzyPoint_rauzyLength hy_set⟩
        have hz_y : x + bVecSum i 5 = y + rauzyBasePoint (3 * (i + 1)) := by
          have hb_rec :
              rauzyBasePoint (3 * i) + rauzyBasePoint (3 * i + 1) + rauzyBasePoint (3 * i + 2) =
                rauzyBasePoint (3 * (i + 1)) := by
            rw [h3i_succ, rauzyBasePoint_succ_succ_succ (3 * i)]
            abel
          rw [bVecSum_five, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_one, Fin.val_two,
            hxy, ← hb_rec]
          abel
        have hmem_part : x + bVecSum i 5 ∈ aLayerPart (i + 1) 0 := by
          refine mem_aLayerPart_zero_iff.mpr ⟨y, hy_mem_Ai, ?_⟩
          rw [rauzyLayerBase_def, Fin.val_zero, Nat.add_zero, hz_y]
        have hlz_y : rauzyLength (x + bVecSum i 5) =
            rauzyLength y + tribonacciLen (3 * (i + 1)) := by
          change l = rauzyLength y + tribonacciLen (3 * i) at hly
          omega
        refine ⟨Or.inr hmem_part, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_,
          Or.inr ⟨y, hy_mem_Ui, hz_y, hlz_y⟩⟩
        omega
    · have hl_lt3 : l < tribonacciLen (3 * (i + 1)) :=
        lt_trans hl_lt1 (tribonacciLen_strictMono (by omega))
      have hz_x : x + bVecSum i 6 = x + rauzyBasePoint (3 * (i + 1)) := by
        rw [bVecSum_six, rauzyLayerBase_def, Fin.val_zero, Nat.add_zero]
      have hz_eq : x + bVecSum i 6 = rauzyPoint (tribonacciLen (3 * (i + 1)) + l) := by
        rw [hz_x, ← hl_eq, rauzyBasePoint_def]
        exact rauzyPoint_add_tribonacciLen_of_lt hl_lt3
      have hlz :
          rauzyLength (x + bVecSum i 6) = l + tribonacciLen (3 * (i + 1)) := by
        rw [hz_eq, rauzyLength_rauzyPoint, add_comm]
      have hx_mem_Ai : x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) ((i + 1 : ℕ) : ℤ), aLayer k := by
        rw [iUnion_Ico_aLayer_eq (i + 1)]
        exact ⟨l, hl_lt3, hl_eq⟩
      have hmem_part : x + bVecSum i 6 ∈ aLayerPart (i + 1) 0 := by
        refine mem_aLayerPart_zero_iff.mpr ⟨x, hx_mem_Ai, ?_⟩
        rw [rauzyLayerBase_def, Fin.val_zero, Nat.add_zero, hz_x]
      refine ⟨Or.inr hmem_part, hz_eq ▸ rauzyPoint_mem_rauzySet _, ?_,
        Or.inr ⟨x, hx, hz_x, hlz⟩⟩
      omega
  exact ⟨ha_sub, fun z hz ↦ (hb_props z hz).1, fun z hz ↦ (hb_props z hz).2⟩

private lemma bLayerInv_succ {i : ℕ} (hinv : BLayerInv i) : BLayerInv (i + 1) := by
  have hstep := bLayer_step_props hinv
  obtain ⟨ha_sub, _, hb_props⟩ := hstep
  obtain ⟨hU, hsubU⟩ := hinv
  have hIco :
      Set.Ico (-1 : ℤ) ((i + 1 : ℕ) : ℤ) = Set.Ico (-1 : ℤ) (i : ℤ) ∪ {(i : ℤ)} := by
    ext k
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
    omega
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hIco, Set.biUnion_union, Set.biUnion_singleton, Set.mem_union] at hz
    have hcore :
        z ∈ rauzySet ∧
        rauzyLength z ≤ bMaxLen (i + 1) ∧
        (rauzyLength z < tribonacciLen (3 * (i + 1)) ∨
          ∃ y ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k,
            z = y + rauzyBasePoint (3 * (i + 1)) ∧
            rauzyLength z = rauzyLength y + tribonacciLen (3 * (i + 1))) := by
      rcases hz with hzU | hzW
      · obtain ⟨hz_set, hz_max, _, _, _⟩ := hU z hzU
        have hz_lt3 : rauzyLength z < tribonacciLen (3 * (i + 1)) :=
          lt_of_le_of_lt hz_max
            (lt_trans (bMaxLen_lt_succ i) (tribonacciLen_strictMono (by omega)))
        have hle : bMaxLen i ≤ bMaxLen (i + 1) := by rw [bMaxLen_succ]; omega
        exact ⟨hz_set, le_trans hz_max hle, Or.inl hz_lt3⟩
      · exact hb_props z hzW
    rcases hcore with ⟨hz_set, hz_max, hz_alt⟩
    have hm : 3 ≤ 3 * (i + 1) := by omega
    have hadd :
        (z + rauzyBasePoint (3 * (i + 1)) =
          rauzyPoint (rauzyLength z + tribonacciLen (3 * (i + 1)))) ∧
        (z + rauzyBasePoint (3 * (i + 1)) + rauzyBasePoint (3 * (i + 1) + 1) =
          rauzyPoint (rauzyLength z + tribonacciLen (3 * (i + 1)) +
            tribonacciLen (3 * (i + 1) + 1))) := by
      rcases hz_alt with hz_lt | ⟨y, hyU, hzy, hlzy⟩
      · exact add_rauzyBasePoint_of_lt hm hz_set hz_lt
      · obtain ⟨_, hy_max, hy1, hy2, _⟩ := hU y hyU
        have hy_lt : rauzyLength y < tribonacciLen (3 * (i + 1) - 2) := by
          rw [show 3 * (i + 1) - 2 = 3 * i + 1 by omega]
          exact lt_of_le_of_lt hy_max (bMaxLen_lt_succ i)
        have hy1' :
            y + rauzyBasePoint (3 * (i + 1) - 3) =
              rauzyPoint (rauzyLength y + tribonacciLen (3 * (i + 1) - 3)) := by
          simpa only [show 3 * (i + 1) - 3 = 3 * i by omega] using hy1
        have hy2' :
            y + rauzyBasePoint (3 * (i + 1) - 3) + rauzyBasePoint (3 * (i + 1) - 2) =
              rauzyPoint
                (rauzyLength y + tribonacciLen (3 * (i + 1) - 3) +
                  tribonacciLen (3 * (i + 1) - 2)) := by
          simpa only [show 3 * (i + 1) - 3 = 3 * i by omega,
            show 3 * (i + 1) - 2 = 3 * i + 1 by omega] using hy2
        exact add_rauzyBasePoint_of_eq_add hm hy_lt hy1' hy2' hzy hlzy
    refine ⟨hz_set, hz_max, hadd.1, hadd.2, ?_⟩
    rcases hz_alt with hz_lt | ⟨y, hyU, hzy, hlzy⟩
    · exact Or.inl hz_lt
    · exact Or.inr ⟨by omega, y, by simpa using hyU, hzy, hlzy⟩
  · rw [hIco, Set.biUnion_union, Set.biUnion_singleton,
      Set.biUnion_union, Set.biUnion_singleton]
    exact Set.union_subset_union hsubU ha_sub

private lemma bLayerInv_all (i : ℕ) : BLayerInv i := by
  induction i with
  | zero => exact bLayerInv_zero
  | succ i ih => exact bLayerInv_succ ih

/-- Every A-layer is contained in the corresponding B-layer: `aLayer i ⊆ bLayer i`. -/
theorem aLayer_subset_bLayer (i : ℤ) : aLayer i ⊆ bLayer i := by
  cases i with
  | ofNat n =>
    exact (bLayer_step_props (bLayerInv_all n)).1
  | negSucc m =>
    cases m with
    | zero =>
      change aLayer (-1) ⊆ bLayer (-1)
      rw [aLayer_neg_one, bLayer_neg_one]
    | succ r =>
      rw [aLayer_lt_neg_one (by omega), bLayer_lt_neg_one (by omega)]

/-- For every `i : ℕ`, `aLayer (i : ℤ)` is strictly contained in `bLayer (i : ℤ)`. -/
theorem aLayer_ssubset_bLayer (i : ℕ) : aLayer (i : ℤ) ⊂ bLayer (i : ℤ) := by
  refine ⟨aLayer_subset_bLayer (i : ℤ), fun hsub ↦ ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), bLayer k :=
    Set.mem_biUnion ⟨le_rfl, by omega⟩ (by rw [bLayer_neg_one]; exact Set.mem_singleton 0)
  have h_mem_b : rauzyLayerBase (i + 1) 0 ∈ bLayer (i : ℤ) := by
    simpa [bChild_six] using bChild_mem_bLayer_of_mem_prev h0_mem 6
  have h_mem_a_succ : rauzyLayerBase (i + 1) 0 ∈ aLayer ((i + 1 : ℕ) : ℤ) :=
    rauzyLayerBase_mem_aLayer (i + 1) 0
  have hdisj : Disjoint (aLayer (i : ℤ)) (aLayer ((i + 1 : ℕ) : ℤ)) :=
    aLayer_pairwise_disjoint (by omega)
  exact (Set.disjoint_left.mp hdisj) (hsub h_mem_b) h_mem_a_succ

/-- Sharp upper inclusion for `bLayer (i : ℤ)`: `W_i ⊆ V_i ∪ V_{i+1}^(0)`. -/
theorem bLayer_subset_aLayer_union_succ_zero (i : ℕ) :
    bLayer (i : ℤ) ⊆ aLayer (i : ℤ) ∪ aLayerPart (i + 1) 0 :=
  (bLayer_step_props (bLayerInv_all i)).2.1

/-- The union of all B-layers equals the union of all A-layers. -/
theorem iUnion_bLayer_eq_iUnion_aLayer : (⋃ i : ℤ, bLayer i) = ⋃ i : ℤ, aLayer i := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    cases i with
    | ofNat n =>
      change x ∈ bLayer (n : ℤ) at hxi
      rcases bLayer_subset_aLayer_union_succ_zero n hxi with h0 | h1
      · exact Set.mem_iUnion.mpr ⟨(n : ℤ), h0⟩
      · have hmem : x ∈ aLayer ((n + 1 : ℕ) : ℤ) := by
          rw [aLayer_nonneg_eq_iUnion_aLayerPart]
          exact Set.mem_iUnion.mpr ⟨0, h1⟩
        exact Set.mem_iUnion.mpr ⟨((n + 1 : ℕ) : ℤ), hmem⟩
    | negSucc m =>
      cases m with
      | zero =>
        change x ∈ bLayer (-1) at hxi
        rw [bLayer_neg_one, ← aLayer_neg_one] at hxi
        exact Set.mem_iUnion.mpr ⟨-1, hxi⟩
      | succ r =>
        rw [bLayer_lt_neg_one (by omega)] at hxi
        exact False.elim hxi
  · exact Set.iUnion_mono aLayer_subset_bLayer

/-- The Rauzy fractal `rauzySet` is equal to the union of all B-layers `⋃ i : ℤ, bLayer i`. -/
theorem rauzySet_eq_iUnion_bLayer : rauzySet = ⋃ i : ℤ, bLayer i := by
  rw [rauzySet_eq_iUnion_aLayer, iUnion_bLayer_eq_iUnion_aLayer]

end ComparisonAndTheorem2

/-! ### 4. Section 4 errata counterexamples -/

section SourceErrata

/-- Refutation of the printed inclusion `W_i ⊂ V_{i+1}^(0)` for every `i : ℕ`: `b_i^(0)` belongs
to `bLayer (i : ℤ)` but has word length `tribonacciLen (3 * i)`, whereas every element of
`aLayerPart (i + 1) 0` has word length at least `tribonacciLen (3 * i + 3)`. -/
theorem not_bLayer_subset_aLayerPart_succ_zero (i : ℕ) :
    ¬ (bLayer (i : ℤ) ⊆ aLayerPart (i + 1) 0) := by
  intro hsub
  have hmem : rauzyLayerBase i 0 ∈ bLayer (i : ℤ) :=
    aLayer_subset_bLayer (i : ℤ) (rauzyLayerBase_mem_aLayer i 0)
  obtain ⟨x, hx, hx_eq⟩ := mem_aLayerPart_zero_iff.mp (hsub hmem)
  rw [iUnion_Ico_aLayer_eq (i + 1)] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  simp only [rauzyLayerBase_def, Fin.val_zero, Nat.add_zero, rauzyBasePoint_def] at hx_eq
  rw [rauzyPoint_add_tribonacciLen_of_lt hl] at hx_eq
  have hinj := rauzyPoint_injective hx_eq
  have hlt : tribonacciLen (3 * i) < tribonacciLen (3 * (i + 1)) :=
    tribonacciLen_strictMono (by omega)
  omega

/-- Refutation of the printed sum `s_{k+1}^(4) + s_{k+1}^(6) = b_{k+1}^(0)` for every `k : ℕ`. -/
theorem bVec_succ_four_add_six_ne (k : ℕ) :
    bVec (k + 1) 4 + bVec (k + 1) 6 ≠ rauzyLayerBase (k + 1) 0 := by
  rw [bVec_apply_four, bVec_apply_six]
  intro h
  have h0 : rauzyLayerBase (k + 1) 0 = 0 := by
    have hsub := congrArg (fun v ↦ v - rauzyLayerBase (k + 1) 0) h
    simpa using hsub
  rw [rauzyLayerBase_def, Fin.val_zero, Nat.add_zero] at h0
  exact rauzyBasePoint_ne_zero (3 * (k + 1)) h0

/-- Refutation of the printed difference `s_{k+1}^(1) = b_{k+1}^(0) - b_{k+1}^(0)` for every
`k : ℕ`. -/
theorem bVec_succ_one_ne_sub_self (k : ℕ) :
    bVec (k + 1) 1 ≠ rauzyLayerBase (k + 1) 0 - rauzyLayerBase (k + 1) 0 := by
  rw [bVec_apply_one, sub_self, ne_eq, sub_eq_zero]
  intro h
  have hlen := congrArg rauzyLength h
  simp only [rauzyLength_rauzyLayerBase, Fin.val_one, Fin.val_zero, Nat.add_zero] at hlen
  have hlt := tribonacciLen_lt_succ (3 * (k + 1))
  omega

end SourceErrata

end Papers.arxiv_2308_10213
