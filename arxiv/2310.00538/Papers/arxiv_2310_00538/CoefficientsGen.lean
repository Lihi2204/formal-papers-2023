module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00538.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Expansion Coefficient Reduction

This module formalizes the general algorithm for computing partial-fraction expansion coefficients
$a_{i, j_x, j_y}$ via slack-variable lifting and iterative row elimination into $2^{m-1}$ double
partitions from Appendix A of Boris Rubinstein, *On Cayley algorithm for double partition*
(`arXiv:2310.00538`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00538.coeffSumBound`, `Papers.arxiv_2310_00538.coeffStepBound`,
  `Papers.arxiv_2310_00538.expansionCoeff_eq_sum_boxSols`: Diophantine decomposition of
  $a_{i, j_x, j_y}$ over $0 \le t \le T_i(j_y) = \lfloor (B_i - j_y)/\beta_i \rfloor$.
- `Papers.arxiv_2310_00538.otherCol_lt_of_lt`, `Papers.arxiv_2310_00538.otherColEquiv`,
  `Papers.arxiv_2310_00538.reducedCoeffMatrix`,
  `Papers.arxiv_2310_00538.liftedCoeffMatrix`, `Papers.arxiv_2310_00538.liftedCoeffTarget`,
  `Papers.arxiv_2310_00538.expansionCoeff_eq_sum_vectorPartition`: slack-variable lifting of the
  box-bounded system to an $(m+1) \times 2(m-1)$ vector partition problem.
- `Papers.arxiv_2310_00538.partialElimMatrix`, `Papers.arxiv_2310_00538.partialElimTarget`,
  `Papers.arxiv_2310_00538.binaryShiftVec`, `Papers.arxiv_2310_00538.binaryShiftTarget`,
  `Papers.arxiv_2310_00538.vectorPartition_partialElim_step`,
  `Papers.arxiv_2310_00538.vectorPartition_partialElim_eq_sum`,
  `Papers.arxiv_2310_00538.vectorPartition_lifted_eq_alternating_doublePartition`,
  `Papers.arxiv_2310_00538.expansionCoeff_eq_alternating_doublePartition`: iterative elimination
  of the $m - 1$ slack rows reducing each lifted vector partition to an alternating sum over
  $\{0, 1\}^{m-1}$ of double partitions with generator matrix $\mathbf{D}^2$.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- Appendix A (, –):
  `coeffSumBound`, `coeffStepBound`, `expansionCoeff_eq_sum_boxSols`, `liftedCoeffMatrix`,
  `liftedCoeffTarget`, `expansionCoeff_eq_sum_vectorPartition`, `partialElimMatrix`,
  `binaryShiftVec`, `binaryShiftTarget`, `vectorPartition_partialElim_step`,
  `vectorPartition_partialElim_eq_sum`, `vectorPartition_lifted_eq_alternating_doublePartition`,
  `expansionCoeff_eq_alternating_doublePartition`.

## Formalization Notes

None in the proved results; note that equations – in
`arXiv:2310.00538` print an extraneous outer summation over the binary multi-index inside the
definition of the individual shifted target vector $\mathbf{s}^{m+1-r}_{\mathbf{i}(r)}$, which
`binaryShiftVec` and `binaryShiftTarget` formalize with the intended unsummed linear combination.
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

/-! ### Section 1: Diophantine Decomposition of Expansion Coefficients -/

section DiophantineDecomposition

/-- Upper bound $B_i = (\beta_i - 1) |\boldsymbol{\beta}'_i|$ on $\mathbf{K}' \cdot
\boldsymbol{\beta}'_i$ for box vectors $0 \le k_j \le \beta_i - 1$. -/
def coeffSumBound {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) : ℕ :=
  (D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1

/-- Maximum step index $T_i(j_y) = \lfloor (B_i - j_y) / \beta_i \rfloor$ in the Diophantine
decomposition of $a_{i, j_x, j_y}$. -/
def coeffStepBound {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) (jy : ℤ) : ℕ :=
  ((coeffSumBound D i : ℤ) - jy).toNat / D 1 i

/-- **Diophantine decomposition of expansion coefficients**: for $0 < \beta_i$ and $0 \le j_y <
\beta_i$, $a_{i, j_x, j_y}$ equals the
sum over $0 \le t \le T_i(j_y)$ of the number of box vectors $0 \le k_j < \beta_i$ ($j \ne i$)
satisfying $\mathbf{K}' \cdot \mathbf{b}'_i = j_x + b_i t$ and
$\mathbf{K}' \cdot \boldsymbol{\beta}'_i = j_y + \beta_i t$. -/
theorem expansionCoeff_eq_sum_boxSols {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) (jx : ℤ) {jy : ℤ} (hjy0 : 0 ≤ jy) (hjy_lt : jy < (D 1 i : ℤ)) :
    expansionCoeff D i jx jy =
      ∑ t ∈ Finset.range (coeffStepBound D i jy + 1),
        ((Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)).filter
          fun K ↦
            (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ) = jx + (D 0 i : ℤ) * (t : ℤ)) ∧
            (∑ j, (K j : ℤ) * (D 1 j.1 : ℤ) = jy + (D 1 i : ℤ) * (t : ℤ))).card := by
  let box := Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)
  let S := box.filter fun K ↦ coeffShiftX D i K = jx ∧ coeffShiftY D i K = jy
  let f : ({j : Fin m // j ≠ i} → ℕ) → ℕ := fun K ↦ (∑ j, K j * D 1 j.1) / D 1 i
  let jyN : ℕ := jy.toNat
  have hjyN_eq : (jyN : ℤ) = jy := Int.toNat_of_nonneg hjy0
  have hjyN_lt : jyN < D 1 i := by omega
  have hmaps : ∀ K ∈ S, f K ∈ Finset.range (coeffStepBound D i jy + 1) := by
    intro K hK
    rw [Finset.mem_filter] at hK
    rw [Finset.mem_range]
    have hK_le : ∀ j, K j ≤ D 1 i - 1 := fun j ↦
      Nat.le_sub_one_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hK.1 j))
    have hsum_le : ∑ j, K j * D 1 j.1 ≤ coeffSumBound D i := by
      dsimp only [coeffSumBound]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hK_le j)
    have hmod : (∑ j, K j * D 1 j.1) % D 1 i = jyN := by
      have hy : (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ) = (jyN : ℤ) :=
        hK.2.2.trans hjyN_eq.symm
      exact Int.ofNat_inj.mp hy
    have hdm : D 1 i * f K + jyN = ∑ j, K j * D 1 j.1 := by
      dsimp only [f]
      rw [← hmod]
      exact Nat.div_add_mod (∑ j, K j * D 1 j.1) (D 1 i)
    have hdiff : ((coeffSumBound D i : ℤ) - jy).toNat = coeffSumBound D i - jyN := by omega
    have hmul_le : D 1 i * f K ≤ coeffSumBound D i - jyN := by omega
    have hdiv_le : f K ≤ coeffStepBound D i jy := by
      dsimp only [coeffStepBound]
      rw [hdiff, Nat.le_div_iff_mul_le hβ]
      linarith
    exact Nat.lt_succ_of_le hdiv_le
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  ext K
  simp only [S, f, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hK, hx, hy⟩, ht⟩
    refine ⟨hK, ?_, ?_⟩
    · change (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
          (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) = jx at hx
      rw [ht] at hx
      linarith
    · have hmod : (∑ j, K j * D 1 j.1) % D 1 i = jyN := by
        have hy' : (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ) = (jyN : ℤ) := hy.trans hjyN_eq.symm
        exact Int.ofNat_inj.mp hy'
      have hdm : ∑ j, K j * D 1 j.1 = D 1 i * t + jyN := by
        have h1 := Nat.div_add_mod (∑ j, K j * D 1 j.1) (D 1 i)
        rw [ht, hmod] at h1
        exact h1.symm
      have hdm_z : ((∑ j, K j * D 1 j.1 : ℕ) : ℤ) = jy + (D 1 i : ℤ) * (t : ℤ) := by
        have h2 : ((∑ j, K j * D 1 j.1 : ℕ) : ℤ) = ((D 1 i * t + jyN : ℕ) : ℤ) :=
          congrArg Nat.cast hdm
        push_cast at h2 ⊢
        linarith
      simpa [mul_comm] using hdm_z
  · rintro ⟨hK, h0, h1⟩
    have hnat : ∑ j, K j * D 1 j.1 = D 1 i * t + jyN := by
      have : ((∑ j, K j * D 1 j.1 : ℕ) : ℤ) = ((D 1 i * t + jyN : ℕ) : ℤ) := by
        push_cast
        linarith
      exact Int.ofNat_inj.mp this
    have hdiv : (∑ j, K j * D 1 j.1) / D 1 i = t := by
      rw [hnat, Nat.mul_add_div hβ, Nat.div_eq_of_lt hjyN_lt, add_zero]
    have hmod : (∑ j, K j * D 1 j.1) % D 1 i = jyN := by
      rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt hjyN_lt]
    refine ⟨⟨hK, ?_, ?_⟩, hdiv⟩
    · change (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
          (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) = jx
      rw [hdiv]
      linarith
    · change (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ) = jy
      rw [hmod, hjyN_eq]

end DiophantineDecomposition

/-! ### Section 2: Slack-Variable Lifting to $(m+1)$-Row Vector Partition -/

section SlackVariableLifting

/-- Index bound `r < m` when `r < i` for `i : Fin m`. -/
theorem otherCol_lt_of_lt {m : ℕ} {i : Fin m} {r : Fin (m - 1)}
    (h : r.val < i.val) : r.val < m := by
  omega

/-- Distinctness `(⟨r, _⟩ : Fin m) ≠ i` when `r < i`. -/
theorem otherCol_ne_of_lt {m : ℕ} {i : Fin m} {r : Fin (m - 1)}
    (h : r.val < i.val) : (⟨r.val, otherCol_lt_of_lt h⟩ : Fin m) ≠ i := by
  intro heq
  have : r.val = i.val := congrArg Fin.val heq
  omega

/-- Index bound `r + 1 < m` for `r : Fin (m - 1)`. -/
theorem otherCol_succ_lt {m : ℕ} {r : Fin (m - 1)} :
    r.val + 1 < m := by
  have hr : r.val < m - 1 := r.isLt
  omega

/-- Distinctness `(⟨r + 1, _⟩ : Fin m) ≠ i` when `¬ r < i`. -/
theorem otherCol_succ_ne {m : ℕ} {i : Fin m} {r : Fin (m - 1)}
    (h : ¬ r.val < i.val) : (⟨r.val + 1, otherCol_succ_lt⟩ : Fin m) ≠ i := by
  intro heq
  have : r.val + 1 = i.val := congrArg Fin.val heq
  omega

/-- Inverse index bound `j < m - 1` when `j < i`. -/
theorem otherCol_inv_lt {m : ℕ} {i : Fin m} {j : {j : Fin m // j ≠ i}}
    (h : j.1.val < i.val) : j.1.val < m - 1 := by
  have hi : i.val < m := i.isLt
  omega

/-- Inverse index bound `j - 1 < m - 1` when `j ≠ i`. -/
theorem otherCol_inv_sub_lt {m : ℕ} {i : Fin m} {j : {j : Fin m // j ≠ i}} :
    j.1.val - 1 < m - 1 := by
  have hj : j.1.val < m := j.1.isLt
  have hne : j.1.val ≠ i.val := fun hv ↦ j.2 (Fin.ext hv)
  omega

/-- Order-preserving equivalence between `Fin (m - 1)` and `{j : Fin m // j ≠ i}` when `1 ≤ m`. -/
def otherColEquiv {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : Fin (m - 1) ≃ {j : Fin m // j ≠ i} where
  toFun r :=
    if h : r.val < i.val then
      ⟨⟨r.val, otherCol_lt_of_lt h⟩, otherCol_ne_of_lt h⟩
    else
      ⟨⟨r.val + 1, otherCol_succ_lt⟩, otherCol_succ_ne h⟩
  invFun j :=
    if h : j.1.val < i.val then
      ⟨j.1.val, otherCol_inv_lt h⟩
    else
      ⟨j.1.val - 1, otherCol_inv_sub_lt⟩
  left_inv r := by
    have _ := hm
    dsimp only
    split_ifs with h1 h2
    · ext; rfl
    · dsimp only at h2; omega
    · ext; dsimp only; omega
  right_inv j := by
    have _ := hm
    have hv_ne : j.1.val ≠ i.val := fun h ↦ j.2 (Fin.ext h)
    dsimp only
    split_ifs with h1 h2
    · ext; rfl
    · dsimp only at h2; omega
    · ext; dsimp only; omega

/-- Reduced $2 \times (m - 1)$ generator matrix $\mathbf{D}^2$ consisting of all columns $j \ne i$
of $\mathbf{D}$ in increasing index order. -/
def reducedCoeffMatrix {m : ℕ} (hm : 1 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    Matrix (Fin 2) (Fin (m - 1)) ℕ :=
  fun row r ↦ D row (otherColEquiv hm i r).1

/-- Entry evaluation of `reducedCoeffMatrix`. -/
@[simp, grind =]
theorem reducedCoeffMatrix_apply {m : ℕ} (hm : 1 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ)
    (i : Fin m) (row : Fin 2) (r : Fin (m - 1)) :
    reducedCoeffMatrix hm D i row r = D row (otherColEquiv hm i r).1 := rfl

/-- Augmented $(m + 1) \times 2(m - 1)$ generator matrix obtained by adjoining $m - 1$ slack
columns enforcing $k_r + \widehat{k}_r = \beta_i - 1$. -/
def liftedCoeffMatrix {m : ℕ} (hm : 1 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    Matrix (Fin ((m - 1) + 2)) (Fin (2 * (m - 1))) ℕ :=
  fun p q ↦
    if p.val = 0 then
      if h : q.val < m - 1 then D 0 (otherColEquiv hm i ⟨q.val, h⟩).1 else 0
    else if p.val = 1 then
      if h : q.val < m - 1 then D 1 (otherColEquiv hm i ⟨q.val, h⟩).1 else 0
    else
      if q.val = p.val - 2 ∨ q.val = (m - 1) + (p.val - 2) then 1 else 0

/-- Target vector $\mathbf{s}^{m+1}(t) = (j_x + b_i t, j_y + \beta_i t, \beta_i - 1, \dots,
\beta_i - 1)^T$ for the lifted $(m + 1)$-row vector partition. -/
def liftedCoeffTarget {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jx jy : ℤ) (t : ℕ) : Fin ((m - 1) + 2) → ℤ :=
  fun p ↦
    if p.val = 0 then jx + (D 0 i : ℤ) * (t : ℤ)
    else if p.val = 1 then jy + (D 1 i : ℤ) * (t : ℤ)
    else (D 1 i : ℤ) - 1

private theorem sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℤ) :
    ∑ q : Fin (2 * n), f q =
      (∑ r : Fin n, f ⟨r.val, by omega⟩) + ∑ r : Fin n, f ⟨n + r.val, by omega⟩ := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := fun s ↦ match s with
        | Sum.inl r => ⟨r.val, by omega⟩
        | Sum.inr r => ⟨n + r.val, by omega⟩
      invFun := fun q ↦
        if h : q.val < n then Sum.inl ⟨q.val, h⟩ else Sum.inr ⟨q.val - n, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl r => simp [r.isLt]
        | inr r =>
          have hnot : ¬ (n + r.val < n) := by omega
          simp [hnot]
      right_inv := fun q ↦ by
        dsimp only
        split_ifs with h
        · ext; rfl
        · ext; dsimp only; omega }
  have hsum : ∑ s : Fin n ⊕ Fin n, f (e s) = ∑ q : Fin (2 * n), f q :=
    Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_sum_type]
  rfl

private theorem vectorPartition_lifted_eq_card_boxSols {m : ℕ} (hm : 1 ≤ m)
    (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m} (hβ : 0 < D 1 i) (jx jy : ℤ) (t : ℕ) :
    vectorPartition (liftedCoeffMatrix hm D i) (liftedCoeffTarget D i jx jy t) =
      ((Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)).filter
        fun K ↦
          (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ) = jx + (D 0 i : ℤ) * (t : ℤ)) ∧
          (∑ j, (K j : ℤ) * (D 1 j.1 : ℤ) = jy + (D 1 i : ℤ) * (t : ℤ))).card := by
  let n := m - 1
  let e := otherColEquiv hm i
  let box := Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)
  let B := box.filter fun K ↦
    (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ) = jx + (D 0 i : ℤ) * (t : ℤ)) ∧
    (∑ j, (K j : ℤ) * (D 1 j.1 : ℤ) = jy + (D 1 i : ℤ) * (t : ℤ))
  have hrow0 (x : Fin (2 * n) → ℕ) :
      ∑ q : Fin (2 * n), (liftedCoeffMatrix hm D i ⟨0, by omega⟩ q : ℤ) * (x q : ℤ) =
        ∑ r : Fin n, (D 0 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ) := by
    rw [sum_fin_two_mul]
    have h2 : ∑ r : Fin n,
        (liftedCoeffMatrix hm D i ⟨0, by omega⟩ ⟨n + r.val, by omega⟩ : ℤ) *
          (x ⟨n + r.val, by omega⟩ : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (n + r.val < m - 1) := by omega
      simp [liftedCoeffMatrix, hnot]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlt : r.val < m - 1 := r.isLt
    simp [liftedCoeffMatrix, hlt, e]
  have hrow1 (x : Fin (2 * n) → ℕ) :
      ∑ q : Fin (2 * n), (liftedCoeffMatrix hm D i ⟨1, by omega⟩ q : ℤ) * (x q : ℤ) =
        ∑ r : Fin n, (D 1 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ) := by
    rw [sum_fin_two_mul]
    have h2 : ∑ r : Fin n,
        (liftedCoeffMatrix hm D i ⟨1, by omega⟩ ⟨n + r.val, by omega⟩ : ℤ) *
          (x ⟨n + r.val, by omega⟩ : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (n + r.val < m - 1) := by omega
      simp [liftedCoeffMatrix, hnot]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlt : r.val < m - 1 := r.isLt
    simp [liftedCoeffMatrix, hlt, e]
  have hrowSlack (r : Fin n) (x : Fin (2 * n) → ℕ) :
      ∑ q : Fin (2 * n), (liftedCoeffMatrix hm D i ⟨r.val + 2, by omega⟩ q : ℤ) * (x q : ℤ) =
        (x ⟨r.val, by omega⟩ : ℤ) + (x ⟨n + r.val, by omega⟩ : ℤ) := by
    rw [sum_fin_two_mul]
    congr 1
    · rw [Finset.sum_eq_single r]
      · simp [liftedCoeffMatrix]
      · intro s _ hs
        have hne1 : s.val ≠ r.val := fun h ↦ hs (Fin.ext h)
        have hne2 : s.val ≠ (m - 1) + r.val := by omega
        simp [liftedCoeffMatrix, hne1, hne2]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    · rw [Finset.sum_eq_single r]
      · simp [liftedCoeffMatrix, n]
      · intro s _ hs
        have hne1 : n + s.val ≠ r.val := by omega
        have hne2 : n + s.val ≠ (m - 1) + r.val := by
          have : s.val ≠ r.val := fun h ↦ hs (Fin.ext h)
          omega
        simp [liftedCoeffMatrix, hne1, hne2]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
  rw [vectorPartition_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr
    (fun x _ j ↦ x ⟨(e.symm j).val, by omega⟩)
    (fun x hx ↦ ?_)
    (fun x y hx hy hxy ↦ ?_)
    (fun K hK ↦ ?_)
  · rw [mem_vectorPartitionSet_iff] at hx
    rw [Finset.mem_coe]
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hslack (r : Fin n) :
        x ⟨r.val, by omega⟩ + x ⟨n + r.val, by omega⟩ = D 1 i - 1 := by
      have hp := hx ⟨r.val + 2, by omega⟩
      rw [hrowSlack] at hp
      have ht : liftedCoeffTarget D i jx jy t ⟨r.val + 2, by omega⟩ = (D 1 i : ℤ) - 1 := by
        simp [liftedCoeffTarget]
      rw [ht] at hp
      omega
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · have := hslack (e.symm j)
      omega
    · have hp0 := hx ⟨0, by omega⟩
      rw [hrow0] at hp0
      have ht0 : liftedCoeffTarget D i jx jy t ⟨0, by omega⟩ = jx + (D 0 i : ℤ) * (t : ℤ) := by
        simp [liftedCoeffTarget]
      rw [ht0] at hp0
      have hsum0 :
          (∑ j : {j : Fin m // j ≠ i},
              (x ⟨(e.symm j).val, by omega⟩ : ℤ) * (D 0 j.1 : ℤ)) =
            ∑ r : Fin n, (D 0 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ) := by
        refine Fintype.sum_equiv e.symm
          (fun j ↦ (x ⟨(e.symm j).val, by omega⟩ : ℤ) * (D 0 j.1 : ℤ))
          (fun r ↦ (D 0 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ))
          fun j ↦ ?_
        simp [mul_comm]
      rw [hsum0]
      exact hp0
    · have hp1 := hx ⟨1, by omega⟩
      rw [hrow1] at hp1
      have ht1 : liftedCoeffTarget D i jx jy t ⟨1, by omega⟩ = jy + (D 1 i : ℤ) * (t : ℤ) := by
        simp [liftedCoeffTarget]
      rw [ht1] at hp1
      have hsum1 :
          (∑ j : {j : Fin m // j ≠ i},
              (x ⟨(e.symm j).val, by omega⟩ : ℤ) * (D 1 j.1 : ℤ)) =
            ∑ r : Fin n, (D 1 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ) := by
        refine Fintype.sum_equiv e.symm
          (fun j ↦ (x ⟨(e.symm j).val, by omega⟩ : ℤ) * (D 1 j.1 : ℤ))
          (fun r ↦ (D 1 (e r).1 : ℤ) * (x ⟨r.val, by omega⟩ : ℤ))
          fun j ↦ ?_
        simp [mul_comm]
      rw [hsum1]
      exact hp1
  · rw [mem_vectorPartitionSet_iff] at hx hy
    ext q
    by_cases hq : q.val < n
    · have h1 := congrFun hxy (e ⟨q.val, hq⟩)
      simpa using h1
    · let r : Fin n := ⟨q.val - n, by omega⟩
      have hq_eq : (⟨n + r.val, by omega⟩ : Fin (2 * n)) = q := by ext; dsimp only [r]; omega
      have h1 := congrFun hxy (e r)
      simp only [Equiv.symm_apply_apply] at h1
      have hsx := hx ⟨r.val + 2, by omega⟩
      have hsy := hy ⟨r.val + 2, by omega⟩
      rw [hrowSlack, hq_eq] at hsx hsy
      omega
  · rw [Finset.mem_coe] at hK
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hK
    let x : Fin (2 * n) → ℕ := fun q ↦
      if h : q.val < n then K (e ⟨q.val, h⟩) else (D 1 i - 1) - K (e ⟨q.val - n, by omega⟩)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_vectorPartitionSet_iff]
      intro p
      by_cases hp0 : p.val = 0
      · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
        rw [hp_eq, hrow0]
        have hx_fst : ∀ r : Fin n, x ⟨r.val, by omega⟩ = K (e r) := fun r ↦ by
          simp [x, r.isLt]
        simp_rw [hx_fst]
        have hsum0 :
            (∑ r : Fin n, (D 0 (e r).1 : ℤ) * (K (e r) : ℤ)) =
              ∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * (D 0 j.1 : ℤ) := by
          refine Fintype.sum_equiv e
            (fun r ↦ (D 0 (e r).1 : ℤ) * (K (e r) : ℤ))
            (fun j ↦ (K j : ℤ) * (D 0 j.1 : ℤ))
            fun r ↦ ?_
          ring
        rw [hsum0]
        simpa [liftedCoeffTarget] using hK.2.1
      · by_cases hp1 : p.val = 1
        · have hp_eq : p = ⟨1, by omega⟩ := Fin.ext hp1
          rw [hp_eq, hrow1]
          have hx_fst : ∀ r : Fin n, x ⟨r.val, by omega⟩ = K (e r) := fun r ↦ by
            simp [x, r.isLt]
          simp_rw [hx_fst]
          have hsum1 :
              (∑ r : Fin n, (D 1 (e r).1 : ℤ) * (K (e r) : ℤ)) =
                ∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * (D 1 j.1 : ℤ) := by
            refine Fintype.sum_equiv e
              (fun r ↦ (D 1 (e r).1 : ℤ) * (K (e r) : ℤ))
              (fun j ↦ (K j : ℤ) * (D 1 j.1 : ℤ))
              fun r ↦ ?_
            ring
          rw [hsum1]
          simpa [liftedCoeffTarget] using hK.2.2
        · let r : Fin n := ⟨p.val - 2, by omega⟩
          have hp_eq : p = ⟨r.val + 2, by omega⟩ := by ext; dsimp only [r]; omega
          rw [hp_eq, hrowSlack]
          have hx_fst : x ⟨r.val, by omega⟩ = K (e r) := by simp [x, r.isLt]
          have hx_snd : x ⟨n + r.val, by omega⟩ = (D 1 i - 1) - K (e r) := by
            have hnot : ¬ (n + r.val < n) := by omega
            simp [x, hnot]
          have hle : K (e r) ≤ D 1 i - 1 := Nat.le_sub_one_of_lt (hK.1 (e r))
          rw [hx_fst, hx_snd]
          have ht : liftedCoeffTarget D i jx jy t ⟨r.val + 2, by omega⟩ = (D 1 i : ℤ) - 1 := by
            simp [liftedCoeffTarget]
          rw [ht]
          omega
    · ext j
      have hlt : (e.symm j).val < n := (e.symm j).isLt
      simp [x, hlt]

/-- **Slack-lifted vector partition formula**: for $1 \le m$, $0 < \beta_i$,
and $0 \le j_y < \beta_i$, $a_{i, j_x, j_y}$ equals the sum over $0 \le t \le T_i(j_y)$ of the
$(m + 1)$-row lifted vector partition $W(\mathbf{s}^{m+1}(t), \mathbf{E}^{m+1})$. -/
theorem expansionCoeff_eq_sum_vectorPartition {m : ℕ} (hm : 1 ≤ m)
    (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) (jx : ℤ) {jy : ℤ} (hjy0 : 0 ≤ jy) (hjy_lt : jy < (D 1 i : ℤ)) :
    expansionCoeff D i jx jy =
      ∑ t ∈ Finset.range (coeffStepBound D i jy + 1),
        vectorPartition (liftedCoeffMatrix hm D i) (liftedCoeffTarget D i jx jy t) := by
  rw [expansionCoeff_eq_sum_boxSols D hβ jx hjy0 hjy_lt]
  exact Finset.sum_congr rfl fun t _ ↦
    (vectorPartition_lifted_eq_card_boxSols hm D hβ jx jy t).symm

end SlackVariableLifting

/-! ### Section 3: Iterative Slack-Row Elimination to $2^{m-1}$ Double Partitions -/

section IterativeRowElimination

/-- Partially-eliminated matrix after removing the last `r` slack rows (`r ≤ n`), retaining
`n - r` slack rows and `n + (n - r)` columns (–). -/
def partialElimMatrix {n : ℕ} (C : Matrix (Fin 2) (Fin n) ℕ) (r : ℕ) :
    Matrix (Fin ((n - r) + 2)) (Fin (n + (n - r))) ℕ :=
  fun p q ↦
    if p.val = 0 then
      if h : q.val < n then C 0 ⟨q.val, h⟩ else 0
    else if p.val = 1 then
      if h : q.val < n then C 1 ⟨q.val, h⟩ else 0
    else
      if q.val = p.val - 2 ∨ q.val = n + (p.val - 2) then 1 else 0

/-- Target vector for `partialElimMatrix` with two-row target `s : Fin 2 → ℤ` and slack capacity
`M : ℕ` (`M = β_i - 1`). -/
def partialElimTarget {rem : ℕ} (s : Fin 2 → ℤ) (M : ℕ) : Fin (rem + 2) → ℤ :=
  fun p ↦
    if p.val = 0 then s 0
    else if p.val = 1 then s 1
    else (M : ℤ)

/-- Reverse column index bound `n - 1 - k < n` for `r ≤ n` and `k : Fin r`. -/
theorem binaryShift_idx_lt {n r : ℕ} (hr : r ≤ n) (k : Fin r) :
    n - 1 - k.val < n := by
  have hk : k.val < r := k.isLt
  omega

/-- Binary-indexed shifted two-row target
$\mathbf{s} - \beta \sum_{k=0}^{r-1} i_k \mathbf{c}_{n-1-k}$ after eliminating `r` slack rows. -/
def binaryShiftVec {n r : ℕ} (hr : r ≤ n) (C : Matrix (Fin 2) (Fin n) ℕ) (β : ℕ)
    (s : Fin 2 → ℤ) (bits : Fin r → Bool) : Fin 2 → ℤ :=
  fun row ↦
    s row - (β : ℤ) *
      ∑ k : Fin r, if bits k then (C row ⟨n - 1 - k.val, binaryShift_idx_lt hr k⟩ : ℤ) else 0

/-- Coordinate evaluation of `binaryShiftVec`. -/
@[simp, grind =]
theorem binaryShiftVec_apply {n r : ℕ} (hr : r ≤ n) (C : Matrix (Fin 2) (Fin n) ℕ) (β : ℕ)
    (s : Fin 2 → ℤ) (bits : Fin r → Bool) (row : Fin 2) :
    binaryShiftVec hr C β s bits row =
      s row - (β : ℤ) *
        ∑ k : Fin r,
          if bits k then (C row ⟨n - 1 - k.val, binaryShift_idx_lt hr k⟩ : ℤ) else 0 := rfl

/-- Complete $2^{m-1}$-term binary-shifted target $\mathbf{s}^2_{\mathbf{i}(m-1)}(t)$ for column
`i` of `D`. -/
def binaryShiftTarget {m : ℕ} (hm : 1 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jx jy : ℤ) (t : ℕ) (bits : Fin (m - 1) → Bool) : Fin 2 → ℤ :=
  binaryShiftVec le_rfl (reducedCoeffMatrix hm D i) (D 1 i)
    (fun row ↦ if row = 0 then jx + (D 0 i : ℤ) * (t : ℤ) else jy + (D 1 i : ℤ) * (t : ℤ))
    bits

/-- Coordinate evaluation of `binaryShiftTarget`. -/
@[simp, grind =]
theorem binaryShiftTarget_apply {m : ℕ} (hm : 1 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jx jy : ℤ) (t : ℕ) (bits : Fin (m - 1) → Bool) (row : Fin 2) :
    binaryShiftTarget hm D i jx jy t bits row =
      binaryShiftVec le_rfl (reducedCoeffMatrix hm D i) (D 1 i)
        (fun r ↦ if r = 0 then jx + (D 0 i : ℤ) * (t : ℤ) else jy + (D 1 i : ℤ) * (t : ℤ))
        bits row := rfl

private theorem partialElimMatrix_has_pos_col {n : ℕ} (r : ℕ) {C : Matrix (Fin 2) (Fin n) ℕ}
    (hcol : ∀ j : Fin n, 0 < C 0 j ∨ 0 < C 1 j) (q : Fin (n + (n - r))) :
    ∃ p : Fin ((n - r) + 2), 0 < partialElimMatrix C r p q := by
  by_cases hq : q.val < n
  · rcases hcol ⟨q.val, hq⟩ with h0 | h1
    · exact ⟨⟨0, by omega⟩, by simp [partialElimMatrix, hq, h0]⟩
    · exact ⟨⟨1, by omega⟩, by simp [partialElimMatrix, hq, h1]⟩
  · refine ⟨⟨(q.val - n) + 2, by omega⟩, ?_⟩
    have hq_ge : n ≤ q.val := Nat.not_lt.mp hq
    have hval : partialElimMatrix C r ⟨(q.val - n) + 2, by omega⟩ q = 1 := by
      dsimp only [partialElimMatrix]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        Nat.add_sub_cancel,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (Nat.add_sub_of_le hq_ge).symm) h)]
    rw [hval]
    exact Nat.zero_lt_one

private theorem vectorPartition_congr_dim {l l' m m' : ℕ} (hl : l = l') (hm : m = m')
    (A : Matrix (Fin l) (Fin m) ℕ) (A' : Matrix (Fin l') (Fin m') ℕ)
    (hA : ∀ (p : Fin l) (q : Fin m), A p q = A' (p.cast hl) (q.cast hm))
    (s : Fin l → ℤ) (s' : Fin l' → ℤ) (hs : ∀ p : Fin l, s p = s' (p.cast hl)) :
    vectorPartition A s = vectorPartition A' s' := by
  rw [vectorPartition_def, vectorPartition_def]
  refine Set.ncard_congr
    (fun x _ q' ↦ x (q'.cast hm.symm))
    (fun x hx ↦ ?_)
    (fun x y _ _ hxy ↦ funext fun q ↦ by
      simpa using congrFun hxy (q.cast hm))
    (fun y hy ↦ ⟨fun q ↦ y (q.cast hm), ?_, funext fun q' ↦ by simp⟩)
  · rw [mem_vectorPartitionSet_iff] at hx ⊢
    intro p'
    have hp := hx (p'.cast hl.symm)
    have hs' : s (p'.cast hl.symm) = s' p' := by
      have h1 := hs (p'.cast hl.symm)
      simpa using h1
    rw [hs'] at hp
    rw [← hp, Fintype.sum_equiv (finCongr hm)
      (fun q ↦ (A (p'.cast hl.symm) q : ℤ) * (x q : ℤ))
      (fun q' ↦ (A' p' q' : ℤ) * (x (q'.cast hm.symm) : ℤ))
      fun q ↦ ?_]
    rw [hA (p'.cast hl.symm) q, Fin.cast_cast, Fin.cast_refl]
    rfl
  · rw [mem_vectorPartitionSet_iff] at hy ⊢
    intro p
    have hp := hy (p.cast hl)
    rw [← hs p] at hp
    rw [← hp]
    refine Fintype.sum_equiv (finCongr hm)
      (fun q ↦ (A p q : ℤ) * (y (q.cast hm) : ℤ))
      (fun q' ↦ (A' (p.cast hl) q' : ℤ) * (y q' : ℤ))
      fun q ↦ ?_
    rw [hA p q]
    rfl

/-- **Single-step slack-row elimination**: eliminating the last remaining
slack row (`v = n - 1 - r`) replaces the vector partition count at `s` with the difference between
the `(r + 1)`-eliminated count at `s` and at `s - (M + 1) • c_{n - 1 - r}`. -/
theorem vectorPartition_partialElim_step {n r : ℕ} (C : Matrix (Fin 2) (Fin n) ℕ)
    (hcol : ∀ j : Fin n, 0 < C 0 j ∨ 0 < C 1 j) (hr : r < n) (s : Fin 2 → ℤ) (M : ℕ) :
    (vectorPartition (partialElimMatrix C r) (partialElimTarget s M) : ℤ) =
      (vectorPartition (partialElimMatrix C (r + 1)) (partialElimTarget s M) : ℤ) -
        (vectorPartition (partialElimMatrix C (r + 1))
          (partialElimTarget
            (fun row ↦ s row - ((M + 1 : ℕ) : ℤ) * (C row ⟨n - 1 - r, by omega⟩ : ℤ)) M) : ℤ) := by
  let rem' := n - (r + 1)
  have hrem_eq : n - r = rem' + 1 := by omega
  let A_prev := partialElimMatrix C r
  let A_next := partialElimMatrix C (r + 1)
  let u : Fin n := ⟨n - 1 - r, by omega⟩
  have hu_val : u.val = rem' := by dsimp only [u, rem']; omega
  let q_u : Fin (n + rem') := ⟨rem', by omega⟩
  let s_shift : Fin 2 → ℤ := fun row ↦ s row - ((M + 1 : ℕ) : ℤ) * (C row u : ℤ)
  have hlast_row (x : Fin (n + (n - r)) → ℕ) :
      ∑ q : Fin (n + (n - r)), (A_prev ⟨rem' + 2, by omega⟩ q : ℤ) * (x q : ℤ) =
        (x ⟨rem', by omega⟩ : ℤ) + (x ⟨n + rem', by omega⟩ : ℤ) := by
    let e : Fin ((n + rem') + 1) ≃ Fin (n + (n - r)) := finCongr (by omega)
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
    have hlast_term :
        (A_prev ⟨rem' + 2, by omega⟩ (e (Fin.last (n + rem'))) : ℤ) *
          (x (e (Fin.last (n + rem'))) : ℤ) = (x ⟨n + rem', by omega⟩ : ℤ) := by
      have he_last : e (Fin.last (n + rem')) = ⟨n + rem', by omega⟩ := rfl
      rw [he_last]
      simp [A_prev, partialElimMatrix]
    rw [hlast_term]
    congr 1
    rw [Finset.sum_eq_single q_u]
    · have he_qu : e q_u.castSucc = ⟨rem', by omega⟩ := rfl
      rw [he_qu]
      simp [A_prev, partialElimMatrix]
    · intro q _ hq
      have hne1 : q.val ≠ rem' := fun h ↦ hq (Fin.ext h)
      have hne2 : q.val ≠ n + rem' := by omega
      have he_q : (e q.castSucc).val = q.val := rfl
      simp [A_prev, partialElimMatrix, he_q, hne1, hne2]
    · intro hmem; exact absurd (Finset.mem_univ q_u) hmem
  have hupper_row (p' : Fin (rem' + 2)) (x : Fin (n + (n - r)) → ℕ) :
      ∑ q : Fin (n + (n - r)), (A_prev ⟨p'.val, by omega⟩ q : ℤ) * (x q : ℤ) =
        ∑ q : Fin (n + rem'), (A_next p' q : ℤ) * (x ⟨q.val, by omega⟩ : ℤ) := by
    let e : Fin ((n + rem') + 1) ≃ Fin (n + (n - r)) := finCongr (by omega)
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
    have hlast_zero :
        (A_prev ⟨p'.val, by omega⟩ (e (Fin.last (n + rem'))) : ℤ) *
          (x (e (Fin.last (n + rem'))) : ℤ) = 0 := by
      have he_last : (e (Fin.last (n + rem'))).val = n + rem' := rfl
      have hnot_lt : ¬ (n + rem' < n) := by omega
      by_cases hp0 : p'.val = 0
      · simp [A_prev, partialElimMatrix, he_last, hnot_lt, hp0]
      · by_cases hp1 : p'.val = 1
        · simp [A_prev, partialElimMatrix, he_last, hnot_lt, hp1]
        · have hp_lt : p'.val < rem' + 2 := p'.isLt
          have hne1 : n + rem' ≠ p'.val - 2 := by omega
          have hne2 : rem' ≠ p'.val - 2 := by omega
          simp [A_prev, partialElimMatrix, he_last, hp0, hp1, hne1, hne2]
    rw [hlast_zero, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have he_q : (e q.castSucc).val = q.val := rfl
    have hmat : A_prev ⟨p'.val, by omega⟩ (e q.castSucc) = A_next p' q := by
      simp [A_prev, A_next, partialElimMatrix, he_q]
    rw [hmat]
    rfl
  let S_all := vectorPartitionSet A_next (partialElimTarget s M)
  let S_box := {x' ∈ S_all | x' q_u < M + 1}
  let S_ge := {x' ∈ S_all | M + 1 ≤ x' q_u}
  have hprev_eq_box : vectorPartition A_prev (partialElimTarget s M) = S_box.ncard := by
    rw [vectorPartition_def]
    refine Set.ncard_congr
      (fun x _ q ↦ x ⟨q.val, by omega⟩)
      (fun x hx ↦ ?_)
      (fun x y hx hy hxy ↦ ?_)
      (fun x' hx' ↦ ?_)
    · rw [mem_vectorPartitionSet_iff] at hx
      refine ⟨?_, ?_⟩
      · rw [mem_vectorPartitionSet_iff]
        intro p'
        have hp := hx ⟨p'.val, by omega⟩
        rw [hupper_row] at hp
        have ht : partialElimTarget (rem := n - r) s M ⟨p'.val, by omega⟩ =
            partialElimTarget (rem := rem') s M p' := by
          simp [partialElimTarget]
        rwa [ht] at hp
      · have hlast := hx ⟨rem' + 2, by omega⟩
        rw [hlast_row] at hlast
        have ht : partialElimTarget (rem := n - r) s M ⟨rem' + 2, by omega⟩ = (M : ℤ) := by
          simp [partialElimTarget]
        rw [ht] at hlast
        change x ⟨rem', by omega⟩ < M + 1
        omega
    · rw [mem_vectorPartitionSet_iff] at hx hy
      ext q
      by_cases hq : q.val < n + rem'
      · exact congrFun hxy ⟨q.val, hq⟩
      · have hq_lt : q.val < n + (n - r) := q.isLt
        have hq_eq : q = ⟨n + rem', by omega⟩ := by ext; dsimp only; omega
        rw [hq_eq]
        have hqx : x ⟨rem', by omega⟩ = y ⟨rem', by omega⟩ := congrFun hxy q_u
        have hx_last := hx ⟨rem' + 2, by omega⟩
        have hy_last := hy ⟨rem' + 2, by omega⟩
        rw [hlast_row] at hx_last hy_last
        have ht : partialElimTarget (rem := n - r) s M ⟨rem' + 2, by omega⟩ = (M : ℤ) := by
          simp [partialElimTarget]
        rw [ht] at hx_last hy_last
        omega
    · let x : Fin (n + (n - r)) → ℕ := fun q ↦
        if h : q.val < n + rem' then x' ⟨q.val, h⟩ else M - x' q_u
      refine ⟨x, ?_, funext fun q ↦ by
        have hq : q.val < n + rem' := q.isLt
        simp [x, hq]⟩
      rw [mem_vectorPartitionSet_iff]
      intro p
      by_cases hp : p.val < rem' + 2
      · have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (rem' + 2)).val, by omega⟩ := Fin.ext rfl
        rw [hp_eq, hupper_row]
        have hx_sub : ∀ q : Fin (n + rem'), x ⟨q.val, by omega⟩ = x' q := fun q ↦ by
          simp [x, q.isLt]
        simp_rw [hx_sub]
        have ht : partialElimTarget (rem := n - r) s M ⟨p.val, by omega⟩ =
            partialElimTarget (rem := rem') s M ⟨p.val, hp⟩ := by
          simp [partialElimTarget]
        rw [ht]
        exact (mem_vectorPartitionSet_iff.mp hx'.1) ⟨p.val, hp⟩
      · have hp_lt : p.val < (n - r) + 2 := p.isLt
        have hp_eq : p = ⟨rem' + 2, by omega⟩ := by ext; dsimp only; omega
        rw [hp_eq, hlast_row]
        have h0n : 0 < n := by omega
        have hx1 : x ⟨rem', by omega⟩ = x' q_u := by simp [x, q_u, h0n]
        have hx2 : x ⟨n + rem', by omega⟩ = M - x' q_u := by simp [x]
        have hle : x' q_u ≤ M := Nat.lt_succ_iff.mp hx'.2
        rw [hx1, hx2]
        have ht : partialElimTarget (rem := n - r) s M ⟨rem' + 2, by omega⟩ = (M : ℤ) := by
          simp [partialElimTarget]
        rw [ht]
        omega
  have hA_next_qu (p' : Fin (rem' + 2)) :
      A_next p' q_u = if p'.val = 0 then C 0 u else if p'.val = 1 then C 1 u else 0 := by
    dsimp only [A_next, partialElimMatrix]
    have hqu_val : q_u.val = n - (r + 1) := rfl
    have hp_lt : p'.val < n - (r + 1) + 2 := p'.isLt
    have hq_lt : q_u.val < n := by omega
    have hu_eq : (⟨q_u.val, hq_lt⟩ : Fin n) = u := Fin.ext (hqu_val.trans hu_val.symm)
    by_cases hp0 : p'.val = 0
    · simp [hp0, hq_lt, hu_eq]
    · by_cases hp1 : p'.val = 1
      · simp [hp1, hq_lt, hu_eq]
      · have hne1 : q_u.val ≠ p'.val - 2 := by omega
        have hne2 : q_u.val ≠ n + (p'.val - 2) := by omega
        simp [hp0, hp1, hne1, hne2]
  have hge_eq_shift : S_ge.ncard = vectorPartition A_next (partialElimTarget s_shift M) := by
    rw [vectorPartition_def]
    refine Set.ncard_congr
      (fun x' _ ↦ Function.update x' q_u (x' q_u - (M + 1)))
      (fun x' hx' ↦ ?_)
      (fun x' y' hx' hy' hxy ↦ ?_)
      (fun y hy ↦ ?_)
    · rw [mem_vectorPartitionSet_iff]
      have hx_sol := mem_vectorPartitionSet_iff.mp hx'.1
      have hge : M + 1 ≤ x' q_u := hx'.2
      intro p'
      have hsum_split :
          ∑ q : Fin (n + rem'),
              (A_next p' q : ℤ) * (Function.update x' q_u (x' q_u - (M + 1)) q : ℤ) =
            (∑ q : Fin (n + rem'), (A_next p' q : ℤ) * (x' q : ℤ)) -
              (A_next p' q_u : ℤ) * ((M + 1 : ℕ) : ℤ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_u),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_u)]
        have hrest :
            ∑ q ∈ Finset.univ.erase q_u,
              (A_next p' q : ℤ) * (Function.update x' q_u (x' q_u - (M + 1)) q : ℤ) =
            ∑ q ∈ Finset.univ.erase q_u, (A_next p' q : ℤ) * (x' q : ℤ) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
        rw [hrest, Function.update_self, Nat.cast_sub hge]
        ring
      rw [hsum_split, hx_sol p', hA_next_qu]
      by_cases hp0 : p'.val = 0
      · simp [partialElimTarget, s_shift, hp0, mul_comm]
      · by_cases hp1 : p'.val = 1
        · simp [partialElimTarget, s_shift, hp1, mul_comm]
        · simp [partialElimTarget, hp0, hp1]
    · ext q
      by_cases hq : q = q_u
      · subst hq
        have h1 := congrFun hxy q_u
        simp only [Function.update_self] at h1
        have hx_ge : M + 1 ≤ x' q_u := hx'.2
        have hy_ge : M + 1 ≤ y' q_u := hy'.2
        omega
      · simpa [Function.update_of_ne hq] using congrFun hxy q
    · let x' := Function.update y q_u (y q_u + (M + 1))
      refine ⟨x', ⟨?_, by simp [x']⟩, ?_⟩
      · rw [mem_vectorPartitionSet_iff]
        have hy_sol := mem_vectorPartitionSet_iff.mp hy
        intro p'
        have hsum_split :
            ∑ q : Fin (n + rem'), (A_next p' q : ℤ) * (x' q : ℤ) =
              (∑ q : Fin (n + rem'), (A_next p' q : ℤ) * (y q : ℤ)) +
                (A_next p' q_u : ℤ) * ((M + 1 : ℕ) : ℤ) := by
          dsimp only [x']
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_u),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_u)]
          have hrest :
              ∑ q ∈ Finset.univ.erase q_u,
                (A_next p' q : ℤ) * (Function.update y q_u (y q_u + (M + 1)) q : ℤ) =
              ∑ q ∈ Finset.univ.erase q_u, (A_next p' q : ℤ) * (y q : ℤ) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
          rw [hrest, Function.update_self, Nat.cast_add]
          ring
        rw [hsum_split, hy_sol p', hA_next_qu]
        by_cases hp0 : p'.val = 0
        · simp [partialElimTarget, s_shift, hp0, mul_comm]
        · by_cases hp1 : p'.val = 1
          · simp [partialElimTarget, s_shift, hp1, mul_comm]
          · simp [partialElimTarget, hp0, hp1]
      · ext q
        by_cases hq : q = q_u
        · subst hq; simp [x']
        · simp [x', hq]
  have hunion : S_all = S_box ∪ S_ge := by
    ext x'
    simp only [S_box, S_ge, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx'
      rcases lt_or_ge (x' q_u) (M + 1) with hlt | hge
      · left; exact ⟨hx', hlt⟩
      · right; exact ⟨hx', hge⟩
    · rintro (⟨hx', _⟩ | ⟨hx', _⟩) <;> exact hx'
  have hdisj : Disjoint S_box S_ge := Set.disjoint_left.mpr fun _ hx0 hx1 ↦ by
    have h0 : _ < M + 1 := hx0.2
    have h1 : M + 1 ≤ _ := hx1.2
    omega
  have hfin_all : S_all.Finite :=
    finite_vectorPartitionSet (partialElimMatrix_has_pos_col (r + 1) hcol) _
  have hfin_box : S_box.Finite := hfin_all.subset fun _ h ↦ h.1
  have hfin_ge : S_ge.Finite := hfin_all.subset fun _ h ↦ h.1
  have hcard_union : S_all.ncard = S_box.ncard + S_ge.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hfin_box hfin_ge]
  have hnext_def : vectorPartition A_next (partialElimTarget s M) = S_all.ncard := rfl
  have hdiff : (S_box.ncard : ℤ) = (S_all.ncard : ℤ) - (S_ge.ncard : ℤ) := by omega
  rw [hprev_eq_box, hdiff, ← hnext_def, hge_eq_shift]

/-- **Inductive row-elimination formula**: after eliminating `r ≤ n` slack
rows, the full lifted vector partition count equals the alternating sum over `bits : Fin r → Bool`
of the `(n - r + 2)`-row vector partition counts with targets
`binaryShiftVec hr C (M + 1) s bits`. -/
theorem vectorPartition_partialElim_eq_sum {n r : ℕ} (C : Matrix (Fin 2) (Fin n) ℕ)
    (hcol : ∀ j : Fin n, 0 < C 0 j ∨ 0 < C 1 j) (hr : r ≤ n) (s : Fin 2 → ℤ) (M : ℕ) :
    (vectorPartition (partialElimMatrix C 0) (partialElimTarget s M) : ℤ) =
      ∑ bits : Fin r → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun k ↦ bits k = true).card *
          (vectorPartition (partialElimMatrix C r)
            (partialElimTarget (binaryShiftVec hr C (M + 1) s bits) M) : ℤ) := by
  induction r with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun k ↦ Fin.elim0 k} := by
      ext bits
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext k
      exact Fin.elim0 k
    rw [huniq, Finset.sum_singleton]
    have hemp : (Finset.univ.filter fun k : Fin 0 ↦ (fun j ↦ Fin.elim0 j) k = true) = ∅ := by
      ext k; exact Fin.elim0 k
    have hshift0 : binaryShiftVec (Nat.zero_le n) C (M + 1) s (fun k ↦ Fin.elim0 k) = s := by
      ext row; simp [binaryShiftVec]
    rw [hemp, Finset.card_empty, pow_zero, one_mul, hshift0]
  | succ r ih =>
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    rw [ih (le_of_lt hr_lt)]
    let e : (Fin r → Bool) × Bool ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun bits ↦ (Fin.init bits, bits (Fin.last r))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun bits ↦ Fin.snoc_init_self bits }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bits _ ↦ ?_
    rw [Fintype.sum_bool]
    have hcard_true :
        (Finset.univ.filter fun k : Fin (r + 1) ↦
            (Fin.snoc (α := fun _ ↦ Bool) bits true) k = true).card =
          (Finset.univ.filter fun k : Fin r ↦ bits k = true).card + 1 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      have h1 :
          (∑ i : Fin r,
              if Fin.snoc (α := fun _ ↦ Bool) bits true i.castSucc = true then 1 else 0) =
            ∑ i : Fin r, if bits i = true then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := bits) (x := true) i]
      have h2 :
          (if Fin.snoc (α := fun _ ↦ Bool) bits true (Fin.last r) = true then 1 else 0) = 1 := by
        rw [Fin.snoc_last (α := fun _ ↦ Bool) (p := bits) (x := true)]
        rfl
      rw [h1, h2]
    have hcard_false :
        (Finset.univ.filter fun k : Fin (r + 1) ↦
            (Fin.snoc (α := fun _ ↦ Bool) bits false) k = true).card =
          (Finset.univ.filter fun k : Fin r ↦ bits k = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      have h1 :
          (∑ i : Fin r,
              if Fin.snoc (α := fun _ ↦ Bool) bits false i.castSucc = true then 1 else 0) =
            ∑ i : Fin r, if bits i = true then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := bits) (x := false) i]
      have h2 :
          (if Fin.snoc (α := fun _ ↦ Bool) bits false (Fin.last r) = true then 1 else 0) = 0 := by
        rw [Fin.snoc_last (α := fun _ ↦ Bool) (p := bits) (x := false)]
        rfl
      rw [h1, h2, add_zero]
    have hshift_false :
        binaryShiftVec hr C (M + 1) s (Fin.snoc bits false) =
          binaryShiftVec (le_of_lt hr_lt) C (M + 1) s bits := by
      ext row
      simp [binaryShiftVec, Fin.sum_univ_castSucc]
    have hshift_true :
        binaryShiftVec hr C (M + 1) s (Fin.snoc bits true) =
          fun row ↦ binaryShiftVec (le_of_lt hr_lt) C (M + 1) s bits row -
            ((M + 1 : ℕ) : ℤ) * (C row ⟨n - 1 - r, by omega⟩ : ℤ) := by
      ext row
      simp only [binaryShiftVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, ↓reduceIte, Fin.val_last]
      ring
    rw [vectorPartition_partialElim_step C hcol hr_lt
      (binaryShiftVec (le_of_lt hr_lt) C (M + 1) s bits) M]
    simp only [e, Equiv.coe_fn_mk, hcard_true, hcard_false, hshift_false, hshift_true, pow_succ]
    ring

/-- **Full slack-row elimination for `liftedCoeffMatrix`**: eliminating all
$m - 1$ slack rows expresses the lifted $(m + 1)$-row vector partition as an alternating sum of
$2^{m-1}$ double partitions on `reducedCoeffMatrix hm D i`. -/
theorem vectorPartition_lifted_eq_alternating_doublePartition {m : ℕ} (hm : 1 ≤ m)
    (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hcol : ∀ j : {j : Fin m // j ≠ i}, 0 < D 0 j.1 ∨ 0 < D 1 j.1)
    (hβ : 0 < D 1 i) (jx jy : ℤ) (t : ℕ) :
    (vectorPartition (liftedCoeffMatrix hm D i) (liftedCoeffTarget D i jx jy t) : ℤ) =
      ∑ bits : Fin (m - 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun k ↦ bits k = true).card *
          (doublePartition (reducedCoeffMatrix hm D i)
            (binaryShiftTarget hm D i jx jy t bits) : ℤ) := by
  let n := m - 1
  let C := reducedCoeffMatrix hm D i
  let s0 : Fin 2 → ℤ := fun row ↦
    if row = 0 then jx + (D 0 i : ℤ) * (t : ℤ) else jy + (D 1 i : ℤ) * (t : ℤ)
  have hcol_C : ∀ r : Fin n, 0 < C 0 r ∨ 0 < C 1 r := fun r ↦ hcol (otherColEquiv hm i r)
  have hM_succ : (D 1 i - 1) + 1 = D 1 i := Nat.sub_add_cancel hβ
  have h0 :
      vectorPartition (liftedCoeffMatrix hm D i) (liftedCoeffTarget D i jx jy t) =
        vectorPartition (partialElimMatrix C 0) (partialElimTarget s0 (D 1 i - 1)) := by
    refine vectorPartition_congr_dim (by omega) (by omega) _ _ (fun p q ↦ ?_) _ _ (fun p ↦ ?_)
    · by_cases hp0 : p.val = 0
      · simp [liftedCoeffMatrix, partialElimMatrix, C, hp0]
      · by_cases hp1 : p.val = 1
        · simp [liftedCoeffMatrix, partialElimMatrix, C, hp1]
        · simp [liftedCoeffMatrix, partialElimMatrix, hp0, hp1]
    · by_cases hp0 : p.val = 0
      · simp [liftedCoeffTarget, partialElimTarget, s0, hp0]
      · by_cases hp1 : p.val = 1
        · simp [liftedCoeffTarget, partialElimTarget, s0, hp1]
        · simp only [liftedCoeffTarget, partialElimTarget, hp0, hp1, ↓reduceIte, Fin.val_cast]
          omega
  rw [h0, vectorPartition_partialElim_eq_sum C hcol_C le_rfl s0 (D 1 i - 1)]
  refine Finset.sum_congr rfl fun bits _ ↦ ?_
  congr 2
  have hn :
      vectorPartition (partialElimMatrix C n)
          (partialElimTarget (binaryShiftVec le_rfl C ((D 1 i - 1) + 1) s0 bits) (D 1 i - 1)) =
        doublePartition C (binaryShiftTarget hm D i jx jy t bits) := by
    rw [doublePartition_def]
    refine vectorPartition_congr_dim (by omega) (by omega) _ _ (fun p q ↦ ?_) _ _ (fun p ↦ ?_)
    · have hp_lt : p.val < 2 := by
        have hp := p.isLt
        omega
      have hq_lt : q.val < m - 1 := by
        have hq := q.isLt
        omega
      by_cases hp0 : p.val = 0
      · have hp_eq : p.cast (by omega) = (0 : Fin 2) := Fin.ext hp0
        simp only [partialElimMatrix, hp0, ↓reduceIte, hq_lt, ↓reduceDIte, hp_eq]
        exact congrArg (C 0) rfl
      · have hp1 : p.val = 1 := by omega
        have hp_eq : p.cast (by omega) = (1 : Fin 2) := Fin.ext hp1
        simp only [partialElimMatrix, hp1, ↓reduceIte, hq_lt, ↓reduceDIte, hp_eq]
        exact congrArg (C 1) rfl
    · have hp_lt : p.val < 2 := by
        have hp := p.isLt
        omega
      have hshift_eq : binaryShiftVec le_rfl C ((D 1 i - 1) + 1) s0 bits =
          binaryShiftTarget hm D i jx jy t bits := by
        rw [hM_succ]; rfl
      rw [hshift_eq]
      by_cases hp0 : p.val = 0
      · have hp_eq : p.cast (by omega) = (0 : Fin 2) := Fin.ext hp0
        simp [partialElimTarget, hp0, hp_eq]
      · have hp1 : p.val = 1 := by omega
        have hp_eq : p.cast (by omega) = (1 : Fin 2) := Fin.ext hp1
        simp [partialElimTarget, hp1, hp_eq]
  rw [hn]

/-- **Alternating double-partition formula for expansion coefficients**:
for $1 \le m$, $0 < \beta_i$, $0 \le j_y < \beta_i$, and nonzero non-$i$ columns,
$a_{i, j_x, j_y}$ equals the double sum over $0 \le t \le T_i(j_y)$ and
$\mathbf{i}(m - 1) \in \{0, 1\}^{m-1}$ of $(-1)^{|\mathbf{i}(m-1)|}
W(\mathbf{s}^2_{\mathbf{i}(m-1)}(t), \mathbf{D}^2)$. -/
theorem expansionCoeff_eq_alternating_doublePartition {m : ℕ} (hm : 1 ≤ m)
    (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hcol : ∀ j : {j : Fin m // j ≠ i}, 0 < D 0 j.1 ∨ 0 < D 1 j.1)
    (hβ : 0 < D 1 i) {jx jy : ℤ} (hjy0 : 0 ≤ jy) (hjy_lt : jy < (D 1 i : ℤ)) :
    (expansionCoeff D i jx jy : ℤ) =
      ∑ t ∈ Finset.range (coeffStepBound D i jy + 1),
        ∑ bits : Fin (m - 1) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun k ↦ bits k = true).card *
            (doublePartition (reducedCoeffMatrix hm D i)
              (binaryShiftTarget hm D i jx jy t bits) : ℤ) := by
  rw [expansionCoeff_eq_sum_vectorPartition hm D hβ jx hjy0 hjy_lt, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦
    vectorPartition_lifted_eq_alternating_doublePartition hm D hcol hβ jx jy t

end IterativeRowElimination

end Papers.arxiv_2310_00538
