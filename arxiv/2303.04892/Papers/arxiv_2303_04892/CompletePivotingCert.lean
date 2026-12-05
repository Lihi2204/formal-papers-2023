module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892, DOI: https://doi.org/10.1137/23m1571903. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Papers.arxiv_2303_04892.RookCert

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Pivoting Certificate Checker and Dimension-11 Refutation of Cryer's Conjecture

Kernel-verified complete-pivoting certificate checker and unconditional standard-Lean-axioms proof
that `11.0495 < g[CP_11(ℝ)]` (and hence `11.035 < g[CP_11(ℝ)]` and
`¬ Matrix.CryerCompletePivotingConjecture`) from Alan Edelman and John
Urschel, *Some New Results on the Maximum Growth Factor in Gaussian Elimination*
(`arXiv:2303.04892`, Sections 1.3 and 5).

## Mathematical Architecture

1. **Complete-pivoted LU criterion (`lu_mem_completePivotedSet`)**: using the exact Schur-complement
   identity `geIter_lu_eq` from `Papers.arxiv_2303_04892.RookCert`, a unit-lower / upper
   factorization `L * U` belongs to `Matrix.completePivotedSet n Set.univ` whenever every active
   suffix sum `‖∑ r ≥ k, L i r * U r j‖` (`k ≤ i, j`) is at most `‖U k k‖` and every pivot
   `U k k` is nonzero.
2. **Kernel-verified integer suffix-sum checker (`checkCPHeader`, `checkAllSuffix`,
   `checkCPCert`)**: verifies row/column triangular bounds (`|L i r| ≤ D`, `|U r j| ≤ U k k`),
   positive pivots `U k k > 0`, and all suffix-sum inequalities
   `|∑_{r=k}^{min i j} L_int i r * U_int r j| ≤ D * U_int k k` via `decide`, with row-chunking
   support via `checkAllSuffix_append` and `growthFactorSup_cp_gt_of_header_and_suffix`.
3. **Explicit `11 × 11` certificate (`cp_lowerbound_11`,
   `eleven_lt_growthFactorSup_completePivotedSet_eleven`,
   `not_cryerCompletePivotingConjecture`)**: exact `11 × 11` integer LU factorization with
   `D = 200000`, `U 10 10 = 4419878`, and `U 0 0 = 400007`, yielding `11.0495 < g[CP_11(ℝ)]` and
   refuting Cryer's complete-pivoting conjecture unconditionally under standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Complete-Pivoted LU Criterion -/

section CompletePivotedLU

/-- A unit-lower / upper-triangular factorization `L * U` over a `NormedField` belongs to
`Matrix.completePivotedSet n Set.univ` whenever `U k k ≠ 0` for all `k` and every truncated
suffix inner product `∑ r : Fin n, if k ≤ r.val then L i r * U r j else 0` (`k ≤ i, j`) has norm
at most `‖U k k‖`. -/
theorem lu_mem_completePivotedSet {n : ℕ} {K : Type*} [NormedField K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0)
    (h_suffix : ∀ k i j : Fin n, k ≤ i → k ≤ j →
      ‖∑ r : Fin n, if k.val ≤ r.val then L i r * U r j else 0‖ ≤ ‖U k k‖) :
    L * U ∈ Matrix.completePivotedSet n (Set.univ : Set K) := by
  have hpiv : Matrix.HasNonzeroPivots (L * U) := fun k ↦ by
    rw [geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k.val k.isLt.le k k le_rfl le_rfl,
      Finset.sum_eq_single k]
    · simp [hL_diag k, hU_diag k]
    · intro r _ hr
      by_cases hkr : k.val ≤ r.val
      · have hlt : k < r := Fin.lt_def.mpr
          (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
        simp [hkr, hL_upper k r hlt]
      · simp [hkr]
    · intro hkmem
      exact (hkmem (Finset.mem_univ k)).elim
  refine ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpiv).ne_zero, fun _ _ ↦ Set.mem_univ _,
    fun k i j hik hjk ↦ ?_⟩
  rw [geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k.val k.isLt.le i j hik hjk]
  have hkk : Matrix.geIter (L * U) k.val k k = U k k := by
    rw [geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k.val k.isLt.le k k le_rfl le_rfl,
      Finset.sum_eq_single k]
    · simp [hL_diag k]
    · intro r _ hr
      by_cases hkr : k.val ≤ r.val
      · have hlt : k < r := Fin.lt_def.mpr
          (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
        simp [hkr, hL_upper k r hlt]
      · simp [hkr]
    · intro hkmem
      exact (hkmem (Finset.mem_univ k)).elim
  rw [hkk]
  exact h_suffix k i j hik hjk

private lemma bddAbove_growthFactor_completePivotedSet_cert {K : Type*} [NormedField K]
    (n : ℕ) (S : Set K) : BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet n S) :=
  ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦
    hgf ▸ Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
      (Matrix.completePivotedSet_subset_partialPivotedSet n S hA)⟩

end CompletePivotedLU

/-! ### Section 2: Kernel-Verified Integer Complete-Pivoting Certificate Checker -/

section CertificateChecker

/-- Decide whether an integer is strictly positive. -/
@[expose] def isPosIntCP : ℤ → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

private lemma isPosIntCP_iff (x : ℤ) : isPosIntCP x = true ↔ 0 < x := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [isPosIntCP]
      | succ k => simp [isPosIntCP]
  | negSucc n => simp [isPosIntCP]

private lemma list_getD_eq_default_cp {α : Type*} (l : List α) (i : ℕ) (a : α)
    (h : l.length ≤ i) : l.getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

private def getIntCP (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  (rows.getD i []).getD j 0

/-- Check that a lower-triangular scaled row of `L` has length `k + 1`, diagonal entry `D`, and
subdiagonal entries bounded in magnitude by `|D|`. -/
@[expose] def checkLRowCP (D : ℤ) : ℕ → List ℤ → Bool
  | 0, [x] => x == D
  | k + 1, x :: xs => x.natAbs.ble D.natAbs && checkLRowCP D k xs
  | _, _ => false

/-- Check all scaled lower-triangular rows of `L` starting from row index `i`. -/
@[expose] def checkLRowsCP (D : ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, row :: rows => checkLRowCP D i row && checkLRowsCP D (i + 1) rows

private lemma checkLRowCP_spec (D : ℤ) :
    ∀ (k : ℕ) (row : List ℤ), checkLRowCP D k row = true →
      row.length = k + 1 ∧ row.getD k 0 = D := by
  intro k row h
  induction k generalizing row with
  | zero =>
      cases row with
      | nil => simp [checkLRowCP] at h
      | cons x xs =>
          cases xs with
          | nil =>
              simp only [checkLRowCP, beq_iff_eq] at h
              exact ⟨rfl, by simp [h]⟩
          | cons _ _ => simp [checkLRowCP] at h
  | succ k ih =>
      cases row with
      | nil => simp [checkLRowCP] at h
      | cons x xs =>
          simp only [checkLRowCP, Bool.and_eq_true] at h
          obtain ⟨hlen, hdiag⟩ := ih xs h.2
          exact ⟨by simp [hlen], by simpa using hdiag⟩

private lemma checkLRowsCP_spec (D : ℤ) :
    ∀ (i : ℕ) (rows : List (List ℤ)), checkLRowsCP D i rows = true →
      ∀ m : ℕ, m < rows.length → checkLRowCP D (i + m) (rows.getD m []) = true
  | _, [], _, m, hm => (Nat.not_lt_zero m hm).elim
  | i, row :: rows, h, 0, _ => by
      simp only [checkLRowsCP, Bool.and_eq_true] at h
      simpa using h.1
  | i, row :: rows, h, m + 1, hm => by
      simp only [checkLRowsCP, Bool.and_eq_true] at h
      have hm' : m < rows.length := Nat.succ_lt_succ_iff.mp (by simpa using hm)
      have ih := checkLRowsCP_spec D (i + 1) rows h.2 m hm'
      rw [show i + (m + 1) = (i + 1) + m by omega]
      simpa using ih

/-- Check that every diagonal pivot entry of `U` is strictly positive. -/
@[expose] def checkDiagPosCP : List ℤ → Bool
  | [] => true
  | d :: ds => isPosIntCP d && checkDiagPosCP ds

private lemma checkDiagPosCP_spec :
    ∀ (ds : List ℤ), checkDiagPosCP ds = true → ∀ k : ℕ, k < ds.length → 0 < ds.getD k 0
  | [], _, k, hk => (Nat.not_lt_zero k hk).elim
  | d :: ds, h, 0, _ => by
      simp only [checkDiagPosCP, Bool.and_eq_true, isPosIntCP_iff] at h
      simpa using h.1
  | d :: ds, h, k + 1, hk => by
      simp only [checkDiagPosCP, Bool.and_eq_true] at h
      have hk' : k < ds.length := Nat.succ_lt_succ_iff.mp (by simpa using hk)
      simpa using checkDiagPosCP_spec ds h.2 k hk'

/-- Check that a transposed column of `U` has length `k + 1`, diagonal entry matching `diagU`, and
off-diagonal entries bounded in magnitude by the corresponding pivots. -/
@[expose] def checkUColCP : List ℤ → ℕ → List ℤ → Bool
  | d :: _, 0, [x] => x == d
  | d :: ds, k + 1, x :: xs => x.natAbs.ble d.natAbs && checkUColCP ds k xs
  | _, _, _ => false

/-- Check all transposed columns of `U` starting from column index `j`. -/
@[expose] def checkUColsCP (diagU : List ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | j, col :: cols => checkUColCP diagU j col && checkUColsCP diagU (j + 1) cols

private lemma checkUColCP_spec :
    ∀ (ds : List ℤ) (k : ℕ) (col : List ℤ), checkUColCP ds k col = true →
      col.length = k + 1 ∧ col.getD k 0 = ds.getD k 0
  | [], _, _, h => by simp [checkUColCP] at h
  | d :: _, 0, [x], h => by
      simp only [checkUColCP, beq_iff_eq] at h
      exact ⟨rfl, by simp [h]⟩
  | _ :: _, 0, [], h => by simp [checkUColCP] at h
  | _ :: _, 0, _ :: _ :: _, h => by simp [checkUColCP] at h
  | _ :: _, k + 1, [], h => by simp [checkUColCP] at h
  | d :: ds, k + 1, x :: xs, h => by
      simp only [checkUColCP, Bool.and_eq_true] at h
      obtain ⟨hlen, hdiag⟩ := checkUColCP_spec ds k xs h.2
      exact ⟨by simp [hlen], by simpa using hdiag⟩

private lemma checkUColsCP_spec (diagU : List ℤ) :
    ∀ (j : ℕ) (cols : List (List ℤ)), checkUColsCP diagU j cols = true →
      ∀ m : ℕ, m < cols.length → checkUColCP diagU (j + m) (cols.getD m []) = true
  | _, [], _, m, hm => (Nat.not_lt_zero m hm).elim
  | j, col :: cols, h, 0, _ => by
      simp only [checkUColsCP, Bool.and_eq_true] at h
      simpa using h.1
  | j, col :: cols, h, m + 1, hm => by
      simp only [checkUColsCP, Bool.and_eq_true] at h
      have hm' : m < cols.length := Nat.succ_lt_succ_iff.mp (by simpa using hm)
      have ih := checkUColsCP_spec diagU (j + 1) cols h.2 m hm'
      rw [show j + (m + 1) = (j + 1) + m by omega]
      simpa using ih

/-- Accumulate suffix inner products of `xs` and `ys` while checking each suffix magnitude against
the corresponding bound in `bs`. -/
@[expose] def suffixCheck (xs ys : List ℤ) (bs : List ℕ) : Bool × ℤ :=
  match xs, ys, bs with
  | x :: xs', y :: ys', b :: bs' =>
      let res := suffixCheck xs' ys' bs'
      let cur := x * y + res.2
      (res.1 && cur.natAbs.ble b, cur)
  | _, _, _ => (true, 0)

private lemma suffixCheck_nil_snd (xs : List ℤ) (bs : List ℕ) :
    (suffixCheck xs [] bs).2 = 0 := by
  cases xs <;> simp [suffixCheck]

private lemma suffixCheck_sum_eq (xs ys : List ℤ) (bs : List ℕ)
    (n : ℕ) (hxs : xs.length ≤ n) (hys : ys.length ≤ n) (hbs : bs.length = n) :
    ∀ k : ℕ, k ≤ n →
      (suffixCheck (xs.drop k) (ys.drop k) (bs.drop k)).2 =
        ∑ r : Fin n, if k ≤ r.val then xs.getD r.val 0 * ys.getD r.val 0 else 0 := by
  intro k hk
  induction n generalizing k xs ys bs with
  | zero =>
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hxs)
      obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hys)
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hbs
      simp [suffixCheck]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      cases k with
      | zero =>
          simp only [List.drop_zero, Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.val_succ]
          cases xs with
          | nil =>
              simp only [suffixCheck, List.getD_nil, zero_mul, zero_add]
              symm
              exact Finset.sum_eq_zero fun r _ ↦ by simp
          | cons x xs' =>
              cases ys with
              | nil =>
                  simp only [suffixCheck, List.getD_nil, mul_zero, zero_add]
                  symm
                  exact Finset.sum_eq_zero fun r _ ↦ by simp
              | cons y ys' =>
                  cases bs with
                  | nil => simp at hbs
                  | cons b bs' =>
                      have hxs' : xs'.length ≤ n := Nat.succ_le_succ_iff.mp hxs
                      have hys' : ys'.length ≤ n := Nat.succ_le_succ_iff.mp hys
                      have hbs' : bs'.length = n := Nat.succ.inj hbs
                      have hrec := ih xs' ys' bs' hxs' hys' hbs' 0 (Nat.zero_le n)
                      simp only [List.drop_zero] at hrec
                      simp only [suffixCheck, List.getD_cons_zero, List.getD_cons_succ]
                      rw [hrec]
                      simp
      | succ k' =>
          have hk' : k' ≤ n := Nat.succ_le_succ_iff.mp hk
          have h0_not : ¬ (k' + 1 ≤ (0 : Fin (n + 1)).val) := by simp
          simp only [h0_not, ↓reduceIte, zero_add, Fin.val_succ, Nat.add_le_add_iff_right]
          cases xs with
          | nil =>
              simp only [List.drop_nil, suffixCheck, List.getD_nil, zero_mul]
              symm
              exact Finset.sum_eq_zero fun r _ ↦ by simp
          | cons x xs' =>
              cases ys with
              | nil =>
                  simp only [List.drop_nil, suffixCheck_nil_snd, List.getD_nil, mul_zero]
                  symm
                  exact Finset.sum_eq_zero fun r _ ↦ by simp
              | cons y ys' =>
                  cases bs with
                  | nil => simp at hbs
                  | cons b bs' =>
                      have hxs' : xs'.length ≤ n := Nat.succ_le_succ_iff.mp hxs
                      have hys' : ys'.length ≤ n := Nat.succ_le_succ_iff.mp hys
                      have hbs' : bs'.length = n := Nat.succ.inj hbs
                      have hrec := ih xs' ys' bs' hxs' hys' hbs' k' hk'
                      simp only [List.drop_succ_cons, List.getD_cons_succ] at hrec ⊢
                      exact hrec

private lemma suffixCheck_spec (xs ys : List ℤ) (bs : List ℕ)
    (n : ℕ) (hxs : xs.length ≤ n) (hys : ys.length ≤ n) (hbs : bs.length = n)
    (hok : (suffixCheck xs ys bs).1 = true) :
    ∀ k : Fin n,
      (∑ r : Fin n, if k.val ≤ r.val then xs.getD r.val 0 * ys.getD r.val 0 else 0).natAbs ≤
        bs.getD k.val 0 := by
  have hdrop : ∀ (k : ℕ) (xs₀ ys₀ : List ℤ) (bs₀ : List ℕ),
      (suffixCheck xs₀ ys₀ bs₀).1 = true →
      (suffixCheck (xs₀.drop k) (ys₀.drop k) (bs₀.drop k)).1 = true ∧
        ((xs₀.drop k ≠ [] ∧ ys₀.drop k ≠ [] ∧ bs₀.drop k ≠ []) →
          (suffixCheck (xs₀.drop k) (ys₀.drop k) (bs₀.drop k)).2.natAbs ≤ bs₀.getD k 0) := by
    intro k
    induction k with
    | zero =>
        intro xs₀ ys₀ bs₀ h
        simp only [List.drop_zero]
        refine ⟨h, fun hne ↦ ?_⟩
        cases xs₀ with
        | nil => exact (hne.1 rfl).elim
        | cons x xs' =>
            cases ys₀ with
            | nil => exact (hne.2.1 rfl).elim
            | cons y ys' =>
                cases bs₀ with
                | nil => exact (hne.2.2 rfl).elim
                | cons b bs' =>
                    simp only [suffixCheck, Bool.and_eq_true, Nat.ble_eq] at h ⊢
                    simpa using h.2
    | succ k ih =>
        intro xs₀ ys₀ bs₀ h
        cases xs₀ with
        | nil => simp [suffixCheck]
        | cons x xs' =>
            cases ys₀ with
            | nil => simp [suffixCheck]
            | cons y ys' =>
                cases bs₀ with
                | nil => simp [suffixCheck]
                | cons b bs' =>
                    simp only [suffixCheck, Bool.and_eq_true] at h
                    simpa [List.drop_succ_cons, List.getD_cons_succ] using ih xs' ys' bs' h.1
  intro k
  have hd := hdrop k.val xs ys bs hok
  rw [← suffixCheck_sum_eq xs ys bs n hxs hys hbs k.val k.isLt.le]
  by_cases hne : xs.drop k.val ≠ [] ∧ ys.drop k.val ≠ [] ∧ bs.drop k.val ≠ []
  · exact hd.2 hne
  · have hzero : (suffixCheck (xs.drop k.val) (ys.drop k.val) (bs.drop k.val)).2 = 0 := by
      rcases not_and_or.mp hne with hx | hrest
      · rw [not_not.mp hx]; simp [suffixCheck]
      · rcases not_and_or.mp hrest with hy | hb
        · cases xs.drop k.val <;> rw [not_not.mp hy] <;> simp [suffixCheck]
        · cases xs.drop k.val <;> cases ys.drop k.val <;> rw [not_not.mp hb] <;>
            simp [suffixCheck]
    rw [hzero]; simp

/-- Check suffix inner-product bounds for one row of `L` against all transposed columns of `U`. -/
@[expose] def checkRowSuffix (bs : List ℕ) (row : List ℤ) : List (List ℤ) → Bool
  | [] => true
  | col :: cols => (suffixCheck row col bs).1 && checkRowSuffix bs row cols

/-- Check suffix inner-product bounds for all rows of `L` against all transposed columns of `U`. -/
@[expose] def checkAllSuffix (bs : List ℕ) : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | row :: rows, cols => checkRowSuffix bs row cols && checkAllSuffix bs rows cols

/-- Suffix checking distributes over list concatenation of row blocks, enabling chunked kernel
verification of large certificates. -/
theorem checkAllSuffix_append (bs : List ℕ) (rows₁ rows₂ cols : List (List ℤ)) :
    checkAllSuffix bs (rows₁ ++ rows₂) cols =
      (checkAllSuffix bs rows₁ cols && checkAllSuffix bs rows₂ cols) := by
  induction rows₁ with
  | nil => simp [checkAllSuffix]
  | cons row rows ih =>
      simp only [List.cons_append, checkAllSuffix, ih, Bool.and_assoc]

private lemma checkRowSuffix_spec (bs : List ℕ) (row : List ℤ) :
    ∀ (cols : List (List ℤ)), checkRowSuffix bs row cols = true →
      ∀ j : ℕ, j < cols.length → (suffixCheck row (cols.getD j []) bs).1 = true
  | [], _, j, hj => (Nat.not_lt_zero j hj).elim
  | col :: cols, h, 0, _ => by
      simp only [checkRowSuffix, Bool.and_eq_true] at h
      simpa using h.1
  | col :: cols, h, j + 1, hj => by
      simp only [checkRowSuffix, Bool.and_eq_true] at h
      have hj' : j < cols.length := Nat.succ_lt_succ_iff.mp (by simpa using hj)
      simpa using checkRowSuffix_spec bs row cols h.2 j hj'

private lemma checkAllSuffix_spec (bs : List ℕ) :
    ∀ (rows cols : List (List ℤ)), checkAllSuffix bs rows cols = true →
      ∀ i j : ℕ, i < rows.length → j < cols.length →
        (suffixCheck (rows.getD i []) (cols.getD j []) bs).1 = true
  | [], _, _, i, _, hi, _ => (Nat.not_lt_zero i hi).elim
  | row :: rows, cols, h, 0, j, _, hj => by
      simp only [checkAllSuffix, Bool.and_eq_true] at h
      simpa using checkRowSuffix_spec bs row cols h.1 j hj
  | row :: rows, cols, h, i + 1, j, hi, hj => by
      simp only [checkAllSuffix, Bool.and_eq_true] at h
      have hi' : i < rows.length := Nat.succ_lt_succ_iff.mp (by simpa using hi)
      simpa using checkAllSuffix_spec bs rows cols h.2 i j hi' hj

/-- Build the list of integer suffix-sum bounds `|D| * |U k k|` from `D` and `diagU`. -/
@[expose] def makeBounds (D : ℕ) : List ℤ → List ℕ
  | [] => []
  | d :: ds => D * d.natAbs :: makeBounds D ds

private lemma makeBounds_length (D : ℕ) (ds : List ℤ) :
    (makeBounds D ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons _ ds ih => simp [makeBounds, ih]

private lemma makeBounds_getD (D : ℕ) (ds : List ℤ) (k : ℕ) :
    (makeBounds D ds).getD k 0 = D * (ds.getD k 0).natAbs := by
  induction ds generalizing k with
  | nil => simp [makeBounds]
  | cons d ds ih =>
      cases k with
      | zero => simp [makeBounds]
      | succ k' => simpa [makeBounds] using ih k'

/-- Verify all structural, positivity, triangular, and growth-ratio header conditions of a
complete-pivoting integer LU certificate, excluding the suffix-sum check. -/
@[expose] def checkCPHeader (n : ℕ) (D num den : ℤ) (diagU : List ℤ)
    (L_rows Ut_cols : List (List ℤ)) : Bool :=
  Nat.ble 1 n && isPosIntCP D && isPosIntCP den &&
  (L_rows.length == n) && (Ut_cols.length == n) && (diagU.length == n) &&
  checkLRowsCP D 0 L_rows &&
  checkDiagPosCP diagU &&
  checkUColsCP diagU 0 Ut_cols &&
  isPosIntCP (den * diagU.getD (n - 1) 0 - num * diagU.getD 0 0)

/-- Verify a complete-pivoting integer LU certificate, combining `checkCPHeader` with
`checkAllSuffix`. -/
@[expose] def checkCPCert (n : ℕ) (D num den : ℤ) (diagU : List ℤ)
    (L_rows Ut_cols : List (List ℤ)) : Bool :=
  checkCPHeader n D num den diagU L_rows Ut_cols &&
  checkAllSuffix (makeBounds D.natAbs diagU) L_rows Ut_cols

/-- Soundness of the split complete-pivoting certificate checker: passing `checkCPHeader` and
`checkAllSuffix` implies the strict lower bound `(num : ℝ) / den < g[CP_n(ℝ)]`. -/
theorem growthFactorSup_cp_gt_of_header_and_suffix
    (n : ℕ) (D num den : ℤ) (diagU : List ℤ) (L_rows Ut_cols : List (List ℤ))
    (hhead : checkCPHeader n D num den diagU L_rows Ut_cols = true)
    (hsuf : checkAllSuffix (makeBounds D.natAbs diagU) L_rows Ut_cols = true) :
    (num : ℝ) / (den : ℝ) <
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  simp only [checkCPHeader, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, isPosIntCP_iff] at hhead
  rcases hhead with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD⟩, hden⟩, hLlen⟩, hUlen⟩, hdlen⟩,
    hLRows⟩, hDiag⟩, hUCols⟩, hineq⟩
  have hSuf := hsuf
  have hL_row : ∀ i : ℕ, i < n →
      (L_rows.getD i []).length = i + 1 ∧ getIntCP L_rows i i = D := fun i hi ↦ by
    have hrow := checkLRowsCP_spec D 0 L_rows hLRows i (hLlen ▸ hi)
    rw [zero_add] at hrow
    exact checkLRowCP_spec D i (L_rows.getD i []) hrow
  have hU_col : ∀ j : ℕ, j < n →
      (Ut_cols.getD j []).length = j + 1 ∧ getIntCP Ut_cols j j = diagU.getD j 0 :=
    fun j hj ↦ by
      have hcol := checkUColsCP_spec diagU 0 Ut_cols hUCols j (hUlen ▸ hj)
      rw [zero_add] at hcol
      exact checkUColCP_spec diagU j (Ut_cols.getD j []) hcol
  let L_ℝ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (getIntCP L_rows i.val j.val : ℝ) / (D : ℝ)
  let U_ℝ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (getIntCP Ut_cols j.val i.val : ℝ)
  have hD_pos : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hden_pos : (0 : ℝ) < den := Int.cast_pos.mpr hden
  have hL_diag : ∀ i : Fin n, L_ℝ i i = 1 := fun i ↦ by
    simp only [L_ℝ, Matrix.of_apply, (hL_row i.val i.isLt).2]
    exact div_self hD_ne
  have hL_upper : ∀ i j : Fin n, i < j → L_ℝ i j = 0 := fun i j hij ↦ by
    have hlen : (L_rows.getD i.val []).length ≤ j.val := by
      rw [(hL_row i.val i.isLt).1]; exact hij
    have h0 : getIntCP L_rows i.val j.val = 0 := list_getD_eq_default_cp _ _ _ hlen
    simp [L_ℝ, h0]
  have hU_lower : ∀ i j : Fin n, j < i → U_ℝ i j = 0 := fun i j hji ↦ by
    have hlen : (Ut_cols.getD j.val []).length ≤ i.val := by
      rw [(hU_col j.val j.isLt).1]; exact hji
    have h0 : getIntCP Ut_cols j.val i.val = 0 := list_getD_eq_default_cp _ _ _ hlen
    simp [U_ℝ, h0]
  have hU_diag_pos : ∀ k : Fin n, 0 < getIntCP Ut_cols k.val k.val := fun k ↦ by
    rw [(hU_col k.val k.isLt).2]
    exact checkDiagPosCP_spec diagU hDiag k.val (Nat.lt_of_lt_of_eq k.isLt hdlen.symm)
  have hU_diag : ∀ k : Fin n, U_ℝ k k ≠ 0 := fun k ↦
    Int.cast_ne_zero.mpr (hU_diag_pos k).ne'
  let bs := makeBounds D.natAbs diagU
  have hbs_len : bs.length = n := by rw [makeBounds_length, hdlen]
  have h_suffix : ∀ k i j : Fin n, k ≤ i → k ≤ j →
      ‖∑ r : Fin n, if k.val ≤ r.val then L_ℝ i r * U_ℝ r j else 0‖ ≤ ‖U_ℝ k k‖ := by
    intro k i j _ _
    have hlenL : (L_rows.getD i.val []).length ≤ n := by
      rw [(hL_row i.val i.isLt).1]; exact i.isLt
    have hlenU : (Ut_cols.getD j.val []).length ≤ n := by
      rw [(hU_col j.val j.isLt).1]; exact j.isLt
    have hok := checkAllSuffix_spec bs L_rows Ut_cols hSuf i.val j.val
      (hLlen ▸ i.isLt) (hUlen ▸ j.isLt)
    have hbd := suffixCheck_spec (L_rows.getD i.val []) (Ut_cols.getD j.val []) bs n
      hlenL hlenU hbs_len hok k
    rw [makeBounds_getD] at hbd
    have hsum_eq : (∑ r : Fin n, if k.val ≤ r.val then L_ℝ i r * U_ℝ r j else 0) =
        ((∑ r : Fin n, if k.val ≤ r.val then
          getIntCP L_rows i.val r.val * getIntCP Ut_cols j.val r.val else 0 : ℤ) : ℝ) /
          (D : ℝ) := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · simp only [L_ℝ, U_ℝ, Matrix.of_apply, getIntCP, Int.cast_mul]; ring
      · simp
    have hD_nat : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hD.le
    have hdk_pos : 0 < diagU.getD k.val 0 :=
      checkDiagPosCP_spec diagU hDiag k.val (Nat.lt_of_lt_of_eq k.isLt hdlen.symm)
    have hle_real : |((∑ r : Fin n, if k.val ≤ r.val then
          getIntCP L_rows i.val r.val * getIntCP Ut_cols j.val r.val else 0 : ℤ) : ℝ)| ≤
        (D : ℝ) * (diagU.getD k.val 0 : ℝ) := by
      have hcast_int : ((D.natAbs * (diagU.getD k.val 0).natAbs : ℕ) : ℤ) =
          D * diagU.getD k.val 0 := by
        rw [Nat.cast_mul, hD_nat, Int.natAbs_of_nonneg hdk_pos.le]
      have hle_int : (∑ r : Fin n, if k.val ≤ r.val then
          getIntCP L_rows i.val r.val * getIntCP Ut_cols j.val r.val else 0 : ℤ).natAbs ≤
          D.natAbs * (diagU.getD k.val 0).natAbs := hbd
      have hle_z : |(∑ r : Fin n, if k.val ≤ r.val then
          getIntCP L_rows i.val r.val * getIntCP Ut_cols j.val r.val else 0 : ℤ)| ≤
          D * diagU.getD k.val 0 := by
        rw [← hcast_int, ← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hle_int
      exact_mod_cast hle_z
    rw [hsum_eq, Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have hUkk : ‖U_ℝ k k‖ = (diagU.getD k.val 0 : ℝ) := by
      rw [show U_ℝ k k = (getIntCP Ut_cols k.val k.val : ℝ) from rfl, Real.norm_eq_abs,
        (hU_col k.val k.isLt).2, abs_of_pos (Int.cast_pos.mpr hdk_pos)]
    rw [hUkk, mul_comm]
    exact hle_real
  have hmem : L_ℝ * U_ℝ ∈ Matrix.completePivotedSet n (Set.univ : Set ℝ) :=
    lu_mem_completePivotedSet hL_diag hL_upper hU_lower hU_diag h_suffix
  have h00_pos : 0 < diagU.getD 0 0 :=
    checkDiagPosCP_spec diagU hDiag 0 (Nat.lt_of_lt_of_eq hn hdlen.symm)
  have h00_real_pos : (0 : ℝ) < (diagU.getD 0 0 : ℝ) := Int.cast_pos.mpr h00_pos
  have hmax : Matrix.geMaxNorm (L_ℝ * U_ℝ) = (diagU.getD 0 0 : ℝ) := by
    rw [Matrix.geMaxNorm_eq_norm_zero_zero hn hmem]
    have h00_eq : (L_ℝ * U_ℝ) ⟨0, hn⟩ ⟨0, hn⟩ = (diagU.getD 0 0 : ℝ) := by
      have h := geIter_lu_eq hL_diag hL_upper hU_lower hU_diag 0 (Nat.zero_le n) ⟨0, hn⟩ ⟨0, hn⟩
        le_rfl le_rfl
      rw [Matrix.geIter_zero] at h
      rw [h, Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [Nat.zero_le, ↓reduceIte, hL_diag ⟨0, hn⟩, one_mul]
        simpa [U_ℝ] using congrArg (Int.cast : ℤ → ℝ) (hU_col 0 hn).2
      · intro r _ hr
        have hr0 : (⟨0, hn⟩ : Fin n) < r := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦
          hr (Fin.ext h0))
        simp [hL_upper ⟨0, hn⟩ r hr0]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [h00_eq, Real.norm_eq_abs, abs_of_pos h00_real_pos]
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_eq : Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last =
      (diagU.getD (n - 1) 0 : ℝ) := by
    have h1 := geIter_lu_eq hL_diag hL_upper hU_lower hU_diag (n - 1) (Nat.sub_le n 1)
      last last le_rfl le_rfl
    rw [h1, Finset.sum_eq_single last]
    · simp only [last, le_rfl, ↓reduceIte, hL_diag last, one_mul]
      simpa [U_ℝ] using congrArg (Int.cast : ℤ → ℝ) (hU_col (n - 1) last.isLt).2
    · intro r _ hr
      by_cases hkr : n - 1 ≤ r.val
      · have hr_lt : r.val < n := r.isLt
        exfalso; apply hr; ext; simp only [last]; omega
      · simp [hkr]
    · intro hk; exact (hk (Finset.mem_univ last)).elim
  have hdlast_pos : 0 < diagU.getD (n - 1) 0 :=
    checkDiagPosCP_spec diagU hDiag (n - 1) (Nat.lt_of_lt_of_eq last.isLt hdlen.symm)
  have hdlast_real_pos : (0 : ℝ) < (diagU.getD (n - 1) 0 : ℝ) := Int.cast_pos.mpr hdlast_pos
  have hlast_norm : ‖Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last‖ =
      (diagU.getD (n - 1) 0 : ℝ) := by
    rw [hlast_eq, Real.norm_eq_abs, abs_of_pos hdlast_real_pos]
  have hineq_int : num * diagU.getD 0 0 < diagU.getD (n - 1) 0 * den := by
    linarith [mul_comm den (diagU.getD (n - 1) 0)]
  have hineq_real : (num : ℝ) / (den : ℝ) <
      (diagU.getD (n - 1) 0 : ℝ) / (diagU.getD 0 0 : ℝ) := by
    rw [div_lt_div_iff₀ hden_pos h00_real_pos]
    exact_mod_cast hineq_int
  have hgf_le : (diagU.getD (n - 1) 0 : ℝ) / (diagU.getD 0 0 : ℝ) ≤
      Matrix.growthFactor (L_ℝ * U_ℝ) := by
    rw [← hlast_norm, ← hmax, Matrix.geMaxNorm_def]
    exact Matrix.le_growthFactor_of_entry (L_ℝ * U_ℝ) (n - 1) last last
  have hsup_le : Matrix.growthFactor (L_ℝ * U_ℝ) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) :=
    Matrix.le_growthFactorSup (bddAbove_growthFactor_completePivotedSet_cert n Set.univ) hmem
  exact lt_of_lt_of_le hineq_real (le_trans hgf_le hsup_le)

/-- Soundness of the combined complete-pivoting certificate checker `checkCPCert`. -/
theorem growthFactorSup_cp_gt_of_checkCPCert
    (n : ℕ) (D num den : ℤ) (diagU : List ℤ) (L_rows Ut_cols : List (List ℤ))
    (hcert : checkCPCert n D num den diagU L_rows Ut_cols = true) :
    (num : ℝ) / (den : ℝ) <
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  simp only [checkCPCert, Bool.and_eq_true] at hcert
  exact growthFactorSup_cp_gt_of_header_and_suffix n D num den diagU L_rows Ut_cols hcert.1 hcert.2

end CertificateChecker

/-! ### Section 3: Explicit 11 × 11 Complete-Pivoting Certificate and Cryer Refutation -/

section Witness11

private def cp11DiagU : List ℤ :=
  [400007, 800006, 800006, 800006, 999588, 1123913, 1131922, 1131922, 2209939, 2209939, 4419878]

private def cp11L : List (List ℤ) :=
  [
    [200000],
    [-200000, 200000],
    [200000, 0, 200000],
    [-192655, 196327, -139631, 200000],
    [185870, -192935, -62782, -127670, 200000],
    [-200000, 182730, -147230, 194062, -126387, 200000],
    [146505, -18440, 155933, 71742, -27279, -91264, 200000],
    [200000, -200000, 0, 49896, 131454, 1120, -63249, 200000],
    [-200000, 157447, 45468, -87464, -731, 39649, -200000, 200000, 200000],
    [200000, 0, 0, -49896, 188680, 51466, 329, 192091, 191254, 200000],
    [-200000, 0, -175296, -87464, 190452, -146756, 0, 190476, -9524, -200000, 200000]
  ]

private def cp11Ut : List (List ℤ) :=
  [
    [400007],
    [400000, 800006],
    [-400000, -231028, 800006],
    [-200417, -400835, 285872, 800006],
    [-400000, 0, 800000, 573214, 999588],
    [-400000, -428225, 555256, 22707, 547437, 1123913],
    [-400000, -160768, 305592, -414142, 448211, 1056935, 1131922],
    [115144, -120359, -351972, -416667, -999583, 138632, 655361, 1131922],
    [-400000, -800000, 0, 800000, 125864, -765794, 0, -1078019, 2209939],
    [-400000, 0, 0, -456375, -319587, -559131, -242016, 1050507, -2182427, 2209939],
    [-400000, -800000, 794250, 554509, -196707, 10916, -1020758, -1131920, 0, 2209939, 4419878]
  ]

private lemma cp11_cert_valid :
    checkCPCert 11 200000 22099 2000 cp11DiagU cp11L cp11Ut = true := by
  decide

/-- Unconditional lower bound `11.0495 < g[CP_11(ℝ)]`, proved under standard Lean axioms via an
explicit `11 × 11` integer LU certificate with growth ratio `4419878 / 400007`. -/
theorem cp_lowerbound_11 :
    (11.0495 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 11 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_checkCPCert 11 200000 22099 2000 cp11DiagU cp11L cp11Ut
    cp11_cert_valid
  norm_num at h ⊢
  exact h

/-- Unconditional lower bound `11.035 < g[CP_11(ℝ)]`, proved under standard Lean axioms as an
immediate corollary of `cp_lowerbound_11`. -/
theorem eleven_lt_growthFactorSup_completePivotedSet_eleven :
    (11.035 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 11 (Set.univ : Set ℝ)) :=
  lt_trans (by norm_num) cp_lowerbound_11

/-- Unconditional refutation of Cryer's complete-pivoting conjecture,
proved under standard Lean axioms from the explicit `11 × 11` witness satisfying
`11.035 < g[CP_11(ℝ)]`. -/
theorem not_cryerCompletePivotingConjecture :
    ¬ Matrix.CryerCompletePivotingConjecture := by
  intro hcryer
  have hle := hcryer 11 (by decide)
  have hlt := eleven_lt_growthFactorSup_completePivotedSet_eleven
  norm_num at hle
  linarith

end Witness11

end Papers.arxiv_2303_04892
