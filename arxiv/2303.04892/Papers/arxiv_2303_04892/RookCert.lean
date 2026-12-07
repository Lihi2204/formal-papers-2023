module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892 (v4),
   https://arxiv.org/abs/2303.04892, DOI: https://doi.org/10.1137/23m1571903. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Dimension-48 Rook-Pivoting Lower Bound Certificate

Unconditional standard-Lean-axioms proof of Proposition `\label{prop:rook_lowerbound}`
(`640.4861 < g[RP_48(ℝ)]`) from Alan Edelman and John Urschel, *Some New Results on the Maximum
Growth Factor in Gaussian Elimination* (`arXiv:2303.04892`, Section 6, `main.tex:1124–1126`).

## Mathematical Architecture

1. **Exact LU Gaussian elimination identity** (`geIter_lu_eq`): for any unit lower-triangular
   matrix `L` and upper-triangular matrix `U` over a field `K` with nonzero pivots `U k k`,
   the `k`-th iterate of unpivoted Gaussian elimination satisfies
   `geIter (L * U) k i j = ∑ r : Fin n, if k ≤ r.val then L i r * U r j else 0`
   for all `k ≤ n` and `k ≤ i.val, k ≤ j.val`.
2. **Rook-pivoted LU criterion** (`lu_mem_rookPivotedSet`): if additionally `‖L i j‖ ≤ 1` for
   `j < i` and `‖U k j‖ ≤ ‖U k k‖` for `k < j`, then `L * U ∈ Matrix.rookPivotedSet n Set.univ`.
3. **Kernel-verified integer LU certificate** (`prop_rook_lowerbound`): an explicit `48 × 48`
   integer unit-lower factor `L` scaled by `D = 256` and upper-triangular factor `U` with
   `U 47 47 = 20000` and `max_{i,j} |(L * U)_{i,j}| ≤ 6428`, verified in Lean's kernel via
   `decide` (standard Lean axioms only), yielding growth factor `5120000 / 6428 > 640.4861`.
-/

public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Exact LU Gaussian Elimination and Rook-Pivoting Criterion -/

section LUGaussianElimination

/-- Exact Gaussian elimination iterate formula for a unit-lower / upper-triangular product `L * U`
over a field: for `k ≤ n` and active indices `k ≤ i.val`, `k ≤ j.val`, `geIter (L * U) k i j`
equals the truncated inner product `∑ r : Fin n, if k ≤ r.val then L i r * U r j else 0`. -/
theorem geIter_lu_eq {n : ℕ} {K : Type*} [Field K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0) :
    ∀ k : ℕ, k ≤ n → ∀ i j : Fin n, k ≤ i.val → k ≤ j.val →
      Matrix.geIter (L * U) k i j =
        ∑ r : Fin n, if k ≤ r.val then L i r * U r j else 0
  | 0, _, i, j, _, _ => by
      rw [Matrix.geIter_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp
  | k + 1, hk1, i, j, hik, hjk => by
      have hk : k < n := Nat.lt_of_succ_le hk1
      have hk_le : k ≤ n := Nat.le_of_lt hk
      let kfin : Fin n := ⟨k, hk⟩
      have hik' : k < i.val := Nat.lt_of_succ_le hik
      have hjk' : k < j.val := Nat.lt_of_succ_le hjk
      have ih := geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k hk_le
      rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := hk) _ hik' hjk']
      have hij_eq : Matrix.geIter (L * U) k i j =
          L i kfin * U kfin j +
            ∑ r : Fin n, if k + 1 ≤ r.val then L i r * U r j else 0 := by
        rw [ih i j (Nat.le_of_lt hik') (Nat.le_of_lt hjk'),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kfin)]
        have hhead : (if k ≤ kfin.val then L i kfin * U kfin j else 0) = L i kfin * U kfin j := by
          simp [kfin]
        rw [hhead]
        congr 1
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kfin)]
        have hzero : (if k + 1 ≤ kfin.val then L i kfin * U kfin j else 0) = 0 := by
          simp [kfin]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_ne : r.val ≠ k := fun h ↦
          (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hkr : k ≤ r.val
        · have hkr1 : k + 1 ≤ r.val := Nat.lt_of_le_of_ne hkr (Ne.symm hr_ne)
          simp [hkr, hkr1]
        · have hkr1 : ¬ (k + 1 ≤ r.val) := fun h ↦ hkr (Nat.le_of_succ_le h)
          simp [hkr, hkr1]
      have hik_eq : Matrix.geIter (L * U) k i kfin = L i kfin * U kfin kfin := by
        rw [ih i kfin (Nat.le_of_lt hik') le_rfl, Finset.sum_eq_single kfin]
        · simp [kfin]
        · intro r _ hr
          by_cases hkr : k ≤ r.val
          · have hlt : kfin < r := Fin.lt_def.mpr
              (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
            simp [hkr, hU_lower r kfin hlt]
          · simp [hkr]
        · intro hkmem
          exact (hkmem (Finset.mem_univ kfin)).elim
      have hkj_eq : Matrix.geIter (L * U) k kfin j = U kfin j := by
        rw [ih kfin j le_rfl (Nat.le_of_lt hjk'), Finset.sum_eq_single kfin]
        · simp [kfin, hL_diag kfin]
        · intro r _ hr
          by_cases hkr : k ≤ r.val
          · have hlt : kfin < r := Fin.lt_def.mpr
              (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
            simp [hkr, hL_upper kfin r hlt]
          · simp [hkr]
        · intro hkmem
          exact (hkmem (Finset.mem_univ kfin)).elim
      have hkk_eq : Matrix.geIter (L * U) k kfin kfin = U kfin kfin := by
        rw [ih kfin kfin le_rfl le_rfl, Finset.sum_eq_single kfin]
        · simp [kfin, hL_diag kfin]
        · intro r _ hr
          by_cases hkr : k ≤ r.val
          · have hlt : kfin < r := Fin.lt_def.mpr
              (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
            simp [hkr, hL_upper kfin r hlt]
          · simp [hkr]
        · intro hkmem
          exact (hkmem (Finset.mem_univ kfin)).elim
      rw [hij_eq, hik_eq, hkj_eq, hkk_eq]
      have hdiv : (L i kfin * U kfin kfin) * U kfin j / U kfin kfin = L i kfin * U kfin j := by
        field_simp [hU_diag kfin]
      rw [hdiv, add_sub_cancel_left]

private lemma geIter_lu_pivot {n : ℕ} {K : Type*} [Field K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0)
    (k : Fin n) :
    Matrix.geIter (L * U) k.val k k = U k k := by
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

private lemma geIter_lu_col {n : ℕ} {K : Type*} [Field K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0)
    {k i : Fin n} (hik : k ≤ i) :
    Matrix.geIter (L * U) k.val i k = L i k * U k k := by
  rw [geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k.val k.isLt.le i k hik le_rfl,
    Finset.sum_eq_single k]
  · simp
  · intro r _ hr
    by_cases hkr : k.val ≤ r.val
    · have hlt : k < r := Fin.lt_def.mpr
        (Nat.lt_of_le_of_ne hkr (fun h ↦ hr (Fin.ext h.symm)))
      simp [hkr, hU_lower r k hlt]
    · simp [hkr]
  · intro hkmem
    exact (hkmem (Finset.mem_univ k)).elim

private lemma geIter_lu_row {n : ℕ} {K : Type*} [Field K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0)
    {k j : Fin n} (hkj : k ≤ j) :
    Matrix.geIter (L * U) k.val k j = U k j := by
  rw [geIter_lu_eq hL_diag hL_upper hU_lower hU_diag k.val k.isLt.le k j le_rfl hkj,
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

/-- A unit-lower / upper-triangular factorization `L * U` belongs to `Matrix.rookPivotedSet n
Set.univ` whenever `‖L i j‖ ≤ 1` for `j < i` and `0 < ‖U k k‖` with `‖U k j‖ ≤ ‖U k k‖` for
`k < j`. -/
theorem lu_mem_rookPivotedSet {n : ℕ} {K : Type*} [NormedField K]
    {L U : Matrix (Fin n) (Fin n) K}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_upper : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_bound : ∀ i j : Fin n, j < i → ‖L i j‖ ≤ 1)
    (hU_lower : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, U k k ≠ 0)
    (hU_bound : ∀ k j : Fin n, k < j → ‖U k j‖ ≤ ‖U k k‖) :
    L * U ∈ Matrix.rookPivotedSet n (Set.univ : Set K) := by
  have hpiv : Matrix.HasNonzeroPivots (L * U) := fun k ↦ by
    rw [geIter_lu_pivot hL_diag hL_upper hU_lower hU_diag k]
    exact hU_diag k
  refine ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpiv).ne_zero, fun _ _ ↦ Set.mem_univ _,
    fun k ↦ ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩⟩
  · rw [geIter_lu_col hL_diag hL_upper hU_lower hU_diag hik,
      geIter_lu_pivot hL_diag hL_upper hU_lower hU_diag k, norm_mul]
    rcases eq_or_lt_of_le hik with rfl | hki
    · simp [hL_diag k]
    · exact mul_le_of_le_one_left (norm_nonneg _) (hL_bound i k hki)
  · rw [geIter_lu_row hL_diag hL_upper hU_lower hU_diag hkj,
      geIter_lu_pivot hL_diag hL_upper hU_lower hU_diag k]
    rcases eq_or_lt_of_le hkj with rfl | hkj'
    · exact le_rfl
    · exact hU_bound k j hkj'

private lemma bddAbove_growthFactor_rookPivotedSet {K : Type*} [NormedField K]
    (n : ℕ) (S : Set K) : BddAbove (Matrix.growthFactor '' Matrix.rookPivotedSet n S) :=
  ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦
    hgf ▸ Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
      (Matrix.rookPivotedSet_subset_partialPivotedSet n S hA)⟩

end LUGaussianElimination

/-! ### Section 2: Kernel-Verified Integer LU Certificate Checker -/

section CertificateChecker

private def isPosInt : ℤ → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

private lemma isPosInt_iff (x : ℤ) : isPosInt x = true ↔ 0 < x := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => simp [isPosInt]
      | succ k => simp [isPosInt]
  | negSucc n => simp [isPosInt]

private lemma list_getD_eq_default {α : Type*} (l : List α) (i : ℕ) (a : α)
    (h : l.length ≤ i) : l.getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

private lemma abs_cast_le_of_natAbs_le {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    |(x : ℝ)| ≤ |(y : ℝ)| := by
  have h1 : ((x.natAbs : ℤ) : ℝ) ≤ ((y.natAbs : ℤ) : ℝ) := by exact_mod_cast h
  rwa [Int.natCast_natAbs, Int.natCast_natAbs, Int.cast_abs, Int.cast_abs] at h1

private lemma abs_cast_le_of_pos {x y : ℤ} (hy : 0 < y) (h : x.natAbs ≤ y.natAbs) :
    |(x : ℝ)| ≤ (y : ℝ) := by
  have hy' : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy
  simpa [abs_of_pos hy'] using abs_cast_le_of_natAbs_le h

private def getInt (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  (rows.getD i []).getD j 0

private def dotListAux (acc : ℤ) : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => dotListAux (acc + x * y) xs ys
  | _, _ => acc

private def dotList (xs ys : List ℤ) : ℤ :=
  dotListAux 0 xs ys

private lemma dotListAux_eq (acc : ℤ) (xs ys : List ℤ) :
    dotListAux acc xs ys = acc + dotListAux 0 xs ys := by
  induction xs generalizing acc ys with
  | nil => simp [dotListAux]
  | cons x xs ih =>
      cases ys with
      | nil => simp [dotListAux]
      | cons y ys =>
          rw [dotListAux, dotListAux, ih (acc + x * y) ys, ih (0 + x * y) ys]
          ring

private lemma dotList_eq_sum :
    ∀ (n : ℕ) (xs ys : List ℤ), xs.length ≤ n → ys.length ≤ n →
      dotList xs ys = ∑ r : Fin n, xs.getD r.val 0 * ys.getD r.val 0
  | 0, xs, ys, hxs, hys => by
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hxs)
      obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hys)
      simp [dotList, dotListAux]
  | n + 1, [], ys, _, _ => by
      simp [dotList, dotListAux]
  | n + 1, x :: xs, [], _, _ => by
      simp [dotList, dotListAux]
  | n + 1, x :: xs, y :: ys, hxs, hys => by
      have hxs' : xs.length ≤ n := Nat.succ_le_succ_iff.mp hxs
      have hys' : ys.length ≤ n := Nat.succ_le_succ_iff.mp hys
      rw [Fin.sum_univ_succ]
      have hdot : dotList (x :: xs) (y :: ys) = x * y + dotList xs ys := by
        rw [dotList, dotListAux, dotListAux_eq]
        simp [dotList]
      rw [hdot, dotList_eq_sum n xs ys hxs' hys']
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]

private def checkLRow (D : ℤ) : ℕ → List ℤ → Bool
  | 0, [x] => x == D
  | k + 1, x :: xs => x.natAbs.ble D.natAbs && checkLRow D k xs
  | _, _ => false

private def checkLRows (D : ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, row :: rows => checkLRow D i row && checkLRows D (i + 1) rows

private lemma checkLRow_spec (D : ℤ) :
    ∀ (k : ℕ) (row : List ℤ), checkLRow D k row = true →
      row.length = k + 1 ∧ row.getD k 0 = D ∧
        ∀ j : ℕ, j < k → (row.getD j 0).natAbs ≤ D.natAbs
  | 0, [x], h => by
      simp only [checkLRow, beq_iff_eq] at h
      exact ⟨rfl, by simp [h], fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | 0, [], h => by simp [checkLRow] at h
  | 0, _ :: _ :: _, h => by simp [checkLRow] at h
  | k + 1, [], h => by simp [checkLRow] at h
  | k + 1, x :: xs, h => by
      simp only [checkLRow, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨hx, hxs⟩ := h
      obtain ⟨hlen, hdiag, hbound⟩ := checkLRow_spec D k xs hxs
      refine ⟨by simp [hlen], by simpa using hdiag, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa using hx
      | succ j' => simpa using hbound j' (Nat.succ_lt_succ_iff.mp hj)

private lemma checkLRows_spec (D : ℤ) :
    ∀ (i : ℕ) (rows : List (List ℤ)), checkLRows D i rows = true →
      ∀ m : ℕ, m < rows.length → checkLRow D (i + m) (rows.getD m []) = true
  | _, [], _, m, hm => (Nat.not_lt_zero m hm).elim
  | i, row :: rows, h, 0, _ => by
      simp only [checkLRows, Bool.and_eq_true] at h
      simpa using h.1
  | i, row :: rows, h, m + 1, hm => by
      simp only [checkLRows, Bool.and_eq_true] at h
      have hm' : m < rows.length := Nat.succ_lt_succ_iff.mp (by simpa using hm)
      have ih := checkLRows_spec D (i + 1) rows h.2 m hm'
      rw [show i + (m + 1) = (i + 1) + m by omega]
      simpa using ih

private def checkDiagPos : List ℤ → Bool
  | [] => true
  | d :: ds => isPosInt d && checkDiagPos ds

private lemma checkDiagPos_spec :
    ∀ (ds : List ℤ), checkDiagPos ds = true → ∀ k : ℕ, k < ds.length → 0 < ds.getD k 0
  | [], _, k, hk => (Nat.not_lt_zero k hk).elim
  | d :: ds, h, 0, _ => by
      simp only [checkDiagPos, Bool.and_eq_true, isPosInt_iff] at h
      simpa using h.1
  | d :: ds, h, k + 1, hk => by
      simp only [checkDiagPos, Bool.and_eq_true] at h
      have hk' : k < ds.length := Nat.succ_lt_succ_iff.mp (by simpa using hk)
      simpa using checkDiagPos_spec ds h.2 k hk'

private def checkUCol : List ℤ → ℕ → List ℤ → Bool
  | d :: _, 0, [x] => x == d
  | d :: ds, k + 1, x :: xs => x.natAbs.ble d.natAbs && checkUCol ds k xs
  | _, _, _ => false

private def checkUCols (diagU : List ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | j, col :: cols => checkUCol diagU j col && checkUCols diagU (j + 1) cols

private lemma checkUCol_spec :
    ∀ (ds : List ℤ) (k : ℕ) (col : List ℤ), checkUCol ds k col = true →
      col.length = k + 1 ∧ col.getD k 0 = ds.getD k 0 ∧
        ∀ r : ℕ, r < k → (col.getD r 0).natAbs ≤ (ds.getD r 0).natAbs
  | [], _, _, h => by simp [checkUCol] at h
  | d :: _, 0, [x], h => by
      simp only [checkUCol, beq_iff_eq] at h
      exact ⟨rfl, by simp [h], fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩
  | _ :: _, 0, [], h => by simp [checkUCol] at h
  | _ :: _, 0, _ :: _ :: _, h => by simp [checkUCol] at h
  | _ :: _, k + 1, [], h => by simp [checkUCol] at h
  | d :: ds, k + 1, x :: xs, h => by
      simp only [checkUCol, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨hx, hxs⟩ := h
      obtain ⟨hlen, hdiag, hbound⟩ := checkUCol_spec ds k xs hxs
      refine ⟨by simp [hlen], by simpa using hdiag, fun r hr ↦ ?_⟩
      cases r with
      | zero => simpa using hx
      | succ r' => simpa using hbound r' (Nat.succ_lt_succ_iff.mp hr)

private lemma checkUCols_spec (diagU : List ℤ) :
    ∀ (j : ℕ) (cols : List (List ℤ)), checkUCols diagU j cols = true →
      ∀ m : ℕ, m < cols.length → checkUCol diagU (j + m) (cols.getD m []) = true
  | _, [], _, m, hm => (Nat.not_lt_zero m hm).elim
  | j, col :: cols, h, 0, _ => by
      simp only [checkUCols, Bool.and_eq_true] at h
      simpa using h.1
  | j, col :: cols, h, m + 1, hm => by
      simp only [checkUCols, Bool.and_eq_true] at h
      have hm' : m < cols.length := Nat.succ_lt_succ_iff.mp (by simpa using hm)
      have ih := checkUCols_spec diagU (j + 1) cols h.2 m hm'
      rw [show j + (m + 1) = (j + 1) + m by omega]
      simpa using ih

private def checkRowDots (M : ℕ) (row : List ℤ) : List (List ℤ) → Bool
  | [] => true
  | col :: cols => (dotList row col).natAbs.ble M && checkRowDots M row cols

private def checkAllDots (M : ℕ) : List (List ℤ) → List (List ℤ) → Bool
  | [], _ => true
  | row :: rows, cols => checkRowDots M row cols && checkAllDots M rows cols

private lemma checkRowDots_spec (M : ℕ) (row : List ℤ) :
    ∀ (cols : List (List ℤ)), checkRowDots M row cols = true →
      ∀ j : ℕ, j < cols.length → (dotList row (cols.getD j [])).natAbs ≤ M
  | [], _, j, hj => (Nat.not_lt_zero j hj).elim
  | col :: cols, h, 0, _ => by
      simp only [checkRowDots, Bool.and_eq_true, Nat.ble_eq] at h
      simpa using h.1
  | col :: cols, h, j + 1, hj => by
      simp only [checkRowDots, Bool.and_eq_true] at h
      have hj' : j < cols.length := Nat.succ_lt_succ_iff.mp (by simpa using hj)
      simpa using checkRowDots_spec M row cols h.2 j hj'

private lemma checkAllDots_spec (M : ℕ) :
    ∀ (rows cols : List (List ℤ)), checkAllDots M rows cols = true →
      ∀ i j : ℕ, i < rows.length → j < cols.length →
        (dotList (rows.getD i []) (cols.getD j [])).natAbs ≤ M
  | [], _, _, i, _, hi, _ => (Nat.not_lt_zero i hi).elim
  | row :: rows, cols, h, 0, j, _, hj => by
      simp only [checkAllDots, Bool.and_eq_true] at h
      simpa using checkRowDots_spec M row cols h.1 j hj
  | row :: rows, cols, h, i + 1, j, hi, hj => by
      simp only [checkAllDots, Bool.and_eq_true] at h
      have hi' : i < rows.length := Nat.succ_lt_succ_iff.mp (by simpa using hi)
      simpa using checkAllDots_spec M rows cols h.2 i j hi' hj

private def checkCert (n : ℕ) (D M num den : ℤ) (diagU : List ℤ)
    (L_rows Ut_cols : List (List ℤ)) : Bool :=
  Nat.ble 1 n && isPosInt D && isPosInt M && isPosInt den &&
  (L_rows.length == n) && (Ut_cols.length == n) && (diagU.length == n) &&
  checkLRows D 0 L_rows &&
  checkDiagPos diagU &&
  checkUCols diagU 0 Ut_cols &&
  checkAllDots M.natAbs L_rows Ut_cols &&
  isPosInt (den * (diagU.getD (n - 1) 0 * D) - num * M)

private lemma growthFactorSup_gt_of_checkCert
    (n : ℕ) (D M num den : ℤ) (diagU : List ℤ) (L_rows Ut_cols : List (List ℤ))
    (hcert : checkCert n D M num den diagU L_rows Ut_cols = true) :
    (num : ℝ) / (den : ℝ) <
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set ℝ)) := by
  simp only [checkCert, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, isPosInt_iff] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD⟩, hM⟩, hden⟩, hLlen⟩, hUlen⟩, hdlen⟩,
    hLRows⟩, hDiag⟩, hUCols⟩, hDots⟩, hineq⟩
  have hL_row : ∀ i : ℕ, i < n →
      (L_rows.getD i []).length = i + 1 ∧ getInt L_rows i i = D ∧
        ∀ j : ℕ, j < i → (getInt L_rows i j).natAbs ≤ D.natAbs := by
    intro i hi
    have hrow := checkLRows_spec D 0 L_rows hLRows i (hLlen ▸ hi)
    rw [zero_add] at hrow
    exact checkLRow_spec D i (L_rows.getD i []) hrow
  have hU_col : ∀ j : ℕ, j < n →
      (Ut_cols.getD j []).length = j + 1 ∧ getInt Ut_cols j j = diagU.getD j 0 ∧
        ∀ r : ℕ, r < j → (getInt Ut_cols j r).natAbs ≤ (diagU.getD r 0).natAbs := by
    intro j hj
    have hcol := checkUCols_spec diagU 0 Ut_cols hUCols j (hUlen ▸ hj)
    rw [zero_add] at hcol
    exact checkUCol_spec diagU j (Ut_cols.getD j []) hcol
  let L_ℝ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (getInt L_rows i.val j.val : ℝ) / (D : ℝ)
  let U_ℝ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (getInt Ut_cols j.val i.val : ℝ)
  have hD_pos : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hM_pos : (0 : ℝ) < M := Int.cast_pos.mpr hM
  have hden_pos : (0 : ℝ) < den := Int.cast_pos.mpr hden
  have hL_diag : ∀ i : Fin n, L_ℝ i i = 1 := fun i ↦ by
    simp only [L_ℝ, Matrix.of_apply, (hL_row i.val i.isLt).2.1]
    exact div_self hD_ne
  have hL_upper : ∀ i j : Fin n, i < j → L_ℝ i j = 0 := fun i j hij ↦ by
    have hlen : (L_rows.getD i.val []).length ≤ j.val := by
      rw [(hL_row i.val i.isLt).1]; exact hij
    have h0 : getInt L_rows i.val j.val = 0 := list_getD_eq_default _ _ _ hlen
    simp [L_ℝ, h0]
  have hL_bound : ∀ i j : Fin n, j < i → ‖L_ℝ i j‖ ≤ 1 := fun i j hji ↦ by
    have hle : |(getInt L_rows i.val j.val : ℝ)| ≤ (D : ℝ) :=
      abs_cast_le_of_pos hD ((hL_row i.val i.isLt).2.2 j.val hji)
    rw [show L_ℝ i j = (getInt L_rows i.val j.val : ℝ) / (D : ℝ) from rfl,
      Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    exact (div_le_one hD_pos).mpr hle
  have hU_lower : ∀ i j : Fin n, j < i → U_ℝ i j = 0 := fun i j hji ↦ by
    have hlen : (Ut_cols.getD j.val []).length ≤ i.val := by
      rw [(hU_col j.val j.isLt).1]; exact hji
    have h0 : getInt Ut_cols j.val i.val = 0 := list_getD_eq_default _ _ _ hlen
    simp [U_ℝ, h0]
  have hU_diag_pos : ∀ k : Fin n, 0 < getInt Ut_cols k.val k.val := fun k ↦ by
    rw [(hU_col k.val k.isLt).2.1]
    exact checkDiagPos_spec diagU hDiag k.val (Nat.lt_of_lt_of_eq k.isLt hdlen.symm)
  have hU_diag : ∀ k : Fin n, U_ℝ k k ≠ 0 := fun k ↦
    Int.cast_ne_zero.mpr (hU_diag_pos k).ne'
  have hU_bound : ∀ k j : Fin n, k < j → ‖U_ℝ k j‖ ≤ ‖U_ℝ k k‖ := fun k j hkj ↦ by
    have habs : (getInt Ut_cols j.val k.val).natAbs ≤ (diagU.getD k.val 0).natAbs :=
      (hU_col j.val j.isLt).2.2 k.val hkj
    rw [← (hU_col k.val k.isLt).2.1] at habs
    simpa [U_ℝ, Real.norm_eq_abs] using abs_cast_le_of_natAbs_le habs
  have hmem : L_ℝ * U_ℝ ∈ Matrix.rookPivotedSet n (Set.univ : Set ℝ) :=
    lu_mem_rookPivotedSet hL_diag hL_upper hL_bound hU_lower hU_diag hU_bound
  have hmax : Matrix.geMaxNorm (L_ℝ * U_ℝ) ≤ (M : ℝ) / (D : ℝ) := by
    refine (Matrix.geMaxNorm_le_iff (by positivity)).mpr fun i j ↦ ?_
    have hmul : (L_ℝ * U_ℝ) i j =
        ((∑ r : Fin n, getInt L_rows i.val r.val * getInt Ut_cols j.val r.val : ℤ) : ℝ) /
          (D : ℝ) := by
      simp only [Matrix.mul_apply, L_ℝ, U_ℝ, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have hlenL : (L_rows.getD i.val []).length ≤ n := by
      rw [(hL_row i.val i.isLt).1]; exact i.isLt
    have hlenU : (Ut_cols.getD j.val []).length ≤ n := by
      rw [(hU_col j.val j.isLt).1]; exact j.isLt
    have hdot : (∑ r : Fin n, getInt L_rows i.val r.val * getInt Ut_cols j.val r.val) =
        dotList (L_rows.getD i.val []) (Ut_cols.getD j.val []) :=
      (dotList_eq_sum n _ _ hlenL hlenU).symm
    have hdot_le : (dotList (L_rows.getD i.val []) (Ut_cols.getD j.val [])).natAbs ≤ M.natAbs :=
      checkAllDots_spec M.natAbs L_rows Ut_cols hDots i.val j.val (hLlen ▸ i.isLt) (hUlen ▸ j.isLt)
    have hleM : |((dotList (L_rows.getD i.val []) (Ut_cols.getD j.val []) : ℤ) : ℝ)| ≤ (M : ℝ) :=
      abs_cast_le_of_pos hM hdot_le
    rw [hmul, hdot, Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    exact div_le_div_of_nonneg_right hleM hD_pos.le
  have hne : L_ℝ * U_ℝ ≠ 0 := fun h0 ↦ hmem.1 (by
    rw [h0]; exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun _ ↦ rfl)
  have hmax_pos : 0 < Matrix.geMaxNorm (L_ℝ * U_ℝ) :=
    (Matrix.geMaxNorm_pos_iff (L_ℝ * U_ℝ)).mpr hne
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_eq : Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last =
      (diagU.getD (n - 1) 0 : ℝ) := by
    have h1 := geIter_lu_pivot hL_diag hL_upper hU_lower hU_diag last
    simpa [last, U_ℝ, (hU_col (n - 1) last.isLt).2.1] using h1
  have hdiag_last_pos : 0 < diagU.getD (n - 1) 0 :=
    checkDiagPos_spec diagU hDiag (n - 1) (Nat.lt_of_lt_of_eq last.isLt hdlen.symm)
  have hdiag_last_real_pos : (0 : ℝ) < (diagU.getD (n - 1) 0 : ℝ) :=
    Int.cast_pos.mpr hdiag_last_pos
  have hlast_norm : ‖Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last‖ =
      (diagU.getD (n - 1) 0 : ℝ) := by
    rw [hlast_eq, Real.norm_eq_abs, abs_of_pos hdiag_last_real_pos]
  rw [mul_comm den] at hineq
  have hineq_int : num * M < diagU.getD (n - 1) 0 * D * den := by omega
  have hineq_real : (num : ℝ) / (den : ℝ) <
      ((diagU.getD (n - 1) 0 * D : ℤ) : ℝ) / (M : ℝ) := by
    rw [div_lt_div_iff₀ hden_pos hM_pos]
    exact_mod_cast hineq_int
  have hfrac_eq : ((diagU.getD (n - 1) 0 * D : ℤ) : ℝ) / (M : ℝ) =
      (diagU.getD (n - 1) 0 : ℝ) / ((M : ℝ) / (D : ℝ)) := by
    push_cast
    field_simp [hD_ne, hM_pos.ne']
  have hdiv_le : (diagU.getD (n - 1) 0 : ℝ) / ((M : ℝ) / (D : ℝ)) ≤
      ‖Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last‖ / Matrix.geMaxNorm (L_ℝ * U_ℝ) := by
    rw [hlast_norm]
    exact div_le_div_of_nonneg_left hdiag_last_real_pos.le hmax_pos hmax
  have hgf_le : ‖Matrix.geIter (L_ℝ * U_ℝ) (n - 1) last last‖ / Matrix.geMaxNorm (L_ℝ * U_ℝ) ≤
      Matrix.growthFactor (L_ℝ * U_ℝ) := by
    simpa [Matrix.geMaxNorm_def] using Matrix.le_growthFactor_of_entry (L_ℝ * U_ℝ) (n - 1) last last
  have hsup_le : Matrix.growthFactor (L_ℝ * U_ℝ) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set ℝ)) :=
    Matrix.le_growthFactorSup (bddAbove_growthFactor_rookPivotedSet n Set.univ) hmem
  exact lt_of_lt_of_le hineq_real (hfrac_eq ▸ le_trans hdiv_le (le_trans hgf_le hsup_le))

end CertificateChecker

/-! ### Section 3: Explicit 48 × 48 Integer LU Witness and Proposition `prop:rook_lowerbound` -/

section Witness48

private def rook48DiagU : List ℤ :=
  [20, 20, 20, 20, 20, 20, 21, 20, 20, 20, 21, 22, 21, 23, 22, 22, 24, 34, 37, 40, 27, 61,
   55, 50, 49, 58, 92, 89, 60, 95, 115, 179, 122, 277, 157, 296, 326, 364, 358, 934, 890,
   1293, 580, 1575, 2818, 3727, 4983, 20000]

private def rook48L_0 : List (List ℤ) :=
  [[256],
    [1, 256],
    [1, 0, 256],
    [-3, 0, 0, 256],
    [1, 6, 4, 0, 256],
    [0, 0, 2, -2, -2, 256],
    [-12, 21, 10, 23, 10, 0, 256],
    [0, 0, -1, 2, -1, -3, -1, 256],
    [-2, -2, 0, 4, 3, -4, 1, 4, 256],
    [3, 3, -1, -1, 4, 3, -3, 3, -3, 256],
    [-8, -1, -3, 6, -8, 14, 10, -8, 9, 7, 256],
    [-30, 27, 1, 57, -4, -32, 33, -9, -16, 21, 13, 256]]

private def rook48L_1 : List (List ℤ) :=
  [[-16, -5, -5, 17, 6, -10, -1, 8, -3, -9, -5, 7, 256],
    [-88, -23, -27, 52, 42, -32, 38, -20, -52, -79, 28, 58, 50, 256],
    [-4, 4, 19, 14, 25, -8, 7, -9, 22, 5, 21, 10, 8, 7, 256],
    [-30, 5, 29, 28, 3, -25, 19, -41, 10, 14, 26, 43, -20, -18, 50, 256],
    [59, 42, 10, -45, 22, -31, -42, 57, -91, 55, -35, -38, -46, -57, 79, 122, 256],
    [-43, -16, -166, 175, -38, -29, 54, 161, -78, 128, -60, -8, 213, -135, -151, -18, 46,
     256],
    [50, -13, 256, -135, -24, -20, -130, -227, 100, 0, 130, 32, -199, 96, 152, -16, 14, -179,
     256],
    [28, 91, -87, -169, -87, 144, -61, -61, 40, 119, -86, -54, -157, -216, -2, 256, 140, 47,
     4, 256],
    [96, -34, 114, -88, 29, -60, -119, -150, -44, -42, 25, -27, -116, 63, 110, -49, 9, -127,
     126, -58, 256],
    [-100, -70, 154, 197, 179, -44, 254, 101, -189, -184, -173, -190, 177, 256, 249, -251,
     156, -200, 5, -184, 84, 256],
    [-142, -191, -240, -80, -198, -10, -68, -38, 246, 256, 252, 161, -115, -175, -94, 256,
     54, 255, 13, 66, 31, -156, 256],
    [251, -196, 142, -136, -239, 256, -256, -177, 43, -2, 232, -95, -139, -37, -256, -33,
     -256, 92, -50, -10, -43, -169, 88, 256]]

private def rook48L_2 : List (List ℤ) :=
  [[-70, 228, 10, 99, 256, -230, 243, 169, 98, 206, -256, 163, -43, -77, 198, 256, 167, 13,
     -3, 130, -27, 43, -95, -181, 256],
    [-236, -256, 207, 209, -65, 11, 239, -30, 237, 4, 256, 147, 112, 239, 256, -256, -56,
     -182, 105, -144, 85, 80, 68, -100, 75, 256],
    [-24, 256, 12, -256, 207, 252, 256, -237, 159, -256, 256, -250, -157, 241, 152, -256,
     -210, -109, 135, -205, 252, 86, -68, -51, -116, 12, 256],
    [-220, 256, -238, 57, 235, 212, 248, -249, 234, 53, -242, 256, -226, 256, 95, 123, -255,
     -249, -240, 171, -237, 136, -241, -99, 195, -31, 25, 256],
    [-256, -256, 256, 223, -199, -194, 203, 90, 110, -196, -121, 247, 256, 155, 256, 39, 256,
     -81, 62, -124, -256, 90, 96, -155, 181, 185, -105, -41, 256],
    [188, 256, 256, 53, -256, -53, 106, -198, 256, -253, -247, 254, 256, -252, -256, -219,
     -46, -89, 123, -140, -134, 48, -215, -115, 23, 83, -8, -1, 223, 256],
    [-253, -151, -253, -256, -256, -254, 248, 165, 256, -228, 153, 256, -93, 256, -185, 134,
     244, 256, 190, 256, 256, -76, 254, -27, -155, 77, 9, -115, -106, -137, 256],
    [-256, -256, -256, 256, -171, 256, 194, 256, -251, -256, -244, -128, -256, -202, -253,
     -181, -32, 200, 256, 256, 76, 146, -256, -255, 59, 177, 28, -47, -43, 46, 4, 256],
    [-256, -251, -256, -256, 223, -256, -248, -256, -40, -130, -251, -256, -217, 256, 124,
     -209, 256, -256, -188, 256, -56, 182, 256, 33, -148, -242, -162, 25, -173, -238, 96,
     -43, 256],
    [-256, -256, 254, -256, 256, 256, -202, -256, -256, 256, -256, 235, 256, 256, -256, 226,
     -16, 86, -220, -107, 256, -61, -153, 131, 154, -107, -256, 250, 256, 1, -245, 48, -137,
     256],
    [256, -256, -196, 235, 246, -115, 253, 252, 253, -204, -256, 256, 144, 33, -2, -256, 189,
     11, -256, 227, 229, 94, 49, 55, 231, 167, 56, -68, -256, -149, 247, 17, 77, -86, 256],
    [244, 181, 256, 256, 256, 75, 256, 195, 256, 256, -256, -256, -256, 256, -256, 256, 177,
     -256, 53, -98, -256, 256, 256, 256, -242, -248, -210, 90, 82, 256, -133, -249, 66, 79,
     -240, 256]]

private def rook48L_3 : List (List ℤ) :=
  [[-256, 256, 254, -256, 8, 256, -255, 256, 256, -256, -253, -179, -256, -256, -255, -256,
     256, 256, -254, -256, 18, -251, 255, 166, 256, -256, -101, 242, -256, -256, -256, -86,
     -250, 79, -21, -99, 256],
    [-256, 256, 254, 256, -256, -256, -228, -255, 21, 256, 256, -256, -115, 256, -214, -256,
     188, 256, 250, 256, 217, 256, -256, 256, 256, -73, -256, 219, 256, -1, 182, 85, -256,
     107, 90, -107, 13, 256],
    [-256, -256, 256, -256, 88, -256, -255, 255, 252, 256, 37, -74, 254, -256, -256, -256,
     -256, -256, -256, 256, 256, 256, -98, 128, -256, 256, 256, 92, -256, 254, 91, -155,
     -148, -65, 256, 84, -79, -5, 256],
    [-256, -256, 256, 256, -256, 156, -230, -256, 255, 255, -256, 256, -256, -256, 256, -256,
     -256, 256, -256, -250, 256, 243, -256, -256, -256, -256, 255, -256, 256, -256, -134,
     -256, -254, 54, 235, 256, 11, 256, 128, 256],
    [255, -256, 256, -256, -256, 256, 256, 256, -256, 256, -256, 256, -255, 256, 256, -256,
     256, 256, 251, 256, -256, -256, -152, 256, -256, -256, 256, 256, -256, 256, -256, -230,
     256, -154, 256, -123, 253, -118, 256, -53, 256],
    [-256, 256, 256, -223, -256, -217, -256, 256, -256, -256, 255, 256, 22, 192, -256, 256,
     -256, -256, 256, -123, 256, 256, 256, 256, 174, -256, 256, 256, 256, -256, -256, 256,
     256, -256, 256, 256, 106, 52, -256, 67, -122, 256],
    [-253, 179, -232, 252, 256, 256, -256, 256, 256, -256, 256, 256, -256, -256, 256, -161,
     256, -256, 210, -256, 256, -224, -256, 256, -256, -256, -256, -197, 256, 247, 256, -256,
     256, -41, 251, -244, 95, 149, -70, -47, 146, -83, 256],
    [256, 256, 256, 250, -256, -256, -256, 256, -256, 256, -256, -256, -256, 256, 256, -256,
     256, 256, -256, -78, 256, -256, 256, -256, -256, 256, 256, 256, 256, 256, 256, 256, 256,
     256, -256, 256, 59, 256, -256, 62, 55, 63, 256, 256],
    [-256, 256, -221, 256, -256, 256, -256, 256, 256, 256, -256, -230, 256, 250, 256, 256,
     -256, -256, 256, -256, -243, -256, 256, -256, -256, -256, -256, -256, -256, 243, 256,
     256, -239, 256, 256, -144, -256, 256, 256, -256, 256, -25, -256, 256, 256],
    [256, -256, 256, 256, 256, 256, -254, -256, 85, -256, -256, 256, -256, -255, -256, 256,
     256, 256, -214, -256, 216, 256, -256, -256, -256, 256, -242, 256, -256, -256, -256,
     -256, -256, -256, -256, -256, -256, 256, -256, -256, 256, 256, -146, -139, 96, 256],
    [256, 256, -256, 254, -256, 256, -256, -249, 256, -256, -239, 256, 256, 23, 256, -256,
     256, -256, -256, 256, 256, -256, -97, 256, 243, -256, 256, -256, 256, -256, -256, 256,
     -256, -78, -256, 256, -256, 256, 256, -256, -55, 167, 256, -256, -256, 200, 256],
    [256, -256, 256, 256, 256, -253, -228, -256, -256, -256, 256, -256, -256, -256, -256,
     -256, 256, 256, -256, 256, -256, 256, 256, -256, 256, -256, 256, 256, -256, 256, 256,
     -256, -256, 256, -256, -256, -256, -256, -256, 256, 256, 256, 256, -256, 256, -256, 256,
     256]]

private def rook48L : List (List ℤ) := rook48L_0 ++ rook48L_1 ++ rook48L_2 ++ rook48L_3

private def rook48Ut_0 : List (List ℤ) :=
  [[20],
    [0, 20],
    [0, 0, 20],
    [0, 0, 0, 20],
    [0, 0, 0, 0, 20],
    [0, 0, 0, 0, 0, 20],
    [0, 0, 0, 0, 0, 0, 21],
    [0, 0, 0, 0, 0, 0, 0, 20],
    [0, 0, 0, 0, 0, 0, 0, 0, 20],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 20],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21],
    [1, 1, 0, -1, 1, -1, -1, 0, 1, 2, 1, 22]]

private def rook48Ut_1 : List (List ℤ) :=
  [[2, -1, 1, 2, 2, 2, 0, 0, 1, 0, 0, -2, 21],
    [5, -3, 1, 1, 2, 3, -8, 3, 4, -5, 2, 2, -1, 23],
    [-1, 1, 2, -4, 1, 1, -1, 0, 1, -2, -2, -4, -1, -3, 22],
    [5, -6, 3, -1, -6, -5, -3, 2, 5, -8, 1, -9, -3, 0, 6, 22],
    [-5, 2, 1, -1, -3, 8, 5, -3, -2, 5, 5, 3, 6, -4, -4, 2, 24],
    [1, 6, -2, 2, 15, -3, -9, 3, 11, -6, -3, 0, 7, 14, 6, 3, -15, 34],
    [7, -2, -10, -3, 20, -11, -14, -3, 8, -2, -16, 5, 4, 3, 2, -9, -9, 19, 37],
    [2, 4, 18, 4, 12, 7, -12, 9, 12, -20, 0, -4, 7, 7, 18, 12, -23, 19, 11, 40],
    [0, -2, 9, 4, -2, 3, 10, -2, 0, -1, -2, -11, 3, -4, 6, 12, 0, 0, -1, 11, 27],
    [17, 10, -20, -20, -5, 20, -17, 15, 2, 11, 10, 7, 12, 8, 11, -10, 14, 14, -5, -7, -10,
     61],
    [-5, 13, 7, 7, 17, 19, 9, -19, -10, 12, -18, 17, 10, -23, 5, -16, -8, 5, 30, 15, 18, 6,
     55],
    [-7, -5, 3, 20, 5, -20, 5, -11, 1, -17, -20, -11, -3, -13, 20, 13, -24, 19, 4, -3, 4, -7,
     9, 50]]

private def rook48Ut_2 : List (List ℤ) :=
  [[17, -20, -19, -19, -19, -2, -11, 20, 10, 20, 8, -6, -18, 15, -13, 0, 15, -23, -2, -31,
     0, 7, -28, -21, 49],
    [-20, 20, -2, 12, 19, 16, -21, -18, -9, -3, -21, 19, 0, -14, 21, -13, -17, 30, 21, 16,
     -20, 21, 49, 45, -8, 58],
    [-20, -20, -20, 18, 20, -19, -21, -14, 13, 6, -21, -20, -7, 15, -22, 22, 24, -2, 31, -40,
     -27, -22, -26, 30, 14, 25, 92],
    [11, -20, -20, 7, -19, -19, 21, -2, 19, -10, 4, -22, 19, -23, 22, 1, -16, -11, 3, -7, 27,
     -14, -10, -10, -11, -39, -19, 89],
    [20, -11, -14, -18, 18, 19, -13, 20, 20, -12, -1, -4, 15, -10, 22, -11, -23, 25, 13, 24,
     -9, 26, 25, -20, -9, -9, -18, 36, 60],
    [-12, 17, -20, -20, -20, 3, -19, -20, -15, -17, -19, 22, -21, 17, 22, 17, 2, 34, -29,
     -36, 12, 58, 17, 50, 38, 36, 2, -56, -35, 95],
    [-13, -20, 18, 15, 6, 20, 18, -18, 0, 15, -21, -21, 20, -23, -22, 22, 23, -31, 35, -22,
     -27, -39, -22, 23, -23, -11, 72, 55, 20, -92, 115],
    [2, -20, 20, -15, 20, -17, 21, -18, 20, -3, 21, 22, -20, -23, 14, 1, 24, 31, -37, -40,
     -27, 42, -28, 50, -42, -37, -8, -15, -29, 32, 8, 179],
    [-20, 20, 20, 18, -20, 15, -21, -20, 20, -6, 14, -22, 21, 23, -12, 20, 9, 34, -29, 8, 27,
     14, -20, -23, 43, -3, 2, -64, -58, 46, -45, -16, 122],
    [20, 9, -20, 20, -20, -8, -21, 18, 20, -20, 21, 22, 16, -23, 12, 18, 14, -11, 37, 2, -20,
     51, -51, 50, -31, 48, 38, 23, -60, -95, -61, -18, 74, 277],
    [20, 20, -20, 20, 20, -17, 17, -20, -20, -20, 21, -22, -21, 9, -21, -6, 24, -19, -19, 39,
     -8, -47, 54, -41, -35, 52, -15, 9, 60, 7, -100, -19, -68, 15, 157],
    [-13, -20, -20, -20, 20, 20, -13, -20, -20, -20, 21, -12, 21, -6, 22, -7, 24, 34, 37,
     -33, -11, -61, -41, -50, 49, -37, -81, 89, -60, 58, 115, -47, -69, -146, 12, 296]]

private def rook48Ut_3 : List (List ℤ) :=
  [[20, -20, 6, 20, 20, 18, -21, -19, 6, 20, -8, 22, 21, 22, -16, 22, -14, -27, -37, 40, 27,
     60, 55, -50, -49, -56, 26, -70, 39, 64, 47, 112, -122, -141, -93, -135, 326],
    [20, -20, -20, -20, 20, -20, 21, -15, -20, -20, 21, 22, 21, -22, -22, 22, -24, -34, 14,
     40, -27, 61, 49, 28, 49, 38, 88, -89, -60, 43, -112, -58, 62, 193, -44, -125, 167, 364],
    [20, 20, 20, 18, 18, 20, -21, 20, -20, -20, 21, 22, -21, -23, -22, 22, -24, 30, 1, -39,
     27, 61, 54, -50, 32, -4, -7, 89, 60, -65, 91, -2, 122, -16, -91, -68, -7, 0, 358],
    [20, 20, -20, -20, 20, 20, 21, 20, 20, -20, -21, 10, 21, 23, -20, 22, 24, -34, 16, -40,
     27, -61, 55, 50, 2, 54, -92, 89, -60, 60, -115, 179, 122, -256, -157, -296, -265, 364,
     357, 934],
    [-20, 20, -20, -20, 20, -20, -21, -20, 20, 20, 21, -22, 21, -19, -20, 22, -24, -34, -36,
     -35, 27, 44, -42, 50, 49, 58, -92, -89, 60, -95, 115, 179, -81, -195, -157, 296, 326,
     -212, 92, 135, 890],
    [20, -20, -20, 20, 20, 20, 21, -15, -9, 20, -21, -22, -20, 23, 22, 22, -22, 34, 13, -40,
     -27, -57, -55, -50, -49, 58, -92, -89, -52, 95, 115, -179, 122, 277, 40, -296, 326, 108,
     358, -59, -890, 1293],
    [20, 20, 20, -20, -20, -20, 21, -20, 19, 20, -21, -22, 21, 23, -22, 22, -24, 33, 28, -39,
     -27, 61, 55, -50, -49, 0, -92, 89, -60, -95, -114, 162, -122, -230, 157, 87, -219, -98,
     -104, 20, 269, -608, 580],
    [20, -19, -20, 20, 20, 20, 21, -20, 20, -20, 18, 22, -21, 9, -22, -22, 24, 34, 37, 40,
     27, 61, -55, 50, 49, -58, -92, -80, 60, -95, -115, -179, -122, -276, -157, -296, -294,
     -364, 358, 131, -337, 737, 498, 1575],
    [20, -20, 20, -20, -20, -20, 21, -20, -18, 20, -21, 22, 21, 23, 22, -22, 24, 34, -37, 40,
     27, -61, -55, 23, -49, 58, 92, 89, 60, -95, -115, 84, 122, -277, -157, 296, 326, 364,
     178, -645, -890, -1039, 580, -953, 2818],
    [20, 20, -19, 20, -20, -20, 20, 15, -20, 20, 21, -22, 21, 23, 22, -18, 13, -34, 37, 40,
     -27, -61, 55, 50, 49, -58, 92, 89, 60, 95, 115, 179, 122, 277, 52, -42, 326, -364, 358,
     934, -846, -558, 580, -778, 2818, 3727],
    [-20, -20, 20, -20, 20, -20, 21, 20, -20, 20, 21, -17, -21, 18, -22, 22, -24, 34, 37, 35,
     27, 61, -55, 50, -49, 58, -92, 89, 60, 95, -46, -179, 122, -277, 157, -296, 326, -364,
     -358, 934, -890, -1293, -580, 1575, 1163, 2892, 4983],
    [-20, 20, -20, -20, -20, 20, 21, 20, 20, 20, -21, 22, 21, 23, 22, 22, -24, -34, 37, -40,
     27, -61, -55, 50, -49, -58, -92, -89, 60, -95, -115, 179, 122, -277, 157, 296, 326, 364,
     358, -934, -890, -1293, -580, 1575, -2818, 3727, -4983, 20000]]

private def rook48Ut : List (List ℤ) := rook48Ut_0 ++ rook48Ut_1 ++ rook48Ut_2 ++ rook48Ut_3

private lemma rook48_cert_valid :
    checkCert 48 256 6428 6404861 10000 rook48DiagU rook48L rook48Ut = true := by
  decide

/-- Lower bound on the worst-case rook-pivoting growth factor in dimension 48:
`640.4861 < g[RP_48(ℝ)]` (Proposition `\label{prop:rook_lowerbound}`, `main.tex:1124–1126`),
proved unconditionally under standard Lean axioms via an exact `48 × 48` integer LU witness. -/
theorem prop_rook_lowerbound :
    (640.4861 : ℝ) < Matrix.growthFactorSup (Matrix.rookPivotedSet 48 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_gt_of_checkCert 48 256 6428 6404861 10000
    rook48DiagU rook48L rook48Ut rook48_cert_valid
  norm_num at h ⊢
  exact h

end Witness48

end Papers.arxiv_2303_04892
