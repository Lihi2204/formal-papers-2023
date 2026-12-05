module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lightweight Interpolation Index `ID`, Linear Scan, and Exponential Search

This module formalizes Section 3.2 (`main.tex:265-311`) and Section 7.3 (`main.tex:809-815`) of
Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`):

- `idBound`, `idBounds`, `idBucket`: uniform bucket boundaries and approximate bucket index.
- `buildIDTimed`: parallel construction of the `ID` array via `pfor` + `binarySearchTimed`,
  achieving `O((m + 1) log(|Rep| + 2))` work and `O(log(m + 1) + log(|Rep| + 2))` span.
- `linearScanFrom`: bidirectional linear scan from an approximate index (`main.tex:283-289`),
  with exactness and the bucket-count bound `linearScanFrom_steps_le_bucket`.
- `expScanTimed`: Bentley–Yao exponential galloping + binary search (`main.tex:310`), proving
  both `O(log(dist + 1))` (hence `≤ O(linearScanFrom)`) and `O(log |Rep|)` worst-case bounds.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Uniform Bucket Boundaries and `ID` Construction -/

/-- The `i`-th uniform bucket boundary `a + i * (b - a) / m` (`main.tex:279, 812`). -/
@[expose] noncomputable def idBound (a b : ℝ) (m i : ℕ) : ℝ :=
  a + (i : ℝ) * (b - a) / (m : ℝ)

/-- Monotonicity of `idBound` for `a < b` and `0 < m`. -/
theorem idBound_strictMono {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m) :
    StrictMono (idBound a b m) := by
  intro i j hij
  unfold idBound
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have h1 : (i : ℝ) * (b - a) < (j : ℝ) * (b - a) := mul_lt_mul_of_pos_right hij' hba
  have h2 : (i : ℝ) * (b - a) / (m : ℝ) < (j : ℝ) * (b - a) / (m : ℝ) :=
    div_lt_div_of_pos_right h1 hm'
  linarith

/-- Left endpoint: `idBound a b m 0 = a`. -/
theorem idBound_zero (a b : ℝ) (m : ℕ) : idBound a b m 0 = a := by
  simp [idBound]

/-- Right endpoint: `idBound a b m m = b` for `0 < m`. -/
theorem idBound_self {a b : ℝ} {m : ℕ} (hm : 0 < m) : idBound a b m m = b := by
  unfold idBound
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp [hm']
  ring

/-- The array `bounds` of length `m + 1` (`main.tex:812`). -/
noncomputable def idBounds (a b : ℝ) (m : ℕ) : List ℝ :=
  (List.range (m + 1)).map (idBound a b m)

/-- Bucket index `⌊(x - a) / (b - a) * m⌋` clamped to `[0, m]` (`main.tex:279`). -/
noncomputable def idBucket (a b : ℝ) (m : ℕ) (x : ℝ) : ℕ :=
  if 0 < m ∧ a < b then
    min m (Nat.floor ((x - a) / (b - a) * (m : ℝ)))
  else
    0

/-- For `x ∈ [a, b)` and `0 < m`, `r = idBucket a b m x` satisfies `r < m` and
`idBound a b m r ≤ x < idBound a b m (r + 1)`. -/
theorem idBucket_bounds {a b x : ℝ} {m : ℕ} (hm : 0 < m) (hab : a < b)
    (hax : a ≤ x) (hxb : x < b) :
    idBucket a b m x < m ∧
      idBound a b m (idBucket a b m x) ≤ x ∧
      x < idBound a b m (idBucket a b m x + 1) := by
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hval_nonneg : 0 ≤ (x - a) / (b - a) * (m : ℝ) := by positivity
  have hval_lt : (x - a) / (b - a) * (m : ℝ) < (m : ℝ) := by
    have h1 : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
    nlinarith
  have hfl_lt : Nat.floor ((x - a) / (b - a) * (m : ℝ)) < m :=
    (Nat.floor_lt hval_nonneg).mpr hval_lt
  have hrb : idBucket a b m x = Nat.floor ((x - a) / (b - a) * (m : ℝ)) := by
    simp [idBucket, hm, hab, Nat.min_eq_right (le_of_lt hfl_lt)]
  rw [hrb]
  refine ⟨hfl_lt, ?_, ?_⟩
  · have hle := Nat.floor_le hval_nonneg
    unfold idBound
    have h1 : (Nat.floor ((x - a) / (b - a) * (m : ℝ)) : ℝ) * (b - a) ≤ (x - a) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hba)
      have heq : (x - a) / (b - a) * (m : ℝ) * (b - a) = (x - a) * (m : ℝ) := by
        field_simp [ne_of_gt hba]
      linarith
    have h2 : (Nat.floor ((x - a) / (b - a) * (m : ℝ)) : ℝ) * (b - a) / (m : ℝ) ≤ x - a := by
      rw [div_le_iff₀ hm']; exact h1
    linarith
  · have hlt := Nat.lt_floor_add_one ((x - a) / (b - a) * (m : ℝ))
    unfold idBound
    have h1 : (x - a) * (m : ℝ) <
        ((Nat.floor ((x - a) / (b - a) * (m : ℝ)) + 1 : ℕ) : ℝ) * (b - a) := by
      push_cast
      have := mul_lt_mul_of_pos_right hlt hba
      have heq : (x - a) / (b - a) * (m : ℝ) * (b - a) = (x - a) * (m : ℝ) := by
        field_simp [ne_of_gt hba]
      linarith
    have h2 : x - a <
        ((Nat.floor ((x - a) / (b - a) * (m : ℝ)) + 1 : ℕ) : ℝ) * (b - a) / (m : ℝ) := by
      rw [lt_div_iff₀ hm']; exact h1
    linarith

/-- Parallel construction of the lightweight index `ID` (`main.tex:809-815`) via `pfor` +
`binarySearchTimed`, achieving `O((m + 1) log(|Rep| + 2))` work and
`O(log(m + 1) + log(|Rep| + 2))` span. -/
noncomputable def buildIDTimed (rep : List ℝ) (a b : ℝ) (m : ℕ) : Timed (List ℕ) :=
  Timed.pforMap (idBounds a b m) (binarySearchTimed rep)

/-- Functional correctness of `buildIDTimed`: `ID[i] = elemRank rep (idBound a b m i)`. -/
theorem buildIDTimed_val {rep : List ℝ} (hrep : rep.Pairwise (· < ·)) (a b : ℝ) (m : ℕ) :
    (buildIDTimed rep a b m).val = (idBounds a b m).map (elemRank rep) := by
  unfold buildIDTimed
  rw [Timed.pforMap_val]
  refine List.map_congr_left fun x _ ↦ ?_
  exact binarySearchTimed_val hrep x

private theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf hd List.mem_cons_self
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    nlinarith

/-- Work bound for `buildIDTimed`: `O((m + 1) * (log |rep| + 1))`. -/
theorem work_buildIDTimed_le (rep : List ℝ) (a b : ℝ) (m : ℕ) :
    (buildIDTimed rep a b m).dag.work ≤
      (m + 1) * (Nat.log 2 rep.length + 4) + 1 := by
  unfold buildIDTimed
  have h1 := Timed.work_pforMap_le (idBounds a b m) (binarySearchTimed rep)
  have hlen : (idBounds a b m).length = m + 1 := by simp [idBounds]
  have hsum := sum_map_le_mul (idBounds a b m)
    (fun x ↦ (binarySearchTimed rep x).dag.work) (Nat.log 2 rep.length + 2)
    (fun x _ ↦ (binarySearchTimed_complexity rep x).1)
  rw [hlen] at h1 hsum
  nlinarith

/-- Span bound for `buildIDTimed`: `O(log(m + 1) + log |rep|)`. -/
theorem span_buildIDTimed_le (rep : List ℝ) (a b : ℝ) (m : ℕ) :
    (buildIDTimed rep a b m).dag.span ≤
      2 * Nat.clog 2 (m + 1) + Nat.log 2 rep.length + 2 := by
  unfold buildIDTimed
  have h1 := Timed.span_pforMap_le (B := Nat.log 2 rep.length + 2) (by omega)
    (idBounds a b m) (binarySearchTimed rep)
    (fun x _ ↦ (binarySearchTimed_complexity rep x).2)
  have hlen : (idBounds a b m).length = m + 1 := by simp [idBounds]
  rw [hlen] at h1
  omega

/-! ### Bidirectional Linear Scan (`main.tex:283-289`) -/

/-- Linear scan rightward from index `i` while `rep[i] ≤ x` (`main.tex:286`). -/
def scanRight {K : Type*} [LinearOrder K] (rep : List K) (x : K) (i : ℕ) : ℕ × ℕ :=
  if h : i < rep.length then
    if rep[i] ≤ x then
      let res := scanRight rep x (i + 1)
      (res.1, res.2 + 1)
    else
      (i, 1)
  else
    (i, 1)
termination_by rep.length - i

/-- Linear scan leftward from index `i` while `i > 0` and `x < rep[i - 1]` (`main.tex:288`). -/
def scanLeft {K : Type*} [LinearOrder K] (rep : List K) (x : K) (i : ℕ) : ℕ × ℕ :=
  match i with
  | 0 => (0, 1)
  | j + 1 =>
    if h : j < rep.length then
      if x < rep[j] then
        let res := scanLeft rep x j
        (res.1, res.2 + 1)
      else
        (j + 1, 1)
    else
      (j + 1, 1)

/-- Bidirectional linear scan from an approximate index `start` (`main.tex:283-289`), returning
`(exactRank, stepCount)`. -/
def linearScanFrom {K : Type*} [LinearOrder K] (rep : List K) (start : ℕ) (x : K) : ℕ × ℕ :=
  let s := min start rep.length
  if h : s < rep.length then
    if rep[s] ≤ x then
      let res := scanRight rep x (s + 1)
      (res.1, res.2 + 1)
    else
      let res := scanLeft rep x s
      (res.1, res.2 + 1)
  else
    let res := scanLeft rep x s
    (res.1, res.2 + 1)

private theorem scanRight_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (x : K) {i : ℕ} (hi : i ≤ rep.length)
    (hleft : ∀ j (hj : j < i), rep[j]'(by omega) ≤ x) :
    (scanRight rep x i).1 = elemRank rep x ∧
      (scanRight rep x i).2 = elemRank rep x - i + 1 := by
  induction hd : rep.length - i using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    unfold scanRight
    split_ifs with hlt hle
    · have hleft' : ∀ j (hj : j < i + 1), rep[j]'(by omega) ≤ x := by
        intro j hj
        by_cases hji : j < i
        · exact hleft j hji
        · have heq : j = i := by omega
          subst heq; exact hle
      have hih := ih (rep.length - (i + 1)) (by omega) (by omega) hleft' rfl
      have hge : i + 1 ≤ elemRank rep x := by
        by_contra hlt'
        have hdrop : rep[i]'hlt ∈ rep.drop (elemRank rep x) := by
          have hk : i - elemRank rep x < (rep.drop (elemRank rep x)).length := by
            rw [List.length_drop]; omega
          have hg : (rep.drop (elemRank rep x))[i - elemRank rep x]'hk = rep[i]'hlt := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hg]; exact List.getElem_mem hk
        exact not_lt_of_ge hle ((elemRank_partition hrep x).2 _ hdrop)
      dsimp only
      exact ⟨hih.1, by omega⟩
    · have hgt_all : ∀ y ∈ rep.drop i, x < y := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : i + j < rep.length := by rw [List.length_drop] at hj; omega
        rw [List.getElem_drop]
        have hlt_x : x < rep[i]'hlt := lt_of_not_ge hle
        exact lt_of_lt_of_le hlt_x (getElem_le_getElem_of_pairwise_lt hrep hlt hj' (by omega))
      have hle_all : ∀ y ∈ rep.take i, y ≤ x := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : j < i := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact hleft j hj'
      have heq : elemRank rep x = i := elemRank_eq_of_split x hi hle_all hgt_all
      exact ⟨heq.symm, by omega⟩
    · have hieq : i = rep.length := by omega
      subst hieq
      have hle_all : ∀ y ∈ rep.take rep.length, y ≤ x := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : j < rep.length := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact hleft j hj'
      have hgt_all : ∀ y ∈ rep.drop rep.length, x < y := by simp
      have heq : elemRank rep x = rep.length := elemRank_eq_of_split x le_rfl hle_all hgt_all
      exact ⟨heq.symm, by omega⟩

private theorem scanLeft_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (x : K) {i : ℕ} (hi : i ≤ rep.length)
    (hright : ∀ j (hj : j < rep.length), i ≤ j → x < rep[j]'hj) :
    (scanLeft rep x i).1 = elemRank rep x ∧
      (scanLeft rep x i).2 = i - elemRank rep x + 1 := by
  induction i with
  | zero =>
    have hgt_all : ∀ y ∈ rep.drop 0, x < y := by
      intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      exact hright j (by simpa using hj) (Nat.zero_le _)
    have heq : elemRank rep x = 0 := elemRank_eq_of_split x (Nat.zero_le _) (by simp) hgt_all
    simp [scanLeft, heq]
  | succ j ih =>
    have hj : j < rep.length := by omega
    simp only [scanLeft, hj, ↓reduceDIte]
    split_ifs with hlt
    · have hright' : ∀ k (hk : k < rep.length), j ≤ k → x < rep[k]'hk := by
        intro k hk hjk
        by_cases heq : k = j
        · subst heq; exact hlt
        · exact hright k hk (by omega)
      have hih := ih (by omega) hright'
      have hle_er : elemRank rep x ≤ j := by
        by_contra hgt'
        have hmem_t : rep[j]'hj ∈ rep.take (elemRank rep x) := by
          have ht : j < (rep.take (elemRank rep x)).length := by
            rw [List.length_take]; omega
          have hg : (rep.take (elemRank rep x))[j]'ht = rep[j]'hj := List.getElem_take
          rw [← hg]; exact List.getElem_mem ht
        exact not_lt_of_ge ((elemRank_partition hrep x).1 _ hmem_t) hlt
      dsimp only
      exact ⟨hih.1, by omega⟩
    · have hle_all : ∀ y ∈ rep.take (j + 1), y ≤ x := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
        have hk' : k < j + 1 := by rw [List.length_take] at hk; omega
        rw [List.getElem_take]
        exact le_trans (getElem_le_getElem_of_pairwise_lt hrep (by omega) hj (by omega))
          (le_of_not_gt hlt)
      have hgt_all : ∀ y ∈ rep.drop (j + 1), x < y := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
        have hk' : j + 1 + k < rep.length := by rw [List.length_drop] at hk; omega
        rw [List.getElem_drop]
        exact hright _ hk' (by omega)
      have heq : elemRank rep x = j + 1 := elemRank_eq_of_split x hi hle_all hgt_all
      exact ⟨heq.symm, by omega⟩

/-- Exactness and distance step bound for `linearScanFrom` (`main.tex:283-289`). -/
theorem linearScanFrom_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (start : ℕ) (x : K) :
    (linearScanFrom rep start x).1 = elemRank rep x ∧
      (linearScanFrom rep start x).2 ≤
        (elemRank rep x - min start rep.length) +
          (min start rep.length - elemRank rep x) + 2 := by
  unfold linearScanFrom
  dsimp only
  set s := min start rep.length
  have hs_le : s ≤ rep.length := Nat.min_le_right _ _
  split_ifs with hlt hle
  · have hleft : ∀ j (hj : j < s + 1), rep[j]'(by omega) ≤ x := fun j hj ↦
      le_trans (getElem_le_getElem_of_pairwise_lt hrep (by omega) hlt (by omega)) hle
    have hsp := scanRight_spec hrep x (by omega) hleft
    exact ⟨hsp.1, by omega⟩
  · have hright : ∀ j (hj : j < rep.length), s ≤ j → x < rep[j]'hj := fun j hj hsj ↦
      lt_of_lt_of_le (lt_of_not_ge hle) (getElem_le_getElem_of_pairwise_lt hrep hlt hj hsj)
    have hsp := scanLeft_spec hrep x hs_le hright
    exact ⟨hsp.1, by omega⟩
  · have hseq : s = rep.length := by omega
    have hright : ∀ j (hj : j < rep.length), s ≤ j → x < rep[j]'hj := fun j hj hsj ↦ by omega
    have hsp := scanLeft_spec hrep x hs_le hright
    exact ⟨hsp.1, by omega⟩

private theorem list_split_three {α : Type*} (l : List α) {a b : ℕ} (hab : a ≤ b) :
    l = l.take a ++ (l.take b).drop a ++ l.drop b := by
  conv_lhs =>
    rw [← List.take_append_drop b l, ← List.take_append_drop a (l.take b),
      List.take_take, Nat.min_eq_left hab]

/-- Difference of `elemRank` on a sorted list counts elements in the half-open interval `(u, v]`. -/
theorem elemRank_sub_eq_filter_length {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) {u v : K} (huv : u ≤ v) :
    elemRank rep v - elemRank rep u =
      (rep.filter fun y ↦ decide (u < y ∧ y ≤ v)).length := by
  set a := elemRank rep u
  set b := elemRank rep v
  have hab : a ≤ b := elemRank_mono rep huv
  have hb_le : b ≤ rep.length := elemRank_le_length rep v
  rcases elemRank_partition hrep u with ⟨huL, huR⟩
  rcases elemRank_partition hrep v with ⟨hvL, hvR⟩
  have hsp : rep = rep.take a ++ (rep.take b).drop a ++ rep.drop b := list_split_three rep hab
  have hf1 : (rep.take a).filter (fun y ↦ decide (u < y ∧ y ≤ v)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    simp [not_lt_of_ge (huL y hy)]
  have hf3 : (rep.drop b).filter (fun y ↦ decide (u < y ∧ y ≤ v)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    simp [not_le_of_gt (hvR y hy)]
  have hf2 : ((rep.take b).drop a).filter (fun y ↦ decide (u < y ∧ y ≤ v)) =
      (rep.take b).drop a := by
    rw [List.filter_eq_self]
    intro y hy
    have hy_in_tb : y ∈ rep.take b := List.mem_of_mem_drop hy
    have hy_in_da : y ∈ rep.drop a := by
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      have hjb : a + j < b := by rw [List.length_drop, List.length_take] at hj; omega
      have hjd : j < (rep.drop a).length := by rw [List.length_drop]; omega
      have hget : ((rep.take b).drop a)[j]'hj = (rep.drop a)[j]'hjd := by
        rw [List.getElem_drop, List.getElem_take, List.getElem_drop]
      rw [hget]; exact List.getElem_mem hjd
    simp [huR y hy_in_da, hvL y hy_in_tb]
  conv_rhs => rw [hsp, List.filter_append, List.filter_append, hf1, hf2, hf3]
  simp only [List.nil_append, List.append_nil, List.length_drop, List.length_take]
  omega

/-- Bucket-count step bound for interpolation + linear scan: starting from `ID[r]` where
`r = idBucket a b m x`, the number of linear scan steps is at most `2` plus the number of `Rep`
keys lying in the half-open bucket `(idBound a b m r, idBound a b m (r + 1)]`. -/
theorem linearScanFrom_steps_le_bucket {rep : List ℝ} (hrep : rep.Pairwise (· < ·))
    {a b x : ℝ} {m : ℕ} (hm : 0 < m) (hab : a < b) (hax : a ≤ x) (hxb : x < b) :
    let r := idBucket a b m x
    let start := elemRank rep (idBound a b m r)
    (linearScanFrom rep start x).2 ≤
      (rep.filter fun y ↦ decide (idBound a b m r < y ∧ y ≤ idBound a b m (r + 1))).length +
        2 := by
  intro r start
  rcases idBucket_bounds hm hab hax hxb with ⟨_, hlo, hhi⟩
  have hsp := linearScanFrom_spec hrep start x
  have hstart_le : start ≤ rep.length := elemRank_le_length rep _
  have hmin : min start rep.length = start := Nat.min_eq_left hstart_le
  have hmono1 : start ≤ elemRank rep x := elemRank_mono rep hlo
  have hmono2 : elemRank rep x ≤ elemRank rep (idBound a b m (r + 1)) :=
    elemRank_mono rep (le_of_lt hhi)
  have hdiff : elemRank rep (idBound a b m (r + 1)) - start =
      (rep.filter fun y ↦
        decide (idBound a b m r < y ∧ y ≤ idBound a b m (r + 1))).length :=
    elemRank_sub_eq_filter_length hrep (le_trans hlo (le_of_lt hhi))
  rw [hmin] at hsp
  omega

/-! ### Exponential Galloping Search (`main.tex:310`) -/

/-- Exponential galloping search rightward from `s` (`main.tex:310`), returning a bracket
`(lo, hi)` with `lo ≤ elemRank rep x ≤ hi` and `hi - lo ≤ 2 * (elemRank rep x - s) + 2` in
`O(log(dist + 1))` steps. -/
def gallopRight {K : Type*} [LinearOrder K] (rep : List K) (x : K) (s step : ℕ) :
    Timed (ℕ × ℕ) :=
  if hstep : step = 0 then
    Timed.pure (s, min (s + 1) rep.length)
  else if h : s + step < rep.length then
    if rep[s + step] ≤ x then
      let res := gallopRight rep x s (2 * step)
      ⟨res.val, .seq .atomic res.dag⟩
    else
      Timed.pure (s + step / 2, s + step)
  else
    Timed.pure (s + step / 2, rep.length)
termination_by rep.length - min (s + step) rep.length
decreasing_by
  have : min (s + step) rep.length = s + step := Nat.min_eq_left (le_of_lt h)
  have : s + step < min (s + 2 * step) rep.length := by omega
  omega

/-- Exponential galloping search leftward from `s` (`main.tex:310`). -/
def gallopLeft {K : Type*} [LinearOrder K] (rep : List K) (x : K) (s step : ℕ) :
    Timed (ℕ × ℕ) :=
  if hstep : step = 0 then
    Timed.pure (s - 1, s)
  else if h : step < s then
    if hlt : s - step < rep.length then
      if x < rep[s - step] then
        let res := gallopLeft rep x s (2 * step)
        ⟨res.val, .seq .atomic res.dag⟩
      else
        Timed.pure (s - step, s - step / 2)
    else
      Timed.pure (0, s)
  else
    Timed.pure (0, s - step / 2)
termination_by s - min step s
decreasing_by
  have : min step s = step := Nat.min_eq_left (le_of_lt h)
  have : step < min (2 * step) s := by omega
  omega

/-- Exponential search (`main.tex:310`): gallop from approximate position `start` to bracket
`elemRank rep x`, then binary search the bracketed subarray. Achieves BOTH `O(log(dist + 1))`
(hence `≤ O(linearScanFrom)`) AND `O(log |rep|)` worst-case work/span! -/
def expScanTimed {K : Type*} [LinearOrder K] (rep : List K) (start : ℕ) (x : K) : Timed ℕ :=
  let s := min start rep.length
  if h : s < rep.length then
    if rep[s] ≤ x then
      (gallopRight rep x s 1).bind fun (lo, hi) ↦
        (binarySearchTimed ((rep.take hi).drop lo) x).mapSteps (fun r ↦ lo + r) 1
    else
      (gallopLeft rep x s 1).bind fun (lo, hi) ↦
        (binarySearchTimed ((rep.take hi).drop lo) x).mapSteps (fun r ↦ lo + r) 1
  else
    (gallopLeft rep x s 1).bind fun (lo, hi) ↦
      (binarySearchTimed ((rep.take hi).drop lo) x).mapSteps (fun r ↦ lo + r) 1

private theorem gallopRight_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (x : K) {s step : ℕ}
    (hstep : 1 ≤ step) (hprev_in : s + step / 2 < rep.length)
    (hprev : rep[s + step / 2]'hprev_in ≤ x) :
    let res := gallopRight rep x s step
    let lo := res.val.1
    let hi := res.val.2
    let er := elemRank rep x
    lo ≤ er ∧ er ≤ hi ∧ hi ≤ rep.length ∧
      hi - lo ≤ 2 * (er - s) + 2 ∧
      res.dag.work + Nat.log 2 step ≤ Nat.log 2 (er - s + 1) + 3 := by
  induction hd : rep.length - min (s + step) rep.length using Nat.strong_induction_on
      generalizing step with
  | ind d ih =>
    have hstep0 : step ≠ 0 := by omega
    have hprev_lt_er : s + step / 2 < elemRank rep x := by
      by_contra hge
      have hmem : rep[s + step / 2]'hprev_in ∈ rep.drop (elemRank rep x) := by
        have hk : s + step / 2 - elemRank rep x < (rep.drop (elemRank rep x)).length := by
          rw [List.length_drop]; omega
        have hg : (rep.drop (elemRank rep x))[s + step / 2 - elemRank rep x]'hk =
            rep[s + step / 2]'hprev_in := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hg]; exact List.getElem_mem hk
      exact not_lt_of_ge hprev ((elemRank_partition hrep x).2 _ hmem)
    unfold gallopRight
    simp only [hstep0, ↓reduceDIte]
    split_ifs with hlt hle
    · have hih := ih (rep.length - min (s + 2 * step) rep.length) (by omega)
        (step := 2 * step) (by omega) (by omega) (by simpa using hle) rfl
      have hlog : Nat.log 2 (2 * step) = Nat.log 2 step + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
      simp only [ForkJoin.work_atomic, ForkJoin.work_seq]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega⟩
    · have her_le : elemRank rep x ≤ s + step := by
        by_contra hgt'
        have hmem : rep[s + step]'hlt ∈ rep.take (elemRank rep x) := by
          have hk : s + step < (rep.take (elemRank rep x)).length := by
            rw [List.length_take]; omega
          have hg : (rep.take (elemRank rep x))[s + step]'hk = rep[s + step]'hlt :=
            List.getElem_take
          rw [← hg]; exact List.getElem_mem hk
        exact hle ((elemRank_partition hrep x).1 _ hmem)
      have hlog_le : Nat.log 2 step ≤ Nat.log 2 (elemRank rep x - s + 1) + 1 := by
        have h2 : step ≤ 2 * (elemRank rep x - s + 1) := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h3
        exact h3
      simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
      refine ⟨by omega, her_le, by omega, by omega, by omega⟩
    · have her_le : elemRank rep x ≤ rep.length := elemRank_le_length rep x
      have hlog_le : Nat.log 2 step ≤ Nat.log 2 (elemRank rep x - s + 1) + 1 := by
        have h2 : step ≤ 2 * (elemRank rep x - s + 1) := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h3
        exact h3
      simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
      refine ⟨by omega, her_le, le_rfl, by omega, by omega⟩

private theorem gallopLeft_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (x : K) {s step : ℕ}
    (hs : s ≤ rep.length) (hstep : 1 ≤ step) (hstep_le : step / 2 ≤ s)
    (hprev : ∀ j (hj : j < rep.length), s - step / 2 ≤ j → x < rep[j]'hj) :
    let res := gallopLeft rep x s step
    let lo := res.val.1
    let hi := res.val.2
    let er := elemRank rep x
    lo ≤ er ∧ er ≤ hi ∧ hi ≤ rep.length ∧
      hi - lo ≤ 2 * (s - er) + 2 ∧
      res.dag.work + Nat.log 2 step ≤ Nat.log 2 (s - er + 1) + 3 := by
  induction hd : s - min step s using Nat.strong_induction_on generalizing step with
  | ind d ih =>
    have hstep0 : step ≠ 0 := by omega
    have her_le_prev : elemRank rep x ≤ s - step / 2 := by
      by_contra hgt'
      have her_le_len : elemRank rep x ≤ rep.length := elemRank_le_length rep x
      have hj : s - step / 2 < rep.length := by omega
      have hmem : rep[s - step / 2]'hj ∈ rep.take (elemRank rep x) := by
        have hk : s - step / 2 < (rep.take (elemRank rep x)).length := by
          rw [List.length_take]; omega
        have hg : (rep.take (elemRank rep x))[s - step / 2]'hk = rep[s - step / 2]'hj :=
          List.getElem_take
        rw [← hg]; exact List.getElem_mem hk
      exact not_lt_of_ge ((elemRank_partition hrep x).1 _ hmem) (hprev _ hj le_rfl)
    unfold gallopLeft
    simp only [hstep0, ↓reduceDIte]
    split_ifs with hlt hlt_len hgt
    · have hprev' : ∀ j (hj : j < rep.length), s - (2 * step) / 2 ≤ j → x < rep[j]'hj := by
        intro j hj hge
        have hge' : s - step ≤ j := by omega
        exact lt_of_lt_of_le hgt (getElem_le_getElem_of_pairwise_lt hrep hlt_len hj hge')
      have hih := ih (s - min (2 * step) s) (by omega)
        (step := 2 * step) (by omega) (by omega) hprev' rfl
      have hlog : Nat.log 2 (2 * step) = Nat.log 2 step + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
      simp only [ForkJoin.work_atomic, ForkJoin.work_seq]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega⟩
    · have hlo_le : s - step ≤ elemRank rep x := by
        by_contra hlt'
        have hmem : rep[s - step]'hlt_len ∈ rep.drop (elemRank rep x) := by
          have hk : s - step - elemRank rep x < (rep.drop (elemRank rep x)).length := by
            rw [List.length_drop]; omega
          have hg : (rep.drop (elemRank rep x))[s - step - elemRank rep x]'hk =
              rep[s - step]'hlt_len := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hg]; exact List.getElem_mem hk
        exact hgt ((elemRank_partition hrep x).2 _ hmem)
      have hlog_le : Nat.log 2 step ≤ Nat.log 2 (s - elemRank rep x + 1) + 1 := by
        have h2 : step ≤ 2 * (s - elemRank rep x + 1) := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h3
        exact h3
      simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
      refine ⟨hlo_le, her_le_prev, by omega, by omega, by omega⟩
    · omega
    · have hlog_le : Nat.log 2 step ≤ Nat.log 2 (s - elemRank rep x + 1) + 1 := by
        have h2 : step ≤ 2 * (s - elemRank rep x + 1) := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h3
        exact h3
      simp only [Timed.pure_val, Timed.pure_dag, ForkJoin.work_atomic]
      refine ⟨Nat.zero_le _, her_le_prev, by omega, by omega, by omega⟩

private theorem elemRank_slice_add {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (x : K) {lo hi : ℕ}
    (hlo : lo ≤ elemRank rep x) (hhi : elemRank rep x ≤ hi) (hhi_len : hi ≤ rep.length) :
    lo + elemRank ((rep.take hi).drop lo) x = elemRank rep x := by
  have hsplit : rep = rep.take lo ++ (rep.take hi).drop lo ++ rep.drop hi :=
    list_split_three rep (le_trans hlo hhi)
  have her_app : elemRank rep x =
      elemRank (rep.take lo) x + elemRank ((rep.take hi).drop lo) x + elemRank (rep.drop hi) x := by
    conv_lhs => rw [hsplit]
    rw [elemRank_append, elemRank_append]
  have hleft : elemRank (rep.take lo) x = lo := by
    rw [elemRank_eq_length_of_forall_le]
    · rw [List.length_take]; omega
    · intro y hy
      have hy_sub : y ∈ rep.take (elemRank rep x) := by
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj' : j < lo := by rw [List.length_take] at hj; omega
        have ht : j < (rep.take (elemRank rep x)).length := by
          rw [List.length_take]; have := elemRank_le_length rep x; omega
        have h1 : (rep.take lo)[j]'hj = (rep.take (elemRank rep x))[j]'ht := by
          rw [List.getElem_take, List.getElem_take]
        rw [h1]; exact List.getElem_mem ht
      exact (elemRank_partition hrep x).1 y hy_sub
  have hright : elemRank (rep.drop hi) x = 0 := by
    apply elemRank_eq_zero_of_forall_gt
    intro y hy
    have hy_sub : y ∈ rep.drop (elemRank rep x) := by
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      have hd : hi - elemRank rep x + j < (rep.drop (elemRank rep x)).length := by
        rw [List.length_drop] at hj ⊢; omega
      have h1 : (rep.drop hi)[j]'hj =
          (rep.drop (elemRank rep x))[hi - elemRank rep x + j]'hd := by
        rw [List.getElem_drop, List.getElem_drop]; congr 1; omega
      rw [h1]; exact List.getElem_mem hd
    exact (elemRank_partition hrep x).2 y hy_sub
  omega

/-- Exactness and dual complexity bounds for `expScanTimed` (`main.tex:310`):
1. Returns `elemRank rep x` on any sorted array.
2. Work (and span) is `O(log(dist + 1))` where `dist = |elemRank rep x - min start |rep||`,
   hence BOTH `≤ 2 * linearScanFrom + 8` AND `≤ 2 * log₂(|rep| + 1) + 8`! -/
theorem expScanTimed_spec {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (start : ℕ) (x : K) :
    let dist := (elemRank rep x - min start rep.length) +
      (min start rep.length - elemRank rep x)
    (expScanTimed rep start x).val = elemRank rep x ∧
      (expScanTimed rep start x).dag.work ≤ 2 * Nat.log 2 (dist + 1) + 8 ∧
      (expScanTimed rep start x).dag.span ≤ 2 * Nat.log 2 (dist + 1) + 8 := by
  intro dist
  have hspan_le : (expScanTimed rep start x).dag.span ≤ (expScanTimed rep start x).dag.work :=
    ForkJoin.span_le_work _
  suffices h : (expScanTimed rep start x).val = elemRank rep x ∧
      (expScanTimed rep start x).dag.work ≤ 2 * Nat.log 2 (dist + 1) + 8 from
    ⟨h.1, h.2, le_trans hspan_le h.2⟩
  unfold expScanTimed
  dsimp only
  set s := min start rep.length
  have hs_le : s ≤ rep.length := Nat.min_le_right _ _
  split_ifs with hlt hle
  · have hgal := gallopRight_spec hrep x (s := s) (step := 1) le_rfl (by omega) (by simpa using hle)
    dsimp only at hgal
    set lo := (gallopRight rep x s 1).val.1
    set hi := (gallopRight rep x s 1).val.2
    have hslice_pw : ((rep.take hi).drop lo).Pairwise (· < ·) :=
      pairwise_lt_drop (pairwise_lt_take hrep hi) lo
    have hval : (binarySearchTimed ((rep.take hi).drop lo) x).val =
        elemRank ((rep.take hi).drop lo) x := binarySearchTimed_val hslice_pw x
    have hbs := (binarySearchTimed_complexity ((rep.take hi).drop lo) x).1
    have hsl_len : ((rep.take hi).drop lo).length ≤ 2 * (dist + 1) := by
      rw [List.length_drop, List.length_take]
      have h1 : hi - lo ≤ 2 * (elemRank rep x - s) + 2 := hgal.2.2.2.1
      omega
    have hlog_sl : Nat.log 2 ((rep.take hi).drop lo).length ≤ Nat.log 2 (dist + 1) + 1 := by
      have h1 := Nat.log_mono_right (b := 2) hsl_len
      rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h1
      exact h1
    have hlog_g : Nat.log 2 (elemRank rep x - s + 1) ≤ Nat.log 2 (dist + 1) :=
      Nat.log_mono_right (by omega)
    simp only [Timed.bind_val, Timed.bind_dag, Timed.mapSteps_val, Timed.mapSteps_dag,
      ForkJoin.work_seq, ForkJoin.work_steps]
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact elemRank_slice_add hrep x hgal.1 hgal.2.1 hgal.2.2.1
    · change (gallopRight rep x s 1).dag.work +
          ((binarySearchTimed ((rep.take hi).drop lo) x).dag.work + max 1 1) ≤ _
      have := hgal.2.2.2.2; simp at this; omega
  · have hprev : ∀ j (hj : j < rep.length), s - 1 / 2 ≤ j → x < rep[j]'hj := fun j hj hge ↦
      lt_of_lt_of_le (lt_of_not_ge hle) (getElem_le_getElem_of_pairwise_lt hrep hlt hj (by omega))
    have hgal := gallopLeft_spec hrep x hs_le (step := 1) le_rfl (by omega) hprev
    dsimp only at hgal
    set lo := (gallopLeft rep x s 1).val.1
    set hi := (gallopLeft rep x s 1).val.2
    have hslice_pw : ((rep.take hi).drop lo).Pairwise (· < ·) :=
      pairwise_lt_drop (pairwise_lt_take hrep hi) lo
    have hval : (binarySearchTimed ((rep.take hi).drop lo) x).val =
        elemRank ((rep.take hi).drop lo) x := binarySearchTimed_val hslice_pw x
    have hbs := (binarySearchTimed_complexity ((rep.take hi).drop lo) x).1
    have hsl_len : ((rep.take hi).drop lo).length ≤ 2 * (dist + 1) := by
      rw [List.length_drop, List.length_take]
      have h1 : hi - lo ≤ 2 * (s - elemRank rep x) + 2 := hgal.2.2.2.1
      omega
    have hlog_sl : Nat.log 2 ((rep.take hi).drop lo).length ≤ Nat.log 2 (dist + 1) + 1 := by
      have h1 := Nat.log_mono_right (b := 2) hsl_len
      rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h1
      exact h1
    have hlog_g : Nat.log 2 (s - elemRank rep x + 1) ≤ Nat.log 2 (dist + 1) :=
      Nat.log_mono_right (by omega)
    simp only [Timed.bind_val, Timed.bind_dag, Timed.mapSteps_val, Timed.mapSteps_dag,
      ForkJoin.work_seq, ForkJoin.work_steps]
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact elemRank_slice_add hrep x hgal.1 hgal.2.1 hgal.2.2.1
    · change (gallopLeft rep x s 1).dag.work +
          ((binarySearchTimed ((rep.take hi).drop lo) x).dag.work + max 1 1) ≤ _
      have := hgal.2.2.2.2; simp at this; omega
  · have hseq : s = rep.length := by omega
    have hprev : ∀ j (hj : j < rep.length), s - 1 / 2 ≤ j → x < rep[j]'hj := fun j hj hge ↦ by
      omega
    have hgal := gallopLeft_spec hrep x hs_le (step := 1) le_rfl (by omega) hprev
    dsimp only at hgal
    set lo := (gallopLeft rep x s 1).val.1
    set hi := (gallopLeft rep x s 1).val.2
    have hslice_pw : ((rep.take hi).drop lo).Pairwise (· < ·) :=
      pairwise_lt_drop (pairwise_lt_take hrep hi) lo
    have hval : (binarySearchTimed ((rep.take hi).drop lo) x).val =
        elemRank ((rep.take hi).drop lo) x := binarySearchTimed_val hslice_pw x
    have hbs := (binarySearchTimed_complexity ((rep.take hi).drop lo) x).1
    have hsl_len : ((rep.take hi).drop lo).length ≤ 2 * (dist + 1) := by
      rw [List.length_drop, List.length_take]
      have h1 : hi - lo ≤ 2 * (s - elemRank rep x) + 2 := hgal.2.2.2.1
      omega
    have hlog_sl : Nat.log 2 ((rep.take hi).drop lo).length ≤ Nat.log 2 (dist + 1) + 1 := by
      have h1 := Nat.log_mono_right (b := 2) hsl_len
      rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h1
      exact h1
    have hlog_g : Nat.log 2 (s - elemRank rep x + 1) ≤ Nat.log 2 (dist + 1) :=
      Nat.log_mono_right (by omega)
    simp only [Timed.bind_val, Timed.bind_dag, Timed.mapSteps_val, Timed.mapSteps_dag,
      ForkJoin.work_seq, ForkJoin.work_steps]
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact elemRank_slice_add hrep x hgal.1 hgal.2.1 hgal.2.2.1
    · change (gallopLeft rep x s 1).dag.work +
          ((binarySearchTimed ((rep.take hi).drop lo) x).dag.work + max 1 1) ≤ _
      have := hgal.2.2.2.2; simp at this; omega

/-- Worst-case `O(log(|rep| + 1))` work and span bound for `expScanTimed`, independent of
`start`. -/
theorem expScanTimed_complexity_worst {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (start : ℕ) (x : K) :
    (expScanTimed rep start x).dag.work ≤ 2 * Nat.log 2 (rep.length + 1) + 8 ∧
      (expScanTimed rep start x).dag.span ≤ 2 * Nat.log 2 (rep.length + 1) + 8 := by
  have hsp := expScanTimed_spec hrep start x
  have her : elemRank rep x ≤ rep.length := elemRank_le_length rep x
  have hs : min start rep.length ≤ rep.length := Nat.min_le_right _ _
  have hdist :
      (elemRank rep x - min start rep.length) + (min start rep.length - elemRank rep x) ≤
        rep.length := by omega
  have hlog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hdist 1)
  exact ⟨by omega, by omega⟩

/-- Linear-scan comparison bound: `expScanTimed` takes at most `2 * linearScanFrom + 8` work. -/
theorem expScanTimed_work_le_linearScan {K : Type*} [LinearOrder K] {rep : List K}
    (hrep : rep.Pairwise (· < ·)) (start : ℕ) (x : K) :
    (expScanTimed rep start x).dag.work ≤ 2 * (linearScanFrom rep start x).2 + 8 := by
  have hsp := expScanTimed_spec hrep start x
  have hlog : ∀ d : ℕ, Nat.log 2 (d + 1) ≤ d := by
    intro d
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by
      have := Nat.lt_two_pow_self (n := d + 1); omega))
  have hlin_ge :
      (elemRank rep x - min start rep.length) + (min start rep.length - elemRank rep x) ≤
        (linearScanFrom rep start x).2 := by
    unfold linearScanFrom
    dsimp only
    set s := min start rep.length
    have hs_le : s ≤ rep.length := Nat.min_le_right _ _
    split_ifs with hlt hle
    · have hleft : ∀ j (hj : j < s + 1), rep[j]'(by omega) ≤ x := fun j hj ↦
        le_trans (getElem_le_getElem_of_pairwise_lt hrep (by omega) hlt (by omega)) hle
      have hsr := scanRight_spec hrep x (by omega) hleft
      have hge : s < elemRank rep x := by
        by_contra hle'
        have hmem : rep[s]'hlt ∈ rep.drop (elemRank rep x) := by
          have hk : s - elemRank rep x < (rep.drop (elemRank rep x)).length := by
            rw [List.length_drop]; omega
          have hg : (rep.drop (elemRank rep x))[s - elemRank rep x]'hk = rep[s]'hlt := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hg]; exact List.getElem_mem hk
        exact not_lt_of_ge hle ((elemRank_partition hrep x).2 _ hmem)
      omega
    · have hright : ∀ j (hj : j < rep.length), s ≤ j → x < rep[j]'hj := fun j hj hsj ↦
        lt_of_lt_of_le (lt_of_not_ge hle) (getElem_le_getElem_of_pairwise_lt hrep hlt hj hsj)
      have hsl := scanLeft_spec hrep x hs_le hright
      have hle' : elemRank rep x ≤ s := by
        by_contra hgt'
        have hmem : rep[s]'hlt ∈ rep.take (elemRank rep x) := by
          have hk : s < (rep.take (elemRank rep x)).length := by
            rw [List.length_take]; omega
          have hg : (rep.take (elemRank rep x))[s]'hk = rep[s]'hlt := List.getElem_take
          rw [← hg]; exact List.getElem_mem hk
        exact hle ((elemRank_partition hrep x).1 _ hmem)
      omega
    · have hseq : s = rep.length := by omega
      have hright : ∀ j (hj : j < rep.length), s ≤ j → x < rep[j]'hj := fun j hj hsj ↦ by omega
      have hsl := scanLeft_spec hrep x hs_le hright
      have hle' : elemRank rep x ≤ s := hseq ▸ elemRank_le_length rep x
      omega
  have := hlog ((elemRank rep x - min start rep.length) + (min start rep.length - elemRank rep x))
  omega

end

end Papers.arxiv_2306_13785
