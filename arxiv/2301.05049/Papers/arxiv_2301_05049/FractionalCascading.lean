module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fractional Cascading Catalog Primitives

This module implements verified fractional-cascading slope catalogs (`FCCatalog`) in
`Cslib.Algorithms.Lean.TimeM ℕ`: linear-time odd-index sampling and 3-way merge with bridge
indices, `O(log |M|)` root binary search (`fcBinarySearch`), and `O(1)` (`≤ 2`-comparison)
parent-to-child pointer transfer (`fcTransfer`).

## Main definitions

* `FCEntry`, `FCCatalog`, `IsDecSplit`, `IsAntitoneArray`, `ValidFCCatalog`.
* `buildFCCatalog`, `fcBinarySearch`, `fcTransfer`.

## Main results

* `buildFCCatalog_spec`: linear-time construction, exact catalog size `|A| + |ML|/2 + |MR|/2`,
  and exact bridge invariants.
* `fcBinarySearch_spec`, `fcTransfer_spec`: `O(log |M|)` search and `O(1)` transfer exactness.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

/-! ### Part 2: Fractional Cascading Catalog Primitives -/

/-- A tagged entry in a fractional-cascading catalog sorted in non-increasing order of `val`:
`ownIdx` is the split position in the node's own catalog `A(u)`, and `leftIdx`/`rightIdx` are the
upper-bound split positions in the left and right child catalogs `M(l)` and `M(r)`. -/
@[ext]
structure FCEntry where
  /-- Slope value at this catalog entry. -/
  val : ℝ
  /-- Index in the node's own catalog `A(u)` of the first own element at or after this entry. -/
  ownIdx : ℕ
  /-- Index in left child `M(l)` of the first promoted element from `l` at or after this entry. -/
  leftIdx : ℕ
  /-- Index in right child `M(r)` of the first promoted element from `r` at or after this entry. -/
  rightIdx : ℕ

/-- An augmented fractional-cascading catalog sorted in non-increasing order, together with end
sentinels `(ownEnd, leftEnd, rightEnd)` for queries falling after the last entry (`pos = size`). -/
@[ext]
structure FCCatalog where
  /-- Entries sorted in non-increasing order of `val`. -/
  entries : Array FCEntry
  /-- Size of the node's own catalog `A(u)`. -/
  ownEnd : ℕ
  /-- Size of the left child's catalog `M(l)`. -/
  leftEnd : ℕ
  /-- Size of the right child's catalog `M(r)`. -/
  rightEnd : ℕ

/-- Extract the own-catalog index at position `pos` (clamping `pos ≥ entries.size` to `ownEnd`). -/
def FCCatalog.getOwn (C : FCCatalog) (pos : ℕ) : ℕ :=
  if h : pos < C.entries.size then C.entries[pos].ownIdx else C.ownEnd

/-- Extract the left-child bridge upper bound at position `pos`. -/
def FCCatalog.getLeft (C : FCCatalog) (pos : ℕ) : ℕ :=
  if h : pos < C.entries.size then C.entries[pos].leftIdx else C.leftEnd

/-- Extract the right-child bridge upper bound at position `pos`. -/
def FCCatalog.getRight (C : FCCatalog) (pos : ℕ) : ℕ :=
  if h : pos < C.entries.size then C.entries[pos].rightIdx else C.rightEnd

/-- Predicate that `pos ≤ vals.size` is the exact decreasing-order split index of `a` in `vals`:
all entries before `pos` are `≥ a`, and all entries at or after `pos` are `< a`. -/
@[expose]
def IsDecSplit (vals : Array ℝ) (a : ℝ) (pos : ℕ) : Prop :=
  pos ≤ vals.size ∧
    (∀ (i : ℕ) (hi : i < vals.size), i < pos → a ≤ vals[i]) ∧
    (∀ (i : ℕ) (hi : i < vals.size), pos ≤ i → vals[i] < a)

/-- Helper extracting the slope values of an `FCCatalog`. -/
def FCCatalog.vals (C : FCCatalog) : Array ℝ :=
  C.entries.map FCEntry.val

@[simp]
theorem FCCatalog.vals_size (C : FCCatalog) : C.vals.size = C.entries.size := by
  rw [show C.vals = C.entries.map FCEntry.val from rfl]
  simp

@[simp]
theorem FCCatalog.vals_getElem (C : FCCatalog) (i : ℕ) (hi : i < C.vals.size) :
    C.vals[i] = (C.entries[i]'(by simpa using hi)).val := by
  have hi' : i < (C.entries.map FCEntry.val).size := by simpa [FCCatalog.vals] using hi
  exact Array.getElem_map (f := FCEntry.val) hi'

/-- Predicate that an array of reals is sorted in non-increasing order. -/
@[expose]
def IsAntitoneArray (vals : Array ℝ) : Prop :=
  ∀ (i j : ℕ) (hi : i < vals.size) (hj : j < vals.size), i ≤ j → vals[j] ≤ vals[i]

/-- Validity invariant of a fractional-cascading catalog `C` built from own catalog `A` and child
catalogs `ML`, `MR` (taking every 2nd entry `1, 3, 5, ...` from `ML` and `MR`). -/
@[expose]
def ValidFCCatalog (A ML MR : Array ℝ) (C : FCCatalog) : Prop :=
  IsAntitoneArray C.vals ∧
    C.ownEnd = A.size ∧
    C.leftEnd = ML.size ∧
    C.rightEnd = MR.size ∧
    C.entries.size = A.size + ML.size / 2 + MR.size / 2 ∧
    (∀ (a : ℝ) (pos : ℕ), IsDecSplit C.vals a pos →
      IsDecSplit A a (C.getOwn pos)) ∧
    (∀ (a : ℝ) (pos : ℕ), IsDecSplit C.vals a pos →
      ∃ j : ℕ, IsDecSplit ML a j ∧ j ≤ C.getLeft pos ∧ C.getLeft pos ≤ j + 2 ∧
        C.getLeft pos ≤ ML.size) ∧
    (∀ (a : ℝ) (pos : ℕ), IsDecSplit C.vals a pos →
      ∃ j : ℕ, IsDecSplit MR a j ∧ j ≤ C.getRight pos ∧ C.getRight pos ≤ j + 2 ∧
        C.getRight pos ≤ MR.size)

/-- Extract odd-indexed entries `(2*k + 1, vals[2*k + 1])` from a decreasing array `vals` in
linear time. -/
noncomputable def sampleOddAux (vals : Array ℝ) : ℕ → TimeM ℕ (List (ℝ × ℕ))
  | 0 => pure []
  | k + 1 =>
      sampleOddAux vals k >>= fun acc ↦
        TimeM.tick 1 >>= fun _ ↦
          if h : 2 * k + 1 < vals.size then
            pure ((vals[2 * k + 1], 2 * k + 1) :: acc)
          else
            pure acc

/-- Sampled odd-indexed entries of `vals` in increasing index order (non-increasing value order),
of exact length `vals.size / 2`. -/
noncomputable def sampleOdd (vals : Array ℝ) : TimeM ℕ (List (ℝ × ℕ)) :=
  sampleOddAux vals (vals.size / 2) >>= fun rev ↦
    TimeM.tick rev.length >>= fun _ ↦ pure rev.reverse

private theorem sampleOddAux_props (vals : Array ℝ) :
    ∀ k : ℕ, 2 * k ≤ vals.size →
      let res := sampleOddAux vals k
      res.time = k ∧
      res.ret.length = k ∧
      res.ret.reverse = (List.range k).map fun i ↦ (vals.getD (2 * i + 1) 0, 2 * i + 1)
  | 0, _ => by simp [sampleOddAux]
  | k + 1, hk => by
    obtain ⟨ht, hl, hrev⟩ := sampleOddAux_props vals k (by omega)
    have hlt : 2 * k + 1 < vals.size := by omega
    have hget : vals.getD (2 * k + 1) 0 = vals[2 * k + 1] := by simp [Array.getD, hlt]
    simp only [sampleOddAux, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
      TimeM.time_pure, TimeM.ret_pure, hlt, ↓reduceDIte, List.length_cons, List.reverse_cons,
      List.range_succ, List.map_append, List.map_singleton, hget]
    exact ⟨by omega, by omega, by rw [hrev]⟩

theorem sampleOdd_spec (vals : Array ℝ) :
    (sampleOdd vals).time ≤ vals.size ∧
      (sampleOdd vals).ret.length = vals.size / 2 ∧
      (sampleOdd vals).ret =
        (List.range (vals.size / 2)).map fun i ↦
          (vals.getD (2 * i + 1) 0, 2 * i + 1) := by
  obtain ⟨ht, hl, hrev⟩ := sampleOddAux_props vals (vals.size / 2) (by omega)
  simp only [sampleOdd, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
    TimeM.time_pure, TimeM.ret_pure, ht, hl, hrev]
  exact ⟨by omega, by simp, trivial⟩

/-- Merge three non-increasing lists `(own, leftSample, rightSample)` in linear time, stamping each
merged `FCEntry` with the current head index of all three streams! -/
noncomputable def mergeThreeStreams (ownEnd leftEnd rightEnd : ℕ) :
    List (ℝ × ℕ) → List (ℝ × ℕ) → List (ℝ × ℕ) → TimeM ℕ (List FCEntry)
  | [], [], [] => pure []
  | (v, i) :: xs, [], [] =>
      TimeM.tick 1 >>= fun _ ↦
        mergeThreeStreams ownEnd leftEnd rightEnd xs [] [] >>= fun rest ↦
          pure ({ val := v, ownIdx := i, leftIdx := leftEnd, rightIdx := rightEnd } :: rest)
  | [], (v, j) :: ys, [] =>
      TimeM.tick 1 >>= fun _ ↦
        mergeThreeStreams ownEnd leftEnd rightEnd [] ys [] >>= fun rest ↦
          pure ({ val := v, ownIdx := ownEnd, leftIdx := j, rightIdx := rightEnd } :: rest)
  | [], [], (v, k) :: zs =>
      TimeM.tick 1 >>= fun _ ↦
        mergeThreeStreams ownEnd leftEnd rightEnd [] [] zs >>= fun rest ↦
          pure ({ val := v, ownIdx := ownEnd, leftIdx := leftEnd, rightIdx := k } :: rest)
  | (v1, i) :: xs, (v2, j) :: ys, [] =>
      TimeM.tick 1 >>= fun _ ↦
        by
          classical
          exact if v2 ≤ v1 then
            mergeThreeStreams ownEnd leftEnd rightEnd xs ((v2, j) :: ys) [] >>= fun rest ↦
              pure ({ val := v1, ownIdx := i, leftIdx := j, rightIdx := rightEnd } :: rest)
          else
            mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs) ys [] >>= fun rest ↦
              pure ({ val := v2, ownIdx := i, leftIdx := j, rightIdx := rightEnd } :: rest)
  | (v1, i) :: xs, [], (v3, k) :: zs =>
      TimeM.tick 1 >>= fun _ ↦
        by
          classical
          exact if v3 ≤ v1 then
            mergeThreeStreams ownEnd leftEnd rightEnd xs [] ((v3, k) :: zs) >>= fun rest ↦
              pure ({ val := v1, ownIdx := i, leftIdx := leftEnd, rightIdx := k } :: rest)
          else
            mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs) [] zs >>= fun rest ↦
              pure ({ val := v3, ownIdx := i, leftIdx := leftEnd, rightIdx := k } :: rest)
  | [], (v2, j) :: ys, (v3, k) :: zs =>
      TimeM.tick 1 >>= fun _ ↦
        by
          classical
          exact if v3 ≤ v2 then
            mergeThreeStreams ownEnd leftEnd rightEnd [] ys ((v3, k) :: zs) >>= fun rest ↦
              pure ({ val := v2, ownIdx := ownEnd, leftIdx := j, rightIdx := k } :: rest)
          else
            mergeThreeStreams ownEnd leftEnd rightEnd [] ((v2, j) :: ys) zs >>= fun rest ↦
              pure ({ val := v3, ownIdx := ownEnd, leftIdx := j, rightIdx := k } :: rest)
  | (v1, i) :: xs, (v2, j) :: ys, (v3, k) :: zs =>
      TimeM.tick 1 >>= fun _ ↦
        by
          classical
          exact if v2 ≤ v1 ∧ v3 ≤ v1 then
            mergeThreeStreams ownEnd leftEnd rightEnd xs ((v2, j) :: ys) ((v3, k) :: zs) >>=
              fun rest ↦ pure ({ val := v1, ownIdx := i, leftIdx := j, rightIdx := k } :: rest)
          else if v3 ≤ v2 then
            mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs) ys ((v3, k) :: zs) >>=
              fun rest ↦ pure ({ val := v2, ownIdx := i, leftIdx := j, rightIdx := k } :: rest)
          else
            mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs) ((v2, j) :: ys) zs >>=
              fun rest ↦ pure ({ val := v3, ownIdx := i, leftIdx := j, rightIdx := k } :: rest)
termination_by xs ys zs => xs.length + ys.length + zs.length

/-- Stream validity for one of the three inputs to `mergeThreeStreams`: pairs `(v, idx)` come from
a suffix of a non-increasing list with step `step` (either `step = 1` for `A` or `step = 2` for
odd-indexed samples of `ML`/`MR`). -/
private def IsStream (vals : Array ℝ) (step : ℕ) (xs : List (ℝ × ℕ)) : Prop :=
  (∀ p ∈ xs, ∃ h : p.2 < vals.size, p.1 = vals[p.2]) ∧
  xs.Pairwise (fun p q ↦ q.1 ≤ p.1 ∧ p.2 + step = q.2) ∧
  match xs with
  | [] => True
  | (_, i) :: _ =>
      match xs.getLast? with
      | some (_, l) => l < vals.size ∧ vals.size ≤ l + step
      | none => True

/-- Helper returning the head index of a stream, or `endIdx` if empty. -/
private def streamHeadIdx (endIdx : ℕ) : List (ℝ × ℕ) → ℕ
  | [] => endIdx
  | (_, i) :: _ => i

/-- Helper asserting every element of a stream has value `≤ bound`. -/
private def streamAllLe (bound : ℝ) (xs : List (ℝ × ℕ)) : Prop :=
  ∀ p ∈ xs, p.1 ≤ bound

private theorem mergeThreeStreams_time_and_len (ownEnd leftEnd rightEnd : ℕ) :
    ∀ (xs ys zs : List (ℝ × ℕ)),
      (mergeThreeStreams ownEnd leftEnd rightEnd xs ys zs).time =
        xs.length + ys.length + zs.length ∧
      (mergeThreeStreams ownEnd leftEnd rightEnd xs ys zs).ret.length =
        xs.length + ys.length + zs.length := by
  intro xs ys zs
  induction hsum : xs.length + ys.length + zs.length using Nat.strong_induction_on
    generalizing xs ys zs with
  | _ N ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        cases zs with
        | nil => simp [mergeThreeStreams] at hsum ⊢; omega
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          have h := ih (0 + 0 + zs'.length) (by simp at hsum; omega) [] [] zs' rfl
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
            TimeM.time_pure, TimeM.ret_pure, List.length_cons, List.length_nil] at h hsum ⊢
          omega
      | cons y ys' =>
        obtain ⟨v2, j⟩ := y
        cases zs with
        | nil =>
          have h := ih (0 + ys'.length + 0) (by simp at hsum; omega) [] ys' [] rfl
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
            TimeM.time_pure, TimeM.ret_pure, List.length_cons, List.length_nil] at h hsum ⊢
          omega
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
          split_ifs
          · have h := ih (0 + ys'.length + (zs'.length + 1)) (by simp at hsum; omega)
              [] ys' ((v3, k) :: zs') (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
          · have h := ih (0 + (ys'.length + 1) + zs'.length) (by simp at hsum; omega)
              [] ((v2, j) :: ys') zs' (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
    | cons x xs' =>
      obtain ⟨v1, i⟩ := x
      cases ys with
      | nil =>
        cases zs with
        | nil =>
          have h := ih (xs'.length + 0 + 0) (by simp at hsum; omega) xs' [] [] rfl
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
            TimeM.time_pure, TimeM.ret_pure, List.length_cons, List.length_nil] at h hsum ⊢
          omega
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
          split_ifs
          · have h := ih (xs'.length + 0 + (zs'.length + 1)) (by simp at hsum; omega)
              xs' [] ((v3, k) :: zs') (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
          · have h := ih ((xs'.length + 1) + 0 + zs'.length) (by simp at hsum; omega)
              ((v1, i) :: xs') [] zs' (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
      | cons y ys' =>
        obtain ⟨v2, j⟩ := y
        cases zs with
        | nil =>
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
          split_ifs
          · have h := ih (xs'.length + (ys'.length + 1) + 0) (by simp at hsum; omega)
              xs' ((v2, j) :: ys') [] (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
          · have h := ih ((xs'.length + 1) + ys'.length + 0) (by simp at hsum; omega)
              ((v1, i) :: xs') ys' [] (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons, List.length_nil] at h hsum ⊢
            omega
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          simp only [mergeThreeStreams, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
          split_ifs
          · have h := ih (xs'.length + (ys'.length + 1) + (zs'.length + 1))
              (by simp at hsum; omega) xs' ((v2, j) :: ys') ((v3, k) :: zs') (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons] at h hsum ⊢
            omega
          · have h := ih ((xs'.length + 1) + ys'.length + (zs'.length + 1))
              (by simp at hsum; omega) ((v1, i) :: xs') ys' ((v3, k) :: zs') (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons] at h hsum ⊢
            omega
          · have h := ih ((xs'.length + 1) + (ys'.length + 1) + zs'.length)
              (by simp at hsum; omega) ((v1, i) :: xs') ((v2, j) :: ys') zs' (by simp)
            simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
              List.length_cons] at h hsum ⊢
            omega

/-- Uniform classical boolean test `a ≤ p.1` keeping `Decidable` instances identical. -/
private noncomputable def decGe (a : ℝ) (p : ℝ × ℕ) : Bool := by
  classical exact decide (a ≤ p.1)

private theorem decGe_eq_true (a : ℝ) (p : ℝ × ℕ) : decGe a p = true ↔ a ≤ p.1 := by
  classical simp [decGe]

private theorem decGe_eq_false (a : ℝ) (p : ℝ × ℕ) : decGe a p = false ↔ p.1 < a := by
  classical simp [decGe]

/-- Core correctness invariant of `mergeThreeStreams`: the output is sorted non-increasingly, and
for any threshold `a : ℝ` and split index `pos` in the merged list, the entry at `pos` records the
exact first element `< a` in each of the three input streams! -/
private theorem mergeThreeStreams_correct (ownEnd leftEnd rightEnd : ℕ) :
    ∀ (xs ys zs : List (ℝ × ℕ)),
      xs.Pairwise (fun p q ↦ q.1 ≤ p.1) →
      ys.Pairwise (fun p q ↦ q.1 ≤ p.1) →
      zs.Pairwise (fun p q ↦ q.1 ≤ p.1) →
      let out := (mergeThreeStreams ownEnd leftEnd rightEnd xs ys zs).ret
      out.Pairwise (fun e₁ e₂ ↦ e₂.val ≤ e₁.val) ∧
      (∀ e ∈ out, (∃ p ∈ xs, e.val = p.1) ∨ (∃ p ∈ ys, e.val = p.1) ∨ (∃ p ∈ zs, e.val = p.1)) ∧
      (∀ (a : ℝ) (pos : ℕ), pos ≤ out.length →
        (∀ (r : ℕ) (hr : r < out.length), r < pos → a ≤ out[r].val) →
        (∀ (r : ℕ) (hr : r < out.length), pos ≤ r → out[r].val < a) →
        let idx1 := if h : pos < out.length then out[pos].ownIdx else ownEnd
        let idx2 := if h : pos < out.length then out[pos].leftIdx else leftEnd
        let idx3 := if h : pos < out.length then out[pos].rightIdx else rightEnd
        idx1 = streamHeadIdx ownEnd (xs.dropWhile (decGe a)) ∧
        idx2 = streamHeadIdx leftEnd (ys.dropWhile (decGe a)) ∧
        idx3 = streamHeadIdx rightEnd (zs.dropWhile (decGe a))) := by
  intro xs ys zs hxs hys hzs
  induction hsum : xs.length + ys.length + zs.length using Nat.strong_induction_on
    generalizing xs ys zs with
  | _ N ih =>
    have hstep : ∀ {xs' ys' zs' : List (ℝ × ℕ)} {v : ℝ}
        (hdec_sum : xs'.length + ys'.length + zs'.length < N)
        (hxs' : xs'.Pairwise (fun p q ↦ q.1 ≤ p.1))
        (hys' : ys'.Pairwise (fun p q ↦ q.1 ≤ p.1))
        (hzs' : zs'.Pairwise (fun p q ↦ q.1 ≤ p.1))
        (hle1 : ∀ p ∈ xs', p.1 ≤ v) (hle2 : ∀ p ∈ ys', p.1 ≤ v) (hle3 : ∀ p ∈ zs', p.1 ≤ v)
        (hmem_v : (∃ p ∈ xs, v = p.1) ∨ (∃ p ∈ ys, v = p.1) ∨ (∃ p ∈ zs, v = p.1))
        (hsub1 : ∀ p ∈ xs', p ∈ xs) (hsub2 : ∀ p ∈ ys', p ∈ ys) (hsub3 : ∀ p ∈ zs', p ∈ zs)
        (hdw_lt : ∀ a : ℝ, v < a →
          xs.dropWhile (decGe a) = xs ∧
          ys.dropWhile (decGe a) = ys ∧
          zs.dropWhile (decGe a) = zs)
        (hdw_ge : ∀ a : ℝ, a ≤ v →
          xs.dropWhile (decGe a) = xs'.dropWhile (decGe a) ∧
          ys.dropWhile (decGe a) = ys'.dropWhile (decGe a) ∧
          zs.dropWhile (decGe a) = zs'.dropWhile (decGe a)),
        let rest := (mergeThreeStreams ownEnd leftEnd rightEnd xs' ys' zs').ret
        let e0 : FCEntry := {
          val := v, ownIdx := streamHeadIdx ownEnd xs,
          leftIdx := streamHeadIdx leftEnd ys, rightIdx := streamHeadIdx rightEnd zs }
        let out := e0 :: rest
        out.Pairwise (fun e₁ e₂ ↦ e₂.val ≤ e₁.val) ∧
        (∀ e ∈ out, (∃ p ∈ xs, e.val = p.1) ∨ (∃ p ∈ ys, e.val = p.1) ∨ (∃ p ∈ zs, e.val = p.1)) ∧
        (∀ (a : ℝ) (pos : ℕ), pos ≤ out.length →
          (∀ (r : ℕ) (hr : r < out.length), r < pos → a ≤ out[r].val) →
          (∀ (r : ℕ) (hr : r < out.length), pos ≤ r → out[r].val < a) →
          let idx1 := if h : pos < out.length then out[pos].ownIdx else ownEnd
          let idx2 := if h : pos < out.length then out[pos].leftIdx else leftEnd
          let idx3 := if h : pos < out.length then out[pos].rightIdx else rightEnd
          idx1 = streamHeadIdx ownEnd (xs.dropWhile (decGe a)) ∧
          idx2 = streamHeadIdx leftEnd (ys.dropWhile (decGe a)) ∧
          idx3 = streamHeadIdx rightEnd (zs.dropWhile (decGe a))) := by
      intro xs' ys' zs' v hdec_sum hxs' hys' hzs' hle1 hle2 hle3 hmem_v hsub1 hsub2 hsub3
        hdw_lt hdw_ge
      obtain ⟨hpw, hmem_r, hsplit_r⟩ := ih _ hdec_sum xs' ys' zs' hxs' hys' hzs' rfl
      refine ⟨List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hpw⟩, fun e he ↦ ?_,
        fun a pos hpos hge hlt ↦ ?_⟩
      · rcases hmem_r e he with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩
        · rw [hpe]; exact hle1 p hp
        · rw [hpe]; exact hle2 p hp
        · rw [hpe]; exact hle3 p hp
      · rcases List.mem_cons.mp he with rfl | he'
        · exact hmem_v
        · rcases hmem_r e he' with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩
          · exact Or.inl ⟨p, hsub1 p hp, hpe⟩
          · exact Or.inr (Or.inl ⟨p, hsub2 p hp, hpe⟩)
          · exact Or.inr (Or.inr ⟨p, hsub3 p hp, hpe⟩)
      · cases pos with
        | zero =>
          have hv_lt : v < a := hlt 0 (by simp) (Nat.zero_le 0)
          obtain ⟨d1, d2, d3⟩ := hdw_lt a hv_lt
          simp [d1, d2, d3]
        | succ pos' =>
          have hv_ge : a ≤ v := hge 0 (by simp) (Nat.zero_lt_succ pos')
          obtain ⟨d1, d2, d3⟩ := hdw_ge a hv_ge
          have hsub := hsplit_r a pos' (by simp at hpos; omega)
            (fun r hr hlt' ↦ hge (r + 1) (by simp; omega) (Nat.succ_lt_succ hlt'))
            (fun r hr hle' ↦ hlt (r + 1) (by simp; omega) (Nat.succ_le_succ hle'))
          simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ, d1, d2, d3]
          exact hsub
    have hdw_of_lt : ∀ (l : List (ℝ × ℕ)) {a v : ℝ}, l.Pairwise (fun p q ↦ q.1 ≤ p.1) →
        (∀ p ∈ l, p.1 ≤ v) → v < a → l.dropWhile (decGe a) = l := by
      intro l a v _ hle hv
      cases l with
      | nil => rfl
      | cons hd tl =>
        have hhd : decGe a hd = false :=
          (decGe_eq_false a hd).mpr (lt_of_le_of_lt (hle hd (List.mem_cons_self ..)) hv)
        simp [hhd]
    have hdw_step : ∀ (x : ℝ × ℕ) (l : List (ℝ × ℕ)) {a : ℝ}, a ≤ x.1 →
        (x :: l).dropWhile (decGe a) = l.dropWhile (decGe a) := by
      intro x l a hax
      have hx : decGe a x = true := (decGe_eq_true a x).mpr hax
      simp [hx]
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        cases zs with
        | nil =>
          simp only [mergeThreeStreams, TimeM.ret_pure]
          refine ⟨List.Pairwise.nil, fun _ h ↦ by simp at h, ?_⟩
          intro a pos hpos _ _
          simp [streamHeadIdx]
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          have hpw3 := List.pairwise_cons.mp hzs
          simpa only [mergeThreeStreams, TimeM.ret_bind, TimeM.ret_pure,
            streamHeadIdx] using
            hstep (xs' := []) (ys' := []) (zs' := zs') (v := v3) (by simp at hsum ⊢; omega)
              List.Pairwise.nil List.Pairwise.nil hpw3.2
              (by simp) (by simp) hpw3.1 (Or.inr (Or.inr ⟨(v3, k), List.mem_cons_self .., rfl⟩))
              (by simp) (by simp) (fun _ hp ↦ List.mem_cons_of_mem _ hp)
              (fun a ha ↦ ⟨rfl, rfl, hdw_of_lt _ hzs (fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact hpw3.1 p hp') ha⟩)
              (fun a ha ↦ ⟨rfl, rfl, hdw_step (v3, k) zs' ha⟩)
      | cons y ys' =>
        obtain ⟨v2, j⟩ := y
        have hpw2 := List.pairwise_cons.mp hys
        cases zs with
        | nil =>
          simpa only [mergeThreeStreams, TimeM.ret_bind, TimeM.ret_pure,
            streamHeadIdx] using
            hstep (xs' := []) (ys' := ys') (zs' := []) (v := v2) (by simp at hsum ⊢; omega)
              List.Pairwise.nil hpw2.2 List.Pairwise.nil
              (by simp) hpw2.1 (by simp) (Or.inr (Or.inl ⟨(v2, j), List.mem_cons_self .., rfl⟩))
              (by simp) (fun _ hp ↦ List.mem_cons_of_mem _ hp) (by simp)
              (fun a ha ↦ ⟨rfl, hdw_of_lt _ hys (fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact hpw2.1 p hp') ha, rfl⟩)
              (fun a ha ↦ ⟨rfl, hdw_step (v2, j) ys' ha, rfl⟩)
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          have hpw3 := List.pairwise_cons.mp hzs
          by_cases h23 : v3 ≤ v2
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd []
                ((v2, j) :: ys') ((v3, k) :: zs')).ret =
                { val := v2, ownIdx := ownEnd, leftIdx := j, rightIdx := k } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd [] ys' ((v3, k) :: zs')).ret := by
              classical simp [mergeThreeStreams, h23]
            have hall3 : ∀ p ∈ (v3, k) :: zs', p.1 ≤ v2 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact h23
              · exact le_trans (hpw3.1 p hp') h23
            dsimp only; rw [hout]
            exact hstep (xs' := []) (ys' := ys') (zs' := (v3, k) :: zs') (v := v2)
              (by simp at hsum ⊢; omega) List.Pairwise.nil hpw2.2 hzs
              (by simp) hpw2.1 hall3 (Or.inr (Or.inl ⟨(v2, j), List.mem_cons_self .., rfl⟩))
              (by simp) (fun _ hp ↦ List.mem_cons_of_mem _ hp) (fun _ hp ↦ hp)
              (fun a ha ↦ ⟨rfl, hdw_of_lt _ hys (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw2.1 p hp') ha,
                hdw_of_lt _ hzs hall3 ha⟩)
              (fun a ha ↦ ⟨rfl, hdw_step (v2, j) ys' ha, rfl⟩)
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd []
                ((v2, j) :: ys') ((v3, k) :: zs')).ret =
                { val := v3, ownIdx := ownEnd, leftIdx := j, rightIdx := k } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd [] ((v2, j) :: ys') zs').ret := by
              classical simp [mergeThreeStreams, h23]
            have hlt23 : v2 ≤ v3 := le_of_lt (not_le.mp h23)
            have hall2 : ∀ p ∈ (v2, j) :: ys', p.1 ≤ v3 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hlt23
              · exact le_trans (hpw2.1 p hp') hlt23
            dsimp only; rw [hout]
            exact hstep (xs' := []) (ys' := (v2, j) :: ys') (zs' := zs') (v := v3)
              (by simp at hsum ⊢; omega) List.Pairwise.nil hys hpw3.2
              (by simp) hall2 hpw3.1 (Or.inr (Or.inr ⟨(v3, k), List.mem_cons_self .., rfl⟩))
              (by simp) (fun _ hp ↦ hp) (fun _ hp ↦ List.mem_cons_of_mem _ hp)
              (fun a ha ↦ ⟨rfl, hdw_of_lt _ hys hall2 ha,
                hdw_of_lt _ hzs (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw3.1 p hp') ha⟩)
              (fun a ha ↦ ⟨rfl, rfl, hdw_step (v3, k) zs' ha⟩)
    | cons x xs' =>
      obtain ⟨v1, i⟩ := x
      have hpw1 := List.pairwise_cons.mp hxs
      cases ys with
      | nil =>
        cases zs with
        | nil =>
          simpa only [mergeThreeStreams, TimeM.ret_bind, TimeM.ret_pure,
            streamHeadIdx] using
            hstep (xs' := xs') (ys' := []) (zs' := []) (v := v1) (by simp at hsum ⊢; omega)
              hpw1.2 List.Pairwise.nil List.Pairwise.nil
              hpw1.1 (by simp) (by simp) (Or.inl ⟨(v1, i), List.mem_cons_self .., rfl⟩)
              (fun _ hp ↦ List.mem_cons_of_mem _ hp) (by simp) (by simp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs (fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact hpw1.1 p hp') ha, rfl, rfl⟩)
              (fun a ha ↦ ⟨hdw_step (v1, i) xs' ha, rfl, rfl⟩)
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          have hpw3 := List.pairwise_cons.mp hzs
          by_cases h13 : v3 ≤ v1
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                ((v1, i) :: xs') [] ((v3, k) :: zs')).ret =
                { val := v1, ownIdx := i, leftIdx := leftEnd, rightIdx := k } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd xs' [] ((v3, k) :: zs')).ret := by
              classical simp [mergeThreeStreams, h13]
            have hall3 : ∀ p ∈ (v3, k) :: zs', p.1 ≤ v1 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact h13
              · exact le_trans (hpw3.1 p hp') h13
            dsimp only; rw [hout]
            exact hstep (xs' := xs') (ys' := []) (zs' := (v3, k) :: zs') (v := v1)
              (by simp at hsum ⊢; omega) hpw1.2 List.Pairwise.nil hzs
              hpw1.1 (by simp) hall3 (Or.inl ⟨(v1, i), List.mem_cons_self .., rfl⟩)
              (fun _ hp ↦ List.mem_cons_of_mem _ hp) (by simp) (fun _ hp ↦ hp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw1.1 p hp') ha, rfl, hdw_of_lt _ hzs hall3 ha⟩)
              (fun a ha ↦ ⟨hdw_step (v1, i) xs' ha, rfl, rfl⟩)
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                ((v1, i) :: xs') [] ((v3, k) :: zs')).ret =
                { val := v3, ownIdx := i, leftIdx := leftEnd, rightIdx := k } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs') [] zs').ret := by
              classical simp [mergeThreeStreams, h13]
            have hlt13 : v1 ≤ v3 := le_of_lt (not_le.mp h13)
            have hall1 : ∀ p ∈ (v1, i) :: xs', p.1 ≤ v3 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hlt13
              · exact le_trans (hpw1.1 p hp') hlt13
            dsimp only; rw [hout]
            exact hstep (xs' := (v1, i) :: xs') (ys' := []) (zs' := zs') (v := v3)
              (by simp at hsum ⊢; omega) hxs List.Pairwise.nil hpw3.2
              hall1 (by simp) hpw3.1 (Or.inr (Or.inr ⟨(v3, k), List.mem_cons_self .., rfl⟩))
              (fun _ hp ↦ hp) (by simp) (fun _ hp ↦ List.mem_cons_of_mem _ hp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs hall1 ha, rfl,
                hdw_of_lt _ hzs (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw3.1 p hp') ha⟩)
              (fun a ha ↦ ⟨rfl, rfl, hdw_step (v3, k) zs' ha⟩)
      | cons y ys' =>
        obtain ⟨v2, j⟩ := y
        have hpw2 := List.pairwise_cons.mp hys
        cases zs with
        | nil =>
          by_cases h12 : v2 ≤ v1
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                ((v1, i) :: xs') ((v2, j) :: ys') []).ret =
                { val := v1, ownIdx := i, leftIdx := j, rightIdx := rightEnd } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd xs' ((v2, j) :: ys') []).ret := by
              classical simp [mergeThreeStreams, h12]
            have hall2 : ∀ p ∈ (v2, j) :: ys', p.1 ≤ v1 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact h12
              · exact le_trans (hpw2.1 p hp') h12
            dsimp only; rw [hout]
            exact hstep (xs' := xs') (ys' := (v2, j) :: ys') (zs' := []) (v := v1)
              (by simp at hsum ⊢; omega) hpw1.2 hys List.Pairwise.nil
              hpw1.1 hall2 (by simp) (Or.inl ⟨(v1, i), List.mem_cons_self .., rfl⟩)
              (fun _ hp ↦ List.mem_cons_of_mem _ hp) (fun _ hp ↦ hp) (by simp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw1.1 p hp') ha, hdw_of_lt _ hys hall2 ha, rfl⟩)
              (fun a ha ↦ ⟨hdw_step (v1, i) xs' ha, rfl, rfl⟩)
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                ((v1, i) :: xs') ((v2, j) :: ys') []).ret =
                { val := v2, ownIdx := i, leftIdx := j, rightIdx := rightEnd } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd ((v1, i) :: xs') ys' []).ret := by
              classical simp [mergeThreeStreams, h12]
            have hlt12 : v1 ≤ v2 := le_of_lt (not_le.mp h12)
            have hall1 : ∀ p ∈ (v1, i) :: xs', p.1 ≤ v2 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hlt12
              · exact le_trans (hpw1.1 p hp') hlt12
            dsimp only; rw [hout]
            exact hstep (xs' := (v1, i) :: xs') (ys' := ys') (zs' := []) (v := v2)
              (by simp at hsum ⊢; omega) hxs hpw2.2 List.Pairwise.nil
              hall1 hpw2.1 (by simp) (Or.inr (Or.inl ⟨(v2, j), List.mem_cons_self .., rfl⟩))
              (fun _ hp ↦ hp) (fun _ hp ↦ List.mem_cons_of_mem _ hp) (by simp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs hall1 ha,
                hdw_of_lt _ hys (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw2.1 p hp') ha, rfl⟩)
              (fun a ha ↦ ⟨rfl, hdw_step (v2, j) ys' ha, rfl⟩)
        | cons z zs' =>
          obtain ⟨v3, k⟩ := z
          have hpw3 := List.pairwise_cons.mp hzs
          by_cases h1max : v2 ≤ v1 ∧ v3 ≤ v1
          · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                ((v1, i) :: xs') ((v2, j) :: ys') ((v3, k) :: zs')).ret =
                { val := v1, ownIdx := i, leftIdx := j, rightIdx := k } ::
                  (mergeThreeStreams ownEnd leftEnd rightEnd
                    xs' ((v2, j) :: ys') ((v3, k) :: zs')).ret := by
              classical simp [mergeThreeStreams, h1max]
            have hall2 : ∀ p ∈ (v2, j) :: ys', p.1 ≤ v1 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact h1max.1
              · exact le_trans (hpw2.1 p hp') h1max.1
            have hall3 : ∀ p ∈ (v3, k) :: zs', p.1 ≤ v1 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact h1max.2
              · exact le_trans (hpw3.1 p hp') h1max.2
            dsimp only; rw [hout]
            exact hstep (xs' := xs') (ys' := (v2, j) :: ys') (zs' := (v3, k) :: zs') (v := v1)
              (by simp at hsum ⊢; omega) hpw1.2 hys hzs
              hpw1.1 hall2 hall3 (Or.inl ⟨(v1, i), List.mem_cons_self .., rfl⟩)
              (fun _ hp ↦ List.mem_cons_of_mem _ hp) (fun _ hp ↦ hp) (fun _ hp ↦ hp)
              (fun a ha ↦ ⟨hdw_of_lt _ hxs (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact le_rfl
                  · exact hpw1.1 p hp') ha,
                hdw_of_lt _ hys hall2 ha, hdw_of_lt _ hzs hall3 ha⟩)
              (fun a ha ↦ ⟨hdw_step (v1, i) xs' ha, rfl, rfl⟩)
          · by_cases h23 : v3 ≤ v2
            · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                  ((v1, i) :: xs') ((v2, j) :: ys') ((v3, k) :: zs')).ret =
                  { val := v2, ownIdx := i, leftIdx := j, rightIdx := k } ::
                    (mergeThreeStreams ownEnd leftEnd rightEnd
                      ((v1, i) :: xs') ys' ((v3, k) :: zs')).ret := by
                classical simp [mergeThreeStreams, h1max, h23]
              have hlt12 : v1 ≤ v2 := by
                by_contra hgt; push Not at hgt
                exact h1max ⟨le_of_lt hgt, le_trans h23 (le_of_lt hgt)⟩
              have hall1 : ∀ p ∈ (v1, i) :: xs', p.1 ≤ v2 := fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hlt12
                · exact le_trans (hpw1.1 p hp') hlt12
              have hall3 : ∀ p ∈ (v3, k) :: zs', p.1 ≤ v2 := fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact h23
                · exact le_trans (hpw3.1 p hp') h23
              dsimp only; rw [hout]
              exact hstep (xs' := (v1, i) :: xs') (ys' := ys') (zs' := (v3, k) :: zs') (v := v2)
                (by simp at hsum ⊢; omega) hxs hpw2.2 hzs
                hall1 hpw2.1 hall3 (Or.inr (Or.inl ⟨(v2, j), List.mem_cons_self .., rfl⟩))
                (fun _ hp ↦ hp) (fun _ hp ↦ List.mem_cons_of_mem _ hp) (fun _ hp ↦ hp)
                (fun a ha ↦ ⟨hdw_of_lt _ hxs hall1 ha,
                  hdw_of_lt _ hys (fun p hp ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact le_rfl
                    · exact hpw2.1 p hp') ha,
                  hdw_of_lt _ hzs hall3 ha⟩)
                (fun a ha ↦ ⟨rfl, hdw_step (v2, j) ys' ha, rfl⟩)
            · have hout : (mergeThreeStreams ownEnd leftEnd rightEnd
                  ((v1, i) :: xs') ((v2, j) :: ys') ((v3, k) :: zs')).ret =
                  { val := v3, ownIdx := i, leftIdx := j, rightIdx := k } ::
                    (mergeThreeStreams ownEnd leftEnd rightEnd
                      ((v1, i) :: xs') ((v2, j) :: ys') zs').ret := by
                classical simp [mergeThreeStreams, h1max, h23]
              have hlt23 : v2 < v3 := not_le.mp h23
              have hlt13 : v1 ≤ v3 := by
                by_contra hgt; push Not at hgt
                exact h1max ⟨le_of_lt (lt_trans hlt23 hgt), le_of_lt hgt⟩
              have hall1 : ∀ p ∈ (v1, i) :: xs', p.1 ≤ v3 := fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hlt13
                · exact le_trans (hpw1.1 p hp') hlt13
              have hall2 : ∀ p ∈ (v2, j) :: ys', p.1 ≤ v3 := fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_of_lt hlt23
                · exact le_trans (hpw2.1 p hp') (le_of_lt hlt23)
              dsimp only; rw [hout]
              exact hstep (xs' := (v1, i) :: xs') (ys' := (v2, j) :: ys') (zs' := zs') (v := v3)
                (by simp at hsum ⊢; omega) hxs hys hpw3.2
                hall1 hall2 hpw3.1 (Or.inr (Or.inr ⟨(v3, k), List.mem_cons_self .., rfl⟩))
                (fun _ hp ↦ hp) (fun _ hp ↦ hp) (fun _ hp ↦ List.mem_cons_of_mem _ hp)
                (fun a ha ↦ ⟨hdw_of_lt _ hxs hall1 ha, hdw_of_lt _ hys hall2 ha,
                  hdw_of_lt _ hzs (fun p hp ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact le_rfl
                    · exact hpw3.1 p hp') ha⟩)
                (fun a ha ↦ ⟨rfl, rfl, hdw_step (v3, k) zs' ha⟩)

/-- Tag every element of `A` with its own index `(A[i], i)` in linear time. -/
noncomputable def indexAllAux (A : Array ℝ) : ℕ → TimeM ℕ (List (ℝ × ℕ))
  | 0 => pure []
  | k + 1 =>
      indexAllAux A k >>= fun acc ↦
        TimeM.tick 1 >>= fun _ ↦
          if h : k < A.size then pure ((A[k], k) :: acc) else pure acc

/-- Pair every entry of an array `A` with its index in `O(|A|)` time. -/
noncomputable def indexAll (A : Array ℝ) : TimeM ℕ (List (ℝ × ℕ)) :=
  indexAllAux A A.size >>= fun rev ↦ TimeM.tick rev.length >>= fun _ ↦ pure rev.reverse

private theorem indexAllAux_props (A : Array ℝ) :
    ∀ k ≤ A.size,
      (indexAllAux A k).time = k ∧
      (indexAllAux A k).ret.length = k ∧
      (indexAllAux A k).ret.reverse = (List.range k).map fun i ↦ (A.getD i 0, i)
  | 0, _ => by simp [indexAllAux]
  | k + 1, hk => by
    obtain ⟨ht, hl, hrev⟩ := indexAllAux_props A k (by omega)
    have hlt : k < A.size := by omega
    have hget : A.getD k 0 = A[k] := by simp [Array.getD, hlt]
    simp only [indexAllAux, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
      TimeM.time_pure, TimeM.ret_pure, hlt, ↓reduceDIte, List.length_cons, List.reverse_cons,
      List.range_succ, List.map_append, List.map_singleton, hget]
    exact ⟨by omega, by omega, by rw [hrev]⟩

theorem indexAll_spec (A : Array ℝ) :
    (indexAll A).time = 2 * A.size ∧
      (indexAll A).ret = (List.range A.size).map fun i ↦ (A.getD i 0, i) := by
  obtain ⟨ht, hl, hrev⟩ := indexAllAux_props A A.size le_rfl
  simp only [indexAll, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
    TimeM.time_pure, TimeM.ret_pure, ht, hl, hrev]
  exact ⟨by omega, trivial⟩

/-- Build a verified `FCCatalog` from own sorted array `A` and child sorted arrays `ML`, `MR` in
linear time `O(|A| + |ML| + |MR|)`. -/
noncomputable def buildFCCatalog (A ML MR : Array ℝ) : TimeM ℕ FCCatalog :=
  indexAll A >>= fun sA ↦
    sampleOdd ML >>= fun sL ↦
      sampleOdd MR >>= fun sR ↦
        mergeThreeStreams A.size ML.size MR.size sA sL sR >>= fun entries ↦
          TimeM.tick entries.length >>= fun _ ↦
            pure { entries := entries.toArray, ownEnd := A.size,
                   leftEnd := ML.size, rightEnd := MR.size }

/-- Characterization of `List.dropWhile p l` as `l.drop k` for the first index `k` failing `p`. -/
private theorem dropWhile_eq_drop {α : Type*} (p : α → Bool) (l : List α) :
    ∃ k ≤ l.length,
      l.dropWhile p = l.drop k ∧
      (∀ (i : ℕ) (hi : i < l.length), i < k → p l[i] = true) ∧
      (∀ hk : k < l.length, p l[k] = false) := by
  induction l with
  | nil =>
    exact ⟨0, le_rfl, rfl, fun _ h _ ↦ absurd h (Nat.not_lt_zero _),
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    cases hx : p x with
    | false =>
      exact ⟨0, Nat.zero_le _, by simp [hx], fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ ↦ by simpa using hx⟩
    | true =>
      obtain ⟨k, hkle, hdw, hpre, hstop⟩ := ih
      refine ⟨k + 1, Nat.succ_le_succ hkle, by simpa [hx] using hdw, ?_, ?_⟩
      · intro i hi hilt
        cases i with
        | zero => simpa using hx
        | succ i' => exact hpre i' (by simpa using hi) (Nat.lt_of_succ_lt_succ hilt)
      · intro hk
        exact hstop (by simpa using hk)

private theorem dropWhile_range_map_full (A : Array ℝ) (hA : IsAntitoneArray A) (a : ℝ) :
    let xs := (List.range A.size).map fun i ↦ (A.getD i 0, i)
    IsDecSplit A a (streamHeadIdx A.size (xs.dropWhile (decGe a))) := by
  intro xs
  have hlen : xs.length = A.size := by simp [xs]
  obtain ⟨k, hkle, hdw, hpre, hstop⟩ := dropWhile_eq_drop (decGe a) xs
  have hk_le : k ≤ A.size := by omega
  have hget_xs : ∀ (i : ℕ) (hi : i < A.size), xs[i]'(by omega) = (A[i], i) := by
    intro i hi; simp [xs, Array.getD, hi]
  have hhead : streamHeadIdx A.size (xs.dropWhile (decGe a)) = k := by
    rw [hdw]
    by_cases hlt : k < A.size
    · rw [List.drop_eq_getElem_cons (by omega), hget_xs k hlt]; rfl
    · have hkeq : k = A.size := by omega
      rw [List.drop_eq_nil_of_le (by omega), hkeq]; rfl
  rw [hhead]
  refine ⟨hk_le, fun i hi hik ↦ ?_, fun i hi hki ↦ ?_⟩
  · have hdec := hpre i (by omega) hik
    rw [hget_xs i hi] at hdec
    exact (decGe_eq_true a (A[i], i)).mp hdec
  · have hlt_k : k < A.size := by omega
    have hdec := hstop (by omega)
    rw [hget_xs k hlt_k] at hdec
    exact lt_of_le_of_lt (hA k i hlt_k hi hki) ((decGe_eq_false a (A[k], k)).mp hdec)

private theorem dropWhile_range_map_odd (M : Array ℝ) (hM : IsAntitoneArray M) (a : ℝ) :
    let ys := (List.range (M.size / 2)).map fun i ↦ (M.getD (2 * i + 1) 0, 2 * i + 1)
    let hiIdx := streamHeadIdx M.size (ys.dropWhile (decGe a))
    ∃ j : ℕ, IsDecSplit M a j ∧ j ≤ hiIdx ∧ hiIdx ≤ j + 2 ∧ hiIdx ≤ M.size := by
  intro ys hiIdx
  let fullXs := (List.range M.size).map fun i ↦ (M.getD i 0, i)
  let j := streamHeadIdx M.size (fullXs.dropWhile (decGe a))
  have hj_split : IsDecSplit M a j := dropWhile_range_map_full M hM a
  have hlen : ys.length = M.size / 2 := by simp [ys]
  obtain ⟨k, hkle, hdw, hpre, hstop⟩ := dropWhile_eq_drop (decGe a) ys
  have hk_le : k ≤ M.size / 2 := by omega
  have hget_ys : ∀ (i : ℕ) (hi : i < M.size / 2),
      ys[i]'(by omega) = (M[2 * i + 1]'(by omega), 2 * i + 1) := by
    intro i hi; simp [ys, Array.getD, show 2 * i + 1 < M.size by omega]
  have hhi_eq : hiIdx = if k < M.size / 2 then 2 * k + 1 else M.size := by
    dsimp only [hiIdx]; rw [hdw]
    split_ifs with hlt
    · rw [List.drop_eq_getElem_cons (by omega), hget_ys k hlt]; rfl
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have hge_before : ∀ (i : ℕ) (_ : i < k), a ≤ M[2 * i + 1]'(by omega) := by
    intro i hik
    have hdec := hpre i (by omega) hik
    rw [hget_ys i (by omega)] at hdec
    exact (decGe_eq_true a _).mp hdec
  have hlt_at_k : ∀ (_ : k < M.size / 2), M[2 * k + 1]'(by omega) < a := by
    intro hlt
    have hdec := hstop (by omega)
    rw [hget_ys k hlt] at hdec
    exact (decGe_eq_false a _).mp hdec
  refine ⟨j, hj_split, ?_, ?_, ?_⟩
  · rw [hhi_eq]
    split_ifs with hlt
    · by_contra hgt
      have hge := hj_split.2.1 (2 * k + 1) (by omega) (by omega)
      linarith [hlt_at_k hlt]
    · exact hj_split.1
  · rw [hhi_eq]
    split_ifs with hlt
    · cases k with
      | zero => omega
      | succ k' =>
        have h1 := hge_before k' (Nat.lt_succ_self k')
        by_contra hgt
        have hlt' := hj_split.2.2 (2 * k' + 1) (by omega) (by omega)
        linarith
    · have hkeq : k = M.size / 2 := by omega
      cases hsz : M.size / 2 with
      | zero => omega
      | succ k' =>
        have h1 := hge_before k' (by omega)
        by_contra hgt
        have hlt' := hj_split.2.2 (2 * k' + 1) (by omega) (by omega)
        linarith
  · rw [hhi_eq]; split_ifs <;> omega

/-- Full correctness, size, and linear build-time specification of `buildFCCatalog`. -/
theorem buildFCCatalog_spec (A ML MR : Array ℝ)
    (hA : IsAntitoneArray A) (hML : IsAntitoneArray ML) (hMR : IsAntitoneArray MR) :
    (buildFCCatalog A ML MR).time ≤ 4 * A.size + 2 * ML.size + 2 * MR.size ∧
      ValidFCCatalog A ML MR (buildFCCatalog A ML MR).ret := by
  have hidx := indexAll_spec A
  have hsL := sampleOdd_spec ML
  have hsR := sampleOdd_spec MR
  set sA := (indexAll A).ret
  set sL := (sampleOdd ML).ret
  set sR := (sampleOdd MR).ret
  have hlenA : sA.length = A.size := by simp [sA, hidx.2]
  have hlenL : sL.length = ML.size / 2 := hsL.2.1
  have hlenR : sR.length = MR.size / 2 := hsR.2.1
  have hmt := mergeThreeStreams_time_and_len A.size ML.size MR.size sA sL sR
  have hpwA : sA.Pairwise (fun p q ↦ q.1 ≤ p.1) := by
    rw [hidx.2, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.getElem_range]
    have hi' : i < A.size := by simp at hi; omega
    have hj' : j < A.size := by simp at hj; omega
    simp only [Array.getD, hi', hj', ↓reduceDIte]
    exact hA i j hi' hj' (le_of_lt hij)
  have hpwL : sL.Pairwise (fun p q ↦ q.1 ≤ p.1) := by
    rw [hsL.2.2, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.getElem_range]
    have hi' : 2 * i + 1 < ML.size := by simp at hi; omega
    have hj' : 2 * j + 1 < ML.size := by simp at hj; omega
    simp only [Array.getD, hi', hj', ↓reduceDIte]
    exact hML (2 * i + 1) (2 * j + 1) hi' hj' (by omega)
  have hpwR : sR.Pairwise (fun p q ↦ q.1 ≤ p.1) := by
    rw [hsR.2.2, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.getElem_range]
    have hi' : 2 * i + 1 < MR.size := by simp at hi; omega
    have hj' : 2 * j + 1 < MR.size := by simp at hj; omega
    simp only [Array.getD, hi', hj', ↓reduceDIte]
    exact hMR (2 * i + 1) (2 * j + 1) hi' hj' (by omega)
  have hmc := mergeThreeStreams_correct A.size ML.size MR.size sA sL sR hpwA hpwL hpwR
  constructor
  · simp only [buildFCCatalog, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    change (indexAll A).time + ((sampleOdd ML).time + ((sampleOdd MR).time +
      ((mergeThreeStreams A.size ML.size MR.size sA sL sR).time +
        ((mergeThreeStreams A.size ML.size MR.size sA sL sR).ret.length + 0)))) ≤ _
    omega
  · set out := (mergeThreeStreams A.size ML.size MR.size sA sL sR).ret
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hpw := List.pairwise_iff_getElem.mp hmc.1 i j
          (by simpa [buildFCCatalog, out] using hi) (by simpa [buildFCCatalog, out] using hj) hlt
        simpa [buildFCCatalog, out] using hpw
    · simp only [buildFCCatalog, TimeM.ret_bind, TimeM.ret_pure, List.size_toArray]
      change out.length = A.size + ML.size / 2 + MR.size / 2
      omega
    · intro a pos hpos
      have hsp := hmc.2.2 a pos
        (by simpa [buildFCCatalog, out] using hpos.1)
        (fun r hr hlt ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.1 r (by simpa [buildFCCatalog, out] using hr) hlt)
        (fun r hr hle ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.2 r (by simpa [buildFCCatalog, out] using hr) hle)
      have hown : (buildFCCatalog A ML MR).ret.getOwn pos =
          streamHeadIdx A.size (sA.dropWhile (decGe a)) := by
        simpa [buildFCCatalog, FCCatalog.getOwn, out] using hsp.1
      rw [hown, hidx.2]
      exact dropWhile_range_map_full A hA a
    · intro a pos hpos
      have hsp := hmc.2.2 a pos
        (by simpa [buildFCCatalog, out] using hpos.1)
        (fun r hr hlt ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.1 r (by simpa [buildFCCatalog, out] using hr) hlt)
        (fun r hr hle ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.2 r (by simpa [buildFCCatalog, out] using hr) hle)
      have hleft : (buildFCCatalog A ML MR).ret.getLeft pos =
          streamHeadIdx ML.size (sL.dropWhile (decGe a)) := by
        simpa [buildFCCatalog, FCCatalog.getLeft, out] using hsp.2.1
      rw [hleft, hsL.2.2]
      exact dropWhile_range_map_odd ML hML a
    · intro a pos hpos
      have hsp := hmc.2.2 a pos
        (by simpa [buildFCCatalog, out] using hpos.1)
        (fun r hr hlt ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.1 r (by simpa [buildFCCatalog, out] using hr) hlt)
        (fun r hr hle ↦ by
          simpa [buildFCCatalog, out] using
            hpos.2.2 r (by simpa [buildFCCatalog, out] using hr) hle)
      have hright : (buildFCCatalog A ML MR).ret.getRight pos =
          streamHeadIdx MR.size (sR.dropWhile (decGe a)) := by
        simpa [buildFCCatalog, FCCatalog.getRight, out] using hsp.2.2
      rw [hright, hsR.2.2]
      exact dropWhile_range_map_odd MR hMR a

/-- Binary search for the exact decreasing split index `IsDecSplit vals a pos` in
`O(log |vals|)`. -/
noncomputable def fcBinarySearchAux (vals : Array ℝ) (a : ℝ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    TimeM.tick 1 >>= fun _ ↦
      if hmid : mid < vals.size then
        by
          classical
          exact if a ≤ vals[mid] then
            fcBinarySearchAux vals a (mid + 1) hi
          else
            fcBinarySearchAux vals a lo mid
      else pure lo
  else pure lo
termination_by hi - lo

/-- Binary search a fractional-cascading catalog `C` for query key `a` in `O(log |C|)` time. -/
noncomputable def fcBinarySearch (C : FCCatalog) (a : ℝ) : TimeM ℕ ℕ :=
  fcBinarySearchAux C.vals a 0 C.vals.size

private theorem fcBinarySearchAux_spec (vals : Array ℝ) (hanti : IsAntitoneArray vals) (a : ℝ) :
    ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ vals.size →
      (∀ (i : ℕ) (hi' : i < vals.size), i < lo → a ≤ vals[i]) →
      (∀ (i : ℕ) (hi' : i < vals.size), hi ≤ i → vals[i] < a) →
      (fcBinarySearchAux vals a lo hi).time ≤ Nat.clog 2 (hi - lo + 1) ∧
        IsDecSplit vals a (fcBinarySearchAux vals a lo hi).ret := by
  intro lo hi hle hhi hL hR
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold fcBinarySearchAux
    split_ifs with hlt
    · set mid := (lo + hi) / 2
      have hmid_lt : mid < vals.size := by omega
      simp only [hmid_lt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      have hclog : Nat.clog 2 ((hi - lo) / 2 + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
        have h1 : 1 < hi - lo + 1 := by omega
        rw [Nat.clog_of_one_lt (by decide) h1]
        have h2 : (hi - lo) / 2 + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 h2) 1
      split_ifs with hcmp
      · have hih := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi
          (fun i hi' hilt ↦ le_trans hcmp (hanti i mid hi' hmid_lt (by omega))) hR rfl
        have hclog' : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
          Nat.clog_mono_right 2 (by omega)
        rw [← hd]
        exact ⟨by omega, hih.2⟩
      · have hih := ih (mid - lo) (by omega) lo mid (by omega) (by omega) hL
          (fun i hi' hmi ↦ lt_of_le_of_lt (hanti mid i hmid_lt hi' hmi) (not_le.mp hcmp)) rfl
        have hclog' : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
          Nat.clog_mono_right 2 (by omega)
        rw [← hd]
        exact ⟨by omega, hih.2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [TimeM.time_pure, TimeM.ret_pure, Nat.zero_le, true_and]
      exact ⟨hhi, hL, hR⟩

theorem fcBinarySearch_spec (C : FCCatalog) (hanti : IsAntitoneArray C.vals) (a : ℝ) :
    (fcBinarySearch C a).time ≤ Nat.clog 2 (C.entries.size + 1) ∧
      IsDecSplit C.vals a (fcBinarySearch C a).ret := by
  have h := fcBinarySearchAux_spec C.vals hanti a 0 C.vals.size (Nat.zero_le _) le_rfl
    (fun _ _ h0 ↦ absurd h0 (Nat.not_lt_zero _))
    (fun i hi hge ↦ absurd hi (not_lt.mpr hge))
  simpa [fcBinarySearch] using h

/-- `O(1)` (`≤ 2` ticks) pointer transfer from a child bridge upper bound `hi` down to the exact
decreasing split index in child catalog `C`. -/
noncomputable def fcTransfer (C : FCCatalog) (a : ℝ) (hi : ℕ) : TimeM ℕ ℕ :=
  TimeM.tick 1 >>= fun _ ↦
    if h1 : 0 < hi ∧ hi - 1 < C.vals.size then
      by
        classical
        exact if C.vals[hi - 1] < a then
          TimeM.tick 1 >>= fun _ ↦
            if h2 : 1 < hi ∧ hi - 2 < C.vals.size then
              if C.vals[hi - 2] < a then pure (hi - 2) else pure (hi - 1)
            else pure (hi - 1)
        else pure hi
    else pure hi

theorem fcTransfer_spec (C : FCCatalog) (a : ℝ) {hi j : ℕ}
    (hj : IsDecSplit C.vals a j) (hlo : j ≤ hi) (hhi : hi ≤ j + 2) (hbnd : hi ≤ C.vals.size) :
    (fcTransfer C a hi).time ≤ 2 ∧ (fcTransfer C a hi).ret = j := by
  classical
  unfold fcTransfer
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
  split_ifs with h1 hcmp1 h2 hcmp2
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    have hlt2 : ¬ (hi - 2 < j) := fun h ↦ not_lt_of_ge (hj.2.1 (hi - 2) h2.2 h) hcmp2
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    have hlt1 : ¬ (hi - 1 < j) := fun h ↦ not_lt_of_ge (hj.2.1 (hi - 1) h1.2 h) hcmp1
    have hge2 : hi - 2 < j := by
      by_contra hnot
      exact hcmp2 (hj.2.2 (hi - 2) h2.2 (not_lt.mp hnot))
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    have hlt1 : ¬ (hi - 1 < j) := fun h ↦ not_lt_of_ge (hj.2.1 (hi - 1) h1.2 h) hcmp1
    omega
  · simp only [TimeM.time_pure, TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    have hge1 : hi - 1 < j := by
      by_contra hnot
      exact hcmp1 (hj.2.2 (hi - 1) h1.2 (not_lt.mp hnot))
    omega
  · simp only [TimeM.time_pure, TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    omega

end Papers.arxiv_2301_05049
