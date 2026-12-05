module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
import Mathlib.Tactic.Ring

/-!
# Step-Counted 2D Boolean Subset-Sum Dynamic Programming

This module implements the `O(m R²)` 2D subset-sum dynamic program used in Theorem 4 of
`arXiv:2305.01015` (Section 3.1, lines 296–339) on a `(2R + 1) × (2R + 1)` Boolean grid represented
purely functionally as `List (List Bool)` via shift-and-OR row operations:

* `shiftList`, `orRow`, `stepGrid`, `initGrid`, `runSubsetDP`, `scanRow`, `scanGridAux`:
  step-counted grid primitives;
* `subsetDPCheck`, `subsetDPCheck_spec`: decides whether some sublist of `vecs` (with total `ℓ₁`
  norm `≤ R`) has vector sum satisfying `pred : GridPos → Bool`, in
  `O((|vecs| + 1) * (2R + 1)²)` unit-cost steps.
-/

namespace Papers.arxiv_2305_01015

public section

private def gridGet (g : List (List Bool)) (r c : ℕ) : Bool :=
  (g.getD r []).getD c false

private theorem getD_eq_getElem {α : Type} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### Step-counted list primitives -/

/-- Step-counted `List.replicate n x`. -/
def timedReplicate {α : Type} : ℕ → α → Timed (List α)
  | 0, _ => Timed.tick 1 []
  | n + 1, x => (timedReplicate n x).bind fun rest => Timed.tick 1 (x :: rest)

private theorem timedReplicate_spec {α : Type} (n : ℕ) (x : α) :
    (timedReplicate n x).val = List.replicate n x ∧ (timedReplicate n x).steps = n + 1 := by
  induction n with
  | zero => simp [timedReplicate]
  | succ n ih => simp [timedReplicate, ih, List.replicate_succ]

/-- Step-counted `List.take n L`. -/
def timedTake {α : Type} : ℕ → List α → Timed (List α)
  | 0, _ => Timed.tick 1 []
  | _, [] => Timed.tick 1 []
  | n + 1, x :: xs => (timedTake n xs).bind fun rest => Timed.tick 1 (x :: rest)

private theorem timedTake_spec {α : Type} : ∀ (n : ℕ) (L : List α),
    (timedTake n L).val = L.take n ∧ (timedTake n L).steps ≤ n + 1
  | 0, _ => by simp [timedTake]
  | n + 1, [] => by simp [timedTake]
  | n + 1, x :: xs => by
    rcases timedTake_spec n xs with ⟨hv, hs⟩
    simp [timedTake, hv]; omega

/-- Step-counted `List.drop n L`. -/
def timedDrop {α : Type} : ℕ → List α → Timed (List α)
  | 0, L => Timed.tick 1 L
  | _, [] => Timed.tick 1 []
  | n + 1, _ :: xs => (timedDrop n xs).charge 1

private theorem timedDrop_spec {α : Type} : ∀ (n : ℕ) (L : List α),
    (timedDrop n L).val = L.drop n ∧ (timedDrop n L).steps ≤ n + 1
  | 0, L => by simp [timedDrop]
  | n + 1, [] => by simp [timedDrop]
  | n + 1, _ :: xs => by
    rcases timedDrop_spec n xs with ⟨hv, hs⟩
    simp [timedDrop, hv]; omega

/-- Step-counted `L₁ ++ L₂`. -/
def timedAppendList {α : Type} : List α → List α → Timed (List α)
  | [], L₂ => Timed.tick 1 L₂
  | x :: xs, L₂ => (timedAppendList xs L₂).bind fun rest => Timed.tick 1 (x :: rest)

private theorem timedAppendList_spec {α : Type} (L₁ L₂ : List α) :
    (timedAppendList L₁ L₂).val = L₁ ++ L₂ ∧ (timedAppendList L₁ L₂).steps = L₁.length + 1 := by
  induction L₁ with
  | nil => simp [timedAppendList]
  | cons x xs ih => simp [timedAppendList, ih]

/-- Shift a length-`W` list by integer offset `d`, padding vacated slots with `defVal`. -/
def shiftList {α : Type} (W : ℕ) (defVal : α) (d : ℤ) (L : List α) : Timed (List α) :=
  if 0 ≤ d then
    let k := min d.toNat W
    (timedReplicate k defVal).bind fun pad =>
      (timedTake (W - k) L).bind fun pref =>
        timedAppendList pad pref
  else
    let k := min (-d).toNat W
    (timedDrop k L).bind fun suf =>
      (timedReplicate k defVal).bind fun pad =>
        timedAppendList suf pad

private theorem shiftList_spec {α : Type} (W : ℕ) (defVal : α) (d : ℤ) (L : List α)
    (hL : L.length = W) :
    let res := shiftList W defVal d L
    res.val.length = W ∧
    (∀ i < W, res.val.getD i defVal =
      if 0 ≤ (i : ℤ) - d ∧ (i : ℤ) - d < W then L.getD (i - d).toNat defVal else defVal) ∧
    res.steps ≤ 4 * W + 4 := by
  unfold shiftList
  split_ifs with hd
  · set k := min d.toNat W
    rcases timedReplicate_spec k defVal with ⟨hr1, hr2⟩
    rcases timedTake_spec (W - k) L with ⟨ht1, ht2⟩
    rcases timedAppendList_spec (timedReplicate k defVal).val (timedTake (W - k) L).val with
      ⟨ha1, ha2⟩
    have hlen : (List.replicate k defVal ++ L.take (W - k)).length = W := by
      rw [List.length_append, List.length_replicate, List.length_take, hL]; omega
    have hst : (timedReplicate k defVal).steps + (timedTake (W - k) L).steps +
        (timedAppendList (timedReplicate k defVal).val (timedTake (W - k) L).val).steps ≤
        4 * W + 4 := by
      rw [hr2, ha2, hr1, List.length_replicate]; omega
    simp only [Timed.val_bind, Timed.steps_bind]
    refine ⟨by rw [ha1, hr1, ht1]; exact hlen, fun i hi => ?_, by omega⟩
    rw [ha1, hr1, ht1, getD_eq_getElem _ _ (by omega)]
    by_cases hik : i < k
    · have hnot : ¬ (0 ≤ (i : ℤ) - d ∧ (i : ℤ) - d < W) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
    · have hin : 0 ≤ (i : ℤ) - d ∧ (i : ℤ) - d < W := by omega
      simp only [hin]
      rw [getD_eq_getElem _ _ (by omega),
        List.getElem_append_right (by simp; omega), List.getElem_take]
      congr 1; simp only [List.length_replicate]; omega
  · set k := min (-d).toNat W
    rcases timedDrop_spec k L with ⟨hd1, hd2⟩
    rcases timedReplicate_spec k defVal with ⟨hr1, hr2⟩
    rcases timedAppendList_spec (timedDrop k L).val (timedReplicate k defVal).val with
      ⟨ha1, ha2⟩
    have hlen : (L.drop k ++ List.replicate k defVal).length = W := by
      rw [List.length_append, List.length_drop, List.length_replicate, hL]; omega
    have hst : (timedDrop k L).steps + (timedReplicate k defVal).steps +
        (timedAppendList (timedDrop k L).val (timedReplicate k defVal).val).steps ≤
        4 * W + 4 := by
      rw [hr2, ha2, hd1, List.length_drop, hL]; omega
    simp only [Timed.val_bind, Timed.steps_bind]
    refine ⟨by rw [ha1, hd1, hr1]; exact hlen, fun i hi => ?_, by omega⟩
    rw [ha1, hd1, hr1, getD_eq_getElem _ _ (by omega)]
    by_cases hil : i < W - k
    · have hin : 0 ≤ (i : ℤ) - d ∧ (i : ℤ) - d < W := by omega
      simp only [hin]
      rw [getD_eq_getElem _ _ (by omega),
        List.getElem_append_left (by simp [hL]; omega), List.getElem_drop]
      congr 1; omega
    · have hnot : ¬ (0 ≤ (i : ℤ) - d ∧ (i : ℤ) - d < W) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hL]; omega), List.getElem_replicate]

/-! ### 2D Boolean grid shift-and-OR operations -/

/-- Elementwise Boolean OR of two rows. -/
def orRow : List Bool → List Bool → Timed (List Bool)
  | [], _ => Timed.tick 1 []
  | _, [] => Timed.tick 1 []
  | a :: as, b :: bs => (orRow as bs).bind fun rest => Timed.tick 1 ((a || b) :: rest)

private theorem orRow_spec : ∀ (r₁ r₂ : List Bool), r₁.length = r₂.length →
    (orRow r₁ r₂).val.length = r₁.length ∧
    (∀ i < r₁.length, (orRow r₁ r₂).val.getD i false = (r₁.getD i false || r₂.getD i false)) ∧
    (orRow r₁ r₂).steps = r₁.length + 1
  | [], [], _ => by simp [orRow]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    rcases orRow_spec as bs (by omega) with ⟨h1, h2, h3⟩
    simp only [orRow, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
      List.length_cons]
    refine ⟨by omega, fun i hi => ?_, by omega⟩
    cases i with
    | zero => simp
    | succ i' => simpa using h2 i' (by omega)

/-- Horizontally shift every row in a grid by `dx`. -/
def shiftRowsHoriz (W : ℕ) (dx : ℤ) : List (List Bool) → Timed (List (List Bool))
  | [] => Timed.tick 1 []
  | row :: rest =>
    (shiftList W false dx row).bind fun srow =>
      (shiftRowsHoriz W dx rest).bind fun srest =>
        Timed.tick 1 (srow :: srest)

private theorem shiftRowsHoriz_spec (W : ℕ) (dx : ℤ) : ∀ (g : List (List Bool)),
    (∀ row ∈ g, row.length = W) →
    let res := shiftRowsHoriz W dx g
    res.val.length = g.length ∧
    (∀ row ∈ res.val, row.length = W) ∧
    (∀ r < g.length, ∀ c < W,
      gridGet res.val r c =
        if 0 ≤ (c : ℤ) - dx ∧ (c : ℤ) - dx < W then
          gridGet g r (c - dx).toNat
        else false) ∧
    res.steps ≤ g.length * (4 * W + 5) + 1
  | [], _ => by simp [shiftRowsHoriz]
  | row :: rest, hrow => by
    have hcur : row.length = W := hrow row (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.length = W := fun x hx => hrow x (List.mem_cons_of_mem _ hx)
    rcases shiftList_spec W false dx row hcur with ⟨hs1, hs2, hs3⟩
    rcases shiftRowsHoriz_spec W dx rest hrest with ⟨hr1, hr2, hr3, hr4⟩
    simp only [shiftRowsHoriz, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
      List.length_cons]
    refine ⟨by omega, ?_, ?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs1
      · exact hr2 x hx
    · intro r hr c hc
      cases r with
      | zero => simpa [gridGet] using hs2 c hc
      | succ r' => simpa [gridGet] using hr3 r' (by omega) c hc

/-- Elementwise Boolean OR of two `W`-wide grids. -/
def orGrid : List (List Bool) → List (List Bool) → Timed (List (List Bool))
  | [], _ => Timed.tick 1 []
  | _, [] => Timed.tick 1 []
  | r₁ :: g₁, r₂ :: g₂ =>
    (orRow r₁ r₂).bind fun r =>
      (orGrid g₁ g₂).bind fun rest =>
        Timed.tick 1 (r :: rest)

private theorem orGrid_spec (W : ℕ) : ∀ (g₁ g₂ : List (List Bool)),
    g₁.length = g₂.length →
    (∀ row ∈ g₁, row.length = W) → (∀ row ∈ g₂, row.length = W) →
    let res := orGrid g₁ g₂
    res.val.length = g₁.length ∧
    (∀ row ∈ res.val, row.length = W) ∧
    (∀ r < g₁.length, ∀ c < W,
      gridGet res.val r c = (gridGet g₁ r c || gridGet g₂ r c)) ∧
    res.steps ≤ g₁.length * (W + 2) + 1
  | [], [], _, _, _ => by simp [orGrid]
  | r₁ :: g₁, r₂ :: g₂, hlen, h1, h2 => by
    simp only [List.length_cons] at hlen
    have hr1 : r₁.length = W := h1 r₁ (List.mem_cons_self ..)
    have hr2 : r₂.length = W := h2 r₂ (List.mem_cons_self ..)
    rcases orRow_spec r₁ r₂ (by omega) with ⟨ho1, ho2, ho3⟩
    rcases orGrid_spec W g₁ g₂ (by omega) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) with ⟨hg1, hg2, hg3, hg4⟩
    simp only [orGrid, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
      List.length_cons]
    refine ⟨by omega, ?_, ?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hg2 x hx
    · intro r hr c hc
      cases r with
      | zero => simpa [gridGet] using ho2 c (by omega)
      | succ r' => simpa [gridGet] using hg3 r' (by omega) c hc

/-- Single DP transition on a `W × W` Boolean grid for vector `v = (dx, dy)`. -/
def stepGrid (W : ℕ) (v : GridPos) (g : List (List Bool)) : Timed (List (List Bool)) :=
  (timedReplicate W false).bind fun blank =>
    (shiftList W blank v.2 g).bind fun shY =>
      (shiftRowsHoriz W v.1 shY).bind fun shXY =>
        orGrid g shXY

private theorem stepGrid_spec (W : ℕ) (v : GridPos) (g : List (List Bool))
    (hg_len : g.length = W) (hg_row : ∀ row ∈ g, row.length = W) :
    let res := stepGrid W v g
    res.val.length = W ∧
    (∀ row ∈ res.val, row.length = W) ∧
    (∀ r < W, ∀ c < W,
      gridGet res.val r c = true ↔
        gridGet g r c = true ∨
        (0 ≤ (r : ℤ) - v.2 ∧ (r : ℤ) - v.2 < W ∧
         0 ≤ (c : ℤ) - v.1 ∧ (c : ℤ) - v.1 < W ∧
         gridGet g (r - v.2).toNat (c - v.1).toNat = true)) ∧
    res.steps ≤ 5 * W * W + 12 * W + 8 := by
  unfold stepGrid
  simp only [Timed.val_bind, Timed.steps_bind]
  rcases timedReplicate_spec W false with ⟨hb1, hb2⟩
  set blank := (timedReplicate W false).val
  have hblen : blank.length = W := by rw [hb1, List.length_replicate]
  rcases shiftList_spec W blank v.2 g hg_len with ⟨sy1, sy2, sy3⟩
  set shY := (shiftList W blank v.2 g).val
  have hshY_row : ∀ row ∈ shY, row.length = W := by
    intro row hrow
    rcases List.getElem_of_mem hrow with ⟨r, hr, rfl⟩
    have hr' : r < W := by omega
    have hget := sy2 r hr'
    rw [getD_eq_getElem _ _ hr] at hget
    rw [hget]
    split_ifs with hy
    · rw [getD_eq_getElem _ _ (by omega)]
      exact hg_row _ (List.getElem_mem _)
    · exact hblen
  rcases shiftRowsHoriz_spec W v.1 shY hshY_row with ⟨sx1, sx2, sx3, sx4⟩
  set shXY := (shiftRowsHoriz W v.1 shY).val
  rcases orGrid_spec W g shXY (by omega) hg_row sx2 with ⟨ho1, ho2, ho3, ho4⟩
  refine ⟨by omega, ho2, fun r hr c hc => ?_, ?_⟩
  · rw [ho3 r (by omega) c hc, Bool.or_eq_true, sx3 r (by omega) c hc]
    have hrow_shY : shY.getD r [] = shY.getD r blank := by
      rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]
    have hgrid_shY : ∀ c', c' < W → gridGet shY r c' =
        if 0 ≤ (r : ℤ) - v.2 ∧ (r : ℤ) - v.2 < W then
          gridGet g (r - v.2).toNat c'
        else false := by
      intro c' hc'
      unfold gridGet
      rw [hrow_shY, sy2 r hr]
      split_ifs with hy
      · rw [getD_eq_getElem g blank (by omega), getD_eq_getElem g [] (by omega)]
      · rw [hb1, getD_eq_getElem _ _ (by simp [hc']), List.getElem_replicate]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · split_ifs at h with hx
        right
        rw [hgrid_shY _ (by omega)] at h
        split_ifs at h with hy
        exact ⟨hy.1, hy.2, hx.1, hx.2, h⟩
    · rintro (h | ⟨hy1, hy2, hx1, hx2, h⟩)
      · exact Or.inl h
      · right
        have hx : 0 ≤ (c : ℤ) - v.1 ∧ (c : ℤ) - v.1 < W := ⟨hx1, hx2⟩
        have hy : 0 ≤ (r : ℤ) - v.2 ∧ (r : ℤ) - v.2 < W := ⟨hy1, hy2⟩
        simp only [hx]
        rw [hgrid_shY _ (by omega)]
        simp only [hy]
        exact h
  · have hmul1 : shY.length * (4 * W + 5) = 4 * (W * W) + 5 * W := by rw [sy1]; ring
    have hmul2 : g.length * (W + 2) = W * W + 2 * W := by rw [hg_len]; ring
    have h5 : 5 * W * W = 5 * (W * W) := by ring
    omega

/-- Construct the initial `(2R + 1) × (2R + 1)` grid with `true` solely at `(R, R)`. -/
def initGrid (R : ℕ) : Timed (List (List Bool)) :=
  (timedReplicate (2 * R + 1) false).bind fun blank =>
    (timedReplicate R false).bind fun half =>
      (timedAppendList half (true :: half)).bind fun midRow =>
        (timedReplicate R blank).bind fun halfRows =>
          timedAppendList halfRows (midRow :: halfRows)

private theorem initGrid_spec (R : ℕ) :
    let W := 2 * R + 1
    let res := initGrid R
    res.val.length = W ∧
    (∀ row ∈ res.val, row.length = W) ∧
    (∀ r < W, ∀ c < W, gridGet res.val r c = true ↔ r = R ∧ c = R) ∧
    res.steps ≤ 6 * R + 8 := by
  unfold initGrid
  simp only [Timed.val_bind, Timed.steps_bind]
  set W := 2 * R + 1
  rcases timedReplicate_spec W false with ⟨hb1, hb2⟩
  rcases timedReplicate_spec R false with ⟨hh1, hh2⟩
  set blank := (timedReplicate W false).val
  set half := (timedReplicate R false).val
  rcases timedAppendList_spec half (true :: half) with ⟨hm1, hm2⟩
  set midRow := (timedAppendList half (true :: half)).val
  rcases timedReplicate_spec R blank with ⟨hr1, hr2⟩
  set halfRows := (timedReplicate R blank).val
  rcases timedAppendList_spec halfRows (midRow :: halfRows) with ⟨hg1, hg2⟩
  have hmid_len : midRow.length = W := by rw [hm1, hh1]; simp [W]; omega
  have hbl_len : blank.length = W := by rw [hb1, List.length_replicate]
  have hgrid_len : (timedAppendList halfRows (midRow :: halfRows)).val.length = W := by
    rw [hg1, hr1]; simp [W]; omega
  refine ⟨hgrid_len, ?_, ?_, ?_⟩
  · intro row hrow
    rw [hg1, hr1, List.mem_append, List.mem_cons, List.mem_replicate] at hrow
    rcases hrow with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact hbl_len
    · exact hmid_len
    · exact hbl_len
  · intro r hr c hc
    unfold gridGet
    rw [getD_eq_getElem (timedAppendList halfRows (midRow :: halfRows)).val [] (by omega)]
    by_cases hrr : r = R
    · subst hrr
      have hrow : (timedAppendList halfRows (midRow :: halfRows)).val[r]'(by omega) = midRow := by
        have hlen_l : halfRows.length = r := by rw [hr1, List.length_replicate]
        have heq := congrArg (fun L => L.getD r []) hg1
        rw [getD_eq_getElem _ _ (by omega),
          getD_eq_getElem _ _ (by rw [← hg1]; omega),
          List.getElem_append_right (by omega)] at heq
        simpa [hlen_l] using heq
      rw [hrow, getD_eq_getElem _ _ (by omega)]
      by_cases hcc : c = r
      · subst hcc
        simp only [and_self, iff_true]
        have heq := congrArg (fun L => L.getD c false) hm1
        rw [getD_eq_getElem _ _ (by omega),
          getD_eq_getElem _ _ (by rw [← hm1]; omega),
          List.getElem_append_right (by rw [hh1, List.length_replicate])] at heq
        simpa [hh1] using heq
      · simp only [true_and, hcc, iff_false]
        have heq := congrArg (fun L => L.getD c false) hm1
        rw [getD_eq_getElem _ _ (by omega),
          getD_eq_getElem _ _ (by rw [← hm1]; omega)] at heq
        rw [heq]
        by_cases hlt : c < r
        · rw [List.getElem_append_left (by rw [hh1, List.length_replicate]; exact hlt)]
          simp only [hh1, List.getElem_replicate]; decide
        · rw [List.getElem_append_right (by rw [hh1, List.length_replicate]; omega)]
          have hpos : c - half.length = (c - r - 1) + 1 := by
            rw [hh1, List.length_replicate]; omega
          simp only [hpos]
          simp only [List.getElem_cons_succ, hh1, List.getElem_replicate]; decide
    · simp only [hrr, false_and, iff_false]
      have hrow : (timedAppendList halfRows (midRow :: halfRows)).val[r]'(by omega) = blank := by
        have hlen_l : halfRows.length = R := by rw [hr1, List.length_replicate]
        have heq := congrArg (fun L => L.getD r []) hg1
        rw [getD_eq_getElem _ _ (by omega),
          getD_eq_getElem _ _ (by rw [← hg1]; omega)] at heq
        rw [heq]
        by_cases hlt : r < R
        · rw [List.getElem_append_left (by omega)]
          simp only [hr1, List.getElem_replicate]
        · rw [List.getElem_append_right (by omega)]
          have hpos : r - halfRows.length = (r - R - 1) + 1 := by omega
          simp only [hpos]
          simp only [List.getElem_cons_succ, hr1, List.getElem_replicate]
      rw [hrow, getD_eq_getElem _ _ (by omega)]
      have heq := congrArg (fun L => L.getD c false) hb1
      rw [getD_eq_getElem _ _ (by omega),
        getD_eq_getElem _ _ (by rw [← hb1]; omega),
        List.getElem_replicate] at heq
      rw [heq]; decide
  · have h3 : (timedAppendList half (true :: half)).steps = R + 1 := by
      rw [hm2, hh1, List.length_replicate]
    have h5 : (timedAppendList halfRows (midRow :: halfRows)).steps = R + 1 := by
      rw [hg2, hr1, List.length_replicate]
    omega

/-- Fold `stepGrid` over a list of displacement vectors starting from a grid `g`. -/
def foldSubsetDP (W : ℕ) : List GridPos → List (List Bool) → Timed (List (List Bool))
  | [], g => Timed.tick 1 g
  | v :: vs, g => (stepGrid W v g).bind fun g' => foldSubsetDP W vs g'

private theorem sublist_sum_l1_le {sub vecs : List GridPos} (hsub : sub.Sublist vecs) :
    |(sub.map Prod.fst).sum| ≤ (vecs.map l1Norm).sum ∧
    |(sub.map Prod.snd).sum| ≤ (vecs.map l1Norm).sum := by
  have h1 : ∀ L : List GridPos,
      |(L.map Prod.fst).sum| ≤ (L.map l1Norm).sum ∧
      |(L.map Prod.snd).sum| ≤ (L.map l1Norm).sum := by
    intro L
    induction L with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, l1Norm_eq]
      rw [abs_le, abs_le] at ih ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hmono : (sub.map l1Norm).sum ≤ (vecs.map l1Norm).sum := by
    induction hsub with
    | slnil => simp
    | cons _ _ ih => simp; omega
    | cons_cons _ _ ih => simp; omega
  rcases h1 sub with ⟨ha, hb⟩
  exact ⟨le_trans ha (Int.ofNat_le.mpr hmono), le_trans hb (Int.ofNat_le.mpr hmono)⟩

/-- Run the 2D subset-sum DP on radius `R` over `vecs`. -/
def runSubsetDP (R : ℕ) (vecs : List GridPos) : Timed (List (List Bool)) :=
  (initGrid R).bind fun g0 => foldSubsetDP (2 * R + 1) vecs g0

private theorem foldSubsetDP_spec (R : ℕ) :
    ∀ (vecs : List GridPos) (g : List (List Bool)) (base : List GridPos),
      g.length = 2 * R + 1 → (∀ row ∈ g, row.length = 2 * R + 1) →
      (∀ r < 2 * R + 1, ∀ c < 2 * R + 1,
        gridGet g r c = true ↔
          ∃ sub : List GridPos, sub.Sublist base ∧
            (sub.map Prod.fst).sum = (c : ℤ) - R ∧ (sub.map Prod.snd).sum = (r : ℤ) - R) →
      (base.map l1Norm).sum + (vecs.map l1Norm).sum ≤ R →
      let res := foldSubsetDP (2 * R + 1) vecs g
      res.val.length = 2 * R + 1 ∧
      (∀ row ∈ res.val, row.length = 2 * R + 1) ∧
      (∀ r < 2 * R + 1, ∀ c < 2 * R + 1,
        gridGet res.val r c = true ↔
          ∃ sub : List GridPos, sub.Sublist (vecs.reverse ++ base) ∧
            (sub.map Prod.fst).sum = (c : ℤ) - R ∧ (sub.map Prod.snd).sum = (r : ℤ) - R) ∧
      res.steps ≤ vecs.length * (5 * (2 * R + 1) * (2 * R + 1) + 12 * (2 * R + 1) + 8) + 1
  | [], g, base, hgl, hgr, hge, _ => by
    simp only [foldSubsetDP, Timed.val_tick, Timed.steps_tick, List.reverse_nil, List.nil_append,
      List.length_nil, zero_mul, zero_add]
    exact ⟨hgl, hgr, hge, le_refl 1⟩
  | v :: vs, g, base, hgl, hgr, hge, hnorm => by
    simp only [List.map_cons, List.sum_cons] at hnorm
    rcases stepGrid_spec (2 * R + 1) v g hgl hgr with ⟨hs1, hs2, hs3, hs4⟩
    set g' := (stepGrid (2 * R + 1) v g).val
    have hg'_enc : ∀ r < 2 * R + 1, ∀ c < 2 * R + 1,
        gridGet g' r c = true ↔
          ∃ sub : List GridPos, sub.Sublist (v :: base) ∧
            (sub.map Prod.fst).sum = (c : ℤ) - R ∧ (sub.map Prod.snd).sum = (r : ℤ) - R := by
      intro r hr c hc
      rw [hs3 r hr c hc]
      constructor
      · rintro (h0 | ⟨hy1, hy2, hx1, hx2, h1⟩)
        · rcases (hge r hr c hc).mp h0 with ⟨sub, hsub, hx', hy'⟩
          exact ⟨sub, hsub.cons v, hx', hy'⟩
        · rcases (hge (r - v.2).toNat (by omega) (c - v.1).toNat (by omega)).mp h1 with
            ⟨sub, hsub, hx', hy'⟩
          refine ⟨v :: sub, hsub.cons_cons v, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons]; omega
      · rintro ⟨sub, hsub, hx', hy'⟩
        cases hsub with
        | cons _ hsub' =>
          exact Or.inl ((hge r hr c hc).mpr ⟨sub, hsub', hx', hy'⟩)
        | @cons_cons sub' _ _ hsub' =>
          simp only [List.map_cons, List.sum_cons] at hx' hy'
          have hbd := sublist_sum_l1_le hsub'
          rw [abs_le, abs_le] at hbd
          have hy1 : 0 ≤ (r : ℤ) - v.2 := by omega
          have hy2 : (r : ℤ) - v.2 < 2 * R + 1 := by omega
          have hx1 : 0 ≤ (c : ℤ) - v.1 := by omega
          have hx2 : (c : ℤ) - v.1 < 2 * R + 1 := by omega
          right
          exact ⟨hy1, hy2, hx1, hx2,
            (hge (r - v.2).toNat (by omega) (c - v.1).toNat (by omega)).mpr
              ⟨sub', hsub', by omega, by omega⟩⟩
    rcases foldSubsetDP_spec R vs g' (v :: base) hs1 hs2 hg'_enc
        (by simp only [List.map_cons, List.sum_cons]; omega) with ⟨hf1, hf2, hf3, hf4⟩
    unfold foldSubsetDP
    simp only [Timed.val_bind, Timed.steps_bind, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons]
    refine ⟨hf1, hf2, hf3, ?_⟩
    set C := 5 * (2 * R + 1) * (2 * R + 1) + 12 * (2 * R + 1) + 8
    have hmul : (vs.length + 1) * C = vs.length * C + C := by ring
    dsimp only [g'] at hf4
    omega

/-- Scan one row at grid coordinate `y` for a `true` cell satisfying `pred`. -/
def scanRow (R : ℕ) (y : ℤ) (pred : GridPos → Bool) : ℕ → List Bool → Timed Bool
  | _, [] => Timed.tick 1 false
  | c, b :: bs =>
    if b && pred ((c : ℤ) - R, y) then Timed.tick 1 true
    else (scanRow R y pred (c + 1) bs).charge 1

private theorem scanRow_spec (R : ℕ) (y : ℤ) (pred : GridPos → Bool) :
    ∀ (c0 : ℕ) (row : List Bool),
      ((scanRow R y pred c0 row).val = true ↔
        ∃ i < row.length, row.getD i false = true ∧ pred (((c0 + i : ℕ) : ℤ) - R, y) = true) ∧
      (scanRow R y pred c0 row).steps ≤ row.length + 1
  | _, [] => by simp [scanRow]
  | c0, b :: bs => by
    rcases scanRow_spec R y pred (c0 + 1) bs with ⟨hv, hs⟩
    unfold scanRow
    by_cases h : (b && pred ((c0 : ℤ) - R, y)) = true
    · simp only [h, ↓reduceIte, Timed.val_tick, Timed.steps_tick, List.length_cons, true_iff]
      rw [Bool.and_eq_true] at h
      exact ⟨⟨0, by omega, by simpa using h.1, by simpa using h.2⟩, by omega⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge,
        List.length_cons]
      refine ⟨?_, by omega⟩
      rw [hv]
      constructor
      · rintro ⟨i, hi, hb, hp⟩
        refine ⟨i + 1, by omega, by simpa using hb, ?_⟩
        have heq : (((c0 + (i + 1) : ℕ) : ℤ) - R) = (((c0 + 1 + i : ℕ) : ℤ) - R) := by
          push_cast; omega
        rw [heq]; exact hp
      · rintro ⟨i, hi, hb, hp⟩
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero] at hb hp
          exact absurd (by simp [hb, hp]) h
        | succ i' =>
          refine ⟨i', by omega, by simpa using hb, ?_⟩
          have heq : (((c0 + 1 + i' : ℕ) : ℤ) - R) = (((c0 + (i' + 1) : ℕ) : ℤ) - R) := by
            push_cast; omega
          rw [heq]; exact hp

/-- Scan all rows of a grid for a `true` cell satisfying `pred`. -/
def scanGridAux (R : ℕ) (pred : GridPos → Bool) : ℕ → List (List Bool) → Timed Bool
  | _, [] => Timed.tick 1 false
  | r, row :: rest =>
    (scanRow R ((r : ℤ) - R) pred 0 row).bind fun hit =>
      if hit then Timed.tick 1 true
      else (scanGridAux R pred (r + 1) rest).charge 1

private theorem scanGridAux_spec (R W : ℕ) (pred : GridPos → Bool) :
    ∀ (r0 : ℕ) (g : List (List Bool)), (∀ row ∈ g, row.length = W) →
      ((scanGridAux R pred r0 g).val = true ↔
        ∃ i < g.length, ∃ c < W,
          gridGet g i c = true ∧ pred ((c : ℤ) - R, ((r0 + i : ℕ) : ℤ) - R) = true) ∧
      (scanGridAux R pred r0 g).steps ≤ g.length * (W + 2) + 1
  | _, [], _ => by simp [scanGridAux]
  | r0, row :: rest, hrow => by
    have hcur : row.length = W := hrow row (List.mem_cons_self ..)
    rcases scanRow_spec R ((r0 : ℤ) - R) pred 0 row with ⟨hrv, hrs⟩
    rcases scanGridAux_spec R W pred (r0 + 1) rest
      (fun x hx => hrow x (List.mem_cons_of_mem _ hx)) with ⟨hgv, hgs⟩
    unfold scanGridAux
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hhit : (scanRow R ((r0 : ℤ) - R) pred 0 row).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases hrv.mp hhit with ⟨c, hc, hb, hp⟩
      refine ⟨⟨0, by omega, c, by omega, by simpa [gridGet] using hb, by simpa using hp⟩, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
      rw [hgv]
      constructor
      · rintro ⟨i, hi, c, hc, hb, hp⟩
        refine ⟨i + 1, by omega, c, hc, by simpa [gridGet] using hb, ?_⟩
        have heq : (((r0 + (i + 1) : ℕ) : ℤ) - R) = (((r0 + 1 + i : ℕ) : ℤ) - R) := by
          push_cast; omega
        rw [heq]; exact hp
      · rintro ⟨i, hi, c, hc, hb, hp⟩
        cases i with
        | zero =>
          have htrue := hrv.mpr ⟨c, by omega, by simpa [gridGet] using hb, by simpa using hp⟩
          rw [hhit] at htrue; cases htrue
        | succ i' =>
          refine ⟨i', by omega, c, hc, by simpa [gridGet] using hb, ?_⟩
          have heq : (((r0 + 1 + i' : ℕ) : ℤ) - R) = (((r0 + (i' + 1) : ℕ) : ℤ) - R) := by
            push_cast; omega
          rw [heq]; exact hp

/-- Full 2D subset-sum DP check: decides whether some sublist of `vecs` has sum satisfying
`pred`, in `O((|vecs| + 1) * (2R + 1)²)` unit-cost steps. -/
def subsetDPCheck (R : ℕ) (vecs : List GridPos) (pred : GridPos → Bool) : Timed Bool :=
  (runSubsetDP R vecs).bind fun g => scanGridAux R pred 0 g

/-- **Exact Specification of `subsetDPCheck`**:
whenever the Manhattan norms of `vecs` sum to at most `R`, `subsetDPCheck R vecs pred` decides
whether some sublist of `vecs` has vector sum satisfying `pred` in
`≤ (|vecs| + 1) * (10 * (2R + 1)² + 30 * (2R + 1) + 40)` unit-cost steps. -/
theorem subsetDPCheck_spec (R : ℕ) (vecs : List GridPos) (pred : GridPos → Bool)
    (hnorm : (vecs.map l1Norm).sum ≤ R) :
    ((subsetDPCheck R vecs pred).val = true ↔
      ∃ sub : List GridPos, sub.Sublist vecs ∧
        pred ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum) = true) ∧
    (subsetDPCheck R vecs pred).steps ≤
      (vecs.length + 1) * (10 * (2 * R + 1) ^ 2 + 30 * (2 * R + 1) + 40) := by
  rcases initGrid_spec R with ⟨hi1, hi2, hi3, hi4⟩
  have hbase : ∀ r < 2 * R + 1, ∀ c < 2 * R + 1,
      gridGet (initGrid R).val r c = true ↔
        ∃ sub : List GridPos, sub.Sublist [] ∧
          (sub.map Prod.fst).sum = (c : ℤ) - R ∧ (sub.map Prod.snd).sum = (r : ℤ) - R := by
    intro r hr c hc
    rw [hi3 r hr c hc]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], List.Sublist.slnil, by simp, by simp⟩
    · rintro ⟨sub, hsub, hx, hy⟩
      rw [List.sublist_nil] at hsub; subst hsub; simp at hx hy; omega
  rcases foldSubsetDP_spec R vecs (initGrid R).val [] hi1 hi2 hbase (by simpa using hnorm) with
    ⟨hd1, hd2, hd3, hd4⟩
  rcases scanGridAux_spec R (2 * R + 1) pred 0 (foldSubsetDP (2 * R + 1) vecs (initGrid R).val).val
    hd2 with ⟨hs1, hs2⟩
  unfold subsetDPCheck runSubsetDP
  simp only [Timed.val_bind, Timed.steps_bind]
  refine ⟨?_, ?_⟩
  · rw [hs1]
    constructor
    · rintro ⟨r, hr, c, hc, hcell, hp⟩
      rcases (hd3 r (by omega) c hc).mp hcell with ⟨sub, hsub, hx, hy⟩
      simp only [List.append_nil] at hsub
      have hrev : sub.reverse.Sublist vecs := by
        simpa using List.reverse_sublist.mpr hsub
      have hx' : (sub.reverse.map Prod.fst).sum = (c : ℤ) - R := by
        rw [List.map_reverse, List.sum_reverse, hx]
      have hy' : (sub.reverse.map Prod.snd).sum = (r : ℤ) - R := by
        rw [List.map_reverse, List.sum_reverse, hy]
      exact ⟨sub.reverse, hrev, by rw [hx', hy']; simpa using hp⟩
    · rintro ⟨sub, hsub, hp⟩
      have hbd := sublist_sum_l1_le hsub
      rw [abs_le, abs_le] at hbd
      set x := (sub.map Prod.fst).sum
      set y := (sub.map Prod.snd).sum
      have hr : (y + R).toNat < 2 * R + 1 := by omega
      have hc : (x + R).toNat < 2 * R + 1 := by omega
      refine ⟨(y + R).toNat, by omega, (x + R).toNat, hc, ?_, ?_⟩
      · refine (hd3 (y + R).toNat hr (x + R).toNat hc).mpr
          ⟨sub.reverse, by simpa using List.reverse_sublist.mpr hsub, ?_, ?_⟩
        · rw [List.map_reverse, List.sum_reverse]; omega
        · rw [List.map_reverse, List.sum_reverse]; omega
      · have hxc : (((x + R).toNat : ℤ) - R) = x := by omega
        have hyr : ((((0 + (y + R).toNat : ℕ) : ℤ)) - R) = y := by omega
        rw [hxc, hyr]; exact hp
  · set W := 2 * R + 1
    have hscan_len : (foldSubsetDP W vecs (initGrid R).val).val.length = W := hd1
    rw [hscan_len] at hs2
    have hsq : W ^ 2 = W * W := sq W
    have h5 : 5 * W * W = 5 * (W * W) := by ring
    have hmul : (vecs.length + 1) * (10 * W ^ 2 + 30 * W + 40) =
        vecs.length * (10 * W ^ 2 + 30 * W + 40) + (10 * W ^ 2 + 30 * W + 40) := by ring
    have hstep1 : vecs.length * (5 * W * W + 12 * W + 8) ≤
        vecs.length * (10 * W ^ 2 + 30 * W + 40) :=
      Nat.mul_le_mul_left _ (by rw [hsq, h5]; omega)
    have hstep2 : W * (W + 2) = W * W + 2 * W := by ring
    have hW_pos : 1 ≤ W := by omega
    have hW_le : W ≤ W * W := Nat.le_mul_self W
    omega

end

end Papers.arxiv_2305_01015
