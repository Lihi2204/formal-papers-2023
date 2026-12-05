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
public import Papers.arxiv_2305_01015.SegTree
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Red-Blue Rectangle Intersection Plane Sweep (`arXiv:2305.01015`, Section 3.1)

This module formalizes the `O(m (log m + log W))` plane-sweep algorithm `redBlueRectIntersect`
deciding whether any red `IntRect` intersects any blue `IntRect` using `mergeSort` and `SegTree`.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Plane-sweep red-blue rectangle intersection (`O(m (log m + log W))`) -/

/-- A vertical sweep-line event for a red or blue rectangle with `y`-interval in `[0, W]`. -/
@[ext]
structure SweepEvent where
  /-- Sweep-line `x`-coordinate. -/
  x : ℤ
  /-- `false` for left-endpoint start event, `true` for right-endpoint end event. -/
  isEnd : Bool
  /-- `false` for red rectangle, `true` for blue rectangle. -/
  isBlue : Bool
  /-- Shifted bottom `y`-coordinate in `[0, W]`. -/
  yMin : ℕ
  /-- Shifted top `y`-coordinate in `[0, W]`. -/
  yMax : ℕ
  /-- Unique index in the source color list. -/
  idx : ℕ
  deriving DecidableEq

/-- Lexicographic order on sweep events: increasing `x`, starts (`false`) before ends (`true`). -/
@[expose] def SweepEvent.le (a b : SweepEvent) : Bool :=
  decide (a.x < b.x ∨ (a.x = b.x ∧ (a.isEnd = false ∨ b.isEnd = true)))

private theorem sweepEvent_le_total (a b : SweepEvent) :
    a.le b = true ∨ b.le a = true := by
  unfold SweepEvent.le
  simp only [decide_eq_true_eq]
  cases ha : a.isEnd <;> cases hb : b.isEnd <;> simp <;> omega

private theorem sweepEvent_le_trans (a b c : SweepEvent)
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  unfold SweepEvent.le at h1 h2 ⊢
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1x, h1e⟩ <;> rcases h2 with h2 | ⟨h2x, h2e⟩
  · left; omega
  · left; omega
  · left; omega
  · right; refine ⟨by omega, ?_⟩
    cases ha : a.isEnd <;> cases hb : b.isEnd <;> cases hc : c.isEnd <;> simp_all

/-- Construct the list of start and end sweep events for one color list of rectangles, shifting `y`
by `yOff`. -/
@[expose] def buildColorEvents (yOff : ℤ) (isBlue : Bool) :
    ℕ → List IntRect → Timed (List SweepEvent)
  | _, [] => Timed.tick 1 []
  | i, r :: rest =>
    let y1 := (r.yMin - yOff).toNat
    let y2 := (r.yMax - yOff).toNat
    let eStart : SweepEvent := ⟨r.xMin, false, isBlue, y1, y2, i⟩
    let eEnd : SweepEvent := ⟨r.xMax, true, isBlue, y1, y2, i⟩
    Timed.charge 2 ((buildColorEvents yOff isBlue (i + 1) rest).map fun evs =>
      eStart :: eEnd :: evs)

private theorem buildColorEvents_spec (yOff : ℤ) (isBlue : Bool) :
    ∀ (k : ℕ) (L : List IntRect),
      (buildColorEvents yOff isBlue k L).val.length = 2 * L.length ∧
      (buildColorEvents yOff isBlue k L).steps ≤ 2 * L.length + 1 ∧
      (∀ e ∈ (buildColorEvents yOff isBlue k L).val,
        e.isBlue = isBlue ∧ k ≤ e.idx ∧ e.idx < k + L.length ∧
        ∃ h : e.idx - k < L.length,
          let r := L[e.idx - k]'h
          e.yMin = (r.yMin - yOff).toNat ∧ e.yMax = (r.yMax - yOff).toNat ∧
          ((e.isEnd = false ∧ e.x = r.xMin) ∨ (e.isEnd = true ∧ e.x = r.xMax))) ∧
      (∀ (j : ℕ) (hj : j < L.length),
        let r := L[j]'hj
        (⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, k + j⟩ :
          SweepEvent) ∈ (buildColorEvents yOff isBlue k L).val ∧
        (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, k + j⟩ :
          SweepEvent) ∈ (buildColorEvents yOff isBlue k L).val) ∧
      (buildColorEvents yOff isBlue k L).val.Nodup := by
  intro k L
  induction L generalizing k with
  | nil => simp [buildColorEvents]
  | cons r rest ih =>
    rcases ih (k + 1) with ⟨hlen, hst, hmem, hhas, hnd⟩
    unfold buildColorEvents
    simp only [Timed.val_charge, Timed.val_map, Timed.steps_charge, Timed.steps_map,
      List.length_cons]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · refine ⟨rfl, le_rfl, by dsimp; omega, by dsimp; omega, ?_⟩
        simp
      · refine ⟨rfl, le_rfl, by dsimp; omega, by dsimp; omega, ?_⟩
        simp
      · rcases hmem e he with ⟨hb, hk1, hk2, hlt, hy1, hy2, hx⟩
        refine ⟨hb, by omega, by omega, by omega, ?_⟩
        have hidx : e.idx - k = (e.idx - (k + 1)) + 1 := by omega
        simpa [hidx] using ⟨hy1, hy2, hx⟩
    · intro j hj
      cases j with
      | zero => simp
      | succ j' =>
        rcases hhas j' (by omega) with ⟨h1, h2⟩
        have hadd : k + 1 + j' = k + (j' + 1) := by omega
        rw [hadd] at h1 h2
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
    · simp only [List.nodup_cons, List.mem_cons]
      refine ⟨?_, ?_, hnd⟩
      · rintro (heq | he)
        · have := congrArg SweepEvent.isEnd heq; simp at this
        · have := (hmem _ he).2.1; dsimp only at this; omega
      · intro he
        have := (hmem _ he).2.1; dsimp only at this; omega

/-- Step-counted sweep loop over sorted `SweepEvent`s maintaining red and blue segment trees. -/
@[expose] def runSweep (d W : ℕ) :
    List SweepEvent → SegTree → SegTree → Timed Bool
  | [], _, _ => Timed.tick 1 false
  | e :: rest, tRed, tBlue =>
    match e.isEnd, e.isBlue with
    | false, false =>
      (SegTree.queryAnyPos d 0 W e.yMin e.yMax tBlue).bind fun hit =>
        if hit then Timed.tick 1 true
        else
          (SegTree.addInterval d 0 W e.yMin e.yMax tRed).bind fun tRed' =>
            Timed.charge 1 (runSweep d W rest tRed' tBlue)
    | false, true =>
      (SegTree.queryAnyPos d 0 W e.yMin e.yMax tRed).bind fun hit =>
        if hit then Timed.tick 1 true
        else
          (SegTree.addInterval d 0 W e.yMin e.yMax tBlue).bind fun tBlue' =>
            Timed.charge 1 (runSweep d W rest tRed tBlue')
    | true, false =>
      (SegTree.subInterval d 0 W e.yMin e.yMax tRed).bind fun tRed' =>
        Timed.charge 1 (runSweep d W rest tRed' tBlue)
    | true, true =>
      (SegTree.subInterval d 0 W e.yMin e.yMax tBlue).bind fun tBlue' =>
        Timed.charge 1 (runSweep d W rest tRed tBlue')

private theorem runSweep_steps_le (d W : ℕ) :
    ∀ (evs : List SweepEvent) (tRed tBlue : SegTree),
      (runSweep d W evs tRed tBlue).steps ≤ evs.length * (8 * d + 3) + 1 := by
  intro evs
  induction evs with
  | nil => intro _ _; simp [runSweep]
  | cons e rest ih =>
    intro tRed tBlue
    unfold runSweep
    cases he : e.isEnd <;> cases hb : e.isBlue
    · simp only [Timed.steps_bind, List.length_cons]
      have hq := queryAnyPos_steps_le d 0 W e.yMin e.yMax tBlue
      split_ifs
      · simp only [Timed.steps_tick]; nlinarith
      · simp only [Timed.steps_bind, Timed.steps_charge]
        have ha := addInterval_steps_le d 0 W e.yMin e.yMax tRed
        have hr := ih (SegTree.addInterval d 0 W e.yMin e.yMax tRed).val tBlue
        nlinarith
    · simp only [Timed.steps_bind, List.length_cons]
      have hq := queryAnyPos_steps_le d 0 W e.yMin e.yMax tRed
      split_ifs
      · simp only [Timed.steps_tick]; nlinarith
      · simp only [Timed.steps_bind, Timed.steps_charge]
        have ha := addInterval_steps_le d 0 W e.yMin e.yMax tBlue
        have hr := ih tRed (SegTree.addInterval d 0 W e.yMin e.yMax tBlue).val
        nlinarith
    · simp only [Timed.steps_bind, Timed.steps_charge, List.length_cons]
      have hs := subInterval_steps_le d 0 W e.yMin e.yMax tRed
      have hr := ih (SegTree.subInterval d 0 W e.yMin e.yMax tRed).val tBlue
      nlinarith
    · simp only [Timed.steps_bind, Timed.steps_charge, List.length_cons]
      have hs := subInterval_steps_le d 0 W e.yMin e.yMax tBlue
      have hr := ih tRed (SegTree.subInterval d 0 W e.yMin e.yMax tBlue).val
      nlinarith

/-- Step-counted append of two lists charging `xs.length + 1` steps. -/
@[expose] def timedAppend {α : Type*} : List α → List α → Timed (List α)
  | [], ys => Timed.tick 1 ys
  | x :: xs, ys => Timed.charge 1 ((timedAppend xs ys).map (x :: ·))

private theorem timedAppend_spec {α : Type*} (xs ys : List α) :
    (timedAppend xs ys).val = xs ++ ys ∧ (timedAppend xs ys).steps ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [timedAppend]
  | cons x xs ih =>
    simp only [timedAppend, Timed.val_charge, Timed.val_map, Timed.steps_charge, Timed.steps_map,
      List.cons_append, List.length_cons]
    exact ⟨congrArg (x :: ·) ih.1, by omega⟩

/-- **Red-Blue Rectangle Intersection Algorithm (`O(m (log m + log W))`)**:
decides whether any rectangle in `reds` intersects any rectangle in `blues`, assuming all
`y`-coordinates lie in `[yOff, yOff + W]`. -/
@[expose] def redBlueRectIntersect (yOff : ℤ) (W : ℕ) (reds blues : List IntRect) : Timed Bool :=
  (buildColorEvents yOff false 0 reds).bind fun rEvs =>
    (buildColorEvents yOff true 0 blues).bind fun bEvs =>
      (timedAppend rEvs bEvs).bind fun allEvs =>
        (mergeSort SweepEvent.le allEvs).bind fun sorted =>
          let d := Nat.clog 2 (W + 1)
          runSweep d W sorted .empty .empty

private def activeMultiset (yOff : ℤ) (isBlue : Bool) (L : List IntRect)
    (pref : List SweepEvent) : Multiset (ℕ × ℕ) :=
  ((List.finRange L.length).filter (fun i =>
    let r := L[i.1]'i.2
    let eStart : SweepEvent :=
      ⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩
    let eEnd : SweepEvent :=
      ⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩
    decide (eStart ∈ pref ∧ eEnd ∉ pref))).map (fun i =>
      let r := L[i.1]'i.2
      ((r.yMin - yOff).toNat, (r.yMax - yOff).toNat))

private theorem mem_activeMultiset_iff (yOff : ℤ) (isBlue : Bool) (L : List IntRect)
    (pref : List SweepEvent) (iv : ℕ × ℕ) :
    iv ∈ activeMultiset yOff isBlue L pref ↔
      ∃ (i : Fin L.length),
        let r := L[i.1]'i.2
        ((r.yMin - yOff).toNat, (r.yMax - yOff).toNat) = iv ∧
        (⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
          SweepEvent) ∈ pref ∧
        (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
          SweepEvent) ∉ pref := by
  unfold activeMultiset
  simp only [Multiset.mem_coe, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, rfl, h1, h2⟩
  · rintro ⟨i, rfl, h1, h2⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩

private theorem activeMultiset_cons_same_start (yOff : ℤ) (isBlue : Bool) (L : List IntRect)
    (pref : List SweepEvent) (i₀ : Fin L.length)
    (hnotS : (⟨(L[i₀.1]'i₀.2).xMin, false, isBlue, ((L[i₀.1]'i₀.2).yMin - yOff).toNat,
      ((L[i₀.1]'i₀.2).yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∉ pref)
    (hnotE : (⟨(L[i₀.1]'i₀.2).xMax, true, isBlue, ((L[i₀.1]'i₀.2).yMin - yOff).toNat,
      ((L[i₀.1]'i₀.2).yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∉ pref) :
    let r₀ := L[i₀.1]'i₀.2
    let e : SweepEvent :=
      ⟨r₀.xMin, false, isBlue, (r₀.yMin - yOff).toNat, (r₀.yMax - yOff).toNat, i₀.1⟩
    activeMultiset yOff isBlue L (e :: pref) =
      ((r₀.yMin - yOff).toNat, (r₀.yMax - yOff).toNat) ::ₘ
        activeMultiset yOff isBlue L pref := by
  intro r₀ e
  let P : Fin L.length → Bool := fun i =>
    let r := L[i.1]'i.2
    decide ((⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∈ pref ∧
      (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∉ pref)
  let Q : Fin L.length → Bool := fun i =>
    let r := L[i.1]'i.2
    decide ((⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∈ e :: pref ∧
      (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∉ e :: pref)
  have hQ_eq : ∀ i : Fin L.length, Q i = (decide (i = i₀) || P i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hne : (⟨r₀.xMax, true, isBlue, (r₀.yMin - yOff).toNat,
          (r₀.yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h => by
        have := congrArg SweepEvent.isEnd h; simp [e] at this
      simp [Q, P, e, r₀, hnotE]
    · have hne1 : (⟨(L[i.1]'i.2).xMin, false, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
          ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h => by
        have := congrArg SweepEvent.idx h; exact hi (Fin.ext this)
      have hne2 : (⟨(L[i.1]'i.2).xMax, true, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
          ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h => by
        have := congrArg SweepEvent.isEnd h; simp [e] at this
      simp [Q, P, hi, hne1, hne2]
  have hPi0 : P i₀ = false := by simp [P, hnotS]
  have hperm : ((List.finRange L.length).filter Q).Perm
      (i₀ :: (List.finRange L.length).filter P) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_cons.mpr ⟨by simp [hPi0], (List.nodup_finRange _).filter _⟩)).mpr fun i => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, hQ_eq i,
      Bool.or_eq_true, decide_eq_true_eq]
  change (Multiset.ofList (((List.finRange L.length).filter Q).map _)) = _
  rw [Multiset.coe_eq_coe.mpr (hperm.map _)]
  rfl

private theorem activeMultiset_cons_same_end (yOff : ℤ) (isBlue : Bool) (L : List IntRect)
    (pref : List SweepEvent) (i₀ : Fin L.length)
    (hmemS : (⟨(L[i₀.1]'i₀.2).xMin, false, isBlue, ((L[i₀.1]'i₀.2).yMin - yOff).toNat,
      ((L[i₀.1]'i₀.2).yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∈ pref)
    (hnotE : (⟨(L[i₀.1]'i₀.2).xMax, true, isBlue, ((L[i₀.1]'i₀.2).yMin - yOff).toNat,
      ((L[i₀.1]'i₀.2).yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∉ pref) :
    let r₀ := L[i₀.1]'i₀.2
    let e : SweepEvent :=
      ⟨r₀.xMax, true, isBlue, (r₀.yMin - yOff).toNat, (r₀.yMax - yOff).toNat, i₀.1⟩
    activeMultiset yOff isBlue L (e :: pref) =
      (activeMultiset yOff isBlue L pref).erase
        ((r₀.yMin - yOff).toNat, (r₀.yMax - yOff).toNat) := by
  intro r₀ e
  let P : Fin L.length → Bool := fun i =>
    let r := L[i.1]'i.2
    decide ((⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∈ pref ∧
      (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∉ pref)
  let Q : Fin L.length → Bool := fun i =>
    let r := L[i.1]'i.2
    decide ((⟨r.xMin, false, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∈ e :: pref ∧
      (⟨r.xMax, true, isBlue, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
        SweepEvent) ∉ e :: pref)
  have hQ_eq : ∀ i : Fin L.length, Q i = (decide (i ≠ i₀) && P i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [Q, e, r₀]
    · have hne1 : (⟨(L[i.1]'i.2).xMin, false, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
          ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h => by
        have := congrArg SweepEvent.isEnd h; simp [e] at this
      have hne2 : (⟨(L[i.1]'i.2).xMax, true, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
          ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h => by
        have := congrArg SweepEvent.idx h; exact hi (Fin.ext this)
      simp [Q, P, hi, hne1, hne2]
  have hPi0 : P i₀ = true := by simp [P, hmemS, hnotE]
  have hQi0 : Q i₀ = false := by simp [hQ_eq]
  have hperm : ((List.finRange L.length).filter P).Perm
      (i₀ :: (List.finRange L.length).filter Q) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_cons.mpr ⟨by simp [hQi0], (List.nodup_finRange _).filter _⟩)).mpr fun i => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, hQ_eq i,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hi : i = i₀
    · subst hi; simp [hPi0]
    · simp [hi]
  have hms : activeMultiset yOff isBlue L pref =
      ((r₀.yMin - yOff).toNat, (r₀.yMax - yOff).toNat) ::ₘ
        activeMultiset yOff isBlue L (e :: pref) := by
    change (Multiset.ofList (((List.finRange L.length).filter P).map _)) = _
    rw [Multiset.coe_eq_coe.mpr (hperm.map _)]
    rfl
  rw [hms, Multiset.erase_cons_head]

private theorem activeMultiset_cons_other (yOff : ℤ) (isBlue : Bool) (L : List IntRect)
    (pref : List SweepEvent) (e : SweepEvent) (hne : e.isBlue ≠ isBlue) :
    activeMultiset yOff isBlue L (e :: pref) = activeMultiset yOff isBlue L pref := by
  unfold activeMultiset
  congr 1
  congr 1
  refine List.filter_congr fun i _ => ?_
  have h1 : (⟨(L[i.1]'i.2).xMin, false, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
      ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h =>
    hne (congrArg SweepEvent.isBlue h).symm
  have h2 : (⟨(L[i.1]'i.2).xMax, true, isBlue, ((L[i.1]'i.2).yMin - yOff).toNat,
      ((L[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ≠ e := fun h =>
    hne (congrArg SweepEvent.isBlue h).symm
  simp [h1, h2]

private theorem y_overlap_shifted {yOff : ℤ} {W : ℕ} {r₁ r₂ : IntRect}
    (h1v : r₁.Valid) (h2v : r₂.Valid)
    (h1y : yOff ≤ r₁.yMin ∧ r₁.yMax ≤ yOff + W)
    (h2y : yOff ≤ r₂.yMin ∧ r₂.yMax ≤ yOff + W) :
    (∃ y : ℕ, max 0 (r₁.yMin - yOff).toNat ≤ y ∧ y ≤ min W (r₁.yMax - yOff).toNat ∧
      (r₂.yMin - yOff).toNat ≤ y ∧ y ≤ (r₂.yMax - yOff).toNat) ↔
      (r₁.yMin ≤ r₂.yMax ∧ r₂.yMin ≤ r₁.yMax) := by
  rcases h1v with ⟨_, h1vy⟩
  rcases h2v with ⟨_, h2vy⟩
  have h1a : (r₁.yMin - yOff).toNat ≤ (r₁.yMax - yOff).toNat := by omega
  have h1b : (r₁.yMax - yOff).toNat ≤ W := by omega
  have h2a : (r₂.yMin - yOff).toNat ≤ (r₂.yMax - yOff).toNat := by omega
  have h2b : (r₂.yMax - yOff).toNat ≤ W := by omega
  constructor
  · rintro ⟨y, hy1, hy2, hy3, hy4⟩
    have ha : (r₁.yMin - yOff).toNat ≤ y := le_trans (le_max_right _ _) hy1
    have hb : y ≤ (r₁.yMax - yOff).toNat := le_trans hy2 (min_le_right _ _)
    omega
  · intro h
    refine ⟨max (r₁.yMin - yOff).toNat (r₂.yMin - yOff).toNat, ?_, ?_, ?_, ?_⟩
    · exact max_le (Nat.zero_le _) (le_max_left _ _)
    · exact le_min (max_le (by omega) (by omega)) (max_le h1a (by omega))
    · exact le_max_right _ _
    · exact max_le (by omega) h2a

private def HasLaterCross (yOff : ℤ) (reds blues : List IntRect)
    (suff : List SweepEvent) : Prop :=
  ∃ (i : Fin reds.length) (j : Fin blues.length),
    let r := reds[i.1]'i.2
    let b := blues[j.1]'j.2
    r.Intersects b ∧
      ((⟨r.xMin, false, false, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩ :
          SweepEvent) ∈ suff ∨
       (⟨b.xMin, false, true, (b.yMin - yOff).toNat, (b.yMax - yOff).toNat, j.1⟩ :
          SweepEvent) ∈ suff)

private theorem runSweep_correct (yOff : ℤ) (W : ℕ) (reds blues : List IntRect)
    (hrv : ∀ r ∈ reds, r.Valid ∧ yOff ≤ r.yMin ∧ r.yMax ≤ yOff + W)
    (hbv : ∀ b ∈ blues, b.Valid ∧ yOff ≤ b.yMin ∧ b.yMax ≤ yOff + W)
    (sorted : List SweepEvent)
    (hperm : sorted.Perm ((buildColorEvents yOff false 0 reds).val ++
      (buildColorEvents yOff true 0 blues).val))
    (hsort : sorted.Pairwise (fun a b => a.le b = true)) :
    let d := Nat.clog 2 (W + 1)
    ∀ (suff pref : List SweepEvent) (tRed tBlue : SegTree),
      sorted = pref.reverse ++ suff →
      SegRep d 0 W (activeMultiset yOff false reds pref) tRed →
      SegRep d 0 W (activeMultiset yOff true blues pref) tBlue →
      ((runSweep d W suff tRed tBlue).val = true ↔ HasLaterCross yOff reds blues suff) := by
  intro d
  have hrc := buildColorEvents_spec yOff false 0 reds
  have hbc := buildColorEvents_spec yOff true 0 blues
  have hnd_all : ((buildColorEvents yOff false 0 reds).val ++
      (buildColorEvents yOff true 0 blues).val).Nodup := by
    rw [List.nodup_append]
    refine ⟨hrc.2.2.2.2, hbc.2.2.2.2, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := (hrc.2.2.1 a ha).1
    have h2 := (hbc.2.2.1 a hb).1
    rw [h1] at h2; cases h2
  have hnd_sorted : sorted.Nodup := (hperm.nodup_iff).mpr hnd_all
  have hpow : W - 0 + 1 ≤ 2 ^ d := by
    simpa [d] using Nat.le_pow_clog (by norm_num : 1 < 2) (W + 1)
  have hmem_red_start : ∀ i : Fin reds.length,
      (⟨(reds[i.1]'i.2).xMin, false, false, ((reds[i.1]'i.2).yMin - yOff).toNat,
        ((reds[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ∈ sorted := fun i =>
    hperm.mem_iff.mpr (List.mem_append_left _ (by simpa using (hrc.2.2.2.1 i.1 i.2).1))
  have hmem_red_end : ∀ i : Fin reds.length,
      (⟨(reds[i.1]'i.2).xMax, true, false, ((reds[i.1]'i.2).yMin - yOff).toNat,
        ((reds[i.1]'i.2).yMax - yOff).toNat, i.1⟩ : SweepEvent) ∈ sorted := fun i =>
    hperm.mem_iff.mpr (List.mem_append_left _ (by simpa using (hrc.2.2.2.1 i.1 i.2).2))
  have hmem_blue_start : ∀ j : Fin blues.length,
      (⟨(blues[j.1]'j.2).xMin, false, true, ((blues[j.1]'j.2).yMin - yOff).toNat,
        ((blues[j.1]'j.2).yMax - yOff).toNat, j.1⟩ : SweepEvent) ∈ sorted := fun j =>
    hperm.mem_iff.mpr (List.mem_append_right _ (by simpa using (hbc.2.2.2.1 j.1 j.2).1))
  have hmem_blue_end : ∀ j : Fin blues.length,
      (⟨(blues[j.1]'j.2).xMax, true, true, ((blues[j.1]'j.2).yMin - yOff).toNat,
        ((blues[j.1]'j.2).yMax - yOff).toNat, j.1⟩ : SweepEvent) ∈ sorted := fun j =>
    hperm.mem_iff.mpr (List.mem_append_right _ (by simpa using (hbc.2.2.2.1 j.1 j.2).2))
  intro suff
  induction suff with
  | nil =>
    intro pref tRed tBlue _ _ _
    simp [runSweep, HasLaterCross]
  | cons e rest ih =>
    intro pref tRed tBlue hsplit hrepR hrepB
    have hsplit' : sorted = (e :: pref).reverse ++ rest := by
      rw [hsplit, List.reverse_cons, List.append_assoc]; rfl
    have hnot_pref : e ∉ pref := by
      have hnd := hnd_sorted
      rw [hsplit, List.nodup_append] at hnd
      intro hep
      exact hnd.2.2 e (List.mem_reverse.mpr hep) e (List.mem_cons_self ..) rfl
    have hpref_le_e : ∀ a ∈ pref, a.le e = true := by
      intro a ha
      have hpw := hsort
      rw [hsplit, List.pairwise_append] at hpw
      exact hpw.2.2 a (List.mem_reverse.mpr ha) e (List.mem_cons_self ..)
    have he_le_rest : ∀ b ∈ rest, e.le b = true := by
      intro b hb
      have hpw := hsort
      rw [hsplit, List.pairwise_append] at hpw
      exact (List.pairwise_cons.mp hpw.2.1).1 b hb
    have he_mem : e ∈ (buildColorEvents yOff false 0 reds).val ∨
        e ∈ (buildColorEvents yOff true 0 blues).val :=
      List.mem_append.mp (hperm.mem_iff.mp (by rw [hsplit]; simp))
    cases hb_ev : e.isBlue with
    | false =>
      have he_r : e ∈ (buildColorEvents yOff false 0 reds).val :=
        he_mem.resolve_right fun hb => by
          have := (hbc.2.2.1 e hb).1; rw [hb_ev] at this; cases this
      rcases hrc.2.2.1 e he_r with ⟨_, _, hlt_r, hlt_r', hy1, hy2, hxcase⟩
      let i₀ : Fin reds.length := ⟨e.idx, by omega⟩
      set r₀ := reds[i₀.1]'i₀.2 with hr₀_def
      have hr₀_eq : reds[e.idx - 0]'hlt_r' = r₀ := by simp [r₀, i₀]
      rw [hr₀_eq] at hy1 hy2 hxcase
      have hr₀v := hrv r₀ (List.getElem_mem _)
      have hy_le : e.yMin ≤ e.yMax := by
        have := hr₀v.1.2; omega
      cases he_end : e.isEnd with
      | false =>
        have hex : e.x = r₀.xMin := by
          rcases hxcase with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · rw [he_end] at h; cases h
        have he_eq : e = ⟨r₀.xMin, false, false, (r₀.yMin - yOff).toNat,
            (r₀.yMax - yOff).toNat, i₀.1⟩ := by
          ext <;> simp [hex, he_end, hb_ev, hy1, hy2, i₀]
        have hnotE_r : (⟨r₀.xMax, true, false, (r₀.yMin - yOff).toNat,
            (r₀.yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∉ pref := by
          intro hmemE
          have hle := hpref_le_e _ hmemE
          simp [SweepEvent.le, hex, he_end] at hle
          have := hr₀v.1.1; omega
        have hq := segRep_queryAnyPos d 0 W e.yMin e.yMax _ tBlue (Nat.zero_le W) hpow hy_le hrepB
        unfold runSweep
        simp only [he_end, hb_ev, Timed.val_bind]
        cases hhit : (SegTree.queryAnyPos d 0 W e.yMin e.yMax tBlue).val with
        | true =>
          simp only [↓reduceIte, Timed.val_tick, true_iff]
          rcases hq.mp hhit with ⟨y, hy1', hy2', iv, hiv, hivy1, hivy2⟩
          rcases (mem_activeMultiset_iff yOff true blues pref iv).mp hiv with
            ⟨j₀, rfl, hBS, hBEnot⟩
          set b₀ := blues[j₀.1]'j₀.2 with hb₀_def
          have hb₀v := hbv b₀ (List.getElem_mem _)
          have hle1 := hpref_le_e _ hBS
          have hBE_rest : (⟨b₀.xMax, true, true, (b₀.yMin - yOff).toNat,
              (b₀.yMax - yOff).toNat, j₀.1⟩ : SweepEvent) ∈ rest := by
            have hm := hmem_blue_end j₀
            rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
            rcases hm with hp | heq | hr
            · exact absurd hp hBEnot
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact hr
          have hle2 := he_le_rest _ hBE_rest
          unfold SweepEvent.le at hle1 hle2
          simp only [decide_eq_true_eq, hex, he_end] at hle1 hle2
          have hyov : r₀.yMin ≤ b₀.yMax ∧ b₀.yMin ≤ r₀.yMax :=
            (y_overlap_shifted hr₀v.1 hb₀v.1 hr₀v.2 hb₀v.2).mp
              ⟨y, by simpa [hy1] using hy1', by simpa [hy2] using hy2',
                hivy1, hivy2⟩
          refine ⟨i₀, j₀, ⟨?_, ?_, hyov.1, hyov.2⟩, Or.inl (he_eq ▸ List.mem_cons_self ..)⟩
          · change r₀.xMin ≤ b₀.xMax; omega
          · change b₀.xMin ≤ r₀.xMax; have := hr₀v.1.1; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.val_charge]
          have hrepR' : SegRep d 0 W (activeMultiset yOff false reds (e :: pref))
              (SegTree.addInterval d 0 W e.yMin e.yMax tRed).val := by
            have hact := activeMultiset_cons_same_start yOff false reds pref i₀
              (he_eq ▸ hnot_pref) hnotE_r
            dsimp only at hact
            rw [he_eq, hact]
            have hadd := segRep_addInterval d 0 W e.yMin e.yMax _ tRed (Nat.zero_le W) hrepR
            simpa [hy1, hy2] using hadd
          have hrepB' : SegRep d 0 W (activeMultiset yOff true blues (e :: pref)) tBlue := by
            rw [activeMultiset_cons_other yOff true blues pref e (by simp [hb_ev])]
            exact hrepB
          rw [ih (e :: pref) _ tBlue hsplit' hrepR' hrepB']
          constructor
          · rintro ⟨i, j, hint, h | h⟩
            · exact ⟨i, j, hint, Or.inl (List.mem_cons_of_mem _ h)⟩
            · exact ⟨i, j, hint, Or.inr (List.mem_cons_of_mem _ h)⟩
          · rintro ⟨i, j, hint, h | h⟩
            · simp only [List.mem_cons] at h
              rcases h with heq | h
              · have hi_eq : i = i₀ := Fin.ext (by
                  simpa using congrArg SweepEvent.idx heq)
                subst hi_eq
                set b := blues[j.1]'j.2
                have hbvj := hbv b (List.getElem_mem _)
                let eBS : SweepEvent :=
                  ⟨b.xMin, false, true, (b.yMin - yOff).toNat, (b.yMax - yOff).toNat, j.1⟩
                by_cases hbr : eBS ∈ rest
                · exact ⟨i₀, j, hint, Or.inr hbr⟩
                · exfalso
                  have hBS_pref : eBS ∈ pref := by
                    have hm := hmem_blue_start j
                    rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
                    rcases hm with hp | heq' | hr
                    · exact hp
                    · have := congrArg SweepEvent.isBlue heq'; simp [hb_ev] at this
                    · exact absurd hr hbr
                  have hBE_not_pref : (⟨b.xMax, true, true, (b.yMin - yOff).toNat,
                      (b.yMax - yOff).toNat, j.1⟩ : SweepEvent) ∉ pref := by
                    intro hmemE
                    have hle := hpref_le_e _ hmemE
                    simp [SweepEvent.le, hex, he_end] at hle
                    have hix : r₀.xMin ≤ b.xMax := hint.1
                    omega
                  have hiv_mem : ((b.yMin - yOff).toNat, (b.yMax - yOff).toNat) ∈
                      activeMultiset yOff true blues pref :=
                    (mem_activeMultiset_iff yOff true blues pref _).mpr
                      ⟨j, rfl, hBS_pref, hBE_not_pref⟩
                  rcases (y_overlap_shifted hr₀v.1 hbvj.1 hr₀v.2 hbvj.2).mpr
                      ⟨hint.2.2.1, hint.2.2.2⟩ with ⟨y, hy1', hy2', h3, h4⟩
                  have htrue : (SegTree.queryAnyPos d 0 W e.yMin e.yMax tBlue).val = true :=
                    hq.mpr ⟨y, by simpa [hy1] using hy1',
                      by simpa [hy2] using hy2', _, hiv_mem, h3, h4⟩
                  rw [hhit] at htrue; cases htrue
              · exact ⟨i, j, hint, Or.inl h⟩
            · simp only [List.mem_cons] at h
              rcases h with heq | h
              · have := congrArg SweepEvent.isBlue heq; simp [hb_ev] at this
              · exact ⟨i, j, hint, Or.inr h⟩
      | true =>
        have hex : e.x = r₀.xMax := by
          rcases hxcase with ⟨h, _⟩ | ⟨_, h⟩
          · rw [he_end] at h; cases h
          · exact h
        have he_eq : e = ⟨r₀.xMax, true, false, (r₀.yMin - yOff).toNat,
            (r₀.yMax - yOff).toNat, i₀.1⟩ := by
          ext <;> simp [hex, he_end, hb_ev, hy1, hy2, i₀]
        have hmemS_r : (⟨r₀.xMin, false, false, (r₀.yMin - yOff).toNat,
            (r₀.yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∈ pref := by
          have hm := hmem_red_start i₀
          rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
          rcases hm with hp | heq | hr
          · exact hp
          · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
          · exfalso
            have hle := he_le_rest _ hr
            simp [SweepEvent.le, hex, he_end, ← hr₀_def] at hle
            have := hr₀v.1.1; omega
        have hiv_mem : (e.yMin, e.yMax) ∈ activeMultiset yOff false reds pref :=
          (mem_activeMultiset_iff yOff false reds pref _).mpr
            ⟨i₀, by ext <;> simp [hy1, hy2, hr₀_def], hmemS_r, he_eq ▸ hnot_pref⟩
        have hrepR' : SegRep d 0 W (activeMultiset yOff false reds (e :: pref))
            (SegTree.subInterval d 0 W e.yMin e.yMax tRed).val := by
          have hact := activeMultiset_cons_same_end yOff false reds pref i₀ hmemS_r
            (he_eq ▸ hnot_pref)
          dsimp only at hact
          rw [he_eq, hact]
          have hsub := segRep_subInterval d 0 W e.yMin e.yMax _ tRed (Nat.zero_le W) hiv_mem hrepR
          simpa [hy1, hy2] using hsub
        have hrepB' : SegRep d 0 W (activeMultiset yOff true blues (e :: pref)) tBlue := by
          rw [activeMultiset_cons_other yOff true blues pref e (by simp [hb_ev])]
          exact hrepB
        unfold runSweep
        simp only [he_end, hb_ev, Timed.val_bind, Timed.val_charge]
        rw [ih (e :: pref) _ tBlue hsplit' hrepR' hrepB']
        constructor
        · rintro ⟨i, j, hint, h | h⟩
          · exact ⟨i, j, hint, Or.inl (List.mem_cons_of_mem _ h)⟩
          · exact ⟨i, j, hint, Or.inr (List.mem_cons_of_mem _ h)⟩
        · rintro ⟨i, j, hint, h | h⟩
          · simp only [List.mem_cons] at h
            rcases h with heq | h
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact ⟨i, j, hint, Or.inl h⟩
          · simp only [List.mem_cons] at h
            rcases h with heq | h
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact ⟨i, j, hint, Or.inr h⟩
    | true =>
      have he_b : e ∈ (buildColorEvents yOff true 0 blues).val :=
        he_mem.resolve_left fun hr => by
          have := (hrc.2.2.1 e hr).1; rw [hb_ev] at this; cases this
      rcases hbc.2.2.1 e he_b with ⟨_, _, hlt_b, hlt_b', hy1, hy2, hxcase⟩
      let j₀ : Fin blues.length := ⟨e.idx, by omega⟩
      set b₀ := blues[j₀.1]'j₀.2 with hb₀_def
      have hb₀_eq : blues[e.idx - 0]'hlt_b' = b₀ := by simp [b₀, j₀]
      rw [hb₀_eq] at hy1 hy2 hxcase
      have hb₀v := hbv b₀ (List.getElem_mem _)
      have hy_le : e.yMin ≤ e.yMax := by
        have := hb₀v.1.2; omega
      cases he_end : e.isEnd with
      | false =>
        have hex : e.x = b₀.xMin := by
          rcases hxcase with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · rw [he_end] at h; cases h
        have he_eq : e = ⟨b₀.xMin, false, true, (b₀.yMin - yOff).toNat,
            (b₀.yMax - yOff).toNat, j₀.1⟩ := by
          ext <;> simp [hex, he_end, hb_ev, hy1, hy2, j₀]
        have hnotE_b : (⟨b₀.xMax, true, true, (b₀.yMin - yOff).toNat,
            (b₀.yMax - yOff).toNat, j₀.1⟩ : SweepEvent) ∉ pref := by
          intro hmemE
          have hle := hpref_le_e _ hmemE
          simp [SweepEvent.le, hex, he_end] at hle
          have := hb₀v.1.1; omega
        have hq := segRep_queryAnyPos d 0 W e.yMin e.yMax _ tRed (Nat.zero_le W) hpow hy_le hrepR
        unfold runSweep
        simp only [he_end, hb_ev, Timed.val_bind]
        cases hhit : (SegTree.queryAnyPos d 0 W e.yMin e.yMax tRed).val with
        | true =>
          simp only [↓reduceIte, Timed.val_tick, true_iff]
          rcases hq.mp hhit with ⟨y, hy1', hy2', iv, hiv, hivy1, hivy2⟩
          rcases (mem_activeMultiset_iff yOff false reds pref iv).mp hiv with
            ⟨i₀, rfl, hRS, hREnot⟩
          set r₀ := reds[i₀.1]'i₀.2 with hr₀_def
          have hr₀v := hrv r₀ (List.getElem_mem _)
          have hle1 := hpref_le_e _ hRS
          have hRE_rest : (⟨r₀.xMax, true, false, (r₀.yMin - yOff).toNat,
              (r₀.yMax - yOff).toNat, i₀.1⟩ : SweepEvent) ∈ rest := by
            have hm := hmem_red_end i₀
            rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
            rcases hm with hp | heq | hr
            · exact absurd hp hREnot
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact hr
          have hle2 := he_le_rest _ hRE_rest
          unfold SweepEvent.le at hle1 hle2
          simp only [decide_eq_true_eq, hex, he_end] at hle1 hle2
          have hyov : b₀.yMin ≤ r₀.yMax ∧ r₀.yMin ≤ b₀.yMax :=
            (y_overlap_shifted hb₀v.1 hr₀v.1 hb₀v.2 hr₀v.2).mp
              ⟨y, by simpa [hy1] using hy1', by simpa [hy2] using hy2',
                hivy1, hivy2⟩
          refine ⟨i₀, j₀, ⟨?_, ?_, hyov.2, hyov.1⟩, Or.inr (he_eq ▸ List.mem_cons_self ..)⟩
          · change r₀.xMin ≤ b₀.xMax; have := hb₀v.1.1; omega
          · change b₀.xMin ≤ r₀.xMax; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.val_charge]
          have hrepB' : SegRep d 0 W (activeMultiset yOff true blues (e :: pref))
              (SegTree.addInterval d 0 W e.yMin e.yMax tBlue).val := by
            have hact := activeMultiset_cons_same_start yOff true blues pref j₀
              (he_eq ▸ hnot_pref) hnotE_b
            dsimp only at hact
            rw [he_eq, hact]
            have hadd := segRep_addInterval d 0 W e.yMin e.yMax _ tBlue (Nat.zero_le W) hrepB
            simpa [hy1, hy2] using hadd
          have hrepR' : SegRep d 0 W (activeMultiset yOff false reds (e :: pref)) tRed := by
            rw [activeMultiset_cons_other yOff false reds pref e (by simp [hb_ev])]
            exact hrepR
          rw [ih (e :: pref) tRed _ hsplit' hrepR' hrepB']
          constructor
          · rintro ⟨i, j, hint, h | h⟩
            · exact ⟨i, j, hint, Or.inl (List.mem_cons_of_mem _ h)⟩
            · exact ⟨i, j, hint, Or.inr (List.mem_cons_of_mem _ h)⟩
          · rintro ⟨i, j, hint, h | h⟩
            · simp only [List.mem_cons] at h
              rcases h with heq | h
              · have := congrArg SweepEvent.isBlue heq; simp [hb_ev] at this
              · exact ⟨i, j, hint, Or.inl h⟩
            · simp only [List.mem_cons] at h
              rcases h with heq | h
              · have hj_eq : j = j₀ := Fin.ext (by
                  simpa using congrArg SweepEvent.idx heq)
                subst hj_eq
                set r := reds[i.1]'i.2
                have hrvi := hrv r (List.getElem_mem _)
                let eRS : SweepEvent :=
                  ⟨r.xMin, false, false, (r.yMin - yOff).toNat, (r.yMax - yOff).toNat, i.1⟩
                by_cases hrr : eRS ∈ rest
                · exact ⟨i, j₀, hint, Or.inl hrr⟩
                · exfalso
                  have hRS_pref : eRS ∈ pref := by
                    have hm := hmem_red_start i
                    rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
                    rcases hm with hp | heq' | hr
                    · exact hp
                    · have := congrArg SweepEvent.isBlue heq'; simp [hb_ev] at this
                    · exact absurd hr hrr
                  have hRE_not_pref : (⟨r.xMax, true, false, (r.yMin - yOff).toNat,
                      (r.yMax - yOff).toNat, i.1⟩ : SweepEvent) ∉ pref := by
                    intro hmemE
                    have hle := hpref_le_e _ hmemE
                    simp [SweepEvent.le, hex, he_end] at hle
                    have hjx : b₀.xMin ≤ r.xMax := hint.2.1
                    omega
                  have hiv_mem : ((r.yMin - yOff).toNat, (r.yMax - yOff).toNat) ∈
                      activeMultiset yOff false reds pref :=
                    (mem_activeMultiset_iff yOff false reds pref _).mpr
                      ⟨i, rfl, hRS_pref, hRE_not_pref⟩
                  rcases (y_overlap_shifted hb₀v.1 hrvi.1 hb₀v.2 hrvi.2).mpr
                      ⟨hint.2.2.2, hint.2.2.1⟩ with ⟨y, hy1', hy2', h3, h4⟩
                  have htrue : (SegTree.queryAnyPos d 0 W e.yMin e.yMax tRed).val = true :=
                    hq.mpr ⟨y, by simpa [hy1] using hy1',
                      by simpa [hy2] using hy2', _, hiv_mem, h3, h4⟩
                  rw [hhit] at htrue; cases htrue
              · exact ⟨i, j, hint, Or.inr h⟩
      | true =>
        have hex : e.x = b₀.xMax := by
          rcases hxcase with ⟨h, _⟩ | ⟨_, h⟩
          · rw [he_end] at h; cases h
          · exact h
        have he_eq : e = ⟨b₀.xMax, true, true, (b₀.yMin - yOff).toNat,
            (b₀.yMax - yOff).toNat, j₀.1⟩ := by
          ext <;> simp [hex, he_end, hb_ev, hy1, hy2, j₀]
        have hmemS_b : (⟨b₀.xMin, false, true, (b₀.yMin - yOff).toNat,
            (b₀.yMax - yOff).toNat, j₀.1⟩ : SweepEvent) ∈ pref := by
          have hm := hmem_blue_start j₀
          rw [hsplit, List.mem_append, List.mem_reverse, List.mem_cons] at hm
          rcases hm with hp | heq | hr
          · exact hp
          · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
          · exfalso
            have hle := he_le_rest _ hr
            simp [SweepEvent.le, hex, he_end, ← hb₀_def] at hle
            have := hb₀v.1.1; omega
        have hiv_mem : (e.yMin, e.yMax) ∈ activeMultiset yOff true blues pref :=
          (mem_activeMultiset_iff yOff true blues pref _).mpr
            ⟨j₀, by ext <;> simp [hy1, hy2, hb₀_def], hmemS_b, he_eq ▸ hnot_pref⟩
        have hrepB' : SegRep d 0 W (activeMultiset yOff true blues (e :: pref))
            (SegTree.subInterval d 0 W e.yMin e.yMax tBlue).val := by
          have hact := activeMultiset_cons_same_end yOff true blues pref j₀ hmemS_b
            (he_eq ▸ hnot_pref)
          dsimp only at hact
          rw [he_eq, hact]
          have hsub := segRep_subInterval d 0 W e.yMin e.yMax _ tBlue (Nat.zero_le W) hiv_mem hrepB
          simpa [hy1, hy2] using hsub
        have hrepR' : SegRep d 0 W (activeMultiset yOff false reds (e :: pref)) tRed := by
          rw [activeMultiset_cons_other yOff false reds pref e (by simp [hb_ev])]
          exact hrepR
        unfold runSweep
        simp only [he_end, hb_ev, Timed.val_bind, Timed.val_charge]
        rw [ih (e :: pref) tRed _ hsplit' hrepR' hrepB']
        constructor
        · rintro ⟨i, j, hint, h | h⟩
          · exact ⟨i, j, hint, Or.inl (List.mem_cons_of_mem _ h)⟩
          · exact ⟨i, j, hint, Or.inr (List.mem_cons_of_mem _ h)⟩
        · rintro ⟨i, j, hint, h | h⟩
          · simp only [List.mem_cons] at h
            rcases h with heq | h
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact ⟨i, j, hint, Or.inl h⟩
          · simp only [List.mem_cons] at h
            rcases h with heq | h
            · have := congrArg SweepEvent.isEnd heq; simp [he_end] at this
            · exact ⟨i, j, hint, Or.inr h⟩

/-- **Exact Specification of `redBlueRectIntersect`**:
for any lists `reds`, `blues` of valid integer rectangles whose `y`-coordinates lie in
`[yOff, yOff + W]`, `redBlueRectIntersect yOff W reds blues` decides whether some red rectangle
intersects some blue rectangle in `O(m (log m + log W))` steps (`m = |reds| + |blues|`). -/
theorem redBlueRectIntersect_spec (yOff : ℤ) (W : ℕ) (reds blues : List IntRect)
    (hrv : ∀ r ∈ reds, r.Valid ∧ yOff ≤ r.yMin ∧ r.yMax ≤ yOff + W)
    (hbv : ∀ b ∈ blues, b.Valid ∧ yOff ≤ b.yMin ∧ b.yMax ≤ yOff + W) :
    let m := reds.length + blues.length
    ((redBlueRectIntersect yOff W reds blues).val = true ↔
      ∃ r ∈ reds, ∃ b ∈ blues, r.Intersects b) ∧
    (redBlueRectIntersect yOff W reds blues).steps ≤
      8 * m * (Nat.log 2 (2 * m + 1) + 2) + 2 * m * (8 * Nat.clog 2 (W + 1) + 6) + 10 := by
  have hrc := buildColorEvents_spec yOff false 0 reds
  have hbc := buildColorEvents_spec yOff true 0 blues
  have happ := timedAppend_spec (buildColorEvents yOff false 0 reds).val
    (buildColorEvents yOff true 0 blues).val
  set allEvs := (timedAppend (buildColorEvents yOff false 0 reds).val
    (buildColorEvents yOff true 0 blues).val).val
  have hall_eq : allEvs = (buildColorEvents yOff false 0 reds).val ++
      (buildColorEvents yOff true 0 blues).val := happ.1
  have hall_len : allEvs.length = 2 * (reds.length + blues.length) := by
    rw [hall_eq, List.length_append, hrc.1, hbc.1]; omega
  rcases mergeSort_spec SweepEvent.le sweepEvent_le_total sweepEvent_le_trans allEvs with
    ⟨hperm_all, hsort, hsort_steps⟩
  set sorted := (mergeSort SweepEvent.le allEvs).val
  have hperm : sorted.Perm ((buildColorEvents yOff false 0 reds).val ++
      (buildColorEvents yOff true 0 blues).val) := hall_eq ▸ hperm_all
  have hsorted_len : sorted.length = 2 * (reds.length + blues.length) := by
    rw [hperm_all.length_eq, hall_len]
  have hactR0 : activeMultiset yOff false reds [] = 0 := by simp [activeMultiset]
  have hactB0 : activeMultiset yOff true blues [] = 0 := by simp [activeMultiset]
  have hsw_corr := runSweep_correct yOff W reds blues hrv hbv sorted hperm hsort sorted []
    .empty .empty (by simp) (hactR0 ▸ segRep_empty _ 0 W) (hactB0 ▸ segRep_empty _ 0 W)
  have hsw_steps := runSweep_steps_le (Nat.clog 2 (W + 1)) W sorted .empty .empty
  unfold redBlueRectIntersect
  simp only [Timed.val_bind, Timed.steps_bind]
  refine ⟨?_, ?_⟩
  · change (runSweep (Nat.clog 2 (W + 1)) W sorted .empty .empty).val = true ↔ _
    rw [hsw_corr]
    constructor
    · rintro ⟨i, j, hint, _⟩
      exact ⟨reds[i.1]'i.2, List.getElem_mem _, blues[j.1]'j.2, List.getElem_mem _, hint⟩
    · rintro ⟨r, hr, b, hb, hint⟩
      rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
      refine ⟨⟨i, hi⟩, ⟨j, hj⟩, hint, Or.inl ?_⟩
      exact hperm.mem_iff.mpr (List.mem_append_left _ (by simpa using (hrc.2.2.2.1 i hi).1))
  · change (buildColorEvents yOff false 0 reds).steps +
        ((buildColorEvents yOff true 0 blues).steps +
          ((timedAppend (buildColorEvents yOff false 0 reds).val
              (buildColorEvents yOff true 0 blues).val).steps +
            ((mergeSort SweepEvent.le allEvs).steps +
              (runSweep (Nat.clog 2 (W + 1)) W sorted .empty .empty).steps))) ≤ _
    rw [hall_len] at hsort_steps
    rw [hsorted_len] at hsw_steps
    have h1 := hrc.2.1
    have h2 := hbc.2.1
    have h3 : (timedAppend (buildColorEvents yOff false 0 reds).val
        (buildColorEvents yOff true 0 blues).val).steps ≤ 2 * reds.length + 1 := by
      rw [← hrc.1]; exact happ.2
    nlinarith

end

end Papers.arxiv_2305_01015
