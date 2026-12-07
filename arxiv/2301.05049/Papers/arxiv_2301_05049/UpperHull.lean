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

public import Papers.arxiv_2301_05049.Reflection
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Convex Hulls of 1.5D Terrain Subchains

This module implements Andrew's monotone chain (`Terrain.upperHull`) on any vertex range `[lo, hi]`
of a 1.5D terrain in `Cslib.Algorithms.Lean.TimeM ℕ`, establishing its linear time bound,
strictly decreasing edge slopes, dual half-plane dominance, and `O(1)` unimodal tangent queries on
any contiguous subchain.

## Main definitions

* `Terrain.isNonConcaveTurn`, `Terrain.hullPush`, `Terrain.upperHull`: linear-time upper convex
  hull of terrain vertices in `[lo, hi]`.

## Main results

* `Terrain.upperHull_time_le`: Andrew's monotone chain runs in `≤ 3 * (hi - lo) + 2` ticks.
* `Terrain.upperHull_spec`: endpoints `lo`/`hi`, strictly increasing indices, strictly decreasing
  slopes.
* `Terrain.upperHull_dominance_lt`, `Terrain.upperHull_dominance_le`,
  `Terrain.hull_subchain_dominance`: half-plane dominance over `[lo, hi]` and subchains.
* `Terrain.concave_subchain_max`: on any subchain `[p, q]`, `y - a * x` achieves its maximum at
  `max p (min q t*)`, where `t*` is the slope split index of `a`.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

/-! ### Part 1: Andrew's Monotone Chain for Upper Convex Hulls -/

namespace Terrain

variable {n : ℕ}

/-- Cross-product test: true iff `v_a → v_b → v_p` is NOT a strict right turn, i.e., `v_b` lies on
or below the chord from `v_a` to `v_p` (`slope(a, b) ≤ slope(b, p)`). -/
noncomputable def isNonConcaveTurn (T : Terrain n) (a b p : Fin n) : Bool := by
  classical
  exact decide ((T.y b - T.y a) * (T.x p - T.x b) ≤ (T.y p - T.y b) * (T.x b - T.x a))

theorem isNonConcaveTurn_eq_true (T : Terrain n) {a b p : Fin n} :
    T.isNonConcaveTurn a b p = true ↔
      (T.y b - T.y a) * (T.x p - T.x b) ≤ (T.y p - T.y b) * (T.x b - T.x a) := by
  classical
  change decide ((T.y b - T.y a) * (T.x p - T.x b) ≤ (T.y p - T.y b) * (T.x b - T.x a)) = true ↔ _
  simp only [decide_eq_true_eq]

theorem isNonConcaveTurn_eq_false (T : Terrain n) {a b p : Fin n} :
    T.isNonConcaveTurn a b p = false ↔
      (T.y p - T.y b) * (T.x b - T.x a) < (T.y b - T.y a) * (T.x p - T.x b) := by
  classical
  change decide ((T.y b - T.y a) * (T.x p - T.x b) ≤ (T.y p - T.y b) * (T.x b - T.x a)) = false ↔ _
  simp only [decide_eq_false_iff_not, not_le]

/-- Pop vertices from the upper-hull stack (stored in decreasing index order) while the last turn
is non-concave, then push `p`. Each comparison costs 1 tick in `TimeM ℕ`. -/
noncomputable def hullPush (T : Terrain n) (p : Fin n) : List (Fin n) → TimeM ℕ (List (Fin n))
  | b :: a :: rest =>
      if T.isNonConcaveTurn a b p then
        TimeM.tick 1 >>= fun _ ↦ T.hullPush p (a :: rest)
      else
        TimeM.tick 1 >>= fun _ ↦ pure (p :: b :: a :: rest)
  | st => TimeM.tick 1 >>= fun _ ↦ pure (p :: st)

/-- Potential-amortized time bound for a single `hullPush`: `time + newLen ≤ oldLen + 2`. -/
theorem hullPush_time_add_len (T : Terrain n) (p : Fin n) (st : List (Fin n)) :
    (T.hullPush p st).time + (T.hullPush p st).ret.length ≤ st.length + 2 := by
  induction st with
  | nil => rw [show T.hullPush p [] = TimeM.tick 1 >>= fun _ ↦ pure [p] from rfl]; simp
  | cons b tl ih =>
    cases tl with
    | nil => simp [hullPush]
    | cons a rest =>
      simp only [hullPush]
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
        have h := ih
        simp only [List.length_cons] at h ⊢
        omega
      · simp; omega

/-- `hullPush p st` always starts with `p`. -/
theorem hullPush_head (T : Terrain n) (p : Fin n) (st : List (Fin n)) :
    ∃ tl, (T.hullPush p st).ret = p :: tl := by
  induction st with
  | nil => exact ⟨[], by simp [hullPush]⟩
  | cons b tl ih =>
    cases tl with
    | nil => exact ⟨[b], by simp [hullPush]⟩
    | cons a rest =>
      simp only [hullPush]
      split_ifs
      · simp only [TimeM.ret_bind]; exact ih
      · exact ⟨b :: a :: rest, by simp⟩

/-- Every element of `(hullPush p st).ret` is either `p` or already in `st`. -/
theorem hullPush_mem_subset (T : Terrain n) (p : Fin n) (st : List (Fin n)) :
    ∀ w ∈ (T.hullPush p st).ret, w = p ∨ w ∈ st := by
  induction st with
  | nil =>
    intro w hw
    rw [show T.hullPush p [] = TimeM.tick 1 >>= fun _ ↦ pure [p] from rfl] at hw
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hw
    exact Or.inl hw
  | cons b tl ih =>
    cases tl with
    | nil =>
      intro w hw
      simp only [hullPush, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl <;> simp
    | cons a rest =>
      intro w hw
      simp only [hullPush] at hw
      split_ifs at hw
      · simp only [TimeM.ret_bind] at hw
        rcases ih w hw with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem b hmem)
      · simp only [TimeM.ret_bind, TimeM.ret_pure] at hw
        exact List.mem_cons.mp hw

/-- `hullPush` preserves the last (bottom-of-stack) element of a nonempty stack. -/
theorem hullPush_getLast (T : Terrain n) (p : Fin n) (st : List (Fin n)) (hne : st ≠ []) :
    ∃ hne', (T.hullPush p st).ret.getLast hne' = st.getLast hne := by
  induction st with
  | nil => exact absurd rfl hne
  | cons b tl ih =>
    cases tl with
    | nil =>
      refine ⟨by simp [hullPush], ?_⟩
      simp [hullPush]
    | cons a rest =>
      simp only [hullPush]
      split_ifs
      · simp only [TimeM.ret_bind]
        obtain ⟨hne', heq⟩ := ih (List.cons_ne_nil a rest)
        exact ⟨hne', heq⟩
      · refine ⟨by simp, ?_⟩
        simp

/-- A reversed upper-hull stack is valid when indices strictly decrease and consecutive slopes
strictly increase (reversing yields strictly increasing indices and decreasing slopes). -/
def ValidHullStack (T : Terrain n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | b :: a :: rest =>
      a < b ∧ ValidHullStack T (a :: rest) ∧
        ∀ c rest', rest = c :: rest' →
          (T.y b - T.y a) * (T.x a - T.x c) < (T.y a - T.y c) * (T.x b - T.x a)

theorem hullPush_valid (T : Terrain n) {p : Fin n} {st : List (Fin n)}
    (hval : T.ValidHullStack st) (hgt : ∀ w ∈ st, w < p) :
    T.ValidHullStack (T.hullPush p st).ret := by
  induction st with
  | nil => simp [hullPush, ValidHullStack]
  | cons b tl ih =>
    cases tl with
    | nil =>
      simp only [hullPush, TimeM.ret_bind, TimeM.ret_pure, ValidHullStack]
      exact ⟨hgt b (List.mem_cons_self ..), trivial, fun _ _ h ↦ by cases h⟩
    | cons a rest =>
      simp only [hullPush]
      split_ifs with hturn
      · simp only [TimeM.ret_bind]
        exact ih hval.2.1 (fun w hw ↦ hgt w (List.mem_cons_of_mem b hw))
      · simp only [TimeM.ret_bind, TimeM.ret_pure, ValidHullStack]
        refine ⟨hgt b (List.mem_cons_self ..), hval, fun c rest' hrest ↦ ?_⟩
        cases hrest
        exact (T.isNonConcaveTurn_eq_false).mp (Bool.eq_false_iff.mpr hturn)

/-- Popped vertex `b` lies on or below chord `(a, p)` whenever `a < b < p` and
`isNonConcaveTurn a b p = true`. -/
private theorem below_line_of_nonConcaveTurn (T : Terrain n) {a b p : Fin n}
    (hab : a < b) (hbp : b < p) (hturn : T.isNonConcaveTurn a b p = true)
    {s c : ℝ} :
    (T.y a < s * T.x a + c → T.y p < s * T.x p + c → T.y b < s * T.x b + c) ∧
    (T.y a ≤ s * T.x a + c → T.y p ≤ s * T.x p + c → T.y b ≤ s * T.x b + c) := by
  have hcr := (T.isNonConcaveTurn_eq_true).mp hturn
  have h1 : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hab)
  have h2 : 0 < T.x p - T.x b := sub_pos.mpr (T.x_strictMono hbp)
  have hident : (T.y b - s * T.x b - c) * (T.x p - T.x a) =
      (T.y a - s * T.x a - c) * (T.x p - T.x b) +
      (T.y p - s * T.x p - c) * (T.x b - T.x a) +
      ((T.y b - T.y a) * (T.x p - T.x b) - (T.y p - T.y b) * (T.x b - T.x a)) := by ring
  exact ⟨fun ha hp ↦ by nlinarith, fun ha hp ↦ by nlinarith⟩

/-- Dual half-plane dominance preserved by `hullPush` (strict and non-strict). -/
theorem hullPush_dominance (T : Terrain n) {p : Fin n} {st : List (Fin n)}
    (hval : T.ValidHullStack st) (hgt : ∀ w ∈ st, w < p) {s c : ℝ} :
    ((∀ w ∈ (T.hullPush p st).ret, T.y w < s * T.x w + c) →
      T.y p < s * T.x p + c ∧ ∀ w ∈ st, T.y w < s * T.x w + c) ∧
    ((∀ w ∈ (T.hullPush p st).ret, T.y w ≤ s * T.x w + c) →
      T.y p ≤ s * T.x p + c ∧ ∀ w ∈ st, T.y w ≤ s * T.x w + c) := by
  induction st with
  | nil =>
    simp only [hullPush, TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton,
      forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨id, id⟩
  | cons b tl ih =>
    cases tl with
    | nil =>
      simp only [hullPush, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨id, id⟩
    | cons a rest =>
      simp only [hullPush]
      split_ifs with hturn
      · simp only [TimeM.ret_bind]
        have hih := ih hval.2.1 (fun w hw ↦ hgt w (List.mem_cons_of_mem b hw))
        have hab : a < b := hval.1
        have hbp : b < p := hgt b (List.mem_cons_self ..)
        constructor
        · intro hall
          obtain ⟨hp, hrest⟩ := hih.1 hall
          have ha : T.y a < s * T.x a + c := hrest a (List.mem_cons_self ..)
          have hb : T.y b < s * T.x b + c :=
            (T.below_line_of_nonConcaveTurn hab hbp hturn).1 ha hp
          exact ⟨hp, fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hb
            · exact hrest w hw'⟩
        · intro hall
          obtain ⟨hp, hrest⟩ := hih.2 hall
          have ha : T.y a ≤ s * T.x a + c := hrest a (List.mem_cons_self ..)
          have hb : T.y b ≤ s * T.x b + c :=
            (T.below_line_of_nonConcaveTurn hab hbp hturn).2 ha hp
          exact ⟨hp, fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hb
            · exact hrest w hw'⟩
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, forall_eq_or_imp]
        exact ⟨id, id⟩

/-- Scan vertices `lo, lo + 1, ..., lo + len` in increasing order to build the reversed upper hull
stack. -/
noncomputable def upperHullScan (T : Terrain n) (lo : ℕ) :
    (len : ℕ) → lo + len < n → TimeM ℕ (List (Fin n))
  | 0, h => pure [⟨lo, h⟩]
  | len + 1, h =>
      T.upperHullScan lo len (by omega) >>= fun st ↦ T.hullPush ⟨lo + len + 1, h⟩ st

/-- Andrew's monotone chain upper convex hull of vertices `[lo, hi]` (`lo ≤ hi < n`), returned in
increasing vertex order `[i_0, ..., i_r]` with `i_0 = lo` and `i_r = hi`. -/
noncomputable def upperHull (T : Terrain n) (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi < n) :
    TimeM ℕ (List (Fin n)) :=
  (T.upperHullScan lo (hi - lo) (by omega)) >>= fun st ↦
    TimeM.tick st.length >>= fun _ ↦ pure st.reverse

private theorem upperHullScan_props (T : Terrain n) (lo : ℕ) :
    ∀ (len : ℕ) (h : lo + len < n),
      let res := T.upperHullScan lo len h
      res.time + res.ret.length ≤ 2 * len + 1 ∧
      T.ValidHullStack res.ret ∧
      (∀ w ∈ res.ret, lo ≤ w.1 ∧ w.1 ≤ lo + len) ∧
      (∃ tl, res.ret = ⟨lo + len, h⟩ :: tl) ∧
      (∃ hne, res.ret.getLast hne = ⟨lo, by omega⟩) ∧
      (∀ (s c : ℝ),
        ((∀ w ∈ res.ret, T.y w < s * T.x w + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ lo + len → T.y j < s * T.x j + c) ∧
        ((∀ w ∈ res.ret, T.y w ≤ s * T.x w + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ lo + len → T.y j ≤ s * T.x j + c))
  | 0, h => by
    refine ⟨by simp [upperHullScan], by simp [upperHullScan, ValidHullStack], ?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [upperHullScan, TimeM.ret_pure, List.mem_singleton] at hw
      subst hw; exact ⟨le_rfl, le_rfl⟩
    · exact ⟨[], by simp [upperHullScan]⟩
    · exact ⟨by simp [upperHullScan], by simp [upperHullScan]⟩
    · intro s c
      constructor
      · intro hall j h1 h2
        have hj : j = ⟨lo, h⟩ := Fin.ext (by dsimp only; omega)
        rw [hj]; exact hall _ (by simp [upperHullScan])
      · intro hall j h1 h2
        have hj : j = ⟨lo, h⟩ := Fin.ext (by dsimp only; omega)
        rw [hj]; exact hall _ (by simp [upperHullScan])
  | len + 1, h => by
    obtain ⟨htime, hval, hrange, ⟨tl0, hhead0⟩, ⟨hne0, hlast0⟩, hdom0⟩ :=
      upperHullScan_props T lo len (by omega)
    let st := (T.upperHullScan lo len (by omega)).ret
    let p : Fin n := ⟨lo + len + 1, h⟩
    have hgt : ∀ w ∈ st, w < p := fun w hw ↦ by
      have := (hrange w hw).2; exact Fin.lt_def.mpr (by dsimp only [p]; omega)
    have hpush_t := T.hullPush_time_add_len p st
    have hpush_v := T.hullPush_valid hval hgt
    have hpush_m := T.hullPush_mem_subset p st
    have hpush_h := T.hullPush_head p st
    have hpush_l := T.hullPush_getLast p st hne0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [upperHullScan, TimeM.time_bind, TimeM.ret_bind]
      dsimp only [st, p] at hpush_t
      omega
    · simpa only [upperHullScan, TimeM.ret_bind] using hpush_v
    · intro w hw
      simp only [upperHullScan, TimeM.ret_bind] at hw
      rcases hpush_m w hw with rfl | hmem
      · exact ⟨by dsimp only [p]; omega, by dsimp only [p]; omega⟩
      · have hr := hrange w hmem; exact ⟨hr.1, by omega⟩
    · obtain ⟨tl, htl⟩ := hpush_h
      exact ⟨tl, by simpa only [upperHullScan, TimeM.ret_bind, st, p, Nat.add_assoc] using htl⟩
    · obtain ⟨hne', hl'⟩ := hpush_l
      exact ⟨by simpa only [upperHullScan, TimeM.ret_bind, st, p] using hne',
        by simpa only [upperHullScan, TimeM.ret_bind, hlast0, st, p] using hl'⟩
    · intro s c
      have hpd := T.hullPush_dominance hval hgt (s := s) (c := c)
      constructor
      · intro hall j hj1 hj2
        simp only [upperHullScan, TimeM.ret_bind] at hall
        obtain ⟨hp, hst⟩ := hpd.1 hall
        rcases eq_or_lt_of_le hj2 with hjeq | hjlt
        · have hj : j = p := Fin.ext (by dsimp only [p]; omega)
          rwa [hj]
        · exact (hdom0 s c).1 hst j hj1 (by omega)
      · intro hall j hj1 hj2
        simp only [upperHullScan, TimeM.ret_bind] at hall
        obtain ⟨hp, hst⟩ := hpd.2 hall
        rcases eq_or_lt_of_le hj2 with hjeq | hjlt
        · have hj : j = p := Fin.ext (by dsimp only [p]; omega)
          rwa [hj]
        · exact (hdom0 s c).2 hst j hj1 (by omega)

/-- Linear time bound for `upperHull`: `≤ 3 * (hi - lo) + 2`. -/
theorem upperHull_time_le (T : Terrain n) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi < n) :
    (T.upperHull lo hi hle hhi).time ≤ 3 * (hi - lo) + 2 := by
  have hp := (T.upperHullScan_props lo (hi - lo) (by omega)).1
  simp only [upperHull, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  omega

/-- Strict dominance for `upperHull`: if every hull vertex lies strictly below `y = s * x + c`,
then every vertex in `[lo, hi]` lies strictly below `y = s * x + c`. -/
theorem upperHull_dominance_lt (T : Terrain n) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi < n)
    {s c : ℝ} (hall : ∀ w ∈ (T.upperHull lo hi hle hhi).ret, T.y w < s * T.x w + c)
    {j : Fin n} (hj1 : lo ≤ j.1) (hj2 : j.1 ≤ hi) :
    T.y j < s * T.x j + c := by
  have hdom := ((T.upperHullScan_props lo (hi - lo) (by omega)).2.2.2.2.2 s c).1
  refine hdom (fun w hw ↦ hall w ?_) j hj1 (by omega)
  simp only [upperHull, TimeM.ret_bind, TimeM.ret_pure, List.mem_reverse]
  exact hw

/-- Non-strict dominance for `upperHull`: if every hull vertex lies on or below `y = s * x + c`,
then every vertex in `[lo, hi]` lies on or below `y = s * x + c`. -/
theorem upperHull_dominance_le (T : Terrain n) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi < n)
    {s c : ℝ} (hall : ∀ w ∈ (T.upperHull lo hi hle hhi).ret, T.y w ≤ s * T.x w + c)
    {j : Fin n} (hj1 : lo ≤ j.1) (hj2 : j.1 ≤ hi) :
    T.y j ≤ s * T.x j + c := by
  have hdom := ((T.upperHullScan_props lo (hi - lo) (by omega)).2.2.2.2.2 s c).2
  refine hdom (fun w hw ↦ hall w ?_) j hj1 (by omega)
  simp only [upperHull, TimeM.ret_bind, TimeM.ret_pure, List.mem_reverse]
  exact hw

/-- Structural properties of the forward-ordered `upperHull` array: endpoints `lo` and `hi`,
strictly increasing vertex indices, and strictly decreasing consecutive slopes. -/
private theorem validHullStack_reverse_props (T : Terrain n) :
    ∀ (st : List (Fin n)), T.ValidHullStack st →
      (∀ (i : ℕ) (hi : i + 1 < st.reverse.length),
        st.reverse[i] < st.reverse[i + 1]) ∧
      (∀ (i : ℕ) (hi : i + 2 < st.reverse.length),
        (T.y (st.reverse[i + 2]) - T.y (st.reverse[i + 1])) /
            (T.x (st.reverse[i + 2]) - T.x (st.reverse[i + 1])) <
          (T.y (st.reverse[i + 1]) - T.y (st.reverse[i])) /
            (T.x (st.reverse[i + 1]) - T.x (st.reverse[i])))
  | [], _ => ⟨fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩
  | [_], _ => ⟨fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩
  | b :: a :: rest, hval => by
    obtain ⟨hinc, hdec⟩ := validHullStack_reverse_props T (a :: rest) hval.2.1
    have hrev : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
    have hlen : (b :: a :: rest).reverse.length = (a :: rest).reverse.length + 1 := by simp
    have hlast_ar : (a :: rest).reverse[(a :: rest).reverse.length - 1]'(by simp) = a := by
      rw [List.getElem_reverse]
      simp
    constructor
    · intro i hi
      simp only [hrev]
      by_cases hi1 : i + 1 < (a :: rest).reverse.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
        exact hinc i hi1
      · have hlen_ar : (a :: rest).reverse.length = rest.length + 1 := by simp
        have hieq : i = (a :: rest).reverse.length - 1 := by simp at hi; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx0 : i + 1 - (a :: rest).reverse.length = 0 := by omega
        simp only [hidx0, List.getElem_singleton]
        have hget : (a :: rest).reverse[i]'(by omega) = a := by
          convert hlast_ar using 2
        rw [hget]
        exact hval.1
    · intro i hi
      simp only [hrev]
      by_cases hi2 : i + 2 < (a :: rest).reverse.length
      · simp only [List.getElem_append_left (show i < (a :: rest).reverse.length by omega),
          List.getElem_append_left (show i + 1 < (a :: rest).reverse.length by omega),
          List.getElem_append_left hi2]
        exact hdec i hi2
      · cases rest with
        | nil => simp at hi
        | cons c rest' =>
          have hlen_ar : (a :: c :: rest').reverse.length = rest'.length + 2 := by simp
          have hieq : i = rest'.length := by simp at hi hi2; omega
          simp only [List.getElem_append_left (show i < (a :: c :: rest').reverse.length by omega),
            List.getElem_append_left (show i + 1 < (a :: c :: rest').reverse.length by omega),
            List.getElem_append_right (show (a :: c :: rest').reverse.length ≤ i + 2 by omega),
            List.getElem_singleton]
          have hget1 : (a :: c :: rest').reverse[i + 1]'(by omega) = a := by
            rw [List.getElem_reverse]; simp [hieq]
          have hget0 : (a :: c :: rest').reverse[i]'(by omega) = c := by
            rw [List.getElem_reverse]
            have h1 : rest'.length + 1 - i = 1 := by omega
            simp [h1]
          rw [hget1, hget0]
          have hca : c < a := hval.2.1.1
          have hdx1 : 0 < T.x a - T.x c := sub_pos.mpr (T.x_strictMono hca)
          have hdx2 : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hval.1)
          rw [div_lt_div_iff₀ hdx2 hdx1]
          exact hval.2.2 c rest' rfl

/-- Full structural specification of `upperHull lo hi` when `lo < hi`: length `≥ 2`, endpoints
`lo` and `hi`, strictly increasing indices, strictly decreasing slopes, and range `[lo, hi]`. -/
theorem upperHull_spec (T : Terrain n) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi < n) :
    let h := (T.upperHull lo hi (le_of_lt hlt) hhi).ret
    2 ≤ h.length ∧
      (∀ (i : ℕ) (h1 : i < h.length), lo ≤ h[i].1 ∧ h[i].1 ≤ hi) ∧
      (∀ h0 : 0 < h.length, h[0].1 = lo) ∧
      (∀ hl : h.length - 1 < h.length, h[h.length - 1].1 = hi) ∧
      (∀ (i : ℕ) (hi' : i + 1 < h.length), h[i] < h[i + 1]) ∧
      (∀ (i : ℕ) (hi' : i + 2 < h.length),
        (T.y h[i + 2] - T.y h[i + 1]) / (T.x h[i + 2] - T.x h[i + 1]) <
          (T.y h[i + 1] - T.y h[i]) / (T.x h[i + 1] - T.x h[i])) := by
  intro h
  obtain ⟨_, hval, hrange, ⟨tl, hhead⟩, ⟨hne, hlast⟩, _⟩ :=
    T.upperHullScan_props lo (hi - lo) (by omega)
  set st := (T.upperHullScan lo (hi - lo) (by omega)).ret
  have hh : h = st.reverse := by
    simp [h, upperHull, st]
  have hst_len : 2 ≤ st.length := by
    cases tl with
    | nil =>
      have h1 : st.getLast hne = ⟨lo + (hi - lo), by omega⟩ := by
        simp [hhead]
      rw [hlast] at h1
      have h2 := congrArg Fin.val h1
      simp at h2
      omega
    | cons _ _ => simp [hhead]
  obtain ⟨hinc, hdec⟩ := T.validHullStack_reverse_props st hval
  refine ⟨by rw [hh, List.length_reverse]; exact hst_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi'
    have hmem : h[i] ∈ st := by
      rw [← List.mem_reverse, ← hh]
      exact List.getElem_mem hi'
    have hr := hrange _ hmem
    exact ⟨hr.1, by omega⟩
  · intro h0
    have heq : h[0] = st.getLast hne := by
      simp only [hh, List.getElem_reverse, List.getLast_eq_getElem]
      congr 1
    rw [heq, hlast]
  · intro hl
    have heq : h[h.length - 1] = st[0]'(by omega) := by
      simp only [hh, List.getElem_reverse, List.length_reverse, Nat.sub_self]
    rw [heq]
    have h0' : st[0]'(by omega) = ⟨lo + (hi - lo), by omega⟩ := by simp [hhead]
    rw [h0']; dsimp only; omega
  · intro i hi'
    simpa only [hh] using hinc i (by rwa [← hh])
  · intro i hi'
    simpa only [hh] using hdec i (by rwa [← hh])

/-- Unimodal maximum theorem on a concave vertex chain: if `verts : Array (Fin n)` has strictly
increasing indices and strictly decreasing edge slopes, and `tStar ≤ verts.size - 1` is the split
index where `∀ u < tStar, slope(u) ≥ a` and `∀ u ≥ tStar, slope(u) < a`, then on every subchain
`[p, q]` (`p ≤ q < verts.size`), `u ↦ y(verts[u]) - a * x(verts[u])` attains its maximum at
`max p (min q tStar)`. -/
theorem concave_subchain_max (T : Terrain n) (verts : Array (Fin n))
    (hinc : ∀ (i : ℕ) (hi : i + 1 < verts.size), verts[i] < verts[i + 1])
    {a : ℝ} {tStar : ℕ} (ht_le : tStar < verts.size)
    (hL : ∀ (u : ℕ) (hu : u + 1 < verts.size), u < tStar →
      a ≤ (T.y verts[u + 1] - T.y verts[u]) / (T.x verts[u + 1] - T.x verts[u]))
    (hR : ∀ (u : ℕ) (hu : u + 1 < verts.size), tStar ≤ u →
      (T.y verts[u + 1] - T.y verts[u]) / (T.x verts[u + 1] - T.x verts[u]) < a)
    {p q u : ℕ} (hpq : p ≤ q) (hq : q < verts.size) (hpu : p ≤ u) (huq : u ≤ q) :
    T.y verts[u] - a * T.x verts[u] ≤
      T.y (verts[max p (min q tStar)]'(by omega)) -
        a * T.x (verts[max p (min q tStar)]'(by omega)) := by
  have hstep_up : ∀ (i j : ℕ) (hj : j < verts.size) (_ : i ≤ j), j ≤ tStar →
      T.y (verts[i]'(by omega)) - a * T.x (verts[i]'(by omega)) ≤
        T.y verts[j] - a * T.x verts[j] := by
    intro i j hj hij hjt
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hprev := ih (by omega) (by omega) (by omega)
        have hsl := hL j hj (by omega)
        have hdx : 0 < T.x verts[j + 1] - T.x (verts[j]'(by omega)) :=
          sub_pos.mpr (T.x_strictMono (hinc j hj))
        have hmul := (le_div_iff₀ hdx).mp hsl
        linarith
  have hstep_down : ∀ (i j : ℕ) (hj : j < verts.size), tStar ≤ i → ∀ (_ : i ≤ j),
      T.y verts[j] - a * T.x verts[j] ≤
        T.y (verts[i]'(by omega)) - a * T.x (verts[i]'(by omega)) := by
    intro i j hj hti hij
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hsl := hR j hj (by omega)
        have hdx : 0 < T.x verts[j + 1] - T.x (verts[j]'(by omega)) :=
          sub_pos.mpr (T.x_strictMono (hinc j hj))
        have hmul := (div_lt_iff₀ hdx).mp hsl
        linarith
  by_cases h1 : tStar ≤ p
  · have hm : max p (min q tStar) = p := by omega
    simp only [hm]
    exact hstep_down p u (by omega) h1 hpu
  · by_cases h2 : q ≤ tStar
    · have hm : max p (min q tStar) = q := by omega
      simp only [hm]
      exact hstep_up u q hq huq h2
    · have hm : max p (min q tStar) = tStar := by omega
      simp only [hm]
      rcases le_total u tStar with hle | hge
      · exact hstep_up u tStar ht_le hle le_rfl
      · exact hstep_down tStar u (by omega) le_rfl hge

private theorem below_line_of_chord_bound (T : Terrain n) {u v j : Fin n}
    (huj : u < j) (hjv : j < v) {a b : ℝ}
    (hchord : T.y j ≤
      (T.y v - T.y u) / (T.x v - T.x u) * T.x j +
        (T.y u - (T.y v - T.y u) / (T.x v - T.x u) * T.x u)) :
    (T.y u < a * T.x u + b → T.y v < a * T.x v + b → T.y j < a * T.x j + b) ∧
    (T.y u ≤ a * T.x u + b → T.y v ≤ a * T.x v + b → T.y j ≤ a * T.x j + b) := by
  have hdx : 0 < T.x v - T.x u := sub_pos.mpr (T.x_strictMono (lt_trans huj hjv))
  have hdx1 : 0 < T.x j - T.x u := sub_pos.mpr (T.x_strictMono huj)
  have hdx2 : 0 < T.x v - T.x j := sub_pos.mpr (T.x_strictMono hjv)
  have hmul : (T.y j - T.y u) * (T.x v - T.x u) ≤ (T.y v - T.y u) * (T.x j - T.x u) := by
    have hne : T.x v - T.x u ≠ 0 := ne_of_gt hdx
    have h1 : T.y j - T.y u ≤ (T.y v - T.y u) / (T.x v - T.x u) * (T.x j - T.x u) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hdx)
    have h3 : (T.y v - T.y u) / (T.x v - T.x u) * (T.x j - T.x u) * (T.x v - T.x u) =
        (T.y v - T.y u) * (T.x j - T.x u) := by field_simp [hne]
    linarith
  have hident : (T.y j - a * T.x j - b) * (T.x v - T.x u) =
      (T.y u - a * T.x u - b) * (T.x v - T.x j) +
      (T.y v - a * T.x v - b) * (T.x j - T.x u) +
      ((T.y j - T.y u) * (T.x v - T.x u) - (T.y v - T.y u) * (T.x j - T.x u)) := by ring
  exact ⟨fun h0 h1 ↦ by nlinarith, fun h0 h1 ↦ by nlinarith⟩

/-- Every vertex in a subchain `[verts[p], verts[q]]` lies below a line `y = a * x + b` if every
hull vertex `verts[u]` (`p ≤ u ≤ q`) lies below that line (using hull dominance on `[lo, hi]`
plus strict concavity!). -/
theorem hull_subchain_dominance (T : Terrain n) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi < n)
    (verts : Array (Fin n)) (hverts : verts.toList = (T.upperHull lo hi (le_of_lt hlt) hhi).ret)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < verts.size) {a b : ℝ} :
    ((∀ (u : ℕ) (hu : u < verts.size), p ≤ u → u ≤ q → T.y verts[u] < a * T.x verts[u] + b) →
      ∀ j : Fin n, verts[p] ≤ j → j ≤ verts[q] → T.y j < a * T.x j + b) ∧
    ((∀ (u : ℕ) (hu : u < verts.size), p ≤ u → u ≤ q → T.y verts[u] ≤ a * T.x verts[u] + b) →
      ∀ j : Fin n, verts[p] ≤ j → j ≤ verts[q] → T.y j ≤ a * T.x j + b) := by
  have hspec := T.upperHull_spec hlt hhi
  have hsz : verts.size = (T.upperHull lo hi (le_of_lt hlt) hhi).ret.length := by
    rw [← hverts]; simp
  have hget : ∀ (i : ℕ) (hi' : i < verts.size),
      verts[i] = (T.upperHull lo hi (le_of_lt hlt) hhi).ret[i]'(by omega) := by
    intro i hi'; simp [← hverts]
  have hinc : ∀ (i : ℕ) (hi' : i + 1 < verts.size), verts[i] < verts[i + 1] := fun i hi' ↦ by
    rw [hget i (by omega), hget (i + 1) hi']; exact hspec.2.2.2.2.1 i (by omega)
  have hdec : ∀ (i : ℕ) (hi' : i + 2 < verts.size),
      (T.y verts[i + 2] - T.y verts[i + 1]) / (T.x verts[i + 2] - T.x verts[i + 1]) <
        (T.y verts[i + 1] - T.y verts[i]) / (T.x verts[i + 1] - T.x verts[i]) := fun i hi' ↦ by
    rw [hget i (by omega), hget (i + 1) (by omega), hget (i + 2) hi']
    exact hspec.2.2.2.2.2 i (by omega)
  have hchord : ∀ (u : ℕ) (hu : u + 1 < verts.size) (j : Fin n),
      verts[u] ≤ j → j ≤ verts[u + 1] →
      let s := (T.y verts[u + 1] - T.y verts[u]) / (T.x verts[u + 1] - T.x verts[u])
      let c := T.y verts[u] - s * T.x verts[u]
      T.y j ≤ s * T.x j + c := by
    intro u hu j hj1 hj2 s c
    have hj_lo : lo ≤ j.1 := le_trans (hspec.2.1 u (by omega) |>.1) (by
      rw [← hget u (by omega)]; exact hj1)
    have hj_hi : j.1 ≤ hi := le_trans (by rw [← hget (u + 1) hu]; exact hj2)
      (hspec.2.1 (u + 1) (by omega) |>.2)
    refine T.upperHull_dominance_le (le_of_lt hlt) hhi (fun w hw ↦ ?_) hj_lo hj_hi
    rw [← hverts] at hw
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hw)
    have hsl_dec : ∀ (i1 i2 : ℕ) (h1 : i1 + 1 < verts.size) (h2 : i2 + 1 < verts.size),
        i1 ≤ i2 →
        (T.y verts[i2 + 1] - T.y verts[i2]) / (T.x verts[i2 + 1] - T.x verts[i2]) ≤
          (T.y verts[i1 + 1] - T.y verts[i1]) / (T.x verts[i1 + 1] - T.x verts[i1]) := by
      intro i1 i2 h1 h2 h12
      induction i2 with
      | zero =>
        have h0 : i1 = 0 := by omega
        subst h0; exact le_rfl
      | succ i2 ih =>
        rcases eq_or_lt_of_le h12 with rfl | hlt'
        · exact le_rfl
        · exact le_trans (le_of_lt (hdec i2 h2)) (ih (by omega) (by omega))
    have hmax := T.concave_subchain_max verts hinc (a := s) (tStar := u + 1) hu
      (fun r hr hru ↦ hsl_dec r u hr hu (by omega))
      (fun r hr hru ↦ by
        rcases eq_or_lt_of_le hru with rfl | hgt
        · exact hdec u hr
        · exact lt_of_le_of_lt (hsl_dec (u + 1) r (by omega) hr (by omega)) (hdec u (by omega)))
      (p := 0) (q := verts.size - 1) (u := k) (by omega) (by omega) (Nat.zero_le k) (by omega)
    have hclamp : max 0 (min (verts.size - 1) (u + 1)) = u + 1 := by omega
    simp only [hclamp] at hmax
    have hdx : T.x verts[u + 1] - T.x verts[u] ≠ 0 :=
      ne_of_gt (sub_pos.mpr (T.x_strictMono (hinc u hu)))
    have hsu : T.y verts[u + 1] - s * T.x verts[u + 1] = c := by
      dsimp only [s, c]; field_simp [hdx]; ring
    linarith
  have hlocate : ∀ (r : ℕ) (hr : r < verts.size), p ≤ r → ∀ j : Fin n,
      verts[p] ≤ j → j ≤ verts[r] →
      (∃ u : ℕ, ∃ hu : u < verts.size, p ≤ u ∧ u ≤ r ∧ j = verts[u]) ∨
      (∃ u : ℕ, ∃ hu : u + 1 < verts.size, p ≤ u ∧ u + 1 ≤ r ∧
        verts[u] < j ∧ j < verts[u + 1]) := by
    intro r
    induction r with
    | zero =>
      intro hr hpr j hj1 hj2
      have hp0 : p = 0 := by omega
      subst hp0
      exact Or.inl ⟨0, hr, le_rfl, le_rfl, le_antisymm hj2 hj1⟩
    | succ r' ih =>
      intro hr hpr j hj1 hj2
      by_cases hpq' : p = r' + 1
      · subst hpq'
        exact Or.inl ⟨r' + 1, hr, le_rfl, le_rfl, le_antisymm hj2 hj1⟩
      · rcases le_or_gt j (verts[r']'(by omega)) with hle | hgt
        · rcases ih (by omega) (by omega) j hj1 hle with
            ⟨u, hu, h1, h2, h3⟩ | ⟨u, hu, h1, h2, h3, h4⟩
          · exact Or.inl ⟨u, hu, h1, by omega, h3⟩
          · exact Or.inr ⟨u, hu, h1, by omega, h3, h4⟩
        · rcases eq_or_lt_of_le hj2 with rfl | hlt'
          · exact Or.inl ⟨r' + 1, hr, hpr, le_rfl, rfl⟩
          · exact Or.inr ⟨r', hr, by omega, le_rfl, hgt, hlt'⟩
  constructor
  · intro hall j hj1 hj2
    rcases hlocate q hq hpq j hj1 hj2 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, h3, h4⟩
    · exact hall u hu h1 h2
    · exact (T.below_line_of_chord_bound h3 h4 (hchord u hu j (le_of_lt h3) (le_of_lt h4))).1
        (hall u (by omega) h1 (by omega)) (hall (u + 1) hu (by omega) h2)
  · intro hall j hj1 hj2
    rcases hlocate q hq hpq j hj1 hj2 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, h3, h4⟩
    · exact hall u hu h1 h2
    · exact (T.below_line_of_chord_bound h3 h4 (hchord u hu j (le_of_lt h3) (le_of_lt h4))).2
        (hall u (by omega) h1 (by omega)) (hall (u + 1) hu (by omega) h2)

end Terrain


end Papers.arxiv_2301_05049
