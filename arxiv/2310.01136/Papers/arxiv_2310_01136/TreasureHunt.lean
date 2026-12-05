module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Pattanayak, Andrzej Pelc,
   "Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs", arXiv:2310.01136,
   https://arxiv.org/abs/2310.01136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01136.PathOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Treasure Hunt: Upper Bound, Lower Bound, and Discrepancy Analysis

Formalizes Section 2 ("Universal Treasure Hunt") of Pattanayak and Pelc, *Deterministic Treasure
Hunt and Rendezvous in Arbitrary Connected Graphs* (`arXiv:2310.01136`):

## Main definitions

- `Papers.arxiv_2310_01136.PathEnumState`, `pathEnumAlg`: Deterministic mobile-agent machine
  executing Procedure `Traverse(seq i)` for `i = 0, 1, 2, ...` (`main.tex:322-358`).
- `Papers.arxiv_2310_01136.uthAlg`: Algorithm `UTH` (`main.tex:345-358`, repaired `x ≥ 1`).
- `Papers.arxiv_2310_01136.uthLiteralAlg`: Literal `x ≥ 2` variant of Algorithm `UTH`
  (`main.tex:326, 338, 351`).
- `Papers.arxiv_2310_01136.SymInfTree`: The infinite tree `T` with all nodes of countably
  infinite degree (`main.tex:399-409`).
- `Papers.arxiv_2310_01136.RootedInfTree`: Infinite-degree rooted tree witnessing the
  non-`O(w(b, t))` counterexample for literal `x ≥ 2` `UTH`.

## Main results

- `Papers.arxiv_2310_01136.uthAlg_finds_treasure_le` (Theorem 2.1,
  `main.tex:371-374`): Algorithm `UTH` finds the treasure in every connected graph in at most
  `2 * w(b, t)` edge traversals (hence `O(w(b, t))`).
- `Papers.arxiv_2310_01136.uthAlg_universal`: Algorithm `UTH` is a universal treasure hunt
  algorithm (universe-polymorphic).
- `Papers.arxiv_2310_01136.treasureHunt_lower_bound` (Proposition 2.1,
  `main.tex:399-402`): On `SymInfTree`, every universal treasure hunt algorithm has instances of
  arbitrarily large weight requiring at least `w(b, t) / 4` edge traversals.
- `Papers.arxiv_2310_01136.uthLiteral_not_O_weight`: Discrepancy 1 counterexample proving that
  literal `x ≥ 2` `UTH` (`main.tex:326, 338, 351`) is not `O(w(b, t))`.
-/

public section

namespace Papers.arxiv_2310_01136

universe u v

/-! ### Path-enumeration treasure hunt algorithm (`UTH` and literal variant) -/

/-- Internal state of a path-enumeration treasure hunt algorithm executing Procedure `Traverse`
along consecutive candidate paths `seq 0, seq 1, ...` (`main.tex:322-358`). -/
@[ext]
public structure PathEnumState where
  /-- Index of the candidate path currently being executed. -/
  idx : ℕ
  /-- Remaining forward ports to attempt (`none` indicates the backtracking phase). -/
  rem : Option (List ℕ)
  /-- Stack of entry ports recorded during the forward phase, used to backtrack to the base. -/
  revStack : List ℕ

/-- Deterministic treasure hunt algorithm executing `Traverse(seq 0), Traverse(seq 1), ...`. -/
public def pathEnumAlg (seq : ℕ → List ℕ) : TreasureHuntAlg PathEnumState where
  init _ := ⟨0, some (seq 0), []⟩
  step s d :=
    match s.rem with
    | some [] => (none, ⟨s.idx, none, s.revStack⟩)
    | some (p :: ps) =>
      if 1 ≤ p ∧ (p : ℕ∞) ≤ d then
        (some p, ⟨s.idx, some ps, s.revStack⟩)
      else
        (none, ⟨s.idx, none, s.revStack⟩)
    | none =>
      match s.revStack with
      | q :: rest => (some q, ⟨s.idx, none, rest⟩)
      | [] => (none, ⟨s.idx + 1, some (seq (s.idx + 1)), []⟩)
  recv s q _ :=
    if s.rem.isSome then ⟨s.idx, s.rem, q :: s.revStack⟩ else s

/-- Algorithm `UTH` (Universal Treasure Hunt, `main.tex:345-358`, repaired `x ≥ 1` so all finite
port sequences are enumerated in UTH order). -/
public def uthAlg : TreasureHuntAlg PathEnumState :=
  pathEnumAlg uthPath

/-- Literal `x ≥ 2` Algorithm `UTH` from `main.tex:326, 338, 351`. -/
public def uthLiteralAlg : TreasureHuntAlg PathEnumState :=
  pathEnumAlg uthPathLiteral

section PathEnumAnalysis

variable {V : Type u} (G : PortGraph V) (seq : ℕ → List ℕ) (b : V)

private theorem validPath_revPrefix_eq_forwardPrefix {u v w : V} {π rev bpref : List ℕ}
    (hval : G.ValidPath u π v) (hrev : G.revPath u π = some rev)
    (hbpref : bpref <+: rev) (hbw : G.ValidPath v bpref w) :
    ∃ pref', pref' <+: π ∧ G.ValidPath u pref' w := by
  induction π generalizing u rev bpref with
  | nil =>
    have huv : u = v := (G.validPath_nil_iff u v).1 hval
    subst huv
    simp only [PortGraph.revPath_nil, Option.some.injEq] at hrev
    subst hrev
    have hbnil : bpref = [] := List.prefix_nil.1 hbpref
    subst hbnil
    exact ⟨[], List.nil_prefix, hbw⟩
  | cons p ps ih =>
    rcases (G.validPath_cons_iff.1 hval) with ⟨u₁, q, hsp, hps⟩
    simp only [PortGraph.revPath_cons, hsp] at hrev
    rcases G.validPath_revPath hps with ⟨rev', hrev', _, hvalrev', _⟩
    rw [hrev', Option.map_some, Option.some.injEq] at hrev
    subst hrev
    rcases hbpref with ⟨tail, htail⟩
    cases tail with
    | nil =>
      simp only [List.append_nil] at htail
      subst htail
      have hback : G.ValidPath v (rev' ++ [q]) u :=
        G.validPath_append_iff.2 ⟨u₁, hvalrev',
          G.validPath_cons_iff.2 ⟨u, p, G.step_symm u p u₁ q hsp,
            (G.validPath_nil_iff u u).2 rfl⟩⟩
      have hwu : w = u := G.validPath_unique hbw hback
      subst hwu
      exact ⟨[], List.nil_prefix, (G.validPath_nil_iff w w).2 rfl⟩
    | cons x xs =>
      have hbpref_rev' : bpref <+: rev' := by
        have hlen : bpref.length ≤ rev'.length := by
          have := congrArg List.length htail
          simp at this
          omega
        refine ⟨rev'.drop bpref.length, ?_⟩
        have htake : (bpref ++ x :: xs).take bpref.length = (rev' ++ [q]).take bpref.length :=
          congrArg (List.take bpref.length) htail
        rw [List.take_left, List.take_append_of_le_length hlen] at htake
        have hdrop := List.take_append_drop bpref.length rev'
        rwa [← htake] at hdrop
      rcases ih hps hrev' hbpref_rev' hbw with ⟨pref', hpref', hvp⟩
      exact ⟨p :: pref', List.cons_prefix_cons.2 ⟨rfl, hpref'⟩,
        G.validPath_cons_iff.2 ⟨u₁, q, hsp, hvp⟩⟩

private theorem pathEnumAlg_backtrack (i : ℕ) (rs : List ℕ) :
    ∀ (k e : ℕ) (v : V),
      (pathEnumAlg seq).runState G b k = (v, ⟨i, none, rs⟩, e) →
      G.ValidPath v rs b →
      (pathEnumAlg seq).runState G b (k + rs.length) = (b, ⟨i, none, []⟩, e + rs.length) ∧
        ∀ j ≤ rs.length, ∃ bpref, bpref <+: rs ∧
          G.ValidPath v bpref ((pathEnumAlg seq).pos G b (k + j)) := by
  induction rs with
  | nil =>
    intro k e v hrun hval
    have hvb : v = b := (G.validPath_nil_iff v b).1 hval
    subst hvb
    refine ⟨by simpa using hrun, fun j hj ↦ ?_⟩
    simp only [List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hrun]⟩
  | cons q rest ih =>
    intro k e v hrun hval
    rcases (G.validPath_cons_iff.1 hval) with ⟨w, p, hsq, hrest⟩
    have hstep1 : (pathEnumAlg seq).runState G b (k + 1) = (w, ⟨i, none, rest⟩, e + 1) := by
      rw [TreasureHuntAlg.runState_succ, hrun]
      simp [pathEnumAlg, hsq]
    rcases ih (k + 1) (e + 1) w hstep1 hrest with ⟨hend, hvis⟩
    refine ⟨?_, ?_⟩
    · have hlen : k + (q :: rest).length = (k + 1) + rest.length := by simp; omega
      have helen : e + (q :: rest).length = (e + 1) + rest.length := by simp; omega
      rw [hlen, helen]
      exact hend
    · intro j hj
      cases j with
      | zero =>
        exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hrun]⟩
      | succ j' =>
        have hj' : j' ≤ rest.length := by simp at hj; omega
        rcases hvis j' hj' with ⟨bpref, hbpref, hvp⟩
        have heq : k + (j' + 1) = (k + 1) + j' := by omega
        rw [heq]
        exact ⟨q :: bpref, List.cons_prefix_cons.2 ⟨rfl, hbpref⟩,
          G.validPath_cons_iff.2 ⟨w, p, hsq, hvp⟩⟩

private theorem revPath_append_cons {u w v : V} {π : List ℕ} {p q : ℕ} {rev : List ℕ}
    (hrev : G.revPath u π = some rev) (hval : G.ValidPath u π v)
    (hs : G.step v p = some (w, q)) :
    G.revPath u (π ++ [p]) = some (q :: rev) := by
  induction π generalizing u rev with
  | nil =>
    have huv : u = v := (G.validPath_nil_iff u v).1 hval
    subst huv
    simp only [PortGraph.revPath_nil, Option.some.injEq] at hrev
    subst hrev
    simp [hs]
  | cons r rs ih =>
    rcases (G.validPath_cons_iff.1 hval) with ⟨z, s, hsr, hzs⟩
    simp only [PortGraph.revPath_cons, hsr] at hrev
    cases hrz : G.revPath z rs with
    | none => simp [hrz] at hrev
    | some rev' =>
      simp only [hrz, Option.map_some, Option.some.injEq] at hrev
      subst hrev
      have hrec := ih hrz hzs
      simp [List.cons_append, PortGraph.revPath_cons, hsr, hrec]

private theorem pathEnumAlg_forward (i : ℕ) (ps : List ℕ) :
    ∀ (k e : ℕ) (v : V) (done rs : List ℕ),
      (pathEnumAlg seq).runState G b k = (v, ⟨i, some ps, rs⟩, e) →
      G.ValidPath b done v →
      G.revPath b done = some rs →
      ∃ (Δ : ℕ) (v' : V) (rs' : List ℕ) (pref : List ℕ),
        pref <+: ps ∧
        G.ValidPath b (done ++ pref) v' ∧
        G.revPath b (done ++ pref) = some rs' ∧
        rs'.length = rs.length + pref.length ∧
        (pathEnumAlg seq).runState G b (k + Δ) = (v', ⟨i, none, rs'⟩, e + pref.length) ∧
        (∀ j ≤ Δ, ∃ pref', pref' <+: pref ∧
          G.ValidPath v pref' ((pathEnumAlg seq).pos G b (k + j))) ∧
        (∀ t, G.ValidPath v ps t → pref = ps ∧ v' = t) := by
  induction ps with
  | nil =>
    intro k e v done rs hrun hdone hrevdone
    have hstep1 : (pathEnumAlg seq).runState G b (k + 1) = (v, ⟨i, none, rs⟩, e) := by
      rw [TreasureHuntAlg.runState_succ, hrun]
      simp [pathEnumAlg]
    refine ⟨1, v, rs, [], List.nil_prefix, by simpa using hdone, by simpa using hrevdone,
      by simp, by simpa using hstep1, ?_, ?_⟩
    · intro j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hrun]⟩
      · exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hstep1]⟩
    · intro t ht
      exact ⟨rfl, (G.validPath_nil_iff v t).1 ht⟩
  | cons p rest ih =>
    intro k e v done rs hrun hdone hrevdone
    by_cases hport : 1 ≤ p ∧ (p : ℕ∞) ≤ G.deg v
    · rcases G.exists_step_of_le_deg hport.1 hport.2 with ⟨w, q, hsp⟩
      have hstep1 :
          (pathEnumAlg seq).runState G b (k + 1) = (w, ⟨i, some rest, q :: rs⟩, e + 1) := by
        rw [TreasureHuntAlg.runState_succ, hrun]
        simp [pathEnumAlg, hport, hsp]
      have hdone' : G.ValidPath b (done ++ [p]) w :=
        G.validPath_append_iff.2 ⟨v, hdone,
          G.validPath_cons_iff.2 ⟨w, q, hsp, (G.validPath_nil_iff w w).2 rfl⟩⟩
      have hrev' : G.revPath b (done ++ [p]) = some (q :: rs) :=
        revPath_append_cons G hrevdone hdone hsp
      rcases ih (k + 1) (e + 1) w (done ++ [p]) (q :: rs) hstep1 hdone' hrev' with
        ⟨Δ, v', rs', pref, hpref, hvpref, hrevpref, hrslen, hend, hvis, hfull⟩
      refine ⟨Δ + 1, v', rs', p :: pref, List.cons_prefix_cons.2 ⟨rfl, hpref⟩,
        by simpa [List.append_assoc] using hvpref, by simpa [List.append_assoc] using hrevpref,
        by simp [hrslen]; omega, ?_, ?_, ?_⟩
      · have hk : k + (Δ + 1) = (k + 1) + Δ := by omega
        have he : e + (p :: pref).length = (e + 1) + pref.length := by simp; omega
        rw [hk, he]
        exact hend
      · intro j hj
        cases j with
        | zero =>
          exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hrun]⟩
        | succ j' =>
          have hj' : j' ≤ Δ := by omega
          rcases hvis j' hj' with ⟨pref', hpref', hvp⟩
          have hk : k + (j' + 1) = (k + 1) + j' := by omega
          rw [hk]
          exact ⟨p :: pref', List.cons_prefix_cons.2 ⟨rfl, hpref'⟩,
            G.validPath_cons_iff.2 ⟨w, q, hsp, hvp⟩⟩
      · intro t ht
        rcases (G.validPath_cons_iff.1 ht) with ⟨w', q', hsp', hrest'⟩
        have hww : w' = w := by
          have : some (w', q') = some (w, q) := hsp'.symm.trans hsp
          exact congrArg Prod.fst (Option.some.inj this)
        subst hww
        rcases hfull t hrest' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    · have hstep1 : (pathEnumAlg seq).runState G b (k + 1) = (v, ⟨i, none, rs⟩, e) := by
        rw [TreasureHuntAlg.runState_succ, hrun]
        simp [pathEnumAlg, hport]
      refine ⟨1, v, rs, [], List.nil_prefix, by simpa using hdone, by simpa using hrevdone,
        by simp, by simpa using hstep1, ?_, ?_⟩
      · intro j hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hrun]⟩
        · exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq]; simp [hstep1]⟩
      · intro t ht
        rcases (G.validPath_cons_iff.1 ht) with ⟨w, q, hsp, _⟩
        exact absurd (G.step_eq_some_bounds hsp).1 hport

/-- Single-path execution of Procedure `Traverse(seq i)` starting and ending at base `b`. -/
private theorem pathEnumAlg_traverse_one (i k e : ℕ)
    (hrun : (pathEnumAlg seq).runState G b k = (b, ⟨i, some (seq i), []⟩, e)) :
    ∃ (Δ : ℕ) (pref : List ℕ),
      pref <+: seq i ∧
      (pathEnumAlg seq).runState G b (k + Δ) =
        (b, ⟨i + 1, some (seq (i + 1)), []⟩, e + 2 * pref.length) ∧
      (∀ t, G.ValidPath b (seq i) t →
        pref = seq i ∧
        ∃ k', k ≤ k' ∧ k' ≤ k + Δ ∧ (pathEnumAlg seq).pos G b k' = t ∧
          (pathEnumAlg seq).edgeCount G b k' = e + (seq i).length) ∧
      (∀ j ≤ Δ, ∃ pref', pref' <+: seq i ∧
        G.ValidPath b pref' ((pathEnumAlg seq).pos G b (k + j))) := by
  rcases pathEnumAlg_forward G seq b i (seq i) k e b [] [] hrun
      ((G.validPath_nil_iff b b).2 rfl) (G.revPath_nil b) with
    ⟨Δf, v', rs', pref, hpref, hvpref, hrevpref, hrslen, hmid, hvisf, hfull⟩
  simp only [List.nil_append, List.length_nil, zero_add] at hvpref hrevpref hrslen
  rcases G.validPath_revPath hvpref with ⟨rs'', hrs'', _, hvalback'', _⟩
  have hrs_eq : rs' = rs'' := Option.some.inj (hrevpref.symm.trans hrs'')
  subst hrs_eq
  rcases pathEnumAlg_backtrack G seq b i rs' (k + Δf) (e + pref.length) v' hmid hvalback'' with
    ⟨hback, hvisb⟩
  have hnext : (pathEnumAlg seq).runState G b ((k + Δf + rs'.length) + 1) =
      (b, ⟨i + 1, some (seq (i + 1)), []⟩, e + 2 * pref.length) := by
    rw [TreasureHuntAlg.runState_succ, hback]
    have he2 : e + pref.length + rs'.length = e + 2 * pref.length := by omega
    rw [he2]
    simp [pathEnumAlg]
  refine ⟨Δf + rs'.length + 1, pref, hpref, ?_, ?_, ?_⟩
  · have hk : k + (Δf + rs'.length + 1) = (k + Δf + rs'.length) + 1 := by omega
    rw [hk]
    exact hnext
  · intro t ht
    rcases hfull t ht with ⟨rfl, rfl⟩
    refine ⟨rfl, k + Δf, by omega, by omega, ?_, ?_⟩
    · rw [TreasureHuntAlg.pos_eq, hmid]
    · rw [TreasureHuntAlg.edgeCount_eq, hmid]
  · intro j hj
    by_cases hjf : j ≤ Δf
    · rcases hvisf j hjf with ⟨pref', hpref', hvp⟩
      exact ⟨pref', hpref'.trans hpref, hvp⟩
    · by_cases hjb : j ≤ Δf + rs'.length
      · have hj' : j - Δf ≤ rs'.length := by omega
        rcases hvisb (j - Δf) hj' with ⟨bpref, hbpref, hvb⟩
        have hk : k + j = (k + Δf) + (j - Δf) := by omega
        rw [hk]
        rcases validPath_revPrefix_eq_forwardPrefix G hvpref hrevpref hbpref hvb with
          ⟨qpref, hqpref, hvq⟩
        exact ⟨qpref, hqpref.trans hpref, hvq⟩
      · have hjeq : j = Δf + rs'.length + 1 := by omega
        subst hjeq
        have hk : k + (Δf + rs'.length + 1) = (k + Δf + rs'.length) + 1 := by omega
        rw [hk]
        exact ⟨[], List.nil_prefix, by rw [TreasureHuntAlg.pos_eq, hnext]; simp⟩

/-- Prefix-execution theorem for `pathEnumAlg seq` over the first `N` paths `seq 0, ..., seq (N-1)`.
Tracks both the upper bound `≤ ∑ 2|seq i|`, exact equality when every `seq i` is valid from `b`,
and the visited-vertex characterization. -/
private theorem pathEnumAlg_run_prefix (N : ℕ) :
    ∃ (k e : ℕ),
      (pathEnumAlg seq).runState G b k = (b, ⟨N, some (seq N), []⟩, e) ∧
      e ≤ ∑ i ∈ Finset.range N, 2 * (seq i).length ∧
      ((∀ i < N, ∃ t, G.ValidPath b (seq i) t) →
        e = ∑ i ∈ Finset.range N, 2 * (seq i).length) ∧
      (∀ k' ≤ k, (pathEnumAlg seq).pos G b k' = b ∨
        ∃ i < N, ∃ pref, pref <+: seq i ∧ G.ValidPath b pref ((pathEnumAlg seq).pos G b k')) := by
  induction N with
  | zero =>
    refine ⟨0, 0, by simp [pathEnumAlg], by simp, fun _ ↦ by simp, fun k' hk' ↦ ?_⟩
    have hk0 : k' = 0 := by omega
    subst hk0
    exact Or.inl (TreasureHuntAlg.pos_zero _ _ _)
  | succ N ih =>
    rcases ih with ⟨k, e, hrun, hele, heeq, hvis⟩
    rcases pathEnumAlg_traverse_one G seq b N k e hrun with
      ⟨Δ, pref, hpref, hend, hfull, hvisone⟩
    refine ⟨k + Δ, e + 2 * pref.length, hend, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]
      have hlen : pref.length ≤ (seq N).length := List.IsPrefix.length_le hpref
      omega
    · intro hall
      rw [Finset.sum_range_succ]
      have hprev := heeq fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
      rcases hall N (Nat.lt_succ_self N) with ⟨t, ht⟩
      have hpeq := (hfull t ht).1
      rw [hprev, hpeq]
    · intro k' hk'
      by_cases hle : k' ≤ k
      · rcases hvis k' hle with hb | ⟨i, hi, p, hp, hvp⟩
        · exact Or.inl hb
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, p, hp, hvp⟩
      · have hj : k' - k ≤ Δ := by omega
        rcases hvisone (k' - k) hj with ⟨p, hp, hvp⟩
        have hkk : k + (k' - k) = k' := by omega
        rw [hkk] at hvp
        exact Or.inr ⟨N, Nat.lt_succ_self N, p, hp, hvp⟩

end PathEnumAnalysis

/-! ### Theorem 2.1 (`thm:uth`): Universal Treasure Hunt upper bound -/

/-- **Theorem 2.1 (`\label{thm:uth}`, `main.tex:371-374`)**: Algorithm `UTH` finds the treasure in
every connected port-labeled graph `G` (finite or countably infinite degrees) in at most
`2 * w(b, t)` edge traversals (hence `O(w(b, t))`). -/
public theorem uthAlg_finds_treasure_le {V : Type u} (G : PortGraph V) (hconn : G.Connected)
    (b t : V) :
    ∃ k, uthAlg.pos G b k = t ∧ uthAlg.edgeCount G b k ≤ 2 * G.weight b t := by
  by_cases hbt : b = t
  · subst hbt
    exact ⟨0, TreasureHuntAlg.pos_zero _ _ _, by rw [TreasureHuntAlg.edgeCount_zero]; omega⟩
  · rcases G.exists_validPath_weight ((G.connected_iff).1 hconn b t) with ⟨π, hπ, hval⟩
    have hπne : π ≠ [] := by
      intro hnil
      subst hnil
      exact hbt ((G.validPath_nil_iff b t).1 hπ)
    have hπpos : ∀ p ∈ π, 1 ≤ p := G.validPath_pos hπ
    let N := uthIndex π
    have hNpath : uthPath N = π := uthPath_uthIndex hπne hπpos
    have hNlt : N < (pathsUpToVal (G.weight b t)).length := by
      rw [← hval]
      exact uthIndex_lt_length hπne hπpos
    rcases pathEnumAlg_run_prefix G uthPath b N with ⟨k, e, hrun, hele, _, _⟩
    rcases pathEnumAlg_traverse_one G uthPath b N k e hrun with ⟨Δ, _, _, _, hfull, _⟩
    have hπ' : G.ValidPath b (uthPath N) t := by rwa [hNpath]
    rcases (hfull t hπ').2 with ⟨k', _, _, hpos, hedge⟩
    refine ⟨k', hpos, ?_⟩
    have hsum_le : ∑ i ∈ Finset.range (N + 1), 2 * (uthPath i).length ≤
        ∑ i ∈ Finset.range (pathsUpToVal (G.weight b t)).length, 2 * (uthPath i).length :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hNlt)
    have hbound := sum_two_mul_length_uthPath_le (G.weight b t)
    rw [Finset.sum_range_succ] at hsum_le
    unfold uthAlg
    rw [hedge]
    omega

/-- Algorithm `UTH` is a universal treasure hunt algorithm (works on every connected graph in
every universe `u`). -/
public theorem uthAlg_universal : TreasureHuntAlg.IsUniversalTreasureHunt.{0, u} uthAlg := by
  rw [TreasureHuntAlg.isUniversalTreasureHunt_iff]
  intro V G hconn b t
  rcases uthAlg_finds_treasure_le G hconn b t with ⟨k, hpos, _⟩
  exact ⟨k, hpos⟩

/-! ### The infinite tree `T` with all nodes of infinite degree (`SymInfTree`) -/

/-- A reduced word over positive integers: no adjacent equal entries and all entries `≥ 1`. -/
public def IsReduced : List ℕ → Prop
  | [] => True
  | [p] => 1 ≤ p
  | p :: q :: rest => 1 ≤ p ∧ p ≠ q ∧ IsReduced (q :: rest)

private theorem isReduced_cons_iff {p : ℕ} {w : List ℕ} :
    IsReduced (p :: w) ↔ 1 ≤ p ∧ IsReduced w ∧ w.head? ≠ some p := by
  cases w with
  | nil => simp [IsReduced]
  | cons q rest =>
    simp only [IsReduced, List.head?_cons]
    constructor
    · rintro ⟨hp, hpq, hrest⟩
      exact ⟨hp, hrest, fun h ↦ hpq (Option.some.inj h).symm⟩
    · rintro ⟨hp, hrest, hne⟩
      exact ⟨hp, fun h ↦ hne (congrArg some h.symm), hrest⟩

private theorem isReduced_tail {p : ℕ} {w : List ℕ} (h : IsReduced (p :: w)) : IsReduced w :=
  (isReduced_cons_iff.1 h).2.1

/-- Vertices of the symmetric infinite-degree tree `T` (Cayley tree of `*_{p ≥ 1} (ℤ / 2ℤ)`). -/
@[ext]
public structure SymTreeNode where
  /-- Reduced word of positive integers representing the path from the root. -/
  word : List ℕ
  /-- Reducedness invariant: entries are positive and consecutive entries are distinct. -/
  reduced : IsReduced word

namespace SymTreeNode

/-- The root vertex `[]` of `SymInfTree`. -/
public def root : SymTreeNode := ⟨[], trivial⟩

/-- The `j`-th child `[j]` of the root (for `1 ≤ j`). -/
public def child (j : ℕ) (hj : 1 ≤ j) : SymTreeNode := ⟨[j], hj⟩

public theorem root_word : root.word = [] := by rfl

public theorem child_word (j : ℕ) (hj : 1 ≤ j) : (child j hj).word = [j] := by rfl

/-- One step along port `p ≥ 1` in `SymInfTree`: pops `p` if it is at the head, else pushes `p`. -/
public def move (v : SymTreeNode) (p : ℕ) (hp : 1 ≤ p) : SymTreeNode :=
  match h : v.word with
  | [] => ⟨[p], hp⟩
  | q :: rest =>
    if hqp : q = p then
      ⟨rest, isReduced_tail (h ▸ v.reduced)⟩
    else
      ⟨p :: q :: rest, ⟨hp, fun h' ↦ hqp h'.symm, h ▸ v.reduced⟩⟩

public theorem move_word (v : SymTreeNode) (p : ℕ) (hp : 1 ≤ p) :
    (v.move p hp).word =
      match v.word with
      | [] => [p]
      | q :: rest => if q = p then rest else p :: q :: rest := by
  rcases v with ⟨w, hw⟩
  cases w with
  | nil => rfl
  | cons q rest =>
    by_cases hqp : q = p <;> simp [move, hqp]

public theorem move_invol (v : SymTreeNode) (p : ℕ) (hp : 1 ≤ p) :
    (v.move p hp).move p hp = v := by
  ext1
  rw [move_word, move_word]
  rcases v with ⟨w, hw⟩
  cases w with
  | nil => simp
  | cons q rest =>
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      have hne : rest.head? ≠ some q := (isReduced_cons_iff.1 hw).2.2
      cases rest with
      | nil => rfl
      | cons r rs =>
        have hrq : r ≠ q := fun h ↦ hne (by simp [h])
        simp [hrq]
    · simp [hqp]

/-- Bipartition parity of a vertex in `SymInfTree` (word length modulo 2). -/
public def parity (v : SymTreeNode) : Bool :=
  decide (v.word.length % 2 = 1)

public theorem parity_root : root.parity = false := by rfl

public theorem parity_child (j : ℕ) (hj : 1 ≤ j) : (child j hj).parity = true := by
  simp [parity, child]

public theorem parity_move (v : SymTreeNode) (p : ℕ) (hp : 1 ≤ p) :
    (v.move p hp).parity = !v.parity := by
  unfold parity
  rw [move_word]
  rcases v with ⟨w, hw⟩
  cases w with
  | nil => simp
  | cons q rest =>
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, List.length_cons]
      have : rest.length % 2 = 0 ∨ rest.length % 2 = 1 := by omega
      rcases this with h | h <;> simp [h, Nat.add_mod]
    · simp only [hqp, ↓reduceIte, List.length_cons]
      have : rest.length % 2 = 0 ∨ rest.length % 2 = 1 := by omega
      rcases this with h | h <;> simp [h, Nat.add_mod]

end SymTreeNode

/-- The infinite tree `T` with all nodes of countably infinite degree (`main.tex:399-409`),
equipped with symmetric port numbering (each edge carries the same port number at both ends). -/
public def SymInfTree : PortGraph SymTreeNode where
  deg _ := ⊤
  step v p := if hp : 1 ≤ p then some (v.move p hp, p) else none
  step_isSome_iff v p := by
    by_cases hp : 1 ≤ p <;> simp [hp]
  step_symm v p u q h := by
    by_cases hp : 1 ≤ p
    · simp only [hp, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [hp, SymTreeNode.move_invol]
    · simp [hp] at h

public theorem symInfTree_deg (v : SymTreeNode) : SymInfTree.deg v = ⊤ := by rfl

public theorem symInfTree_step_eq {v : SymTreeNode} {p : ℕ} (hp : 1 ≤ p) :
    SymInfTree.step v p = some (v.move p hp, p) := by
  simp [SymInfTree, hp]

public theorem symInfTree_step_zero (v : SymTreeNode) : SymInfTree.step v 0 = none := by
  simp [SymInfTree]

public theorem symInfTree_validPath_to_root (v : SymTreeNode) :
    SymInfTree.ValidPath v v.word SymTreeNode.root := by
  rcases v with ⟨w, hw⟩
  induction w with
  | nil => exact (SymInfTree.validPath_nil_iff _ _).2 rfl
  | cons p rest ih =>
    have hp : 1 ≤ p := (isReduced_cons_iff.1 hw).1
    have hrest : IsReduced rest := (isReduced_cons_iff.1 hw).2.1
    refine SymInfTree.validPath_cons_iff.2 ⟨⟨rest, hrest⟩, p, ?_, ih hrest⟩
    simp [SymInfTree, SymTreeNode.move, hp]

public theorem symInfTree_connected : SymInfTree.Connected := by
  rw [PortGraph.connected_iff]
  intro u v
  have hu : SymInfTree.ValidPath u u.word SymTreeNode.root := symInfTree_validPath_to_root u
  have hv : SymInfTree.ValidPath v v.word SymTreeNode.root := symInfTree_validPath_to_root v
  rcases SymInfTree.validPath_revPath hv with ⟨rev, _, _, hval, _⟩
  exact ⟨u.word ++ rev, SymInfTree.validPath_append_iff.2 ⟨SymTreeNode.root, hu, hval⟩⟩

private theorem count_move_ne (v : SymTreeNode) {p j : ℕ} (hp : 1 ≤ p) (hpj : p ≠ j) :
    (v.move p hp).word.count j = v.word.count j := by
  rw [SymTreeNode.move_word]
  rcases v with ⟨w, hw⟩
  cases w with
  | nil =>
    simp [hpj]
  | cons q rest =>
    by_cases hqp : q = p
    · subst hqp
      simp [hpj]
    · simp [hqp, List.count_cons, hpj]

private theorem count_eq_of_not_mem_validPath {u v : SymTreeNode} {π : List ℕ} {j : ℕ}
    (hval : SymInfTree.ValidPath u π v) (hj : j ∉ π) :
    v.word.count j = u.word.count j := by
  induction π generalizing u with
  | nil =>
    have huv : u = v := (SymInfTree.validPath_nil_iff u v).1 hval
    subst huv; rfl
  | cons p ps ih =>
    rcases (SymInfTree.validPath_cons_iff.1 hval) with ⟨w, q, hsp, hps⟩
    have hpj : p ≠ j := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hjs : j ∉ ps := fun h ↦ hj (List.mem_cons_of_mem p h)
    have hp : 1 ≤ p := (SymInfTree.step_eq_some_bounds hsp).1.1
    simp only [SymInfTree, hp, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩
    rw [ih hps hjs, count_move_ne u hp hpj]

/-- Exact weight `w(root, child j) = 2 * j` in `SymInfTree` (`main.tex:406`). -/
public theorem symInfTree_weight_root_child (j : ℕ) (hj : 1 ≤ j) :
    SymInfTree.weight SymTreeNode.root (SymTreeNode.child j hj) = 2 * j := by
  have hdirect : SymInfTree.ValidPath SymTreeNode.root [j] (SymTreeNode.child j hj) := by
    refine SymInfTree.validPath_cons_iff.2 ⟨SymTreeNode.child j hj, j, ?_,
      (SymInfTree.validPath_nil_iff _ _).2 rfl⟩
    simp [SymInfTree, SymTreeNode.root, SymTreeNode.child, SymTreeNode.move, hj]
  have hle : SymInfTree.weight SymTreeNode.root (SymTreeNode.child j hj) ≤ 2 * j := by
    have h := SymInfTree.weight_le_pairVal hdirect
    rw [pairVal_pathType] at h
    simpa [maxPort_cons, maxPort_nil] using h
  have hge : 2 * j ≤ SymInfTree.weight SymTreeNode.root (SymTreeNode.child j hj) := by
    rcases SymInfTree.exists_validPath_weight
        ((SymInfTree.connected_iff).1 symInfTree_connected SymTreeNode.root
          (SymTreeNode.child j hj)) with ⟨π, hπ, hval⟩
    have hjmem : j ∈ π := by
      by_contra hnot
      have hcnt := count_eq_of_not_mem_validPath hπ hnot
      change [j].count j = ([] : List ℕ).count j at hcnt
      simp at hcnt
    have hmax : j ≤ maxPort π := le_maxPort_of_mem hjmem
    have hlen : 1 ≤ π.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hjmem)
    rw [← hval, pathType_eq]
    calc 2 * j = pairVal (j, 1) := by simp [pairVal_mk]
      _ ≤ pairVal (maxPort π, 1) := pairVal_mono_fst hmax
      _ ≤ pairVal (maxPort π, π.length) := pairVal_mono_snd (by omega) hlen
  omega

/-- Exact reverse weight `w(child j, root) = 2 * j` in `SymInfTree`. -/
public theorem symInfTree_weight_child_root (j : ℕ) (hj : 1 ≤ j) :
    SymInfTree.weight (SymTreeNode.child j hj) SymTreeNode.root = 2 * j := by
  have hdirect : SymInfTree.ValidPath (SymTreeNode.child j hj) [j] SymTreeNode.root :=
    symInfTree_validPath_to_root (SymTreeNode.child j hj)
  have hle : SymInfTree.weight (SymTreeNode.child j hj) SymTreeNode.root ≤ 2 * j := by
    have h := SymInfTree.weight_le_pairVal hdirect
    rw [pairVal_pathType] at h
    simpa [maxPort_cons, maxPort_nil] using h
  have hge : 2 * j ≤ SymInfTree.weight (SymTreeNode.child j hj) SymTreeNode.root := by
    rcases SymInfTree.exists_validPath_weight
        ((SymInfTree.connected_iff).1 symInfTree_connected
          (SymTreeNode.child j hj) SymTreeNode.root) with ⟨π, hπ, hval⟩
    have hjmem : j ∈ π := by
      by_contra hnot
      have hcnt := count_eq_of_not_mem_validPath hπ hnot
      change ([] : List ℕ).count j = [j].count j at hcnt
      simp at hcnt
    have hmax : j ≤ maxPort π := le_maxPort_of_mem hjmem
    have hlen : 1 ≤ π.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hjmem)
    rw [← hval, pathType_eq]
    calc 2 * j = pairVal (j, 1) := by simp [pairVal_mk]
      _ ≤ pairVal (maxPort π, 1) := pairVal_mono_fst hmax
      _ ≤ pairVal (maxPort π, π.length) := pairVal_mono_snd (by omega) hlen
  omega

/-- Exact symmetric weight `W(root, child j) = 2 * j` in `SymInfTree`. -/
public theorem symInfTree_symWeight_root_child (j : ℕ) (hj : 1 ≤ j) :
    SymInfTree.symWeight SymTreeNode.root (SymTreeNode.child j hj) = 2 * j := by
  rw [PortGraph.symWeight_eq, symInfTree_weight_root_child j hj, symInfTree_weight_child_root j hj,
    max_self]

/-! ### General lower bound for visiting `m` distinct children of the root in `SymInfTree` -/

private theorem symInfTree_child_not_adj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p q : ℕ) : SymInfTree.step (SymTreeNode.child a ha) p ≠ some (SymTreeNode.child b hb, q) := by
  intro h
  by_cases hp : 1 ≤ p
  · simp only [SymInfTree, hp, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    have hword : ((SymTreeNode.child a ha).move p hp).word = [b] := congrArg SymTreeNode.word h.1
    rw [SymTreeNode.move_word] at hword
    change (if a = p then [] else [p, a]) = [b] at hword
    by_cases hap : a = p <;> simp [hap] at hword
  · simp [SymInfTree, hp] at h

private theorem exists_step_change {α : Type*} (f : ℕ → α) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hne : f k₁ ≠ f k₂) : ∃ m, k₁ ≤ m ∧ m < k₂ ∧ f m = f k₁ ∧ f (m + 1) ≠ f m := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact absurd rfl hne
  | succ k₂ ih =>
    by_cases hk : k₁ = k₂ + 1
    · subst hk; exact absurd rfl hne
    · have hle' : k₁ ≤ k₂ := by omega
      by_cases heq : f k₁ = f k₂
      · exact ⟨k₂, hle', Nat.lt_succ_self k₂, heq.symm, by rw [← heq]; exact Ne.symm hne⟩
      · rcases ih hle' heq with ⟨m, hm1, hm2, hfm, hchg⟩
        exact ⟨m, hm1, Nat.lt_succ_of_lt hm2, hfm, hchg⟩

private theorem cost_diff_ge_two_of_children (f : ℕ → SymTreeNode) (cost : ℕ → ℕ)
    (hmono : ∀ k₁ k₂, k₁ ≤ k₂ → cost k₁ ≤ cost k₂)
    (hstep : ∀ k, f (k + 1) ≠ f k →
      (∃ p q, SymInfTree.step (f k) p = some (f (k + 1), q)) ∧ cost (k + 1) = cost k + 1)
    {k₁ k₂ a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hle : k₁ ≤ k₂)
    (hf1 : f k₁ = SymTreeNode.child a ha) (hf2 : f k₂ = SymTreeNode.child b hb) :
    cost k₁ + 2 ≤ cost k₂ := by
  have hne : f k₁ ≠ f k₂ := by
    rw [hf1, hf2]
    intro h
    have hw := congrArg SymTreeNode.word h
    change [a] = [b] at hw
    exact hab (List.cons.inj hw).1
  rcases exists_step_change f hle hne with ⟨m, hm1, hm2, hfm, hchg1⟩
  rcases hstep m hchg1 with ⟨⟨p, q, hsp⟩, hcost1⟩
  have hne2 : f (m + 1) ≠ f k₂ := by
    intro heq
    rw [hfm, hf1, heq, hf2] at hsp
    exact symInfTree_child_not_adj ha hb p q hsp
  rcases exists_step_change f (Nat.succ_le_of_lt hm2) hne2 with ⟨m', hm'1, hm'2, _, hchg2⟩
  have hcost2 := (hstep m' hchg2).2
  have hc0 : cost k₁ ≤ cost m := hmono k₁ m hm1
  have hc1 : cost (m + 1) ≤ cost m' := hmono (m + 1) m' hm'1
  have hc2 : cost (m' + 1) ≤ cost k₂ := hmono (m' + 1) k₂ (Nat.succ_le_of_lt hm'2)
  omega

/-- General tree-exploration lower bound: any trajectory on `SymInfTree` starting at `root`
whose cost increments by `1` on each edge move requires cost at least `2 * S.card - 1` to visit
all children `{ child j | j ∈ S }` (`main.tex:405-409`). -/
public theorem symInfTree_visit_children_lb (f : ℕ → SymTreeNode) (cost : ℕ → ℕ)
    (hf0 : f 0 = SymTreeNode.root)
    (hmono : ∀ k₁ k₂, k₁ ≤ k₂ → cost k₁ ≤ cost k₂)
    (hstep : ∀ k, f (k + 1) ≠ f k →
      (∃ p q, SymInfTree.step (f k) p = some (f (k + 1), q)) ∧ cost (k + 1) = cost k + 1)
    (S : Finset ℕ) (hSpos : ∀ j ∈ S, 1 ≤ j) (hSne : S.Nonempty)
    (tVisit : ℕ → ℕ) (htVisit : ∀ j (hj : j ∈ S), f (tVisit j) = SymTreeNode.child j (hSpos j hj)) :
    ∃ j ∈ S, 2 * S.card - 1 ≤ cost (tVisit j) := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    exfalso
    exact (Finset.card_ne_zero.2 hSne) hcard
  | succ m ih =>
    rcases Finset.exists_max_image S tVisit hSne with ⟨jmax, hjmax, hmax⟩
    cases m with
    | zero =>
      refine ⟨jmax, hjmax, ?_⟩
      have hne0 : f 0 ≠ f (tVisit jmax) := by
        rw [hf0, htVisit jmax hjmax]
        intro h
        have hw := congrArg SymTreeNode.word h
        simp [SymTreeNode.root, SymTreeNode.child] at hw
      rcases exists_step_change f (Nat.zero_le _) hne0 with ⟨m₀, _, hm₀lt, _, hchg⟩
      have hc1 := (hstep m₀ hchg).2
      have hc2 := hmono (m₀ + 1) (tVisit jmax) (Nat.succ_le_of_lt hm₀lt)
      omega
    | succ m' =>
      let S' := S.erase jmax
      have hS'card : S'.card = m' + 1 := by
        rw [Finset.card_erase_of_mem hjmax, hcard]
        omega
      have hS'ne : S'.Nonempty := Finset.card_pos.1 (by omega)
      have hS'pos : ∀ j ∈ S', 1 ≤ j := fun j hj ↦ hSpos j (Finset.mem_of_mem_erase hj)
      have hS'vis : ∀ j (hj : j ∈ S'), f (tVisit j) = SymTreeNode.child j (hS'pos j hj) :=
        fun j hj ↦ htVisit j (Finset.mem_of_mem_erase hj)
      rcases ih S' hS'pos hS'ne hS'vis hS'card with ⟨j', hj', hcost'⟩
      have hj'S : j' ∈ S := Finset.mem_of_mem_erase hj'
      have hj'ne : j' ≠ jmax := Finset.ne_of_mem_erase hj'
      have hle : tVisit j' ≤ tVisit jmax := hmax j' hj'S
      have hdiff := cost_diff_ge_two_of_children f cost hmono hstep
        (hSpos j' hj'S) (hSpos jmax hjmax) hj'ne hle (htVisit j' hj'S) (htVisit jmax hjmax)
      refine ⟨jmax, hjmax, ?_⟩
      omega

/-! ### Proposition 2.1 (`lb`): Universal Treasure Hunt lower bound -/

/-- **Proposition 2.1 (`\label{lb}`, `main.tex:399-402`)**: For any universal treasure hunt
algorithm `A` on the infinite tree `SymInfTree` and any weight threshold `B`, there exists an
instance `(b, t)` with `w(b, t) ≥ B` such that every visit of `A` to `t` requires at least
`w(b, t) / 4` edge traversals (`4 * edgeCount ≥ w(b, t)`). -/
public theorem treasureHunt_lower_bound {S : Type u} (A : TreasureHuntAlg S)
    (huniv : A.IsUniversalTreasureHunt.{u, 0}) (B : ℕ) :
    ∃ b t : SymTreeNode,
      B ≤ SymInfTree.weight b t ∧
      (∃ k, A.pos SymInfTree b k = t) ∧
      ∀ k, A.pos SymInfTree b k = t →
        SymInfTree.weight b t ≤ 4 * A.edgeCount SymInfTree b k := by
  classical
  let i := B + 1
  let T : Finset ℕ := Finset.Icc (i + 1) (2 * i)
  have hTpos : ∀ j ∈ T, 1 ≤ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  have hTne : T.Nonempty := ⟨i + 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hTcard : T.card = i := by
    rw [Nat.card_Icc]
    omega
  have hex : ∀ j (hj : j ∈ T), ∃ k, A.pos SymInfTree SymTreeNode.root k =
      SymTreeNode.child j (hTpos j hj) :=
    fun j hj ↦ (TreasureHuntAlg.isUniversalTreasureHunt_iff A).1 huniv
      SymTreeNode SymInfTree symInfTree_connected
      SymTreeNode.root (SymTreeNode.child j (hTpos j hj))
  let tFirst : ℕ → ℕ := fun j ↦
    if hj : j ∈ T then Nat.find (hex j hj) else 0
  have htVisit : ∀ j (hj : j ∈ T),
      A.pos SymInfTree SymTreeNode.root (tFirst j) = SymTreeNode.child j (hTpos j hj) := by
    intro j hj
    simp only [tFirst, hj, ↓reduceDIte]
    exact Nat.find_spec (hex j hj)
  rcases symInfTree_visit_children_lb
      (A.pos SymInfTree SymTreeNode.root)
      (A.edgeCount SymInfTree SymTreeNode.root)
      (TreasureHuntAlg.pos_zero _ _ _)
      (fun k₁ k₂ h ↦ A.edgeCount_mono SymInfTree SymTreeNode.root h)
      (fun k hne ↦ A.step_of_pos_ne SymInfTree SymTreeNode.root k hne)
      T hTpos hTne tFirst htVisit with ⟨r, hrT, hcost⟩
  rw [hTcard] at hcost
  have hrbounds : i + 1 ≤ r ∧ r ≤ 2 * i := Finset.mem_Icc.1 hrT
  let t := SymTreeNode.child r (hTpos r hrT)
  have hw : SymInfTree.weight SymTreeNode.root t = 2 * r :=
    symInfTree_weight_root_child r (hTpos r hrT)
  refine ⟨SymTreeNode.root, t, by omega, hex r hrT, fun k hk ↦ ?_⟩
  have hle_first : tFirst r ≤ k := by
    simp only [tFirst, hrT, ↓reduceDIte]
    exact Nat.find_min' (hex r hrT) hk
  have hmono := A.edgeCount_mono SymInfTree SymTreeNode.root hle_first
  omega

/-- Real-valued form of Proposition 2.1 (`\label{lb}`, `main.tex:401`): the time is at least
`w(b, t) / 4`. -/
public theorem treasureHunt_lower_bound_real {S : Type u} (A : TreasureHuntAlg S)
    (huniv : A.IsUniversalTreasureHunt.{u, 0}) (B : ℕ) :
    ∃ b t : SymTreeNode,
      B ≤ SymInfTree.weight b t ∧
      (∃ k, A.pos SymInfTree b k = t) ∧
      ∀ k, A.pos SymInfTree b k = t →
        (SymInfTree.weight b t : ℝ) / 4 ≤ (A.edgeCount SymInfTree b k : ℝ) := by
  rcases treasureHunt_lower_bound A huniv B with ⟨b, t, hB, hex, hlb⟩
  refine ⟨b, t, hB, hex, fun k hk ↦ ?_⟩
  have hnat : SymInfTree.weight b t ≤ 4 * A.edgeCount SymInfTree b k := hlb k hk
  have hreal : (SymInfTree.weight b t : ℝ) ≤ 4 * (A.edgeCount SymInfTree b k : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ### Discrepancy 1 counterexample (`main.tex:326, 338, 351`): literal `x ≥ 2` `UTH` -/

/-- Vertices of the rooted infinite-degree tree `RootedInfTree`: finite lists of positive
integers (root is `[]`, children of `w` are `k :: w` for `k ≥ 1`). -/
@[ext]
public structure RootedTreeNode where
  /-- Sequence of child indices from the node back to the root. -/
  path : List ℕ
  /-- All child indices are positive integers. -/
  pos : ∀ k ∈ path, 1 ≤ k

namespace RootedTreeNode

/-- The root vertex `[]` of `RootedInfTree`. -/
public def root : RootedTreeNode := ⟨[], fun _ h ↦ by simp at h⟩

/-- The node reached by following port `1` `δ` times from the root (`[1, 1, ..., 1]`). -/
public def spine (δ : ℕ) : RootedTreeNode :=
  ⟨List.replicate δ 1, fun k hk ↦ by rw [List.mem_replicate] at hk; omega⟩

/-- Port-labeled step function of `RootedInfTree`: at the root port `p` goes to child `p`
(entering via parent port `2`); at non-root `k :: rest`, port `2` returns to `rest`, port `1`
goes to child `1`, and port `p ≥ 3` goes to child `p - 1` (entering via port `2`). -/
public def stepFn (v : RootedTreeNode) (p : ℕ) : Option (RootedTreeNode × ℕ) :=
  if hp : 1 ≤ p then
    match h : v.path with
    | [] => some (⟨[p], fun k hk ↦ by simp at hk; omega⟩, 2)
    | k :: rest =>
      if h2 : p = 2 then
        let backPort := if rest = [] then k else if k = 1 then 1 else k + 1
        some (⟨rest, fun x hx ↦ v.pos x (h ▸ List.mem_cons_of_mem k hx)⟩, backPort)
      else if h1 : p = 1 then
        some (⟨1 :: k :: rest, fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hmem
          · exact le_rfl
          · exact v.pos x (h ▸ hmem)⟩, 2)
      else
        some (⟨(p - 1) :: k :: rest, fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hmem
          · omega
          · exact v.pos x (h ▸ hmem)⟩, 2)
  else none

end RootedTreeNode

/-- Connected infinite-degree rooted tree where following port `1` repeatedly descends the
all-1s spine `[1, 1, ..., 1]` without backtracking. -/
public def RootedInfTree : PortGraph RootedTreeNode where
  deg _ := ⊤
  step := RootedTreeNode.stepFn
  step_isSome_iff v p := by
    unfold RootedTreeNode.stepFn
    by_cases hp : 1 ≤ p
    · rcases v with ⟨vp, hvpos⟩
      cases vp with
      | nil => simp [hp]
      | cons k rest =>
        by_cases h2 : p = 2 <;> by_cases h1 : p = 1 <;> simp [hp, h2, h1]
    · simp [hp]
  step_symm v p u q h := by
    unfold RootedTreeNode.stepFn at h ⊢
    by_cases hp : 1 ≤ p
    · simp only [hp, ↓reduceDIte] at h
      rcases v with ⟨vp, hvpos⟩
      cases vp with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp
      | cons k rest =>
        have hk1 : 1 ≤ k := hvpos k List.mem_cons_self
        by_cases hp2 : p = 2
        · subst hp2
          simp only [↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases rest with
          | nil =>
            simp [hk1]
          | cons r rs =>
            by_cases hk : k = 1
            · subst hk
              simp
            · have hne2 : k + 1 ≠ 2 := by omega
              have hge1 : 1 ≤ k + 1 := by omega
              have hk0 : k ≠ 0 := by omega
              simp [hge1, hk, hne2, hk0]
        · by_cases hp1 : p = 1
          · subst hp1
            simp only [hp2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp
          · simp only [hp2, hp1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hp3 : 3 ≤ p := by omega
            have hne1 : p - 1 ≠ 1 := by omega
            have hsub : p - 1 + 1 = p := by omega
            simp [hne1, hsub]
    · simp [hp] at h

private theorem rootedInfTree_validPath_to_root (v : RootedTreeNode) :
    RootedInfTree.ValidPath v (List.replicate v.path.length 2) RootedTreeNode.root := by
  rcases v with ⟨vp, hvpos⟩
  induction vp with
  | nil => exact (RootedInfTree.validPath_nil_iff _ _).2 rfl
  | cons k rest ih =>
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hvpos x (List.mem_cons_of_mem k hx)
    simp only [List.length_cons, List.replicate_succ]
    refine RootedInfTree.validPath_cons_iff.2
      ⟨⟨rest, hrest⟩, (if rest = [] then k else if k = 1 then 1 else k + 1), ?_, ih hrest⟩
    simp [RootedInfTree, RootedTreeNode.stepFn]

public theorem rootedInfTree_connected : RootedInfTree.Connected := by
  rw [PortGraph.connected_iff]
  intro u v
  have hu := rootedInfTree_validPath_to_root u
  have hv := rootedInfTree_validPath_to_root v
  rcases RootedInfTree.validPath_revPath hv with ⟨rev, _, _, hval, _⟩
  exact ⟨List.replicate u.path.length 2 ++ rev,
    RootedInfTree.validPath_append_iff.2 ⟨RootedTreeNode.root, hu, hval⟩⟩

private theorem rootedInfTree_validPath_spine (δ : ℕ) :
    RootedInfTree.ValidPath RootedTreeNode.root (List.replicate δ 1) (RootedTreeNode.spine δ) := by
  induction δ with
  | zero => exact (RootedInfTree.validPath_nil_iff _ _).2 rfl
  | succ δ ih =>
    have hstep : RootedInfTree.step (RootedTreeNode.spine δ) 1 =
        some (RootedTreeNode.spine (δ + 1), 2) := by
      cases δ with
      | zero =>
        simp [RootedInfTree, RootedTreeNode.stepFn, RootedTreeNode.spine]
      | succ d =>
        simp [RootedInfTree, RootedTreeNode.stepFn, RootedTreeNode.spine, List.replicate_succ]
    have hrep : List.replicate (δ + 1) 1 = List.replicate δ 1 ++ [1] :=
      List.replicate_succ'
    rw [hrep]
    exact RootedInfTree.validPath_append_iff.2 ⟨RootedTreeNode.spine δ, ih,
      RootedInfTree.validPath_cons_iff.2 ⟨RootedTreeNode.spine (δ + 1), 2, hstep,
        (RootedInfTree.validPath_nil_iff _ _).2 rfl⟩⟩

private theorem rootedInfTree_weight_spine_le (δ : ℕ) :
    RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ) ≤ δ * 2 ^ δ := by
  have h := RootedInfTree.weight_le_pairVal (rootedInfTree_validPath_spine δ)
  have hmax : maxPort (List.replicate δ 1) ≤ 1 :=
    maxPort_le_iff.2 fun p hp ↦ by rw [List.mem_replicate] at hp; omega
  rw [pairVal_pathType, List.length_replicate] at h
  have hpow : maxPort (List.replicate δ 1) ^ δ ≤ 1 := by
    calc maxPort (List.replicate δ 1) ^ δ ≤ 1 ^ δ := Nat.pow_le_pow_left hmax δ
      _ = 1 := one_pow δ
  calc RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ)
      ≤ δ * 2 ^ δ * maxPort (List.replicate δ 1) ^ δ := h
    _ ≤ δ * 2 ^ δ * 1 := Nat.mul_le_mul_left _ hpow
    _ = δ * 2 ^ δ := mul_one _

private theorem rootedInfTree_step_len_le {u v : RootedTreeNode} {p q : ℕ}
    (h : RootedInfTree.step u p = some (v, q)) :
    v.path.length ≤ u.path.length + 1 ∧
      (v.path.length = u.path.length + 1 →
        ∃ c, v.path = c :: u.path ∧ (c = 1 → p = 1)) := by
  unfold RootedInfTree RootedTreeNode.stepFn at h
  by_cases hp : 1 ≤ p
  · simp only [hp, ↓reduceDIte] at h
    rcases u with ⟨up, hupos⟩
    cases up with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, fun _ ↦ ⟨p, rfl, id⟩⟩
    | cons k rest =>
      by_cases hp2 : p = 2
      · simp only [hp2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simp; omega, fun hlen ↦ by simp at hlen; omega⟩
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [hp2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨le_rfl, fun _ ↦ ⟨1, rfl, fun _ ↦ rfl⟩⟩
        · simp only [hp2, hp1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨le_rfl, fun _ ↦ ⟨p - 1, rfl, fun h1 ↦ by omega⟩⟩
  · simp [hp] at h

private theorem rootedInfTree_validPath_len_le {u v : RootedTreeNode} {π : List ℕ}
    (h : RootedInfTree.ValidPath u π v) : v.path.length ≤ u.path.length + π.length := by
  induction π generalizing u with
  | nil =>
    have huv := (RootedInfTree.validPath_nil_iff u v).1 h
    subst huv; simp
  | cons p ps ih =>
    rcases (RootedInfTree.validPath_cons_iff.1 h) with ⟨w, q, hsp, hps⟩
    have h1 := (rootedInfTree_step_len_le hsp).1
    have h2 := ih hps
    simp only [List.length_cons]
    omega

private theorem rootedInfTree_path_to_spine_eq {u : RootedTreeNode} {π : List ℕ} {δ : ℕ}
    (hval : RootedInfTree.ValidPath u π (RootedTreeNode.spine δ))
    (hlen : u.path.length + π.length = δ) :
    ∀ p ∈ π, p = 1 := by
  induction π generalizing u with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    rcases (RootedInfTree.validPath_cons_iff.1 hval) with ⟨w, q, hsp, hps⟩
    have h1 := rootedInfTree_step_len_le hsp
    have h2 := rootedInfTree_validPath_len_le hps
    simp only [RootedTreeNode.spine, List.length_replicate] at h2
    simp only [List.length_cons] at hlen
    have hwlen : w.path.length = u.path.length + 1 := by omega
    rcases h1.2 hwlen with ⟨c, hwpath, hc1⟩
    have hps_all1 : ∀ r ∈ ps, r = 1 := ih hps (by omega)
    have hw_suffix : ∀ (v₁ v₂ : RootedTreeNode) (σ : List ℕ),
        RootedInfTree.ValidPath v₁ σ v₂ → v₁.path.length + σ.length = v₂.path.length →
        v₁.path <:+ v₂.path := by
      intro v₁ v₂ σ hσ hσlen
      induction σ generalizing v₁ with
      | nil =>
        have := (RootedInfTree.validPath_nil_iff v₁ v₂).1 hσ
        subst this; exact List.suffix_rfl
      | cons r rs ihr =>
        rcases (RootedInfTree.validPath_cons_iff.1 hσ) with ⟨z, s, hsr, hzs⟩
        have hz1 := rootedInfTree_step_len_le hsr
        have hz2 := rootedInfTree_validPath_len_le hzs
        simp only [List.length_cons] at hσlen
        have hzlen : z.path.length = v₁.path.length + 1 := by omega
        rcases hz1.2 hzlen with ⟨c', hzpath, _⟩
        have hsuf := ihr z hzs (by omega)
        rw [hzpath] at hsuf
        exact (List.suffix_cons c' v₁.path).trans hsuf
    have hsuf := hw_suffix w (RootedTreeNode.spine δ) ps hps (by simp [RootedTreeNode.spine]; omega)
    rw [hwpath] at hsuf
    have hcmem : c ∈ (RootedTreeNode.spine δ).path :=
      hsuf.subset List.mem_cons_self
    simp only [RootedTreeNode.spine, List.mem_replicate] at hcmem
    have hp1 : p = 1 := hc1 hcmem.2
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hrmem
    · exact hp1
    · exact hps_all1 r hrmem

/-- Any path `π` with `2 ≤ maxPort π` having a prefix reaching `spine δ` in `RootedInfTree`
must have length at least `δ + 1`, hence `pairVal (pathType π) ≥ (δ + 1) * 4 ^ (δ + 1)`. -/
private theorem rootedInfTree_literal_path_val_ge {π pref : List ℕ} {δ : ℕ}
    (hm2 : 2 ≤ maxPort π) (hpref : pref <+: π)
    (hval : RootedInfTree.ValidPath RootedTreeNode.root pref (RootedTreeNode.spine δ)) :
    (δ + 1) * 4 ^ (δ + 1) ≤ pairVal (pathType π) := by
  have hlen_ge : δ ≤ pref.length := by
    have h := rootedInfTree_validPath_len_le hval
    simpa [RootedTreeNode.root, RootedTreeNode.spine] using h
  have hπlen : δ + 1 ≤ π.length := by
    have hple : pref.length ≤ π.length := List.IsPrefix.length_le hpref
    by_cases heq : pref.length = δ
    · have hall1 : ∀ p ∈ pref, p = 1 :=
        rootedInfTree_path_to_spine_eq hval (by simpa [RootedTreeNode.root] using heq)
      have hne : pref ≠ π := by
        intro hEq
        subst hEq
        have hmax1 : maxPort pref ≤ 1 := maxPort_le_iff.2 fun p hp ↦ by rw [hall1 p hp]
        omega
      rcases hpref with ⟨tail, htail⟩
      cases tail with
      | nil => exact absurd (by simpa using htail) hne
      | cons x xs =>
        have := congrArg List.length htail
        simp at this
        omega
    · omega
  rw [pathType_eq]
  have h4 : (4 : ℕ) ^ (δ + 1) = 2 ^ (δ + 1) * 2 ^ (δ + 1) := by
    calc (4 : ℕ) ^ (δ + 1) = (2 * 2) ^ (δ + 1) := by norm_num
      _ = 2 ^ (δ + 1) * 2 ^ (δ + 1) := mul_pow 2 2 (δ + 1)
  calc (δ + 1) * 4 ^ (δ + 1)
      = (δ + 1) * 2 ^ (δ + 1) * 2 ^ (δ + 1) := by rw [h4, mul_assoc]
    _ = pairVal (2, δ + 1) := (pairVal_mk 2 (δ + 1)).symm
    _ ≤ pairVal (maxPort π, δ + 1) := pairVal_mono_fst hm2
    _ ≤ pairVal (maxPort π, π.length) := pairVal_mono_snd (by omega) hπlen

private theorem rootedInfTree_validPath_of_pos (u : RootedTreeNode) (π : List ℕ)
    (hpos : ∀ p ∈ π, 1 ≤ p) : ∃ v, RootedInfTree.ValidPath u π v := by
  induction π generalizing u with
  | nil => exact ⟨u, (RootedInfTree.validPath_nil_iff u u).2 rfl⟩
  | cons p ps ih =>
    have hp : 1 ≤ p := hpos p List.mem_cons_self
    rcases RootedInfTree.exists_step_of_le_deg (v := u) hp le_top with ⟨w, q, hsp⟩
    rcases ih w (fun r hr ↦ hpos r (List.mem_cons_of_mem p hr)) with ⟨v, hv⟩
    exact ⟨v, RootedInfTree.validPath_cons_iff.2 ⟨w, q, hsp, hv⟩⟩

private theorem quad_lt_four_pow_two (C : ℕ) : C * (C + 4) + 2 < 4 * 2 ^ (C + 4) := by
  induction C with
  | zero => decide
  | succ c ih =>
    have hpow : 2 ^ (c + 1 + 4) = 2 * 2 ^ (c + 4) := by
      have : c + 1 + 4 = (c + 4) + 1 := by omega
      rw [this, pow_succ']
    have hlin : 2 * c + 5 ≤ 4 * 2 ^ (c + 4) := by
      have hge : ∀ n, n + 1 ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ']; omega
      have := hge (c + 4)
      omega
    rw [hpow]
    nlinarith

/-- **Discrepancy 1 counterexample (`main.tex:326, 338, 351`)**: the literal `x ≥ 2` specification
of Algorithm `UTH` is **not** `O(w(b, t))` — for every constant `C : ℕ`, there exists an instance
`(b, t)` on the connected infinite-degree tree `RootedInfTree` such that `uthLiteralAlg` performs
strictly more than `C * w(b, t)` edge traversals before ever visiting `t`. -/
public theorem uthLiteral_not_O_weight (C : ℕ) :
    ∃ (b t : RootedTreeNode), b ≠ t ∧
      ∀ k, uthLiteralAlg.pos RootedInfTree b k = t →
        C * RootedInfTree.weight b t < uthLiteralAlg.edgeCount RootedInfTree b k := by
  let δ := C + 4
  let W₀ := (δ + 1) * 4 ^ (δ + 1) - 1
  let N₀ := (pathsUpToValLiteral W₀).length
  rcases pathEnumAlg_run_prefix RootedInfTree uthPathLiteral RootedTreeNode.root N₀ with
    ⟨k₀, e₀, hrun₀, _, heeq₀, hvis₀⟩
  have hall_valid :
      ∀ i < N₀, ∃ v, RootedInfTree.ValidPath RootedTreeNode.root (uthPathLiteral i) v := by
    intro i hi
    have hmem : uthPathLiteral i ∈ pathsUpToValLiteral W₀ := by
      rw [uthPathLiteral_eq_getElem hi]
      exact List.getElem_mem hi
    exact rootedInfTree_validPath_of_pos RootedTreeNode.root _
      (mem_pathsUpToValLiteral_iff.1 hmem).2.1
  have he₀_eq : e₀ = ∑ i ∈ Finset.range N₀, 2 * (uthPathLiteral i).length := heeq₀ hall_valid
  let M := 2 * 4 ^ δ - 1
  have h4pos : 1 ≤ 4 ^ δ := Nat.one_le_pow δ 4 (by omega)
  have hW₀_ge : 2 * (M + 1) ≤ W₀ := by
    have h4succ : 4 ^ (δ + 1) = 4 * 4 ^ δ := pow_succ' 4 δ
    have hmul : 2 * (4 * 4 ^ δ) ≤ (δ + 1) * (4 * 4 ^ δ) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W₀, M]
    rw [h4succ]
    omega
  have hsingle_mem : ∀ j ∈ Finset.range M, [j + 2] ∈ pathsUpToValLiteral W₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine mem_pathsUpToValLiteral_iff.2 ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; omega
    · simp only [maxPort_cons, maxPort_nil, Nat.max_zero]; omega
    · rw [pairVal_pathType]
      simp only [maxPort_cons, maxPort_nil, Nat.max_zero, List.length_singleton, pow_one, one_mul]
      omega
  have hN₀_ge : M ≤ N₀ := by
    let singletons : List (List ℕ) := (List.range M).map fun j ↦ [j + 2]
    have hnodup : singletons.Nodup := by
      refine List.Nodup.map ?_ List.nodup_range
      intro a b hab; injection hab with h; omega
    have hcard : singletons.toFinset.card ≤ (pathsUpToValLiteral W₀).toFinset.card := by
      refine Finset.card_le_card fun π hπ ↦ List.mem_toFinset.2 ?_
      rcases List.mem_map.1 (List.mem_toFinset.1 hπ) with ⟨j, hj, rfl⟩
      exact hsingle_mem j (Finset.mem_range.2 (List.mem_range.1 hj))
    rw [List.toFinset_card_of_nodup hnodup,
      List.toFinset_card_of_nodup (pathsUpToValLiteral_nodup W₀)] at hcard
    simpa [singletons, N₀] using hcard
  have he₀_ge : 2 * M ≤ e₀ := by
    rw [he₀_eq]
    have hge2 : ∀ i ∈ Finset.range N₀, 2 ≤ 2 * (uthPathLiteral i).length := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hmem : uthPathLiteral i ∈ pathsUpToValLiteral W₀ := by
        rw [uthPathLiteral_eq_getElem hi]
        exact List.getElem_mem hi
      have hne := (mem_pathsUpToValLiteral_iff.1 hmem).1
      have hlen := List.length_pos_of_ne_nil hne
      omega
    calc 2 * M ≤ 2 * N₀ := by omega
      _ = ∑ _i ∈ Finset.range N₀, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range N₀, 2 * (uthPathLiteral i).length := Finset.sum_le_sum hge2
  have hnot_vis : ∀ k' ≤ k₀,
      uthLiteralAlg.pos RootedInfTree RootedTreeNode.root k' ≠ RootedTreeNode.spine δ := by
    intro k' hk' heq
    change (pathEnumAlg uthPathLiteral).pos RootedInfTree RootedTreeNode.root k' =
      RootedTreeNode.spine δ at heq
    rcases hvis₀ k' hk' with hroot | ⟨i, hi, pref, hpref, hvp⟩
    · have hEq : RootedTreeNode.root = RootedTreeNode.spine δ := hroot.symm.trans heq
      have hlen := congrArg (fun v : RootedTreeNode ↦ v.path.length) hEq
      simp [RootedTreeNode.root, RootedTreeNode.spine] at hlen
    · rw [heq] at hvp
      have hmem : uthPathLiteral i ∈ pathsUpToValLiteral W₀ := by
        rw [uthPathLiteral_eq_getElem hi]
        exact List.getElem_mem hi
      rcases mem_pathsUpToValLiteral_iff.1 hmem with ⟨_, _, hm2, hvalle⟩
      have hvalge := rootedInfTree_literal_path_val_ge hm2 hpref hvp
      have hpos : 1 ≤ (δ + 1) * 4 ^ (δ + 1) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
  have hpow_strict : C * δ + 2 < 4 * 2 ^ δ := quad_lt_four_pow_two C
  have hw_le : RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ) ≤ δ * 2 ^ δ :=
    rootedInfTree_weight_spine_le δ
  have h4eq : 4 ^ δ = 2 ^ δ * 2 ^ δ := by
    calc (4 : ℕ) ^ δ = (2 * 2) ^ δ := by norm_num
      _ = 2 ^ δ * 2 ^ δ := mul_pow 2 2 δ
  have hstrict : C * RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ) < 2 * M := by
    have h1 : C * RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ) ≤
        (C * δ) * 2 ^ δ := by
      calc C * RootedInfTree.weight RootedTreeNode.root (RootedTreeNode.spine δ)
          ≤ C * (δ * 2 ^ δ) := Nat.mul_le_mul_left C hw_le
        _ = (C * δ) * 2 ^ δ := (mul_assoc _ _ _).symm
    have h2m : 2 * M = (4 * 2 ^ δ) * 2 ^ δ - 2 := by
      dsimp only [M]
      rw [h4eq]
      have hpos : 1 ≤ 2 ^ δ * 2 ^ δ := by rw [← h4eq]; exact h4pos
      have hassoc : 2 * (2 * (2 ^ δ * 2 ^ δ)) = (4 * 2 ^ δ) * 2 ^ δ := by ring
      omega
    have h2pos : 1 ≤ 2 ^ δ := Nat.one_le_pow δ 2 (by omega)
    have h3 : (C * δ) * 2 ^ δ + 2 < 4 * 2 ^ δ * 2 ^ δ := by
      calc (C * δ) * 2 ^ δ + 2
          ≤ (C * δ) * 2 ^ δ + 2 * 2 ^ δ := by omega
        _ = (C * δ + 2) * 2 ^ δ := by ring
        _ < (4 * 2 ^ δ) * 2 ^ δ := Nat.mul_lt_mul_of_pos_right hpow_strict (by omega)
    have h4assoc : 4 * (2 ^ δ * 2 ^ δ) = (4 * 2 ^ δ) * 2 ^ δ := by ring
    omega
  refine ⟨RootedTreeNode.root, RootedTreeNode.spine δ, ?_, fun k hk ↦ ?_⟩
  · intro heq
    have hlen := congrArg (fun v : RootedTreeNode ↦ v.path.length) heq
    simp [RootedTreeNode.root, RootedTreeNode.spine] at hlen
  · have hk_gt : k₀ < k := by
      by_contra hle
      exact hnot_vis k (by omega) hk
    have hmono := uthLiteralAlg.edgeCount_mono RootedInfTree RootedTreeNode.root (le_of_lt hk_gt)
    have hek0 : uthLiteralAlg.edgeCount RootedInfTree RootedTreeNode.root k₀ = e₀ := by
      rw [TreasureHuntAlg.edgeCount_eq]
      change ((pathEnumAlg uthPathLiteral).runState RootedInfTree RootedTreeNode.root k₀).2.2 = e₀
      rw [hrun₀]
    omega

end Papers.arxiv_2310_01136
