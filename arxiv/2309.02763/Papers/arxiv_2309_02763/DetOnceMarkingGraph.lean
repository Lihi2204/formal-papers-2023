module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Sink-Pruned Pre-Marking Configuration Graph for Deterministic Once-Marking `1-LA`s

This module defines the sink-pruned pre-marking functional configuration graph `G_pre` (`preNext`),
exact functional paths (`FunPath`), backward-tree membership (`InSubtree`), and ordered local
predecessor search (`firstPredFrom`, `nextPredFrom`) used by the cubic-state `2DFA` simulation
of deterministic once-marking `1`-limited automata (Theorem 5, `th:det-OM`, `main.tex:761-922`) in
Giovanni Pighizzini and Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"*
(`arXiv:2309.02763`).

Removing outgoing edges from all marking configurations ensures every candidate marking root is a
sink of `G_pre` whose backward component is a cycle-free finite tree.

## Main definitions and results

- `IsMarkingTrans`, `IsPreEdge`, `PreNode`, `preNext`: sink-pruned pre-marking functional graph.
- `FunPath`, `InSubtree`, `funPath_sink_unique`, `funPath_preNode_lt_of_sink`: backward-tree
  acyclicity and sink uniqueness.
- `firstPredFrom`, `nextPredFrom`: `e`-ordered local predecessor search for space-bounded DFS.
-/

public section

namespace Papers.arxiv_2309_02763

section FunctionalGraph

/-- Lift an input tape symbol `TapeSym α` to its unmarked counterpart in `TapeSym (MarkedSym α)`. -/
def liftTapeSym {α : Type*} : TapeSym α → TapeSym (MarkedSym α)
  | .lend => .lend
  | .rend => .rend
  | .sym a => .sym (.unmarked a)

/-- `liftTapeSym` maps `.lend` to `.lend`. -/
@[simp] lemma liftTapeSym_lend {α : Type*} :
    liftTapeSym (.lend : TapeSym α) = .lend := by rfl

/-- `liftTapeSym` maps `.rend` to `.rend`. -/
@[simp] lemma liftTapeSym_rend {α : Type*} :
    liftTapeSym (.rend : TapeSym α) = .rend := by rfl

/-- `liftTapeSym` maps `.sym a` to `.sym (.unmarked a)`. -/
@[simp] lemma liftTapeSym_sym {α : Type*} (a : α) :
    liftTapeSym (.sym a : TapeSym α) = .sym (.unmarked a) := by rfl

/-- Unmarked tape symbol at valid head position `i : Fin (w.length + 2)` on input `w`. -/
def rawSymAt {α : Type*} (w : List α) (i : Fin (w.length + 2)) : TapeSym α :=
  if h0 : i.val = 0 then .lend
  else if h1 : i.val ≤ w.length then .sym w[i.val - 1]
  else .rend

/-- `rawSymAt` at position `0` is `.lend`. -/
lemma rawSymAt_zero {α : Type*} (w : List α) :
    rawSymAt w ⟨0, by omega⟩ = .lend := by
  simp [rawSymAt]

/-- `rawSymAt` at an interior position `1 ≤ p ≤ w.length` is `.sym w[p - 1]`. -/
lemma rawSymAt_cell {α : Type*} (w : List α) {p : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ w.length) :
    rawSymAt w ⟨p, by omega⟩ = .sym (w[p - 1]'(by omega)) := by
  have h0 : p ≠ 0 := by omega
  simp [rawSymAt, h0, hple]

/-- `rawSymAt` at position `w.length + 1` is `.rend`. -/
lemma rawSymAt_rend {α : Type*} (w : List α) :
    rawSymAt w ⟨w.length + 1, by omega⟩ = .rend := by
  have h1 : ¬ w.length + 1 ≤ w.length := by omega
  simp [rawSymAt, h1]

/-- Characterization of when `rawSymAt w i = .lend`. -/
lemma rawSymAt_eq_lend_iff {α : Type*} (w : List α) (i : Fin (w.length + 2)) :
    rawSymAt w i = .lend ↔ i.val = 0 := by
  unfold rawSymAt
  split_ifs with h0 h1
  · simp [h0]
  · simp [h0]
  · simp [h0]

/-- Characterization of when `rawSymAt w i = .rend`. -/
lemma rawSymAt_eq_rend_iff {α : Type*} (w : List α) (i : Fin (w.length + 2)) :
    rawSymAt w i = .rend ↔ i.val = w.length + 1 := by
  unfold rawSymAt
  split_ifs with h0 h1
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro h; cases h
    · intro h; omega
  · have : i.val = w.length + 1 := by omega
    simp [this]

/-- The unique outgoing transition of a deterministic `1-LA` on `(q, s)`, if any. -/
noncomputable def detStep {Q α Γ : Type*} (M : OneLimitedAutomaton Q α Γ)
    (q : Q) (s : TapeSym Γ) : Option (Q × Γ × Dir) :=
  match Classical.dec (∃ t, t ∈ M.step q s) with
  | isTrue h => some (Classical.choose h)
  | isFalse _ => none

/-- For deterministic `M`, `detStep M q s = some t` iff `t ∈ M.step q s`. -/
lemma detStep_eq_some_iff {Q α Γ : Type*} {M : OneLimitedAutomaton Q α Γ}
    (hdet : M.IsDeterministic) (q : Q) (s : TapeSym Γ) (t : Q × Γ × Dir) :
    detStep M q s = some t ↔ t ∈ M.step q s := by
  unfold detStep
  cases hdec : Classical.dec (∃ t', t' ∈ M.step q s) with
  | isTrue h =>
    simp only [Option.some.injEq]
    constructor
    · intro heq; rw [← heq]; exact Classical.choose_spec h
    · intro ht
      exact (OneLimitedAutomaton.isDeterministic_iff M).mp hdet q s (Classical.choose_spec h) ht
  | isFalse h =>
    constructor
    · intro heq; cases heq
    · intro ht; exact False.elim (h ⟨t, ht⟩)

/-- `detStep M q s = none` iff `M.step q s` is empty. -/
lemma detStep_eq_none_iff {Q α Γ : Type*} (M : OneLimitedAutomaton Q α Γ)
    (q : Q) (s : TapeSym Γ) :
    detStep M q s = none ↔ ∀ t, t ∉ M.step q s := by
  unfold detStep
  cases hdec : Classical.dec (∃ t', t' ∈ M.step q s) with
  | isTrue h =>
    simp only [reduceCtorEq, false_iff, not_forall, Classical.not_not]
    exact h
  | isFalse h =>
    simp only [true_iff]
    intro t ht; exact h ⟨t, ht⟩

/-- Predicate stating that `M` executes a marking transition `a ↦ a•` from `(q, s)`. -/
def IsMarkingTrans {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (q : Q) (s : TapeSym (MarkedSym α)) : Prop :=
  ∃ a q' d, s = .sym (.unmarked a) ∧ (q', .marked a, d) ∈ M.step q (.sym (.unmarked a))

/-- Unfolding characterization of `IsMarkingTrans`. -/
lemma isMarkingTrans_iff {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (q : Q) (s : TapeSym (MarkedSym α)) :
    IsMarkingTrans M q s ↔
      ∃ a q' d, s = .sym (.unmarked a) ∧ (q', .marked a, d) ∈ M.step q (.sym (.unmarked a)) :=
  Iff.rfl

/-- No transition on the left endmarker `.lend` is a marking transition. -/
lemma not_isMarkingTrans_lend {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (q : Q) : ¬ IsMarkingTrans M q .lend := by
  rintro ⟨_, _, _, h, _⟩; cases h

/-- No transition on the right endmarker `.rend` is a marking transition. -/
lemma not_isMarkingTrans_rend {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (q : Q) : ¬ IsMarkingTrans M q .rend := by
  rintro ⟨_, _, _, h, _⟩; cases h

/-- Local pre-marking edge predicate: from state `r` reading `s`, `M` takes a non-marking step
in direction `d` entering state `q` without leaving the tape bounds `[0, |w| + 1]`. -/
def IsPreEdge {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (r : Q) (s : TapeSym α) (d : Dir) (q : Q) : Prop :=
  ¬ IsMarkingTrans M r (liftTapeSym s) ∧
  (∃ γ, (q, γ, d) ∈ M.step r (liftTapeSym s)) ∧
  ¬ (s = .lend ∧ d = Dir.left) ∧
  ¬ (s = .rend ∧ d = Dir.right)

/-- Unfolding characterization of `IsPreEdge`. -/
lemma isPreEdge_iff {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (r : Q) (s : TapeSym α) (d : Dir) (q : Q) :
    IsPreEdge M r s d q ↔
      ¬ IsMarkingTrans M r (liftTapeSym s) ∧
      (∃ γ, (q, γ, d) ∈ M.step r (liftTapeSym s)) ∧
      ¬ (s = .lend ∧ d = Dir.left) ∧
      ¬ (s = .rend ∧ d = Dir.right) :=
  Iff.rfl

/-- Vertex type `Q × Fin (w.length + 2)` of the pre-marking functional graph `G_pre`. -/
abbrev PreNode (Q : Type*) {α : Type*} (w : List α) := Q × Fin (w.length + 2)

/-- Functional successor in `G_pre`: removes outgoing edges from all marking configurations and
from halted transitions past `⊲`. -/
noncomputable def preNext {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (w : List α) (v : PreNode Q w) : Option (PreNode Q w) :=
  let s := rawSymAt w v.2
  match Classical.dec (IsMarkingTrans M v.1 (liftTapeSym s)) with
  | isTrue _ => none
  | isFalse _ =>
    match detStep M v.1 (liftTapeSym s) with
    | none => none
    | some (q', _, d) =>
      match d with
      | .left =>
        if h0 : v.2.val = 0 then none else some (q', ⟨v.2.val - 1, by omega⟩)
      | .right =>
        if hr : v.2.val = w.length + 1 then none else some (q', ⟨v.2.val + 1, by omega⟩)

/-- Characterization of `preNext M w u = some v` via `IsPreEdge`. -/
lemma preNext_eq_some_iff {Q α : Type*} {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (hdet : M.IsDeterministic) (w : List α) (u v : PreNode Q w) :
    preNext M w u = some v ↔
      ∃ d : Dir, IsPreEdge M u.1 (rawSymAt w u.2) d v.1 ∧ v.2.val = d.stepPos u.2.val := by
  unfold preNext
  dsimp only
  cases hmk : Classical.dec (IsMarkingTrans M u.1 (liftTapeSym (rawSymAt w u.2))) with
  | isTrue hm =>
    simp only [reduceCtorEq, false_iff, not_exists]
    intro d hd; exact hd.1.1 hm
  | isFalse hm =>
    cases hst : detStep M u.1 (liftTapeSym (rawSymAt w u.2)) with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists]
      intro d hd
      rcases hd.1.2.1 with ⟨γ, htr⟩
      exact (detStep_eq_none_iff M _ _).mp hst _ htr
    | some tr =>
      rcases tr with ⟨q', γ', d'⟩
      have htr' : (q', γ', d') ∈ M.step u.1 (liftTapeSym (rawSymAt w u.2)) :=
        (detStep_eq_some_iff hdet _ _ _).mp hst
      cases d' with
      | left =>
        dsimp only
        split_ifs with h0
        · simp only [false_iff, not_exists]
          intro d hd
          rcases hd.1.2.1 with ⟨γ, htr⟩
          have heq := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr htr'
          have hd_eq : d = Dir.left := congrArg (fun x => x.2.2) heq
          exact hd.1.2.2.1 ⟨(rawSymAt_eq_lend_iff w u.2).mpr h0, hd_eq⟩
        · simp only [Option.some.injEq]
          constructor
          · intro heq
            subst heq
            refine ⟨Dir.left, ⟨hm, ⟨γ', htr'⟩, ?_, by simp⟩, rfl⟩
            rintro ⟨hlend, -⟩
            exact h0 ((rawSymAt_eq_lend_iff w u.2).mp hlend)
          · rintro ⟨d, ⟨_, ⟨γ, htr⟩, _, _⟩, hpos⟩
            have heq := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr htr'
            have hq : v.1 = q' := congrArg Prod.fst heq
            have hd_eq : d = Dir.left := congrArg (fun x => x.2.2) heq
            subst hd_eq
            ext
            · exact hq.symm
            · exact hpos.symm
      | right =>
        dsimp only
        split_ifs with hr
        · simp only [false_iff, not_exists]
          intro d hd
          rcases hd.1.2.1 with ⟨γ, htr⟩
          have heq := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr htr'
          have hd_eq : d = Dir.right := congrArg (fun x => x.2.2) heq
          exact hd.1.2.2.2 ⟨(rawSymAt_eq_rend_iff w u.2).mpr hr, hd_eq⟩
        · simp only [Option.some.injEq]
          constructor
          · intro heq
            subst heq
            refine ⟨Dir.right, ⟨hm, ⟨γ', htr'⟩, by simp, ?_⟩, rfl⟩
            rintro ⟨hrend, -⟩
            exact hr ((rawSymAt_eq_rend_iff w u.2).mp hrend)
          · rintro ⟨d, ⟨_, ⟨γ, htr⟩, _, _⟩, hpos⟩
            have heq := (OneLimitedAutomaton.isDeterministic_iff M).mp hdet _ _ htr htr'
            have hq : v.1 = q' := congrArg Prod.fst heq
            have hd_eq : d = Dir.right := congrArg (fun x => x.2.2) heq
            subst hd_eq
            ext
            · exact hq.symm
            · exact hpos.symm

/-- Any node executing a marking transition is a sink in `G_pre`. -/
lemma preNext_eq_none_of_marking {Q α : Type*} (M : OneLimitedAutomaton Q α (MarkedSym α))
    (w : List α) {v : PreNode Q w} (hm : IsMarkingTrans M v.1 (liftTapeSym (rawSymAt w v.2))) :
    preNext M w v = none := by
  unfold preNext
  dsimp only
  cases hdec : Classical.dec (IsMarkingTrans M v.1 (liftTapeSym (rawSymAt w v.2))) with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hm)

/-! ### Finite Functional Graph Backward Trees -/

/-- Exact `k`-step functional reachability `f^[k] u = v`. -/
inductive FunPath {V : Type*} (f : V → Option V) : ℕ → V → V → Prop
  | zero (x : V) : FunPath f 0 x x
  | succ {k : ℕ} {x y z : V} : f x = some y → FunPath f k y z → FunPath f (k + 1) x z

/-- Transitivity of `FunPath`. -/
lemma funPath_trans {V : Type*} {f : V → Option V} {k₁ k₂ : ℕ} {x y z : V}
    (h1 : FunPath f k₁ x y) (h2 : FunPath f k₂ y z) : FunPath f (k₁ + k₂) x z := by
  induction h1 with
  | zero => simpa using h2
  | succ hxy _ ih =>
    have := FunPath.succ hxy (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma funPath_sink_eq {V : Type*} {f : V → Option V} {r : V} (hsink : f r = none) :
    ∀ {k : ℕ} {z : V}, FunPath f k r z → k = 0 ∧ z = r
  | 0, _, FunPath.zero _ => ⟨rfl, rfl⟩
  | _ + 1, _, FunPath.succ h _ => by rw [hsink] at h; cases h

/-- In a deterministic functional graph, any two paths from `x` to sinks `r₁, r₂` have the same
length and hit the same sink. -/
lemma funPath_sink_unique {V : Type*} {f : V → Option V} {r₁ r₂ : V}
    (hs1 : f r₁ = none) (hs2 : f r₂ = none) :
    ∀ {k₁ k₂ : ℕ} {x : V}, FunPath f k₁ x r₁ → FunPath f k₂ x r₂ → k₁ = k₂ ∧ r₁ = r₂
  | 0, k₂, _, FunPath.zero _, h2 => by
    rcases funPath_sink_eq hs1 h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | k₁ + 1, 0, _, h1, FunPath.zero _ => by
    rcases funPath_sink_eq hs2 h1 with ⟨h, rfl⟩
    cases h
  | k₁ + 1, k₂ + 1, _, FunPath.succ h1 t1, FunPath.succ h2 t2 => by
    rw [h1] at h2
    cases h2
    rcases funPath_sink_unique hs1 hs2 t1 t2 with ⟨hk, hr⟩
    exact ⟨congrArg Nat.succ hk, hr⟩

/-- Any path to a sink in a finite functional graph has length `< Fintype.card V` (no cycles). -/
lemma funPath_lt_card_of_sink {V : Type*} [Fintype V] {f : V → Option V}
    {r : V} (hsink : f r = none) {k : ℕ} {x : V} (h : FunPath f k x r) :
    k < Fintype.card V := by
  have hex : ∀ t, t ≤ k → ∃ y, FunPath f t x y ∧ FunPath f (k - t) y r := by
    clear hsink
    induction h with
    | zero x =>
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨x, FunPath.zero x, FunPath.zero x⟩
    | @succ m a b z hab hrest ih =>
      intro t ht
      cases t with
      | zero => exact ⟨a, FunPath.zero a, FunPath.succ hab hrest⟩
      | succ t =>
        rcases ih t (by omega) with ⟨y, hy1, hy2⟩
        refine ⟨y, FunPath.succ hab hy1, ?_⟩
        simpa [Nat.succ_sub_succ] using hy2
  let g : Fin (k + 1) → V := fun t => Classical.choose (hex t.val (by omega))
  have hg : ∀ t : Fin (k + 1),
      FunPath f t.val x (g t) ∧ FunPath f (k - t.val) (g t) r :=
    fun t => Classical.choose_spec (hex t.val (by omega))
  have hinj : Function.Injective g := by
    intro t₁ t₂ heq
    have h1 := (hg t₁).2
    have h2 := (hg t₂).2
    rw [heq] at h1
    have hlen := (funPath_sink_unique hsink hsink h1 h2).1
    ext
    omega
  have hle := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at hle
  omega

/-- Any path to a sink in `G_pre` on `PreNode Q w` has length `< Fintype.card Q * (w.length + 2)`.
-/
lemma funPath_preNode_lt_of_sink {Q α : Type*} [Fintype Q]
    {M : OneLimitedAutomaton Q α (MarkedSym α)} {w : List α}
    {r x : PreNode Q w} (hsink : preNext M w r = none) {k : ℕ}
    (h : FunPath (preNext M w) k x r) :
    k < Fintype.card Q * (w.length + 2) := by
  have hlt := funPath_lt_card_of_sink hsink h
  simpa [PreNode, Fintype.card_prod, Fintype.card_fin] using hlt

/-- Ancestor relation `u →* v` in a functional graph `f`. -/
def InSubtree {V : Type*} (f : V → Option V) (u v : V) : Prop :=
  ∃ k, FunPath f k u v

/-- Unfolding characterization of `InSubtree`. -/
lemma inSubtree_iff {V : Type*} (f : V → Option V) (u v : V) :
    InSubtree f u v ↔ ∃ k, FunPath f k u v :=
  Iff.rfl

/-- `u` is in the backward tree of `v` iff `u = v` or `u` is in the backward tree of a child of `v`.
-/
lemma inSubtree_iff_eq_or_child {V : Type*} {f : V → Option V} {u v : V} :
    InSubtree f u v ↔ u = v ∨ ∃ c, f c = some v ∧ InSubtree f u c := by
  constructor
  · rintro ⟨k, hk⟩
    induction hk with
    | zero x => exact Or.inl rfl
    | @succ m x y z hxy hrest ih =>
      rcases ih with rfl | ⟨c, hcv, ⟨j, hj⟩⟩
      · exact Or.inr ⟨x, hxy, ⟨0, FunPath.zero x⟩⟩
      · exact Or.inr ⟨c, hcv, ⟨j + 1, FunPath.succ hxy hj⟩⟩
  · rintro (rfl | ⟨c, hcv, ⟨k, hk⟩⟩)
    · exact ⟨0, FunPath.zero _⟩
    · exact ⟨k + 1, funPath_trans hk (FunPath.succ hcv (FunPath.zero v))⟩

/-! ### Ordered Local Predecessor Search -/

/-- Find the `e`-smallest state `r` with `(e r).val ≥ n - rem` satisfying
`IsPreEdge M r sym d q`. -/
private noncomputable def findPredFrom {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q : Q) : ℕ → Option Q
  | 0 => none
  | rem + 1 =>
    if hk : Fintype.card Q - (rem + 1) < Fintype.card Q then
      let r := e.symm ⟨Fintype.card Q - (rem + 1), hk⟩
      match Classical.dec (IsPreEdge M r sym d q) with
      | isTrue _ => some r
      | isFalse _ => findPredFrom M e sym d q rem
    else
      none

private lemma findPredFrom_spec {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q : Q) :
    ∀ rem, rem ≤ Fintype.card Q →
      match findPredFrom M e sym d q rem with
      | some r =>
        Fintype.card Q - rem ≤ (e r).val ∧
        IsPreEdge M r sym d q ∧
        ∀ r', Fintype.card Q - rem ≤ (e r').val → (e r').val < (e r).val →
          ¬ IsPreEdge M r' sym d q
      | none =>
        ∀ r', Fintype.card Q - rem ≤ (e r').val → ¬ IsPreEdge M r' sym d q := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [findPredFrom, Nat.sub_zero]
    intro r' hr'
    have := (e r').isLt
    omega
  | succ rem ih =>
    intro hrem
    have hk : Fintype.card Q - (rem + 1) < Fintype.card Q := by omega
    unfold findPredFrom
    simp only [hk, dite_true]
    set r0 := e.symm ⟨Fintype.card Q - (rem + 1), hk⟩
    have hr0_val : (e r0).val = Fintype.card Q - (rem + 1) := by simp [r0]
    cases hdec : Classical.dec (IsPreEdge M r0 sym d q) with
    | isTrue hok =>
      refine ⟨by omega, hok, ?_⟩
      intro r' hge hlt
      omega
    | isFalse hno =>
      have ih' := ih (by omega)
      cases hres : findPredFrom M e sym d q rem with
      | none =>
        rw [hres] at ih'
        intro r' hge he
        by_cases heq : (e r').val = Fintype.card Q - (rem + 1)
        · have hr' : r' = r0 := e.injective (Fin.ext (by rw [heq, hr0_val]))
          subst hr'
          exact hno he
        · exact ih' r' (by omega) he
      | some r =>
        rw [hres] at ih'
        rcases ih' with ⟨hge_r, hok_r, hmin_r⟩
        refine ⟨by omega, hok_r, ?_⟩
        intro r' hge hlt he
        by_cases heq : (e r').val = Fintype.card Q - (rem + 1)
        · have hr' : r' = r0 := e.injective (Fin.ext (by rw [heq, hr0_val]))
          subst hr'
          exact hno he
        · exact hmin_r r' (by omega) hlt he

/-- First predecessor of `q` at a neighbor reading `sym` moving in direction `d`. -/
noncomputable def firstPredFrom {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q : Q) : Option Q :=
  findPredFrom M e sym d q (Fintype.card Q)

/-- Specification of `firstPredFrom`. -/
lemma firstPredFrom_spec {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q : Q) :
    match firstPredFrom M e sym d q with
    | some r =>
      IsPreEdge M r sym d q ∧
      ∀ r', (e r').val < (e r).val → ¬ IsPreEdge M r' sym d q
    | none => ∀ r', ¬ IsPreEdge M r' sym d q := by
  have h := findPredFrom_spec M e sym d q (Fintype.card Q) le_rfl
  rw [Nat.sub_self] at h
  unfold firstPredFrom
  cases hres : findPredFrom M e sym d q (Fintype.card Q) with
  | none =>
    rw [hres] at h
    exact fun r' => h r' (Nat.zero_le _)
  | some r =>
    rw [hres] at h
    exact ⟨h.2.1, fun r' hlt => h.2.2 r' (Nat.zero_le _) hlt⟩

/-- Next predecessor of `q` strictly after `r` in `e`-order at a cell reading `sym` moving `d`. -/
noncomputable def nextPredFrom {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q r : Q) : Option Q :=
  findPredFrom M e sym d q (Fintype.card Q - ((e r).val + 1))

/-- Specification of `nextPredFrom`. -/
lemma nextPredFrom_spec {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q r : Q) :
    match nextPredFrom M e sym d q r with
    | some r₁ =>
      (e r).val + 1 ≤ (e r₁).val ∧
      IsPreEdge M r₁ sym d q ∧
      ∀ r', (e r).val + 1 ≤ (e r').val → (e r').val < (e r₁).val → ¬ IsPreEdge M r' sym d q
    | none => ∀ r', (e r).val + 1 ≤ (e r').val → ¬ IsPreEdge M r' sym d q := by
  have h := findPredFrom_spec M e sym d q (Fintype.card Q - ((e r).val + 1)) (Nat.sub_le _ _)
  have hsub : Fintype.card Q - (Fintype.card Q - ((e r).val + 1)) = (e r).val + 1 := by
    have := (e r).isLt; omega
  rw [hsub] at h
  exact h

/-- `nextPredFrom` returns `none` at the last element of `e`. -/
lemma nextPredFrom_of_last {Q α : Type*} [Fintype Q]
    (M : OneLimitedAutomaton Q α (MarkedSym α)) (e : Q ≃ Fin (Fintype.card Q))
    (sym : TapeSym α) (d : Dir) (q r : Q) (hlast : Fintype.card Q - ((e r).val + 1) = 0) :
    nextPredFrom M e sym d q r = none := by
  unfold nextPredFrom
  rw [hlast]
  rfl

end FunctionalGraph

end Papers.arxiv_2309_02763
