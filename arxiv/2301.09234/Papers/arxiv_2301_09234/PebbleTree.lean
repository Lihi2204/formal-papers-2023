module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.MacroTree
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# `k`-Pebble Tree Transducers and Base Case `TWT ⊆ MTT`

This module formalizes deterministic stack-based `k`-pebble tree transducers (Engelfriet & Maneth
2003, using the paper's 1-indexed convention of Footnote `ftn:off-by-one` / `main.tex:942`, so a
`1`-pebble tree transducer is a deterministic tree-walking tree transducer and a `k`-pebble tree
transducer has up to `k - 1` frozen LIFO pebbles plus `1` active head) and proves the base case
`k = 1` of Theorem `thm:pebble-to-macro` (`PebbleTree 1 ⊆ MTT`). The inductive Huet-zipper
decomposition and full Theorem `thm:pebble-to-macro` live in `PebbleTreeDecomp.lean`.

## Main definitions

* `Papers.arxiv_2301_09234.TreePos`: node positions in a `RankedTree Γ`.
* `Papers.arxiv_2301_09234.ParentInfo`: local parent-symbol / child-index information.
* `Papers.arxiv_2301_09234.PebbleTreeAction`, `PebbleTreeTransducer`: deterministic `k`-pebble
  tree transducer model (`k ≥ 1`).
* `Papers.arxiv_2301_09234.IsPebbleTreeFun`: class of total tree-to-tree functions computed by
  `k`-pebble tree transducers.

## Main results

* `Papers.arxiv_2301_09234.PebbleTreeTransducer.Deriv.unique`: determinism and exact-height
  uniqueness of derivations.
* `Papers.arxiv_2301_09234.pebbleTree_one_to_mtt`: base case `k = 1` (`TWT ⊆ MTT^1`).
-/

public section

namespace Papers.arxiv_2301_09234

universe u v

/-! ## Tree positions, local navigation, and pebble coincidence masks -/

/-- Node position inside a ranked tree `t : RankedTree Γ`. -/
inductive TreePos {Γ : RankedAlphabet.{u}} : RankedTree Γ → Type u
  | root {t} : TreePos t
  | child {s ch} (i : Fin (Γ.rank s)) (p : TreePos (ch i)) : TreePos (.node s ch)

/-- Equality on `TreePos t` is decidable. -/
def TreePos.decEq {Γ : RankedAlphabet.{u}} : ∀ {t : RankedTree Γ}, DecidableEq (TreePos t)
  | _, .root, .root => isTrue rfl
  | _, .root, .child _ _ => isFalse (fun h => by cases h)
  | _, .child _ _, .root => isFalse (fun h => by cases h)
  | _, .child i p, .child j q =>
    if hij : i = j then by
      subst hij
      match TreePos.decEq p q with
      | isTrue hp => exact isTrue (congrArg _ hp)
      | isFalse hp => exact isFalse (fun h => hp (by cases h; rfl))
    else isFalse (fun h => hij (by cases h; rfl))

instance instDecidableEqTreePos {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} :
    DecidableEq (TreePos t) := TreePos.decEq

/-- Subtree rooted at position `p`. -/
@[expose] def TreePos.subtreeAt {Γ : RankedAlphabet.{u}} :
    {t : RankedTree Γ} → TreePos t → RankedTree Γ
  | t, .root => t
  | _, .child _ p => p.subtreeAt

/-- Symbol labeling position `p`. -/
@[expose] def TreePos.symAt {Γ : RankedAlphabet.{u}} : {t : RankedTree Γ} → TreePos t → Γ.Sym
  | .node s _, .root => s
  | _, .child _ p => p.symAt

/-- Local parent-link information: `none` at the root, `some ⟨p, i⟩` if child `i` of symbol `p`. -/
abbrev ParentInfo (Γ : RankedAlphabet.{u}) : Type u :=
  Option ((s : Γ.Sym) × Fin (Γ.rank s))

/-- Local parent information of position `p` in `t`. -/
@[expose] def TreePos.parentInfo {Γ : RankedAlphabet.{u}} :
    {t : RankedTree Γ} → TreePos t → ParentInfo Γ
  | _, .root => none
  | _, @TreePos.child _ s _ i p =>
    match p.parentInfo with
    | none => some ⟨s, i⟩
    | some pi => some pi

/-- Move down from position `p` to its `j`-th child. -/
@[expose] def TreePos.moveDown {Γ : RankedAlphabet.{u}} :
    {t : RankedTree Γ} → (p : TreePos t) → Fin (Γ.rank p.symAt) → TreePos t
  | .node _ _, .root, j => .child j .root
  | .node _ _, .child i p, j => .child i (p.moveDown j)

/-- Move up from position `p` to its parent (`none` at the root). -/
@[expose] def TreePos.moveUp {Γ : RankedAlphabet.{u}} :
    {t : RankedTree Γ} → TreePos t → Option (TreePos t)
  | _, .root => none
  | _, .child i p =>
    match p.moveUp with
    | none => some .root
    | some p' => some (.child i p')

theorem TreePos.subtreeAt_root {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    (TreePos.root (t := t)).subtreeAt = t := by rfl

theorem TreePos.symAt_root {Γ : RankedAlphabet.{u}} (s : Γ.Sym)
    (ch : Fin (Γ.rank s) → RankedTree Γ) :
    (TreePos.root (t := .node s ch)).symAt = s := by rfl

theorem TreePos.parentInfo_root {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    (TreePos.root (t := t)).parentInfo = none := by rfl

theorem TreePos.parentInfo_child {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i)) :
    (TreePos.child i p).parentInfo =
      match p.parentInfo with | none => some ⟨s, i⟩ | some pi => some pi := rfl

theorem TreePos.moveUp_child {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i)) :
    (TreePos.child i p).moveUp =
      match p.moveUp with | none => some .root | some p' => some (.child i p') := rfl

theorem TreePos.subtreeAt_eq_node {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t) :
    ∃ ch : Fin (Γ.rank p.symAt) → RankedTree Γ, p.subtreeAt = .node p.symAt ch := by
  induction p with
  | @root t => cases t with | node s ch => exact ⟨ch, rfl⟩
  | child _ _ ih => exact ih

theorem TreePos.moveDown_ne_root {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t)
    (j : Fin (Γ.rank p.symAt)) : p.moveDown j ≠ .root := by
  cases p with
  | @root t => cases t with | node s ch => intro h; cases h
  | child i p => intro h; cases h

theorem TreePos.eq_root_of_parentInfo_none {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    {p : TreePos t} (h : p.parentInfo = none) : p = .root := by
  cases p with
  | root => rfl
  | child i p =>
    simp only [TreePos.parentInfo] at h
    cases hp : p.parentInfo <;> rw [hp] at h <;> cases h

theorem TreePos.moveDown_symAt_subtree {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t)
    (ch : Fin (Γ.rank p.symAt) → RankedTree Γ) (hsub : p.subtreeAt = .node p.symAt ch)
    (j : Fin (Γ.rank p.symAt)) :
    (p.moveDown j).subtreeAt = ch j ∧ (p.moveDown j).parentInfo = some ⟨p.symAt, j⟩ := by
  induction p with
  | @root t =>
    cases t with
    | node s ch' =>
      cases hsub
      exact ⟨rfl, rfl⟩
  | child i p ih =>
    rcases ih ch hsub j with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [TreePos.moveDown, TreePos.parentInfo]
    rw [h2]
    rfl

theorem TreePos.moveUp_moveDown {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t)
    (j : Fin (Γ.rank p.symAt)) : (p.moveDown j).moveUp = some p := by
  induction p with
  | @root t => cases t with | node s ch => rfl
  | child i p ih =>
    simp only [TreePos.moveDown, TreePos.moveUp]
    have h := ih j
    rw [h]

theorem TreePos.moveUp_eq_none_iff {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t) :
    p.moveUp = none ↔ p.parentInfo = none := by
  induction p with
  | root => simp [TreePos.moveUp, TreePos.parentInfo]
  | child i p _ =>
    simp only [TreePos.moveUp, TreePos.parentInfo]
    cases p.moveUp <;> cases p.parentInfo <;> simp

theorem TreePos.exists_moveDown_of_moveUp {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    {p q : TreePos t} (hup : p.moveUp = some q) :
    ∃ (j : Fin (Γ.rank q.symAt)), p = q.moveDown j ∧ p.parentInfo = some ⟨q.symAt, j⟩ := by
  induction p with
  | root => simp [TreePos.moveUp] at hup
  | child i p ih =>
    simp only [TreePos.moveUp] at hup
    cases hup' : p.moveUp with
    | none =>
      rw [hup'] at hup
      cases hup
      have hp_root : p = .root :=
        TreePos.eq_root_of_parentInfo_none ((TreePos.moveUp_eq_none_iff p).1 hup')
      subst hp_root
      exact ⟨i, rfl, rfl⟩
    | some q' =>
      rw [hup'] at hup
      cases hup
      rcases ih hup' with ⟨j, hj, hpi⟩
      exact ⟨j, by rw [hj]; rfl, by simp only [TreePos.parentInfo, hpi]; rfl⟩

theorem TreePos.moveDown_injective {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    {p : TreePos t} {i j : Fin (Γ.rank p.symAt)} (h : p.moveDown i = p.moveDown j) : i = j := by
  induction p with
  | @root t => cases t with | node s ch => cases h; rfl
  | child _ _ ih =>
    apply ih
    injection h with _ h'

/-- Concatenate a position inside a subtree `ch i` with a root prefix `p`. -/
@[expose] def TreePos.graft {Γ : RankedAlphabet.{u}} :
    {t : RankedTree Γ} → (p : TreePos t) → TreePos p.subtreeAt → TreePos t
  | _, .root, q => q
  | _, .child i p, q => .child i (p.graft q)

theorem TreePos.subtreeAt_child {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i)) :
    (TreePos.child i p).subtreeAt = p.subtreeAt := by rfl

theorem TreePos.symAt_child {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i)) :
    (TreePos.child i p).symAt = p.symAt := by rfl

theorem TreePos.parentInfo_child_root {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) :
    (TreePos.child (s := s) (ch := ch) i .root).parentInfo = some ⟨s, i⟩ := by rfl

theorem TreePos.moveDown_root {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (j : Fin (Γ.rank s)) :
    (TreePos.root (t := .node s ch)).moveDown j = TreePos.child j .root := by rfl

theorem TreePos.moveDown_child {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i))
    (j : Fin (Γ.rank p.symAt)) :
    (TreePos.child i p).moveDown j = TreePos.child i (p.moveDown j) := by rfl

theorem TreePos.moveUp_root {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    (TreePos.root (t := t)).moveUp = none := by rfl

theorem TreePos.moveUp_child_root {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) :
    (TreePos.child (s := s) (ch := ch) i .root).moveUp = some .root := by rfl

theorem TreePos.graft_root_left {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (q : TreePos t) :
    (TreePos.root (t := t)).graft q = q := by rfl

theorem TreePos.graft_child_left {Γ : RankedAlphabet.{u}} {s : Γ.Sym}
    {ch : Fin (Γ.rank s) → RankedTree Γ} (i : Fin (Γ.rank s)) (p : TreePos (ch i))
    (q : TreePos p.subtreeAt) :
    (TreePos.child i p).graft q = TreePos.child i (p.graft q) := by rfl

theorem TreePos.graft_root {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t) :
    p.graft TreePos.root = p := by
  induction p with
  | root => rfl
  | child i p ih => exact congrArg (TreePos.child i) ih

theorem TreePos.graft_symAt {Γ : RankedAlphabet.{u}} {t : RankedTree Γ} (p : TreePos t)
    (q : TreePos p.subtreeAt) : (p.graft q).symAt = q.symAt := by
  induction p with
  | root => rfl
  | child _ p ih => exact ih q

theorem TreePos.graft_subtreeAt {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (p : TreePos t) (q : TreePos p.subtreeAt) : (p.graft q).subtreeAt = q.subtreeAt := by
  induction p with
  | root => rfl
  | child _ p ih => exact ih q

theorem TreePos.graft_moveDown {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (p : TreePos t) (q : TreePos p.subtreeAt) (j : Fin (Γ.rank q.symAt)) :
    (p.graft q).moveDown (p.graft_symAt q ▸ j) = p.graft (q.moveDown j) := by
  induction p with
  | root => rfl
  | child i p ih =>
    dsimp only [TreePos.graft, TreePos.moveDown]
    exact congrArg (TreePos.child i) (ih q j)

theorem TreePos.graft_moveUp_of_some {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (p : TreePos t) {q q' : TreePos p.subtreeAt} (h : q.moveUp = some q') :
    (p.graft q).moveUp = some (p.graft q') := by
  rcases TreePos.exists_moveDown_of_moveUp h with ⟨j, rfl, _⟩
  rw [← p.graft_moveDown q' j, TreePos.moveUp_moveDown]

theorem TreePos.graft_parentInfo_of_some {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (p : TreePos t) {q : TreePos p.subtreeAt} {pi : (s : Γ.Sym) × Fin (Γ.rank s)}
    (h : q.parentInfo = some pi) : (p.graft q).parentInfo = some pi := by
  induction p with
  | root => exact h
  | child i p ih =>
    change (match (p.graft q).parentInfo with | none => some ⟨_, i⟩ | some x => some x) = some pi
    rw [ih h]

theorem TreePos.graft_injective {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (p : TreePos t) {q₁ q₂ : TreePos p.subtreeAt} (h : p.graft q₁ = p.graft q₂) : q₁ = q₂ := by
  induction p with
  | root => exact h
  | child _ p ih =>
    apply ih
    injection h with _ h'

/-- Coincidence mask `Fin k → Bool` for frozen tree pebbles (bottom of stack = index `0`). -/
def treeCoincMask (k : ℕ) {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (stk : List (TreePos t)) (pos : TreePos t) : Fin k → Bool :=
  fun r =>
    match stk.reverse[r.1]? with
    | none => false
    | some p => decide (p = pos)

theorem treeCoincMask_nil (k : ℕ) {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (pos : TreePos t) : treeCoincMask k ([] : List (TreePos t)) pos = fun _ => false := by
  funext r; simp [treeCoincMask]

theorem treeCoincMask_append_singleton (k : ℕ) {Γ : RankedAlphabet.{u}} {t : RankedTree Γ}
    (stk : List (TreePos t)) (p0 pos : TreePos t) :
    treeCoincMask (k + 1) (stk ++ [p0]) pos =
      Fin.cons (decide (p0 = pos)) (treeCoincMask k stk pos) := by
  funext r
  refine Fin.cases ?_ ?_ r
  · simp [treeCoincMask]
  · intro j; simp [treeCoincMask]

/-- Mapping an injective position embedding over a pebble stack preserves `treeCoincMask`. -/
theorem treeCoincMask_map_injective {Γ₁ Γ₂ : RankedAlphabet.{0}}
    {t₁ : RankedTree Γ₁} {t₂ : RankedTree Γ₂} (k : ℕ)
    (e : TreePos t₁ → TreePos t₂) (he : Function.Injective e)
    (stk : List (TreePos t₁)) (pos : TreePos t₁) :
    treeCoincMask k (stk.map e) (e pos) = treeCoincMask k stk pos := by
  funext r
  simp only [treeCoincMask, ← List.map_reverse, List.getElem?_map]
  cases stk.reverse[r.1]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, decide_eq_decide]
    exact ⟨fun h => he h, fun h => congrArg e h⟩

/-! ## Deterministic `k`-pebble tree transducers (`PebbleTreeTransducer`) -/

/-- One transition action of a deterministic `k`-pebble tree transducer at a node labeled `s`. -/
inductive PebbleTreeAction (Q : Type) (Γ : RankedAlphabet.{u}) (Δ : RankedAlphabet.{v})
    (s : Γ.Sym) : Type (max u v)
  | stay (q' : Q)
  | up (q' : Q)
  | down (q' : Q) (i : Fin (Γ.rank s))
  | output (d : Δ.Sym) (next : Fin (Δ.rank d) → Q)
  | drop (q' : Q)
  | lift (q' : Q)

/-- Deterministic stack-based `k`-pebble tree transducer from `Γ` to `Δ` (`k ≥ 1`, using the
paper's 1-indexed convention: up to `k - 1` frozen LIFO pebbles plus `1` active head). -/
structure PebbleTreeTransducer (Γ : RankedAlphabet.{u}) (Δ : RankedAlphabet.{v}) (k : ℕ) where
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of states. -/
  [fintype : Fintype Q]
  /-- Decidable equality on states. -/
  [decEq : DecidableEq Q]
  /-- Initial state (starting at the root with empty pebble stack). -/
  q₀ : Q
  /-- Transition function indexed by stack depth `d : Fin k`, control state `q`, current symbol
  `s`, local parent information, and pebble-coincidence bitmask. -/
  delta : Fin k → Q → (s : Γ.Sym) → ParentInfo Γ → (Fin k → Bool) → PebbleTreeAction Q Γ Δ s

instance {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ k) : Fintype P.Q := P.fintype
instance {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ k) : DecidableEq P.Q := P.decEq

/-- Exact-height deterministic big-step derivation of a `k`-pebble tree transducer `P` on input
tree `t`, starting from frozen pebble stack `stk`, active head `pos`, and control state `q`,
producing output tree `out` in derivation height `n`. -/
inductive PebbleTreeTransducer.Deriv {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ k) (t : RankedTree Γ) :
    List (TreePos t) → TreePos t → P.Q → RankedTree Δ → ℕ → Prop
  | stay {stk pos q q' out n} (hstk : stk.length < k)
      (hact : P.delta ⟨stk.length, hstk⟩ q pos.symAt pos.parentInfo (treeCoincMask k stk pos) =
        .stay q')
      (hsub : P.Deriv t stk pos q' out n) :
      P.Deriv t stk pos q out (n + 1)
  | up {stk pos pos' q q' out n} (hstk : stk.length < k)
      (hact : P.delta ⟨stk.length, hstk⟩ q pos.symAt pos.parentInfo (treeCoincMask k stk pos) =
        .up q')
      (hup : pos.moveUp = some pos')
      (hsub : P.Deriv t stk pos' q' out n) :
      P.Deriv t stk pos q out (n + 1)
  | down {stk pos q q' out n} (hstk : stk.length < k) (i : Fin (Γ.rank pos.symAt))
      (hact : P.delta ⟨stk.length, hstk⟩ q pos.symAt pos.parentInfo (treeCoincMask k stk pos) =
        .down q' i)
      (hsub : P.Deriv t stk (pos.moveDown i) q' out n) :
      P.Deriv t stk pos q out (n + 1)
  | output {stk pos q d next ch ns} (hstk : stk.length < k)
      (hact : P.delta ⟨stk.length, hstk⟩ q pos.symAt pos.parentInfo (treeCoincMask k stk pos) =
        .output d next)
      (hsub : ∀ c : Fin (Δ.rank d), P.Deriv t stk pos (next c) (ch c) (ns c)) :
      P.Deriv t stk pos q (.node d ch) (1 + Finset.univ.sup ns)
  | drop {stk pos q q' out n} (hstk : stk.length < k) (hpush : stk.length + 1 < k)
      (hact : P.delta ⟨stk.length, hstk⟩ q pos.symAt pos.parentInfo (treeCoincMask k stk pos) =
        .drop q')
      (hsub : P.Deriv t (pos :: stk) pos q' out n) :
      P.Deriv t stk pos q out (n + 1)
  | lift {pTop rest pos q q' out n} (hstk : (pTop :: rest).length < k)
      (hact : P.delta ⟨(pTop :: rest).length, hstk⟩ q pos.symAt pos.parentInfo
        (treeCoincMask k (pTop :: rest) pos) = .lift q')
      (hsub : P.Deriv t rest pTop q' out n) :
      P.Deriv t (pTop :: rest) pos q out (n + 1)

/-- Determinism and exact-height uniqueness of `PebbleTreeTransducer.Deriv`. -/
theorem PebbleTreeTransducer.Deriv.unique {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {k : ℕ}
    {P : PebbleTreeTransducer Γ Δ k} {t : RankedTree Γ} {stk : List (TreePos t)}
    {pos : TreePos t} {q : P.Q} {out₁ out₂ : RankedTree Δ} {n₁ n₂ : ℕ}
    (h₁ : P.Deriv t stk pos q out₁ n₁) (h₂ : P.Deriv t stk pos q out₂ n₂) :
    out₁ = out₂ ∧ n₁ = n₂ := by
  induction h₁ generalizing out₂ n₂ with
  | stay _ hact _ ih =>
    cases h₂ with
    | stay _ hact2 hsub2 =>
      rw [hact] at hact2; cases hact2
      rcases ih hsub2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | up _ hact2 _ _ => rw [hact] at hact2; cases hact2
    | down _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | output _ hact2 _ => rw [hact] at hact2; cases hact2
    | drop _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | lift _ hact2 _ => rw [hact] at hact2; cases hact2
  | up _ hact hup _ ih =>
    cases h₂ with
    | stay _ hact2 _ => rw [hact] at hact2; cases hact2
    | up _ hact2 hup2 hsub2 =>
      rw [hact] at hact2; cases hact2
      rw [hup] at hup2; cases hup2
      rcases ih hsub2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | down _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | output _ hact2 _ => rw [hact] at hact2; cases hact2
    | drop _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | lift _ hact2 _ => rw [hact] at hact2; cases hact2
  | down _ i hact _ ih =>
    cases h₂ with
    | stay _ hact2 _ => rw [hact] at hact2; cases hact2
    | up _ hact2 _ _ => rw [hact] at hact2; cases hact2
    | down _ i2 hact2 hsub2 =>
      rw [hact] at hact2; cases hact2
      rcases ih hsub2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | output _ hact2 _ => rw [hact] at hact2; cases hact2
    | drop _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | lift _ hact2 _ => rw [hact] at hact2; cases hact2
  | output _ hact _ ih =>
    cases h₂ with
    | stay _ hact2 _ => rw [hact] at hact2; cases hact2
    | up _ hact2 _ _ => rw [hact] at hact2; cases hact2
    | down _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | output _ hact2 hsub2 =>
      rw [hact] at hact2; cases hact2
      have hch : ∀ c, _ = _ := fun c => (ih c (hsub2 c)).1
      have hns : ∀ c, _ = _ := fun c => (ih c (hsub2 c)).2
      exact ⟨congrArg (RankedTree.node _) (funext hch),
        congrArg (1 + Finset.univ.sup ·) (funext hns)⟩
    | drop _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | lift _ hact2 _ => rw [hact] at hact2; cases hact2
  | drop _ _ hact _ ih =>
    cases h₂ with
    | stay _ hact2 _ => rw [hact] at hact2; cases hact2
    | up _ hact2 _ _ => rw [hact] at hact2; cases hact2
    | down _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | output _ hact2 _ => rw [hact] at hact2; cases hact2
    | drop _ _ hact2 hsub2 =>
      rw [hact] at hact2; cases hact2
      rcases ih hsub2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | lift _ hact2 _ => rw [hact] at hact2; cases hact2
  | lift _ hact _ ih =>
    cases h₂ with
    | stay _ hact2 _ => rw [hact] at hact2; cases hact2
    | up _ hact2 _ _ => rw [hact] at hact2; cases hact2
    | down _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | output _ hact2 _ => rw [hact] at hact2; cases hact2
    | drop _ _ hact2 _ => rw [hact] at hact2; cases hact2
    | lift _ hact2 hsub2 =>
      rw [hact] at hact2; cases hact2
      rcases ih hsub2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- A `k`-pebble tree transducer `P` computes `f : RankedTree Γ → RankedTree Δ` if for every input
tree `t`, starting at the root with empty stack in `P.q₀` derives `f t`. -/
def PebbleTreeTransducer.Computes {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (P : PebbleTreeTransducer Γ Δ k) (f : RankedTree Γ → RankedTree Δ) : Prop :=
  ∀ t : RankedTree Γ, ∃ n : ℕ, P.Deriv t [] TreePos.root P.q₀ (f t) n

/-- Extract a derivation from `P.Computes f` at any input tree `t`. -/
theorem PebbleTreeTransducer.Computes.deriv {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {k : ℕ} {P : PebbleTreeTransducer Γ Δ k} {f : RankedTree Γ → RankedTree Δ}
    (hP : P.Computes f) (t : RankedTree Γ) :
    ∃ n : ℕ, P.Deriv t [] TreePos.root P.q₀ (f t) n :=
  hP t

/-- Equivalence characterizing `P.Computes f`. -/
theorem PebbleTreeTransducer.computes_iff {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {k : ℕ} (P : PebbleTreeTransducer Γ Δ k) (f : RankedTree Γ → RankedTree Δ) :
    P.Computes f ↔ ∀ t : RankedTree Γ, ∃ n : ℕ, P.Deriv t [] TreePos.root P.q₀ (f t) n :=
  Iff.rfl

/-- Class of total tree-to-tree functions computed by `k`-pebble tree transducers (`k ≥ 1`). -/
def IsPebbleTreeFun (k : ℕ) {Γ : RankedAlphabet.{0}} {Δ : RankedAlphabet.{0}}
    (f : RankedTree Γ → RankedTree Δ) : Prop :=
  ∃ P : PebbleTreeTransducer Γ Δ k, P.Computes f

theorem isPebbleTreeFun_iff (k : ℕ) {Γ : RankedAlphabet.{0}} {Δ : RankedAlphabet.{0}}
    (f : RankedTree Γ → RankedTree Δ) :
    IsPebbleTreeFun k f ↔ ∃ P : PebbleTreeTransducer Γ Δ k, P.Computes f := Iff.rfl

/-! ## Constant `MttExpr` helper and empty-domain fallback -/

private def constMttExpr {Q : Type} {pr : Q → ℕ} {Δ : RankedAlphabet.{v}} {k m : ℕ} :
    RankedTree Δ → MttExpr Q pr Δ k m
  | .node d ch => .node d (fun c => constMttExpr (ch c))

theorem isMTT_of_isEmpty {Γ : RankedAlphabet.{0}} {Δ : RankedAlphabet.{0}}
    (he : IsEmpty (RankedTree Γ)) (f : RankedTree Γ → RankedTree Δ) : IsMTT f := by
  have hpos : ∀ s : Γ.Sym, 0 < Γ.rank s := by
    intro s
    by_contra h0
    have hr : Γ.rank s = 0 := by omega
    exact he.false (.node s (fun i => Fin.elim0 (hr ▸ i)))
  let M : MTT Γ Δ :=
    { Q := Unit
      paramRank := fun _ => 0
      q₀ := ()
      hinit := rfl
      rule := fun _ s => .call () ⟨0, hpos s⟩ Fin.elim0 }
  exact (isMTT_iff f).2 ⟨M, funext fun t => he.elim t⟩

/-! ## Base case `k = 1`: every deterministic tree-walking tree transducer is in `MTT^1` -/

private abbrev twtParamRank (nQ : ℕ) {Γ : RankedAlphabet.{0}} : ParentInfo Γ → ℕ
  | none => 0
  | some _ => nQ

private noncomputable def twtExprAt {Γ Δ : RankedAlphabet.{0}}
    (P : PebbleTreeTransducer Γ Δ 1) (eQ : P.Q ≃ Fin (Fintype.card P.Q))
    (dummy : RankedTree Δ) (s : Γ.Sym) (pInfo : ParentInfo Γ) :
    (vis : Finset P.Q) → P.Q →
      MttExpr (P.Q × ParentInfo Γ) (fun st => twtParamRank (Fintype.card P.Q) st.2) Δ
        (Γ.rank s) (twtParamRank (Fintype.card P.Q) pInfo) :=
  fun vis q =>
    if hmem : q ∈ vis then
      constMttExpr dummy
    else
      let vis' := insert q vis
      have _hdec : (Finset.univ \ vis').card < (Finset.univ \ vis).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert q vis),
          fun heq => ?_⟩
        have h1 : q ∈ Finset.univ \ vis := Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hmem⟩
        rw [← heq] at h1
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_insert_self q vis)
      match P.delta ⟨0, Nat.zero_lt_one⟩ q s pInfo (fun _ => false) with
      | .stay q' => twtExprAt P eQ dummy s pInfo vis' q'
      | .up q' =>
        match pInfo with
        | none => constMttExpr dummy
        | some _ => .param (eQ q')
      | .down q' i =>
        .call (q', some ⟨s, i⟩) i (fun j => twtExprAt P eQ dummy s pInfo vis' (eQ.symm j))
      | .output d next =>
        .node d (fun c => twtExprAt P eQ dummy s pInfo vis' (next c))
      | .drop _ => constMttExpr dummy
      | .lift _ => constMttExpr dummy
termination_by vis => (Finset.univ \ vis).card

/-- Domain-restricted base case (`k = 1`) of Theorem `thm:pebble-to-macro`: if a `1`-pebble tree
transducer `P` derives `f t` for every tree `t ∈ L`, then there exists an `MTT`-computable
function agreeing with `f` on `L`. -/
theorem pebbleTree_one_to_mtt_on {Γ Δ : RankedAlphabet.{0}}
    (L : Set (RankedTree Γ)) {f : RankedTree Γ → RankedTree Δ}
    (P : PebbleTreeTransducer Γ Δ 1)
    (hP : ∀ t ∈ L, ∃ n, P.Deriv t [] .root P.q₀ (f t) n) :
    ∃ g : RankedTree Γ → RankedTree Δ, IsMTT g ∧ ∀ t ∈ L, g t = f t := by
  classical
  by_cases he : Nonempty (RankedTree Γ)
  · rcases he with ⟨t₀⟩
    let dummy : RankedTree Δ := f t₀
    let eQ : P.Q ≃ Fin (Fintype.card P.Q) := Fintype.equivFin P.Q
    let pr : P.Q × ParentInfo Γ → ℕ := fun st => twtParamRank (Fintype.card P.Q) st.2
    let M : MTT Γ Δ :=
      { Q := P.Q × ParentInfo Γ
        paramRank := pr
        q₀ := (P.q₀, none)
        hinit := rfl
        rule := fun st s => twtExprAt P eQ dummy s st.2 ∅ st.1 }
    let EnvOk : (pInfo : ParentInfo Γ) →
        (Fin (twtParamRank (Fintype.card P.Q) pInfo) → RankedTree Δ) →
        P.Q → RankedTree Δ → Prop
      | none, _, _, _ => True
      | some _, env, q', out' => env (eQ q') = out'
    have hmain : ∀ (t : RankedTree Γ) (n : ℕ),
        ∀ (pos : TreePos t) (pInfo : ParentInfo Γ) (hpInfo : pos.parentInfo = pInfo)
          (q : P.Q) (out : RankedTree Δ),
          P.Deriv t [] pos q out n →
          ∀ (vis : Finset P.Q)
            (hvis : ∀ q' ∈ vis, ∀ out' n', n' ≤ n → ¬ P.Deriv t [] pos q' out' n')
            (env : Fin (pr (q, pInfo)) → RankedTree Δ)
            (henv : ∀ pos' q' out' n', n' < n → pos.moveUp = some pos' →
              P.Deriv t [] pos' q' out' n' → EnvOk pInfo env q' out'),
            ∀ (ch : Fin (Γ.rank pos.symAt) → RankedTree Γ)
              (hsub : pos.subtreeAt = .node pos.symAt ch),
              (twtExprAt P eQ dummy pos.symAt pInfo vis q).eval
                (fun i => M.eval (ch i)) env = out := by
      intro t n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro pos pInfo hpInfo q out hd vis hvis env henv ch hsub
        have hnotmem : q ∉ vis := fun hq => hvis q hq out n le_rfl hd
        rw [twtExprAt]
        simp only [hnotmem, ↓reduceDIte]
        let vis' := insert q vis
        have hvis' : ∀ {n_sub : ℕ}, n_sub < n →
            ∀ q' ∈ vis', ∀ out' n', n' ≤ n_sub → ¬ P.Deriv t [] pos q' out' n' := by
          intro n_sub hlt q' hq' out' n' hn' hd'
          rcases Finset.mem_insert.1 hq' with rfl | hqvis
          · have heq := (hd.unique hd').2
            omega
          · exact hvis q' hqvis out' n' (by omega) hd'
        have henv' : ∀ {n_sub : ℕ}, n_sub < n →
            ∀ pos' q' out' n', n' < n_sub → pos.moveUp = some pos' →
              P.Deriv t [] pos' q' out' n' → EnvOk pInfo env q' out' :=
          fun hlt pos' q' out' n' hn' hup hd' => henv pos' q' out' n' (by omega) hup hd'
        cases hd with
        | stay hstk hact hsubd =>
          rw [treeCoincMask_nil, hpInfo] at hact
          have hact' : P.delta ⟨0, Nat.zero_lt_one⟩ q pos.symAt pInfo (fun _ => false) =
              .stay _ := hact
          rw [hact']
          exact ih _ (Nat.lt_succ_self _) pos pInfo hpInfo _ out hsubd vis'
            (hvis' (Nat.lt_succ_self _)) env (henv' (Nat.lt_succ_self _)) ch hsub
        | up hstk hact hup hsubd =>
          rw [treeCoincMask_nil, hpInfo] at hact
          have hact' : P.delta ⟨0, Nat.zero_lt_one⟩ q pos.symAt pInfo (fun _ => false) =
              .up _ := hact
          rw [hact']
          have h1 := henv _ _ out _ (Nat.lt_succ_self _) hup hsubd
          rcases TreePos.exists_moveDown_of_moveUp hup with ⟨j, _, hpi⟩
          rw [hpInfo] at hpi
          cases pInfo with
          | none => cases hpi
          | some _ =>
            rw [MttExpr.eval_param]
            exact h1
        | down hstk i hact hsubd =>
          rename_i q_down n_sub
          rw [treeCoincMask_nil, hpInfo] at hact
          have hact' : P.delta ⟨0, Nat.zero_lt_one⟩ q pos.symAt pInfo (fun _ => false) =
              .down _ i := hact
          rw [hact']
          rw [MttExpr.eval_call]
          rcases pos.moveDown_symAt_subtree ch hsub i with ⟨hsub_i, hpi_i⟩
          have hpos_i : (pos.moveDown i).subtreeAt = ch i := hsub_i
          rcases (pos.moveDown i).subtreeAt_eq_node with ⟨ch_i, hch_i⟩
          have heq_ch : ch i = .node (pos.moveDown i).symAt ch_i := hpos_i.symm.trans hch_i
          rw [heq_ch, MTT.eval_node]
          let env_i : Fin (Fintype.card P.Q) → RankedTree Δ :=
            fun j => (twtExprAt P eQ dummy pos.symAt pInfo vis' (eQ.symm j)).eval
              (fun k => M.eval (ch k)) env
          have henv_i : ∀ pos' q' out' n', n' < n_sub → (pos.moveDown i).moveUp = some pos' →
              P.Deriv t [] pos' q' out' n' →
              env_i (eQ q') = out' := by
            intro pos' q' out' n' hn' hup' hd'
            rw [TreePos.moveUp_moveDown] at hup'
            cases hup'
            dsimp only [env_i]
            simpa only [Equiv.symm_apply_apply] using
              ih n' (by omega) pos pInfo hpInfo q' out' hd' vis' (hvis' (by omega))
                env (henv' (by omega)) ch hsub
          exact ih _ (Nat.lt_succ_self _) (pos.moveDown i) (some ⟨pos.symAt, i⟩) hpi_i _ out hsubd
            ∅ (fun _ h => absurd h (Finset.notMem_empty _)) env_i henv_i ch_i hch_i
        | output hstk hact hsubd =>
          rename_i d next ch_out ns
          rw [treeCoincMask_nil, hpInfo] at hact
          have hact' : P.delta ⟨0, Nat.zero_lt_one⟩ q pos.symAt pInfo (fun _ => false) =
              .output d next := hact
          rw [hact']
          rw [MttExpr.eval_node]
          congr 1; funext c
          have hlt : ns c < 1 + Finset.univ.sup ns := by
            have := Finset.le_sup (f := ns) (Finset.mem_univ c)
            omega
          exact ih _ hlt pos pInfo hpInfo _ _ (hsubd c) vis' (hvis' hlt) env (henv' hlt) ch hsub
        | drop _ hpush _ _ => omega
    refine ⟨M.run, (isMTT_iff M.run).2 ⟨M, rfl⟩, fun t ht => ?_⟩
    rcases hP t ht with ⟨n, hd⟩
    cases t with
    | node s ch =>
      rw [MTT.run_eq, MTT.eval_node]
      exact hmain (.node s ch) n .root none rfl P.q₀ (f (.node s ch)) hd ∅
        (fun _ h => absurd h (Finset.notMem_empty _))
        (fun j => Fin.elim0 j)
        (fun _ _ _ _ _ _ _ => trivial) ch rfl
  · exact ⟨f, isMTT_of_isEmpty ⟨fun t => he ⟨t⟩⟩ f, fun _ _ => rfl⟩

/-- Base case (`k = 1`) of Theorem `thm:pebble-to-macro`: every `1`-pebble tree transducer
(deterministic tree-walking tree transducer) is computed by a single `MTT`. -/
theorem pebbleTree_one_to_mtt {Γ Δ : RankedAlphabet.{0}}
    {f : RankedTree Γ → RankedTree Δ} (hf : IsPebbleTreeFun 1 f) : IsMTT f := by
  rcases (isPebbleTreeFun_iff 1 f).1 hf with ⟨P, hP⟩
  rcases pebbleTree_one_to_mtt_on Set.univ P (fun t _ => hP t) with ⟨g, hg, hfg⟩
  rwa [show f = g from funext fun t => (hfg t trivial).symm]


end Papers.arxiv_2301_09234

end
