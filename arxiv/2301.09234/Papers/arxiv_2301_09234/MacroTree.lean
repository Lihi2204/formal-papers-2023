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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Ranked Trees, Top-Down Tree Transducers, and Macro Tree Transducers

This module formalizes ranked alphabets, ranked trees, unary tree encodings of strings,
yields of ranked trees, deterministic bottom-up tree automata (`BTA`), deterministic top-down
tree transducers with regular look-ahead (`TDTT_R`), and total deterministic macro tree transducers
with and without regular look-ahead (`MTT`, `MTT_R`), together with the composition laws and
Claim `clm:clarification-mtt` from Section 5.1 of `arXiv:2301.09234`:
- `MTT_R = MTT` (Engelfriet–Vogler 1985, Theorem 4.21),
- `TDTT_R ∘ MTT = MTT` (Engelfriet–Maneth 1999, Lemma 5),
- `SO(MTT^1) = { yield ∘ f | f ∈ TDTT_R }` and `SO(MTT^{k+2}) = { yield ∘ f | f ∈ MTT^{k+1} }`
  (Claim `clm:clarification-mtt`).
-/

public section

namespace Papers.arxiv_2301_09234

universe u v w

/-! ## Ranked alphabets, ranked trees, string encodings, and yields -/

/-- A finite ranked alphabet: a finite type of symbols equipped with an arity (`rank`) function. -/
structure RankedAlphabet where
  /-- The underlying finite symbol type. -/
  Sym : Type u
  /-- Finiteness of the symbol set. -/
  [fintype : Fintype Sym]
  /-- Decidable equality on symbols. -/
  [decEq : DecidableEq Sym]
  /-- Arity (number of children) of each symbol. -/
  rank : Sym → ℕ

instance (Γ : RankedAlphabet.{u}) : Fintype Γ.Sym := Γ.fintype
instance (Γ : RankedAlphabet.{u}) : DecidableEq Γ.Sym := Γ.decEq

/-- Ranked trees over a ranked alphabet `Γ`. -/
inductive RankedTree (Γ : RankedAlphabet.{u}) : Type u
  | node (s : Γ.Sym) (children : Fin (Γ.rank s) → RankedTree Γ) : RankedTree Γ

/-- The number of nodes in a ranked tree. -/
noncomputable def RankedTree.size {Γ : RankedAlphabet.{u}} : RankedTree Γ → ℕ :=
  RankedTree.rec fun s _ ih => 1 + ((List.finRange (Γ.rank s)).map ih).sum

theorem RankedTree.size_node {Γ : RankedAlphabet.{u}} (s : Γ.Sym)
    (ch : Fin (Γ.rank s) → RankedTree Γ) :
    (RankedTree.node s ch).size =
      1 + ((List.finRange (Γ.rank s)).map fun i => (ch i).size).sum := by rfl

theorem RankedTree.size_pos {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) : 0 < t.size := by
  cases t with
  | node s ch =>
    rw [RankedTree.size_node]
    omega

/-- The empty ranked alphabet (whose tree type is empty). -/
@[expose]
noncomputable def emptyRankedAlphabet : RankedAlphabet.{0} where
  Sym := PEmpty
  rank := PEmpty.elim

/-- Encoding of strings over `Ω` as unary trees: each `some c` has rank `1` and `none` (`ε̂`) has
rank `0` (`main.tex:937`). -/
@[expose]
noncomputable def stringRankedAlphabet (Ω : Type u) [Fintype Ω] [DecidableEq Ω] :
    RankedAlphabet.{u} where
  Sym := Option Ω
  rank
    | some _ => 1
    | none => 0

/-- Converts a string over `Ω` into its unary ranked tree over `stringRankedAlphabet Ω`. -/
noncomputable def stringToTree {Ω : Type u} [Fintype Ω] [DecidableEq Ω] :
    List Ω → RankedTree (stringRankedAlphabet Ω)
  | [] => .node none Fin.elim0
  | c :: w => .node (some c) (fun _ => stringToTree w)

/-- Converts a unary ranked tree over `stringRankedAlphabet Ω` back into a string over `Ω`. -/
noncomputable def treeToString {Ω : Type u} [Fintype Ω] [DecidableEq Ω] :
    RankedTree (stringRankedAlphabet Ω) → List Ω :=
  RankedTree.rec fun s _ ih =>
    match s with
    | none => []
    | some c => c :: ih ⟨0, Nat.zero_lt_one⟩

theorem treeToString_node_none {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (ch : Fin 0 → RankedTree (stringRankedAlphabet Ω)) :
    treeToString (.node none ch) = [] := by rfl

theorem treeToString_node_some {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (c : Ω)
    (ch : Fin 1 → RankedTree (stringRankedAlphabet Ω)) :
    treeToString (.node (some c) ch) = c :: treeToString (ch 0) := by rfl

theorem treeToString_stringToTree {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (w : List Ω) :
    treeToString (stringToTree w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg (c :: ·) ih

theorem stringToTree_treeToString {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (t : RankedTree (stringRankedAlphabet Ω)) :
    stringToTree (treeToString t) = t := by
  induction t with
  | node s ch ih =>
    cases s with
    | none =>
      change RankedTree.node (Γ := stringRankedAlphabet Ω) none Fin.elim0 =
        RankedTree.node none ch
      congr 1; funext i; exact Fin.elim0 i
    | some c =>
      let i0 : Fin ((stringRankedAlphabet Ω).rank (some c)) := ⟨0, Nat.zero_lt_one⟩
      change RankedTree.node (Γ := stringRankedAlphabet Ω) (some c)
        (fun _ => stringToTree (treeToString (ch i0))) = RankedTree.node (some c) ch
      congr 1; funext i
      have hi : i = i0 := Fin.ext (show i.1 = 0 by have := i.2; change i.1 < 1 at this; omega)
      subst hi; exact ih i0

/-- Equivalence between strings `List Ω` and unary trees `RankedTree (stringRankedAlphabet Ω)`. -/
noncomputable def stringTreeEquiv (Ω : Type u) [Fintype Ω] [DecidableEq Ω] :
    List Ω ≃ RankedTree (stringRankedAlphabet Ω) where
  toFun := stringToTree
  invFun := treeToString
  left_inv := treeToString_stringToTree
  right_inv := stringToTree_treeToString

/-- The leaf yield of a ranked tree under a leaf labeling `label : Δ.Sym → Option Ω`, where
`some c` produces `[c]` and `none` represents the empty leaf `ε` producing `[]`. -/
noncomputable def treeYield {Δ : RankedAlphabet.{u}} {Ω : Type v}
    (label : Δ.Sym → Option Ω) : RankedTree Δ → List Ω :=
  RankedTree.rec fun s _ ih =>
    if Δ.rank s = 0 then
      match label s with
      | some c => [c]
      | none => []
    else
      (List.finRange (Δ.rank s)).flatMap ih

theorem treeYield_node {Δ : RankedAlphabet.{u}} {Ω : Type v}
    (label : Δ.Sym → Option Ω) (s : Δ.Sym) (ch : Fin (Δ.rank s) → RankedTree Δ) :
    treeYield label (.node s ch) =
      if Δ.rank s = 0 then
        match label s with
        | some c => [c]
        | none => []
      else
        (List.finRange (Δ.rank s)).flatMap fun i => treeYield label (ch i) := by rfl

/-- Canonical binary-concatenation output alphabet for string yields over `Ω`:
`none` is binary concatenation (rank `2`), `some none` is the empty leaf `ε` (rank `0`), and
`some (some c)` is a leaf labeled `c` (rank `0`). -/
@[expose]
noncomputable def binYieldAlphabet (Ω : Type u) [Fintype Ω] [DecidableEq Ω] :
    RankedAlphabet.{u} where
  Sym := Option (Option Ω)
  rank
    | none => 2
    | some none => 0
    | some (some _) => 0

/-- Standard leaf labeling of `binYieldAlphabet Ω`. -/
noncomputable def binYieldLabel {Ω : Type u} [Fintype Ω] [DecidableEq Ω] :
    (binYieldAlphabet Ω).Sym → Option Ω
  | none => none
  | some x => x

theorem treeYield_binYield_bin {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (ch : Fin 2 → RankedTree (binYieldAlphabet Ω)) :
    treeYield binYieldLabel (.node none ch) =
      treeYield binYieldLabel (ch 0) ++ treeYield binYieldLabel (ch 1) := by
  change (List.finRange 2).flatMap (fun i => treeYield binYieldLabel (ch i)) = _
  simp [List.finRange_succ]

theorem treeYield_binYield_eps {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (ch : Fin 0 → RankedTree (binYieldAlphabet Ω)) :
    treeYield binYieldLabel (.node (some none) ch) = [] := by rfl

theorem treeYield_binYield_leaf {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (c : Ω)
    (ch : Fin 0 → RankedTree (binYieldAlphabet Ω)) :
    treeYield binYieldLabel (.node (some (some c)) ch) = [c] := by rfl

/-- Builds a constant tree over `binYieldAlphabet Ω` whose yield is `w`. -/
noncomputable def wordToBinTree {Ω : Type u} [Fintype Ω] [DecidableEq Ω] :
    List Ω → RankedTree (binYieldAlphabet Ω)
  | [] => .node (some none) Fin.elim0
  | c :: w =>
    .node none fun i =>
      if i.1 = 0 then .node (some (some c)) Fin.elim0 else wordToBinTree w

theorem treeYield_wordToBinTree {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (w : List Ω) :
    treeYield binYieldLabel (wordToBinTree w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change treeYield binYieldLabel
      (.node none (fun i : Fin 2 =>
        if i.1 = 0 then .node (some (some c)) Fin.elim0 else wordToBinTree w)) = c :: w
    rw [treeYield_binYield_bin]
    simp [treeYield_binYield_leaf, ih]

/-- Translates trees along a rank-preserving bijection of alphabets. -/
noncomputable def RankedTree.relabel {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (f : Γ.Sym → Δ.Sym) (hf : ∀ s, Δ.rank (f s) = Γ.rank s) :
    RankedTree Γ → RankedTree Δ :=
  RankedTree.rec fun s _ ih => .node (f s) (fun i => ih (Fin.cast (hf s) i))

/-- Canonical `Type 0` copy of any ranked alphabet `Γ`, using `Fin (Fintype.card Γ.Sym)`. -/
@[expose]
noncomputable def shrinkAlphabet (Γ : RankedAlphabet.{u}) : RankedAlphabet.{0} where
  Sym := Fin (Fintype.card Γ.Sym)
  rank i := Γ.rank ((Fintype.equivFin Γ.Sym).symm i)

/-! ## Deterministic bottom-up tree automata (`BTA`) -/

/-- A deterministic bottom-up finite tree automaton (without accepting set, used both for regular
tree languages and regular look-ahead). -/
structure BTA (Γ : RankedAlphabet.{u}) where
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of states. -/
  [fintype : Fintype Q]
  /-- Decidable equality on states. -/
  [decEq : DecidableEq Q]
  /-- Bottom-up transition function. -/
  step : (s : Γ.Sym) → (Fin (Γ.rank s) → Q) → Q

instance {Γ : RankedAlphabet.{u}} (A : BTA Γ) : Fintype A.Q := A.fintype
instance {Γ : RankedAlphabet.{u}} (A : BTA Γ) : DecidableEq A.Q := A.decEq

/-- Runs a deterministic bottom-up tree automaton on a ranked tree. -/
noncomputable def BTA.run {Γ : RankedAlphabet.{u}} (A : BTA Γ) : RankedTree Γ → A.Q :=
  RankedTree.rec fun s _ ih => A.step s ih

theorem BTA.run_node {Γ : RankedAlphabet.{u}} (A : BTA Γ) (s : Γ.Sym)
    (ch : Fin (Γ.rank s) → RankedTree Γ) :
    A.run (.node s ch) = A.step s (fun i => A.run (ch i)) := by rfl

/-- The trivial 1-state bottom-up tree automaton. -/
noncomputable def BTA.trivial (Γ : RankedAlphabet.{u}) : BTA Γ where
  Q := Unit
  step _ _ := ()

/-- Product of two bottom-up tree automata on the same alphabet. -/
@[expose]
noncomputable def BTA.prod {Γ : RankedAlphabet.{u}} (A B : BTA Γ) : BTA Γ where
  Q := A.Q × B.Q
  step s ch := (A.step s (fun i => (ch i).1), B.step s (fun i => (ch i).2))

theorem BTA.prod_run {Γ : RankedAlphabet.{u}} (A B : BTA Γ) (t : RankedTree Γ) :
    (A.prod B).run t = (A.run t, B.run t) := by
  induction t with
  | node s ch ih =>
    change (A.step s (fun i => ((A.prod B).run (ch i)).1),
      B.step s (fun i => ((A.prod B).run (ch i)).2)) =
      (A.step s (fun i => A.run (ch i)), B.step s (fun i => B.run (ch i)))
    simp only [ih]

/-! ## Top-down tree transducers (`TDTT` and `TDTT_R`) -/

/-- Right-hand side expression of a top-down tree transducer with `k` input children. -/
inductive DtExpr (Q : Type) (Δ : RankedAlphabet.{u}) (k : ℕ) : Type u
  | call (q : Q) (child : Fin k) : DtExpr Q Δ k
  | node (s : Δ.Sym) (args : Fin (Δ.rank s) → DtExpr Q Δ k) : DtExpr Q Δ k

/-- Evaluates a `DtExpr` given child-state interpretations `sub : Q → Fin k → RankedTree Δ`. -/
noncomputable def DtExpr.eval {Q : Type} {Δ : RankedAlphabet.{u}} {k : ℕ}
    (sub : Q → Fin k → RankedTree Δ) : DtExpr Q Δ k → RankedTree Δ :=
  DtExpr.rec sub (fun s _ ih => .node s ih)

theorem DtExpr.eval_call {Q : Type} {Δ : RankedAlphabet.{u}} {k : ℕ}
    (sub : Q → Fin k → RankedTree Δ) (q : Q) (i : Fin k) :
    (DtExpr.call q i).eval sub = sub q i := by rfl

theorem DtExpr.eval_node {Q : Type} {Δ : RankedAlphabet.{u}} {k : ℕ}
    (sub : Q → Fin k → RankedTree Δ) (s : Δ.Sym) (args : Fin (Δ.rank s) → DtExpr Q Δ k) :
    (DtExpr.node s args).eval sub = .node s (fun c => (args c).eval sub) := by rfl

/-- Embeds a constant tree as a `DtExpr` making no recursive calls. -/
noncomputable def DtExpr.ofTree {Q : Type} {Δ : RankedAlphabet.{u}} {k : ℕ} :
    RankedTree Δ → DtExpr Q Δ k :=
  RankedTree.rec fun s _ ih => .node s ih

theorem DtExpr.eval_ofTree {Q : Type} {Δ : RankedAlphabet.{u}} {k : ℕ}
    (sub : Q → Fin k → RankedTree Δ) (t : RankedTree Δ) :
    (DtExpr.ofTree t).eval sub = t := by
  induction t with
  | node s ch ih =>
    change RankedTree.node s (fun c => (DtExpr.ofTree (ch c)).eval sub) = RankedTree.node s ch
    congr 1; funext c; exact ih c

/-- Total deterministic top-down tree transducer with regular look-ahead (`DT^R`). -/
structure TDTT_R (Γ : RankedAlphabet.{u}) (Δ : RankedAlphabet.{v}) where
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of states. -/
  [fintype : Fintype Q]
  /-- Decidable equality on states. -/
  [decEq : DecidableEq Q]
  /-- Initial state. -/
  q₀ : Q
  /-- Bottom-up regular look-ahead automaton on input trees. -/
  lookahead : BTA Γ
  /-- Transition rules depending on the look-ahead states of the children. -/
  rule : Q → (s : Γ.Sym) → (Fin (Γ.rank s) → lookahead.Q) → DtExpr Q Δ (Γ.rank s)

instance {Γ Δ} (T : TDTT_R Γ Δ) : Fintype T.Q := T.fintype
instance {Γ Δ} (T : TDTT_R Γ Δ) : DecidableEq T.Q := T.decEq

/-- State-indexed semantics of a `TDTT_R`. -/
noncomputable def TDTT_R.eval {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (T : TDTT_R Γ Δ) :
    RankedTree Γ → T.Q → RankedTree Δ :=
  RankedTree.rec fun s ch ih q =>
    (T.rule q s (fun i => T.lookahead.run (ch i))).eval (fun q' i => ih i q')

theorem TDTT_R.eval_node {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (T : TDTT_R Γ Δ)
    (s : Γ.Sym) (ch : Fin (Γ.rank s) → RankedTree Γ) (q : T.Q) :
    T.eval (.node s ch) q =
      (T.rule q s (fun i => T.lookahead.run (ch i))).eval (fun q' i => T.eval (ch i) q') := by rfl

/-- Function computed by a `TDTT_R`. -/
noncomputable def TDTT_R.run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (T : TDTT_R Γ Δ)
    (t : RankedTree Γ) : RankedTree Δ :=
  T.eval t T.q₀

theorem TDTT_R.run_eq {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (T : TDTT_R Γ Δ)
    (t : RankedTree Γ) : T.run t = T.eval t T.q₀ := by rfl

/-- The identity `TDTT_R` on any ranked alphabet. -/
noncomputable def TDTT_R.id (Γ : RankedAlphabet.{u}) : TDTT_R Γ Γ where
  Q := Unit
  q₀ := ()
  lookahead := BTA.trivial Γ
  rule _ s _ := .node s (fun i => .call () i)

theorem TDTT_R.id_run (Γ : RankedAlphabet.{u}) (t : RankedTree Γ) :
    (TDTT_R.id Γ).run t = t := by
  induction t with
  | node s ch ih =>
    change RankedTree.node s (fun i => (TDTT_R.id Γ).run (ch i)) = RankedTree.node s ch
    congr 1; funext i; exact ih i

private noncomputable def dtExprLiftOption {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ} :
    DtExpr Q Δ k → DtExpr (Option Q) Δ k :=
  DtExpr.rec (fun q' i => .call (some q') i) (fun d _ ih => .node d ih)

private theorem dtExprLiftOption_eval {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (sub : Option Q → Fin k → RankedTree Δ) (e : DtExpr Q Δ k) :
    (dtExprLiftOption e).eval sub = e.eval (fun q' i => sub (some q') i) := by
  induction e with
  | call q i => rfl
  | node d args ih =>
    change RankedTree.node d _ = RankedTree.node d _
    congr 1; funext c; exact ih c

/-- Restricts a `TDTT_R` to a regular tree language recognized by a `BTA` `B` with acceptance
predicate `acc`, falling back to a constant tree `fallback` on rejected inputs. -/
noncomputable def TDTT_R.guard {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (B : BTA Γ) (acc : B.Q → Bool) (fallback : RankedTree Δ) :
    TDTT_R Γ Δ where
  Q := Option T.Q
  q₀ := none
  lookahead := T.lookahead.prod B
  rule q s lk :=
    match q with
    | none =>
      if acc (B.step s (fun i => (lk i).2)) then
        dtExprLiftOption (T.rule T.q₀ s (fun i => (lk i).1))
      else
        DtExpr.ofTree fallback
    | some q' =>
      dtExprLiftOption (T.rule q' s (fun i => (lk i).1))

theorem TDTT_R.guard_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (B : BTA Γ) (acc : B.Q → Bool) (fallback : RankedTree Δ)
    (t : RankedTree Γ) :
    (T.guard B acc fallback).run t =
      if acc (B.run t) then T.run t else fallback := by
  have hsome : ∀ u q, (T.guard B acc fallback).eval u (some q) = T.eval u q := by
    intro u
    induction u with
    | node s ch ih =>
      intro q
      change (dtExprLiftOption (T.rule q s (fun i => ((T.lookahead.prod B).run (ch i)).1))).eval
        (fun q' i => (T.guard B acc fallback).eval (ch i) q') =
        (T.rule q s (fun i => T.lookahead.run (ch i))).eval (fun q' i => T.eval (ch i) q')
      simp only [BTA.prod_run]
      exact (dtExprLiftOption_eval (fun q' i => (T.guard B acc fallback).eval (ch i) q') _).trans
        (congrArg (fun f => DtExpr.eval f _) (funext fun q' => funext fun i => ih i q'))
  cases t with
  | node s ch =>
    change (if acc (B.step s (fun i => ((T.lookahead.prod B).run (ch i)).2)) then
      dtExprLiftOption (T.rule T.q₀ s (fun i => ((T.lookahead.prod B).run (ch i)).1))
    else DtExpr.ofTree fallback).eval (fun q' i => (T.guard B acc fallback).eval (ch i) q') = _
    rw [BTA.run_node]
    simp only [BTA.prod_run]
    split_ifs with h
    · exact (dtExprLiftOption_eval (fun q' i => (T.guard B acc fallback).eval (ch i) q') _).trans
        (congrArg (fun f => DtExpr.eval f _) (funext fun q' => funext fun i => hsome (ch i) q'))
    · exact DtExpr.eval_ofTree _ fallback

/-! ## Macro tree transducers (`MTT` and `MTT_R`) -/

/-- Right-hand side expression of a macro tree transducer with `k` input children and `m`
context parameters. -/
inductive MttExpr (Q : Type) (paramRank : Q → ℕ) (Δ : RankedAlphabet.{u}) (k m : ℕ) : Type u
  | param (j : Fin m) : MttExpr Q paramRank Δ k m
  | call (q : Q) (child : Fin k) (args : Fin (paramRank q) → MttExpr Q paramRank Δ k m) :
      MttExpr Q paramRank Δ k m
  | node (s : Δ.Sym) (args : Fin (Δ.rank s) → MttExpr Q paramRank Δ k m) :
      MttExpr Q paramRank Δ k m

/-- Evaluates an `MttExpr` given child state-evaluators `sub` and parameter trees `env`. -/
noncomputable def MttExpr.eval {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{u}} {k m : ℕ}
    (sub : Fin k → (q : Q) → (Fin (paramRank q) → RankedTree Δ) → RankedTree Δ)
    (env : Fin m → RankedTree Δ) : MttExpr Q paramRank Δ k m → RankedTree Δ :=
  MttExpr.rec env (fun q i _ ih => sub i q ih) (fun s _ ih => .node s ih)

theorem MttExpr.eval_param {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{u}} {k m : ℕ}
    (sub : Fin k → (q : Q) → (Fin (paramRank q) → RankedTree Δ) → RankedTree Δ)
    (env : Fin m → RankedTree Δ) (j : Fin m) :
    (MttExpr.param (Q := Q) (paramRank := paramRank) (Δ := Δ) (k := k) j).eval sub env =
      env j := by rfl

theorem MttExpr.eval_call {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{u}} {k m : ℕ}
    (sub : Fin k → (q : Q) → (Fin (paramRank q) → RankedTree Δ) → RankedTree Δ)
    (env : Fin m → RankedTree Δ) (q : Q) (i : Fin k)
    (args : Fin (paramRank q) → MttExpr Q paramRank Δ k m) :
    (MttExpr.call q i args).eval sub env = sub i q (fun j => (args j).eval sub env) := by rfl

theorem MttExpr.eval_node {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{u}} {k m : ℕ}
    (sub : Fin k → (q : Q) → (Fin (paramRank q) → RankedTree Δ) → RankedTree Δ)
    (env : Fin m → RankedTree Δ) (s : Δ.Sym)
    (args : Fin (Δ.rank s) → MttExpr Q paramRank Δ k m) :
    (MttExpr.node s args).eval sub env = .node s (fun c => (args c).eval sub env) := by rfl

/-- Total deterministic macro tree transducer (without regular look-ahead). -/
structure MTT (Γ : RankedAlphabet.{u}) (Δ : RankedAlphabet.{v}) where
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of states. -/
  [fintype : Fintype Q]
  /-- Decidable equality on states. -/
  [decEq : DecidableEq Q]
  /-- Number of context parameters of each state. -/
  paramRank : Q → ℕ
  /-- Initial state (with 0 context parameters). -/
  q₀ : Q
  /-- The initial state takes 0 context parameters. -/
  hinit : paramRank q₀ = 0
  /-- Transition rules. -/
  rule : (q : Q) → (s : Γ.Sym) → MttExpr Q paramRank Δ (Γ.rank s) (paramRank q)

instance {Γ Δ} (M : MTT Γ Δ) : Fintype M.Q := M.fintype
instance {Γ Δ} (M : MTT Γ Δ) : DecidableEq M.Q := M.decEq

/-- State-and-parameter semantics of an `MTT`. -/
noncomputable def MTT.eval {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT Γ Δ) :
    RankedTree Γ → (q : M.Q) → (Fin (M.paramRank q) → RankedTree Δ) → RankedTree Δ :=
  RankedTree.rec fun s _ ih q env => (M.rule q s).eval ih env

theorem MTT.eval_node {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT Γ Δ)
    (s : Γ.Sym) (ch : Fin (Γ.rank s) → RankedTree Γ)
    (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ) :
    M.eval (.node s ch) q env = (M.rule q s).eval (fun i => M.eval (ch i)) env := by rfl

/-- Function computed by an `MTT`. -/
noncomputable def MTT.run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT Γ Δ)
    (t : RankedTree Γ) : RankedTree Δ :=
  M.eval t M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))

theorem MTT.run_eq {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT Γ Δ)
    (t : RankedTree Γ) : M.run t = M.eval t M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j)) := by rfl

/-- Total deterministic macro tree transducer with regular look-ahead (`MTT^R`). -/
structure MTT_R (Γ : RankedAlphabet.{u}) (Δ : RankedAlphabet.{v}) where
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of states. -/
  [fintype : Fintype Q]
  /-- Decidable equality on states. -/
  [decEq : DecidableEq Q]
  /-- Number of context parameters of each state. -/
  paramRank : Q → ℕ
  /-- Initial state (with 0 context parameters). -/
  q₀ : Q
  /-- The initial state takes 0 context parameters. -/
  hinit : paramRank q₀ = 0
  /-- Bottom-up regular look-ahead automaton on input trees. -/
  lookahead : BTA Γ
  /-- Transition rules depending on child look-ahead states. -/
  rule : (q : Q) → (s : Γ.Sym) → (Fin (Γ.rank s) → lookahead.Q) →
    MttExpr Q paramRank Δ (Γ.rank s) (paramRank q)

instance {Γ Δ} (M : MTT_R Γ Δ) : Fintype M.Q := M.fintype
instance {Γ Δ} (M : MTT_R Γ Δ) : DecidableEq M.Q := M.decEq

/-- State-and-parameter semantics of an `MTT_R`. -/
noncomputable def MTT_R.eval {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT_R Γ Δ) :
    RankedTree Γ → (q : M.Q) → (Fin (M.paramRank q) → RankedTree Δ) → RankedTree Δ :=
  RankedTree.rec fun s ch ih q env =>
    (M.rule q s (fun i => M.lookahead.run (ch i))).eval ih env

theorem MTT_R.eval_node {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT_R Γ Δ)
    (s : Γ.Sym) (ch : Fin (Γ.rank s) → RankedTree Γ)
    (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ) :
    M.eval (.node s ch) q env =
      (M.rule q s (fun i => M.lookahead.run (ch i))).eval (fun i => M.eval (ch i)) env := by rfl

/-- Function computed by an `MTT_R`. -/
noncomputable def MTT_R.run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT_R Γ Δ)
    (t : RankedTree Γ) : RankedTree Δ :=
  M.eval t M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))

/-! ## Look-ahead elimination (`MTT_R = MTT`, Engelfriet–Vogler 1985, Theorem 4.21) -/

private noncomputable def mttExprLiftOption {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{v}}
    {p0 : ℕ} {k m : ℕ} :
    MttExpr Q paramRank Δ k m →
    MttExpr (Option Q) (Option.elim' p0 paramRank) Δ k m :=
  MttExpr.rec
    (fun j => .param j)
    (fun q i _ ih => .call (some q) i ih)
    (fun s _ ih => .node s ih)

private theorem mttExprLiftOption_eval {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{v}}
    {p0 k m : ℕ}
    (sub : Fin k → (q : Option Q) → (Fin (Option.elim' p0 paramRank q) → RankedTree Δ) →
      RankedTree Δ)
    (env : Fin m → RankedTree Δ) (e : MttExpr Q paramRank Δ k m) :
    (mttExprLiftOption (p0 := p0) e).eval sub env =
      e.eval (fun i q => sub i (some q)) env := by
  induction e with
  | param j => rfl
  | call q i args ih =>
    change sub i (some q) (fun j => (mttExprLiftOption (args j)).eval sub env) =
      sub i (some q) (fun j => (args j).eval (fun i q => sub i (some q)) env)
    congr 1; funext j; exact ih j
  | node s args ih =>
    change RankedTree.node s _ = RankedTree.node s _
    congr 1; funext c; exact ih c

private noncomputable def mttDispatch {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{v}}
    {S : Type} [Fintype S] (eqS : S ≃ Fin (Fintype.card S))
    {k m : ℕ} (body : (Fin k → S) → MttExpr (Option Q)
      (Option.elim' (Fintype.card S) paramRank) Δ k m) :
    (j : ℕ) → j ≤ k → (Fin j → S) →
    MttExpr (Option Q) (Option.elim' (Fintype.card S) paramRank) Δ k m
  | j, hjk, acc =>
    if hlt : j < k then
      .call none ⟨j, hlt⟩ fun idx =>
        mttDispatch eqS body (j + 1) hlt (Fin.snoc acc (eqS.symm idx))
    else
      body (fun i => acc ⟨i.1, by omega⟩)
termination_by j _ _ => k - j

private theorem mttDispatch_eval {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{v}}
    {S : Type} [Fintype S] (eqS : S ≃ Fin (Fintype.card S))
    {k m : ℕ} (body : (Fin k → S) → MttExpr (Option Q)
      (Option.elim' (Fintype.card S) paramRank) Δ k m)
    (sub : Fin k → (q : Option Q) →
      (Fin (Option.elim' (Fintype.card S) paramRank q) → RankedTree Δ) → RankedTree Δ)
    (env : Fin m → RankedTree Δ)
    (vals : Fin k → S)
    (hdisp : ∀ (i : Fin k) (args : Fin (Fintype.card S) → RankedTree Δ),
      sub i none args = args (eqS (vals i))) :
    ∀ (j : ℕ) (hjk : j ≤ k) (acc : Fin j → S),
      (∀ i : Fin j, acc i = vals ⟨i.1, by omega⟩) →
      (mttDispatch eqS body j hjk acc).eval sub env = (body vals).eval sub env := by
  intro j
  induction hrem : k - j generalizing j with
  | zero =>
    intro hjk acc hacc
    unfold mttDispatch
    split_ifs with hlt
    · omega
    · have hfun : (fun i : Fin k => acc ⟨i.1, by omega⟩) = vals := by
        funext i; exact hacc ⟨i.1, by omega⟩
      rw [hfun]
  | succ r ih =>
    intro hjk acc hacc
    unfold mttDispatch
    split_ifs with hlt
    · change sub ⟨j, hlt⟩ none (fun idx : Fin (Fintype.card S) =>
        (mttDispatch eqS body (j + 1) hlt (Fin.snoc acc (eqS.symm idx))).eval sub env) = _
      rw [hdisp ⟨j, hlt⟩, Equiv.symm_apply_apply]
      refine ih (j + 1) (by omega) hlt (Fin.snoc acc (vals ⟨j, hlt⟩)) ?_
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [Fin.snoc]
      · simp only [Fin.snoc_castSucc]
        exact hacc i'
    · omega

/-- Eliminates regular look-ahead from any `MTT_R`, producing an equivalent plain `MTT`
(Engelfriet–Vogler 1985, Theorem 4.21). -/
noncomputable def MTT_R.toMTT {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT_R Γ Δ) : MTT Γ Δ :=
  let eqS := Fintype.equivFin M.lookahead.Q
  { Q := Option M.Q
    paramRank := Option.elim' (Fintype.card M.lookahead.Q) M.paramRank
    q₀ := some M.q₀
    hinit := M.hinit
    rule := fun q s =>
      match q with
      | none =>
        mttDispatch eqS (fun vec => .param (eqS (M.lookahead.step s vec))) 0 (Nat.zero_le _)
          Fin.elim0
      | some q' =>
        mttDispatch eqS (fun vec => mttExprLiftOption (M.rule q' s vec)) 0 (Nat.zero_le _)
          Fin.elim0 }

theorem MTT_R.toMTT_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} (M : MTT_R Γ Δ) :
    M.toMTT.run = M.run := by
  let eqS := Fintype.equivFin M.lookahead.Q
  have hmain : ∀ t : RankedTree Γ,
      (∀ args : Fin (Fintype.card M.lookahead.Q) → RankedTree Δ,
        M.toMTT.eval t none args = args (eqS (M.lookahead.run t))) ∧
      (∀ (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ),
        M.toMTT.eval t (some q) env = M.eval t q env) := by
    intro t
    induction t with
    | node s ch ih =>
      have hdisp : ∀ (i : Fin (Γ.rank s)) (args : Fin (Fintype.card M.lookahead.Q) → RankedTree Δ),
          M.toMTT.eval (ch i) none args = args (eqS (M.lookahead.run (ch i))) :=
        fun i => (ih i).1
      constructor
      · intro args
        rw [BTA.run_node]
        change (mttDispatch eqS (fun vec => .param (eqS (M.lookahead.step s vec))) 0
          (Nat.zero_le _) Fin.elim0).eval (fun i => M.toMTT.eval (ch i)) args = _
        exact (mttDispatch_eval (paramRank := M.paramRank) eqS _ (fun i => M.toMTT.eval (ch i))
          args (fun i => M.lookahead.run (ch i)) hdisp 0 (Nat.zero_le _)
          Fin.elim0 (fun i => Fin.elim0 i)).trans rfl
      · intro q env
        rw [MTT_R.eval_node]
        change (mttDispatch eqS (fun vec => mttExprLiftOption (M.rule q s vec)) 0
          (Nat.zero_le _) Fin.elim0).eval (fun i => M.toMTT.eval (ch i)) env = _
        refine (mttDispatch_eval (paramRank := M.paramRank) eqS _ (fun i => M.toMTT.eval (ch i))
          env (fun i => M.lookahead.run (ch i)) hdisp 0 (Nat.zero_le _)
          Fin.elim0 (fun i => Fin.elim0 i)).trans ?_
        exact (mttExprLiftOption_eval (p0 := Fintype.card M.lookahead.Q)
          (fun i => M.toMTT.eval (ch i)) env _).trans
          (congrArg (fun f => MttExpr.eval f env _)
            (funext fun i => funext fun q' => funext fun env' => (ih i).2 q' env'))
  funext t
  exact (hmain t).2 M.q₀ _

/-! ## Composition `TDTT_R ∘ MTT ⊆ MTT` (Engelfriet–Maneth 1999, Lemma 5) -/

/-- The finite summary state of `BTA A` running on the output of an `MTT M`: for each `M`-state `q`
and input parameter `A`-states, records the resulting `A`-state of `M.eval t q env`. -/
private noncomputable def mttLookaheadBTA {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT Γ Δ) (A : BTA Δ) : BTA Γ where
  Q := (q : M.Q) → (Fin (M.paramRank q) → A.Q) → A.Q
  step s ch q ρ :=
    MttExpr.rec
      ρ
      (fun q' i _ ih => ch i q' ih)
      (fun d _ ih => A.step d ih)
      (M.rule q s)

private theorem mttLookaheadBTA_expr {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT Γ Δ) (A : BTA Δ) {k m : ℕ}
    (sub : Fin k → (q : M.Q) → (Fin (M.paramRank q) → RankedTree Δ) → RankedTree Δ)
    (subS : Fin k → (q : M.Q) → (Fin (M.paramRank q) → A.Q) → A.Q)
    (hsub : ∀ i q env, A.run (sub i q env) = subS i q (fun j => A.run (env j)))
    (env : Fin m → RankedTree Δ) (e : MttExpr M.Q M.paramRank Δ k m) :
    A.run (e.eval sub env) =
      MttExpr.rec (fun j => A.run (env j)) (fun q' i _ ih => subS i q' ih)
        (fun d _ ih => A.step d ih) e := by
  induction e with
  | param j => rfl
  | call q' i args ih =>
    rw [MttExpr.eval_call, hsub]
    change subS i q' (fun j => A.run ((args j).eval sub env)) = subS i q' _
    congr 1; funext j; exact ih j
  | node d args ih =>
    rw [MttExpr.eval_node, BTA.run_node]
    change A.step d (fun c => A.run ((args c).eval sub env)) = A.step d _
    congr 1; funext c; exact ih c

private theorem mttLookaheadBTA_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT Γ Δ) (A : BTA Δ) (t : RankedTree Γ)
    (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ) :
    A.run (M.eval t q env) = (mttLookaheadBTA M A).run t q (fun j => A.run (env j)) := by
  induction t generalizing q with
  | node s ch ih =>
    rw [MTT.eval_node, BTA.run_node]
    exact mttLookaheadBTA_expr M A (fun i => M.eval (ch i))
      (fun i => (mttLookaheadBTA M A).run (ch i)) ih env (M.rule q s)

/-- Evaluates a `DtExpr` by substituting each child call `(p, c)` with a translated `MttExpr`. -/
private noncomputable def dtExprSubstMtt {Q_T Q_N : Type} {pRank : Q_N → ℕ}
    {Ω : RankedAlphabet.{w}} {k m r : ℕ}
    (f : Q_T → Fin r → MttExpr Q_N pRank Ω k m) : DtExpr Q_T Ω r → MttExpr Q_N pRank Ω k m :=
  DtExpr.rec f (fun s _ ih => .node s ih)

private theorem dtExprSubstMtt_eval {Q_T Q_N : Type} {pRank : Q_N → ℕ} {Ω : RankedAlphabet.{w}}
    {k m r : ℕ}
    (sub : Fin k → (q : Q_N) → (Fin (pRank q) → RankedTree Ω) → RankedTree Ω)
    (env : Fin m → RankedTree Ω)
    (f : Q_T → Fin r → MttExpr Q_N pRank Ω k m) (d : DtExpr Q_T Ω r) :
    (dtExprSubstMtt f d).eval sub env = d.eval (fun p c => (f p c).eval sub env) := by
  induction d with
  | call p c => rfl
  | node s args ih =>
    change RankedTree.node s _ = RankedTree.node s _
    congr 1; funext a; exact ih a

private noncomputable def compStateOf {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) {k m : ℕ}
    (lk : Fin k → (mttLookaheadBTA M T.lookahead).Q) (ρ : Fin m → T.lookahead.Q) :
    MttExpr M.Q M.paramRank Δ k m → T.lookahead.Q :=
  MttExpr.rec ρ (fun q' i _ ih => lk i q' ih) (fun d _ ih => T.lookahead.step d ih)

private noncomputable def compTr {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) {k m : ℕ}
    (lk : Fin k → (mttLookaheadBTA M T.lookahead).Q) (ρ : Fin m → T.lookahead.Q)
    (eqM : T.Q × Fin m ≃ Fin (Fintype.card (T.Q × Fin m))) :
    MttExpr M.Q M.paramRank Δ k m → T.Q →
    MttExpr (T.Q × (q : M.Q) × (Fin (M.paramRank q) → T.lookahead.Q))
      (fun x => Fintype.card (T.Q × Fin (M.paramRank x.2.1)))
      Ω k (Fintype.card (T.Q × Fin m)) :=
  let eqP (q : M.Q) := Fintype.equivFin (T.Q × Fin (M.paramRank q))
  MttExpr.rec
    (fun j p => .param (eqM (p, j)))
    (fun q' i args ih p =>
      .call (p, ⟨q', fun j' => compStateOf T M lk ρ (args j')⟩) i fun idx =>
        let pj := (eqP q').symm idx
        ih pj.2 pj.1)
    (fun d args ih p =>
      dtExprSubstMtt (fun p' c => ih c p')
        (T.rule p d (fun c => compStateOf T M lk ρ (args c))))

/-- Composes a `TDTT_R` `T` after an `MTT` `M`, producing an `MTT_R` computing `T.run ∘ M.run`.
Together with `MTT_R.toMTT`, this proves `TDTT_R ∘ MTT ⊆ MTT` (Engelfriet–Maneth 1999, Lemma 5). -/
private noncomputable def compTDTTR_MTT_R {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) : MTT_R Γ Ω where
  Q := T.Q × (q : M.Q) × (Fin (M.paramRank q) → T.lookahead.Q)
  paramRank x := Fintype.card (T.Q × Fin (M.paramRank x.2.1))
  q₀ := (T.q₀, ⟨M.q₀, fun j => Fin.elim0 (M.hinit ▸ j)⟩)
  hinit := by
    change Fintype.card (T.Q × Fin (M.paramRank M.q₀)) = 0
    rw [M.hinit, Fintype.card_prod, Fintype.card_fin, mul_zero]
  lookahead := mttLookaheadBTA M T.lookahead
  rule x s lk := compTr T M lk x.2.2 (Fintype.equivFin (T.Q × Fin (M.paramRank x.2.1)))
    (M.rule x.2.1 s) x.1

private theorem compTDTTR_MTT_R_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) :
    (compTDTTR_MTT_R T M).run = T.run ∘ M.run := by
  let N := compTDTTR_MTT_R T M
  let B := mttLookaheadBTA M T.lookahead
  let eqP (q : M.Q) := Fintype.equivFin (T.Q × Fin (M.paramRank q))
  have hmain : ∀ (t : RankedTree Γ) (p : T.Q) (q : M.Q)
      (env : Fin (M.paramRank q) → RankedTree Δ),
      N.eval t (p, ⟨q, fun j => T.lookahead.run (env j)⟩)
        (fun idx => T.eval (env ((eqP q).symm idx).2) ((eqP q).symm idx).1) =
      T.eval (M.eval t q env) p := by
    intro t
    induction t with
    | node s ch ih =>
      intro p q env
      rw [MTT.eval_node]
      let lk : Fin (Γ.rank s) → B.Q := fun i => B.run (ch i)
      let ρ : Fin (M.paramRank q) → T.lookahead.Q := fun j => T.lookahead.run (env j)
      let envN : Fin (Fintype.card (T.Q × Fin (M.paramRank q))) → RankedTree Ω :=
        fun idx => T.eval (env ((eqP q).symm idx).2) ((eqP q).symm idx).1
      have hstate : ∀ e : MttExpr M.Q M.paramRank Δ (Γ.rank s) (M.paramRank q),
          compStateOf T M lk ρ e = T.lookahead.run (e.eval (fun i => M.eval (ch i)) env) :=
        fun e => (mttLookaheadBTA_expr M T.lookahead (fun i => M.eval (ch i)) lk
          (fun i q' env' => mttLookaheadBTA_run M T.lookahead (ch i) q' env') env e).symm
      have hexpr : ∀ (e : MttExpr M.Q M.paramRank Δ (Γ.rank s) (M.paramRank q)) (p' : T.Q),
          (compTr T M lk ρ (eqP q) e p').eval (fun i => N.eval (ch i)) envN =
            T.eval (e.eval (fun i => M.eval (ch i)) env) p' := by
        intro e
        induction e with
        | param j =>
          intro p'
          change envN (eqP q (p', j)) = T.eval (env j) p'
          simp [envN]
        | call q' i args iha =>
          intro p'
          rw [MttExpr.eval_call]
          change N.eval (ch i) (p', ⟨q', fun j' => compStateOf T M lk ρ (args j')⟩)
            (fun idx => (compTr T M lk ρ (eqP q) (args ((eqP q').symm idx).2)
              ((eqP q').symm idx).1).eval (fun i => N.eval (ch i)) envN) =
            T.eval (M.eval (ch i) q' (fun j' => (args j').eval _ env)) p'
          have hst : (fun j' => compStateOf T M lk ρ (args j')) =
              (fun j' => T.lookahead.run ((args j').eval (fun i => M.eval (ch i)) env)) := by
            funext j'; exact hstate (args j')
          have hargs : (fun idx => (compTr T M lk ρ (eqP q) (args ((eqP q').symm idx).2)
              ((eqP q').symm idx).1).eval (fun i => N.eval (ch i)) envN) =
              (fun idx => T.eval ((args ((eqP q').symm idx).2).eval
                (fun i => M.eval (ch i)) env) ((eqP q').symm idx).1) := by
            funext idx; exact iha ((eqP q').symm idx).2 ((eqP q').symm idx).1
          let st : N.Q := (p', ⟨q', fun j' => compStateOf T M lk ρ (args j')⟩)
          have h1 := congrArg (N.eval (ch i) st) hargs
          have h2 : N.eval (ch i) (p', ⟨q', fun j' => compStateOf T M lk ρ (args j')⟩)
              (fun idx => T.eval ((args ((eqP q').symm idx).2).eval
                (fun i => M.eval (ch i)) env) ((eqP q').symm idx).1) =
              N.eval (ch i) (p', ⟨q', fun j' =>
                T.lookahead.run ((args j').eval (fun i => M.eval (ch i)) env)⟩)
              (fun idx => T.eval ((args ((eqP q').symm idx).2).eval
                (fun i => M.eval (ch i)) env) ((eqP q').symm idx).1) :=
            congrArg (fun f : Fin (M.paramRank q') → T.lookahead.Q =>
              N.eval (ch i) (p', ⟨q', f⟩)
                (fun idx => T.eval ((args ((eqP q').symm idx).2).eval
                  (fun i => M.eval (ch i)) env) ((eqP q').symm idx).1)) hst
          exact h1.trans (h2.trans (ih i p' q' (fun j' => (args j').eval _ env)))
        | node d args iha =>
          intro p'
          rw [MttExpr.eval_node, TDTT_R.eval_node]
          change (dtExprSubstMtt (fun p'' c => compTr T M lk ρ (eqP q) (args c) p'')
            (T.rule p' d (fun c => compStateOf T M lk ρ (args c)))).eval
            (fun i => N.eval (ch i)) envN = _
          refine (dtExprSubstMtt_eval (fun i => N.eval (ch i)) envN _ _).trans ?_
          have hst : (fun c => compStateOf T M lk ρ (args c)) =
              (fun c => T.lookahead.run ((args c).eval (fun i => M.eval (ch i)) env)) := by
            funext c; exact hstate (args c)
          rw [hst]
          exact congrArg (fun f => DtExpr.eval f _) (funext fun p'' => funext fun c => iha c p'')
      exact hexpr (M.rule q s) p
  funext t
  have h0 := hmain t T.q₀ M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))
  have hρ0 : (fun j : Fin (M.paramRank M.q₀) =>
      T.lookahead.run (Fin.elim0 (M.hinit ▸ j))) =
      (fun j => Fin.elim0 (M.hinit ▸ j)) := funext fun j => Fin.elim0 (M.hinit ▸ j)
  have henv0 : (fun idx : Fin (N.paramRank N.q₀) =>
      T.eval (Fin.elim0 (M.hinit ▸ ((eqP M.q₀).symm idx).2)) ((eqP M.q₀).symm idx).1) =
      (fun j => Fin.elim0 (N.hinit ▸ j)) := funext fun idx => Fin.elim0 (N.hinit ▸ idx)
  have h1 := congrArg (N.eval t N.q₀) henv0
  have h2 := congrArg (fun f : Fin (M.paramRank M.q₀) → T.lookahead.Q =>
      N.eval t (T.q₀, ⟨M.q₀, f⟩)
        (fun idx => T.eval (Fin.elim0 (M.hinit ▸ ((eqP M.q₀).symm idx).2))
          ((eqP M.q₀).symm idx).1)) hρ0
  exact h1.symm.trans (h2.symm.trans h0)

/-- Composition of a `TDTT_R` after an `MTT` as a single plain `MTT`. -/
noncomputable def compTDTTR_MTT {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) : MTT Γ Ω :=
  (compTDTTR_MTT_R T M).toMTT

theorem compTDTTR_MTT_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} (T : TDTT_R Δ Ω) (M : MTT Γ Δ) :
    (compTDTTR_MTT T M).run = T.run ∘ M.run := by
  rw [compTDTTR_MTT, MTT_R.toMTT_run, compTDTTR_MTT_R_run]

/-! ## `SO(MTT^1) = { yield ∘ f | f ∈ TDTT_R }` -/

/-- Converts a `DtExpr` into an accumulator-passing monadic `MttExpr` computing its yield. -/
private noncomputable def dtExprToMonadic {Q : Type} {Δ : RankedAlphabet.{v}} {Ω : Type w}
    [Fintype Ω] [DecidableEq Ω] (label : Δ.Sym → Option Ω) {k m : ℕ}
    (pRank : Option Q → ℕ) :
    DtExpr Q Δ k → MttExpr (Option Q) pRank (stringRankedAlphabet Ω) k m →
    MttExpr (Option Q) pRank (stringRankedAlphabet Ω) k m :=
  DtExpr.rec
    (fun q i acc => .call (some q) i (fun _ => acc))
    (fun d _ ih acc =>
      if Δ.rank d = 0 then
        match label d with
        | some c => .node (some c) (fun _ => acc)
        | none => acc
      else
        (List.finRange (Δ.rank d)).foldr (fun c cur => ih c cur) acc)

private theorem dtExprToMonadic_eval {Q : Type} {Δ : RankedAlphabet.{v}} {Ω : Type w}
    [Fintype Ω] [DecidableEq Ω] (label : Δ.Sym → Option Ω) {k m : ℕ}
    (pRank : Option Q → ℕ) (hp : ∀ q, pRank (some q) = 1)
    (subT : Q → Fin k → RankedTree Δ)
    (subM : Fin k → (q : Option Q) → (Fin (pRank q) → RankedTree (stringRankedAlphabet Ω)) →
      RankedTree (stringRankedAlphabet Ω))
    (hsub : ∀ q i (env' : Fin (pRank (some q)) → RankedTree (stringRankedAlphabet Ω)),
      treeToString (subM i (some q) env') =
        treeYield label (subT q i) ++ treeToString (env' ⟨0, by rw [hp]; omega⟩))
    (env : Fin m → RankedTree (stringRankedAlphabet Ω))
    (e : DtExpr Q Δ k) (acc : MttExpr (Option Q) pRank (stringRankedAlphabet Ω) k m) :
    treeToString ((dtExprToMonadic label pRank e acc).eval subM env) =
      treeYield label (e.eval subT) ++ treeToString (acc.eval subM env) := by
  induction e generalizing acc with
  | call q i =>
    change treeToString (subM i (some q) (fun _ => acc.eval subM env)) = _
    rw [hsub]; rfl
  | node d args ih =>
    rw [DtExpr.eval_node, treeYield_node]
    change treeToString (MttExpr.eval subM env (if Δ.rank d = 0 then _ else _)) = _
    split_ifs with h0
    · cases hlab : label d with
      | none => simp
      | some c =>
        change c :: treeToString (acc.eval subM env) = [c] ++ treeToString (acc.eval subM env)
        simp
    · suffices ∀ (l : List (Fin (Δ.rank d)))
          (a : MttExpr (Option Q) pRank (stringRankedAlphabet Ω) k m),
          treeToString ((l.foldr (fun c cur => dtExprToMonadic label pRank (args c) cur) a).eval
            subM env) =
          (l.flatMap fun c => treeYield label ((args c).eval subT)) ++
            treeToString (a.eval subM env) from this (List.finRange (Δ.rank d)) acc
      intro l
      induction l with
      | nil => intro a; simp
      | cons c cs ihcs =>
        intro a
        simp only [List.foldr_cons, List.flatMap_cons, List.append_assoc]
        rw [ih c, ihcs a]

/-- Converts `treeYield label ∘ T.run` (for any `TDTT_R T`) into a single plain `MTT` outputting
unary string trees. -/
noncomputable def yieldTDTTRToMTT {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {Ω : Type w}
    [Fintype Ω] [DecidableEq Ω] (label : Δ.Sym → Option Ω) (T : TDTT_R Γ Δ) :
    MTT Γ (stringRankedAlphabet Ω) :=
  let pRank : Option T.Q → ℕ := Option.elim' 0 (fun _ => 1)
  let M_R : MTT_R Γ (stringRankedAlphabet Ω) :=
    { Q := Option T.Q
      paramRank := pRank
      q₀ := none
      hinit := by rfl
      lookahead := T.lookahead
      rule := fun q s lk =>
        match q with
        | none => dtExprToMonadic label pRank (T.rule T.q₀ s lk) (.node none Fin.elim0)
        | some q' =>
          dtExprToMonadic label pRank (T.rule q' s lk) (.param ⟨0, Nat.zero_lt_one⟩) }
  M_R.toMTT

theorem yieldTDTTRToMTT_run {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}} {Ω : Type w}
    [Fintype Ω] [DecidableEq Ω] (label : Δ.Sym → Option Ω) (T : TDTT_R Γ Δ)
    (t : RankedTree Γ) :
    treeToString ((yieldTDTTRToMTT label T).run t) = treeYield label (T.run t) := by
  let pRank : Option T.Q → ℕ := Option.elim' 0 (fun _ => 1)
  let M_R : MTT_R Γ (stringRankedAlphabet Ω) :=
    { Q := Option T.Q
      paramRank := pRank
      q₀ := none
      hinit := by rfl
      lookahead := T.lookahead
      rule := fun q s lk =>
        match q with
        | none => dtExprToMonadic label pRank (T.rule T.q₀ s lk) (.node none Fin.elim0)
        | some q' =>
          dtExprToMonadic label pRank (T.rule q' s lk) (.param ⟨0, Nat.zero_lt_one⟩) }
  have hsome : ∀ (u : RankedTree Γ) (q : T.Q) (env : Fin 1 → RankedTree (stringRankedAlphabet Ω)),
      treeToString (M_R.eval u (some q) env) =
        treeYield label (T.eval u q) ++ treeToString (env 0) := by
    intro u
    induction u with
    | node s ch ih =>
      intro q env
      rw [TDTT_R.eval_node]
      change treeToString ((dtExprToMonadic label pRank
        (T.rule q s (fun i => T.lookahead.run (ch i)))
        (.param ⟨0, Nat.zero_lt_one⟩)).eval (fun i => M_R.eval (ch i)) env) = _
      exact dtExprToMonadic_eval label pRank (fun _ => rfl)
        (fun q' i => T.eval (ch i) q') (fun i => M_R.eval (ch i))
        (fun q' i env' => ih i q' env') env (T.rule q s (fun i => T.lookahead.run (ch i)))
        (.param ⟨0, Nat.zero_lt_one⟩)
  rw [yieldTDTTRToMTT, MTT_R.toMTT_run]
  cases t with
  | node s ch =>
    change treeToString ((dtExprToMonadic label pRank
      (T.rule T.q₀ s (fun i => T.lookahead.run (ch i)))
      (.node none Fin.elim0)).eval (fun i => M_R.eval (ch i)) (fun j => Fin.elim0 j)) =
      treeYield label ((T.rule T.q₀ s (fun i => T.lookahead.run (ch i))).eval
        (fun q' i => T.eval (ch i) q'))
    have h := dtExprToMonadic_eval label pRank (fun _ => rfl)
      (fun q' i => T.eval (ch i) q') (fun i => M_R.eval (ch i))
      (fun q' i env' => hsome (ch i) q' env') (fun j => Fin.elim0 j)
      (T.rule T.q₀ s (fun i => T.lookahead.run (ch i))) (.node none Fin.elim0)
    exact h.trans (List.append_nil _)

private noncomputable def monadicEndExpr {Q : Type} {paramRank : Q → ℕ} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    (lk : Fin k → (q : Q) → Option (Fin (paramRank q))) :
    MttExpr Q paramRank (stringRankedAlphabet Ω) k m → Option (Fin m) :=
  MttExpr.rec
    (fun j => some j)
    (fun q' i _ ih => Option.elim' none ih (lk i q'))
    (fun d _ ih => match d with | none => none | some _ => ih ⟨0, Nat.zero_lt_one⟩)

/-- Bottom-up automaton tracking, for a monadic-output `MTT`, which single context parameter (if
any) reaches the bottom leaf of `M.eval t q env`. -/
private noncomputable def monadicEndBTA {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (M : MTT Γ (stringRankedAlphabet Ω)) : BTA Γ where
  Q := (q : M.Q) → Option (Fin (M.paramRank q))
  step s ch q := monadicEndExpr ch (M.rule q s)

/-- Extracts the prefix `DtExpr` (over `binYieldAlphabet Ω`) from a monadic `MttExpr` using the
child parameter-reachability look-ahead `lk`. -/
private noncomputable def monadicExprToDt {Q : Type} {paramRank : Q → ℕ} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    (lk : Fin k → (q : Q) → Option (Fin (paramRank q))) :
    MttExpr Q paramRank (stringRankedAlphabet Ω) k m → DtExpr Q (binYieldAlphabet Ω) k :=
  MttExpr.rec
    (fun _ => .node (some none) Fin.elim0)
    (fun q' i _ ih =>
      Option.elim' (.call q' i)
        (fun j' => .node none (fun a => if a.1 = 0 then .call q' i else ih j'))
        (lk i q'))
    (fun d _ ih =>
      match d with
      | none => .node (some none) Fin.elim0
      | some c =>
        .node none (fun a =>
          if a.1 = 0 then .node (some (some c)) Fin.elim0
          else ih ⟨0, Nat.zero_lt_one⟩))

/-- Converts a monadic-output `MTT` into a `TDTT_R` over `binYieldAlphabet Ω` whose yield
equals `treeToString ∘ M.run`. -/
private noncomputable def monadicMTTToTDTTR {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (M : MTT Γ (stringRankedAlphabet Ω)) :
    TDTT_R Γ (binYieldAlphabet Ω) where
  Q := M.Q
  q₀ := M.q₀
  lookahead := monadicEndBTA M
  rule q s lk := monadicExprToDt lk (M.rule q s)

private theorem monadicMTTToTDTTR_yield {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (M : MTT Γ (stringRankedAlphabet Ω)) (t : RankedTree Γ) :
    treeYield binYieldLabel ((monadicMTTToTDTTR M).run t) = treeToString (M.run t) := by
  let B := monadicEndBTA M
  let T := monadicMTTToTDTTR M
  have hmain : ∀ (u : RankedTree Γ) (q : M.Q) (env : Fin (M.paramRank q) →
      RankedTree (stringRankedAlphabet Ω)),
      treeToString (M.eval u q env) =
        match B.run u q with
        | none => treeYield binYieldLabel (T.eval u q)
        | some j => treeYield binYieldLabel (T.eval u q) ++ treeToString (env j) := by
    intro u
    induction u with
    | node s ch ih =>
      intro q env
      rw [MTT.eval_node]
      let lk : Fin (Γ.rank s) → B.Q := fun i => B.run (ch i)
      suffices ∀ e : MttExpr M.Q M.paramRank (stringRankedAlphabet Ω) (Γ.rank s) (M.paramRank q),
          treeToString (e.eval (fun i => M.eval (ch i)) env) =
            match monadicEndExpr lk e with
            | none => treeYield binYieldLabel
                ((monadicExprToDt lk e).eval (fun q' i => T.eval (ch i) q'))
            | some j =>
              treeYield binYieldLabel
                ((monadicExprToDt lk e).eval (fun q' i => T.eval (ch i) q')) ++
                treeToString (env j) from this (M.rule q s)
      intro e
      induction e with
      | param j =>
        change treeToString (env j) =
          treeYield binYieldLabel (.node (some none) Fin.elim0) ++ treeToString (env j)
        rw [treeYield_binYield_eps, List.nil_append]
      | call q' i args iha =>
        rw [MttExpr.eval_call, ih i q']
        have hend : monadicEndExpr lk (.call q' i args) =
            Option.elim' none (fun j' => monadicEndExpr lk (args j')) (lk i q') := rfl
        have hdt : monadicExprToDt lk (.call q' i args) =
            Option.elim' (.call q' i)
              (fun j' => .node none (fun a =>
                if a.1 = 0 then .call q' i else monadicExprToDt lk (args j')))
              (lk i q') := rfl
        rw [hend, hdt]
        cases hlk : B.run (ch i) q' with
        | none =>
          have hlk' : lk i q' = none := hlk
          rw [hlk']; rfl
        | some j' =>
          have hlk' : lk i q' = some j' := hlk
          rw [hlk']
          dsimp only [Option.elim']
          have hbin : treeYield binYieldLabel ((DtExpr.node none fun a =>
              if a.1 = 0 then DtExpr.call q' i else monadicExprToDt lk (args j')).eval
              (fun q'' i' => T.eval (ch i') q'')) =
              treeYield binYieldLabel (T.eval (ch i) q') ++
                treeYield binYieldLabel
                  ((monadicExprToDt lk (args j')).eval (fun q'' i' => T.eval (ch i') q'')) := by
            change treeYield binYieldLabel (.node none (fun a : Fin 2 =>
              if a.1 = 0 then T.eval (ch i) q'
              else (monadicExprToDt lk (args j')).eval (fun q'' i' => T.eval (ch i') q''))) = _
            rw [treeYield_binYield_bin]; simp
          rw [iha j']
          cases monadicEndExpr lk (args j') with
          | none => exact hbin.symm
          | some j => exact (List.append_assoc _ _ _).symm.trans (congrArg (· ++ _) hbin.symm)
      | node d args iha =>
        rw [MttExpr.eval_node]
        cases d with
        | none => rfl
        | some c =>
          let i0 : Fin ((stringRankedAlphabet Ω).rank (some c)) := ⟨0, Nat.zero_lt_one⟩
          have hstep : treeToString (.node (some c)
              (fun i => (args i).eval (fun j => M.eval (ch j)) env)) =
              c :: treeToString ((args i0).eval (fun j => M.eval (ch j)) env) := rfl
          rw [hstep, iha i0]
          have hbin : treeYield binYieldLabel ((monadicExprToDt lk (.node (some c) args)).eval
              (fun q' i => T.eval (ch i) q')) =
              c :: treeYield binYieldLabel
                ((monadicExprToDt lk (args i0)).eval (fun q' i => T.eval (ch i) q')) := by
            change treeYield binYieldLabel (.node none (fun a : Fin 2 =>
              if a.1 = 0 then .node (some (some c)) Fin.elim0
              else (monadicExprToDt lk (args i0)).eval (fun q' i => T.eval (ch i) q'))) = _
            rw [treeYield_binYield_bin]; simp [treeYield_binYield_leaf]
          have hend : monadicEndExpr lk (.node (some c) args) = monadicEndExpr lk (args i0) := rfl
          rw [hend]
          cases monadicEndExpr lk (args i0) with
          | none => exact hbin.symm
          | some j => exact List.cons_append.symm.trans (congrArg (· ++ _) hbin.symm)
  have h0 := hmain t M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))
  cases hb : B.run t M.q₀ with
  | none => rw [hb] at h0; exact h0.symm
  | some j => exact Fin.elim0 (M.hinit ▸ j)

/-! ## `k`-fold compositions `MTT^k`, `SO(MTT^k)`, and Claim `clm:clarification-mtt` -/

/-- Predicate expressing that `f` is computed by a single macro tree transducer (`MTT^1`). -/
noncomputable def IsMTT {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (f : RankedTree Γ → RankedTree Δ) : Prop :=
  ∃ M : MTT Γ Δ, M.run = f

private noncomputable def IsMTTPow0 : ℕ → ∀ {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{0}},
    (RankedTree Γ → RankedTree Δ) → Prop
  | 0, _, _, _ => False
  | 1, _, _, f => IsMTT f
  | k + 2, Γ, Δ, f =>
    ∃ (Ξ : RankedAlphabet.{0}) (g : RankedTree Γ → RankedTree Ξ)
      (h : RankedTree Ξ → RankedTree Δ),
      IsMTTPow0 (k + 1) g ∧ IsMTT h ∧ f = h ∘ g

/-- Predicate expressing that `f` is computed by a `k`-fold composition of macro tree transducers
(`k ≥ 1`), matching `MTT^k` of Section 5.1 (`main.tex:970`). -/
noncomputable def IsMTTPow : ℕ → ∀ {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}},
    (RankedTree Γ → RankedTree Δ) → Prop
  | 0, _, _, _ => False
  | 1, _, _, f => IsMTT f
  | k + 2, Γ, Δ, f =>
    ∃ (Ξ : RankedAlphabet.{0}) (g : RankedTree Γ → RankedTree Ξ)
      (h : RankedTree Ξ → RankedTree Δ),
      IsMTTPow0 (k + 1) g ∧ IsMTT h ∧ f = h ∘ g

private theorem isMTTPow_iff_isMTTPow0 {m : ℕ} {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{0}}
    (f : RankedTree Γ → RankedTree Δ) :
    IsMTTPow (m + 1) f ↔ IsMTTPow0 (m + 1) f := by
  cases m <;> rfl

private noncomputable def comapMttExpr {Q : Type} {paramRank : Q → ℕ} {Δ : RankedAlphabet.{w}}
    {k₁ k₂ m : ℕ} (hk : k₁ = k₂) :
    MttExpr Q paramRank Δ k₁ m → MttExpr Q paramRank Δ k₂ m :=
  MttExpr.rec (fun j => .param j) (fun q' i _ ih => .call q' (Fin.cast hk i) ih)
    (fun d _ ih => .node d ih)

/-- Relabels the input alphabet of an `MTT` along any rank-preserving map `f : Γ.Sym → Ξ.Sym`. -/
noncomputable def MTT.comapInput {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    {Δ : RankedAlphabet.{w}} (M : MTT Ξ Δ) (f : Γ.Sym → Ξ.Sym)
    (hf : ∀ s, Ξ.rank (f s) = Γ.rank s) : MTT Γ Δ where
  Q := M.Q
  paramRank := M.paramRank
  q₀ := M.q₀
  hinit := M.hinit
  rule q s := comapMttExpr (hf s) (M.rule q (f s))

theorem MTT.comapInput_run {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    {Δ : RankedAlphabet.{w}} (M : MTT Ξ Δ) (f : Γ.Sym → Ξ.Sym)
    (hf : ∀ s, Ξ.rank (f s) = Γ.rank s) (t : RankedTree Γ) :
    (M.comapInput f hf).run t = M.run (RankedTree.relabel f hf t) := by
  have hmain : ∀ (u : RankedTree Γ) (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ),
      (M.comapInput f hf).eval u q env = M.eval (RankedTree.relabel f hf u) q env := by
    intro u
    induction u with
    | node s ch ih =>
      intro q env
      change (comapMttExpr (hf s) (M.rule q (f s))).eval
        (fun i => (M.comapInput f hf).eval (ch i)) env =
        M.eval (.node (f s) (fun i => RankedTree.relabel f hf (ch (Fin.cast (hf s) i)))) q env
      rw [MTT.eval_node]
      suffices ∀ e : MttExpr M.Q M.paramRank Δ (Ξ.rank (f s)) (M.paramRank q),
          (comapMttExpr (hf s) e).eval (fun i => (M.comapInput f hf).eval (ch i)) env =
          e.eval (fun i => M.eval (RankedTree.relabel f hf (ch (Fin.cast (hf s) i)))) env from
        this (M.rule q (f s))
      intro e
      induction e with
      | param j => rfl
      | call q' i args iha =>
        change (M.comapInput f hf).eval (ch (Fin.cast (hf s) i)) q'
          (fun j => (comapMttExpr (hf s) (args j)).eval _ env) =
          M.eval (RankedTree.relabel f hf (ch (Fin.cast (hf s) i))) q'
            (fun j => (args j).eval _ env)
        have hargs : (fun j => (comapMttExpr (hf s) (args j)).eval
            (fun i => (M.comapInput f hf).eval (ch i)) env) =
            (fun j => (args j).eval
              (fun i => M.eval (RankedTree.relabel f hf (ch (Fin.cast (hf s) i)))) env) := by
          funext j; exact iha j
        exact (congrArg ((M.comapInput f hf).eval (ch (Fin.cast (hf s) i)) q') hargs).trans
          (ih (Fin.cast (hf s) i) q' _)
      | node d args iha =>
        change RankedTree.node d _ = RankedTree.node d _
        congr 1; funext c; exact iha c
  exact hmain t M.q₀ _

private theorem relabel_comp_id {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    (f : Γ.Sym → Ξ.Sym) (g : Ξ.Sym → Γ.Sym)
    (hf : ∀ s, Ξ.rank (f s) = Γ.rank s) (hg : ∀ s, Γ.rank (g s) = Ξ.rank s)
    (hfg : ∀ s, g (f s) = s) (t : RankedTree Γ) :
    RankedTree.relabel g hg (RankedTree.relabel f hf t) = t := by
  have hcomp : ∀ (u : RankedTree Γ),
      RankedTree.relabel g hg (RankedTree.relabel f hf u) =
        RankedTree.relabel (g ∘ f) (fun s => (hg (f s)).trans (hf s)) u := by
    intro u
    induction u with
    | node s ch ih =>
      change RankedTree.node (g (f s)) _ = RankedTree.node (g (f s)) _
      congr 1; funext i; exact ih _
  rw [hcomp]
  have hid : ∀ (h : Γ.Sym → Γ.Sym) (hh : ∀ s, Γ.rank (h s) = Γ.rank s),
      h = id → ∀ u : RankedTree Γ, RankedTree.relabel h hh u = u := by
    intro h hh h_eq u
    subst h_eq
    induction u with
    | node s ch ih =>
      change RankedTree.node s (fun i => RankedTree.relabel id hh (ch i)) = RankedTree.node s ch
      congr 1; funext i; exact ih i
  exact hid (g ∘ f) _ (funext hfg) t

theorem RankedTree.relabel_comp_inv {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    RankedTree.relabel (Γ := shrinkAlphabet Γ) (Δ := Γ) (Fintype.equivFin Γ.Sym).symm
      (fun _ => rfl)
      (RankedTree.relabel (Fintype.equivFin Γ.Sym) (fun s => by simp [shrinkAlphabet]) t) = t :=
  relabel_comp_id _ _ _ _ (fun s => Equiv.symm_apply_apply _ s) t

/-- Post-composing an `MTT^k` function with a `TDTT_R` stays inside `MTT^k` (`k ≥ 1`). -/
theorem isMTTPow_comp_tdttR {k : ℕ} {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : RankedAlphabet.{w}} {f : RankedTree Γ → RankedTree Δ} (hf : IsMTTPow (k + 1) f)
    (T : TDTT_R Δ Ω) :
    IsMTTPow (k + 1) (T.run ∘ f) := by
  cases k with
  | zero =>
    rcases hf with ⟨M, rfl⟩
    exact ⟨compTDTTR_MTT T M, compTDTTR_MTT_run T M⟩
  | succ k =>
    rcases hf with ⟨Ξ, g, h, hg, ⟨M, rfl⟩, rfl⟩
    exact ⟨Ξ, g, T.run ∘ M.run, hg, ⟨compTDTTR_MTT T M, compTDTTR_MTT_run T M⟩, rfl⟩

private theorem isMTTPow_comp_single {j : ℕ} {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    {Δ : RankedAlphabet.{w}} {g : RankedTree Γ → RankedTree Ξ} {h : RankedTree Ξ → RankedTree Δ}
    (hg : IsMTTPow (j + 1) g) (hh : IsMTT h) :
    IsMTTPow (j + 2) (h ∘ g) := by
  rcases hh with ⟨M, rfl⟩
  let e := Fintype.equivFin Ξ.Sym
  let toS : RankedTree Ξ → RankedTree (shrinkAlphabet Ξ) :=
    RankedTree.relabel e (fun s => by simp [shrinkAlphabet, e])
  let Tto : TDTT_R Ξ (shrinkAlphabet Ξ) :=
    { Q := Unit, q₀ := (), lookahead := BTA.trivial Ξ
      rule := fun _ s _ =>
        .node (e s) (fun i => .call () (Fin.cast (by simp [shrinkAlphabet, e]) i)) }
  have hTto : Tto.run = toS := by
    funext t
    induction t with
    | node s ch ih =>
      change RankedTree.node (Γ := shrinkAlphabet Ξ) (e s) (fun i => Tto.run (ch _)) =
        RankedTree.node (Γ := shrinkAlphabet Ξ) (e s) _
      congr 1; funext i; exact ih _
  have hg' : IsMTTPow0 (j + 1) (toS ∘ g) := by
    rw [← isMTTPow_iff_isMTTPow0, ← hTto]; exact isMTTPow_comp_tdttR hg Tto
  let M' : MTT (shrinkAlphabet Ξ) Δ := M.comapInput e.symm (fun _ => rfl)
  refine ⟨shrinkAlphabet Ξ, toS ∘ g, M'.run, hg', ⟨M', rfl⟩, ?_⟩
  funext t
  exact (congrArg M.run (RankedTree.relabel_comp_inv (g t)).symm).trans
    (MTT.comapInput_run M e.symm (fun _ => rfl) (toS (g t))).symm

private theorem isMTTPow_comp0 {j k : ℕ} {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    {Δ : RankedAlphabet.{0}} {g : RankedTree Γ → RankedTree Ξ} {h : RankedTree Ξ → RankedTree Δ}
    (hg : IsMTTPow (j + 1) g) (hh : IsMTTPow0 (k + 1) h) :
    IsMTTPow0 (j + k + 2) (h ∘ g) := by
  induction k generalizing Δ with
  | zero => exact (isMTTPow_iff_isMTTPow0 (h ∘ g)).1 (isMTTPow_comp_single hg hh)
  | succ k ih =>
    rcases hh with ⟨Ξ', h₁, h₂, hh₁, hh₂, rfl⟩
    have hcomp := ih hh₁
    have heq : j + (k + 1) + 2 = (j + k + 2) + 1 := by omega
    rw [heq]
    exact ⟨Ξ', h₁ ∘ g, h₂, hcomp, hh₂, rfl⟩

/-- Composing an `MTT^j` function followed by an `MTT^k` function (through any intermediate ranked
alphabet `Ξ` in any universe) lies in `MTT^{j + k}`. -/
theorem isMTTPow_comp {j k : ℕ} {Γ : RankedAlphabet.{u}} {Ξ : RankedAlphabet.{v}}
    {Δ : RankedAlphabet.{w}} {g : RankedTree Γ → RankedTree Ξ} {h : RankedTree Ξ → RankedTree Δ}
    (hg : IsMTTPow (j + 1) g) (hh : IsMTTPow (k + 1) h) :
    IsMTTPow (j + k + 2) (h ∘ g) := by
  cases k with
  | zero => exact isMTTPow_comp_single hg hh
  | succ k =>
    rcases hh with ⟨Ξ', h₁, h₂, hh₁, hh₂, rfl⟩
    have heq : j + (k + 1) + 2 = (j + k + 2) + 1 := by omega
    rw [heq]
    exact ⟨Ξ', h₁ ∘ g, h₂, isMTTPow_comp0 hg hh₁, hh₂, rfl⟩

/-- String-output tree-to-string functions `SO(MTT^k)`: functions `RankedTree Γ → List Ω` whose
composition with `stringToTree` lies in `MTT^k` (`main.tex:986`). -/
noncomputable def IsSOMTTPow (k : ℕ) {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (φ : RankedTree Γ → List Ω) : Prop :=
  IsMTTPow k (stringToTree ∘ φ)

/-- Output languages of `SO(MTT^k)`: the set of string languages `Image(φ)` for `φ ∈ SO(MTT^k)`
(over any input ranked alphabet `Γ` in `Type 0`; `main.tex:1004`). -/
noncomputable def ImageSOMTTPow (k : ℕ) (Ω : Type v) [Fintype Ω] [DecidableEq Ω] :
    Set (Set (List Ω)) :=
  { L | ∃ (Γ : RankedAlphabet.{0}) (φ : RankedTree Γ → List Ω),
    IsSOMTTPow k φ ∧ Set.range φ = L }

/-- `ImageSOMTTPow k` is invariant under arbitrary input ranked-alphabet universes: any
`φ : RankedTree Γ → List Ω` in `SO(MTT^k)` (with `Γ` in any universe) has its range in
`ImageSOMTTPow k Ω`. -/
theorem range_mem_imageSOMTTPow {k : ℕ} {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] {φ : RankedTree Γ → List Ω} (hφ : IsSOMTTPow (k + 1) φ) :
    Set.range φ ∈ ImageSOMTTPow (k + 1) Ω := by
  let e := Fintype.equivFin Γ.Sym
  let fromS : RankedTree (shrinkAlphabet Γ) → RankedTree Γ :=
    RankedTree.relabel e.symm (fun _ => rfl)
  let toS : RankedTree Γ → RankedTree (shrinkAlphabet Γ) :=
    RankedTree.relabel e (fun s => by simp [shrinkAlphabet, e])
  have hcomp0 : ∀ (n : ℕ) {Δ : RankedAlphabet.{0}} (f : RankedTree Γ → RankedTree Δ),
      IsMTTPow0 (n + 1) f → IsMTTPow0 (n + 1) (f ∘ fromS) := by
    intro n
    induction n with
    | zero =>
      rintro Δ f ⟨M, rfl⟩
      refine ⟨M.comapInput e.symm (fun _ => rfl), ?_⟩
      funext t; exact MTT.comapInput_run M e.symm (fun _ => rfl) t
    | succ n ihn =>
      rintro Δ f ⟨Ξ, g, h, hg, hh, rfl⟩
      exact ⟨Ξ, g ∘ fromS, h, ihn g hg, hh, rfl⟩
  have hcomp : ∀ {Δ : RankedAlphabet.{v}} (f : RankedTree Γ → RankedTree Δ),
      IsMTTPow (k + 1) f → IsMTTPow (k + 1) (f ∘ fromS) := by
    intro Δ f hf
    cases k with
    | zero =>
      rcases hf with ⟨M, rfl⟩
      refine ⟨M.comapInput e.symm (fun _ => rfl), ?_⟩
      funext t; exact MTT.comapInput_run M e.symm (fun _ => rfl) t
    | succ k' =>
      rcases hf with ⟨Ξ, g, h, hg, hh, rfl⟩
      exact ⟨Ξ, g ∘ fromS, h, hcomp0 k' g hg, hh, rfl⟩
  refine ⟨shrinkAlphabet Γ, φ ∘ fromS, hcomp (stringToTree ∘ φ) hφ, ?_⟩
  ext w
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨fromS t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨toS t, ?_⟩
    simp only [fromS, toS, e, RankedTree.relabel_comp_inv]

private noncomputable def relabelDtExpr {Q : Type} {Δ₁ : RankedAlphabet.{u}}
    {Δ₂ : RankedAlphabet.{v}} {k : ℕ} (f : Δ₁.Sym → Δ₂.Sym)
    (hf : ∀ d, Δ₂.rank (f d) = Δ₁.rank d) : DtExpr Q Δ₁ k → DtExpr Q Δ₂ k :=
  DtExpr.rec (fun q' i => .call q' i) (fun d _ ih => .node (f d) (fun c => ih (Fin.cast (hf d) c)))

/-- Claim `clm:clarification-mtt` (`main.tex:988-991`), part 1:
`SO(MTT^1) = { yield ∘ f | f ∈ TDTT_R }`. -/
theorem isSOMTTPow_one_iff {Γ : RankedAlphabet.{u}} {Ω : Type v} [Fintype Ω] [DecidableEq Ω]
    (φ : RankedTree Γ → List Ω) :
    IsSOMTTPow 1 φ ↔
      ∃ (Δ : RankedAlphabet.{0}) (label : Δ.Sym → Option Ω) (T : TDTT_R Γ Δ),
        φ = treeYield label ∘ T.run := by
  constructor
  · rintro ⟨M, hM⟩
    let T0 := monadicMTTToTDTTR M
    let e := Fintype.equivFin (binYieldAlphabet Ω).Sym
    let Δ := shrinkAlphabet (binYieldAlphabet Ω)
    have he : ∀ d : (binYieldAlphabet Ω).Sym, Δ.rank (e d) = (binYieldAlphabet Ω).rank d :=
      fun d => by simp [Δ, shrinkAlphabet, e]
    let Tto : TDTT_R Γ Δ :=
      { Q := T0.Q, q₀ := T0.q₀, lookahead := T0.lookahead
        rule := fun q s lk => relabelDtExpr e he (T0.rule q s lk) }
    have hTto : ∀ u q, Tto.eval u q = RankedTree.relabel e he (T0.eval u q) := by
      intro u
      induction u with
      | node s ch ih =>
        intro q
        rw [TDTT_R.eval_node, TDTT_R.eval_node]
        suffices ∀ d : DtExpr T0.Q (binYieldAlphabet Ω) (Γ.rank s),
            (relabelDtExpr e he d).eval (fun q' i => Tto.eval (ch i) q') =
            RankedTree.relabel e he (d.eval (fun q' i => T0.eval (ch i) q')) from
          this (T0.rule q s (fun i => T0.lookahead.run (ch i)))
        intro d
        induction d with
        | call q' i => exact ih i q'
        | node a args iha =>
          change RankedTree.node (Γ := Δ) (e a) _ = RankedTree.node (Γ := Δ) (e a) _
          congr 1; funext c; exact iha (Fin.cast (he a) c)
    have hyield : ∀ t : RankedTree (binYieldAlphabet Ω),
        treeYield (fun i : Δ.Sym => binYieldLabel (e.symm i))
          (RankedTree.relabel (Δ := Δ) e he t) =
        treeYield binYieldLabel t := by
      intro t
      induction t with
      | node d ch ih =>
        rw [treeYield_node]
        change (if Δ.rank (e d) = 0 then
          match binYieldLabel (e.symm (e d)) with | some c => [c] | none => []
        else (List.finRange (Δ.rank (e d))).flatMap fun c =>
          treeYield (fun i : Δ.Sym => binYieldLabel (e.symm i))
            (RankedTree.relabel (Δ := Δ) e he (ch (Fin.cast (he d) c)))) = _
        have hr := he d
        have hcast_fm : ∀ {n m : ℕ} (h : n = m) (f : Fin m → List Ω),
            (List.finRange n).flatMap (fun c => f (Fin.cast h c)) =
              (List.finRange m).flatMap f := by
          intro n m h f; subst h; rfl
        have hstep_fm := hcast_fm hr (fun c =>
          treeYield (fun i : Δ.Sym => binYieldLabel (e.symm i))
            (RankedTree.relabel (Δ := Δ) e he (ch c)))
        rw [hstep_fm]
        simp only [hr, Equiv.symm_apply_apply]
        split_ifs with h0
        · rfl
        · exact List.flatMap_congr fun i _ => ih i
    refine ⟨Δ, fun i => binYieldLabel (e.symm i), Tto, ?_⟩
    funext t
    simp only [Function.comp_apply, TDTT_R.run, hTto, hyield]
    have hrun : T0.eval t Tto.q₀ = (monadicMTTToTDTTR M).run t := rfl
    rw [hrun, monadicMTTToTDTTR_yield M t]
    have ht : M.run t = stringToTree (φ t) := congrFun hM t
    rw [ht, treeToString_stringToTree]
  · rintro ⟨Δ, label, T, rfl⟩
    refine ⟨yieldTDTTRToMTT label T, ?_⟩
    funext t
    apply (stringTreeEquiv Ω).symm.injective
    exact (yieldTDTTRToMTT_run label T t).trans (treeToString_stringToTree _).symm

/-- Claim `clm:clarification-mtt` (`main.tex:988-991`), part 2:
for every `k : ℕ`, `SO(MTT^{k+2}) = { yield ∘ f | f ∈ MTT^{k+1} }`. -/
theorem isSOMTTPow_succ_succ_iff (k : ℕ) {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (φ : RankedTree Γ → List Ω) :
    IsSOMTTPow (k + 2) φ ↔
      ∃ (Δ : RankedAlphabet.{0}) (label : Δ.Sym → Option Ω)
        (f : RankedTree Γ → RankedTree Δ),
        IsMTTPow (k + 1) f ∧ φ = treeYield label ∘ f := by
  constructor
  · rintro ⟨Ξ, g, h, hg, hh, hfg⟩
    have hso : IsSOMTTPow 1 (treeToString ∘ h) := by
      rcases hh with ⟨M, rfl⟩
      refine ⟨M, ?_⟩
      funext t; exact (stringToTree_treeToString (M.run t)).symm
    rcases (isSOMTTPow_one_iff (treeToString ∘ h)).1 hso with ⟨Δ, label, T, hT⟩
    refine ⟨Δ, label, T.run ∘ g, isMTTPow_comp_tdttR ((isMTTPow_iff_isMTTPow0 g).2 hg) T, ?_⟩
    funext t
    have h1 := congrArg treeToString (congrFun hfg t)
    dsimp only [Function.comp_apply] at h1
    rw [treeToString_stringToTree] at h1; rw [h1]; exact congrFun hT (g t)
  · rintro ⟨Δ, label, f, hf, rfl⟩
    have hy : IsSOMTTPow 1 (treeYield label ∘ (TDTT_R.id Δ).run) :=
      (isSOMTTPow_one_iff _).2 ⟨Δ, label, TDTT_R.id Δ, rfl⟩
    rcases hy with ⟨M, hM⟩
    refine ⟨Δ, f, M.run, (isMTTPow_iff_isMTTPow0 f).1 hf, ⟨M, rfl⟩, ?_⟩
    funext t
    simpa [TDTT_R.id_run] using (congrFun hM (f t)).symm

theorem isMTT_iff {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (f : RankedTree Γ → RankedTree Δ) : IsMTT f ↔ ∃ M : MTT Γ Δ, M.run = f := by rfl

theorem isMTTPow_one_iff {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (f : RankedTree Γ → RankedTree Δ) : IsMTTPow 1 f ↔ IsMTT f := by rfl

theorem isMTTPow_succ_succ_iff {k : ℕ} {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (f : RankedTree Γ → RankedTree Δ) :
    IsMTTPow (k + 2) f ↔ ∃ (Ξ : RankedAlphabet.{0}) (g : RankedTree Γ → RankedTree Ξ)
      (h : RankedTree Ξ → RankedTree Δ), IsMTTPow (k + 1) g ∧ IsMTT h ∧ f = h ∘ g := by
  cases k <;> rfl

theorem isSOMTTPow_iff {k : ℕ} {Γ : RankedAlphabet.{u}} {Ω : Type v}
    [Fintype Ω] [DecidableEq Ω] (φ : RankedTree Γ → List Ω) :
    IsSOMTTPow k φ ↔ IsMTTPow k (stringToTree ∘ φ) := by rfl

theorem mem_imageSOMTTPow_iff {k : ℕ} {Ω : Type v} [Fintype Ω] [DecidableEq Ω]
    (L : Set (List Ω)) :
    L ∈ ImageSOMTTPow k Ω ↔ ∃ (Γ : RankedAlphabet.{0}) (φ : RankedTree Γ → List Ω),
      IsSOMTTPow k φ ∧ Set.range φ = L := by rfl

end Papers.arxiv_2301_09234

end
