module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisansala P. Yatapanage, "Rely/Guarantee,
   Refinement and the ABA Problem: Part 1", arXiv:2311.15250, https://arxiv.org/abs/2311.15250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack
public import Papers.arxiv_2311_15250.RelyGuarantee
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# The Treiber Stack: Rely/Guarantee, Linearizability, and the ABA Problem

This module formalizes Section 2 (`main.tex:1342-1509`) of Nisansala P. Yatapanage,
*"Rely/Guarantee, Refinement and the ABA Problem: Part 1"* (`arXiv:2311.15250`).

## Main definitions

* Upstream canonical carriers from `CslibFrontier`: `TreiberStackOp`, `TreiberStackResp`,
  `treiberStackSeqStep`, `treiberStackSeqSpec`, `TreiberFreshNodeState`,
  `treiberFreshNodeSystem`.
* `Papers.arxiv_2311_15250.StackState₀`, `push₀Post`, `pop₀Post`: abstract atomic sequential
  stack specification `Σ₀`, `push₀`, `pop₀` (`main.tex:1392-1415`).
* `relyPush₁`, `postPush₁`, `guarPop₁Unflagged`: initial rely, possible-values postcondition, and
  unflagged guarantee attempts (`main.tex:1425-1448`).
* `StackState₁`, `guarPop₁`, `guarPush₁`, `pop₁Spec`, `push₁Spec`: flagged rely/guarantee
  specifications `pop₁` and `push₁` (`main.tex:1456-1480`).
* `ABATreiberHeap`, `treiberHeapList`: concrete heap traversal and recycled-node ABA model
  (`main.tex:1345`).

## Main results

* `treiberFreshNode_linearizable`, `treiberFreshNode_lockFree`,
  `treiberFreshNode_cas_fail_intervening_cas`: direct recall of `CslibFrontier` theorems for the
  fresh-node (garbage-collected) Treiber stack (`main.tex:1343-1384`).
* `fig2a_state_not_sequential_outcome`, `fig2a_history_not_linearizable`: non-linearizability of
  the invalid no-CAS execution of Fig. 2(a) (`main.tex:1375-1384`).
* `fig2b_trace_reachable_and_linearizable`: reachability and linearizability of the valid CAS
  retry execution of Fig. 2(b) (`main.tex:1381`).
* `aba_recycled_cas_violates_guarPop₁`: concrete ABA trace without garbage collection where `CAS`
  succeeds on a recycled node address and violates `guarPop₁` (`main.tex:1345`).
* `relyPush₁_not_transitive`, `relyPush₁_rejects_push₀`, `postPush₁_allows_extra_changes`,
  `guarPop₁Unflagged_not_transitive`, `guarPop₁Unflagged_allows_two_pops_with_env`: formal
  analysis of the initial rely/post/guarantee attempts (`main.tex:1425-1448`).
* `guarPop₁_refl`, `guarPop₁_trans`, `guarPush₁_refl`, `guarPush₁_trans`,
  `pop₁_atMostOne_removal`, `push₁_atMostOne_insertion`,
  `pop₁_endToEnd_not_refines_pop₀`, `push₁_endToEnd_not_refines_push₀`,
  `pop₁_linearizationStep_refines_pop₀`, `push₁_linearizationStep_refines_push₀`,
  `treiberFixedLP_isLinearizable`: full rely/guarantee, refinement-obstruction, and
  linearizability-bridge results for `pop₁` and `push₁` (`main.tex:1452-1482`).
-/

public section

namespace Papers.arxiv_2311_15250

open Cslib.Distributed.ConcurrentObjects

universe u v

/-! ### Upstream `CslibFrontier` Treiber stack carriers and theorems (`main.tex:1342-1385`) -/

/-- Operations on a concurrent LIFO stack (`push v`, `pop`), reusing `CslibFrontier`. -/
public abbrev TreiberStackOp := Cslib.Distributed.ConcurrentObjects.StackOp

/-- Responses of a concurrent LIFO stack (`pushAck`, `popRet`), reusing `CslibFrontier`. -/
public abbrev TreiberStackResp := Cslib.Distributed.ConcurrentObjects.StackResp

/-- Sequential LIFO stack step function on `List V`, reusing `CslibFrontier`. -/
public abbrev treiberStackSeqStep := @Cslib.Distributed.ConcurrentObjects.stackStep

/-- Sequential LIFO stack specification initialized to `[]`, reusing `CslibFrontier`. -/
public abbrev treiberStackSeqSpec := @Cslib.Distributed.ConcurrentObjects.stackSeqSpec

/-- Global configuration of the garbage-collected (fresh-node) Treiber stack from
`CslibFrontier` (`main.tex:1345-1369`). -/
public abbrev TreiberFreshNodeState := Cslib.Distributed.ConcurrentObjects.TreiberFreshNodeState

/-- Fine-grained `ProgressSystem` for the fresh-node Treiber stack from `CslibFrontier`. -/
public abbrev treiberFreshNodeSystem := @Cslib.Distributed.ConcurrentObjects.treiberFreshNodeSystem

/-- **Linearizability of the garbage-collected (fresh-node) Treiber stack (`main.tex:1345,
1384`)**: recalled directly from `CslibFrontier`. -/
theorem treiberFreshNode_linearizable {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} (hs : (treiberFreshNodeSystem P V).Reachable s) :
    IsLinearizable (fun _ : Unit => treiberStackSeqSpec V) s.history :=
  Cslib.Distributed.ConcurrentObjects.treiberFreshNode_isLinearizable hs

/-- **Lock-freedom (non-blocking progress) of the fresh-node Treiber stack (`main.tex:1343`)**:
recalled directly from `CslibFrontier`. -/
theorem treiberFreshNode_lockFree (P V : Type u) [DecidableEq P] [Finite P] :
    (treiberFreshNodeSystem P V).IsLockFree :=
  Cslib.Distributed.ConcurrentObjects.treiberFreshNode_isLockFree P V

/-- **`CAS` failure witnesses an intervening `CAS` (`main.tex:1371-1373`)**: recalled directly
from `CslibFrontier`. -/
theorem treiberFreshNode_cas_fail_intervening_cas {P V : Type u} [DecidableEq P]
    {states : ℕ → TreiberFreshNodeState P V} {labels : ℕ → StepLabel P} {k : ℕ} {p : P}
    {expected : Option ℕ}
    (htr : ∀ i < k, (treiberFreshNodeSystem P V).lts.Tr (states i) (labels i) (states (i + 1)))
    (hhead : (states 0).head = expected)
    (hfail : (states k).head ≠ expected)
    (hp_no_mod : ∀ i < k, (labels i).proc = p → (states (i + 1)).head = (states i).head) :
    ∃ (j : ℕ) (q : P) (resp : TreiberStackResp V),
      j < k ∧ q ≠ p ∧ labels j = .exec q false ∧
      (states (j + 1)).head ≠ (states j).head ∧
      (states (j + 1)).threads q = .returning resp :=
  Cslib.Distributed.ConcurrentObjects.treiberFreshNode_cas_fail_witnesses_intervening_cas
    htr hhead hfail hp_no_mod

/-! ### Abstract sequential stack `Σ₀`, `push₀`, `pop₀` (`main.tex:1392-1415`) -/

/-- Abstract VDM state `Σ₀` for the Treiber stack (`main.tex:1392-1394`). -/
@[ext]
structure StackState₀ (Val : Type u) where
  /-- Sequence of values stored on the stack (head is top). -/
  list : List Val
  deriving @[expose] DecidableEq

/-- Postcondition of atomic `push₀(v)` (`main.tex:1400-1405`): `list' = [v] ⌢ list`. -/
@[expose]
def push₀Post {Val : Type u} (v : Val) (s s' : StackState₀ Val) : Prop :=
  s'.list = v :: s.list

/-- Postcondition of atomic `pop₀() x : Val` (`main.tex:1409-1415`): `list' = tl list ∧ x = hd list`
(using `List.head? = some x` to guard the totalized empty-list case). -/
@[expose]
def pop₀Post {Val : Type u} (s s' : StackState₀ Val) (x : Val) : Prop :=
  s'.list = s.list.tail ∧ s.list.head? = some x

/-- `push₀Post` coincides with `CslibFrontier`'s `stackStep` on `.push v`. -/
theorem push₀Post_iff_stackStep {Val : Type u} (v : Val) (s s' : StackState₀ Val) :
    push₀Post v s s' ↔ (treiberStackSeqStep s.list (.push v)).1 = s'.list := by
  simp only [push₀Post, treiberStackSeqStep, stackStep, eq_comm]

/-- `pop₀Post` coincides with `CslibFrontier`'s `stackStep` on `.pop` returning `some x`. -/
theorem pop₀Post_iff_stackStep {Val : Type u} (s s' : StackState₀ Val) (x : Val) :
    pop₀Post s s' x ↔ treiberStackSeqStep s.list .pop = (s'.list, .popRet (some x)) := by
  cases hl : s.list with
  | nil =>
    simp only [pop₀Post, hl, List.head?_nil, reduceCtorEq, and_false, treiberStackSeqStep,
      stackStep, Prod.mk.injEq, StackResp.popRet.injEq]
  | cons a rest =>
    simp only [pop₀Post, hl, List.tail_cons, List.head?_cons, Option.some.injEq,
      treiberStackSeqStep, stackStep, Prod.mk.injEq, StackResp.popRet.injEq, eq_comm]

/-! ### Initial rely, possible-values post, and unflagged guarantee (`main.tex:1419-1448`) -/

/-- First attempt `rely-push₁` (`main.tex:1425`): environment leaves `list` unchanged or removes
its head. -/
@[expose]
def relyPush₁ {Val : Type u} (s s' : StackState₀ Val) : Prop :=
  s'.list = s.list ∨ s'.list = s.list.tail

/-- `rely-push₁` is not transitive (`main.tex:1427`): two consecutive pops leave a list shorter by
two elements. -/
theorem relyPush₁_not_transitive {Val : Type u} (a b c : Val) :
    ∃ s₀ s₁ s₂ : StackState₀ Val,
      relyPush₁ s₀ s₁ ∧ relyPush₁ s₁ s₂ ∧ ¬ relyPush₁ s₀ s₂ := by
  refine ⟨⟨[a, b, c]⟩, ⟨[b, c]⟩, ⟨[c]⟩, Or.inr rfl, Or.inr rfl, ?_⟩
  rintro (h | h) <;> cases h

/-- `rely-push₁` rejects every concurrent `push₀` step (`main.tex:1427`). -/
theorem relyPush₁_rejects_push₀ {Val : Type u} (v : Val) (s s' : StackState₀ Val)
    (hpush : push₀Post v s s') : ¬ relyPush₁ s s' := by
  rintro (heq | htl)
  · have hlen := congrArg List.length (hpush.symm.trans heq)
    simp only [List.length_cons] at hlen
    omega
  · have hlen := congrArg List.length (hpush.symm.trans htl)
    simp only [List.length_cons, List.length_tail] at hlen
    omega

/-- `rely-push₁` rejects two consecutive `pop₀` operations (`main.tex:1427`). -/
theorem relyPush₁_rejects_two_pops {Val : Type u} {s₀ s₁ s₂ : StackState₀ Val} {x y : Val}
    (hp₁ : pop₀Post s₀ s₁ x) (hp₂ : pop₀Post s₁ s₂ y) : ¬ relyPush₁ s₀ s₂ := by
  cases h0 : s₀.list with
  | nil => simp only [pop₀Post, h0, List.head?_nil, reduceCtorEq, and_false] at hp₁
  | cons a rest =>
    have hs1 : s₁.list = rest := by simpa only [pop₀Post, h0, List.tail_cons] using hp₁.1
    cases hrest : rest with
    | nil => simp only [pop₀Post, hs1, hrest, List.head?_nil, reduceCtorEq, and_false] at hp₂
    | cons b tail =>
      have hs2 : s₂.list = tail := by simpa only [pop₀Post, hs1, hrest, List.tail_cons] using hp₂.1
      rintro (heq | htl)
      · have hlen := congrArg List.length (hs2.symm.trans heq)
        simp only [h0, hrest, List.length_cons] at hlen
        omega
      · have hlen := congrArg List.length (hs2.symm.trans htl)
        simp only [h0, hrest, List.tail_cons, List.length_cons] at hlen
        omega

/-- Possible-values postcondition `post-push₁` (`main.tex:1431`): at some state during execution,
`list` has `v` as its head. -/
@[expose]
def postPush₁ {Val : Type u} (v : Val) (tr : RGTrace (StackState₀ Val)) : Prop :=
  ∃ s ∈ tr.possibleValues, s.list.head? = some v

/-- `post-push₁` is too weak (`main.tex:1433`): an operation that pushes `v` and then deletes the
entire stack still satisfies `postPush₁`. -/
theorem postPush₁_allows_extra_changes {Val : Type u} (v a : Val) :
    ∃ tr : RGTrace (StackState₀ Val),
      tr.init = ⟨[a]⟩ ∧
      tr.final = ⟨[]⟩ ∧
      tr.AllKind .prog ∧
      postPush₁ v tr := by
  let tr₁ : RGTrace (StackState₀ Val) := (RGTrace.single ⟨[a]⟩).snoc .prog ⟨[v, a]⟩
  let tr : RGTrace (StackState₀ Val) := tr₁.snoc .prog ⟨[]⟩
  refine ⟨tr, rfl, rfl,
    RGTrace.allKind_snoc (RGTrace.allKind_snoc (RGTrace.allKind_single .prog _) _) _,
    ⟨⟨[v, a]⟩, RGTrace.mem_possibleValues_snoc (RGTrace.snoc_mem_possibleValues _ _ _) _ _, rfl⟩⟩

/-- First attempt at the pop guarantee `guar-pop₁` (`main.tex:1445`): each step leaves `list`
unchanged or removes its head `x`. -/
@[expose]
def guarPop₁Unflagged {Val : Type u} (s s' : StackState₀ Val) (x : Val) : Prop :=
  s'.list = s.list ∨ (s'.list = s.list.tail ∧ s.list.head? = some x)

/-- Existential state-relation version of `guar-pop₁` (abstracting over the returned value `x`). -/
@[expose]
def guarPop₁UnflaggedRel {Val : Type u} (s s' : StackState₀ Val) : Prop :=
  ∃ x : Val, guarPop₁Unflagged s s' x

/-- Unflagged `guar-pop₁` rejects the Fig. 2(a) invalid step `[D, A, B, C] ↦ [B, C]`
(`main.tex:1441, 1445`). -/
theorem guarPop₁Unflagged_rejects_fig2a {Val : Type u} (A B C D x : Val) :
    ¬ guarPop₁Unflagged ⟨[D, A, B, C]⟩ ⟨[B, C]⟩ x := by
  rintro (heq | ⟨htl, _⟩)
  · have hlen := congrArg List.length heq
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  · have hlen := congrArg List.length htl
    simp only [List.tail_cons, List.length_cons, List.length_nil] at hlen
    omega

/-- **Formalization note (`main.tex:1448`)**: as a binary state relation, unflagged `guar-pop₁` is
not transitive (two consecutive single-pop steps compose to a two-element removal). -/
theorem guarPop₁Unflagged_not_transitive {Val : Type u} (a b c : Val) :
    ∃ s₀ s₁ s₂ : StackState₀ Val,
      guarPop₁UnflaggedRel s₀ s₁ ∧
      guarPop₁UnflaggedRel s₁ s₂ ∧
      ¬ guarPop₁UnflaggedRel s₀ s₂ := by
  refine ⟨⟨[a, b, c]⟩, ⟨[b, c]⟩, ⟨[c]⟩, ⟨a, Or.inr ⟨rfl, rfl⟩⟩, ⟨b, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨_, heq | ⟨htl, _⟩⟩
  · cases heq
  · cases htl

/-- Unflagged `guar-pop₁` permits two removals separated by an environment step
(`main.tex:1448`). -/
theorem guarPop₁Unflagged_allows_two_pops_with_env {Val : Type u} (a b c : Val) :
    ∃ tr : RGTrace (StackState₀ Val),
      tr.init = ⟨[a, b, c]⟩ ∧
      tr.final = ⟨[c]⟩ ∧
      tr.Satisfies
        { pre := fun _ => True
          rely := fun _ _ => True
          guar := guarPop₁UnflaggedRel
          post := fun _ _ => True } := by
  let S : RGSpec (StackState₀ Val) :=
    { pre := fun _ => True
      rely := fun _ _ => True
      guar := guarPop₁UnflaggedRel
      post := fun _ _ => True }
  let tr : RGTrace (StackState₀ Val) :=
    (((RGTrace.single ⟨[a, b, c]⟩).snoc .prog ⟨[b, c]⟩).snoc .env ⟨[b, c]⟩).snoc .prog ⟨[c]⟩
  refine ⟨tr, rfl, rfl, ?_⟩
  exact RGTrace.satisfies_snoc_prog
    (RGTrace.satisfies_snoc_env
      (RGTrace.satisfies_snoc_prog (RGTrace.satisfies_single S _) ⟨a, Or.inr ⟨rfl, rfl⟩⟩)
      trivial)
    ⟨b, Or.inr ⟨rfl, rfl⟩⟩

/-! ### Flagged rely/guarantee specifications `pop₁` and `push₁` (`main.tex:1452-1482`) -/

/-- State for flagged concurrent stack operations `pop₁` and `push₁` (`main.tex:1452-1480`). -/
public abbrev StackState₁ (Val : Type u) := FlaggedState (List Val)

/-- Guarantee relation of `pop₁` (`main.tex:1462-1463`):
`(list' ≠ list → list' = tl list ∧ flag' = true ∧ flag = false) ∧ (list' = list → flag' = flag)`. -/
@[expose]
def guarPop₁ {Val : Type u} : StackState₁ Val → StackState₁ Val → Prop :=
  flaggedGuar fun l l' => l' = l.tail

/-- Guarantee relation of `push₁(v)` (`main.tex:1477-1478`):
`(list' ≠ list → list' = [v] ⌢ list ∧ flag' = true ∧ flag = false) ∧
(list' = list → flag' = flag)`. -/
@[expose]
def guarPush₁ {Val : Type u} (v : Val) : StackState₁ Val → StackState₁ Val → Prop :=
  flaggedGuar fun l l' => l' = v :: l

/-- Full rely/guarantee specification `pop₁` (`main.tex:1456-1465`). -/
@[expose]
def pop₁Spec (Val : Type u) : RGSpec (StackState₁ Val) :=
  flaggedSpec fun l l' => l' = l.tail

/-- Full rely/guarantee specification `push₁(v)` (`main.tex:1472-1480`). -/
@[expose]
def push₁Spec {Val : Type u} (v : Val) : RGSpec (StackState₁ Val) :=
  flaggedSpec fun l l' => l' = v :: l

/-- `guarPop₁` is reflexive. -/
theorem guarPop₁_refl {Val : Type u} (s : StackState₁ Val) : guarPop₁ s s :=
  flaggedGuar_refl _ s

/-- `guarPop₁` is transitive (`main.tex:1329, 1452`). -/
theorem guarPop₁_trans {Val : Type u} {s₀ s₁ s₂ : StackState₁ Val}
    (h₀₁ : guarPop₁ s₀ s₁) (h₁₂ : guarPop₁ s₁ s₂) : guarPop₁ s₀ s₂ :=
  flaggedGuar_trans _ h₀₁ h₁₂

/-- `guarPush₁ v` is reflexive. -/
theorem guarPush₁_refl {Val : Type u} (v : Val) (s : StackState₁ Val) : guarPush₁ v s s :=
  flaggedGuar_refl _ s

/-- `guarPush₁ v` is transitive (`main.tex:1329, 1477`). -/
theorem guarPush₁_trans {Val : Type u} (v : Val) {s₀ s₁ s₂ : StackState₁ Val}
    (h₀₁ : guarPush₁ v s₀ s₁) (h₁₂ : guarPush₁ v s₁ s₂) : guarPush₁ v s₀ s₂ :=
  flaggedGuar_trans _ h₀₁ h₁₂

/-- `guarPop₁` rejects the Fig. 2(a) invalid step `[D, A, B, C] ↦ [B, C]` for any flag values
(`main.tex:1441, 1462`). -/
theorem guarPop₁_rejects_fig2a {Val : Type u} (A B C D : Val) (f f' : Bool) :
    ¬ guarPop₁ ⟨[D, A, B, C], f⟩ ⟨[B, C], f'⟩ := by
  intro hg
  have hne : ([B, C] : List Val) ≠ [D, A, B, C] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have htl := (hg.1 hne).1
  have hlen := congrArg List.length htl
  simp only [List.tail_cons, List.length_cons, List.length_nil] at hlen
  omega

/-- **At-most-one removal for `pop₁` (`main.tex:1452-1465`)**: across arbitrary interleaved
environment steps on `list`, at most one program step of `pop₁` modifies `list`, and that step
sets `list' = tl list` and flips `flag` from `false` to `true`. -/
theorem pop₁_atMostOne_removal {Val : Type u} {tr : RGTrace (StackState₁ Val)}
    (hsat : tr.Satisfies (pop₁Spec Val)) :
    (∀ i j : ℕ, (hi : i < tr.transitions.length) → (hj : j < tr.transitions.length) →
      (tr.transitions[i]'hi).2.1 = .prog →
      (tr.transitions[i]'hi).2.2.shared ≠ (tr.transitions[i]'hi).1.shared →
      (tr.transitions[j]'hj).2.1 = .prog →
      (tr.transitions[j]'hj).2.2.shared ≠ (tr.transitions[j]'hj).1.shared →
      i = j) ∧
    (∀ t ∈ tr.transitions, t.2.1 = .prog → t.2.2.shared ≠ t.1.shared →
      t.2.2.shared = t.1.shared.tail ∧ t.1.flag = false ∧ t.2.2.flag = true) :=
  RGTrace.flagged_atMostOne_change hsat

/-- **At-most-one insertion for `push₁(v)` (`main.tex:1472-1480`)**: across arbitrary interleaved
environment steps on `list`, at most one program step of `push₁(v)` modifies `list`, and that
step sets `list' = v :: list` and flips `flag` from `false` to `true`. -/
theorem push₁_atMostOne_insertion {Val : Type u} {v : Val} {tr : RGTrace (StackState₁ Val)}
    (hsat : tr.Satisfies (push₁Spec v)) :
    (∀ i j : ℕ, (hi : i < tr.transitions.length) → (hj : j < tr.transitions.length) →
      (tr.transitions[i]'hi).2.1 = .prog →
      (tr.transitions[i]'hi).2.2.shared ≠ (tr.transitions[i]'hi).1.shared →
      (tr.transitions[j]'hj).2.1 = .prog →
      (tr.transitions[j]'hj).2.2.shared ≠ (tr.transitions[j]'hj).1.shared →
      i = j) ∧
    (∀ t ∈ tr.transitions, t.2.1 = .prog → t.2.2.shared ≠ t.1.shared →
      t.2.2.shared = v :: t.1.shared ∧ t.1.flag = false ∧ t.2.2.flag = true) :=
  RGTrace.flagged_atMostOne_change hsat

/-- **End-to-end refinement obstruction for `pop₁` (`main.tex:1467-1469`)**: under unconstrained
environment interference (`rely true` on `list`), a `pop₁` trace executing its linearization step
need not satisfy `list_final = tl list_init`. -/
theorem pop₁_endToEnd_not_refines_pop₀ {Val : Type u} (a b : Val) :
    ∃ tr : RGTrace (StackState₁ Val),
      tr.init = ⟨[a, b], false⟩ ∧
      tr.final = ⟨[a, a, b], true⟩ ∧
      tr.Satisfies (pop₁Spec Val) ∧
      tr.final.shared ≠ tr.init.shared.tail := by
  have hne : ([b] : List Val) ≠ [a, b] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hbad : ([a, a, b] : List Val) ≠ ([a, b] : List Val).tail := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.tail_cons, List.length_cons, List.length_nil] at hlen
    omega
  exact RGTrace.flagged_endToEnd_obstruction (effect := fun l l' => l' = l.tail) hne rfl hbad

/-- **End-to-end refinement obstruction for `push₁(v)` (`main.tex:1482`)**: under unconstrained
environment interference, a `push₁(v)` trace executing its linearization step need not satisfy
`list_final = v :: list_init`. -/
theorem push₁_endToEnd_not_refines_push₀ {Val : Type u} (v a : Val) :
    ∃ tr : RGTrace (StackState₁ Val),
      tr.init = ⟨[a], false⟩ ∧
      tr.final = ⟨[], true⟩ ∧
      tr.Satisfies (push₁Spec v) ∧
      ¬ push₀Post v ⟨tr.init.shared⟩ ⟨tr.final.shared⟩ := by
  have hne : ([v, a] : List Val) ≠ [a] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hbad : ¬ (([] : List Val) = v :: [a]) := by
    intro h
    cases h
  exact RGTrace.flagged_endToEnd_obstruction (effect := fun l l' => l' = v :: l) hne rfl hbad

/-- **Linearization-step refinement for `pop₁` (`main.tex:1469`)**: at the unique step where `flag`
flips from `false` to `true`, the before/after `list` states refine `pop₀Post`. -/
theorem pop₁_linearizationStep_refines_pop₀ {Val : Type u} {s s' : StackState₁ Val}
    (hg : guarPop₁ s s') (hflip : s.flag = false ∧ s'.flag = true) :
    ∃ x : Val, pop₀Post ⟨s.shared⟩ ⟨s'.shared⟩ x := by
  have hne : s'.shared ≠ s.shared := by
    intro heq
    have hff := hg.2 heq
    rw [hflip.1, hflip.2] at hff
    exact Bool.noConfusion hff
  have htl : s'.shared = s.shared.tail := (hg.1 hne).1
  cases hl : s.shared with
  | nil =>
    rw [hl, List.tail_nil] at htl
    exact absurd (htl.trans hl.symm) hne
  | cons x rest =>
    rw [hl, List.tail_cons] at htl
    exact ⟨x, htl, List.head?_cons⟩

/-- **Linearization-step refinement for `push₁(v)` (`main.tex:1469, 1482`)**: at the unique step
where `flag` flips from `false` to `true`, the before/after `list` states refine `push₀Post v`. -/
theorem push₁_linearizationStep_refines_push₀ {Val : Type u} {v : Val} {s s' : StackState₁ Val}
    (hg : guarPush₁ v s s') (hflip : s.flag = false ∧ s'.flag = true) :
    push₀Post v ⟨s.shared⟩ ⟨s'.shared⟩ := by
  have hne : s'.shared ≠ s.shared := by
    intro heq
    have hff := hg.2 heq
    rw [hflip.1, hflip.2] at hff
    exact Bool.noConfusion hff
  exact (hg.1 hne).1

/-- Sequential LIFO stack specification starting from an arbitrary initial stack `init`. -/
def stackSeqSpecFrom {P : Type u} {V : Type v} (init : List V) :
    SeqSpec P (fun _ : Unit => TreiberStackOp V) (fun _ : Unit => TreiberStackResp V) () :=
  SeqSpec.ofMachine () init treiberStackSeqStep

/-- **Fixed-LP Rely/Guarantee linearizability for the stack (`main.tex:1386, 1469`)**: every
reachable configuration of `FixedLPReachable` instantiated with `treiberStackSeqStep` has a
linearizable concurrent history with respect to `stackSeqSpecFrom []`. -/
theorem treiberFixedLP_isLinearizable {P V : Type u} [DecidableEq P]
    {s : FixedLPState P (List V) (TreiberStackOp V) (TreiberStackResp V)}
    (hreach : FixedLPReachable ([] : List V) (treiberStackSeqStep (V := V)) s) :
    IsLinearizable (fun _ : Unit => stackSeqSpecFrom (P := P) ([] : List V)) s.history :=
  fixedLP_isLinearizable hreach

/-! ### Heap abstraction connecting concrete `treiberFreshNodeStep` to `guarPush₁`/`guarPop₁` -/

/-- Bounded pointer traversal extracting the abstract value list reachable from `ptr` in `heap`. -/
@[expose]
def treiberHeapList {V : Type u} (heap : List (StackNode V)) : ℕ → Option ℕ → List V
  | 0, _ => []
  | _, none => []
  | fuel + 1, some idx =>
    match heap[idx]? with
    | none => []
    | some nd => nd.val :: treiberHeapList heap fuel nd.next

/-- Concrete `pushCAS` step of `CslibFrontier`'s `treiberFreshNodeStep` satisfies `guarPush₁ v`
under `treiberHeapList` (`main.tex:1472-1482`). -/
theorem treiberFreshNodeStep_pushCAS_satisfies_guarPush₁ {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P} {v : V} {node : ℕ} {expected : Option ℕ}
    {fuel : ℕ}
    (hth : s.threads p = .pushCAS v node expected)
    (hnd : s.heap[node]? = some ⟨v, expected⟩)
    (hfuel : treiberHeapList s.heap fuel expected = treiberHeapList s.heap (fuel + 1) expected) :
    guarPush₁ v
      ⟨treiberHeapList s.heap (fuel + 1) s.head, false⟩
      ⟨treiberHeapList (treiberFreshNodeStep s p).1.heap (fuel + 1)
          (treiberFreshNodeStep s p).1.head,
        match (treiberFreshNodeStep s p).1.threads p with
        | .returning _ => true
        | _ => false⟩ := by
  simp only [treiberFreshNodeStep, hth]
  by_cases hc : s.head = expected
  · simp only [hc, ↓reduceIte, Function.update_self, treiberHeapList, hnd]
    constructor
    · intro _
      exact ⟨by rw [hfuel], rfl, rfl⟩
    · intro heq
      dsimp only at heq
      have hlen := congrArg List.length heq
      rw [hfuel, List.length_cons] at hlen
      omega
  · simp only [hc, ↓reduceIte, Function.update_self]
    exact guarPush₁_refl v _

/-- Concrete `popCAS` step of `CslibFrontier`'s `treiberFreshNodeStep` satisfies `guarPop₁`
under `treiberHeapList` (`main.tex:1456-1465`). -/
theorem treiberFreshNodeStep_popCAS_satisfies_guarPop₁ {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P} {top : ℕ} {nxt : Option ℕ} {retVal : V}
    {fuel : ℕ}
    (hth : s.threads p = .popCAS top nxt retVal)
    (hnd : s.heap[top]? = some ⟨retVal, nxt⟩)
    (hfuel : treiberHeapList s.heap fuel nxt = treiberHeapList s.heap (fuel + 1) nxt) :
    guarPop₁
      ⟨treiberHeapList s.heap (fuel + 1) s.head, false⟩
      ⟨treiberHeapList (treiberFreshNodeStep s p).1.heap (fuel + 1)
          (treiberFreshNodeStep s p).1.head,
        match (treiberFreshNodeStep s p).1.threads p with
        | .returning _ => true
        | _ => false⟩ := by
  simp only [treiberFreshNodeStep, hth]
  by_cases hc : s.head = some top
  · simp only [hc, ↓reduceIte, Function.update_self, treiberHeapList, hnd]
    constructor
    · intro _
      exact ⟨by simp only [List.tail_cons, hfuel], rfl, rfl⟩
    · intro heq
      dsimp only at heq
      have hlen := congrArg List.length heq
      rw [← hfuel, List.length_cons] at hlen
      omega
  · simp only [hc, ↓reduceIte, Function.update_self]
    exact guarPop₁_refl _

/-! ### Fig. 2(a) no-CAS bug, Fig. 2(b) valid CAS trace, and ABA (`main.tex:1345-1385`) -/

/-- **State-level non-linearizability of Fig. 2(a) (`main.tex:1381, 1384`)**: starting from
`[A, B, C]`, neither sequential ordering of `push(D)` and `pop()` produces final stack `[B, C]`
(both yield a stack of length 3: `[A, B, C]` or `[D, B, C]`). -/
theorem fig2a_state_not_sequential_outcome {Val : Type u} (A B C D : Val) :
    (treiberStackSeqStep (treiberStackSeqStep [A, B, C] (.push D)).1 .pop).1 = [A, B, C] ∧
    (treiberStackSeqStep (treiberStackSeqStep [A, B, C] .pop).1 (.push D)).1 = [D, B, C] ∧
    (treiberStackSeqStep (treiberStackSeqStep [A, B, C] (.push D)).1 .pop).1 ≠ [B, C] ∧
    (treiberStackSeqStep (treiberStackSeqStep [A, B, C] .pop).1 (.push D)).1 ≠ [B, C] := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro h <;> cases h

/-- Concurrent history observing the Fig. 2(a) no-CAS bug from initial stack `[A, B, C]`:
process `false` invokes `pop()`, concurrent process `true` executes `push(D) → pushAck`, process
`false` erroneously overwrites `head` to `B` and returns `some A` (leaving `[B, C]`), and then
process `true` executes `pop() → some B` (observing that `D` was lost). -/
@[expose]
def fig2aHistory {V : Type u} (A B D : V) :
    History Bool (fun _ : Unit => TreiberStackOp V) (fun _ : Unit => TreiberStackResp V) :=
  [ .inv false () .pop,
    .inv true () (.push D),
    .resp true () .pushAck,
    .resp false () (.popRet (some A)),
    .inv true () .pop,
    .resp true () (.popRet (some B)) ]

private theorem evalStackFrom_three_ops {V : Type u} {A B C D : V} (hDB : D ≠ B)
    (S : History Bool (fun _ : Unit => TreiberStackOp V) (fun _ : Unit => TreiberStackResp V))
    (hleg : SeqSpec.evalMachine () treiberStackSeqStep [A, B, C] S)
    (heq : History.Equivalent (fig2aHistory A B D) S) : False := by
  have hS_f : History.procSubhistory S false =
      [.inv false () .pop, .resp false () (.popRet (some A))] :=
    (heq false).symm
  have hS_t : History.procSubhistory S true =
      [.inv true () (.push D), .resp true () .pushAck,
       .inv true () .pop, .resp true () (.popRet (some B))] :=
    (heq true).symm
  have hlen_S : S.length = 6 := by
    have hsum : S.length =
        (History.procSubhistory S false).length + (History.procSubhistory S true).length := by
      clear hleg heq hS_f hS_t
      induction S with
      | nil => rfl
      | cons e rest ih =>
        cases hp : e.proc <;> simp [History.procSubhistory_cons, hp, ih] <;> omega
    rw [hsum, hS_f, hS_t]
    rfl
  -- Decompose the length-6 legal sequential history into 3 consecutive `(inv, resp)` pairs.
  rcases S with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | ⟨e₄, _ | ⟨e₅, _ | ⟨e₆, rest⟩⟩⟩⟩⟩⟩
  · simp at hlen_S
  · simp at hlen_S
  · simp at hlen_S
  · simp at hlen_S
  · simp at hlen_S
  · simp at hlen_S
  · have hrest : rest = [] := by
      simp only [List.length_cons] at hlen_S
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    cases e₁ with
    | resp _ _ _ => exact False.elim hleg
    | inv p₁ o₁ op₁ =>
      cases e₂ with
      | inv _ _ _ => exact False.elim hleg
      | resp p₂ o₂ r₂ =>
        obtain ⟨hx₁, hx₂, hp12, hr₁, hleg₂⟩ := hleg
        cases hx₁; cases hx₂; subst hp12
        cases e₃ with
        | resp _ _ _ => exact False.elim hleg₂
        | inv p₃ o₃ op₃ =>
          cases e₄ with
          | inv _ _ _ => exact False.elim hleg₂
          | resp p₄ o₄ r₄ =>
            obtain ⟨hx₃, hx₄, hp34, hr₂, hleg₃⟩ := hleg₂
            cases hx₃; cases hx₄; subst hp34
            cases e₅ with
            | resp _ _ _ => exact False.elim hleg₃
            | inv p₅ o₅ op₅ =>
              cases e₆ with
              | inv _ _ _ => exact False.elim hleg₃
              | resp p₆ o₆ r₆ =>
                obtain ⟨hx₅, hx₆, hp56, hr₃, _⟩ := hleg₃
                cases hx₅; cases hx₆; subst hp56
                cases p₁ <;> cases p₃ <;> cases p₅ <;>
                  simp only [History.procSubhistory_cons, Event.proc_inv, Event.proc_resp,
                    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, History.procSubhistory_nil,
                    List.cons.injEq, Event.inv.injEq, Event.resp.injEq, heq_eq_eq, true_and,
                    and_true, and_false, reduceCtorEq] at hS_f hS_t
                · rcases hS_f with ⟨rfl, rfl⟩
                  rcases hS_t with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [treiberStackSeqStep, stackStep, StackResp.popRet.injEq,
                    Option.some.injEq] at hr₃
                  exact hDB hr₃
                · rcases hS_f with ⟨rfl, rfl⟩
                  rcases hS_t with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [treiberStackSeqStep, stackStep, StackResp.popRet.injEq,
                    Option.some.injEq] at hr₂ hr₃
                  exact hDB (hr₂.trans hr₃)
                · rcases hS_f with ⟨rfl, rfl⟩
                  rcases hS_t with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [treiberStackSeqStep, stackStep, StackResp.popRet.injEq,
                    Option.some.injEq] at hr₂
                  exact hDB hr₂

/-- **History-level non-linearizability of Fig. 2(a) (`main.tex:1381, 1384`)**: whenever `D ≠ B`,
the Fig. 2(a) concurrent history (where `push(D)` is lost by an unguarded `pop` and observed by a
subsequent `pop`) is not linearizable (nor even sequentially consistent) with respect to
`stackSeqSpecFrom [A, B, C]`. -/
theorem fig2a_history_not_linearizable {V : Type u} {A B C D : V} (hDB : D ≠ B) :
    ¬ IsLinearizable (fun _ : Unit => stackSeqSpecFrom (P := Bool) [A, B, C])
        (fig2aHistory A B D) := by
  rintro ⟨H', ⟨R, hR_resp, rfl, hwf'⟩, S, _, hleg, heqS, _⟩
  -- Since `fig2aHistory` is already complete (every process subhistory is even and sequential),
  -- any response-append extension `R` must be empty!
  have hR_nil : R = [] := by
    by_contra hne
    rcases List.exists_mem_of_ne_nil R hne with ⟨e, heR⟩
    have hsub_ne : History.procSubhistory R e.proc ≠ [] := by
      intro hnil
      have hmem : e ∈ History.procSubhistory R e.proc := by
        simp only [History.procSubhistory, List.mem_filter, decide_true, and_true]
        exact heR
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    have hwf_p := hwf' e.proc
    rw [History.procSubhistory_append] at hwf_p
    have hR_sub_resp : History.IsRespList (History.procSubhistory R e.proc) :=
      fun x hx => hR_resp x (List.mem_filter.mp hx).1
    cases hp : e.proc with
    | false =>
      rw [hp] at hwf_p hR_sub_resp hsub_ne
      have hseq_L : History.IsSequential (History.procSubhistory (fig2aHistory A B D) false) := by
        simp [fig2aHistory, History.procSubhistory_cons, History.IsSequential]
      have hev_L : (History.procSubhistory (fig2aHistory A B D) false).length % 2 = 0 := by
        simp [fig2aHistory, History.procSubhistory_cons]
      exact hsub_ne (History.isRespList_eq_nil_of_isSequential_even hseq_L hev_L hR_sub_resp hwf_p)
    | true =>
      rw [hp] at hwf_p hR_sub_resp hsub_ne
      have hseq_L : History.IsSequential (History.procSubhistory (fig2aHistory A B D) true) := by
        simp [fig2aHistory, History.procSubhistory_cons, History.IsSequential]
      have hev_L : (History.procSubhistory (fig2aHistory A B D) true).length % 2 = 0 := by
        simp [fig2aHistory, History.procSubhistory_cons]
      exact hsub_ne (History.isRespList_eq_nil_of_isSequential_even hseq_L hev_L hR_sub_resp hwf_p)
  subst hR_nil
  rw [List.append_nil] at heqS
  have hcomp : History.Equivalent (fig2aHistory A B D) (History.complete (fig2aHistory A B D)) := by
    intro p
    rw [History.procSubhistory_complete]
    cases p
    · have hseq : History.IsSequential (History.procSubhistory (fig2aHistory A B D) false) := by
        simp [fig2aHistory, History.procSubhistory_cons, History.IsSequential]
      exact (History.complete_eq_self_of_isSequential_even hseq (by
        simp [fig2aHistory, History.procSubhistory_cons])).symm
    · have hseq : History.IsSequential (History.procSubhistory (fig2aHistory A B D) true) := by
        simp [fig2aHistory, History.procSubhistory_cons, History.IsSequential]
      exact (History.complete_eq_self_of_isSequential_even hseq (by
        simp [fig2aHistory, History.procSubhistory_cons])).symm
  have hleg' : SeqSpec.evalMachine () treiberStackSeqStep [A, B, C] S := by
    have hobj := hleg ()
    rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl] at hobj
    simpa only [stackSeqSpecFrom, SeqSpec.mem_ofMachine_allowed] using hobj
  exact evalStackFrom_three_ops hDB S hleg' (hcomp.trans heqS)

private theorem treiberFreshNode_exec {V : Type}
    {s : TreiberFreshNodeState Bool V} {p : Bool} {done : Bool}
    (hs : (treiberFreshNodeSystem Bool V).Reachable s)
    (hact : s.threads p ≠ .idle)
    (hdone : (treiberFreshNodeStep s p).2 = done) :
    (treiberFreshNodeSystem Bool V).Reachable (treiberFreshNodeStep s p).1 :=
  ProgressSystem.Reachable.step hs (lbl := .exec p done)
    ⟨hact, Prod.ext rfl hdone⟩

private theorem treiberFreshNode_push_exec {V : Type}
    {s : TreiberFreshNodeState Bool V} (p : Bool) (v : V) (hidle : s.threads p = .idle)
    (hs : (treiberFreshNodeSystem Bool V).Reachable s) :
    ∃ s' : TreiberFreshNodeState Bool V,
      (treiberFreshNodeSystem Bool V).Reachable s' ∧
      s'.heap = s.heap ++ [⟨v, s.head⟩] ∧
      s'.head = some s.heap.length ∧
      s'.threads = s.threads ∧
      s'.history = s.history ++ [.inv p () (.push v), .resp p () .pushAck] := by
  have h1 : (treiberFreshNodeSystem Bool V).Reachable
      { s with
        threads := Function.update s.threads p (.pushAlloc v)
        history := s.history ++ [.inv p () (.push v)] } :=
    ProgressSystem.Reachable.step hs (lbl := .invoke p) ⟨hidle, Or.inl ⟨v, rfl⟩⟩
  have h2 := treiberFreshNode_exec h1 (p := p) (done := false) (by simp)
    (by simp [treiberFreshNodeStep])
  have h3 := treiberFreshNode_exec h2 (p := p) (done := false)
    (by simp [treiberFreshNodeStep]) (by simp [treiberFreshNodeStep])
  have h4 := treiberFreshNode_exec h3 (p := p) (done := false)
    (by simp [treiberFreshNodeStep]) (by simp [treiberFreshNodeStep])
  have h5 := treiberFreshNode_exec h4 (p := p) (done := true)
    (by simp [treiberFreshNodeStep]) (by simp [treiberFreshNodeStep])
  refine ⟨_, h5, ?_, ?_, ?_, ?_⟩
  · simp [treiberFreshNodeStep, List.set_append_right]
  · simp [treiberFreshNodeStep]
  · simp [treiberFreshNodeStep, Function.update_eq_self_iff, hidle]
  · simp [treiberFreshNodeStep, List.append_assoc]

/-- **Valid CAS retry execution of Fig. 2(b) (`main.tex:1381`)**: in `CslibFrontier`'s fresh-node
Treiber stack, starting from `[1, 2, 3]`, process `false` starts `pop` reading `head = 1`,
concurrent process `true` pushes `4` (`[4, 1, 2, 3]`), process `false`'s `CAS` fails, retries,
pops `4`, and leaves `[1, 2, 3]` with a provably linearizable history. -/
theorem fig2b_trace_reachable_and_linearizable :
    ∃ s : TreiberFreshNodeState Bool ℕ,
      (treiberFreshNodeSystem Bool ℕ).Reachable s ∧
      treiberHeapList s.heap 10 s.head = [1, 2, 3] ∧
      IsLinearizable (fun _ : Unit => treiberStackSeqSpec ℕ) s.history := by
  have h0 : (treiberFreshNodeSystem Bool ℕ).Reachable (treiberFreshNodeInit Bool ℕ) :=
    ProgressSystem.Reachable.init (treiberFreshNodeSystem Bool ℕ)
  obtain ⟨s₁, hs₁, hh₁, hd₁, ht₁, _⟩ :=
    treiberFreshNode_push_exec (s := treiberFreshNodeInit Bool ℕ) true 3 rfl h0
  obtain ⟨s₂, hs₂, hh₂, hd₂, ht₂, _⟩ :=
    treiberFreshNode_push_exec (s := s₁) true 2 (by rw [ht₁]; rfl) hs₁
  obtain ⟨s₃, hs₃, hh₃, hd₃, ht₃, _⟩ :=
    treiberFreshNode_push_exec (s := s₂) true 1 (by rw [ht₂, ht₁]; rfl) hs₂
  -- Now `s₃` represents stack `[1, 2, 3]` with `head = some 2`.
  have hheap₃ : s₃.heap = [⟨3, none⟩, ⟨2, some 0⟩, ⟨1, some 1⟩] := by
    simp [hh₃, hh₂, hh₁, hd₂, hd₁, treiberFreshNodeInit]
  have hhead₃ : s₃.head = some 2 := by
    simp [hd₃, hh₂, hh₁, treiberFreshNodeInit]
  have hth₃ : s₃.threads = fun _ => .idle := by
    rw [ht₃, ht₂, ht₁]; rfl
  -- Process `false` invokes `pop`, reads `head = some 2`, reads `heap[2] = ⟨1, some 1⟩`.
  have hp1 : (treiberFreshNodeSystem Bool ℕ).Reachable
      { s₃ with
        threads := Function.update s₃.threads false .popRead
        history := s₃.history ++ [.inv false () .pop] } :=
    ProgressSystem.Reachable.step hs₃ (lbl := .invoke false) ⟨by rw [hth₃], Or.inr rfl⟩
  have hp2 := treiberFreshNode_exec hp1 (p := false) (done := false)
    (by simp) (by simp [treiberFreshNodeStep, hhead₃])
  have hp3 := treiberFreshNode_exec hp2 (p := false) (done := false)
    (by simp [treiberFreshNodeStep, hhead₃])
    (by simp [treiberFreshNodeStep, hhead₃, hheap₃])
  -- Concurrent process `true` executes `push(4)` to completion (`head` becomes `some 3`).
  obtain ⟨s₄, hs₄, hh₄, hd₄, ht₄, _⟩ :=
    treiberFreshNode_push_exec true 4 (by
      simp [treiberFreshNodeStep, hhead₃, hheap₃, hth₃]) hp3
  -- Process `false` attempts `CAS(head, some 2, some 1)`, FAILS (since `head = some 3`),
  -- retries from `popRead`, reads `3`, reads `heap[3] = ⟨4, some 2⟩`, succeeds `CAS`, returns `4`.
  have hheap₄ : s₄.heap = [⟨3, none⟩, ⟨2, some 0⟩, ⟨1, some 1⟩, ⟨4, some 2⟩] := by
    simp [hh₄, treiberFreshNodeStep, hhead₃, hheap₃]
  have hhead₄ : s₄.head = some 3 := by
    simp [hd₄, treiberFreshNodeStep, hhead₃, hheap₃]
  have hth₄_f : s₄.threads false = .popCAS 2 (some 1) 1 := by
    simp [ht₄, treiberFreshNodeStep, hhead₃, hheap₃]
  have hf1 := treiberFreshNode_exec hs₄ (p := false) (done := false)
    (by simp [hth₄_f]) (by simp [treiberFreshNodeStep, hth₄_f, hhead₄])
  have hf2 := treiberFreshNode_exec hf1 (p := false) (done := false)
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄])
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄])
  have hf3 := treiberFreshNode_exec hf2 (p := false) (done := false)
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄])
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄])
  have hf4 := treiberFreshNode_exec hf3 (p := false) (done := false)
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄])
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄])
  have hf5 := treiberFreshNode_exec hf4 (p := false) (done := true)
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄])
    (by simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄])
  refine ⟨_, hf5, ?_, treiberFreshNode_linearizable hf5⟩
  simp [treiberFreshNodeStep, hth₄_f, hhead₄, hheap₄, treiberHeapList]

/-- Concrete heap configuration for the recycled-address (non-GC) Treiber stack exhibiting the
ABA problem (`main.tex:1345`). -/
@[ext]
structure ABATreiberHeap (Val : Type u) where
  /-- Mutable array of node cells (addresses may be recycled without garbage collection). -/
  heap : List (StackNode Val)
  /-- Shared head pointer checked by single-word `CAS`. -/
  head : Option ℕ
  deriving @[expose] DecidableEq

/-- Execute single-word `CAS(&head, expected, desired)` on an `ABATreiberHeap`. -/
@[expose]
def ABATreiberHeap.cas {Val : Type u} (h : ABATreiberHeap Val)
    (expected desired : Option ℕ) : ABATreiberHeap Val × Bool :=
  if h.head = expected then ({ h with head := desired }, true) else (h, false)

/-- **ABA problem without garbage collection (`main.tex:1345`)**: starting from `[A, B, C]` at
addresses `[0, 1, 2]`, process `p₁` reads `x = some 0` and `y = some 1`; concurrent `p₂` pops `A`
and `B` and recycles address `0` to push `A'` pointing to `2` (stack `[A', C]`); then `p₁`'s
single-word `CAS(&head, some 0, some 1)` succeeds because `head` is again `some 0`, moving the
abstract stack from `[A', C]` to `[B, C]`, which violates `guarPop₁` whenever `B ≠ A'`. -/
theorem aba_recycled_cas_violates_guarPop₁ {Val : Type u} {A B C A' : Val} (hBA' : B ≠ A') :
    let hInit : ABATreiberHeap Val :=
      ⟨[⟨A, some 1⟩, ⟨B, some 2⟩, ⟨C, none⟩], some 0⟩
    let hAfterEnv : ABATreiberHeap Val :=
      ⟨[⟨A', some 2⟩, ⟨B, some 2⟩, ⟨C, none⟩], some 0⟩
    let (hAfterCAS, ok) := hAfterEnv.cas hInit.head (some 1)
    treiberHeapList hInit.heap 5 hInit.head = [A, B, C] ∧
    treiberHeapList hAfterEnv.heap 5 hAfterEnv.head = [A', C] ∧
    ok = true ∧
    treiberHeapList hAfterCAS.heap 5 hAfterCAS.head = [B, C] ∧
    ¬ guarPop₁
      ⟨treiberHeapList hAfterEnv.heap 5 hAfterEnv.head, false⟩
      ⟨treiberHeapList hAfterCAS.heap 5 hAfterCAS.head, true⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hg
  have hne : ([B, C] : List Val) ≠ [A', C] := by
    intro h
    injection h with h1 _
    exact hBA' h1
  have htl := (hg.1 hne).1
  cases htl

/-- Concrete non-degenerate joint non-vacuity witness for `TreiberStack`: demonstrates a concrete
stack `[10, 20, 30]` satisfying `guarPush₁`, `guarPop₁`, `push₁_linearizationStep_refines_push₀`,
`pop₁_linearizationStep_refines_pop₀`, and `fig2a_history_not_linearizable`. -/
theorem treiberStack_nonvacuity_witness :
    ∃ (s₀ s₁ s₂ : StackState₁ ℕ),
      s₀ = ⟨[10, 20, 30], false⟩ ∧
      guarPush₁ 40 s₀ s₁ ∧
      push₀Post 40 ⟨s₀.shared⟩ ⟨s₁.shared⟩ ∧
      guarPop₁ ⟨s₁.shared, false⟩ s₂ ∧
      pop₀Post ⟨s₁.shared⟩ ⟨s₂.shared⟩ 40 ∧
      ¬ IsLinearizable (fun _ : Unit => stackSeqSpecFrom (P := Bool) [10, 20, 30])
          (fig2aHistory 10 20 40) := by
  let s₀ : StackState₁ ℕ := ⟨[10, 20, 30], false⟩
  let s₁ : StackState₁ ℕ := ⟨[40, 10, 20, 30], true⟩
  let s₂ : StackState₁ ℕ := ⟨[10, 20, 30], true⟩
  have hgPush : guarPush₁ 40 s₀ s₁ :=
    ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun heq => by cases heq⟩
  have hgPop : guarPop₁ ⟨s₁.shared, false⟩ s₂ :=
    ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun heq => by cases heq⟩
  exact ⟨s₀, s₁, s₂, rfl, hgPush, push₁_linearizationStep_refines_push₀ hgPush ⟨rfl, rfl⟩,
    hgPop, ⟨rfl, rfl⟩, fig2a_history_not_linearizable (by decide)⟩

end Papers.arxiv_2311_15250
