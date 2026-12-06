module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2310_01004.FinishedFlow

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Encodings of Recursive Arrival, 2-Exit Recursive Arrival, and Search Recursive Arrival

This module defines the concrete graph type `RecArrivalGraphInstance` (for arbitrary Recursive
Arrival graphs `(G¹, …, Gᵏ)` with no `Ex_1 ≠ ∅` restriction), its target-exit specialization
`RecursiveArrivalInstance` (`(G, d)` with `d ∈ Ex_1`), their injective binary encodings
`encRecArrivalGraph` and `encRecursiveArrival` over `Cslib.Complexity` multi-tape Turing machines,
the decision languages `RecursiveArrival` (`prob:loc:gen-local-term-refined`,
`local-rec-arrival.tex:64-67`) and `TwoExitRecursiveArrival` (`local-rec-arrival.tex:89-93`), a
canonical fixed-width binary encoding of bounded recursive flow tuples `X ∈ ℱ^N`
(`N = 2 ^ (2 * max_l |V_l|) + 1`, `local-rec-arrival.tex:347`), and the total search relation
`SearchRecursiveArrival : RecArrivalGraphInstance → List Bool → Prop`
(`prob:search-recursive-arrival`, `local-rec-arrival.tex:363-372`).
-/

public section

namespace Papers.arxiv_2310_01004

open Turing.MultiTapeTM

/-! ### 1. Raw Component Syntax, Binary Encodings, and Well-Formedness -/

/-- Raw destination `(isCall, idx)`: `(false, n)` denotes node `n`, `(true, b)` denotes call port
`(b, o_{Y(b)})`. -/
@[nolint defsWithUnderscore] abbrev RawDest : Type := Bool × ℕ

/-- Raw transition rule `(n, (d0, d1))` for a non-exit source node `n`. -/
@[nolint defsWithUnderscore] abbrev RawNodeRule : Type := ℕ × (RawDest × RawDest)

/-- Raw transition rule `((b, d), (d0, d1))` for a return port `(b, d)`. -/
@[nolint defsWithUnderscore] abbrev RawRetRule : Type := (ℕ × ℕ) × (RawDest × RawDest)

/-- Raw component tuple `((numNodes, (entry, exits)), (boxLabels, (nodeRules, retRules)))`. -/
@[nolint defsWithUnderscore] abbrev RawComponent : Type :=
  (ℕ × (ℕ × List ℕ)) × (List ℕ × (List RawNodeRule × List RawRetRule))

/-- Raw Recursive Arrival instance `(components, targetExit)`. -/
@[nolint defsWithUnderscore] abbrev RawRecInstance : Type := List RawComponent × ℕ

/-- Number of nodes `|N_l|` in a raw component. -/
@[expose, nolint defsWithUnderscore] def rawNumNodes (c : RawComponent) : ℕ := c.1.1

theorem rawNumNodes_apply (c : RawComponent) :
    rawNumNodes c = c.1.1 := rfl

/-- Entry node index `o_l` in a raw component. -/
@[expose, nolint defsWithUnderscore] def rawEntry (c : RawComponent) : ℕ := c.1.2.1

theorem rawEntry_apply (c : RawComponent) :
    rawEntry c = c.1.2.1 := rfl

/-- Exit node list `Ex_l` in a raw component. -/
@[expose, nolint defsWithUnderscore] def rawExits (c : RawComponent) : List ℕ := c.1.2.2

theorem rawExits_apply (c : RawComponent) :
    rawExits c = c.1.2.2 := rfl

/-- Box-label list `[Y_l(0), …, Y_l(|B_l|-1)]` in a raw component. -/
@[expose, nolint defsWithUnderscore] def rawBoxLabels (c : RawComponent) : List ℕ := c.2.1

theorem rawBoxLabels_apply (c : RawComponent) :
    rawBoxLabels c = c.2.1 := rfl

/-- Source-node transition rules of a raw component. -/
@[expose] def rawNodeRules (c : RawComponent) : List RawNodeRule := c.2.2.1

theorem rawNodeRules_apply (c : RawComponent) :
    rawNodeRules c = c.2.2.1 := rfl

/-- Return-port transition rules of a raw component. -/
@[expose] def rawRetRules (c : RawComponent) : List RawRetRule := c.2.2.2

theorem rawRetRules_apply (c : RawComponent) :
    rawRetRules c = c.2.2.2 := rfl

/-- Constructor helper for `RawComponent`. -/
@[expose] def mkRawComponent (numNodes entry : ℕ) (exits boxLabels : List ℕ)
    (nodeRules : List RawNodeRule) (retRules : List RawRetRule) : RawComponent :=
  ((numNodes, (entry, exits)), (boxLabels, (nodeRules, retRules)))

theorem mkRawComponent_apply (numNodes entry : ℕ) (exits boxLabels : List ℕ)
    (nodeRules : List RawNodeRule) (retRules : List RawRetRule) :
    mkRawComponent numNodes entry exits boxLabels nodeRules retRules =
    ((numNodes, (entry, exits)), (boxLabels, (nodeRules, retRules))) := rfl

/-- Default fallback raw component used solely for total `List.getD` indexing. -/
@[expose] def defaultRawComp : RawComponent := mkRawComponent 0 0 [] [] [] []

/-- Injective binary encoding of `RawDest`. -/
@[expose, nolint defsWithUnderscore] def encRawDest : RawDest ↪ List Bool := encPair encBool encNat

/-- Injective binary encoding of `RawNodeRule`. -/
@[expose, nolint defsWithUnderscore] def encRawNodeRule : RawNodeRule ↪ List Bool :=
  encPair encNat (encPair encRawDest encRawDest)

/-- Injective binary encoding of `RawRetRule`. -/
@[expose, nolint defsWithUnderscore] def encRawRetRule : RawRetRule ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encRawDest encRawDest)

/-- Injective binary encoding of `RawComponent` (with `numNodes` in unary so `|N_l| ≤ |enc c|`). -/
@[expose, nolint defsWithUnderscore] def encRawComponent : RawComponent ↪ List Bool :=
  encPair (encPair encUnary (encPair encNat (encList encNat)))
    (encPair (encList encNat) (encPair (encList encRawNodeRule) (encList encRawRetRule)))

/-- Injective binary encoding of `RawRecInstance`. -/
@[expose, nolint defsWithUnderscore] def encRawRecInstance : RawRecInstance ↪ List Bool :=
  encPair (encList encRawComponent) encNat

/-- Well-formedness check for a raw destination `dst` in component `c`: either `(true, b)` with
`b < |B_l|`, or `(false, n)` with `n < |N_l|` and `n ≠ o_l`. -/
@[expose, nolint defsWithUnderscore] def rawDestWF (c : RawComponent) (dst : RawDest) : Bool :=
  if dst.1 then decide (dst.2 < (rawBoxLabels c).length)
  else decide (dst.2 < rawNumNodes c ∧ dst.2 ≠ rawEntry c)

theorem rawDestWF_apply (c : RawComponent) (dst : RawDest) :
    rawDestWF c dst =
    if dst.1 then decide (dst.2 < (rawBoxLabels c).length)
    else decide (dst.2 < rawNumNodes c ∧ dst.2 ≠ rawEntry c) := rfl

/-- Well-formedness check for a raw component `c` inside component list `comps`. -/
@[expose] def rawCompWF (comps : List RawComponent) (c : RawComponent) : Bool :=
  decide (rawEntry c < rawNumNodes c) &&
  decide (rawExits c).Nodup &&
  (rawExits c).all (fun d => decide (d < rawNumNodes c)) &&
  (rawBoxLabels c).all (fun j => decide (j < comps.length)) &&
  decide ((rawNodeRules c).map Prod.fst).Nodup &&
  (rawNodeRules c).all (fun r =>
    decide (r.1 < rawNumNodes c ∧ r.1 ∉ rawExits c) &&
    rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
  (List.range (rawNumNodes c)).all (fun n =>
    decide (n ∈ rawExits c) || (rawNodeRules c).any (fun r => decide (r.1 = n))) &&
  decide ((rawRetRules c).map Prod.fst).Nodup &&
  (rawRetRules c).all (fun r =>
    decide (r.1.1 < (rawBoxLabels c).length) &&
    decide (r.1.2 ∈ rawExits (comps.getD ((rawBoxLabels c).getD r.1.1 0) defaultRawComp)) &&
    rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
  (List.range (rawBoxLabels c).length).all (fun b =>
    (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).all (fun d =>
      (rawRetRules c).any (fun r => decide (r.1 = (b, d)))))

theorem rawCompWF_apply (comps : List RawComponent) (c : RawComponent) :
    rawCompWF comps c = (
    decide (rawEntry c < rawNumNodes c) &&
    decide (rawExits c).Nodup &&
    (rawExits c).all (fun d => decide (d < rawNumNodes c)) &&
    (rawBoxLabels c).all (fun j => decide (j < comps.length)) &&
    decide ((rawNodeRules c).map Prod.fst).Nodup &&
    (rawNodeRules c).all (fun r =>
      decide (r.1 < rawNumNodes c ∧ r.1 ∉ rawExits c) &&
      rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
    (List.range (rawNumNodes c)).all (fun n =>
      decide (n ∈ rawExits c) || (rawNodeRules c).any (fun r => decide (r.1 = n))) &&
    decide ((rawRetRules c).map Prod.fst).Nodup &&
    (rawRetRules c).all (fun r =>
      decide (r.1.1 < (rawBoxLabels c).length) &&
      decide (r.1.2 ∈ rawExits (comps.getD ((rawBoxLabels c).getD r.1.1 0) defaultRawComp)) &&
      rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
    (List.range (rawBoxLabels c).length).all (fun b =>
      (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).all (fun d =>
        (rawRetRules c).any (fun r => decide (r.1 = (b, d)))))) := rfl

/-- Decidable well-formedness predicate for a raw Recursive Arrival graph `comps`:
`k = |comps| ≥ 1` and every component satisfies `rawCompWF comps`. -/
@[expose, nolint defsWithUnderscore] def rawRecGraphWF (comps : List RawComponent) : Bool :=
  decide (1 ≤ comps.length) && comps.all (rawCompWF comps)

theorem rawRecGraphWF_apply (comps : List RawComponent) :
    rawRecGraphWF comps = (decide (1 ≤ comps.length) && comps.all (rawCompWF comps)) := rfl

/-- Decidable well-formedness predicate for a raw Recursive Arrival instance `(comps, targetExit)`:
`k = |comps| ≥ 1`, `targetExit ∈ Ex_1`, and every component satisfies `rawCompWF`. -/
@[expose, nolint defsWithUnderscore] def rawRecInstanceWF (raw : RawRecInstance) : Bool :=
  decide (1 ≤ raw.1.length) &&
  decide (raw.2 ∈ rawExits (raw.1.getD 0 defaultRawComp)) &&
  raw.1.all (rawCompWF raw.1)

theorem rawRecInstanceWF_apply (raw : RawRecInstance) :
    rawRecInstanceWF raw = (
    decide (1 ≤ raw.1.length) &&
    decide (raw.2 ∈ rawExits (raw.1.getD 0 defaultRawComp)) &&
    raw.1.all (rawCompWF raw.1)) := rfl

theorem rawRecGraphWF_of_rawRecInstanceWF {raw : RawRecInstance}
    (h : rawRecInstanceWF raw = true) : rawRecGraphWF raw.1 = true := by
  simp only [rawRecInstanceWF, rawRecGraphWF, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

/-- Lookup transition pair `(s⁰(n), s¹(n))` of source node `n` in component `c`. -/
@[expose] def lookupNodeRule (c : RawComponent) (n : ℕ) : RawDest × RawDest :=
  match (rawNodeRules c).find? (fun r => decide (r.1 = n)) with
  | some r => r.2
  | none => ((false, 0), (false, 0))

theorem lookupNodeRule_apply (c : RawComponent) (n : ℕ) :
    lookupNodeRule c n =
    match (rawNodeRules c).find? (fun r => decide (r.1 = n)) with
    | some r => r.2
    | none => ((false, 0), (false, 0)) := rfl

/-- Lookup transition pair `(s⁰(b, d), s¹(b, d))` of return port `(b, d)` in component `c`. -/
@[expose] def lookupRetRule (c : RawComponent) (b d : ℕ) : RawDest × RawDest :=
  match (rawRetRules c).find? (fun r => decide (r.1 = (b, d))) with
  | some r => r.2
  | none => ((false, 0), (false, 0))

theorem lookupRetRule_apply (c : RawComponent) (b d : ℕ) :
    lookupRetRule c b d =
    match (rawRetRules c).find? (fun r => decide (r.1 = (b, d))) with
    | some r => r.2
    | none => ((false, 0), (false, 0)) := rfl

theorem rawCompWF_parts {comps : List RawComponent} {c : RawComponent}
    (h : rawCompWF comps c = true) :
    rawEntry c < rawNumNodes c ∧
    (rawExits c).Nodup ∧
    (∀ d ∈ rawExits c, d < rawNumNodes c) ∧
    (∀ j ∈ rawBoxLabels c, j < comps.length) ∧
    ((rawNodeRules c).map Prod.fst).Nodup ∧
    (∀ r ∈ rawNodeRules c, r.1 < rawNumNodes c ∧ r.1 ∉ rawExits c ∧
      rawDestWF c r.2.1 = true ∧ rawDestWF c r.2.2 = true) ∧
    (∀ n < rawNumNodes c, n ∉ rawExits c → ∃ r ∈ rawNodeRules c, r.1 = n) ∧
    ((rawRetRules c).map Prod.fst).Nodup ∧
    (∀ r ∈ rawRetRules c, r.1.1 < (rawBoxLabels c).length ∧
      r.1.2 ∈ rawExits (comps.getD ((rawBoxLabels c).getD r.1.1 0) defaultRawComp) ∧
      rawDestWF c r.2.1 = true ∧ rawDestWF c r.2.2 = true) ∧
    (∀ b < (rawBoxLabels c).length,
      ∀ d ∈ rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp),
        ∃ r ∈ rawRetRules c, r.1 = (b, d)) := by
  simp only [rawCompWF, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, fun r hr => ⟨(h6 r hr).1.1.1, (h6 r hr).1.1.2, (h6 r hr).1.2,
      (h6 r hr).2⟩,
    fun n hn hne => (h7 n hn).resolve_left hne, h8,
    fun r hr => ⟨(h9 r hr).1.1.1, (h9 r hr).1.1.2, (h9 r hr).1.2, (h9 r hr).2⟩, h10⟩

theorem lookupNodeRule_wf {comps : List RawComponent} {c : RawComponent}
    (hc : rawCompWF comps c = true) {n : ℕ} (hn : n < rawNumNodes c) (hne : n ∉ rawExits c) :
    rawDestWF c (lookupNodeRule c n).1 = true ∧ rawDestWF c (lookupNodeRule c n).2 = true := by
  obtain ⟨-, -, -, -, -, hr_wf, hr_tot, -⟩ := rawCompWF_parts hc
  unfold lookupNodeRule
  cases hf : (rawNodeRules c).find? (fun r => decide (r.1 = n)) with
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    exact ⟨(hr_wf r hmem).2.2.1, (hr_wf r hmem).2.2.2⟩
  | none =>
    obtain ⟨r, hrm, hrn⟩ := hr_tot n hn hne
    have hno := List.find?_eq_none.mp hf r hrm
    rw [hrn] at hno; exact (hno (decide_eq_true rfl)).elim

theorem lookupRetRule_wf {comps : List RawComponent} {c : RawComponent}
    (hc : rawCompWF comps c = true) {b d : ℕ} (hb : b < (rawBoxLabels c).length)
    (hd : d ∈ rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)) :
    rawDestWF c (lookupRetRule c b d).1 = true ∧ rawDestWF c (lookupRetRule c b d).2 = true := by
  obtain ⟨-, -, -, -, -, -, -, -, hr_wf, hr_tot⟩ := rawCompWF_parts hc
  unfold lookupRetRule
  cases hf : (rawRetRules c).find? (fun r => decide (r.1 = (b, d))) with
  | some r =>
    have hmem := List.mem_of_find?_eq_some hf
    exact ⟨(hr_wf r hmem).2.2.1, (hr_wf r hmem).2.2.2⟩
  | none =>
    obtain ⟨r, hrm, hrbd⟩ := hr_tot b hb d hd
    have hno := List.find?_eq_none.mp hf r hrm
    rw [hrbd] at hno; exact (hno (decide_eq_true rfl)).elim

/-! ### 2. `RecArrivalGraphInstance`, `RecursiveArrivalInstance`, and Decision Languages -/

/-- A concrete, well-formed single-entry **Recursive Arrival graph** `G = (G¹, …, Gᵏ)` (`k ≥ 1`)
without any distinguished target exit (`Ex_1` may be empty; used by `SearchRecursiveArrival`,
`prob:search-recursive-arrival`, `local-rec-arrival.tex:363-366`). -/
@[ext]
structure RecArrivalGraphInstance where
  /-- Underlying raw component list `(G¹, …, Gᵏ)`. -/
  raw : List RawComponent
  /-- Well-formedness certificate (`k ≥ 1` and all components well-formed). -/
  wf : rawRecGraphWF raw = true

instance instDecidableEqRecArrivalGraphInstance : DecidableEq RecArrivalGraphInstance :=
  fun a b => decidable_of_iff (encList encRawComponent a.raw = encList encRawComponent b.raw)
    ((encList encRawComponent).injective.eq_iff.trans RecArrivalGraphInstance.ext_iff.symm)

/-- Canonical injective binary encoding of `RecArrivalGraphInstance`. -/
@[expose] def encRecArrivalGraph : RecArrivalGraphInstance ↪ List Bool where
  toFun G := encList encRawComponent G.raw
  inj' _ _ h := RecArrivalGraphInstance.ext ((encList encRawComponent).inj' h)

namespace RecArrivalGraphInstance

variable (G : RecArrivalGraphInstance)

/-- Number of components `k ≥ 1`. -/
@[expose] def numComps : ℕ := G.raw.length

theorem numComps_apply : G.numComps = G.raw.length := rfl

theorem numComps_pos : 0 < G.numComps := by
  have h := G.wf
  simp only [rawRecGraphWF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

instance instNeZeroNumComps : NeZero G.numComps := ⟨Nat.ne_of_gt G.numComps_pos⟩

/-- Raw component `G^l` (`l : Fin G.numComps`). -/
@[expose] def comp (l : Fin G.numComps) : RawComponent := G.raw[l.val]

theorem comp_eq_getD (l : Fin G.numComps) :
    G.raw.getD l.val defaultRawComp = G.comp l := by
  have hl : l.val < G.raw.length := l.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, comp]

theorem comp_wf (l : Fin G.numComps) : rawCompWF G.raw (G.comp l) = true := by
  have h := G.wf
  simp only [rawRecGraphWF, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 (G.comp l) (List.getElem_mem l.isLt)

theorem boxLabel_lt (l : Fin G.numComps) (b : Fin (rawBoxLabels (G.comp l)).length) :
    (rawBoxLabels (G.comp l))[b.val] < G.numComps :=
  (rawCompWF_parts (G.comp_wf l)).2.2.2.1 _ (List.getElem_mem b.isLt)

/-- Convert a well-formed `RawDest` of component `l` into a semantic destination vertex. -/
@[expose] def destOfRaw (l : Fin G.numComps) (dst : RawDest)
    (hd : rawDestWF (G.comp l) dst = true) :
    {v : CompVertex (fun j : Fin G.numComps => Fin (rawNumNodes (G.comp j)))
        (fun j => Fin (rawBoxLabels (G.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (G.comp j))[b.val], G.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (G.comp j)) l //
      v.IsDest ⟨rawEntry (G.comp l), (rawCompWF_parts (G.comp_wf l)).1⟩} :=
  if hb : dst.1 = true then
    ⟨.callPort ⟨dst.2, by simpa only [rawDestWF, hb, ↓reduceIte, decide_eq_true_eq] using hd⟩,
      trivial⟩
  else
    have hnd : dst.2 < rawNumNodes (G.comp l) ∧ dst.2 ≠ rawEntry (G.comp l) := by
      simpa only [rawDestWF, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hd
    ⟨.node ⟨dst.2, hnd.1⟩, fun h => hnd.2 (congrArg Fin.val h)⟩

theorem destOfRaw_apply (l : Fin G.numComps) (dst : RawDest)
    (hd : rawDestWF (G.comp l) dst = true) :
    G.destOfRaw l dst hd =
    if hb : dst.1 = true then
      ⟨.callPort ⟨dst.2, by simpa only [rawDestWF, hb, ↓reduceIte, decide_eq_true_eq] using hd⟩,
        trivial⟩
    else
      have hnd : dst.2 < rawNumNodes (G.comp l) ∧ dst.2 ≠ rawEntry (G.comp l) := by
        simpa only [rawDestWF, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hd
      ⟨.node ⟨dst.2, hnd.1⟩, fun h => hnd.2 (congrArg Fin.val h)⟩ := rfl

/-- Transition helper `(s^σ_l)(u)` used to define `G.toGraph`. -/
@[expose] def stepDestOfSource (σ : Bool) (l : Fin G.numComps)
    (u : {v : CompVertex (fun j : Fin G.numComps => Fin (rawNumNodes (G.comp j)))
        (fun j => Fin (rawBoxLabels (G.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (G.comp j))[b.val], G.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (G.comp j)) l // v.IsSource}) :
    {v : CompVertex (fun j : Fin G.numComps => Fin (rawNumNodes (G.comp j)))
        (fun j => Fin (rawBoxLabels (G.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (G.comp j))[b.val], G.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (G.comp j)) l //
      v.IsDest ⟨rawEntry (G.comp l), (rawCompWF_parts (G.comp_wf l)).1⟩} :=
  match u.1, u.2 with
  | .node n, hs =>
    have hne : n.val ∉ rawExits (G.comp l) :=
      fun hm => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    let hw := lookupNodeRule_wf (G.comp_wf l) n.isLt hne
    if σ then G.destOfRaw l (lookupNodeRule (G.comp l) n.val).2 hw.2
    else G.destOfRaw l (lookupNodeRule (G.comp l) n.val).1 hw.1
  | .callPort _, hs => hs.elim
  | .retPort b d, _ =>
    have hd_mem : d.1.val ∈ rawExits
        (G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp) := by
      have hbg : (rawBoxLabels (G.comp l)).getD b.val 0 = (rawBoxLabels (G.comp l))[b.val] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
      rw [hbg, G.comp_eq_getD ⟨(rawBoxLabels (G.comp l))[b.val], G.boxLabel_lt l b⟩]
      exact (Finset.mem_filter.mp d.2).2
    let hw := lookupRetRule_wf (G.comp_wf l) b.isLt hd_mem
    if σ then G.destOfRaw l (lookupRetRule (G.comp l) b.val d.1.val).2 hw.2
    else G.destOfRaw l (lookupRetRule (G.comp l) b.val d.1.val).1 hw.1

/-- Semantic `RecArrivalGraph G.numComps` represented by `G`. -/
@[expose] def toGraph : RecArrivalGraph G.numComps where
  Node l := Fin (rawNumNodes (G.comp l))
  Box l := Fin (rawBoxLabels (G.comp l)).length
  boxLabel l b := ⟨(rawBoxLabels (G.comp l))[b.val], G.boxLabel_lt l b⟩
  entry l := ⟨rawEntry (G.comp l), (rawCompWF_parts (G.comp_wf l)).1⟩
  exits l := Finset.univ.filter fun n => n.val ∈ rawExits (G.comp l)
  s0 := G.stepDestOfSource false
  s1 := G.stepDestOfSource true

theorem toGraph_entry (l : Fin G.numComps) :
    G.toGraph.entry l = ⟨rawEntry (G.comp l), (rawCompWF_parts (G.comp_wf l)).1⟩ := rfl

theorem toGraph_exits (l : Fin G.numComps) :
    G.toGraph.exits l = Finset.univ.filter fun n => n.val ∈ rawExits (G.comp l) := rfl

theorem toGraph_boxLabel (l : Fin G.numComps) (b : G.toGraph.Box l) :
    G.toGraph.boxLabel l b = ⟨(rawBoxLabels (G.comp l))[b.val], G.boxLabel_lt l b⟩ := rfl

theorem toGraph_s0 (l : Fin G.numComps) : G.toGraph.s0 l = G.stepDestOfSource false l := rfl

theorem toGraph_s1 (l : Fin G.numComps) : G.toGraph.s1 l = G.stepDestOfSource true l := rfl

theorem toGraph_s0_retPort (l : Fin G.numComps) (b : G.toGraph.Box l)
    (d : G.toGraph.ExitNode (G.toGraph.boxLabel l b)) :
    ∃ hwf, G.toGraph.s0 l ⟨.retPort b d, trivial⟩ =
      G.destOfRaw l (lookupRetRule (G.comp l) b.val d.1.val).1 hwf := by
  dsimp only [toGraph, stepDestOfSource]
  rw [ite_eq_right Bool.false_ne_true]
  exact ⟨_, rfl⟩

/-- Cardinality of `G.toGraph.exits l` equals `(rawExits (G.comp l)).length`. -/
theorem exits_card_eq (l : Fin G.numComps) :
    (G.toGraph.exits l).card = (rawExits (G.comp l)).length := by
  obtain ⟨-, hnd, hlt, -⟩ := rawCompWF_parts (G.comp_wf l)
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_bij (fun (n : Fin (rawNumNodes (G.comp l))) _ => n.val)
    (fun n hn => List.mem_toFinset.mpr (Finset.mem_filter.mp hn).2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun d hd => ⟨⟨d, hlt d (List.mem_toFinset.mp hd)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hd⟩, rfl⟩)

end RecArrivalGraphInstance

/-- A concrete, well-formed instance `(G = (G¹, …, Gᵏ), d)` (`d ∈ Ex_1`, `k ≥ 1`) of the
**Recursive Arrival** problem (`prob:loc:gen-local-term-refined`, `local-rec-arrival.tex:64-67`). -/
@[ext]
structure RecursiveArrivalInstance where
  /-- Underlying raw component list and target exit node. -/
  raw : RawRecInstance
  /-- Well-formedness certificate. -/
  wf : rawRecInstanceWF raw = true

instance instDecidableEqRecursiveArrivalInstance : DecidableEq RecursiveArrivalInstance :=
  fun a b => decidable_of_iff (encRawRecInstance a.raw = encRawRecInstance b.raw)
    (encRawRecInstance.injective.eq_iff.trans RecursiveArrivalInstance.ext_iff.symm)

/-- Canonical injective binary encoding of `RecursiveArrivalInstance`. -/
@[expose] def encRecursiveArrival : RecursiveArrivalInstance ↪ List Bool where
  toFun I := encRawRecInstance I.raw
  inj' _ _ h := RecursiveArrivalInstance.ext (encRawRecInstance.inj' h)

namespace RecursiveArrivalInstance

variable (I : RecursiveArrivalInstance)

/-- Underlying target-free Recursive Arrival graph `I.toGraphInst`. -/
@[expose] def toGraphInst : RecArrivalGraphInstance where
  raw := I.raw.1
  wf := rawRecGraphWF_of_rawRecInstanceWF I.wf

/-- Number of components `k ≥ 1`. -/
abbrev numComps : ℕ := I.toGraphInst.numComps
theorem numComps_apply : I.numComps = I.raw.1.length := rfl
theorem numComps_pos : 0 < I.numComps := I.toGraphInst.numComps_pos
instance instNeZeroNumComps : NeZero I.numComps := I.toGraphInst.instNeZeroNumComps
/-- Raw component `G^l`. -/
abbrev comp (l : Fin I.numComps) : RawComponent := I.toGraphInst.comp l
theorem comp_eq_getD (l : Fin I.numComps) : I.raw.1.getD l.val defaultRawComp = I.comp l :=
  I.toGraphInst.comp_eq_getD l
theorem comp_wf (l : Fin I.numComps) : rawCompWF I.raw.1 (I.comp l) = true :=
  I.toGraphInst.comp_wf l
theorem boxLabel_lt (l : Fin I.numComps) (b : Fin (rawBoxLabels (I.comp l)).length) :
    (rawBoxLabels (I.comp l))[b.val] < I.numComps := I.toGraphInst.boxLabel_lt l b
/-- Destination vertex from raw destination. -/
abbrev destOfRaw := I.toGraphInst.destOfRaw
/-- Transition helper `(s^σ_l)(u)` used by `I.toGraph`. -/
abbrev stepDestOfSource := I.toGraphInst.stepDestOfSource
/-- Semantic `RecArrivalGraph I.numComps` represented by `I`. -/
abbrev toGraph : RecArrivalGraph I.numComps := I.toGraphInst.toGraph
theorem toGraph_entry (l : Fin I.numComps) :
    I.toGraph.entry l = ⟨rawEntry (I.comp l), (rawCompWF_parts (I.comp_wf l)).1⟩ := rfl
theorem toGraph_exits (l : Fin I.numComps) :
    I.toGraph.exits l = Finset.univ.filter fun n => n.val ∈ rawExits (I.comp l) := rfl
theorem toGraph_boxLabel (l : Fin I.numComps) (b : I.toGraph.Box l) :
    I.toGraph.boxLabel l b = I.toGraphInst.toGraph.boxLabel l b := rfl
theorem toGraph_s0 (l : Fin I.numComps) : I.toGraph.s0 l = I.stepDestOfSource false l := rfl
theorem toGraph_s1 (l : Fin I.numComps) : I.toGraph.s1 l = I.stepDestOfSource true l := rfl
theorem toGraph_s0_retPort (l : Fin I.numComps) (b : I.toGraph.Box l)
    (d : I.toGraph.ExitNode (I.toGraph.boxLabel l b)) :
    ∃ hwf, I.toGraph.s0 l ⟨.retPort b d, trivial⟩ =
      I.destOfRaw l (lookupRetRule (I.comp l) b.val d.1.val).1 hwf :=
  I.toGraphInst.toGraph_s0_retPort l b d
theorem exits_card_eq (l : Fin I.numComps) :
    (I.toGraph.exits l).card = (rawExits (I.comp l)).length := I.toGraphInst.exits_card_eq l

/-- Target exit node `d ∈ Ex_1` of component `G¹` (`0 : Fin I.numComps`). -/
@[expose] def targetExit : I.toGraph.ExitNode 0 := by
  have h := I.wf
  simp only [rawRecInstanceWF, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : I.raw.2 ∈ rawExits (I.comp 0) := by
    have hc0 := I.comp_eq_getD 0; rw [Fin.val_zero] at hc0; rw [← hc0]; exact h.1.2
  have hlt : I.raw.2 < rawNumNodes (I.comp 0) :=
    (rawCompWF_parts (I.comp_wf 0)).2.2.1 _ hmem
  exact ⟨⟨I.raw.2, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩

/-- An instance is a **2-exit Recursive Arrival** instance if `|Ex_l| = 2` for every component
`G^l` (`local-rec-arrival.tex:89-93`). -/
@[expose] def IsTwoExit : Prop :=
  ∀ l : Fin I.numComps, (I.toGraph.exits l).card = 2

theorem isTwoExit_iff :
    I.IsTwoExit ↔
    ∀ l : Fin I.numComps, (I.toGraph.exits l).card = 2 := Iff.rfl

end RecursiveArrivalInstance

/-- **Problem `Recursive Arrival` (`prob:loc:gen-local-term-refined`,
`local-rec-arrival.tex:64-67`):** given a single-entry Recursive Arrival graph `G = (G¹, …, Gᵏ)`
and target exit `d ∈ Ex_1`, decide whether the local-semantics run starting at `(ε, (o_1, q⁰_1))`
terminates at `(ε, (d, q))` for some `q ∈ Q_1`. -/
@[expose, nolint defsWithUnderscore] def RecursiveArrival : Set RecursiveArrivalInstance :=
  {I | I.toGraph.TerminatesAt I.targetExit.1}

/-- **Problem `2-exit Recursive Arrival` (`local-rec-arrival.tex:89-93`):** restriction of
`Recursive Arrival` to instances in which every component has exactly two exit nodes (`|Ex_l| = 2`,
corresponding to `⊤` and `⊥`). -/
@[expose, nolint defsWithUnderscore] def TwoExitRecursiveArrival : Set RecursiveArrivalInstance :=
  {I | I.IsTwoExit ∧ I ∈ RecursiveArrival}

theorem twoExitRecursiveArrival_eq :
    TwoExitRecursiveArrival =
    {I | I.IsTwoExit ∧ I ∈ RecursiveArrival} := rfl

/-! ### 3. Canonical Vertex/Edge Lists, Fixed-Width Flow Bit-Encoding,
  and `SearchRecursiveArrival` -/

/-- Raw vertex representation `(tag, (a, b))`: `(0, (n, 0))` for `.node n`, `(1, (b, 0))` for
`.callPort b`, `(2, (b, d))` for `.retPort b d`. -/
@[nolint defsWithUnderscore] abbrev RawVert : Type := ℕ × (ℕ × ℕ)

/-- Raw component edge `(u, w)`. -/
@[nolint defsWithUnderscore] abbrev RawEdge : Type := RawVert × RawVert

/-- Raw global flow edge `(l, (u, w))` across all components. -/
@[nolint defsWithUnderscore] abbrev RawGlobalEdge : Type := ℕ × RawEdge

/-- Convert a `RawDest` to a `RawVert`. -/
@[expose, nolint defsWithUnderscore] def rawDestToVert (dst : RawDest) : RawVert :=
  if dst.1 then (1, (dst.2, 0)) else (0, (dst.2, 0))

theorem rawDestToVert_apply (dst : RawDest) :
    rawDestToVert dst =
    if dst.1 then (1, (dst.2, 0)) else (0, (dst.2, 0)) := rfl

/-- Canonical duplicate-free enumeration of all vertices `V_l` of raw component `l`. -/
@[expose] def rawVertList (comps : List RawComponent) (l : ℕ) : List RawVert :=
  let c := comps.getD l defaultRawComp
  ((List.range (rawNumNodes c)).map fun n => (0, (n, 0))) ++
  ((List.range (rawBoxLabels c).length).map fun b => (1, (b, 0))) ++
  ((List.range (rawBoxLabels c).length).flatMap fun b =>
    (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).map fun d => (2, (b, d)))

theorem rawVertList_apply (comps : List RawComponent) (l : ℕ) :
    rawVertList comps l =
    let c := comps.getD l defaultRawComp
    ((List.range (rawNumNodes c)).map fun n => (0, (n, 0))) ++
    ((List.range (rawBoxLabels c).length).map fun b => (1, (b, 0))) ++
    ((List.range (rawBoxLabels c).length).flatMap fun b =>
      (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).map fun d => (2, (b,
        d))) := rfl

/-- Ordered edge emission for raw component `l` (deduplicated into `rawCompEdges`). -/
@[expose] def rawCompEdgesPre (comps : List RawComponent) (l : ℕ) : List RawEdge :=
  let c := comps.getD l defaultRawComp
  let nodeE := ((List.range (rawNumNodes c)).filter fun n => decide (n ∉ rawExits c)).flatMap
    fun n =>
      let p := lookupNodeRule c n
      let e0 : RawEdge := ((0, (n, 0)), rawDestToVert p.1)
      let e1 : RawEdge := ((0, (n, 0)), rawDestToVert p.2)
      if e0 = e1 then [e0] else [e0, e1]
  let retE := (List.range (rawBoxLabels c).length).flatMap fun b =>
    (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).flatMap fun d =>
      let p := lookupRetRule c b d
      let e0 : RawEdge := ((2, (b, d)), rawDestToVert p.1)
      let e1 : RawEdge := ((2, (b, d)), rawDestToVert p.2)
      if e0 = e1 then [e0] else [e0, e1]
  let boxE := (List.range (rawBoxLabels c).length).flatMap fun b =>
    (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).map fun d =>
      ((1, (b, 0)), (2, (b, d)))
  nodeE ++ retE ++ boxE

/-- Canonical duplicate-free enumeration of `E_l ∪ F_l` for component `l` (notice distinct sources
and distinct boxes never share outgoing edges, and parallel `s⁰ = s¹` edges are already merged!). -/
@[nolint defsWithUnderscore] abbrev rawCompEdges (comps : List RawComponent)
    (l : ℕ) : List RawEdge := rawCompEdgesPre comps l

/-- Canonical duplicate-free enumeration of `⨆_{l ∈ [k]} (E_l ∪ F_l)`. -/
@[expose] def rawAllEdges (comps : List RawComponent) : List RawGlobalEdge :=
  (List.range comps.length).flatMap fun l => (rawCompEdges comps l).map fun e => (l, e)

theorem rawAllEdges_apply (comps : List RawComponent) :
    rawAllEdges comps =
    (List.range comps.length).flatMap fun l => (rawCompEdges comps l).map fun e => (l, e) := rfl

/-- Maximum component vertex count `max_{l < |comps|} |V_l|`. -/
@[expose, nolint defsWithUnderscore] def rawMaxVerts (comps : List RawComponent) : ℕ :=
  (List.range comps.length).foldl (fun acc l => max acc (rawVertList comps l).length) 0

/-- Fixed binary bit-width `2 * max_l |V_l| + 2` per flow coordinate (strictly accommodating
`N = 2 ^ (2 * max_l |V_l|) + 1 < 2 ^ (2 * max_l |V_l| + 2)`). -/
@[expose, nolint defsWithUnderscore] def rawCoordBits (comps : List RawComponent) : ℕ :=
  2 * rawMaxVerts comps + 2

/-- Total bit-width `|rawAllEdges comps| · rawCoordBits comps` of an encoded recursive flow tuple
`X ∈ ℱ^N`. -/
@[expose, nolint defsWithUnderscore] def rawFlowBitWidth (comps : List RawComponent) : ℕ :=
  (rawAllEdges comps).length * rawCoordBits comps

theorem rawFlowBitWidth_apply (comps : List RawComponent) :
    rawFlowBitWidth comps =
    (rawAllEdges comps).length * rawCoordBits comps := rfl

/-- Fixed-width `W`-bit LSB-first binary encoding of `n : ℕ`. -/
@[expose, nolint defsWithUnderscore] def natToFixedBits (W n : ℕ) : List Bool :=
  (List.range W).map fun i => n.testBit i

/-- Value of an LSB-first binary bitstring `∑_{i < |bs|} bs[i] · 2^i`. -/
@[expose, nolint defsWithUnderscore] def fixedBitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * fixedBitsToNat bs

@[simp] theorem fixedBitsToNat_nil : fixedBitsToNat [] = 0 := rfl

theorem fixedBitsToNat_cons (b : Bool) (bs : List Bool) :
    fixedBitsToNat (b :: bs) = (if b then 1 else 0) + 2 * fixedBitsToNat bs := rfl

@[simp]
theorem length_natToFixedBits (W n : ℕ) : (natToFixedBits W n).length = W := by
  simp only [natToFixedBits, List.length_map, List.length_range]

@[simp]
theorem natToFixedBits_zero (W : ℕ) : natToFixedBits W 0 = List.replicate W false := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [natToFixedBits]

theorem fixedBitsToNat_lt (bs : List Bool) : fixedBitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [fixedBitsToNat]
  | cons b bs ih =>
    simp only [fixedBitsToNat, List.length_cons, pow_succ]
    cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;> omega

theorem fixedBitsToNat_replicate_false (W : ℕ) :
    fixedBitsToNat (List.replicate W false) = 0 := by
  induction W with
  | zero => rfl
  | succ W ih => simp [List.replicate_succ, fixedBitsToNat, ih]

theorem fixedBitsToNat_append_replicate_false (bs : List Bool) (m : ℕ) :
    fixedBitsToNat (bs ++ List.replicate m false) = fixedBitsToNat bs := by
  induction bs with
  | nil => simp [fixedBitsToNat, fixedBitsToNat_replicate_false]
  | cons b bs ih => simp [fixedBitsToNat, ih]

theorem fixedBitsToNat_natToFixedBits (W n : ℕ) (hn : n < 2 ^ W) :
    fixedBitsToNat (natToFixedBits W n) = n := by
  induction W generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this; rfl
  | succ W ih =>
    have hcons : natToFixedBits (W + 1) n = decide (n % 2 = 1) :: natToFixedBits W (n / 2) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rcases i with _ | i
        · simp [natToFixedBits, Nat.testBit_zero]
        · simp [natToFixedBits, Nat.testBit_succ]
    rw [hcons, fixedBitsToNat, ih (n / 2) (by rw [pow_succ] at hn; omega)]
    by_cases hodd : n % 2 = 1
    · simp only [decide_eq_true hodd, ↓reduceIte]; omega
    · simp only [decide_eq_false hodd, Bool.false_eq_true, ↓reduceIte]; omega

theorem natToFixedBits_fixedBitsToNat (bs : List Bool) :
    natToFixedBits bs.length (fixedBitsToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rcases i with _ | i
      · simp only [natToFixedBits, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
          fixedBitsToNat, Nat.testBit_zero]
        cases b <;> simp
      · simp only [natToFixedBits, List.getElem_map, List.getElem_range, List.getElem_cons_succ,
          fixedBitsToNat, Nat.testBit_succ]
        have hdiv : ((if b then 1 else 0) + 2 * fixedBitsToNat bs) / 2 = fixedBitsToNat bs := by
          cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
            omega
        rw [hdiv]
        have := congrArg (fun l => l[i]?) ih
        simp only [length_natToFixedBits, List.length_cons] at h1
        have hi : i < bs.length := by omega
        simp only [natToFixedBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
          List.getElem?_eq_getElem hi, Option.some.injEq] at this
        exact this

/-- Extract the `idx`-th `W`-bit slice from a packed bitstring `w` and decode it as a `ℕ`. -/
@[expose, nolint defsWithUnderscore] def readFlowSlice (W : ℕ) (w : List Bool) (idx : ℕ) : ℕ :=
  fixedBitsToNat ((w.drop (idx * W)).take W)

/-- Lookup the flow value assigned to raw edge `(l, e)` by packed bitstring `w`. -/
@[expose, nolint defsWithUnderscore] def lookupPackedFlow (comps : List RawComponent)
    (w : List Bool) (l : ℕ) (e : RawEdge) : ℕ :=
  match (rawAllEdges comps).findIdx? (fun ge => decide (ge = (l, e))) with
  | some idx => readFlowSlice (rawCoordBits comps) w idx
  | none => 0

theorem lookupPackedFlow_apply (comps : List RawComponent) (w : List Bool) (l : ℕ)
    (e : RawEdge) :
    lookupPackedFlow comps w l e =
    match (rawAllEdges comps).findIdx? (fun ge => decide (ge = (l, e))) with
    | some idx => readFlowSlice (rawCoordBits comps) w idx
    | none => 0 := rfl

namespace RecArrivalGraphInstance

variable (G : RecArrivalGraphInstance)

/-- Convert a semantic vertex `v : G.toGraph.Vertex l` to its canonical `RawVert`. -/
@[expose] def vertToRaw {l : Fin G.numComps} : G.toGraph.Vertex l → RawVert
  | .node n => (0, (n.val, 0))
  | .callPort b => (1, (b.val, 0))
  | .retPort b d => (2, (b.val, d.1.val))

theorem vertToRaw_node {l : Fin G.numComps} (n : G.toGraph.Node l) :
    G.vertToRaw (.node n) = (0, (n.val, 0)) := rfl

theorem vertToRaw_callPort {l : Fin G.numComps} (b : G.toGraph.Box l) :
    G.vertToRaw (.callPort b) = (1, (b.val, 0)) := rfl

theorem vertToRaw_retPort {l : Fin G.numComps} (b : G.toGraph.Box l)
    (d : G.toGraph.ExitNode (G.toGraph.boxLabel l b)) :
    G.vertToRaw (.retPort b d) = (2, (b.val, d.1.val)) := rfl

theorem vertToRaw_injective (l : Fin G.numComps) :
    Function.Injective (G.vertToRaw (l := l)) := by
  intro u w h
  cases u <;> cases w <;> simp only [vertToRaw, Prod.mk.injEq, and_true] at h
  · exact congrArg CompVertex.node (Fin.ext h.2)
  · omega
  · omega
  · omega
  · exact congrArg CompVertex.callPort (Fin.ext h.2)
  · omega
  · omega
  · omega
  · obtain ⟨-, rfl_b, rfl_d⟩ := h
    have hb : _ = _ := Fin.ext rfl_b
    subst hb
    exact congrArg (CompVertex.retPort _) (Subtype.ext (Fin.ext rfl_d))

/-- Convert a semantic edge `e : Vertex l × Vertex l` to its canonical `RawEdge`. -/
@[expose] def edgeToRaw {l : Fin G.numComps} (e : G.toGraph.Vertex l × G.toGraph.Vertex l) :
    RawEdge :=
  (G.vertToRaw e.1, G.vertToRaw e.2)

theorem edgeToRaw_apply {l : Fin G.numComps} (e : G.toGraph.Vertex l × G.toGraph.Vertex l) :
    G.edgeToRaw e =
    (G.vertToRaw e.1, G.vertToRaw e.2) := rfl

theorem edgeToRaw_injective (l : Fin G.numComps) :
    Function.Injective (G.edgeToRaw (l := l)) := fun _ _ h =>
  Prod.ext (G.vertToRaw_injective l (Prod.mk.inj h).1) (G.vertToRaw_injective l (Prod.mk.inj h).2)

theorem vertToRaw_destOfRaw {l : Fin G.numComps} {dst : RawDest}
    (hd : rawDestWF (G.comp l) dst = true) :
    G.vertToRaw (G.destOfRaw l dst hd).1 = rawDestToVert dst := by
  unfold destOfRaw rawDestToVert
  by_cases hb : dst.1 = true
  · simp only [hb, ↓reduceDIte, ↓reduceIte, vertToRaw]
  · simp only [hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, vertToRaw]

/-- `rawVertList G.raw l.val` is duplicate-free and has exact length `|V_l|`. -/
theorem rawVertList_nodup_and_card (l : Fin G.numComps) :
    (rawVertList G.raw l.val).Nodup ∧
      (rawVertList G.raw l.val).length = Fintype.card (G.toGraph.Vertex l) := by
  have hget : G.raw.getD l.val defaultRawComp = G.comp l := G.comp_eq_getD l
  have hbox_ex : ∀ b : Fin (rawBoxLabels (G.comp l)).length,
      G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp =
        G.comp (G.toGraph.boxLabel l b) := by
    intro b
    have hbg : (rawBoxLabels (G.comp l)).getD b.val 0 = (rawBoxLabels (G.comp l))[b.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    rw [hbg]; exact G.comp_eq_getD (G.toGraph.boxLabel l b)
  have hnd : (rawVertList G.raw l.val).Nodup := by
    unfold rawVertList
    rw [hget, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) List.nodup_range,
        List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) List.nodup_range,
        fun x hx y hy hxy => ?_⟩, ?_, fun x hx y hy hxy => ?_⟩
    · simp only [List.mem_map] at hx hy
      obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, rfl⟩ := hy; simp at hxy
    · rw [List.nodup_flatMap]
      refine ⟨fun b hb => ?_, List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
      · have hbl : b < (rawBoxLabels (G.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩]
        exact List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
          (rawCompWF_parts (G.comp_wf _)).2.1
      · simp only [List.mem_map] at hx hy
        obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, heq⟩ := hy
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
      obtain ⟨_, -, _, -, rfl⟩ := hy
      rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp at hxy
  have hmem_iff : ∀ rv : RawVert,
      rv ∈ rawVertList G.raw l.val ↔ ∃ v : G.toGraph.Vertex l, G.vertToRaw v = rv := by
    intro rv
    unfold rawVertList
    rw [hget]
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    constructor
    · rintro ((⟨n, hn, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, d, hd, rfl⟩)
      · exact ⟨.node ⟨n, hn⟩, rfl⟩
      · exact ⟨.callPort ⟨b, hb⟩, rfl⟩
      · rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl : d < rawNumNodes (G.comp (G.toGraph.boxLabel l ⟨b, hb⟩)) :=
          (rawCompWF_parts (G.comp_wf _)).2.2.1 d hd
        exact ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      cases v with
      | node n => exact .inl (.inl ⟨n.val, n.isLt, rfl⟩)
      | callPort b => exact .inl (.inr ⟨b.val, b.isLt, rfl⟩)
      | retPort b d =>
        refine .inr ⟨b.val, b.isLt, d.1.val, ?_, rfl⟩
        rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2
  refine ⟨hnd, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd]
  have hfs : (rawVertList G.raw l.val).toFinset = Finset.univ.image (G.vertToRaw (l := l)) := by
    ext rv; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, hmem_iff]
  rw [hfs, Finset.card_image_of_injective _ (G.vertToRaw_injective l), Finset.card_univ]

theorem rawMaxVerts_eq : rawMaxVerts G.raw = G.toGraph.maxVertexCard := by
  have hfold : ∀ (xs : List ℕ) (acc : ℕ),
      xs.foldl (fun a l => max a (rawVertList G.raw l).length) acc =
        acc ∨ ∃ l ∈ xs, xs.foldl (fun a l => max a (rawVertList G.raw l).length) acc =
          (rawVertList G.raw l).length := by
    intro xs
    induction xs with
    | nil => intro acc; exact .inl rfl
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      rcases ih (max acc (rawVertList G.raw x).length) with h | ⟨l, hl, heq⟩
      · rw [h]
        rcases max_choice acc (rawVertList G.raw x).length with h1 | h2
        · exact .inl h1
        · exact .inr ⟨x, List.mem_cons_self, h2⟩
      · exact .inr ⟨l, List.mem_cons_of_mem x hl, heq⟩
  have hge : ∀ (xs : List ℕ) (acc : ℕ),
      acc ≤ xs.foldl (fun a l => max a (rawVertList G.raw l).length) acc ∧
      ∀ l ∈ xs, (rawVertList G.raw l).length ≤
        xs.foldl (fun a l => max a (rawVertList G.raw l).length) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc (rawVertList G.raw x).length)
      refine ⟨(le_max_left _ _).trans h1, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 l hmem
  apply le_antisymm
  · rcases hfold (List.range G.raw.length) 0 with h0 | ⟨l, hl, heq⟩
    · change rawMaxVerts G.raw ≤ _; rw [rawMaxVerts, h0]; exact Nat.zero_le _
    · change rawMaxVerts G.raw ≤ _; rw [rawMaxVerts, heq]
      have hll : l < G.numComps := List.mem_range.mp hl
      rw [(G.rawVertList_nodup_and_card ⟨l, hll⟩).2]
      exact Finset.le_sup' (fun j : Fin G.numComps => Fintype.card (G.toGraph.Vertex j))
        (Finset.mem_univ ⟨l, hll⟩)
  · apply Finset.sup'_le
    intro l _
    rw [← (G.rawVertList_nodup_and_card l).2]
    exact (hge (List.range G.raw.length) 0).2 l.val (List.mem_range.mpr l.isLt)

/-- `rawCompEdges G.raw l.val` is duplicate-free and enumerates `G.toGraph.flowEdges l` via
`edgeToRaw`. -/
theorem rawCompEdges_spec (l : Fin G.numComps) :
    (rawCompEdges G.raw l.val).Nodup ∧
      ∀ re : RawEdge, re ∈ rawCompEdges G.raw l.val ↔
        ∃ e ∈ G.toGraph.flowEdges l, G.edgeToRaw e = re := by
  have hget : G.raw.getD l.val defaultRawComp = G.comp l := G.comp_eq_getD l
  have hbox_ex : ∀ b : Fin (rawBoxLabels (G.comp l)).length,
      G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp =
        G.comp (G.toGraph.boxLabel l b) := by
    intro b
    have hbg : (rawBoxLabels (G.comp l)).getD b.val 0 = (rawBoxLabels (G.comp l))[b.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    rw [hbg]; exact G.comp_eq_getD (G.toGraph.boxLabel l b)
  have hpair_nd : ∀ e0 e1 : RawEdge, (if e0 = e1 then [e0] else [e0, e1]).Nodup := by
    intro e0 e1; split_ifs with h
    · exact List.nodup_singleton e0
    · exact List.nodup_cons.mpr
        ⟨fun hm => h (List.mem_singleton.mp hm), List.nodup_singleton e1⟩
  have hpair_mem : ∀ x e0 e1 : RawEdge, x ∈ (if e0 = e1 then [e0] else [e0, e1]) ↔
      x = e0 ∨ x = e1 := by
    intro x e0 e1; split_ifs with h <;> simp [h]
  refine ⟨?_, fun re => ?_⟩
  · unfold rawCompEdges rawCompEdgesPre
    rw [hget, List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, fun x hx y hy hxy => ?_⟩, ?_, fun x hx y hy hxy => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun _ _ => hpair_nd _ _,
        List.Pairwise.imp (fun hne x hx hy => ?_) (List.nodup_range.filter _)⟩
      rw [hpair_mem] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with heq | heq <;>
        exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).1
    · rw [List.nodup_flatMap]
      refine ⟨fun b hb => ?_,
        List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
      · have hbl : b < (rawBoxLabels (G.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩, List.nodup_flatMap]
        refine ⟨fun _ _ => hpair_nd _ _,
          List.Pairwise.imp (fun hne x hx hy => ?_) (rawCompWF_parts (G.comp_wf _)).2.1⟩
        rw [hpair_mem] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with heq | heq <;>
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).2
      · simp only [List.mem_flatMap, hpair_mem] at hx hy
        obtain ⟨_, -, rfl | rfl⟩ := hx <;> obtain ⟨_, -, heq | heq⟩ := hy <;>
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).1
    · simp only [List.mem_flatMap, hpair_mem] at hx hy
      obtain ⟨_, -, rfl | rfl⟩ := hx <;> obtain ⟨_, -, _, -, rfl | rfl⟩ := hy <;> simp at hxy
    · rw [List.nodup_flatMap]
      refine ⟨fun b hb => ?_,
        List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
      · have hbl : b < (rawBoxLabels (G.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩]
        exact List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
          (rawCompWF_parts (G.comp_wf _)).2.1
      · simp only [List.mem_map] at hx hy
        obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, heq⟩ := hy
        exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).1.symm
    · simp only [List.mem_append, List.mem_flatMap, List.mem_map, hpair_mem] at hx hy
      obtain ⟨_, -, _, -, rfl⟩ := hy
      rcases hx with ⟨_, -, rfl | rfl⟩ | ⟨_, -, _, -, rfl | rfl⟩ <;> simp at hxy
  · unfold rawCompEdges rawCompEdgesPre
    rw [hget]
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map, hpair_mem]
    constructor
    · rintro ((⟨n, ⟨hn, hne⟩, rfl | rfl⟩ | ⟨b, hb, d, hd, rfl | rfl⟩) | ⟨b, hb, d, hd, rfl⟩)
      · let u : G.toGraph.Source l :=
          ⟨.node ⟨n, hn⟩, fun hm => hne (Finset.mem_filter.mp hm).2⟩
        exact ⟨(u.1, (G.toGraph.s0 l u).1), G.toGraph.s0_mem_flowEdges l u,
          Prod.ext rfl (G.vertToRaw_destOfRaw (lookupNodeRule_wf (G.comp_wf l) hn hne).1)⟩
      · let u : G.toGraph.Source l :=
          ⟨.node ⟨n, hn⟩, fun hm => hne (Finset.mem_filter.mp hm).2⟩
        exact ⟨(u.1, (G.toGraph.s1 l u).1), G.toGraph.s1_mem_flowEdges l u,
          Prod.ext rfl (G.vertToRaw_destOfRaw (lookupNodeRule_wf (G.comp_wf l) hn hne).2)⟩
      · have hd' := hd; rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (G.comp_wf _)).2.2.1 d hd
        let u : G.toGraph.Source l :=
          ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, trivial⟩
        exact ⟨(u.1, (G.toGraph.s0 l u).1), G.toGraph.s0_mem_flowEdges l u,
          Prod.ext rfl (G.vertToRaw_destOfRaw (lookupRetRule_wf (G.comp_wf l) hb hd').1)⟩
      · have hd' := hd; rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (G.comp_wf _)).2.2.1 d hd
        let u : G.toGraph.Source l :=
          ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, trivial⟩
        exact ⟨(u.1, (G.toGraph.s1 l u).1), G.toGraph.s1_mem_flowEdges l u,
          Prod.ext rfl (G.vertToRaw_destOfRaw (lookupRetRule_wf (G.comp_wf l) hb hd').2)⟩
      · rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (G.comp_wf _)).2.2.1 d hd
        let dn : G.toGraph.ExitNode (G.toGraph.boxLabel l ⟨b, hb⟩) :=
          ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        exact ⟨(.callPort ⟨b, hb⟩, .retPort ⟨b, hb⟩ dn),
          G.toGraph.boxEdge_mem_flowEdges l ⟨b, hb⟩ dn, rfl⟩
    · rintro ⟨e, he, rfl⟩
      rcases G.toGraph.mem_flowEdges_iff.mp he with hi | hp
      · obtain ⟨⟨uv, huv⟩, rfl | rfl⟩ := G.toGraph.mem_internalEdges_iff.mp hi
        · cases uv with
          | node n =>
            have hne : n.val ∉ rawExits (G.comp l) :=
              fun hm => huv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact .inl (.inl ⟨n.val, ⟨n.isLt, hne⟩,
              .inl (Prod.ext rfl
                (G.vertToRaw_destOfRaw (lookupNodeRule_wf (G.comp_wf l) n.isLt hne).1))⟩)
          | callPort _ => exact huv.elim
          | retPort b d =>
            have hd' : d.1.val ∈ rawExits
                (G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp) := by
              rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2
            exact .inl (.inr ⟨b.val, b.isLt, d.1.val, hd',
              .inl (Prod.ext rfl
                (G.vertToRaw_destOfRaw (lookupRetRule_wf (G.comp_wf l) b.isLt hd').1))⟩)
        · cases uv with
          | node n =>
            have hne : n.val ∉ rawExits (G.comp l) :=
              fun hm => huv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact .inl (.inl ⟨n.val, ⟨n.isLt, hne⟩,
              .inr (Prod.ext rfl
                (G.vertToRaw_destOfRaw (lookupNodeRule_wf (G.comp_wf l) n.isLt hne).2))⟩)
          | callPort _ => exact huv.elim
          | retPort b d =>
            have hd' : d.1.val ∈ rawExits
                (G.raw.getD ((rawBoxLabels (G.comp l)).getD b.val 0) defaultRawComp) := by
              rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2
            exact .inl (.inr ⟨b.val, b.isLt, d.1.val, hd',
              .inr (Prod.ext rfl
                (G.vertToRaw_destOfRaw (lookupRetRule_wf (G.comp_wf l) b.isLt hd').2))⟩)
      · obtain ⟨b, d, rfl⟩ := G.toGraph.mem_potentialEdges_iff.mp hp
        refine .inr ⟨b.val, b.isLt, d.1.val, ?_, rfl⟩
        rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2

theorem rawAllEdges_nodup : (rawAllEdges G.raw).Nodup := by
  unfold rawAllEdges
  rw [List.nodup_flatMap]
  refine ⟨fun l hl => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      (G.rawCompEdges_spec ⟨l, List.mem_range.mp hl⟩).1,
    List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
  simp only [List.mem_map] at hx hy
  obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, heq⟩ := hy
  exact hne (Prod.mk.inj heq).1.symm

/-- Bit-width `2 * max_l |V_l| + 2` of each flow coordinate on `G`. -/
@[expose] def coordBits : ℕ := rawCoordBits G.raw

theorem coordBits_apply :
    G.coordBits = rawCoordBits G.raw := rfl

/-- Total packed flow bit-width `|rawAllEdges| · coordBits` of `G`. -/
@[expose] def flowBitWidth : ℕ := rawFlowBitWidth G.raw

theorem flowBitWidth_apply :
    G.flowBitWidth = rawFlowBitWidth G.raw := rfl

theorem maxFlowBound_lt_two_pow_coordBits :
    G.toGraph.maxFlowBound < 2 ^ G.coordBits := by
  simp only [coordBits, rawCoordBits, G.rawMaxVerts_eq, RecArrivalGraph.maxFlowBound_eq, pow_add]
  have : 1 ≤ 2 ^ (2 * G.toGraph.maxVertexCard) := Nat.one_le_two_pow
  omega

/-- Look up the semantic coordinate of a `RawGlobalEdge` in `X : G.toGraph.RecFlow`. -/
@[expose] noncomputable def evalGlobalEdge (X : G.toGraph.RecFlow) (ge : RawGlobalEdge) : ℕ :=
  by classical exact
    if hl : ge.1 < G.numComps then
      if hex : ∃ e ∈ G.toGraph.flowEdges ⟨ge.1, hl⟩, G.edgeToRaw e = ge.2 then
        (X ⟨ge.1, hl⟩) hex.choose
      else 0
    else 0

theorem evalGlobalEdge_apply (X : G.toGraph.RecFlow) (ge : RawGlobalEdge) :
    G.evalGlobalEdge X ge =
    by classical exact
      if hl : ge.1 < G.numComps then
        if hex : ∃ e ∈ G.toGraph.flowEdges ⟨ge.1, hl⟩, G.edgeToRaw e = ge.2 then
          (X ⟨ge.1, hl⟩) hex.choose
        else 0
      else 0 := rfl

/-- Pack a recursive flow tuple `X : G.toGraph.RecFlow` into a fixed-width bitstring of length
`G.flowBitWidth` (`local-rec-arrival.tex:347`). -/
@[expose] noncomputable def encodeFlow (X : G.toGraph.RecFlow) : List Bool :=
  (rawAllEdges G.raw).flatMap fun ge => natToFixedBits G.coordBits (G.evalGlobalEdge X ge)

/-- Unpack any bitstring `w : List Bool` into a semantic flow tuple `G.toGraph.RecFlow` (supported
on `flowEdges`). -/
@[expose] def unpackFlow (w : List Bool) : G.toGraph.RecFlow :=
  fun l e =>
    if e ∈ G.toGraph.flowEdges l then lookupPackedFlow G.raw w l.val (G.edgeToRaw e) else 0

theorem unpackFlow_apply (w : List Bool) :
    G.unpackFlow w =
    fun l e =>
      if e ∈ G.toGraph.flowEdges l then lookupPackedFlow G.raw w l.val (G.edgeToRaw e) else 0 :=
        rfl

/-- Exact validation of packed `ℱ^N` bitstrings: length equals `G.flowBitWidth` and every
`G.coordBits`-bit slice represents a natural number `≤ G.toGraph.maxFlowBound`. -/
@[expose] def isValidFlowBits (w : List Bool) : Bool :=
  decide (w.length = G.flowBitWidth) &&
  (List.range (rawAllEdges G.raw).length).all fun idx =>
    decide (readFlowSlice G.coordBits w idx ≤ G.toGraph.maxFlowBound)

theorem isValidFlowBits_apply (w : List Bool) :
    G.isValidFlowBits w = (
    decide (w.length = G.flowBitWidth) &&
    (List.range (rawAllEdges G.raw).length).all fun idx =>
      decide (readFlowSlice G.coordBits w idx ≤ G.toGraph.maxFlowBound)) := rfl

private theorem flatMap_fixed_slice {α : Type*} (W : ℕ) (f : α → List Bool)
    (hf : ∀ a, (f a).length = W) :
    ∀ (xs : List α) (idx : ℕ) (h : idx < xs.length),
      (((xs.flatMap f).drop (idx * W)).take W) = f xs[idx]
  | [], idx, h => (Nat.not_lt_zero _ h).elim
  | a :: xs, 0, _ => by
    simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (hf a).ge, List.take_of_length_le (hf a).le]
  | a :: xs, idx + 1, h => by
    simp only [Nat.succ_mul, List.flatMap_cons, List.getElem_cons_succ]
    have hda : (f a ++ xs.flatMap f).drop W = xs.flatMap f := by
      rw [← hf a]; exact List.drop_left
    rw [Nat.add_comm (idx * W) W, ← List.drop_drop, hda]
    exact flatMap_fixed_slice W f hf xs idx (by simp at h; omega)

@[simp]
theorem length_encodeFlow (X : G.toGraph.RecFlow) :
    (G.encodeFlow X).length = G.flowBitWidth := by
  have hlen : ∀ xs : List RawGlobalEdge,
      (xs.flatMap fun ge => natToFixedBits G.coordBits (G.evalGlobalEdge X ge)).length =
        xs.length * G.coordBits := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact hlen (rawAllEdges G.raw)

@[simp]
theorem encodeFlow_zeroFlow :
    G.encodeFlow G.toGraph.zeroFlow = List.replicate G.flowBitWidth false := by
  have hev : ∀ ge, G.evalGlobalEdge G.toGraph.zeroFlow ge = 0 := by
    intro ge; classical unfold evalGlobalEdge; split_ifs <;> rfl
  have hrep : ∀ xs : List RawGlobalEdge,
      (xs.flatMap fun _ => List.replicate G.coordBits false) =
        List.replicate (xs.length * G.coordBits) false := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm _ G.coordBits,
        List.replicate_add]
  simp only [encodeFlow, hev, natToFixedBits_zero, hrep]; rfl

private theorem findIdx?_eq_of_nodup {α : Type*} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) {idx : ℕ} (h : idx < xs.length) :
    xs.findIdx? (fun x => decide (x = xs[idx])) = some idx := by
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  refine ⟨h, le_antisymm ?_ ?_⟩
  · by_contra hgt
    have hno := List.not_of_lt_findIdx (Nat.lt_of_not_ge hgt)
    simp only [decide_true, Bool.true_eq_false] at hno
  · by_contra hlt
    have hlt' : xs.findIdx (fun x => decide (x = xs[idx])) < idx := Nat.lt_of_not_ge hlt
    have htr := List.findIdx_getElem (w := hlt'.trans h)
    simp only [decide_eq_true_eq] at htr
    exact Nat.ne_of_lt hlt' ((List.Nodup.getElem_inj_iff hnd).mp htr)

theorem lookupPackedFlow_encodeFlow {X : G.toGraph.RecFlow}
    (hb : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X)
    (l : Fin G.numComps) {e : G.toGraph.Vertex l × G.toGraph.Vertex l}
    (he : e ∈ G.toGraph.flowEdges l) :
    lookupPackedFlow G.raw (G.encodeFlow X) l.val (G.edgeToRaw e) = X l e := by
  have hmem : (l.val, G.edgeToRaw e) ∈ rawAllEdges G.raw := by
    simp only [rawAllEdges, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨l.val, l.isLt, G.edgeToRaw e, (G.rawCompEdges_spec l).2 _ |>.mpr ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
  have hfind : (rawAllEdges G.raw).findIdx? (fun ge => decide (ge = (l.val, G.edgeToRaw e))) =
      some idx := by
    rw [← hidx_eq]; exact findIdx?_eq_of_nodup G.rawAllEdges_nodup hidx_lt
  unfold lookupPackedFlow
  rw [hfind]
  change fixedBitsToNat (((G.encodeFlow X).drop (idx * G.coordBits)).take G.coordBits) = X l e
  rw [encodeFlow, flatMap_fixed_slice G.coordBits _ (fun _ => length_natToFixedBits _ _) _ idx
    hidx_lt, hidx_eq]
  have hev : G.evalGlobalEdge X (l.val, G.edgeToRaw e) = X l e := by
    classical
    unfold evalGlobalEdge
    have hex : ∃ e' ∈ G.toGraph.flowEdges l, G.edgeToRaw e' = G.edgeToRaw e := ⟨e, he, rfl⟩
    rw [dite_eq_left l.isLt, dite_eq_left hex]
    exact congrArg (X l) (G.edgeToRaw_injective l hex.choose_spec.2)
  rw [hev]
  exact fixedBitsToNat_natToFixedBits G.coordBits (X l e)
    (lt_of_le_of_lt (hb.2 l e he) G.maxFlowBound_lt_two_pow_coordBits)

@[simp]
theorem unpackFlow_encodeFlow {X : G.toGraph.RecFlow}
    (hb : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X) :
    G.unpackFlow (G.encodeFlow X) = X := by
  funext l e
  unfold unpackFlow
  by_cases he : e ∈ G.toGraph.flowEdges l
  · rw [ite_eq_left he, G.lookupPackedFlow_encodeFlow hb l he]
  · rw [ite_eq_right he, hb.1 l e he]

theorem encodeFlow_injective {X₁ X₂ : G.toGraph.RecFlow}
    (h₁ : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X₁)
    (h₂ : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X₂)
    (heq : G.encodeFlow X₁ = G.encodeFlow X₂) : X₁ = X₂ := by
  rw [← G.unpackFlow_encodeFlow h₁, heq, G.unpackFlow_encodeFlow h₂]

theorem isValidFlowBits_encodeFlow {X : G.toGraph.RecFlow}
    (hb : G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound X) :
    G.isValidFlowBits (G.encodeFlow X) = true := by
  simp only [isValidFlowBits, G.length_encodeFlow, decide_true, Bool.true_and, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  intro idx hidx
  change fixedBitsToNat (((G.encodeFlow X).drop (idx * G.coordBits)).take G.coordBits) ≤ _
  rw [encodeFlow, flatMap_fixed_slice G.coordBits _ (fun _ => length_natToFixedBits _ _) _ idx hidx]
  have hle : G.evalGlobalEdge X (rawAllEdges G.raw)[idx] ≤ G.toGraph.maxFlowBound := by
    classical
    unfold evalGlobalEdge
    by_cases h1 : (rawAllEdges G.raw)[idx].1 < G.numComps
    · rw [dite_eq_left h1]
      by_cases h2 : ∃ e ∈ G.toGraph.flowEdges ⟨_, h1⟩,
          G.edgeToRaw e = (rawAllEdges G.raw)[idx].2
      · rw [dite_eq_left h2]; exact hb.2 ⟨_, h1⟩ h2.choose h2.choose_spec.1
      · rw [dite_eq_right h2]; exact Nat.zero_le _
    · rw [dite_eq_right h1]; exact Nat.zero_le _
  rw [fixedBitsToNat_natToFixedBits _ _ (lt_of_le_of_lt hle G.maxFlowBound_lt_two_pow_coordBits)]
  exact hle

theorem unpackFlow_isBoundedFlow_and_encode {w : List Bool} (hw : G.isValidFlowBits w = true) :
    G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound (G.unpackFlow w) ∧
      G.encodeFlow (G.unpackFlow w) = w := by
  simp only [isValidFlowBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨hlen, hslice⟩ := hw
  have hfind_self : ∀ idx (h : idx < (rawAllEdges G.raw).length),
      (rawAllEdges G.raw).findIdx? (fun ge => decide (ge = (rawAllEdges G.raw)[idx])) =
        some idx :=
    fun _ h => findIdx?_eq_of_nodup G.rawAllEdges_nodup h
  refine ⟨⟨fun l e he => ite_eq_right he, fun l e he => ?_⟩, ?_⟩
  · simp only [unpackFlow, he, ↓reduceIte, lookupPackedFlow]
    cases hf : (rawAllEdges G.raw).findIdx? (fun ge => decide (ge = (l.val, G.edgeToRaw e))) with
    | none => exact Nat.zero_le _
    | some idx =>
      have hlt : idx < (rawAllEdges G.raw).length :=
        (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
      exact hslice idx hlt
  · have hchunks : ∀ n ≤ (rawAllEdges G.raw).length,
        (((rawAllEdges G.raw).take n).flatMap fun ge =>
          natToFixedBits G.coordBits (G.evalGlobalEdge (G.unpackFlow w) ge)) =
        w.take (n * G.coordBits) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < (rawAllEdges G.raw).length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, ih (by omega),
          List.flatMap_singleton]
        set ge := (rawAllEdges G.raw)[n]
        have hmem_ge : ge ∈ rawAllEdges G.raw := List.getElem_mem hlt
        simp only [rawAllEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hmem_ge
        obtain ⟨lv, hlv0, re, hre, hge_eq⟩ := hmem_ge
        have hlv : lv < G.numComps := hlv0
        obtain ⟨e, he, her⟩ := (G.rawCompEdges_spec ⟨lv, hlv⟩).2 re |>.mp hre
        have hev : G.evalGlobalEdge (G.unpackFlow w) ge = readFlowSlice G.coordBits w n := by
          classical
          rw [← hge_eq, ← her]
          unfold evalGlobalEdge
          have hex : ∃ e' ∈ G.toGraph.flowEdges ⟨lv, hlv⟩,
              G.edgeToRaw e' = G.edgeToRaw e := ⟨e, he, rfl⟩
          rw [dite_eq_left hlv, dite_eq_left hex]
          have hch : hex.choose = e := G.edgeToRaw_injective ⟨lv, hlv⟩ hex.choose_spec.2
          rw [hch]
          simp only [unpackFlow, he, ↓reduceIte, lookupPackedFlow, her, hge_eq]
          rw [hfind_self n hlt]; rfl
        have hsl_len : ((w.drop (n * G.coordBits)).take G.coordBits).length = G.coordBits := by
          rw [List.length_take, List.length_drop, hlen]
          change min G.coordBits ((rawAllEdges G.raw).length * G.coordBits - n * G.coordBits) = _
          have : G.coordBits ≤ ((rawAllEdges G.raw).length - n) * G.coordBits :=
            Nat.le_mul_of_pos_left _ (by omega)
          rw [← Nat.sub_mul]; omega
        have hnt : natToFixedBits G.coordBits (readFlowSlice G.coordBits w n) =
            (w.drop (n * G.coordBits)).take G.coordBits := by
          have h0 := natToFixedBits_fixedBitsToNat ((w.drop (n * G.coordBits)).take G.coordBits)
          rwa [hsl_len] at h0
        rw [hev, hnt, ← List.take_add, Nat.succ_mul]
    have hall := hchunks (rawAllEdges G.raw).length le_rfl
    rw [List.take_length] at hall
    exact hall.trans (List.take_of_length_le hlen.le)

/-- Explicit polynomial length bound `flowBitWidth G ≤ 12 * (|enc G| + 1) ^ 5`. -/
theorem flowBitWidth_poly_le :
    G.flowBitWidth ≤ 12 * ((encRecArrivalGraph G).length + 1) ^ 5 := by
  set L := (encRecArrivalGraph G).length
  have hcomp_le : ∀ l : Fin G.numComps,
      rawNumNodes (G.comp l) ≤ L ∧ (rawBoxLabels (G.comp l)).length ≤ L ∧
        (rawExits (G.comp l)).length ≤ L := by
    intro l
    have hmem : (encRawComponent (G.comp l)).length ≤ L :=
      length_le_encList_of_mem encRawComponent (List.getElem_mem l.isLt)
    dsimp only [encRawComponent] at hmem
    simp only [length_encPair] at hmem
    have hun : (encUnary (rawNumNodes (G.comp l))).length = rawNumNodes (G.comp l) :=
      List.length_replicate
    have hbl := length_le_length_encList encNat (rawBoxLabels (G.comp l))
    have hex := length_le_length_encList encNat (rawExits (G.comp l))
    dsimp only [rawNumNodes, rawBoxLabels, rawExits] at hun hbl hex ⊢
    omega
  have hk_le : G.numComps ≤ L := length_le_length_encList encRawComponent G.raw
  have hvert_le : ∀ l : Fin G.numComps, (rawVertList G.raw l.val).length ≤ (L + 1) ^ 2 := by
    intro l
    obtain ⟨hn, hb_le, -⟩ := hcomp_le l
    unfold rawVertList
    rw [G.comp_eq_getD l]
    simp only [List.length_append, List.length_map, List.length_range]
    have hflat : ((List.range (rawBoxLabels (G.comp l)).length).flatMap fun b =>
        (rawExits (G.raw.getD ((rawBoxLabels (G.comp l)).getD b 0) defaultRawComp)).map
          fun d => (2, (b, d))).length ≤ (rawBoxLabels (G.comp l)).length * L := by
      rw [List.length_flatMap]
      have hbound : ∀ b ∈ List.range (rawBoxLabels (G.comp l)).length,
          ((rawExits (G.raw.getD ((rawBoxLabels (G.comp l)).getD b 0) defaultRawComp)).map
            fun d => (2, (b, d))).length ≤ L := by
        intro b hbm
        rw [List.length_map]
        have hbl : b < (rawBoxLabels (G.comp l)).length := List.mem_range.mp hbm
        have hbg : (rawBoxLabels (G.comp l)).getD b 0 = (rawBoxLabels (G.comp l))[b] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl, Option.getD_some]
        rw [hbg, G.comp_eq_getD ⟨_, G.boxLabel_lt l ⟨b, hbl⟩⟩]
        exact (hcomp_le _).2.2
      calc ((List.range (rawBoxLabels (G.comp l)).length).map _).sum
          ≤ ((List.range (rawBoxLabels (G.comp l)).length).map fun _ => L).sum :=
            List.sum_le_sum hbound
        _ = (rawBoxLabels (G.comp l)).length * L := by simp
    nlinarith
  have hmax_le : rawMaxVerts G.raw ≤ (L + 1) ^ 2 := by
    rw [G.rawMaxVerts_eq]
    apply Finset.sup'_le
    intro l _
    rw [← (G.rawVertList_nodup_and_card l).2]
    exact hvert_le l
  have hcb_le : G.coordBits ≤ 4 * (L + 1) ^ 2 := by
    dsimp only [coordBits, rawCoordBits]; nlinarith
  have hedge_l : ∀ l : Fin G.numComps, (rawCompEdges G.raw l.val).length ≤ 3 * (L + 1) ^ 2 := by
    intro l
    have hcard : (rawCompEdges G.raw l.val).length = (G.toGraph.flowEdges l).card := by
      rw [← List.toFinset_card_of_nodup (G.rawCompEdges_spec l).1]
      have hfs : (rawCompEdges G.raw l.val).toFinset =
          (G.toGraph.flowEdges l).image G.edgeToRaw := by
        ext re; simp only [List.mem_toFinset, Finset.mem_image, (G.rawCompEdges_spec l).2]
      rw [hfs, Finset.card_image_of_injective _ (G.edgeToRaw_injective l)]
    have hfe_le : (G.toGraph.flowEdges l).card ≤ 3 * Fintype.card (G.toGraph.Vertex l) := by
      let E0 := Finset.univ.image fun u : G.toGraph.Source l => (u.1, (G.toGraph.s0 l u).1)
      let E1 := Finset.univ.image fun u : G.toGraph.Source l => (u.1, (G.toGraph.s1 l u).1)
      have hsub : G.toGraph.flowEdges l ⊆ (E0 ∪ E1) ∪ G.toGraph.potentialEdges l := by
        intro e he
        rcases G.toGraph.mem_flowEdges_iff.mp he with hi | hp
        · obtain ⟨u, rfl | rfl⟩ := G.toGraph.mem_internalEdges_iff.mp hi
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
        · exact Finset.mem_union_right _ hp
      have hpe_le : (G.toGraph.potentialEdges l).card ≤ Fintype.card (G.toGraph.Vertex l) := by
        calc (G.toGraph.potentialEdges l).card
            = ((G.toGraph.potentialEdges l).image Prod.snd).card := by
              refine (Finset.card_image_of_injOn fun e1 h1 e2 h2 h => ?_).symm
              obtain ⟨b1, d1, rfl⟩ := G.toGraph.mem_potentialEdges_iff.mp h1
              obtain ⟨b2, d2, rfl⟩ := G.toGraph.mem_potentialEdges_iff.mp h2
              dsimp only at h
              injection h with hb hd; subst hb; cases eq_of_heq hd; rfl
          _ ≤ Fintype.card (G.toGraph.Vertex l) := Finset.card_le_univ _
      have hsrc : Fintype.card (G.toGraph.Source l) ≤ Fintype.card (G.toGraph.Vertex l) :=
        Fintype.card_subtype_le _
      calc (G.toGraph.flowEdges l).card
          ≤ ((E0 ∪ E1) ∪ G.toGraph.potentialEdges l).card := Finset.card_le_card hsub
        _ ≤ (E0.card + E1.card) + (G.toGraph.potentialEdges l).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ (Fintype.card (G.toGraph.Source l) + Fintype.card (G.toGraph.Source l)) +
              Fintype.card (G.toGraph.Vertex l) :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) hpe_le
        _ ≤ 3 * Fintype.card (G.toGraph.Vertex l) := by omega
    rw [hcard]
    calc (G.toGraph.flowEdges l).card
        ≤ 3 * (rawVertList G.raw l.val).length := by
          rw [(G.rawVertList_nodup_and_card l).2]; exact hfe_le
      _ ≤ 3 * (L + 1) ^ 2 := Nat.mul_le_mul_left 3 (hvert_le l)
  have hall_le : (rawAllEdges G.raw).length ≤ 3 * G.numComps * (L + 1) ^ 2 := by
    unfold rawAllEdges
    rw [List.length_flatMap]
    calc ((List.range G.raw.length).map fun l =>
            ((rawCompEdges G.raw l).map fun e => (l, e)).length).sum
        ≤ ((List.range G.raw.length).map fun _ => 3 * (L + 1) ^ 2).sum := by
          apply List.sum_le_sum
          intro l hl; rw [List.length_map]
          exact hedge_l ⟨l, List.mem_range.mp hl⟩
      _ = 3 * G.numComps * (L + 1) ^ 2 := by
          simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
            numComps]
          ring
  calc G.flowBitWidth
      = (rawAllEdges G.raw).length * G.coordBits := rfl
    _ ≤ (3 * G.numComps * (L + 1) ^ 2) * (4 * (L + 1) ^ 2) := Nat.mul_le_mul hall_le hcb_le
    _ = 12 * (L + 1) ^ 4 * G.numComps := by ring
    _ ≤ 12 * (L + 1) ^ 4 * (L + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 12 * (L + 1) ^ 5 := by ring

end RecArrivalGraphInstance

namespace RecursiveArrivalInstance

variable (I : RecursiveArrivalInstance)

/-- Canonical raw vertex encoding of a semantic vertex. -/
abbrev vertToRaw {l : Fin I.numComps} := I.toGraphInst.vertToRaw (l := l)
theorem vertToRaw_injective (l : Fin I.numComps) :
    Function.Injective (I.vertToRaw (l := l)) := I.toGraphInst.vertToRaw_injective l
/-- Packed flow bit-width of `I`. -/
abbrev flowBitWidth : ℕ := I.toGraphInst.flowBitWidth
theorem flowBitWidth_apply : I.flowBitWidth = rawFlowBitWidth I.raw.1 := rfl
/-- Fixed-width binary encoding of a bounded recursive flow. -/
noncomputable abbrev encodeFlow := I.toGraphInst.encodeFlow
/-- Unpack a fixed-width bitstring into a recursive flow. -/
abbrev unpackFlow := I.toGraphInst.unpackFlow
theorem encodeFlow_eq_toGraphInst (X : I.toGraph.RecFlow) :
    I.encodeFlow X = I.toGraphInst.encodeFlow X := rfl
theorem unpackFlow_eq_toGraphInst (w : List Bool) :
    I.unpackFlow w = I.toGraphInst.unpackFlow w := rfl
theorem unpackFlow_apply (w : List Bool) :
    I.unpackFlow w = fun l e => if e ∈ I.toGraph.flowEdges l then
      lookupPackedFlow I.raw.1 w l.val (I.toGraphInst.edgeToRaw e) else 0 := rfl
theorem length_encodeFlow (X : I.toGraph.RecFlow) :
    (I.encodeFlow X).length = I.flowBitWidth := I.toGraphInst.length_encodeFlow X

/-- Explicit polynomial length bound `flowBitWidth I ≤ 12 * (|enc I| + 1) ^ 5`. -/
theorem flowBitWidth_poly_le :
    I.flowBitWidth ≤ 12 * ((encRecursiveArrival I).length + 1) ^ 5 := by
  have hle : (encRecArrivalGraph I.toGraphInst).length ≤ (encRecursiveArrival I).length :=
    length_le_encPair_left (encList encRawComponent) encNat I.raw
  exact I.toGraphInst.flowBitWidth_poly_le.trans
    (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 5))

end RecursiveArrivalInstance

/-- **Problem `Search Recursive Arrival` (`prob:search-recursive-arrival`,
`local-rec-arrival.tex:363-372`):** given a Recursive Arrival graph `G = (G¹, …, Gᵏ)` (with
no `Ex_1 ≠ ∅` restriction), find the (fixed-width binary encoded) finished run-like recursive
switching flow `X ∈ 𝒳 ∩ ℱ^N` on `G.toGraph` (complete at an exit `d ∈ Ex_1`, lassoed, or
just-overflowing). -/
@[expose] def SearchRecursiveArrival (G : RecArrivalGraphInstance) (w : List Bool) : Prop :=
  ∃ X : G.toGraph.RecFlow,
    G.toGraph.IsRunLikeRSF X ∧ G.toGraph.IsFinishedRSF X ∧ w = G.encodeFlow X

/-- Every Recursive Arrival graph `G` has a *unique* `SearchRecursiveArrival` witness `w`
(guaranteeing totality and uniqueness for `UEOPL`). -/
theorem searchRecursiveArrival_existsUnique (G : RecArrivalGraphInstance) :
    ∃! w : List Bool, SearchRecursiveArrival G w := by
  obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, huniq⟩ := G.toGraph.existsUnique_finished_runLikeRSF
  refine ⟨G.encodeFlow X₀, ⟨X₀, hrl₀, hfin₀, rfl⟩, fun w ⟨X, hrl, hfin, hw⟩ => ?_⟩
  rw [hw, huniq X ⟨hrl, hfin⟩]

/-- A `SearchRecursiveArrival` witness `w` for `I.toGraphInst` directly decides `RecursiveArrival`:
`I ∈ RecursiveArrival` iff the unpacked flow `X = I.unpackFlow w` is complete with `d^1_X = d`, and
`¬I.toGraph.Terminates` iff `X` is not complete (i.e., lassoed or just-overflowing). -/
theorem searchRecursiveArrival_decides {I : RecursiveArrivalInstance} {w : List Bool}
    (hw : SearchRecursiveArrival I.toGraphInst w) :
    (I ∈ RecursiveArrival ↔
      I.toGraph.IsCompleteRSF (I.unpackFlow w) ∧
        I.toGraph.currVertex 0 (I.unpackFlow w 0) = .node I.targetExit.1) ∧
    (¬I.toGraph.Terminates ↔ ¬I.toGraph.IsCompleteRSF (I.unpackFlow w)) := by
  obtain ⟨X, hrl, hfin, rfl⟩ := hw
  have hb := hrl.isBoundedFlow_of_isFinishedRSF hfin
  rw [I.unpackFlow_eq_toGraphInst, I.toGraphInst.unpackFlow_encodeFlow hb]
  refine ⟨⟨fun hterm => ?_, fun ⟨hc, hv⟩ => ?_⟩, ⟨fun hnt hc => ?_, fun hnc => ?_⟩⟩
  · rcases hfin with hc | hl | ⟨-, hov, -⟩
    · obtain ⟨d₀, hv₀, ht₀⟩ := hrl.terminates_of_isCompleteRSF hc
      exact ⟨hc, I.toGraph.compTerminatesAt_unique ht₀ hterm ▸ hv₀⟩
    · exact (hrl.not_terminates_of_isLassoedRSF hl ⟨_, hterm⟩).elim
    · exact (hrl.not_terminates_of_isOverflowing hov ⟨_, hterm⟩).elim
  · exact (I.toGraph.terminatesAt_iff_exists_finished_complete I.targetExit.1 I.targetExit.2).mpr
      ⟨X, hb, hrl, hfin, hc, hv⟩
  · obtain ⟨d₀, -, ht₀⟩ := hrl.terminates_of_isCompleteRSF hc
    exact hnt ⟨d₀.1, ht₀⟩
  · exact I.toGraph.not_terminates_iff_exists_finished_noncomplete.mpr ⟨X, hb, hrl, hfin, hnc⟩

attribute [nolint defsWithUnderscore] rawNodeRules rawRetRules mkRawComponent defaultRawComp
  rawCompWF lookupNodeRule lookupRetRule RecArrivalGraphInstance.raw
  instDecidableEqRecArrivalGraphInstance encRecArrivalGraph RecArrivalGraphInstance.numComps
  RecArrivalGraphInstance.comp RecArrivalGraphInstance.destOfRaw
  RecArrivalGraphInstance.stepDestOfSource RecArrivalGraphInstance.toGraph
  RecursiveArrivalInstance.raw instDecidableEqRecursiveArrivalInstance encRecursiveArrival
  RecursiveArrivalInstance.toGraphInst RecursiveArrivalInstance.numComps
  RecursiveArrivalInstance.comp RecursiveArrivalInstance.destOfRaw
  RecursiveArrivalInstance.stepDestOfSource RecursiveArrivalInstance.toGraph
  RecursiveArrivalInstance.targetExit RecursiveArrivalInstance.IsTwoExit rawVertList
  rawCompEdgesPre rawAllEdges RecArrivalGraphInstance.vertToRaw RecArrivalGraphInstance.edgeToRaw
  RecArrivalGraphInstance.coordBits RecArrivalGraphInstance.flowBitWidth
  RecArrivalGraphInstance.evalGlobalEdge RecArrivalGraphInstance.encodeFlow
  RecArrivalGraphInstance.unpackFlow RecArrivalGraphInstance.isValidFlowBits
  RecursiveArrivalInstance.vertToRaw RecursiveArrivalInstance.flowBitWidth
  RecursiveArrivalInstance.encodeFlow RecursiveArrivalInstance.unpackFlow SearchRecursiveArrival

end Papers.arxiv_2310_01004
