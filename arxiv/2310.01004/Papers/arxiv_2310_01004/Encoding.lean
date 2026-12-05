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

This module defines the concrete instance type `RecursiveArrivalInstance`, its injective binary
encoding `encRecursiveArrival : RecursiveArrivalInstance ↪ List Bool` over `Cslib.Complexity`
multi-tape Turing machines, the decision languages `RecursiveArrival`
(`prob:loc:gen-local-term-refined`, `local-rec-arrival.tex:64-67`) and `TwoExitRecursiveArrival`
(`local-rec-arrival.tex:89-93`), a canonical fixed-width binary encoding of bounded recursive flow
tuples `X ∈ ℱ^N` (`N = 2 ^ (2 * max_l |V_l|) + 1`, `local-rec-arrival.tex:347`), and the total
search relation `SearchRecursiveArrival` (`prob:search-recursive-arrival`,
`local-rec-arrival.tex:363-372`).
-/

public section

namespace Papers.arxiv_2310_01004

open Turing.MultiTapeTM

/-! ### 1. Raw Component Syntax, Binary Encodings, and Well-Formedness -/

/-- Raw destination `(isCall, idx)`: `(false, n)` denotes node `n`, `(true, b)` denotes call port
`(b, o_{Y(b)})`. -/
abbrev RawDest : Type := Bool × ℕ

/-- Raw transition rule `(n, (d0, d1))` for a non-exit source node `n`. -/
abbrev RawNodeRule : Type := ℕ × (RawDest × RawDest)

/-- Raw transition rule `((b, d), (d0, d1))` for a return port `(b, d)`. -/
abbrev RawRetRule : Type := (ℕ × ℕ) × (RawDest × RawDest)

/-- Raw component tuple `((numNodes, (entry, exits)), (boxLabels, (nodeRules, retRules)))`. -/
abbrev RawComponent : Type :=
  (ℕ × (ℕ × List ℕ)) × (List ℕ × (List RawNodeRule × List RawRetRule))

/-- Raw Recursive Arrival instance `(components, targetExit)`. -/
abbrev RawRecInstance : Type := List RawComponent × ℕ

/-- Number of nodes `|N_l|` in a raw component. -/
@[expose] def rawNumNodes (c : RawComponent) : ℕ := c.1.1

theorem rawNumNodes_apply (c : RawComponent) :
    rawNumNodes c = c.1.1 := rfl

/-- Entry node index `o_l` in a raw component. -/
@[expose] def rawEntry (c : RawComponent) : ℕ := c.1.2.1

theorem rawEntry_apply (c : RawComponent) :
    rawEntry c = c.1.2.1 := rfl

/-- Exit node list `Ex_l` in a raw component. -/
@[expose] def rawExits (c : RawComponent) : List ℕ := c.1.2.2

theorem rawExits_apply (c : RawComponent) :
    rawExits c = c.1.2.2 := rfl

/-- Box-label list `[Y_l(0), …, Y_l(|B_l|-1)]` in a raw component. -/
@[expose] def rawBoxLabels (c : RawComponent) : List ℕ := c.2.1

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
@[expose] def encRawDest : RawDest ↪ List Bool := encPair encBool encNat

/-- Injective binary encoding of `RawNodeRule`. -/
@[expose] def encRawNodeRule : RawNodeRule ↪ List Bool :=
  encPair encNat (encPair encRawDest encRawDest)

/-- Injective binary encoding of `RawRetRule`. -/
@[expose] def encRawRetRule : RawRetRule ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encRawDest encRawDest)

/-- Injective binary encoding of `RawComponent` (with `numNodes` in unary so `|N_l| ≤ |enc c|`). -/
@[expose] def encRawComponent : RawComponent ↪ List Bool :=
  encPair (encPair encUnary (encPair encNat (encList encNat)))
    (encPair (encList encNat) (encPair (encList encRawNodeRule) (encList encRawRetRule)))

/-- Injective binary encoding of `RawRecInstance`. -/
@[expose] def encRawRecInstance : RawRecInstance ↪ List Bool :=
  encPair (encList encRawComponent) encNat

/-- Well-formedness check for a raw destination `dst` in component `c`: either `(true, b)` with
`b < |B_l|`, or `(false, n)` with `n < |N_l|` and `n ≠ o_l`. -/
@[expose] def rawDestWF (c : RawComponent) (dst : RawDest) : Bool :=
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

/-- Decidable well-formedness predicate for a raw Recursive Arrival instance `(comps, targetExit)`:
`k = |comps| ≥ 1`, `targetExit ∈ Ex_1`, and every component satisfies `rawCompWF`. -/
@[expose] def rawRecInstanceWF (raw : RawRecInstance) : Bool :=
  decide (1 ≤ raw.1.length) &&
  decide (raw.2 ∈ rawExits (raw.1.getD 0 defaultRawComp)) &&
  raw.1.all (rawCompWF raw.1)

theorem rawRecInstanceWF_apply (raw : RawRecInstance) :
    rawRecInstanceWF raw = (
    decide (1 ≤ raw.1.length) &&
    decide (raw.2 ∈ rawExits (raw.1.getD 0 defaultRawComp)) &&
    raw.1.all (rawCompWF raw.1)) := rfl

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

/-! ### 2. `RecursiveArrivalInstance`, Semantic Graph, and Decision Languages -/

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

/-- Number of components `k ≥ 1`. -/
@[expose] def numComps : ℕ := I.raw.1.length

theorem numComps_apply :
    I.numComps = I.raw.1.length := rfl

theorem numComps_pos : 0 < I.numComps := by
  have h := I.wf
  simp only [rawRecInstanceWF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

instance instNeZeroNumComps : NeZero I.numComps := ⟨Nat.ne_of_gt I.numComps_pos⟩

/-- Raw component `G^l` (`l : Fin I.numComps`). -/
@[expose] def comp (l : Fin I.numComps) : RawComponent := I.raw.1[l.val]

theorem comp_eq_getD (l : Fin I.numComps) :
    I.raw.1.getD l.val defaultRawComp = I.comp l := by
  have hl : l.val < I.raw.1.length := l.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, comp]

theorem comp_wf (l : Fin I.numComps) : rawCompWF I.raw.1 (I.comp l) = true := by
  have h := I.wf
  simp only [rawRecInstanceWF, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 (I.comp l) (List.getElem_mem l.isLt)

theorem boxLabel_lt (l : Fin I.numComps) (b : Fin (rawBoxLabels (I.comp l)).length) :
    (rawBoxLabels (I.comp l))[b.val] < I.numComps :=
  (rawCompWF_parts (I.comp_wf l)).2.2.2.1 _ (List.getElem_mem b.isLt)

/-- Convert a well-formed `RawDest` of component `l` into a semantic destination vertex. -/
@[expose] def destOfRaw (l : Fin I.numComps) (dst : RawDest)
    (hd : rawDestWF (I.comp l) dst = true) :
    {v : CompVertex (fun j : Fin I.numComps => Fin (rawNumNodes (I.comp j)))
        (fun j => Fin (rawBoxLabels (I.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (I.comp j))[b.val], I.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (I.comp j)) l //
      v.IsDest ⟨rawEntry (I.comp l), (rawCompWF_parts (I.comp_wf l)).1⟩} :=
  if hb : dst.1 = true then
    ⟨.callPort ⟨dst.2, by simpa only [rawDestWF, hb, ↓reduceIte, decide_eq_true_eq] using hd⟩,
      trivial⟩
  else
    have hnd : dst.2 < rawNumNodes (I.comp l) ∧ dst.2 ≠ rawEntry (I.comp l) := by
      simpa only [rawDestWF, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hd
    ⟨.node ⟨dst.2, hnd.1⟩, fun h => hnd.2 (congrArg Fin.val h)⟩

theorem destOfRaw_apply (l : Fin I.numComps) (dst : RawDest)
    (hd : rawDestWF (I.comp l) dst = true) :
    I.destOfRaw l dst hd =
    if hb : dst.1 = true then
      ⟨.callPort ⟨dst.2, by simpa only [rawDestWF, hb, ↓reduceIte, decide_eq_true_eq] using hd⟩,
        trivial⟩
    else
      have hnd : dst.2 < rawNumNodes (I.comp l) ∧ dst.2 ≠ rawEntry (I.comp l) := by
        simpa only [rawDestWF, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hd
      ⟨.node ⟨dst.2, hnd.1⟩, fun h => hnd.2 (congrArg Fin.val h)⟩ := rfl

/-- Transition helper `(s^σ_l)(u)` used to define `I.toGraph`. -/
@[expose] def stepDestOfSource (σ : Bool) (l : Fin I.numComps)
    (u : {v : CompVertex (fun j : Fin I.numComps => Fin (rawNumNodes (I.comp j)))
        (fun j => Fin (rawBoxLabels (I.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (I.comp j))[b.val], I.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (I.comp j)) l // v.IsSource}) :
    {v : CompVertex (fun j : Fin I.numComps => Fin (rawNumNodes (I.comp j)))
        (fun j => Fin (rawBoxLabels (I.comp j)).length)
        (fun j b => ⟨(rawBoxLabels (I.comp j))[b.val], I.boxLabel_lt j b⟩)
        (fun j => Finset.univ.filter fun n => n.val ∈ rawExits (I.comp j)) l //
      v.IsDest ⟨rawEntry (I.comp l), (rawCompWF_parts (I.comp_wf l)).1⟩} :=
  match u.1, u.2 with
  | .node n, hs =>
    have hne : n.val ∉ rawExits (I.comp l) :=
      fun hm => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    let hw := lookupNodeRule_wf (I.comp_wf l) n.isLt hne
    if σ then I.destOfRaw l (lookupNodeRule (I.comp l) n.val).2 hw.2
    else I.destOfRaw l (lookupNodeRule (I.comp l) n.val).1 hw.1
  | .callPort _, hs => hs.elim
  | .retPort b d, _ =>
    have hd_mem : d.1.val ∈ rawExits
        (I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b.val 0) defaultRawComp) := by
      have hbg : (rawBoxLabels (I.comp l)).getD b.val 0 = (rawBoxLabels (I.comp l))[b.val] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
      rw [hbg, I.comp_eq_getD ⟨(rawBoxLabels (I.comp l))[b.val], I.boxLabel_lt l b⟩]
      exact (Finset.mem_filter.mp d.2).2
    let hw := lookupRetRule_wf (I.comp_wf l) b.isLt hd_mem
    if σ then I.destOfRaw l (lookupRetRule (I.comp l) b.val d.1.val).2 hw.2
    else I.destOfRaw l (lookupRetRule (I.comp l) b.val d.1.val).1 hw.1

/-- Semantic `RecArrivalGraph I.numComps` represented by `I`. -/
@[expose] def toGraph : RecArrivalGraph I.numComps where
  Node l := Fin (rawNumNodes (I.comp l))
  Box l := Fin (rawBoxLabels (I.comp l)).length
  boxLabel l b := ⟨(rawBoxLabels (I.comp l))[b.val], I.boxLabel_lt l b⟩
  entry l := ⟨rawEntry (I.comp l), (rawCompWF_parts (I.comp_wf l)).1⟩
  exits l := Finset.univ.filter fun n => n.val ∈ rawExits (I.comp l)
  s0 := I.stepDestOfSource false
  s1 := I.stepDestOfSource true

theorem toGraph_entry (l : Fin I.numComps) :
    I.toGraph.entry l = ⟨rawEntry (I.comp l), (rawCompWF_parts (I.comp_wf l)).1⟩ := rfl

theorem toGraph_exits (l : Fin I.numComps) :
    I.toGraph.exits l = Finset.univ.filter fun n => n.val ∈ rawExits (I.comp l) := rfl

theorem toGraph_boxLabel (l : Fin I.numComps) (b : I.toGraph.Box l) :
    I.toGraph.boxLabel l b = ⟨(rawBoxLabels (I.comp l))[b.val], I.boxLabel_lt l b⟩ := rfl

theorem toGraph_s0 (l : Fin I.numComps) : I.toGraph.s0 l = I.stepDestOfSource false l := rfl

theorem toGraph_s1 (l : Fin I.numComps) : I.toGraph.s1 l = I.stepDestOfSource true l := rfl

theorem toGraph_s0_retPort (l : Fin I.numComps) (b : I.toGraph.Box l)
    (d : I.toGraph.ExitNode (I.toGraph.boxLabel l b)) :
    ∃ hwf, I.toGraph.s0 l ⟨.retPort b d, trivial⟩ =
      I.destOfRaw l (lookupRetRule (I.comp l) b.val d.1.val).1 hwf := by
  dsimp only [toGraph, stepDestOfSource]
  rw [ite_eq_right Bool.false_ne_true]
  exact ⟨_, rfl⟩

/-- Target exit node `d ∈ Ex_1` of component `G¹` (`0 : Fin I.numComps`). -/
@[expose] def targetExit : I.toGraph.ExitNode 0 := by
  have h := I.wf
  simp only [rawRecInstanceWF, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : I.raw.2 ∈ rawExits (I.comp 0) := by
    have hc0 := I.comp_eq_getD 0; rw [Fin.val_zero] at hc0; rw [← hc0]; exact h.1.2
  have hlt : I.raw.2 < rawNumNodes (I.comp 0) :=
    (rawCompWF_parts (I.comp_wf 0)).2.2.1 _ hmem
  exact ⟨⟨I.raw.2, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩

/-- Cardinality of `I.toGraph.exits l` equals `(rawExits (I.comp l)).length`. -/
theorem exits_card_eq (l : Fin I.numComps) :
    (I.toGraph.exits l).card = (rawExits (I.comp l)).length := by
  obtain ⟨-, hnd, hlt, -⟩ := rawCompWF_parts (I.comp_wf l)
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_bij (fun (n : Fin (rawNumNodes (I.comp l))) _ => n.val)
    (fun n hn => List.mem_toFinset.mpr (Finset.mem_filter.mp hn).2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun d hd => ⟨⟨d, hlt d (List.mem_toFinset.mp hd)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hd⟩, rfl⟩)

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
@[expose] def RecursiveArrival : Set RecursiveArrivalInstance :=
  {I | I.toGraph.TerminatesAt I.targetExit.1}

/-- **Problem `2-exit Recursive Arrival` (`local-rec-arrival.tex:89-93`):** restriction of
`Recursive Arrival` to instances in which every component has exactly two exit nodes (`|Ex_l| = 2`,
corresponding to `⊤` and `⊥`). -/
@[expose] def TwoExitRecursiveArrival : Set RecursiveArrivalInstance :=
  {I | I.IsTwoExit ∧ I ∈ RecursiveArrival}

theorem twoExitRecursiveArrival_eq :
    TwoExitRecursiveArrival =
    {I | I.IsTwoExit ∧ I ∈ RecursiveArrival} := rfl

/-! ### 3. Canonical Vertex/Edge Lists, Fixed-Width Flow Bit-Encoding,
  and `SearchRecursiveArrival` -/

/-- Raw vertex representation `(tag, (a, b))`: `(0, (n, 0))` for `.node n`, `(1, (b, 0))` for
`.callPort b`, `(2, (b, d))` for `.retPort b d`. -/
abbrev RawVert : Type := ℕ × (ℕ × ℕ)

/-- Raw component edge `(u, w)`. -/
abbrev RawEdge : Type := RawVert × RawVert

/-- Raw global flow edge `(l, (u, w))` across all components. -/
abbrev RawGlobalEdge : Type := ℕ × RawEdge

/-- Convert a `RawDest` to a `RawVert`. -/
@[expose] def rawDestToVert (dst : RawDest) : RawVert :=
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
abbrev rawCompEdges (comps : List RawComponent) (l : ℕ) : List RawEdge :=
  rawCompEdgesPre comps l

/-- Canonical duplicate-free enumeration of `⨆_{l ∈ [k]} (E_l ∪ F_l)`. -/
@[expose] def rawAllEdges (comps : List RawComponent) : List RawGlobalEdge :=
  (List.range comps.length).flatMap fun l => (rawCompEdges comps l).map fun e => (l, e)

theorem rawAllEdges_apply (comps : List RawComponent) :
    rawAllEdges comps =
    (List.range comps.length).flatMap fun l => (rawCompEdges comps l).map fun e => (l, e) := rfl

/-- Maximum component vertex count `max_{l < |comps|} |V_l|`. -/
@[expose] def rawMaxVerts (comps : List RawComponent) : ℕ :=
  (List.range comps.length).foldl (fun acc l => max acc (rawVertList comps l).length) 0

/-- Fixed binary bit-width `2 * max_l |V_l| + 2` per flow coordinate (strictly accommodating
`N = 2 ^ (2 * max_l |V_l|) + 1 < 2 ^ (2 * max_l |V_l| + 2)`). -/
@[expose] def rawCoordBits (comps : List RawComponent) : ℕ :=
  2 * rawMaxVerts comps + 2

/-- Total bit-width `|rawAllEdges comps| · rawCoordBits comps` of an encoded recursive flow tuple
`X ∈ ℱ^N`. -/
@[expose] def rawFlowBitWidth (comps : List RawComponent) : ℕ :=
  (rawAllEdges comps).length * rawCoordBits comps

theorem rawFlowBitWidth_apply (comps : List RawComponent) :
    rawFlowBitWidth comps =
    (rawAllEdges comps).length * rawCoordBits comps := rfl

/-- Fixed-width `W`-bit LSB-first binary encoding of `n : ℕ`. -/
@[expose] def natToFixedBits (W n : ℕ) : List Bool :=
  (List.range W).map fun i => n.testBit i

/-- Value of an LSB-first binary bitstring `∑_{i < |bs|} bs[i] · 2^i`. -/
@[expose] def fixedBitsToNat : List Bool → ℕ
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
@[expose] def readFlowSlice (W : ℕ) (w : List Bool) (idx : ℕ) : ℕ :=
  fixedBitsToNat ((w.drop (idx * W)).take W)

/-- Lookup the flow value assigned to raw edge `(l, e)` by packed bitstring `w`. -/
@[expose] def lookupPackedFlow (comps : List RawComponent) (w : List Bool) (l : ℕ)
    (e : RawEdge) : ℕ :=
  match (rawAllEdges comps).findIdx? (fun ge => decide (ge = (l, e))) with
  | some idx => readFlowSlice (rawCoordBits comps) w idx
  | none => 0

theorem lookupPackedFlow_apply (comps : List RawComponent) (w : List Bool) (l : ℕ)
    (e : RawEdge) :
    lookupPackedFlow comps w l e =
    match (rawAllEdges comps).findIdx? (fun ge => decide (ge = (l, e))) with
    | some idx => readFlowSlice (rawCoordBits comps) w idx
    | none => 0 := rfl

namespace RecursiveArrivalInstance

variable (I : RecursiveArrivalInstance)

/-- Convert a semantic vertex `v : I.toGraph.Vertex l` to its canonical `RawVert`. -/
@[expose] def vertToRaw {l : Fin I.numComps} : I.toGraph.Vertex l → RawVert
  | .node n => (0, (n.val, 0))
  | .callPort b => (1, (b.val, 0))
  | .retPort b d => (2, (b.val, d.1.val))

theorem vertToRaw_node {l : Fin I.numComps} (n : I.toGraph.Node l) :
    I.vertToRaw (.node n) = (0, (n.val, 0)) := rfl

theorem vertToRaw_callPort {l : Fin I.numComps} (b : I.toGraph.Box l) :
    I.vertToRaw (.callPort b) = (1, (b.val, 0)) := rfl

theorem vertToRaw_retPort {l : Fin I.numComps} (b : I.toGraph.Box l)
    (d : I.toGraph.ExitNode (I.toGraph.boxLabel l b)) :
    I.vertToRaw (.retPort b d) = (2, (b.val, d.1.val)) := rfl

theorem vertToRaw_injective (l : Fin I.numComps) :
    Function.Injective (I.vertToRaw (l := l)) := by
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
@[expose] def edgeToRaw {l : Fin I.numComps} (e : I.toGraph.Vertex l × I.toGraph.Vertex l) :
    RawEdge :=
  (I.vertToRaw e.1, I.vertToRaw e.2)

theorem edgeToRaw_apply {l : Fin I.numComps} (e : I.toGraph.Vertex l × I.toGraph.Vertex l) :
    I.edgeToRaw e =
    (I.vertToRaw e.1, I.vertToRaw e.2) := rfl

theorem edgeToRaw_injective (l : Fin I.numComps) :
    Function.Injective (I.edgeToRaw (l := l)) := fun _ _ h =>
  Prod.ext (I.vertToRaw_injective l (Prod.mk.inj h).1) (I.vertToRaw_injective l (Prod.mk.inj h).2)

theorem vertToRaw_destOfRaw {l : Fin I.numComps} {dst : RawDest}
    (hd : rawDestWF (I.comp l) dst = true) :
    I.vertToRaw (I.destOfRaw l dst hd).1 = rawDestToVert dst := by
  unfold destOfRaw rawDestToVert
  by_cases hb : dst.1 = true
  · simp only [hb, ↓reduceDIte, ↓reduceIte, vertToRaw]
  · simp only [hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, vertToRaw]

/-- `rawVertList I.raw.1 l.val` is duplicate-free and has exact length `|V_l|`. -/
theorem rawVertList_nodup_and_card (l : Fin I.numComps) :
    (rawVertList I.raw.1 l.val).Nodup ∧
      (rawVertList I.raw.1 l.val).length = Fintype.card (I.toGraph.Vertex l) := by
  have hget : I.raw.1.getD l.val defaultRawComp = I.comp l := I.comp_eq_getD l
  have hbox_ex : ∀ b : Fin (rawBoxLabels (I.comp l)).length,
      I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b.val 0) defaultRawComp =
        I.comp (I.toGraph.boxLabel l b) := by
    intro b
    have hbg : (rawBoxLabels (I.comp l)).getD b.val 0 = (rawBoxLabels (I.comp l))[b.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    rw [hbg]; exact I.comp_eq_getD (I.toGraph.boxLabel l b)
  have hnd : (rawVertList I.raw.1 l.val).Nodup := by
    unfold rawVertList
    rw [hget, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) List.nodup_range,
        List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) List.nodup_range,
        fun x hx y hy hxy => ?_⟩, ?_, fun x hx y hy hxy => ?_⟩
    · simp only [List.mem_map] at hx hy
      obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, rfl⟩ := hy; simp at hxy
    · rw [List.nodup_flatMap]
      refine ⟨fun b hb => ?_, List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
      · have hbl : b < (rawBoxLabels (I.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩]
        exact List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
          (rawCompWF_parts (I.comp_wf _)).2.1
      · simp only [List.mem_map] at hx hy
        obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, heq⟩ := hy
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
      obtain ⟨_, -, _, -, rfl⟩ := hy
      rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp at hxy
  have hmem_iff : ∀ rv : RawVert,
      rv ∈ rawVertList I.raw.1 l.val ↔ ∃ v : I.toGraph.Vertex l, I.vertToRaw v = rv := by
    intro rv
    unfold rawVertList
    rw [hget]
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    constructor
    · rintro ((⟨n, hn, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, d, hd, rfl⟩)
      · exact ⟨.node ⟨n, hn⟩, rfl⟩
      · exact ⟨.callPort ⟨b, hb⟩, rfl⟩
      · rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl : d < rawNumNodes (I.comp (I.toGraph.boxLabel l ⟨b, hb⟩)) :=
          (rawCompWF_parts (I.comp_wf _)).2.2.1 d hd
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
  have hfs : (rawVertList I.raw.1 l.val).toFinset = Finset.univ.image (I.vertToRaw (l := l)) := by
    ext rv; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, hmem_iff]
  rw [hfs, Finset.card_image_of_injective _ (I.vertToRaw_injective l), Finset.card_univ]

theorem rawMaxVerts_eq : rawMaxVerts I.raw.1 = I.toGraph.maxVertexCard := by
  have hfold : ∀ (xs : List ℕ) (acc : ℕ),
      xs.foldl (fun a l => max a (rawVertList I.raw.1 l).length) acc =
        acc ∨ ∃ l ∈ xs, xs.foldl (fun a l => max a (rawVertList I.raw.1 l).length) acc =
          (rawVertList I.raw.1 l).length := by
    intro xs
    induction xs with
    | nil => intro acc; exact .inl rfl
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      rcases ih (max acc (rawVertList I.raw.1 x).length) with h | ⟨l, hl, heq⟩
      · rw [h]
        rcases max_choice acc (rawVertList I.raw.1 x).length with h1 | h2
        · exact .inl h1
        · exact .inr ⟨x, List.mem_cons_self, h2⟩
      · exact .inr ⟨l, List.mem_cons_of_mem x hl, heq⟩
  have hge : ∀ (xs : List ℕ) (acc : ℕ),
      acc ≤ xs.foldl (fun a l => max a (rawVertList I.raw.1 l).length) acc ∧
      ∀ l ∈ xs, (rawVertList I.raw.1 l).length ≤
        xs.foldl (fun a l => max a (rawVertList I.raw.1 l).length) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc (rawVertList I.raw.1 x).length)
      refine ⟨(le_max_left _ _).trans h1, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 l hmem
  apply le_antisymm
  · rcases hfold (List.range I.raw.1.length) 0 with h0 | ⟨l, hl, heq⟩
    · change rawMaxVerts I.raw.1 ≤ _; rw [rawMaxVerts, h0]; exact Nat.zero_le _
    · change rawMaxVerts I.raw.1 ≤ _; rw [rawMaxVerts, heq]
      have hll : l < I.numComps := List.mem_range.mp hl
      rw [(I.rawVertList_nodup_and_card ⟨l, hll⟩).2]
      exact Finset.le_sup' (fun j : Fin I.numComps => Fintype.card (I.toGraph.Vertex j))
        (Finset.mem_univ ⟨l, hll⟩)
  · apply Finset.sup'_le
    intro l _
    rw [← (I.rawVertList_nodup_and_card l).2]
    exact (hge (List.range I.raw.1.length) 0).2 l.val (List.mem_range.mpr l.isLt)

/-- `rawCompEdges I.raw.1 l.val` is duplicate-free and enumerates `I.toGraph.flowEdges l` via
`edgeToRaw`. -/
theorem rawCompEdges_spec (l : Fin I.numComps) :
    (rawCompEdges I.raw.1 l.val).Nodup ∧
      ∀ re : RawEdge, re ∈ rawCompEdges I.raw.1 l.val ↔
        ∃ e ∈ I.toGraph.flowEdges l, I.edgeToRaw e = re := by
  have hget : I.raw.1.getD l.val defaultRawComp = I.comp l := I.comp_eq_getD l
  have hbox_ex : ∀ b : Fin (rawBoxLabels (I.comp l)).length,
      I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b.val 0) defaultRawComp =
        I.comp (I.toGraph.boxLabel l b) := by
    intro b
    have hbg : (rawBoxLabels (I.comp l)).getD b.val 0 = (rawBoxLabels (I.comp l))[b.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    rw [hbg]; exact I.comp_eq_getD (I.toGraph.boxLabel l b)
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
      · have hbl : b < (rawBoxLabels (I.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩, List.nodup_flatMap]
        refine ⟨fun _ _ => hpair_nd _ _,
          List.Pairwise.imp (fun hne x hx hy => ?_) (rawCompWF_parts (I.comp_wf _)).2.1⟩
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
      · have hbl : b < (rawBoxLabels (I.comp l)).length := List.mem_range.mp hb
        rw [hbox_ex ⟨b, hbl⟩]
        exact List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
          (rawCompWF_parts (I.comp_wf _)).2.1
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
      · let u : I.toGraph.Source l :=
          ⟨.node ⟨n, hn⟩, fun hm => hne (Finset.mem_filter.mp hm).2⟩
        exact ⟨(u.1, (I.toGraph.s0 l u).1), I.toGraph.s0_mem_flowEdges l u,
          Prod.ext rfl (I.vertToRaw_destOfRaw (lookupNodeRule_wf (I.comp_wf l) hn hne).1)⟩
      · let u : I.toGraph.Source l :=
          ⟨.node ⟨n, hn⟩, fun hm => hne (Finset.mem_filter.mp hm).2⟩
        exact ⟨(u.1, (I.toGraph.s1 l u).1), I.toGraph.s1_mem_flowEdges l u,
          Prod.ext rfl (I.vertToRaw_destOfRaw (lookupNodeRule_wf (I.comp_wf l) hn hne).2)⟩
      · have hd' := hd; rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (I.comp_wf _)).2.2.1 d hd
        let u : I.toGraph.Source l :=
          ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, trivial⟩
        exact ⟨(u.1, (I.toGraph.s0 l u).1), I.toGraph.s0_mem_flowEdges l u,
          Prod.ext rfl (I.vertToRaw_destOfRaw (lookupRetRule_wf (I.comp_wf l) hb hd').1)⟩
      · have hd' := hd; rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (I.comp_wf _)).2.2.1 d hd
        let u : I.toGraph.Source l :=
          ⟨.retPort ⟨b, hb⟩ ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, trivial⟩
        exact ⟨(u.1, (I.toGraph.s1 l u).1), I.toGraph.s1_mem_flowEdges l u,
          Prod.ext rfl (I.vertToRaw_destOfRaw (lookupRetRule_wf (I.comp_wf l) hb hd').2)⟩
      · rw [hbox_ex ⟨b, hb⟩] at hd
        have hdl := (rawCompWF_parts (I.comp_wf _)).2.2.1 d hd
        let dn : I.toGraph.ExitNode (I.toGraph.boxLabel l ⟨b, hb⟩) :=
          ⟨⟨d, hdl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        exact ⟨(.callPort ⟨b, hb⟩, .retPort ⟨b, hb⟩ dn),
          I.toGraph.boxEdge_mem_flowEdges l ⟨b, hb⟩ dn, rfl⟩
    · rintro ⟨e, he, rfl⟩
      rcases I.toGraph.mem_flowEdges_iff.mp he with hi | hp
      · obtain ⟨⟨uv, huv⟩, rfl | rfl⟩ := I.toGraph.mem_internalEdges_iff.mp hi
        · cases uv with
          | node n =>
            have hne : n.val ∉ rawExits (I.comp l) :=
              fun hm => huv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact .inl (.inl ⟨n.val, ⟨n.isLt, hne⟩,
              .inl (Prod.ext rfl
                (I.vertToRaw_destOfRaw (lookupNodeRule_wf (I.comp_wf l) n.isLt hne).1))⟩)
          | callPort _ => exact huv.elim
          | retPort b d =>
            have hd' : d.1.val ∈ rawExits
                (I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b.val 0) defaultRawComp) := by
              rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2
            exact .inl (.inr ⟨b.val, b.isLt, d.1.val, hd',
              .inl (Prod.ext rfl
                (I.vertToRaw_destOfRaw (lookupRetRule_wf (I.comp_wf l) b.isLt hd').1))⟩)
        · cases uv with
          | node n =>
            have hne : n.val ∉ rawExits (I.comp l) :=
              fun hm => huv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact .inl (.inl ⟨n.val, ⟨n.isLt, hne⟩,
              .inr (Prod.ext rfl
                (I.vertToRaw_destOfRaw (lookupNodeRule_wf (I.comp_wf l) n.isLt hne).2))⟩)
          | callPort _ => exact huv.elim
          | retPort b d =>
            have hd' : d.1.val ∈ rawExits
                (I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b.val 0) defaultRawComp) := by
              rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2
            exact .inl (.inr ⟨b.val, b.isLt, d.1.val, hd',
              .inr (Prod.ext rfl
                (I.vertToRaw_destOfRaw (lookupRetRule_wf (I.comp_wf l) b.isLt hd').2))⟩)
      · obtain ⟨b, d, rfl⟩ := I.toGraph.mem_potentialEdges_iff.mp hp
        refine .inr ⟨b.val, b.isLt, d.1.val, ?_, rfl⟩
        rw [hbox_ex b]; exact (Finset.mem_filter.mp d.2).2

theorem rawAllEdges_nodup : (rawAllEdges I.raw.1).Nodup := by
  unfold rawAllEdges
  rw [List.nodup_flatMap]
  refine ⟨fun l hl => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      (I.rawCompEdges_spec ⟨l, List.mem_range.mp hl⟩).1,
    List.Pairwise.imp (fun hne x hx hy => ?_) List.nodup_range⟩
  simp only [List.mem_map] at hx hy
  obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, heq⟩ := hy
  exact hne (Prod.mk.inj heq).1.symm

/-- Bit-width `2 * max_l |V_l| + 2` of each flow coordinate on `I`. -/
@[expose] def coordBits : ℕ := rawCoordBits I.raw.1

theorem coordBits_apply :
    I.coordBits = rawCoordBits I.raw.1 := rfl

/-- Total packed flow bit-width `|rawAllEdges| · coordBits` of `I`. -/
@[expose] def flowBitWidth : ℕ := rawFlowBitWidth I.raw.1

theorem flowBitWidth_apply :
    I.flowBitWidth = rawFlowBitWidth I.raw.1 := rfl

theorem maxFlowBound_lt_two_pow_coordBits :
    I.toGraph.maxFlowBound < 2 ^ I.coordBits := by
  simp only [coordBits, rawCoordBits, I.rawMaxVerts_eq, RecArrivalGraph.maxFlowBound_eq, pow_add]
  have : 1 ≤ 2 ^ (2 * I.toGraph.maxVertexCard) := Nat.one_le_two_pow
  omega

/-- Look up the semantic coordinate of a `RawGlobalEdge` in `X : I.toGraph.RecFlow`. -/
@[expose] noncomputable def evalGlobalEdge (X : I.toGraph.RecFlow) (ge : RawGlobalEdge) : ℕ :=
  by classical exact
    if hl : ge.1 < I.numComps then
      if hex : ∃ e ∈ I.toGraph.flowEdges ⟨ge.1, hl⟩, I.edgeToRaw e = ge.2 then
        (X ⟨ge.1, hl⟩) hex.choose
      else 0
    else 0

theorem evalGlobalEdge_apply (X : I.toGraph.RecFlow) (ge : RawGlobalEdge) :
    I.evalGlobalEdge X ge =
    by classical exact
      if hl : ge.1 < I.numComps then
        if hex : ∃ e ∈ I.toGraph.flowEdges ⟨ge.1, hl⟩, I.edgeToRaw e = ge.2 then
          (X ⟨ge.1, hl⟩) hex.choose
        else 0
      else 0 := rfl

/-- Pack a recursive flow tuple `X : I.toGraph.RecFlow` into a fixed-width bitstring of length
`I.flowBitWidth` (`local-rec-arrival.tex:347`). -/
@[expose] noncomputable def encodeFlow (X : I.toGraph.RecFlow) : List Bool :=
  (rawAllEdges I.raw.1).flatMap fun ge => natToFixedBits I.coordBits (I.evalGlobalEdge X ge)

/-- Unpack any bitstring `w : List Bool` into a semantic flow tuple `I.toGraph.RecFlow` (supported
on `flowEdges`). -/
@[expose] def unpackFlow (w : List Bool) : I.toGraph.RecFlow :=
  fun l e =>
    if e ∈ I.toGraph.flowEdges l then lookupPackedFlow I.raw.1 w l.val (I.edgeToRaw e) else 0

theorem unpackFlow_apply (w : List Bool) :
    I.unpackFlow w =
    fun l e =>
      if e ∈ I.toGraph.flowEdges l then lookupPackedFlow I.raw.1 w l.val (I.edgeToRaw e) else 0 :=
        rfl

/-- Exact validation of packed `ℱ^N` bitstrings: length equals `I.flowBitWidth` and every
`I.coordBits`-bit slice represents a natural number `≤ I.toGraph.maxFlowBound`. -/
@[expose] def isValidFlowBits (w : List Bool) : Bool :=
  decide (w.length = I.flowBitWidth) &&
  (List.range (rawAllEdges I.raw.1).length).all fun idx =>
    decide (readFlowSlice I.coordBits w idx ≤ I.toGraph.maxFlowBound)

theorem isValidFlowBits_apply (w : List Bool) :
    I.isValidFlowBits w = (
    decide (w.length = I.flowBitWidth) &&
    (List.range (rawAllEdges I.raw.1).length).all fun idx =>
      decide (readFlowSlice I.coordBits w idx ≤ I.toGraph.maxFlowBound)) := rfl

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
theorem length_encodeFlow (X : I.toGraph.RecFlow) :
    (I.encodeFlow X).length = I.flowBitWidth := by
  have hlen : ∀ xs : List RawGlobalEdge,
      (xs.flatMap fun ge => natToFixedBits I.coordBits (I.evalGlobalEdge X ge)).length =
        xs.length * I.coordBits := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact hlen (rawAllEdges I.raw.1)

@[simp]
theorem encodeFlow_zeroFlow :
    I.encodeFlow I.toGraph.zeroFlow = List.replicate I.flowBitWidth false := by
  have hev : ∀ ge, I.evalGlobalEdge I.toGraph.zeroFlow ge = 0 := by
    intro ge; classical unfold evalGlobalEdge; split_ifs <;> rfl
  have hrep : ∀ xs : List RawGlobalEdge,
      (xs.flatMap fun _ => List.replicate I.coordBits false) =
        List.replicate (xs.length * I.coordBits) false := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm _ I.coordBits,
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

theorem lookupPackedFlow_encodeFlow {X : I.toGraph.RecFlow}
    (hb : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X)
    (l : Fin I.numComps) {e : I.toGraph.Vertex l × I.toGraph.Vertex l}
    (he : e ∈ I.toGraph.flowEdges l) :
    lookupPackedFlow I.raw.1 (I.encodeFlow X) l.val (I.edgeToRaw e) = X l e := by
  have hmem : (l.val, I.edgeToRaw e) ∈ rawAllEdges I.raw.1 := by
    simp only [rawAllEdges, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨l.val, l.isLt, I.edgeToRaw e, (I.rawCompEdges_spec l).2 _ |>.mpr ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
  have hfind : (rawAllEdges I.raw.1).findIdx? (fun ge => decide (ge = (l.val, I.edgeToRaw e))) =
      some idx := by
    rw [← hidx_eq]; exact findIdx?_eq_of_nodup I.rawAllEdges_nodup hidx_lt
  unfold lookupPackedFlow
  rw [hfind]
  change fixedBitsToNat (((I.encodeFlow X).drop (idx * I.coordBits)).take I.coordBits) = X l e
  rw [encodeFlow, flatMap_fixed_slice I.coordBits _ (fun _ => length_natToFixedBits _ _) _ idx
    hidx_lt, hidx_eq]
  have hev : I.evalGlobalEdge X (l.val, I.edgeToRaw e) = X l e := by
    classical
    unfold evalGlobalEdge
    have hex : ∃ e' ∈ I.toGraph.flowEdges l, I.edgeToRaw e' = I.edgeToRaw e := ⟨e, he, rfl⟩
    rw [dite_eq_left l.isLt, dite_eq_left hex]
    exact congrArg (X l) (I.edgeToRaw_injective l hex.choose_spec.2)
  rw [hev]
  exact fixedBitsToNat_natToFixedBits I.coordBits (X l e)
    (lt_of_le_of_lt (hb.2 l e he) I.maxFlowBound_lt_two_pow_coordBits)

@[simp]
theorem unpackFlow_encodeFlow {X : I.toGraph.RecFlow}
    (hb : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X) :
    I.unpackFlow (I.encodeFlow X) = X := by
  funext l e
  unfold unpackFlow
  by_cases he : e ∈ I.toGraph.flowEdges l
  · rw [ite_eq_left he, I.lookupPackedFlow_encodeFlow hb l he]
  · rw [ite_eq_right he, hb.1 l e he]

theorem encodeFlow_injective {X₁ X₂ : I.toGraph.RecFlow}
    (h₁ : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X₁)
    (h₂ : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X₂)
    (heq : I.encodeFlow X₁ = I.encodeFlow X₂) : X₁ = X₂ := by
  rw [← I.unpackFlow_encodeFlow h₁, heq, I.unpackFlow_encodeFlow h₂]

theorem isValidFlowBits_encodeFlow {X : I.toGraph.RecFlow}
    (hb : I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound X) :
    I.isValidFlowBits (I.encodeFlow X) = true := by
  simp only [isValidFlowBits, I.length_encodeFlow, decide_true, Bool.true_and, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  intro idx hidx
  change fixedBitsToNat (((I.encodeFlow X).drop (idx * I.coordBits)).take I.coordBits) ≤ _
  rw [encodeFlow, flatMap_fixed_slice I.coordBits _ (fun _ => length_natToFixedBits _ _) _ idx hidx]
  have hle : I.evalGlobalEdge X (rawAllEdges I.raw.1)[idx] ≤ I.toGraph.maxFlowBound := by
    classical
    unfold evalGlobalEdge
    by_cases h1 : (rawAllEdges I.raw.1)[idx].1 < I.numComps
    · rw [dite_eq_left h1]
      by_cases h2 : ∃ e ∈ I.toGraph.flowEdges ⟨_, h1⟩,
          I.edgeToRaw e = (rawAllEdges I.raw.1)[idx].2
      · rw [dite_eq_left h2]; exact hb.2 ⟨_, h1⟩ h2.choose h2.choose_spec.1
      · rw [dite_eq_right h2]; exact Nat.zero_le _
    · rw [dite_eq_right h1]; exact Nat.zero_le _
  rw [fixedBitsToNat_natToFixedBits _ _ (lt_of_le_of_lt hle I.maxFlowBound_lt_two_pow_coordBits)]
  exact hle

theorem unpackFlow_isBoundedFlow_and_encode {w : List Bool} (hw : I.isValidFlowBits w = true) :
    I.toGraph.IsBoundedFlow I.toGraph.maxFlowBound (I.unpackFlow w) ∧
      I.encodeFlow (I.unpackFlow w) = w := by
  simp only [isValidFlowBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨hlen, hslice⟩ := hw
  have hfind_self : ∀ idx (h : idx < (rawAllEdges I.raw.1).length),
      (rawAllEdges I.raw.1).findIdx? (fun ge => decide (ge = (rawAllEdges I.raw.1)[idx])) =
        some idx :=
    fun _ h => findIdx?_eq_of_nodup I.rawAllEdges_nodup h
  refine ⟨⟨fun l e he => ite_eq_right he, fun l e he => ?_⟩, ?_⟩
  · simp only [unpackFlow, he, ↓reduceIte, lookupPackedFlow]
    cases hf : (rawAllEdges I.raw.1).findIdx? (fun ge => decide (ge = (l.val, I.edgeToRaw e))) with
    | none => exact Nat.zero_le _
    | some idx =>
      have hlt : idx < (rawAllEdges I.raw.1).length :=
        (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
      exact hslice idx hlt
  · have hchunks : ∀ n ≤ (rawAllEdges I.raw.1).length,
        (((rawAllEdges I.raw.1).take n).flatMap fun ge =>
          natToFixedBits I.coordBits (I.evalGlobalEdge (I.unpackFlow w) ge)) =
        w.take (n * I.coordBits) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < (rawAllEdges I.raw.1).length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, ih (by omega),
          List.flatMap_singleton]
        set ge := (rawAllEdges I.raw.1)[n]
        have hmem_ge : ge ∈ rawAllEdges I.raw.1 := List.getElem_mem hlt
        simp only [rawAllEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hmem_ge
        obtain ⟨lv, hlv0, re, hre, hge_eq⟩ := hmem_ge
        have hlv : lv < I.numComps := hlv0
        obtain ⟨e, he, her⟩ := (I.rawCompEdges_spec ⟨lv, hlv⟩).2 re |>.mp hre
        have hev : I.evalGlobalEdge (I.unpackFlow w) ge = readFlowSlice I.coordBits w n := by
          classical
          rw [← hge_eq, ← her]
          unfold evalGlobalEdge
          have hex : ∃ e' ∈ I.toGraph.flowEdges ⟨lv, hlv⟩,
              I.edgeToRaw e' = I.edgeToRaw e := ⟨e, he, rfl⟩
          rw [dite_eq_left hlv, dite_eq_left hex]
          have hch : hex.choose = e := I.edgeToRaw_injective ⟨lv, hlv⟩ hex.choose_spec.2
          rw [hch]
          simp only [unpackFlow, he, ↓reduceIte, lookupPackedFlow, her, hge_eq]
          rw [hfind_self n hlt]; rfl
        have hsl_len : ((w.drop (n * I.coordBits)).take I.coordBits).length = I.coordBits := by
          rw [List.length_take, List.length_drop, hlen]
          change min I.coordBits ((rawAllEdges I.raw.1).length * I.coordBits - n * I.coordBits) = _
          have : I.coordBits ≤ ((rawAllEdges I.raw.1).length - n) * I.coordBits :=
            Nat.le_mul_of_pos_left _ (by omega)
          rw [← Nat.sub_mul]; omega
        have hnt : natToFixedBits I.coordBits (readFlowSlice I.coordBits w n) =
            (w.drop (n * I.coordBits)).take I.coordBits := by
          have h0 := natToFixedBits_fixedBitsToNat ((w.drop (n * I.coordBits)).take I.coordBits)
          rwa [hsl_len] at h0
        rw [hev, hnt, ← List.take_add, Nat.succ_mul]
    have hall := hchunks (rawAllEdges I.raw.1).length le_rfl
    rw [List.take_length] at hall
    exact hall.trans (List.take_of_length_le hlen.le)

/-- Explicit polynomial length bound `flowBitWidth I ≤ 12 * (|enc I| + 1) ^ 5`. -/
theorem flowBitWidth_poly_le :
    I.flowBitWidth ≤ 12 * ((encRecursiveArrival I).length + 1) ^ 5 := by
  set L := (encRecursiveArrival I).length
  have hcomp_le : ∀ l : Fin I.numComps,
      rawNumNodes (I.comp l) ≤ L ∧ (rawBoxLabels (I.comp l)).length ≤ L ∧
        (rawExits (I.comp l)).length ≤ L := by
    intro l
    have hmem : (encRawComponent (I.comp l)).length ≤ L := by
      have h1 : (encRawComponent (I.comp l)).length ≤ (encList encRawComponent I.raw.1).length :=
        length_le_encList_of_mem encRawComponent (List.getElem_mem l.isLt)
      have h2 : (encList encRawComponent I.raw.1).length ≤ L :=
        length_le_encPair_left (encList encRawComponent) encNat I.raw
      exact h1.trans h2
    dsimp only [encRawComponent] at hmem
    simp only [length_encPair] at hmem
    have hun : (encUnary (rawNumNodes (I.comp l))).length = rawNumNodes (I.comp l) :=
      List.length_replicate
    have hbl := length_le_length_encList encNat (rawBoxLabels (I.comp l))
    have hex := length_le_length_encList encNat (rawExits (I.comp l))
    dsimp only [rawNumNodes, rawBoxLabels, rawExits] at hun hbl hex ⊢
    omega
  have hk_le : I.numComps ≤ L :=
    (length_le_length_encList encRawComponent I.raw.1).trans
      (length_le_encPair_left (encList encRawComponent) encNat I.raw)
  have hvert_le : ∀ l : Fin I.numComps, (rawVertList I.raw.1 l.val).length ≤ (L + 1) ^ 2 := by
    intro l
    obtain ⟨hn, hb, -⟩ := hcomp_le l
    unfold rawVertList
    rw [I.comp_eq_getD l]
    simp only [List.length_append, List.length_map, List.length_range]
    have hflat : ((List.range (rawBoxLabels (I.comp l)).length).flatMap fun b =>
        (rawExits (I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b 0) defaultRawComp)).map
          fun d => (2, (b, d))).length ≤ (rawBoxLabels (I.comp l)).length * L := by
      rw [List.length_flatMap]
      have hbound : ∀ b ∈ List.range (rawBoxLabels (I.comp l)).length,
          ((rawExits (I.raw.1.getD ((rawBoxLabels (I.comp l)).getD b 0) defaultRawComp)).map
            fun d => (2, (b, d))).length ≤ L := by
        intro b hbm
        rw [List.length_map]
        have hbl : b < (rawBoxLabels (I.comp l)).length := List.mem_range.mp hbm
        have hbg : (rawBoxLabels (I.comp l)).getD b 0 = (rawBoxLabels (I.comp l))[b] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl, Option.getD_some]
        rw [hbg, I.comp_eq_getD ⟨_, I.boxLabel_lt l ⟨b, hbl⟩⟩]
        exact (hcomp_le _).2.2
      calc ((List.range (rawBoxLabels (I.comp l)).length).map _).sum
          ≤ ((List.range (rawBoxLabels (I.comp l)).length).map fun _ => L).sum :=
            List.sum_le_sum hbound
        _ = (rawBoxLabels (I.comp l)).length * L := by simp
    nlinarith
  have hmax_le : rawMaxVerts I.raw.1 ≤ (L + 1) ^ 2 := by
    rw [I.rawMaxVerts_eq]
    apply Finset.sup'_le
    intro l _
    rw [← (I.rawVertList_nodup_and_card l).2]
    exact hvert_le l
  have hcb_le : I.coordBits ≤ 4 * (L + 1) ^ 2 := by
    dsimp only [coordBits, rawCoordBits]; nlinarith
  have hedge_l : ∀ l : Fin I.numComps, (rawCompEdges I.raw.1 l.val).length ≤ 3 * (L + 1) ^ 2 := by
    intro l
    have hcard : (rawCompEdges I.raw.1 l.val).length = (I.toGraph.flowEdges l).card := by
      rw [← List.toFinset_card_of_nodup (I.rawCompEdges_spec l).1]
      have hfs : (rawCompEdges I.raw.1 l.val).toFinset =
          (I.toGraph.flowEdges l).image I.edgeToRaw := by
        ext re; simp only [List.mem_toFinset, Finset.mem_image, (I.rawCompEdges_spec l).2]
      rw [hfs, Finset.card_image_of_injective _ (I.edgeToRaw_injective l)]
    have hfe_le : (I.toGraph.flowEdges l).card ≤ 3 * Fintype.card (I.toGraph.Vertex l) := by
      let E0 := Finset.univ.image fun u : I.toGraph.Source l => (u.1, (I.toGraph.s0 l u).1)
      let E1 := Finset.univ.image fun u : I.toGraph.Source l => (u.1, (I.toGraph.s1 l u).1)
      have hsub : I.toGraph.flowEdges l ⊆ (E0 ∪ E1) ∪ I.toGraph.potentialEdges l := by
        intro e he
        rcases I.toGraph.mem_flowEdges_iff.mp he with hi | hp
        · obtain ⟨u, rfl | rfl⟩ := I.toGraph.mem_internalEdges_iff.mp hi
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
        · exact Finset.mem_union_right _ hp
      have hpe_le : (I.toGraph.potentialEdges l).card ≤ Fintype.card (I.toGraph.Vertex l) := by
        calc (I.toGraph.potentialEdges l).card
            = ((I.toGraph.potentialEdges l).image Prod.snd).card := by
              refine (Finset.card_image_of_injOn fun e1 h1 e2 h2 h => ?_).symm
              obtain ⟨b1, d1, rfl⟩ := I.toGraph.mem_potentialEdges_iff.mp h1
              obtain ⟨b2, d2, rfl⟩ := I.toGraph.mem_potentialEdges_iff.mp h2
              dsimp only at h
              injection h with hb hd; subst hb; cases eq_of_heq hd; rfl
          _ ≤ Fintype.card (I.toGraph.Vertex l) := Finset.card_le_univ _
      have hsrc : Fintype.card (I.toGraph.Source l) ≤ Fintype.card (I.toGraph.Vertex l) :=
        Fintype.card_subtype_le _
      calc (I.toGraph.flowEdges l).card
          ≤ ((E0 ∪ E1) ∪ I.toGraph.potentialEdges l).card := Finset.card_le_card hsub
        _ ≤ (E0.card + E1.card) + (I.toGraph.potentialEdges l).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ (Fintype.card (I.toGraph.Source l) + Fintype.card (I.toGraph.Source l)) +
              Fintype.card (I.toGraph.Vertex l) :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) hpe_le
        _ ≤ 3 * Fintype.card (I.toGraph.Vertex l) := by omega
    rw [hcard]
    calc (I.toGraph.flowEdges l).card
        ≤ 3 * (rawVertList I.raw.1 l.val).length := by
          rw [(I.rawVertList_nodup_and_card l).2]; exact hfe_le
      _ ≤ 3 * (L + 1) ^ 2 := Nat.mul_le_mul_left 3 (hvert_le l)
  have hall_le : (rawAllEdges I.raw.1).length ≤ 3 * I.numComps * (L + 1) ^ 2 := by
    unfold rawAllEdges
    rw [List.length_flatMap]
    calc ((List.range I.raw.1.length).map fun l =>
            ((rawCompEdges I.raw.1 l).map fun e => (l, e)).length).sum
        ≤ ((List.range I.raw.1.length).map fun _ => 3 * (L + 1) ^ 2).sum := by
          apply List.sum_le_sum
          intro l hl; rw [List.length_map]
          exact hedge_l ⟨l, List.mem_range.mp hl⟩
      _ = 3 * I.numComps * (L + 1) ^ 2 := by
          simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
            numComps]
          ring
  calc I.flowBitWidth
      = (rawAllEdges I.raw.1).length * I.coordBits := rfl
    _ ≤ (3 * I.numComps * (L + 1) ^ 2) * (4 * (L + 1) ^ 2) := Nat.mul_le_mul hall_le hcb_le
    _ = 12 * (L + 1) ^ 4 * I.numComps := by ring
    _ ≤ 12 * (L + 1) ^ 4 * (L + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 12 * (L + 1) ^ 5 := by ring

end RecursiveArrivalInstance

/-- **Problem `Search Recursive Arrival` (`prob:search-recursive-arrival`,
`local-rec-arrival.tex:363-372`):** given a Recursive Arrival instance `I`, find the (fixed-width
binary encoded) finished run-like recursive switching flow `X ∈ 𝒳 ∩ ℱ^N` on `I.toGraph`
(complete at an exit `d ∈ Ex_1`, lassoed, or just-overflowing). -/
@[expose] def SearchRecursiveArrival (I : RecursiveArrivalInstance) (w : List Bool) : Prop :=
  ∃ X : I.toGraph.RecFlow,
    I.toGraph.IsRunLikeRSF X ∧ I.toGraph.IsFinishedRSF X ∧ w = I.encodeFlow X

/-- Every Recursive Arrival instance `I` has a *unique* `SearchRecursiveArrival` witness `w`
(guaranteeing totality and uniqueness for `UEOPL`). -/
theorem searchRecursiveArrival_existsUnique (I : RecursiveArrivalInstance) :
    ∃! w : List Bool, SearchRecursiveArrival I w := by
  obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, huniq⟩ := I.toGraph.existsUnique_finished_runLikeRSF
  refine ⟨I.encodeFlow X₀, ⟨X₀, hrl₀, hfin₀, rfl⟩, fun w ⟨X, hrl, hfin, hw⟩ => ?_⟩
  rw [hw, huniq X ⟨hrl, hfin⟩]

/-- A `SearchRecursiveArrival` witness `w` directly decides `RecursiveArrival`:
`I ∈ RecursiveArrival` iff the unpacked flow `X = I.unpackFlow w` is complete with `d^1_X = d`, and
`¬I.toGraph.Terminates` iff `X` is not complete (i.e., lassoed or just-overflowing). -/
theorem searchRecursiveArrival_decides {I : RecursiveArrivalInstance} {w : List Bool}
    (hw : SearchRecursiveArrival I w) :
    (I ∈ RecursiveArrival ↔
      I.toGraph.IsCompleteRSF (I.unpackFlow w) ∧
        I.toGraph.currVertex 0 (I.unpackFlow w 0) = .node I.targetExit.1) ∧
    (¬I.toGraph.Terminates ↔ ¬I.toGraph.IsCompleteRSF (I.unpackFlow w)) := by
  obtain ⟨X, hrl, hfin, rfl⟩ := hw
  have hb := hrl.isBoundedFlow_of_isFinishedRSF hfin
  rw [I.unpackFlow_encodeFlow hb]
  refine ⟨⟨fun hterm => ?_, fun ⟨hc, hv⟩ => ?_⟩, ⟨fun hnt hc => ?_, fun hnc => ?_⟩⟩
  · rcases hfin with hc | ⟨hl, -⟩ | ⟨-, hov, -⟩
    · obtain ⟨d₀, hv₀, ht₀⟩ := hrl.terminates_of_isCompleteRSF hc
      exact ⟨hc, I.toGraph.compTerminatesAt_unique ht₀ hterm ▸ hv₀⟩
    · exact (hrl.not_terminates_of_isLassoedRSF hl ⟨_, hterm⟩).elim
    · exact (hrl.not_terminates_of_isOverflowing hov ⟨_, hterm⟩).elim
  · exact (I.toGraph.terminatesAt_iff_exists_finished_complete I.targetExit.1 I.targetExit.2).mpr
      ⟨X, hb, hrl, hfin, hc, hv⟩
  · obtain ⟨d₀, -, ht₀⟩ := hrl.terminates_of_isCompleteRSF hc
    exact hnt ⟨d₀.1, ht₀⟩
  · exact I.toGraph.not_terminates_iff_exists_finished_noncomplete.mpr ⟨X, hb, hrl, hfin, hnc⟩

end Papers.arxiv_2310_01004
