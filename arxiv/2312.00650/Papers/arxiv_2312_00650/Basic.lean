module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.SetTheory.Game.Impartial

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.SetTheory.Ordinal.Family

/-!
# Impartial Rulegraphs, Gamegraphs, Outcomes, Nim-Numbers, and Disjunctive Sums

This module formalizes the foundational definitions and results of `arXiv:2312.00650`
(Preliminaries and Impartial Rulegraphs and Gamegraphs) on Mathlib's canonical directed-graph
carrier `Digraph V`:

1. **Rulegraphs and subpositions**: `IsRulegraph`, `isRulegraph_iff_not_exists_infiniteWalk`,
   `IsSubposition`, `IsRulegraph.eq_of_isSubposition_symm`, `Rulegraph`, `Rulegraph.opt`, and
   `Rulegraph.IsTerminal`.
2. **Gamegraphs**: `IsGamegraph` and `Gamegraph` (rulegraphs with a unique source `start`
   from which every position is reachable).
3. **Outcomes**: `Outcome` (`P` and `N`), general winning-condition evaluation `outcomeOf`,
   `normalOutcome`, `misereOutcome`, and equivalence with `Digraph.IsPPosition` /
   `Digraph.IsNPosition` (`normalOutcome_eq_P_iff_isPPosition`).
4. **Finite reachability and counterexample**: `reachable_of_finite_unique_source`,
   `isGamegraph_of_finite_unique_source`, `Gamegraph.ofFiniteUniqueSource`, and `fig1Rulegraph`
   on `Option ℕ`.
5. **Subgamegraphs, rulegraph collections, and disjoint unions**: `Rulegraph.subgamegraph`,
   `Gamegraph.subgamegraphStartIso`, `IsRulegraphFor`, `Rulegraph.subgamegraphs`,
   `Rulegraph.sigma`, and `Rulegraph.disjointUnion`.
6. **Nim-numbers and formal birthdays**: `Rulegraph.nimNumber`, `Rulegraph.nimNumber_eq_grundy`,
   `Gamegraph.nimNumber_eq_of_iso`, `Rulegraph.fbd`, `Rulegraph.fbdRulegraph`,
   `fbdRulegraph_gamegraph`, and `Rulegraph.nimNumber_le_fbd`.
7. **Disjunctive sums and transfinite nim-addition**: `Rulegraph.sum`, `Gamegraph.sum`, `nimAdd`,
   `nimAdd_natCast_eq_xor`, and `nimNumber_sum`.
8. **One-pile Nim**: `nimGamegraph`, `nimNumber_nimGamegraph`, `nimLT`,
   `isRulegraphFor_nimLT_omega0`, `nimLT_omega0_unique_rep`, `isRulegraphFor_sigma_nimNat`, and
   `infinite_reps_sigma_nimNat`.

## Main declarations

- `IsRulegraph`, `isRulegraph_iff_not_exists_infiniteWalk`, `IsSubposition`, `Rulegraph`,
  `IsGamegraph`, `Gamegraph`
- `Outcome`, `outcomeOf`, `normalOutcome`, `misereOutcome`,
  `normalOutcome_eq_P_iff_isPPosition`
- `isGamegraph_of_finite_unique_source`, `Gamegraph.ofFiniteUniqueSource`, `fig1Rulegraph`,
  `fig1Rulegraph_not_isGamegraph`
- `Rulegraph.subgamegraph`, `Gamegraph.subgamegraphStartIso`, `IsRulegraphFor`,
  `Rulegraph.subgamegraphs`, `Rulegraph.sigma`, `Rulegraph.isRulegraphFor_sigma`
- `Rulegraph.nimNumber`, `Rulegraph.nimNumber_eq_grundy`, `Rulegraph.fbd`,
  `Rulegraph.fbdRulegraph`, `fbdRulegraph_gamegraph`, `Rulegraph.nimNumber_le_fbd`
- `Rulegraph.sum`, `Gamegraph.sum`, `nimAdd`, `nimAdd_natCast_eq_xor`, `nimNumber_sum`
- `nimGamegraph`, `nimNumber_nimGamegraph`, `nimLT`, `isRulegraphFor_nimLT_omega0`,
  `nimLT_omega0_unique_rep`, `isRulegraphFor_sigma_nimNat`

## Source correspondence

- `main.tex`:
  - Preliminaries and foundational structures: `IsRulegraph`, `IsSubposition`, `Rulegraph`,
    `IsGamegraph`, `Gamegraph`, `Outcome`, `outcomeOf`, `normalOutcome`, `misereOutcome`.
  - `\label{prop:reachable}` and `\label{fig:ruleset not game}`:
    `isGamegraph_of_finite_unique_source`, `Gamegraph.ofFiniteUniqueSource`, `fig1Rulegraph`,
    `fig1Rulegraph_not_isGamegraph`.
  - Subgamegraphs, disjoint unions, nim-numbers, formal birthdays, and sums:
    `Rulegraph.subgamegraph`, `Gamegraph.subgamegraphStartIso`, `IsRulegraphFor`,
    `Rulegraph.subgamegraphs`, `Rulegraph.sigma`, `Rulegraph.nimNumber`, `Rulegraph.fbd`,
    `fbdRulegraph_gamegraph`, `Rulegraph.sum`, `Gamegraph.sum`, `nimAdd`, `nimNumber_sum`.
  - `\label{exa:NIM}`: `nimGamegraph`, `nimNumber_nimGamegraph`, `nimLT`,
    `isRulegraphFor_nimLT_omega0`, `nimLT_omega0_unique_rep`, `isRulegraphFor_sigma_nimNat`,
    `infinite_reps_sigma_nimNat`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u

/-! ### 1. Rulegraphs and subpositions -/

section Rulegraphs

/-- A digraph `D` is a *rulegraph* if it admits no infinite directed walk, expressed by
well-foundedness of `flip D.Adj`. -/
def IsRulegraph {V : Type*} (D : Digraph V) : Prop := WellFounded (flip D.Adj)

/-- Definitional unfolding of `IsRulegraph`. -/
lemma isRulegraph_def {V : Type*} (D : Digraph V) :
    IsRulegraph D = WellFounded (flip D.Adj) := rfl

/-- Characterization of `IsRulegraph`. -/
@[grind =] theorem isRulegraph_iff {V : Type*} {D : Digraph V} :
    IsRulegraph D ↔ WellFounded (flip D.Adj) := .rfl

/-- A digraph is a rulegraph if and only if it has no infinite directed walk. -/
theorem isRulegraph_iff_not_exists_infiniteWalk {V : Type*} {D : Digraph V} :
    IsRulegraph D ↔ ¬ ∃ f : ℕ → V, ∀ n, D.Adj (f n) (f (n + 1)) := by
  rw [isRulegraph_iff, wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype, not_exists]
  rfl

/-- Every rulegraph is acyclic. -/
theorem IsRulegraph.isAcyclic {V : Type*} {D : Digraph V} (h : IsRulegraph D) : D.IsAcyclic :=
  Digraph.isAcyclic_of_wellFounded_flip h

/-- Any induced subdigraph of a rulegraph is a rulegraph. -/
theorem IsRulegraph.induce {V : Type*} {D : Digraph V} (h : IsRulegraph D) (S : Set V) :
    IsRulegraph (D.induce S) :=
  Subrelation.wf (r := InvImage (flip D.Adj) Subtype.val)
    (fun {_ _} hadj ↦ Digraph.induce_adj.mp hadj) (InvImage.wf Subtype.val h)

/-- Being a rulegraph transfers across digraph isomorphisms. -/
theorem IsRulegraph.iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (h : IsRulegraph D) : IsRulegraph E := Digraph.Iso.wellFounded_flip φ h

/-- A position `q` is a *subposition* of `p` in `D` if there is a directed walk (possibly of
length zero) from `p` to `q`. -/
def IsSubposition {V : Type*} (D : Digraph V) (p q : V) : Prop := Relation.ReflTransGen D.Adj p q

/-- Definitional unfolding of `IsSubposition`. -/
lemma isSubposition_def {V : Type*} (D : Digraph V) (p q : V) :
    IsSubposition D p q = Relation.ReflTransGen D.Adj p q := rfl

/-- Characterization of `IsSubposition`. -/
@[grind =] theorem isSubposition_iff {V : Type*} {D : Digraph V} {p q : V} :
    IsSubposition D p q ↔ Relation.ReflTransGen D.Adj p q := .rfl

/-- Every position is a subposition of itself. -/
theorem isSubposition_refl {V : Type*} (D : Digraph V) (p : V) : IsSubposition D p p := .refl
/-- Every option of `p` is a subposition of `p`. -/
theorem isSubposition_of_adj {V : Type*} {D : Digraph V} {p q : V} (hpq : D.Adj p q) :
    IsSubposition D p q := .single hpq
/-- Being a subposition is transitive. -/
theorem IsSubposition.trans {V : Type*} {D : Digraph V} {p q r : V}
    (hpq : IsSubposition D p q) (hqr : IsSubposition D q r) : IsSubposition D p r :=
  ReflTransGen.trans hpq hqr
/-- Prepending an arc to a subposition relation yields a subposition relation. -/
theorem IsSubposition.head {V : Type*} {D : Digraph V} {p q r : V}
    (hpq : D.Adj p q) (hqr : IsSubposition D q r) : IsSubposition D p r :=
  ReflTransGen.head hpq hqr
/-- Appending an arc to a subposition relation yields a subposition relation. -/
theorem IsSubposition.tail {V : Type*} {D : Digraph V} {p q r : V}
    (hpq : IsSubposition D p q) (hqr : D.Adj q r) : IsSubposition D p r :=
  ReflTransGen.tail hpq hqr

/-- In a rulegraph, no position is a proper subposition of itself. -/
theorem IsRulegraph.eq_of_isSubposition_symm {V : Type*} {D : Digraph V} (h : IsRulegraph D)
    {p q : V} (hpq : IsSubposition D p q) (hqp : IsSubposition D q p) : p = q :=
  h.isAcyclic.eq_of_reflTransGen hpq hqp

/-- In a rulegraph, if `q` is an option of `p`, then `p` cannot be a subposition of `q`. -/
theorem IsRulegraph.not_isSubposition_of_adj {V : Type*} {D : Digraph V} (h : IsRulegraph D)
    {p q : V} (hpq : D.Adj p q) : ¬ IsSubposition D q p :=
  fun hqp ↦ h.isAcyclic p (TransGen.head' hpq hqp)

end Rulegraphs

/-- A bundled *rulegraph* in universe `u`: a digraph whose reverse adjacency is well-founded. -/
structure Rulegraph : Type (u + 1) where
  /-- The type of positions (vertices). -/
  carrier : Type u
  /-- The underlying move digraph. -/
  digraph : Digraph carrier
  /-- Well-foundedness of reverse moves (absence of infinite walks). -/
  wellFounded_flip : WellFounded (flip digraph.Adj)

instance : CoeSort Rulegraph.{u} (Type u) := ⟨Rulegraph.carrier⟩

namespace Rulegraph

/-- A bundled rulegraph satisfies `IsRulegraph`. -/
theorem isRulegraph (R : Rulegraph.{u}) : IsRulegraph R.digraph := R.wellFounded_flip
/-- Every rulegraph is acyclic. -/
theorem isAcyclic (R : Rulegraph.{u}) : R.digraph.IsAcyclic :=
  Digraph.isAcyclic_of_wellFounded_flip R.wellFounded_flip
/-- The set of options (`Opt(p)`) of a position `p` in a rulegraph `R`. -/
def opt (R : Rulegraph.{u}) (p : R) : Set R := R.digraph.outNeighborSet p
/-- Definitional unfolding of `Rulegraph.opt`. -/
lemma opt_def (R : Rulegraph.{u}) (p : R) : R.opt p = R.digraph.outNeighborSet p := rfl
/-- Membership in `R.opt p` is adjacency in `R.digraph`. -/
@[simp, grind =] theorem mem_opt_iff {R : Rulegraph.{u}} {p q : R} :
    q ∈ R.opt p ↔ R.digraph.Adj p q := .rfl
/-- A position `p` of a rulegraph `R` is *terminal* if it has no options. -/
def IsTerminal (R : Rulegraph.{u}) (p : R) : Prop := R.digraph.IsSink p
/-- Definitional unfolding of `Rulegraph.IsTerminal`. -/
lemma isTerminal_def (R : Rulegraph.{u}) (p : R) : R.IsTerminal p = R.digraph.IsSink p := rfl
/-- A position is terminal if and only if its option set is empty. -/
theorem isTerminal_iff_opt_eq_empty {R : Rulegraph.{u}} {p : R} :
    R.IsTerminal p ↔ R.opt p = ∅ := Digraph.isSink_iff_outNeighborSet_eq_empty

end Rulegraph

/-! ### 2. Gamegraphs -/

section Gamegraphs

/-- A digraph `D` is a *gamegraph* if it is a rulegraph possessing a unique source vertex from
which every vertex is reachable. -/
def IsGamegraph {V : Type*} (D : Digraph V) : Prop :=
  IsRulegraph D ∧
    ∃ s : V, D.IsSource s ∧ (∀ s', D.IsSource s' → s' = s) ∧ ∀ p, Relation.ReflTransGen D.Adj s p

/-- Definitional unfolding of `IsGamegraph`. -/
lemma isGamegraph_def {V : Type*} (D : Digraph V) :
    IsGamegraph D = (IsRulegraph D ∧
      ∃ s : V, D.IsSource s ∧ (∀ s', D.IsSource s' → s' = s) ∧
        ∀ p, Relation.ReflTransGen D.Adj s p) := rfl

/-- Characterization of `IsGamegraph`. -/
@[grind =] theorem isGamegraph_iff {V : Type*} {D : Digraph V} :
    IsGamegraph D ↔ IsRulegraph D ∧
      ∃ s : V, D.IsSource s ∧ (∀ s', D.IsSource s' → s' = s) ∧
        ∀ p, Relation.ReflTransGen D.Adj s p := .rfl

end Gamegraphs

/-- A bundled *gamegraph* in universe `u`: a rulegraph with a unique source (`start`) from which
every position is reachable. -/
structure Gamegraph extends Rulegraph.{u} where
  /-- The starting position. -/
  start : carrier
  /-- The starting position is a source. -/
  isSource_start : digraph.IsSource start
  /-- The starting position is the unique source. -/
  unique_source : ∀ s, digraph.IsSource s → s = start
  /-- Every position is a subposition of the starting position. -/
  reachable : ∀ p, Relation.ReflTransGen digraph.Adj start p

instance : CoeSort Gamegraph.{u} (Type u) := ⟨fun G ↦ G.carrier⟩

namespace Gamegraph

/-- Every bundled gamegraph satisfies `IsGamegraph`. -/
theorem isGamegraph (G : Gamegraph.{u}) : IsGamegraph G.digraph :=
  ⟨G.wellFounded_flip, G.start, G.isSource_start, G.unique_source, G.reachable⟩
/-- Every gamegraph has a nonempty type of positions (inhabited by `G.start`). -/
theorem nonempty (G : Gamegraph.{u}) : Nonempty G := ⟨G.start⟩
instance instNonempty (G : Gamegraph.{u}) : Nonempty G := G.nonempty
/-- A position in `G` is a source if and only if it equals `G.start`. -/
theorem isSource_iff_eq_start (G : Gamegraph.{u}) {s : G} :
    G.digraph.IsSource s ↔ s = G.start :=
  ⟨G.unique_source s, fun h ↦ h ▸ G.isSource_start⟩

end Gamegraph

/-! ### 3. Outcomes under normal, misère, and general winning conditions -/

section Outcomes

/-- The two possible game-theoretic outcomes of a position: `P` (previous player wins) and `N`
(next player wins). -/
inductive Outcome : Type
  | P : Outcome
  | N : Outcome
  deriving DecidableEq

namespace Outcome

/-- The opposite outcome (`P ↔ N`). -/
def opp : Outcome → Outcome
  | .P => .N
  | .N => .P

/-- The opposite of `P` is `N`. -/
@[simp, grind =] theorem opp_P : opp .P = .N := rfl
/-- The opposite of `N` is `P`. -/
@[simp, grind =] theorem opp_N : opp .N = .P := rfl
/-- `Outcome.opp` is involutive. -/
@[simp, grind =] theorem opp_opp (o : Outcome) : opp (opp o) = o := by cases o <;> rfl
/-- `Outcome.opp` is injective. -/
theorem opp_injective : Function.Injective opp := fun a b _ ↦ by cases a <;> cases b <;> simp_all
/-- No outcome equals its own opposite. -/
theorem opp_ne_self (o : Outcome) : opp o ≠ o := by cases o <;> decide
/-- Every outcome is `P` or `N`. -/
theorem eq_P_or_eq_N (o : Outcome) : o = .P ∨ o = .N := by cases o <;> simp
/-- `o ≠ .P ↔ o = .N`. -/
@[simp] theorem ne_P_iff {o : Outcome} : o ≠ .P ↔ o = .N := by cases o <;> decide
/-- `o ≠ .N ↔ o = .P`. -/
@[simp] theorem ne_N_iff {o : Outcome} : o ≠ .N ↔ o = .P := by cases o <;> decide

end Outcome

/-- The outcome function of a rulegraph digraph `D` under a terminal winning-condition assignment
`term`, defined by well-founded recursion along reverse arcs. -/
noncomputable def outcomeOf {V : Type*} (D : Digraph V) (hwf : WellFounded (flip D.Adj))
    (term : {p : V // D.IsSink p} → Outcome) (p : V) : Outcome :=
  hwf.fix (C := fun _ ↦ Outcome) (fun q f ↦ by
    classical
    exact if hq : D.IsSink q then term ⟨q, hq⟩
    else if ∃ r : V, ∃ h : D.Adj q r, f r h = .P then .N else .P) p

/-- At a sink, `outcomeOf` agrees with the terminal winning-condition assignment `term`. -/
@[simp] theorem outcomeOf_eq_of_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {term : {p : V // D.IsSink p} → Outcome} {p : V}
    (hp : D.IsSink p) : outcomeOf D hwf term p = term ⟨p, hp⟩ := by
  classical
  conv_lhs => rw [outcomeOf, WellFounded.fix_eq]
  exact dite_eq_left hp

/-- At a non-sink, `outcomeOf` equals `N` iff some option has outcome `P`. -/
theorem outcomeOf_eq_N_iff_of_not_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {term : {p : V // D.IsSink p} → Outcome} {p : V}
    (hp : ¬ D.IsSink p) :
    outcomeOf D hwf term p = .N ↔ ∃ q : V, D.Adj p q ∧ outcomeOf D hwf term q = .P := by
  classical
  have hite : outcomeOf D hwf term p =
      @ite _ (∃ q : V, D.Adj p q ∧ outcomeOf D hwf term q = .P) (Classical.propDecidable _)
        .N .P := by
    conv_lhs => rw [outcomeOf, WellFounded.fix_eq]
    change (if h : D.IsSink p then term ⟨p, h⟩
      else if ∃ q : V, ∃ h : D.Adj p q, outcomeOf D hwf term q = .P then .N else .P) = _
    rw [dite_eq_right hp]
    congr 1; exact propext ⟨fun ⟨q, h, hq⟩ ↦ ⟨q, h, hq⟩, fun ⟨q, h, hq⟩ ↦ ⟨q, h, hq⟩⟩
  rw [hite]
  by_cases h : ∃ q : V, D.Adj p q ∧ outcomeOf D hwf term q = .P
  · rw [ite_eq_left h]; exact iff_of_true rfl h
  · rw [ite_eq_right h]; exact iff_of_false (by decide) h

/-- At a non-sink, `outcomeOf` equals `P` iff every option has outcome `N`. -/
theorem outcomeOf_eq_P_iff_of_not_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {term : {p : V // D.IsSink p} → Outcome} {p : V}
    (hp : ¬ D.IsSink p) :
    outcomeOf D hwf term p = .P ↔ ∀ q : V, D.Adj p q → outcomeOf D hwf term q = .N := by
  rw [← Outcome.ne_N_iff, ne_eq, outcomeOf_eq_N_iff_of_not_isSink hp]
  push Not; simp only [Outcome.ne_P_iff]

/-- General characterization of `outcomeOf D hwf term p = .N` at both sinks and non-sinks. -/
theorem outcomeOf_eq_N_iff {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {term : {p : V // D.IsSink p} → Outcome} {p : V} :
    outcomeOf D hwf term p = .N ↔
      (∃ hp : D.IsSink p, term ⟨p, hp⟩ = .N) ∨
        ∃ q : V, D.Adj p q ∧ outcomeOf D hwf term q = .P := by
  by_cases hp : D.IsSink p
  · rw [outcomeOf_eq_of_isSink hp]
    refine ⟨fun h ↦ .inl ⟨hp, h⟩, fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h) fun ⟨q, hq, _⟩ ↦ (hp q hq).elim⟩
  · rw [outcomeOf_eq_N_iff_of_not_isSink hp]
    exact ⟨.inr, fun h ↦ h.elim (fun ⟨hs, _⟩ ↦ (hp hs).elim) id⟩

/-- General characterization of `outcomeOf D hwf term p = .P` at both sinks and non-sinks. -/
theorem outcomeOf_eq_P_iff {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {term : {p : V // D.IsSink p} → Outcome} {p : V} :
    outcomeOf D hwf term p = .P ↔
      (∀ hp : D.IsSink p, term ⟨p, hp⟩ = .P) ∧
        ∀ q : V, D.Adj p q → outcomeOf D hwf term q = .N := by
  rw [← Outcome.ne_N_iff, ne_eq, outcomeOf_eq_N_iff]
  push Not; simp only [Outcome.ne_N_iff, Outcome.ne_P_iff]

/-- The *normal-play outcome* of a position in `D`: terminal positions are `P`-positions. -/
noncomputable def normalOutcome {V : Type*} (D : Digraph V) (hwf : WellFounded (flip D.Adj))
    (p : V) : Outcome := outcomeOf D hwf (fun _ ↦ .P) p

/-- The *misère-play outcome* of a position in `D`: terminal positions are `N`-positions. -/
noncomputable def misereOutcome {V : Type*} (D : Digraph V) (hwf : WellFounded (flip D.Adj))
    (p : V) : Outcome := outcomeOf D hwf (fun _ ↦ .N) p

/-- Under normal play, every sink is a `P`-position. -/
@[simp] theorem normalOutcome_eq_P_of_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} (hp : D.IsSink p) :
    normalOutcome D hwf p = .P := outcomeOf_eq_of_isSink hp

/-- Under normal play, a position has outcome `N` iff some option has outcome `P`. -/
theorem normalOutcome_eq_N_iff {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} :
    normalOutcome D hwf p = .N ↔ ∃ q : V, D.Adj p q ∧ normalOutcome D hwf q = .P := by
  rw [normalOutcome, outcomeOf_eq_N_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, heq⟩ ↦ by cases heq) id, .inr⟩

/-- Under normal play, a position has outcome `P` iff every option has outcome `N`. -/
theorem normalOutcome_eq_P_iff {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} :
    normalOutcome D hwf p = .P ↔ ∀ q : V, D.Adj p q → normalOutcome D hwf q = .N := by
  rw [normalOutcome, outcomeOf_eq_P_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩

/-- Under misère play, every sink is an `N`-position. -/
@[simp] theorem misereOutcome_eq_N_of_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} (hp : D.IsSink p) :
    misereOutcome D hwf p = .N := outcomeOf_eq_of_isSink hp

/-- Under misère play, a non-sink has outcome `N` iff some option has outcome `P`. -/
theorem misereOutcome_eq_N_iff_of_not_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} (hp : ¬ D.IsSink p) :
    misereOutcome D hwf p = .N ↔ ∃ q : V, D.Adj p q ∧ misereOutcome D hwf q = .P :=
  outcomeOf_eq_N_iff_of_not_isSink hp

/-- Under misère play, a non-sink has outcome `P` iff every option has outcome `N`. -/
theorem misereOutcome_eq_P_iff_of_not_isSink {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} (hp : ¬ D.IsSink p) :
    misereOutcome D hwf p = .P ↔ ∀ q : V, D.Adj p q → misereOutcome D hwf q = .N :=
  outcomeOf_eq_P_iff_of_not_isSink hp

/-- Normal-play outcome `P` coincides with `Digraph.IsPPosition`. -/
theorem normalOutcome_eq_P_iff_isPPosition {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} :
    normalOutcome D hwf p = .P ↔ D.IsPPosition hwf p := by
  symm
  refine Digraph.isPPosition_iff_of_kernel hwf (K := fun v ↦ normalOutcome D hwf v = .P) ?_ ?_ p
  · intro u v hu huv hv; rw [normalOutcome_eq_P_iff.mp hu v huv] at hv; cases hv
  · intro u hu; rw [← ne_eq, Outcome.ne_P_iff, normalOutcome_eq_N_iff] at hu; exact hu

/-- Normal-play outcome `N` coincides with `Digraph.IsNPosition`. -/
theorem normalOutcome_eq_N_iff_isNPosition {V : Type*} {D : Digraph V}
    {hwf : WellFounded (flip D.Adj)} {p : V} :
    normalOutcome D hwf p = .N ↔ D.IsNPosition hwf p := by
  rw [← Outcome.ne_P_iff, Digraph.isNPosition_iff_not_isPPosition, ne_eq,
    normalOutcome_eq_P_iff_isPPosition]

/-- The outcome function of a bundled rulegraph `R` under terminal assignment `term`. -/
noncomputable def Rulegraph.outcomeOf (R : Rulegraph.{u})
    (term : {p : R // R.digraph.IsSink p} → Outcome) (p : R) : Outcome :=
  Papers.arxiv_2312_00650.outcomeOf R.digraph R.wellFounded_flip term p
/-- The normal-play outcome function of a bundled rulegraph `R`. -/
noncomputable def Rulegraph.normalOutcome (R : Rulegraph.{u}) (p : R) : Outcome :=
  Papers.arxiv_2312_00650.normalOutcome R.digraph R.wellFounded_flip p
/-- The misère-play outcome function of a bundled rulegraph `R`. -/
noncomputable def Rulegraph.misereOutcome (R : Rulegraph.{u}) (p : R) : Outcome :=
  Papers.arxiv_2312_00650.misereOutcome R.digraph R.wellFounded_flip p
/-- The outcome of a gamegraph `G` under terminal assignment `term`, evaluated at `G.start`. -/
noncomputable def Gamegraph.outcome (G : Gamegraph.{u})
    (term : {p : G // G.digraph.IsSink p} → Outcome) : Outcome :=
  G.toRulegraph.outcomeOf term G.start
/-- The normal-play outcome of a gamegraph `G`. -/
noncomputable def Gamegraph.normalOutcome (G : Gamegraph.{u}) : Outcome :=
  G.toRulegraph.normalOutcome G.start
/-- The misère-play outcome of a gamegraph `G`. -/
noncomputable def Gamegraph.misereOutcome (G : Gamegraph.{u}) : Outcome :=
  G.toRulegraph.misereOutcome G.start

end Outcomes

/-! ### 4. Reachability in finite rulegraphs and infinite counterexample -/

section Reachability

/-- Every position of a finite rulegraph with a unique source is a subposition of that source. -/
theorem reachable_of_finite_unique_source {V : Type*} [Finite V] {D : Digraph V}
    (hR : IsRulegraph D) {s : V} (huniq : ∀ s', D.IsSource s' → s' = s) (p : V) :
    Relation.ReflTransGen D.Adj s p := by
  have hwf_fwd : WellFounded D.Adj := hR.isAcyclic.reverse.wellFounded_flip
  induction p using hwf_fwd.induction with
  | h p ih =>
    by_cases hp : D.IsSource p
    · rw [huniq p hp]
    · rw [Digraph.isSource_iff] at hp; push Not at hp
      obtain ⟨q, hqp⟩ := hp; exact (ih q hqp).tail hqp

/-- A finite rulegraph with a unique source is automatically a gamegraph. -/
theorem isGamegraph_of_finite_unique_source {V : Type*} [Finite V] {D : Digraph V}
    (hR : IsRulegraph D) (hs : ∃ s : V, D.IsSource s ∧ ∀ s', D.IsSource s' → s' = s) :
    IsGamegraph D := by
  obtain ⟨s, hsrc, huniq⟩ := hs
  exact ⟨hR, s, hsrc, huniq, reachable_of_finite_unique_source hR huniq⟩

/-- Construct a bundled `Gamegraph` from a finite `Rulegraph` possessing a unique source. -/
def Gamegraph.ofFiniteUniqueSource (R : Rulegraph.{u}) [Finite R] (s : R)
    (hs : R.digraph.IsSource s) (huniq : ∀ s', R.digraph.IsSource s' → s' = s) : Gamegraph.{u} where
  toRulegraph := R
  start := s
  isSource_start := hs
  unique_source := huniq
  reachable := reachable_of_finite_unique_source R.isRulegraph huniq

/-- Underlying digraph on `Option ℕ` for the infinite counterexample with unique source `none`
and descending chain `some (n + 1) → some n` together with `none → some 0`. -/
def fig1Digraph : Digraph (Option ℕ) where
  Adj u v := (u = none ∧ v = some 0) ∨ ∃ n : ℕ, u = some (n + 1) ∧ v = some n

/-- Adjacency characterization for `fig1Digraph`. -/
@[simp, grind =] theorem fig1Digraph_adj_iff {u v : Option ℕ} :
    fig1Digraph.Adj u v ↔ (u = none ∧ v = some 0) ∨ ∃ n : ℕ, u = some (n + 1) ∧ v = some n := .rfl

/-- Infinite rulegraph on `Option ℕ` with unique source `none` whose subpositions are only
`none` and `some 0`, demonstrating that finiteness cannot be omitted from reachability. -/
def fig1Rulegraph : Rulegraph.{0} where
  carrier := Option ℕ
  digraph := fig1Digraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun | none => 1 | some n => n)
    fun {u v} h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact Nat.zero_lt_one)
      fun ⟨n, h1, h2⟩ ↦ by subst h1 h2; exact Nat.lt_succ_self n

/-- `none` is the unique source of `fig1Rulegraph`. -/
theorem fig1Rulegraph_isSource_iff (s : Option ℕ) :
    fig1Rulegraph.digraph.IsSource s ↔ s = none := by
  constructor
  · intro hs
    cases s with
    | none => rfl
    | some n => exact (hs (some (n + 1)) (.inr ⟨n, rfl, rfl⟩)).elim
  · rintro rfl u hu; rcases hu with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- A position `q` is a subposition of `none` in `fig1Rulegraph` iff `q = none` or `q = some 0`. -/
theorem fig1Rulegraph_isSubposition_none_iff (q : Option ℕ) :
    IsSubposition fig1Rulegraph.digraph (none : Option ℕ) q ↔ q = none ∨ q = some 0 := by
  change IsSubposition fig1Digraph none q ↔ q = none ∨ q = some 0
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | rfl
      · exact hbc.elim (fun ⟨_, h⟩ ↦ .inr h) fun ⟨_, hn, _⟩ ↦ by cases hn
      · rcases hbc with ⟨hn, _⟩ | ⟨_, hn, _⟩ <;> cases hn
  · exact fun h ↦ h.elim (fun h ↦ h ▸ .refl) fun h ↦ h ▸ .single (.inl ⟨rfl, rfl⟩)

/-- The set of subpositions of `none` in `fig1Rulegraph` is `{none, some 0}`. -/
theorem fig1Rulegraph_subpositions_none_eq :
    {q : Option ℕ | IsSubposition fig1Rulegraph.digraph (none : Option ℕ) q} = {none, some 0} := by
  ext q
  change IsSubposition fig1Rulegraph.digraph (none : Option ℕ) q ↔
    q = none ∨ q ∈ ({some 0} : Set _)
  rw [fig1Rulegraph_isSubposition_none_iff, Set.mem_singleton_iff]

/-- `some 1` is not a subposition of `none` in `fig1Rulegraph`. -/
theorem fig1Rulegraph_not_isSubposition_none_one :
    ¬ IsSubposition fig1Rulegraph.digraph (none : Option ℕ) (some 1) := by
  rw [fig1Rulegraph_isSubposition_none_iff]; decide

/-- `fig1Rulegraph` is not a gamegraph despite having a unique source. -/
theorem fig1Rulegraph_not_isGamegraph : ¬ IsGamegraph fig1Rulegraph.digraph := by
  rintro ⟨-, s, hs, -, hreach⟩
  have hnone : s = none := (fig1Rulegraph_isSource_iff s).mp hs
  subst hnone; exact fig1Rulegraph_not_isSubposition_none_one (hreach (some 1))

end Reachability

/-! ### 5. Subgamegraphs, rulegraph families, and disjoint unions -/

section Subgamegraphs

/-- Lifting reflexive-transitive reachability from `D` to
`D.induce {q | ReflTransGen D.Adj p q}`. -/
theorem reflTransGen_induce_subpositions {V : Type*} {D : Digraph V} {p x : V}
    (hx : Relation.ReflTransGen D.Adj p x) :
    Relation.ReflTransGen (D.induce {q : V | Relation.ReflTransGen D.Adj p q}).Adj
      ⟨p, .refl⟩ ⟨x, hx⟩ := by
  induction hx with
  | refl => exact .refl
  | @tail y z _ hstep ih => exact ih.tail (Digraph.induce_adj.mpr hstep)

/-- The subgamegraph `R.subgamegraph p` (`R_p`) induced by all subpositions of `p` in `R`. -/
def Rulegraph.subgamegraph (R : Rulegraph.{u}) (p : R) : Gamegraph.{u} where
  carrier := {q : R | Relation.ReflTransGen R.digraph.Adj p q}
  digraph := R.digraph.induce {q : R | Relation.ReflTransGen R.digraph.Adj p q}
  wellFounded_flip := R.isRulegraph.induce {q : R | Relation.ReflTransGen R.digraph.Adj p q}
  start := ⟨p, .refl⟩
  isSource_start := fun q hqp ↦ R.isAcyclic p (TransGen.tail' q.2 (Digraph.induce_adj.mp hqp))
  unique_source := by
    rintro ⟨q, hq⟩ hsrc
    cases hq with | refl => rfl | @tail r _ hpr hrq =>
      exact (hsrc ⟨r, hpr⟩ (Digraph.induce_adj.mpr hrq)).elim
  reachable := fun ⟨_, hx⟩ ↦ reflTransGen_induce_subpositions hx

/-- Canonical equivalence identifying `R.subgamegraph p` with the subtype of subpositions. -/
def Rulegraph.subgamegraphEquiv (R : Rulegraph.{u}) (p : R) :
    R.subgamegraph p ≃ {q : R | Relation.ReflTransGen R.digraph.Adj p q} := Equiv.refl _
/-- Construct a position of `R.subgamegraph p` from `q : R` and a reachability proof. -/
def Rulegraph.subgamegraphMk {R : Rulegraph.{u}} {p : R} (q : R)
    (hq : Relation.ReflTransGen R.digraph.Adj p q) : R.subgamegraph p :=
  (R.subgamegraphEquiv p).symm ⟨q, hq⟩
/-- Underlying position in `R` of a position in `R.subgamegraph p`. -/
def Rulegraph.subgamegraphVal {R : Rulegraph.{u}} {p : R} (x : R.subgamegraph p) : R :=
  ((R.subgamegraphEquiv p) x).1
/-- Reachability witness of a position in `R.subgamegraph p`. -/
theorem Rulegraph.subgamegraphProp {R : Rulegraph.{u}} {p : R} (x : R.subgamegraph p) :
    Relation.ReflTransGen R.digraph.Adj p (R.subgamegraphVal x) := ((R.subgamegraphEquiv p) x).2
@[simp] theorem Rulegraph.subgamegraphVal_mk {R : Rulegraph.{u}} {p : R} (q : R)
    (hq : Relation.ReflTransGen R.digraph.Adj p q) :
    R.subgamegraphVal (R.subgamegraphMk q hq) = q := rfl
@[simp] theorem Rulegraph.subgamegraphMk_val {R : Rulegraph.{u}} {p : R} (x : R.subgamegraph p) :
    R.subgamegraphMk (R.subgamegraphVal x) (R.subgamegraphProp x) = x := rfl
@[simp] theorem Rulegraph.subgamegraphVal_start (R : Rulegraph.{u}) (p : R) :
    R.subgamegraphVal (R.subgamegraph p).start = p := rfl

/-- Adjacency in `R.subgamegraph p` agrees with adjacency in `R`. -/
@[simp] theorem Rulegraph.subgamegraph_adj_iff (R : Rulegraph.{u}) (p : R)
    (x y : R.subgamegraph p) :
    (R.subgamegraph p).digraph.Adj x y ↔
      R.digraph.Adj (R.subgamegraphVal x) (R.subgamegraphVal y) := Digraph.induce_adj

/-- For a gamegraph `G`, its subgamegraph at `G.start` is canonically isomorphic to `G`. -/
def Gamegraph.subgamegraphStartIso (G : Gamegraph.{u}) :
    (G.toRulegraph.subgamegraph G.start).digraph.Iso G.digraph where
  toFun x := G.toRulegraph.subgamegraphVal x
  invFun p := G.toRulegraph.subgamegraphMk p (G.reachable p)
  left_inv x := G.toRulegraph.subgamegraphMk_val x
  right_inv _ := rfl
  map_rel_iff' := @fun a b ↦ (Rulegraph.subgamegraph_adj_iff G.toRulegraph G.start a b).symm

/-- The canonical isomorphism `G.subgamegraphStartIso` maps the start of `G.subgamegraph G.start`
to `G.start`. -/
@[simp] theorem Gamegraph.subgamegraphStartIso_start (G : Gamegraph.{u}) :
    G.subgamegraphStartIso (G.toRulegraph.subgamegraph G.start).start = G.start := rfl

/-- A rulegraph `R` is a *rulegraph for* a collection `𝒢` of gamegraphs if every `G ∈ 𝒢` is
digraph-isomorphic to `R.subgamegraph p` for some position `p : R`. -/
def IsRulegraphFor (R : Rulegraph.{u}) (𝒢 : Set Gamegraph.{u}) : Prop :=
  ∀ G ∈ 𝒢, ∃ p : R, Nonempty (G.digraph.Iso (R.subgamegraph p).digraph)

/-- Definitional unfolding of `IsRulegraphFor`. -/
lemma isRulegraphFor_def (R : Rulegraph.{u}) (𝒢 : Set Gamegraph.{u}) :
    IsRulegraphFor R 𝒢 =
      ∀ G ∈ 𝒢, ∃ p : R, Nonempty (G.digraph.Iso (R.subgamegraph p).digraph) := rfl

/-- Characterization of `IsRulegraphFor`. -/
@[grind =] theorem isRulegraphFor_iff {R : Rulegraph.{u}} {𝒢 : Set Gamegraph.{u}} :
    IsRulegraphFor R 𝒢 ↔
      ∀ G ∈ 𝒢, ∃ p : R, Nonempty (G.digraph.Iso (R.subgamegraph p).digraph) := .rfl

/-- The collection `Γ(R)` of all subgamegraphs `R_p` of a rulegraph `R`. -/
def Rulegraph.subgamegraphs (R : Rulegraph.{u}) : Set Gamegraph.{u} := Set.range R.subgamegraph

/-- Every rulegraph `R` is a rulegraph for `R.subgamegraphs`. -/
theorem Rulegraph.isRulegraphFor_subgamegraphs (R : Rulegraph.{u}) :
    IsRulegraphFor R R.subgamegraphs := by
  rintro _ ⟨p, rfl⟩; exact ⟨p, ⟨RelIso.refl _⟩⟩

/-- Disjoint union `⨆ i, 𝒢 i` of an indexed family of gamegraphs in universe `u`. -/
def Rulegraph.sigma {ι : Type u} (𝒢 : ι → Gamegraph.{u}) : Rulegraph.{u} where
  carrier := Σ i : ι, 𝒢 i
  digraph := ⟨fun p q ↦ ∃ h : p.1 = q.1, (𝒢 q.1).digraph.Adj (h ▸ p.2) q.2⟩
  wellFounded_flip := by
    refine ⟨fun ⟨i, x⟩ ↦ ?_⟩
    induction x using (𝒢 i).wellFounded_flip.induction with
    | h x ih =>
      exact Acc.intro (⟨i, x⟩ : Σ i : ι, 𝒢 i) fun ⟨j, y⟩ ⟨h, hadj⟩ ↦ by cases h; exact ih y hadj

/-- Adjacency characterization for `Rulegraph.sigma`. -/
@[simp, grind =] theorem Rulegraph.sigma_adj_iff {ι : Type u} (𝒢 : ι → Gamegraph.{u})
    {p q : Rulegraph.sigma 𝒢} :
    (Rulegraph.sigma 𝒢).digraph.Adj p q ↔
      ∃ h : p.1 = q.1, (𝒢 q.1).digraph.Adj (h ▸ p.2) q.2 := .rfl

/-- Adjacency inside a single summand of `Rulegraph.sigma`. -/
@[simp] theorem Rulegraph.sigma_adj_mk_iff {ι : Type u} (𝒢 : ι → Gamegraph.{u}) (i : ι)
    {x y : 𝒢 i} :
    (Rulegraph.sigma 𝒢).digraph.Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (𝒢 i).digraph.Adj x y :=
  ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

/-- Reachability inside `Rulegraph.sigma 𝒢` preserves the summand index. -/
theorem Rulegraph.sigma_reflTransGen_fst_eq {ι : Type u} (𝒢 : ι → Gamegraph.{u})
    {p q : Rulegraph.sigma 𝒢} (hpq : Relation.ReflTransGen (Rulegraph.sigma 𝒢).digraph.Adj p q) :
    p.1 = q.1 := by
  induction hpq with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.1

/-- Lifting reachability inside component `𝒢 i` to `Rulegraph.sigma 𝒢`. -/
theorem Rulegraph.sigma_reflTransGen_mk {ι : Type u} (𝒢 : ι → Gamegraph.{u}) (i : ι)
    {x y : 𝒢 i} (hxy : Relation.ReflTransGen (𝒢 i).digraph.Adj x y) :
    Relation.ReflTransGen (Rulegraph.sigma 𝒢).digraph.Adj ⟨i, x⟩ ⟨i, y⟩ := by
  induction hxy with | refl => exact .refl | tail _ hstep ih => exact ih.tail ⟨rfl, hstep⟩

/-- Pulling back reachability inside a single component of `Rulegraph.sigma 𝒢`. -/
theorem Rulegraph.sigma_reflTransGen_cast {ι : Type u} (𝒢 : ι → Gamegraph.{u}) (i : ι)
    {u v : Rulegraph.sigma 𝒢} (huv : Relation.ReflTransGen (Rulegraph.sigma 𝒢).digraph.Adj u v)
    (hu : u.1 = i) (hv : v.1 = i) :
    Relation.ReflTransGen (𝒢 i).digraph.Adj
      (cast (congrArg (fun k ↦ (𝒢 k).carrier) hu) u.2)
      (cast (congrArg (fun k ↦ (𝒢 k).carrier) hv) v.2) := by
  revert hv
  induction huv with
  | refl => intro _; exact .refl
  | @tail a b _ hab ih =>
    intro hb
    have ha : a.1 = i := hab.1.trans hb
    have ih' := ih ha
    rcases hab with ⟨hab1, hab2⟩
    rcases a with ⟨ia, xa⟩; rcases b with ⟨ib, xb⟩
    dsimp only at ha hb hab1; subst ha; subst hb
    exact ih'.tail hab2

/-- Canonical isomorphism identifying `((𝒢 i).toRulegraph.subgamegraph q)` with
`((Rulegraph.sigma 𝒢).subgamegraph ⟨i, q⟩)`. -/
def Rulegraph.sigmaSubgamegraphIsoAt {ι : Type u} (𝒢 : ι → Gamegraph.{u}) (i : ι) (q : 𝒢 i) :
    ((𝒢 i).toRulegraph.subgamegraph q).digraph.Iso
      ((Rulegraph.sigma 𝒢).subgamegraph ⟨i, q⟩).digraph where
  toFun x := Rulegraph.subgamegraphMk ⟨i, Rulegraph.subgamegraphVal x⟩
    (Rulegraph.sigma_reflTransGen_mk 𝒢 i (Rulegraph.subgamegraphProp x))
  invFun y := Rulegraph.subgamegraphMk
    (cast (congrArg (fun k ↦ (𝒢 k).carrier)
      (Rulegraph.sigma_reflTransGen_fst_eq 𝒢 (Rulegraph.subgamegraphProp y)).symm)
      (Rulegraph.subgamegraphVal y).2)
    (Rulegraph.sigma_reflTransGen_cast 𝒢 i (Rulegraph.subgamegraphProp y) rfl
      (Rulegraph.sigma_reflTransGen_fst_eq 𝒢 (Rulegraph.subgamegraphProp y)).symm)
  left_inv _ := rfl
  right_inv y := by
    apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
    have haux : ∀ (p : Σ k : ι, 𝒢 k) (hp : p.1 = i),
        (⟨i, cast (congrArg (fun k ↦ (𝒢 k).carrier) hp) p.2⟩ : Σ k, 𝒢 k) = p := by
      rintro ⟨j, z⟩ hp; dsimp only at hp; subst hp; rfl
    exact haux (Rulegraph.subgamegraphVal y)
      (Rulegraph.sigma_reflTransGen_fst_eq 𝒢 (Rulegraph.subgamegraphProp y)).symm
  map_rel_iff' := @fun a b ↦
    (Rulegraph.subgamegraph_adj_iff (Rulegraph.sigma 𝒢) _ _ _).trans
      ((Rulegraph.sigma_adj_mk_iff 𝒢 i).trans
        (Rulegraph.subgamegraph_adj_iff (𝒢 i).toRulegraph q a b).symm)

/-- The canonical digraph isomorphism identifying `𝒢 i` with the subgamegraph of
`Rulegraph.sigma 𝒢` at `⟨i, (𝒢 i).start⟩`. -/
def Rulegraph.sigmaSubgamegraphIso {ι : Type u} (𝒢 : ι → Gamegraph.{u}) (i : ι) :
    (𝒢 i).digraph.Iso ((Rulegraph.sigma 𝒢).subgamegraph ⟨i, (𝒢 i).start⟩).digraph :=
  (𝒢 i).subgamegraphStartIso.symm.trans (Rulegraph.sigmaSubgamegraphIsoAt 𝒢 i (𝒢 i).start)

/-- `Rulegraph.sigma 𝒢` is a rulegraph for the range `Set.range 𝒢`. -/
theorem Rulegraph.isRulegraphFor_sigma {ι : Type u} (𝒢 : ι → Gamegraph.{u}) :
    IsRulegraphFor (Rulegraph.sigma 𝒢) (Set.range 𝒢) := by
  rintro _ ⟨i, rfl⟩; exact ⟨⟨i, (𝒢 i).start⟩, ⟨Rulegraph.sigmaSubgamegraphIso 𝒢 i⟩⟩

/-- Disjoint union `⊔ G ∈ 𝒢, G` of an arbitrary set `𝒢 : Set Gamegraph.{u}` of gamegraphs,
living in `Rulegraph.{u + 1}`. -/
def Rulegraph.disjointUnion (𝒢 : Set Gamegraph.{u}) : Rulegraph.{u + 1} where
  carrier := Σ G : 𝒢, ULift.{u + 1, u} G.1
  digraph := ⟨fun p q ↦ ∃ h : p.1 = q.1, q.1.1.digraph.Adj (h ▸ p.2).down q.2.down⟩
  wellFounded_flip := by
    refine ⟨fun ⟨G, ⟨x⟩⟩ ↦ ?_⟩
    induction x using G.1.wellFounded_flip.induction with
    | h x ih =>
      exact Acc.intro (⟨G, ⟨x⟩⟩ : Σ G : 𝒢, ULift.{u + 1, u} G.1)
        fun ⟨H, ⟨y⟩⟩ ⟨h, hadj⟩ ↦ by cases h; exact ih y hadj

/-- Every gamegraph `G ∈ 𝒢` is isomorphic to a subgamegraph of `Rulegraph.disjointUnion 𝒢`. -/
theorem Rulegraph.exists_iso_subgamegraph_disjointUnion (𝒢 : Set Gamegraph.{u})
    {G : Gamegraph.{u}} (hG : G ∈ 𝒢) :
    ∃ p : Rulegraph.disjointUnion 𝒢,
      Nonempty (G.digraph.Iso ((Rulegraph.disjointUnion 𝒢).subgamegraph p).digraph) := by
  have hfst : ∀ {p q : Rulegraph.disjointUnion 𝒢},
      Relation.ReflTransGen (Rulegraph.disjointUnion 𝒢).digraph.Adj p q → p.1 = q.1 := by
    intro p q hpq; induction hpq with | refl => rfl | tail _ h ih => exact ih.trans h.1
  have hlift : ∀ (H : 𝒢) {x y : H.1}, Relation.ReflTransGen H.1.digraph.Adj x y →
      Relation.ReflTransGen (Rulegraph.disjointUnion 𝒢).digraph.Adj ⟨H, ⟨x⟩⟩ ⟨H, ⟨y⟩⟩ := by
    intro H x y hxy
    induction hxy with | refl => exact .refl | tail _ h ih => exact ih.tail ⟨rfl, h⟩
  let p₀ : Rulegraph.disjointUnion 𝒢 := ⟨⟨G, hG⟩, ⟨G.start⟩⟩
  refine ⟨p₀, ⟨{
    toFun := fun x ↦ Rulegraph.subgamegraphMk (p := p₀)
      (⟨⟨G, hG⟩, ⟨x⟩⟩ : Rulegraph.disjointUnion 𝒢) (hlift ⟨G, hG⟩ (G.reachable x))
    invFun := fun q ↦
      (cast (congrArg (fun H : 𝒢 ↦ ULift.{u + 1, u} H.1)
        (hfst (Rulegraph.subgamegraphProp q)).symm) (Rulegraph.subgamegraphVal q).2).down
    left_inv := fun _ ↦ rfl
    right_inv := fun q ↦ by
      apply (Rulegraph.subgamegraphEquiv _ _).injective; apply Subtype.ext
      have haux : ∀ (p : Σ H : 𝒢, ULift.{u + 1, u} H.1) (hp : p.1 = (⟨G, hG⟩ : 𝒢)),
          (⟨⟨G, hG⟩, ⟨(cast (congrArg (fun H : 𝒢 ↦ ULift.{u + 1, u} H.1) hp) p.2).down⟩⟩ :
            Σ H : 𝒢, ULift.{u + 1, u} H.1) = p := by
        rintro ⟨H, ⟨y⟩⟩ hp; dsimp only at hp; subst hp; rfl
      exact haux (Rulegraph.subgamegraphVal q) (hfst (Rulegraph.subgamegraphProp q)).symm
    map_rel_iff' := @fun a b ↦
      (Rulegraph.subgamegraph_adj_iff (Rulegraph.disjointUnion 𝒢) p₀ _ _).trans
        ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩
  }⟩⟩

end Subgamegraphs

/-! ### 6. Nim-numbers and formal birthdays -/

section NimAndFbd

/-- The transfinite *nim-number* `R.nimNumber p` of a position `p` in a rulegraph `R`, defined
recursively as the minimum excludant `Ordinal.mex` of the nim-numbers of its options. -/
noncomputable def Rulegraph.nimNumber (R : Rulegraph.{u}) (p : R) : Ordinal.{u} :=
  R.wellFounded_flip.fix
    (fun q f ↦ Ordinal.mex (Set.range fun r : {r : R // R.digraph.Adj q r} ↦ f r.1 r.2)) p

/-- Recursive unfolding equation for `Rulegraph.nimNumber` over `R.opt p`. -/
theorem Rulegraph.nimNumber_def (R : Rulegraph.{u}) (p : R) :
    R.nimNumber p = Ordinal.mex (R.nimNumber '' R.opt p) := by
  conv_lhs => rw [nimNumber, WellFounded.fix_eq]
  rw [Ordinal.mex_def, Ordinal.mex_def]
  congr 2; ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_image, Rulegraph.mem_opt_iff]
  exact ⟨fun ⟨q, hq, hx⟩ ↦ ⟨q, hq, hx⟩, fun ⟨q, hq, hx⟩ ↦ ⟨q, hq, hx⟩⟩

/-- No option of `p` has the same nim-number as `p`. -/
theorem Rulegraph.nimNumber_ne_of_adj {R : Rulegraph.{u}} {p q : R} (hpq : R.digraph.Adj p q) :
    R.nimNumber q ≠ R.nimNumber p := by
  intro heq; rw [R.nimNumber_def p] at heq
  exact Ordinal.mex_notMem (R.nimNumber '' R.opt p) ⟨q, hpq, heq⟩

/-- Every ordinal strictly less than `R.nimNumber p` is attained as `R.nimNumber q` for some
option `q` of `p`. -/
theorem Rulegraph.exists_adj_nimNumber_eq {R : Rulegraph.{u}} {p : R} {b : Ordinal.{u}}
    (hb : b < R.nimNumber p) : ∃ q : R, R.digraph.Adj p q ∧ R.nimNumber q = b := by
  rw [R.nimNumber_def p] at hb; exact Ordinal.of_lt_mex hb

/-- Uniqueness characterization of `Rulegraph.nimNumber`. -/
theorem Rulegraph.nimNumber_eq_iff {R : Rulegraph.{u}} {p : R} {b : Ordinal.{u}} :
    R.nimNumber p = b ↔
      (∀ q : R, R.digraph.Adj p q → R.nimNumber q ≠ b) ∧
        ∀ c < b, ∃ q : R, R.digraph.Adj p q ∧ R.nimNumber q = c := by
  rw [R.nimNumber_def p, Ordinal.mex_eq_iff]
  simp only [Set.mem_image, Rulegraph.mem_opt_iff, not_exists, not_and]

/-- Every sink (terminal position) has nim-number `0`. -/
@[simp] theorem Rulegraph.nimNumber_eq_zero_of_isSink {R : Rulegraph.{u}} {p : R}
    (hp : R.digraph.IsSink p) : R.nimNumber p = 0 :=
  R.nimNumber_eq_iff.mpr ⟨fun q hq ↦ (hp q hq).elim, fun _ hc ↦ (hc.not_ge zero_le).elim⟩

/-- Under normal play, a position is a `P`-position iff its nim-number is `0`. -/
theorem Rulegraph.normalOutcome_eq_P_iff_nimNumber_eq_zero (R : Rulegraph.{u}) (p : R) :
    R.normalOutcome p = .P ↔ R.nimNumber p = 0 := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    rw [Rulegraph.normalOutcome, normalOutcome_eq_P_iff, R.nimNumber_eq_iff]
    constructor
    · intro h
      refine ⟨fun q hq ↦ (ih q hq).not.mp (Outcome.ne_P_iff.mpr (h q hq)),
        fun _ hc ↦ (hc.not_ge zero_le).elim⟩
    · rintro ⟨h, -⟩ q hq; rw [← Outcome.ne_P_iff]; exact fun hP ↦ h q hq ((ih q hq).mp hP)

/-- Under normal play, a position is an `N`-position iff its nim-number is nonzero. -/
theorem Rulegraph.normalOutcome_eq_N_iff_nimNumber_ne_zero (R : Rulegraph.{u}) (p : R) :
    R.normalOutcome p = .N ↔ R.nimNumber p ≠ 0 := by
  rw [← Outcome.ne_P_iff, ne_eq, R.normalOutcome_eq_P_iff_nimNumber_eq_zero p]

/-- On an out-locally finite rulegraph `R`, `R.nimNumber p` equals `Digraph.grundy` cast to
`Ordinal.{u}`. -/
theorem Rulegraph.nimNumber_eq_grundy (R : Rulegraph.{u}) (hfin : R.digraph.IsOutLocallyFinite)
    (p : R) :
    R.nimNumber p = ((R.digraph.grundy R.wellFounded_flip hfin p : ℕ) : Ordinal.{u}) := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    refine R.nimNumber_eq_iff.mpr ⟨fun q hq ↦ ?_, fun c hc ↦ ?_⟩
    · rw [ih q hq, ne_eq, Nat.cast_inj]; exact Digraph.grundy_ne_of_adj hq
    · obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hc.le
      obtain ⟨q, hq, hmq⟩ := Digraph.exists_adj_grundy_eq (Nat.cast_lt.mp hc)
      exact ⟨q, hq, by rw [ih q hq, hmq]⟩

/-- Digraph isomorphisms between rulegraphs preserve `nimNumber`. -/
theorem Rulegraph.nimNumber_eq_of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph)
    (p : R) : S.nimNumber (φ p) = R.nimNumber p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    refine S.nimNumber_eq_iff.mpr ⟨fun v hpv ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := φ.surjective v
      have hpq : R.digraph.Adj p q := φ.map_rel_iff.mp hpv
      rw [ih q hpq]; exact R.nimNumber_ne_of_adj hpq
    · obtain ⟨q, hpq, hqc⟩ := R.exists_adj_nimNumber_eq hc
      exact ⟨φ q, φ.map_rel_iff.mpr hpq, (ih q hpq).trans hqc⟩

private theorem subgamegraph_nimNumber_eq_aux (R : Rulegraph.{u}) (p q : R)
    (hq : Relation.ReflTransGen R.digraph.Adj p q) :
    (R.subgamegraph p).toRulegraph.nimNumber (R.subgamegraphMk q hq) = R.nimNumber q := by
  induction q using R.wellFounded_flip.induction with
  | h q ih =>
    refine (R.subgamegraph p).toRulegraph.nimNumber_eq_iff.mpr ⟨fun r hqr ↦ ?_, fun c hc ↦ ?_⟩
    · rw [Rulegraph.subgamegraph_adj_iff, Rulegraph.subgamegraphVal_mk] at hqr
      rw [← R.subgamegraphMk_val r, ih (R.subgamegraphVal r) hqr (R.subgamegraphProp r)]
      exact R.nimNumber_ne_of_adj hqr
    · obtain ⟨r, hqr, hrc⟩ := R.exists_adj_nimNumber_eq hc
      have hr : Relation.ReflTransGen R.digraph.Adj p r := hq.tail hqr
      exact ⟨R.subgamegraphMk r hr, (Rulegraph.subgamegraph_adj_iff R p _ _).mpr hqr,
        (ih r hqr hr).trans hrc⟩

/-- The nim-number of any position in `R.subgamegraph p` agrees with its nim-number in `R`. -/
theorem Rulegraph.subgamegraph_nimNumber_eq (R : Rulegraph.{u}) (p : R)
    (q : R.subgamegraph p) :
    (R.subgamegraph p).toRulegraph.nimNumber q = R.nimNumber (R.subgamegraphVal q) := by
  rw [← R.subgamegraphMk_val q]
  exact subgamegraph_nimNumber_eq_aux R p (R.subgamegraphVal q) (R.subgamegraphProp q)

/-- The nim-number of a gamegraph `G` is the nim-number of its starting position. -/
noncomputable def Gamegraph.nimNumber (G : Gamegraph.{u}) : Ordinal.{u} :=
  G.toRulegraph.nimNumber G.start

/-- Digraph-isomorphic gamegraphs have the same nim-number. -/
theorem Gamegraph.nimNumber_eq_of_iso {G H : Gamegraph.{u}} (φ : G.digraph.Iso H.digraph) :
    H.nimNumber = G.nimNumber := by
  have hstart : φ G.start = H.start :=
    H.unique_source (φ G.start) (φ.isSource_iff.mpr G.isSource_start)
  rw [Gamegraph.nimNumber, Gamegraph.nimNumber, ← hstart]
  exact Rulegraph.nimNumber_eq_of_iso φ G.start

/-- The *formal birthday* `R.fbd p` of a position `p` in a rulegraph `R`, defined recursively by
`⨆ q ∈ R.opt p, (R.fbd q + 1)`. -/
noncomputable def Rulegraph.fbd (R : Rulegraph.{u}) (p : R) : Ordinal.{u} :=
  R.wellFounded_flip.fix (C := fun _ ↦ Ordinal.{u})
    (fun q f ↦ ⨆ r : {r : R // R.digraph.Adj q r}, f r.1 r.2 + 1) p

/-- Recursive unfolding equation for `Rulegraph.fbd`. -/
theorem Rulegraph.fbd_def (R : Rulegraph.{u}) (p : R) :
    R.fbd p = ⨆ q : R.digraph.outNeighborSet p, R.fbd q.1 + 1 := by
  conv_lhs => rw [Rulegraph.fbd, WellFounded.fix_eq]
  rfl

/-- Upper-bound characterization of `Rulegraph.fbd`. -/
theorem Rulegraph.fbd_le_iff (R : Rulegraph.{u}) {p : R} {a : Ordinal.{u}} :
    R.fbd p ≤ a ↔ ∀ q : R, R.digraph.Adj p q → R.fbd q < a := by
  rw [R.fbd_def p, Ordinal.iSup_add_one_le_iff]
  exact ⟨fun h q hq ↦ h ⟨q, hq⟩, fun h ⟨q, hq⟩ ↦ h q hq⟩

/-- Strict lower-bound characterization of `Rulegraph.fbd`. -/
theorem Rulegraph.lt_fbd_iff (R : Rulegraph.{u}) {p : R} {a : Ordinal.{u}} :
    a < R.fbd p ↔ ∃ q : R, R.digraph.Adj p q ∧ a ≤ R.fbd q := by
  rw [R.fbd_def p, Ordinal.lt_iSup_add_one_iff]
  exact ⟨fun ⟨⟨q, hq⟩, h⟩ ↦ ⟨q, hq, h⟩, fun ⟨q, hq, h⟩ ↦ ⟨⟨q, hq⟩, h⟩⟩

/-- Moving along an arc strictly decreases formal birthday. -/
theorem Rulegraph.fbd_lt_of_adj {R : Rulegraph.{u}} {p q : R} (hpq : R.digraph.Adj p q) :
    R.fbd q < R.fbd p := (R.lt_fbd_iff).mpr ⟨q, hpq, le_rfl⟩

/-- Passing to any subposition weakly decreases formal birthday. -/
theorem Rulegraph.fbd_le_of_isSubposition {R : Rulegraph.{u}} {p q : R}
    (hpq : IsSubposition R.digraph p q) : R.fbd q ≤ R.fbd p := by
  induction hpq with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (R.fbd_lt_of_adj hstep).le.trans ih

/-- A position has formal birthday `0` if and only if it is a sink. -/
theorem Rulegraph.fbd_eq_zero_iff_isSink (R : Rulegraph.{u}) {p : R} :
    R.fbd p = 0 ↔ R.digraph.IsSink p := by
  rw [← nonpos_iff_eq_zero, R.fbd_le_iff, Digraph.isSink_iff]
  refine forall_congr' fun q ↦ ⟨fun h hpq ↦ (h hpq).not_ge zero_le, fun h hpq ↦ (h hpq).elim⟩

/-- The *formal birthday of a rulegraph* `R` is `⨆ p : R, R.fbd p`. -/
noncomputable def Rulegraph.fbdRulegraph (R : Rulegraph.{u}) : Ordinal.{u} := ⨆ p : R, R.fbd p
/-- The *formal birthday of a gamegraph* `G` is the formal birthday of its starting position. -/
noncomputable def Gamegraph.fbd (G : Gamegraph.{u}) : Ordinal.{u} := G.toRulegraph.fbd G.start

/-- For any gamegraph `G`, `G.toRulegraph.fbdRulegraph` equals `G.toRulegraph.fbd G.start`. -/
theorem fbdRulegraph_gamegraph (G : Gamegraph.{u}) :
    G.toRulegraph.fbdRulegraph = G.toRulegraph.fbd G.start :=
  le_antisymm (Ordinal.iSup_le fun p ↦ G.toRulegraph.fbd_le_of_isSubposition (G.reachable p))
    (Ordinal.le_iSup (fun p : G ↦ G.toRulegraph.fbd p) G.start)

/-- The nim-number of any position is at most its formal birthday. -/
theorem Rulegraph.nimNumber_le_fbd (R : Rulegraph.{u}) (p : R) : R.nimNumber p ≤ R.fbd p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    rw [R.nimNumber_def p]
    refine Ordinal.mex_le_of_notMem fun ⟨q, hq, hqeq⟩ ↦ ?_
    exact ((ih q hq).trans_lt (R.fbd_lt_of_adj hq)).ne hqeq

/-- Digraph isomorphisms preserve formal birthdays. -/
theorem Rulegraph.fbd_eq_of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph) (p : R) :
    S.fbd (φ p) = R.fbd p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    refine le_antisymm (S.fbd_le_iff.mpr fun v hpv ↦ ?_) (R.fbd_le_iff.mpr fun q hpq ↦ ?_)
    · obtain ⟨q, rfl⟩ := φ.surjective v
      have hpq : R.digraph.Adj p q := φ.map_rel_iff.mp hpv
      rw [ih q hpq]; exact R.fbd_lt_of_adj hpq
    · rw [← ih q hpq]; exact S.fbd_lt_of_adj (φ.map_rel_iff.mpr hpq)

end NimAndFbd

/-! ### 7. Disjunctive sums and transfinite nim-addition -/

section SumAndNimAdd

/-- The disjunctive sum (box product) `R.sum S` of two rulegraphs `R` and `S`. -/
def Rulegraph.sum (R S : Rulegraph.{u}) : Rulegraph.{u} where
  carrier := R × S
  digraph := R.digraph.cartSum S.digraph
  wellFounded_flip := Digraph.cartSum_wellFounded_flip R.wellFounded_flip S.wellFounded_flip

/-- Adjacency characterization in `R.sum S`. -/
@[simp] theorem Rulegraph.sum_adj_iff (R S : Rulegraph.{u}) {p q : R × S} :
    (R.sum S).digraph.Adj p q ↔
      (R.digraph.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ S.digraph.Adj p.2 q.2) := .rfl

/-- Lift left-component reachability into `G.cartSum H`. -/
theorem cartSum_reflTransGen_left {V W : Type*} {G : Digraph V} {H : Digraph W}
    {s p : V} (q : W) (hsp : Relation.ReflTransGen G.Adj s p) :
    Relation.ReflTransGen (G.cartSum H).Adj (s, q) (p, q) := by
  induction hsp with | refl => exact .refl | tail _ h ih => exact ih.tail (.inl ⟨h, rfl⟩)

/-- Lift right-component reachability into `G.cartSum H`. -/
theorem cartSum_reflTransGen_right {V W : Type*} {G : Digraph V} {H : Digraph W}
    (p : V) {t q : W} (htq : Relation.ReflTransGen H.Adj t q) :
    Relation.ReflTransGen (G.cartSum H).Adj (p, t) (p, q) := by
  induction htq with | refl => exact .refl | tail _ h ih => exact ih.tail (.inr ⟨rfl, h⟩)

/-- The disjunctive sum (box product) `G.sum H` of two gamegraphs `G` and `H`. -/
def Gamegraph.sum (G H : Gamegraph.{u}) : Gamegraph.{u} where
  toRulegraph := G.toRulegraph.sum H.toRulegraph
  start := (G.start, H.start)
  isSource_start := fun ⟨p, q⟩ h ↦
    h.elim (fun ⟨hp, _⟩ ↦ G.isSource_start p hp) fun ⟨_, hq⟩ ↦ H.isSource_start q hq
  unique_source := by
    rintro ⟨p, q⟩ hsrc
    exact Prod.ext (G.unique_source p fun u hu ↦ hsrc (u, q) (.inl ⟨hu, rfl⟩))
      (H.unique_source q fun v hv ↦ hsrc (p, v) (.inr ⟨rfl, hv⟩))
  reachable := fun ⟨p, q⟩ ↦
    (cartSum_reflTransGen_left H.start (G.reachable p)).trans
      (cartSum_reflTransGen_right p (H.reachable q))

/-- The starting position of `G.sum H` is `(G.start, H.start)`. -/
@[simp] theorem Gamegraph.sum_start (G H : Gamegraph.{u}) :
    (G.sum H).start = (G.start, H.start) := rfl

/-- Transfinite *nim-addition* `nimAdd a b` (`a ⊕ b`) on ordinals, defined by well-founded
recursion on `Prod.Lex (<) (<)` via `Ordinal.mex`. -/
noncomputable def nimAdd (a b : Ordinal.{u}) : Ordinal.{u} :=
  (WellFounded.prod_lex (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → _ → Prop))
      wellFounded_lt).fix
    (C := fun _ ↦ Ordinal.{u})
    (fun (q : Ordinal.{u} × Ordinal.{u}) f ↦
      Ordinal.mex
        (Set.range (fun a' : Set.Iio q.1 ↦ f (a'.1, q.2) (Prod.Lex.left _ _ a'.2)) ∪
          Set.range (fun b' : Set.Iio q.2 ↦ f (q.1, b'.1) (Prod.Lex.right _ b'.2))))
    (a, b)

/-- Recursive unfolding equation for `nimAdd`. -/
theorem nimAdd_def (a b : Ordinal.{u}) :
    nimAdd a b =
      Ordinal.mex
        (Set.range (fun a' : Set.Iio a ↦ nimAdd a'.1 b) ∪
          Set.range (fun b' : Set.Iio b ↦ nimAdd a b'.1)) := by
  conv_lhs => rw [nimAdd, WellFounded.fix_eq]
  rw [Ordinal.mex_def, Ordinal.mex_def]; rfl

/-- Lowering the left argument strictly produces a value distinct from `nimAdd a b`. -/
theorem nimAdd_ne_of_lt_left {a' a b : Ordinal.{u}} (h : a' < a) :
    nimAdd a' b ≠ nimAdd a b := by
  intro heq; rw [nimAdd_def a b] at heq
  exact Ordinal.mex_notMem
    (Set.range (fun x : Set.Iio a ↦ nimAdd x.1 b) ∪ Set.range (fun y : Set.Iio b ↦ nimAdd a y.1))
    (Or.inl ⟨⟨a', h⟩, heq⟩)

/-- Lowering the right argument strictly produces a value distinct from `nimAdd a b`. -/
theorem nimAdd_ne_of_lt_right {a b' b : Ordinal.{u}} (h : b' < b) :
    nimAdd a b' ≠ nimAdd a b := by
  intro heq; rw [nimAdd_def a b] at heq
  exact Ordinal.mex_notMem
    (Set.range (fun x : Set.Iio a ↦ nimAdd x.1 b) ∪ Set.range (fun y : Set.Iio b ↦ nimAdd a y.1))
    (Or.inr ⟨⟨b', h⟩, heq⟩)

/-- Every ordinal strictly smaller than `nimAdd a b` is attained by lowering one argument. -/
theorem of_lt_nimAdd {a b c : Ordinal.{u}} (hc : c < nimAdd a b) :
    (∃ a' < a, nimAdd a' b = c) ∨ (∃ b' < b, nimAdd a b' = c) := by
  rw [nimAdd_def a b] at hc
  rcases Ordinal.of_lt_mex hc with ⟨⟨a', ha'⟩, h⟩ | ⟨⟨b', hb'⟩, h⟩
  · exact .inl ⟨a', ha', h⟩
  · exact .inr ⟨b', hb', h⟩

/-- Uniqueness characterization of `nimAdd a b = c`. -/
theorem nimAdd_eq_iff {a b c : Ordinal.{u}} :
    nimAdd a b = c ↔
      (∀ a' < a, nimAdd a' b ≠ c) ∧
        (∀ b' < b, nimAdd a b' ≠ c) ∧
        ∀ d < c, (∃ a' < a, nimAdd a' b = d) ∨ (∃ b' < b, nimAdd a b' = d) := by
  rw [nimAdd_def a b, Ordinal.mex_eq_iff]
  simp only [Set.mem_union, Set.mem_range, Subtype.exists, Set.mem_Iio, exists_prop,
    not_or, not_exists, not_and]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Distinct left arguments yield distinct nim-sums. -/
theorem nimAdd_ne_of_ne_left {a₁ a₂ b : Ordinal.{u}} (h : a₁ ≠ a₂) :
    nimAdd a₁ b ≠ nimAdd a₂ b := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact nimAdd_ne_of_lt_left hlt
  · exact (nimAdd_ne_of_lt_left hlt).symm

/-- Distinct right arguments yield distinct nim-sums. -/
theorem nimAdd_ne_of_ne_right {a b₁ b₂ : Ordinal.{u}} (h : b₁ ≠ b₂) :
    nimAdd a b₁ ≠ nimAdd a b₂ := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact nimAdd_ne_of_lt_right hlt
  · exact (nimAdd_ne_of_lt_right hlt).symm

/-- `nimAdd · b` is injective. -/
theorem nimAdd_left_injective (b : Ordinal.{u}) : Function.Injective (nimAdd · b) :=
  fun _ _ h ↦ by_contra fun hne ↦ nimAdd_ne_of_ne_left hne h

/-- `nimAdd a` is injective. -/
theorem nimAdd_right_injective (a : Ordinal.{u}) : Function.Injective (nimAdd a) :=
  fun _ _ h ↦ by_contra fun hne ↦ nimAdd_ne_of_ne_right hne h

/-- Nim-addition on ordinals is commutative. -/
theorem nimAdd_comm (a b : Ordinal.{u}) : nimAdd a b = nimAdd b a := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a ih_a =>
    induction b using WellFoundedLT.induction with
    | ind b ih_b =>
      rw [nimAdd_def a b, nimAdd_def b a, Ordinal.mex_def, Ordinal.mex_def]
      conv_rhs => rw [Set.union_comm]
      congr 2; congr 1
      · ext x; simp only [Set.mem_range, Subtype.exists, Set.mem_Iio, exists_prop]
        exact exists_congr fun a' ↦ and_congr_right fun ha' ↦ by rw [ih_a a' ha' b]
      · ext x; simp only [Set.mem_range, Subtype.exists, Set.mem_Iio, exists_prop]
        exact exists_congr fun b' ↦ and_congr_right fun hb' ↦ by rw [ih_b b' hb']

/-- `0` is a right identity for `nimAdd`. -/
@[simp] theorem nimAdd_zero (a : Ordinal.{u}) : nimAdd a 0 = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine nimAdd_eq_iff.mpr ⟨fun a' ha' ↦ ?_, fun _ hb ↦ (hb.not_ge zero_le).elim, fun d hd ↦ ?_⟩
    · rw [ih a' ha']; exact ha'.ne
    · exact .inl ⟨d, hd, ih d hd⟩

/-- `0` is a left identity for `nimAdd`. -/
@[simp] theorem zero_nimAdd (b : Ordinal.{u}) : nimAdd 0 b = b := by
  rw [nimAdd_comm, nimAdd_zero]

/-- Every ordinal is its own nim-inverse: `nimAdd a a = 0`. -/
@[simp] theorem nimAdd_self (a : Ordinal.{u}) : nimAdd a a = 0 := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine nimAdd_eq_iff.mpr ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_, fun _ hd ↦ (hd.not_ge zero_le).elim⟩
    · intro h0; have hne : nimAdd a' a' ≠ nimAdd a' a := nimAdd_ne_of_lt_right ha'
      rw [ih a' ha', h0] at hne; exact hne rfl
    · intro h0
      have hne : nimAdd b' b' ≠ nimAdd a b' :=
        by simpa only [nimAdd_comm a b'] using nimAdd_ne_of_lt_right hb'
      rw [ih b' hb', h0] at hne; exact hne rfl

/-- On natural numbers cast into `Ordinal.{u}`, `nimAdd` coincides with bitwise exclusive-or. -/
theorem nimAdd_natCast_eq_xor (m n : ℕ) :
    nimAdd (m : Ordinal.{u}) (n : Ordinal.{u}) = ((m ^^^ n : ℕ) : Ordinal.{u}) := by
  suffices ∀ k m n : ℕ, m + n = k →
      nimAdd (m : Ordinal.{u}) (n : Ordinal.{u}) = ((m ^^^ n : ℕ) : Ordinal.{u}) from
    this (m + n) m n rfl
  intro k
  refine Nat.strongRecOn k fun s ih m n hmn ↦ ?_
  refine nimAdd_eq_iff.mpr ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨m', rfl⟩ := Ordinal.eq_natCast_of_le_natCast ha'.le
    have hm' : m' < m := Nat.cast_lt.mp ha'
    rw [ih (m' + n) (hmn ▸ Nat.add_lt_add_right hm' n) m' n rfl, ne_eq, Nat.cast_inj]
    intro hxor
    exact hm'.ne (by simpa only [Nat.xor_xor_cancel_right] using congrArg (· ^^^ n) hxor)
  · obtain ⟨n', rfl⟩ := Ordinal.eq_natCast_of_le_natCast hb'.le
    have hn' : n' < n := Nat.cast_lt.mp hb'
    rw [ih (m + n') (hmn ▸ Nat.add_lt_add_left hn' m) m n' rfl, ne_eq, Nat.cast_inj]
    intro hxor
    exact hn'.ne (by simpa only [Nat.xor_xor_cancel_left] using congrArg (m ^^^ ·) hxor)
  · obtain ⟨c, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hd.le
    rcases Nat.lt_xor_cases (Nat.cast_lt.mp hd) with hcm | hcn
    · refine .inl ⟨((c ^^^ n : ℕ) : Ordinal.{u}), Nat.cast_lt.mpr hcm, ?_⟩
      rw [ih ((c ^^^ n) + n) (hmn ▸ Nat.add_lt_add_right hcm n) (c ^^^ n) n rfl,
        Nat.xor_xor_cancel_right]
    · refine .inr ⟨((c ^^^ m : ℕ) : Ordinal.{u}), Nat.cast_lt.mpr hcn, ?_⟩
      rw [ih (m + (c ^^^ m)) (hmn ▸ Nat.add_lt_add_left hcn m) m (c ^^^ m) rfl,
        Nat.xor_comm c m, Nat.xor_xor_cancel_left]

/-- **Sprague–Grundy Sum Formula**: the nim-number of `(p, q)` in `R.sum S` equals
`nimAdd (R.nimNumber p) (S.nimNumber q)`. -/
theorem nimNumber_sum (R S : Rulegraph.{u}) (p : R) (q : S) :
    (R.sum S).nimNumber (p, q) = nimAdd (R.nimNumber p) (S.nimNumber q) := by
  induction p using R.wellFounded_flip.induction generalizing q with
  | h p ihR =>
    induction q using S.wellFounded_flip.induction with
    | h q ihS =>
      refine (R.sum S).nimNumber_eq_iff.mpr ⟨fun ⟨p', q'⟩ hpq ↦ ?_, fun c hc ↦ ?_⟩
      · rcases hpq with ⟨hp', rfl⟩ | ⟨rfl, hq'⟩
        · rw [ihR p' hp' q]; exact nimAdd_ne_of_ne_left (R.nimNumber_ne_of_adj hp')
        · rw [ihS q' hq']; exact nimAdd_ne_of_ne_right (S.nimNumber_ne_of_adj hq')
      · rcases of_lt_nimAdd hc with ⟨a', ha', hca⟩ | ⟨b', hb', hcb⟩
        · obtain ⟨p', hp', hpa⟩ := R.exists_adj_nimNumber_eq ha'
          exact ⟨(p', q), .inl ⟨hp', rfl⟩, by rw [ihR p' hp' q, hpa, hca]⟩
        · obtain ⟨q', hq', hqb⟩ := S.exists_adj_nimNumber_eq hb'
          exact ⟨(p, q'), .inr ⟨rfl, hq'⟩, by rw [ihS q' hq', hqb, hcb]⟩

/-- The nim-number of `G.sum H` is the nim-sum `nimAdd G.nimNumber H.nimNumber`. -/
theorem Gamegraph.nimNumber_sum (G H : Gamegraph.{u}) :
    (G.sum H).nimNumber = nimAdd G.nimNumber H.nimNumber :=
  Papers.arxiv_2312_00650.nimNumber_sum G.toRulegraph H.toRulegraph G.start H.start

/-- When `G` and `H` have natural-number nim-numbers `m` and `n`, `(G.sum H).nimNumber` equals
`((m ^^^ n : ℕ) : Ordinal.{u})`. -/
theorem Gamegraph.nimNumber_sum_natCast {G H : Gamegraph.{u}} {m n : ℕ}
    (hm : G.nimNumber = m) (hn : H.nimNumber = n) :
    (G.sum H).nimNumber = ((m ^^^ n : ℕ) : Ordinal.{u}) := by
  rw [G.nimNumber_sum H, hm, hn, nimAdd_natCast_eq_xor]

end SumAndNimAdd

/-! ### 8. One-pile Nim gamegraphs and rulegraphs -/

section OnePileNim

/-- One-pile NIM gamegraph `★ξ` with positions modeled on `Set.Iic ξ` (shrunk to `Type u`),
moves strictly decreasing the ordinal pile size, and starting position `ξ`. -/
noncomputable def nimGamegraph (ξ : Ordinal.{u}) : Gamegraph.{u} where
  carrier := Shrink.{u} (Set.Iic ξ)
  digraph :=
    ⟨fun a b ↦ ((equivShrink (Set.Iic ξ)).symm b).1 < ((equivShrink (Set.Iic ξ)).symm a).1⟩
  wellFounded_flip := InvImage.wf (fun a ↦ ((equivShrink (Set.Iic ξ)).symm a).1) wellFounded_lt
  start := equivShrink (Set.Iic ξ) ⟨ξ, Set.mem_Iic.mpr le_rfl⟩
  isSource_start := by
    intro a ha
    change ((equivShrink (Set.Iic ξ)).symm (equivShrink (Set.Iic ξ) ⟨ξ, _⟩)).1 <
      ((equivShrink (Set.Iic ξ)).symm a).1 at ha
    rw [Equiv.symm_apply_apply] at ha
    exact ha.not_ge ((equivShrink (Set.Iic ξ)).symm a).2
  unique_source := by
    intro s hs; by_contra hne
    have hlt : ((equivShrink (Set.Iic ξ)).symm s).1 < ξ :=
      lt_of_le_of_ne ((equivShrink (Set.Iic ξ)).symm s).2 fun heq ↦ hne <|
        (equivShrink (Set.Iic ξ)).symm.injective
          (by rw [Equiv.symm_apply_apply]; exact Subtype.ext heq)
    refine hs (equivShrink (Set.Iic ξ) ⟨ξ, Set.mem_Iic.mpr le_rfl⟩) ?_
    change ((equivShrink (Set.Iic ξ)).symm s).1 <
      ((equivShrink (Set.Iic ξ)).symm (equivShrink (Set.Iic ξ) ⟨ξ, _⟩)).1
    rwa [Equiv.symm_apply_apply]
  reachable := by
    intro p
    by_cases hp : p = equivShrink (Set.Iic ξ) ⟨ξ, Set.mem_Iic.mpr le_rfl⟩
    · subst hp; exact .refl
    · refine .single ?_
      change ((equivShrink (Set.Iic ξ)).symm p).1 <
        ((equivShrink (Set.Iic ξ)).symm (equivShrink (Set.Iic ξ) ⟨ξ, _⟩)).1
      rw [Equiv.symm_apply_apply]
      exact lt_of_le_of_ne ((equivShrink (Set.Iic ξ)).symm p).2 fun heq ↦ hp <|
        (equivShrink (Set.Iic ξ)).symm.injective
          (by rw [Equiv.symm_apply_apply]; exact Subtype.ext heq)

/-- Canonical equivalence between the positions of `nimGamegraph ξ` and `Set.Iic ξ`. -/
noncomputable def nimGamegraphEquiv (ξ : Ordinal.{u}) : nimGamegraph ξ ≃ Set.Iic ξ :=
  (equivShrink (Set.Iic ξ)).symm

/-- Adjacency in `nimGamegraph ξ` is strict inequality of the corresponding ordinals. -/
@[simp] theorem nimGamegraph_adj_iff (ξ : Ordinal.{u}) (a b : nimGamegraph ξ) :
    (nimGamegraph ξ).digraph.Adj a b ↔
      (nimGamegraphEquiv ξ b).1 < (nimGamegraphEquiv ξ a).1 := .rfl

/-- The starting position of `nimGamegraph ξ` corresponds to `ξ`. -/
@[simp] theorem nimGamegraphEquiv_start (ξ : Ordinal.{u}) :
    (nimGamegraphEquiv ξ (nimGamegraph ξ).start).1 = ξ := by
  change ((equivShrink (Set.Iic ξ)).symm (equivShrink (Set.Iic ξ) ⟨ξ, _⟩)).1 = ξ
  rw [Equiv.symm_apply_apply]

/-- Every position `a` of `nimGamegraph ξ` has nim-number equal to its ordinal value. -/
theorem nimNumber_nimGamegraph (ξ : Ordinal.{u}) (a : nimGamegraph ξ) :
    (nimGamegraph ξ).toRulegraph.nimNumber a = (nimGamegraphEquiv ξ a).1 := by
  induction a using (nimGamegraph ξ).wellFounded_flip.induction with
  | h a ih =>
    refine (nimGamegraph ξ).toRulegraph.nimNumber_eq_iff.mpr ⟨fun b hab ↦ ?_, fun c hc ↦ ?_⟩
    · rw [ih b hab]; exact ((nimGamegraph_adj_iff ξ a b).mp hab).ne
    · let b : nimGamegraph ξ :=
        (nimGamegraphEquiv ξ).symm ⟨c, Set.mem_Iic.mpr (hc.le.trans (nimGamegraphEquiv ξ a).2)⟩
      have hbeq : (nimGamegraphEquiv ξ b).1 = c := by simp [b]
      have hab : (nimGamegraph ξ).digraph.Adj a b := by rw [nimGamegraph_adj_iff, hbeq]; exact hc
      exact ⟨b, hab, (ih b hab).trans hbeq⟩

/-- The nim-number of `nimGamegraph ξ` (`★ξ`) equals `ξ`. -/
@[simp] theorem nimGamegraph_nimNumber (ξ : Ordinal.{u}) : (nimGamegraph ξ).nimNumber = ξ := by
  rw [Gamegraph.nimNumber, nimNumber_nimGamegraph, nimGamegraphEquiv_start]

/-- Every position `a` of `nimGamegraph ξ` has formal birthday equal to its ordinal value. -/
theorem fbd_nimGamegraph (ξ : Ordinal.{u}) (a : nimGamegraph ξ) :
    (nimGamegraph ξ).toRulegraph.fbd a = (nimGamegraphEquiv ξ a).1 := by
  induction a using (nimGamegraph ξ).wellFounded_flip.induction with
  | h a ih =>
    refine le_antisymm ((nimGamegraph ξ).toRulegraph.fbd_le_iff.mpr fun b hab ↦ ?_) ?_
    · rw [ih b hab]; exact (nimGamegraph_adj_iff ξ a b).mp hab
    · refine le_of_forall_lt fun c hc ↦ ?_
      let b : nimGamegraph ξ :=
        (nimGamegraphEquiv ξ).symm ⟨c, Set.mem_Iic.mpr (hc.le.trans (nimGamegraphEquiv ξ a).2)⟩
      have hbeq : (nimGamegraphEquiv ξ b).1 = c := by simp [b]
      have hab : (nimGamegraph ξ).digraph.Adj a b := by rw [nimGamegraph_adj_iff, hbeq]; exact hc
      have hlt := (nimGamegraph ξ).toRulegraph.fbd_lt_of_adj hab
      rwa [ih b hab, hbeq] at hlt

/-- The formal birthday of `nimGamegraph ξ` (`★ξ`) equals `ξ`. -/
@[simp] theorem nimGamegraph_fbd (ξ : Ordinal.{u}) : (nimGamegraph ξ).fbd = ξ := by
  rw [Gamegraph.fbd, fbd_nimGamegraph, nimGamegraphEquiv_start]

/-- The truncated one-pile NIM rulegraph `★ξ \ {ξ}` on `Set.Iio ξ` (shrunk to `Type u`). -/
noncomputable def nimLT (ξ : Ordinal.{u}) : Rulegraph.{u} where
  carrier := Shrink.{u} (Set.Iio ξ)
  digraph :=
    ⟨fun a b ↦ ((equivShrink (Set.Iio ξ)).symm b).1 < ((equivShrink (Set.Iio ξ)).symm a).1⟩
  wellFounded_flip := InvImage.wf (fun a ↦ ((equivShrink (Set.Iio ξ)).symm a).1) wellFounded_lt

/-- Canonical equivalence between the positions of `nimLT ξ` and `Set.Iio ξ`. -/
noncomputable def nimLTEquiv (ξ : Ordinal.{u}) : nimLT ξ ≃ Set.Iio ξ :=
  (equivShrink (Set.Iio ξ)).symm

/-- Adjacency in `nimLT ξ` is strict inequality of the corresponding ordinals. -/
@[simp] theorem nimLT_adj_iff (ξ : Ordinal.{u}) (a b : nimLT ξ) :
    (nimLT ξ).digraph.Adj a b ↔ (nimLTEquiv ξ b).1 < (nimLTEquiv ξ a).1 := .rfl

/-- Every position `a` of `nimLT ξ` has nim-number equal to its ordinal value. -/
theorem nimNumber_nimLT (ξ : Ordinal.{u}) (a : nimLT ξ) :
    (nimLT ξ).nimNumber a = (nimLTEquiv ξ a).1 := by
  induction a using (nimLT ξ).wellFounded_flip.induction with
  | h a ih =>
    refine (nimLT ξ).nimNumber_eq_iff.mpr ⟨fun b hab ↦ ?_, fun c hc ↦ ?_⟩
    · rw [ih b hab]; exact ((nimLT_adj_iff ξ a b).mp hab).ne
    · let b : nimLT ξ :=
        (nimLTEquiv ξ).symm ⟨c, Set.mem_Iio.mpr (hc.trans (nimLTEquiv ξ a).2)⟩
      have hbeq : (nimLTEquiv ξ b).1 = c := by simp [b]
      have hab : (nimLT ξ).digraph.Adj a b := by rw [nimLT_adj_iff, hbeq]; exact hc
      exact ⟨b, hab, (ih b hab).trans hbeq⟩

private lemma nimLT_isSubposition_iff (ξ : Ordinal.{u}) (a b : nimLT ξ) :
    Relation.ReflTransGen (nimLT ξ).digraph.Adj a b ↔
      (nimLTEquiv ξ b).1 ≤ (nimLTEquiv ξ a).1 := by
  constructor
  · intro hab; induction hab with
    | refl => exact le_rfl | tail _ h ih => exact ((nimLT_adj_iff ξ _ _).mp h).le.trans ih
  · intro hle; rcases lt_or_eq_of_le hle with hlt | heq
    · exact .single ((nimLT_adj_iff ξ a b).mpr hlt)
    · have hab : b = a := (nimLTEquiv ξ).injective (Subtype.ext heq); subst hab; exact .refl

private noncomputable def nimGamegraphIsoNimLTSub {ξ η : Ordinal.{u}} (hη : η < ξ) :
    (nimGamegraph η).digraph.Iso
      ((nimLT ξ).subgamegraph ((nimLTEquiv ξ).symm ⟨η, hη⟩)).digraph where
  toFun a := Rulegraph.subgamegraphMk
    ((nimLTEquiv ξ).symm ⟨(nimGamegraphEquiv η a).1, (nimGamegraphEquiv η a).2.trans_lt hη⟩)
    (by
      rw [nimLT_isSubposition_iff]; simp only [Equiv.apply_symm_apply]
      exact (nimGamegraphEquiv η a).2)
  invFun q := (nimGamegraphEquiv η).symm
    ⟨(nimLTEquiv ξ (Rulegraph.subgamegraphVal q)).1, Set.mem_Iic.mpr (by
      have hq := (nimLT_isSubposition_iff ξ ((nimLTEquiv ξ).symm ⟨η, hη⟩)
        (Rulegraph.subgamegraphVal q)).mp (Rulegraph.subgamegraphProp q)
      simpa only [Equiv.apply_symm_apply] using hq)⟩
  left_inv a := (nimGamegraphEquiv η).injective (Subtype.ext (by simp))
  right_inv q := (Rulegraph.subgamegraphEquiv _ _).injective
    (Subtype.ext ((nimLTEquiv ξ).injective (Subtype.ext (by simp))))
  map_rel_iff' := by simp

/-- `nimLT Ordinal.omega0` (`★ω \ {ω}`) is a rulegraph for all finite one-pile NIM gamegraphs. -/
theorem isRulegraphFor_nimLT_omega0 :
    IsRulegraphFor (nimLT Ordinal.omega0)
      {G : Gamegraph.{0} | ∃ n : ℕ, G = nimGamegraph (n : Ordinal.{0})} := by
  rintro _ ⟨n, rfl⟩
  have hn : (n : Ordinal.{0}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
  exact ⟨(nimLTEquiv Ordinal.omega0).symm ⟨n, hn⟩, ⟨nimGamegraphIsoNimLTSub hn⟩⟩

/-- In `nimLT Ordinal.omega0`, distinct positions have non-isomorphic subgamegraphs (unique
representatives). -/
theorem nimLT_omega0_unique_rep :
    ∀ a b : nimLT Ordinal.omega0,
      Nonempty (((nimLT Ordinal.omega0).subgamegraph a).digraph.Iso
        ((nimLT Ordinal.omega0).subgamegraph b).digraph) → a = b := by
  rintro a b ⟨φ⟩
  have hnim := Gamegraph.nimNumber_eq_of_iso φ
  rw [Gamegraph.nimNumber, Gamegraph.nimNumber,
    Rulegraph.subgamegraph_nimNumber_eq, Rulegraph.subgamegraph_nimNumber_eq,
    Rulegraph.subgamegraphVal_start, Rulegraph.subgamegraphVal_start,
    nimNumber_nimLT, nimNumber_nimLT] at hnim
  exact (nimLTEquiv Ordinal.omega0).injective (Subtype.ext hnim.symm)

/-- The disjoint union `Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0}))` is a
rulegraph for all finite one-pile NIM gamegraphs. -/
theorem isRulegraphFor_sigma_nimNat :
    IsRulegraphFor (Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0})))
      {G : Gamegraph.{0} | ∃ n : ℕ, G = nimGamegraph (n : Ordinal.{0})} := by
  have hrange : {G : Gamegraph.{0} | ∃ n : ℕ, G = nimGamegraph (n : Ordinal.{0})} =
      Set.range (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0})) := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
  rw [hrange]
  exact Rulegraph.isRulegraphFor_sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0}))

private lemma nimGamegraph_isSubposition_iff (ξ : Ordinal.{u}) (a b : nimGamegraph ξ) :
    Relation.ReflTransGen (nimGamegraph ξ).digraph.Adj a b ↔
      (nimGamegraphEquiv ξ b).1 ≤ (nimGamegraphEquiv ξ a).1 := by
  constructor
  · intro hab; induction hab with
    | refl => exact le_rfl | tail _ h ih => exact ((nimGamegraph_adj_iff ξ _ _).mp h).le.trans ih
  · intro hle; rcases lt_or_eq_of_le hle with hlt | heq
    · exact .single ((nimGamegraph_adj_iff ξ a b).mpr hlt)
    · have hab : b = a := (nimGamegraphEquiv ξ).injective (Subtype.ext heq); subst hab; exact .refl

private noncomputable def nimGamegraphIsoSub {η ξ : Ordinal.{u}} (hη : η ≤ ξ) :
    (nimGamegraph η).digraph.Iso
      ((nimGamegraph ξ).toRulegraph.subgamegraph
        ((nimGamegraphEquiv ξ).symm ⟨η, hη⟩)).digraph where
  toFun a := Rulegraph.subgamegraphMk
    ((nimGamegraphEquiv ξ).symm ⟨(nimGamegraphEquiv η a).1, (nimGamegraphEquiv η a).2.trans hη⟩)
    (by
      rw [nimGamegraph_isSubposition_iff]; simp only [Equiv.apply_symm_apply]
      exact (nimGamegraphEquiv η a).2)
  invFun q := (nimGamegraphEquiv η).symm
    ⟨(nimGamegraphEquiv ξ (Rulegraph.subgamegraphVal q)).1, Set.mem_Iic.mpr (by
      have hq := (nimGamegraph_isSubposition_iff ξ ((nimGamegraphEquiv ξ).symm ⟨η, hη⟩)
        (Rulegraph.subgamegraphVal q)).mp (Rulegraph.subgamegraphProp q)
      simpa only [Equiv.apply_symm_apply] using hq)⟩
  left_inv a := (nimGamegraphEquiv η).injective (Subtype.ext (by simp))
  right_inv q := (Rulegraph.subgamegraphEquiv _ _).injective
    (Subtype.ext ((nimGamegraphEquiv ξ).injective (Subtype.ext (by simp))))
  map_rel_iff' := by simp

/-- In the disjoint union `Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0}))`, every
finite one-pile NIM gamegraph is represented infinitely many times. -/
theorem infinite_reps_sigma_nimNat (m : ℕ) :
    {p : Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0})) |
      Nonempty ((nimGamegraph (m : Ordinal.{0})).digraph.Iso
        ((Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0}))).subgamegraph
          p).digraph)}.Infinite := by
  let 𝒢 : ℕ → Gamegraph.{0} := fun n ↦ nimGamegraph (n : Ordinal.{0})
  let f : {n : ℕ // m ≤ n} → Rulegraph.sigma 𝒢 := fun n ↦
    ⟨n.1, (nimGamegraphEquiv (n.1 : Ordinal.{0})).symm ⟨m, Set.mem_Iic.mpr (Nat.cast_le.mpr n.2)⟩⟩
  have hf_inj : Function.Injective f := fun n₁ n₂ h ↦ Subtype.ext (congrArg Sigma.fst h)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨⟨n, hmn⟩, rfl⟩
  let q : 𝒢 n :=
    (nimGamegraphEquiv (n : Ordinal.{0})).symm ⟨m, Set.mem_Iic.mpr (Nat.cast_le.mpr hmn)⟩
  exact ⟨(nimGamegraphIsoSub (Nat.cast_le.mpr hmn)).trans
    (Rulegraph.sigmaSubgamegraphIsoAt 𝒢 n q)⟩

/-- Concrete sanity witness contrasting normal play and misère play on `★0`, `★1`, `★2`,
and verifying the Sprague–Grundy sum formula on `★3 + ★5` and transfinite `★ω`. -/
theorem nimGamegraph_normal_misere_and_sum_witness :
    (nimGamegraph (0 : Ordinal.{0})).normalOutcome = .P ∧
      (nimGamegraph (0 : Ordinal.{0})).misereOutcome = .N ∧
      (nimGamegraph (1 : Ordinal.{0})).normalOutcome = .N ∧
      (nimGamegraph (1 : Ordinal.{0})).misereOutcome = .P ∧
      (nimGamegraph (2 : Ordinal.{0})).normalOutcome = .N ∧
      (nimGamegraph (2 : Ordinal.{0})).misereOutcome = .N ∧
      ((nimGamegraph (3 : Ordinal.{0})).sum (nimGamegraph (5 : Ordinal.{0}))).nimNumber =
        (6 : Ordinal.{0}) ∧
      (nimGamegraph Ordinal.omega0).nimNumber = Ordinal.omega0 := by
  have isSink_zero : ∀ {ξ : Ordinal.{0}} (a : nimGamegraph ξ),
      (nimGamegraphEquiv ξ a).1 = 0 → (nimGamegraph ξ).digraph.IsSink a := by
    intro ξ a ha b hab; rw [nimGamegraph_adj_iff, ha] at hab; exact hab.not_ge zero_le
  have h0_sink : (nimGamegraph (0 : Ordinal.{0})).digraph.IsSink
      (nimGamegraph (0 : Ordinal.{0})).start := isSink_zero _ (nimGamegraphEquiv_start 0)
  let b10 : nimGamegraph (1 : Ordinal.{0}) :=
    (nimGamegraphEquiv (1 : Ordinal.{0})).symm ⟨0, Set.mem_Iic.mpr zero_le_one⟩
  have hb10 : (nimGamegraph (1 : Ordinal.{0})).digraph.Adj
      (nimGamegraph (1 : Ordinal.{0})).start b10 := by
    rw [nimGamegraph_adj_iff, nimGamegraphEquiv_start]; simp [b10]
  have h1_opt_sink : ∀ b : nimGamegraph (1 : Ordinal.{0}),
      (nimGamegraph (1 : Ordinal.{0})).digraph.Adj (nimGamegraph (1 : Ordinal.{0})).start b →
        (nimGamegraph (1 : Ordinal.{0})).digraph.IsSink b := fun b hb ↦ by
    rw [nimGamegraph_adj_iff, nimGamegraphEquiv_start] at hb
    exact isSink_zero b (Order.lt_one_iff.mp hb)
  have h1_norm : (nimGamegraph (1 : Ordinal.{0})).normalOutcome = .N := by
    rw [Gamegraph.normalOutcome, Rulegraph.normalOutcome, normalOutcome_eq_N_iff]
    exact ⟨b10, hb10, normalOutcome_eq_P_of_isSink (h1_opt_sink b10 hb10)⟩
  have h1_mis : (nimGamegraph (1 : Ordinal.{0})).misereOutcome = .P := by
    rw [Gamegraph.misereOutcome, Rulegraph.misereOutcome,
      misereOutcome_eq_P_iff_of_not_isSink (fun h ↦ h b10 hb10)]
    exact fun b hb ↦ misereOutcome_eq_N_of_isSink (h1_opt_sink b hb)
  let b20 : nimGamegraph (2 : Ordinal.{0}) :=
    (nimGamegraphEquiv (2 : Ordinal.{0})).symm
      ⟨0, Set.mem_Iic.mpr (zero_le : (0 : Ordinal.{0}) ≤ 2)⟩
  let b21 : nimGamegraph (2 : Ordinal.{0}) :=
    (nimGamegraphEquiv (2 : Ordinal.{0})).symm ⟨1, Set.mem_Iic.mpr one_le_two⟩
  have hb20 : (nimGamegraph (2 : Ordinal.{0})).digraph.Adj
      (nimGamegraph (2 : Ordinal.{0})).start b20 := by
    rw [nimGamegraph_adj_iff, nimGamegraphEquiv_start]; simp [b20]
  have hb21 : (nimGamegraph (2 : Ordinal.{0})).digraph.Adj
      (nimGamegraph (2 : Ordinal.{0})).start b21 := by
    rw [nimGamegraph_adj_iff, nimGamegraphEquiv_start]; simp [b21]
  have hb21_0 : (nimGamegraph (2 : Ordinal.{0})).digraph.Adj b21 b20 := by
    rw [nimGamegraph_adj_iff]; simp [b20, b21]
  have h2_norm : (nimGamegraph (2 : Ordinal.{0})).normalOutcome = .N := by
    rw [Gamegraph.normalOutcome, Rulegraph.normalOutcome, normalOutcome_eq_N_iff]
    exact ⟨b20, hb20, normalOutcome_eq_P_of_isSink (isSink_zero b20 (by simp [b20]))⟩
  have h2_mis : (nimGamegraph (2 : Ordinal.{0})).misereOutcome = .N := by
    rw [Gamegraph.misereOutcome, Rulegraph.misereOutcome,
      misereOutcome_eq_N_iff_of_not_isSink (fun h ↦ h b20 hb20)]
    refine ⟨b21, hb21, ?_⟩
    rw [misereOutcome_eq_P_iff_of_not_isSink (fun h ↦ h b20 hb21_0)]
    intro c hbc; rw [nimGamegraph_adj_iff] at hbc
    simp only [b21, Equiv.apply_symm_apply, Order.lt_one_iff] at hbc
    exact misereOutcome_eq_N_of_isSink (isSink_zero c hbc)
  have h35 : ((nimGamegraph (3 : Ordinal.{0})).sum (nimGamegraph (5 : Ordinal.{0}))).nimNumber =
      (6 : Ordinal.{0}) := by
    have h := Gamegraph.nimNumber_sum_natCast (G := nimGamegraph (3 : Ordinal.{0}))
      (H := nimGamegraph (5 : Ordinal.{0})) (m := 3) (n := 5) (by simp) (by simp)
    simpa [show (3 ^^^ 5 : ℕ) = 6 by decide] using h
  refine ⟨normalOutcome_eq_P_of_isSink (hwf := (nimGamegraph (0 : Ordinal.{0})).wellFounded_flip)
      h0_sink,
    misereOutcome_eq_N_of_isSink (hwf := (nimGamegraph (0 : Ordinal.{0})).wellFounded_flip)
      h0_sink,
    h1_norm, h1_mis, h2_norm, h2_mis, h35, nimGamegraph_nimNumber Ordinal.omega0⟩

end OnePileNim

end Papers.arxiv_2312_00650
