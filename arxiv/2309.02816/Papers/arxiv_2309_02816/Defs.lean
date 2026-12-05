module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core definitions and problem equivalences for Recoverable Robust Shortest Path

This module formalizes the foundational definitions and Section 1–2 structural results of
Marcel Jackiewicz, Adam Kasperski, and Pawel Zielinski, *"Solving the recoverable robust shortest
path problem in DAGs"* (`arXiv:2309.02816`, `main.tex`):

- `IsMinCost`: exact `WithTop W` minimum characterization (`⊤` for empty feasible sets, `↑w` for
  a least element `w`), avoiding `sInf` totalization artifacts and supporting arbitrary linearly
  ordered additive monoids `W` (including negative real arc costs on DAGs, Section 2, line 176).
- `Multidigraph`: finite multidigraph `(src, tgt : E → V)` reusing `Cslib.Multidigraph.toDigraph`,
  `Cslib.Multidigraph.IsDipath`, and `Relation.Acyclic`.
- Problem formulations: shortest path (`IsMinSPCost`), recoverable shortest path
  (`IsMinRecSPCost`, eq. `\label{rsp}`), recoverable robust shortest path under interval
  uncertainty (`IsMinRobRecSPCost`, eq. `\label{rrsp}`), and constrained shortest path
  (`IsMinCSPCost`).
- Section 1–2 equivalences:
  - `isWorstCaseSecondStage_iff_isSecondStageMin_upper` (Section 2, lines 157–158): minimax
    reduction of the worst-case second-stage cost to the upper-endpoint scenario `cHat + delta`.
  - `isMinRobRecSPCost_iff_isMinRecSPCost` (Section 2, lines 159–166): equivalence of `Rob Rec
    SP` and `Rec SP`.
  - `isMinRobRecSPCost_zero_iff_isMinSPCost` (Section 1, lines 148–150): for `k = 0`, `Rob Rec SP`
    reduces to standard shortest path under costs `C + cHat + delta`.
- Shared DAG path decomposition (`Multidigraph.IsAcyclic.exists_segment_decomp`), factoring the
  common-vertex segment decomposition used by both Theorem 1 (layered DAGs) and Theorem 2
  (general acyclic multidigraphs).
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib.Multidigraph

/-! ### Exact minimum cost in `WithTop W` -/

section IsMinCost

variable {W : Type*} [LinearOrder W]

/-- `d : WithTop W` is the exact minimum of a cost set `S : Set W`: `d` is a lower bound of every
element of `S`, and whenever `d = ↑w` is finite, `w ∈ S` attains the minimum. In particular,
`d = ⊤` if and only if `S = ∅`. -/
def IsMinCost (S : Set W) (d : WithTop W) : Prop :=
  (∀ x ∈ S, d ≤ (x : WithTop W)) ∧ ∀ w : W, d = (w : WithTop W) → w ∈ S

theorem isMinCost_iff {S : Set W} {d : WithTop W} :
    IsMinCost S d ↔
      (∀ x ∈ S, d ≤ (x : WithTop W)) ∧ ∀ w : W, d = (w : WithTop W) → w ∈ S :=
  Iff.rfl

/-- Any two `WithTop W` minima of the same set `S` are equal. -/
theorem IsMinCost.unique {S : Set W} {d₁ d₂ : WithTop W}
    (h₁ : IsMinCost S d₁) (h₂ : IsMinCost S d₂) : d₁ = d₂ := by
  cases d₁ with
  | top =>
    cases d₂ with
    | top => rfl
    | coe w₂ =>
      have hw : w₂ ∈ S := h₂.2 w₂ rfl
      have htop : (⊤ : WithTop W) ≤ (w₂ : WithTop W) := h₁.1 w₂ hw
      exact absurd htop (by simp)
  | coe w₁ =>
    cases d₂ with
    | top =>
      have hw : w₁ ∈ S := h₁.2 w₁ rfl
      have htop : (⊤ : WithTop W) ≤ (w₁ : WithTop W) := h₂.1 w₁ hw
      exact absurd htop (by simp)
    | coe w₂ =>
      have hle₁ : w₁ ≤ w₂ := WithTop.coe_le_coe.mp (h₁.1 w₂ (h₂.2 w₂ rfl))
      have hle₂ : w₂ ≤ w₁ := WithTop.coe_le_coe.mp (h₂.1 w₁ (h₁.2 w₁ rfl))
      exact congrArg WithTop.some (le_antisymm hle₁ hle₂)

/-- Decision characterization: `d ≤ ↑ub` if and only if `S` contains a value `≤ ub`. -/
theorem IsMinCost.le_coe_iff {S : Set W} {d : WithTop W} (h : IsMinCost S d) (ub : W) :
    d ≤ (ub : WithTop W) ↔ ∃ x ∈ S, x ≤ ub := by
  constructor
  · intro hle
    cases d with
    | top => exact absurd hle (by simp)
    | coe w => exact ⟨w, h.2 w rfl, WithTop.coe_le_coe.mp hle⟩
  · rintro ⟨x, hxS, hxle⟩
    exact (h.1 x hxS).trans (WithTop.coe_le_coe.mpr hxle)

/-- `IsMinCost S ⊤` holds if and only if `S = ∅`. -/
theorem IsMinCost.eq_top_iff {S : Set W} {d : WithTop W} (h : IsMinCost S d) :
    d = ⊤ ↔ S = ∅ := by
  constructor
  · intro htop
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have : (⊤ : WithTop W) ≤ (x : WithTop W) := htop ▸ h.1 x hx
    simp at this
  · intro hempty
    cases d with
    | top => rfl
    | coe w =>
      have hw : w ∈ S := h.2 w rfl
      rw [hempty] at hw
      exact False.elim hw

/-- A finite value `↑w` satisfies `IsMinCost S ↑w` if and only if `IsLeast S w`. -/
theorem isMinCost_coe_iff_isLeast {S : Set W} {w : W} :
    IsMinCost S (w : WithTop W) ↔ IsLeast S w := by
  constructor
  · intro h
    refine ⟨h.2 w rfl, fun x hx => WithTop.coe_le_coe.mp (h.1 x hx)⟩
  · intro ⟨hwS, hlb⟩
    refine ⟨fun x hx => WithTop.coe_le_coe.mpr (hlb hx), fun w' hw' => ?_⟩
    exact WithTop.coe_inj.mp hw' ▸ hwS

/-- If two cost sets have the same upper-bound decision predicate, they have the same `IsMinCost`
values. -/
theorem isMinCost_iff_of_forall_le {S₁ S₂ : Set W} {d : WithTop W}
    (h : ∀ ub : W, (∃ x ∈ S₁, x ≤ ub) ↔ ∃ y ∈ S₂, y ≤ ub) :
    IsMinCost S₁ d ↔ IsMinCost S₂ d := by
  have forward : ∀ {A B : Set W}, (∀ ub : W, (∃ x ∈ A, x ≤ ub) ↔ ∃ y ∈ B, y ≤ ub) →
      IsMinCost A d → IsMinCost B d := by
    intro A B hab hA
    have hlb : ∀ y ∈ B, d ≤ (y : WithTop W) := by
      intro y hy
      obtain ⟨x, hxA, hxy⟩ := (hab y).mpr ⟨y, hy, le_rfl⟩
      exact (hA.1 x hxA).trans (WithTop.coe_le_coe.mpr hxy)
    refine ⟨hlb, fun w hw => ?_⟩
    have hwA : w ∈ A := hA.2 w hw
    obtain ⟨y, hyB, hyw⟩ := (hab w).mp ⟨w, hwA, le_rfl⟩
    have hwy : w ≤ y := WithTop.coe_le_coe.mp (hw ▸ hlb y hyB)
    exact (le_antisymm hyw hwy) ▸ hyB
  exact ⟨forward h, forward (fun ub => (h ub).symm)⟩

/-- `⊤` is the minimum cost of the empty set. -/
theorem isMinCost_empty : IsMinCost (∅ : Set W) (⊤ : WithTop W) :=
  ⟨fun _ hx => False.elim hx, fun _ h => absurd h (by simp)⟩

/-- `↑w` is the minimum cost of the singleton `{w}`. -/
theorem isMinCost_singleton (w : W) : IsMinCost ({w} : Set W) (w : WithTop W) :=
  isMinCost_coe_iff_isLeast.mpr isLeast_singleton

/-- Every finite cost set admits an exact minimum in `WithTop W`. -/
theorem exists_isMinCost_of_finite {S : Set W} (hS : S.Finite) :
    ∃ d : WithTop W, IsMinCost S d := by
  by_cases hne : S.Nonempty
  · have hne' : hS.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hS).mpr hne
    refine ⟨(hS.toFinset.min' hne' : WithTop W), isMinCost_coe_iff_isLeast.mpr ⟨?_, ?_⟩⟩
    · exact hS.mem_toFinset.mp (Finset.min'_mem hS.toFinset hne')
    · intro x hx
      exact Finset.min'_le hS.toFinset x (hS.mem_toFinset.mpr hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨⊤, hne ▸ isMinCost_empty⟩

/-- The minimum of a union of two sets is the infimum of their minima. -/
theorem isMinCost_union {S₁ S₂ : Set W} {d₁ d₂ : WithTop W}
    (h₁ : IsMinCost S₁ d₁) (h₂ : IsMinCost S₂ d₂) :
    IsMinCost (S₁ ∪ S₂) (d₁ ⊓ d₂) := by
  refine ⟨fun x hx => ?_, fun w hw => ?_⟩
  · rcases hx with hx₁ | hx₂
    · exact inf_le_left.trans (h₁.1 x hx₁)
    · exact inf_le_right.trans (h₂.1 x hx₂)
  · rcases le_total d₁ d₂ with hle | hle
    · rw [inf_eq_left.mpr hle] at hw
      exact Or.inl (h₁.2 w hw)
    · rw [inf_eq_right.mpr hle] at hw
      exact Or.inr (h₂.2 w hw)

/-- The minimum of a finite indexed union equals the `Finset.inf` of the component minima. -/
theorem isMinCost_biUnion_finset {ι : Type*} (I : Finset ι) {S : ι → Set W}
    {d : ι → WithTop W} (h : ∀ i ∈ I, IsMinCost (S i) (d i)) :
    IsMinCost (⋃ i ∈ I, S i) (I.inf d) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hEq : (⋃ i ∈ (∅ : Finset ι), S i) = ∅ := by ext x; simp
    rw [hEq, Finset.inf_empty]
    exact isMinCost_empty (W := W)
  | @insert a s ha ih =>
    rw [Finset.inf_insert]
    have hEq : (⋃ i ∈ insert a s, S i) = S a ∪ ⋃ i ∈ s, S i := by
      ext x; simp
    rw [hEq]
    exact isMinCost_union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The minimum of a pointwise sum `S₁ + S₂` equals the sum of the minima in `WithTop W`. -/
theorem isMinCost_image2_add [AddCommMonoid W] [IsOrderedAddMonoid W]
    {S₁ S₂ : Set W} {d₁ d₂ : WithTop W}
    (h₁ : IsMinCost S₁ d₁) (h₂ : IsMinCost S₂ d₂) :
    IsMinCost (Set.image2 (· + ·) S₁ S₂) (d₁ + d₂) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [WithTop.coe_add]
    exact add_le_add (h₁.1 x hx) (h₂.1 y hy)
  · intro w hw
    cases d₁ with
    | top =>
      rw [WithTop.top_add] at hw
      exact absurd hw (by simp)
    | coe w₁ =>
      cases d₂ with
      | top =>
        rw [WithTop.add_top] at hw
        exact absurd hw (by simp)
      | coe w₂ =>
        rw [← WithTop.coe_add] at hw
        have heq : w₁ + w₂ = w := WithTop.coe_inj.mp hw
        exact ⟨w₁, h₁.2 w₁ rfl, w₂, h₂.2 w₂ rfl, heq⟩

end IsMinCost

/-! ### Multidigraph carrier and path functionals -/

/-- A directed multigraph `G = (V, E)` given by arc endpoint maps `src, tgt : E → V`, permitting
parallel arcs. Reuses `Cslib.Multidigraph.toDigraph` and `Cslib.Multidigraph.IsDipath`. -/
@[ext]
structure Multidigraph (V E : Type*) where
  /-- The tail (starting vertex) of each arc. -/
  src : E → V
  /-- The head (ending vertex) of each arc. -/
  tgt : E → V

namespace Multidigraph

variable {V E : Type*}

/-- The underlying simple directed graph `Digraph V` obtained by forgetting arc multiplicities. -/
def toDigraph (G : Multidigraph V E) : Digraph V :=
  Cslib.Multidigraph.toDigraph G.src G.tgt

theorem toDigraph_adj (G : Multidigraph V E) {u v : V} :
    G.toDigraph.Adj u v ↔ ∃ e, G.src e = u ∧ G.tgt e = v :=
  Cslib.Multidigraph.toDigraph_adj

/-- `q : List E` is a simple directed `s`–`t` path in `G` (`Φ`), delegating directly to
`Cslib.Multidigraph.IsDipath`. -/
@[expose] def IsDipath (G : Multidigraph V E) (s t : V) (q : List E) : Prop :=
  Cslib.Multidigraph.IsDipath G.src G.tgt s t q

instance instDecidableIsDipath [DecidableEq V] (G : Multidigraph V E) (s t : V) (q : List E) :
    Decidable (G.IsDipath s t q) :=
  Cslib.Multidigraph.instDecidableIsDipath G.src G.tgt s t q

/-- `s` is a source of `G` if no arc enters `s`. -/
def IsSource (G : Multidigraph V E) (s : V) : Prop :=
  ∀ e, G.tgt e ≠ s

theorem isSource_iff (G : Multidigraph V E) (s : V) :
    G.IsSource s ↔ ∀ e, G.tgt e ≠ s :=
  Iff.rfl

/-- `t` is a sink of `G` if no arc leaves `t`. -/
def IsSink (G : Multidigraph V E) (t : V) : Prop :=
  ∀ e, G.src e ≠ t

theorem isSink_iff (G : Multidigraph V E) (t : V) :
    G.IsSink t ↔ ∀ e, G.src e ≠ t :=
  Iff.rfl

/-- `G` is acyclic (a DAG) when the adjacency relation of `G.toDigraph` is acyclic. -/
def IsAcyclic (G : Multidigraph V E) : Prop :=
  Relation.Acyclic G.toDigraph.Adj

theorem isAcyclic_iff (G : Multidigraph V E) :
    G.IsAcyclic ↔ Relation.Acyclic G.toDigraph.Adj :=
  Iff.rfl

theorem IsAcyclic.irrefl {G : Multidigraph V E} (h : G.IsAcyclic) (v : V) :
    ¬ Relation.TransGen G.toDigraph.Adj v v :=
  let _ : Std.Irrefl (Relation.TransGen G.toDigraph.Adj) := h
  Std.Irrefl.irrefl v

/-- The total cost `∑_{e ∈ q} c_e` of a path `q : List E`. -/
def pathCost {W : Type*} [AddCommMonoid W] (c : E → W) (q : List E) : W :=
  (q.map c).sum

@[simp]
theorem pathCost_nil {W : Type*} [AddCommMonoid W] (c : E → W) :
    pathCost c ([] : List E) = 0 := by
  simp [pathCost]

@[simp]
theorem pathCost_cons {W : Type*} [AddCommMonoid W] (c : E → W) (e : E) (q : List E) :
    pathCost c (e :: q) = c e + pathCost c q := by
  simp [pathCost]

@[simp]
theorem pathCost_append {W : Type*} [AddCommMonoid W] (c : E → W) (p q : List E) :
    pathCost c (p ++ q) = pathCost c p + pathCost c q := by
  simp [pathCost]

/-- On any duplicate-free arc list (in particular any `IsDipath`), `pathCost c q` equals the
finset sum `∑ e ∈ q.toFinset, c e`. -/
theorem pathCost_eq_finset_sum {W : Type*} [AddCommMonoid W] [DecidableEq E]
    (c : E → W) {q : List E} (hq : q.Nodup) :
    pathCost c q = ∑ e ∈ q.toFinset, c e := by
  induction q with
  | nil => simp [pathCost]
  | cons e rest ih =>
    rw [List.nodup_cons] at hq
    rw [pathCost_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hq.1), ih hq.2]

/-- Monotonicity of `pathCost` under pointwise inequality of arc costs. -/
theorem pathCost_le_pathCost {W : Type*} [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] {c₁ c₂ : E → W} (h : ∀ e, c₁ e ≤ c₂ e) (q : List E) :
    pathCost c₁ q ≤ pathCost c₂ q := by
  induction q with
  | nil => simp
  | cons e rest ih => exact add_le_add (h e) ih

/-- The total transition time `∑_{e ∈ q} t_e` of a path `q : List E`. -/
def pathTime (t : E → ℕ) (q : List E) : ℕ :=
  (q.map t).sum

@[simp]
theorem pathTime_nil (t : E → ℕ) : pathTime t ([] : List E) = 0 := by
  simp [pathTime]

@[simp]
theorem pathTime_cons (t : E → ℕ) (e : E) (q : List E) :
    pathTime t (e :: q) = t e + pathTime t q := by
  simp [pathTime]

@[simp]
theorem pathTime_append (t : E → ℕ) (p q : List E) :
    pathTime t (p ++ q) = pathTime t p + pathTime t q := by
  simp [pathTime]

@[simp]
theorem pathTime_const_one (q : List E) : pathTime (fun _ => 1) q = q.length := by
  induction q with
  | nil => simp
  | cons e rest ih => simp [ih, Nat.add_comm]

/-- The arc inclusion difference `|Y \ X|` between first-stage path `X` and recovery path `Y`. -/
def recoveryDiff [DecidableEq E] (X Y : List E) : ℕ :=
  (Y.toFinset \ X.toFinset).card

@[simp]
theorem recoveryDiff_self [DecidableEq E] (X : List E) : recoveryDiff X X = 0 := by
  simp [recoveryDiff]

theorem recoveryDiff_le_length [DecidableEq E] (X Y : List E) :
    recoveryDiff X Y ≤ Y.length :=
  (Finset.card_le_card Finset.sdiff_subset).trans (List.toFinset_card_le Y)

theorem recoveryDiff_eq_zero_iff_subset [DecidableEq E] (X Y : List E) :
    recoveryDiff X Y = 0 ↔ ∀ e ∈ Y, e ∈ X := by
  simp [recoveryDiff, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff]

theorem recoveryDiff_eq_card_filter [DecidableEq E] (X : List E) {Y : List E} (hY : Y.Nodup) :
    recoveryDiff X Y = (Y.filter fun e => decide (e ∉ X)).length := by
  unfold recoveryDiff
  have hEq : Y.toFinset \ X.toFinset = (Y.filter fun e => decide (e ∉ X)).toFinset := by
    ext e
    simp
  rw [hEq, List.toFinset_card_of_nodup (hY.filter _)]

/-- Mapping both arc lists by an injective function preserves `recoveryDiff`. -/
theorem recoveryDiff_map_injective {E₁ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂]
    {f : E₁ → E₂} (hf : Function.Injective f) (X Y : List E₁) :
    recoveryDiff (X.map f) (Y.map f) = recoveryDiff X Y := by
  unfold recoveryDiff
  have hEq : (Y.map f).toFinset \ (X.map f).toFinset = (Y.toFinset \ X.toFinset).image f := by
    ext e
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      exact ⟨a, ⟨ha, fun hax => hnot ⟨a, hax, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hax (hf hba ▸ hb)⟩
  rw [hEq, Finset.card_image_of_injective _ hf]

/-- When `Y` is duplicate-free and disjoint from `X`, `recoveryDiff X Y = Y.length`. -/
theorem recoveryDiff_eq_length_of_disjoint [DecidableEq E] {X Y : List E}
    (hY : Y.Nodup) (hdisj : ∀ e ∈ Y, e ∉ X) :
    recoveryDiff X Y = Y.length := by
  rw [recoveryDiff_eq_card_filter X hY]
  have hfilt : Y.filter (fun e => decide (e ∉ X)) = Y :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hdisj e he)
  rw [hfilt]

/-- `recoveryDiff` splits additively across a disjoint append in its second argument. -/
theorem recoveryDiff_append_right_of_disjoint [DecidableEq E] {X Y₁ Y₂ : List E}
    (hdisj : ∀ e ∈ Y₁, e ∉ Y₂) :
    recoveryDiff X (Y₁ ++ Y₂) = recoveryDiff X Y₁ + recoveryDiff X Y₂ := by
  unfold recoveryDiff
  have hEq : (Y₁ ++ Y₂).toFinset \ X.toFinset =
      (Y₁.toFinset \ X.toFinset) ∪ (Y₂.toFinset \ X.toFinset) := by
    ext e
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, Finset.mem_union]
    tauto
  rw [hEq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [Finset.mem_sdiff, List.mem_toFinset] at he₁ he₂
  exact hdisj e he₁.1 he₂.1

/-- Appending arcs disjoint from `Y` to `X` does not change `recoveryDiff X Y`. -/
theorem recoveryDiff_append_left_disjoint [DecidableEq E] {X₁ X₂ Y : List E}
    (hdisj : ∀ e ∈ Y, e ∉ X₂) :
    recoveryDiff (X₁ ++ X₂) Y = recoveryDiff X₁ Y := by
  unfold recoveryDiff
  congr 1
  ext e
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or]
  exact ⟨fun ⟨hy, hx1, _⟩ => ⟨hy, hx1⟩, fun ⟨hy, hx1⟩ => ⟨hy, hx1, hdisj e hy⟩⟩

/-- Prepending arcs disjoint from `Y` to `X` does not change `recoveryDiff X Y`. -/
theorem recoveryDiff_prepend_left_disjoint [DecidableEq E] {X₁ X₂ Y : List E}
    (hdisj : ∀ e ∈ Y, e ∉ X₁) :
    recoveryDiff (X₁ ++ X₂) Y = recoveryDiff X₂ Y := by
  unfold recoveryDiff
  congr 1
  ext e
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or]
  exact ⟨fun ⟨hy, _, hx2⟩ => ⟨hy, hx2⟩, fun ⟨hy, hx2⟩ => ⟨hy, hdisj e hy, hx2⟩⟩

/-- Subadditivity of `recoveryDiff` under path concatenation. -/
theorem recoveryDiff_append_le [DecidableEq E] (X₁ X₂ Y₁ Y₂ : List E) :
    recoveryDiff (X₁ ++ X₂) (Y₁ ++ Y₂) ≤ recoveryDiff X₁ Y₁ + recoveryDiff X₂ Y₂ := by
  unfold recoveryDiff
  have hsub : (Y₁ ++ Y₂).toFinset \ (X₁ ++ X₂).toFinset ⊆
      (Y₁.toFinset \ X₁.toFinset) ∪ (Y₂.toFinset \ X₂.toFinset) := by
    intro e he
    simp only [Finset.mem_sdiff, List.toFinset_append, Finset.mem_union, not_or] at he ⊢
    rcases he with ⟨h1 | h2, hnx1, hnx2⟩
    · exact Or.inl ⟨h1, hnx1⟩
    · exact Or.inr ⟨h2, hnx2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Every simple `s`–`t` path has duplicate-free arc list. -/
theorem IsDipath.nodup {G : Multidigraph V E} {s t : V} {q : List E}
    (hq : G.IsDipath s t q) : q.Nodup :=
  Cslib.Multidigraph.IsDipath.nodup hq

/-- Every simple `s`–`t` path witnesses reachability in `G.toDigraph`. -/
theorem IsDipath.reflTransGen {G : Multidigraph V E} {s t : V} {q : List E}
    (hq : G.IsDipath s t q) : Relation.ReflTransGen G.toDigraph.Adj s t :=
  Cslib.Multidigraph.IsDipath.reflTransGen_toDigraph hq

/-- The empty list is a simple `s`–`t` path if and only if `s = t`. -/
theorem isDipath_nil_iff (G : Multidigraph V E) {s t : V} :
    G.IsDipath s t [] ↔ s = t := by
  constructor
  · intro h; exact h.2.2.2.1 rfl
  · rintro rfl
    exact ⟨.nil, List.nodup_singleton _, by simp, fun _ => rfl, by simp⟩

/-- A single arc `[e]` is a simple `s`–`t` path iff `G.src e = s`, `G.tgt e = t`, and `s ≠ t`. -/
theorem isDipath_singleton_iff (G : Multidigraph V E) {s t : V} {e : E} :
    G.IsDipath s t [e] ↔ G.src e = s ∧ G.tgt e = t ∧ s ≠ t := by
  constructor
  · intro h
    have hs : G.src e = s := h.2.2.1 e rfl
    have ht : G.tgt e = t := h.2.2.2.2 e rfl
    have hnd : (s :: [G.tgt e]).Nodup := h.2.1
    rw [ht, List.nodup_cons] at hnd
    exact ⟨hs, ht, by simpa using hnd.1⟩
  · rintro ⟨hs, ht, hne⟩
    refine ⟨List.isChain_singleton e, ?_, fun x hx => ?_, by simp, fun x hx => ?_⟩
    · rw [List.map_singleton, ht, List.nodup_cons]
      exact ⟨by simpa using hne, List.nodup_singleton _⟩
    · exact Option.some.inj hx ▸ hs
    · exact Option.some.inj hx ▸ ht

/-- Removing the first arc `e` from a simple `s`–`t` path `e :: qs` yields a simple
`G.tgt e`–`t` path `qs`. -/
theorem IsDipath.tail {G : Multidigraph V E} {s t : V} {e : E} {qs : List E}
    (hq : G.IsDipath s t (e :: qs)) : G.IsDipath (G.tgt e) t qs := by
  rcases qs with _ | ⟨e', rest⟩
  · exact ⟨.nil, (List.nodup_cons.mp hq.2.1).2, by simp, fun _ => hq.2.2.2.2 e rfl, by simp⟩
  · exact ⟨(List.isChain_cons_cons.mp hq.1).2, (List.nodup_cons.mp hq.2.1).2,
      fun _ hx => Option.some.inj hx ▸ (List.isChain_cons_cons.mp hq.1).1.symm,
      by simp, fun x hx => hq.2.2.2.2 x (by simpa using hx)⟩

/-- Every arc in a simple `s`–`t` path `q` has its source among `s :: q.map G.tgt`. -/
theorem IsDipath.src_mem_vertices {G : Multidigraph V E} {s t : V} :
    ∀ {q : List E}, G.IsDipath s t q → ∀ e ∈ q, G.src e ∈ s :: q.map G.tgt
  | [], _, _, he => by simp at he
  | e₀ :: qs, hq, e, he => by
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [hq.2.2.1 e rfl]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (hq.tail.src_mem_vertices e hmem)

/-- In a simple `s`–`t` path `e₀ :: qs`, no arc in `qs` has source `s`. -/
theorem IsDipath.src_ne_start_of_mem_tail {G : Multidigraph V E} {s t : V} {e₀ : E} {qs : List E}
    (hq : G.IsDipath s t (e₀ :: qs)) {e : E} (he : e ∈ qs) : G.src e ≠ s := by
  have hmem := hq.tail.src_mem_vertices e he
  have hns : s ∉ (G.tgt e₀ :: qs.map G.tgt) := (List.nodup_cons.mp hq.2.1).1
  intro hEq
  exact hns (hEq ▸ hmem)

/-- Every simple `s`–`t` path whose arcs are contained in another simple `s`–`t` path must be
equal to it. -/
theorem eq_of_isDipath_of_subset {G : Multidigraph V E} {s t : V} :
    ∀ {X Y : List E}, G.IsDipath s t X → G.IsDipath s t Y → (∀ e ∈ Y, e ∈ X) → Y = X
  | [], [], _, _, _ => rfl
  | [], e :: _, _, _, hsub => by
    have := hsub e List.mem_cons_self
    simp at this
  | e :: xs, [], hX, hY, _ => by
    have hst : s = t := hY.2.2.2.1 rfl
    have htmem : t ∈ (e :: xs).map G.tgt := by
      have hlast := Cslib.Multidigraph.IsDipath.getLast?_vertices hX
      rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons] at hlast
      exact List.mem_of_getLast? hlast
    have hns : s ∉ (e :: xs).map G.tgt := (List.nodup_cons.mp hX.2.1).1
    exact absurd (hst ▸ htmem) hns
  | eX :: xs, eY :: ys, hX, hY, hsub => by
    have heY_mem : eY ∈ eX :: xs := hsub eY List.mem_cons_self
    have heY_eq : eY = eX := by
      rcases List.mem_cons.mp heY_mem with rfl | htail
      · rfl
      · exact absurd (hY.2.2.1 eY rfl) (hX.src_ne_start_of_mem_tail htail)
    subst heY_eq
    have hsub' : ∀ e ∈ ys, e ∈ xs := by
      intro e he
      rcases List.mem_cons.mp (hsub e (List.mem_cons_of_mem eY he)) with rfl | htail
      · exact absurd he (List.nodup_cons.mp hY.nodup).1
      · exact htail
    exact congrArg (eY :: ·) (eq_of_isDipath_of_subset hX.tail hY.tail hsub')

/-- For simple `s`–`t` paths `X` and `Y`, `|Y \ X| = 0` holds if and only if `Y = X`. -/
theorem recoveryDiff_eq_zero_iff {G : Multidigraph V E} [DecidableEq E] {s t : V} {X Y : List E}
    (hX : G.IsDipath s t X) (hY : G.IsDipath s t Y) :
    recoveryDiff X Y = 0 ↔ Y = X := by
  rw [recoveryDiff_eq_zero_iff_subset]
  exact ⟨eq_of_isDipath_of_subset hX hY, fun h e he => h ▸ he⟩

/-- In a finite multidigraph, every simple `s`–`t` path has length strictly less than `|V|`. -/
theorem IsDipath.length_lt_card [Fintype V] {G : Multidigraph V E} {s t : V} {q : List E}
    (hq : G.IsDipath s t q) : q.length < Fintype.card V := by
  have hcard : (s :: q.map G.tgt).length ≤ Fintype.card V := hq.2.1.length_le_card
  simp only [List.length_cons, List.length_map] at hcard
  omega

/-- The set of all simple `s`–`t` paths in a finite multidigraph is finite. -/
theorem finite_isDipath [Finite V] [Finite E] (G : Multidigraph V E) (s t : V) :
    { q : List E | G.IsDipath s t q }.Finite := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  let f : { q : List E // G.IsDipath s t q } → (Fin (Fintype.card V) → Option E) :=
    fun q i => q.1[i.1]?
  have hf : Function.Injective f := by
    intro q₁ q₂ hEq
    apply Subtype.ext
    apply List.ext_getElem?
    intro n
    by_cases hn : n < Fintype.card V
    · exact congrFun hEq ⟨n, hn⟩
    · have h1 : q₁.1.length ≤ n := le_trans (le_of_lt q₁.2.length_lt_card) (Nat.le_of_not_lt hn)
      have h2 : q₂.1.length ≤ n := le_trans (le_of_lt q₂.2.length_lt_card) (Nat.le_of_not_lt hn)
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-! ### Recoverable, Recoverable Robust, and Constrained Shortest Path definitions -/

/-- The arc-inclusion recovery neighborhood `Φ(X, k) = {Y ∈ Φ : |Y \ X| ≤ k}`
(`main.tex`, line 146). -/
def InNeighborhood [DecidableEq E] (G : Multidigraph V E) (s t : V) (X : List E)
    (k : ℕ) (Y : List E) : Prop :=
  G.IsDipath s t Y ∧ recoveryDiff X Y ≤ k

theorem inNeighborhood_iff [DecidableEq E] (G : Multidigraph V E) (s t : V) (X : List E)
    (k : ℕ) (Y : List E) :
    G.InNeighborhood s t X k Y ↔ G.IsDipath s t Y ∧ recoveryDiff X Y ≤ k :=
  Iff.rfl

theorem inNeighborhood_self [DecidableEq E] {G : Multidigraph V E} {s t : V} {X : List E}
    (hX : G.IsDipath s t X) (k : ℕ) : G.InNeighborhood s t X k X :=
  ⟨hX, by simp⟩

theorem inNeighborhood_zero_iff [DecidableEq E] {G : Multidigraph V E} {s t : V} {X Y : List E}
    (hX : G.IsDipath s t X) : G.InNeighborhood s t X 0 Y ↔ Y = X := by
  constructor
  · rintro ⟨hY, hle⟩
    exact (recoveryDiff_eq_zero_iff hX hY).mp (Nat.le_zero.mp hle)
  · rintro rfl
    exact inNeighborhood_self hX 0

/-- The set of costs of all simple `s`–`t` paths under arc costs `c`. -/
def spCostSet {W : Type*} [AddCommMonoid W] (G : Multidigraph V E) (c : E → W) (s t : V) :
    Set W :=
  { w | ∃ p, G.IsDipath s t p ∧ pathCost c p = w }

/-- Exact optimal cost of the shortest path problem (`SP`) from `s` to `t`. -/
def IsMinSPCost {W : Type*} [LinearOrder W] [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (s t : V) (d : WithTop W) : Prop :=
  IsMinCost (G.spCostSet c s t) d

theorem isMinSPCost_iff {W : Type*} [LinearOrder W] [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (s t : V) (d : WithTop W) :
    G.IsMinSPCost c s t d ↔
      (∀ p, G.IsDipath s t p → d ≤ ((pathCost c p : W) : WithTop W)) ∧
      ∀ w : W, d = (w : WithTop W) → ∃ p, G.IsDipath s t p ∧ pathCost c p = w := by
  constructor
  · intro ⟨hlb, hatt⟩
    exact ⟨fun p hp => hlb (pathCost c p) ⟨p, hp, rfl⟩, hatt⟩
  · intro ⟨hlb, hatt⟩
    exact ⟨by rintro _ ⟨p, hp, rfl⟩; exact hlb p hp, hatt⟩

/-- The set of combined costs `∑_{e ∈ X} C_e + ∑_{e ∈ Y} cBar_e` over feasible recoverable pairs
`X ∈ Φ, Y ∈ Φ(X, k)` (`Rec SP`, eq. `\label{rsp}`). -/
def recSPCostSet {W : Type*} [AddCommMonoid W] [DecidableEq E]
    (G : Multidigraph V E) (C cBar : E → W) (s t : V) (k : ℕ) : Set W :=
  { w | ∃ X Y, G.IsDipath s t X ∧ G.InNeighborhood s t X k Y ∧
    pathCost C X + pathCost cBar Y = w }

theorem mem_recSPCostSet_iff {W : Type*} [AddCommMonoid W] [DecidableEq E]
    (G : Multidigraph V E) (C cBar : E → W) (s t : V) (k : ℕ) (w : W) :
    w ∈ G.recSPCostSet C cBar s t k ↔
      ∃ X Y, G.IsDipath s t X ∧ G.InNeighborhood s t X k Y ∧
        pathCost C X + pathCost cBar Y = w :=
  Iff.rfl

/-- Exact optimal value of the recoverable shortest path problem (`Rec SP`, eq. `\label{rsp}`). -/
def IsMinRecSPCost {W : Type*} [LinearOrder W] [AddCommMonoid W] [DecidableEq E]
    (G : Multidigraph V E) (C cBar : E → W) (s t : V) (k : ℕ) (d : WithTop W) : Prop :=
  IsMinCost (G.recSPCostSet C cBar s t k) d

theorem isMinRecSPCost_iff_isMinCost {W : Type*} [LinearOrder W] [AddCommMonoid W] [DecidableEq E]
    (G : Multidigraph V E) (C cBar : E → W) (s t : V) (k : ℕ) (d : WithTop W) :
    G.IsMinRecSPCost C cBar s t k d ↔ IsMinCost (G.recSPCostSet C cBar s t k) d :=
  Iff.rfl

theorem isMinRecSPCost_iff {W : Type*} [LinearOrder W] [AddCommMonoid W] [DecidableEq E]
    (G : Multidigraph V E) (C cBar : E → W) (s t : V) (k : ℕ) (d : WithTop W) :
    G.IsMinRecSPCost C cBar s t k d ↔
      (∀ X Y, G.IsDipath s t X → G.InNeighborhood s t X k Y →
        d ≤ (pathCost C X + pathCost cBar Y : WithTop W)) ∧
      ∀ w : W, d = (w : WithTop W) →
        ∃ X Y, G.IsDipath s t X ∧ G.InNeighborhood s t X k Y ∧
          pathCost C X + pathCost cBar Y = w := by
  constructor
  · intro ⟨hlb, hatt⟩
    exact ⟨fun X Y hX hY => hlb _ ⟨X, Y, hX, hY, rfl⟩, hatt⟩
  · intro ⟨hlb, hatt⟩
    exact ⟨by rintro _ ⟨X, Y, hX, hY, rfl⟩; exact hlb X Y hX hY, hatt⟩

/-- Feasibility of a simple `s`–`v` path `q` for the Constrained Shortest Path problem (`CSP`)
with arc transition times `t` and time limit `T`. -/
def IsCSPFeasible (G : Multidigraph V E) (t : E → ℕ) (s v : V) (T : ℕ) (q : List E) : Prop :=
  G.IsDipath s v q ∧ pathTime t q ≤ T

theorem isCSPFeasible_iff (G : Multidigraph V E) (t : E → ℕ) (s v : V) (T : ℕ) (q : List E) :
    G.IsCSPFeasible t s v T q ↔ G.IsDipath s v q ∧ pathTime t q ≤ T :=
  Iff.rfl

/-- The set of costs of all CSP-feasible `s`–`v` paths with time limit `T`. -/
def cspCostSet {W : Type*} [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s v : V) (T : ℕ) : Set W :=
  { w | ∃ q, G.IsCSPFeasible t s v T q ∧ pathCost c q = w }

theorem mem_cspCostSet_iff {W : Type*} [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s v : V) (T : ℕ) (w : W) :
    w ∈ G.cspCostSet c t s v T ↔ ∃ q, G.IsCSPFeasible t s v T q ∧ pathCost c q = w :=
  Iff.rfl

/-- Exact optimal cost of the Constrained Shortest Path problem (`CSP`) from `s` to `v` with
time limit `T`. -/
def IsMinCSPCost {W : Type*} [LinearOrder W] [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s v : V) (T : ℕ) (d : WithTop W) : Prop :=
  IsMinCost (G.cspCostSet c t s v T) d

theorem isMinCSPCost_iff_isMinCost {W : Type*} [LinearOrder W] [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s v : V) (T : ℕ) (d : WithTop W) :
    G.IsMinCSPCost c t s v T d ↔ IsMinCost (G.cspCostSet c t s v T) d :=
  Iff.rfl

theorem isMinCSPCost_iff {W : Type*} [LinearOrder W] [AddCommMonoid W]
    (G : Multidigraph V E) (c : E → W) (t : E → ℕ) (s v : V) (T : ℕ) (d : WithTop W) :
    G.IsMinCSPCost c t s v T d ↔
      (∀ q, G.IsCSPFeasible t s v T q → d ≤ ((pathCost c q : W) : WithTop W)) ∧
      ∀ w : W, d = (w : WithTop W) → ∃ q, G.IsCSPFeasible t s v T q ∧ pathCost c q = w := by
  constructor
  · intro ⟨hlb, hatt⟩
    exact ⟨fun q hq => hlb (pathCost c q) ⟨q, hq, rfl⟩, hatt⟩
  · intro ⟨hlb, hatt⟩
    exact ⟨by rintro _ ⟨q, hq, rfl⟩; exact hlb q hq, hatt⟩

/-! ### Interval uncertainty and equivalence of `Rob Rec SP` and `Rec SP` (Sections 1–2) -/

/-- The interval uncertainty scenario set
`U = { S : E → ℝ | ∀ e, S e ∈ [cHat e, cHat e + delta e] }` (`main.tex`, line 127). -/
def IntervalScenarioSet (cHat delta : E → ℝ) : Set (E → ℝ) :=
  { S | ∀ e, S e ∈ Set.Icc (cHat e) (cHat e + delta e) }

theorem mem_intervalScenarioSet_iff {cHat delta S : E → ℝ} :
    S ∈ IntervalScenarioSet cHat delta ↔ ∀ e, cHat e ≤ S e ∧ S e ≤ cHat e + delta e := by
  rfl

/-- The upper-endpoint (worst-case) scenario `cBar_e = cHat_e + delta_e`. -/
def upperScenario (cHat delta : E → ℝ) : E → ℝ :=
  fun e => cHat e + delta e

theorem upperScenario_eval (cHat delta : E → ℝ) (e : E) :
    upperScenario cHat delta e = cHat e + delta e := by
  rfl

theorem upperScenario_mem_intervalScenarioSet {cHat delta : E → ℝ}
    (hdelta : ∀ e, 0 ≤ delta e) :
    upperScenario cHat delta ∈ IntervalScenarioSet cHat delta :=
  fun e => ⟨by simp only [upperScenario]; linarith [hdelta e], le_rfl⟩

/-- `m` is the minimum second-stage recovery cost `min_{Y ∈ Φ(X, k)} ∑_{e ∈ Y} S_e` under
scenario `S`. -/
def IsSecondStageMin [DecidableEq E] (G : Multidigraph V E) (S : E → ℝ) (s t : V)
    (X : List E) (k : ℕ) (m : ℝ) : Prop :=
  IsLeast { w | ∃ Y, G.InNeighborhood s t X k Y ∧ pathCost S Y = w } m

theorem isSecondStageMin_iff [DecidableEq E] (G : Multidigraph V E) (S : E → ℝ) (s t : V)
    (X : List E) (k : ℕ) (m : ℝ) :
    G.IsSecondStageMin S s t X k m ↔
      IsLeast { w | ∃ Y, G.InNeighborhood s t X k Y ∧ pathCost S Y = w } m := by
  rfl

/-- `w` is the worst-case second-stage cost `max_{S ∈ U} min_{Y ∈ Φ(X, k)} ∑_{e ∈ Y} S_e`
(`main.tex`, eq. `\label{rrsp}`). -/
def IsWorstCaseSecondStage [DecidableEq E] (G : Multidigraph V E) (cHat delta : E → ℝ) (s t : V)
    (X : List E) (k : ℕ) (w : ℝ) : Prop :=
  IsGreatest { m | ∃ S ∈ IntervalScenarioSet cHat delta, G.IsSecondStageMin S s t X k m } w

theorem isWorstCaseSecondStage_iff [DecidableEq E] (G : Multidigraph V E) (cHat delta : E → ℝ)
    (s t : V) (X : List E) (k : ℕ) (w : ℝ) :
    G.IsWorstCaseSecondStage cHat delta s t X k w ↔
      IsGreatest
        { m | ∃ S ∈ IntervalScenarioSet cHat delta, G.IsSecondStageMin S s t X k m } w := by
  rfl

/-- The set of first-stage plus worst-case second-stage costs for `Rob Rec SP`
(`main.tex`, eq. `\label{rrsp}`). -/
def robRecSPCostSet [DecidableEq E] (G : Multidigraph V E) (C cHat delta : E → ℝ) (s t : V)
    (k : ℕ) : Set ℝ :=
  { z | ∃ X w, G.IsDipath s t X ∧ G.IsWorstCaseSecondStage cHat delta s t X k w ∧
    pathCost C X + w = z }

/-- Exact optimal value of `Rob Rec SP` under interval uncertainty
(`main.tex`, eq. `\label{rrsp}`). -/
def IsMinRobRecSPCost [DecidableEq E] (G : Multidigraph V E) (C cHat delta : E → ℝ) (s t : V)
    (k : ℕ) (d : WithTop ℝ) : Prop :=
  IsMinCost (G.robRecSPCostSet C cHat delta s t k) d

theorem isMinRobRecSPCost_iff_isMinCost [DecidableEq E] (G : Multidigraph V E)
    (C cHat delta : E → ℝ) (s t : V) (k : ℕ) (d : WithTop ℝ) :
    G.IsMinRobRecSPCost C cHat delta s t k d ↔
      IsMinCost (G.robRecSPCostSet C cHat delta s t k) d := by
  rfl

/-- For any simple `s`–`t` path `X` in a finite multidigraph and any scenario `S`, the second-stage
minimum cost over `Φ(X, k)` exists and is attained. -/
theorem exists_isSecondStageMin [Finite V] [Finite E] [DecidableEq E]
    (G : Multidigraph V E) (S : E → ℝ) {s t : V} {X : List E}
    (hX : G.IsDipath s t X) (k : ℕ) :
    ∃ m : ℝ, G.IsSecondStageMin S s t X k m := by
  have hfin : { w | ∃ Y, G.InNeighborhood s t X k Y ∧ pathCost S Y = w }.Finite := by
    have hsub : { Y | G.InNeighborhood s t X k Y } ⊆ { Y | G.IsDipath s t Y } :=
      fun _ hY => hY.1
    exact ((G.finite_isDipath s t).subset hsub).image (pathCost S)
  have hne : { w | ∃ Y, G.InNeighborhood s t X k Y ∧ pathCost S Y = w }.Nonempty :=
    ⟨pathCost S X, X, inNeighborhood_self hX k, rfl⟩
  have hne' : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  refine ⟨hfin.toFinset.min' hne', hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hne'), ?_⟩
  intro x hx
  exact Finset.min'_le hfin.toFinset x (hfin.mem_toFinset.mpr hx)

/-- **Section 2 Minimax Simplification** (`main.tex`, lines 157–158): under interval uncertainty
with `delta ≥ 0`, the worst-case second-stage cost `max_{S ∈ U} min_{Y ∈ Φ(X, k)} ∑_{e ∈ Y} c_e^S`
is attained at the upper-endpoint scenario `cHat + delta`. -/
theorem isWorstCaseSecondStage_iff_isSecondStageMin_upper [Finite V] [Finite E] [DecidableEq E]
    (G : Multidigraph V E) {cHat delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e)
    {s t : V} {X : List E} (hX : G.IsDipath s t X) (k : ℕ) (w : ℝ) :
    G.IsWorstCaseSecondStage cHat delta s t X k w ↔
      G.IsSecondStageMin (upperScenario cHat delta) s t X k w := by
  have hU : upperScenario cHat delta ∈ IntervalScenarioSet cHat delta :=
    upperScenario_mem_intervalScenarioSet hdelta
  constructor
  · intro hw
    obtain ⟨m₀, hm₀⟩ := G.exists_isSecondStageMin (upperScenario cHat delta) hX k
    have hle₁ : m₀ ≤ w := hw.2 ⟨upperScenario cHat delta, hU, hm₀⟩
    obtain ⟨S, hSU, hSm⟩ := hw.1
    obtain ⟨Y₀, hY₀, rfl⟩ := hm₀.1
    have hle₂ : w ≤ pathCost (upperScenario cHat delta) Y₀ :=
      (hSm.2 ⟨Y₀, hY₀, rfl⟩).trans (pathCost_le_pathCost (fun e => (hSU e).2) Y₀)
    have heq : w = pathCost (upperScenario cHat delta) Y₀ := le_antisymm hle₂ hle₁
    exact heq ▸ hm₀
  · intro hw
    refine ⟨⟨upperScenario cHat delta, hU, hw⟩, ?_⟩
    rintro m ⟨S, hSU, hSm⟩
    obtain ⟨Y₀, hY₀, rfl⟩ := hw.1
    exact (hSm.2 ⟨Y₀, hY₀, rfl⟩).trans (pathCost_le_pathCost (fun e => (hSU e).2) Y₀)

/-- **Equivalence of `Rob Rec SP` and `Rec SP`** (`main.tex`, lines 159–166, eqs. `\label{rrsp}`
and `\label{rsp}`): for every upper bound `ub : ℝ`, `Rob Rec SP` admits a solution of cost `≤ ub`
if and only if `Rec SP` with second-stage costs `cBar = cHat + delta` admits a solution of cost
`≤ ub`. -/
theorem robRecSP_le_iff_recSP_le [Finite V] [Finite E] [DecidableEq E]
    (G : Multidigraph V E) (C : E → ℝ) {cHat delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e)
    (s t : V) (k : ℕ) (ub : ℝ) :
    (∃ z ∈ G.robRecSPCostSet C cHat delta s t k, z ≤ ub) ↔
      ∃ z ∈ G.recSPCostSet C (upperScenario cHat delta) s t k, z ≤ ub := by
  constructor
  · rintro ⟨z, ⟨X, w, hX, hw, rfl⟩, hle⟩
    rw [G.isWorstCaseSecondStage_iff_isSecondStageMin_upper hdelta hX k] at hw
    obtain ⟨Y, hY, rfl⟩ := hw.1
    exact ⟨pathCost C X + pathCost (upperScenario cHat delta) Y, ⟨X, Y, hX, hY, rfl⟩, hle⟩
  · rintro ⟨z, ⟨X, Y, hX, hY, rfl⟩, hle⟩
    obtain ⟨w, hw⟩ := G.exists_isSecondStageMin (upperScenario cHat delta) hX k
    have hwy : w ≤ pathCost (upperScenario cHat delta) Y := hw.2 ⟨Y, hY, rfl⟩
    have hwc : G.IsWorstCaseSecondStage cHat delta s t X k w :=
      (G.isWorstCaseSecondStage_iff_isSecondStageMin_upper hdelta hX k w).mpr hw
    exact ⟨pathCost C X + w, ⟨X, w, hX, hwc, rfl⟩, by linarith⟩

/-- **Exact optimality equivalence of `Rob Rec SP` and `Rec SP`** (`main.tex`, eqs. `\label{rrsp}`
and `\label{rsp}`). -/
theorem isMinRobRecSPCost_iff_isMinRecSPCost [Finite V] [Finite E] [DecidableEq E]
    (G : Multidigraph V E) (C : E → ℝ) {cHat delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e)
    (s t : V) (k : ℕ) (d : WithTop ℝ) :
    G.IsMinRobRecSPCost C cHat delta s t k d ↔
      G.IsMinRecSPCost C (upperScenario cHat delta) s t k d :=
  isMinCost_iff_of_forall_le (G.robRecSP_le_iff_recSP_le C hdelta s t k)

/-- **Zero-recovery reduction** (`main.tex`, lines 148–150): when `k = 0`, `Rob Rec SP` is
equivalent to the standard shortest path problem `SP` under combined arc costs
`C_e + cHat_e + delta_e`. -/
theorem isMinRobRecSPCost_zero_iff_isMinSPCost [Finite V] [Finite E] [DecidableEq E]
    (G : Multidigraph V E) (C : E → ℝ) {cHat delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e)
    (s t : V) (d : WithTop ℝ) :
    G.IsMinRobRecSPCost C cHat delta s t 0 d ↔
      G.IsMinSPCost (fun e => C e + cHat e + delta e) s t d := by
  rw [G.isMinRobRecSPCost_iff_isMinRecSPCost C hdelta s t 0 d]
  have hEq : G.recSPCostSet C (upperScenario cHat delta) s t 0 =
      G.spCostSet (fun e => C e + cHat e + delta e) s t := by
    have hsum : ∀ q : List E,
        pathCost C q + pathCost (upperScenario cHat delta) q =
          pathCost (fun e => C e + cHat e + delta e) q := by
      intro q
      induction q with
      | nil => simp
      | cons e rest ih =>
        simp only [pathCost_cons, upperScenario]
        linarith
    ext w
    constructor
    · rintro ⟨X, Y, hX, hY, rfl⟩
      have hYX : Y = X := (inNeighborhood_zero_iff hX).mp hY
      subst hYX
      exact ⟨Y, hX, (hsum Y).symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, X, hX, inNeighborhood_self hX 0, hsum X⟩
  simp [IsMinRecSPCost, IsMinSPCost, hEq]

/-! ### Acyclic multidigraph path algebra and segment decomposition -/

/-- A directed walk of arcs `q` from `s` to `t` (chain with matching endpoints, without requiring
vertex `Nodup`). -/
def IsArcWalk (G : Multidigraph V E) (s t : V) (q : List E) : Prop :=
  q.IsChain (fun a b => G.tgt a = G.src b) ∧
    (∀ e ∈ q.head?, G.src e = s) ∧
    (q = [] → s = t) ∧
    ∀ e ∈ q.getLast?, G.tgt e = t

theorem IsDipath.isArcWalk {G : Multidigraph V E} {s t : V} {q : List E}
    (hq : G.IsDipath s t q) : G.IsArcWalk s t q :=
  ⟨hq.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩

theorem IsArcWalk.eq_of_nil {G : Multidigraph V E} {s t : V} (hq : G.IsArcWalk s t []) :
    s = t :=
  hq.2.2.1 rfl

theorem IsArcWalk.head_src {G : Multidigraph V E} {s t : V} {e : E} {qs : List E}
    (hq : G.IsArcWalk s t (e :: qs)) : G.src e = s :=
  hq.2.1 e rfl

theorem isDipath_iff_isArcWalk_and_nodup {G : Multidigraph V E} {s t : V} {q : List E} :
    G.IsDipath s t q ↔ G.IsArcWalk s t q ∧ (s :: q.map G.tgt).Nodup :=
  ⟨fun h => ⟨h.isArcWalk, h.2.1⟩, fun ⟨hw, hnd⟩ => ⟨hw.1, hnd, hw.2.1, hw.2.2.1, hw.2.2.2⟩⟩

theorem isArcWalk_nil (G : Multidigraph V E) (s : V) : G.IsArcWalk s s [] :=
  ⟨.nil, by simp, fun _ => rfl, by simp⟩

theorem isArcWalk_singleton (G : Multidigraph V E) (e : E) :
    G.IsArcWalk (G.src e) (G.tgt e) [e] :=
  ⟨List.isChain_singleton e, fun _ hx => Option.some.inj hx ▸ rfl, by simp,
    fun _ hx => Option.some.inj hx ▸ rfl⟩

theorem IsArcWalk.tail {G : Multidigraph V E} {s t : V} {e : E} {qs : List E}
    (hq : G.IsArcWalk s t (e :: qs)) : G.IsArcWalk (G.tgt e) t qs := by
  rcases qs with _ | ⟨e', rest⟩
  · exact ⟨.nil, by simp, fun _ => hq.2.2.2 e rfl, by simp⟩
  · exact ⟨(List.isChain_cons_cons.mp hq.1).2,
      fun _ hx => Option.some.inj hx ▸ (List.isChain_cons_cons.mp hq.1).1.symm,
      by simp, fun x hx => hq.2.2.2 x (by simpa using hx)⟩

theorem IsArcWalk.cons {G : Multidigraph V E} {s u t : V} {e : E} {qs : List E}
    (hs : G.src e = s) (hu : G.tgt e = u) (hq : G.IsArcWalk u t qs) :
    G.IsArcWalk s t (e :: qs) := by
  rcases qs with _ | ⟨e', rest⟩
  · exact ⟨List.isChain_singleton e, fun _ hx => Option.some.inj hx ▸ hs, by simp,
      fun _ hx => Option.some.inj hx ▸ hu.trans (hq.2.2.1 rfl)⟩
  · exact ⟨List.isChain_cons_cons.mpr ⟨hu.trans (hq.2.1 e' rfl).symm, hq.1⟩,
      fun _ hx => Option.some.inj hx ▸ hs, by simp,
      fun x hx => hq.2.2.2 x (by simpa using hx)⟩

theorem IsArcWalk.append {G : Multidigraph V E} {a b c : V} {p q : List E}
    (hp : G.IsArcWalk a b p) (hq : G.IsArcWalk b c q) : G.IsArcWalk a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    obtain rfl : a = b := hp.2.2.1 rfl
    exact hq
  | cons e rest ih =>
    exact (ih hp.tail).cons (hp.2.1 e rfl) rfl

/-- Every vertex reached after at least one step in an arc walk is strictly reachable via
`TransGen`. -/
theorem IsArcWalk.transGen_of_mem_map_tgt {G : Multidigraph V E} :
    ∀ {s t : V} {q : List E}, G.IsArcWalk s t q → ∀ v ∈ q.map G.tgt,
      Relation.TransGen G.toDigraph.Adj s v
  | _, _, [], _, _, hv => by simp at hv
  | s, t, e :: qs, hq, v, hv => by
    have hstep : G.toDigraph.Adj s (G.tgt e) := ⟨e, hq.2.1 e rfl, rfl⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact Relation.TransGen.single hstep
    · exact Relation.TransGen.head hstep (hq.tail.transGen_of_mem_map_tgt v hmem)

/-- Every nonempty arc walk from `s` to `t` witnesses strict reachability `TransGen Adj s t`. -/
theorem IsArcWalk.transGen_of_ne_nil {G : Multidigraph V E} {s t : V} {q : List E}
    (hq : G.IsArcWalk s t q) (hne : q ≠ []) : Relation.TransGen G.toDigraph.Adj s t := by
  rcases List.exists_cons_of_ne_nil hne with ⟨e, rest, rfl⟩
  have ht : t ∈ (e :: rest).map G.tgt := by
    have hlast := hq.2.2.2 ((e :: rest).getLast (List.cons_ne_nil e rest))
      (List.getLast?_eq_some_getLast _)
    exact hlast ▸ List.mem_map_of_mem (List.getLast_mem _)
  exact hq.transGen_of_mem_map_tgt t ht

/-- In an acyclic multidigraph, every directed arc walk is automatically a simple directed path
(`IsDipath`). -/
theorem IsAcyclic.isDipath_of_isArcWalk {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    {s t : V} {q : List E} (hq : G.IsArcWalk s t q) : G.IsDipath s t q := by
  have hnd : ∀ {a b : V} {p : List E}, G.IsArcWalk a b p → (a :: p.map G.tgt).Nodup := by
    intro a b p hp
    induction p generalizing a with
    | nil => exact List.nodup_singleton a
    | cons e rest ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun ha => hacyc.irrefl a (hp.transGen_of_mem_map_tgt a ha), ih hp.tail⟩
  exact ⟨hq.1, hnd hq, hq.2.1, hq.2.2.1, hq.2.2.2⟩

/-- In an acyclic multidigraph, concatenating two simple paths yields a simple path. -/
theorem IsAcyclic.isDipath_append {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    {a b c : V} {p q : List E} (hp : G.IsDipath a b p) (hq : G.IsDipath b c q) :
    G.IsDipath a c (p ++ q) :=
  hacyc.isDipath_of_isArcWalk (hp.isArcWalk.append hq.isArcWalk)

/-- In an acyclic multidigraph, any single arc `[e]` forms a simple path from `G.src e` to
`G.tgt e`. -/
theorem IsAcyclic.isDipath_singleton {G : Multidigraph V E} (hacyc : G.IsAcyclic) (e : E) :
    G.IsDipath (G.src e) (G.tgt e) [e] :=
  hacyc.isDipath_of_isArcWalk (G.isArcWalk_singleton e)

/-- In an acyclic multidigraph, `G.src e ≠ G.tgt e` for every arc `e`. -/
theorem IsAcyclic.src_ne_tgt {G : Multidigraph V E} (hacyc : G.IsAcyclic) (e : E) :
    G.src e ≠ G.tgt e := fun h =>
  hacyc.irrefl (G.src e) (Relation.TransGen.single ⟨e, rfl, h.symm⟩)

/-- Splitting a simple `s`–`t` path at any visited vertex `v ∈ s :: q.map G.tgt`. -/
theorem IsDipath.split_at_vertex {G : Multidigraph V E} :
    ∀ {s t : V} {q : List E}, G.IsDipath s t q → ∀ {v : V}, v ∈ s :: q.map G.tgt →
      ∃ q₁ q₂, q = q₁ ++ q₂ ∧ G.IsDipath s v q₁ ∧ G.IsDipath v t q₂
  | s, t, [], hq, v, hv => by
    have hvs : v = s := by simpa using hv
    subst hvs
    exact ⟨[], [], rfl, (G.isDipath_nil_iff).mpr rfl, hq⟩
  | s, t, e :: qs, hq, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact ⟨[], e :: qs, rfl, (G.isDipath_nil_iff).mpr rfl, hq⟩
    · obtain ⟨q₁, q₂, hEq, hq₁, hq₂⟩ := hq.tail.split_at_vertex hmem
      have hne : s ∉ (G.tgt e :: q₁.map G.tgt) := by
        have hns := (List.nodup_cons.mp hq.2.1).1
        intro hmem'
        apply hns
        rw [List.map_cons, hEq, List.map_append]
        rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmem'')
      refine ⟨e :: q₁, q₂, by simp [hEq], ?_, hq₂⟩
      have hw : G.IsArcWalk s v (e :: q₁) := hq₁.isArcWalk.cons (hq.2.2.1 e rfl) rfl
      exact ⟨hw.1, by rw [List.map_cons, List.nodup_cons]; exact ⟨hne, hq₁.2.1⟩,
        hw.2.1, hw.2.2.1, hw.2.2.2⟩

private theorem transGen_of_transGen_reflTransGen {r : V → V → Prop} {a b c : V}
    (h₁ : Relation.TransGen r a b) (h₂ : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hxy ih => exact ih.tail hxy

/-- Splitting a nonempty simple `s`–`t` path at the FIRST vertex of `q.map G.tgt` satisfying a
predicate `P`. -/
private theorem IsDipath.split_at_first_tgt {G : Multidigraph V E} {P : V → Prop} :
    ∀ {s t : V} {q : List E}, G.IsDipath s t q → (∃ v ∈ q.map G.tgt, P v) →
      ∃ v q₁ q₂, q = q₁ ++ q₂ ∧ q₁ ≠ [] ∧ G.IsDipath s v q₁ ∧ G.IsDipath v t q₂ ∧
        P v ∧ ∀ u ∈ q₁.map G.tgt, u ≠ v → ¬ P u
  | _, _, [], _, ⟨_, hv, _⟩ => by simp at hv
  | s, t, e :: qs, hq, hex => by
    classical
    by_cases hPe : P (G.tgt e)
    · refine ⟨G.tgt e, [e], qs, rfl, List.cons_ne_nil _ _, ?_, hq.tail, hPe, ?_⟩
      · have hns : s ≠ G.tgt e := fun hEq =>
          (List.nodup_cons.mp hq.2.1).1 (by rw [List.map_cons, hEq]; exact List.mem_cons_self)
        exact (G.isDipath_singleton_iff).mpr ⟨hq.2.2.1 e rfl, rfl, hns⟩
      · intro u hu hne
        simp only [List.map_singleton, List.mem_singleton] at hu
        exact absurd hu hne
    · have hex' : ∃ v ∈ qs.map G.tgt, P v := by
        obtain ⟨v, hv, hPv⟩ := hex
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact absurd hPv hPe
        · exact ⟨v, hmem, hPv⟩
      obtain ⟨v, q₁, q₂, hEq, hq₁ne, hq₁, hq₂, hPv, hmin⟩ :=
        hq.tail.split_at_first_tgt (P := P) hex'
      have hne : s ∉ (G.tgt e :: q₁.map G.tgt) := by
        have hns := (List.nodup_cons.mp hq.2.1).1
        intro hmem'
        apply hns
        rw [List.map_cons, hEq, List.map_append]
        rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmem'')
      have hw : G.IsArcWalk s v (e :: q₁) := hq₁.isArcWalk.cons (hq.2.2.1 e rfl) rfl
      refine ⟨v, e :: q₁, q₂, by simp [hEq], List.cons_ne_nil _ _,
        ⟨hw.1, by rw [List.map_cons, List.nodup_cons]; exact ⟨hne, hq₁.2.1⟩,
          hw.2.1, hw.2.2.1, hw.2.2.2⟩, hq₂, hPv, ?_⟩
      intro u hu huv
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hPe
      · exact hmin u hmem huv

/-- A single segment of the common-vertex decomposition of two `s`–`t` dipaths `X` and `Y` in an
acyclic multidigraph: either a shared single arc (`shared = true`, `xSeg = [e] = ySeg`) or a
maximal arc-disjoint detour from `u` to `v` (`shared = false`, `ySeg` disjoint from all of `X`). -/
structure PathSegment (V E : Type*) where
  /-- Starting common vertex of the segment. -/
  u : V
  /-- Ending common vertex of the segment. -/
  v : V
  /-- Subpath of `X` from `u` to `v`. -/
  xSeg : List E
  /-- Subpath of `Y` from `u` to `v`. -/
  ySeg : List E
  /-- Whether this segment is a shared single arc (`xSeg = [e] = ySeg`). -/
  shared : Bool

/-- **Common-vertex segment decomposition in a DAG**: any two simple `s`–`t` paths `X` and `Y` in
an acyclic multidigraph decompose simultaneously into consecutive segments between common
vertices `s = w₀, w₁, …, wᵣ = t`, where each segment is either a single shared arc or a pair of
nonempty `u`–`v` subpaths whose `Y`-part is completely disjoint from `X`. -/
theorem IsAcyclic.exists_segment_decomp {G : Multidigraph V E} (hacyc : G.IsAcyclic) :
    ∀ {s t : V} {X Y : List E}, G.IsDipath s t X → G.IsDipath s t Y →
      ∃ segs : List (PathSegment V E),
        (segs.map PathSegment.xSeg).flatten = X ∧
        (segs.map PathSegment.ySeg).flatten = Y ∧
        (segs.IsChain (fun a b => a.v = b.u)) ∧
        (∀ seg ∈ segs.head?, seg.u = s) ∧
        (segs = [] → s = t) ∧
        (∀ seg ∈ segs.getLast?, seg.v = t) ∧
        ∀ seg ∈ segs,
          seg.u ≠ seg.v ∧
          G.IsDipath seg.u seg.v seg.xSeg ∧
          G.IsDipath seg.u seg.v seg.ySeg ∧
          seg.xSeg ≠ [] ∧
          seg.ySeg ≠ [] ∧
          (seg.shared = true → ∃ e, seg.xSeg = [e] ∧ seg.ySeg = [e]) ∧
          (seg.shared = false → ∀ e ∈ seg.ySeg, e ∉ X) := by
  classical
  intro s t X Y hX hY
  induction hlen : X.length using Nat.strong_induction_on generalizing s X Y with
  | _ n ih =>
    rcases X with _ | ⟨eX, xs⟩
    · obtain rfl : s = t := hX.2.2.2.1 rfl
      have hYnil : Y = [] := by
        cases Y with
        | nil => rfl
        | cons eY ys =>
          exact False.elim (hacyc.irrefl s (hY.isArcWalk.transGen_of_ne_nil (List.cons_ne_nil _ _)))
      subst hYnil
      exact ⟨[], rfl, rfl, .nil, by simp, fun _ => rfl, by simp, by simp⟩
    · have hst : s ≠ t := fun hEq =>
        hacyc.irrefl s (hEq ▸ hX.isArcWalk.transGen_of_ne_nil (List.cons_ne_nil _ _))
      rcases Y with _ | ⟨eY, ys⟩
      · exact absurd (hY.2.2.2.1 rfl) hst
      · by_cases heq : eX = eY
        · subst heq
          obtain ⟨segs, hfx, hfy, hch, hhd, hnil, hlt, hprop⟩ :=
            ih xs.length (by simp at hlen; omega) hX.tail hY.tail rfl
          let seg0 : PathSegment V E := ⟨s, G.tgt eX, [eX], [eX], true⟩
          have hseg0_ne : s ≠ G.tgt eX := hX.2.2.1 eX rfl ▸ hacyc.src_ne_tgt eX
          have hseg0_dp : G.IsDipath s (G.tgt eX) [eX] :=
            (G.isDipath_singleton_iff).mpr ⟨hX.2.2.1 eX rfl, rfl, hseg0_ne⟩
          refine ⟨seg0 :: segs, by simp [seg0, hfx], by simp [seg0, hfy], ?_, ?_, by simp, ?_, ?_⟩
          · rcases segs with _ | ⟨seg1, rest⟩
            · exact List.isChain_singleton _
            · exact List.isChain_cons_cons.mpr ⟨(hhd seg1 rfl).symm, hch⟩
          · intro seg hmem
            exact Option.some.inj hmem ▸ rfl
          · rcases segs with _ | ⟨seg1, rest⟩
            · intro seg hmem
              exact (Option.some.inj hmem ▸ (hnil rfl) : seg.v = t)
            · intro seg hmem
              exact hlt seg (by simpa using hmem)
          · intro seg hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact ⟨hseg0_ne, hseg0_dp, hseg0_dp, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                fun _ => ⟨eX, rfl, rfl⟩, by simp [seg0]⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hprop seg hmem'
              refine ⟨h1, h2, h3, h4, h5, h6, fun hfalse e he hmemX => ?_⟩
              rcases List.mem_cons.mp hmemX with rfl | hxs
              · have heY : e ∈ ys := by
                  rw [← hfy]
                  exact List.mem_flatten.mpr ⟨seg.ySeg, List.mem_map_of_mem hmem', he⟩
                exact (List.nodup_cons.mp hY.nodup).1 heY
              · exact h7 hfalse e he hxs
        · -- `eX ≠ eY`: split at the first vertex `v ∈ (eX :: xs).map G.tgt` also in
          -- `(eY :: ys).map G.tgt`.
          have ht_in_X : t ∈ (eX :: xs).map G.tgt := by
            have hlast := hX.2.2.2.2 ((eX :: xs).getLast (List.cons_ne_nil _ _))
              (List.getLast?_eq_some_getLast _)
            exact hlast ▸ List.mem_map_of_mem (List.getLast_mem _)
          have ht_in_Y : t ∈ (eY :: ys).map G.tgt := by
            have hlast := hY.2.2.2.2 ((eY :: ys).getLast (List.cons_ne_nil _ _))
              (List.getLast?_eq_some_getLast _)
            exact hlast ▸ List.mem_map_of_mem (List.getLast_mem _)
          obtain ⟨v, x₁, x₂, hxEq, hx₁ne, hx₁, hx₂, hvY, hmin⟩ :=
            hX.split_at_first_tgt (P := fun u => u ∈ (eY :: ys).map G.tgt) ⟨t, ht_in_X, ht_in_Y⟩
          obtain ⟨y₁, y₂, hyEq, hy₁, hy₂⟩ :=
            hY.split_at_vertex (List.mem_cons_of_mem s hvY)
          have hsv : s ≠ v := fun hEq =>
            hacyc.irrefl s (hEq ▸ hx₁.isArcWalk.transGen_of_ne_nil hx₁ne)
          have hy₁ne : y₁ ≠ [] := fun hnil => hsv (hy₁.2.2.2.1 hnil)
          -- Show every arc of `y₁` is disjoint from `eX :: xs`.
          have hy₁_disj : ∀ e ∈ y₁, e ∉ eX :: xs := by
            intro e hey₁ hex
            have hte_in_X : G.tgt e ∈ (eX :: xs).map G.tgt := List.mem_map_of_mem hex
            have hte_in_y₁ : G.tgt e ∈ y₁.map G.tgt := List.mem_map_of_mem hey₁
            have hte_in_Y : G.tgt e ∈ (eY :: ys).map G.tgt := by
              rw [hyEq, List.map_append]
              exact List.mem_append_left _ hte_in_y₁
            -- `G.tgt e` cannot appear strictly after `v` in `x₂` by acyclicity.
            have hte_not_x₂ : G.tgt e ∉ x₂.map G.tgt := by
              intro hmem₂
              have hreach₁ : Relation.TransGen G.toDigraph.Adj v (G.tgt e) :=
                hx₂.isArcWalk.transGen_of_mem_map_tgt (G.tgt e) hmem₂
              obtain ⟨ya, yb, hy₁eq, hya, hyb⟩ :=
                hy₁.split_at_vertex (List.mem_cons_of_mem s hte_in_y₁)
              have hreach₂ : Relation.ReflTransGen G.toDigraph.Adj (G.tgt e) v :=
                hyb.reflTransGen
              exact hacyc.irrefl v (transGen_of_transGen_reflTransGen hreach₁ hreach₂)
            have hte_in_x₁ : G.tgt e ∈ x₁.map G.tgt := by
              rw [hxEq, List.map_append] at hte_in_X
              rcases List.mem_append.mp hte_in_X with h₁ | h₂
              · exact h₁
              · exact absurd h₂ hte_not_x₂
            -- By minimality of `v`, `G.tgt e = v`.
            have hte_eq_v : G.tgt e = v := by
              by_contra hne
              exact hmin (G.tgt e) hte_in_x₁ hne hte_in_Y
            -- Since `G.tgt e = v` and `e ∈ y₁`, `G.src e` must be visited in `s :: y₁.map G.tgt`
            -- and in `s :: x₁.map G.tgt`.
            have hse_in_y₁ : G.src e ∈ s :: y₁.map G.tgt := hy₁.src_mem_vertices e hey₁
            have hse_ne_v : G.src e ≠ v := hte_eq_v ▸ hacyc.src_ne_tgt e
            -- `e` must belong to `x₁` (not `x₂`), since `G.tgt e = v ∉ x₂.map G.tgt`.
            have he_in_x₁ : e ∈ x₁ := by
              rw [hxEq] at hex
              rcases List.mem_append.mp hex with h₁ | h₂
              · exact h₁
              · exact absurd (List.mem_map_of_mem h₂) hte_not_x₂
            have hse_in_x₁ : G.src e ∈ s :: x₁.map G.tgt := hx₁.src_mem_vertices e he_in_x₁
            rcases List.mem_cons.mp hse_in_x₁ with hse_s | hse_x₁t
            · -- `G.src e = s`: then `e` is the head arc of both `eX :: xs` and `eY :: ys`!
              have he_eX : e = eX := by
                rcases List.mem_cons.mp hex with rfl | htail
                · rfl
                · exact absurd hse_s (hX.src_ne_start_of_mem_tail htail)
              have he_in_Y : e ∈ eY :: ys := by
                rw [hyEq]; exact List.mem_append_left _ hey₁
              have he_eY : e = eY := by
                rcases List.mem_cons.mp he_in_Y with rfl | htail
                · rfl
                · exact absurd hse_s (hY.src_ne_start_of_mem_tail htail)
              exact heq (he_eX.symm.trans he_eY)
            · -- `G.src e ∈ x₁.map G.tgt` with `G.src e ≠ v`, so by minimality
              -- `G.src e ∉ Y.map tgt`, hence `G.src e = s`, contradicting `s ∉ x₁.map G.tgt`.
              rcases List.mem_cons.mp hse_in_y₁ with hse_s | hse_y₁t
              · exact (List.nodup_cons.mp hx₁.2.1).1 (hse_s ▸ hse_x₁t)
              · have hse_Y : G.src e ∈ (eY :: ys).map G.tgt := by
                  rw [hyEq, List.map_append]
                  exact List.mem_append_left _ hse_y₁t
                exact hmin (G.src e) hse_x₁t hse_ne_v hse_Y
          -- Recurse on `(x₂, y₂)` since `x₂.length < (eX :: xs).length`.
          have hx₂_lt : x₂.length < n := by
            have hx₁pos : 0 < x₁.length := List.length_pos_of_ne_nil hx₁ne
            have hsum : x₁.length + x₂.length = n := by
              rw [← hlen, hxEq, List.length_append]
            omega
          obtain ⟨segs, hfx, hfy, hch, hhd, hnil, hlt, hprop⟩ := ih x₂.length hx₂_lt hx₂ hy₂ rfl
          let seg0 : PathSegment V E := ⟨s, v, x₁, y₁, false⟩
          refine ⟨seg0 :: segs, by simp [seg0, hfx, hxEq], by simp [seg0, hfy, hyEq],
            ?_, ?_, by simp, ?_, ?_⟩
          · rcases segs with _ | ⟨seg1, rest⟩
            · exact List.isChain_singleton _
            · exact List.isChain_cons_cons.mpr ⟨(hhd seg1 rfl).symm, hch⟩
          · intro seg hmem
            exact Option.some.inj hmem ▸ rfl
          · rcases segs with _ | ⟨seg1, rest⟩
            · intro seg hmem
              exact (Option.some.inj hmem ▸ (hnil rfl) : seg.v = t)
            · intro seg hmem
              exact hlt seg (by simpa using hmem)
          · intro seg hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact ⟨hsv, hx₁, hy₁, hx₁ne, hy₁ne, by simp [seg0], fun _ => hy₁_disj⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hprop seg hmem'
              refine ⟨h1, h2, h3, h4, h5, h6, fun hfalse e he hmemX => ?_⟩
              rw [hxEq] at hmemX
              rcases List.mem_append.mp hmemX with hmx₁ | hmx₂
              · -- `e ∈ seg.ySeg ⊆ y₂` and `e ∈ x₁`: impossible by acyclicity (`v` reaches
                -- `G.tgt e` along `y₂`, while `G.tgt e` reaches `v` along `x₁`, contradiction
                -- unless `G.tgt e = v`, which contradicts `v ∉ y₂.map G.tgt`).
                have he_in_y₂ : e ∈ y₂ := by
                  rw [← hfy]
                  exact List.mem_flatten.mpr ⟨seg.ySeg, List.mem_map_of_mem hmem', he⟩
                have hreach₁ : Relation.TransGen G.toDigraph.Adj v (G.tgt e) :=
                  hy₂.isArcWalk.transGen_of_mem_map_tgt (G.tgt e) (List.mem_map_of_mem he_in_y₂)
                obtain ⟨_, xb, _, _, hxb⟩ :=
                  hx₁.split_at_vertex (List.mem_cons_of_mem s (List.mem_map_of_mem hmx₁))
                exact hacyc.irrefl v (transGen_of_transGen_reflTransGen hreach₁ hxb.reflTransGen)
              · exact h7 hfalse e he hmx₂

/-- Helper relating `recoveryDiff X Y` to the sum of `ySeg.length` over non-shared segments in a
segment decomposition. -/
theorem recoveryDiff_eq_sum_nonshared [DecidableEq E] {X Y : List E}
    (hY : Y.Nodup) {segs : List (PathSegment V E)}
    (hfy : (segs.map PathSegment.ySeg).flatten = Y)
    (hshared : ∀ seg ∈ segs, seg.shared = true → ∀ e ∈ seg.ySeg, e ∈ X)
    (hdisj : ∀ seg ∈ segs, seg.shared = false → ∀ e ∈ seg.ySeg, e ∉ X) :
    recoveryDiff X Y =
      (segs.map fun seg => if seg.shared then 0 else seg.ySeg.length).sum := by
  rw [recoveryDiff_eq_card_filter X hY, ← hfy]
  clear hfy hY
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append,
      List.sum_cons]
    have hrest := ih
      (fun s hs => hshared s (List.mem_cons_of_mem seg hs))
      (fun s hs => hdisj s (List.mem_cons_of_mem seg hs))
    rw [hrest]
    cases hsh : seg.shared
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ e ∈ seg.ySeg, decide (e ∉ X) = true :=
        fun e he => decide_eq_true (hdisj seg List.mem_cons_self hsh e he)
      rw [List.filter_eq_self.mpr hall]
    · simp only [↓reduceIte]
      have hnone : ∀ e ∈ seg.ySeg, decide (e ∉ X) = false :=
        fun e he => decide_eq_false (not_not.mpr (hshared seg List.mem_cons_self hsh e he))
      rw [List.filter_eq_nil_iff.mpr (fun e he => by simp [hnone e he]), List.length_nil]

end Multidigraph

end Papers.arxiv_2309_02816
