module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Network and Communication Abstractions

Formalization of Section 2 (`sec:prelim`, `main.tex:175-309`) of `arXiv:2310.12615`:
message schedules (`def:schedule`), event schedules (`def:eventsched`), discrete fragments
(`def:discfragment`), Zeno-freedom, run fragments (`def:runfrag`), path-closed fragments
(`def:pathclosedsch`), static/finite/dynamic network abstractions (`def:staticnet`,
`def:finnetabs`, `def:dynnetabs`), the graph compressor remark (`rem:graphcompressor`), event
graphs (`def:eventgraph`), and finite/dynamic communication abstractions (`def:commabs`,
`def:dyncomm`).

## Formalization notes

In `def:finnetabs` (`main.tex:267-277`), the source defines path concatenation `P₁ ⊕ P₂`
requiring global vertex simplicity (`xᵢ ≠ xⱼ` across concatenated graphs) and strict splitting
(`1 < k < m`). Under that literal definition, any finite-lifetime discrete fragment that delivers
every pair of processes up to tick `2 * |P|` and sends no messages thereafter still admits `⊤^ω`
as a dynamic network abstraction, contradicting Zeno-free tail persistence (`lem:alg2rel`,
`thm:firingrebelsrelay`). We formalize both the literal predicate
(`IsLiteralFiniteNetworkAbstraction` / `IsLiteralDynamicNetworkAbstraction`, together with the
counterexample `exists_finiteLifetime_literalDynamicNetworkAbstraction`) and the repaired
piecewise-simple walk concatenation (`IsFiniteNetworkAbstraction` /
`IsDynamicNetworkAbstraction`), under which `rem:graphcompressor` and the Zeno-free suffix
extraction lemma hold unconditionally.
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph

universe u v w

/-! ### Section 2.1: Message schedules, event schedules, and fragments -/

/-- A message schedule (`def:schedule`, `main.tex:200-202`) assigns to each triple `(p, q, t)` the
delivery time `deliver p q t ∈ T ∪ {∞}` strictly greater than `t`, where `⊤` denotes a message
that is never delivered. -/
@[ext]
structure MessageSchedule (P : Type u) (T : Type v) [LinearOrder T] where
  /-- Delivery time `σ(p, q, t) ∈ T ∪ {∞}` for a message sent from `p` to `q` at time `t`. -/
  deliver : P → P → T → WithTop T
  /-- Every message is delivered strictly after its send time (`σ(p, q, t) > t`). -/
  lt_deliver : ∀ p q (t : T), (t : WithTop T) < deliver p q t

/-- An event schedule (`def:eventsched`, `main.tex:208-210`) assigns to each participating process
`p` a starting and finishing time `(tᵢ, t_f)` with `tᵢ ≤ t_f < ∞`; non-participating processes
map to `none`. -/
@[ext]
structure EventSchedule (P : Type u) (T : Type v) [LE T] where
  /-- Optional `(startTime, finishTime)` pair at each process; `none` means the event is never
  processed at that process. -/
  timing : P → Option (T × T)
  /-- Whenever an event is processed at `p`, its start time precedes or equals its finish time. -/
  start_le_finish : ∀ p t₁ t₂, timing p = some (t₁, t₂) → t₁ ≤ t₂

namespace EventSchedule

section Basic

variable {P : Type u} {T : Type v} [LE T]

/-- The set `S ⊆ P` of processes that experience and finish the event. -/
def participating (σE : EventSchedule P T) : Set P :=
  {p | (σE.timing p).isSome}

/-- An event schedule where no process experiences the event. -/
def empty : EventSchedule P T where
  timing := fun _ ↦ none
  start_le_finish := fun _ _ _ h ↦ nomatch h

@[simp]
theorem mem_participating_iff (σE : EventSchedule P T) (p : P) :
    p ∈ σE.participating ↔ ∃ t₁ t₂, σE.timing p = some (t₁, t₂) := by
  simp [participating, Option.isSome_iff_exists]

@[simp]
theorem participating_empty : (empty : EventSchedule P T).participating = ∅ := by
  ext p
  simp [participating, empty]

@[simp]
theorem timing_empty (p : P) : (empty : EventSchedule P T).timing p = none := by
  rfl

end Basic

section ConstAt

variable {P : Type u} {T : Type v} [Preorder T]

/-- Construct an event schedule where every process in a finite set `S` experiences the event
simultaneously at time `(t, t)`. -/
def constAt [DecidableEq P] (S : Finset P) (t : T) : EventSchedule P T where
  timing := fun p ↦ if p ∈ S then some (t, t) else none
  start_le_finish := fun p t₁ t₂ h ↦ by
    split_ifs at h with hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact le_refl _

@[simp]
theorem timing_constAt [DecidableEq P] (S : Finset P) (t : T) (p : P) :
    (constAt S t).timing p = if p ∈ S then some (t, t) else none := by
  rfl

@[simp]
theorem participating_constAt [DecidableEq P] (S : Finset P) (t : T) :
    (constAt S t).participating = (S : Set P) := by
  ext p
  simp [participating, constAt]

end ConstAt

end EventSchedule

/-- A discrete fragment (`def:discfragment`, `main.tex:216-218`) is the restriction of a message
schedule `σ` to a countable subset `domain ⊆ P × P × T`. -/
@[ext]
structure DiscreteFragment (P : Type u) (T : Type v) [LinearOrder T] where
  /-- Underlying message schedule. -/
  schedule : MessageSchedule P T
  /-- Countable set of `(sender, receiver, sendTime)` opportunities. -/
  domain : Set (P × P × T)
  /-- Countability of the discrete fragment domain. -/
  countable : domain.Countable

namespace DiscreteFragment

variable {P : Type u} {T : Type v} [LinearOrder T]

/-- Zeno-freedom (`main.tex:184, 232`): only finitely many opportunities occur in any bounded
time interval `[t₁, t₂]`. -/
def IsZenoFree (F : DiscreteFragment P T) : Prop :=
  ∀ t₁ t₂ : T, {e ∈ F.domain | t₁ ≤ e.2.2 ∧ e.2.2 ≤ t₂}.Finite

/-- On `T = ℕ` with a finite process set `P`, every discrete fragment is automatically
Zeno-free. -/
theorem isZenoFree_nat [Finite P] (F : DiscreteFragment P ℕ) : F.IsZenoFree := by
  classical
  have := Fintype.ofFinite P
  intro t₁ t₂
  let S : Finset (P × P × ℕ) :=
    (Finset.univ : Finset P) ×ˢ ((Finset.univ : Finset P) ×ˢ Finset.Icc t₁ t₂)
  refine S.finite_toSet.subset ?_
  intro ⟨p, q, t⟩ h
  simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  exact ⟨h.2.1, h.2.2⟩

/-- Restriction of a discrete fragment to opportunities occurring strictly after a cutoff `t₀`. -/
def after (F : DiscreteFragment P T) (t₀ : T) : DiscreteFragment P T where
  schedule := F.schedule
  domain := {e ∈ F.domain | t₀ < e.2.2}
  countable := F.countable.mono fun _ h ↦ h.1

@[simp]
theorem mem_after_domain_iff (F : DiscreteFragment P T) (t₀ : T) (e : P × P × T) :
    e ∈ (F.after t₀).domain ↔ e ∈ F.domain ∧ t₀ < e.2.2 := by
  rfl

@[simp]
theorem after_schedule (F : DiscreteFragment P T) (t₀ : T) :
    (F.after t₀).schedule = F.schedule := by
  rfl

end DiscreteFragment

/-- A run fragment (`def:runfrag`, `main.tex:224-230`) pairs the message-opportunity fragment
`messages` with the event schedules `events` for external events `E`. -/
@[ext]
structure RunFragment (P : Type u) (E : Type w) (T : Type v) [LinearOrder T] where
  /-- Message-passing part `ℳ` of the run fragment together with the message schedule `σ`. -/
  messages : DiscreteFragment P T
  /-- Event schedules `σ_E` for each external event `E ∈ 𝐄`. -/
  events : E → EventSchedule P T

namespace RunFragment

variable {P : Type u} {E : Type w} {T : Type v} [LinearOrder T]

/-- Event-part tuples `ℰ = ⋃_E {(p, p, tᵢ), (p, p, t_f) | σ_E(p) = (tᵢ, t_f)}`
(`def:runfrag`, `main.tex:228`). -/
def eventDomain (Fr : RunFragment P E T) : Set (P × P × T) :=
  ⋃ e : E, {x : P × P × T | ∃ p t₁ t₂, (Fr.events e).timing p = some (t₁, t₂) ∧
    (x = (p, p, t₁) ∨ x = (p, p, t₂))}

/-- Combined domain `F = ℳ ∪ ℰ` of a run fragment (`def:runfrag`, `main.tex:225`). -/
def fullDomain (Fr : RunFragment P E T) : Set (P × P × T) :=
  Fr.messages.domain ∪ Fr.eventDomain

/-- When `P` and `E` are countable, the combined domain `ℳ ∪ ℰ` forms a discrete fragment. -/
def toDiscreteFragment [Countable P] [Countable E] (Fr : RunFragment P E T) :
    DiscreteFragment P T where
  schedule := Fr.messages.schedule
  domain := Fr.fullDomain
  countable := by
    refine Fr.messages.countable.union ?_
    refine Set.countable_iUnion fun e ↦ ?_
    have hsub : {x : P × P × T | ∃ p t₁ t₂, (Fr.events e).timing p = some (t₁, t₂) ∧
        (x = (p, p, t₁) ∨ x = (p, p, t₂))} ⊆
        ⋃ p : P, match (Fr.events e).timing p with
          | none => ∅
          | some (t₁, t₂) => {(p, p, t₁), (p, p, t₂)} := by
      intro x hx
      rcases hx with ⟨p, t₁, t₂, ht, rfl | rfl⟩ <;>
        exact Set.mem_iUnion.mpr ⟨p, by simp [ht]⟩
    refine (Set.countable_iUnion fun p ↦ ?_).mono hsub
    cases h : (Fr.events e).timing p with
    | none => exact Set.countable_empty
    | some ab => exact (Set.countable_singleton _).union (Set.countable_singleton _)

end RunFragment

/-! ### Section 2.2: Causal chains, static, finite, and dynamic network abstractions -/

section NetworkAbstractions

variable {P : Type u} {T : Type v} [LinearOrder T]

/-- A vertex list `l` (of length `m`) has a causal message realization in `F`: there is a
timestamp sequence `t : Fin (l.length - 1) → T` such that every step `(xᵢ, xᵢ₊₁)` lies in
`F.domain`, satisfies `σ(xᵢ, xᵢ₊₁, tᵢ) < tᵢ₊₁`, and the final step is delivered (`< ⊤`). -/
def HasCausalChain (F : DiscreteFragment P T) (l : List P) : Prop :=
  ∃ t : Fin (l.length - 1) → T,
    (∀ i : Fin (l.length - 1),
      (l[i.1]'(by omega), l[i.1 + 1]'(by omega), t i) ∈ F.domain) ∧
    (∀ (i : Fin (l.length - 1)) (hi : i.1 + 1 < l.length - 1),
      F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (t i) <
        (t ⟨i.1 + 1, hi⟩ : WithTop T)) ∧
    (∀ (h : 0 < l.length - 1),
      F.schedule.deliver (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega))
        (t ⟨l.length - 2, by omega⟩) < ⊤)

theorem hasCausalChain_iff (F : DiscreteFragment P T) (l : List P) :
    HasCausalChain F l ↔
      ∃ t : Fin (l.length - 1) → T,
        (∀ i : Fin (l.length - 1),
          (l[i.1]'(by omega), l[i.1 + 1]'(by omega), t i) ∈ F.domain) ∧
        (∀ (i : Fin (l.length - 1)) (hi : i.1 + 1 < l.length - 1),
          F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (t i) <
            (t ⟨i.1 + 1, hi⟩ : WithTop T)) ∧
        (∀ (h : 0 < l.length - 1),
          F.schedule.deliver (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega))
            (t ⟨l.length - 2, by omega⟩) < ⊤) :=
  Iff.rfl

/-- Every 0-edge (length `≤ 1`) list trivially has a causal realization. -/
theorem hasCausalChain_of_length_le_one (F : DiscreteFragment P T) {l : List P}
    (hl : l.length ≤ 1) : HasCausalChain F l :=
  ⟨fun i ↦ absurd i.2 (by omega), fun i ↦ absurd i.2 (by omega),
    fun i _ ↦ absurd i.2 (by omega), fun h ↦ absurd h (by omega)⟩

/-- Monotonicity of `HasCausalChain` under enlarging the fragment domain. -/
theorem HasCausalChain.mono {F₁ F₂ : DiscreteFragment P T}
    (hsched : F₁.schedule = F₂.schedule) (hdom : F₁.domain ⊆ F₂.domain) {l : List P}
    (h : HasCausalChain F₁ l) : HasCausalChain F₂ l := by
  rcases h with ⟨t, hmem, hlt, hfin⟩
  exact ⟨t, fun i ↦ hdom (hmem i), fun i hi ↦ hsched ▸ hlt i hi, fun h0 ↦ hsched ▸ hfin h0⟩

/-- A discrete fragment `F` is path-closed with respect to `G` (`def:pathclosedsch`,
`main.tex:247-255`) iff every simple directed path in `G` has a causal realization in `F`. -/
def IsPathClosed (F : DiscreteFragment P T) (G : Digraph P) : Prop :=
  ∀ u v p, G.IsDipath u v p → HasCausalChain F p

/-- A directed graph `G` is a static network abstraction of `F` (`def:staticnet`,
`main.tex:257-259`) iff `F` is path-closed with respect to `G`. -/
def IsStaticNetworkAbstraction (F : DiscreteFragment P T) (G : Digraph P) : Prop :=
  IsPathClosed F G

theorem isStaticNetworkAbstraction_iff (F : DiscreteFragment P T) (G : Digraph P) :
    IsStaticNetworkAbstraction F G ↔ ∀ u v p, G.IsDipath u v p → HasCausalChain F p :=
  Iff.rfl

/-- If `G` is a static network abstraction of `F` and `G.Adj u v` with `u ≠ v`, then there is a
delivered opportunity `(u, v, t) ∈ F.domain` with `σ(u, v, t) < ⊤`. -/
theorem IsStaticNetworkAbstraction.exists_delivered_of_adj {F : DiscreteFragment P T}
    {G : Digraph P} (hG : IsStaticNetworkAbstraction F G) {u v : P} (huv : u ≠ v)
    (hadj : G.Adj u v) :
    ∃ t : T, (u, v, t) ∈ F.domain ∧ F.schedule.deliver u v t < ⊤ := by
  have hp : G.IsDipath u v [u, v] := ⟨by simp [huv], rfl, rfl, by simp [hadj]⟩
  obtain ⟨ts, hmem, -, hfin⟩ := hG u v [u, v] hp
  exact ⟨ts ⟨0, by simp⟩, hmem ⟨0, by simp⟩, hfin (by simp)⟩

/-- Static network abstractions are closed downwards under taking subgraphs. -/
theorem IsStaticNetworkAbstraction.mono_graph {F : DiscreteFragment P T}
    {G₁ G₂ : Digraph P} (hsub : G₁ ≤ G₂) (h₂ : IsStaticNetworkAbstraction F G₂) :
    IsStaticNetworkAbstraction F G₁ := by
  intro u v p ⟨hnd, hhead, hlast, hchain⟩
  exact h₂ u v p ⟨hnd, hhead, hlast, hchain.imp fun _ _ hadj ↦ hsub hadj⟩

/-! #### Literal global-simplicity path concatenation (`main.tex:267-283`) and counterexample -/

/-- Literal path concatenation `P₁ ⊕ P₂` from `main.tex:267`: two lists concatenated at a shared
interior vertex (`1 < k < m`) whose union is globally duplicate-free. -/
def LiteralPathConcat (S₁ S₂ : Set (List P)) : Set (List P) :=
  {p | p.Nodup ∧ ∃ p₁ p₂ : List P, p₁ ∈ S₁ ∧ p₂ ∈ S₂ ∧ 2 ≤ p₁.length ∧ 2 ≤ p₂.length ∧
    p₁.getLast? = p₂.head? ∧ p = p₁ ++ p₂.tail}

/-- Iterated literal path concatenation `P₁ ⊕ ⋯ ⊕ Pₖ` for a list of digraphs (`main.tex:267`). -/
def literalSimplePathSet : List (Digraph P) → Set (List P)
  | [] => ∅
  | [G] => {p | ∃ u v, G.IsDipath u v p}
  | G :: rest => LiteralPathConcat {p | ∃ u v, G.IsDipath u v p} (literalSimplePathSet rest)

/-- Literal finite network abstraction (`def:finnetabs`, `main.tex:269-277`) using globally simple
concatenated paths with strict `1 < k < m`. -/
def IsLiteralFiniteNetworkAbstraction (F : DiscreteFragment P T) (Gs : List (Digraph P)) : Prop :=
  (∀ G ∈ Gs, IsStaticNetworkAbstraction F G) ∧
    ∀ p ∈ literalSimplePathSet Gs, HasCausalChain F p

/-- Literal dynamic network abstraction (`def:dynnetabs`, `main.tex:281-283`). -/
def IsLiteralDynamicNetworkAbstraction (F : DiscreteFragment P T) (Gseq : ℕ → Digraph P) : Prop :=
  ∀ k : ℕ, 0 < k → IsLiteralFiniteNetworkAbstraction F (List.ofFn (fun i : Fin k ↦ Gseq i))

private theorem nodup_of_mem_literalSimplePathSet {Gs : List (Digraph P)} {p : List P}
    (hp : p ∈ literalSimplePathSet Gs) : p.Nodup := by
  cases Gs with
  | nil => exact hp.elim
  | cons G rest =>
    cases rest with
    | nil =>
      rcases hp with ⟨_, _, hnd, -⟩
      exact hnd
    | cons _ _ => exact hp.1

/-- **Case-1 counterexample (`def:finnetabs` / `def:dynnetabs`, `main.tex:267-283`)**:
Under literal global simplicity in `P₁ ⊕ ⋯ ⊕ Pₖ`, on any finite process set `P` with
`n = Fintype.card P`, the finite-lifetime discrete fragment that delivers all pairs up to tick
`2 * n` and sends **no messages at or after tick `2 * n`** still admits the constant
complete-graph sequence `⊤^ω` as a literal dynamic network abstraction. -/
theorem exists_finiteLifetime_literalDynamicNetworkAbstraction
    (P : Type*) [Fintype P] :
    ∃ F : DiscreteFragment P ℕ,
      F.IsZenoFree ∧
      (∀ p q t, (p, q, t) ∈ F.domain → t < 2 * Fintype.card P) ∧
      IsLiteralDynamicNetworkAbstraction F (fun _ ↦ ⊤) := by
  let sched : MessageSchedule P ℕ :=
    { deliver := fun _ _ t ↦ ((t + 1 : ℕ) : WithTop ℕ)
      lt_deliver := fun _ _ (t : ℕ) ↦ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t) }
  let dom : Set (P × P × ℕ) := {e | e.2.2 < 2 * Fintype.card P}
  let F : DiscreteFragment P ℕ :=
    { schedule := sched
      domain := dom
      countable := Set.to_countable dom }
  have hreal : ∀ p : List P, p.Nodup → HasCausalChain F p := by
    intro p hnd
    have hlen : p.length ≤ Fintype.card P := hnd.length_le_card
    refine ⟨fun i ↦ 2 * i.1, fun i ↦ ?_, fun i hi ↦ ?_, fun _ ↦ WithTop.coe_lt_top _⟩
    · change 2 * i.1 < 2 * Fintype.card P
      omega
    · exact WithTop.coe_lt_coe.mpr (show 2 * i.1 + 1 < 2 * (i.1 + 1) by omega)
  refine ⟨F, F.isZenoFree_nat, fun _ _ _ h ↦ h, fun k _ ↦ ⟨fun _ _ _ _ p hp ↦ hreal p hp.1,
    fun p hp ↦ hreal p (nodup_of_mem_literalSimplePathSet hp)⟩⟩

/-! #### Repaired piecewise-simple walk concatenation for finite & dynamic network abstractions -/

/-- A piecewise-simple walk for a finite sequence of digraphs `Gs`: a sequence of simple paths
(one per graph in `Gs`, including 0-edge trivial paths `[v]`) whose consecutive endpoints match,
concatenated into a single vertex walk. -/
inductive IsPiecewiseSimpleWalk : List (Digraph P) → List P → Prop
  | nil (v : P) : IsPiecewiseSimpleWalk [] [v]
  | cons {G : Digraph P} {Gs : List (Digraph P)} {u v : P} {p q : List P}
      (hp : G.IsDipath u v p) (hq : IsPiecewiseSimpleWalk Gs q)
      (hmatch : q.head? = some v) :
      IsPiecewiseSimpleWalk (G :: Gs) (p ++ q.tail)

/-- Every piecewise-simple walk is nonempty. -/
theorem IsPiecewiseSimpleWalk.ne_nil {Gs : List (Digraph P)} {l : List P}
    (h : IsPiecewiseSimpleWalk Gs l) : l ≠ [] := by
  cases h with
  | nil v => simp
  | @cons _ _ _ _ p _ hp _ _ =>
    have hpne : p ≠ [] := fun hnil ↦ by
      have hhead := hp.2.1
      rw [hnil] at hhead
      cases hhead
    exact List.append_ne_nil_of_left_ne_nil hpne _

/-- Single-graph piecewise-simple walks coincide with simple directed paths. -/
theorem isPiecewiseSimpleWalk_singleton_iff {G : Digraph P} {l : List P} :
    IsPiecewiseSimpleWalk [G] l ↔ ∃ u v, G.IsDipath u v l := by
  constructor
  · intro h
    cases h with
    | cons hp hq hmatch =>
      cases hq with
      | nil w =>
        simp only [List.head?_cons, Option.some.injEq] at hmatch
        subst hmatch
        simpa using ⟨_, _, hp⟩
  · rintro ⟨u, v, hp⟩
    simpa using IsPiecewiseSimpleWalk.cons hp (IsPiecewiseSimpleWalk.nil v) rfl

/-- Concatenating two piecewise-simple walks at a matching endpoint gives a piecewise-simple walk
for the concatenated graph list. -/
theorem IsPiecewiseSimpleWalk.append {Gs₁ Gs₂ : List (Digraph P)} {l₁ l₂ : List P}
    {v : P} (h₁ : IsPiecewiseSimpleWalk Gs₁ l₁) (h₂ : IsPiecewiseSimpleWalk Gs₂ l₂)
    (hlast : l₁.getLast? = some v) (hhead : l₂.head? = some v) :
    IsPiecewiseSimpleWalk (Gs₁ ++ Gs₂) (l₁ ++ l₂.tail) := by
  induction h₁ generalizing v with
  | nil w =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    cases l₂ with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simpa using h₂
  | cons hp hq hmatch ih =>
    rename_i G Gs u w p q
    have hqne : q ≠ [] := hq.ne_nil
    obtain ⟨q₀, qs, hqeq⟩ := List.exists_cons_of_ne_nil hqne
    have hq0 : q₀ = w := by simpa [hqeq] using hmatch
    subst hq0
    have hqlast : (q₀ :: qs).getLast? = some v := by
      rw [hqeq] at hlast
      cases qs with
      | nil =>
        have hpl : p.getLast? = some q₀ := hp.2.2.1
        simp only [List.tail_cons, List.append_nil] at hlast
        rw [hpl] at hlast
        simpa using hlast
      | cons q₁ qs' =>
        simp only [List.tail_cons] at hlast
        rw [List.getLast?_append_of_ne_nil p (List.cons_ne_nil q₁ qs')] at hlast
        simpa using hlast
    have hrec := ih (hqeq ▸ hqlast) hhead
    have hhead_rec : (q ++ l₂.tail).head? = some q₀ := by
      simp [hqeq]
    have hassoc : (p ++ q.tail) ++ l₂.tail = p ++ (q ++ l₂.tail).tail := by
      simp [hqeq, List.append_assoc]
    rw [List.cons_append, hassoc]
    exact IsPiecewiseSimpleWalk.cons hp hrec hhead_rec

/-- Every consecutive pair in a simple path consists of distinct vertices. -/
private theorem isChain_ne_of_nodup {l : List P} (hnd : l.Nodup) : l.IsChain (· ≠ ·) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons]
      exact ⟨fun hab ↦ hnd.1 (hab ▸ List.mem_cons_self), ih hnd.2⟩

/-- Every consecutive pair in a piecewise-simple walk consists of distinct vertices. -/
theorem IsPiecewiseSimpleWalk.isChain_ne {Gs : List (Digraph P)} {l : List P}
    (h : IsPiecewiseSimpleWalk Gs l) : l.IsChain (· ≠ ·) := by
  induction h with
  | nil v => exact List.isChain_singleton v
  | cons hp hq hmatch ih =>
    rename_i G Gs u v p q
    have hpne : p.IsChain (· ≠ ·) := isChain_ne_of_nodup hp.1
    cases q with
    | nil => simp at hmatch
    | cons q₀ qs =>
      simp only [List.head?_cons, Option.some.injEq] at hmatch
      subst hmatch
      cases qs with
      | nil => simpa using hpne
      | cons q₁ qs' =>
        rw [List.isChain_cons_cons] at ih
        simp only [List.tail_cons]
        rw [List.isChain_append]
        refine ⟨hpne, ih.2, fun x hx y hy ↦ ?_⟩
        have hxv : x = q₀ := Option.some.inj (hx.symm.trans hp.2.2.1)
        have hyq : y = q₁ := Option.some.inj hy.symm
        subst hxv hyq
        exact ih.1

/-- Every edge of a piecewise-simple walk for `Gs` belongs to `U` when `∀ G ∈ Gs, G ≤ U`. -/
theorem IsPiecewiseSimpleWalk.isChain_adj_sup {Gs : List (Digraph P)} {l : List P}
    {U : Digraph P} (hU : ∀ G ∈ Gs, G ≤ U) (h : IsPiecewiseSimpleWalk Gs l) :
    l.IsChain U.Adj := by
  induction h with
  | nil v => exact List.isChain_singleton v
  | cons hp hq hmatch ih =>
    rename_i G Gs u v p q
    have hGU : G ≤ U := hU G List.mem_cons_self
    have hpU : p.IsChain U.Adj := hp.2.2.2.imp fun _ _ hadj ↦ hGU hadj
    have hqU : q.IsChain U.Adj := ih fun G' hG' ↦ hU G' (List.mem_cons_of_mem _ hG')
    cases q with
    | nil => simp at hmatch
    | cons q₀ qs =>
      simp only [List.head?_cons, Option.some.injEq] at hmatch
      subst hmatch
      cases qs with
      | nil => simpa using hpU
      | cons q₁ qs' =>
        rw [List.isChain_cons_cons] at hqU
        simp only [List.tail_cons]
        rw [List.isChain_append]
        refine ⟨hpU, hqU.2, fun x hx y hy ↦ ?_⟩
        have hxv : x = q₀ := Option.some.inj (hx.symm.trans hp.2.2.1)
        have hyq : y = q₁ := Option.some.inj hy.symm
        subst hxv hyq
        exact hqU.1

/-- A finite sequence `Gs` is a finite network abstraction of `F` (`def:finnetabs`,
`main.tex:269-277`, with piecewise-simple walks) iff every graph in `Gs` is a static network
abstraction of `F` and every piecewise-simple walk for `Gs` has a causal realization in `F`. -/
def IsFiniteNetworkAbstraction (F : DiscreteFragment P T) (Gs : List (Digraph P)) : Prop :=
  (∀ G ∈ Gs, IsStaticNetworkAbstraction F G) ∧
    ∀ l, IsPiecewiseSimpleWalk Gs l → HasCausalChain F l

theorem isFiniteNetworkAbstraction_iff (F : DiscreteFragment P T) (Gs : List (Digraph P)) :
    IsFiniteNetworkAbstraction F Gs ↔
      (∀ G ∈ Gs, IsStaticNetworkAbstraction F G) ∧
        ∀ l, IsPiecewiseSimpleWalk Gs l → HasCausalChain F l :=
  Iff.rfl

/-- An infinite graph sequence `Gseq` is a dynamic network abstraction of `F` (`def:dynnetabs`,
`main.tex:281-283`) iff every finite prefix of `Gseq` is a finite network abstraction of `F`. -/
def IsDynamicNetworkAbstraction (F : DiscreteFragment P T) (Gseq : ℕ → Digraph P) : Prop :=
  ∀ k : ℕ, IsFiniteNetworkAbstraction F (List.ofFn (fun i : Fin k ↦ Gseq i))

theorem isDynamicNetworkAbstraction_iff (F : DiscreteFragment P T) (Gseq : ℕ → Digraph P) :
    IsDynamicNetworkAbstraction F Gseq ↔
      ∀ k : ℕ, IsFiniteNetworkAbstraction F (List.ofFn (fun i : Fin k ↦ Gseq i)) :=
  Iff.rfl

/-- Every graph `Gseq k` in a dynamic network abstraction is a static network abstraction of `F`. -/
theorem IsDynamicNetworkAbstraction.isStaticNetworkAbstraction {F : DiscreteFragment P T}
    {Gseq : ℕ → Digraph P} (h : IsDynamicNetworkAbstraction F Gseq) (k : ℕ) :
    IsStaticNetworkAbstraction F (Gseq k) :=
  (h (k + 1)).1 (Gseq k) (List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)

/-- Subsequence closure: inserting an arbitrary graph preserves piecewise-simple walks by taking
a trivial 0-edge path at the inserted position. -/
theorem IsPiecewiseSimpleWalk.of_sublist {Gs₁ Gs₂ : List (Digraph P)} (hsub : Gs₁.Sublist Gs₂)
    {l : List P} (hl : IsPiecewiseSimpleWalk Gs₁ l) : IsPiecewiseSimpleWalk Gs₂ l := by
  induction hsub generalizing l with
  | slnil => exact hl
  | cons G _ ih =>
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hl.ne_nil
    have htriv : G.IsDipath v v [v] := ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩
    simpa using IsPiecewiseSimpleWalk.cons htriv (ih hl) rfl
  | cons_cons G _ ih =>
    cases hl with
    | cons hp hq hmatch => exact IsPiecewiseSimpleWalk.cons hp (ih hq) hmatch

/-- Any finite subsequence of a finite network abstraction is a finite network abstraction. -/
theorem IsFiniteNetworkAbstraction.of_sublist {F : DiscreteFragment P T}
    {Gs₁ Gs₂ : List (Digraph P)} (hsub : Gs₁.Sublist Gs₂)
    (h₂ : IsFiniteNetworkAbstraction F Gs₂) : IsFiniteNetworkAbstraction F Gs₁ :=
  ⟨fun G hG ↦ h₂.1 G (hsub.subset hG), fun l hl ↦ h₂.2 l (hl.of_sublist hsub)⟩

/-- Helper: a strictly increasing function `Fin m → Fin n` yields a sublist of `List.finRange n`. -/
private theorem ofFn_sublist_finRange {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) :
    (List.ofFn f).Sublist (List.finRange n) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m' => exact (f ⟨0, Nat.zero_lt_succ m'⟩).elim0
  | succ n ih =>
    rw [List.finRange_succ_last]
    cases m with
    | zero => simp
    | succ m' =>
      by_cases hlast : f (Fin.last m') = Fin.last n
      · have hcast : ∀ i : Fin m', (f i.castSucc).1 < n := fun i ↦ by
          have hlt := hf (Fin.castSucc_lt_last i)
          rw [hlast] at hlt
          exact hlt
        let g : Fin m' → Fin n := fun i ↦ ⟨(f i.castSucc).1, hcast i⟩
        have hg : StrictMono g := fun i j hij ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have hsub := (ih hg).map Fin.castSucc
        have hEq : List.ofFn f = (List.ofFn g).map Fin.castSucc ++ [Fin.last n] := by
          rw [List.ofFn_succ', List.concat_eq_append, List.map_ofFn, hlast]
          rfl
        rw [hEq]
        exact hsub.append (List.Sublist.refl [Fin.last n])
      · have hcast : ∀ i : Fin (m' + 1), (f i).1 < n := fun i ↦ by
          have hle : (f i).1 ≤ (f (Fin.last m')).1 := by
            rcases eq_or_lt_of_le (Fin.le_last i) with heq | hlt
            · rw [heq]
            · exact le_of_lt (hf hlt)
          have hne : (f (Fin.last m')).1 ≠ n := fun h ↦ hlast (Fin.ext h)
          omega
        let g : Fin (m' + 1) → Fin n := fun i ↦ ⟨(f i).1, hcast i⟩
        have hg : StrictMono g := fun i j hij ↦ hf hij
        have hsub := (ih hg).map Fin.castSucc
        have hEq : List.ofFn f = (List.ofFn g).map Fin.castSucc := by
          rw [List.map_ofFn]
          rfl
        rw [hEq]
        exact hsub.trans (List.sublist_append_left _ _)

/-- If consecutive vertices of a nonempty list `l` are distinct and each edge `(l[i], l[i+1])`
lies in `Gs[f i]` for a strictly increasing index map `f`, then `l` is a piecewise-simple walk
for `Gs`. -/
theorem isPiecewiseSimpleWalk_of_strictMono_edges {l : List P} (hl : l ≠ [])
    (hne : l.IsChain (· ≠ ·)) {Gs : List (Digraph P)}
    {f : Fin (l.length - 1) → Fin Gs.length} (hf : StrictMono f)
    (hadj : ∀ i : Fin (l.length - 1),
      (Gs[(f i).1]).Adj (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega))) :
    IsPiecewiseSimpleWalk Gs l := by
  have hsub : (List.ofFn (fun i : Fin (l.length - 1) ↦ Gs[(f i).1])).Sublist Gs := by
    have hmap : List.ofFn (fun i : Fin (l.length - 1) ↦ Gs[(f i).1]) =
        (List.ofFn f).map (fun j : Fin Gs.length ↦ Gs[j.1]) := by
      rw [List.map_ofFn]
      rfl
    have hGs : (List.finRange Gs.length).map (fun j : Fin Gs.length ↦ Gs[j.1]) = Gs := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp
    rw [hmap]
    have hsub' := (ofFn_sublist_finRange hf).map (fun j : Fin Gs.length ↦ Gs[j.1])
    rw [hGs] at hsub'
    exact hsub'
  refine IsPiecewiseSimpleWalk.of_sublist hsub ?_
  clear hsub hf
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil => simpa using IsPiecewiseSimpleWalk.nil a
    | cons b bs =>
      rw [List.isChain_cons_cons] at hne
      have hab : a ≠ b := hne.1
      have hadj0 : (Gs[(f ⟨0, by simp⟩).1]).Adj a b := hadj ⟨0, by simp⟩
      have hdipath : (Gs[(f ⟨0, by simp⟩).1]).IsDipath a b [a, b] :=
        ⟨by simp [hab], rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj0, List.isChain_singleton b⟩⟩
      have htail := ih (List.cons_ne_nil b bs) hne.2
        (f := fun i : Fin ((b :: bs).length - 1) ↦ f ⟨i.1 + 1, by simp⟩)
        (fun i ↦ hadj ⟨i.1 + 1, by simp⟩)
      have hofFn : List.ofFn (fun i : Fin ((a :: b :: bs).length - 1) ↦ Gs[(f i).1]) =
          Gs[(f ⟨0, by simp⟩).1] ::
            List.ofFn (fun i : Fin ((b :: bs).length - 1) ↦
              Gs[(f ⟨i.1 + 1, by simp⟩).1]) := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          cases i with
          | zero => simp
          | succ j => simp
      rw [hofFn]
      simpa using IsPiecewiseSimpleWalk.cons hdipath htail rfl

/-- **Graph Compressor (`rem:graphcompressor`, `main.tex:285-287`)**:
If finitely many graphs `{G j | j : ι}` all repeat infinitely often in a dynamic network
abstraction `Gseq` of `F`, then `(⨆ j, G j)^ω` is a dynamic network abstraction of `F`. -/
theorem isDynamicNetworkAbstraction_const_iSup_of_frequently
    {F : DiscreteFragment P T} {Gseq : ℕ → Digraph P}
    (hGseq : IsDynamicNetworkAbstraction F Gseq)
    {ι : Type*} (G : ι → Digraph P)
    (hfreq : ∀ j : ι, ∀ N : ℕ, ∃ n ≥ N, Gseq n = G j) :
    IsDynamicNetworkAbstraction F (fun _ ↦ ⨆ j, G j) := by
  have hwalk : ∀ l : List P, l ≠ [] → l.IsChain (· ≠ ·) →
      l.IsChain (⨆ j, G j).Adj → HasCausalChain F l := by
    intro l hne hchain_ne hchain_adj
    have hex : ∀ m : ℕ, (hm : m ≤ l.length - 1) →
        ∃ (f : Fin m → ℕ), StrictMono f ∧
          ∀ i : Fin m, (Gseq (f i)).Adj (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨f, hfmono, hfadj⟩ := ih (by omega)
        have hstep : (⨆ j, G j).Adj (l[m]'(by omega)) (l[m + 1]'(by omega)) :=
          List.isChain_iff_getElem.mp hchain_adj m (by omega)
        rw [Digraph.iSup_adj] at hstep
        obtain ⟨j, hj⟩ := hstep
        let bound : ℕ := if hm0 : m = 0 then 0 else f ⟨m - 1, by omega⟩ + 1
        obtain ⟨n, hn, hGn⟩ := hfreq j bound
        let f' : Fin (m + 1) → ℕ := fun i ↦ if hi : i.1 < m then f ⟨i.1, hi⟩ else n
        refine ⟨f', ?_, ?_⟩
        · intro a b hab
          have hab' : a.1 < b.1 := hab
          have ha : a.1 < m := by omega
          by_cases hb : b.1 < m
          · simp only [f', ha, hb, ↓reduceDIte]
            exact hfmono (Fin.mk_lt_mk.mpr hab')
          · simp only [f', ha, hb, ↓reduceDIte]
            have hm0 : m ≠ 0 := by omega
            have hle : f ⟨a.1, ha⟩ ≤ f ⟨m - 1, by omega⟩ :=
              hfmono.monotone (Fin.le_def.mpr (show a.1 ≤ m - 1 by omega))
            have hbd : bound = f ⟨m - 1, by omega⟩ + 1 := by simp [bound, hm0]
            omega
        · intro i
          by_cases hi : i.1 < m
          · simp only [f', hi, ↓reduceDIte]
            exact hfadj ⟨i.1, hi⟩
          · have him : i.1 = m := by omega
            simp only [f', hi, ↓reduceDIte, hGn]
            have h1 : l[i.1]'(by omega) = l[m]'(by omega) := by congr 1
            have h2 : l[i.1 + 1]'(by omega) = l[m + 1]'(by omega) := by congr 1; omega
            rw [h1, h2]
            exact hj
    obtain ⟨f, hfmono, hfadj⟩ := hex (l.length - 1) (le_refl _)
    let N : ℕ := if h0 : l.length - 1 = 0 then 0 else f ⟨l.length - 2, by omega⟩ + 1
    have hfin := hGseq N
    have hltN : ∀ i : Fin (l.length - 1), f i < N := fun i ↦ by
      have hi2 : i.1 < l.length - 1 := i.2
      have h0 : l.length - 1 ≠ 0 := by omega
      have hN : N = f ⟨l.length - 2, by omega⟩ + 1 := by simp [N, h0]
      have hle : f i ≤ f ⟨l.length - 2, by omega⟩ :=
        hfmono.monotone (Fin.le_def.mpr (show i.1 ≤ l.length - 2 by omega))
      omega
    let fFin : Fin (l.length - 1) → Fin (List.ofFn (fun k : Fin N ↦ Gseq k)).length :=
      fun i ↦ ⟨f i, by simp [hltN i]⟩
    have hfFinMono : StrictMono fFin := fun i j hij ↦ Fin.mk_lt_mk.mpr (hfmono hij)
    have hpw : IsPiecewiseSimpleWalk (List.ofFn (fun k : Fin N ↦ Gseq k)) l :=
      isPiecewiseSimpleWalk_of_strictMono_edges hne hchain_ne hfFinMono (fun i ↦ by
        simpa [fFin] using hfadj i)
    exact hfin.2 l hpw
  intro k
  refine ⟨fun G' hG' u v p hp ↦ ?_, fun l hl ↦ ?_⟩
  · have hEq : G' = ⨆ j, G j := by
      simp only [List.mem_ofFn] at hG'
      obtain ⟨_, rfl⟩ := hG'
      rfl
    subst hEq
    have hpne : p ≠ [] := fun hnil ↦ by
      have hh := hp.2.1
      simp [hnil] at hh
    exact hwalk p hpne (isChain_ne_of_nodup hp.1) hp.2.2.2
  · refine hwalk l hl.ne_nil hl.isChain_ne (hl.isChain_adj_sup ?_)
    intro G' hG'
    simp only [List.mem_ofFn] at hG'
    obtain ⟨_, rfl⟩ := hG'
    exact le_refl _

/-! #### Zeno-free suffix lemma, infinitely-often digraph `G_∞`, and periodic `G^ω` fragments -/

/-- Along any causal chain on `ℕ`, timestamps increase by at least `1` at every step, so
index `i ≥ t₀ + 1` necessarily has timestamp strictly greater than `t₀`. -/
theorem timestamp_gt_of_index_ge (F : DiscreteFragment P ℕ) (t₀ : ℕ)
    {l : List P} {ts : Fin (l.length - 1) → ℕ}
    (hlt : ∀ (i : Fin (l.length - 1)) (hi : i.1 + 1 < l.length - 1),
      F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ))
    (i : Fin (l.length - 1)) (hi : t₀ + 1 ≤ i.1) :
    t₀ < ts i := by
  have hle : ∀ (k : ℕ) (hk : k < l.length - 1), k ≤ ts ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < l.length - 1 := by omega
      have h1 := ih hk'
      have hdel := F.schedule.lt_deliver (l[k]'(by omega)) (l[k + 1]'(by omega)) (ts ⟨k, hk'⟩)
      have hstep := hlt ⟨k, hk'⟩ hk
      have hlt2 : ((ts ⟨k, hk'⟩ : ℕ) : WithTop ℕ) < ((ts ⟨k + 1, hk⟩ : ℕ) : WithTop ℕ) :=
        hdel.trans hstep
      have hnat : ts ⟨k, hk'⟩ < ts ⟨k + 1, hk⟩ := WithTop.coe_lt_coe.mp hlt2
      omega
  have := hle i.1 i.2
  simp only [Fin.eta] at this
  omega

/-- **Zeno-free suffix lemma on `ℕ`**: If `Gseq` is a dynamic network abstraction of `F` on `ℕ`
and every vertex has at least one non-loop incoming edge in each `Gseq i`, then for every time
cutoff `t₀ : ℕ`, the shifted tail `i ↦ Gseq (t₀ + 1 + i)` is a dynamic network abstraction of
`F.after t₀`. -/
theorem isDynamicNetworkAbstraction_shift_after
    {F : DiscreteFragment P ℕ} {Gseq : ℕ → Digraph P}
    (hGseq : IsDynamicNetworkAbstraction F Gseq)
    (hin : ∀ n : ℕ, ∀ v : P, ∃ u : P, u ≠ v ∧ (Gseq n).Adj u v)
    (t₀ : ℕ) :
    IsDynamicNetworkAbstraction (F.after t₀) (fun i ↦ Gseq (t₀ + 1 + i)) := by
  let shift : ℕ := t₀ + 1
  have hprefix : ∀ (m : ℕ) (v : P),
      ∃ l : List P, IsPiecewiseSimpleWalk (List.ofFn (fun i : Fin m ↦ Gseq i)) l ∧
        l.length = m + 1 ∧ l.getLast? = some v := by
    intro m
    induction m with
    | zero =>
      intro v
      exact ⟨[v], IsPiecewiseSimpleWalk.nil v, rfl, rfl⟩
    | succ m ih =>
      intro v
      obtain ⟨u, huv, hadj⟩ := hin m v
      obtain ⟨l, hl, hlen, hlast⟩ := ih u
      have hdipath : (Gseq m).IsDipath u v [u, v] :=
        ⟨by simp [huv], rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton v⟩⟩
      have hsingle : IsPiecewiseSimpleWalk [Gseq m] [u, v] :=
        isPiecewiseSimpleWalk_singleton_iff.mpr ⟨u, v, hdipath⟩
      have hwalk := hl.append hsingle hlast rfl
      have hofFn : List.ofFn (fun i : Fin (m + 1) ↦ Gseq i) =
          List.ofFn (fun i : Fin m ↦ Gseq i) ++ [Gseq m] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hofFn]
      refine ⟨l ++ [u, v].tail, hwalk, ?_, ?_⟩
      · simp [hlen]
      · simp
  have htailWalk : ∀ (k : ℕ) (q : List P),
      IsPiecewiseSimpleWalk (List.ofFn (fun i : Fin k ↦ Gseq (shift + i))) q →
      HasCausalChain (F.after t₀) q := by
    intro k q hq
    obtain ⟨v, vs, hqeq⟩ := List.exists_cons_of_ne_nil hq.ne_nil
    obtain ⟨p, hp, hplen, hplast⟩ := hprefix shift v
    have hcomb : IsPiecewiseSimpleWalk
        (List.ofFn (fun i : Fin (shift + k) ↦ Gseq i)) (p ++ q.tail) := by
      have hsplit : List.ofFn (fun i : Fin (shift + k) ↦ Gseq i) =
          List.ofFn (fun i : Fin shift ↦ Gseq i) ++
            List.ofFn (fun i : Fin k ↦ Gseq (shift + i)) := by
        apply List.ext_getElem
        · simp [shift]
          omega
        · intro i hi₁ hi₂
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · congr 1
            omega
      rw [hsplit]
      exact hp.append hq hplast (by simp [hqeq])
    obtain ⟨ts, hmem, hlt, hfin⟩ := (hGseq (shift + k)).2 (p ++ q.tail) hcomb
    have hq1 : 1 ≤ q.length := by simp [hqeq]
    have hlen_comb : (p ++ q.tail).length = shift + q.length := by
      simp [hplen, hqeq]
      omega
    have hget_shift : ∀ (j : ℕ) (hj : j < q.length),
        (p ++ q.tail)[shift + j]'(by omega) = q[j]'hj := by
      intro j hj
      cases j with
      | zero =>
        rw [List.getElem_append_left (by omega)]
        have hlast_p : p[shift]'(by omega) = v := by
          have hpne : p ≠ [] := hp.ne_nil
          have h1 := List.getLast?_eq_some_getLast hpne
          rw [hplast] at h1
          have hgv := Option.some.inj h1
          rw [hgv, List.getLast_eq_getElem]
          congr 1
          omega
        simp [hqeq, hlast_p]
      | succ j' =>
        rw [List.getElem_append_right (by omega)]
        have hidx : shift + (j' + 1) - p.length = j' := by omega
        simp [hqeq, hidx]
    refine ⟨fun i ↦ ts ⟨shift + i.1, by omega⟩, fun i ↦ ?_, fun i hi ↦ ?_, fun h0 ↦ ?_⟩
    · have hgt := timestamp_gt_of_index_ge F t₀ hlt ⟨shift + i.1, by omega⟩
        (show t₀ + 1 ≤ shift + i.1 by omega)
      have hmi := hmem ⟨shift + i.1, by omega⟩
      have h1 := hget_shift i.1 (by omega)
      have h2' : (p ++ q.tail)[shift + i.1 + 1]'(by omega) = q[i.1 + 1]'(by omega) := by
        simpa [Nat.add_assoc] using hget_shift (i.1 + 1) (by omega)
      rw [h1, h2'] at hmi
      exact ⟨hmi, hgt⟩
    · have hstep := hlt ⟨shift + i.1, by omega⟩ (show shift + i.1 + 1 < (p ++ q.tail).length - 1
        by omega)
      have h1 := hget_shift i.1 (by omega)
      have h2' : (p ++ q.tail)[shift + i.1 + 1]'(by omega) = q[i.1 + 1]'(by omega) := by
        simpa [Nat.add_assoc] using hget_shift (i.1 + 1) (by omega)
      rw [h1, h2'] at hstep
      have hidx : (⟨shift + i.1 + 1, by omega⟩ : Fin ((p ++ q.tail).length - 1)) =
          ⟨shift + (i.1 + 1), by omega⟩ := Fin.ext (show shift + i.1 + 1 = shift + (i.1 + 1)
        by omega)
      rw [hidx] at hstep
      exact hstep
    · have hfinal := hfin (by omega)
      have h1 : (p ++ q.tail)[(p ++ q.tail).length - 2]'(by omega) =
          q[q.length - 2]'(by omega) := by
        have h0' := hget_shift (q.length - 2) (by omega)
        have hcongr : (p ++ q.tail)[(p ++ q.tail).length - 2]'(by omega) =
            (p ++ q.tail)[shift + (q.length - 2)]'(by omega) := by congr 1; omega
        exact hcongr.trans h0'
      have h2 : (p ++ q.tail)[(p ++ q.tail).length - 1]'(by omega) =
          q[q.length - 1]'(by omega) := by
        have h0' := hget_shift (q.length - 1) (by omega)
        have hcongr : (p ++ q.tail)[(p ++ q.tail).length - 1]'(by omega) =
            (p ++ q.tail)[shift + (q.length - 1)]'(by omega) := by congr 1; omega
        exact hcongr.trans h0'
      have hidx : (⟨(p ++ q.tail).length - 2, by omega⟩ : Fin ((p ++ q.tail).length - 1)) =
          ⟨shift + (q.length - 2), by omega⟩ :=
        Fin.ext (show (p ++ q.tail).length - 2 = shift + (q.length - 2) by omega)
      rw [h1, h2, hidx] at hfinal
      exact hfinal
  intro k
  refine ⟨fun G' hG' u v p hp ↦ ?_, fun l hl ↦ htailWalk k l hl⟩
  simp only [List.mem_ofFn] at hG'
  obtain ⟨j, rfl⟩ := hG'
  have hsub : [Gseq (shift + j.1)].Sublist (List.ofFn (fun i : Fin k ↦ Gseq (shift + i))) := by
    rw [List.singleton_sublist]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact htailWalk k p ((isPiecewiseSimpleWalk_singleton_iff.mpr ⟨u, v, hp⟩).of_sublist hsub)

/-- The digraph `G_∞(F)` of edges `(u, v)` (`u ≠ v`) delivered infinitely often (at arbitrarily
large send times) in a discrete fragment `F` over `ℕ`. -/
def infOftenDigraph (F : DiscreteFragment P ℕ) : Digraph P where
  Adj u v := u ≠ v ∧ ∀ N : ℕ, ∃ t ≥ N, (u, v, t) ∈ F.domain ∧ F.schedule.deliver u v t < ⊤

theorem infOftenDigraph_adj_iff (F : DiscreteFragment P ℕ) (u v : P) :
    (infOftenDigraph F).Adj u v ↔
      u ≠ v ∧ ∀ N : ℕ, ∃ t ≥ N, (u, v, t) ∈ F.domain ∧ F.schedule.deliver u v t < ⊤ :=
  Iff.rfl

/-- `(infOftenDigraph F)^ω` is always a dynamic network abstraction of `F`. -/
theorem isDynamicNetworkAbstraction_infOftenDigraph (F : DiscreteFragment P ℕ) :
    IsDynamicNetworkAbstraction F (fun _ ↦ infOftenDigraph F) := by
  have hwalk : ∀ l : List P, l.IsChain (infOftenDigraph F).Adj → HasCausalChain F l := by
    intro l hchain
    have hgreed : ∀ m : ℕ, (hm : m ≤ l.length - 1) →
        ∃ (ts : Fin m → ℕ),
          (∀ i : Fin m, (l[i.1]'(by omega), l[i.1 + 1]'(by omega), ts i) ∈ F.domain) ∧
          (∀ (i : Fin m) (hi : i.1 + 1 < m),
            F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (ts i) <
              (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ)) ∧
          (∀ i : Fin m,
            F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) (ts i) < ⊤) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i _ ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨ts, hmem, hlt, hfin⟩ := ih (by omega)
        have hadj : (infOftenDigraph F).Adj (l[m]'(by omega)) (l[m + 1]'(by omega)) :=
          List.isChain_iff_getElem.mp hchain m (by omega)
        let bound : ℕ :=
          if hm0 : m = 0 then 0
          else
            match F.schedule.deliver (l[m - 1]'(by omega)) (l[m]'(by omega))
                (ts ⟨m - 1, by omega⟩) with
            | ⊤ => 0
            | (d : ℕ) => d + 1
        obtain ⟨tlast, htlast, htmem, htfin⟩ := hadj.2 bound
        let ts' : Fin (m + 1) → ℕ := fun i ↦ if hi : i.1 < m then ts ⟨i.1, hi⟩ else tlast
        refine ⟨ts', ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.1 < m
          · simp only [ts', hi, ↓reduceDIte]
            exact hmem ⟨i.1, hi⟩
          · have him : i.1 = m := by omega
            simp only [ts', hi, ↓reduceDIte]
            have h1 : l[i.1]'(by omega) = l[m]'(by omega) := by congr 1
            have h2 : l[i.1 + 1]'(by omega) = l[m + 1]'(by omega) := by congr 1; omega
            rw [h1, h2]
            exact htmem
        · intro i hi
          have hi_lt : i.1 < m := by omega
          by_cases hsucc : i.1 + 1 < m
          · simp only [ts', hi_lt, hsucc, ↓reduceDIte]
            exact hlt ⟨i.1, hi_lt⟩ hsucc
          · have him : i.1 = m - 1 := by omega
            have hm0 : m ≠ 0 := by omega
            simp only [ts', hi_lt, hsucc, ↓reduceDIte]
            have hltTop := hfin ⟨i.1, hi_lt⟩
            cases hdel : F.schedule.deliver (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega))
                (ts ⟨i.1, hi_lt⟩) with
            | top => exact absurd hdel (ne_of_lt hltTop)
            | coe d =>
              have hbd : bound = d + 1 := by
                simp only [bound, hm0, ↓reduceDIte]
                have h1 : l[i.1]'(by omega) = l[m - 1]'(by omega) := by congr 1
                have h2 : l[i.1 + 1]'(by omega) = l[m]'(by omega) := by congr 1; omega
                have h3 : (⟨i.1, hi_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext him
                rw [← h1, ← h2, ← h3, hdel]
              exact WithTop.coe_lt_coe.mpr (show d < tlast by omega)
        · intro i
          by_cases hi : i.1 < m
          · simp only [ts', hi, ↓reduceDIte]
            exact hfin ⟨i.1, hi⟩
          · have him : i.1 = m := by omega
            simp only [ts', hi, ↓reduceDIte]
            have h1 : l[i.1]'(by omega) = l[m]'(by omega) := by congr 1
            have h2 : l[i.1 + 1]'(by omega) = l[m + 1]'(by omega) := by congr 1; omega
            rw [h1, h2]
            exact htfin
    obtain ⟨ts, hmem, hlt, hfin⟩ := hgreed (l.length - 1) (le_refl _)
    exact ⟨ts, hmem, hlt, fun h0 ↦ by
      have hf := hfin ⟨l.length - 2, by omega⟩
      have hidx : l.length - 2 + 1 = l.length - 1 := by omega
      simpa [hidx] using hf⟩
  intro k
  refine ⟨fun G' hG' u v p hp ↦ ?_, fun l hl ↦ ?_⟩
  · simp only [List.mem_ofFn] at hG'
    obtain ⟨_, rfl⟩ := hG'
    exact hwalk p hp.2.2.2
  · refine hwalk l (hl.isChain_adj_sup ?_)
    intro G' hG'
    simp only [List.mem_ofFn] at hG'
    obtain ⟨_, rfl⟩ := hG'
    exact le_refl _

/-- On a finite process type `P`, there exists a finite cutoff time `T* : ℕ` after which **only**
edges of `infOftenDigraph F` (or self-loops) are ever delivered in `F`. -/
theorem exists_cutoff_infOftenDigraph [Finite P] (F : DiscreteFragment P ℕ) :
    ∃ Tstar : ℕ, ∀ u v t, u ≠ v → Tstar ≤ t →
      (u, v, t) ∈ F.domain → F.schedule.deliver u v t < ⊤ →
      (infOftenDigraph F).Adj u v := by
  classical
  have := Fintype.ofFinite P
  have hbound : ∀ p : P × P, ∃ N : ℕ, p.1 ≠ p.2 → ¬ (infOftenDigraph F).Adj p.1 p.2 →
      ∀ t ≥ N, (p.1, p.2, t) ∈ F.domain → ¬ (F.schedule.deliver p.1 p.2 t < ⊤) := by
    intro ⟨u, v⟩
    by_cases huv : u = v
    · exact ⟨0, fun h ↦ absurd huv h⟩
    · by_cases hadj : (infOftenDigraph F).Adj u v
      · exact ⟨0, fun _ h ↦ absurd hadj h⟩
      · simp only [infOftenDigraph, huv, ne_eq, not_false_eq_true, true_and, not_forall,
          not_exists, not_and] at hadj
        obtain ⟨N, hN⟩ := hadj
        exact ⟨N, fun _ _ t ht hmem ↦ hN t ht hmem⟩
  choose bound hbound using hbound
  refine ⟨Finset.univ.sup bound, fun u v t huv ht hmem hfin ↦ ?_⟩
  by_contra hnot
  have hle : bound (u, v) ≤ Finset.univ.sup bound := Finset.le_sup (Finset.mem_univ (u, v))
  exact hbound (u, v) huv hnot t (hle.trans ht) hmem hfin

/-- The periodic discrete fragment realizing `G^ω` on `ℕ`: every arc `(u, v)` of `G` is sent at
every tick `t : ℕ` and delivered at `t + 1`; non-arcs are never delivered (`⊤`). -/
noncomputable def periodicFragment [Countable P] (G : Digraph P) : DiscreteFragment P ℕ where
  schedule :=
    { deliver := fun u v t ↦
        have := Classical.propDecidable (G.Adj u v)
        if G.Adj u v then ((t + 1 : ℕ) : WithTop ℕ) else ⊤
      lt_deliver := fun u v (t : ℕ) ↦ by
        split_ifs
        · exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)
        · exact WithTop.coe_lt_top t }
  domain := {e | G.Adj e.1 e.2.1}
  countable := Set.to_countable _

theorem periodicFragment_mem_domain_iff [Countable P] (G : Digraph P) (u v : P) (t : ℕ) :
    (u, v, t) ∈ (periodicFragment G).domain ↔ G.Adj u v :=
  Iff.rfl

theorem periodicFragment_deliver_of_adj [Countable P] {G : Digraph P} {u v : P}
    (hadj : G.Adj u v) (t : ℕ) :
    (periodicFragment G).schedule.deliver u v t = ((t + 1 : ℕ) : WithTop ℕ) := by
  simp only [periodicFragment, hadj, ↓reduceIte]
  rfl

/-- For `periodicFragment G`, `G^ω` is a dynamic network abstraction. -/
theorem isDynamicNetworkAbstraction_periodicFragment [Countable P] (G : Digraph P) :
    IsDynamicNetworkAbstraction (periodicFragment G) (fun _ ↦ G) := by
  have hwalk : ∀ l : List P, l.IsChain G.Adj → HasCausalChain (periodicFragment G) l := by
    intro l hchain
    refine ⟨fun i ↦ 2 * i.1, fun i ↦ ?_, fun i hi ↦ ?_, fun h0 ↦ ?_⟩
    · exact List.isChain_iff_getElem.mp hchain i.1 (by omega)
    · have hadj : G.Adj (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) :=
        List.isChain_iff_getElem.mp hchain i.1 (by omega)
      simp only [periodicFragment, hadj, ↓reduceIte]
      exact WithTop.coe_lt_coe.mpr (show 2 * i.1 + 1 < 2 * (i.1 + 1) by omega)
    · have hadj0 : G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 2 + 1]'(by omega)) :=
        List.isChain_iff_getElem.mp hchain (l.length - 2) (by omega)
      have hidx : l.length - 2 + 1 = l.length - 1 := by omega
      have hadj : G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
        simpa [hidx] using hadj0
      simp only [periodicFragment, hadj, ↓reduceIte]
      exact WithTop.coe_lt_top _
  intro k
  refine ⟨fun G' hG' u v p hp ↦ ?_, fun l hl ↦ ?_⟩
  · simp only [List.mem_ofFn] at hG'
    obtain ⟨_, rfl⟩ := hG'
    exact hwalk p hp.2.2.2
  · refine hwalk l (hl.isChain_adj_sup ?_)
    intro G' hG'
    simp only [List.mem_ofFn] at hG'
    obtain ⟨_, rfl⟩ := hG'
    exact le_refl _

/-- Every static network abstraction `H` of `periodicFragment G` satisfies `H.Adj u v → G.Adj u v`
for all `u ≠ v`. -/
theorem adj_of_isStaticNetworkAbstraction_periodicFragment [Countable P] {G H : Digraph P}
    (hH : IsStaticNetworkAbstraction (periodicFragment G) H) {u v : P} (huv : u ≠ v)
    (hadj : H.Adj u v) : G.Adj u v := by
  obtain ⟨_, hmem, -⟩ := hH.exists_delivered_of_adj huv hadj
  exact hmem

/-! ### Event graphs and communication abstractions (`def:eventgraph`, `def:commabs`) -/

/-- The event graph `G_E` (`def:eventgraph`, `main.tex:291-293`) consists solely of self-loops
`(p, p)` for processes `p ∈ S_E`. -/
def eventGraph (S : Set P) : Digraph P where
  Adj u v := u = v ∧ u ∈ S

@[simp]
theorem eventGraph_adj (S : Set P) (u v : P) :
    (eventGraph S).Adj u v ↔ u = v ∧ u ∈ S := by
  rfl

/-- One step in a communication abstraction sequence (`def:commabs`, `main.tex:295-304`):
either a network digraph `G` or an external event `e : E`. -/
inductive CommStep (P : Type u) (E : Type w)
  | network (G : Digraph P)
  | event (e : E)

/-- A step-labeled walk edge for a sequence of `CommStep`s: either a directed message hop
`msg u v` or an event loop `evt e p`. -/
inductive CommWalkStep (P : Type u) (E : Type w)
  | msg (u v : P)
  | evt (e : E) (p : P)

/-- Source vertex of a `CommWalkStep`. -/
def CommWalkStep.src {P : Type u} {E : Type w} : CommWalkStep P E → P
  | .msg u _ => u
  | .evt _ p => p

/-- Target vertex of a `CommWalkStep`. -/
def CommWalkStep.tgt {P : Type u} {E : Type w} : CommWalkStep P E → P
  | .msg _ v => v
  | .evt _ p => p

/-- A sequence of `CommWalkStep`s realized by a run fragment `Fr`: message steps occur in
`Fr.messages.domain` with `σ(u, v, tᵢ) < tᵢ₊₁` (and `< ⊤` at the final step), while event steps
`evt e p` satisfy `(Fr.events e).timing p = some (tᵢ, t')` with `t' < tᵢ₊₁` (`def:commabs`,
`main.tex:298-303`). -/
def HasCommRealization {E : Type w} (Fr : RunFragment P E T)
    (steps : List (CommWalkStep P E)) : Prop :=
  ∃ t : Fin steps.length → T,
    (∀ i : Fin steps.length,
      match steps[i.1] with
      | .msg u v =>
          (u, v, t i) ∈ Fr.messages.domain ∧
          (∀ hi : i.1 + 1 < steps.length,
            Fr.messages.schedule.deliver u v (t i) < (t ⟨i.1 + 1, hi⟩ : WithTop T)) ∧
          (i.1 + 1 = steps.length → Fr.messages.schedule.deliver u v (t i) < ⊤)
      | .evt e p =>
          ∃ t' : T, (Fr.events e).timing p = some (t i, t') ∧
          (∀ hi : i.1 + 1 < steps.length, t' < t ⟨i.1 + 1, hi⟩))

theorem hasCommRealization_iff {E : Type w} (Fr : RunFragment P E T)
    (steps : List (CommWalkStep P E)) :
    HasCommRealization Fr steps ↔
      ∃ t : Fin steps.length → T,
        (∀ i : Fin steps.length,
          match steps[i.1] with
          | .msg u v =>
              (u, v, t i) ∈ Fr.messages.domain ∧
              (∀ hi : i.1 + 1 < steps.length,
                Fr.messages.schedule.deliver u v (t i) < (t ⟨i.1 + 1, hi⟩ : WithTop T)) ∧
              (i.1 + 1 = steps.length → Fr.messages.schedule.deliver u v (t i) < ⊤)
          | .evt e p =>
              ∃ t' : T, (Fr.events e).timing p = some (t i, t') ∧
              (∀ hi : i.1 + 1 < steps.length, t' < t ⟨i.1 + 1, hi⟩)) :=
  Iff.rfl

/-- Convert a simple path `p` (a list of vertices) into a list of `.msg` walk steps. -/
def dipathToMsgSteps {E : Type w} : List P → List (CommWalkStep P E)
  | [] => []
  | [_] => []
  | u :: v :: rest => .msg u v :: dipathToMsgSteps (v :: rest)

@[simp]
theorem dipathToMsgSteps_nil {E : Type w} :
    dipathToMsgSteps (P := P) (E := E) [] = [] := by
  rfl

@[simp]
theorem dipathToMsgSteps_singleton {E : Type w} (v : P) :
    dipathToMsgSteps (E := E) [v] = [] := by
  rfl

@[simp]
theorem dipathToMsgSteps_cons_cons {E : Type w} (u v : P) (rest : List P) :
    dipathToMsgSteps (E := E) (u :: v :: rest) = .msg u v :: dipathToMsgSteps (v :: rest) := by
  rfl

/-- A valid communication walk from `u` to `v` matching a sequence of `CommStep`s. -/
inductive IsCommWalk {E : Type w} (Fr : RunFragment P E T) :
    List (CommStep P E) → P → P → List (CommWalkStep P E) → Prop
  | nil (v : P) : IsCommWalk Fr [] v v []
  | network {G : Digraph P} {cs : List (CommStep P E)} {u v w : P}
      {p : List P} {ws : List (CommWalkStep P E)}
      (hp : G.IsDipath u v p) (hws : IsCommWalk Fr cs v w ws) :
      IsCommWalk Fr (.network G :: cs) u w (dipathToMsgSteps p ++ ws)
  | eventSkip {e : E} {cs : List (CommStep P E)} {u w : P}
      {ws : List (CommWalkStep P E)}
      (hws : IsCommWalk Fr cs u w ws) :
      IsCommWalk Fr (.event e :: cs) u w ws
  | eventLoop {e : E} {cs : List (CommStep P E)} {u w : P}
      {ws : List (CommWalkStep P E)}
      (hu : u ∈ (Fr.events e).participating) (hws : IsCommWalk Fr cs u w ws) :
      IsCommWalk Fr (.event e :: cs) u w (.evt e u :: ws)

/-- Finite communication abstraction (`def:commabs`, `main.tex:295-304`). -/
def IsFiniteCommAbstraction {E : Type w} (Fr : RunFragment P E T)
    (cs : List (CommStep P E)) : Prop :=
  (∀ G, CommStep.network G ∈ cs → IsStaticNetworkAbstraction Fr.messages G) ∧
    ∀ u v ws, IsCommWalk Fr cs u v ws → HasCommRealization Fr ws

theorem isFiniteCommAbstraction_iff {E : Type w} (Fr : RunFragment P E T)
    (cs : List (CommStep P E)) :
    IsFiniteCommAbstraction Fr cs ↔
      (∀ G, CommStep.network G ∈ cs → IsStaticNetworkAbstraction Fr.messages G) ∧
        ∀ u v ws, IsCommWalk Fr cs u v ws → HasCommRealization Fr ws :=
  Iff.rfl

/-- Every network graph occurring in a finite communication abstraction is a static network
abstraction of the underlying message fragment. -/
theorem IsFiniteCommAbstraction.isStaticNetworkAbstraction_of_mem {E : Type w}
    {Fr : RunFragment P E T} {cs : List (CommStep P E)}
    (habs : IsFiniteCommAbstraction Fr cs) {G : Digraph P}
    (hG : CommStep.network G ∈ cs) : IsStaticNetworkAbstraction Fr.messages G :=
  habs.1 G hG

/-- Dynamic communication abstraction (`def:dyncomm`, `main.tex:306-308`): every finite prefix
is a finite communication abstraction. -/
def IsDynamicCommAbstraction {E : Type w} (Fr : RunFragment P E T)
    (seq : ℕ → CommStep P E) : Prop :=
  ∀ k : ℕ, IsFiniteCommAbstraction Fr (List.ofFn (fun i : Fin k ↦ seq i))

theorem isDynamicCommAbstraction_iff {E : Type w} (Fr : RunFragment P E T)
    (seq : ℕ → CommStep P E) :
    IsDynamicCommAbstraction Fr seq ↔
      ∀ k : ℕ, IsFiniteCommAbstraction Fr (List.ofFn (fun i : Fin k ↦ seq i)) :=
  Iff.rfl

/-- Helper: length of `dipathToMsgSteps p` is `p.length - 1`. -/
theorem length_dipathToMsgSteps {E : Type w} :
    ∀ p : List P, (dipathToMsgSteps (E := E) p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by
    simp only [dipathToMsgSteps, List.length_cons]
    have ih := length_dipathToMsgSteps (E := E) (v :: rest)
    simp only [List.length_cons] at ih ⊢
    omega

/-- Helper: `i`-th element of `dipathToMsgSteps p` is `.msg p[i] p[i+1]`. -/
theorem getElem_dipathToMsgSteps {E : Type w} :
    ∀ (p : List P) (i : ℕ) (hi : i < (dipathToMsgSteps (E := E) p).length),
      (dipathToMsgSteps (E := E) p)[i]'hi =
        CommWalkStep.msg (p[i]'(by rw [length_dipathToMsgSteps] at hi; omega))
          (p[i + 1]'(by rw [length_dipathToMsgSteps] at hi; omega))
  | [], _, hi => by simp [dipathToMsgSteps] at hi
  | [_], _, hi => by simp [dipathToMsgSteps] at hi
  | u :: v :: rest, 0, _ => rfl
  | u :: v :: rest, i + 1, hi => by
    simpa [dipathToMsgSteps] using
      getElem_dipathToMsgSteps (E := E) (v :: rest) i (by simpa [dipathToMsgSteps] using hi)

/-- Extracting a `START`-followed-by-`G` causal chain from a finite communication abstraction
`[event e, network G]`: for every `s ∈ (Fr.events e).participating` and every simple path `p`
from `s` to `v` in `G`, there are timestamps starting strictly after `(Fr.events e)` finishes
at `s`. -/
theorem IsFiniteCommAbstraction.exists_causal_after_event {E : Type w}
    {Fr : RunFragment P E T} {e : E} {G : Digraph P}
    (habs : IsFiniteCommAbstraction Fr [.event e, .network G])
    {s v : P} (hs : s ∈ (Fr.events e).participating) {p : List P} (hp : G.IsDipath s v p) :
    ∃ (t_i t_f : T) (ts : Fin (p.length - 1) → T),
      (Fr.events e).timing s = some (t_i, t_f) ∧
      (∀ i : Fin (p.length - 1), t_f < ts i) ∧
      (∀ i : Fin (p.length - 1),
        (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ Fr.messages.domain) ∧
      (∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
        Fr.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
          (ts ⟨i.1 + 1, hi⟩ : WithTop T)) ∧
      (∀ (h : 0 < p.length - 1),
        Fr.messages.schedule.deliver (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega))
          (ts ⟨p.length - 2, by omega⟩) < ⊤) := by
  have hwalk : IsCommWalk Fr [.event e, .network G] s v
      (.evt e s :: (dipathToMsgSteps p ++ [])) :=
    IsCommWalk.eventLoop hs (IsCommWalk.network hp (IsCommWalk.nil v))
  rw [List.append_nil] at hwalk
  obtain ⟨t, ht⟩ := habs.2 s v _ hwalk
  have h0 := ht ⟨0, by simp⟩
  simp only [List.getElem_cons_zero] at h0
  obtain ⟨t_f, htim, hgt⟩ := h0
  have hlen : (CommWalkStep.evt e s :: dipathToMsgSteps p).length = p.length - 1 + 1 := by
    simp [length_dipathToMsgSteps]
  let ts : Fin (p.length - 1) → T := fun i ↦ t ⟨i.1 + 1, by omega⟩
  have hmem : ∀ i : Fin (p.length - 1),
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ Fr.messages.domain := by
    intro i
    have hi := ht ⟨i.1 + 1, by omega⟩
    simp only [List.getElem_cons_succ] at hi
    rw [getElem_dipathToMsgSteps] at hi
    exact hi.1
  have hstep : ∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
      Fr.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop T) := by
    intro i hi
    have hti := ht ⟨i.1 + 1, by omega⟩
    simp only [List.getElem_cons_succ] at hti
    rw [getElem_dipathToMsgSteps] at hti
    exact hti.2.1 (by omega)
  have hfin : ∀ (h : 0 < p.length - 1),
      Fr.messages.schedule.deliver (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega))
        (ts ⟨p.length - 2, by omega⟩) < ⊤ := by
    intro h
    have hti := ht ⟨p.length - 2 + 1, by omega⟩
    simp only [List.getElem_cons_succ] at hti
    rw [getElem_dipathToMsgSteps] at hti
    have hlast := hti.2.2 (by omega)
    have hidx : p.length - 2 + 1 = p.length - 1 := by omega
    simpa [ts, hidx] using hlast
  have hallgt : ∀ i : Fin (p.length - 1), t_f < ts i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hgt (by omega)
    | succ i ih =>
      have hprev := ih (by omega)
      have hdel := Fr.messages.schedule.lt_deliver (p[i]'(by omega)) (p[i + 1]'(by omega))
        (ts ⟨i, by omega⟩)
      have hlt2 := hstep ⟨i, by omega⟩ hi
      have hlt_coe : ((ts ⟨i, by omega⟩ : T) : WithTop T) <
          ((ts ⟨i + 1, hi⟩ : T) : WithTop T) := hdel.trans hlt2
      exact hprev.trans (WithTop.coe_lt_coe.mp hlt_coe)
  exact ⟨t ⟨0, by simp⟩, t_f, ts, htim, hallgt, hmem, hstep, hfin⟩

end NetworkAbstractions

end Papers.arxiv_2310_12615
