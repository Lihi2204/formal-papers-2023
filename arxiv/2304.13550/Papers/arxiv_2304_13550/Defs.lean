module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Function.Iterate

/-!
# Core Definitions for Block-Sequential Automata Networks

This module formalizes Section 2 of Pacôme Perrotin and Sylvain Sené,
*Turning block-sequential automata networks into smaller parallel networks with isomorphic limit
dynamics* (`arXiv:2304.13550`).

## Main definitions

* `AutomataNetwork`: a global transition function `(S → A) → (S → A)` over automata `S` and
  alphabet `A`.
* `DependsOnCoord` and `Influences`: coordinate influence on local functions, defining the
  interaction digraph `interactionDigraph`.
* `blockUpdate`, `scheduleUpdate`, and `BlockSequentialSchedule`: block updates, periodic update
  schedules, and block-sequential update schedules partitioning `S`.
* `UpdateEdgeLabel`, `updateLabel`, `ltDigraph`, and `ltEdgeCount`: update-digraph annotations
  (`<` vs. `≥`) and the strict `<`-subgraph of `G_U(F_Δ)`.
* `dynamicsDigraph`, `limitDynamicsDigraph`, `DigraphIso`, and `LimitDynamicsIso`: dynamics and
  limit dynamics digraphs (induced on `Function.periodicPts`) together with digraph isomorphism.

## Main results

* `eq_of_eq_on_dependsOnCoord`: on a finite automata set, a local function depends only on the
  coordinates that influence it.
* `limitDynamicsIso_of_comp_swap`: for any `π : α → β` and `ψ : β → α`, the limit dynamics of
  `ψ ∘ π` and `π ∘ ψ` are isomorphic. This structural theorem underpins both substitution merging
  and deletion of uninfluencing automata in Section 3.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v w

/-! ### Automata networks and coordinate influence -/

/-- An automata network over automata set `S` and alphabet `A` is a map `(S → A) → (S → A)` on
configurations. The local function of automaton `i` is `fun x ↦ F x i`. -/
abbrev AutomataNetwork (S : Type u) (A : Type v) : Type (max u v) :=
  (S → A) → (S → A)

/-- A local function `f : (S → A) → A` depends on coordinate `u : S` if there exist two
configurations differing only at `u` on which `f` takes distinct values. -/
def DependsOnCoord {S : Type u} {A : Type v} (f : (S → A) → A) (u : S) : Prop :=
  ∃ x x' : S → A, (∀ k, x k = x' k ↔ k ≠ u) ∧ f x ≠ f x'

/-- Automaton `u` influences automaton `v` in `F` if `F`'s local function at `v` depends on
coordinate `u` (`main.tex` Section 2). -/
def Influences {S : Type u} {A : Type v} (F : AutomataNetwork S A) (u v : S) : Prop :=
  DependsOnCoord (fun x ↦ F x v) u

/-- The interaction digraph `G_I(F)` has automata as vertices and directed edge `(u, v)` iff
`u` influences `v`. -/
@[expose]
def interactionDigraph {S : Type u} {A : Type v} (F : AutomataNetwork S A) : Digraph S where
  Adj := Influences F

@[simp]
theorem interactionDigraph_adj {S : Type u} {A : Type v}
    (F : AutomataNetwork S A) (u v : S) :
    (interactionDigraph F).Adj u v ↔ Influences F u v :=
  Iff.rfl

/-- Coordinate dependence characterized via single-coordinate updates. -/
theorem dependsOnCoord_iff_exists_update {S : Type u} {A : Type v} [DecidableEq S]
    {f : (S → A) → A} {u : S} :
    DependsOnCoord f u ↔ ∃ (x : S → A) (a : A), f x ≠ f (Function.update x u a) := by
  constructor
  · rintro ⟨x, x', hdiff, hne⟩
    refine ⟨x, x' u, ?_⟩
    have hupd : Function.update x u (x' u) = x' := by
      funext k
      by_cases hk : k = u
      · subst hk; simp
      · simp [Function.update, hk, (hdiff k).mpr hk]
    rwa [hupd]
  · rintro ⟨x, a, hne⟩
    refine ⟨x, Function.update x u a, ?_, hne⟩
    intro k
    by_cases hk : k = u
    · subst hk
      constructor
      · intro hxa
        exfalso
        apply hne
        have hupd : Function.update x k a = x := by
          funext j
          by_cases hj : j = k
          · subst hj; simpa using hxa.symm
          · simp [Function.update, hj]
        rw [hupd]
      · intro h; exact absurd rfl h
    · simp [Function.update, hk]

/-- Absence of dependence on coordinate `u` means `f` is invariant under changing `u`. -/
theorem not_dependsOnCoord_iff {S : Type u} {A : Type v} {f : (S → A) → A} {u : S} :
    ¬ DependsOnCoord f u ↔
      ∀ x x' : S → A, (∀ k, k ≠ u → x k = x' k) → f x = f x' := by
  classical
  constructor
  · intro hnd x x' hagree
    by_cases hxu : x u = x' u
    · have hxx' : x = x' := by
        funext k
        by_cases hk : k = u
        · subst hk; exact hxu
        · exact hagree k hk
      rw [hxx']
    · by_contra hne
      apply hnd
      refine ⟨x, x', ?_, hne⟩
      intro k
      constructor
      · intro hxk hk
        subst hk
        exact hxu hxk
      · exact hagree k
  · intro hall ⟨x, x', hdiff, hne⟩
    exact hne (hall x x' fun k hk ↦ (hdiff k).mpr hk)

/-- If `f` does not depend on `u`, then agreeing off `u` implies equal values of `f`. -/
theorem eq_of_not_dependsOnCoord {S : Type u} {A : Type v} {f : (S → A) → A} {u : S}
    (hnd : ¬ DependsOnCoord f u) {x x' : S → A} (hagree : ∀ k, k ≠ u → x k = x' k) :
    f x = f x' :=
  (not_dependsOnCoord_iff.mp hnd) x x' hagree

/-- Updating a coordinate that `f` does not depend on leaves `f` unchanged. -/
theorem eq_update_of_not_dependsOnCoord {S : Type u} {A : Type v} [DecidableEq S]
    {f : (S → A) → A} {u : S} (hnd : ¬ DependsOnCoord f u) (x : S → A) (a : A) :
    f (Function.update x u a) = f x :=
  (eq_of_not_dependsOnCoord hnd fun k hk ↦ by simp [Function.update, hk]).symm

/-- Influence is coordinate dependence of the target automaton's local function. -/
theorem influences_iff_dependsOnCoord {S : Type u} {A : Type v}
    {F : AutomataNetwork S A} {u v : S} :
    Influences F u v ↔ DependsOnCoord (fun x ↦ F x v) u := by
  rfl

/-- Influence unfolded to the existence of two configurations differing only at `u`. -/
theorem influences_iff_exists_diff {S : Type u} {A : Type v}
    {F : AutomataNetwork S A} {u v : S} :
    Influences F u v ↔
      ∃ x x' : S → A, (∀ k, x k = x' k ↔ k ≠ u) ∧ F x v ≠ F x' v := by
  rfl

/-- Absence of influence `u → v` means `F · v` is invariant under changing coordinate `u`. -/
theorem not_influences_iff {S : Type u} {A : Type v} {F : AutomataNetwork S A} {u v : S} :
    ¬ Influences F u v ↔
      ∀ x x' : S → A, (∀ k, k ≠ u → x k = x' k) → F x v = F x' v :=
  not_dependsOnCoord_iff

/-- Updating a coordinate that does not influence `v` leaves `F · v` unchanged. -/
theorem eq_update_of_not_influences {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u v : S} (hni : ¬ Influences F u v) (x : S → A) (a : A) :
    F (Function.update x u a) v = F x v :=
  eq_update_of_not_dependsOnCoord hni x a

/-- Influence characterized via single-coordinate updates. -/
theorem influences_iff_exists_update {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u v : S} :
    Influences F u v ↔ ∃ (x : S → A) (a : A), F x v ≠ F (Function.update x u a) v :=
  dependsOnCoord_iff_exists_update

/-- If `u` does not influence `v`, agreeing off `u` implies equal local outputs at `v`. -/
theorem eq_of_not_influences {S : Type u} {A : Type v} {F : AutomataNetwork S A} {u v : S}
    (hni : ¬ Influences F u v) {x x' : S → A} (hagree : ∀ k, k ≠ u → x k = x' k) :
    F x v = F x' v :=
  eq_of_not_dependsOnCoord hni hagree

/-- On a finite automata set, two configurations agreeing on all coordinates that `f` depends on
produce the same value under `f`. -/
theorem eq_of_eq_on_dependsOnCoord {S : Type u} {A : Type v} [Finite S]
    {f : (S → A) → A} {x x' : S → A}
    (h : ∀ u, DependsOnCoord f u → x u = x' u) : f x = f x' := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let diffSet : Finset S := Finset.univ.filter fun u ↦ x u ≠ x' u
  have haux : ∀ (s : Finset S) (y : S → A),
      (∀ u ∈ s, ¬ DependsOnCoord f u) →
      (∀ u, u ∉ s → y u = x' u) →
      f y = f x' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hagree
      have hy : y = x' := funext fun u ↦ hagree u (Finset.notMem_empty u)
      rw [hy]
    | insert a s ha ih =>
      intro y hnd hagree
      have hnda : ¬ DependsOnCoord f a := hnd a (Finset.mem_insert_self a s)
      have hstep : f y = f (Function.update y a (x' a)) :=
        (eq_update_of_not_dependsOnCoord hnda y (x' a)).symm
      rw [hstep]
      apply ih (Function.update y a (x' a))
      · intro u hu; exact hnd u (Finset.mem_insert_of_mem hu)
      · intro u hu
        by_cases hua : u = a
        · subst hua; simp
        · simp [Function.update, hua, hagree u (by simp [hua, hu])]
  apply haux diffSet x
  · intro u hu hdep
    have hne : x u ≠ x' u := (Finset.mem_filter.mp hu).2
    exact hne (h u hdep)
  · intro u hu
    by_contra hne
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)

/-- On a finite automata set, `F x v` depends only on coordinates influencing `v`. -/
theorem eq_of_eq_on_influences {S : Type u} {A : Type v} [Finite S]
    {F : AutomataNetwork S A} {v : S} {x x' : S → A}
    (h : ∀ u, Influences F u v → x u = x' u) : F x v = F x' v :=
  eq_of_eq_on_dependsOnCoord h

/-- Post-composition cannot introduce dependence on a new coordinate. -/
theorem dependsOnCoord_of_comp {S : Type u} {A : Type v} {B : Type w}
    {f : (S → A) → A} {g : A → B} {u : S}
    (h : ∃ x x' : S → A, (∀ k, x k = x' k ↔ k ≠ u) ∧ g (f x) ≠ g (f x')) :
    DependsOnCoord f u := by
  rcases h with ⟨x, x', hdiff, hne⟩
  exact ⟨x, x', hdiff, fun heq ↦ hne (congrArg g heq)⟩

/-- Post-composing with an injective map preserves coordinate dependence. -/
theorem dependsOnCoord_comp_iff_of_injective {S : Type u} {A : Type v}
    {f : (S → A) → A} {g : A → A} (hg : Function.Injective g) (u : S) :
    DependsOnCoord (g ∘ f) u ↔ DependsOnCoord f u := by
  constructor
  · rintro ⟨x, x', hdiff, hne⟩
    exact ⟨x, x', hdiff, fun heq ↦ hne (congrArg g heq)⟩
  · rintro ⟨x, x', hdiff, hne⟩
    exact ⟨x, x', hdiff, fun heq ↦ hne (hg heq)⟩

/-- A constant local function depends on no coordinate. -/
theorem not_dependsOnCoord_const {S : Type u} {A : Type v} (c : A) (u : S) :
    ¬ DependsOnCoord (fun _ : S → A ↦ c) u := by
  rintro ⟨_, _, _, hne⟩
  exact hne rfl

/-- A non-constant unary function of coordinate `v` depends solely on `v`. -/
theorem dependsOnCoord_comp_eval {S : Type u} {A : Type v}
    {g : A → A} (hnc : ∃ a b : A, g a ≠ g b) (u v : S) :
    DependsOnCoord (fun x : S → A ↦ g (x v)) u ↔ u = v := by
  classical
  constructor
  · rintro ⟨x, x', hdiff, hne⟩
    by_contra huv
    have hv : x v = x' v := (hdiff v).mpr (Ne.symm huv)
    exact hne (congrArg g hv)
  · rintro rfl
    rcases hnc with ⟨a, b, hab⟩
    refine ⟨fun _ ↦ a, Function.update (fun _ ↦ a) u b, ?_, ?_⟩
    · intro k
      by_cases hku : k = u
      · subst hku
        have hab' : a ≠ b := fun h ↦ hab (congrArg g h)
        simp [hab']
      · simp [Function.update, hku]
    · simpa using hab

/-- Pre-composing with coordinatewise bijections preserves coordinate dependence. -/
theorem dependsOnCoord_precomp_coordEquiv {S : Type u} {A : Type v}
    (f : (S → A) → A) (e : S → (A ≃ A)) (u : S) :
    DependsOnCoord (fun x ↦ f (fun k ↦ e k (x k))) u ↔ DependsOnCoord f u := by
  constructor
  · rintro ⟨x, x', hdiff, hne⟩
    refine ⟨fun k ↦ e k (x k), fun k ↦ e k (x' k), ?_, hne⟩
    intro k
    simpa only [(e k).injective.eq_iff] using hdiff k
  · rintro ⟨x, x', hdiff, hne⟩
    refine ⟨fun k ↦ (e k).symm (x k), fun k ↦ (e k).symm (x' k), ?_, ?_⟩
    · intro k
      simpa only [(e k).symm.injective.eq_iff] using hdiff k
    · simpa using hne

/-- Permuting coordinates translates coordinate dependence by the inverse permutation. -/
theorem dependsOnCoord_precomp_equiv {S : Type u} {A : Type v}
    (f : (S → A) → A) (σ : S ≃ S) (u : S) :
    DependsOnCoord (fun x ↦ f (x ∘ σ)) u ↔ DependsOnCoord f (σ.symm u) := by
  constructor
  · rintro ⟨x, x', hdiff, hne⟩
    refine ⟨x ∘ σ, x' ∘ σ, ?_, hne⟩
    intro k
    have hk := hdiff (σ k)
    simpa [Equiv.eq_symm_apply] using hk
  · rintro ⟨y, y', hdiff, hne⟩
    refine ⟨y ∘ σ.symm, y' ∘ σ.symm, ?_, ?_⟩
    · intro k
      simpa [Equiv.symm_apply_eq] using hdiff (σ.symm k)
    · have h1 : (y ∘ σ.symm) ∘ σ = y := by funext k; simp
      have h2 : (y' ∘ σ.symm) ∘ σ = y' := by funext k; simp
      simpa [h1, h2] using hne

/-- A local function depending on at most one coordinate `u` factors through `x u`. -/
theorem exists_unary_of_unique_dep {S : Type u} {A : Type v} [Finite S] [Nonempty A]
    {f : (S → A) → A} {u : S} (h : ∀ w, DependsOnCoord f w → w = u) :
    ∃ g : A → A, ∀ x : S → A, f x = g (x u) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨fun a ↦ f (Function.update (fun _ ↦ a₀) u a), fun x ↦ ?_⟩
  apply eq_of_eq_on_dependsOnCoord
  intro w hw
  have hwu : w = u := h w hw
  subst hwu
  simp

/-- A local function depending on no coordinate is constant. -/
theorem eq_const_of_no_dep {S : Type u} {A : Type v} [Finite S] [Nonempty A]
    {f : (S → A) → A} (h : ∀ w, ¬ DependsOnCoord f w) :
    ∃ c : A, ∀ x : S → A, f x = c := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨f (fun _ ↦ a₀), fun x ↦ ?_⟩
  apply eq_of_eq_on_dependsOnCoord
  intro w hw
  exact absurd hw (h w)

/-- Every non-constant unary Boolean function is bijective. -/
theorem bool_nonconst_iff_bijective (g : Bool → Bool) :
    (∃ a b : Bool, g a ≠ g b) ↔ Function.Bijective g := by
  constructor
  · rintro ⟨a, b, hab⟩
    cases ha : g false <;> cases hb : g true
    · exfalso; cases a <;> cases b <;> simp_all
    · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · cases x <;> cases y <;> simp_all
      · cases y
        · exact ⟨false, ha⟩
        · exact ⟨true, hb⟩
    · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · cases x <;> cases y <;> simp_all
      · cases y
        · exact ⟨true, hb⟩
        · exact ⟨false, ha⟩
    · exfalso; cases a <;> cases b <;> simp_all
  · intro hbij
    exact ⟨false, true, fun h ↦ by cases hbij.1 h⟩

/-- Every bijective unary Boolean function is either the identity or negation (`xor b`). -/
theorem bool_bijective_iff_exists_xor (g : Bool → Bool) :
    Function.Bijective g ↔ ∃ b : Bool, ∀ t : Bool, g t = xor b t := by
  constructor
  · intro hbij
    cases ha : g false <;> cases hb : g true
    · exfalso; exact Bool.false_ne_true (hbij.1 (ha.trans hb.symm))
    · exact ⟨false, fun t ↦ by cases t <;> simp [ha, hb]⟩
    · exact ⟨true, fun t ↦ by cases t <;> simp [ha, hb]⟩
    · exfalso; exact Bool.false_ne_true (hbij.1 (ha.trans hb.symm))
  · rintro ⟨b, hg⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨xor b y, ?_⟩⟩
    · rw [hg, hg] at hxy
      cases b <;> cases x <;> cases y <;> simp_all
    · rw [hg]; cases b <;> cases y <;> rfl

/-! ### Update schedules and block-sequential schedules -/

/-- Updating a subset `B ⊆ S` of automata in configuration `x` applies `F`'s local functions
in parallel on `B` and leaves coordinates outside `B` unchanged (`F_X(x)` in Section 2). -/
def blockUpdate {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (B : Finset S) (x : S → A) : S → A :=
  fun i ↦ if i ∈ B then F x i else x i

@[simp]
theorem blockUpdate_apply_of_mem {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) {B : Finset S} {i : S} (hi : i ∈ B) (x : S → A) :
    blockUpdate F B x i = F x i := by
  simp [blockUpdate, hi]

@[simp]
theorem blockUpdate_apply_of_notMem {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) {B : Finset S} {i : S} (hi : i ∉ B) (x : S → A) :
    blockUpdate F B x i = x i := by
  simp [blockUpdate, hi]

@[simp]
theorem blockUpdate_univ {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (x : S → A) :
    blockUpdate F Finset.univ x = F x := by
  funext i
  simp [blockUpdate]

/-- Applying a periodic update schedule `blocks = [B₀, B₁, ..., B_{m-1}]` to a configuration `x`
applies the blocks sequentially in order: `(F_{B_{m-1}} ∘ ⋯ ∘ F_{B₀})(x)`. -/
def scheduleUpdate {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (blocks : List (Finset S)) (x : S → A) : S → A :=
  blocks.foldl (fun y B ↦ blockUpdate F B y) x

@[simp]
theorem scheduleUpdate_nil {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (x : S → A) :
    scheduleUpdate F [] x = x := by
  rfl

@[simp]
theorem scheduleUpdate_cons {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (B : Finset S) (bs : List (Finset S)) (x : S → A) :
    scheduleUpdate F (B :: bs) x = scheduleUpdate F bs (blockUpdate F B x) := by
  rfl

/-- Appending periodic schedule segments composes their update maps. -/
theorem scheduleUpdate_append {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (bs₁ bs₂ : List (Finset S)) (x : S → A) :
    scheduleUpdate F (bs₁ ++ bs₂) x = scheduleUpdate F bs₂ (scheduleUpdate F bs₁ x) := by
  simp [scheduleUpdate, List.foldl_append]

/-- A block-sequential update schedule over `S` is a list of nonempty pairwise-disjoint blocks
forming a partition of `S`. -/
@[ext]
structure BlockSequentialSchedule (S : Type u) where
  /-- The ordered list of update blocks in one period. -/
  blocks : List (Finset S)
  /-- Every block in the schedule is nonempty. -/
  nonempty_mem : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct blocks in the schedule are disjoint. -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- Every automaton appears in some block of the schedule. -/
  covers : ∀ s : S, ∃ B ∈ blocks, s ∈ B

/-- The parallel update schedule `π`: a single block containing all automata (or empty if `S`
is empty). -/
def parallelSchedule (S : Type u) [Fintype S] : BlockSequentialSchedule S where
  blocks := if (Finset.univ : Finset S).Nonempty then [Finset.univ] else []
  nonempty_mem := by
    intro B hB
    split_ifs at hB with h
    · simp only [List.mem_singleton] at hB
      subst hB
      exact h
    · simp at hB
  pairwise_disjoint := by
    split_ifs <;> simp
  covers := by
    intro s
    have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
    simp [hne]

@[simp]
theorem scheduleUpdate_parallelSchedule {S : Type u} {A : Type v}
    [Fintype S] [DecidableEq S] (F : AutomataNetwork S A) (x : S → A) :
    scheduleUpdate F (parallelSchedule S).blocks x = F x := by
  by_cases hne : (Finset.univ : Finset S).Nonempty
  · simp [parallelSchedule, hne]
  · funext s
    exact absurd ⟨s, Finset.mem_univ s⟩ hne

/-- The unique block index (0-based) at which automaton `s` is updated in `Δ`. -/
def BlockSequentialSchedule.blockIdx {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (s : S) : ℕ :=
  Δ.blocks.findIdx (fun B ↦ decide (s ∈ B))

/-- Every automaton's block index is strictly less than the number of blocks in `Δ`. -/
theorem BlockSequentialSchedule.blockIdx_lt_length {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (s : S) :
    Δ.blockIdx s < Δ.blocks.length := by
  unfold BlockSequentialSchedule.blockIdx
  rw [List.findIdx_lt_length]
  obtain ⟨B, hB, hs⟩ := Δ.covers s
  exact ⟨B, hB, by simp [hs]⟩

/-- Every automaton belongs to the block at its own block index. -/
theorem BlockSequentialSchedule.mem_block_blockIdx {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (s : S) :
    s ∈ Δ.blocks[Δ.blockIdx s]'(Δ.blockIdx_lt_length s) := by
  have h := List.findIdx_getElem (xs := Δ.blocks) (p := fun B ↦ decide (s ∈ B))
    (w := Δ.blockIdx_lt_length s)
  exact of_decide_eq_true h

/-- Automaton `s` belongs to block `i` iff `i` equals `Δ.blockIdx s`. -/
theorem BlockSequentialSchedule.mem_block_iff_eq_blockIdx {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (s : S) {i : ℕ} (hi : i < Δ.blocks.length) :
    s ∈ Δ.blocks[i] ↔ i = Δ.blockIdx s := by
  constructor
  · intro hs
    by_contra hne
    have hidx : Δ.blockIdx s < Δ.blocks.length := Δ.blockIdx_lt_length s
    have hdisj : Disjoint Δ.blocks[i] (Δ.blocks[Δ.blockIdx s]'hidx) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp Δ.pairwise_disjoint i (Δ.blockIdx s) hi hidx hlt
      · exact (List.pairwise_iff_getElem.mp Δ.pairwise_disjoint (Δ.blockIdx s) i hidx hi hgt).symm
    exact Finset.disjoint_left.mp hdisj hs (Δ.mem_block_blockIdx s)
  · rintro rfl
    exact Δ.mem_block_blockIdx s

@[simp]
theorem parallelSchedule_blockIdx {S : Type u} [Fintype S] [DecidableEq S] (s : S) :
    (parallelSchedule S).blockIdx s = 0 := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  simp [BlockSequentialSchedule.blockIdx, parallelSchedule, hne]

/-! ### Update digraph labels and `<`-edges -/

/-- Edge annotations of an update digraph `G_U(F_Δ)` (`main.tex` Section 2): `<` when the source
is updated strictly before the target, and `≥` otherwise. -/
inductive UpdateEdgeLabel : Type
  /-- The source automaton is updated strictly before the target automaton. -/
  | lt
  /-- The source automaton is updated at the same step as or strictly after the target. -/
  | ge
  deriving DecidableEq, Repr

/-- Update-digraph edge label between `u` and `v` induced by block-sequential schedule `Δ`. -/
def updateLabel {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (u v : S) : UpdateEdgeLabel :=
  if Δ.blockIdx u < Δ.blockIdx v then .lt else .ge

/-- Characterization of `<`-labeled pairs in `G_U(F_Δ)`. -/
theorem updateLabel_eq_lt_iff {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (u v : S) :
    updateLabel Δ u v = .lt ↔ Δ.blockIdx u < Δ.blockIdx v := by
  unfold updateLabel
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `≥`-labeled pairs in `G_U(F_Δ)`. -/
theorem updateLabel_eq_ge_iff {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (u v : S) :
    updateLabel Δ u v = .ge ↔ Δ.blockIdx v ≤ Δ.blockIdx u := by
  unfold updateLabel
  split_ifs with h
  · simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

/-- The `<`-graph of `F_Δ`: the subgraph of `G_I(F)` keeping only edges `(u, v)` with
`Δ.blockIdx u < Δ.blockIdx v` (`main.tex` Section 3). -/
@[expose]
def ltDigraph {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) : Digraph S where
  Adj u v := Influences F u v ∧ Δ.blockIdx u < Δ.blockIdx v

@[simp]
theorem ltDigraph_adj {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (u v : S) :
    (ltDigraph F Δ).Adj u v ↔ Influences F u v ∧ Δ.blockIdx u < Δ.blockIdx v :=
  Iff.rfl

/-- The number of `<`-edges in the update digraph `G_U(F_Δ)`. -/
noncomputable def ltEdgeCount {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : S × S ↦ (ltDigraph F Δ).Adj p.1 p.2).card

/-- Express `ltEdgeCount F Δ` as the cardinality of any decidable filter matching `<`-edges. -/
theorem ltEdgeCount_eq_card_filter {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    (p : S × S → Prop) [DecidablePred p]
    (hp : ∀ q : S × S, p q ↔ (ltDigraph F Δ).Adj q.1 q.2) :
    ltEdgeCount F Δ = (Finset.univ.filter p).card := by
  classical
  unfold ltEdgeCount
  congr 1
  ext q
  simp [hp]

@[simp]
theorem ltEdgeCount_parallelSchedule {S : Type u} {A : Type v}
    [Fintype S] [DecidableEq S] (F : AutomataNetwork S A) :
    ltEdgeCount F (parallelSchedule S) = 0 := by
  classical
  unfold ltEdgeCount
  have h : (Finset.univ.filter fun p : S × S ↦
      (ltDigraph F (parallelSchedule S)).Adj p.1 p.2) = ∅ := by
    ext ⟨u, v⟩
    simp
  rw [h, Finset.card_empty]

/-! ### Dynamics, limit dynamics, and digraph isomorphism -/

/-- The dynamics digraph of a transition map `f : α → α`: vertices are configurations and
`(x, y)` is an edge iff `f x = y`. -/
@[expose]
def dynamicsDigraph {α : Type u} (f : α → α) : Digraph α where
  Adj x y := f x = y

/-- The limit dynamics digraph of `f : α → α`: the subgraph of `dynamicsDigraph f` induced on
the periodic points (`Function.periodicPts f`), i.e., all limit cycles and fixed points. -/
@[expose]
def limitDynamicsDigraph {α : Type u} (f : α → α) :
    Digraph { x : α // x ∈ Function.periodicPts f } where
  Adj x y := f x.val = y.val

/-- An isomorphism of directed graphs (`Digraph α` and `Digraph β`). -/
@[ext]
structure DigraphIso {α : Type u} {β : Type v} (G : Digraph α) (H : Digraph β) where
  /-- Underlying bijection on vertex sets. -/
  toEquiv : α ≃ β
  /-- Preservation and reflection of directed edges. -/
  map_adj_iff : ∀ u v : α, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

/-- Reflexivity of digraph isomorphism. -/
def DigraphIso.refl {α : Type u} (G : Digraph α) : DigraphIso G G where
  toEquiv := Equiv.refl α
  map_adj_iff _ _ := Iff.rfl

/-- Symmetry of digraph isomorphism. -/
def DigraphIso.symm {α : Type u} {β : Type v} {G : Digraph α} {H : Digraph β}
    (e : DigraphIso G H) : DigraphIso H G where
  toEquiv := e.toEquiv.symm
  map_adj_iff u v := by
    have h := e.map_adj_iff (e.toEquiv.symm u) (e.toEquiv.symm v)
    simpa using h.symm

/-- Transitivity of digraph isomorphism. -/
def DigraphIso.trans {α : Type u} {β : Type v} {γ : Type w}
    {G : Digraph α} {H : Digraph β} {K : Digraph γ}
    (e₁ : DigraphIso G H) (e₂ : DigraphIso H K) : DigraphIso G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff u v := (e₂.map_adj_iff (e₁.toEquiv u) (e₁.toEquiv v)).trans (e₁.map_adj_iff u v)

/-- Two transition maps have isomorphic limit dynamics if their limit dynamics digraphs are
isomorphic. -/
def LimitDynamicsIso {α : Type u} {β : Type v} (f : α → α) (g : β → β) : Prop :=
  Nonempty (DigraphIso (limitDynamicsDigraph f) (limitDynamicsDigraph g))

/-- Limit dynamics isomorphism is reflexive. -/
theorem limitDynamicsIso_refl {α : Type u} (f : α → α) : LimitDynamicsIso f f :=
  ⟨DigraphIso.refl _⟩

/-- Limit dynamics isomorphism is symmetric. -/
theorem limitDynamicsIso_symm {α : Type u} {β : Type v} {f : α → α} {g : β → β}
    (h : LimitDynamicsIso f g) : LimitDynamicsIso g f :=
  h.map DigraphIso.symm

/-- Limit dynamics isomorphism is transitive. -/
theorem limitDynamicsIso_trans {α : Type u} {β : Type v} {γ : Type w}
    {f : α → α} {g : β → β} {h : γ → γ}
    (h₁ : LimitDynamicsIso f g) (h₂ : LimitDynamicsIso g h) : LimitDynamicsIso f h :=
  ⟨h₁.some.trans h₂.some⟩

/-- The image of a periodic point under `f` is again a periodic point. -/
theorem map_mem_periodicPts {α : Type u} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) : f x ∈ Function.periodicPts f := by
  rcases hx with ⟨k, hk, hper⟩
  refine ⟨k, hk, ?_⟩
  change f^[k] (f x) = f x
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hper]

/-- Iterates of a periodic point remain periodic points. -/
theorem iterate_mem_periodicPts {α : Type u} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) : ∀ n : ℕ, f^[n] x ∈ Function.periodicPts f
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact map_mem_periodicPts (iterate_mem_periodicPts hx n)

/-- Every map is injective when restricted to its periodic points. -/
theorem injOn_periodicPts {α : Type u} (f : α → α) :
    Set.InjOn f (Function.periodicPts f) := by
  intro x hx y hy hxy
  rcases hx with ⟨k₁, hk₁, hper₁⟩
  rcases hy with ⟨k₂, hk₂, hper₂⟩
  have hk : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  have h1 : f^[k₁ * k₂] x = x := by
    change Function.IsPeriodicPt f (k₁ * k₂) x
    exact Function.IsPeriodicPt.mul_const hper₁ k₂
  have h2 : f^[k₁ * k₂] y = y := by
    change Function.IsPeriodicPt f (k₁ * k₂) y
    exact Function.IsPeriodicPt.const_mul hper₂ k₁
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [hm, Function.iterate_succ_apply] at h1 h2
  rw [← h1, hxy, h2]

/-- A commuting bijection on periodic points induces a limit dynamics isomorphism. -/
theorem limitDynamicsIso_of_equiv {α : Type u} {β : Type v} {f : α → α} {g : β → β}
    (e : { x : α // x ∈ Function.periodicPts f } ≃ { y : β // y ∈ Function.periodicPts g })
    (hcomm : ∀ x : { x : α // x ∈ Function.periodicPts f },
      g (e x).val = (e ⟨f x.val, map_mem_periodicPts x.property⟩).val) :
    LimitDynamicsIso f g := by
  refine ⟨⟨e, fun u v ↦ ?_⟩⟩
  change g (e u).val = (e v).val ↔ f u.val = v.val
  rw [hcomm u, Subtype.val_inj, e.injective.eq_iff, Subtype.ext_iff]

/-- Conjugacy of transition maps implies isomorphic limit dynamics. -/
theorem limitDynamicsIso_of_conj {α : Type u} {β : Type v} {f : α → α} {g : β → β}
    (e : α ≃ β) (hcomm : ∀ x, e (f x) = g (e x)) : LimitDynamicsIso f g := by
  have hiter : ∀ n x, e (f^[n] x) = g^[n] (e x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  have hmem : ∀ x, x ∈ Function.periodicPts f ↔ e x ∈ Function.periodicPts g := by
    intro x
    constructor
    · rintro ⟨k, hk, hper⟩
      refine ⟨k, hk, ?_⟩
      change g^[k] (e x) = e x
      rw [← hiter, hper]
    · rintro ⟨k, hk, hper⟩
      refine ⟨k, hk, ?_⟩
      change f^[k] x = x
      apply e.injective
      rw [hiter, hper]
  refine limitDynamicsIso_of_equiv
    { toFun := fun x ↦ ⟨e x.val, (hmem x.val).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (hmem (e.symm y.val)).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp } ?_
  intro x
  exact (hcomm x.val).symm

/-- For any two maps `π : α → β` and `ψ : β → α`, the compositions `ψ ∘ π` and `π ∘ ψ` have
isomorphic limit dynamics, mediated by `π` restricted to periodic points. -/
theorem limitDynamicsIso_of_comp_swap {α : Type u} {β : Type v} (π : α → β) (ψ : β → α) :
    LimitDynamicsIso (ψ ∘ π) (π ∘ ψ) := by
  have hiter_π : ∀ n x, π ((ψ ∘ π)^[n] x) = (π ∘ ψ)^[n] (π x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (π ∘ ψ) (ih x)
  have hiter_ψ : ∀ n y, ψ ((π ∘ ψ)^[n] y) = (ψ ∘ π)^[n] (ψ y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (ψ ∘ π) (ih y)
  have hmap : ∀ x, x ∈ Function.periodicPts (ψ ∘ π) → π x ∈ Function.periodicPts (π ∘ ψ) := by
    rintro x ⟨k, hk, hper⟩
    refine ⟨k, hk, ?_⟩
    change (π ∘ ψ)^[k] (π x) = π x
    rw [← hiter_π, hper]
  have hbij : Function.Bijective
      (fun x : { x : α // x ∈ Function.periodicPts (ψ ∘ π) } ↦
        (⟨π x.val, hmap x.val x.property⟩ : { y : β // y ∈ Function.periodicPts (π ∘ ψ) })) := by
    constructor
    · intro x₁ x₂ heq
      have hπ : π x₁.val = π x₂.val := congrArg Subtype.val heq
      have hstep : (ψ ∘ π) x₁.val = (ψ ∘ π) x₂.val := congrArg ψ hπ
      exact Subtype.ext (injOn_periodicPts (ψ ∘ π) x₁.property x₂.property hstep)
    · intro y
      rcases y.property with ⟨k, hk, hper⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      let y' : β := (π ∘ ψ)^[m] y.val
      have hy'_per : (π ∘ ψ)^[k] y' = y' := by
        dsimp [y']
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        exact congrArg ((π ∘ ψ)^[m]) hper
      have hx_mem : ψ y' ∈ Function.periodicPts (ψ ∘ π) := by
        refine ⟨k, hk, ?_⟩
        change (ψ ∘ π)^[k] (ψ y') = ψ y'
        rw [← hiter_ψ, hy'_per]
      refine ⟨⟨ψ y', hx_mem⟩, Subtype.ext ?_⟩
      change (π ∘ ψ) ((π ∘ ψ)^[m] y.val) = y.val
      have hsucc : (π ∘ ψ)^[m + 1] y.val = (π ∘ ψ) ((π ∘ ψ)^[m] y.val) :=
        Function.iterate_succ_apply' (π ∘ ψ) m y.val
      have hper' : (π ∘ ψ)^[m + 1] y.val = y.val := by
        rw [hm] at hper
        exact hper
      exact hsucc.symm.trans hper'
  let e := Equiv.ofBijective _ hbij
  refine limitDynamicsIso_of_equiv e fun x ↦ ?_
  rfl

end Papers.arxiv_2304_13550

end
