module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Careful Synchronization of Partial Finite Automata

This module formalizes Section 2 (`Preliminaries`) of Jakub Ruszil,
*Asymmetric Cryptosystem Using Careful Synchronization* (`arXiv:2302.01225`).

## Main definitions

* `Papers.arxiv_2302_01225.PFA`: partial finite automaton `(Q, Σ, δ)` without initial/final
  states, with bridges to `Cslib.FLTS` for total DFAs.
* `Papers.arxiv_2302_01225.PFA.evalFrom`, `PFA.IsCarefullySyncWordTo`,
  `PFA.IsCarefullySyncWord`, `PFA.IsCarefullySynchronizing`, `PFA.IsShortestCarefullySyncWord`:
  careful synchronization semantics.
* `Papers.arxiv_2302_01225.PFA.powerAutomaton`, `PFA.setAction`, `PFA.preimage`: the power
  automaton `P(A) = (2^Q, Σ, τ)`, set action `Q'.w`, and preimage `S.w⁻¹`.
* `Papers.arxiv_2302_01225.IsACluster`, `clusterCenter`, `clusterDepth`, `clusterDest`,
  `clusterBranch`: unary connected DFAs (`a`-clusters), their centers, depths, branch destinations,
  and branches, verified on Figure 1.
* `Papers.arxiv_2302_01225.PFA.sum`, `PFA.sumSameAlpha`, `PFA.sigmaUnion`: automaton unions.
* `Papers.arxiv_2302_01225.Letter`: the binary alphabet `{a, b}` used in Sections 3–5.

## Main results

* `Papers.arxiv_2302_01225.fact1_iff`, `fact1_shortest`: Fact 1 characterizing careful
  synchronization and shortest carefully synchronizing words via paths in the power automaton.
* `Papers.arxiv_2302_01225.cluster_depth_one_image`: an `a`-cluster of depth at most `1` maps
  into its center after every positive power of `a`.
* `Papers.arxiv_2302_01225.fig1_isACluster`, `fig1_center`, `fig1_depth`, `fig1_branch_3`,
  `fig1_branch_4`: formal verification of the Figure 1 example.

## References

* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 2.
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib

universe u v w

/-! ### Partial Finite Automata and Careful Synchronization -/

/-- A partial finite automaton (PFA) `(Q, α, δ)` without initial or accepting states, as in
Section 2 of `arXiv:2302.01225`. -/
@[ext]
structure PFA (Q : Type u) (α : Type v) where
  /-- The partial transition function `δ : Q × α ⇀ Q`. -/
  tr : Q → α → Option Q

namespace PFA

variable {Q : Type u} {α : Type v}

/-- Embed a total transition system (`Cslib.FLTS`) as a PFA. -/
@[expose]
def ofFLTS (M : FLTS Q α) : PFA Q α where
  tr q a := some (M.tr q a)

/-- A PFA is total (i.e., a DFA without initial/final states) if every transition is defined. -/
@[expose]
def IsTotal (A : PFA Q α) : Prop :=
  ∀ q a, (A.tr q a).isSome

/-- A letter `a` is defined on all states of `A`. -/
@[expose]
def IsTotalOnLetter (A : PFA Q α) (a : α) : Prop :=
  ∀ q, (A.tr q a).isSome

/-- View a total PFA as a `Cslib.FLTS`. -/
@[expose]
def toFLTS (A : PFA Q α) (h : A.IsTotal) : FLTS Q α where
  tr q a := (A.tr q a).get (h q a)

@[simp]
theorem ofFLTS_tr (M : FLTS Q α) (q : Q) (a : α) :
    (ofFLTS M).tr q a = some (M.tr q a) := rfl

theorem ofFLTS_isTotal (M : FLTS Q α) : (ofFLTS M).IsTotal :=
  fun _ _ => rfl

@[simp]
theorem toFLTS_tr (A : PFA Q α) (h : A.IsTotal) (q : Q) (a : α) :
    some ((A.toFLTS h).tr q a) = A.tr q a :=
  Option.some_get (h q a)

/-- Inductive extension of `δ` to words `w ∈ α*`: `δ(q, ε) = q` and
`δ(q, aw) = δ(δ(q, a), w)` when `δ(q, a)` is defined. -/
@[expose]
def evalFrom (A : PFA Q α) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: u => (A.tr q a).bind (fun q' => A.evalFrom q' u)

@[simp]
theorem evalFrom_nil (A : PFA Q α) (q : Q) : A.evalFrom q [] = some q := rfl

@[simp]
theorem evalFrom_cons (A : PFA Q α) (q : Q) (a : α) (u : List α) :
    A.evalFrom q (a :: u) = (A.tr q a).bind (fun q' => A.evalFrom q' u) := rfl

theorem evalFrom_singleton (A : PFA Q α) (q : Q) (a : α) :
    A.evalFrom q [a] = A.tr q a := by
  simp [evalFrom]

theorem evalFrom_append (A : PFA Q α) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = (A.evalFrom q u).bind (fun q' => A.evalFrom q' v) := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases h : A.tr q a with
    | none => simp
    | some q' => exact ih q'

theorem evalFrom_eq_some_of_prefix {A : PFA Q α} {q r : Q} {u v : List α}
    (hpref : u <+: v) (hv : A.evalFrom q v = some r) :
    (A.evalFrom q u).isSome := by
  obtain ⟨t, rfl⟩ := hpref
  rw [evalFrom_append] at hv
  cases hu : A.evalFrom q u with
  | none => simp [hu] at hv
  | some _ => simp

theorem evalFrom_ofFLTS (M : FLTS Q α) (q : Q) (w : List α) :
    (ofFLTS M).evalFrom q w = some (M.mtr q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (ofFLTS M).evalFrom (M.tr q a) w = some (FLTS.mtr M q (a :: w))
    rw [ih]
    rfl

theorem evalFrom_toFLTS (A : PFA Q α) (h : A.IsTotal) (q : Q) (w : List α) :
    A.evalFrom q w = some ((A.toFLTS h).mtr q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons]
    have hq : A.tr q a = some ((A.toFLTS h).tr q a) := (A.toFLTS_tr h q a).symm
    rw [hq, Option.bind_some, ih]
    rfl

/-- A word `w` carefully synchronizes `A` to a target state `qbar` when every state `q` reaches
`qbar` along `w` with every prefix transition defined. -/
@[expose]
def IsCarefullySyncWordTo (A : PFA Q α) (w : List α) (qbar : Q) : Prop :=
  ∀ q : Q, A.evalFrom q w = some qbar

/-- Equivalence with the explicit prefix-definedness formulation in Section 2. -/
theorem isCarefullySyncWordTo_iff_prefixes (A : PFA Q α) (w : List α) (qbar : Q) :
    A.IsCarefullySyncWordTo w qbar ↔
      ∀ q : Q, A.evalFrom q w = some qbar ∧ ∀ w', w' <+: w → (A.evalFrom q w').isSome := by
  constructor
  · intro h q
    exact ⟨h q, fun w' hw' => evalFrom_eq_some_of_prefix hw' (h q)⟩
  · intro h q
    exact (h q).1

/-- A word `w` is carefully synchronizing for `A` if there exists `qbar ∈ Q` such that `w`
carefully synchronizes `A` to `qbar`. -/
@[expose]
def IsCarefullySyncWord (A : PFA Q α) (w : List α) : Prop :=
  ∃ qbar : Q, A.IsCarefullySyncWordTo w qbar

/-- A PFA `A` is carefully synchronizing if it admits a carefully synchronizing word. -/
@[expose]
def IsCarefullySynchronizing (A : PFA Q α) : Prop :=
  ∃ w : List α, A.IsCarefullySyncWord w

/-- A word `w` is a shortest carefully synchronizing word for `A`. -/
@[expose]
def IsShortestCarefullySyncWord (A : PFA Q α) (w : List α) : Prop :=
  A.IsCarefullySyncWord w ∧ ∀ u : List α, A.IsCarefullySyncWord u → w.length ≤ u.length

/-- Single-letter transition of the power automaton `P(A) = (2^Q, α, τ)`: defined on `S ⊆ Q`
if and only if `δ(q, a)` is defined for all `q ∈ S`, mapping `S` to `⋃_{q ∈ S} {δ(q, a)}`. -/
noncomputable def stepSet (A : PFA Q α) (S : Set Q) (a : α) : Option (Set Q) := by
  classical
  exact if ∀ q ∈ S, (A.tr q a).isSome then
    some {r | ∃ q ∈ S, A.tr q a = some r}
  else
    none

theorem stepSet_eq_some_iff (A : PFA Q α) (S T : Set Q) (a : α) :
    A.stepSet S a = some T ↔
      (∀ q ∈ S, (A.tr q a).isSome) ∧ T = {r | ∃ q ∈ S, A.tr q a = some r} := by
  classical
  unfold stepSet
  split_ifs with h
  · exact ⟨fun hT => ⟨h, (Option.some.inj hT).symm⟩, fun hT => congrArg some hT.2.symm⟩
  · exact ⟨fun hT => (by cases hT), fun hT => (h hT.1).elim⟩

/-- The power automaton `P(A) = (2^Q, α, τ)` of a PFA `A`. -/
@[expose]
noncomputable def powerAutomaton (A : PFA Q α) : PFA (Set Q) α where
  tr := A.stepSet

/-- Action `S.w` of a word `w` on a subset of states `S ⊆ Q` under `A`. -/
@[expose]
noncomputable def setAction (A : PFA Q α) (S : Set Q) (w : List α) : Option (Set Q) :=
  A.powerAutomaton.evalFrom S w

/-- Preimage `S.w⁻¹` of a subset of states `S ⊆ Q` under a word `w`. -/
def preimage (A : PFA Q α) (S : Set Q) (w : List α) : Set Q :=
  {q | ∃ r ∈ S, A.evalFrom q w = some r}

theorem mem_preimage_iff (A : PFA Q α) (S : Set Q) (w : List α) (q : Q) :
    q ∈ A.preimage S w ↔ ∃ r ∈ S, A.evalFrom q w = some r := Iff.rfl

@[simp]
theorem mem_preimage_singleton_letter_iff (A : PFA Q α) (p q : Q) (a : α) :
    q ∈ A.preimage {p} [a] ↔ A.tr q a = some p := by
  rw [mem_preimage_iff]
  simp

theorem setAction_nil (A : PFA Q α) (S : Set Q) :
    A.setAction S [] = some S := rfl

theorem setAction_cons (A : PFA Q α) (S : Set Q) (a : α) (w : List α) :
    A.setAction S (a :: w) = (A.stepSet S a).bind (fun S' => A.setAction S' w) := rfl

theorem setAction_singleton (A : PFA Q α) (S : Set Q) (a : α) :
    A.setAction S [a] = A.stepSet S a :=
  A.powerAutomaton.evalFrom_singleton S a

theorem setAction_append (A : PFA Q α) (S : Set Q) (u v : List α) :
    A.setAction S (u ++ v) = (A.setAction S u).bind (fun S' => A.setAction S' v) :=
  A.powerAutomaton.evalFrom_append S u v

/-- Exact characterization of word action in the power automaton `P(A)`. -/
theorem setAction_eq_some_iff (A : PFA Q α) (S T : Set Q) (w : List α) :
    A.setAction S w = some T ↔
      (∀ q ∈ S, (A.evalFrom q w).isSome) ∧ T = {r | ∃ q ∈ S, A.evalFrom q w = some r} := by
  induction w generalizing S T with
  | nil =>
    simp only [setAction_nil, Option.some.injEq, evalFrom_nil, Option.isSome_some, implies_true,
      true_and]
    constructor
    · rintro rfl
      ext r
      simp
    · intro h
      rw [h]
      ext r
      simp
  | cons a w ih =>
    rw [setAction_cons]
    constructor
    · intro h
      cases hs : A.stepSet S a with
      | none => simp [hs] at h
      | some S' =>
        rw [hs, Option.bind_some] at h
        obtain ⟨ha, rfl⟩ := (A.stepSet_eq_some_iff S S' a).mp hs
        obtain ⟨hw, rfl⟩ := (ih _ T).mp h
        refine ⟨?_, ?_⟩
        · intro q hq
          have hqa := ha q hq
          rw [evalFrom_cons, ← Option.some_get hqa, Option.bind_some]
          exact hw _ ⟨q, hq, (Option.some_get hqa).symm⟩
        · ext r
          simp only [Set.mem_ofPred_eq, evalFrom_cons]
          constructor
          · rintro ⟨q', ⟨q, hq, hqa⟩, hq'w⟩
            exact ⟨q, hq, by rw [hqa, Option.bind_some]; exact hq'w⟩
          · rintro ⟨q, hq, hqw⟩
            cases hqa : A.tr q a with
            | none => simp [hqa] at hqw
            | some q' =>
              rw [hqa, Option.bind_some] at hqw
              exact ⟨q', ⟨q, hq, hqa⟩, hqw⟩
    · rintro ⟨hdef, rfl⟩
      have ha : ∀ q ∈ S, (A.tr q a).isSome := by
        intro q hq
        have hq' := hdef q hq
        rw [evalFrom_cons] at hq'
        cases hqa : A.tr q a with
        | none => simp [hqa] at hq'
        | some _ => simp
      have hs : A.stepSet S a = some {r | ∃ q ∈ S, A.tr q a = some r} :=
        (A.stepSet_eq_some_iff S _ a).mpr ⟨ha, rfl⟩
      rw [hs, Option.bind_some]
      refine (ih _ _).mpr ⟨?_, ?_⟩
      · rintro q' ⟨q, hq, hqa⟩
        have hqw := hdef q hq
        rw [evalFrom_cons, hqa, Option.bind_some] at hqw
        exact hqw
      · ext r
        simp only [Set.mem_ofPred_eq, evalFrom_cons]
        constructor
        · rintro ⟨q, hq, hqw⟩
          cases hqa : A.tr q a with
          | none => simp [hqa] at hqw
          | some q' =>
            rw [hqa, Option.bind_some] at hqw
            exact ⟨q', ⟨q, hq, hqa⟩, hqw⟩
        · rintro ⟨q', ⟨q, hq, hqa⟩, hq'w⟩
          exact ⟨q, hq, by rw [hqa, Option.bind_some]; exact hq'w⟩

theorem setAction_union (A : PFA Q α) (S₁ S₂ T₁ T₂ : Set Q) (w : List α)
    (h₁ : A.setAction S₁ w = some T₁) (h₂ : A.setAction S₂ w = some T₂) :
    A.setAction (S₁ ∪ S₂) w = some (T₁ ∪ T₂) := by
  obtain ⟨hd₁, rfl⟩ := (A.setAction_eq_some_iff S₁ T₁ w).mp h₁
  obtain ⟨hd₂, rfl⟩ := (A.setAction_eq_some_iff S₂ T₂ w).mp h₂
  refine (A.setAction_eq_some_iff (S₁ ∪ S₂) _ w).mpr ⟨?_, ?_⟩
  · rintro q (hq | hq)
    · exact hd₁ q hq
    · exact hd₂ q hq
  · ext r
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨q, hq, hqw⟩ | ⟨q, hq, hqw⟩)
      · exact ⟨q, Or.inl hq, hqw⟩
      · exact ⟨q, Or.inr hq, hqw⟩
    · rintro ⟨q, hq | hq, hqw⟩
      · exact Or.inl ⟨q, hq, hqw⟩
      · exact Or.inr ⟨q, hq, hqw⟩

theorem setAction_mono {A : PFA Q α} {S₁ S₂ T₂ : Set Q} {w : List α}
    (hsub : S₁ ⊆ S₂) (h₂ : A.setAction S₂ w = some T₂) :
    ∃ T₁, A.setAction S₁ w = some T₁ ∧ T₁ ⊆ T₂ := by
  obtain ⟨hd₂, rfl⟩ := (A.setAction_eq_some_iff S₂ T₂ w).mp h₂
  refine ⟨{r | ∃ q ∈ S₁, A.evalFrom q w = some r},
    (A.setAction_eq_some_iff S₁ _ w).mpr ⟨fun q hq => hd₂ q (hsub hq), rfl⟩, ?_⟩
  rintro r ⟨q, hq, hqw⟩
  exact ⟨q, hsub hq, hqw⟩

theorem setAction_iUnion {ι : Type w} (A : PFA Q α) (S T : ι → Set Q) (w : List α)
    (h : ∀ i, A.setAction (S i) w = some (T i)) :
    A.setAction (⋃ i, S i) w = some (⋃ i, T i) := by
  have h' : ∀ i, (∀ q ∈ S i, (A.evalFrom q w).isSome) ∧
      T i = {r | ∃ q ∈ S i, A.evalFrom q w = some r} :=
    fun i => (A.setAction_eq_some_iff (S i) (T i) w).mp (h i)
  refine (A.setAction_eq_some_iff (⋃ i, S i) (⋃ i, T i) w).mpr ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact (h' i).1 q hi
  · ext r
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hr⟩
      rw [(h' i).2] at hr
      obtain ⟨q, hq, hqw⟩ := hr
      exact ⟨q, ⟨i, hq⟩, hqw⟩
    · rintro ⟨q, ⟨i, hq⟩, hqw⟩
      refine ⟨i, ?_⟩
      rw [(h' i).2]
      exact ⟨q, hq, hqw⟩

end PFA

/-! ### Fact 1 (`main.tex:138-141`, ) -/

/-- A word `w` carefully synchronizes `A` to `q` if and only if `w` labels a path in the power
automaton `P(A)` from `Q` to `{q}`. -/
theorem fact1_word_iff {Q : Type u} {α : Type v} (A : PFA Q α) (w : List α) (q : Q) :
    A.IsCarefullySyncWordTo w q ↔ A.powerAutomaton.evalFrom Set.univ w = some {q} := by
  change A.IsCarefullySyncWordTo w q ↔ A.setAction Set.univ w = some {q}
  rw [A.setAction_eq_some_iff]
  constructor
  · intro h
    refine ⟨fun x _ => by rw [h x]; rfl, ?_⟩
    ext r
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨r, h r⟩
    · rintro ⟨x, hx⟩
      rw [h x] at hx
      exact (Option.some.inj hx).symm
  · rintro ⟨hdef, hset⟩ x
    have hx : (A.evalFrom x w).isSome := hdef x trivial
    set r := (A.evalFrom x w).get hx
    have hxr : A.evalFrom x w = some r := (Option.some_get hx).symm
    have hmem : r ∈ ({q} : Set Q) := by
      rw [hset]
      exact ⟨x, trivial, hxr⟩
    rw [Set.mem_singleton_iff] at hmem
    rwa [hmem] at hxr

/-- **Fact 1 (`fact:1`)**: A PFA `A` is carefully synchronizing if and only if there exists a state
`q ∈ Q` and a path in the power automaton `P(A)` from `Q` to `{q}`. -/
theorem fact1_iff {Q : Type u} {α : Type v} (A : PFA Q α) :
    A.IsCarefullySynchronizing ↔
      ∃ q : Q, ∃ w : List α, A.powerAutomaton.evalFrom Set.univ w = some {q} := by
  constructor
  · rintro ⟨w, q, h⟩
    exact ⟨q, w, (fact1_word_iff A w q).mp h⟩
  · rintro ⟨q, w, h⟩
    exact ⟨w, q, (fact1_word_iff A w q).mpr h⟩

/-- **Fact 1 (`fact:1`, shortest word)**: The shortest carefully synchronizing words for `A`
correspond precisely to the shortest paths in `P(A)` from `Q` to a singleton `{q}`. -/
theorem fact1_shortest {Q : Type u} {α : Type v} (A : PFA Q α) (w : List α) :
    A.IsShortestCarefullySyncWord w ↔
      (∃ q : Q, A.powerAutomaton.evalFrom Set.univ w = some {q}) ∧
      ∀ u : List α, (∃ q : Q, A.powerAutomaton.evalFrom Set.univ u = some {q}) →
        w.length ≤ u.length := by
  have heq : ∀ u : List α,
      A.IsCarefullySyncWord u ↔ ∃ q : Q, A.powerAutomaton.evalFrom Set.univ u = some {q} :=
    fun u => exists_congr (fun q => fact1_word_iff A u q)
  simp only [PFA.IsShortestCarefullySyncWord, heq]

/-! ### `a`-Clusters (Unary Connected DFAs) -/

/-- Underlying undirected adjacency of a functional transition map `f : Q → Q`. -/
@[expose]
def UndirAdj {Q : Type u} (f : Q → Q) (x y : Q) : Prop :=
  f x = y ∨ f y = x

/-- Weak connectivity (same connected component) in the functional graph of `f : Q → Q`. -/
@[expose]
def SameComponent {Q : Type u} (f : Q → Q) (x y : Q) : Prop :=
  Relation.ReflTransGen (UndirAdj f) x y

theorem sameComponent_iff_exists_iterate {Q : Type u} (f : Q → Q) (x y : Q) :
    SameComponent f x y ↔ ∃ i j : ℕ, f^[i] x = f^[j] y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, 0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨i, j, hij⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨i + 1, j, by
          rw [Function.iterate_succ_apply', hij, ← Function.iterate_succ_apply' f j b,
            Function.iterate_succ_apply f j b]⟩
      · exact ⟨i, j + 1, by rw [hij, Function.iterate_succ_apply]⟩
  · rintro ⟨i, j, hij⟩
    have hfwd : ∀ (n : ℕ) (z : Q), SameComponent f z (f^[n] z) := by
      intro n z
      induction n with
      | zero => exact .refl
      | succ n ih =>
        exact ih.tail (Or.inl (Function.iterate_succ_apply' f n z).symm)
    have hrev : ∀ (n : ℕ) (z : Q), SameComponent f (f^[n] z) z := by
      intro n z
      induction n with
      | zero => exact .refl
      | succ n ih =>
        exact Relation.ReflTransGen.head
          (Or.inr (Function.iterate_succ_apply' f n z).symm) ih
    exact (hfwd i x).trans (hij ▸ hrev j y)

/-- A state `q` is periodic under `f` (lies on a cycle). -/
@[expose]
def IsPeriodic {Q : Type u} (f : Q → Q) (q : Q) : Prop :=
  ∃ n : ℕ, 0 < n ∧ f^[n] q = q

/-- An `a`-cluster is a connected unary DFA `M : FLTS Q Unit` on a nonempty state set. -/
@[expose]
def IsACluster {Q : Type u} (M : FLTS Q Unit) : Prop :=
  Nonempty Q ∧ ∀ x y : Q, SameComponent (fun q => M.tr q ()) x y

/-- The center of an `a`-cluster (set of cycle states). -/
@[expose]
def clusterCenter {Q : Type u} (M : FLTS Q Unit) : Set Q :=
  {q | IsPeriodic (fun x => M.tr x ()) q}

theorem isPeriodic_map {Q : Type u} {f : Q → Q} {q : Q} (hq : IsPeriodic f q) :
    IsPeriodic f (f q) := by
  obtain ⟨n, hn, hfn⟩ := hq
  refine ⟨n, hn, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfn]

theorem isPeriodic_iterate {Q : Type u} {f : Q → Q} {q : Q} (hq : IsPeriodic f q) (k : ℕ) :
    IsPeriodic f (f^[k] q) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isPeriodic_map ih

theorem exists_iterate_isPeriodic {Q : Type u} [Finite Q] (f : Q → Q) (x : Q) :
    ∃ t : ℕ, IsPeriodic f (f^[t] x) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i, j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hij]
  · refine ⟨j, i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hij.symm]

/-- Any state in an `a`-cluster reaches any center state along a directed path. -/
theorem clusterCenter_cycle {Q : Type u} {M : FLTS Q Unit} (hc : IsACluster M)
    {x y : Q} (hy : y ∈ clusterCenter M) :
    ∃ t : ℕ, (fun q => M.tr q ())^[t] x = y := by
  let f : Q → Q := fun q => M.tr q ()
  obtain ⟨i, j, hij⟩ := (sameComponent_iff_exists_iterate f x y).mp (hc.2 x y)
  obtain ⟨p, hp, hpy⟩ := hy
  have hmul : ∀ k : ℕ, f^[k * p] y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hpy, ih]
  have hle : j ≤ j * p := Nat.le_mul_of_pos_right j hp
  refine ⟨i + (j * p - j), ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hle, hmul j]

/-- The unary transition map restricts to a bijection on the center of any `a`-cluster. -/
theorem clusterCenter_bijOn {Q : Type u} (M : FLTS Q Unit) :
    Set.BijOn (fun q => M.tr q ()) (clusterCenter M) (clusterCenter M) := by
  let f : Q → Q := fun q => M.tr q ()
  refine ⟨fun q hq => isPeriodic_map hq, ?_, ?_⟩
  · intro x hx y hy hxy
    change f x = f y at hxy
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    have hmul : ∀ (z : Q) (p : ℕ), f^[p] z = z → ∀ k, f^[k * p] z = z := by
      intro z p hp k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]
    have hnm : 0 < n * m := Nat.mul_pos hn hm
    have h1 : f^[n * m] x = x := by rw [Nat.mul_comm]; exact hmul x n hnx m
    have h2 : f^[n * m] y = y := hmul y m hmy n
    have hpred : n * m - 1 + 1 = n * m := Nat.sub_add_cancel hnm
    calc x = f^[n * m] x := h1.symm
      _ = f^[n * m - 1 + 1] x := by rw [hpred]
      _ = f^[n * m - 1] (f x) := Function.iterate_succ_apply f (n * m - 1) x
      _ = f^[n * m - 1] (f y) := by rw [hxy]
      _ = f^[n * m - 1 + 1] y := (Function.iterate_succ_apply f (n * m - 1) y).symm
      _ = f^[n * m] y := by rw [hpred]
      _ = y := h2
  · intro y hy
    obtain ⟨n, hn, hny⟩ := hy
    refine ⟨f^[n - 1] y, isPeriodic_iterate ⟨n, hn, hny⟩ (n - 1), ?_⟩
    change f (f^[n - 1] y) = y
    rw [← Function.iterate_succ_apply' f (n - 1) y, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn, hny]

/-- The bijection `f^[k]` on the center of an `a`-cluster for any `k : ℕ`. -/
theorem clusterCenter_iterate_bijOn {Q : Type u} (M : FLTS Q Unit) (k : ℕ) :
    Set.BijOn ((fun q => M.tr q ())^[k]) (clusterCenter M) (clusterCenter M) := by
  induction k with
  | zero => exact Set.bijOn_id _
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (clusterCenter_bijOn M).comp ih

/-- Shortest distance from a state `x` to the center of a finite `a`-cluster. -/
noncomputable def distToCenter {Q : Type u} [Finite Q] (M : FLTS Q Unit) (x : Q) : ℕ := by
  classical
  exact Nat.find (exists_iterate_isPeriodic (fun q => M.tr q ()) x)

/-- Membership in `clusterCenter M` characterizes periodic states under `M.tr · ()`. -/
theorem mem_clusterCenter_iff {Q : Type u} (M : FLTS Q Unit) (q : Q) :
    q ∈ clusterCenter M ↔ ∃ n : ℕ, 0 < n ∧ (fun x => M.tr x ())^[n] q = q :=
  Iff.rfl

theorem iterate_distToCenter_mem_center {Q : Type u} [Finite Q] (M : FLTS Q Unit) (x : Q) :
    (fun q => M.tr q ())^[distToCenter M x] x ∈ clusterCenter M := by
  classical
  exact Nat.find_spec (exists_iterate_isPeriodic (fun q => M.tr q ()) x)

theorem distToCenter_le_of_mem_center {Q : Type u} [Finite Q] (M : FLTS Q Unit) {x : Q} {t : ℕ}
    (ht : (fun q => M.tr q ())^[t] x ∈ clusterCenter M) :
    distToCenter M x ≤ t := by
  classical
  exact Nat.find_min' (exists_iterate_isPeriodic (fun q => M.tr q ()) x) ht

theorem distToCenter_eq_zero_iff {Q : Type u} [Finite Q] (M : FLTS Q Unit) (x : Q) :
    distToCenter M x = 0 ↔ x ∈ clusterCenter M := by
  constructor
  · intro h
    have hm := iterate_distToCenter_mem_center M x
    simpa [h] using hm
  · intro hx
    exact Nat.eq_zero_of_le_zero (distToCenter_le_of_mem_center M (t := 0) hx)

theorem distToCenter_of_not_mem {Q : Type u} [Finite Q] (M : FLTS Q Unit) {x : Q}
    (hx : x ∉ clusterCenter M) :
    distToCenter M x = distToCenter M (M.tr x ()) + 1 := by
  have hpos : 0 < distToCenter M x :=
    Nat.pos_of_ne_zero (fun h => hx ((distToCenter_eq_zero_iff M x).mp h))
  have hle1 : distToCenter M (M.tr x ()) ≤ distToCenter M x - 1 := by
    apply distToCenter_le_of_mem_center
    have hm := iterate_distToCenter_mem_center M x
    rwa [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply] at hm
  have hle2 : distToCenter M x ≤ distToCenter M (M.tr x ()) + 1 := by
    apply distToCenter_le_of_mem_center
    rw [Function.iterate_succ_apply]
    exact iterate_distToCenter_mem_center M (M.tr x ())
  omega

/-- The depth of a finite `a`-cluster: maximum path length from any state to the center. -/
noncomputable def clusterDepth {Q : Type u} [Fintype Q] (M : FLTS Q Unit) : ℕ :=
  Finset.univ.sup (distToCenter M)

theorem distToCenter_le_clusterDepth {Q : Type u} [Fintype Q] (M : FLTS Q Unit) (x : Q) :
    distToCenter M x ≤ clusterDepth M :=
  Finset.le_sup (f := distToCenter M) (Finset.mem_univ x)

theorem clusterDepth_le_iff {Q : Type u} [Fintype Q] (M : FLTS Q Unit) (d : ℕ) :
    clusterDepth M ≤ d ↔ ∀ x : Q, (fun q => M.tr q ())^[d] x ∈ clusterCenter M := by
  constructor
  · intro hd x
    have hx : distToCenter M x ≤ d := (distToCenter_le_clusterDepth M x).trans hd
    rw [← Nat.sub_add_cancel hx, Function.iterate_add_apply]
    exact isPeriodic_iterate (iterate_distToCenter_mem_center M x) (d - distToCenter M x)
  · intro h
    exact Finset.sup_le fun x _ => distToCenter_le_of_mem_center M (h x)

/-- First center state reached from `x` (the destination of `x`'s branch when `x` is outside the
center, and `x` itself when `x` lies in the center). -/
noncomputable def clusterDest {Q : Type u} [Finite Q] (M : FLTS Q Unit) (x : Q) : Q :=
  (fun q => M.tr q ())^[distToCenter M x] x

theorem clusterDest_mem_center {Q : Type u} [Finite Q] (M : FLTS Q Unit) (x : Q) :
    clusterDest M x ∈ clusterCenter M :=
  iterate_distToCenter_mem_center M x

theorem clusterDest_of_mem_center {Q : Type u} [Finite Q] (M : FLTS Q Unit) {x : Q}
    (hx : x ∈ clusterCenter M) :
    clusterDest M x = x := by
  simp [clusterDest, (distToCenter_eq_zero_iff M x).mpr hx]

theorem clusterDest_of_not_mem_center {Q : Type u} [Finite Q] (M : FLTS Q Unit) {x : Q}
    (hx : x ∉ clusterCenter M) :
    clusterDest M x = clusterDest M (M.tr x ()) := by
  unfold clusterDest
  rw [distToCenter_of_not_mem M hx, Function.iterate_succ_apply]

theorem clusterDest_eq_step_of_depth_le_one {Q : Type u} [Fintype Q] (M : FLTS Q Unit)
    (hd : clusterDepth M ≤ 1) {x : Q} (hx : x ∉ clusterCenter M) :
    clusterDest M x = M.tr x () := by
  have hstep : M.tr x () ∈ clusterCenter M := by
    have := (clusterDepth_le_iff M 1).mp hd x
    simpa using this
  rw [clusterDest_of_not_mem_center M hx, clusterDest_of_mem_center M hstep]

/-- The branch of a center state `q`: all non-center states whose path to the center first enters
the center at `q`. -/
@[expose]
def clusterBranch {Q : Type u} [Finite Q] (M : FLTS Q Unit) (q : Q) : Set Q :=
  {x | x ∉ clusterCenter M ∧ clusterDest M x = q}

theorem mem_clusterBranch_iff {Q : Type u} [Finite Q] (M : FLTS Q Unit) (q x : Q) :
    x ∈ clusterBranch M q ↔ x ∉ clusterCenter M ∧ clusterDest M x = q :=
  Iff.rfl

/-- In a depth-`≤ 1` `a`-cluster, every positive power of `a` maps the whole cluster onto its
center. -/
theorem cluster_depth_one_image {Q : Type u} [Fintype Q] (M : FLTS Q Unit)
    (hd : clusterDepth M ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((fun q => M.tr q ())^[k]) '' Set.univ = clusterCenter M := by
  let f : Q → Q := fun q => M.tr q ()
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    have h1 : f x ∈ clusterCenter M := by
      have := (clusterDepth_le_iff M 1).mp hd x
      simpa using this
    rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply]
    exact isPeriodic_iterate h1 (k - 1)
  · intro hy
    obtain ⟨x, hx, hxy⟩ := (clusterCenter_iterate_bijOn M k).surjOn hy
    exact ⟨x, trivial, hxy⟩

/-! ### Verification of Figure 1 (`main.tex:67-133`) -/

/-- The 7-state `a`-cluster from Figure 1 (`main.tex:67-133`), indexing states `1..7` by `0..6`. -/
@[expose]
def fig1Cluster : FLTS (Fin 7) Unit where
  tr q _ :=
    match q.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩

private theorem fig1_center_iff (q : Fin 7) :
    q ∈ clusterCenter fig1Cluster ↔ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  fin_cases q
  · simp only [clusterCenter, Set.mem_ofPred_eq, IsPeriodic]
    refine ⟨?_, fun h => by simp at h⟩
    rintro ⟨n, hn, hfn⟩
    exfalso
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ((fun x => fig1Cluster.tr x ())^[k] (0 : Fin 7)).val ≠ 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply]
        have h1 : fig1Cluster.tr 0 () = 1 := rfl
        rw [h1]
        have hpos : ∀ m : ℕ, ∀ s : Fin 7, 1 ≤ s.val →
            1 ≤ ((fun x => fig1Cluster.tr x ())^[m] s).val := by
          intro m
          induction m with
          | zero => intro s hs; exact hs
          | succ m ih =>
            intro s hs
            rw [Function.iterate_succ_apply]
            apply ih
            fin_cases s <;> simp_all [fig1Cluster]
        have := hpos k 1 (by decide)
        omega
    exact hstep n hn (congrArg Fin.val hfn)
  · simp only [clusterCenter, Set.mem_ofPred_eq, IsPeriodic]
    refine ⟨?_, fun h => by simp at h⟩
    rintro ⟨n, hn, hfn⟩
    exfalso
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ((fun x => fig1Cluster.tr x ())^[k] (1 : Fin 7)).val ≠ 1 := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply]
        have h1 : fig1Cluster.tr 1 () = 2 := rfl
        rw [h1]
        have hge : ∀ m : ℕ, ∀ s : Fin 7, 2 ≤ s.val →
            2 ≤ ((fun x => fig1Cluster.tr x ())^[m] s).val := by
          intro m
          induction m with
          | zero => intro s hs; exact hs
          | succ m ih =>
            intro s hs
            rw [Function.iterate_succ_apply]
            apply ih
            fin_cases s <;> simp_all [fig1Cluster]
        have := hge k 2 (by decide)
        omega
    exact hstep n hn (congrArg Fin.val hfn)
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨4, by decide, by decide⟩⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨4, by decide, by decide⟩⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨4, by decide, by decide⟩⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨4, by decide, by decide⟩⟩
  · simp only [clusterCenter, Set.mem_ofPred_eq, IsPeriodic]
    refine ⟨?_, fun h => by simp at h⟩
    rintro ⟨n, hn, hfn⟩
    exfalso
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ((fun x => fig1Cluster.tr x ())^[k] (6 : Fin 7)).val ≠ 6 := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply]
        have h1 : fig1Cluster.tr 6 () = 3 := rfl
        rw [h1]
        have hle : ∀ m : ℕ, ∀ s : Fin 7, s.val ≤ 5 →
            ((fun x => fig1Cluster.tr x ())^[m] s).val ≤ 5 := by
          intro m
          induction m with
          | zero => intro s hs; exact hs
          | succ m ih =>
            intro s hs
            rw [Function.iterate_succ_apply]
            apply ih
            fin_cases s <;> simp_all [fig1Cluster]
        have := hle k 3 (by decide)
        omega
    exact hstep n hn (congrArg Fin.val hfn)

/-- Figure 1 is an `a`-cluster. -/
theorem fig1_isACluster : IsACluster fig1Cluster := by
  refine ⟨⟨0⟩, fun x y => ?_⟩
  rw [sameComponent_iff_exists_iterate]
  have hreach : ∀ s : Fin 7, ∃ k : ℕ, (fun q => fig1Cluster.tr q ())^[k] s = 3 := by
    intro s
    fin_cases s
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  obtain ⟨i, hi⟩ := hreach x
  obtain ⟨j, hj⟩ := hreach y
  exact ⟨i, j, hi.trans hj.symm⟩

/-- The center of Figure 1 is `{3, 4, 5, 6}` (indices `{2, 3, 4, 5}`). -/
theorem fig1_center : clusterCenter fig1Cluster = {2, 3, 4, 5} := by
  ext q
  simp [fig1_center_iff]

/-- The depth of Figure 1 is `2`. -/
theorem fig1_depth : clusterDepth fig1Cluster = 2 := by
  apply le_antisymm
  · rw [clusterDepth_le_iff]
    intro x
    rw [fig1_center_iff]
    fin_cases x <;> decide
  · have h0 : distToCenter fig1Cluster 0 = 2 := by
      have hne0 : (0 : Fin 7) ∉ clusterCenter fig1Cluster := by
        rw [fig1_center_iff]; decide
      have hne1 : (1 : Fin 7) ∉ clusterCenter fig1Cluster := by
        rw [fig1_center_iff]; decide
      have hmem2 : (2 : Fin 7) ∈ clusterCenter fig1Cluster := by
        rw [fig1_center_iff]; decide
      rw [distToCenter_of_not_mem _ hne0]
      change distToCenter fig1Cluster 1 + 1 = 2
      rw [distToCenter_of_not_mem _ hne1]
      change distToCenter fig1Cluster 2 + 1 + 1 = 2
      rw [(distToCenter_eq_zero_iff _ _).mpr hmem2]
    exact h0 ▸ distToCenter_le_clusterDepth fig1Cluster 0

/-- Branch of state `3` (index `2`) in Figure 1 is `{1, 2}` (indices `{0, 1}`). -/
theorem fig1_branch_3 : clusterBranch fig1Cluster 2 = {0, 1} := by
  have hmem2 : (2 : Fin 7) ∈ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hmem3 : (3 : Fin 7) ∈ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne0 : (0 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne1 : (1 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne6 : (6 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hd1 : clusterDest fig1Cluster 1 = 2 := by
    rw [clusterDest_of_not_mem_center _ hne1]
    exact clusterDest_of_mem_center _ hmem2
  have hd0 : clusterDest fig1Cluster 0 = 2 := by
    rw [clusterDest_of_not_mem_center _ hne0]
    exact hd1
  have hd6 : clusterDest fig1Cluster 6 = 3 := by
    rw [clusterDest_of_not_mem_center _ hne6]
    exact clusterDest_of_mem_center _ hmem3
  ext q
  fin_cases q <;>
    simp [clusterBranch, fig1_center_iff, hd0, hd1, hd6]

/-- Branch of state `4` (index `3`) in Figure 1 is `{7}` (index `6`). -/
theorem fig1_branch_4 : clusterBranch fig1Cluster 3 = {6} := by
  have hmem2 : (2 : Fin 7) ∈ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hmem3 : (3 : Fin 7) ∈ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne0 : (0 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne1 : (1 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hne6 : (6 : Fin 7) ∉ clusterCenter fig1Cluster := by rw [fig1_center_iff]; decide
  have hd1 : clusterDest fig1Cluster 1 = 2 := by
    rw [clusterDest_of_not_mem_center _ hne1]
    exact clusterDest_of_mem_center _ hmem2
  have hd0 : clusterDest fig1Cluster 0 = 2 := by
    rw [clusterDest_of_not_mem_center _ hne0]
    exact hd1
  have hd6 : clusterDest fig1Cluster 6 = 3 := by
    rw [clusterDest_of_not_mem_center _ hne6]
    exact clusterDest_of_mem_center _ hmem3
  ext q
  fin_cases q <;>
    simp [clusterBranch, fig1_center_iff, hd0, hd1, hd6]

/-! ### Sum of Automata and Standing Binary Alphabet -/

namespace PFA

/-- Disjoint sum `A ∪ B` of two PFAs over separate alphabets `α₁` and `α₂`. -/
@[expose]
def sum {Q₁ Q₂ : Type u} {α₁ α₂ : Type v} (A : PFA Q₁ α₁) (B : PFA Q₂ α₂) :
    PFA (Q₁ ⊕ Q₂) (α₁ ⊕ α₂) where
  tr
    | .inl q, .inl a => (A.tr q a).map Sum.inl
    | .inr q, .inr b => (B.tr q b).map Sum.inr
    | _, _ => none

/-- Disjoint sum `A ∪ B` of two PFAs sharing a common alphabet `α`. -/
@[expose]
def sumSameAlpha {Q₁ Q₂ : Type u} {α : Type v} (A : PFA Q₁ α) (B : PFA Q₂ α) :
    PFA (Q₁ ⊕ Q₂) α where
  tr
    | .inl q, a => (A.tr q a).map Sum.inl
    | .inr q, a => (B.tr q a).map Sum.inr

/-- Indexed disjoint union `⋃_{i : ι} A_i` of PFAs sharing alphabet `α`. -/
@[expose]
def sigmaUnion {ι : Type w} {Q : ι → Type u} {α : Type v} (A : ∀ i, PFA (Q i) α) :
    PFA (Σ i, Q i) α where
  tr p a := ((A p.1).tr p.2 a).map (Sigma.mk p.1)

theorem evalFrom_sumSameAlpha_inl {Q₁ Q₂ : Type u} {α : Type v}
    (A : PFA Q₁ α) (B : PFA Q₂ α) (q : Q₁) (w : List α) :
    (A.sumSameAlpha B).evalFrom (.inl q) w = (A.evalFrom q w).map Sum.inl := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalFrom_cons, sumSameAlpha]
    cases h : A.tr q a with
    | none => simp
    | some q' => exact ih q'

theorem evalFrom_sumSameAlpha_inr {Q₁ Q₂ : Type u} {α : Type v}
    (A : PFA Q₁ α) (B : PFA Q₂ α) (q : Q₂) (w : List α) :
    (A.sumSameAlpha B).evalFrom (.inr q) w = (B.evalFrom q w).map Sum.inr := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalFrom_cons, sumSameAlpha]
    cases h : B.tr q a with
    | none => simp
    | some q' => exact ih q'

theorem evalFrom_sigmaUnion {ι : Type w} {Q : ι → Type u} {α : Type v}
    (A : ∀ i, PFA (Q i) α) (i : ι) (q : Q i) (w : List α) :
    (sigmaUnion A).evalFrom ⟨i, q⟩ w = ((A i).evalFrom q w).map (Sigma.mk i) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalFrom_cons, sigmaUnion]
    cases h : (A i).tr q a with
    | none => simp
    | some q' => exact ih q'

end PFA

/-- The standing binary alphabet `Σ = {a, b}` of Sections 3–5 (`main.tex:149`). -/
inductive Letter : Type
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Letter where
  elems := {.a, .b}
  complete x := by cases x <;> simp

@[simp]
theorem card_letter : Fintype.card Letter = 2 := rfl

end Papers.arxiv_2302_01225
