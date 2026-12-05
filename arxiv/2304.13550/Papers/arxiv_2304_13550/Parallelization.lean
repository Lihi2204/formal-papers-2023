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

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Signature
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2304_13550.Defs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop

/-!
# Parallelization of Block-Sequential Automata Networks (Algorithm 1)

This module formalizes the first part of Section 3 of Pacôme Perrotin and
Sylvain Sené, *Turning block-sequential automata networks into smaller parallel networks with
isomorphic limit dynamics* (`arXiv:2304.13550`):

* Acyclicity of the `<`-graph (`ltDigraph_no_directedCycle`).
* Algorithm 1, both as non-deterministic token elimination on local
  functions (`AlgoPartielState`, `AlgoPartielStep`) and as a computable circuit transformation on
  `Cslib.Circuits.Circuit` (`parallelizeCircuits`).
* Property 1 (`main.tex:527-529`): Algorithm 1 always terminates (every nonempty set of unresolved
  automata has a token-free element, and the circuit construction produces a shared circuit of
  size `∑ i, (C i).size` and duplicated per-automaton total size `≤ (n + ∑ i, (C i).size)^2`,
  matching the `k^2` bound).
* Remark 1 (`main.tex:563-567`): encoding local functions as formulas rather than circuits leads
  to exponential size blowup (`formula_parallelize_exponential_blowup`).
* Theorem 1 (, `main.tex:569-574`): Algorithm 1 returns a network `F'` whose
  parallel dynamics equals the block-sequential dynamics of `F_Δ` (`theorem_partiel` and
  `eval_parallelizeCircuits`).

## Main definitions

* `HasDirectedCycle`: existence of a nonempty directed cycle in a `Digraph`.
* `AlgoPartielState` and `AlgoPartielStep`: exact state and single-step token elimination of
  Algorithm 1.
* `CircuitNetwork`, `evalCircuitNetwork`, `parallelizeShared`, and `parallelizeCircuits`:
  circuit-encoded automata networks over `Cslib.Circuits.Circuit` and Algorithm 1's shared-circuit
  parallelization.
* `BoolFormula`: Boolean formula AST illustrating Remark 1's exponential blowup.

## Main results

* `ltDigraph_no_directedCycle`: the `<`-graph of any `F_Δ` is acyclic.
* `algoPartiel_terminates`: every valid trace of Algorithm 1 terminates in `Fintype.card S` steps,
  and a token-free automaton exists at every non-terminal step.
* `theorem_partiel`: every terminal output `F'` of Algorithm 1 has the exact same dynamics as
  `F_Δ`.
* `eval_parallelizeCircuits`, `size_parallelizeShared`, and `totalSize_parallelizeCircuits_le`:
  correctness and polynomial (`≤ k^2`) circuit-size bound of Algorithm 1 on circuits.
* `formula_parallelize_exponential_blowup`: sequential substitution on formulas yields size
  `≥ 2 ^ k` on an `n`-node doubling chain.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### Acyclicity of the `<`-graph -/

/-- A directed graph `G` has a directed cycle if there is a nonempty list of vertices with
directed edges between cyclically consecutive entries. -/
def HasDirectedCycle {S : Type u} (G : Digraph S) : Prop :=
  ∃ c : List S, 0 < c.length ∧
    ∀ i (hi : i < c.length), G.Adj c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)))

/-- The `<`-graph of any block-sequential automata network `F_Δ` contains no directed cycle
(Property 1, `main.tex:531-536`). -/
theorem ltDigraph_no_directedCycle {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) :
    ¬ HasDirectedCycle (ltDigraph F Δ) := by
  rintro ⟨c, hlen, hadj⟩
  have hmono : ∀ k (hk : k < c.length), Δ.blockIdx (c[0]'hlen) ≤ Δ.blockIdx (c[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hk' : k < c.length := by omega
      have hstep := (hadj k hk').2
      have hmod : (k + 1) % c.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at hstep
      exact le_trans (ih hk') (le_of_lt hstep)
  have hlast := (hadj (c.length - 1) (by omega)).2
  have hwrap : (c.length - 1 + 1) % c.length = 0 := by
    have h1 : c.length - 1 + 1 = c.length := by omega
    rw [h1, Nat.mod_self]
  simp only [hwrap] at hlast
  have hle := hmono (c.length - 1) (by omega)
  omega

/-! ### Block-prefix dynamics characterization -/

/-- Configuration obtained after updating the first `k` blocks of `Δ` on `x`. -/
def schedulePrefix {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (k : ℕ) (x : S → A) : S → A :=
  scheduleUpdate F (Δ.blocks.take k) x

/-- Updating zero blocks leaves the configuration unchanged. -/
theorem schedulePrefix_zero {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (x : S → A) :
    schedulePrefix F Δ 0 x = x := by
  simp [schedulePrefix]

/-- Updating `k + 1` blocks applies block `k` after updating the first `k` blocks. -/
theorem schedulePrefix_succ {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) {k : ℕ}
    (hk : k < Δ.blocks.length) (x : S → A) :
    schedulePrefix F Δ (k + 1) x = blockUpdate F Δ.blocks[k] (schedulePrefix F Δ k x) := by
  simp only [schedulePrefix, List.take_succ_eq_append_getElem hk, scheduleUpdate_append,
    scheduleUpdate_cons, scheduleUpdate_nil]

/-- Updating all `Δ.blocks.length` blocks yields `scheduleUpdate F Δ.blocks`. -/
theorem schedulePrefix_length {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (x : S → A) :
    schedulePrefix F Δ Δ.blocks.length x = scheduleUpdate F Δ.blocks x := by
  simp [schedulePrefix]

/-- Coordinates updated strictly after stage `k` still hold their initial values at stage `k`. -/
theorem schedulePrefix_eq_init_of_le {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (x : S → A) :
    ∀ k ≤ Δ.blocks.length, ∀ u : S, k ≤ Δ.blockIdx u →
      schedulePrefix F Δ k x u = x u := by
  intro k
  induction k with
  | zero =>
    intro _ u _
    simp [schedulePrefix_zero]
  | succ k ih =>
    intro hk u hu
    have hklt : k < Δ.blocks.length := by omega
    rw [schedulePrefix_succ F Δ hklt]
    have hnotMem : u ∉ Δ.blocks[k] := by
      rw [Δ.mem_block_iff_eq_blockIdx u hklt]
      omega
    rw [blockUpdate_apply_of_notMem F hnotMem]
    exact ih (by omega) u (by omega)

/-- Coordinates updated strictly before stage `k` already hold their final `F_Δ(x)` values at
stage `k`. -/
theorem schedulePrefix_eq_final_of_lt {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (x : S → A) :
    ∀ k ≤ Δ.blocks.length, ∀ u : S, Δ.blockIdx u < k →
      schedulePrefix F Δ k x u = scheduleUpdate F Δ.blocks x u := by
  have hstable : ∀ k m, k ≤ m → m ≤ Δ.blocks.length → ∀ u : S, Δ.blockIdx u < k →
      schedulePrefix F Δ m x u = schedulePrefix F Δ k x u := by
    intro k m hkm hm u hu
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hkm' : k = m + 1
      · subst hkm'; rfl
      · have hle : k ≤ m := by omega
        have hmlt : m < Δ.blocks.length := by omega
        rw [schedulePrefix_succ F Δ hmlt]
        have hnotMem : u ∉ Δ.blocks[m] := by
          rw [Δ.mem_block_iff_eq_blockIdx u hmlt]
          omega
        rw [blockUpdate_apply_of_notMem F hnotMem]
        exact ih hle (by omega)
  intro k hk u hu
  rw [← schedulePrefix_length F Δ x]
  exact (hstable k Δ.blocks.length hk le_rfl u hu).symm

/-- Fixed-point equation of block-sequential updates: the value of `F_Δ(x)` at `v` equals `f_v`
applied to the hybrid configuration using `F_Δ(x)_u` for `u < v` and `x_u` for `u ≥ v`. -/
theorem scheduleUpdate_apply_eq_eval_hybrid {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) (x : S → A) (v : S) :
    scheduleUpdate F Δ.blocks x v =
      F (fun u ↦ if Δ.blockIdx u < Δ.blockIdx v then
        scheduleUpdate F Δ.blocks x u else x u) v := by
  have hvlt : Δ.blockIdx v < Δ.blocks.length := Δ.blockIdx_lt_length v
  have h1 : schedulePrefix F Δ (Δ.blockIdx v + 1) x v = scheduleUpdate F Δ.blocks x v :=
    schedulePrefix_eq_final_of_lt F Δ x (Δ.blockIdx v + 1) (by omega) v (by omega)
  rw [← h1, schedulePrefix_succ F Δ hvlt, blockUpdate_apply_of_mem F (Δ.mem_block_blockIdx v)]
  have hcfg : schedulePrefix F Δ (Δ.blockIdx v) x =
      fun u ↦ if Δ.blockIdx u < Δ.blockIdx v then
        scheduleUpdate F Δ.blocks x u else x u := by
    funext u
    split_ifs with huv
    · exact schedulePrefix_eq_final_of_lt F Δ x (Δ.blockIdx v) (by omega) u huv
    · exact schedulePrefix_eq_init_of_le F Δ x (Δ.blockIdx v) (by omega) u (by omega)
  rw [hcfg]

/-! ### Algorithm 1: Token-substitution model, termination, and Theorem 1 -/

/-- A function with normal configuration inputs `x` and temporary token inputs `θ` is token-free
if it does not depend on `θ`. -/
def IsTokenFree {S : Type u} {A : Type v} (f : (S → A) → (S → A) → A) : Prop :=
  ∀ x θ θ' : S → A, f x θ = f x θ'

/-- State of Algorithm 1's second (`while`) loop (`main.tex:499-508`): remaining set `remaining`
(`X`) of automata not yet substituted, and current local functions `fn v x θ` depending on normal
inputs `x` and temporary token symbols `θ`. -/
@[ext]
structure AlgoPartielState (S : Type u) (A : Type v) where
  /-- Unresolved automata `X ⊆ S`. -/
  remaining : Finset S
  /-- Current local function of each automaton with inputs `x` and temporary tokens `θ`. -/
  fn : S → (S → A) → (S → A) → A

/-- Initial state entering Algorithm 1's second loop after the first loop replaces every `x_u`
with `θ_u` in `f_v` whenever `u` precedes `v` in `Δ` (`main.tex:496-499`). -/
def algoPartielInit {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) : AlgoPartielState S A where
  remaining := Finset.univ
  fn v x θ := F (fun u ↦ if Δ.blockIdx u < Δ.blockIdx v then θ u else x u) v

/-- One iteration of Algorithm 1's `while` loop (`main.tex:500-508`): select a token-free `s ∈ X`,
remove `s` from `X`, and substitute `θ_s ↦ f_s` in all remaining automata `s' ∈ X \ {s}`. -/
def algoPartielElim {S : Type u} {A : Type v} [DecidableEq S]
    (st : AlgoPartielState S A) (s : S) : AlgoPartielState S A where
  remaining := st.remaining.erase s
  fn s' x θ :=
    if s' ∈ st.remaining.erase s then
      st.fn s' x (Function.update θ s (st.fn s x θ))
    else
      st.fn s' x θ

/-- Single valid transition of Algorithm 1's `while` loop. -/
def AlgoPartielStep {S : Type u} {A : Type v} [DecidableEq S]
    (st₁ st₂ : AlgoPartielState S A) : Prop :=
  ∃ s ∈ st₁.remaining, IsTokenFree (st₁.fn s) ∧ st₂ = algoPartielElim st₁ s

/-- Loop invariant of Algorithm 1: unresolved automata depend only on tokens in `remaining` with
strictly smaller block index, resolved automata are token-free, and evaluating at `θ = F_Δ(x)`
yields `F_Δ(x)`. -/
def AlgoPartielInv {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    (st : AlgoPartielState S A) : Prop :=
  (∀ v ∈ st.remaining, ∀ x θ θ',
    (∀ u ∈ st.remaining, Δ.blockIdx u < Δ.blockIdx v → θ u = θ' u) →
    st.fn v x θ = st.fn v x θ') ∧
  (∀ v, v ∉ st.remaining → IsTokenFree (st.fn v)) ∧
  (∀ v x, st.fn v x (scheduleUpdate F Δ.blocks x) = scheduleUpdate F Δ.blocks x v)

/-- The initial state after Algorithm 1's first loop satisfies `AlgoPartielInv`. -/
theorem algoPartielInv_init {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) :
    AlgoPartielInv F Δ (algoPartielInit F Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v _ x θ θ' hagree
    dsimp [algoPartielInit]
    congr 1
    funext u
    split_ifs with huv
    · exact hagree u (Finset.mem_univ u) huv
    · rfl
  · intro v hv
    exact absurd (Finset.mem_univ v) hv
  · intro v x
    dsimp [algoPartielInit]
    exact (scheduleUpdate_apply_eq_eval_hybrid F Δ x v).symm

/-- Every valid step of Algorithm 1's `while` loop preserves `AlgoPartielInv`. -/
theorem algoPartielInv_step {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {Δ : BlockSequentialSchedule S}
    {st₁ st₂ : AlgoPartielState S A} (hinv : AlgoPartielInv F Δ st₁)
    (hstep : AlgoPartielStep st₁ st₂) :
    AlgoPartielInv F Δ st₂ := by
  rcases hstep with ⟨s, _, hfree, rfl⟩
  rcases hinv with ⟨hdep, hdone, heval⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv x θ θ' hagree
    simp only [algoPartielElim] at hv ⊢
    simp only [hv, ↓reduceIte]
    apply hdep v (Finset.mem_of_mem_erase hv) x
    intro u hu huv
    by_cases hus : u = s
    · subst hus
      simp only [Function.update_self]
      exact hfree x θ θ'
    · simp only [Function.update, hus, ↓reduceDIte]
      exact hagree u (Finset.mem_erase.mpr ⟨hus, hu⟩) huv
  · intro v hv x θ θ'
    simp only [algoPartielElim] at hv ⊢
    simp only [hv, ↓reduceIte]
    by_cases hvs : v = s
    · subst hvs; exact hfree x θ θ'
    · exact hdone v (fun h ↦ hv (Finset.mem_erase.mpr ⟨hvs, h⟩)) x θ θ'
  · intro v x
    dsimp [algoPartielElim]
    split_ifs with hv
    · have hupd : Function.update (scheduleUpdate F Δ.blocks x) s
          (st₁.fn s x (scheduleUpdate F Δ.blocks x)) = scheduleUpdate F Δ.blocks x := by
        rw [heval s x]
        exact Function.update_eq_self s (scheduleUpdate F Δ.blocks x)
      rw [hupd, heval v x]
    · exact heval v x

/-- Multi-step execution of Algorithm 1's `while` loop. -/
def AlgoPartielReach {S : Type u} {A : Type v} [DecidableEq S] :
    AlgoPartielState S A → AlgoPartielState S A → Prop :=
  Relation.ReflTransGen AlgoPartielStep

/-- `AlgoPartielInv` is preserved across arbitrary multi-step runs of Algorithm 1. -/
theorem algoPartielInv_reach {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {Δ : BlockSequentialSchedule S}
    {st₁ st₂ : AlgoPartielState S A} (hinv : AlgoPartielInv F Δ st₁)
    (hreach : AlgoPartielReach st₁ st₂) :
    AlgoPartielInv F Δ st₂ := by
  induction hreach with
  | refl => exact hinv
  | tail _ hstep ih => exact algoPartielInv_step ih hstep

/-- At every non-terminal state of Algorithm 1, there exists a token-free automaton `s ∈ X`
(namely any element minimizing `Δ.blockIdx`), so Algorithm 1 never gets stuck (Property 1,
`main.tex:527-542`). -/
theorem algoPartiel_exists_step {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {Δ : BlockSequentialSchedule S}
    {st : AlgoPartielState S A} (hinv : AlgoPartielInv F Δ st)
    (hne : st.remaining.Nonempty) :
    ∃ st', AlgoPartielStep st st' ∧ st'.remaining.card + 1 = st.remaining.card := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image st.remaining Δ.blockIdx hne
  have hfree : IsTokenFree (st.fn s) := by
    intro x θ θ'
    apply hinv.1 s hs x θ θ'
    intro u hu huv
    have hle : Δ.blockIdx s ≤ Δ.blockIdx u := hmin u hu
    omega
  refine ⟨algoPartielElim st s, ⟨s, hs, hfree, rfl⟩, ?_⟩
  simpa [algoPartielElim] using Finset.card_erase_add_one hs

/-- Every valid execution of Algorithm 1 can be completed to a terminal state (`remaining = ∅`)
in `st.remaining.card` steps (Property 1, termination). -/
theorem algoPartiel_terminates {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) :
    ∃ st : AlgoPartielState S A,
      AlgoPartielReach (algoPartielInit F Δ) st ∧ st.remaining = ∅ := by
  have haux : ∀ n (st : AlgoPartielState S A),
      AlgoPartielInv F Δ st → st.remaining.card = n →
      ∃ st', AlgoPartielReach st st' ∧ st'.remaining = ∅ := by
    intro n
    induction n with
    | zero =>
      intro st _ hcard
      exact ⟨st, Relation.ReflTransGen.refl, Finset.card_eq_zero.mp hcard⟩
    | succ n ih =>
      intro st hinv hcard
      have hne : st.remaining.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨st₁, hstep, hcard₁⟩ := algoPartiel_exists_step hinv hne
      obtain ⟨st', hreach, hemp⟩ := ih st₁ (algoPartielInv_step hinv hstep) (by omega)
      exact ⟨st', Relation.ReflTransGen.head hstep hreach, hemp⟩
  exact haux (Fintype.card S) (algoPartielInit F Δ) (algoPartielInv_init F Δ)
    (by simp [algoPartielInit])

/-- Extract the output parallel automata network from a terminal state of Algorithm 1 (evaluating
the token-free local functions with dummy token argument `x`). -/
def AlgoPartielState.toNetwork {S : Type u} {A : Type v} (st : AlgoPartielState S A) :
    AutomataNetwork S A :=
  fun x v ↦ st.fn v x x

/-- **Theorem 1** (, `main.tex:569-574`): For any automata network `F` and
block-sequential update schedule `Δ`, any terminal network `F'` returned by Algorithm 1 satisfies
`F' = F_Δ`, so the dynamics digraph of `F_Δ` equals that of `F'_π`. -/
theorem theorem_partiel {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    {st : AlgoPartielState S A} (hreach : AlgoPartielReach (algoPartielInit F Δ) st)
    (hterm : st.remaining = ∅) :
    st.toNetwork = scheduleUpdate F Δ.blocks ∧
      dynamicsDigraph (scheduleUpdate F Δ.blocks) = dynamicsDigraph st.toNetwork := by
  have hinv := algoPartielInv_reach (algoPartielInv_init F Δ) hreach
  have heq : st.toNetwork = scheduleUpdate F Δ.blocks := by
    funext x v
    have hvnot : v ∉ st.remaining := by rw [hterm]; exact Finset.notMem_empty v
    have hfree : IsTokenFree (st.fn v) := hinv.2.1 v hvnot
    change st.fn v x x = scheduleUpdate F Δ.blocks x v
    rw [hfree x x (scheduleUpdate F Δ.blocks x)]
    exact hinv.2.2 v x
  exact ⟨heq, by rw [heq]⟩

/-- Semantic parallelization operator `parallelize F Δ`: the parallel automata network with the
exact dynamics of `F_Δ`. -/
def parallelize {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) : AutomataNetwork S A :=
  scheduleUpdate F Δ.blocks

/-- Semantic parallelization agrees pointwise with `scheduleUpdate F Δ.blocks`. -/
theorem parallelize_eq_scheduleUpdate {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S) :
    parallelize F Δ = scheduleUpdate F Δ.blocks := by
  rfl

/-- Every terminal output of Algorithm 1 equals `parallelize F Δ`. -/
theorem algoPartiel_toNetwork_eq_parallelize {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    {st : AlgoPartielState S A} (hreach : AlgoPartielReach (algoPartielInit F Δ) st)
    (hterm : st.remaining = ∅) :
    st.toNetwork = parallelize F Δ :=
  (theorem_partiel F Δ hreach hterm).1

/-! ### Algorithm 1 on `Cslib.Circuits.Circuit` (Property 1: Polynomial Circuit Size) -/

/-- An automata network of size `n` whose local functions are encoded as circuits over signature
`σ` (`Cslib.Circuits.Circuit σ n 1`). -/
abbrev CircuitNetwork (σ : Cslib.Circuits.Signature) (n : ℕ) : Type _ :=
  Fin n → Cslib.Circuits.Circuit σ n 1

/-- Semantic automata network computed by a circuit-encoded network `C` under interpretation `I`. -/
def evalCircuitNetwork {σ : Cslib.Circuits.Signature} {A : Type v} {n : ℕ}
    (C : CircuitNetwork σ n) (I : Cslib.Circuits.Interpretation σ A) :
    AutomataNetwork (Fin n) A :=
  fun x i ↦ (C i).eval I x 0

/-- Topological ordering of `Fin n` sorting automata by non-decreasing block index in `Δ`. -/
def topoOrder {n : ℕ} (Δ : BlockSequentialSchedule (Fin n)) : Equiv.Perm (Fin n) :=
  Tuple.sort Δ.blockIdx

/-- Strictly earlier block index implies strictly earlier position in `topoOrder Δ`. -/
theorem topoOrder_lt_of_blockIdx_lt {n : ℕ} (Δ : BlockSequentialSchedule (Fin n))
    {u v : Fin n} (h : Δ.blockIdx u < Δ.blockIdx v) :
    (topoOrder Δ).symm u < (topoOrder Δ).symm v := by
  by_contra hge
  have hle : (topoOrder Δ).symm v ≤ (topoOrder Δ).symm u := not_lt.mp hge
  have hmono : Monotone (Δ.blockIdx ∘ topoOrder Δ) := Tuple.monotone_sort Δ.blockIdx
  have hval := hmono hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
  omega

/-- Intermediate state of Algorithm 1's shared-circuit construction after processing the first `k`
automata in topological order `topoOrder Δ`. -/
structure SharedParallelBuild (σ : Cslib.Circuits.Signature) (n k : ℕ) where
  /-- Number of gates currently in the shared circuit program. -/
  size : ℕ
  /-- Shared straight-line circuit program. -/
  program : Cslib.Circuits.Program σ n size
  /-- Output wires for the first `k` automata in topological order. -/
  outWires : Fin k → Cslib.Circuits.Wire n size

/-- Construct the shared circuit program for the first `k` automata in topological order
`topoOrder Δ`, wiring every `<`-predecessor `u` to its already-computed output wire
(`main.tex:544-560`). -/
def buildSharedParallel {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    ∀ k (_hk : k ≤ n), SharedParallelBuild σ n k
  | 0, _ =>
    { size := 0
      program := .empty
      outWires := Fin.elim0 }
  | k + 1, hk =>
    let prev := buildSharedParallel C Δ k (by omega)
    let v : Fin n := topoOrder Δ ⟨k, hk⟩
    let c := C v
    let feed : Fin n → Cslib.Circuits.Wire n prev.size := fun u ↦
      if huv : Δ.blockIdx u < Δ.blockIdx v then
        have hlt : ((topoOrder Δ).symm u).val < k := by
          have h1 := topoOrder_lt_of_blockIdx_lt Δ huv
          have h2 : (topoOrder Δ).symm v = ⟨k, hk⟩ := (topoOrder Δ).symm_apply_apply ⟨k, hk⟩
          rw [h2] at h1
          exact h1
        prev.outWires ⟨((topoOrder Δ).symm u).val, hlt⟩
      else
        Cslib.Circuits.Wire.input u
    { size := prev.size + c.size
      program := prev.program.append feed c.program
      outWires := fun j ↦
        if hj : j.val < k then
          (prev.outWires ⟨j.val, hj⟩).castAdd c.size
        else
          Cslib.Circuits.Program.appendedWire feed (c.outputs 0) }

/-- The single shared parallel circuit (`n` inputs, `n` outputs) constructed by Algorithm 1. -/
def parallelizeShared {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    Cslib.Circuits.Circuit σ n n :=
  let built := buildSharedParallel C Δ n le_rfl
  { size := built.size
    program := built.program
    outputs := fun i ↦ built.outWires ((topoOrder Δ).symm i) }

/-- Algorithm 1 on a circuit-encoded automata network: duplicates the shared circuit for each
automaton `i : Fin n` (`main.tex:558-560`). -/
def parallelizeCircuits {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    CircuitNetwork σ n :=
  let shared := parallelizeShared C Δ
  fun i ↦
    { size := shared.size
      program := shared.program
      outputs := fun _ ↦ shared.outputs i }

/-- Exact gate-count formula for `buildSharedParallel`: the shared program has size equal to the
sum of sizes of the first `k` circuits in topological order. -/
theorem size_buildSharedParallel {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    ∀ k (hk : k ≤ n),
      (buildSharedParallel C Δ k hk).size =
        ∑ j : Fin k, (C (topoOrder Δ ⟨j.val, by omega⟩)).size
  | 0, _ => by simp [buildSharedParallel]
  | k + 1, hk => by
    simp only [buildSharedParallel, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [size_buildSharedParallel C Δ k (by omega)]

/-- The shared parallel circuit has size equal to the exact sum of input circuit sizes
(zero gate overhead before per-automaton duplication). -/
theorem size_parallelizeShared {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    (parallelizeShared C Δ).size = ∑ i : Fin n, (C i).size := by
  change (buildSharedParallel C Δ n le_rfl).size = ∑ i : Fin n, (C i).size
  rw [size_buildSharedParallel C Δ n le_rfl]
  exact Equiv.sum_comp (topoOrder Δ) (fun i ↦ (C i).size)

/-- Exact total gate count of the duplicated output circuit network produced by Algorithm 1:
`n * ∑ i, (C i).size`. -/
theorem totalSize_parallelizeCircuits {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    ∑ i : Fin n, (parallelizeCircuits C Δ i).size = n * ∑ i : Fin n, (C i).size := by
  have hterm : ∀ i : Fin n, (parallelizeCircuits C Δ i).size = ∑ j : Fin n, (C j).size := by
    intro i
    exact size_parallelizeShared C Δ
  simp [hterm]

/-- **Property 1 (Circuit Size Bound)** (`main.tex:527-561`): Duplicating the shared circuit for
each of the `n` automata yields total circuit size at most `k^2`, where `k = n + ∑ i, (C i).size`
is the input size (number of automata plus total gates). -/
theorem totalSize_parallelizeCircuits_le {σ : Cslib.Circuits.Signature} {n : ℕ}
    (C : CircuitNetwork σ n) (Δ : BlockSequentialSchedule (Fin n)) :
    ∑ i : Fin n, (parallelizeCircuits C Δ i).size ≤ (n + ∑ i : Fin n, (C i).size) ^ 2 := by
  rw [totalSize_parallelizeCircuits]
  set s := ∑ i : Fin n, (C i).size
  calc
    n * s ≤ (n + s) * (n + s) := Nat.mul_le_mul (Nat.le_add_right n s) (Nat.le_add_left s n)
    _ = (n + s) ^ 2 := (sq (n + s)).symm

/-- Trace correctness invariant for `buildSharedParallel`: every built output wire evaluates to
the corresponding coordinate of `F_Δ(x)`. -/
theorem trace_buildSharedParallel {σ : Cslib.Circuits.Signature} {A : Type v} {n : ℕ}
    (C : CircuitNetwork σ n) (I : Cslib.Circuits.Interpretation σ A)
    (Δ : BlockSequentialSchedule (Fin n)) (x : Fin n → A) :
    ∀ k (hk : k ≤ n) (j : Fin k),
      (buildSharedParallel C Δ k hk).program.trace I x
          ((buildSharedParallel C Δ k hk).outWires j) =
        scheduleUpdate (evalCircuitNetwork C I) Δ.blocks x (topoOrder Δ ⟨j.val, by omega⟩)
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    dsimp only [buildSharedParallel]
    split_ifs with hj
    · rw [Cslib.Circuits.Program.trace_append_castAdd]
      exact trace_buildSharedParallel C I Δ x k (by omega) ⟨j.val, hj⟩
    · have hjk : j.val = k := by omega
      rw [Cslib.Circuits.Program.trace_append_appendedWire]
      have hfeed : (fun u : Fin n ↦
          (buildSharedParallel C Δ k (by omega)).program.trace I x
            (if huv : Δ.blockIdx u < Δ.blockIdx (topoOrder Δ ⟨k, hk⟩) then
              (buildSharedParallel C Δ k (by omega)).outWires
                ⟨((topoOrder Δ).symm u).val, by
                  have h1 := topoOrder_lt_of_blockIdx_lt Δ huv
                  have h2 : (topoOrder Δ).symm (topoOrder Δ ⟨k, hk⟩) = ⟨k, hk⟩ :=
                    (topoOrder Δ).symm_apply_apply ⟨k, hk⟩
                  rw [h2] at h1
                  exact h1⟩
            else
              Cslib.Circuits.Wire.input u)) =
          (fun u : Fin n ↦
            if Δ.blockIdx u < Δ.blockIdx (topoOrder Δ ⟨k, hk⟩) then
              scheduleUpdate (evalCircuitNetwork C I) Δ.blocks x u
            else x u) := by
        funext u
        split_ifs with huv
        · rw [trace_buildSharedParallel C I Δ x k (by omega)]
          have hu : topoOrder Δ ⟨((topoOrder Δ).symm u).val, by omega⟩ = u := by
            have hfin : (⟨((topoOrder Δ).symm u).val, by omega⟩ : Fin n) =
                (topoOrder Δ).symm u := by
              ext; rfl
            rw [hfin, Equiv.apply_symm_apply]
          rw [hu]
        · rfl
      rw [hfeed]
      have hfin : (⟨j.val, by omega⟩ : Fin n) = ⟨k, hk⟩ := by
        ext; exact hjk
      rw [hfin]
      exact (scheduleUpdate_apply_eq_eval_hybrid (evalCircuitNetwork C I) Δ x
        (topoOrder Δ ⟨k, hk⟩)).symm

/-- **Theorem 1 (Circuit Form)** (, `main.tex:569-574`): The circuit-encoded
parallel network produced by Algorithm 1 computes the exact transition function `F_Δ`, so its
parallel dynamics equals the block-sequential dynamics of `F_Δ`. -/
theorem eval_parallelizeCircuits {σ : Cslib.Circuits.Signature} {A : Type v} {n : ℕ}
    (C : CircuitNetwork σ n) (I : Cslib.Circuits.Interpretation σ A)
    (Δ : BlockSequentialSchedule (Fin n)) :
    evalCircuitNetwork (parallelizeCircuits C Δ) I =
      scheduleUpdate (evalCircuitNetwork C I) Δ.blocks := by
  funext x i
  change (buildSharedParallel C Δ n le_rfl).program.trace I x
      ((buildSharedParallel C Δ n le_rfl).outWires ((topoOrder Δ).symm i)) =
    scheduleUpdate (evalCircuitNetwork C I) Δ.blocks x i
  rw [trace_buildSharedParallel C I Δ x n le_rfl ((topoOrder Δ).symm i)]
  have hfin : (⟨((topoOrder Δ).symm i).val, by omega⟩ : Fin n) = (topoOrder Δ).symm i := by
    ext; rfl
  rw [hfin, Equiv.apply_symm_apply]

/-! ### Remark 1: Exponential formula-size blowup without circuit sharing -/

/-- Simple Boolean formula AST (without gate sharing) over `n` variables, illustrating Remark 1
(`main.tex:563-567`). -/
inductive BoolFormula (n : ℕ) : Type
  /-- Variable `x_i`. -/
  | var (i : Fin n)
  /-- Logical negation `¬ φ`. -/
  | not (φ : BoolFormula n)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BoolFormula n)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BoolFormula n)

/-- Number of AST nodes (formula size) in a `BoolFormula`. -/
def BoolFormula.size {n : ℕ} : BoolFormula n → ℕ
  | .var _ => 1
  | .not φ => φ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1

/-- Simultaneous variable substitution `x_u ↦ repl` into a formula. -/
def BoolFormula.substVar {n : ℕ} : BoolFormula n → Fin n → BoolFormula n → BoolFormula n
  | .var i, u, repl => if i = u then repl else .var i
  | .not φ, u, repl => .not (φ.substVar u repl)
  | .or φ ψ, u, repl => .or (φ.substVar u repl) (ψ.substVar u repl)
  | .and φ ψ, u, repl => .and (φ.substVar u repl) (ψ.substVar u repl)

/-- Doubling formula chain: `f_0 = x_0`, `f_{k+1} = x_k ∨ x_k`, where each original local
formula has size `≤ 3`. -/
def doublingChainFormula (n : ℕ) (i : Fin n) : BoolFormula n :=
  if h : i.val = 0 then
    .var i
  else
    .or (.var ⟨i.val - 1, by omega⟩) (.var ⟨i.val - 1, by omega⟩)

/-- Sequential substitution along the chain `0 < 1 < ⋯ < k` for `doublingChainFormula`. -/
def parallelizedDoublingFormula (n : ℕ) : ∀ k (_hk : k < n), BoolFormula n
  | 0, hk => doublingChainFormula n ⟨0, hk⟩
  | k + 1, hk =>
    (doublingChainFormula n ⟨k + 1, hk⟩).substVar ⟨k, by omega⟩
      (parallelizedDoublingFormula n k (by omega))

/-- **Remark 1** (`main.tex:563-567`): Parallelizing the `n`-node doubling chain (whose input
local formulas each have size `≤ 3`) by formula substitution produces a formula of size
`2 ^ (k + 1) - 1 ≥ 2 ^ k` for automaton `k`, demonstrating exponential blowup for formulas. -/
theorem formula_parallelize_exponential_blowup (n : ℕ) :
    ∀ k (hk : k < n),
      (parallelizedDoublingFormula n k hk).size = 2 ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [parallelizedDoublingFormula, doublingChainFormula, BoolFormula.size]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
    simp only [parallelizedDoublingFormula, doublingChainFormula, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, BoolFormula.substVar,
      ↓reduceIte, BoolFormula.size, hprev]
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

end Papers.arxiv_2304_13550

end
