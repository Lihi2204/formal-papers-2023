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

public import Papers.arxiv_2304_13550.Parallelization

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Size-Reducing Parallelization Algorithm (Algorithm 2 and Theorem 2)

This module formalizes the second part of Section 3 of Pacôme Perrotin and
Sylvain Sené, *Turning block-sequential automata networks into smaller parallel networks with
isomorphic limit dynamics* (`arXiv:2304.13550`):

* Substitution merging (`substMerge`): replacing every reference to `x_u` by `g(x_v)` whenever
  `∀ x, f_u(x) = g(f_v(x))`, which preserves limit dynamics (`limitDynamicsIso_substMerge`) and
  removes all outgoing influence edges of `u` when `u ≠ v` (`not_influences_substMerge`).
* Uninfluencing-automaton deletion (`deleteNode`): removing an automaton `u` with no accessible
  neighbor in `G_I(F')`, which preserves limit dynamics (`limitDynamicsIso_deleteNode`).
* `SubNetwork`, `AlgoParaStep`, and `AlgoParaReach`: exact non-deterministic execution of
  Algorithm 2 (, `main.tex:601-628`).
* `AlgoParaRedStep`, `AlgoParaRedReach`, and `IsAlgoParaNormalForm`: strictly size-decreasing
  atomic merge-and-delete / delete reduction steps guaranteed to terminate at a normal form.
* Theorem 2 (, `main.tex:667-672`): every network `F'` produced by
  Algorithm 2 on `F_Δ` has size at most `|S|` and parallel limit dynamics isomorphic to the
  limit dynamics of `F_Δ`.

## Main definitions

* `substMerge`, `extendConfig`, `deleteNode`: elementary network-reduction operations.
* `SubNetwork`: an automata network restricted to a subset `carrier : Finset S`.
* `AlgoParaStep`, `AlgoParaReach`: non-deterministic substitution and deletion steps of
  Algorithm 2.
* `AlgoParaRedStep`, `AlgoParaRedReach`, `IsAlgoParaNormalForm`: strictly size-decreasing
  normalizing variant of Algorithm 2.

## Main results

* `limitDynamicsIso_substMerge`: substitution merging preserves limit dynamics.
* `limitDynamicsIso_deleteNode`: deleting an uninfluencing automaton preserves limit dynamics.
* `theorem_eq_limit`: **Theorem 2**, proving both size reduction
  `N'.carrier.card ≤ Fintype.card S` and `LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net`.
* `algoParaRed_terminates`: every `SubNetwork` reduces in at most `carrier.card` steps to a
  normal form with isomorphic limit dynamics.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### Elementary operations: substitution merging and node deletion -/

/-- Substitute `x_u ↦ g (x_v)` into every local function of `F` (`main.tex:616-619`). -/
def substMerge {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (u v : S) (g : A → A) : AutomataNetwork S A :=
  fun x w ↦ F (Function.update x u (g (x v))) w

/-- Evaluation formula for `substMerge`. -/
theorem substMerge_apply {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (u v : S) (g : A → A) (x : S → A) (w : S) :
    substMerge F u v g x w = F (Function.update x u (g (x v))) w := by
  rfl

/-- If `u` does not influence `w`, substituting `x_u ↦ g (x_v)` leaves `f_w` unchanged, so
global substitution agrees extensionally with substituting only in out-neighbors of `u`. -/
theorem substMerge_eq_of_not_influences {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u v w : S} (g : A → A) (hni : ¬ Influences F u w) (x : S → A) :
    substMerge F u v g x w = F x w :=
  eq_update_of_not_influences hni x (g (x v))

/-- After substituting `x_u ↦ g (x_v)` with `u ≠ v`, automaton `u` influences no automaton
(`main.tex:688-689`). -/
theorem not_influences_substMerge {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) {u v : S} (huv : u ≠ v) (g : A → A) (w : S) :
    ¬ Influences (substMerge F u v g) u w := by
  rw [not_influences_iff]
  intro x x' hagree
  dsimp [substMerge]
  have hv : x v = x' v := hagree v huv.symm
  have hupd : Function.update x u (g (x v)) = Function.update x' u (g (x' v)) := by
    funext k
    by_cases hku : k = u
    · subst hku; simp [hv]
    · simp [Function.update, hku, hagree k hku]
  rw [hupd]

/-- Substitution merging preserves limit dynamics whenever `∀ x, f_u(x) = g(f_v(x))`. -/
theorem limitDynamicsIso_substMerge {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u v : S} {g : A → A}
    (heq : ∀ x : S → A, F x u = g (F x v)) :
    LimitDynamicsIso (substMerge F u v g) F := by
  let φ : (S → A) → (S → A) := fun x ↦ Function.update x u (g (x v))
  have h1 : substMerge F u v g = F ∘ φ := rfl
  have h2 : φ ∘ F = F := by
    funext x k
    change Function.update (F x) u (g (F x v)) k = F x k
    by_cases hku : k = u
    · subst hku; simp [heq x]
    · simp [Function.update, hku]
  have hiso := limitDynamicsIso_of_comp_swap φ F
  rwa [← h1, h2] at hiso

/-- Extend a configuration on `{ w : S // w ≠ u }` to `S` by assigning `a₀` at `u`. -/
def extendConfig {S : Type u} {A : Type v} [DecidableEq S]
    (u : S) (a₀ : A) (y : { w : S // w ≠ u } → A) : S → A :=
  fun k ↦ if hk : k = u then a₀ else y ⟨k, hk⟩

/-- Automata network obtained by deleting automaton `u` (using fallback value `a₀` at `u`). -/
def deleteNode {S : Type u} {A : Type v} [DecidableEq S]
    (F : AutomataNetwork S A) (u : S) (a₀ : A) :
    AutomataNetwork { w : S // w ≠ u } A :=
  fun y w ↦ F (extendConfig u a₀ y) w.val

/-- When `u` influences no automaton, `deleteNode F u a₀` is independent of the fallback value
`a₀`. -/
theorem deleteNode_eq_of_not_influences {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u : S} (hno : ∀ w : S, ¬ Influences F u w) (a₀ a₁ : A) :
    deleteNode F u a₀ = deleteNode F u a₁ := by
  funext y w
  apply eq_of_not_influences (hno w.val)
  intro k hk
  simp [extendConfig, hk]

/-- Deleting an automaton `u` with no accessible neighbor in `G_I(F)` preserves limit dynamics
(`main.tex:692-701`). -/
theorem limitDynamicsIso_deleteNode {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {u : S} (a₀ : A)
    (hno : ∀ w : S, ¬ Influences F u w) :
    LimitDynamicsIso F (deleteNode F u a₀) := by
  let π : (S → A) → ({ w : S // w ≠ u } → A) := fun x w ↦ x w.val
  let ψ : ({ w : S // w ≠ u } → A) → (S → A) := fun y ↦ F (extendConfig u a₀ y)
  have h1 : F = ψ ∘ π := by
    funext x w
    change F x w = F (extendConfig u a₀ (π x)) w
    apply eq_of_not_influences (hno w)
    intro k hk
    simp [extendConfig, π, hk]
  have h2 : deleteNode F u a₀ = π ∘ ψ := rfl
  have hiso := limitDynamicsIso_of_comp_swap π ψ
  rwa [← h1, ← h2] at hiso

/-! ### Sub-networks and Algorithm 2 execution relations -/

/-- An automata network supported on an active subset `carrier ⊆ S` of automata. -/
@[ext]
structure SubNetwork (S : Type u) (A : Type v) where
  /-- Active subset of automata. -/
  carrier : Finset S
  /-- Global transition function on configurations over `carrier`. -/
  net : AutomataNetwork { w : S // w ∈ carrier } A

/-- View a full automata network `F` on `S` as a `SubNetwork` on `Finset.univ`. -/
@[expose]
def SubNetwork.ofFull {S : Type u} {A : Type v} [Fintype S]
    (F : AutomataNetwork S A) : SubNetwork S A where
  carrier := Finset.univ
  net x w := F (fun s ↦ x ⟨s, Finset.mem_univ s⟩) w.val

/-- The carrier of `SubNetwork.ofFull F` is `Finset.univ`. -/
@[simp]
theorem SubNetwork.ofFull_carrier {S : Type u} {A : Type v} [Fintype S]
    (F : AutomataNetwork S A) :
    (SubNetwork.ofFull F).carrier = Finset.univ := by
  rfl

/-- Passing from `F` to `SubNetwork.ofFull F` preserves limit dynamics. -/
theorem limitDynamicsIso_ofFull {S : Type u} {A : Type v} [Fintype S]
    (F : AutomataNetwork S A) :
    LimitDynamicsIso F (SubNetwork.ofFull F).net := by
  let e : (S → A) ≃ ({ w : S // w ∈ (Finset.univ : Finset S) } → A) :=
    { toFun := fun x w ↦ x w.val
      invFun := fun y s ↦ y ⟨s, Finset.mem_univ s⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine limitDynamicsIso_of_conj e fun x ↦ ?_
  funext w
  rfl

/-- Substitution step on a `SubNetwork`: replace `x_u ↦ g (x_v)` in every local function. -/
@[expose]
def SubNetwork.substStep {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u v : N.carrier) (g : A → A) : SubNetwork S A where
  carrier := N.carrier
  net := substMerge N.net u v g

/-- The carrier of `N.substStep u v g` equals `N.carrier`. -/
@[simp]
theorem SubNetwork.substStep_carrier {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u v : N.carrier) (g : A → A) :
    (N.substStep u v g).carrier = N.carrier := by
  rfl

/-- Deletion step on a `SubNetwork`: remove automaton `u` from `N.carrier` using fallback `a₀`. -/
@[expose]
def SubNetwork.deleteStep {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u : N.carrier) (a₀ : A) : SubNetwork S A where
  carrier := N.carrier.erase u.val
  net y w :=
    N.net
      (fun k ↦ if hk : k.val = u.val then a₀
        else y ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩)
      ⟨w.val, Finset.mem_of_mem_erase w.property⟩

/-- The carrier of `N.deleteStep u a₀` is `N.carrier.erase u.val`. -/
@[simp]
theorem SubNetwork.deleteStep_carrier {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u : N.carrier) (a₀ : A) :
    (N.deleteStep u a₀).carrier = N.carrier.erase u.val := by
  rfl

/-- Local transition function of `N.deleteStep u a₀`. -/
theorem SubNetwork.deleteStep_net {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u : N.carrier) (a₀ : A)
    (y : (N.deleteStep u a₀).carrier → A) (w : (N.deleteStep u a₀).carrier) :
    (N.deleteStep u a₀).net y w =
      N.net
        (fun k ↦ if hk : k.val = u.val then a₀
          else y ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩)
        ⟨w.val, Finset.mem_of_mem_erase w.property⟩ :=
  rfl

/-- Deleting a node from a `SubNetwork` preserves limit dynamics when it has no out-neighbors. -/
theorem limitDynamicsIso_deleteStep {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} {u : N.carrier} (a₀ : A)
    (hno : ∀ w : N.carrier, ¬ Influences N.net u w) :
    LimitDynamicsIso N.net (N.deleteStep u a₀).net := by
  let e : { w : N.carrier // w ≠ u } ≃ { w : S // w ∈ N.carrier.erase u.val } :=
    { toFun := fun w ↦ ⟨w.val.val, Finset.mem_erase.mpr ⟨fun h ↦ w.property (Subtype.ext h),
        w.val.property⟩⟩
      invFun := fun w ↦ ⟨⟨w.val, Finset.mem_of_mem_erase w.property⟩,
        fun h ↦ (Finset.mem_erase.mp w.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let cfgEquiv : ({ w : N.carrier // w ≠ u } → A) ≃
      ({ w : S // w ∈ N.carrier.erase u.val } → A) :=
    Equiv.arrowCongr e (Equiv.refl A)
  have h1 : LimitDynamicsIso N.net (deleteNode N.net u a₀) :=
    limitDynamicsIso_deleteNode a₀ hno
  have h2 : LimitDynamicsIso (deleteNode N.net u a₀) (N.deleteStep u a₀).net := by
    refine limitDynamicsIso_of_conj cfgEquiv fun y ↦ ?_
    funext w
    change deleteNode N.net u a₀ y (e.symm w) =
      N.net (fun k ↦ if hk : k.val = u.val then a₀
        else y (e.symm ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩))
        ⟨w.val, Finset.mem_of_mem_erase w.property⟩
    dsimp [deleteNode]
    congr 1
    funext k
    by_cases hk : k.val = u.val
    · have hku : k = u := Subtype.ext hk
      simp [extendConfig, hku]
    · have hku : k ≠ u := fun h ↦ hk (congrArg Subtype.val h)
      simp [extendConfig, hk, hku, e]
  exact limitDynamicsIso_trans h1 h2

/-- Lift a configuration on `N.carrier.erase u` to `N.carrier` by setting coordinate `u` to
`g (y v)`. -/
def SubNetwork.liftMerge {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} (u v : N.carrier) (g : A → A) (huv : u ≠ v)
    (y : { w : S // w ∈ N.carrier.erase u.val } → A) (k : N.carrier) : A :=
  if hk : k.val = u.val then
    g (y ⟨v.val, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.property⟩⟩)
  else
    y ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩

/-- Value of `liftMerge` at the merged coordinate `u`. -/
theorem SubNetwork.liftMerge_self {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} {u v : N.carrier} (g : A → A) (huv : u ≠ v)
    (y : { w : S // w ∈ N.carrier.erase u.val } → A) {k : N.carrier} (hk : k.val = u.val) :
    SubNetwork.liftMerge u v g huv y k =
      g (y ⟨v.val, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.property⟩⟩) := by
  simp [SubNetwork.liftMerge, hk]

/-- Value of `liftMerge` at any coordinate `k ≠ u`. -/
theorem SubNetwork.liftMerge_of_ne {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} {u v : N.carrier} (g : A → A) (huv : u ≠ v)
    (y : { w : S // w ∈ N.carrier.erase u.val } → A) {k : N.carrier} (hk : k.val ≠ u.val) :
    SubNetwork.liftMerge u v g huv y k =
      y ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩ := by
  simp [SubNetwork.liftMerge, hk]

/-- Atomic merge-and-delete step on a `SubNetwork`: substitute `x_u ↦ g (x_v)` (`u ≠ v`) and
remove `u` from `N.carrier`. Does not depend on any fallback symbol. -/
@[expose]
def SubNetwork.mergeDeleteStep {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u v : N.carrier) (g : A → A) (huv : u ≠ v) : SubNetwork S A where
  carrier := N.carrier.erase u.val
  net y w := N.net (SubNetwork.liftMerge u v g huv y) ⟨w.val, Finset.mem_of_mem_erase w.property⟩

/-- The carrier of `N.mergeDeleteStep u v g huv` is `N.carrier.erase u.val`. -/
@[simp]
theorem SubNetwork.mergeDeleteStep_carrier {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u v : N.carrier) (g : A → A) (huv : u ≠ v) :
    (N.mergeDeleteStep u v g huv).carrier = N.carrier.erase u.val := by
  rfl

/-- Local transition function of `N.mergeDeleteStep u v g huv`. -/
theorem SubNetwork.mergeDeleteStep_net {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) (u v : N.carrier) (g : A → A) (huv : u ≠ v)
    (y : (N.mergeDeleteStep u v g huv).carrier → A) (w : (N.mergeDeleteStep u v g huv).carrier) :
    (N.mergeDeleteStep u v g huv).net y w =
      N.net (SubNetwork.liftMerge u v g huv y) ⟨w.val, Finset.mem_of_mem_erase w.property⟩ :=
  rfl

/-- `mergeDeleteStep` equals `substStep` followed by `deleteStep` (for any fallback `a₀`). -/
theorem SubNetwork.mergeDeleteStep_eq_deleteStep_substStep {S : Type u} {A : Type v}
    [DecidableEq S] (N : SubNetwork S A) (u v : N.carrier) (g : A → A) (huv : u ≠ v) (a₀ : A) :
    N.mergeDeleteStep u v g huv = (N.substStep u v g).deleteStep u a₀ := by
  refine SubNetwork.ext rfl (heq_of_eq ?_)
  funext y w
  dsimp [SubNetwork.mergeDeleteStep, SubNetwork.deleteStep, SubNetwork.substStep, substMerge]
  congr 1
  funext k
  by_cases hk : k.val = u.val
  · have hku : k = u := Subtype.ext hk
    have hvu : v.val ≠ u.val := fun h ↦ huv (Subtype.ext h.symm)
    simp [SubNetwork.liftMerge, hku, hvu]
  · have hku : k ≠ u := fun h ↦ hk (congrArg Subtype.val h)
    simp [SubNetwork.liftMerge, hk, hku, Function.update]

/-- Atomic merge-and-delete preserves limit dynamics whenever `∀ x, N.net x u = g (N.net x v)`. -/
theorem limitDynamicsIso_mergeDeleteStep {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} {u v : N.carrier} {g : A → A} (huv : u ≠ v)
    (heq : ∀ x, N.net x u = g (N.net x v)) :
    LimitDynamicsIso N.net (N.mergeDeleteStep u v g huv).net := by
  have h1 : LimitDynamicsIso (substMerge N.net u v g) N.net :=
    limitDynamicsIso_substMerge heq
  let π : (N.carrier → A) → ({ w : S // w ∈ N.carrier.erase u.val } → A) :=
    fun x w ↦ x ⟨w.val, Finset.mem_of_mem_erase w.property⟩
  let ψ : ({ w : S // w ∈ N.carrier.erase u.val } → A) → (N.carrier → A) :=
    fun y ↦ N.net (SubNetwork.liftMerge u v g huv y)
  have hcomp₁ : ψ ∘ π = substMerge N.net u v g := by
    funext x w
    dsimp [ψ, π, substMerge]
    congr 1
    funext k
    by_cases hk : k.val = u.val
    · have hku : k = u := Subtype.ext hk
      simp [SubNetwork.liftMerge, hku]
    · have hku : k ≠ u := fun h ↦ hk (congrArg Subtype.val h)
      simp [SubNetwork.liftMerge, hk, hku, Function.update]
  have hcomp₂ : π ∘ ψ = (N.mergeDeleteStep u v g huv).net := rfl
  have h2 : LimitDynamicsIso (substMerge N.net u v g) (N.mergeDeleteStep u v g huv).net := by
    rw [← hcomp₁, ← hcomp₂]
    exact limitDynamicsIso_of_comp_swap π ψ
  exact limitDynamicsIso_trans (limitDynamicsIso_symm h1) h2

/-- Single step of Algorithm 2 (, `main.tex:615-625`): either substitute
`x_u ↦ g(x_v)` when `∀ x, f_u(x) = g(f_v(x))`, or delete an automaton `u` with no out-neighbors. -/
inductive AlgoParaStep {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop
  /-- Substitute `x_u ↦ g(x_v)` throughout the network whenever `f_u = g ∘ f_v`. -/
  | subst {N : SubNetwork S A} (u v : N.carrier) (g : A → A)
      (heq : ∀ x, N.net x u = g (N.net x v)) :
      AlgoParaStep N (N.substStep u v g)
  /-- Remove an automaton `u` that influences no automaton in `N`. -/
  | delete {N : SubNetwork S A} (u : N.carrier) (a₀ : A)
      (hno : ∀ w, ¬ Influences N.net u w) :
      AlgoParaStep N (N.deleteStep u a₀)

/-- Multi-step execution of Algorithm 2 after Algorithm 1. -/
def AlgoParaReach {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop :=
  Relation.ReflTransGen AlgoParaStep

/-- Every single step of Algorithm 2 does not increase carrier size and preserves limit dynamics. -/
theorem algoParaStep_sound {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hstep : AlgoParaStep N₁ N₂) :
    N₂.carrier.card ≤ N₁.carrier.card ∧ LimitDynamicsIso N₁.net N₂.net := by
  cases hstep with
  | subst u v g heq =>
    exact ⟨le_rfl, limitDynamicsIso_symm (limitDynamicsIso_substMerge heq)⟩
  | delete u a₀ hno =>
    refine ⟨?_, limitDynamicsIso_deleteStep a₀ hno⟩
    dsimp [SubNetwork.deleteStep]
    exact Finset.card_erase_le

/-- Every multi-step execution of Algorithm 2 does not increase carrier size and preserves limit
dynamics. -/
theorem algoParaReach_sound {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hreach : AlgoParaReach N₁ N₂) :
    N₂.carrier.card ≤ N₁.carrier.card ∧ LimitDynamicsIso N₁.net N₂.net := by
  induction hreach with
  | refl => exact ⟨le_rfl, limitDynamicsIso_refl _⟩
  | tail _ hstep ih =>
    have hs := algoParaStep_sound hstep
    exact ⟨le_trans hs.1 ih.1, limitDynamicsIso_trans ih.2 hs.2⟩

/-- **Theorem 2** (, `main.tex:667-672`): For any automata network `F`
and block-sequential update schedule `Δ`, any network `N'` returned by Algorithm 2 (starting from
Algorithm 1's output `parallelize F Δ`) has size at most `|S|` and parallel limit dynamics
isomorphic to the limit dynamics of `F_Δ`. -/
theorem theorem_eq_limit {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    {N' : SubNetwork S A}
    (hreach : AlgoParaReach (SubNetwork.ofFull (parallelize F Δ)) N') :
    N'.carrier.card ≤ Fintype.card S ∧
      LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net := by
  have ⟨hcard, hiso⟩ := algoParaReach_sound hreach
  have hfull : (SubNetwork.ofFull (parallelize F Δ)).carrier.card = Fintype.card S := by
    simp [SubNetwork.ofFull]
  refine ⟨by omega, ?_⟩
  rw [← parallelize_eq_scheduleUpdate F Δ]
  exact limitDynamicsIso_trans (limitDynamicsIso_ofFull (parallelize F Δ)) hiso

/-! ### Strictly size-decreasing reduction steps and normal forms for Algorithm 2 -/

/-- Strictly size-decreasing reduction step of Algorithm 2: either atomically merge `u ≠ v`
(when `f_u = g ∘ f_v`) and delete `u`, or delete an automaton `u` with no out-neighbors. -/
inductive AlgoParaRedStep {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop
  /-- Merge `u` into `v` (`u ≠ v`, `f_u = g ∘ f_v`) and immediately remove `u`. -/
  | mergeDelete {N : SubNetwork S A} (u v : N.carrier) (g : A → A) (huv : u ≠ v)
      (heq : ∀ x, N.net x u = g (N.net x v)) :
      AlgoParaRedStep N (N.mergeDeleteStep u v g huv)
  /-- Remove an automaton `u` with no accessible neighbor in `G_I(N)`. -/
  | delete {N : SubNetwork S A} (u : N.carrier) (a₀ : A)
      (hno : ∀ w, ¬ Influences N.net u w) :
      AlgoParaRedStep N (N.deleteStep u a₀)

/-- Multi-step execution of the strictly size-decreasing variant of Algorithm 2. -/
def AlgoParaRedReach {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop :=
  Relation.ReflTransGen AlgoParaRedStep

/-- Reflexivity of `AlgoParaRedReach`. -/
theorem algoParaRedReach_refl {S : Type u} {A : Type v} [DecidableEq S] (N : SubNetwork S A) :
    AlgoParaRedReach N N :=
  Relation.ReflTransGen.refl

/-- Appending one `AlgoParaRedStep` to an `AlgoParaRedReach` trace. -/
theorem algoParaRedReach_tail {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ N₃ : SubNetwork S A} (h : AlgoParaRedReach N₁ N₂) (hs : AlgoParaRedStep N₂ N₃) :
    AlgoParaRedReach N₁ N₃ :=
  Relation.ReflTransGen.tail h hs

/-- Induction principle along an `AlgoParaRedReach` trace. -/
theorem algoParaRedReach_induction {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ : SubNetwork S A} {P : SubNetwork S A → Prop}
    (hrefl : P N₁)
    (hstep : ∀ {M₁ M₂ : SubNetwork S A}, AlgoParaRedReach N₁ M₁ → AlgoParaRedStep M₁ M₂ →
      P M₁ → P M₂)
    {N₂ : SubNetwork S A} (hreach : AlgoParaRedReach N₁ N₂) : P N₂ := by
  induction hreach with
  | refl => exact hrefl
  | tail h s ih => exact hstep h s ih

/-- A sub-network is in Algorithm 2 normal form if no further merge-and-delete or deletion step
applies. -/
def IsAlgoParaNormalForm {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) : Prop :=
  ¬ ∃ N' : SubNetwork S A, AlgoParaRedStep N N'

/-- Characterization of Algorithm 2 normal form as absence of outgoing reduction steps. -/
theorem isAlgoParaNormalForm_iff {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) :
    IsAlgoParaNormalForm N ↔ ∀ N' : SubNetwork S A, ¬ AlgoParaRedStep N N' := by
  unfold IsAlgoParaNormalForm
  push Not
  rfl

/-- Any sub-network with empty carrier is in Algorithm 2 normal form. -/
theorem isAlgoParaNormalForm_of_carrier_eq_empty {S : Type u} {A : Type v} [DecidableEq S]
    {N : SubNetwork S A} (h : N.carrier = ∅) : IsAlgoParaNormalForm N := by
  rw [isAlgoParaNormalForm_iff]
  intro N' hstep
  cases hstep with
  | mergeDelete u _ _ _ _ =>
    rcases u with ⟨uval, hu⟩
    rw [h] at hu
    exact Finset.notMem_empty uval hu
  | delete u _ _ =>
    rcases u with ⟨uval, hu⟩
    rw [h] at hu
    exact Finset.notMem_empty uval hu

/-- Every `AlgoParaRedStep` strictly decreases carrier cardinality by 1 and preserves limit
dynamics. -/
theorem algoParaRedStep_sound {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hstep : AlgoParaRedStep N₁ N₂) :
    N₂.carrier.card + 1 = N₁.carrier.card ∧ LimitDynamicsIso N₁.net N₂.net := by
  cases hstep with
  | mergeDelete u v g huv heq =>
    refine ⟨?_, limitDynamicsIso_mergeDeleteStep huv heq⟩
    simpa [SubNetwork.mergeDeleteStep] using Finset.card_erase_add_one u.property
  | delete u a₀ hno =>
    refine ⟨?_, limitDynamicsIso_deleteStep a₀ hno⟩
    simpa [SubNetwork.deleteStep] using Finset.card_erase_add_one u.property

/-- Every `AlgoParaRedStep` embeds into `AlgoParaReach` (1 or 2 steps) when `[Nonempty A]`. -/
theorem algoParaRedStep_to_algoParaReach {S : Type u} {A : Type v} [DecidableEq S] [Nonempty A]
    {N₁ N₂ : SubNetwork S A} (hstep : AlgoParaRedStep N₁ N₂) :
    AlgoParaReach N₁ N₂ := by
  cases hstep with
  | mergeDelete u v g huv heq =>
    obtain ⟨a₀⟩ := ‹Nonempty A›
    rw [SubNetwork.mergeDeleteStep_eq_deleteStep_substStep N₁ u v g huv a₀]
    refine Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (AlgoParaStep.subst u v g heq)) ?_
    exact AlgoParaStep.delete (N := N₁.substStep u v g) u a₀
      (not_influences_substMerge N₁.net huv g)
  | delete u a₀ hno =>
    exact Relation.ReflTransGen.single (AlgoParaStep.delete u a₀ hno)

/-- Every `AlgoParaRedReach` trace embeds into `AlgoParaReach` when `[Nonempty A]`. -/
theorem algoParaRedReach_to_algoParaReach {S : Type u} {A : Type v} [DecidableEq S] [Nonempty A]
    {N₁ N₂ : SubNetwork S A} (hreach : AlgoParaRedReach N₁ N₂) :
    AlgoParaReach N₁ N₂ := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (algoParaRedStep_to_algoParaReach hstep)

/-- Every `AlgoParaRedReach` trace does not increase size and preserves limit dynamics. -/
theorem algoParaRedReach_sound {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hreach : AlgoParaRedReach N₁ N₂) :
    N₂.carrier.card ≤ N₁.carrier.card ∧ LimitDynamicsIso N₁.net N₂.net := by
  induction hreach with
  | refl => exact ⟨le_rfl, limitDynamicsIso_refl _⟩
  | tail _ hstep ih =>
    have hs := algoParaRedStep_sound hstep
    exact ⟨by omega, limitDynamicsIso_trans ih.2 hs.2⟩

/-- Every `SubNetwork` terminates under `AlgoParaRedStep` at a normal form in at most
`N.carrier.card` steps. -/
theorem algoParaRed_terminates {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) :
    ∃ N' : SubNetwork S A, AlgoParaRedReach N N' ∧ IsAlgoParaNormalForm N' := by
  have haux : ∀ k (M : SubNetwork S A), M.carrier.card ≤ k →
      ∃ M', AlgoParaRedReach M M' ∧ IsAlgoParaNormalForm M' := by
    intro k
    induction k with
    | zero =>
      intro M hle
      refine ⟨M, Relation.ReflTransGen.refl, ?_⟩
      rintro ⟨M', hstep⟩
      have hcard := (algoParaRedStep_sound hstep).1
      omega
    | succ k ih =>
      intro M hle
      by_cases hnf : IsAlgoParaNormalForm M
      · exact ⟨M, Relation.ReflTransGen.refl, hnf⟩
      · unfold IsAlgoParaNormalForm at hnf
        push Not at hnf
        obtain ⟨M₁, hstep⟩ := hnf
        have hcard := (algoParaRedStep_sound hstep).1
        obtain ⟨M', hreach, hnf'⟩ := ih M₁ (by omega)
        exact ⟨M', Relation.ReflTransGen.head hstep hreach, hnf'⟩
  exact haux N.carrier.card N le_rfl

/-- In any Algorithm 2 normal form over a nonempty alphabet, every automaton has at least one
out-neighbor. -/
theorem exists_outNeighbor_of_isAlgoParaNormalForm {S : Type u} {A : Type v}
    [DecidableEq S] [Nonempty A] {N : SubNetwork S A} (hnf : IsAlgoParaNormalForm N)
    (u : N.carrier) :
    ∃ w : N.carrier, Influences N.net u w := by
  by_contra hno
  push Not at hno
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact hnf ⟨N.deleteStep u a₀, AlgoParaRedStep.delete u a₀ hno⟩

/-- In any Algorithm 2 normal form, no two distinct automata satisfy `f_u = g ∘ f_v`. -/
theorem not_factor_of_isAlgoParaNormalForm {S : Type u} {A : Type v}
    [DecidableEq S] {N : SubNetwork S A} (hnf : IsAlgoParaNormalForm N)
    {u v : N.carrier} (huv : u ≠ v) (g : A → A) :
    ¬ ∀ x, N.net x u = g (N.net x v) := by
  intro heq
  exact hnf ⟨N.mergeDeleteStep u v g huv, AlgoParaRedStep.mergeDelete u v g huv heq⟩

/-- In any Algorithm 2 normal form over a nonempty alphabet, no automaton has a constant local
function. -/
theorem not_const_of_isAlgoParaNormalForm {S : Type u} {A : Type v}
    [DecidableEq S] [Nonempty A] {N : SubNetwork S A} (hnf : IsAlgoParaNormalForm N)
    (u : N.carrier) (c : A) :
    ¬ ∀ x, N.net x u = c := by
  intro hconst
  obtain ⟨w, hinf⟩ := exists_outNeighbor_of_isAlgoParaNormalForm hnf u
  by_cases hwu : w = u
  · subst hwu
    have hnd : ¬ Influences N.net w w := by
      rw [influences_iff_dependsOnCoord]
      have : (fun x ↦ N.net x w) = fun _ ↦ c := funext hconst
      rw [this]
      exact not_dependsOnCoord_const c w
    exact hnd hinf
  · exact not_factor_of_isAlgoParaNormalForm hnf (Ne.symm hwu) (fun _ ↦ c) hconst

end Papers.arxiv_2304_13550

end
